-- SPDX-License-Identifier: Apache-2.0
/-
  Total correctness: verified functions also end.

  `Auto.lean` proves that a call does nothing wrong; it might still run forever.  Here a verified module gets, in addition,
    * a number for each annotated block (`μ`), which must be smaller each time an annotated block of the same call is reached
    * a rank for each function, smaller for the functions that it calls, so there is no recursion
  and then every call ends (`TVC.halts`), and ends as specified (`total_sound`), in any larger memory, whatever the environment
  answers to external calls.  `spin` at the end: a module that meets the obligations of `Auto.lean` and runs forever.
-/
import Link
open FailKAT
namespace MIR.Calls
open MIR
set_option linter.unusedVariables false

/-! ## Part 1. Ending -/
/-- no execution from `c` runs forever -/
def Halts (M : Module) (c : Cfg) : Prop := Acc (fun c' c => ∃ e, Step M c e c') c
/-- the execution is over -/
def Over : Cfg → Prop | .run .. => False | _ => True
theorem Halts.over {M c} (h : Over c) : Halts M c := .intro _ fun c' ⟨e, st⟩ => by cases st <;> exact h.elim
/-- there is no infinite sequence of steps -/
theorem Halts.finite {M : Module} {c : Cfg} (h : Halts M c) : ¬ ∃ f : Nat → Cfg, f 0 = c ∧ ∀ n, ∃ e, Step M (f n) e (f (n + 1)) := by
  induction h with
  | intro c _ ih => rintro ⟨f, rfl, g⟩; exact ih (f 1) (g 0) ⟨fun n => f (n + 1), rfl, fun n => g (n + 1)⟩
theorem Runs.cons {M : Module} {c e c1 w c'} (st : Step M c e c1) (r : Runs M c1 w c') : Runs M c (e ++ w) c' := by
  induction r with
  | refl => rw [List.append_nil]; exact .snoc (w := []) (.refl _) st
  | snoc _ s ih => rw [← List.append_assoc]; exact .snoc ih s
/-- so some execution gets to an end -/
theorem Halts.ends {M : Module} {c : Cfg} (h : Halts M c) : ∃ w c', Runs M c w c' ∧ Over c' := by
  induction h with
  | intro c _ ih =>
    cases c with
    | run f ss t h s k =>
      obtain ⟨e, c1, st⟩ := progress M f ss t h s k
      obtain ⟨w, c', r, o⟩ := ih c1 ⟨e, st⟩
      exact ⟨_, c', .cons st r, o⟩
    | _ => exact ⟨[], _, .refl _, trivial⟩

/-! ## Part 2. The obligations -/
/-- the same specification, but at an annotated block the number must be below `n` -/
@[reducible] def ASpec.below (S : ASpec) (μ : (Σ f, S.G f) → Nat → Heap Val → Loc' → Nat) (n : Nat) : ASpec :=
  { S with cut := fun x l => (S.cut x l).map fun I h s w => I h s w ∧ μ x l h s < n }
/-- **What is left to show for total correctness** -/
structure TVC (M : Module) (S : ASpec) (N : Nat) (rank : String → Nat) (μ : (Σ f, S.G f) → Nat → Heap Val → Loc' → Nat) : Prop where
  avc : AVC M S N
  /-- from an annotated block the function gets to the next one, or to its end, and there the number is smaller -/
  dec : ∀ (x : Σ f, S.G f) l I h s w, S.cut x l = some I → I h s w → body M (S.below μ (μ x l h s)) x N l h s w
  /-- a function calls only functions of lower rank -/
  down : ∀ f fn, M.lookup f = some fn → ∀ g ∈ callees fn.body, (M.lookup g).isSome → rank g < rank f

theorem wpK_below {M S μ n} {x : Σ f, S.G f} {K : Nat → Cond} : ∀ ss t h s w, wpK M (S.below μ n) x K ss t h s w → wpK M S x K ss t h s w
  | [], t, h, s, w, H => by
    unfold wpK at H ⊢
    split at H <;> rename_i e <;> (try simp only [e]) <;> exact H
  | i :: ss, t, h, s, w, H => by
    unfold wpK at H ⊢
    split at H <;> rename_i e <;> (try simp only [e])
    · exact wpK_below ss t _ _ w H
    · exact H
/-- showing that the number decreases shows the ordinary obligation as well -/
theorem body_below {M S μ n} {x : Σ f, S.G f} : ∀ N l h s w,
    (condAt M (S.below μ n) x N l h s w → condAt M S x N l h s w) ∧ (body M (S.below μ n) x N l h s w → body M S x N l h s w) := by
  have cnd : ∀ N l h s w, (body M (S.below μ n) x N l h s w → body M S x N l h s w) →
      condAt M (S.below μ n) x N l h s w → condAt M S x N l h s w := fun N l h s w b H => by
    unfold condAt at H ⊢
    dsimp only at H
    cases q : S.cut x l with
    | none => rw [q] at H; exact b H
    | some I => rw [q] at H; exact H.1
  intro N
  induction N with
  | zero => exact fun l h s w => have b := fun H => by unfold body at H; exact H.elim
                                 ⟨cnd _ _ _ _ _ b, b⟩
  | succ N ih =>
    intro l h s w
    have b : body M (S.below μ n) x (N + 1) l h s w → body M S x (N + 1) l h s w := fun H => by
      unfold body at H ⊢
      dsimp only at H ⊢
      split at H <;> rename_i q <;> (try simp only [q])
      · exact wpK_mono (fun l h s w => (ih l h s w).1) _ _ _ _ _ (wpK_below _ _ _ _ _ H)
      · exact H
    exact ⟨cnd _ _ _ _ _ b, b⟩

/-! ## Part 3. Soundness -/
/-- where a function returns to -/
def back (M : Module) (k : List Frame) (h : Heap Val) (s : Loc') : Cfg :=
  match k with | [] => .done h s | fr :: k => enter M fr.f (some fr.l) h (up fr.s fr.d (s 0)) k
/-- calls of `g` end, in any larger memory, if what comes afterwards does -/
def Ending (M : Module) (S : ASpec) (g : String) : Prop :=
  ∀ (γ : S.G g) fn vs h1 H0 h w k, M.lookup g = some fn → vs.length = fn.nargs → S.pre ⟨g, γ⟩ vs h1 w → Join h1 H0 h →
    (∀ s' h1' h' w', Join h1' H0 h' → S.post ⟨g, γ⟩ (s' 0) h1' w' → Halts M (back M k h' s')) → Halts M (enter M g (some 0) h (argL vs) k)
section
variable {M : Module} {S : ASpec} {x : Σ f, S.G f} {H0 : Heap Val} {k : List Frame}
theorem halts_block {K : Nat → Cond} {t : Term}
    (hg : ∀ g as d ty l, t = .call g as d ty l → (M.lookup g).isSome → Ending M S g)
    (hr : ∀ s' h1' h' w', Join h1' H0 h' → S.post x (s' 0) h1' w' → Halts M (back M k h' s'))
    (hK : ∀ l h1 h s w, K l h1 s w → Join h1 H0 h → Halts M (enter M x.1 (some l) h s k)) :
    ∀ ss h1 h s w, wpK M S x K ss t h1 s w → Join h1 H0 h → Halts M (.run x.1 ss t h s k)
  | [], h1, h, s, w, H, j => by
    unfold wpK at H
    refine .intro _ fun c' ⟨e, st⟩ => ?_
    split at H <;> rename_i q
    · -- to another block
      cases st with
      | to n => simp only [next, q] at n; cases n; exact hK _ _ _ _ _ H j
      | panic n => exact Halts.over trivial
      | ub n => exact Halts.over trivial
      | ext n _ => simp only [next, q] at n; cases n
    · cases st with
      | to n =>
        simp only [next, q] at n
        have := hr s h1 h w j H
        cases k with
        | nil => cases n; exact this
        | cons fr k => cases n; exact this
      | panic n => exact Halts.over trivial
      | ub n => exact Halts.over trivial
      | ext n _ => simp only [next, q] at n; cases k <;> cases n
    · cases st with
      | to n => simp only [next, q] at n; cases n
      | panic n => exact Halts.over trivial
      | ub n => exact Halts.over trivial
      | ext n _ => simp only [next, q] at n; cases n
    · exact H.elim
    · cases st with
      | to n => simp only [next, q] at n; cases n
      | panic n => exact Halts.over trivial
      | ub n => exact Halts.over trivial
      | ext n r => simp only [next, q] at n; cases n; exact hK _ _ _ _ _ (H _ _ r) j
    · -- a call: the caller's memory is part of what the callee leaves alone
      rename_i g vs d l
      cases st with
      | to n =>
        simp only [next, q] at n; cases n
        obtain ⟨γ, _, a1, a2, ja, p, c⟩ := H
        obtain ⟨a3, j1, j2⟩ := ja.assoc j
        have ⟨fn, lk, len, ct⟩ : ∃ fn, M.lookup g = some fn ∧ vs.length = fn.nargs ∧ ∃ as ty l', t = .call g as d ty l' := by
          cases t with
          | call g' as d' ty l' =>
            simp only [stepM] at q
            split at q <;> rename_i lk
            · split at q
              · split at q
                · rename_i len; cases q; exact ⟨_, lk, len, _, _, _, rfl⟩
                · cases q
              · cases q
            · cases q
          | _ => cases q
        obtain ⟨as, ty, l', ct⟩ := ct
        refine hg _ _ _ _ _ ct (by rw [lk]; rfl) γ fn _ a1 a3 h w _ lk len p j2 fun s' b1 b w' jb po => ?_
        -- after the return, the caller has its own part of the memory again
        obtain ⟨b12, jb1, jb2⟩ : ∃ b12, Join b1 a2 b12 ∧ Join b12 H0 b := by
          obtain ⟨z, z1, z2⟩ := Join.assoc j1.comm jb.comm
          exact ⟨z, z1.comm, z2.comm⟩
        exact hK _ _ _ _ _ (c _ _ _ _ jb1 po) jb2
      | panic n => exact Halts.over trivial
      | ub n => exact Halts.over trivial
      | ext n _ => simp only [next, q] at n; cases n
  | i :: ss, h1, h, s, w, H, j => by
    unfold wpK at H
    split at H <;> rename_i q
    · obtain ⟨h', j', q'⟩ := stepS_frame j q
      refine .intro _ fun c' ⟨e, st⟩ => ?_
      cases st with
      | stmt n => rw [q'] at n; cases n; exact halts_block hg hr hK ss _ _ _ w H j'
      | stmtUB n => exact Halts.over trivial
    · exact H.elim
/-- the conditions that are computed: from there the next annotated block is reached, or the end -/
theorem halts_cond (hg : ∀ fn, M.lookup x.1 = some fn → ∀ g ∈ callees fn.body, (M.lookup g).isSome → Ending M S g)
    (hr : ∀ s' h1' h' w', Join h1' H0 h' → S.post x (s' 0) h1' w' → Halts M (back M k h' s'))
    (hC : ∀ l I h1 h s w, S.cut x l = some I → I h1 s w → Join h1 H0 h → Halts M (enter M x.1 (some l) h s k)) : ∀ n l h1 h s w, Join h1 H0 h →
    (condAt M S x n l h1 s w → Halts M (enter M x.1 (some l) h s k)) ∧ (body M S x n l h1 s w → Halts M (enter M x.1 (some l) h s k)) := by
  have cnd : ∀ n l h1 h s w, Join h1 H0 h → (body M S x n l h1 s w → Halts M (enter M x.1 (some l) h s k)) →
      condAt M S x n l h1 s w → Halts M (enter M x.1 (some l) h s k) := fun n l h1 h s w j b H => by
    unfold condAt at H; split at H <;> rename_i q
    · exact hC _ _ _ _ _ _ q H j
    · exact b H
  intro n
  induction n with
  | zero => exact fun l h1 h s w j => have b := fun H => by unfold body at H; exact H.elim
                                      ⟨cnd _ _ _ _ _ _ j b, b⟩
  | succ n ih =>
    intro l h1 h s w j
    have b : body M S x (n + 1) l h1 s w → Halts M (enter M x.1 (some l) h s k) := fun H => by
      unfold body at H; split at H <;> rename_i q
      · rename_i bb
        obtain ⟨ss, t⟩ := bb
        rw [show enter M x.1 (some l) h s k = .run x.1 ss t h s k by simp only [enter, q]]
        refine halts_block (fun g as d ty l' e => ?_) hr (fun l h1 h s w H j => (ih l h1 h s w j).1 H) ss h1 h s w H j
        subst e
        unfold blk at q
        cases lk : M.lookup x.1 with
        | none => rw [lk] at q; cases q
        | some fn => rw [lk] at q; exact hg fn lk g (mem_callees q)
      · exact H.elim
    exact ⟨cnd _ _ _ _ _ _ j b, b⟩
end
variable {M : Module} {S : ASpec}
/-- **Every call ends.** -/
theorem TVC.halts {N rank μ} (T : TVC M S N rank μ) : ∀ r g, rank g < r → Ending M S g
  | 0, _, l => absurd l (Nat.not_lt_zero _)
  | r + 1, g, l => by
    intro γ fn vs h1 H0 h w k lk len pre j hr
    have hg : ∀ fn, M.lookup g = some fn → ∀ g' ∈ callees fn.body, (M.lookup g').isSome → Ending M S g' :=
      fun fn lk g' m i => T.halts r g' (Nat.lt_of_lt_of_le (T.down g fn lk g' m i) (Nat.le_of_lt_succ l))
    have hC : ∀ m l I h1 h s w, S.cut ⟨g, γ⟩ l = some I → I h1 s w → Join h1 H0 h → μ ⟨g, γ⟩ l h1 s < m → Halts M (enter M g (some l) h s k) := by
      intro m
      induction m with
      | zero => exact fun _ _ _ _ _ _ _ _ _ l => absurd l (Nat.not_lt_zero _)
      | succ m ih =>
        intro l I h1 h s w c H j lt
        refine (halts_cond (S := S.below μ (μ ⟨g, γ⟩ l h1 s)) (x := ⟨g, γ⟩) hg hr (fun l' I' a1 a s' w' c' H' ja => ?_) N l h1 h s w j).2 (T.dec _ _ _ _ _ _ c H)
        change (S.cut ⟨g, γ⟩ l').map _ = some I' at c'
        cases q : S.cut ⟨g, γ⟩ l' with
        | none => rw [q] at c'; cases c'
        | some I2 => rw [q] at c'; cases c'; exact ih l' I2 a1 a s' w' q H'.1 ja (Nat.lt_of_lt_of_le H'.2 (Nat.le_of_lt_succ lt))
    exact (halts_cond hg hr (fun l I a1 a s w c H ja => hC _ l I a1 a s w c H ja (Nat.lt_succ_self _)) N 0 h1 h _ w j).1 (T.avc.entry ⟨g, γ⟩ fn vs h1 w lk len pre)
/-- **Total correctness**: a call ends, and unless it panics where that is allowed, with the specified result. -/
theorem total_sound {N rank μ} (T : TVC M S N rank μ) (x0 : Σ f, S.G f) {fn vs h1 H0 h} (lk : M.lookup x0.1 = some fn)
    (len : vs.length = fn.nargs) (pre : S.pre x0 vs h1 []) (j : Join h1 H0 h) :
    Halts M (enter M x0.1 (some 0) h (argL vs) []) ∧ ∃ w c, Runs M (enter M x0.1 (some 0) h (argL vs) []) w c ∧
      (c = .panic ∧ S.mp x0 ∨ ∃ h' s' h1', c = .done h' s' ∧ Join h1' H0 h' ∧ S.post x0 (s' 0) h1' w) := by
  have H := T.halts _ x0.1 (Nat.lt_succ_self _) x0.2 fn vs h1 H0 h [] [] lk len pre j fun s' h1' h' w' _ _ => Halts.over trivial
  obtain ⟨w, c, r, o⟩ := H.ends
  obtain ⟨a, b, d⟩ := auto_sound T.avc x0 lk len pre j r
  refine ⟨H, w, c, r, ?_⟩
  cases c with
  | run => exact o.elim
  | done h' s' => obtain ⟨h1', j', p⟩ := d h' s' rfl; exact .inr ⟨h', s', h1', rfl, j', p⟩
  | panic => exact .inl ⟨rfl, b rfl⟩
  | ub => exact (a rfl).elim

/-- Not every module is like that: this one runs forever, although `Auto.lean` finds nothing wrong with it. -/
def spin : Module := [("spin", ⟨0, [([], .goto 0)]⟩)]
example (h s) : ¬ Halts spin (enter spin "spin" (some 0) h s []) := fun H => H.finite ⟨fun _ => enter spin "spin" (some 0) h s [], rfl, fun _ => ⟨[], .to rfl⟩⟩
def spinSpec : ASpec where
  G _ := Unit
  pre x _ _ _ := x.1 = "spin"
  post _ _ _ _ := False
  cut x l := match l with | 0 => some fun _ _ _ => x.1 = "spin" | _ => none
example : AVC spin spinSpec 2 where
  entry _ _ _ _ _ _ _ e := condAt_cut rfl e
  loops := by
    rintro ⟨f, _⟩ l I h s w c H
    match l, c with
    | 0, c =>
      cases c
      have H : f = "spin" := H
      subst H
      refine body_code rfl ?_
      rw [wp_goto]; exact condAt_cut rfl rfl
    | _ + 1, c => cases c

#print axioms body_below
#print axioms TVC.halts
#print axioms total_sound
end MIR.Calls
