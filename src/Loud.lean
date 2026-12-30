-- SPDX-License-Identifier: Apache-2.0
/-
  Programs that never fall silent: if every loop passes through an external call, then no execution runs forever without showing events.

  A number for each block bounds how many steps can follow without an event.  A computed check (`loudOK`) says that the numbers are
  right.  Recursion passes the check only through an external call before the recursive one.

  Second part: what holds of the history of events at every moment.  With the tactics of Auto.lean only loop heads have annotations; for a
  property of histories that shorter histories inherit, it is enough that these annotations, pre- and postconditions imply it.

  Main theorems: `loud`, `auto_hist`.
-/
import Auto
open FailKAT
namespace MIR.Calls
open MIR
set_option linter.unusedVariables false
set_option linter.deprecated false

/-- how many steps can follow the terminator `t` of function `f` without an event, before `f` returns -/
def need (M : Module) (r : String → Nat → Nat) (f : String) : Term → Nat
  | .goto l => r f l
  | .switch _ ts other => (ts.foldr (fun p n => max (r f p.2) n) 0) + (match other with | some l => r f l | none => 0)
  | .ret => 0
  | .assert _ _ l => r f l
  | .call g _ _ _ l => match M.lookup g with | some _ => r g 0 + r f l | none => 0
  | .unreachable => 0
/-- the numbers `r` are large enough -/
def loudOK (M : Module) (r : String → Nat → Nat) : Bool :=
  M.all fun p => p.2.body.zipIdx.all fun q => q.1.1.length + 1 + need M r p.1 q.1.2 ≤ r p.1 q.2
/-- how many steps are left without an event -/
def left (M : Module) (r : String → Nat → Nat) : Cfg → Nat
  | .run f ss t _ _ k => ss.length + 1 + need M r f t + (k.map fun fr => r fr.f fr.l).sum
  | _ => 0

variable {M : Module} {r : String → Nat → Nat}
theorem loud_enter (ok : loudOK M r = true) (f l h s) (k : List Frame) : left M r (enter M f (some l) h s k) ≤ r f l + (k.map fun fr => r fr.f fr.l).sum := by
  simp only [enter]
  cases e : blk M f l with
  | none => exact Nat.zero_le _
  | some b =>
    unfold blk at e
    cases lk : M.lookup f with
    | none => rw [lk] at e; cases e
    | some fn =>
      rw [lk] at e
      have a := List.all_eq_true.1 (List.all_eq_true.1 ok _ (lookup_mem lk)) (b, l) (by rw [List.mem_zipIdx_iff_getElem?]; simpa using e)
      have a := of_decide_eq_true a
      simp only [left]; dsimp only at a; omega
theorem pick_need {f : String} {n : Int} {other : Option Nat} : ∀ {ts : List (Int × Nat)} {l}, pick n ts other = some l →
    r f l ≤ (ts.foldr (fun p n => max (r f p.2) n) 0) + (match other with | some l => r f l | none => 0)
  | [], l, h => by simp only [pick] at h; subst h; simp
  | (m, l') :: ts, l, h => by
    unfold pick at h
    simp only [List.foldr_cons]
    split at h
    · cases h; have := Nat.le_max_left (r f l') (ts.foldr (fun p n => max (r f p.2) n) 0); omega
    · have := pick_need (f := f) h
      have := Nat.le_max_right (r f l') (ts.foldr (fun p n => max (r f p.2) n) 0); omega
theorem go_need {s f t l} (h : stepM M s t = .base (.go (some l))) : r f l ≤ need M r f t := by
  cases t with
  | goto l' => cases h; exact Nat.le_refl _
  | switch o ts other =>
    simp only [stepM, stepT] at h
    cases e : (evO s o).bind toInt with
    | none => rw [e] at h; cases h
    | some n =>
      rw [e] at h; simp only at h
      cases q : pick n ts other with
      | none => rw [q] at h; cases h
      | some l' => rw [q] at h; cases h; exact pick_need q
  | ret => cases h
  | assert o b l' =>
    simp only [stepM, stepT] at h
    cases e : evO s o with
    | none => rw [e] at h; cases h
    | some v =>
      rw [e] at h; cases v <;> try cases h
      rename_i b'; by_cases q : b' = b <;> simp only [q, if_true, if_false] at h <;> cases h
      exact Nat.le_refl _
  | call g as d ty l' =>
    simp only [stepM] at h
    cases e : M.lookup g with
    | none => rw [e] at h; simp only [stepT] at h; cases q : evArgs s as <;> rw [q] at h <;> cases h
    | some fn =>
      rw [e] at h; simp only at h
      cases q : evVals s as with
      | none => rw [q] at h; cases h
      | some vs => rw [q] at h; simp only at h; split at h <;> cases h
  | unreachable => cases h
theorem call_need {s f t g vs d l} (h : stepM M s t = .call g vs d l) : r g 0 + r f l ≤ need M r f t := by
  unfold stepM at h
  split at h
  · split at h
    · rename_i e; split at h
      · split at h <;> cases h
        simp only [need, e]; exact Nat.le_refl _
      · cases h
    · cases h
  · cases h
/-- a step without an event leaves fewer such steps -/
theorem quiet_step (ok : loudOK M r = true) {c c'} (h : Step M c [] c') : left M r c' < left M r c := by
  generalize e : ([] : List Ev) = w at h
  cases h with
  | stmt q => simp only [left, List.length_cons]; omega
  | stmtUB q => simp only [left]; omega
  | panic q => simp only [left]; omega
  | ub q => simp only [left]; omega
  | ext q => cases e
  | @to f t h s k f' l' k' s' q =>
    unfold next at q
    split at q <;> rename_i m <;> try cases q
    · have := go_need (r := r) (f := f) m
      have := loud_enter ok f (by assumption) h s k
      simp only [left] at *; omega
    · split at q <;> cases q
      · simp only [enter, left]; omega
      · rename_i fr
        have := loud_enter ok fr.f fr.l h (up fr.s fr.d (s 0)) k'
        simp only [left, List.map_cons, List.sum_cons] at *; omega
    · rename_i vs d l
      have a := call_need (r := r) (f := f) m
      have b := loud_enter ok f' 0 h (argL vs) (⟨f, d, l, s⟩ :: k)
      simp only [left, List.map_cons, List.sum_cons] at *; omega
/-- **A module that passes the check never runs forever without events**, wherever it starts. -/
theorem loud (ok : loudOK M r = true) {c} (i : InfRun M c) : ¬ ∀ n, i.e n = [] := by
  intro q
  have : ∀ n, left M r (i.c n) + n ≤ left M r (i.c 0) := by
    intro n
    induction n with
    | zero => exact Nat.le_refl _
    | succ n ih => have := quiet_step ok (q n ▸ i.step n); omega
  have := this (left M r (i.c 0) + 1); omega
/-- not vacuous: a loop without an external call can't pass the check, whatever the numbers are -/
example (r : String → Nat → Nat) : loudOK [("spin", ⟨0, [([], .goto 1), ([], .goto 1)]⟩)] r = false := by
  cases h : loudOK [("spin", ⟨0, [([], .goto 1), ([], .goto 1)]⟩)] r with
  | false => rfl
  | true => simp [loudOK, need] at h; omega

/-- an external call: `mir_ext n i` goes on for any answer `n`, with `i : t.In n` (if there is no answer, `n` is replaced by 0) -/
macro "mir_ext " n:ident i:ident : tactic => `(tactic|
  (refine wp_ext rfl rfl ?_; intro v $n:ident hv; have $i:ident := hv.2; have e := hv.1; clear hv; subst e; (try subst $i:ident); (try mir_simp); mir_run))

/-! ## Histories -/
/-- the answers that the function `f` gave, and the first arguments of the calls of `f` -/
def answers (f : String) (w : List Ev) : List Int := (w.filter fun e => e.1 = f).map fun e => e.2.2
def written (f : String) (w : List Ev) : List Int := (w.filter fun e => e.1 = f).flatMap fun e => e.2.1
theorem answers_app (f u v) : answers f (u ++ v) = answers f u ++ answers f v := by simp [answers]
theorem written_app (f u v) : written f (u ++ v) = written f u ++ written f v := by simp [written]
section
variable {S : ASpec} {P : List Ev → Prop}
/-- **Properties of histories, with annotations at loop heads only.** -/
structure HistOK (S : ASpec) (P : List Ev → Prop) : Prop where
  shorter : ∀ u v, P (u ++ v) → P u
  cut : ∀ x l I h s w, S.cut x l = some I → I h s w → P w
  pre : ∀ x vs h w, S.pre x vs h w → P w
  post : ∀ x r h w, S.post x r h w → P w
  mp : ∀ x, ¬ S.mp x
theorem wp_hist (H : HistOK S P) {x : Σ f, S.G f} {K : Nat → Cond} (hK : ∀ l h s w, K l h s w → P w) : ∀ ss t h s w, wpK M S x K ss t h s w → P w
  | [], t, h, s, w, W => by
    unfold wpK at W; split at W
    · exact hK _ _ _ _ W
    · exact H.post _ _ _ _ W
    · exact absurd W (H.mp _)
    · exact W.elim
    · rename_i ty _ _; obtain ⟨v, n, i⟩ := ret_exists ty; exact H.shorter _ _ (hK _ _ _ _ (W v n i))
    · obtain ⟨_, _, _, _, _, p, _⟩ := W; exact H.pre _ _ _ _ p
  | i :: ss, t, h, s, w, W => by
    unfold wpK at W; split at W
    · exact wp_hist H hK ss t _ _ _ W
    · exact W.elim
theorem cond_hist (H : HistOK S P) {x : Σ f, S.G f} : ∀ n, (∀ l h s w, body M S x n l h s w → P w) ∧ ∀ l h s w, condAt M S x n l h s w → P w := by
  have step : ∀ n, (∀ l h s w, body M S x n l h s w → P w) → ∀ l h s w, condAt M S x n l h s w → P w := fun n b l h s w W => by
    unfold condAt at W; split at W
    · exact H.cut _ _ _ _ _ _ (by assumption) W
    · exact b _ _ _ _ W
  intro n
  induction n with
  | zero => have b : ∀ l h s w, body M S x 0 l h s w → P w := fun l h s w W => by unfold body at W; exact W.elim
            exact ⟨b, step 0 b⟩
  | succ n ih =>
    have b : ∀ l h s w, body M S x (n + 1) l h s w → P w := fun l h s w W => by
      unfold body at W; split at W
      · exact wp_hist H ih.2 _ _ _ _ _ W
      · exact W.elim
    exact ⟨b, step _ b⟩
/-- **At every moment of every execution of a verified function the property holds.** -/
theorem auto_hist {N} (a : AVC M S N) (H : HistOK S P) (x0 : Σ f, S.G f) {fn vs h1 H0 h} (lk : M.lookup x0.1 = some fn) (len : vs.length = fn.nargs)
    (pre : S.pre x0 vs h1 []) (j : Join h1 H0 h) {w c} (R : Runs M (enter M x0.1 (some 0) h (argL vs) []) w c) : P w := by
  rcases (module_sound a.vc (S := S.full M N) x0 lk len pre j R).events with ⟨x, l, h, s, W⟩ | ⟨r, h, p⟩
  · exact (cond_hist H N).2 _ _ _ _ W
  · exact H.post _ _ _ _ p
end
#print axioms loud
#print axioms auto_hist
end MIR.Calls
