-- SPDX-License-Identifier: Apache-2.0
/-
  Linking: modules verified separately are verified together.

    Part 1  a function is checked against its own code and the contracts of what it calls, nothing else
    Part 2  `link`: each function comes from the module in which it was verified; the annotations may
            differ from module to module, the contracts (pre, post, may it panic) are shared
    Part 3  the same for `Auto.lean`: `link_auto` gives the obligations of the linked module, so every
            theorem about verified modules applies to it.  A module may declare functions
            without verifying them (`AVCon`), like the declarations in a C header
    Part 4  `AVC.entry_into`, `AVC.loop_into`: reuse of a verified library, calls included, in a module with
            another specification, whose auxiliary values contain those of the library

  `condAt_leaf` in Auto.lean covered only functions that call nothing.
-/
import Auto
open FailKAT
namespace MIR.Calls
open MIR
set_option linter.unusedVariables false

/-! ## Part 1. What the conditions of a function depend on -/
/-- the functions that a body calls -/
def callees (P : Prog) : List String := P.filterMap fun b => match b.2 with | .call g .. => some g | _ => none
theorem mem_callees {P : Prog} {ss g as d ty l} {n : Nat} (h : P[n]? = some (ss, .call g as d ty l)) : g ∈ callees P :=
  List.mem_filterMap.2 ⟨_, List.mem_of_getElem? h, rfl⟩
/-- number of arguments of a function, or `none` if it is external -/
def sigOf (M : Module) (g : String) : Option Nat := (M.lookup g).map Fn.nargs
/-- `f` has the same code in both modules, and what it calls has the same signature.  The code of what it
    calls may differ, or be missing on one side: then the function is only declared there. -/
structure SameFn (M N : Module) (f : String) : Prop where
  code : M.lookup f = N.lookup f
  calls : ∀ fn, M.lookup f = some fn → ∀ g ∈ callees fn.body, sigOf M g = sigOf N g
theorem SameFn.symm {M N f} (h : SameFn M N f) : SameFn N M f :=
  ⟨h.code.symm, fun fn e g m => (h.calls fn (h.code.trans e) g m).symm⟩
theorem stepM_same {M N : Module} {t : Term} (h : ∀ g as d ty l, t = .call g as d ty l → sigOf M g = sigOf N g) (s) :
    stepM M s t = stepM N s t := by
  cases t with
  | call g as d ty l =>
    have := h g as d ty l rfl
    unfold sigOf at this
    simp only [stepM]
    cases e : M.lookup g <;> cases e' : N.lookup g <;> rw [e, e'] at this
    · cases this
    · cases this
    · simp only [Option.map_some, Option.some.injEq] at this; simp only [this]
  | _ => rfl
theorem SameFn.blk {M N f} (h : SameFn M N f) (l) : MIR.Calls.blk M f l = MIR.Calls.blk N f l := by
  unfold MIR.Calls.blk; rw [h.code]
theorem SameFn.step {M N f} (h : SameFn M N f) {l ss t} (e : MIR.Calls.blk M f l = some (ss, t)) (s) : stepM M s t = stepM N s t := by
  unfold MIR.Calls.blk at e
  cases lk : M.lookup f with
  | none => rw [lk] at e; cases e
  | some fn =>
    rw [lk] at e
    refine stepM_same (fun g as d ty l q => ?_) s
    subst q; exact h.calls fn lk g (mem_callees e)

/-! ## Part 2. Linking verified functions -/
/-- contracts with other annotations -/
@[reducible] def Spec.withJ (S : Spec) (J : (Σ f, S.G f) → Nat → Heap Val → Loc' → List Ev → Prop) : Spec := ⟨S.G, S.pre, S.post, S.mp, J⟩
/-- the verification conditions of the functions in `F` only; the others are declared, not verified -/
structure VCon (M : Module) (S : Spec) (F : String → Prop) : Prop where
  entry : ∀ (x : S.Inst) fn vs h w, F x.1 → M.lookup x.1 = some fn → vs.length = fn.nargs →
    S.pre x vs h w → S.J x 0 h (argL vs) w
  block : ∀ (x : S.Inst) fn l h s w, F x.1 → M.lookup x.1 = some fn → S.J x l h s w →
    match fn.body[l]? with | some b => wpB M S x b.1 b.2 h s w | none => False
theorem VC.on {M S} (vc : VC M S) (F) : VCon M S F := ⟨fun x fn vs h w _ => vc.entry x fn vs h w, fun x fn l h s w _ => vc.block x fn l h s w⟩
theorem VCon.all {M S} (vc : VCon M S fun _ => True) : VC M S := ⟨fun x fn vs h w => vc.entry x fn vs h w trivial, fun x fn l h s w => vc.block x fn l h s w trivial⟩
/-- a block's condition mentions the annotations of its own function only -/
theorem wpB_link {M N : Module} {S : Spec} {J J'} {x : S.Inst} {t : Term} (st : ∀ s, stepM M s t = stepM N s t)
    (hJ : ∀ l h s w, J x l h s w → J' x l h s w) : ∀ ss h s w, wpB N (S.withJ J) x ss t h s w → wpB M (S.withJ J') x ss t h s w
  | [], h, s, w, H => by
    unfold wpB at H ⊢
    rw [st]
    split at H <;> rename_i e <;> (try simp only [e])
    · exact hJ _ _ _ _ H
    · exact H
    · exact H
    · exact H
    · exact fun v n r => hJ _ _ _ _ (H v n r)
    · obtain ⟨γ, m, h1, h2, j, p, k⟩ := H
      exact ⟨γ, m, h1, h2, j, p, fun r a b c d e => hJ _ _ _ _ (k r a b c d e)⟩
  | i :: ss, h, s, w, H => by
    unfold wpB at H ⊢
    split at H <;> rename_i e <;> (try simp only [e])
    · exact wpB_link st hJ ss _ _ w H
    · exact H
/-- **Linking.**  Function `f` of `M` was verified in the module `Ms (home f)`, with annotations `J (home f)`.  All parts
    use the same contracts.  Then `M` meets its verification conditions, so `module_sound` applies to it. -/
theorem link {M : Module} {S : Spec} {ι : Type} (home : String → ι) (Ms : ι → Module)
    (J : ι → (Σ f, S.G f) → Nat → Heap Val → Loc' → List Ev → Prop)
    (vc : ∀ i, VCon (Ms i) (S.withJ (J i)) fun f => home f = i)
    (same : ∀ f fn, M.lookup f = some fn → SameFn M (Ms (home f)) f) : VC M (S.withJ fun x => J (home x.1) x) where
  entry x fn vs h w lk len pre := (vc (home x.1)).entry x fn vs h w rfl ((same _ _ lk).code ▸ lk) len pre
  block x fn l h s w lk hJ := by
    have sf := same _ _ lk
    have W := (vc (home x.1)).block x fn l h s w rfl (sf.code ▸ lk) hJ
    cases e : fn.body[l]? with
    | none => rw [e] at W; exact W
    | some b =>
      rw [e] at W
      obtain ⟨ss, t⟩ := b
      exact wpB_link (S := S) (J := J (home x.1)) (J' := fun y => J (home y.1) y) (x := x) (fun s => sf.step (l := l) (ss := ss) (by unfold blk; rw [lk]; exact e) s) (fun _ _ _ _ h => h) ss h s w W

/-! ## Part 3. Linking with computed conditions -/
/-- the obligations of the functions in `F` only -/
structure AVCon (M : Module) (S : ASpec) (N : Nat) (F : String → Prop) : Prop where
  entry : ∀ (x : Σ f, S.G f) fn vs h w, F x.1 → M.lookup x.1 = some fn → vs.length = fn.nargs →
    S.pre x vs h w → condAt M S x N 0 h (argL vs) w
  loops : ∀ (x : Σ f, S.G f) fn l I h s w, F x.1 → M.lookup x.1 = some fn → S.cut x l = some I → I h s w → body M S x N l h s w
theorem AVC.on {M S N} (a : AVC M S N) (F) : AVCon M S N F := ⟨fun x fn vs h w _ => a.entry x fn vs h w, fun x fn l I h s w _ _ => a.loops x l I h s w⟩

/-- The contracts of `S` are contained in those of `S'`, for the functions in `C`: `e` says which auxiliary value of `S'`
    stands for one of `S`. -/
structure Into (S S' : ASpec) (C : String → Prop) where
  e : ∀ g, S.G g → S'.G g
  pre : ∀ g γ vs h w, C g → (S'.pre ⟨g, e g γ⟩ vs h w ↔ S.pre ⟨g, γ⟩ vs h w)
  post : ∀ g γ r h w, C g → (S'.post ⟨g, e g γ⟩ r h w ↔ S.post ⟨g, γ⟩ r h w)
  mp : ∀ g γ, C g → (S'.mp ⟨g, e g γ⟩ ↔ S.mp ⟨g, γ⟩)
section
variable {M M' : Module} {S S' : ASpec} {C : String → Prop}
theorem wpK_into (i : Into S S' C) {f} {γ : S.G f} (cf : C f) {K K' : Nat → Cond} (hK : ∀ l h s w, K l h s w → K' l h s w) {t : Term}
    (st : ∀ s, stepM M' s t = stepM M s t) (ct : ∀ g as d ty l, t = .call g as d ty l → C g) :
    ∀ ss h s w, wpK M S ⟨f, γ⟩ K ss t h s w → wpK M' S' ⟨f, i.e f γ⟩ K' ss t h s w
  | [], h, s, w, H => by
    unfold wpK at H ⊢
    rw [st]
    split at H <;> rename_i q <;> (try simp only [q])
    · exact hK _ _ _ _ H
    · exact (i.post _ _ _ _ _ cf).2 H
    · exact (i.mp _ _ cf).2 H
    · exact H
    · exact fun v n r => hK _ _ _ _ (H v n r)
    · rename_i g vs d l
      have cg : C g := by
        cases t with
        | call g' as d' ty l' =>
          have : g' = g := by
            simp only [stepM] at q
            repeat' split at q
            all_goals first | (cases q; rfl) | cases q
          exact this ▸ ct _ _ _ _ _ rfl
        | _ => cases q
      obtain ⟨γ', m, h1, h2, j, p, k⟩ := H
      exact ⟨i.e g γ', fun a => (i.mp _ _ cf).2 (m ((i.mp _ _ cg).1 a)), h1, h2, j, (i.pre _ _ _ _ _ cg).2 p,
        fun r a b c d e => hK _ _ _ _ (k r a b c d ((i.post _ _ _ _ _ cg).1 e))⟩
  | a :: ss, h, s, w, H => by
    unfold wpK at H ⊢
    split at H <;> rename_i q <;> (try simp only [q])
    · exact wpK_into i cf hK st ct ss _ _ w H
    · exact H
/-- **The conditions computed for a function carry over** to any module in which it has the same code and calls functions with
    the same contracts, if its loop annotations are the same.  The fuel may grow. -/
theorem condAt_into (i : Into S S' C) {f} {γ : S.G f} (cf : C f) (sf : SameFn M M' f) (hc : ∀ l, S'.cut ⟨f, i.e f γ⟩ l = S.cut ⟨f, γ⟩ l)
    (cl : ∀ fn, M.lookup f = some fn → ∀ g ∈ callees fn.body, C g) : ∀ n m, n ≤ m → ∀ l h s w,
    (condAt M S ⟨f, γ⟩ n l h s w → condAt M' S' ⟨f, i.e f γ⟩ m l h s w) ∧ (body M S ⟨f, γ⟩ n l h s w → body M' S' ⟨f, i.e f γ⟩ m l h s w) := by
  have cnd : ∀ n m l h s w, (body M S ⟨f, γ⟩ n l h s w → body M' S' ⟨f, i.e f γ⟩ m l h s w) →
      condAt M S ⟨f, γ⟩ n l h s w → condAt M' S' ⟨f, i.e f γ⟩ m l h s w := by
    intro n m l h s w b H
    unfold condAt at H ⊢
    rw [hc]
    split at H <;> rename_i q <;> (try simp only [q])
    · exact H
    · exact b H
  intro n
  induction n with
  | zero =>
    intro m _ l h s w
    have b : body M S ⟨f, γ⟩ 0 l h s w → body M' S' ⟨f, i.e f γ⟩ m l h s w := fun H => by unfold body at H; exact H.elim
    exact ⟨cnd _ _ _ _ _ _ b, b⟩
  | succ n ih =>
    intro m hm l h s w
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have b : body M S ⟨f, γ⟩ (n + 1) l h s w → body M' S' ⟨f, i.e f γ⟩ (m + 1) l h s w := fun H => by
      unfold body at H ⊢
      have e : blk M' f l = blk M f l := (sf.blk l).symm
      dsimp only at H ⊢
      rw [e]
      split at H <;> rename_i q <;> (try simp only [q])
      · rename_i b
        obtain ⟨ss, t⟩ := b
        refine wpK_into i cf (fun l h s w => (ih m (by omega) l h s w).1) (fun s => (sf.step q s).symm) (fun g as d ty l' q' => ?_) ss h s w H
        subst q'
        unfold blk at q
        cases lk : M.lookup f with
        | none => rw [lk] at q; cases q
        | some fn => rw [lk] at q; exact cl fn lk g (mem_callees q)
      · exact H
    exact ⟨cnd _ _ _ _ _ _ b, b⟩

/-- the same contracts, with loop annotations only for functions that are in `M` -/
@[reducible] def _root_.MIR.Calls.ASpec.only (M : Module) (S : ASpec) : ASpec :=
  { S with cut := fun x l => match M.lookup x.1 with | some _ => S.cut x l | none => none }
theorem only_cut {x : Σ f, S.G f} {fn} (lk : M.lookup x.1 = some fn) (l) : (S.only M).cut x l = S.cut x l := by
  show (match M.lookup x.1 with | some _ => S.cut x l | none => none) = _
  rw [lk]
def Into.only (M : Module) (S : ASpec) : Into S (S.only M) fun _ => True :=
  ⟨fun _ γ => γ, fun _ _ _ _ _ _ => .rfl, fun _ _ _ _ _ _ => .rfl, fun _ _ _ => .rfl⟩
/-- **Linking with computed conditions.**  The parts may be verified with different fuel; the result is the obligations of
    the linked module, for the same contracts. -/
theorem link_auto {N : Nat} {ι : Type} (home : String → ι) (Ms : ι → Module) (Ns : ι → Nat) (le : ∀ i, Ns i ≤ N)
    (a : ∀ i, AVCon (Ms i) S (Ns i) fun f => home f = i)
    (same : ∀ f fn, M.lookup f = some fn → SameFn M (Ms (home f)) f) : AVC M (S.only M) N where
  entry x fn vs h w lk len pre :=
    (condAt_into (Into.only M S) trivial (same _ _ lk).symm (only_cut lk) (fun _ _ _ _ => trivial) _ _ (le _) 0 h _ w).1
      ((a (home x.1)).entry x fn vs h w rfl ((same _ _ lk).code ▸ lk) len pre)
  loops x l I h s w c H := by
    cases lk : M.lookup x.1 with
    | none => unfold ASpec.only at c; dsimp only at c; rw [lk] at c; cases c
    | some fn =>
      rw [only_cut (S := S) lk] at c
      exact (condAt_into (Into.only M S) trivial (same _ _ lk).symm (only_cut lk) (fun _ _ _ _ => trivial) _ _ (le _) l h s w).2
        ((a (home x.1)).loops x fn l I h s w rfl ((same _ _ lk).code ▸ lk) c H)

/-! ## Part 4. Reusing a verified library under another specification -/
/-- the functions in `C` have the same code in both modules and call only functions in `C` -/
structure Lib (M M' : Module) (C : String → Prop) : Prop where
  code : ∀ f, C f → M.lookup f = M'.lookup f
  closed : ∀ f fn, C f → M.lookup f = some fn → ∀ g ∈ callees fn.body, C g
theorem Lib.same (h : Lib M M' C) {f} (c : C f) : SameFn M M' f :=
  ⟨h.code f c, fun fn e g m => congrArg (Option.map Fn.nargs) (h.code g (h.closed f fn c e g m))⟩
/-- **Reuse**: the obligation at the entry of a library function -/
theorem AVC.entry_into {n N} (a : AVC M S n) (i : Into S S' C) (L : Lib M M' C) (le : n ≤ N) {f} (c : C f) {γ : S.G f} {fn vs h w}
    (hc : ∀ l, S'.cut ⟨f, i.e f γ⟩ l = S.cut ⟨f, γ⟩ l) (lk : M'.lookup f = some fn) (len : vs.length = fn.nargs) (pre : S'.pre ⟨f, i.e f γ⟩ vs h w) :
    condAt M' S' ⟨f, i.e f γ⟩ N 0 h (argL vs) w :=
  (condAt_into i c (L.same c) hc (fun fn e => L.closed f fn c e) n N le 0 h _ w).1
    (a.entry ⟨f, γ⟩ fn vs h w ((L.code f c).trans lk) len ((i.pre _ _ _ _ _ c).1 pre))
/-- ... and at its annotated loops -/
theorem AVC.loop_into {n N} (a : AVC M S n) (i : Into S S' C) (L : Lib M M' C) (le : n ≤ N) {f} (c : C f) {γ : S.G f} {l I h s w}
    (hc : ∀ l, S'.cut ⟨f, i.e f γ⟩ l = S.cut ⟨f, γ⟩ l) (e : S'.cut ⟨f, i.e f γ⟩ l = some I) (H : I h s w) : body M' S' ⟨f, i.e f γ⟩ N l h s w :=
  (condAt_into i c (L.same c) hc (fun fn e => L.closed f fn c e) n N le l h s w).2
    (a.loops ⟨f, γ⟩ l I h s w ((hc l).symm.trans e) H)
end

#print axioms link
#print axioms link_auto
#print axioms condAt_into
#print axioms AVC.entry_into
#print axioms AVC.loop_into
end MIR.Calls
