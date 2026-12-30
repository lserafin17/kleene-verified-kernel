-- SPDX-License-Identifier: Apache-2.0
/-
  A rule of consequence for contracts, and linking through it.

  `Link.lean` links modules that were verified against literally the same contracts.  Here every module may have its own.  What a
  caller assumes of a function only has to follow from what was proved of it, on a part of the memory that the caller hands over:

    Part 1  `Subsumes S S' g`: the contracts of `g` in `S` serve every caller that relies on those in `S'`.
            `subsumes_iff`: this is exactly what callers need, no more
    Part 2  the conditions of a function carry over if what it calls gets better contracts
    Part 3  `link_sub`: each function keeps the contract of the module in which it was verified; callers may have assumed less.
            The result is the ordinary obligation `AVC`, so every theorem about verified modules applies
    Part 4  the same for total correctness: `link_total`
    Part 5  using a verified function by a weaker contract: `sub_sound`, `sub_total`
    Part 6  code and signatures compared by one computed check, and the list of what is left to show: `link_check`

  Examples, with a client verified for every implementation of an interface, are in SubsumeExamples.lean.
-/
import Total
open FailKAT
namespace MIR.Calls
open MIR
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-! ## Part 1. The rule -/
/-- What a call of `g` needs, and gives.  `P` says whether the caller may panic.  `CallOK` in Auto.lean is this for `P := S.mp x`. -/
def UseOK (S : ASpec) (g : String) (P : Prop) (vs : List Val) (h : Heap Val) (w : List Ev) (Q : Val → Heap Val → List Ev → Prop) : Prop :=
  ∃ γ : S.G g, (S.mp ⟨g, γ⟩ → P) ∧ ∃ h1 h2, Join h1 h2 h ∧ S.pre ⟨g, γ⟩ vs h1 w ∧
    ∀ r h1' h' w', Join h1' h2 h' → S.post ⟨g, γ⟩ r h1' w' → Q r h' w'
theorem callOK_use {S : ASpec} {x : Σ f, S.G f} {g vs h w Q} : CallOK S x g vs h w Q ↔ UseOK S g (S.mp x) vs h w Q := .rfl
/-- **The contracts of `g` in `S` are at least as strong as those in `S'`.**  Wherever the precondition of `S'` holds, some contract of
    `S` applies to a part of the memory, and its postcondition, with the rest as it was, gives that of `S'`. -/
def Subsumes (S S' : ASpec) (g : String) : Prop :=
  ∀ (γ' : S'.G g) vs h w, S'.pre ⟨g, γ'⟩ vs h w → UseOK S g (S'.mp ⟨g, γ'⟩) vs h w (S'.post ⟨g, γ'⟩)
theorem UseOK.mono {S : ASpec} {g} {P P' : Prop} {vs h w} {Q Q' : Val → Heap Val → List Ev → Prop} (hP : P → P')
    (hQ : ∀ r h w, Q r h w → Q' r h w) : UseOK S g P vs h w Q → UseOK S g P' vs h w Q'
  | ⟨γ, m, h1, h2, j, p, c⟩ => ⟨γ, fun a => hP (m a), h1, h2, j, p, fun r a b d e f => hQ _ _ _ (c r a b d e f)⟩
/-- the caller keeps some memory back, and it is still there afterwards -/
theorem UseOK.frame {S : ASpec} {g P vs h1 h2 h w Q} (u : UseOK S g P vs h1 w Q) (j : Join h1 h2 h) :
    UseOK S g P vs h w fun r h' w' => ∃ h1', Join h1' h2 h' ∧ Q r h1' w' := by
  obtain ⟨γ, m, a, b, ja, p, c⟩ := u
  obtain ⟨z, z1, z2⟩ := ja.assoc j
  refine ⟨γ, m, a, z, z2, p, fun r a' h' w' j' po => ?_⟩
  obtain ⟨y, y1, y2⟩ := Join.assoc z1.comm j'.comm
  exact ⟨y, y2.comm, c r a' y w' y1.comm po⟩
theorem Subsumes.use {S S' : ASpec} {g} (s : Subsumes S S' g) {P vs h w Q} : UseOK S' g P vs h w Q → UseOK S g P vs h w Q
  | ⟨γ, m, h1, h2, j, p, c⟩ => ((s γ vs h1 w p).frame j).mono m fun r h' w' ⟨h1', j', q⟩ => c r h1' h' w' j' q
theorem Join.none_right (h : Heap Val) : Join h (fun _ => none) h := Join.empty h
/-- **The rule is as general as it can be**: the contracts of `S` serve every use of those of `S'` exactly if `Subsumes` holds. -/
theorem subsumes_iff {S S' : ASpec} {g} :
    Subsumes S S' g ↔ ∀ P vs h w Q, UseOK S' g P vs h w Q → UseOK S g P vs h w Q :=
  ⟨fun s _ _ _ _ _ => s.use, fun H γ vs h w p => H _ _ _ _ _ ⟨γ, id, h, _, Join.none_right h, p, fun r a b c j q => by
    have : b = a := (j.empty_eq); subst this; exact q⟩⟩
theorem Subsumes.refl (S : ASpec) (g) : Subsumes S S g := subsumes_iff.2 fun _ _ _ _ _ => id
theorem Subsumes.trans {S S' S'' : ASpec} {g} (a : Subsumes S S' g) (b : Subsumes S' S'' g) : Subsumes S S'' g :=
  subsumes_iff.2 fun _ _ _ _ _ u => a.use (b.use u)
/-- to show it: name the contract and the part `k` of the memory that it is about -/
theorem Subsumes.intro {S S' : ASpec} {g} (H : ∀ (γ' : S'.G g) vs h w, S'.pre ⟨g, γ'⟩ vs h w →
    ∃ (γ : S.G g) (k : Heap Val), S.pre ⟨g, γ⟩ vs k w ∧ Sub k h ∧ (S.mp ⟨g, γ⟩ → S'.mp ⟨g, γ'⟩) ∧
      ∀ r k' w', S.post ⟨g, γ⟩ r k' w' → S'.post ⟨g, γ'⟩ r (hu k' (hdiff h k)) w') : Subsumes S S' g := fun γ' vs h w p => by
  obtain ⟨γ, k, a, b, m, c⟩ := H γ' vs h w p
  exact ⟨γ, m, k, _, Join.of_sub b, a, fun r k' h' w' j q => by rw [Join.eq_hu j]; exact c r k' w' q⟩
/-- the plain rule of consequence, without a change of memory -/
theorem Subsumes.plain {S S' : ASpec} {g} (H : ∀ (γ' : S'.G g) vs h w, S'.pre ⟨g, γ'⟩ vs h w →
    ∃ γ : S.G g, S.pre ⟨g, γ⟩ vs h w ∧ (S.mp ⟨g, γ⟩ → S'.mp ⟨g, γ'⟩) ∧ ∀ r h' w', S.post ⟨g, γ⟩ r h' w' → S'.post ⟨g, γ'⟩ r h' w') :
    Subsumes S S' g := fun γ' vs h w p => by
  obtain ⟨γ, a, m, c⟩ := H γ' vs h w p
  exact ⟨γ, m, h, _, Join.none_right h, a, fun r a b w' j q => by
    have : b = a := j.empty_eq; subst this; exact c r b w' q⟩
/-- the embeddings of Link.lean are a special case -/
theorem Into.subsumes {S S' : ASpec} {C : String → Prop} (i : Into S S' C) {g} (c : C g) : Subsumes S' S g :=
  .plain fun γ vs h w p => ⟨i.e g γ, (i.pre _ _ _ _ _ c).2 p, (i.mp _ _ c).1, fun r h' w' => (i.post _ _ _ _ _ c).1⟩

/-! ## Part 2. Better contracts for what a function calls -/
/-- what the function promises itself may get weaker -/
structure Promises (S T : ASpec) (f : String) (γ : S.G f) (δ : T.G f) : Prop where
  post : ∀ r h w, S.post ⟨f, γ⟩ r h w → T.post ⟨f, δ⟩ r h w
  mp : S.mp ⟨f, γ⟩ → T.mp ⟨f, δ⟩
theorem stepM_isCall {M : Module} {s : Loc'} {t : Term} {g vs d l} (q : stepM M s t = .call g vs d l) :
    ∃ as ty, t = .call g as d ty l ∧ (M.lookup g).isSome := by
  cases t with
  | call g' as d' ty l' =>
    simp only [stepM] at q
    split at q <;> rename_i lk
    · split at q
      · split at q
        · cases q; exact ⟨_, _, rfl, by rw [lk]; rfl⟩
        · cases q
      · cases q
    · cases q
  | _ => cases q
section
variable {M M' : Module} {S T : ASpec}
theorem wpK_sub {f} {γ : S.G f} {δ : T.G f} (o : Promises S T f γ δ) {K K' : Nat → Cond} (hK : ∀ l h s w, K l h s w → K' l h s w) {t : Term}
    (st : ∀ s, stepM M' s t = stepM M s t) (ct : ∀ g as d ty l, t = .call g as d ty l → (M.lookup g).isSome → Subsumes T S g) :
    ∀ ss h s w, wpK M S ⟨f, γ⟩ K ss t h s w → wpK M' T ⟨f, δ⟩ K' ss t h s w
  | [], h, s, w, H => by
    unfold wpK at H ⊢
    rw [st]
    split at H <;> rename_i q <;> (try simp only [q])
    · exact hK _ _ _ _ H
    · exact o.post _ _ _ H
    · exact o.mp H
    · exact H
    · exact fun v n r => hK _ _ _ _ (H v n r)
    · obtain ⟨as, ty, e, i⟩ := stepM_isCall q
      exact callOK_use.2 ((ct _ _ _ _ _ e i).use ((callOK_use.1 H).mono o.mp fun _ _ _ k => hK _ _ _ _ k))
  | a :: ss, h, s, w, H => by
    unfold wpK at H ⊢
    split at H <;> rename_i q <;> (try simp only [q])
    · exact wpK_sub o hK st ct ss _ _ w H
    · exact H
/-- **The conditions computed for a function carry over** to a module in which it has the same code, and what it calls has
    contracts that are at least as strong. -/
theorem condAt_sub {f} {γ : S.G f} {δ : T.G f} (o : Promises S T f γ δ) (sf : SameFn M M' f) (hc : ∀ l, T.cut ⟨f, δ⟩ l = S.cut ⟨f, γ⟩ l)
    (cl : ∀ fn, M.lookup f = some fn → ∀ g ∈ callees fn.body, (M.lookup g).isSome → Subsumes T S g) : ∀ n m, n ≤ m → ∀ l h s w,
    (condAt M S ⟨f, γ⟩ n l h s w → condAt M' T ⟨f, δ⟩ m l h s w) ∧ (body M S ⟨f, γ⟩ n l h s w → body M' T ⟨f, δ⟩ m l h s w) := by
  have cnd : ∀ n m l h s w, (body M S ⟨f, γ⟩ n l h s w → body M' T ⟨f, δ⟩ m l h s w) →
      condAt M S ⟨f, γ⟩ n l h s w → condAt M' T ⟨f, δ⟩ m l h s w := by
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
    have b : body M S ⟨f, γ⟩ 0 l h s w → body M' T ⟨f, δ⟩ m l h s w := fun H => by unfold body at H; exact H.elim
    exact ⟨cnd _ _ _ _ _ _ b, b⟩
  | succ n ih =>
    intro m hm l h s w
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have b : body M S ⟨f, γ⟩ (n + 1) l h s w → body M' T ⟨f, δ⟩ (m + 1) l h s w := fun H => by
      unfold body at H ⊢
      have e : blk M' f l = blk M f l := (sf.blk l).symm
      dsimp only at H ⊢
      rw [e]
      split at H <;> rename_i q <;> (try simp only [q])
      · rename_i b
        obtain ⟨ss, t⟩ := b
        refine wpK_sub o (fun l h s w => (ih m (by omega) l h s w).1) (fun s => (sf.step q s).symm) (fun g as d ty l' q' => ?_) ss h s w H
        subst q'
        unfold blk at q
        cases lk : M.lookup f with
        | none => rw [lk] at q; cases q
        | some fn => rw [lk] at q; exact cl fn lk g (mem_callees q)
      · exact H
    exact ⟨cnd _ _ _ _ _ _ b, b⟩
end

/-! ## Part 3. Linking modules that have different contracts -/
/-- every function with the contracts of its home -/
@[reducible] def glue {ι : Type} (home : String → ι) (Ss : ι → ASpec) : ASpec where
  G f := (Ss (home f)).G f
  pre x := (Ss (home x.1)).pre ⟨x.1, x.2⟩
  post x := (Ss (home x.1)).post ⟨x.1, x.2⟩
  mp x := (Ss (home x.1)).mp ⟨x.1, x.2⟩
  cut x := (Ss (home x.1)).cut ⟨x.1, x.2⟩
/-- **What is assumed of `g` where `f` was verified follows from what was proved of `g`**, for all calls from one home to another -/
def Imports {ι : Type} (M : Module) (home : String → ι) (Ss : ι → ASpec) : Prop :=
  ∀ f fn, M.lookup f = some fn → ∀ g ∈ callees fn.body, (M.lookup g).isSome → home g ≠ home f → Subsumes (Ss (home g)) (Ss (home f)) g
section
variable {M : Module} {ι : Type} {home : String → ι} {Ss : ι → ASpec} {Ms : ι → Module}
/-- the calls of `f` in its home, seen from the linked module -/
theorem Imports.at (im : Imports M home Ss) (same : ∀ f fn, M.lookup f = some fn → SameFn M (Ms (home f)) f) {f fn} (lk : M.lookup f = some fn) :
    ∀ fn', (Ms (home f)).lookup f = some fn' → ∀ g ∈ callees fn'.body, ((Ms (home f)).lookup g).isSome → Subsumes (glue home Ss) (Ss (home f)) g := by
  intro fn' lk' g m i
  have sf := same f fn lk
  have : fn' = fn := by rw [← sf.code, lk] at lk'; exact (Option.some.inj lk').symm
  subst this
  have i' : (M.lookup g).isSome := by
    have := sf.calls _ lk g m
    unfold sigOf at this
    cases q : M.lookup g with
    | some _ => rfl
    | none => rw [q] at this; cases q' : (Ms (home f)).lookup g with
              | none => rw [q'] at i; cases i
              | some _ => rw [q'] at this; cases this
  show Subsumes (Ss (home g)) (Ss (home f)) g
  exact Classical.byCases (fun e : home g = home f => e ▸ Subsumes.refl _ _) fun e => im f _ lk g m i' e
/-- **Linking with different contracts.**  Function `f` was verified in the module `Ms (home f)` against `Ss (home f)`, where the other
    functions may be missing, or declared with weaker contracts.  The result is the obligations of the linked module, in which every
    function has its own, strongest contract. -/
theorem link_sub {N : Nat} (Ns : ι → Nat) (le : ∀ i, Ns i ≤ N) (a : ∀ i, AVCon (Ms i) (Ss i) (Ns i) fun f => home f = i)
    (same : ∀ f fn, M.lookup f = some fn → SameFn M (Ms (home f)) f) (im : Imports M home Ss) : AVC M ((glue home Ss).only M) N where
  entry x fn vs h w lk len pre := by
    obtain ⟨f, γ⟩ := x
    exact (condAt_sub (S := Ss (home f)) (T := (glue home Ss).only M) (γ := γ) (δ := γ) ⟨fun _ _ _ p => p, fun p => p⟩ (same _ _ lk).symm
      (only_cut (S := glue home Ss) (x := ⟨f, γ⟩) lk) (im.at same lk) _ _ (le _) 0 h _ w).1
      ((a (home f)).entry ⟨f, γ⟩ fn vs h w rfl ((same _ _ lk).code ▸ lk) len pre)
  loops x l I h s w c H := by
    obtain ⟨f, γ⟩ := x
    cases lk : M.lookup f with
    | none => unfold ASpec.only at c; dsimp only at c; rw [lk] at c; cases c
    | some fn =>
      rw [only_cut (S := glue home Ss) (x := ⟨f, γ⟩) lk] at c
      exact (condAt_sub (S := Ss (home f)) (T := (glue home Ss).only M) (γ := γ) (δ := γ) ⟨fun _ _ _ p => p, fun p => p⟩ (same _ _ lk).symm
        (only_cut (S := glue home Ss) (x := ⟨f, γ⟩) lk) (im.at same lk) _ _ (le _) l h s w).2
        ((a (home f)).loops ⟨f, γ⟩ fn l I h s w rfl ((same _ _ lk).code ▸ lk) c H)

/-! ## Part 4. Total correctness -/
/-- at the annotated blocks of the functions in `F`, a number gets smaller (as `TVC.dec`) -/
def DecOn (M : Module) (S : ASpec) (N : Nat) (F : String → Prop) (μ : (Σ f, S.G f) → Nat → Heap Val → Loc' → Nat) : Prop :=
  ∀ (x : Σ f, S.G f) fn l I h s w, F x.1 → M.lookup x.1 = some fn → S.cut x l = some I → I h s w →
    body M (S.below μ (μ x l h s)) x N l h s w
/-- a module without annotated loops, as far as `F` is concerned -/
theorem DecOn.none {M S N F μ} (c : ∀ (x : Σ f, S.G f) l, F x.1 → S.cut x l = none) : DecOn M S N F μ :=
  fun x fn l I h s w hf _ e _ => by rw [c x l hf] at e; cases e
theorem TVC.dec_on {M S N rank μ} (T : TVC M S N rank μ) (F) : DecOn M S N F μ := fun x fn l I h s w _ _ => T.dec x l I h s w
/-- **Linking keeps total correctness.**  Each module has its own numbers for its loops; only the ranks of the functions are about the
    whole program, since recursion can arise by linking. -/
theorem link_total {N : Nat} (Ns : ι → Nat) (le : ∀ i, Ns i ≤ N) (a : ∀ i, AVCon (Ms i) (Ss i) (Ns i) fun f => home f = i)
    (μ : ∀ i, (Σ f, (Ss i).G f) → Nat → Heap Val → Loc' → Nat) (d : ∀ i, DecOn (Ms i) (Ss i) (Ns i) (fun f => home f = i) (μ i))
    (same : ∀ f fn, M.lookup f = some fn → SameFn M (Ms (home f)) f) (im : Imports M home Ss)
    {rank : String → Nat} (down : ∀ f fn, M.lookup f = some fn → ∀ g ∈ callees fn.body, (M.lookup g).isSome → rank g < rank f) :
    TVC M ((glue home Ss).only M) N rank fun x => μ (home x.1) ⟨x.1, x.2⟩ where
  avc := link_sub Ns le a same im
  down := down
  dec x l I h s w c H := by
    obtain ⟨f, γ⟩ := x
    cases lk : M.lookup f with
    | none => unfold ASpec.only at c; dsimp only at c; rw [lk] at c; cases c
    | some fn =>
      have oc := only_cut (S := glue home Ss) (x := ⟨f, γ⟩) lk
      rw [oc] at c
      refine (condAt_sub (S := (Ss (home f)).below (μ (home f)) (μ (home f) ⟨f, γ⟩ l h s))
        (T := ((glue home Ss).only M).below (fun x => μ (home x.1) ⟨x.1, x.2⟩) (μ (home f) ⟨f, γ⟩ l h s))
        (γ := γ) (δ := γ) ⟨fun _ _ _ p => p, fun p => p⟩ (same _ _ lk).symm (fun l' => ?_) (im.at same lk) _ _ (le _) l h s w).2
        (d (home f) ⟨f, γ⟩ fn l I h s w rfl ((same _ _ lk).code ▸ lk) c H)
      show Option.map _ (((glue home Ss).only M).cut ⟨f, γ⟩ l') = Option.map _ _
      rw [oc]
end

/-! ## Part 5. Using a verified function by a weaker contract -/
section
variable {M : Module} {S S' : ASpec} {N : Nat}
/-- as `auto_sound`, for a contract that follows from the verified one -/
theorem sub_sound (a : AVC M S N) {g} (s : Subsumes S S' g) (γ : S'.G g) {fn vs h1 H0 h} (lk : M.lookup g = some fn)
    (len : vs.length = fn.nargs) (pre : S'.pre ⟨g, γ⟩ vs h1 []) (j : Join h1 H0 h)
    {w c} (H : Runs M (enter M g (some 0) h (argL vs) []) w c) :
    c ≠ .ub ∧ (c = .panic → S'.mp ⟨g, γ⟩) ∧ ∀ h' s', c = .done h' s' → ∃ h1', Join h1' H0 h' ∧ S'.post ⟨g, γ⟩ (s' 0) h1' w := by
  obtain ⟨δ, m, k1, k2, i, p, q⟩ := (s γ vs h1 [] pre).frame j
  obtain ⟨u, pn, po⟩ := auto_sound a ⟨g, δ⟩ lk len p i H
  refine ⟨u, fun e => m (pn e), fun h' s' e => ?_⟩
  obtain ⟨h1', j', r⟩ := po h' s' e
  exact q _ _ _ _ j' r
/-- as `total_sound` -/
theorem sub_total {rank μ} (T : TVC M S N rank μ) {g} (s : Subsumes S S' g) (γ : S'.G g) {fn vs h1 H0 h} (lk : M.lookup g = some fn)
    (len : vs.length = fn.nargs) (pre : S'.pre ⟨g, γ⟩ vs h1 []) (j : Join h1 H0 h) :
    Halts M (enter M g (some 0) h (argL vs) []) ∧ ∃ w c, Runs M (enter M g (some 0) h (argL vs) []) w c ∧
      (c = .panic ∧ S'.mp ⟨g, γ⟩ ∨ ∃ h' s' h1', c = .done h' s' ∧ Join h1' H0 h' ∧ S'.post ⟨g, γ⟩ (s' 0) h1' w) := by
  obtain ⟨δ, m, k1, k2, i, p, q⟩ := (s γ vs h1 [] pre).frame j
  obtain ⟨H, w, c, r, e⟩ := total_sound T ⟨g, δ⟩ lk len p i
  refine ⟨H, w, c, r, ?_⟩
  rcases e with ⟨e, x⟩ | ⟨h', s', h1', e, j', x⟩
  · exact .inl ⟨e, m x⟩
  · obtain ⟨h2, j2, y⟩ := q _ _ _ _ j' x; exact .inr ⟨h', s', h2, e, j2, y⟩
end

/-! ## Part 6. One computed check -/
deriving instance DecidableEq for Opnd, Rv, Stmt, Term
deriving instance DecidableEq for Fn
/-- every function has the code that was verified at its home, and what it calls has as many arguments there -/
def sameCode {ι : Type} (M : Module) (home : String → ι) (Ms : ι → Module) : Bool :=
  M.all fun p => match M.lookup p.1 with
    | none => true
    | some fn => decide ((Ms (home p.1)).lookup p.1 = some fn) && (callees fn.body).all fun g => decide (sigOf M g = sigOf (Ms (home p.1)) g)
theorem sameCode_ok {ι : Type} {M : Module} {home : String → ι} {Ms : ι → Module} (h : sameCode M home Ms = true) :
    ∀ f fn, M.lookup f = some fn → SameFn M (Ms (home f)) f := by
  intro f fn lk
  have := List.all_eq_true.1 h _ (lookup_mem lk)
  dsimp only at this
  rw [lk] at this
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at this
  exact ⟨lk.trans this.1.symm, fun fn' e g m => by rw [lk] at e; cases e; exact this.2 g m⟩
/-- the calls from one home to another: caller and callee.  For each of them the contracts have to be compared. -/
def crossing {ι : Type} [DecidableEq ι] (M : Module) (home : String → ι) : List (String × String) :=
  (M.flatMap fun p => match M.lookup p.1 with
    | none => []
    | some fn => ((callees fn.body).filter fun g => (M.lookup g).isSome && !decide (home g = home p.1)).map fun g => (p.1, g)).eraseDups
theorem crossing_imports {ι : Type} [DecidableEq ι] {M : Module} {home : String → ι} {Ss : ι → ASpec}
    (h : ∀ p ∈ crossing M home, Subsumes (Ss (home p.2)) (Ss (home p.1)) p.2) : Imports M home Ss := fun f fn lk g m i ne => by
  refine h (f, g) (List.mem_eraseDups.2 (List.mem_flatMap.2 ⟨_, lookup_mem lk, ?_⟩))
  dsimp only
  rw [lk]
  exact List.mem_map.2 ⟨g, List.mem_filter.2 ⟨m, by simp [i, ne]⟩, rfl⟩
/-- the functions that are called have a lower rank -/
def ranked (M : Module) (rank : String → Nat) : Bool :=
  M.all fun p => match M.lookup p.1 with
    | none => true
    | some fn => (callees fn.body).all fun g => !(M.lookup g).isSome || decide (rank g < rank p.1)
theorem ranked_down {M : Module} {rank} (h : ranked M rank = true) :
    ∀ f fn, M.lookup f = some fn → ∀ g ∈ callees fn.body, (M.lookup g).isSome → rank g < rank f := fun f fn lk g m i => by
  have := List.all_eq_true.1 h _ (lookup_mem lk)
  dsimp only at this
  rw [lk] at this
  have := List.all_eq_true.1 this g m
  rw [i] at this
  simpa using this
section
variable {M : Module} {ι : Type} [DecidableEq ι] {home : String → ι} {Ss : ι → ASpec} {Ms : ι → Module} {N : Nat}
/-- **Linking, with everything about code computed.** -/
theorem link_check (Ns : ι → Nat) (le : ∀ i, Ns i ≤ N) (a : ∀ i, AVCon (Ms i) (Ss i) (Ns i) fun f => home f = i)
    (ok : sameCode M home Ms = true) (sub : ∀ p ∈ crossing M home, Subsumes (Ss (home p.2)) (Ss (home p.1)) p.2) :
    AVC M ((glue home Ss).only M) N := link_sub Ns le a (sameCode_ok ok) (crossing_imports sub)
theorem link_check_total (Ns : ι → Nat) (le : ∀ i, Ns i ≤ N) (a : ∀ i, AVCon (Ms i) (Ss i) (Ns i) fun f => home f = i)
    (μ : ∀ i, (Σ f, (Ss i).G f) → Nat → Heap Val → Loc' → Nat) (d : ∀ i, DecOn (Ms i) (Ss i) (Ns i) (fun f => home f = i) (μ i))
    (ok : sameCode M home Ms = true) (sub : ∀ p ∈ crossing M home, Subsumes (Ss (home p.2)) (Ss (home p.1)) p.2)
    {rank : String → Nat} (rk : ranked M rank = true) :
    TVC M ((glue home Ss).only M) N rank fun x => μ (home x.1) ⟨x.1, x.2⟩ :=
  link_total Ns le a μ d (sameCode_ok ok) (crossing_imports sub) (ranked_down rk)
end

#print axioms subsumes_iff
#print axioms condAt_sub
#print axioms link_sub
#print axioms link_total
#print axioms sub_sound
#print axioms sub_total
#print axioms link_check
#print axioms link_check_total
end MIR.Calls
