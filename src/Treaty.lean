-- SPDX-License-Identifier: Apache-2.0
/-
  The rule for programs that work together, **on the machine of calls**: one proof for each compiled program, and strangers among them.

  This is `Pact.lean` once more, one level higher.  There a process has registers and memory, here it is the list of the calls that it has made (`Mixed.lean`), so what has to be proved of a program is about its protocol, and not about its instructions.  A `Treaty` says what the programs agree on: an invariant for each process, which speaks of this process only and of a ghost state; how each of them may change the ghost state; and what a message and a new process mean there.
  Whoever sends a message has no choice but to send it as itself: in `Treaty.mail p q` the sender `p` is a number that the kernel has noted, and that the receiver can ask for.
  The rule (`Treaty.holds`) follows from the same law of KAT as `Pact.holds` (`interference` in `Rely.lean`), and nothing is lost by it (`Treaty.complete`).

  Main theorems: `Treaty.holds`, `Treaty.complete`.  An example: `Guard.lean`.
-/
import Mixed
set_option linter.unusedVariables false
set_option autoImplicit false
namespace Many.Mixed
open FailKAT (Rel RTC relKAT J)
open Many.Library (Call)
open Many.Pact (each_iff sum_iff procs)

/-! ## The treaty -/
/-- **What the programs agree on**, with the ghost state `Γ`, which no program has, but the proofs -/
structure Treaty (Γ : Type) where
  /-- what is true of the process `q`, or of its absence: its **own** invariant -/
  inv : Nat → Γ → Option Who → Prop
  /-- what has been read and written so far -/
  wire : Γ → List Nat → List Nat → Prop
  /-- how the process `q` may change the ghost state -/
  may : Nat → Γ → Γ → Prop
  /-- ... when its message, the word `w`, arrives at another one -/
  mail : Nat → Nat → Γ → Γ → Nat → Prop
  /-- ... when it starts another one -/
  birth : Nat → Nat → Γ → Γ → Who → Prop
/-- only the numbers below `n` are used; in the kernel `n` is 16 -/
def Town.Few (n : Nat) (C : Town) : Prop := ∀ q, n ≤ q → C q = none
/-- **What has to be proved of the process `q`**, whatever it is: its own steps, and what others may do to it.  Of the others only their invariants are known -/
structure Treaty.Keeps {Γ : Type} (P : Treaty Γ) (kn : Nat → Bool) (Poss : Nat → List Call → Prop) (n q : Nat) : Prop where
  /-- its own steps -/
  own : ∀ {γ I O C V i o V'}, P.wire γ I O → P.inv q γ (some V) → C.Few n → (∀ x, x < n → P.inv x γ (C x)) → Own Poss C q V i o V' → ∃ γ', P.wire γ' (I ++ i) (O ++ o) ∧ P.may q γ γ' ∧ P.inv q γ' V'
  /-- its message arrives -/
  sends : ∀ {γ I O V x Y w V'}, P.wire γ I O → P.inv q γ (some V) → x ≠ q → x < n → P.inv x γ (some (.known Y)) → Y.box = .open_ → ¬ Y.bars q → Mails Poss V x w V' → ∃ γ', P.wire γ' I O ∧ P.mail q x γ γ' w ∧ P.inv q γ' V'
  /-- it starts a process -/
  starts : ∀ {γ I O V i Z V'}, P.wire γ I O → P.inv q γ (some V) → i < 16 → i ≠ q → P.inv i γ none → Bears kn Poss V i V' Z → ∃ γ', P.wire γ' I O ∧ P.birth q i γ γ' Z ∧ P.inv q γ' V'
  /-- a message comes in from `p`, which may use its window -/
  receives : ∀ {p γ γ' w Y}, p ≠ q → p < n → P.mail p q γ γ' w → P.inv q γ (some (.known Y)) → Y.box = .open_ → ¬ Y.bars p → P.inv q γ' (some (.known (Y.gets p w)))
  /-- it is started by `p` -/
  begins : ∀ {p γ γ' Z}, p ≠ q → p < n → P.birth p q γ γ' Z → P.inv q γ none → P.inv q γ' (some Z)
  /-- **the others do something**: that doesn't touch what is true of `q` -/
  rests : ∀ {p γ γ' o}, p ≠ q → p < n → (P.may p γ γ' ∨ (∃ x w, x ≠ q ∧ P.mail p x γ γ' w) ∨ ∃ i Z, i ≠ q ∧ P.birth p i γ γ' Z) → P.inv q γ o → P.inv q γ' o
section
variable {kn : Nat → Bool} {Poss : Nat → List Call → Prop} {n : Nat}
theorem few_step (n16 : 16 ≤ n) {C C' : Town} {q i o} (F : C.Few n) (g : MStep kn Poss C q i o C') : q < n ∧ C'.Few n := by
  have lt : ∀ {x V}, C x = some V → x < n := fun {x V} h => by
    refine Decidable.byContradiction fun c => ?_
    rw [F x (by omega)] at h; cases h
  have one : ∀ {M : Town} {x V}, M.Few n → x < n → (M.set x V).Few n := fun f l y h => by rw [set_ne (by omega)]; exact f y h
  cases g with
  | own a => exact ⟨lt a, one F (lt a)⟩
  | mail a _ b => exact ⟨lt a, one (one F (lt a)) (lt b)⟩
  | birth a _ b => exact ⟨lt a, one (one F (lt a)) (by omega)⟩
end
namespace Treaty
variable {Γ : Type} (P : Treaty Γ) (kn : Nat → Bool) (Poss : Nat → List Call → Prop) (n : Nat)
/-- the states of the proof: the ghost state, what has been read and written, the processes -/
abbrev Sts (Γ : Type) := Γ × (List Nat × List Nat) × Town
/-- a step of the process `q` -/
def moves (q : Nat) : Rel (Sts Γ) := fun a b => b.1 = a.1 ∧ ∃ i o, b.2.1 = (a.2.1.1 ++ i, a.2.1.2 ++ o) ∧ MStep kn Poss a.2.2 q i o b.2.2
/-- **what the process `q` guarantees**: how its step may look to the others -/
def guar (q : Nat) : Rel (Sts Γ) := fun a b =>
  P.may q a.1 b.1 ∧ (∀ x, x ≠ q → b.2.2 x = a.2.2 x) ∨
  (∃ x Y w, x ≠ q ∧ a.2.2 x = some (.known Y) ∧ P.mail q x a.1 b.1 w ∧ Y.box = .open_ ∧ ¬ Y.bars q ∧ b.2.2 x = some (.known (Y.gets q w)) ∧ ∀ y, y ≠ q → y ≠ x → b.2.2 y = a.2.2 y) ∨
  ∃ i Z, i ≠ q ∧ a.2.2 i = none ∧ P.birth q i a.1 b.1 Z ∧ b.2.2 i = some Z ∧ ∀ y, y ≠ q → y ≠ i → b.2.2 y = a.2.2 y
/-- forgets the ghost state -/
def forget : Rel (Sts Γ) := fun a b => b.2 = a.2
def common : Sts Γ → Prop := fun a => P.wire a.1 a.2.1.1 a.2.1.2 ∧ a.2.2.Few n
def mine (q : Nat) : Sts Γ → Prop := fun a => P.inv q a.1 (a.2.2 q)
variable {P} {kn} {Poss} {n}
/-- a step of `q` while all invariants hold: it is one that `q` guarantees, for some ghost state -/
theorem own_step (n16 : 16 ≤ n) (K : ∀ q, q < n → P.Keeps kn Poss n q) {γ I O C q i o C'} (w : P.wire γ I O) (F : C.Few n) (J : ∀ q, q < n → P.inv q γ (C q)) (g : MStep kn Poss C q i o C') :
    ∃ γ', P.guar q (γ, (I, O), C) (γ', (I ++ i, O ++ o), C') ∧ P.wire γ' (I ++ i) (O ++ o) ∧ P.inv q γ' (C' q) := by
  have lq := (few_step n16 F g).1
  have k := K q lq
  have iq := J q lq
  have lt : ∀ {x V}, C x = some V → x < n := fun {x V} h => by
    refine Decidable.byContradiction fun c => ?_
    rw [F x (by omega)] at h; cases h
  cases g with
  | own t s =>
    rw [t] at iq
    obtain ⟨γ', a, b, c⟩ := k.own w iq F J s
    exact ⟨γ', .inl ⟨b, fun x n => set_ne n⟩, a, by rw [set_same]; exact c⟩
  | @mail V V' x Y w' t ne to bo s nb =>
    rw [t] at iq
    obtain ⟨γ', a, b, c⟩ := k.sends w iq ne (lt to) (to ▸ J _ (lt to)) bo nb s
    rw [List.append_nil, List.append_nil]
    refine ⟨γ', .inr (.inl ⟨x, Y, w', ne, to, b, bo, nb, set_same, fun y n m => (set_ne m).trans (set_ne n)⟩), a, ?_⟩
    rw [set_ne (Ne.symm ne), set_same]; exact c
  | @birth V V' j Z t no i16 s =>
    rw [t] at iq
    have ne : j ≠ q := fun h => by rw [h, t] at no; cases no
    obtain ⟨γ', a, b, c⟩ := k.starts w iq i16 ne (no ▸ J j (by omega)) s
    rw [List.append_nil, List.append_nil]
    refine ⟨γ', .inr (.inr ⟨j, Z, ne, no, b, set_same, fun y n m => (set_ne m).trans (set_ne n)⟩), a, ?_⟩
    rw [set_ne (Ne.symm ne), set_same]; exact c
/-- what `q` guarantees keeps the invariant of every other process -/
theorem others_rest (K : ∀ q, q < n → P.Keeps kn Poss n q) {p q : Nat} (lp : p < n) (lq : q < n) (ne : p ≠ q) {a b : Sts Γ} (g : P.guar q a b) (i : P.mine p a) : P.mine p b := by
  have k := K p lp
  rcases g with ⟨m, h⟩ | ⟨x, Y, w, xq, t, M, bo, nb, t', h⟩ | ⟨j, Z, xq, t, M, t', h⟩
  · show P.inv p b.1 (b.2.2 p); rw [h p ne]; exact k.rests (Ne.symm ne) lq (.inl m) i
  · show P.inv p b.1 (b.2.2 p)
    by_cases c : p = x
    · subst c; rw [t']; exact k.receives (Ne.symm ne) lq M (t ▸ i) bo nb
    · rw [h p ne c]; exact k.rests (Ne.symm ne) lq (.inr (.inl ⟨x, w, Ne.symm c, M⟩)) i
  · show P.inv p b.1 (b.2.2 p)
    by_cases c : p = j
    · subst c; rw [t']; exact k.begins (Ne.symm ne) lq M (t ▸ i)
    · rw [h p ne c]; exact k.rests (Ne.symm ne) lq (.inr (.inr ⟨j, Z, Ne.symm c, M⟩)) i
/-- any number of steps are an element of the algebra: the star of the sum of all processes -/
theorem steps_star (n16 : 16 ≤ n) {C0 C : Town} {I0 O0 I O : List Nat} (F : C0.Few n) (h : MSteps kn Poss C0 I O C) (γ : Γ) :
    C.Few n ∧ (@FailKAT.star (Rel (Sts Γ)) (relKAT (Sts Γ)).toWKA (@FailKAT.Rely.sum (Rel (Sts Γ)) (Sts Γ → Prop) Nat _ (relKAT (Sts Γ)) (moves kn Poss) (procs n))) (γ, (I0, O0), C0) (γ, (I0 ++ I, O0 ++ O), C) := by
  induction h with
  | nil => rw [List.append_nil, List.append_nil]; exact ⟨F, .refl _⟩
  | snoc _ g ih =>
    obtain ⟨a, b⟩ := few_step n16 ih.1 g
    exact ⟨b, RTC.snoc ih.2 (sum_iff.2 ⟨_, List.mem_range.2 a, rfl, _, _, by rw [List.append_assoc, List.append_assoc], g⟩)⟩
/-- **The rule for compiled programs that work together, among strangers**: if each process keeps the treaty, then all invariants hold after any number of steps, whoever's turn it was; and there is a history of the ghost state in which each step was one that its process guarantees -/
theorem holds (n16 : 16 ≤ n) (K : ∀ q, q < n → P.Keeps kn Poss n q) {γ0 : Γ} {C0 C : Town} {I0 O0 I O : List Nat} (w : P.wire γ0 I0 O0) (F : C0.Few n) (i0 : ∀ q, q < n → P.inv q γ0 (C0 q)) (S : MSteps kn Poss C0 I O C) :
    ∃ γ, P.wire γ (I0 ++ I) (O0 ++ O) ∧ (∀ q, q < n → P.inv q γ (C q)) ∧ RTC (fun a b => ∃ q, q < n ∧ P.guar q a b) (γ0, (I0, O0), C0) (γ, (I0 ++ I, O0 ++ O), C) := by
  let _ := relKAT (Sts Γ)
  have law := FailKAT.Rely.interference (M := Rel (Sts Γ)) (L := procs n) (c := P.common n) (i := P.mine) (s := moves kn Poss) (g := P.guar) (h := forget)
    (FailKAT.rel_le.2 fun a b ⟨m, x, y⟩ => y.trans x) (FailKAT.rel_le.2 fun a b e => by cases e; rfl)
    (fun q _ => FailKAT.rel_le.2 fun a b ⟨m, x, y, i, o, z, t⟩ => ⟨(a.1, b.2), ⟨rfl, i, o, by rw [← x]; exact z, by rw [← x]; exact t⟩, rfl⟩)
    (fun q _ => FailKAT.rel_le.2 fun a b ⟨m, ⟨m', ⟨e1, c⟩, e2, i⟩, e3, i1, o1, z, t⟩ => by
      subst e1 e2
      have i := each_iff.1 i
      obtain ⟨γ', x, y, v⟩ := own_step n16 K c.1 c.2 (fun q h => i q (List.mem_range.2 h)) t
      refine ⟨(γ', b.2), ⟨(γ', b.2), ?_, (γ', b.2), ⟨rfl, ?_, (few_step n16 c.2 t).2⟩, rfl, v⟩, rfl⟩
      · have : b.2 = ((a.2.1.1 ++ i1, a.2.1.2 ++ o1), b.2.2) := Prod.ext z rfl
        rw [this]; exact x
      · show P.wire γ' b.2.1.1 b.2.1.2; rw [z]; exact y)
    (fun q hq p hp ne => FailKAT.rel_le.2 fun a b ⟨m, ⟨e, i⟩, g⟩ => by
      subst e
      exact ⟨b, g, rfl, others_rest K (List.mem_range.1 hp) (List.mem_range.1 hq) ne g i⟩)
  obtain ⟨⟨γ, l', C'⟩, ⟨m, x, m', ⟨e1, c⟩, e2, i⟩, y⟩ := FailKAT.rel_le.1 law (γ0, (I0, O0), C0) (γ0, (I0 ++ I, O0 ++ O), C) ⟨_, ⟨_, ⟨rfl, w, F⟩, rfl, each_iff.2 fun q h => i0 q (List.mem_range.1 h)⟩, (steps_star n16 F S γ0).2⟩
  subst e1 e2
  cases y
  refine ⟨γ, c.1, fun q h => each_iff.1 i q (List.mem_range.2 h), ?_⟩
  have x : RTC _ _ _ := x
  have conv : ∀ {a b : Sts Γ}, RTC (@FailKAT.Rely.sum (Rel (Sts Γ)) (Sts Γ → Prop) Nat _ (relKAT (Sts Γ)) P.guar (procs n)) a b → RTC (fun a b => ∃ q, q < n ∧ P.guar q a b) a b := fun h => by
    induction h with
    | refl => exact .refl _
    | step h _ ih => obtain ⟨q, m, g⟩ := sum_iff.1 h; exact .step ⟨q, List.mem_range.1 m, g⟩ ih
  exact conv x

/-! ## Nothing is lost -/
/-- the treaty that knows everything: its ghost state is the whole machine -/
def whole (kn : Nat → Bool) (Poss : Nat → List Call → Prop) (n : Nat) (C0 : Town) : Treaty ((List Nat × List Nat) × Town) where
  inv q γ o := γ.2 q = o
  wire γ I O := γ.1 = (I, O) ∧ MSteps kn Poss C0 I O γ.2 ∧ γ.2.Few n
  may q γ γ' := ∀ x, x ≠ q → γ'.2 x = γ.2 x
  mail q x γ γ' w := (∃ Y, γ.2 x = some (.known Y) ∧ γ'.2 x = some (.known (Y.gets q w))) ∧ ∀ y, y ≠ q → y ≠ x → γ'.2 y = γ.2 y
  birth q i γ γ' Z := γ'.2 i = some Z ∧ ∀ y, y ≠ q → y ≠ i → γ'.2 y = γ.2 y
theorem whole_step (n16 : 16 ≤ n) {C0 C' : Town} {γ : (List Nat × List Nat) × Town} {I O i o q} (w : (whole kn Poss n C0).wire γ I O) (g : MStep kn Poss γ.2 q i o C') : (whole kn Poss n C0).wire ((I ++ i, O ++ o), C') (I ++ i) (O ++ o) := by
  obtain ⟨_, S, F⟩ := w
  exact ⟨rfl, S.snoc g, (few_step n16 F g).2⟩
theorem whole_quiet (n16 : 16 ≤ n) {C0 C' : Town} {γ : (List Nat × List Nat) × Town} {I O q} (w : (whole kn Poss n C0).wire γ I O) (g : MStep kn Poss γ.2 q [] [] C') : (whole kn Poss n C0).wire ((I, O), C') I O := by
  have := whole_step n16 w g; rwa [List.append_nil, List.append_nil] at this
theorem own_same {C C' : Town} {q V i o V'} (h : ∀ x, C x = C' x) (s : Own Poss C q V i o V') : Own Poss C' q V i o V' := (funext h : C = C') ▸ s
theorem whole_keeps (n16 : 16 ≤ n) (C0 : Town) (q : Nat) : (whole kn Poss n C0).Keeps kn Poss n q where
  own := fun {γ I O C V i o V'} w t few others s => by
    have e : ∀ x, C x = γ.2 x := fun x => by
      by_cases c : x < n
      · exact (others x c).symm
      · rw [few x (by omega), w.2.2 x (by omega)]
    exact ⟨_, whole_step n16 w (.own t (own_same e s)), fun _ ne => set_ne ne, set_same⟩
  sends := fun {γ I O V x Y w' V'} w t ne _ to bo nb s => ⟨_, whole_quiet n16 w (.mail t ne to bo s nb), ⟨⟨Y, to, set_same⟩, fun _ a b => (set_ne b).trans (set_ne a)⟩, (set_ne (Ne.symm ne)).trans set_same⟩
  starts := fun w t i16 ne no s => ⟨_, whole_quiet n16 w (.birth t no i16 s), ⟨set_same, fun _ a b => (set_ne b).trans (set_ne a)⟩, (set_ne (Ne.symm ne)).trans set_same⟩
  receives := fun {p γ γ' w Y} _ _ M t _ _ => by
    obtain ⟨⟨Y', t', h⟩, _⟩ := M
    cases (show γ.2 q = some (.known Y) from t).symm.trans t'
    exact h
  begins := fun _ _ M _ => M.1
  rests := fun {p γ γ' o} ne _ M i => by
    rcases M with M | ⟨x, w, n, M⟩ | ⟨x, Z, n, M⟩
    · exact (M q (Ne.symm ne)).trans i
    · exact (M.2 q (Ne.symm ne) (Ne.symm n)).trans i
    · exact (M.2 q (Ne.symm ne) (Ne.symm n)).trans i
/-- **Nothing is lost by proving programs one by one**: whatever is true after any number of steps can be proved with this rule, for some treaty -/
theorem complete (n16 : 16 ≤ n) {C0 : Town} (F : C0.Few n) {R : List Nat → List Nat → Town → Prop} : (∀ I O C, MSteps kn Poss C0 I O C → R I O C) ↔
    ∃ (Γ : Type) (P : Treaty Γ) (γ0 : Γ), (∀ q, q < n → P.Keeps kn Poss n q) ∧ P.wire γ0 [] [] ∧ (∀ q, q < n → P.inv q γ0 (C0 q)) ∧ ∀ γ I O C, P.wire γ I O → C.Few n → (∀ q, q < n → P.inv q γ (C q)) → R I O C := by
  refine ⟨fun h => ⟨_, whole kn Poss n C0, (([], []), C0), fun q _ => whole_keeps n16 C0 q, ⟨rfl, .nil, F⟩, fun _ _ => rfl, fun γ I O C w f i => ?_⟩, fun ⟨Γ, P, γ0, K, w, i, k⟩ I O C S => ?_⟩
  · obtain ⟨_, S, F'⟩ := w
    have : C = γ.2 := funext fun q => by
      by_cases c : q < n
      · exact (i q c).symm
      · rw [f q (by omega), F' q (by omega)]
    rw [this]; exact h _ _ _ S
  · obtain ⟨γ, a, b, _⟩ := holds n16 K w F i S
    exact k γ I O C a (steps_star (I0 := []) (O0 := []) n16 F S γ0).1 b
end Treaty
end Many.Mixed
#print axioms Many.Mixed.Treaty.holds
#print axioms Many.Mixed.Treaty.complete
