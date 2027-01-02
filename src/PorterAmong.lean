-- SPDX-License-Identifier: Apache-2.0
/-
  **A server that nobody can silence**: the porter of `Porter.lean` among any number of programs about which nothing is known, on the machine of calls of `Mixed.lean`, with the notes of who has knocked.

  Of the porter only its protocol is used; of the others nothing at all.  They may knock at it as often as they like, send it messages, end, and be replaced by others.
  `Listed C B q c`: the process `c` is on the list of the porter `q`: it has knocked and hasn't been answered yet.  The list isn't in one place: it is in the kernel's notes, and in what the porter has been told and hasn't worked off.  So no instruction of the porter and no call of the kernel has it as a whole, and a mistake at the seam would lose a knock.
  Main theorems, for every step of anybody, known or not:
    * `Listed.step`: **nobody is forgotten**: whoever is on the list stays there, until the porter knocks back at it (`Answers`);
    * `listed_from`: **nobody gets on it for somebody else**: whoever is on the list now and wasn't before has knocked itself in this step, or it is a stranger and the step was its own;
    * `Answers.listed`, `Answers.off`: the porter answers only those on the list, and each of them once: then it is off the list, unless it has knocked again;
  and `Listed.steps`, `answers_true` for any number of steps.  `knock_lists`: a knock at the porter gets the bit there, and is never refused.
  Nothing is said about when the answer comes.
-/
import Treaty
import Porter
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option autoImplicit false
set_option linter.deprecated false
namespace Many.Mixed.Porter
open MIR.Locks (Proto)
open MIR.Porter
open Many.Library (Call Fn Box none_ evs evOf)
open Many.Mixed
section
variable {kn : Nat → Bool} {Poss : Nat → List Call → Prop} {C C' : Town} {B B' : Notes} {p q c pp : Nat} {i o : List Nat}

/-! ## The calls of one process -/
/-- what a step of a known process does to its calls: one more at most, and it is a possible one; or it is over -/
theorem _root_.Many.Mixed.MStep.grows {X : Guest} (g : MStep kn Poss C q i o C') (h : C q = some (.known X)) :
    (∃ X', C' q = some (.known X') ∧ X'.k = X.k ∧ (X'.A = X.A ∨ ∃ e, X'.A = X.A ++ [e] ∧ Poss X.k (X.A ++ [e]))) ∨ C' q = none ∧ Poss X.k (X.A ++ [⟨.exit, 0, 0, 0⟩]) := by
  cases g with
  | own t s =>
    rw [set_same]
    cases t.symm.trans h
    cases s with
    | stay => exact .inl ⟨_, rfl, rfl, .inl rfl⟩
    | opens => exact .inl ⟨_, rfl, rfl, .inl rfl⟩
    | again => exact .inl ⟨_, rfl, rfl, .inl rfl⟩
    | waits => exact .inl ⟨_, rfl, rfl, .inl rfl⟩
    | looks => exact .inl ⟨_, rfl, rfl, .inl rfl⟩
    | admits _ _ p => exact .inl ⟨_, rfl, rfl, .inr ⟨_, rfl, p⟩⟩
    | admits_not _ _ p => exact .inl ⟨_, rfl, rfl, .inr ⟨_, rfl, p⟩⟩
    | waited _ _ _ _ p => exact .inl ⟨_, rfl, rfl, .inr ⟨_, rfl, p⟩⟩
    | exits _ p => exact .inr ⟨rfl, p⟩
    | got _ _ p => exact .inl ⟨_, rfl, rfl, .inr ⟨_, rfl, p⟩⟩
    | put _ _ p => exact .inl ⟨_, rfl, rfl, .inr ⟨_, rfl, p⟩⟩
    | hears _ _ _ _ p => exact .inl ⟨_, rfl, rfl, .inr ⟨_, rfl, p⟩⟩
    | asks _ p => exact .inl ⟨_, rfl, rfl, .inr ⟨_, rfl, p⟩⟩
    | sends_not _ _ _ _ _ p => exact .inl ⟨_, rfl, rfl, .inr ⟨_, rfl, p⟩⟩
    | knocks _ _ _ p => exact .inl ⟨_, rfl, rfl, .inr ⟨_, rfl, p⟩⟩
    | called _ _ _ p => exact .inl ⟨_, rfl, rfl, .inr ⟨_, rfl, p⟩⟩
    | starts_not _ _ _ p => exact .inl ⟨_, rfl, rfl, .inr ⟨_, rfl, p⟩⟩
  | mail t ne _ _ s =>
    rw [set_ne (Ne.symm ne), set_same]
    cases t.symm.trans h
    cases s with | known _ _ p => exact .inl ⟨_, rfl, rfl, .inr ⟨_, rfl, p⟩⟩
  | birth t no _ s =>
    rw [set_ne (fun e => by rw [e, no] at h; cases h), set_same]
    cases t.symm.trans h
    cases s with | known _ p => exact .inl ⟨_, rfl, rfl, .inr ⟨_, rfl, p⟩⟩
/-- a step of somebody else doesn't change its calls -/
theorem _root_.Many.Mixed.MStep.others {X : Guest} (g : MStep kn Poss C p i o C') (ne : p ≠ q) (h : C q = some (.known X)) : ∃ X', C' q = some (.known X') ∧ X'.k = X.k ∧ X'.A = X.A := by
  cases g with
  | own => rw [set_ne (Ne.symm ne)]; exact ⟨X, h, rfl, rfl⟩
  | @mail _ _ x Y w _ _ to =>
    by_cases e : q = x
    · subst e; rw [set_same]; cases to.symm.trans h; exact ⟨_, rfl, rfl, rfl⟩
    · rw [set_ne e, set_ne (Ne.symm ne)]; exact ⟨X, h, rfl, rfl⟩
  | birth _ no =>
    rw [set_ne (fun e => by rw [← e, h] at no; cases no), set_ne (Ne.symm ne)]; exact ⟨X, h, rfl, rfl⟩

/-! ## The list -/
/-- the process `x` is among those that the porter has been told of and hasn't answered yet, in this state of its protocol -/
def owes : PSt → Nat → Prop
  | .at_ w c, x => c ≤ x ∧ x < 16 ∧ w / 2 ^ x % 2 = 1
  | .say w c, x => c < x ∧ x < 16 ∧ w / 2 ^ x % 2 = 1
  | _, _ => False
/-- the process `q` is the porter, whose program is in page `pp` of the image, and `s` is the state of its protocol -/
def At (pp : Nat) (C : Town) (q : Nat) (s : PSt) : Prop := ∃ X, C q = some (.known X) ∧ X.k = pp ∧ porterP.run (evs X.A) = some s
/-- **The process `c` is on the list of the porter `q`**: its bit is in the kernel's notes, or the porter has been told of it and hasn't answered yet -/
def Listed (pp : Nat) (C : Town) (B : Notes) (q c : Nat) : Prop := ∃ s, At pp C q s ∧ ((B q).testBit c = true ∨ owes s c)
/-- **In this step the porter `q` answers the process `c`**: it knocks at it -/
def Answers (pp : Nat) (C : Town) (q : Nat) (C' : Town) (c : Nat) : Prop := ∃ X X' r, C q = some (.known X) ∧ X.k = pp ∧ C' q = some (.known X') ∧ X'.A = X.A ++ [⟨.knock, c, 0, r⟩]
theorem At.one {s s' : PSt} (a : At pp C q s) (b : At pp C q s') : s = s' := by
  obtain ⟨X, x, _, r⟩ := a; obtain ⟨X', x', _, r'⟩ := b
  cases x.symm.trans x'; exact Option.some.inj (r.symm.trans r')
theorem owes_go {w c x : Nat} : owes (go w c) x ↔ c ≤ x ∧ x < 16 ∧ w / 2 ^ x % 2 = 1 := by
  unfold go; split
  · exact Iff.rfl
  · exact ⟨fun h => h.elim, fun h => by omega⟩
/-- the next call is one that the protocol allows -/
theorem nx {A : List Call} {e : Call} {s : PSt} (r : porterP.run (evs A) = some s) (ok : porterP.Ok (evs (A ++ [e]))) : ∃ s', porterP.next s (evOf e) = some s' ∧ porterP.run (evs (A ++ [e])) = some s' := by
  have h : evs (A ++ [e]) = evs A ++ [evOf e] := List.map_append
  obtain ⟨s', o⟩ := ok
  rw [h] at o ⊢
  obtain ⟨s0, a, b⟩ := Proto.less o
  cases r.symm.trans a
  exact ⟨s', b, o⟩
/-- a call that isn't about knocks takes nobody from the porter's part of the list, and puts nobody on it -/
theorem next_other {s s' : PSt} {e : Call} (h : porterP.next s (evOf e) = some s') (n1 : e.fn ≠ .knock) (n2 : e.fn ≠ .hear) {x : Nat} : owes s' x ↔ owes s x := by
  obtain ⟨f, a, b, r⟩ := e
  cases f <;> first | exact absurd rfl n1 | exact absurd rfl n2 | skip
  all_goals cases s
  all_goals first | cases h | skip
  · change (if _ then some PSt.ask else none) = some s' at h
    split at h <;> cases h; exact Iff.rfl
  · rename_i w c
    change (if _ then some (go w (c + 1)) else none) = some s' at h
    split at h <;> cases h
    rename_i k
    rw [owes_go]
    refine ⟨fun h => ⟨by omega, h.2⟩, fun h => ⟨?_, h.2⟩⟩
    have : c ≠ x := fun e => k.2 (e ▸ h.2.2)
    have := h.1; omega
  · rename_i w c
    change (if _ then some (go w (c + 1)) else none) = some s' at h
    split at h <;> cases h
    rw [owes_go]; exact Iff.rfl
/-- it knocks only at the one whose turn it is, which is on its part of the list, and the only one that it takes from there -/
theorem next_knock {s s' : PSt} {to r : Nat} (sm : s.Small) (h : porterP.next s (evOf ⟨.knock, to, 0, r⟩) = some s') {x : Nat} : (owes s x ↔ x = to ∨ owes s' x) ∧ ¬ owes s' to ∧ owes s to ∧ to < 16 := by
  cases s with
  | at_ w c =>
    change (if ((to : Nat) : Int) = c ∧ w / 2 ^ c % 2 = 1 then some (PSt.say w c) else none) = some s' at h
    split at h <;> cases h
    rename_i k
    obtain ⟨k, b⟩ := k
    obtain rfl : to = c := by omega
    have sm : to < 16 := sm
    refine ⟨⟨fun h => ?_, fun h => ?_⟩, fun h => Nat.lt_irrefl _ h.1, ⟨Nat.le_refl _, sm, b⟩, sm⟩
    · by_cases e : x = to
      · exact .inl e
      · exact .inr ⟨by have := h.1; omega, h.2⟩
    · rcases h with rfl | h
      · exact ⟨Nat.le_refl _, sm, b⟩
      · exact ⟨Nat.le_of_lt h.1, h.2⟩
  | _ => cases h
/-- what it is told is its part of the list then, and there was nobody on it before -/
theorem next_hear {s s' : PSt} {w : Nat} (h : porterP.next s (evOf ⟨.hear, 0, 0, w⟩) = some s') {x : Nat} (x16 : x < 16) : ¬ owes s x ∧ (owes s' x ↔ w.testBit x = true) := by
  cases s with
  | ask => cases h; exact ⟨fun h => h, by rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]; exact ⟨fun h => h.2.2, fun h => ⟨Nat.zero_le _, x16, h⟩⟩⟩
  | _ => cases h

/-! ## What every step does to the list -/
/-- what a step of the porter does to both parts of the list: it answers one process, which was on its own part, and takes it from there; or it answers nobody, and the whole list stays as it is -/
def Effect (pp : Nat) (C : Town) (B : Notes) (q : Nat) (s : PSt) (C' : Town) (B' : Notes) : Prop := ∃ s', At pp C' q s' ∧
  ((∃ c, c < 16 ∧ Answers pp C q C' c ∧ owes s c ∧ ¬ owes s' c ∧ (∀ x, owes s x ↔ x = c ∨ owes s' x) ∧ (B' q = B q ∨ c = q ∧ B' q = B q ||| 2 ^ q)) ∨
    (¬ ∃ c, Answers pp C q C' c) ∧ ∀ x, ((B' q).testBit x = true ∨ owes s' x) ↔ ((B q).testBit x = true ∨ owes s x))
variable (pg : ∀ {A}, Poss pp A → porterP.Ok (evs A))
include pg
/-- **Every step of the porter itself** -/
theorem own_step {s : PSt} (g : NStep kn Poss C B q i o C' B') (F : B q < 2 ^ 16) (a : At pp C q s) : Effect pp C B q s C' B' := by
  obtain ⟨X, x, k, r⟩ := a
  have sm := porter_small r
  obtain ⟨m, t⟩ := g
  have no : ∀ {X' : Guest}, C' q = some (.known X') → (∀ c r, X'.A ≠ X.A ++ [⟨.knock, c, 0, r⟩]) → ¬ ∃ c, Answers pp C q C' c := fun {X'} h n ⟨c, Y, Y', r, a, _, b, e⟩ => by
    cases a.symm.trans x; cases b.symm.trans h; exact n c r e
  have last : ∀ {A : List Call} {a b : Call}, A ++ [a] = A ++ [b] → a = b := fun h => (List.cons.inj (List.append_cancel_left h)).1
  have self : ∀ {A : List Call} {a : Call}, A ≠ A ++ [a] := fun h => by have := congrArg List.length h; simp at this
  -- the call that it has made is a possible one
  have poss : ∀ {X' : Guest} {e : Call}, C' q = some (.known X') → X'.A = X.A ++ [e] → ∃ s', porterP.next s (evOf e) = some s' ∧ At pp C' q s' := fun {X' e} h e1 => by
    rcases m.grows x with ⟨Y, y, k', e2⟩ | ⟨n, _⟩
    · cases h.symm.trans y
      rcases e2 with e2 | ⟨e', e2, po⟩
      · exact absurd (e2.symm.trans e1) self
      · cases last (e2.symm.trans e1)
        obtain ⟨s', n, r2⟩ := nx r (pg (k ▸ po))
        exact ⟨s', n, X', h, k'.trans k, by rw [e1]; exact r2⟩
    · rw [h] at n; cases n
  have knock : ∀ {X' : Guest} {to r' : Nat}, C' q = some (.known X') → X'.A = X.A ++ [⟨.knock, to, 0, r'⟩] → (B' q = B q ∨ to = q ∧ B' q = B q ||| 2 ^ q) → Effect pp C B q s C' B' := fun {X' to r'} h e b => by
    obtain ⟨s', n, a⟩ := poss h e
    obtain ⟨_, n2, n3, n4⟩ := next_knock (x := 0) sm n
    exact ⟨s', a, .inl ⟨to, n4, ⟨X, X', r', x, k, h, e⟩, n3, n2, fun y => (next_knock (x := y) sm n).1, b⟩⟩
  cases t with
  | @knocks Y to y _ e =>
    cases y.symm.trans x
    refine knock (by rw [e, set_same]) rfl ?_
    by_cases h : to = q
    · subst h; exact .inr ⟨rfl, note_same⟩
    · exact .inl (note_ne (Ne.symm h))
  | @knocks_not Y to y _ e => cases y.symm.trans x; exact knock (by rw [e, set_same]) rfl (.inl rfl)
  | @called Y y n0 e =>
    cases y.symm.trans x
    have h : C' q = some (.known (X.did ⟨.hear, 0, 0, B q⟩)) := by rw [e, set_same]
    obtain ⟨s', n, a⟩ := poss h rfl
    refine ⟨s', a, .inr ⟨no h (fun c r e => by cases last e), fun y => ?_⟩⟩
    rw [note_same, Nat.zero_testBit]
    by_cases y16 : y < 16
    · obtain ⟨n1, n2⟩ := next_hear n y16
      rw [n2]
      exact ⟨fun h => .inl (h.resolve_left nofun), fun h => .inr (h.resolve_right n1)⟩
    · have big : (B q).testBit y = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le F (Nat.pow_le_pow_right (by decide) (by omega)))
      have none_ : ∀ {s : PSt}, ¬ owes s y := fun {s} h => by cases s with | at_ => exact y16 h.2.1 | say => exact y16 h.2.1 | _ => exact h
      simp [big, none_]
  | exits y n =>
    exfalso
    rcases m.grows x with ⟨Y, y, _⟩ | ⟨_, po⟩
    · rw [n] at y; cases y
    · obtain ⟨s', n, _⟩ := nx r (pg (k ▸ po)); cases s <;> cases n
  | @other Y X' y h e =>
    cases y.symm.trans x
    rcases e with e | ⟨c, e, n1, n2⟩
    · have k' : X'.k = X.k := by
        rcases m.grows x with ⟨Y, y, k', _⟩ | ⟨n, _⟩
        · cases h.symm.trans y; exact k'
        · rw [h] at n; cases n
      exact ⟨s, ⟨X', h, k'.trans k, by rw [e]; exact r⟩, .inr ⟨no h fun c r e' => self (e.symm.trans e'), fun _ => Iff.rfl⟩⟩
    · obtain ⟨s', n, a⟩ := poss h e
      exact ⟨s', a, .inr ⟨no h fun c r e' => by cases last (e.symm.trans e'); exact n1 rfl, fun y => by rw [next_other n n1 n2]⟩⟩
  | strange w => rw [x] at w; cases w
/-- **The porter stays the porter**, whatever anybody does: it is never over -/
theorem At.step {s : PSt} (g : NStep kn Poss C B p i o C' B') (F : B q < 2 ^ 16) (a : At pp C q s) : ∃ s', At pp C' q s' := by
  by_cases e : p = q
  · subst e; obtain ⟨s', a, _⟩ := own_step pg g F a; exact ⟨s', a⟩
  · obtain ⟨X, x, k, r⟩ := a
    obtain ⟨X', x', k', e⟩ := g.1.others e x
    exact ⟨s, X', x', k'.trans k, by rw [e]; exact r⟩
omit pg in
/-- in a step of another process: the porter's part of the list stays, and its notes get the bit of that one at most -/
theorem other_step {s : PSt} (g : NStep kn Poss C B p i o C' B') (ne : p ≠ q) (a : At pp C q s) : At pp C' q s ∧ (B' q = B q ∨ B' q = B q ||| 2 ^ p ∧ ((∃ X, C p = some (.known X) ∧ C' = C.set p (some (.known (X.did ⟨.knock, q, 0, 0⟩)))) ∨ C p = some .wild)) := by
  obtain ⟨X, x, k, r⟩ := a
  obtain ⟨X', x', k', e⟩ := g.1.others ne x
  refine ⟨⟨X', x', k'.trans k, by rw [e]; exact r⟩, ?_⟩
  cases g.2 with
  | @knocks Y to y _ e =>
    by_cases h : to = q
    · subst h; exact .inr ⟨note_same, .inl ⟨Y, y, e⟩⟩
    · exact .inl (note_ne (Ne.symm h))
  | called => exact .inl (note_ne (Ne.symm ne))
  | exits => exact .inl (note_ne (Ne.symm ne))
  | strange w o =>
    rcases o q (Ne.symm ne) with o | ⟨_, o⟩
    · exact .inl o
    · exact .inr ⟨o, .inr w⟩
  | _ => exact .inl rfl
/-- **Nobody is forgotten.**  Who is on the porter's list is on it after every step, of anybody, known or not; or the step was the porter's, and it has answered him -/
theorem Listed.step (g : NStep kn Poss C B p i o C' B') (F : B q < 2 ^ 16) (h : Listed pp C B q c) : Listed pp C' B' q c ∨ p = q ∧ Answers pp C q C' c := by
  obtain ⟨s, a, l⟩ := h
  by_cases e : p = q
  · subst e
    obtain ⟨s', a', ⟨d, _, an, _, _, w, b⟩ | ⟨_, w⟩⟩ := own_step pg g F a
    · rcases l with l | l
      · refine .inl ⟨s', a', .inl ?_⟩
        rcases b with b | ⟨_, b⟩
        · rw [b]; exact l
        · rw [b, bit_or, l]; rfl
      · rcases (w c).1 l with rfl | l
        · exact .inr ⟨rfl, an⟩
        · exact .inl ⟨s', a', .inr l⟩
    · exact .inl ⟨s', a', (w c).2 l⟩
  · obtain ⟨a', b⟩ := other_step g e a
    refine .inl ⟨s, a', l.imp (fun l => ?_) id⟩
    rcases b with b | ⟨b, _⟩
    · rw [b]; exact l
    · rw [b, bit_or, l]; rfl
/-- in this step the process `c` itself has knocked at `q`, or it is a stranger, and the step was its own -/
def Came (C : Town) (c q : Nat) (C' : Town) : Prop := (∃ X X' r, C c = some (.known X) ∧ C' c = some (.known X') ∧ X'.A = X.A ++ [⟨.knock, q, 0, r⟩]) ∨ C c = some .wild
/-- **Nobody gets on the list for somebody else.**  Who is on it after a step, of anybody, known or not, was on it before; or the step was his own, and he has knocked -/
theorem listed_from {s : PSt} (g : NStep kn Poss C B p i o C' B') (F : B q < 2 ^ 16) (a : At pp C q s) (h : Listed pp C' B' q c) : Listed pp C B q c ∨ p = c ∧ Came C c q C' := by
  obtain ⟨s1, a1, l⟩ := h
  have set : ∀ {d : Nat}, (B q ||| 2 ^ d).testBit c = true → (B q).testBit c = true ∨ d = c := fun h => by rw [bit_or, Bool.or_eq_true, decide_eq_true_eq] at h; exact h
  by_cases e : p = q
  · subst e
    obtain ⟨s', a', ⟨d, _, an, _, _, w, b⟩ | ⟨_, w⟩⟩ := own_step pg g F a <;> cases a1.one a'
    · rcases l with l | l
      · rcases b with b | ⟨rfl, b⟩
        · rw [b] at l; exact .inl ⟨s, a, .inl l⟩
        · rw [b] at l
          rcases set l with l | rfl
          · exact .inl ⟨s, a, .inl l⟩
          · obtain ⟨X, X', r, x, _, x', e⟩ := an
            exact .inr ⟨rfl, .inl ⟨X, X', r, x, x', e⟩⟩
      · exact .inl ⟨s, a, .inr ((w c).2 (.inr l))⟩
    · exact .inl ⟨s, a, (w c).1 l⟩
  · obtain ⟨a', b⟩ := other_step g e a
    cases a1.one a'
    rcases l with l | l
    · rcases b with b | ⟨b, k⟩
      · rw [b] at l; exact .inl ⟨s, a, .inl l⟩
      · rw [b] at l
        rcases set l with l | rfl
        · exact .inl ⟨s, a, .inl l⟩
        · refine .inr ⟨rfl, k.imp (fun ⟨X, x, h⟩ => ⟨X, _, 0, x, by rw [h, set_same], rfl⟩) id⟩
    · exact .inl ⟨s, a, .inr l⟩
/-- **The porter answers only who is on its list** -/
theorem Answers.listed (g : NStep kn Poss C B q i o C' B') (F : B q < 2 ^ 16) {s : PSt} (a : At pp C q s) (h : Answers pp C q C' c) : Listed pp C B q c := by
  obtain ⟨s', a', ⟨d, _, an, l, _⟩ | ⟨n, _⟩⟩ := own_step pg g F a
  · obtain ⟨X, X', r, x, _, x', e⟩ := h
    obtain ⟨Y, Y', r2, y, _, y', e2⟩ := an
    cases x.symm.trans y; cases x'.symm.trans y'
    have := (List.cons.inj (List.append_cancel_left (e.symm.trans e2))).1
    injection this with _ h
    subst h; exact ⟨s, a, .inr l⟩
  · exact absurd ⟨c, h⟩ n
/-- **... and once**: then he is off the list, unless the kernel has noted another knock of his -/
theorem Answers.off (g : NStep kn Poss C B q i o C' B') (F : B q < 2 ^ 16) {s : PSt} (a : At pp C q s) (h : Answers pp C q C' c) : Listed pp C' B' q c ↔ (B' q).testBit c = true := by
  obtain ⟨s', a', ⟨d, _, an, _, l, _⟩ | ⟨n, _⟩⟩ := own_step pg g F a
  · obtain ⟨X, X', r, x, _, x', e⟩ := h
    obtain ⟨Y, Y', r2, y, _, y', e2⟩ := an
    cases x.symm.trans y; cases x'.symm.trans y'
    have := (List.cons.inj (List.append_cancel_left (e.symm.trans e2))).1
    injection this with _ h
    subst h
    exact ⟨fun ⟨s1, a1, k⟩ => by cases a1.one a'; exact k.resolve_right l, fun b => ⟨s', a', .inl b⟩⟩
  · exact absurd ⟨c, h⟩ n

/-- **A knock at the porter is never refused, and puts on the list whoever has knocked**, known program or not; here for a known one -/
theorem knock_lists {X X' : Guest} {r : Nat} (g : NStep kn Poss C B c i o C' B') (F : B q < 2 ^ 16) {s : PSt} (a : At pp C q s) (x : C c = some (.known X)) (x' : C' c = some (.known X')) (e : X'.A = X.A ++ [⟨.knock, q, 0, r⟩]) : r = 0 ∧ Listed pp C' B' q c := by
  obtain ⟨s', a'⟩ := At.step pg g F a
  have last : ∀ {A : List Call} {a b : Call}, A ++ [a] = A ++ [b] → a = b := fun h => (List.cons.inj (List.append_cancel_left h)).1
  cases g.2 with
  | @knocks Y to y _ h =>
    cases y.symm.trans x
    rw [h, set_same] at x'; cases x'
    injection last e with _ h1 _ h2
    subst h1
    exact ⟨h2.symm, s', a', .inl (by rw [show B.knock to c to = B to ||| 2 ^ c from note_same, bit_or]; simp)⟩
  | @knocks_not Y to y n h =>
    cases y.symm.trans x
    rw [h, set_same] at x'; cases x'
    injection last e with _ h1 _ h2
    subst h1
    obtain ⟨Z, z, _⟩ := a; rw [n] at z; cases z
  | @called Y y _ h =>
    cases y.symm.trans x
    rw [h, set_same] at x'; cases x'
    cases last e
  | exits _ n => rw [n] at x'; cases x'
  | @other Y Y' y y' h =>
    cases y.symm.trans x; cases y'.symm.trans x'
    rcases h with h | ⟨d, h, n, _⟩
    · have := congrArg List.length (h.symm.trans e); simp at this
    · cases last (h.symm.trans e); exact absurd rfl n
  | strange w => rw [x] at w; cases w

/-! ## Any number of steps -/
/-- **on some steps from `C` to `C'` the porter `q` has answered `c`**, in one of them -/
def Answered (kn : Nat → Bool) (Poss : Nat → List Call → Prop) (pp : Nat) (C : Town) (B : Notes) (q c : Nat) (C' : Town) (B' : Notes) : Prop :=
  ∃ I1 O1 C1 B1 i o C2 B2 I2 O2, NSteps kn Poss C B I1 O1 C1 B1 ∧ NStep kn Poss C1 B1 q i o C2 B2 ∧ NSteps kn Poss C2 B2 I2 O2 C' B' ∧ Answers pp C1 q C2 c
/-- **on some steps from `C` to `C'` the process `c` has knocked at `q`**, in one of them, or that was a step of a stranger with the number `c` -/
def Knocked (kn : Nat → Bool) (Poss : Nat → List Call → Prop) (C : Town) (B : Notes) (c q : Nat) (C' : Town) (B' : Notes) : Prop :=
  ∃ I1 O1 C1 B1 i o C2 B2 I2 O2, NSteps kn Poss C B I1 O1 C1 B1 ∧ NStep kn Poss C1 B1 c i o C2 B2 ∧ NSteps kn Poss C2 B2 I2 O2 C' B' ∧ Came C1 c q C2
omit pg in
/-- only numbers below 16 are used, and the notes have 16 bits: that stays so -/
theorem small_step (few : C.Few 16) (sm : ∀ x, B x < 2 ^ 16) (g : NStep kn Poss C B p i o C' B') : C'.Few 16 ∧ ∀ x, B' x < 2 ^ 16 := by
  obtain ⟨lp, few'⟩ := few_step (Nat.le_refl 16) few g.1
  have big : ∀ {a}, a < 2 ^ 16 → a ||| 2 ^ p < 2 ^ 16 := fun h => Nat.or_lt_two_pow h (Nat.pow_lt_pow_right (by decide) lp)
  refine ⟨few', fun x => ?_⟩
  have put : ∀ {y n}, n < 2 ^ 16 → B.put y n x < 2 ^ 16 := fun h => by unfold Notes.put; split; exact h; exact sm x
  cases g.2 with
  | knocks => exact put (big (sm _))
  | called => exact put (by decide)
  | exits => exact put (by decide)
  | strange _ o l =>
    by_cases e : x = p
    · subst e; exact l
    · rcases o x e with o | ⟨_, o⟩ <;> rw [o]
      · exact sm x
      · exact big (sm x)
  | _ => exact sm x
omit pg in
theorem small_steps {I O : List Nat} (few : C.Few 16) (sm : ∀ x, B x < 2 ^ 16) (g : NSteps kn Poss C B I O C' B') : C'.Few 16 ∧ ∀ x, B' x < 2 ^ 16 := by
  induction g with
  | nil => exact ⟨few, sm⟩
  | snoc _ g ih => exact small_step ih.1 ih.2 g
theorem At.steps {s : PSt} {I O : List Nat} (few : C.Few 16) (sm : ∀ x, B x < 2 ^ 16) (a : At pp C q s) (g : NSteps kn Poss C B I O C' B') : ∃ s', At pp C' q s' := by
  induction g with
  | nil => exact ⟨s, a⟩
  | snoc h g ih => obtain ⟨_, a⟩ := ih; exact At.step pg g ((small_steps few sm h).2 q) a
/-- **Nobody is forgotten**, in any number of steps of anybody: who is on the list now is on it later, or the porter has answered him on the way -/
theorem Listed.steps {I O : List Nat} (few : C.Few 16) (sm : ∀ x, B x < 2 ^ 16) (h : Listed pp C B q c) (g : NSteps kn Poss C B I O C' B') :
    Listed pp C' B' q c ∨ Answered kn Poss pp C B q c C' B' := by
  induction g with
  | nil => exact .inl h
  | snoc h' g ih =>
    rcases ih with l | ⟨I1, O1, C1, B1, i, o, C2, B2, I2, O2, a, b, d, e⟩
    · rcases l.step pg g ((small_steps few sm h').2 q) with l | ⟨rfl, l⟩
      · exact .inl l
      · exact .inr ⟨_, _, _, _, _, _, _, _, [], [], h', g, .nil, l⟩
    · exact .inr ⟨I1, O1, C1, B1, i, o, C2, B2, _, _, a, b, d.snoc g, e⟩
/-- **Whoever is on the list has knocked himself**, or he was on it at the beginning -/
theorem listed_true {s : PSt} {I O : List Nat} (few : C.Few 16) (sm : ∀ x, B x < 2 ^ 16) (a : At pp C q s) (g : NSteps kn Poss C B I O C' B') : Listed pp C' B' q c →
    Listed pp C B q c ∨ Knocked kn Poss C B c q C' B' := by
  induction g with
  | nil => exact .inl
  | snoc h' g ih =>
    intro l
    obtain ⟨_, a1⟩ := At.steps pg few sm a h'
    rcases listed_from pg g ((small_steps few sm h').2 q) a1 l with l | ⟨rfl, k⟩
    · rcases ih l with l | ⟨I1, O1, C1, B1, i, o, C2, B2, I2, O2, a, b, d, e⟩
      · exact .inl l
      · exact .inr ⟨I1, O1, C1, B1, i, o, C2, B2, _, _, a, b, d.snoc g, e⟩
    · exact .inr ⟨_, _, _, _, _, _, _, _, [], [], h', g, .nil, k⟩
/-- **So the porter answers only those who have knocked**: if it answers `c` after any number of steps, then `c` itself has knocked on the way, or was on the list at the beginning -/
theorem answers_true {s : PSt} {I O : List Nat} {C1 C2 : Town} {B1 B2 : Notes} (few : C.Few 16) (sm : ∀ x, B x < 2 ^ 16) (a : At pp C q s) (g : NSteps kn Poss C B I O C1 B1) (g1 : NStep kn Poss C1 B1 q i o C2 B2) (h : Answers pp C1 q C2 c) :
    Listed pp C B q c ∨ Knocked kn Poss C B c q C1 B1 := by
  obtain ⟨_, a1⟩ := At.steps pg few sm a g
  exact listed_true pg few sm a g (Answers.listed pg g1 ((small_steps few sm g).2 q) a1 h)
end
/-- a new porter: its list is what the kernel has noted, nothing for a new process -/
theorem at_first {pp : Nat} {C : Town} {q : Nat} {w : Bool} (h : C q = some (.known (fresh pp w))) : At pp C q .line := ⟨_, h, rfl, rfl⟩
/-! ## It happens -/
/-- what the porter can do, in page 1 -/
def alone_ : Nat → List Call → Prop := fun k A => k = 1 ∧ porterP.Ok (evs A)
/-- a stranger with the number 0, and a porter with the number 1; nothing has happened yet -/
def two : Town := fun x => if x = 0 then some .wild else if x = 1 then some (.known (fresh 1 false)) else none
/-- **The porter answers somebody**: there are steps in which the stranger knocks and is answered.  So the theorems aren't true only because nobody ever is -/
theorem porter_can (kn : Nat → Bool) : ∃ C B C' B', NSteps kn alone_ two (fun _ => 0) [] [10] C B ∧ NStep kn alone_ C B 1 [] [] C' B' ∧ Answers 1 C 1 C' 0 := by
  have s0 : NSteps kn alone_ two (fun _ => 0) [] [] two (fun _ => 0) := .nil
  have s1 := s0.snoc (q := 1) (i := []) (o := [10]) ⟨.own (V := .known (fresh 1 false)) rfl (.put (n := 10) rfl (by decide) ⟨rfl, _, rfl⟩), .other rfl rfl (.inr ⟨_, rfl, by decide, by decide⟩)⟩
  have s2 := s1.snoc (q := 0) (i := []) (o := []) (B2 := Notes.knock (fun _ => 0) 1 0) ⟨.own (V := .wild) rfl (.wild (o := some .wild) (.inr rfl)), .strange rfl (fun x ne => by
    by_cases h : x = 1
    · subst h; exact .inr ⟨nofun, rfl⟩
    · exact .inl (if_neg h)) (by decide) fun _ => rfl⟩
  have s3 := s2.snoc (q := 1) (i := []) (o := []) ⟨.own rfl (.called (w := 1) rfl (by decide) (by decide) ⟨rfl, _, rfl⟩), .called rfl (by decide) rfl⟩
  exact ⟨_, _, _, _, s3, ⟨.own rfl (.knocks (to := 0) (r := 0) rfl (by decide) (.inl rfl) ⟨rfl, _, rfl⟩), .knocks rfl (fun h => by cases h) rfl⟩, _, _, 0, rfl, rfl, rfl, rfl⟩
end Many.Mixed.Porter
#print axioms Many.Mixed.Porter.porter_can
#print axioms Many.Mixed.Porter.Listed.steps
#print axioms Many.Mixed.Porter.listed_true
#print axioms Many.Mixed.Porter.answers_true
#print axioms Many.Mixed.Porter.Answers.off
#print axioms Many.Mixed.Porter.knock_lists
