-- SPDX-License-Identifier: Apache-2.0
/-
  A rule for proofs about programs that work together on the kernel: **one proof for each program**, and what they agree on.  And the kernel with strangers: programs about which nothing is known.

  The machine with processes of `Many.lean` is for programs whose instructions are all known.  `Act` is that machine and one thing more: if it isn't known how a process goes on, then from then on it may be in any state, and do to the others whatever a process can do to others: send any words into an open window, start any process, write and read anything, and be over.  `Strangers.lean` has the proof that the kernel lets nobody do more.
  A `Pact` says what the programs agree on: an invariant for each process, which speaks of this process only and of a ghost state; how each of them may change the ghost state; and what a message and a new process mean there.  `Keeps` is what has to be proved of one process: of its own steps, and of its own invariant when others do something.
  The rule (`Pact.holds`) is the law of interference of `Rely.lean`, in the algebra of relations on ghost state, wire and processes: the processes are a sum, and a run is the star of this sum.
  `Pact.complete`: nothing is lost.  Whatever is true of all runs can be proved in this way.  The pact in that proof has the whole machine as its ghost state, so it shows that the rule is strong enough, not that it is always convenient.

    Part 1  what a process does with itself, and to others (`Self`, `deliver`, `child`)        Part 4  the rule (`guar`, `own_act`, `others_rest`, `holds`)
    Part 2  strangers (`Act`, `Acts`)                                                          Part 5  nothing is lost (`whole`, `complete`)
    Part 3  the pact (`Pact`, `Lets`, `Keeps`)                                                 Part 6  programs that are known (`Self.op`, `Self.call0` to `Self.call11`)

  `Act.others`: what one process notices of a step of another one, in one line: nothing, or that a message has come into its open window, and then it can know from whom (`sender_deliver`).
  `Acts.signs`: whoever asks the kernel who has sent a message is told the truth, whatever strangers do.
  Main theorems: `Pact.holds`, `Pact.complete`, `Acts.signs`.  Examples: `Relay.lean` (two programs that are known, and one of them among strangers).
  To be trusted, for programs that are run: nothing here but what `asm/OpenRuns.lean` says about it; that the kernel does no more than `Act` is proved.
-/
import Rely
import Many
set_option autoImplicit false
set_option linter.unusedVariables false
namespace Many
open Machine (Word Reg Flags St)
open MIR.Calls.Paging.Process.Trap (Io)
open Solo (View flagsOf)
open OneCpu (W)
open FailKAT (Rel RTC relKAT J)

/-! ## Part 1. What a process does with itself, and to others -/
/-- **what a process does with itself**, whoever else is there: a step that changes nobody else; `none`: it is over -/
inductive Self (q : Nat) (T : Task) : List Io → Option Task → Prop
  | own {e v} : Solo.Step T.v e v → Self q T e (some { T with v := v })
  | more {v} : More T.v v → Self q T [] (some { T with v := v })
  | opens : T.v.calls → T.v.st.g 0 = 2 → arg T.v 5 < 2 ^ 47 → arg T.v 5 % 8 = 0 → arg T.v 4 ≤ 512 → Self q T [] (some (T.opened (T.v.back 0) (arg T.v 5) (arg T.v 4)))
  | opens_not {a : Word} : T.v.calls → T.v.st.g 0 = 2 → 2 ^ 47 ≤ arg T.v 5 ∨ arg T.v 5 % 8 ≠ 0 ∨ 512 < arg T.v 4 → a ≠ 0 → a.toNat < 100 → Self q T [] (some { T with v := T.v.back a })
  | itself {f} {a : Word} : T.v.calls → T.v.st.g 0 = 3 → arg T.v 5 = q → 0 < arg T.v 3 → arg T.v 3 ≤ T.len → ¬ T.bars q → a.toNat < 100 → (∀ x : Word, x.toNat < T.at_ ∨ T.at_ + 8 * arg T.v 3 ≤ x.toNat → f x = T.v.st.mem x) →
      Self q T [] (some ⟨{ T.v.back a with st := { (T.v.back a).st with mem := f } }, q + 1, 0, T.only⟩)
  | starts_not {a : Word} : T.v.calls → T.v.st.g 0 = 0 → 16 ≤ a.toNat → a.toNat < 100 → Self q T [] (some { T with v := T.v.back a })
  | asks : T.v.calls → T.v.st.g 0 = 11 → Self q T [] (some { T with v := T.v.back (W T.sender) })
  | admits : T.v.calls → T.v.st.g 0 = 14 → Self q T [] (some { T with v := T.v.back 0, only := min (arg T.v 5) 16 })
  | admits_not : T.v.calls → T.v.st.g 0 = 14 → arg T.v 5 < 16 → Self q T [] (some { T with v := T.v.back 4 })
  | quits : T.v.calls → T.v.st.g 0 = 6 → Self q T [] none
/-- the bytes from the address `src` on -/
def bytes (v : View) (src : Nat) : Nat → BitVec 8 := fun k => v.st.mem (W (src + k))
/-- **a message has come in from the process `c`**: `j` words, the bytes `m`, at the beginning of the window of `R`, which is closed now, by `c` -/
def Task.deliver (R : Task) (c j : Nat) (m : Nat → BitVec 8) : Task :=
  ⟨{ R.v with st := { R.v.st with mem := fun x => if R.at_ ≤ x.toNat ∧ x.toNat < R.at_ + 8 * j then m (x.toNat - R.at_) else R.v.st.mem x } }, c + 1, 0, R.only⟩
/-- **a new process**: it begins at `pc`, in a page with the bytes `m` -/
def child (pc : Nat) (m : Nat → BitVec 8) : Task where
  v := { st := ⟨fun _ => 0, flagsOf (W 514), fun a => if a.toNat / 4096 = pc / 4096 then m (a.toNat % 4096) else 0⟩
         ip := W pc
         rd := fun a => decide (a.toNat / 4096 = pc / 4096)
         wr := fun _ => false
         ex := fun a => decide (a.toNat / 4096 = pc / 4096) }
  at_ := 0
  len := 0
  only := 16
theorem got_deliver (R : Task) (v : View) (src c j : Nat) : (⟨got R.v v src R.at_ j, c + 1, 0, R.only⟩ : Task) = R.deliver c j (bytes v src) := rfl
/-- **the receiver can know who has sent it**: what service 11 answers then is the number of the sender, whatever the message says -/
theorem sender_deliver (R : Task) (c j : Nat) (m : Nat → BitVec 8) : (R.deliver c j m).sender = c := by unfold Task.sender; rw [if_pos ⟨rfl, Nat.succ_ne_zero c⟩]; rfl
theorem newborn_child (v : View) (pc y : Nat) : (⟨newborn v pc y, 0, 0, 16⟩ : Task) = child pc (bytes v (y * 4096)) := rfl

/-! ## Part 2. Strangers: programs whose instructions aren't known -/
/-- **One step of all processes, if some of them are strangers.**  As long as it is known how a process goes on, its step is one of `Step`.  If it isn't (an instruction that isn't in the model, or one that isn't allowed), **nothing is known about this process any more**: it may have any registers, any memory, any window, and be over (`o`).
    But what it does to others is still one of these: nothing; a character that it writes or reads; a message of any words, to a process whose window is open, for this process too, and into this window only, and it can't hide that it is the sender; a new process, with any page -/
inductive Act (N : Net) (q : Nat) : List Io → Net → Prop
  | step {e N'} : Step N q e N' → Act N q e N'
  | alone {T o} : N q = some T → ¬ T.v.Known → Act N q [] (N.put q o)
  | speaks {T o} (x : Io) : N q = some T → ¬ T.v.Known → Act N q [x] (N.put q o)
  | sends {T R o x j m} : N q = some T → ¬ T.v.Known → x ≠ q → N x = some R → ¬ R.bars q → 0 < R.len → j ≤ R.len → (∀ i, i < 8 * j → R.v.wr (W (R.at_ + i)) = true) → Act N q [] ((N.put q o).put x (some (R.deliver q j m)))
  | starts {T o i pc m} : N q = some T → ¬ T.v.Known → i < 16 → N i = none → Act N q [] ((N.put q o).put i (some (child pc m)))
/-- any number of steps, of anybody -/
inductive Acts (N : Net) : List Io → Net → Prop
  | nil : Acts N [] N
  | snoc {l N1 q e N2} : Acts N l N1 → Act N1 q e N2 → Acts N (l ++ e) N2
theorem Acts.trans {a b c : Net} {l l' : List Io} (h : Acts a l b) (g : Acts b l' c) : Acts a (l ++ l') c := by
  induction g with
  | nil => rw [List.append_nil]; exact h
  | snoc _ s ih => rw [← List.append_assoc]; exact .snoc ih s
/-- if everything is known, it is the machine as before -/
theorem Steps.acts {N N' : Net} {l} (h : Steps N l N') : Acts N l N' := by
  induction h with
  | nil => exact .nil
  | snoc _ s ih => exact .snoc ih (.step s)
theorem Act.known {N N' : Net} {q e} (K : N.Known) (h : Act N q e N') : Step N q e N' := by
  cases h with
  | step h => exact h
  | alone t n => exact absurd (K q _ t) n
  | speaks _ t n => exact absurd (K q _ t) n
  | sends t n => exact absurd (K q _ t) n
  | starts t n => exact absurd (K q _ t) n
theorem Acts.safe {N N' : Net} {l} (S : Safe N) (h : Acts N l N') : Steps N l N' := by
  induction h with
  | nil => exact .nil
  | snoc _ s ih => exact .snoc ih (s.known (S _ _ ih))

/-- **What a process notices of a step of another one**, known or not: nothing, or that a message has come into its open window, from that one, which may use it -/
theorem Act.others {N N' : Net} {q x : Nat} {e : List Io} {T : Task} (g : Act N q e N') (ne : q ≠ x) (t : N x = some T) : N' x = some T ∨ ¬ T.bars q ∧ 0 < T.len ∧ ∃ j m, j ≤ T.len ∧ N' x = some (T.deliver q j m) := by
  have one : ∀ {o}, N.put q o x = some T := (put_ne (Ne.symm ne)).trans t
  have new : ∀ {i o o'}, N i = none → (N.put q o).put i o' x = some T := fun {i o o'} no => by
    have : x ≠ i := fun h => by rw [← h, t] at no; cases no
    rw [put_ne this]; exact one
  have msg : ∀ {y R o k b}, N y = some R → ¬ R.bars q → 0 < R.len → k ≤ R.len → (N.put q o).put y (some (R.deliver q k b)) x = some T ∨ ¬ T.bars q ∧ 0 < T.len ∧ ∃ j m, j ≤ T.len ∧ (N.put q o).put y (some (R.deliver q k b)) x = some (T.deliver q j m) := fun {y R o k b} to nb l0 jl => by
    by_cases h : x = y
    · subst h; cases t.symm.trans to
      exact .inr ⟨nb, l0, k, b, jl, put_same⟩
    · exact .inl ((put_ne h).trans one)
  cases g with
  | alone => exact .inl one
  | speaks => exact .inl one
  | sends _ _ _ to nb l0 jl => exact msg to nb l0 jl
  | starts _ _ _ no => exact .inl (new no)
  | step g =>
    cases g with
    | @sends T' R j a t' c r n to _ _ a3 a4 nb _ a6 =>
      have jl : j ≤ R.len := by rcases a6 with h | h <;> omega
      exact msg (b := bytes T'.v (arg T'.v 4)) to nb (by omega) jl
    | starts _ _ _ _ no => exact .inl (new no)
    | _ => exact .inl one

/-- **A window that only one process may use stays as it is, whoever else is there**, known or not: what another process than the two does changes nothing of its owner, so the window is still open, and the memory in it is as it was.  (`T.only` is the number of the process that may use it; `Act.others` says what that one can do) -/
theorem Act.spares {N N' : Net} {x q : Nat} {e : List Io} {T : Task} (g : Act N x e N') (ne : x ≠ q) (t : N q = some T) (o : T.only ≠ 16) (nc : x ≠ T.only) : N' q = some T :=
  (g.others ne t).resolve_right fun h => h.1 ⟨o, Ne.symm nc⟩

/-! ### Who has sent a message, known -/
theorem sender_window (v : View) (a n : Nat) : (Task.window v a n).sender = 16 := by
  unfold Task.window Task.sender; dsimp only
  by_cases h : n = 0
  · rw [if_neg (fun g => g.2 (if_pos h))]
  · rw [if_neg (fun g => h g.1)]
theorem sender_opened (T : Task) (v : View) (a n : Nat) : (T.opened v a n).sender = 16 := sender_window v a n
theorem sender_child (pc : Nat) (m : Nat → BitVec 8) : (child pc m).sender = 16 := if_neg fun h => h.2 rfl
/-- **in this step of `q`, from `N` to `N'`, a message of `q` comes into the window of `c`**, which was open; or `q` is `c`, and it sends a message to itself -/
def Comes (N : Net) (q : Nat) (N' : Net) (c : Nat) : Prop := q ≠ c ∧ (∃ T j m, N c = some T ∧ 0 < T.len ∧ j ≤ T.len ∧ N' c = some (T.deliver q j m)) ∨ q = c ∧ ∃ T, N c = some T ∧ T.v.calls ∧ T.v.st.g 0 = 3 ∧ arg T.v 5 = c
/-- it isn't known how the process `c` goes on -/
def Strange (N : Net) (c : Nat) : Prop := ∃ T, N c = some T ∧ ¬ T.v.Known
/-- **How what service 11 answers to `c` can change** in one step, of anybody: if afterwards it is the number `q`, then it was so before; or it was `q` that has done the step, and has sent the message; or `c` is a stranger, about which nothing is known anyway -/
theorem Act.signs {N N' : Net} {x c q : Nat} {e : List Io} {T' : Task} (g : Act N x e N') (t' : N' c = some T') (s : T'.sender = q) (lt : q < 16) : (∃ T, N c = some T ∧ T.sender = q) ∨ x = q ∧ Comes N q N' c ∨ x = c ∧ Strange N c := by
  by_cases xc : x = c
  · subst xc
    cases g with
    | step g =>
      refine (?_ : _ ∨ _).imp id .inl
      have keep : ∀ {T : Task} {v : View} {M : Net}, N x = some T → M x = some { T with v := v } → M x = some T' → (∃ T, N x = some T ∧ T.sender = q) ∨ x = q ∧ Comes N q M x := fun {T v M} t a b => by
        cases a.symm.trans b; exact .inl ⟨T, t, s⟩
      cases g with
      | own t => exact keep t put_same t'
      | more t => exact keep t put_same t'
      | opens t => cases (show _ = some T' from put_same.symm.trans t'); rw [sender_opened] at s; omega
      | opens_not t => exact keep t put_same t'
      | sends t _ _ ne => exact keep t ((put_ne (Ne.symm ne)).trans put_same) t'
      | sends_not t => exact keep t put_same t'
      | @itself T f a t c r a5 a b nb d e' =>
        have h : some (⟨_, x + 1, 0, T.only⟩ : Task) = some T' := put_same.symm.trans t'
        have e : x = q := by rw [← s, ← Option.some.inj h]; unfold Task.sender; rw [if_pos ⟨rfl, Nat.succ_ne_zero x⟩]; rfl
        exact .inr ⟨e, .inr ⟨e.symm, T, t, c, r, a5⟩⟩
      | @starts T i t _ _ _ no =>
        have ne : x ≠ i := fun h => by rw [h, no] at t; cases t
        exact keep t ((put_ne ne).trans put_same) t'
      | starts_not t => exact keep t put_same t'
      | asks t => exact keep t put_same t'
      | admits t => cases (show _ = some T' from put_same.symm.trans t'); exact .inl ⟨_, t, s⟩
      | admits_not t => exact keep t put_same t'
      | quits t => rw [put_same] at t'; cases t'
    | alone t n => exact .inr (.inr ⟨rfl, _, t, n⟩)
    | speaks _ t n => exact .inr (.inr ⟨rfl, _, t, n⟩)
    | sends t n => exact .inr (.inr ⟨rfl, _, t, n⟩)
    | starts t n => exact .inr (.inr ⟨rfl, _, t, n⟩)
  · cases t : N c with
    | some T =>
      rcases g.others xc t with h | ⟨_, l0, j, m, jl, h⟩
      · cases h.symm.trans t'; exact .inl ⟨_, rfl, s⟩
      · have e : x = q := by rw [← s, ← Option.some.inj (h.symm.trans t'), sender_deliver]
        subst e
        exact .inr (.inl ⟨rfl, .inl ⟨xc, T, j, m, t, l0, jl, h⟩⟩)
    | none =>
      exfalso
      have new : ∀ {o : Option Task} {i pc m}, (N.put x o).put i (some (child pc m)) c = some T' → False := fun {o i pc m} h => by
        by_cases ci : c = i
        · subst ci; rw [put_same] at h; rw [← Option.some.inj h, sender_child] at s; omega
        · rw [put_ne ci, put_ne (Ne.symm xc), t] at h; cases h
      have one : ∀ {o : Option Task}, (N.put x o) c = some T' → False := fun h => by rw [put_ne (Ne.symm xc), t] at h; cases h
      have msg : ∀ {o o' : Option Task} {y R}, N y = some R → (N.put x o).put y o' c = some T' → False := fun {o o' y R} to h => by
        have : c ≠ y := fun e => by rw [← e, t] at to; cases to
        rw [put_ne this] at h; exact one h
      cases g with
      | alone => exact one t'
      | speaks => exact one t'
      | sends _ _ _ to => exact msg to t'
      | starts => exact new t'
      | step g =>
        cases g with
        | sends _ _ _ _ to => exact msg to t'
        | @starts T i => exact new (pc := arg T.v 5) (m := bytes T.v (arg T.v 4 / 4096 * 4096)) t'
        | _ => exact one t'
/-- **Nobody can pretend to be somebody else**, whoever is there, known or not.  If service 11 would now answer `q` to the process `c`, then that was so at the beginning; or at some moment in between `q` itself has sent a message into the window of `c`, which was open; or there was a moment at which `c` was a stranger -/
theorem Acts.signs {N N' : Net} {l : List Io} (h : Acts N l N') {c q : Nat} (lt : q < 16) : ∀ {T' : Task}, N' c = some T' → T'.sender = q →
    (∃ T, N c = some T ∧ T.sender = q) ∨ ∃ l1 N1 x e N2 l2, Acts N l1 N1 ∧ Act N1 x e N2 ∧ Acts N2 l2 N' ∧ (x = q ∧ Comes N1 q N2 c ∨ x = c ∧ Strange N1 c) := by
  induction h with
  | nil => exact fun t s => .inl ⟨_, t, s⟩
  | snoc h g ih =>
    intro T' t' s
    rcases g.signs t' s lt with ⟨T, t, s⟩ | k
    · rcases ih t s with k | ⟨l1, N1, x, e, N2, l2, a, b, c, d⟩
      · exact .inl k
      · exact .inr ⟨l1, N1, x, e, N2, _, a, b, c.snoc g, d⟩
    · exact .inr ⟨_, _, _, _, _, [], h, g, .nil, k⟩

/-! ## Part 3. The pact -/
/-- **What the programs agree on**, with the ghost state `Γ`, which no program has, but the proofs -/
structure Pact (Γ : Type) where
  /-- what is true of the process `q`, or of its absence: its **own** invariant -/
  inv : Nat → Γ → Option Task → Prop
  /-- what has been written and read so far -/
  wire : Γ → List Io → Prop
  /-- how the process `q` may change the ghost state -/
  may : Nat → Γ → Γ → Prop
  /-- ... when it sends a message to another one: `j` words, the bytes `m` -/
  mail : Nat → Nat → Γ → Γ → Nat → (Nat → BitVec 8) → Prop
  /-- ... when it starts another one: where it begins, and its page -/
  birth : Nat → Nat → Γ → Γ → Nat → (Nat → BitVec 8) → Prop
/-- the pact lets the process `q` do, from the state `γ` on, whatever a stranger can do -/
structure Pact.Lets {Γ : Type} (P : Pact Γ) (n q : Nat) (γ : Γ) (l : List Io) : Prop where
  alone : ∀ o, ∃ γ', P.wire γ' l ∧ P.may q γ γ' ∧ P.inv q γ' o
  speaks : ∀ x o, ∃ γ', P.wire γ' (l ++ [x]) ∧ P.may q γ γ' ∧ P.inv q γ' o
  sends : ∀ {x R j} m o, x ≠ q → x < n → P.inv x γ (some R) → ¬ R.bars q → 0 < R.len → j ≤ R.len → (∀ i, i < 8 * j → R.v.wr (W (R.at_ + i)) = true) → ∃ γ', P.wire γ' l ∧ P.mail q x γ γ' j m ∧ P.inv q γ' o
  starts : ∀ {i} pc m o, i < 16 → i ≠ q → P.inv i γ none → ∃ γ', P.wire γ' l ∧ P.birth q i γ γ' pc m ∧ P.inv q γ' o
/-- **What has to be proved of the process `q`**: its own steps, and what others may do to it.  No other program occurs here; of the process that gets a message, only its invariant -/
structure Pact.Keeps {Γ : Type} (P : Pact Γ) (n q : Nat) : Prop where
  /-- its own steps -/
  own : ∀ {γ l T e T'}, P.wire γ l → P.inv q γ (some T) → Self q T e T' → ∃ γ', P.wire γ' (l ++ e) ∧ P.may q γ γ' ∧ P.inv q γ' T'
  /-- it sends a message, and `j` words arrive -/
  sends : ∀ {γ l T R j} {a : Word}, P.wire γ l → P.inv q γ (some T) → T.v.calls → T.v.st.g 0 = 3 → arg T.v 5 ≠ q → arg T.v 5 < n → P.inv (arg T.v 5) γ (some R) → arg T.v 4 < 2 ^ 47 → arg T.v 4 % 8 = 0 → 0 < arg T.v 3 → arg T.v 3 ≤ R.len → ¬ R.bars q → a.toNat < 100 →
    (a = 0 ∧ j = arg T.v 3 ∨ a ≠ 0 ∧ j < arg T.v 3 ∧ (T.v.rd (W (arg T.v 4 + 8 * j)) = false ∨ R.v.wr (W (R.at_ + 8 * j)) = false)) → (∀ i, i < 8 * j → T.v.rd (W (arg T.v 4 + i)) = true ∧ R.v.wr (W (R.at_ + i)) = true) →
    ∃ γ', P.wire γ' l ∧ P.mail q (arg T.v 5) γ γ' j (bytes T.v (arg T.v 4)) ∧ P.inv q γ' (some { T with v := T.v.back a })
  /-- ... or it is refused -/
  refused : ∀ {γ l T} {a : Word}, P.wire γ l → P.inv q γ (some T) → T.v.calls → T.v.st.g 0 = 3 → (arg T.v 5 < n → ∃ o, P.inv (arg T.v 5) γ o ∧ ∀ R, o = some R → 2 ^ 47 ≤ arg T.v 4 ∨ arg T.v 4 % 8 ≠ 0 ∨ arg T.v 3 = 0 ∨ R.len < arg T.v 3 ∨ R.bars q) → a ≠ 0 → a.toNat < 100 →
    ∃ γ', P.wire γ' l ∧ P.may q γ γ' ∧ P.inv q γ' (some { T with v := T.v.back a })
  /-- it starts a process -/
  starts : ∀ {γ l T i}, P.wire γ l → P.inv q γ (some T) → T.v.calls → T.v.st.g 0 = 0 → i < 16 → i ≠ q → P.inv i γ none → arg T.v 5 < 2 ^ 47 → (∀ a : Word, a.toNat / 4096 = arg T.v 4 / 4096 → T.v.rd a = true) →
    ∃ γ', P.wire γ' l ∧ P.birth q i γ γ' (arg T.v 5) (bytes T.v (arg T.v 4 / 4096 * 4096)) ∧ P.inv q γ' (some { T with v := T.v.back (W i) })
  /-- if it isn't known how it goes on, it may do anything that a stranger can do.  For a program that is known there is nothing to show here -/
  stranger : ∀ {γ l T}, P.wire γ l → P.inv q γ (some T) → ¬ T.v.Known → P.Lets n q γ l
  /-- a message comes in from `p`, which may use the window -/
  receives : ∀ {p γ γ' j m R}, p ≠ q → p < n → P.mail p q γ γ' j m → P.inv q γ (some R) → ¬ R.bars p → 0 < R.len → j ≤ R.len → (∀ i, i < 8 * j → R.v.wr (W (R.at_ + i)) = true) → P.inv q γ' (some (R.deliver p j m))
  /-- it is started by `p` -/
  begins : ∀ {p γ γ' pc m}, p ≠ q → p < n → P.birth p q γ γ' pc m → P.inv q γ none → P.inv q γ' (some (child pc m))
  /-- **the others do something**: that doesn't touch what is true of `q` -/
  rests : ∀ {p γ γ' o}, p ≠ q → p < n → (P.may p γ γ' ∨ (∃ x j m, x ≠ q ∧ P.mail p x γ γ' j m) ∨ ∃ i pc m, i ≠ q ∧ P.birth p i γ γ' pc m) → P.inv q γ o → P.inv q γ' o
/-- only the numbers below `n` are used; in the kernel `n` is 16 -/
def Net.Few (n : Nat) (N : Net) : Prop := ∀ q, n ≤ q → N q = none


/-! ## Part 4. The rule -/
namespace Pact
variable {Γ : Type} (P : Pact Γ) (n : Nat)
/-- the states of the proof: the ghost state, the wire, the processes -/
abbrev Sts (Γ : Type) := Γ × List Io × Net
/-- a step of the process `q` -/
def moves (q : Nat) : Rel (Sts Γ) := fun a b => b.1 = a.1 ∧ ∃ e, b.2.1 = a.2.1 ++ e ∧ Act a.2.2 q e b.2.2
/-- **what the process `q` guarantees**: how its step may look to the others -/
def guar (q : Nat) : Rel (Sts Γ) := fun a b =>
  P.may q a.1 b.1 ∧ (∀ x, x ≠ q → b.2.2 x = a.2.2 x) ∨
  (∃ x R j m, x ≠ q ∧ a.2.2 x = some R ∧ P.mail q x a.1 b.1 j m ∧ ¬ R.bars q ∧ 0 < R.len ∧ j ≤ R.len ∧ (∀ i, i < 8 * j → R.v.wr (W (R.at_ + i)) = true) ∧ b.2.2 x = some (R.deliver q j m) ∧ ∀ y, y ≠ q → y ≠ x → b.2.2 y = a.2.2 y) ∨
  ∃ i pc m, i ≠ q ∧ a.2.2 i = none ∧ P.birth q i a.1 b.1 pc m ∧ b.2.2 i = some (child pc m) ∧ ∀ y, y ≠ q → y ≠ i → b.2.2 y = a.2.2 y
/-- forgets the ghost state -/
def forget : Rel (Sts Γ) := fun a b => b.2 = a.2
def common : Sts Γ → Prop := fun a => P.wire a.1 a.2.1 ∧ a.2.2.Few n
def mine (q : Nat) : Sts Γ → Prop := fun a => P.inv q a.1 (a.2.2 q)
abbrev procs (n : Nat) : List Nat := List.range n
variable {P} {n : Nat}
theorem each_iff {S : Type} {i : Nat → S → Prop} {a : S} : ∀ {l : List Nat}, FailKAT.Rely.each i l a ↔ ∀ q ∈ l, i q a
  | [] => ⟨fun _ _ h => absurd h List.not_mem_nil, fun _ => trivial⟩
  | q :: l => by
    show i q a ∧ FailKAT.Rely.each i l a ↔ _
    rw [each_iff]; simp
theorem sum_iff {S : Type} {f : Nat → Rel S} {a b : S} : ∀ {l : List Nat}, (@FailKAT.Rely.sum (Rel S) (S → Prop) Nat _ (relKAT S) f l) a b ↔ ∃ q ∈ l, f q a b
  | [] => ⟨fun h => h.elim, fun ⟨_, h, _⟩ => absurd h List.not_mem_nil⟩
  | q :: l => by
    show f q a b ∨ @FailKAT.Rely.sum (Rel S) (S → Prop) Nat _ (relKAT S) f l a b ↔ _
    rw [sum_iff]; simp
theorem few_step (n16 : 16 ≤ n) {N N' : Net} {q e} (F : N.Few n) (g : Step N q e N') : q < n ∧ N'.Few n := by
  have lt : ∀ {x T}, N x = some T → x < n := fun {x T} h => by
    refine Decidable.byContradiction fun c => ?_
    rw [F x (by omega)] at h; cases h
  have one : ∀ {M : Net} {x T}, M.Few n → x < n → (M.put x T).Few n := fun f l y h => by rw [put_ne (by omega)]; exact f y h
  cases g with
  | sends a _ _ _ b => exact ⟨lt a, one (one F (lt a)) (lt b)⟩
  | starts a _ _ b => exact ⟨lt a, one (one F (lt a)) (by omega)⟩
  | _ => exact ⟨lt ‹_›, one F (lt ‹_›)⟩
theorem few_act (n16 : 16 ≤ n) {N N' : Net} {q e} (F : N.Few n) (g : Act N q e N') : q < n ∧ N'.Few n := by
  have lt : ∀ {x T}, N x = some T → x < n := fun {x T} h => by
    refine Decidable.byContradiction fun c => ?_
    rw [F x (by omega)] at h; cases h
  have one : ∀ {M : Net} {x T}, M.Few n → x < n → (M.put x T).Few n := fun f l y h => by rw [put_ne (by omega)]; exact f y h
  cases g with
  | step g => exact few_step n16 F g
  | alone t => exact ⟨lt t, one F (lt t)⟩
  | speaks _ t => exact ⟨lt t, one F (lt t)⟩
  | sends t _ _ to => exact ⟨lt t, one (one F (lt t)) (lt to)⟩
  | starts t _ i16 => exact ⟨lt t, one (one F (lt t)) (by omega)⟩
/-- a step of `q` while all invariants hold: it is one that `q` guarantees, for some ghost state -/
theorem own_step (n16 : 16 ≤ n) (K : ∀ q, q < n → P.Keeps n q) {γ l N q e N'} (w : P.wire γ l) (F : N.Few n) (I : ∀ q, q < n → P.inv q γ (N q)) (g : Step N q e N') :
    ∃ γ', P.guar q (γ, l, N) (γ', l ++ e, N') ∧ P.wire γ' (l ++ e) ∧ P.inv q γ' (N' q) := by
  have lq := (few_step n16 F g).1
  have k := K q lq
  have iq := I q lq
  have alone : ∀ {T e T'}, N q = some T → Self q T e T' → ∃ γ', P.guar q (γ, l, N) (γ', l ++ e, N.put q T') ∧ P.wire γ' (l ++ e) ∧ P.inv q γ' (N.put q T' q) := fun t o => by
    rw [t] at iq
    obtain ⟨γ', a, b, c⟩ := k.own w iq o
    exact ⟨γ', .inl ⟨b, fun x n => put_ne n⟩, a, by rw [put_same]; exact c⟩
  have lt : ∀ {x T}, N x = some T → x < n := fun {x T} h => by
    refine Decidable.byContradiction fun c => ?_
    rw [F x (by omega)] at h; cases h
  cases g with
  | own t s => exact alone t (.own s)
  | more t s => exact alone t (.more s)
  | opens t a b c d e => exact alone t (.opens a b c d e)
  | opens_not t a b c d e => exact alone t (.opens_not a b c d e)
  | itself t a b c d e f g h => exact alone t (.itself a b c d e f g h)
  | starts_not t a b c d => exact alone t (.starts_not a b c d)
  | asks t a b => exact alone t (.asks a b)
  | admits t a b => exact alone t (.admits a b)
  | admits_not t a b c => exact alone t (.admits_not a b c)
  | quits t a b => exact alone t (.quits a b)
  | sends_not t a b c d e =>
    rw [t] at iq
    obtain ⟨γ', x, y, z⟩ := k.refused w iq a b (fun lt => ⟨_, I _ lt, fun R h => c R h⟩) d e
    rw [List.append_nil]
    exact ⟨γ', .inl ⟨y, fun x n => put_ne n⟩, x, by rw [put_same]; exact z⟩
  | @sends T R j a t c r ne to a1 a2 a3 a4 nb a5 a6 a7 =>
    rw [t] at iq
    have iR := I _ (lt to)
    rw [to] at iR
    obtain ⟨γ', x, y, z⟩ := k.sends w iq c r ne (lt to) iR a1 a2 a3 a4 nb a5 a6 a7
    have jl : j ≤ R.len := by rcases a6 with h | h <;> omega
    rw [List.append_nil]
    refine ⟨γ', .inr (.inl ⟨_, R, j, _, ne, to, y, nb, Nat.lt_of_lt_of_le a3 a4, jl, fun i h => (a7 i h).2, put_same, fun y n m => (put_ne m).trans (put_ne n)⟩), x, ?_⟩
    rw [put_ne (Ne.symm ne), put_same]; exact z
  | @starts T i t c r i16 no a1 a2 =>
    rw [t] at iq
    have iR := I _ (by omega : i < n)
    rw [no] at iR
    have ne : i ≠ q := fun h => by rw [h, t] at no; cases no
    obtain ⟨γ', x, y, z⟩ := k.starts w iq c r i16 ne iR a1 a2
    rw [List.append_nil]
    refine ⟨γ', .inr (.inr ⟨i, _, _, ne, no, y, put_same, fun y n m => (put_ne m).trans (put_ne n)⟩), x, ?_⟩
    rw [put_ne (Ne.symm ne), put_same]; exact z
/-- ... and of a stranger -/
theorem own_act (n16 : 16 ≤ n) (K : ∀ q, q < n → P.Keeps n q) {γ l N q e N'} (w : P.wire γ l) (F : N.Few n) (I : ∀ q, q < n → P.inv q γ (N q)) (g : Act N q e N') :
    ∃ γ', P.guar q (γ, l, N) (γ', l ++ e, N') ∧ P.wire γ' (l ++ e) ∧ P.inv q γ' (N' q) := by
  have lq := (few_act n16 F g).1
  have iq := I q lq
  have lt : ∀ {x T}, N x = some T → x < n := fun {x T} h => by
    refine Decidable.byContradiction fun c => ?_
    rw [F x (by omega)] at h; cases h
  cases g with
  | step g => exact own_step n16 K w F I g
  | @alone T o t nk =>
    rw [t] at iq
    obtain ⟨γ', a, b, c⟩ := ((K q lq).stranger w iq nk).alone o
    rw [List.append_nil]
    exact ⟨γ', .inl ⟨b, fun x n => put_ne n⟩, a, by rw [put_same]; exact c⟩
  | @speaks T o x t nk =>
    rw [t] at iq
    obtain ⟨γ', a, b, c⟩ := ((K q lq).stranger w iq nk).speaks x o
    exact ⟨γ', .inl ⟨b, fun x n => put_ne n⟩, a, by rw [put_same]; exact c⟩
  | @sends T R o x j m t nk ne to nb l0 jl wr =>
    rw [t] at iq
    have iR := I _ (lt to)
    rw [to] at iR
    obtain ⟨γ', a, b, c⟩ := ((K q lq).stranger w iq nk).sends m o ne (lt to) iR nb l0 jl wr
    rw [List.append_nil]
    refine ⟨γ', .inr (.inl ⟨_, R, j, _, ne, to, b, nb, l0, jl, wr, put_same, fun y n m => (put_ne m).trans (put_ne n)⟩), a, ?_⟩
    rw [put_ne (Ne.symm ne), put_same]; exact c
  | @starts T o i pc m t nk i16 no =>
    rw [t] at iq
    have iR := I _ (by omega : i < n)
    rw [no] at iR
    have ne : i ≠ q := fun h => by rw [h, t] at no; cases no
    obtain ⟨γ', a, b, c⟩ := ((K q lq).stranger w iq nk).starts pc m o i16 ne iR
    rw [List.append_nil]
    refine ⟨γ', .inr (.inr ⟨i, _, _, ne, no, b, put_same, fun y n m => (put_ne m).trans (put_ne n)⟩), a, ?_⟩
    rw [put_ne (Ne.symm ne), put_same]; exact c
/-- what `q` guarantees keeps the invariant of every other process -/
theorem others_rest (K : ∀ q, q < n → P.Keeps n q) {p q : Nat} (lp : p < n) (lq : q < n) (ne : p ≠ q) {a b : Sts Γ} (g : P.guar q a b) (i : P.mine p a) : P.mine p b := by
  have k := K p lp
  rcases g with ⟨m, h⟩ | ⟨x, R, j, m, xq, t, M, nb, l0, jl, wr, t', h⟩ | ⟨i', pc, m, xq, t, M, t', h⟩
  · show P.inv p b.1 (b.2.2 p); rw [h p ne]; exact k.rests (Ne.symm ne) lq (.inl m) i
  · show P.inv p b.1 (b.2.2 p)
    by_cases c : p = x
    · subst c; rw [t']; exact k.receives (Ne.symm ne) lq M (t ▸ i) nb l0 jl wr
    · rw [h p ne c]; exact k.rests (Ne.symm ne) lq (.inr (.inl ⟨x, j, m, Ne.symm c, M⟩)) i
  · show P.inv p b.1 (b.2.2 p)
    by_cases c : p = i'
    · subst c; rw [t']; exact k.begins (Ne.symm ne) lq M (t ▸ i)
    · rw [h p ne c]; exact k.rests (Ne.symm ne) lq (.inr (.inr ⟨i', pc, m, Ne.symm c, M⟩)) i
/-- any number of steps are an element of the algebra: the star of the sum of all processes -/
theorem steps_star (n16 : 16 ≤ n) {N0 N : Net} {l : List Io} (F : N0.Few n) (h : Acts N0 l N) (γ : Γ) :
    N.Few n ∧ (@FailKAT.star (Rel (Sts Γ)) (relKAT (Sts Γ)).toWKA (@FailKAT.Rely.sum (Rel (Sts Γ)) (Sts Γ → Prop) Nat _ (relKAT (Sts Γ)) moves (procs n))) (γ, [], N0) (γ, l, N) := by
  induction h with
  | nil => exact ⟨F, .refl _⟩
  | snoc _ g ih =>
    obtain ⟨a, b⟩ := few_act n16 ih.1 g
    exact ⟨b, RTC.snoc ih.2 (sum_iff.2 ⟨_, List.mem_range.2 a, rfl, _, rfl, g⟩)⟩
/-- **The rule for programs that work together**: if each process keeps the pact, then all invariants hold after any number of steps, whoever's turn it was; and there is a history of the ghost state in which each step was one that its process guarantees -/
theorem holds (n16 : 16 ≤ n) (K : ∀ q, q < n → P.Keeps n q) {γ0 : Γ} {N0 N : Net} {l : List Io} (w : P.wire γ0 []) (F : N0.Few n) (I : ∀ q, q < n → P.inv q γ0 (N0 q)) (S : Acts N0 l N) :
    ∃ γ, P.wire γ l ∧ (∀ q, q < n → P.inv q γ (N q)) ∧ RTC (fun a b => ∃ q, q < n ∧ P.guar q a b) (γ0, [], N0) (γ, l, N) := by
  let _ := relKAT (Sts Γ)
  have law := FailKAT.Rely.interference (M := Rel (Sts Γ)) (L := procs n) (c := P.common n) (i := P.mine) (s := moves) (g := P.guar) (h := forget)
    (FailKAT.rel_le.2 fun a b ⟨m, x, y⟩ => y.trans x) (FailKAT.rel_le.2 fun a b e => by cases e; rfl)
    (fun q _ => FailKAT.rel_le.2 fun a b ⟨m, x, y, e, z, t⟩ => ⟨(a.1, b.2), ⟨rfl, e, by rw [← x]; exact z, by rw [← x]; exact t⟩, rfl⟩)
    (fun q _ => FailKAT.rel_le.2 fun a b ⟨m, ⟨m', ⟨e1, c⟩, e2, i⟩, e3, e, z, t⟩ => by
      subst e1 e2
      have i := each_iff.1 i
      obtain ⟨γ', x, y, v⟩ := own_act n16 K c.1 c.2 (fun q h => i q (List.mem_range.2 h)) t
      refine ⟨(γ', b.2), ⟨(γ', b.2), ?_, (γ', b.2), ⟨rfl, ?_, (few_act n16 c.2 t).2⟩, rfl, v⟩, rfl⟩
      · have : b.2 = (a.2.1 ++ e, b.2.2) := Prod.ext z rfl
        rw [this]; exact x
      · show P.wire γ' b.2.1; rw [z]; exact y)
    (fun q hq p hp ne => FailKAT.rel_le.2 fun a b ⟨m, ⟨e, i⟩, g⟩ => by
      subst e
      exact ⟨b, g, rfl, others_rest K (List.mem_range.1 hp) (List.mem_range.1 hq) ne g i⟩)
  obtain ⟨⟨γ, l', N'⟩, ⟨m, x, m', ⟨e1, c⟩, e2, i⟩, y⟩ := FailKAT.rel_le.1 law (γ0, [], N0) (γ0, l, N) ⟨_, ⟨_, ⟨rfl, w, F⟩, rfl, each_iff.2 fun q h => I q (List.mem_range.1 h)⟩, (steps_star n16 F S γ0).2⟩
  subst e1 e2
  cases y
  refine ⟨γ, c.1, fun q h => each_iff.1 i q (List.mem_range.2 h), ?_⟩
  have x : RTC _ _ _ := x
  have conv : ∀ {a b : Sts Γ}, RTC (@FailKAT.Rely.sum (Rel (Sts Γ)) (Sts Γ → Prop) Nat _ (relKAT (Sts Γ)) P.guar (procs n)) a b → RTC (fun a b => ∃ q, q < n ∧ P.guar q a b) a b := fun h => by
    induction h with
    | refl => exact .refl _
    | step h _ ih => obtain ⟨q, m, g⟩ := sum_iff.1 h; exact .step ⟨q, List.mem_range.1 m, g⟩ ih
  exact conv x

/-! ## Part 5. Nothing is lost -/
theorem _root_.Many.Self.step {N : Net} {q : Nat} {T : Task} {e T'} (t : N q = some T) (o : Self q T e T') : Step N q e (N.put q T') := by
  cases o with
  | own s => exact .own t s
  | more s => exact .more t s
  | opens a b c d e => exact .opens t a b c d e
  | opens_not a b c d e => exact .opens_not t a b c d e
  | itself a b c d e f g h => exact .itself t a b c d e f g h
  | starts_not a b c d => exact .starts_not t a b c d
  | asks a b => exact .asks t a b
  | admits a b => exact .admits t a b
  | admits_not a b c => exact .admits_not t a b c
  | quits a b => exact .quits t a b
/-- the pact that knows everything: its ghost state is the whole machine -/
def whole (n : Nat) (N0 : Net) : Pact (List Io × Net) where
  inv q γ o := γ.2 q = o
  wire γ l := γ.1 = l ∧ Acts N0 l γ.2 ∧ γ.2.Few n
  may q γ γ' := ∀ x, x ≠ q → γ'.2 x = γ.2 x
  mail q x γ γ' j m := (∃ R, γ.2 x = some R ∧ γ'.2 x = some (R.deliver q j m)) ∧ ∀ y, y ≠ q → y ≠ x → γ'.2 y = γ.2 y
  birth q i γ γ' pc m := γ'.2 i = some (child pc m) ∧ ∀ y, y ≠ q → y ≠ i → γ'.2 y = γ.2 y
theorem whole_step (n16 : 16 ≤ n) {N0 N' : Net} {γ : List Io × Net} {l e q} (w : (whole n N0).wire γ l) (g : Act γ.2 q e N') : (whole n N0).wire (γ.1 ++ e, N') (l ++ e) := by
  obtain ⟨rfl, S, F⟩ := w
  exact ⟨rfl, S.snoc g, (few_act n16 F g).2⟩
theorem whole_quiet (n16 : 16 ≤ n) {N0 N' : Net} {γ : List Io × Net} {l q} (w : (whole n N0).wire γ l) (g : Act γ.2 q [] N') : (whole n N0).wire (γ.1, N') l := by
  have := whole_step n16 w g; rwa [List.append_nil, List.append_nil] at this
theorem whole_keeps (n16 : 16 ≤ n) (N0 : Net) (q : Nat) : (whole n N0).Keeps n q where
  own := fun w i o => ⟨_, whole_step n16 w (.step (o.step i)), fun _ ne => put_ne ne, put_same⟩
  sends := fun {γ l T R j a} w i c r ne _ to a1 a2 a3 a4 a5 a6 a7 a8 =>
    ⟨_, whole_quiet n16 w (.step (.sends i c r ne to a1 a2 a3 a4 a5 a6 a7 a8)), ⟨⟨R, to, put_same⟩, fun _ x y => (put_ne y).trans (put_ne x)⟩, (put_ne (Ne.symm ne)).trans put_same⟩
  refused := fun {γ l T a} w i c r h a0 a1 =>
    ⟨_, whole_quiet n16 w (.step (.sends_not i c r (fun R to => by
      by_cases lt : arg T.v 5 < n
      · obtain ⟨o, e, k⟩ := h lt
        exact k R ((show γ.2 _ = o from e).symm.trans to)
      · rw [w.2.2 _ (by omega)] at to; cases to) a0 a1)), fun _ ne => put_ne ne, put_same⟩
  starts := fun w t c r i16 ne no a1 a2 => ⟨_, whole_quiet n16 w (.step (.starts t c r i16 no a1 a2)), ⟨put_same, fun _ x y => (put_ne y).trans (put_ne x)⟩, (put_ne (Ne.symm ne)).trans put_same⟩
  stranger := fun w t nk =>
    { alone := fun o => ⟨_, whole_quiet n16 w (.alone (o := o) t nk), fun _ ne => put_ne ne, put_same⟩
      speaks := fun x o => ⟨_, whole_step n16 w (.speaks (o := o) x t nk), fun _ ne => put_ne ne, put_same⟩
      sends := fun {x R j} m o ne _ to nb l0 jl wr => ⟨_, whole_quiet n16 w (.sends (o := o) (m := m) t nk ne to nb l0 jl wr), ⟨⟨R, to, put_same⟩, fun _ x y => (put_ne y).trans (put_ne x)⟩, (put_ne (Ne.symm ne)).trans put_same⟩
      starts := fun pc m o i16 ne no => ⟨_, whole_quiet n16 w (.starts (o := o) (pc := pc) (m := m) t nk i16 no), ⟨put_same, fun _ x y => (put_ne y).trans (put_ne x)⟩, (put_ne (Ne.symm ne)).trans put_same⟩ }
  receives := fun {p γ γ' j m R} _ _ M t _ _ _ _ => by
    obtain ⟨⟨R', t', h⟩, _⟩ := M
    cases (show γ.2 q = some R from t).symm.trans t'
    exact h
  begins := fun _ _ M _ => M.1
  rests := fun {p γ γ' o} ne _ M i => by
    rcases M with M | ⟨x, j, m, n, M⟩ | ⟨x, pc, m, n, M⟩
    · exact (M q (Ne.symm ne)).trans i
    · exact (M.2 q (Ne.symm ne) (Ne.symm n)).trans i
    · exact (M.2 q (Ne.symm ne) (Ne.symm n)).trans i
/-- **Nothing is lost by proving programs one by one**: whatever is true after any number of steps, of the processes and of what has been written and read, can be proved with this rule, for some pact -/
theorem complete (n16 : 16 ≤ n) {N0 : Net} (F : N0.Few n) {R : List Io → Net → Prop} : (∀ l N, Acts N0 l N → R l N) ↔
    ∃ (Γ : Type) (P : Pact Γ) (γ0 : Γ), (∀ q, q < n → P.Keeps n q) ∧ P.wire γ0 [] ∧ (∀ q, q < n → P.inv q γ0 (N0 q)) ∧ ∀ γ l N, P.wire γ l → N.Few n → (∀ q, q < n → P.inv q γ (N q)) → R l N := by
  refine ⟨fun h => ⟨_, whole n N0, ([], N0), fun q _ => whole_keeps n16 N0 q, ⟨rfl, .nil, F⟩, fun _ _ => rfl, fun γ l N w f i => ?_⟩, fun ⟨Γ, P, γ0, K, w, I, k⟩ l N S => ?_⟩
  · obtain ⟨rfl, S, F'⟩ := w
    have : N = γ.2 := funext fun q => by
      by_cases c : q < n
      · exact (i q c).symm
      · rw [f q (by omega), F' q (by omega)]
    rw [this]; exact h _ _ S
  · obtain ⟨γ, a, b, _⟩ := holds n16 K w F I S
    exact k γ l N a (steps_star n16 F S γ0).1 b
end Pact

/-! ## Part 6. Programs that are known: what a step of their own is -/
section
variable {q : Nat} {T : Task} {e : List Io} {T' : Option Task}
theorem Self.op (o : Self q T e T') {i : Machine.Op} {n : Word} (h : T.v.next = some (i, n)) :
    e = [] ∧ ∃ any st ip, Machine.exec ⟨T.v.rd, T.v.wr, any⟩ n i T.v.st = some (st, ip) ∧ T' = some { T with v := { T.v with st := st, ip := ip } } := by
  obtain ⟨a, any, st, ip, b, c⟩ := (o.step (N := fun _ => some T) rfl).op rfl h
  have c := congrFun c q
  rw [put_same, put_same] at c
  exact ⟨a, any, st, ip, b, c⟩
/-- a page -/
theorem Self.call1 (o : Self q T e T') (c : T.v.calls) (r : T.v.st.g 0 = 1) :
    e = [] ∧ (T' = some { T with v := (T.v.back 0).page (arg T.v 5 / 4096) (T.v.st.g 4 != 0) } ∨ ∃ a : Word, a ≠ 0 ∧ T' = some { T with v := T.v.back a }) := by
  obtain ⟨a, ⟨_, h⟩ | ⟨w, n, h⟩⟩ := (o.step (N := fun _ => some T) rfl).call1 rfl c r <;> (have h := congrFun h q; rw [put_same, put_same] at h)
  · exact ⟨a, .inl h⟩
  · exact ⟨a, .inr ⟨w, n, h⟩⟩
/-- a window at a good address -/
theorem Self.call2 (o : Self q T e T') (c : T.v.calls) (r : T.v.st.g 0 = 2) (h1 : arg T.v 5 < 2 ^ 47) (h2 : arg T.v 5 % 8 = 0) (h3 : arg T.v 4 ≤ 512) :
    e = [] ∧ T' = some (T.opened (T.v.back 0) (arg T.v 5) (arg T.v 4)) := by
  obtain ⟨a, h⟩ := (o.step (N := fun _ => some T) rfl).call2 rfl c r h1 h2 h3
  have h := congrFun h q
  rw [put_same, put_same] at h; exact ⟨a, h⟩
theorem Self.call7 (o : Self q T e T') (c : T.v.calls) (r : T.v.st.g 0 = 7) : e = [.out ((T.v.st.g 5).toNat % 256)] ∧ T' = some { T with v := T.v.back 0 } := by
  obtain ⟨a, h⟩ := (o.step (N := fun _ => some T) rfl).call7 rfl c r
  have h := congrFun h q
  rw [put_same, put_same] at h; exact ⟨a, h⟩
theorem Self.call8 (o : Self q T e T') (c : T.v.calls) (r : T.v.st.g 0 = 8) : ∃ x : Word, e = [.inp x.toNat] ∧ T' = some { T with v := { T.v.back 0 with st := (T.v.back 0).st.put 5 x } } := by
  obtain ⟨x, a, h⟩ := (o.step (N := fun _ => some T) rfl).call8 rfl c r
  have h := congrFun h q
  rw [put_same, put_same] at h; exact ⟨x, a, h⟩
theorem Self.call10 (o : Self q T e T') (c : T.v.calls) (r : T.v.st.g 0 = 10) : e = [] ∧ ∃ a : Word, a.toNat ≤ 1 ∧ T' = some { T with v := T.v.back a } := by
  obtain ⟨a, x, l, h⟩ := (o.step (N := fun _ => some T) rfl).call10 rfl c r
  have h := congrFun h q
  rw [put_same, put_same] at h; exact ⟨a, x, l, h⟩
/-- who has sent the message -/
theorem Self.call11 (o : Self q T e T') (c : T.v.calls) (r : T.v.st.g 0 = 11) : e = [] ∧ T' = some { T with v := T.v.back (W T.sender) } := by
  obtain ⟨a, h⟩ := (o.step (N := fun _ => some T) rfl).call11 rfl c r
  have h := congrFun h q
  rw [put_same, put_same] at h; exact ⟨a, h⟩
/-- a process that can't be started: its own step is that the kernel says so -/
theorem Self.call0 (o : Self q T e T') (c : T.v.calls) (r : T.v.st.g 0 = 0) : e = [] ∧ ∃ a : Word, 16 ≤ a.toNat ∧ a.toNat < 100 ∧ T' = some { T with v := T.v.back a } := by
  obtain ⟨a, ⟨i, _, h, _⟩ | ⟨x, l, m, h⟩⟩ := (o.step (N := fun _ => some T) rfl).call0 rfl c r
  · cases h
  · have h := congrFun h q
    rw [put_same, put_same] at h; exact ⟨a, x, l, m, h⟩
/-- a message to another process isn't a step of its own -/
theorem Self.call3 (o : Self q T e T') (c : T.v.calls) (r : T.v.st.g 0 = 3) : arg T.v 5 = q := by
  have no : ∀ {n : Word}, T.v.st.g 0 = n → n ≠ 3 → False := fun a b => b (a.symm.trans r)
  cases o with
  | itself _ _ h => exact h
  | own s =>
    exfalso
    cases s with
    | op h => rw [View.calls_next c] at h; cases h
    | _ => exact no ‹T.v.st.g 0 = _› (by decide)
  | more s =>
    exfalso
    cases s with
    | unknown _ h => unfold arg at h; rw [r] at h; exact absurd h (by decide)
    | _ => exact no ‹T.v.st.g 0 = _› (by decide)
  | _ => exact (no ‹T.v.st.g 0 = _› (by decide)).elim
end
end Many
#print axioms Many.Act.others
#print axioms Many.Acts.signs
#print axioms Many.Pact.holds
#print axioms Many.Pact.complete
