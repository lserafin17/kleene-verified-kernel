-- SPDX-License-Identifier: Apache-2.0
/-
  **Who has knocked**, on the machine with processes: what `Many.lean` and `Pact.lean` leave open about the services 12 and 13.

  There, a knock is answered with 0 or 4, and whoever asks who has knocked gets any number of 16 bits.  Here the processes have a companion, `Notes`: for each process a number whose bit `c` says that the process `c` has knocked at it since it asked the last time.  `Heed` says what one step of one process does to the notes, and what the two answers are.
  A step of both (`NAct`) is a step of `Act` in `Pact.lean` that is also one of `Heed`; so everything that is proved about `Act` holds here as it is, strangers included, and nothing in the older files has changed.

  A stranger, about which nothing is known, can do no more to the notes of others than to set its own bit at a process that is there (`NAct.others`).  So nobody can knock in the name of somebody else (`NActs.honest`), and nobody can make a knock undone: it stays until the process asks, and then it is in the answer (`NActs.heard`).

    Part 1  the notes, and what a step does to them (`Heed`, `NAct`, `NActs`)        Part 3  the kernel's notes in a state of Trap.lean (`notes`), and that `trap` does what `Heed` says (`call_heeds`, `stranger_heeds`, `device_notes`)
    Part 2  what follows, for any programs                                            Part 4  on the machine of UserCode.lean: while a program runs, the notes stay (`user_notes`)

  Main theorems: NActs.honest, NActs.heard, call_noted, stranger_noted.  `asm/NotedRuns.lean` has the kernel in the finished file.
-/
import Strangers
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option autoImplicit false
set_option linter.deprecated false
namespace Many
open Machine (Word Reg Flags St)
open MIR.Calls.Paging.Process.Trap (Io)
open Solo (View viewOf)
open OneCpu (W)

/-! ## Part 1. The notes, and what a step does to them -/
/-- **Who has knocked at whom**: bit `c` of `B q` is set if the process `c` has knocked at `q` since `q` has asked the last time, or since it began -/
abbrev Notes := Nat → Nat
/-- the notes of `q` are `n` now -/
def Notes.put (B : Notes) (q n : Nat) : Notes := fun x => if x = q then n else B x
/-- `c` has knocked at `q` -/
def Notes.knock (B : Notes) (q c : Nat) : Notes := B.put q (B q ||| 2 ^ c)
/-- **What a step of the process `q`, from `N` to `N'`, does to the notes `B`**, and what the two calls answer -/
inductive Heed (N : Net) (q : Nat) (N' : Net) (B : Notes) : Notes → Prop
  /-- 12: it knocks at the process with the number in rdi, which is there; the answer is 0 -/
  | knocks {T R} : N q = some T → T.v.calls → T.v.st.g 0 = 12 → N (arg T.v 5) = some R → N' = N.put q (some { T with v := T.v.back 0 }) → Heed N q N' B (B.knock (arg T.v 5) q)
  /-- ... or nobody is there; the answer is 4 -/
  | knocks_not {T} : N q = some T → T.v.calls → T.v.st.g 0 = 12 → N (arg T.v 5) = none → N' = N.put q (some { T with v := T.v.back 4 }) → Heed N q N' B B
  /-- 13: it asks who has knocked, and **the answer is its notes**, which are empty then -/
  | asks {T} : N q = some T → T.v.calls → T.v.st.g 0 = 13 → N' = N.put q (some { T with v := T.v.back (W (B q)) }) → Heed N q N' B (B.put q 0)
  /-- 6: it is over, and its notes with it -/
  | quits {T} : N q = some T → T.v.calls → T.v.st.g 0 = 6 → N' q = none → Heed N q N' B (B.put q 0)
  /-- whatever else a program does whose next step is known: nothing -/
  | other {T} : N q = some T → T.v.Known → (T.v.calls → T.v.st.g 0 ≠ 6 ∧ T.v.st.g 0 ≠ 12 ∧ T.v.st.g 0 ≠ 13) → Heed N q N' B B
  /-- **a stranger**: it may have knocked, in its own name, at anybody who is there.  Nothing is said about its own notes -/
  | strange {T B'} : N q = some T → ¬ T.v.Known → (∀ x, x ≠ q → B' x = B x ∨ N x ≠ none ∧ B' x = B x ||| 2 ^ q) → B' q < 2 ^ 16 → (N' q = none → B' q = 0) → Heed N q N' B B'
/-- **A step of all processes with their notes** -/
def NAct (N : Net) (B : Notes) (q : Nat) (e : List Io) (N' : Net) (B' : Notes) : Prop := Act N q e N' ∧ Heed N q N' B B'
/-- any number of steps, of anybody -/
inductive NActs (N : Net) (B : Notes) : List Io → Net → Notes → Prop
  | nil : NActs N B [] N B
  | snoc {l N1 B1 q e N2 B2} : NActs N B l N1 B1 → NAct N1 B1 q e N2 B2 → NActs N B (l ++ e) N2 B2
theorem NActs.trans {N N1 N2 : Net} {B B1 B2 : Notes} {l l'} (h : NActs N B l N1 B1) (g : NActs N1 B1 l' N2 B2) : NActs N B (l ++ l') N2 B2 := by
  induction g with
  | nil => rw [List.append_nil]; exact h
  | snoc _ s ih => rw [← List.append_assoc]; exact .snoc ih s
/-- without the notes it is the machine as before -/
theorem NActs.acts {N N' : Net} {B B' : Notes} {l} (h : NActs N B l N' B') : Acts N l N' := by
  induction h with
  | nil => exact .nil
  | snoc _ s ih => exact .snoc ih s.1
/-- the notes have 16 bits, and those of a process that isn't there are empty -/
def Notes.Fit (B : Notes) (N : Net) : Prop := ∀ x, B x < 2 ^ 16 ∧ (N x = none → B x = 0)

/-! ## Part 2. What follows, for any programs -/
section
variable {N N' : Net} {B B' : Notes} {q c x : Nat} {e l : List Io} {T T' : Task}
theorem note_same {n : Nat} : B.put q n q = n := if_pos rfl
theorem note_ne {n : Nat} (h : x ≠ q) : B.put q n x = B x := if_neg h
theorem bit_or {a : Nat} {i : Nat} : (a ||| 2 ^ c).testBit i = (a.testBit i || decide (c = i)) := by rw [Nat.testBit_or, Nat.testBit_two_pow]
/-- **What a process notices of a step of another one**, known or not, in its notes: nothing, or the bit of that one -/
theorem NAct.others (g : NAct N B q e N' B') (ne : x ≠ q) : B' x = B x ∨ N x ≠ none ∧ B' x = B x ||| 2 ^ q := by
  cases g.2 with
  | @knocks T R t c r to =>
    by_cases h : x = arg T.v 5
    · subst h; exact .inr ⟨by rw [to]; nofun, note_same⟩
    · exact .inl (note_ne h)
  | asks => exact .inl (note_ne ne)
  | quits => exact .inl (note_ne ne)
  | strange _ _ h => exact h x ne
  | _ => exact .inl rfl
/-- how the process `c` can set its bit in the notes of `q`: a known program with service 12, a stranger in any way; `q` has to be there -/
def Knocking (N : Net) (c q : Nat) : Prop := N q ≠ none ∧ ((∃ T, N c = some T ∧ T.v.calls ∧ T.v.st.g 0 = 12 ∧ arg T.v 5 = q) ∨ Strange N c)
/-- **A bit in the notes that wasn't there before the step comes from a knock of that process itself**, or they are the notes of a stranger -/
theorem NAct.honest (g : NAct N B x e N' B') (b : (B' q).testBit c = true) : (B q).testBit c = true ∨ x = c ∧ Knocking N c q ∨ x = q ∧ Strange N q := by
  have set : ∀ {y}, (B y ||| 2 ^ x).testBit c = true → (B y).testBit c = true ∨ x = c := fun h => by
    rw [bit_or, Bool.or_eq_true, decide_eq_true_eq] at h; exact h
  cases g.2 with
  | @knocks T R t cs r to =>
    by_cases h : q = arg T.v 5
    · subst h
      rw [show B.knock (arg T.v 5) x (arg T.v 5) = B (arg T.v 5) ||| 2 ^ x from note_same] at b
      rcases set b with h | rfl
      · exact .inl h
      · exact .inr (.inl ⟨rfl, by rw [to]; nofun, .inl ⟨T, t, cs, r, rfl⟩⟩)
    · rw [show B.knock (arg T.v 5) x q = B q from note_ne h] at b; exact .inl b
  | knocks_not => exact .inl b
  | other => exact .inl b
  | asks =>
    by_cases h : q = x
    · subst h; rw [note_same, Nat.zero_testBit] at b; cases b
    · rw [note_ne h] at b; exact .inl b
  | quits =>
    by_cases h : q = x
    · subst h; rw [note_same, Nat.zero_testBit] at b; cases b
    · rw [note_ne h] at b; exact .inl b
  | @strange T _ t nk o =>
    by_cases h : q = x
    · exact .inr (.inr ⟨h.symm, h ▸ ⟨T, t, nk⟩⟩)
    · rcases o q h with o | ⟨p, o⟩
      · rw [o] at b; exact .inl b
      · rw [o] at b
        rcases set b with h | rfl
        · exact .inl h
        · exact .inr (.inl ⟨rfl, p, .inr ⟨T, t, nk⟩⟩)
/-- **Nobody can knock in the name of somebody else**, whoever is there, known or not.  If the notes of `q` have the bit of `c` now, then that was so at the beginning; or at some moment in between `c` itself has knocked at `q`; or there was a moment at which `q` was a stranger -/
theorem NActs.honest (h : NActs N B l N' B') : (B' q).testBit c = true → (B q).testBit c = true ∨ ∃ l1 N1 B1 x e N2 B2 l2, NActs N B l1 N1 B1 ∧ NAct N1 B1 x e N2 B2 ∧ NActs N2 B2 l2 N' B' ∧ (x = c ∧ Knocking N1 c q ∨ x = q ∧ Strange N1 q) := by
  induction h with
  | nil => exact .inl
  | snoc h g ih =>
    intro b
    rcases g.honest b with b | k
    · rcases ih b with b | ⟨l1, N1, B1, x, e, N2, B2, l2, a, s, t, k⟩
      · exact .inl b
      · exact .inr ⟨l1, N1, B1, x, e, N2, B2, _, a, s, t.snoc g, k⟩
    · exact .inr ⟨_, _, _, _, _, _, _, [], h, g, .nil, k⟩
/-- **in this step `q` asks who has knocked, and is told**: what it finds in rax are its notes.  Or it is over, or it is a stranger -/
def Told (N : Net) (B : Notes) (q : Nat) (N' : Net) : Prop := (∃ T, N q = some T ∧ T.v.calls ∧ T.v.st.g 0 = 13 ∧ N' q = some { T with v := T.v.back (W (B q)) }) ∨ N' q = none ∨ Strange N q
/-- a bit stays in one step, or the process is told -/
theorem NAct.stays (g : NAct N B x e N' B') (b : (B q).testBit c = true) : (B' q).testBit c = true ∨ x = q ∧ Told N B q N' := by
  by_cases h : q = x
  rotate_left
  · rcases g.others h with o | ⟨_, o⟩
    · rw [o]; exact .inl b
    · rw [o, bit_or, b]; exact .inl rfl
  subst h
  cases g.2 with
  | @knocks T R t cs r to =>
    by_cases h : q = arg T.v 5
    · refine .inl ?_
      rw [← h, show B.knock q q q = B q ||| 2 ^ q from note_same, bit_or, b]; rfl
    · exact .inl ((congrArg (·.testBit c) (note_ne h)).trans b)
  | knocks_not => exact .inl b
  | other => exact .inl b
  | @asks T t cs r h => exact .inr ⟨rfl, .inl ⟨T, t, cs, r, by rw [h, put_same]⟩⟩
  | quits _ _ _ h => exact .inr ⟨rfl, .inr (.inl h)⟩
  | @strange T _ t nk => exact .inr ⟨rfl, .inr (.inr ⟨T, t, nk⟩)⟩
/-- **No knock is lost, and nobody can undo one.**  If the notes of `q` have the bit of `c`, then, whatever all others do, known or not, they have it still; or at some moment in between `q` has asked, and the bit of `c` was in the answer.  (Or it was over, or it was a stranger) -/
theorem NActs.heard (h : NActs N B l N' B') (b : (B q).testBit c = true) : (B' q).testBit c = true ∨ ∃ l1 N1 B1 e N2 B2 l2, NActs N B l1 N1 B1 ∧ NAct N1 B1 q e N2 B2 ∧ NActs N2 B2 l2 N' B' ∧ (B1 q).testBit c = true ∧ Told N1 B1 q N2 := by
  induction h with
  | nil => exact .inl b
  | snoc h g ih =>
    rcases ih with b | ⟨l1, N1, B1, e, N2, B2, l2, a, s, t, k⟩
    · rcases g.stays b with b' | ⟨rfl, k⟩
      · exact .inl b'
      · exact .inr ⟨_, _, _, _, _, _, [], h, g, .nil, b, k⟩
    · exact .inr ⟨l1, N1, B1, e, N2, B2, _, a, s, t.snoc g, k⟩
/-- a knock sets the bit, and the answer is 0 -/
theorem NAct.knock (g : NAct N B c e N' B') (t : N c = some T) (cs : T.v.calls) (r : T.v.st.g 0 = 12) (k : T.v.Known) :
    (N (arg T.v 5) ≠ none → N' = N.put c (some { T with v := T.v.back 0 }) ∧ B' = B.knock (arg T.v 5) c ∧ (B' (arg T.v 5)).testBit c = true) ∧ (N (arg T.v 5) = none → N' = N.put c (some { T with v := T.v.back 4 }) ∧ B' = B) := by
  have no : ∀ {n : Word}, T.v.st.g 0 = n → n ≠ 12 → False := fun a b => b (a.symm.trans r)
  cases g.2 with
  | knocks t' _ _ to h =>
    cases t.symm.trans t'
    refine ⟨fun _ => ⟨h, rfl, ?_⟩, fun n => by rw [n] at to; cases to⟩
    rw [show B.knock (arg T.v 5) c (arg T.v 5) = B (arg T.v 5) ||| 2 ^ c from note_same, bit_or]; simp
  | knocks_not t' _ _ n h => cases t.symm.trans t'; exact ⟨fun m => absurd n m, fun _ => ⟨h, rfl⟩⟩
  | asks t' _ r' => cases t.symm.trans t'; exact (no r' (by decide)).elim
  | quits t' _ r' => cases t.symm.trans t'; exact (no r' (by decide)).elim
  | other t' _ h => cases t.symm.trans t'; exact absurd r (h cs).2.1
  | strange t' nk => cases t.symm.trans t'; exact absurd k nk
/-- who asks gets its notes, and they are empty then -/
theorem NAct.ask (g : NAct N B q e N' B') (t : N q = some T) (cs : T.v.calls) (r : T.v.st.g 0 = 13) (k : T.v.Known) : N' = N.put q (some { T with v := T.v.back (W (B q)) }) ∧ B' = B.put q 0 := by
  have no : ∀ {n : Word}, T.v.st.g 0 = n → n ≠ 13 → False := fun a b => b (a.symm.trans r)
  cases g.2 with
  | asks t' _ _ h => cases t.symm.trans t'; exact ⟨h, rfl⟩
  | knocks t' _ r' => cases t.symm.trans t'; exact (no r' (by decide)).elim
  | knocks_not t' _ r' => cases t.symm.trans t'; exact (no r' (by decide)).elim
  | quits t' _ r' => cases t.symm.trans t'; exact (no r' (by decide)).elim
  | other t' _ h => cases t.symm.trans t'; exact absurd r (h cs).2.2
  | strange t' nk => cases t.symm.trans t'; exact absurd k nk
/-- the notes always fit -/
theorem NAct.fit (F : B.Fit N) (f : N.Few 16) (g : NAct N B q e N' B') : B'.Fit N' := by
  have lq := (Pact.few_act (Nat.le_refl 16) f g.1).1
  have big : ∀ {a}, a < 2 ^ 16 → a ||| 2 ^ q < 2 ^ 16 := fun h => Nat.or_lt_two_pow h (Nat.pow_lt_pow_right (by decide) lq)
  -- who isn't there afterwards, wasn't there before, or is the one that has done the step
  have gone : ∀ x, x ≠ q → N' x = none → N x = none := fun x ne h => by
    cases t : N x with
    | none => rfl
    | some T =>
      rcases g.1.others (Ne.symm ne) t with o | ⟨_, _, _, _, _, o⟩ <;> (rw [h] at o; cases o)
  have rest : ∀ x, x ≠ q → B' x < 2 ^ 16 ∧ (N' x = none → B' x = 0) := fun x ne => by
    rcases g.others ne with o | ⟨p, o⟩
    · rw [o]; exact ⟨(F x).1, fun h => (F x).2 (gone x ne h)⟩
    · rw [o]; exact ⟨big (F x).1, fun h => absurd (gone x ne h) p⟩
  intro x
  by_cases ne : x = q
  rotate_left
  · exact rest x ne
  subst ne
  cases g.2 with
  | @knocks T R t _ _ _ e' =>
    refine ⟨?_, fun h => by rw [e', put_same] at h; cases h⟩
    unfold Notes.knock Notes.put; split
    · exact big (F _).1
    · exact (F x).1
  | knocks_not _ _ _ _ e' => exact ⟨(F x).1, fun h => by rw [e', put_same] at h; cases h⟩
  | asks => rw [note_same]; exact ⟨by decide, fun _ => rfl⟩
  | quits => rw [note_same]; exact ⟨by decide, fun _ => rfl⟩
  | @other T t k n =>
    refine ⟨(F x).1, fun h => ?_⟩
    exfalso
    -- a process that is over has called service 6
    have one : ∀ {o : Option Task} , N.put x o x = none → o = none := fun h => by rwa [put_same] at h
    have two : ∀ {i : Nat} {o o' : Option Task}, i ≠ x → (N.put x o).put i o' x = none → o = none := fun ne h => by rwa [put_ne (Ne.symm ne), put_same] at h
    have g1 := g.1
    cases g1 with
    | step g1 =>
      cases g1 with
      | quits t' c r => cases t.symm.trans t'; exact (n c).1 r
      | sends _ _ _ ne => cases two ne h
      | @starts T i t' _ _ _ no => cases two (fun e => by rw [e, t] at no; cases no) h
      | _ => cases one h
    | alone t' nk => cases t.symm.trans t'; exact nk k
    | speaks _ t' nk => cases t.symm.trans t'; exact nk k
    | sends t' nk => cases t.symm.trans t'; exact nk k
    | starts t' nk => cases t.symm.trans t'; exact nk k
  | strange _ _ _ a b => exact ⟨a, b⟩
theorem NActs.fit (F : B.Fit N) (f : N.Few 16) (h : NActs N B l N' B') : B'.Fit N' ∧ N'.Few 16 := by
  induction h with
  | nil => exact ⟨F, f⟩
  | snoc _ g ih => exact ⟨g.fit ih.1 ih.2, (Pact.few_act (Nat.le_refl 16) ih.2 g.1).2⟩
end

/-! ### The services 12 and 13 among the steps of `Step` -/
section
variable {N N' : Net} {q : Nat} {T : Task} {e : List Io}
open Lean in
set_option hygiene false in
/-- no other rule is about this service -/
local macro "only_" t:ident : tactic => `(tactic| (exfalso; have r0 := r; cases $(t).symm.trans ‹N q = some _›; first
  | exact absurd (r.symm.trans ‹_ = _›) (by decide)
  | (rename_i h _; rw [View.calls_next c] at h; cases h)
  | (have h := ‹16 < arg T.v 0›; unfold arg at h; rw [r] at h; exact absurd h (by decide))))
theorem Step.call12 (g : Step N q e N') (t : N q = some T) (c : T.v.calls) (r : T.v.st.g 0 = 12) : ∃ a : Word, N' = N.put q (some { T with v := T.v.back a }) := by
  cases g with
  | own t' s => cases s <;> only_ t
  | more t' s =>
    cases s with
    | knock => cases t.symm.trans t'; exact ⟨_, rfl⟩
    | _ => only_ t
  | _ => only_ t
theorem Step.call13 (g : Step N q e N') (t : N q = some T) (c : T.v.calls) (r : T.v.st.g 0 = 13) : ∃ a : Word, N' = N.put q (some { T with v := T.v.back a }) := by
  cases g with
  | own t' s => cases s <;> only_ t
  | more t' s =>
    cases s with
    | knocks => cases t.symm.trans t'; exact ⟨_, rfl⟩
    | _ => only_ t
  | _ => only_ t
/-- ... with what `Step` itself says about the answers -/
theorem Step.knocked (g : Step N q e N') (t : N q = some T) (c : T.v.calls) (r : T.v.st.g 0 = 12) : e = [] ∧ ∃ a : Word, (a = 0 ∨ a = 4) ∧ N' = N.put q (some { T with v := T.v.back a }) := by
  cases g with
  | own t' s => cases s <;> only_ t
  | more t' s =>
    cases s with
    | knock _ _ h => cases t.symm.trans t'; exact ⟨rfl, _, h, rfl⟩
    | _ => only_ t
  | _ => only_ t
theorem Step.heeds (g : Step N q e N') (t : N q = some T) (c : T.v.calls) (r : T.v.st.g 0 = 13) : e = [] ∧ ∃ a : Word, a.toNat < 2 ^ 16 ∧ N' = N.put q (some { T with v := T.v.back a }) := by
  cases g with
  | own t' s => cases s <;> only_ t
  | more t' s =>
    cases s with
    | knocks _ _ h => cases t.symm.trans t'; exact ⟨rfl, _, h, rfl⟩
    | _ => only_ t
  | _ => only_ t
end

/-! ## Part 3. The kernel's notes -/
open MIR X86 MIR.Calls MIR.Calls.Paging MIR.Calls.Paging.Process MIR.Calls.Paging.Process.Trap
open MIR.Calls.Paging.Process.Trap.Entry.Port (onWire)
open Classical in
/-- **The kernel's notes**, in a state of Trap.lean; nobody knocks at a process that isn't there -/
noncomputable def notes (m : Mach) : Notes := fun q => if live 0 m.h q then callers 0 m.h q else 0
section
variable {X : PMem} {H0 : FailKAT.Heap Val} {m m1 : Mach} {q : Nat}
theorem notes_live (l : live 0 m.h q) : notes m q = callers 0 m.h q := if_pos l
theorem notes_dead (l : ¬ live 0 m.h q) : notes m q = 0 := if_neg l
theorem notes_lt (R : Reached 0 X H0 m) (q : Nat) : notes m q < 2 ^ 16 := by
  by_cases l : live 0 m.h q
  · rw [notes_live l]; exact callers_lt R l
  · rw [notes_dead l]; decide
theorem notes_fit (R : Reached 0 X H0 m) : (notes m).Fit (net m) := fun q => ⟨notes_lt R q, fun h => notes_dead (net_none h)⟩
theorem same_bits {a b : Nat} (ha : a < 2 ^ 16) (hb : b < 2 ^ 16) (h : ∀ c, c < 16 → a.testBit c = b.testBit c) : a = b := Nat.eq_of_testBit_eq fun c => by
  by_cases l : c < 16
  · exact h c l
  · have p : 2 ^ 16 ≤ 2 ^ c := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha p), Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb p)]
/-- **What one step of Trap.lean does to the notes of any process** -/
theorem note_next (R : Reached 0 X H0 m) {a} (H : Trap.Step 0 m a m1) (x : Nat) :
    (Quits 0 x m a ∨ Heeds 0 x m a → notes m1 x = 0) ∧ (∀ c, Knocks 0 c x m a → notes m1 x = notes m x ||| 2 ^ c) ∧ (¬ Quits 0 x m a → ¬ Heeds 0 x m a → (∀ c, ¬ Knocks 0 c x m a) → notes m1 x = notes m x) := by
  have R' := R.next H
  by_cases l : live 0 m.h x
  rotate_left
  · have z : notes m1 x = 0 := by
      by_cases l' : live 0 m1.h x
      · obtain ⟨S, K, I, _⟩ := R.inv
        rw [notes_live l']; unfold callers; rw [mark_born I l H l']; rfl
      · exact notes_dead l'
    exact ⟨fun _ => z, fun c k => absurd k.2.2.2.2.2 l, fun _ _ _ => by rw [z, notes_dead l]⟩
  by_cases Q : Quits 0 x m a
  · have z : notes m1 x = 0 := by
      obtain ⟨r, w, rfl, E⟩ := Q
      exact notes_dead (Trap.quits R r E H).1
    exact ⟨fun _ => z, fun c k => absurd Q k.stays, fun h => absurd Q h⟩
  obtain ⟨S, K, I, _⟩ := R.inv
  obtain ⟨h1, h2⟩ := callers_step I l H Q
  have l' := (ends_itself R l H Q).1
  have b := callers_lt R l
  have b' := callers_lt R' l'
  rw [notes_live l, notes_live l']
  refine ⟨fun h => h1 (h.resolve_left Q), fun c k => ?_, fun _ nH nK => same_bits b' b fun c hc => (h2 c hc).2 (nK c) nH⟩
  have cl := k.2.1.1.1
  have nH : ¬ Heeds 0 x m a := fun h => by have := k.2.2.1; have := h.2.2.1; omega
  refine same_bits b' (Nat.or_lt_two_pow b (Nat.pow_lt_pow_right (by decide) cl)) fun i hi => ?_
  rw [bit_or]
  by_cases ic : c = i
  · subst ic; rw [(h2 c hi).1 k]; simp
  · rw [decide_eq_false ic, Bool.or_false]
    exact (h2 i hi).2 (fun k' => ic (runs_one R k'.2.1 k.2.1)) nH
theorem notes_regs {r1 : Nat → Nat} : notes { m with r := r1 } = notes m := rfl
/-- **An interrupt by a device changes no notes** -/
theorem device_notes (R : Reached 0 X H0 m) {why} (H : Trap.Step 0 m (.trap why) m1) (d : why = 1 ∨ why = 3) (low : m.r 16 < 2 ^ 47) : notes m1 = notes m := funext fun x => by
  refine (note_next R H x).2.2 (fun ⟨_, w, e, E⟩ => tick ⟨d, low⟩ ((Trap.Act.trap.inj e).symm ▸ E)) (fun h => ?_) fun c h => ?_
  · have := Trap.Act.trap.inj h.1; omega
  · have := Trap.Act.trap.inj h.1; omega
/-- **While a program computes, the notes stay** -/
theorem user_note (R : Reached 0 X H0 m) {a} (H : Trap.Step 0 m a m1) (n : ∀ why, a ≠ .trap why) : notes m1 = notes m := funext fun x =>
  (note_next R H x).2.2 (fun ⟨_, w, e, _⟩ => n w e) (fun h => n 0 h.1) fun c h => n 0 h.1
/-- **Every call of a program does to the notes what `Heed` says**: as `call_net` -/
theorem call_heeds (R : Reached 0 X H0 m) (r : Running 0 m q) (low : m.r 16 < 2 ^ 47) {o1 r1} (T : Talks 0 m.h 0 m.r o1 r1) (st : Trap.Step 0 { m with r := r1 } (.trap 0) m1) {s : View} (cs : s.calls)
    (e : viewOf m.r (mem m q) = { s with ip := s.ip + 2 }) {es} (g : Step ((net m).put q (some (slot m q s))) q es (net m1)) : Heed ((net m).put q (some (slot m q s))) q (net m1) (notes m) (notes m1) := by
  have bd := R.regs
  have R1 : Reached 0 X H0 { m with r := r1 } := T.reached (by cases st; assumption) R
  have r' : Running 0 { m with r := r1 } q := r
  have low1 : r1 16 < 2 ^ 47 := by rw [T.reg (by decide)]; exact low
  have e0 : r1 0 = m.r 0 := T.reg (by decide)
  have eg : ∀ i : Reg, s.st.g i = W (m.r i.val) := fun i => (congrArg (fun s : View => s.st.g i) e).symm
  have ag : ∀ i : Reg, arg s i = m.r i.val := fun i => by unfold arg; rw [eg]; exact OneCpu.W_nat (bd _ (by omega))
  have g0 : ∀ {k : Nat}, k < 2 ^ 64 → s.st.g 0 = W k → m.r 0 = k := fun {k} h a => by
    have := ag 0; unfold arg at this; rw [a, OneCpu.W_nat h] at this; exact this.symm
  have h0 : ∀ {k : Nat}, m.r 0 = k → s.st.g 0 = W k := fun h => by rw [← h]; exact eg 0
  have t : ((net m).put q (some (slot m q s))) q = some (slot m q s) := put_same
  -- who else is there
  have there : ∀ x, ((net m).put q (some (slot m q s))) x = none ↔ ¬ live 0 m.h x := fun x => by
    by_cases xq : x = q
    · subst xq; rw [put_same]; exact ⟨nofun, fun h => absurd r.1 h⟩
    · rw [put_ne xq]; exact ⟨fun h => net_none h, fun h => net_dead h⟩
  -- the answer in the end
  have ans : ∀ {a : Word}, net m1 = ((net m).put q (some (slot m q s))).put q (some { slot m q s with v := s.back a }) → a = W (reg 0 m1 q 0) := fun {a} h => by
    have h := congrFun h q
    rw [put_same] at h
    obtain ⟨l, h⟩ := net_some h
    have h := congrArg (fun T : Task => T.v.st.g 0) h
    exact (show ({ slot m q s with v := s.back a } : Task).v.st.g 0 = a from BitVec.setWidth_eq a).symm.trans h
  have here : Trap.Act.trap 0 = Trap.Act.trap 0 := rfl
  have nQ : m.r 0 ≠ 6 → ∀ x, ¬ Quits 0 x { m with r := r1 } (.trap 0) := fun n x ⟨_, w, h, E⟩ => goes_on low1 (by rw [e0]; exact n) ((Trap.Act.trap.inj h).symm ▸ E)
  by_cases n12 : m.r 0 = 12
  · obtain ⟨a, h⟩ := g.call12 t cs (h0 n12)
    have a5 : arg s 5 = r1 5 := by rw [T.same fun h => by have := h.2.1; omega]; exact ag 5
    have nH : ∀ x, ¬ Heeds 0 x { m with r := r1 } (.trap 0) := fun x h => by have h : r1 0 = 13 := h.2.2.1; omega
    obtain ⟨k, _⟩ := call_knocks R1 r' low1 st (.inl (e0.trans n12))
    have k := k (e0.trans n12)
    have ea := ans h
    by_cases l : live 0 m.h (r1 5)
    · have K : Knocks 0 q (r1 5) { m with r := r1 } (.trap 0) := ⟨rfl, r', e0.trans n12, rfl, low1, l⟩
      rw [k.1 l] at ea
      subst ea
      cases to : ((net m).put q (some (slot m q s))) (arg s 5) with
      | none => exact absurd l ((there _).1 (by rw [← a5]; exact to))
      | some R2 =>
        have B : notes m1 = (notes m).knock (arg s 5) q := funext fun x => by
          unfold Notes.knock Notes.put
          rw [a5]
          by_cases hx : x = r1 5
          · subst hx; rw [if_pos rfl]; exact (note_next R1 st _).2.1 q K
          · rw [if_neg hx]; exact (note_next R1 st x).2.2 (nQ (by omega) x) (nH x) fun c k => hx k.2.2.2.1.symm
        rw [B]; exact .knocks t cs (h0 n12) to h
    · rw [k.2 l] at ea
      subst ea
      have B : notes m1 = notes m := funext fun x => (note_next R1 st x).2.2 (nQ (by omega) x) (nH x) fun c k => l (by have a : r1 5 = x := k.2.2.2.1; rw [a]; exact k.2.2.2.2.2)
      rw [B]; exact .knocks_not t cs (h0 n12) ((there _).2 (by show ¬ live 0 m.h (arg s 5); rw [a5]; exact l)) h
  by_cases n13 : m.r 0 = 13
  · obtain ⟨a, h⟩ := g.call13 t cs (h0 n13)
    have ea := ans h
    rw [(call_knocks R1 r' low1 st (.inr (e0.trans n13))).2.1 (e0.trans n13)] at ea
    subst ea
    have Hd : Heeds 0 q { m with r := r1 } (.trap 0) := ⟨rfl, r', e0.trans n13, low1⟩
    have B : notes m1 = (notes m).put q 0 := funext fun x => by
      unfold Notes.put
      by_cases hx : x = q
      · subst hx; rw [if_pos rfl]; exact (note_next R1 st _).1 (.inr Hd)
      · rw [if_neg hx]; exact (note_next R1 st x).2.2 (nQ (by omega) x) (fun h => hx (runs_one R1 r' h.2.1)) fun c k => by have k : r1 0 = 12 := k.2.2.1; omega
    rw [B]
    exact .asks t cs (h0 n13) (by rw [h, notes_live r.1])
  by_cases n6 : m.r 0 = 6
  · have E : Quits 0 q { m with r := r1 } (.trap 0) := ⟨r', 0, rfl, by show Ended 0 r1; unfold Ended; omega⟩
    have B : notes m1 = (notes m).put q 0 := funext fun x => by
      unfold Notes.put
      by_cases hx : x = q
      · subst hx; rw [if_pos rfl]; exact (note_next R1 st _).1 (.inl E)
      · rw [if_neg hx]; exact (note_next R1 st x).2.2 (fun h => hx (runs_one R1 r' h.1)) (fun h => hx (runs_one R1 r' h.2.1)) fun c k => by have k : r1 0 = 12 := k.2.2.1; omega
    rw [B]
    obtain ⟨_, w, h, E'⟩ := E
    exact .quits t cs (h0 n6) (net_dead (Trap.quits R1 r' E' ((Trap.Act.trap.inj h) ▸ st)).1)
  · have B : notes m1 = notes m := funext fun x => (note_next R1 st x).2.2 (nQ n6 x) (fun h => by have h : r1 0 = 13 := h.2.2.1; omega) fun c k => by have k : r1 0 = 12 := k.2.2.1; omega
    rw [B]
    by_cases ks : s.Known
    rotate_left
    · exact .strange t ks (fun _ _ => .inl rfl) (notes_lt R q) fun h => B ▸ notes_dead (net_none h)
    exact .other t ks fun _ => ⟨fun h => n6 (g0 (by decide) h), fun h => n12 (g0 (by decide) h), fun h => n13 (g0 (by decide) h)⟩
/-- ... both together -/
theorem call_noted (R : Reached 0 X H0 m) (r : Running 0 m q) (low : m.r 16 < 2 ^ 47) {o1 r1} (T : Talks 0 m.h 0 m.r o1 r1) (st : Trap.Step 0 { m with r := r1 } (.trap 0) m1) {s : View} (cs : s.calls)
    (e : viewOf m.r (mem m q) = { s with ip := s.ip + 2 }) : ∃ es, NAct ((net m).put q (some (slot m q s))) (notes m) q es (net m1) (notes m1) ∧ es.filterMap onWire = o1.filterMap onWire := by
  obtain ⟨es, a, b⟩ := call_net R r low T st cs e
  exact ⟨es, ⟨.step a, call_heeds R r low T st cs e a⟩, b⟩
/-- **Whatever a stranger does, and however it is interrupted**: as `stranger_call` -/
theorem stranger_noted (R : Reached 0 X H0 m) (r : Running 0 m q) (nk : ¬ (task m q).v.Known) {why o1 r1} (T : Talks 0 m.h why m.r o1 r1) (st : Trap.Step 0 { m with r := r1 } (.trap why) m1) :
    ∃ es, NAct (net m) (notes m) q es (net m1) (notes m1) ∧ es.filterMap onWire = o1.filterMap onWire := by
  obtain ⟨es, a, b⟩ := stranger_call R r nk T st
  have R1 : Reached 0 X H0 { m with r := r1 } := T.reached (by cases st; assumption) R
  have r' : Running 0 { m with r := r1 } q := r
  have R2 := R1.next st
  refine ⟨es, ⟨a, .strange (net_live r.1) nk (fun x ne => ?_) (notes_lt R2 q) fun h => notes_dead (net_none h)⟩, b⟩
  have nx := note_next R1 st x
  by_cases k : Knocks 0 q x { m with r := r1 } (.trap why)
  · exact .inr ⟨by rw [net_live (show live 0 m.h x from k.2.2.2.2.2)]; nofun, nx.2.1 q k⟩
  · exact .inl (nx.2.2 (fun h => ne (runs_one R1 r' h.1)) (fun h => ne (runs_one R1 r' h.2.1)) fun c h => k ((runs_one R1 r' h.2.1) ▸ h))
end
end Many

/-! ## Part 4. On the machine of UserCode.lean -/
namespace MIR.Calls.Paging.Process.Trap.Entry.UserCode
open MIR X86 FailKAT Many
section
variable {u : ULay} {X : PMem} {H0 : FailKAT.Heap Val} {pc : Nat} {m0 : Mach} {l : List Round} {o : List Io}
/-- **While only the program itself does something**, the other processes stay as they are, and all notes -/
theorem user_notes {s0 s m o' s0' s' q} (H : Hist u 0 X H0 pc m0 l o (.code s0 s)) (F : Fine 0 X H0 s m) (md : s.mode = .user) (r : Running 0 m q) (P : Along u 0 (fun _ s' => s'.mode = .user) (.code s0 s) o' (.code s0' s')) (u' : s'.mode = .user) :
    ∃ m', Fine 0 X H0 s' m' ∧ Running 0 m' q ∧ (∀ x, x ≠ q → net m' x = net m x) ∧ notes m' = notes m := by
  obtain ⟨m', F', a, b, c⟩ := P.arrives (T := fun _ m' => Running 0 m' q ∧ (∀ x, x ≠ q → net m' x = net m x) ∧ notes m' = notes m) H (.here ⟨md, m, F, r, fun _ _ => rfl, rfl⟩) (fun s2 m2 d s3 w F2 us n ⟨r2, k, k2⟩ => by
    refine ⟨fun m3 a st nt => ?_, fun e ed _ _ _ _ _ => ?_⟩
    · obtain ⟨lv, c3⟩ := ends_itself F2.reached r2.1 st fun ⟨_, why, e, _⟩ => nt why e
      refine ⟨⟨lv, ?_⟩, fun x ne => (user_net F2.reached st nt fun r' => ne (runs_one F2.reached r2 r')).trans (k x ne), (user_note F2.reached st nt).trans k2⟩
      rw [c3, ← r2.2]
      cases st with
      | comp => rfl
      | write => unfold cpuWrite; split; rfl; split <;> rfl
      | trap => exact absurd rfl (nt _)
    · subst ed
      obtain ⟨_, e, _⟩ := OneCpu.before_event (s0 := s2) us
      rw [n] at e; cases e) u'
  exact ⟨m', F', a, b, c⟩
end
end MIR.Calls.Paging.Process.Trap.Entry.UserCode
#print axioms Many.NActs.honest
#print axioms Many.NActs.heard
#print axioms Many.call_noted
#print axioms Many.stranger_noted
#print axioms MIR.Calls.Paging.Process.Trap.Entry.UserCode.user_notes
