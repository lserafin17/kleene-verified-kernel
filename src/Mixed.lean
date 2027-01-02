-- SPDX-License-Identifier: Apache-2.0
/-
  Compiled programs **among strangers**, on the machine of calls: what `Library.lean` does for programs that are all known, for an image in which only some pages have a known program.

  On the machine of calls a process is the list of the calls that its compiled code has made, and its window.  Here it is either that (`Guest`), or a **stranger**: a process about which nothing is known, whatever it was started from.  A step (`MStep`) is one of three things, whoever makes it:
    * `own`: something that nobody else notices.  For a known program: a call, as in `Library.lean`.  For a stranger: it writes or reads a character, or is over, or nothing that can be seen;
    * `mail`: a message arrives in the open window of a known program.  If a stranger has sent it, it is any word of 64 bits, also the one by which the library says that nothing has come;
    * `birth`: there is a new process.  A known program starts what is in the page; a stranger may start anything, also a program that is known.
  The kernel notes who has used a window, and the machine does, too (`Guest.by_`).  A program learns it with `msg_from`.

  A program can say that only one other process may send it messages (`msg_only`, `Guest.only`).  Then everybody else is refused, and that one is heard at its first try (Part 6).

  With `msg_recv` a program can be silenced by one message, `none_`: it waits for ever then, with its window closed.  `msg_take` opens the window again.

    Part 1  the machine                                        Part 4  that every step of `Act` in `Pact.lean` is one of part 1
    Part 2  the steps of `Act`, in three kinds                 Part 5  what follows, from any moment on
    Part 3  a known process among strangers (`Good`)           Part 6  a window for one process only

  Main theorems: `Matches.acts`: whatever all processes do, the known ones and the strangers, is what this machine says.  `Good.known`: a program that is known never does anything forbidden or unknown, whoever the others are.
  `MStep.spared`, `MStep.heard`, `Only.first_try`: who waits for one process only is left alone by all others, and hears that one at its first try, whoever the others are.  `gives_up`: who waits with `msg_wait` needs nobody to come to an end.  `honest`: what a program is told was sent by somebody who was allowed to, by what the program itself has said before.
  `Matches.named`: any process that begins with the page of a known program can be taken for a known one from then on, whoever has started it, and whatever has happened before.
-/
import Library
import Notes
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option autoImplicit false
set_option linter.deprecated false
namespace Many.Mixed
open Machine (Word Reg Flags St Op Env rdN wrN may exec)
open MIR.Calls.Paging.Process.Trap (Io)
open Solo (View Code)
open Solo.Hosted (codeL codeL_next codeL_in Ways Near Returned backTo dat top mainA)
open Solo.Parrot (base read written read_app written_app)
open OneCpu (W wd)
open Many.Piped (M sk Dressed Loop AskP word Rich Rts P1 P2 nb On ip2 arg_W page_is rts_back rts_page at_reg mail_off ext_wd)
open Many.Library (Fn Call Able Prog Box Due AtCall low low_lt cl loops begins to_call has_state way_op none_ head tail returns ret_ways rich after_get after_put after_send after_start after_whom after_knock after_only after_hear after_doze after_nap page_off Place)

/-! ## Part 1. The machine of calls, with strangers -/
/-- **A process that is known, seen from its calls**: the number `k` of its program; whether it has the whole image (the first process) or only the page of its program; its calls so far; its window; with which function it waits for a message, if it does; who has used its window last, since it has opened it (16: nobody); who may use it (16: everybody); and for `msg_wait` how often it was told to look, and how many looks are left -/
structure Guest where
  k : Nat
  whole : Bool
  A : List Call
  box : Box
  fn : Fn
  by_ : Nat
  only : Nat
  n : Nat
  left : Nat
/-- it has made one more call, and its window is closed -/
def Guest.did (X : Guest) (c : Call) : Guest := { X with A := X.A ++ [c], box := .shut }
/-- its window is open -/
def Guest.opens (X : Guest) (f : Fn) : Guest := { X with box := .open_, fn := f, by_ := 16 }
/-- ... and it is about to look `n` times whether a message has come -/
def Guest.waits (X : Guest) (n : Nat) : Guest := { X with box := .open_, fn := .wait, by_ := 16, n := n, left := n }
/-- **the process `q` may not use its window**: that is for somebody else only -/
def Guest.bars (X : Guest) (q : Nat) : Prop := X.only ≠ 16 ∧ X.only ≠ q
/-- the word `w` has come from the process `q`, and its window is closed -/
def Guest.gets (X : Guest) (q w : Nat) : Guest := { X with box := .full w, by_ := q }
/-- a new process -/
def fresh (k : Nat) (whole : Bool) : Guest := ⟨k, whole, [], .shut, .recv, 16, 16, 0, 0⟩
/-- **A process**: a stranger, of which nothing is known; or a known program -/
inductive Who | wild | known (X : Guest)
/-- all processes, by their numbers -/
abbrev Town := Nat → Option Who
def Town.set (C : Town) (q : Nat) (W : Option Who) : Town := fun x => if x = q then W else C x
/-- the known program in the page `y` of the memory of a known process, counted from 0x400000.  `kn`: the pages of the image that have one -/
def page (kn : Nat → Bool) (X : Guest) (y : Nat) : Option Nat := if X.whole then (if kn y then some y else none) else if y = 0 then some X.k else none
/-- a process that begins with such a page, or with another one -/
def newcomer : Option Nat → Who
  | some j => .known (fresh j false)
  | none => .wild
/-- what a stranger is after a step: it is over, or still a stranger -/
def Left (o : Option Who) : Prop := o = none ∨ o = some .wild
/-- **What the process `q` does so that nobody else notices it**: what is read, what is written, and what it is then -/
inductive Own (Poss : Nat → List Call → Prop) (C : Town) (q : Nat) : Who → List Nat → List Nat → Option Who → Prop
  | stay {X} : Own Poss C q (.known X) [] [] (some (.known X))
  | got {X c} : X.box = .shut → c < 256 → Poss X.k (X.A ++ [⟨.get, 0, 0, c⟩]) → Own Poss C q (.known X) [c] [] (some (.known (X.did ⟨.get, 0, 0, c⟩)))
  | put {X n} : X.box = .shut → n < 2 ^ 32 → Poss X.k (X.A ++ [⟨.put, n, 0, 0⟩]) → Own Poss C q (.known X) [] [n % 256] (some (.known (X.did ⟨.put, n, 0, 0⟩)))
  /-- it waits for a message, which may be any number -/
  | opens {X f} : X.box = .shut → f = .recv ∨ f = .take → (∀ w, w < 2 ^ 32 → Poss X.k (X.A ++ [⟨f, 0, 0, w⟩])) → Own Poss C q (.known X) [] [] (some (.known (X.opens f)))
  /-- it gets the lower half of the word that has come, unless that is `none_` -/
  | hears {X w} : X.box = .full w → X.fn = .recv ∨ X.fn = .take → w < 2 ^ 64 → w ≠ none_ → Poss X.k (X.A ++ [⟨X.fn, 0, 0, w % 2 ^ 32⟩]) → Own Poss C q (.known X) [] [] (some (.known (X.did ⟨X.fn, 0, 0, w % 2 ^ 32⟩)))
  /-- that is a message that says nothing: `msg_take` opens the window again -/
  | again {X} : X.box = .full none_ → X.fn = .take → Own Poss C q (.known X) [] [] (some (.known (X.opens .take)))
  /-- it asks who has sent the last message, and what it is told is true -/
  | asks {X} : X.box = .shut → Poss X.k (X.A ++ [⟨.whom, 0, 0, X.by_⟩]) → Own Poss C q (.known X) [] [] (some (.known (X.did ⟨.whom, 0, 0, X.by_⟩)))
  /-- it says that only the process `c` may send it messages from now on, or, with 16 or more, that everybody may -/
  | admits {X c} : X.box = .shut → c < 2 ^ 32 → Poss X.k (X.A ++ [⟨.only, c, 0, 0⟩]) → Own Poss C q (.known X) [] [] (some (.known { X.did ⟨.only, c, 0, 0⟩ with only := min c 16 }))
  /-- ... and nothing changes, since there is no such process.  (When that is the answer, isn't said) -/
  | admits_not {X c} : X.box = .shut → c < 16 → Poss X.k (X.A ++ [⟨.only, c, 0, 4⟩]) → Own Poss C q (.known X) [] [] (some (.known (X.did ⟨.only, c, 0, 4⟩)))
  /-- it opens its window, and will look at most `n` times -/
  | waits {X n} : X.box = .shut → n < 2 ^ 32 → (∀ w, w < 2 ^ 32 → Poss X.k (X.A ++ [⟨.wait, n, 0, w⟩])) → Own Poss C q (.known X) [] [] (some (.known (X.waits n)))
  /-- the others get their turns, and then it looks -/
  | looks {X} : X.fn = .wait → X.box ≠ .shut → X.left ≠ 0 → Own Poss C q (.known X) [] [] (some (.known { X with left := X.left - 1 }))
  /-- it closes its window, and gets the lower half of the word that has come; or nothing has come, or `none_`, and **no look is left**: then it gets that of `none_` -/
  | waited {X w} : X.fn = .wait → X.box = .full w ∨ X.box = .open_ ∧ w = none_ → w < 2 ^ 64 → (w = none_ → X.left = 0) → Poss X.k (X.A ++ [⟨.wait, X.n, 0, w % 2 ^ 32⟩]) → Own Poss C q (.known X) [] [] (some (.known { X.did ⟨.wait, X.n, 0, w % 2 ^ 32⟩ with by_ := 16 }))
  /-- a message that no known program gets: it is refused, or a stranger gets it -/
  | sends_not {X to w r} : X.box = .shut → (to = q ∨ ∀ Y, C to = some (.known Y) → Y.box ≠ .open_ ∨ Y.bars q) → w < 2 ^ 32 → (r = 0 → to ≠ q ∧ C to = some .wild) → r < 100 → Poss X.k (X.A ++ [⟨.send, to, w, r⟩]) → Own Poss C q (.known X) [] [] (some (.known (X.did ⟨.send, to, w, r⟩)))
  /-- it knocks at a process, and is told whether it is there; what that does is said in `Tell` -/
  | knocks {X to r} : X.box = .shut → to < 2 ^ 32 → r = 0 ∨ r = 4 → Poss X.k (X.A ++ [⟨.knock, to, 0, r⟩]) → Own Poss C q (.known X) [] [] (some (.known (X.did ⟨.knock, to, 0, r⟩)))
  /-- somebody has knocked at it; who, is said in `Tell` -/
  | called {X w} : X.box = .shut → w ≠ 0 → w < 2 ^ 16 → Poss X.k (X.A ++ [⟨.hear, 0, 0, w⟩]) → Own Poss C q (.known X) [] [] (some (.known (X.did ⟨.hear, 0, 0, w⟩)))
  | starts_not {X y r} : X.box = .shut → 16 ≤ r → r < 100 → Poss X.k (X.A ++ [⟨.start, y, 0, r⟩]) → Own Poss C q (.known X) [] [] (some (.known (X.did ⟨.start, y, 0, r⟩)))
  | exits {X} : X.box = .shut → Poss X.k (X.A ++ [⟨.exit, 0, 0, 0⟩]) → Own Poss C q (.known X) [] [] none
  | wild {o} : Left o → Own Poss C q .wild [] [] o
  | speaks {o} (x : Io) : Left o → Own Poss C q .wild (read [x]) (written [x]) o
/-- **It sends the word `w` to the known program `x`**, whose window is open, and which takes messages from it -/
inductive Mails (Poss : Nat → List Call → Prop) : Who → Nat → Nat → Option Who → Prop
  | known {X x w} : X.box = .shut → w < 2 ^ 32 → Poss X.k (X.A ++ [⟨.send, x, w, 0⟩]) → Mails Poss (.known X) x w (some (.known (X.did ⟨.send, x, w, 0⟩)))
  | wild {x w o} : Left o → w < 2 ^ 64 → Mails Poss .wild x w o
/-- **It starts a process**, which gets the number `i` and is `Z` -/
inductive Bears (kn : Nat → Bool) (Poss : Nat → List Call → Prop) : Who → Nat → Option Who → Who → Prop
  | known {X y i} : X.box = .shut → Poss X.k (X.A ++ [⟨.start, y, 0, i⟩]) → Bears kn Poss (.known X) i (some (.known (X.did ⟨.start, y, 0, i⟩))) (newcomer (page kn X y))
  | wild {i o z} : Left o → (∀ j, z = some j → kn j = true) → Bears kn Poss .wild i o (newcomer z)
/-- **One step**, of the process `q` -/
inductive MStep (kn : Nat → Bool) (Poss : Nat → List Call → Prop) (C : Town) (q : Nat) : List Nat → List Nat → Town → Prop
  | own {V i o V'} : C q = some V → Own Poss C q V i o V' → MStep kn Poss C q i o (C.set q V')
  | mail {V V' x Y w} : C q = some V → x ≠ q → C x = some (.known Y) → Y.box = .open_ → Mails Poss V x w V' → (nb : ¬ Y.bars q := by exact fun h => h.1 rfl) → MStep kn Poss C q [] [] ((C.set q V').set x (some (.known (Y.gets q w))))
  | birth {V V' i Z} : C q = some V → C i = none → i < 16 → Bears kn Poss V i V' Z → MStep kn Poss C q [] [] ((C.set q V').set i (some Z))
/-- any number of steps, what has been read and what has been written -/
inductive MSteps (kn : Nat → Bool) (Poss : Nat → List Call → Prop) (C : Town) : List Nat → List Nat → Town → Prop
  | nil : MSteps kn Poss C [] [] C
  | snoc {I O C1 q i o C2} : MSteps kn Poss C I O C1 → MStep kn Poss C1 q i o C2 → MSteps kn Poss C (I ++ i) (O ++ o) C2
section
variable {kn : Nat → Bool} {Poss Poss' : Nat → List Call → Prop} {C C' : Town} {q x : Nat} {W : Option Who}
theorem set_same : C.set q W q = W := if_pos rfl
theorem set_ne (h : x ≠ q) : C.set q W x = C x := if_neg h
/-- it matters only which calls are possible -/
theorem MStep.imp (h : ∀ {k A}, Poss k A → Poss' k A) {i o : List Nat} (g : MStep kn Poss C q i o C') : MStep kn Poss' C q i o C' := by
  cases g with
  | own c s =>
    refine .own c ?_
    cases s with
    | stay => exact .stay
    | got a b d => exact .got a b (h d)
    | put a b d => exact .put a b (h d)
    | opens a b d => exact .opens a b fun w l => h (d w l)
    | hears a b d e f => exact .hears a b d e (h f)
    | again a b => exact .again a b
    | asks a b => exact .asks a (h b)
    | admits a b d => exact .admits a b (h d)
    | admits_not a b d => exact .admits_not a b (h d)
    | waits a b d => exact .waits a b fun w l => h (d w l)
    | looks a b d => exact .looks a b d
    | waited a b d e f => exact .waited a b d e (h f)
    | sends_not a b d e f g => exact .sends_not a b d e f (h g)
    | knocks a b d e => exact .knocks a b d (h e)
    | called a b d e => exact .called a b d (h e)
    | starts_not a b d e => exact .starts_not a b d (h e)
    | exits a b => exact .exits a (h b)
    | wild a => exact .wild a
    | speaks x a => exact .speaks x a
  | mail c n c' b s nb => exact .mail c n c' b (by cases s with | known a b d => exact .known a b (h d) | wild a b => exact .wild a b) nb
  | birth c n l s => exact .birth c n l (by cases s with | known a d => exact .known a (h d) | wild a b => exact .wild a b)
theorem MSteps.imp (h : ∀ {k A}, Poss k A → Poss' k A) {I O : List Nat} (g : MSteps kn Poss C I O C') : MSteps kn Poss' C I O C' := by
  induction g with
  | nil => exact .nil
  | snoc _ g ih => exact ih.snoc (g.imp h)
theorem MSteps.trans {C1 C2 : Town} {I O I' O' : List Nat} (h : MSteps kn Poss C I O C1) (g : MSteps kn Poss C1 I' O' C2) : MSteps kn Poss C (I ++ I') (O ++ O') C2 := by
  induction g with
  | nil => rw [List.append_nil, List.append_nil]; exact h
  | snoc _ s ih => rw [← List.append_assoc, ← List.append_assoc]; exact .snoc ih s
/-- **An invariant** of all processes and of what has been read and written -/
theorem MSteps.always {C0 : Town} {J : List Nat → List Nat → Town → Prop} (i : J [] [] C0) (k : ∀ I O C q i o C', J I O C → MStep kn Poss C q i o C' → J (I ++ i) (O ++ o) C') : ∀ {I O C}, MSteps kn Poss C0 I O C → J I O C := fun h => by
  induction h with
  | nil => exact i
  | snoc _ g ih => exact k _ _ _ _ _ _ _ ih g
end

/-! ### Who has knocked -/
/-- **What a step of the process `q`, from `C` to `C'`, does to the notes `B`** of who has knocked at whom (`Notes.lean`), and what the two functions for it answer -/
inductive Tell (C : Town) (q : Nat) (C' : Town) (B : Notes) : Notes → Prop
  /-- it has knocked at the process `to`, which is there: that one has its bit now -/
  | knocks {X to} : C q = some (.known X) → C to ≠ none → C' = C.set q (some (.known (X.did ⟨.knock, to, 0, 0⟩))) → Tell C q C' B (B.knock to q)
  | knocks_not {X to} : C q = some (.known X) → C to = none → C' = C.set q (some (.known (X.did ⟨.knock, to, 0, 4⟩))) → Tell C q C' B B
  /-- it is told who has knocked at it, **exactly**, and its notes are empty then -/
  | called {X} : C q = some (.known X) → B q ≠ 0 → C' = C.set q (some (.known (X.did ⟨.hear, 0, 0, B q⟩))) → Tell C q C' B (B.put q 0)
  | exits {X} : C q = some (.known X) → C' q = none → Tell C q C' B (B.put q 0)
  /-- any other call, or none -/
  | other {X X'} : C q = some (.known X) → C' q = some (.known X') → (X'.A = X.A ∨ ∃ c, X'.A = X.A ++ [c] ∧ c.fn ≠ .knock ∧ c.fn ≠ .hear) → Tell C q C' B B
  /-- a stranger may have knocked at anybody who is there, **in its own name** -/
  | strange {B'} : C q = some .wild → (∀ x, x ≠ q → B' x = B x ∨ C x ≠ none ∧ B' x = B x ||| 2 ^ q) → B' q < 2 ^ 16 → (C' q = none → B' q = 0) → Tell C q C' B B'
/-- **One step with the notes** -/
def NStep (kn : Nat → Bool) (Poss : Nat → List Call → Prop) (C : Town) (B : Notes) (q : Nat) (i o : List Nat) (C' : Town) (B' : Notes) : Prop := MStep kn Poss C q i o C' ∧ Tell C q C' B B'
/-- any number of steps, with the notes -/
inductive NSteps (kn : Nat → Bool) (Poss : Nat → List Call → Prop) (C : Town) (B : Notes) : List Nat → List Nat → Town → Notes → Prop
  | nil : NSteps kn Poss C B [] [] C B
  | snoc {I O C1 B1 q i o C2 B2} : NSteps kn Poss C B I O C1 B1 → NStep kn Poss C1 B1 q i o C2 B2 → NSteps kn Poss C B (I ++ i) (O ++ o) C2 B2
theorem NSteps.steps {kn : Nat → Bool} {Poss : Nat → List Call → Prop} {C C' : Town} {B B' : Notes} {I O : List Nat} (h : NSteps kn Poss C B I O C' B') : MSteps kn Poss C I O C' := by
  induction h with
  | nil => exact .nil
  | snoc _ g ih => exact ih.snoc g.1

/-! ## Part 2. The steps of `Act`, in three kinds -/
/-- **Whatever a process does, known or not**, is one of three things for the others -/
theorem _root_.Many.Act.kinds {N N' : Net} {q : Nat} {e : List Io} (g : Act N q e N') : ∃ T o, N q = some T ∧ ((e = [] ∨ ∃ x, e = [x]) ∧ N' = N.put q o ∨
    e = [] ∧ (∃ x R j m, x ≠ q ∧ N x = some R ∧ ¬ R.bars q ∧ 0 < R.len ∧ j ≤ R.len ∧ N' = (N.put q o).put x (some (R.deliver q j m))) ∨
    e = [] ∧ ∃ i pc m, i < 16 ∧ N i = none ∧ N' = (N.put q o).put i (some (child pc m))) := by
  cases g with
  | alone t => exact ⟨_, _, t, .inl ⟨.inl rfl, rfl⟩⟩
  | speaks x t => exact ⟨_, _, t, .inl ⟨.inr ⟨x, rfl⟩, rfl⟩⟩
  | sends t _ ne to nb l0 jl _ => exact ⟨_, _, t, .inr (.inl ⟨rfl, _, _, _, _, ne, to, nb, l0, jl, rfl⟩)⟩
  | starts t _ i16 no => exact ⟨_, _, t, .inr (.inr ⟨rfl, _, _, _, i16, no, rfl⟩)⟩
  | step g =>
    have one := g.one
    cases g with
    | own t => exact ⟨_, _, t, .inl ⟨one, rfl⟩⟩
    | @sends T R j a t c r ne to _ _ a3 a4 nb _ a6 => exact ⟨_, _, t, .inr (.inl ⟨rfl, _, R, j, bytes T.v (arg T.v 4), ne, to, nb, by omega, by rcases a6 with h | h <;> omega, rfl⟩)⟩
    | @starts T i t _ _ i16 no => exact ⟨_, _, t, .inr (.inr ⟨rfl, i, arg T.v 5, bytes T.v (arg T.v 4 / 4096 * 4096), i16, no, rfl⟩)⟩
    | _ => exact ⟨_, _, ‹_›, .inl ⟨one, rfl⟩⟩

/-! ## Part 3. A known process among strangers -/
/-- **The known programs of an image**: page `k` has one, `p k`, if `kn k`.  Nothing is asked of the other pages, nor of what the known ones start -/
structure Stock (kn : Nat → Bool) (p : Nat → Prog) : Prop where
  lt : ∀ {k}, kn k = true → k < 16
  dressed : ∀ {k}, kn k = true → Dressed head tail (p k).l
  able : ∀ {k}, kn k = true → Able (p k).l (p k).rd (p k).wr (p k).B
section
variable {kn : Nat → Bool} {p : Nat → Prog} {S0 : View}
/-- the rights with which a process begins -/
def org (S0 : View) (X : Guest) : View := if X.whole then S0 else nb S0
/-- the known programs that it has in its memory -/
def Codes (kn : Nat → Bool) (p : Nat → Prog) (X : Guest) (v : View) : Prop := ∀ y j, page kn X y = some j → Code v (base + 4096 * y) (p j).l
/-- its window: open, and its word says that nothing has come; or closed, and its word is what has come -/
def Mail (T : Task) : Box → Prop
  | .shut => False
  | .open_ => T.len = 1 ∧ T.at_ = M ∧ word T.v.st.mem = none_
  | .full w => T.len = 0 ∧ word T.v.st.mem = w
/-- where it is while it waits with `msg_take`: on its way to sleep and to the question who has used its window; or somebody has, and it is about to look; or it has looked, there is nothing, and it is about to open the window again -/
inductive Spot (T : Task) (b : Box) : Prop
  | rest : Mail T b → (T.v.ip = W (base + 3806) ∨ T.v.ip = W (base + 3811) ∧ T.v.st.g 0 = 10 ∨ T.v.ip = W (base + 3813) ∨ T.v.ip = W (base + 3818) ∧ T.v.st.g 0 = 11 ∨ T.v.ip = W (base + 3820) ∧ T.v.st.g 0 = W 16 ∨ T.v.ip = W (base + 3824) ∧ Machine.Cond.e.holds T.v.st.fl = true) → Spot T b
  | look {w} : b = .full w → Mail T b → (T.v.ip = W (base + 3820) ∧ T.v.st.g 0 ≠ W 16 ∨ T.v.ip = W (base + 3824) ∧ Machine.Cond.e.holds T.v.st.fl = false ∨ T.v.ip = W (base + 3826)) → Spot T b
  | again : b = .full none_ → Mail T b → (T.v.ip = W (base + 3829) ∧ T.v.st.g 0 = W none_ ∨ T.v.ip = W (base + 3833) ∧ Machine.Cond.e.holds T.v.st.fl = true ∨ T.v.ip = W (base + 3794) ∨ T.v.ip = W (base + 3799) ∧ T.v.st.g 4 = 1 ∨ T.v.ip = W (base + 3804) ∧ T.v.st.g 0 = 2 ∧ T.v.st.g 4 = 1) → Spot T b
/-- a message that says something has come -/
def Come (b : Box) : Prop := ∃ w, b = .full w ∧ w ≠ none_
/-- where it is while it waits with `msg_wait`, and `l` looks are left: on its way to a look, or behind one; or it is about to close its window, since none is left, or something has come -/
inductive Look (v : View) (l : Nat) (b : Box) : Prop
  | ask : v.ip = W (base + 3915) → v.st.g 3 = W l → Look v l b
  | asked : v.ip = W (base + 3918) → v.st.g 3 = W l → (Machine.Cond.e.holds v.st.fl = true ↔ l = 0) → Look v l b
  | more : v.ip = W (base + 3920) → v.st.g 3 = W l → l ≠ 0 → Look v l b
  | less : v.ip = W (base + 3924) → v.st.g 3 = W (l - 1) → l ≠ 0 → Look v l b
  | turn : v.ip = W (base + 3929) → v.st.g 3 = W (l - 1) → l ≠ 0 → v.st.g 0 = 11 → Look v l b
  | look : v.ip = W (base + 3931) → v.st.g 3 = W l → Look v l b
  | seen : v.ip = W (base + 3934) → v.st.g 3 = W l → (v.st.g 0 = W none_ ∨ v.st.g 0 ≠ W none_ ∧ Come b) → Look v l b
  | sure : v.ip = W (base + 3938) → v.st.g 3 = W l → (Machine.Cond.e.holds v.st.fl = true ∨ Machine.Cond.e.holds v.st.fl = false ∧ Come b) → Look v l b
  | stop : v.ip = W (base + 3940) ∨ v.ip = W (base + 3945) ∧ v.st.g 4 = 0 ∨ v.ip = W (base + 3950) ∧ v.st.g 4 = 0 ∧ v.st.g 0 = 2 → l = 0 ∨ Come b → Look v l b
/-- **A process and its calls**, as in `Library.lean`: it is on its way to the questions for its two pages; or it runs, and is on its way to its next call; or it waits for a message -/
inductive Life (p : Nat → Prog) (S0 : View) (T : Task) (X : Guest) : Prop
  | mail : T.len = 0 → X.A = [] → X.box = .shut → Rts T.v (org S0 X) → On (p X.k).l (AskP 3584 M fun _ => True) T.v → Life p S0 T X
  | data : T.len = 0 → X.A = [] → X.box = .shut → Rts T.v (P1 (org S0 X)) → On (p X.k).l (AskP 3606 dat fun _ => True) T.v → Life p S0 T X
  | run : T.len = 0 → X.box = .shut → Rts T.v (P2 (org S0 X)) → On (p X.k).l (AtCall (p X.k).rd (p X.k).B X.A) T.v → Life p S0 T X
  | waits {z} : X.fn = .recv → Rts T.v (P2 (org S0 X)) → (p X.k).B X.A (z, W Fn.recv.adr) → may (p X.k).rd 8 (z.g Machine.rsp) = true → Near T.v.st z → T.v.st.g 5 = W M → Place T.v → Mail T X.box → Life p S0 T X
  | takes {z} : X.fn = .take → Rts T.v (P2 (org S0 X)) → (p X.k).B X.A (z, W Fn.take.adr) → may (p X.k).rd 8 (z.g Machine.rsp) = true → Near T.v.st z → T.v.st.g 5 = W M → Spot T X.box → Life p S0 T X
  | looks {z} : X.fn = .wait → Rts T.v (P2 (org S0 X)) → (p X.k).B X.A (z, W Fn.wait.adr) → may (p X.k).rd 8 (z.g Machine.rsp) = true → Near T.v.st z → T.v.st.g 5 = W M → X.n = low (z.g 5) → X.left < 2 ^ 32 → Mail T X.box → Look T.v X.left X.box → Life p S0 T X
structure Good (kn : Nat → Bool) (p : Nat → Prog) (S0 : View) (T : Task) (X : Guest) : Prop where
  k : kn X.k = true
  /-- who may use its window -/
  only : T.only = X.only
  /-- what the kernel would answer to the question who has used its window -/
  who : T.sender = X.by_
  few : X.by_ ≤ 16
  own : page kn X 0 = some X.k
  codes : Codes kn p X T.v
  life : Life p S0 T X
/-- a process, on the machine with instructions and on that of calls -/
inductive Is (kn : Nat → Bool) (p : Nat → Prog) (S0 : View) : Option Task → Option Who → Prop
  | none : Is kn p S0 none none
  | wild {T} : Is kn p S0 (some T) (some .wild)
  | known {T X} : Good kn p S0 T X → Is kn p S0 (some T) (some (.known X))
/-- **All processes are the ones that the calls say** -/
def Matches (kn : Nat → Bool) (p : Nat → Prog) (S0 : View) (N : Net) (C : Town) : Prop := ∀ x, Is kn p S0 (N x) (C x)
abbrev Poss := Many.Library.Poss
section
variable {N : Net} {C : Town} {q : Nat} {T : Task} {X : Guest} {o : Option Task} {w : Option Who}
theorem Matches.put (h : Matches kn p S0 N C) (g : Is kn p S0 o w) : Matches kn p S0 (N.put q o) (C.set q w) := fun x => by
  by_cases e : x = q
  · subst e; rw [put_same, set_same]; exact g
  · rw [put_ne e, set_ne e]; exact h x
theorem Matches.keep (h : Matches kn p S0 N C) (g : Is kn p S0 o (C q)) : Matches kn p S0 (N.put q o) C := fun x => by
  by_cases e : x = q
  · subst e; rw [put_same]; exact g
  · rw [put_ne e]; exact h x
theorem is_left (o : Option Task) : ∃ w, Left w ∧ Is kn p S0 o w := by
  cases o with
  | none => exact ⟨_, .inl rfl, .none⟩
  | some T => exact ⟨_, .inr rfl, .wild⟩
end
theorem page_k {X : Guest} (h : kn X.k = true) {y j : Nat} (s : page kn X y = some j) : kn j = true := by
  unfold page at s; split at s
  · split at s <;> cases s; assumption
  · split at s <;> cases s; exact h
theorem page_lt (S : Stock kn p) {X : Guest} {y j : Nat} (h : page kn X y = some j) : y < 16 := by
  unfold page at h; split at h
  · split at h
    · exact S.lt ‹_›
    · cases h
  · split at h
    · omega
    · cases h
/-- **Nobody may write where the programs are** -/
theorem page_ro (ro : ∀ a, S0.wr a = false) {X : Guest} {v : View} (R : Rts v (org S0 X) ∨ Rts v (P1 (org S0 X)) ∨ Rts v (P2 (org S0 X))) {a : Word} (h : a.toNat / 4096 < 1040) : v.wr a = false := by
  have := @Many.Library.shelf_ro S0 ro ⟨X.k, X.whole, [], .shut⟩ v R a h
  exact this
/-- the programs stay where they are, if the bytes below the page for data do -/
theorem Codes.keep (S : Stock kn p) {X : Guest} (k : kn X.k = true) {v v' : View} (C : Codes kn p X v) (h : ∀ a : Word, a.toNat / 4096 < 1040 → v'.ex a = v.ex a ∧ v'.st.mem a = v.st.mem a) : Codes kn p X v' := fun y j s i x e => by
  have hb : base = 4194304 := rfl
  have y16 := page_lt S s
  have l := (S.dressed (page_k k s)).len
  have lt := (List.getElem?_eq_some_iff.1 e).1
  obtain ⟨a, b⟩ := h (W (base + 4096 * y + i)) (by rw [OneCpu.W_nat (by omega)]; omega)
  rw [a, b]; exact C y j s i x e
theorem Good.code {T : Task} {X : Guest} (G : Good kn p S0 T X) : Code T.v base (p X.k).l := G.codes 0 X.k G.own
/-- it has its page for messages -/
theorem Good.page1 (Y : Stock kn p) {T : Task} {X : Guest} (G : Good kn p S0 T X) (z : T.len = 0) (a : X.A = []) (b : X.box = .shut) (R : Rts T.v (org S0 X)) (h : AskP 3584 M (fun _ => True) (T.v.st, T.v.ip)) : Good kn p S0 ⟨(T.v.back 0).page (M / 4096) true, T.at_, T.len, T.only⟩ X := by
  refine ⟨G.k, G.only, G.who, G.few, G.own, Codes.keep Y G.k G.codes (page_off (v := T.v.back 0) (by decide)), .data z a b (rts_page (rts_back R)) ?_⟩
  show Ways _ _ _ _ (_, T.v.ip + 2)
  rw [ip2 h.1]
  exact (loops (Y.dressed G.k)).1.out rfl fun fl => (loops (Y.dressed G.k)).2.into (by decide) trivial
/-- ... and that for data and stack, and its compiled code begins -/
theorem Good.page2 (Y : Stock kn p) {T : Task} {X : Guest} (G : Good kn p S0 T X) (z : T.len = 0) (a : X.A = []) (b : X.box = .shut) (R : Rts T.v (P1 (org S0 X))) (h : AskP 3606 dat (fun _ => True) (T.v.st, T.v.ip)) : Good kn p S0 ⟨(T.v.back 0).page (dat / 4096) true, T.at_, T.len, T.only⟩ X := by
  have R' : Rts ((T.v.back 0).page (dat / 4096) true) (P2 (org S0 X)) := rts_page (rts_back R)
  refine ⟨G.k, G.only, G.who, G.few, G.own, Codes.keep Y G.k G.codes (page_off (v := T.v.back 0) (by decide)), .run z b R' ?_⟩
  show Ways _ _ _ _ (_, T.v.ip + 2)
  rw [ip2 h.1, a]
  exact (loops (Y.dressed G.k)).2.out rfl fun fl => begins (Y.dressed G.k) (Y.able G.k) (rich (Y.able G.k) R') fun a e => if_pos e
/-- **A new process** with the bytes of a known program, whoever has started it -/
theorem Good.born (Y : Stock kn p) {j : Nat} (k : kn j = true) {m : Nat → BitVec 8} (h : ∀ i x, (p j).l[i]? = some x → (m i).toNat = x) : Good kn p S0 (child base m) (fresh j false) := by
  have hb : base = 4194304 := rfl
  have Dj := Y.dressed k
  refine ⟨k, rfl, sender_child _ _, Nat.le_refl _, rfl, fun y' j' s' => ?_, .mail rfl rfl rfl ⟨rfl, rfl, rfl⟩ ?_⟩
  · have s' : (if y' = 0 then some j else none) = some j' := s'
    split at s' <;> cases s'
    rename_i y0; subst y0
    intro i x e
    have lt : i < (p j).l.length := (List.getElem?_eq_some_iff.1 e).1
    have := Dj.len
    have e1 : (W (base + 4096 * 0 + i)).toNat = base + i := by rw [OneCpu.W_nat (by omega)]; omega
    have q1 : (base + i) / 4096 = base / 4096 := by omega
    show decide ((W (base + 4096 * 0 + i)).toNat / 4096 = base / 4096) = true ∧ (if (W (base + 4096 * 0 + i)).toNat / 4096 = base / 4096 then m ((W (base + 4096 * 0 + i)).toNat % 4096) else 0 : BitVec 8).toNat = x
    rw [e1, if_pos q1, decide_eq_true q1, show (base + i) % 4096 = i by omega]
    exact ⟨rfl, h i x e⟩
  · exact .one (cl Dj 0 rfl) fun _ => ⟨_, rfl, (loops Dj).1.into (by decide) trivial⟩
/-- the kernel lets the same processes use its window -/
theorem Good.bars {T : Task} {X : Guest} (G : Good kn p S0 T X) {q : Nat} : T.bars q ↔ X.bars q := by unfold Task.bars Guest.bars; rw [G.only]
/-- when a message comes in, it is where it was -/
theorem Look.gets {v v' : View} {l w : Nat} (h : Look v l .open_) (i : v'.ip = v.ip) (g : v'.st.g = v.st.g) (f : v'.st.fl = v.st.fl) : Look v' l (.full w) := by
  have no : ¬ Come .open_ := fun ⟨_, h, _⟩ => by cases h
  cases h with
  | ask a b => exact .ask (i.trans a) (g ▸ b)
  | asked a b c => exact .asked (i.trans a) (g ▸ b) (f ▸ c)
  | more a b c => exact .more (i.trans a) (g ▸ b) c
  | less a b c => exact .less (i.trans a) (g ▸ b) c
  | turn a b c d => exact .turn (i.trans a) (g ▸ b) c (g ▸ d)
  | look a b => exact .look (i.trans a) (g ▸ b)
  | seen a b c => exact .seen (i.trans a) (g ▸ b) (.inl (g ▸ c.resolve_right fun h => no h.2))
  | sure a b c => exact .sure (i.trans a) (g ▸ b) (.inl (f ▸ c.resolve_right fun h => no h.2))
  | stop a b => exact .stop (by rw [i, g]; exact a) (.inl (b.resolve_right no))
theorem Spot.mail {T : Task} {b : Box} (h : Spot T b) : Mail T b := by cases h <;> assumption
theorem mail_win {T : Task} {b : Box} {P : Prop} (wr : P) (w : Mail T b) : T.len = 0 ∧ b ≠ .open_ ∨ b = .open_ ∧ T.len = 1 ∧ T.at_ = M ∧ P := by
  cases b with
  | shut => exact w.elim
  | open_ => exact .inr ⟨rfl, w.1, w.2.1, wr⟩
  | full _ => exact .inl ⟨w.1, nofun⟩
/-- the window of a process is closed, or has one word in its page for messages, where it may write -/
theorem Good.win (Y : Stock kn p) {T : Task} {X : Guest} (G : Good kn p S0 T X) : T.len = 0 ∧ X.box ≠ .open_ ∨ X.box = .open_ ∧ T.len = 1 ∧ T.at_ = M ∧ ∀ i, i < 8 → T.v.wr (W (M + i)) = true := by
  have hM : M = 4325376 := rfl
  cases G.life with
  | mail z _ b => exact .inl ⟨z, by rw [b]; nofun⟩
  | data z _ b => exact .inl ⟨z, by rw [b]; nofun⟩
  | run z b => exact .inl ⟨z, by rw [b]; nofun⟩
  | waits _ R _ _ _ _ _ w => exact mail_win (fun i l => ((rich (Y.able G.k) R).m _ (by rw [OneCpu.W_nat (by omega)]; omega)).2) w
  | takes _ R _ _ _ _ w => exact mail_win (fun i l => ((rich (Y.able G.k) R).m _ (by rw [OneCpu.W_nat (by omega)]; omega)).2) w.mail
  | looks _ R _ _ _ _ _ _ w => exact mail_win (fun i l => ((rich (Y.able G.k) R).m _ (by rw [OneCpu.W_nat (by omega)]; omega)).2) w
/-- **A message comes in**, whatever it is, and whoever has sent it -/
theorem Good.mailed (Y : Stock kn p) {T : Task} {X : Guest} (G : Good kn p S0 T X) (o : X.box = .open_) {q j : Nat} {m : Nat → BitVec 8} (lt : q < 16) (jl : j ≤ T.len) : Good kn p S0 (T.deliver q j m) (X.gets q (word (T.deliver q j m).v.st.mem)) := by
  have hM : M = 4325376 := rfl
  have hd : dat / 4096 = 1040 := rfl
  rcases G.win Y with ⟨_, n⟩ | ⟨_, l1, at_, _⟩
  · exact absurd o n
  have off : ∀ a : Word, a.toNat / 4096 ≠ M / 4096 → (T.deliver q j m).v.st.mem a = T.v.st.mem a := fun a h => if_neg (by rw [at_]; omega)
  refine ⟨G.k, G.only, sender_deliver _ _ _ _, Nat.le_of_lt lt, G.own, Codes.keep Y G.k G.codes fun a l => ⟨rfl, off a (by omega)⟩, ?_⟩
  cases G.life with
  | mail _ _ b => rw [o] at b; cases b
  | data _ _ b => rw [o] at b; cases b
  | run _ b => rw [o] at b; cases b
  | waits f R b m N g5 pl w => exact .waits f R b m (N.other fun x e => off x (by omega)) g5 pl ⟨rfl, rfl⟩
  | takes f R b m N g5 w =>
    refine .takes f R b m (N.other fun x e => off x (by omega)) g5 ?_
    cases w with
    | rest _ pl =>
      by_cases h : T.v.ip = W (base + 3820) ∧ T.v.st.g 0 ≠ W 16
      · exact .look rfl ⟨rfl, rfl⟩ (.inl h)
      · exact .rest ⟨rfl, rfl⟩ pl
    | look e => rw [o] at e; cases e
    | again e => rw [o] at e; cases e
  | looks f R b m N g5 n l w lk =>
    rw [o] at lk
    exact .looks f R b m (N.other fun x e => off x (by omega)) g5 n l ⟨rfl, rfl⟩ (lk.gets rfl rfl rfl)
/-- the bytes of a page of the image, for a new process -/
theorem page_bytes (v : View) (y i : Nat) : bytes v ((1024 + y) * 4096) i = v.st.mem (W (base + 4096 * y + i)) := by
  have hb : base = 4194304 := rfl
  unfold bytes; rw [show (1024 + y) * 4096 + i = base + 4096 * y + i by omega]
theorem word_lt (m : Word → BitVec 8) : word m < 2 ^ 64 := OneCpu.rdN_lt _ 8 _
/-- **A known program never does anything that is forbidden, or unknown** -/
theorem Good.known (Y : Stock kn p) {T : Task} {X : Guest} (G : Good kn p S0 T X) : T.v.Known := by
  have D := Y.dressed G.k
  have C := G.code
  have hb : base = 4194304 := rfl
  have c : ∀ {k}, k < 4094 → T.v.ip = W (base + k) → sk head tail k = some 0xcd → sk head tail (k + 1) = some 0x80 → ∃ k, k < 4094 ∧ T.v.ip = W (base + k) ∧ T.v.calls := fun lt ip e0 e1 => ⟨_, lt, ip, D.calls C ip e0 e1⟩
  cases G.life with
  | mail _ _ _ _ w => exact Piped.On.known D.len C w fun h => c (by decide) h.1 (by decide +kernel) (by decide +kernel)
  | data _ _ _ _ w => exact Piped.On.known D.len C w fun h => c (by decide) h.1 (by decide +kernel) (by decide +kernel)
  | run _ _ _ w =>
    refine Piped.On.known D.len C w fun ⟨z, f, _, _, _, h⟩ => ?_
    cases f with
    | get => rcases h with ⟨ip, _⟩ | ⟨ip, _⟩ <;> exact c (by decide) ip (by decide +kernel) (by decide +kernel)
    | hear => rcases h with ⟨ip, _⟩ | ⟨ip, _⟩ <;> exact c (by decide) ip (by decide +kernel) (by decide +kernel)
    | _ => exact c (by decide) h.1 (by decide +kernel) (by decide +kernel)
  | takes _ R _ _ _ g5 pl =>
    have op : ∀ {k n : Nat} {o : Op}, k < 4096 → T.v.ip = W (base + k) → codeL (p X.k).l (W (base + k)) = some (o, W (base + n)) → (∀ any, (exec ⟨T.v.rd, T.v.wr, any⟩ (W (base + n)) o T.v.st).isSome) → T.v.Known := fun lt ip c e =>
      ⟨by rw [ip, OneCpu.W_nat (by omega)]; omega, .inl ⟨_, _, codeL_next C (by rw [ip]; exact c), e⟩⟩
    have cs : ∀ {k}, k < 4094 → T.v.ip = W (base + k) → sk head tail k = some 0xcd → sk head tail (k + 1) = some 0x80 → T.v.Known := fun lt ip e0 e1 => by
      obtain ⟨k, lt, ip, cc⟩ := c lt ip e0 e1
      exact ⟨by rw [ip, OneCpu.W_nat (by omega)]; omega, .inr ⟨cc, by rw [ip2 ip, OneCpu.W_nat (by omega)]; omega⟩⟩
    rcases pl with ⟨_, ip | ⟨ip, _⟩ | ip | ⟨ip, _⟩ | ⟨ip, _⟩ | ⟨ip, _⟩⟩ | ⟨_, _, ⟨ip, _⟩ | ⟨ip, _⟩ | ip⟩ | ⟨_, _, ⟨ip, _⟩ | ⟨ip, _⟩ | ip | ⟨ip, _⟩ | ⟨ip, _⟩⟩
    · exact op (by decide) ip (cl D 52 rfl) fun _ => rfl
    · exact cs (by decide) ip (by decide +kernel) (by decide +kernel)
    · exact op (by decide) ip (cl D 53 rfl) fun _ => rfl
    · exact cs (by decide) ip (by decide +kernel) (by decide +kernel)
    · exact op (by decide) ip (cl D 54 rfl) fun _ => rfl
    · exact op (by decide) ip (cl D 55 rfl) fun _ => rfl
    · exact op (by decide) ip (cl D 54 rfl) fun _ => rfl
    · exact op (by decide) ip (cl D 55 rfl) fun _ => rfl
    · refine op (by decide) ip (cl D 56 rfl) fun any => ?_
      show (if may T.v.rd 8 ((⟨some 5, none, 0⟩ : Machine.Addr).at T.v.st) = true then some _ else none).isSome = true
      rw [at_reg g5, if_pos ((rich (Y.able G.k) R).may_ (a := M) (by decide)).1]; rfl
    · exact op (by decide) ip (cl D 57 rfl) fun _ => rfl
    · exact op (by decide) ip (cl D 58 rfl) fun _ => rfl
    · exact op (by decide) ip (cl D 50 rfl) fun _ => rfl
    · exact op (by decide) ip (cl D 51 rfl) fun _ => rfl
    · exact cs (by decide) ip (by decide +kernel) (by decide +kernel)
  | looks _ R _ _ _ g5 _ _ _ pl =>
    have op : ∀ {k n : Nat} {o : Op}, k < 4096 → T.v.ip = W (base + k) → codeL (p X.k).l (W (base + k)) = some (o, W (base + n)) → (∀ any, (exec ⟨T.v.rd, T.v.wr, any⟩ (W (base + n)) o T.v.st).isSome) → T.v.Known := fun lt ip c e =>
      ⟨by rw [ip, OneCpu.W_nat (by omega)]; omega, .inl ⟨_, _, codeL_next C (by rw [ip]; exact c), e⟩⟩
    have cs : ∀ {k}, k < 4094 → T.v.ip = W (base + k) → sk head tail k = some 0xcd → sk head tail (k + 1) = some 0x80 → T.v.Known := fun lt ip e0 e1 => by
      obtain ⟨k, lt, ip, cc⟩ := c lt ip e0 e1
      exact ⟨by rw [ip, OneCpu.W_nat (by omega)]; omega, .inr ⟨cc, by rw [ip2 ip, OneCpu.W_nat (by omega)]; omega⟩⟩
    rcases pl with ⟨ip, _⟩ | ⟨ip, _⟩ | ⟨ip, _⟩ | ⟨ip, _⟩ | ⟨ip, _⟩ | ⟨ip, _⟩ | ⟨ip, _⟩ | ⟨ip, _⟩ | ⟨ip | ⟨ip, _⟩ | ⟨ip, _⟩, _⟩
    · exact op (by decide) ip (cl D 80 rfl) fun _ => rfl
    · exact op (by decide) ip (cl D 81 rfl) fun _ => rfl
    · exact op (by decide) ip (cl D 82 rfl) fun _ => rfl
    · exact op (by decide) ip (cl D 83 rfl) fun _ => rfl
    · exact cs (by decide) ip (by decide +kernel) (by decide +kernel)
    · refine op (by decide) ip (cl D 84 rfl) fun any => ?_
      show (if may T.v.rd 8 ((⟨some 5, none, 0⟩ : Machine.Addr).at T.v.st) = true then some _ else none).isSome = true
      rw [at_reg g5, if_pos ((rich (Y.able G.k) R).may_ (a := M) (by decide)).1]; rfl
    · exact op (by decide) ip (cl D 85 rfl) fun _ => rfl
    · exact op (by decide) ip (cl D 86 rfl) fun _ => rfl
    · exact op (by decide) ip (cl D 87 rfl) fun _ => rfl
    · exact op (by decide) ip (cl D 88 rfl) fun _ => rfl
    · exact cs (by decide) ip (by decide +kernel) (by decide +kernel)
  | waits _ R _ _ _ g5 pl =>
    have op : ∀ {k n : Nat} {o : Op}, k < 4096 → T.v.ip = W (base + k) → codeL (p X.k).l (W (base + k)) = some (o, W (base + n)) → (∀ any, (exec ⟨T.v.rd, T.v.wr, any⟩ (W (base + n)) o T.v.st).isSome) → T.v.Known := fun lt ip c e =>
      ⟨by rw [ip, OneCpu.W_nat (by omega)]; omega, .inl ⟨_, _, codeL_next C (by rw [ip]; exact c), e⟩⟩
    rcases pl with ip | ⟨ip, _⟩ | ⟨ip, _⟩ | ip | ⟨ip, _⟩ | ip
    · refine op (by decide) ip (cl D 27 rfl) fun any => ?_
      show (if may T.v.rd 8 ((⟨some 5, none, 0⟩ : Machine.Addr).at T.v.st) = true then some _ else none).isSome = true
      rw [at_reg g5, if_pos ((rich (Y.able G.k) R).may_ (a := M) (by decide)).1]; rfl
    · exact op (by decide) ip (cl D 28 rfl) fun _ => rfl
    · exact op (by decide) ip (cl D 29 rfl) fun _ => rfl
    · exact op (by decide) ip (cl D 31 rfl) fun _ => rfl
    · obtain ⟨k, lt, ip, cc⟩ := c (by decide) ip (by decide +kernel) (by decide +kernel)
      exact ⟨by rw [ip, OneCpu.W_nat (by omega)]; omega, .inr ⟨cc, by rw [ip2 ip, OneCpu.W_nat (by omega)]; omega⟩⟩
    · exact op (by decide) ip (cl D 32 rfl) fun _ => rfl
/-- a word of 64 bits has come, and the program has looked at it: the compiled code gets the lower half -/
theorem after_recv {rd wr : Word → Bool} {l : List Nat} {B : List Call → St × Word → Prop} (D : Dressed head tail l) (H : Able l rd wr B) {v : View} (ri : Rich rd wr v.rd v.wr) {A : List Call} {y : St} (m : may rd 8 (y.g Machine.rsp) = true) (N : Near v.st y)
    (b : B A (y, W Fn.recv.adr)) {n : Nat} (wo : word v.st.mem = n) (ne : n ≠ none_) : On l (AtCall rd B (A ++ [⟨.recv, 0, 0, n % 2 ^ 32⟩])) { v with st := v.st.put 0 (Machine.extend false (BitVec.ofNat (8 * 8) (rdN v.st.mem 8 (W M)))), ip := W (base + 3705) } := by
  have lt : n < 2 ^ 64 := wo ▸ word_lt _
  have k0 : (v.st.put 0 (Machine.extend false (BitVec.ofNat (8 * 8) (rdN v.st.mem 8 (W M))))).g 0 = W n := ext_wd wo
  have N' : Near (v.st.put 0 (Machine.extend false (BitVec.ofNat (8 * 8) (rdN v.st.mem 8 (W M))))) y := N.set 0 _ (by decide)
  refine .one (cl D 28 rfl) fun _ => ⟨_, rfl, .one (cl D 29 rfl) fun _ => ⟨_, rfl, ?_⟩⟩
  dsimp only
  rw [if_neg fun f => by
    have f : (((v.st.put 0 (Machine.extend false (BitVec.ofNat (8 * 8) (rdN v.st.mem 8 (W M))))).g 0).setWidth 64 == (W none_).setWidth 64) = true := f
    rw [k0, beq_iff_eq, BitVec.setWidth_eq, BitVec.setWidth_eq] at f
    have := congrArg BitVec.toNat f
    rw [OneCpu.W_nat lt, OneCpu.W_nat (by decide)] at this
    exact ne this]
  have e : low (W n) = n % 2 ^ 32 := by unfold low; rw [OneCpu.W_nat lt]
  refine ret_ways H ri (cl D 30 rfl) k0 (N'.fl _) m fun _ h => to_call D H ri ?_
  have := H.ans .recv b (v := W n) (low_lt _) h
  rwa [e] at this
/-- ... with `msg_take` -/
theorem after_take {rd wr : Word → Bool} {l : List Nat} {B : List Call → St × Word → Prop} (D : Dressed head tail l) (H : Able l rd wr B) {v : View} (ri : Rich rd wr v.rd v.wr) {A : List Call} {y : St} (m : may rd 8 (y.g Machine.rsp) = true) (N : Near v.st y)
    (b : B A (y, W Fn.take.adr)) {n : Nat} (wo : word v.st.mem = n) (ne : n ≠ none_) : On l (AtCall rd B (A ++ [⟨.take, 0, 0, n % 2 ^ 32⟩])) { v with st := v.st.put 0 (Machine.extend false (BitVec.ofNat (8 * 8) (rdN v.st.mem 8 (W M)))), ip := W (base + 3829) } := by
  have lt : n < 2 ^ 64 := wo ▸ word_lt _
  have k0 : (v.st.put 0 (Machine.extend false (BitVec.ofNat (8 * 8) (rdN v.st.mem 8 (W M))))).g 0 = W n := ext_wd wo
  have N' : Near (v.st.put 0 (Machine.extend false (BitVec.ofNat (8 * 8) (rdN v.st.mem 8 (W M))))) y := N.set 0 _ (by decide)
  refine .one (cl D 57 rfl) fun _ => ⟨_, rfl, .one (cl D 58 rfl) fun _ => ⟨_, rfl, ?_⟩⟩
  dsimp only
  rw [if_neg fun f => by
    have f : (((v.st.put 0 (Machine.extend false (BitVec.ofNat (8 * 8) (rdN v.st.mem 8 (W M))))).g 0).setWidth 64 == (W none_).setWidth 64) = true := f
    rw [k0, beq_iff_eq, BitVec.setWidth_eq, BitVec.setWidth_eq] at f
    have := congrArg BitVec.toNat f
    rw [OneCpu.W_nat lt, OneCpu.W_nat (by decide)] at this
    exact ne this]
  have e : low (W n) = n % 2 ^ 32 := by unfold low; rw [OneCpu.W_nat lt]
  refine ret_ways H ri (cl D 59 rfl) k0 (N'.fl _) m fun _ h => to_call D H ri ?_
  have := H.ans .take b (v := W n) (low_lt _) h
  rwa [e] at this
/-- what the program finds in its page for messages -/
theorem look_at {v : View} {any : Flags} {n : Nat} (g5 : v.st.g 5 = W M) (m : may v.rd 8 (W M) = true) : exec ⟨v.rd, v.wr, any⟩ (W n) (.load .q false 0 ⟨some 5, none, 0⟩) v.st = some (v.st.put 0 (Machine.extend false (BitVec.ofNat (8 * 8) (rdN v.st.mem 8 (W M)))), W n) := by
  show (if may v.rd 8 ((⟨some 5, none, 0⟩ : Machine.Addr).at v.st) = true then some (v.st.put 0 (Machine.extend false (BitVec.ofNat (8 * 8) (rdN v.st.mem 8 ((⟨some 5, none, 0⟩ : Machine.Addr).at v.st)))), W n) else none) = _
  rw [at_reg g5, if_pos m]
/-- ... with `msg_wait`: the window is closed again, and the program looks once more -/
theorem after_wait {rd wr : Word → Bool} {l : List Nat} {B : List Call → St × Word → Prop} (D : Dressed head tail l) (H : Able l rd wr B) {v : View} (ri : Rich rd wr v.rd v.wr) {A : List Call} {y : St} (m : may rd 8 (y.g Machine.rsp) = true) (N : Near v.st y)
    (b : B A (y, W Fn.wait.adr)) (ip : v.ip = W (base + 3950)) (g5 : v.st.g 5 = W M) {n : Nat} (wo : word v.st.mem = n) : On l (AtCall rd B (A ++ [⟨.wait, low (y.g 5), 0, n % 2 ^ 32⟩])) (v.back 0) := by
  have lt : n < 2 ^ 64 := wo ▸ word_lt _
  have N' : Near (v.back 0).st y := N.set 0 (0 : Word) (by decide)
  show Ways _ _ _ _ (_, v.ip + 2)
  rw [ip2 ip]
  refine .one (cl D 89 rfl) fun any => ⟨_, look_at (v := v.back 0) g5 (ri.may_ (a := M) (by decide)).1, ?_⟩
  have k0 : ((v.back 0).st.put 0 (Machine.extend false (BitVec.ofNat (8 * 8) (rdN (v.back 0).st.mem 8 (W M))))).g 0 = W n := ext_wd (show word (v.back 0).st.mem = n from wo)
  have e : low (W n) = n % 2 ^ 32 := by unfold low; rw [OneCpu.W_nat lt]
  refine ret_ways H ri (cl D 90 rfl) k0 (N'.set 0 _ (by decide)) m fun _ h => to_call D H ri ?_
  have := H.ans .wait b (v := W n) (low_lt _) h
  rwa [e] at this
theorem exec_subi {E : Env} {n c : Word} {d : Reg} {s : St} : exec E n (.bini .sub .q d c) s = some ({ s.put d (s.g d - c) with fl := E.any }, n) := by
  simp only [exec, Machine.Bin.on, St.get, BitVec.setWidth_eq]
theorem W_less {l : Nat} (h : l ≠ 0) (lt : l < 2 ^ 32) : W l - 1 = W (l - 1) := BitVec.eq_of_toNat_eq (by
  rw [BitVec.toNat_sub, OneCpu.W_nat (by omega), OneCpu.W_nat (by omega)]
  show (2 ^ 64 - 1 + l) % 2 ^ 64 = _
  omega)
theorem W_zero {l : Nat} (lt : l < 2 ^ 32) : W l = 0 ↔ l = 0 :=
  ⟨fun h => by have := congrArg BitVec.toNat h; rwa [OneCpu.W_nat (by omega)] at this, fun h => by rw [h]; rfl⟩

/-! ## Part 4. Every step -/
section
variable {N N' : Net} {q : Nat} {T : Task} {e : List Io}
/-- closes the cases in which rax has another number -/
local macro "other_ " t:ident c:ident r:ident : tactic => `(tactic| (first
  | (cases Option.some.inj ($t |>.symm.trans ‹N q = some _›); first
      | exact absurd (($r).symm.trans ‹_›) (by decide)
      | (exfalso; have h := ‹14 < arg _ 0›; unfold arg at h; rw [$r:ident] at h; revert h; decide)
      | (rename_i h _; exact absurd (View.calls_next $c) (by rw [h]; nofun))
      | (rename_i h; exact absurd (View.calls_next $c) (by rw [h]; nofun)))))
/-- 3, a message of one word, whoever gets it: it arrives, or the window of the other one is closed with nothing in it, or it is refused -/
theorem _root_.Many.Step.post (g : Step N q e N') (t : N q = some T) (c : T.v.calls) (r : T.v.st.g 0 = 3) (z : T.len = 0) (a3 : arg T.v 3 = 1) :
    e = [] ∧ ∃ a : Word, a.toNat < 100 ∧ ((∃ R j, arg T.v 5 ≠ q ∧ N (arg T.v 5) = some R ∧ ¬ R.bars q ∧ 0 < R.len ∧ (a = 0 ∧ j = 1 ∨ a ≠ 0 ∧ j = 0 ∧ (T.v.rd (W (arg T.v 4)) = false ∨ R.v.wr (W R.at_) = false)) ∧
        N' = (N.put q (some { T with v := T.v.back a })).put (arg T.v 5) (some (R.deliver q j (bytes T.v (arg T.v 4))))) ∨
      a ≠ 0 ∧ (∀ R, N (arg T.v 5) = some R → 2 ^ 47 ≤ arg T.v 4 ∨ arg T.v 4 % 8 ≠ 0 ∨ R.len = 0 ∨ R.bars q) ∧ N' = N.put q (some { T with v := T.v.back a })) := by
  cases g with
  | own t' s => cases s <;> other_ t c r
  | more t' s => cases s <;> other_ t c r
  | @sends T' R j a t' _ _ ne to' _ _ _ b nb l h =>
    cases t.symm.trans t'
    rw [a3] at b h
    refine ⟨rfl, a, l, .inl ⟨R, j, ne, to', nb, by omega, ?_, rfl⟩⟩
    rcases h with h | ⟨a0, jl, h⟩
    · exact .inl h
    · obtain rfl : j = 0 := by omega
      exact .inr ⟨a0, rfl, h⟩
  | @sends_not T' a t' _ _ h n l =>
    cases t.symm.trans t'
    refine ⟨rfl, a, l, .inr ⟨n, fun R hR => ?_, rfl⟩⟩
    have h := h R hR
    rw [a3] at h
    rcases h with h | h | h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · omega
    · exact .inr (.inr (.inl (by omega)))
    · exact .inr (.inr (.inr h))
  | itself t' _ _ _ _ h => cases t.symm.trans t'; rw [a3] at h; omega
  | _ => other_ t c r
/-- 14, it says who may use its window -/
theorem _root_.Many.Step.call14 (g : Step N q e N') (t : N q = some T) (c : T.v.calls) (r : T.v.st.g 0 = 14) :
    e = [] ∧ (N' = N.put q (some { T with v := T.v.back 0, only := min (arg T.v 5) 16 }) ∨ arg T.v 5 < 16 ∧ N' = N.put q (some { T with v := T.v.back 4 })) := by
  cases g with
  | own t' s => cases s <;> other_ t c r
  | more t' s => cases s <;> other_ t c r
  | admits t' => cases t.symm.trans t'; exact ⟨rfl, .inl rfl⟩
  | admits_not t' _ _ l => cases t.symm.trans t'; exact ⟨rfl, .inr ⟨l, rfl⟩⟩
  | _ => other_ t c r
end
set_option hygiene false in
/-- a call of another function -/
local macro "not_it" : tactic => `(tactic| (intro h; first | cases h | (have h := fn.symm.trans h; cases h)))
/-- rax has none of the numbers of the services that say something to the notes -/
def Plain (T : Task) : Prop := T.v.calls → T.v.st.g 0 ≠ 6 ∧ T.v.st.g 0 ≠ 12 ∧ T.v.st.g 0 ≠ 13
theorem plain_ {T : Task} {v : Word} (h : T.v.st.g 0 = v) (n : v ≠ 6 ∧ v ≠ 12 ∧ v ≠ 13) : Plain T := fun _ => h ▸ n
theorem plain_op {T : Task} {x} (h : T.v.next = some x) : Plain T := fun c => by rw [View.calls_next c] at h; cases h
/-- an instruction, which says nothing to the notes -/
theorem _root_.Many.Step.opn {N N' : Net} {q : Nat} {T : Task} {e : List Io} (g : Step N q e N') (t : N q = some T) {o : Machine.Op} {n : Word} (h : T.v.next = some (o, n)) :
    Plain T ∧ e = [] ∧ ∃ any st ip, Machine.exec ⟨T.v.rd, T.v.wr, any⟩ n o T.v.st = some (st, ip) ∧ N' = N.put q (some { T with v := { T.v with st := st, ip := ip } }) := ⟨plain_op h, g.op t h⟩
theorem way_opn {N N' : Net} {q : Nat} {T : Task} {e : List Io} {l : List Nat} {Q : St × Word → Prop} (t : N q = some T) (C : Code T.v base l) (w : On l Q T.v) (g : Step N q e N') :
    Q (T.v.st, T.v.ip) ∨ Plain T ∧ e = [] ∧ ∃ st ip, N' = N.put q (some { T with v := { T.v with st := st, ip := ip } }) ∧ (∀ a, T.v.wr a = false → st.mem a = T.v.st.mem a) ∧ On l Q { T.v with st := st, ip := ip } := by
  unfold On at w
  generalize ez : (T.v.st, T.v.ip) = z at w
  cases w with
  | here h => exact .inl h
  | step a k =>
    subst ez
    obtain ⟨y, a⟩ := a
    cases a with
    | go c _ =>
      have nx := codeL_next C c
      obtain ⟨rfl, any, st, ip, x, rfl⟩ := g.op t nx
      refine .inr ⟨plain_op nx, rfl, st, ip, rfl, fun a h => Classical.byContradiction fun ne => ?_, k _ (.go c x)⟩
      cases h.symm.trans (Solo.exec_where x ne)
section
variable {N N' : Net} {C : Town} {q : Nat} {e : List Io} (Y : Stock kn p) (ro : ∀ a, S0.wr a = false) (m : Matches kn p S0 N C)
include Y m
/-- a step of a stranger -/
theorem Matches.stranger (lt : q < 16) (w : C q = some .wild) (g : Act N q e N') : ∃ C', MStep kn (Poss p) C q (read e) (written e) C' ∧ Matches kn p S0 N' C' ∧ ∀ {B B'}, N.Few 16 → B.Fit N → Heed N q N' B B' → Tell C q C' B B' := by
  -- what it does to the notes
  have tl : ∀ {C' : Town}, Matches kn p S0 N' C' → ∀ {B B'}, N.Few 16 → B.Fit N → Heed N q N' B B' → Tell C q C' B B' := fun {C'} m' {B B'} f F h => by
    have n : NAct N B q e N' B' := ⟨g, h⟩
    have F' := n.fit F f
    have gone : ∀ {N : Net} {C : Town} {x : Nat}, Matches kn p S0 N C → C x = none → N x = none := fun {N C x} m c => by
      have := m x; rw [c] at this; generalize N x = z at this; cases this; rfl
    exact .strange w (fun x ne => (n.others ne).imp id fun ⟨a, b⟩ => ⟨fun c => a (gone m c), b⟩) (F' q).1 fun c => (F' q).2 (gone m' c)
  obtain ⟨T, o, t, ⟨one, rfl⟩ | ⟨rfl, x, R, j, b, ne, to, nb, l0, jl, rfl⟩ | ⟨rfl, i, pc, b, i16, no, rfl⟩⟩ := g.kinds <;> obtain ⟨V, l, is⟩ := is_left (kn := kn) (p := p) (S0 := S0) o
  · rcases one with rfl | ⟨x, rfl⟩
    · have mm := m.put (q := q) is; exact ⟨_, .own w (.wild l), mm, tl mm⟩
    · have mm := m.put (q := q) is; exact ⟨_, .own w (.speaks x l), mm, tl mm⟩
  · have ix := m x
    rw [to] at ix
    generalize ex : C x = cx at ix
    cases ix with
    | wild =>
      have mm := (m.put (q := q) is).keep (q := x) (o := some (R.deliver q j b)) (C := C.set q V) (by rw [set_ne ne, ex]; exact .wild)
      exact ⟨_, .own w (.wild l), mm, tl mm⟩
    | known G =>
      rcases G.win Y with ⟨z, _⟩ | ⟨op, _⟩
      · omega
      · have mm := (m.put (q := q) is).put (q := x) (.known (G.mailed Y op (m := b) lt jl)); exact ⟨_, .mail w ne ex op (.wild l (word_lt _)) (fun h => nb (G.bars.2 h)), mm, tl mm⟩
  · have ci : C i = none := by
      have := m i; rw [no] at this; cases h : C i with
      | none => rfl
      | some _ => rw [h] at this; cases this
    by_cases h : pc = base ∧ ∃ k, kn k = true ∧ ∀ i x, (p k).l[i]? = some x → (b i).toNat = x
    · obtain ⟨rfl, k, kk, h⟩ := h
      have mm := (m.put (q := q) is).put (q := i) (.known (Good.born Y kk h)); exact ⟨_, .birth w ci i16 (.wild (z := some k) l fun _ e => by cases e; exact kk), mm, tl mm⟩
    · have mm := (m.put (q := q) is).put (q := i) (o := some (child pc b)) .wild; exact ⟨_, .birth w ci i16 (.wild (z := none) l nofun), mm, tl mm⟩
include ro
set_option maxHeartbeats 1000000 in
/-- a step of a known program -/
theorem Matches.native {X : Guest} (lt : q < 16) (c : C q = some (.known X)) (g : Act N q e N') : ∃ C', MStep kn (Poss p) C q (read e) (written e) C' ∧ Matches kn p S0 N' C' ∧ ∀ {B B'}, N.Few 16 → B.Fit N → Heed N q N' B B' → Tell C q C' B B' := by
  obtain ⟨T, t, G⟩ : ∃ T, N q = some T ∧ Good kn p S0 T X := by
    have := m q
    generalize N q = n at this ⊢
    rw [c] at this
    cases this with | known G => exact ⟨_, rfl, G⟩
  have kw := G.known Y
  have g : Step N q e N' := by
    cases g with
    | step g => exact g
    | alone t' n => cases t.symm.trans t'; exact absurd kw n
    | speaks _ t' n => cases t.symm.trans t'; exact absurd kw n
    | sends t' n => cases t.symm.trans t'; exact absurd kw n
    | starts t' n => cases t.symm.trans t'; exact absurd kw n
  have D := Y.dressed G.k
  have H := Y.able G.k
  have C0 := G.code
  have hM : M = 4325376 := rfl
  have hd : dat = 4259840 := rfl
  have hb : base = 4194304 := rfl
  -- what it says to the notes: nothing, but for three calls
  have tl : ∀ {N' : Net} {C' : Town} {X' : Guest}, Plain T → C' q = some (.known X') → (X'.A = X.A ∨ ∃ c, X'.A = X.A ++ [c] ∧ c.fn ≠ .knock ∧ c.fn ≠ .hear) → ∀ {B B'}, N.Few 16 → B.Fit N → Heed N q N' B B' → Tell C q C' B B' := fun {N' C' X'} n c' a {B B'} _ _ h => by
    cases h with
    | knocks t' cs r => cases t.symm.trans t'; exact absurd r (n cs).2.1
    | knocks_not => exact .other c c' a
    | asks t' cs r => cases t.symm.trans t'; exact absurd r (n cs).2.2
    | quits t' cs r => cases t.symm.trans t'; exact absurd r (n cs).1
    | other => exact .other c c' a
    | strange t' nk => cases t.symm.trans t'; exact absurd kw nk
  -- nothing that can be seen
  have quiet : ∀ {T' : Task}, Good kn p S0 T' X → (nc : Plain T := by assumption) → ∃ C', MStep kn (Poss p) C q [] [] C' ∧ Matches kn p S0 (N.put q (some T')) C' ∧ ∀ {B B'}, N.Few 16 → B.Fit N → Heed N q (N.put q (some T')) B B' → Tell C q C' B B' := fun G' nc => ⟨_, .own c .stay, m.put (.known G'), tl nc set_same (.inl rfl)⟩
  -- an instruction on the way
  have op_ : ∀ {st : St} {ip : Word}, (Rts T.v (org S0 X) ∨ Rts T.v (P1 (org S0 X)) ∨ Rts T.v (P2 (org S0 X))) → (∀ a, T.v.wr a = false → st.mem a = T.v.st.mem a) → Codes kn p X { T.v with st := st, ip := ip } :=
    fun R k => Codes.keep Y G.k G.codes fun a l => ⟨rfl, k a (page_ro ro R l)⟩
  cases G.life with
  | mail z a b R w =>
    rcases way_opn t C0 w g with h | ⟨nc, rfl, st, ip, rfl, k, w'⟩
    · have nc : Plain T := plain_ h.2.1 (by decide)
      obtain ⟨rfl, ⟨_, rfl⟩ | ⟨v, a0, rfl⟩⟩ := g.call1 t (D.calls C0 h.1 (by decide +kernel) (by decide +kernel)) h.2.1
      · rw [page_is h (by decide)]
        exact quiet (G.page1 Y z a b R h)
      · refine quiet (T' := ⟨T.v.back v, _, _, _⟩) ⟨G.k, G.only, G.who, G.few, G.own, G.codes, .mail z a b (rts_back R) ?_⟩
        show Ways _ _ _ _ (_, T.v.ip + 2)
        rw [ip2 h.1]
        exact (loops D).1.again (by decide) trivial (by rw [show (T.v.back v).st.g 0 = v from BitVec.setWidth_eq v]; exact a0)
    · exact quiet ⟨G.k, G.only, G.who, G.few, G.own, op_ (.inl R) k, .mail z a b R w'⟩
  | data z a b R w =>
    rcases way_opn t C0 w g with h | ⟨nc, rfl, st, ip, rfl, k, w'⟩
    · have nc : Plain T := plain_ h.2.1 (by decide)
      obtain ⟨rfl, ⟨_, rfl⟩ | ⟨v, a0, rfl⟩⟩ := g.call1 t (D.calls C0 h.1 (by decide +kernel) (by decide +kernel)) h.2.1
      · rw [page_is h (by decide)]
        exact quiet (G.page2 Y z a b R h)
      · refine quiet (T' := ⟨T.v.back v, _, _, _⟩) ⟨G.k, G.only, G.who, G.few, G.own, G.codes, .data z a b (rts_back R) ?_⟩
        show Ways _ _ _ _ (_, T.v.ip + 2)
        rw [ip2 h.1]
        exact (loops D).2.again (by decide) trivial (by rw [show (T.v.back v).st.g 0 = v from BitVec.setWidth_eq v]; exact a0)
    · exact quiet ⟨G.k, G.only, G.who, G.few, G.own, op_ (.inr (.inl R)) k, .data z a b R w'⟩
  | run z b R w =>
    have ri := rich H R
    rcases way_opn t C0 w g with ⟨y, f, B, r8, Nr, h⟩ | ⟨nc, rfl, st, ip, rfl, k, w'⟩
    · -- a call has been made
      have did : ∀ {v : View} {c : Call}, Rts v (P2 (org S0 X)) → Codes kn p X v → On (p X.k).l (AtCall (p X.k).rd (p X.k).B (X.A ++ [c])) v → Is kn p S0 (some ⟨v, T.at_, T.len, T.only⟩) (some (.known (X.did c))) := fun R C w => .known ⟨G.k, G.only, G.who, G.few, G.own, C, .run z rfl R w⟩
      cases f with
      | get =>
        rcases h with ⟨ip, g0⟩ | ⟨ip, g0⟩ <;> dsimp only at Nr ip g0
        · have nc : Plain T := plain_ g0 (by decide)
          obtain ⟨x, rfl, rfl⟩ := g.call8 t (D.calls C0 ip (by decide +kernel) (by decide +kernel)) g0
          have N' : Near ((T.v.back 0).st.put 5 x) y := (Solo.Hosted.Near.set Nr 0 (0 : Word) (by decide)).set 5 x (by decide)
          have fl := Solo.Parrot.flag x
          by_cases l : x.toNat < 256
          · have w' := after_get D H ri r8 Nr B ip l
            rw [show read [.inp x.toNat] = [x.toNat] from List.filterMap_cons_some (if_pos l)]
            exact ⟨_, .own c (.got b l (has_state w')), m.put (did R G.codes w'), tl nc set_same (.inr ⟨_, rfl, by not_it, by not_it⟩)⟩
          · rw [show read [.inp x.toNat] = [] from List.filterMap_cons_none (if_neg l)]
            refine quiet (T' := ⟨{ T.v.back 0 with st := (T.v.back 0).st.put 5 x }, _, _, _⟩) ⟨G.k, G.only, G.who, G.few, G.own, G.codes, .run z b R ?_⟩
            show Ways _ _ _ _ (_, T.v.ip + 2)
            rw [ip2 ip]
            refine .one (cl D 14 rfl) fun _ => ⟨_, rfl, .one (cl D 15 rfl) fun _ => ⟨_, rfl, ?_⟩⟩
            dsimp only
            rw [if_pos (by have := fl.2 (by omega); simpa [St.get, St.put] using this)]
            exact .one (cl D 18 rfl) fun _ => ⟨_, rfl, .here ⟨y, .get, B, r8, (N'.fl _).set 0 _ (by decide), .inr ⟨rfl, rfl⟩⟩⟩
        · have nc : Plain T := plain_ g0 (by decide)
          obtain ⟨rfl, a, _, rfl⟩ := g.call10 t (D.calls C0 ip (by decide +kernel) (by decide +kernel)) g0
          refine quiet (T' := ⟨T.v.back a, _, _, _⟩) ⟨G.k, G.only, G.who, G.few, G.own, G.codes, .run z b R ?_⟩
          show Ways _ _ _ _ (_, T.v.ip + 2)
          rw [ip2 ip]
          exact .one (cl D 19 rfl) fun _ => ⟨_, rfl, .one (cl D 13 rfl) fun _ => ⟨_, rfl, .here ⟨y, .get, B, r8, (Solo.Hosted.Near.set Nr 0 a (by decide)).set 0 _ (by decide), .inl ⟨rfl, rfl⟩⟩⟩⟩
      | put =>
        obtain ⟨ip, g0, g5⟩ := h
        dsimp only at Nr ip g0 g5
        have nc : Plain T := plain_ g0 (by decide)
        obtain ⟨rfl, rfl⟩ := g.call7 t (D.calls C0 ip (by decide +kernel) (by decide +kernel)) g0
        have w' := after_put D H ri r8 Nr B ip
        have : MStep kn (Poss p) C q [] [low (y.g 5) % 256] _ := .own c (.put b (low_lt (y.g 5)) (has_state w'))
        rw [show low (y.g 5) % 256 = (T.v.st.g 5).toNat % 256 by rw [g5]; unfold low; omega] at this
        exact ⟨_, this, m.put (did R G.codes w'), tl nc set_same (.inr ⟨_, rfl, by not_it, by not_it⟩)⟩
      | recv =>
        obtain ⟨ip, g0, g5, g4, wo⟩ := h
        dsimp only at Nr ip g0 g5 g4 wo
        have a5 : arg T.v 5 = M := arg_W g5 (by decide)
        have a4 : arg T.v 4 = 1 := by unfold arg; rw [g4]; rfl
        have nc : Plain T := plain_ g0 (by decide)
        obtain ⟨rfl, rfl⟩ := g.call2 t (D.calls C0 ip (by decide +kernel) (by decide +kernel)) g0 (by rw [a5]; decide) (by rw [a5]; decide) (by rw [a4]; decide)
        rw [a5, a4]
        exact ⟨_, .own c (.opens b (.inl rfl) fun w l => (let ⟨_, r'⟩ := returns y (W w); ⟨_, H.call .recv B l r'⟩)), m.put (o := some (T.opened (T.v.back 0) M 1)) (.known ⟨G.k, G.only, sender_opened _ _ _ _, Nat.le_refl _, G.own, G.codes, .waits rfl R B r8 (Solo.Hosted.Near.set Nr 0 (0 : Word) (by decide)) g5 (.inl (ip2 ip)) ⟨rfl, rfl, wo⟩⟩), tl (X' := X.opens .recv) nc set_same (.inl rfl)⟩
      | take =>
        obtain ⟨ip, g0, g5, g4, wo⟩ := h
        dsimp only at Nr ip g0 g5 g4 wo
        have a5 : arg T.v 5 = M := arg_W g5 (by decide)
        have a4 : arg T.v 4 = 1 := by unfold arg; rw [g4]; rfl
        have nc : Plain T := plain_ g0 (by decide)
        obtain ⟨rfl, rfl⟩ := g.call2 t (D.calls C0 ip (by decide +kernel) (by decide +kernel)) g0 (by rw [a5]; decide) (by rw [a5]; decide) (by rw [a4]; decide)
        rw [a5, a4]
        exact ⟨_, .own c (.opens b (.inr rfl) fun w l => (let ⟨_, r'⟩ := returns y (W w); ⟨_, H.call .take B l r'⟩)), m.put (o := some (T.opened (T.v.back 0) M 1)) (.known ⟨G.k, G.only, sender_opened _ _ _ _, Nat.le_refl _, G.own, G.codes, .takes rfl R B r8 (Solo.Hosted.Near.set Nr 0 (0 : Word) (by decide)) g5 (.rest ⟨rfl, rfl, wo⟩ (.inl (ip2 ip)))⟩), tl (X' := X.opens .take) nc set_same (.inl rfl)⟩
      | whom =>
        obtain ⟨ip, g0⟩ := h
        dsimp only at Nr ip g0
        have nc : Plain T := plain_ g0 (by decide)
        obtain ⟨rfl, rfl⟩ := g.call11 t (D.calls C0 ip (by decide +kernel) (by decide +kernel)) g0
        rw [G.who]
        have w' := after_whom D H ri r8 Nr B ip (n := X.by_) (by have := G.few; omega)
        exact ⟨_, .own c (.asks b (has_state w')), m.put (did R G.codes w'), tl nc set_same (.inr ⟨_, rfl, by not_it, by not_it⟩)⟩
      | knock =>
        obtain ⟨ip, g0, g5⟩ := h
        dsimp only at Nr ip g0 g5
        have cs := D.calls C0 ip (by decide +kernel) (by decide +kernel)
        have a5 : arg T.v 5 = low (y.g 5) := arg_W g5 (by have := low_lt (y.g 5); omega)
        obtain ⟨rfl, a, a4, rfl⟩ := g.knocked t cs g0
        have w' : ∀ n, n = 0 ∨ n = 4 → On (p X.k).l (AtCall (p X.k).rd (p X.k).B (X.A ++ [⟨.knock, low (y.g 5), 0, n⟩])) (T.v.back (W n)) := fun n l => after_knock D H ri r8 Nr B ip l
        obtain ⟨n, n4, rfl⟩ : ∃ n, (n = 0 ∨ n = 4) ∧ a = W n := by rcases a4 with rfl | rfl; exact ⟨0, .inl rfl, rfl⟩; exact ⟨4, .inr rfl, rfl⟩
        refine ⟨_, .own c (.knocks b (low_lt (y.g 5)) n4 (has_state (w' n n4))), m.put (did R G.codes (w' n n4)), fun _ _ h => ?_⟩
        have nn : ∀ {k : Nat}, k = 0 ∨ k = 4 → N.put q (some { T with v := T.v.back (W n) }) = N.put q (some { T with v := T.v.back (W k) }) → n = k := fun {k} hk e => by
          have e := congrFun e q
          rw [put_same, put_same] at e
          have e := congrArg (fun T : Task => T.v.st.g 0) (Option.some.inj e)
          have e : (T.v.back (W n)).st.g 0 = (T.v.back (W k)).st.g 0 := e
          rw [Many.Piped.back0, Many.Piped.back0] at e
          have e := congrArg BitVec.toNat e
          rwa [OneCpu.W_nat (by omega), OneCpu.W_nat (by omega)] at e
        have it := m (low (y.g 5))
        cases h with
        | knocks t' _ _ to e =>
          cases t.symm.trans t'
          cases nn (.inl rfl) e
          rw [a5] at to ⊢
          exact .knocks c (fun h => by rw [h, to] at it; cases it) rfl
        | knocks_not t' _ _ to e =>
          cases t.symm.trans t'
          cases nn (.inr rfl) e
          rw [a5] at to
          refine .knocks_not c ?_ rfl
          rw [to] at it; generalize C (low (y.g 5)) = z at it; cases it; rfl
        | asks t' _ r => cases t.symm.trans t'; exact absurd (g0.symm.trans r) (by decide)
        | quits t' _ r => cases t.symm.trans t'; exact absurd (g0.symm.trans r) (by decide)
        | other t' _ h => cases t.symm.trans t'; exact absurd g0 (h cs).2.1
        | strange t' nk => cases t.symm.trans t'; exact absurd kw nk
      | only =>
        obtain ⟨ip, g0, g5⟩ := h
        dsimp only at Nr ip g0 g5
        have lc := low_lt (y.g 5)
        have a5 : arg T.v 5 = low (y.g 5) := arg_W g5 (by omega)
        have nc : Plain T := plain_ g0 (by decide)
        have w' : ∀ n, n = 0 ∨ n = 4 → On (p X.k).l (AtCall (p X.k).rd (p X.k).B (X.A ++ [⟨.only, low (y.g 5), 0, n⟩])) (T.v.back (W n)) := fun n l => after_only D H ri r8 Nr B ip l
        obtain ⟨rfl, rfl | ⟨l16, rfl⟩⟩ := g.call14 t (D.calls C0 ip (by decide +kernel) (by decide +kernel)) g0
        · rw [a5]
          exact ⟨_, .own c (.admits b lc (has_state (w' 0 (.inl rfl)))), m.put (.known ⟨G.k, rfl, G.who, G.few, G.own, G.codes, .run z rfl R (w' 0 (.inl rfl))⟩), tl nc set_same (.inr ⟨_, rfl, by not_it, by not_it⟩)⟩
        · rw [a5] at l16
          exact ⟨_, .own c (.admits_not b l16 (has_state (w' 4 (.inr rfl)))), m.put (did R G.codes (w' 4 (.inr rfl))), tl nc set_same (.inr ⟨_, rfl, by not_it, by not_it⟩)⟩
      | wait =>
        obtain ⟨ip, g0, g5, g4, g3, wo⟩ := h
        dsimp only at Nr ip g0 g5 g4 g3 wo
        have a5 : arg T.v 5 = M := arg_W g5 (by decide)
        have a4 : arg T.v 4 = 1 := by unfold arg; rw [g4]; rfl
        have nc : Plain T := plain_ g0 (by decide)
        obtain ⟨rfl, rfl⟩ := g.call2 t (D.calls C0 ip (by decide +kernel) (by decide +kernel)) g0 (by rw [a5]; decide) (by rw [a5]; decide) (by rw [a4]; decide)
        rw [a5, a4]
        exact ⟨_, .own c (.waits (n := low (y.g 5)) b (low_lt _) fun w l => (let ⟨_, r'⟩ := returns y (W w); ⟨_, H.call .wait B l r'⟩)), m.put (o := some (T.opened (T.v.back 0) M 1)) (.known ⟨G.k, G.only, sender_opened _ _ _ _, Nat.le_refl _, G.own, G.codes, .looks rfl R B r8 (Solo.Hosted.Near.set Nr 0 (0 : Word) (by decide)) g5 rfl (low_lt _) ⟨rfl, rfl, wo⟩ (.ask (ip2 ip) g3)⟩), tl (X' := X.waits (low (y.g 5))) nc set_same (.inl rfl)⟩
      | hear =>
        rcases h with ⟨ip, g0⟩ | ⟨ip, g0⟩ <;> dsimp only at Nr ip g0
        · have cs := D.calls C0 ip (by decide +kernel) (by decide +kernel)
          obtain ⟨rfl, a, a16, rfl⟩ := g.heeds t cs g0
          obtain ⟨n, n16, rfl⟩ : ∃ n, n < 2 ^ 16 ∧ a = W n := ⟨a.toNat, a16, (OneCpu.W_to a).symm⟩
          -- what it is told are its notes
          have is : ∀ {B B'}, B.Fit N → Heed N q (N.put q (some { T with v := T.v.back (W n) })) B B' → n = B q ∧ B' = B.put q 0 := fun {B B'} F h => by
            cases h with
            | asks t' _ _ e =>
              cases t.symm.trans t'
              have e := congrFun e q
              rw [put_same, put_same] at e
              have e := congrArg (fun T : Task => T.v.st.g 0) (Option.some.inj e)
              have e : (T.v.back (W n)).st.g 0 = (T.v.back (W (B q))).st.g 0 := e
              rw [Many.Piped.back0, Many.Piped.back0] at e
              have e := congrArg BitVec.toNat e
              have := (F q).1
              rw [OneCpu.W_nat (by omega), OneCpu.W_nat (by omega)] at e
              exact ⟨e, rfl⟩
            | knocks t' _ r => cases t.symm.trans t'; exact absurd (g0.symm.trans r) (by decide)
            | knocks_not t' _ r => cases t.symm.trans t'; exact absurd (g0.symm.trans r) (by decide)
            | quits t' _ r => cases t.symm.trans t'; exact absurd (g0.symm.trans r) (by decide)
            | other t' _ h => cases t.symm.trans t'; exact absurd g0 (h cs).2.2
            | strange t' nk => cases t.symm.trans t'; exact absurd kw nk
          by_cases n0 : n = 0
          · subst n0
            refine ⟨_, .own c .stay, m.put (o := some ⟨T.v.back (W 0), T.at_, T.len, T.only⟩) (.known ⟨G.k, G.only, G.who, G.few, G.own, G.codes, .run z b R (after_doze D H ri r8 Nr B ip)⟩), fun _ F h => ?_⟩
            obtain ⟨e, rfl⟩ := is F h
            rw [show ∀ B : Notes, 0 = B q → B.put q 0 = B from fun B e => funext fun x => by unfold Notes.put; split; (rename_i h; rw [h, ← e]); rfl]
            · exact .other c set_same (.inl rfl)
            · exact e
          · have w' := after_hear D H ri r8 Nr B ip n0 n16
            refine ⟨_, .own c (.called b n0 n16 (has_state w')), m.put (did R G.codes w'), fun _ F h => ?_⟩
            obtain ⟨rfl, rfl⟩ := is F h
            exact .called c n0 rfl
        · have nc : Plain T := plain_ g0 (by decide)
          obtain ⟨rfl, a, _, rfl⟩ := g.call10 t (D.calls C0 ip (by decide +kernel) (by decide +kernel)) g0
          exact quiet (T' := ⟨T.v.back a, _, _, _⟩) ⟨G.k, G.only, G.who, G.few, G.own, G.codes, .run z b R (after_nap D r8 Nr B ip a)⟩
      | send =>
        obtain ⟨ip, g0, g5, g4, g3, wo⟩ := h
        dsimp only at Nr ip g0 g5 g4 g3 wo
        have l5 := low_lt (y.g 5)
        have l4 := low_lt (y.g 4)
        have a5 : arg T.v 5 = low (y.g 5) := arg_W g5 (by omega)
        have a4 : arg T.v 4 = M := arg_W g4 (by decide)
        have a3 : arg T.v 3 = 1 := by unfold arg; rw [g3]; rfl
        have w' : ∀ a : Word, a.toNat < 100 → On (p X.k).l (AtCall (p X.k).rd (p X.k).B (X.A ++ [⟨.send, low (y.g 5), low (y.g 4), a.toNat⟩])) (T.v.back a) := fun a l => after_send D H ri r8 Nr B ip l
        have me : ∀ a : Word, a.toNat < 100 → Is kn p S0 (some ⟨T.v.back a, T.at_, T.len, T.only⟩) (some (.known (X.did ⟨.send, low (y.g 5), low (y.g 4), a.toNat⟩))) := fun a l => did R G.codes (w' a l)
        have can : ∀ i, i < 8 → T.v.rd (W (M + i)) = true := fun i l => (ri.m _ (by rw [OneCpu.W_nat (by omega)]; omega)).1
        have nc : Plain T := plain_ g0 (by decide)
        obtain ⟨rfl, a, al, h⟩ := g.post t (D.calls C0 ip (by decide +kernel) (by decide +kernel)) g0 z a3
        rw [a5, a4] at h
        have a0 : a ≠ 0 → a.toNat ≠ 0 := fun n h => n (BitVec.eq_of_toNat_eq h)
        have it := m (low (y.g 5))
        rcases h with ⟨Rr, j, ne, to, nb, l0, h, rfl⟩ | ⟨n0, no, rfl⟩
        · rw [to] at it
          generalize ex : C (low (y.g 5)) = cx at it
          cases it with
          | wild => exact ⟨_, .own c (.sends_not b (.inr fun Z e => by rw [ex] at e; cases e) l4 (fun _ => ⟨ne, ex⟩) al (has_state (w' a al))), (m.put (me a al)).keep (by rw [set_ne ne, ex]; exact .wild), tl nc set_same (.inr ⟨_, rfl, by not_it, by not_it⟩)⟩
          | @known _ Z G2 =>
            rcases G2.win Y with ⟨z, _⟩ | ⟨bo, _, at_, wr⟩
            · omega
            obtain ⟨rfl, rfl⟩ : a = 0 ∧ j = 1 := by
              rcases h with h | ⟨_, _, h | h⟩
              · exact h
              · exact absurd ((can 0 (by decide)).symm.trans h) (by decide)
              · rw [at_] at h; exact absurd ((wr 0 (by decide)).symm.trans h) (by decide)
            have G3 := G2.mailed Y bo (q := q) (j := 1) (m := bytes T.v M) lt (by omega)
            have e : word (Rr.deliver q 1 (bytes T.v M)).v.st.mem = low (y.g 4) := by
              rw [← got_deliver, at_]; exact Piped.word_got.trans wo
            rw [e] at G3
            exact ⟨_, .mail c ne ex bo (.known b l4 (has_state (w' 0 (by decide)))) (fun h => nb (G2.bars.2 h)), (m.put (me 0 (by decide))).put (.known G3), tl nc ((set_ne (Ne.symm ne)).trans set_same) (.inr ⟨_, rfl, by not_it, by not_it⟩)⟩
        · refine ⟨_, .own c (.sends_not b (.inr fun Z e => Decidable.or_iff_not_imp_left.2 fun o => ?_) l4 (fun h => absurd h (a0 n0)) al (has_state (w' a al))), m.put (me a al), tl nc set_same (.inr ⟨_, rfl, by not_it, by not_it⟩)⟩
          generalize en : N (low (y.g 5)) = n at it
          rw [e] at it
          cases it with
          | known G2 =>
            have o : Z.box = .open_ := Decidable.byContradiction fun h => o h
            have := no _ en
            rcases G2.win Y with ⟨_, h⟩ | ⟨_, h, _⟩
            · exact absurd o h
            · refine G2.bars.1 ?_
              rcases this with h | h | h | h
              · exact absurd h (by decide)
              · exact absurd h (by decide)
              · omega
              · exact h
      | start =>
        obtain ⟨ip, g0, g5, g4⟩ := h
        dsimp only at Nr ip g0 g5 g4
        have l5 := low_lt (y.g 5)
        have a5 : arg T.v 5 = base := arg_W g5 (by decide)
        have a4 : arg T.v 4 = base + 4096 * low (y.g 5) := arg_W g4 (by omega)
        have pg : arg T.v 4 / 4096 * 4096 = (1024 + low (y.g 5)) * 4096 := by omega
        have w' : ∀ n, n < 100 → On (p X.k).l (AtCall (p X.k).rd (p X.k).B (X.A ++ [⟨.start, low (y.g 5), 0, n⟩])) (T.v.back (W n)) := fun n l => after_start D H ri r8 Nr B ip l
        have nc : Plain T := plain_ g0 (by decide)
        obtain ⟨rfl, ⟨i, i16, no, rd, rfl⟩ | ⟨a, a1, a2, rfl⟩⟩ := g.call0 t (D.calls C0 ip (by decide +kernel) (by decide +kernel)) g0
        · have cn : C i = none := by
            have := m i; rw [no] at this; cases h : C i with
            | none => rfl
            | some _ => rw [h] at this; cases this
          refine ⟨_, .birth c cn i16 (.known b (has_state (w' i (by omega)))), (m.put (q := q) (o := some ⟨T.v.back (W i), T.at_, T.len, T.only⟩) (did R G.codes (w' i (by omega)))).put ?_, tl nc ((set_ne (fun h => by rw [← h, t] at no; cases no)).trans set_same) (.inr ⟨_, rfl, by not_it, by not_it⟩)⟩
          rw [newborn_child, pg, a5]
          cases sj : page kn X (low (y.g 5)) with
          | none => exact .wild
          | some j =>
            refine .known (Good.born Y (page_k G.k sj) fun i x e => ?_)
            rw [page_bytes]
            exact (G.codes _ _ sj i x e).2
        · have := w' a.toNat a2
          rw [OneCpu.W_to] at this
          exact ⟨_, .own c (.starts_not b a1 a2 (has_state this)), m.put (did R G.codes this), tl nc set_same (.inr ⟨_, rfl, by not_it, by not_it⟩)⟩
      | exit =>
        obtain ⟨ip, g0⟩ := h
        dsimp only at Nr ip g0
        obtain ⟨rfl, rfl⟩ := g.call6 t (D.calls C0 ip (by decide +kernel) (by decide +kernel)) g0
        obtain ⟨s', r'⟩ := returns y (W 0)
        exact ⟨_, .own c (.exits b ⟨_, H.call .exit B rfl r'⟩), m.put .none, fun _ _ h => by
          cases h with
          | quits t' => exact .exits c set_same
          | knocks t' _ r => cases t.symm.trans t'; exact absurd (g0.symm.trans r) (by decide)
          | knocks_not t' _ r => cases t.symm.trans t'; exact absurd (g0.symm.trans r) (by decide)
          | asks t' _ r => cases t.symm.trans t'; exact absurd (g0.symm.trans r) (by decide)
          | other t' _ h => cases t.symm.trans t'; exact absurd g0 (h (D.calls C0 ip (by decide +kernel) (by decide +kernel))).1
          | strange t' nk => cases t.symm.trans t'; exact absurd kw nk⟩
    · exact quiet ⟨G.k, G.only, G.who, G.few, G.own, op_ (.inr (.inr R)) k, .run z b R w'⟩
  | @waits y fn R B r8 Nr g5 pl w =>
    have ri := rich H R
    -- what follows when there is a message, or none
    have on_ : ∀ {v : View}, Rts v (P2 (org S0 X)) → Codes kn p X v → Near v.st y → v.st.g 5 = W M → Place v → v.st.mem = T.v.st.mem → Good kn p S0 ⟨v, T.at_, T.len, T.only⟩ X := fun R C N g5 pl e => ⟨G.k, G.only, G.who, G.few, G.own, C, .waits fn R B r8 N g5 pl (by
      generalize X.box = b at w ⊢
      cases b with
      | shut => exact w
      | open_ => exact ⟨w.1, w.2.1, e ▸ w.2.2⟩
      | full _ => exact ⟨w.1, e ▸ w.2⟩)⟩
    rcases pl with ip | ⟨ip, g0⟩ | ⟨ip, f⟩ | ip | ⟨ip, g0⟩ | ip
    · -- it looks at its word
      obtain ⟨nc, rfl, any, st, ip', x', rfl⟩ := g.opn t (codeL_next C0 (by rw [ip]; exact cl D 27 rfl))
      have lk : exec ⟨T.v.rd, T.v.wr, any⟩ (W (base + 3705)) (.load .q false 0 ⟨some 5, none, 0⟩) T.v.st = some (T.v.st.put 0 (Machine.extend false (BitVec.ofNat (8 * 8) (rdN T.v.st.mem 8 (W M)))), W (base + 3705)) := by
        show (if may T.v.rd 8 ((⟨some 5, none, 0⟩ : Machine.Addr).at T.v.st) = true then some (T.v.st.put 0 (Machine.extend false (BitVec.ofNat (8 * 8) (rdN T.v.st.mem 8 ((⟨some 5, none, 0⟩ : Machine.Addr).at T.v.st)))), W (base + 3705)) else none) = _
        rw [at_reg g5, if_pos (ri.may_ (a := M) (by decide)).1]
      cases lk.symm.trans x'
      have nothing : word T.v.st.mem = none_ → ∃ C', MStep kn (Poss p) C q [] [] C' ∧ Matches kn p S0 (N.put q (some { T with v := { T.v with st := T.v.st.put 0 (Machine.extend false (BitVec.ofNat (8 * 8) (rdN T.v.st.mem 8 (W M)))), ip := W (base + 3705) } })) C' ∧ ∀ {B B'}, N.Few 16 → B.Fit N → Heed N q (N.put q (some { T with v := { T.v with st := T.v.st.put 0 (Machine.extend false (BitVec.ofNat (8 * 8) (rdN T.v.st.mem 8 (W M)))), ip := W (base + 3705) } })) B B' → Tell C q C' B B' := fun h =>
        quiet (on_ R G.codes (Solo.Hosted.Near.set Nr 0 _ (by decide)) g5 (.inr (.inl ⟨rfl, ext_wd h⟩)) rfl)
      cases eb : X.box with
      | shut => rw [eb] at w; exact w.elim
      | open_ => rw [eb] at w; exact nothing w.2.2
      | full n =>
        rw [eb] at w
        obtain ⟨z, wo⟩ := w
        by_cases nn : n = none_
        · exact nothing (wo.trans nn)
        have w' := after_recv D H ri r8 Nr B wo nn
        rw [← fn] at w'
        exact ⟨_, .own c (.hears eb (.inl fn) (wo ▸ word_lt _) nn (has_state w')), m.put (.known ⟨G.k, G.only, G.who, G.few, G.own, G.codes, .run z rfl R w'⟩), tl nc set_same (.inr ⟨_, rfl, by not_it, by not_it⟩)⟩
    · obtain ⟨nc, rfl, any, st, ip', x', rfl⟩ := g.opn t (codeL_next C0 (by rw [ip]; exact cl D 28 rfl)); cases x'
      exact quiet (on_ R G.codes ⟨Nr.sp, Nr.g, Nr.mem⟩ g5 (.inr (.inr (.inl ⟨rfl, by
        show ((T.v.st.g 0).setWidth 64 == (W none_).setWidth 64) = true
        rw [g0]; exact beq_self_eq_true _⟩))) rfl)
    · obtain ⟨nc, rfl, any, st, ip', x', rfl⟩ := g.opn t (codeL_next C0 (by rw [ip]; exact cl D 29 rfl)); cases x'
      exact quiet (on_ R G.codes Nr g5 (.inr (.inr (.inr (.inl (if_pos f))))) rfl)
    · obtain ⟨nc, rfl, any, st, ip', x', rfl⟩ := g.opn t (codeL_next C0 (by rw [ip]; exact cl D 31 rfl)); cases x'
      exact quiet (on_ R G.codes (Solo.Hosted.Near.set Nr 0 _ (by decide)) g5 (.inr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩))))) rfl)
    · have nc : Plain T := plain_ g0 (by decide)
      obtain ⟨rfl, a, _, rfl⟩ := g.call10 t (D.calls C0 ip (by decide +kernel) (by decide +kernel)) g0
      exact quiet (on_ (v := T.v.back a) R G.codes (Solo.Hosted.Near.set Nr 0 a (by decide)) g5 (.inr (.inr (.inr (.inr (.inr (ip2 ip)))))) rfl)
    · obtain ⟨nc, rfl, any, st, ip', x', rfl⟩ := g.opn t (codeL_next C0 (by rw [ip]; exact cl D 32 rfl)); cases x'
      exact quiet (on_ R G.codes Nr g5 (.inl rfl) rfl)
  | @takes y fn R B r8 Nr g5 w =>
    have ri := rich H R
    have on_ : ∀ {v : View}, Rts v (P2 (org S0 X)) → Codes kn p X v → Near v.st y → v.st.g 5 = W M → Spot ⟨v, T.at_, T.len, T.only⟩ X.box → Good kn p S0 ⟨v, T.at_, T.len, T.only⟩ X := fun R C N g5 w => ⟨G.k, G.only, G.who, G.few, G.own, C, .takes fn R B r8 N g5 w⟩
    have mo : ∀ {v : View}, v.st.mem = T.v.st.mem → Mail T X.box → Mail ⟨v, T.at_, T.len, T.only⟩ X.box := fun e w => by
      generalize X.box = b at w ⊢
      cases b with
      | shut => exact w
      | open_ => exact ⟨w.1, w.2.1, e ▸ w.2.2⟩
      | full _ => exact ⟨w.1, e ▸ w.2⟩
    have at_ : ∀ {k n : Nat} {o : Op}, T.v.ip = W (base + k) → codeL (p X.k).l (W (base + k)) = some (o, W (base + n)) → T.v.next = some (o, W (base + n)) := fun ip c => codeL_next C0 (by rw [ip]; exact c)
    rcases w with ⟨w, ip | ⟨ip, g0⟩ | ip | ⟨ip, g0⟩ | ⟨ip, g0⟩ | ⟨ip, f⟩⟩ | ⟨eb, w, ⟨ip, g0⟩ | ⟨ip, f⟩ | ip⟩ | ⟨eb, w, ⟨ip, g0⟩ | ⟨ip, f⟩ | ip | ⟨ip, g4⟩ | ⟨ip, g0, g4⟩⟩
    · -- it asks to sleep
      obtain ⟨nc, rfl, any, st, ip', x', rfl⟩ := g.opn t (at_ ip (cl D 52 rfl)); cases x'
      exact quiet (on_ R G.codes (Solo.Hosted.Near.set Nr 0 _ (by decide)) g5 (.rest (mo rfl w) (.inr (.inl ⟨rfl, rfl⟩))))
    · have nc : Plain T := plain_ g0 (by decide)
      obtain ⟨rfl, a, _, rfl⟩ := g.call10 t (D.calls C0 ip (by decide +kernel) (by decide +kernel)) g0
      exact quiet (on_ (v := T.v.back a) R G.codes (Solo.Hosted.Near.set Nr 0 a (by decide)) g5 (.rest (mo rfl w) (.inr (.inr (.inl (ip2 ip))))))
    · obtain ⟨nc, rfl, any, st, ip', x', rfl⟩ := g.opn t (at_ ip (cl D 53 rfl)); cases x'
      exact quiet (on_ R G.codes (Solo.Hosted.Near.set Nr 0 _ (by decide)) g5 (.rest (mo rfl w) (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩))))))
    · -- who has used its window?
      have nc : Plain T := plain_ g0 (by decide)
      obtain ⟨rfl, rfl⟩ := g.call11 t (D.calls C0 ip (by decide +kernel) (by decide +kernel)) g0
      rw [G.who]
      refine quiet (on_ (v := T.v.back (W X.by_)) R G.codes (Solo.Hosted.Near.set Nr 0 (W X.by_) (by decide)) g5 ?_)
      have a0 : (T.v.back (W X.by_)).st.g 0 = W X.by_ := Many.Piped.back0 _
      by_cases h : W X.by_ = W 16
      · exact .rest (mo rfl w) (.inr (.inr (.inr (.inr (.inl ⟨ip2 ip, a0.trans h⟩)))))
      · cases eb : X.box with
        | shut => rw [eb] at w; exact w.elim
        | open_ =>
          rw [eb] at w
          exfalso; refine h ?_
          rw [← G.who]; unfold Task.sender; rw [if_neg fun h => by have := h.1; have := w.1; omega]
        | full n => exact .look rfl (eb ▸ mo rfl w) (.inl ⟨ip2 ip, fun e => h (a0.symm.trans e)⟩)
    · -- nobody
      obtain ⟨nc, rfl, any, st, ip', x', rfl⟩ := g.opn t (at_ ip (cl D 54 rfl)); cases x'
      exact quiet (on_ R G.codes ⟨Nr.sp, Nr.g, Nr.mem⟩ g5 (.rest (mo rfl w) (.inr (.inr (.inr (.inr (.inr ⟨rfl, by
        show ((T.v.st.g 0).setWidth 64 == ((16 : Word)).setWidth 64) = true
        rw [g0]; exact beq_self_eq_true _⟩)))))))
    · obtain ⟨nc, rfl, any, st, ip', x', rfl⟩ := g.opn t (at_ ip (cl D 55 rfl)); cases x'
      exact quiet (on_ R G.codes Nr g5 (.rest (mo rfl w) (.inl (if_pos f))))
    · -- somebody
      obtain ⟨nc, rfl, any, st, ip', x', rfl⟩ := g.opn t (at_ ip (cl D 54 rfl)); cases x'
      exact quiet (on_ R G.codes ⟨Nr.sp, Nr.g, Nr.mem⟩ g5 (.look eb (mo rfl w) (.inr (.inl ⟨rfl, by
        show ((T.v.st.g 0).setWidth 64 == ((16 : Word)).setWidth 64) = false
        rw [BitVec.setWidth_eq, BitVec.setWidth_eq]; exact beq_eq_false_iff_ne.2 g0⟩))))
    · obtain ⟨nc, rfl, any, st, ip', x', rfl⟩ := g.opn t (at_ ip (cl D 55 rfl)); cases x'
      exact quiet (on_ R G.codes Nr g5 (.look eb (mo rfl w) (.inr (.inr (if_neg (by rw [f]; decide))))))
    · -- it looks at its word
      rename_i n
      obtain ⟨nc, rfl, any, st, ip', x', rfl⟩ := g.opn t (at_ ip (cl D 56 rfl))
      have lk : exec ⟨T.v.rd, T.v.wr, any⟩ (W (base + 3829)) (.load .q false 0 ⟨some 5, none, 0⟩) T.v.st = some (T.v.st.put 0 (Machine.extend false (BitVec.ofNat (8 * 8) (rdN T.v.st.mem 8 (W M)))), W (base + 3829)) := by
        show (if may T.v.rd 8 ((⟨some 5, none, 0⟩ : Machine.Addr).at T.v.st) = true then some (T.v.st.put 0 (Machine.extend false (BitVec.ofNat (8 * 8) (rdN T.v.st.mem 8 ((⟨some 5, none, 0⟩ : Machine.Addr).at T.v.st)))), W (base + 3829)) else none) = _
        rw [at_reg g5, if_pos (ri.may_ (a := M) (by decide)).1]
      cases lk.symm.trans x'
      have w0 := w
      rw [eb] at w
      obtain ⟨z, wo⟩ := w
      by_cases nn : n = none_
      · subst nn
        exact quiet (on_ R G.codes (Solo.Hosted.Near.set Nr 0 _ (by decide)) g5 (.again eb (mo rfl w0) (.inl ⟨rfl, ext_wd wo⟩)))
      have w' := after_take D H ri r8 Nr B wo nn
      rw [← fn] at w'
      exact ⟨_, .own c (.hears eb (.inr fn) (wo ▸ word_lt _) nn (has_state w')), m.put (.known ⟨G.k, G.only, G.who, G.few, G.own, G.codes, .run z rfl R w'⟩), tl nc set_same (.inr ⟨_, rfl, by not_it, by not_it⟩)⟩
    · -- there was nothing
      obtain ⟨nc, rfl, any, st, ip', x', rfl⟩ := g.opn t (at_ ip (cl D 57 rfl)); cases x'
      exact quiet (on_ R G.codes ⟨Nr.sp, Nr.g, Nr.mem⟩ g5 (.again eb (mo rfl w) (.inr (.inl ⟨rfl, by
        show ((T.v.st.g 0).setWidth 64 == (W none_).setWidth 64) = true
        rw [g0]; exact beq_self_eq_true _⟩))))
    · obtain ⟨nc, rfl, any, st, ip', x', rfl⟩ := g.opn t (at_ ip (cl D 58 rfl)); cases x'
      exact quiet (on_ R G.codes Nr g5 (.again eb (mo rfl w) (.inr (.inr (.inl (if_pos f))))))
    · obtain ⟨nc, rfl, any, st, ip', x', rfl⟩ := g.opn t (at_ ip (cl D 50 rfl)); cases x'
      exact quiet (on_ R G.codes (Solo.Hosted.Near.set Nr 4 _ (by decide)) g5 (.again eb (mo rfl w) (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩))))))
    · obtain ⟨nc, rfl, any, st, ip', x', rfl⟩ := g.opn t (at_ ip (cl D 51 rfl)); cases x'
      exact quiet (on_ R G.codes (Solo.Hosted.Near.set Nr 0 _ (by decide)) g5 (.again eb (mo rfl w) (.inr (.inr (.inr (.inr ⟨rfl, rfl, g4⟩))))))
    · -- its window is open again
      have a5 : arg T.v 5 = M := arg_W g5 (by decide)
      have a4 : arg T.v 4 = 1 := by unfold arg; rw [g4]; rfl
      have nc : Plain T := plain_ g0 (by decide)
      obtain ⟨rfl, rfl⟩ := g.call2 t (D.calls C0 ip (by decide +kernel) (by decide +kernel)) g0 (by rw [a5]; decide) (by rw [a5]; decide) (by rw [a4]; decide)
      rw [a5, a4]
      rw [eb] at w
      exact ⟨_, .own c (.again eb fn), m.put (o := some (T.opened (T.v.back 0) M 1)) (.known ⟨G.k, G.only, sender_opened _ _ _ _, Nat.le_refl _, G.own, G.codes, .takes rfl R B r8 (Solo.Hosted.Near.set Nr 0 (0 : Word) (by decide)) g5 (.rest ⟨rfl, rfl, w.2⟩ (.inl (ip2 ip)))⟩), tl (X' := X.opens .take) nc set_same (.inl rfl)⟩
  | @looks y fn R B r8 Nr g5 nn lt w lk =>
    have ri := rich H R
    have on_ : ∀ {v : View}, Rts v (P2 (org S0 X)) → Codes kn p X v → Near v.st y → v.st.g 5 = W M → v.st.mem = T.v.st.mem → Look v X.left X.box → Good kn p S0 ⟨v, T.at_, T.len, T.only⟩ X := fun R C N g5 e lk => ⟨G.k, G.only, G.who, G.few, G.own, C, .looks fn R B r8 N g5 nn lt (by
      generalize X.box = b at w ⊢
      cases b with
      | shut => exact w
      | open_ => exact ⟨w.1, w.2.1, e ▸ w.2.2⟩
      | full _ => exact ⟨w.1, e ▸ w.2⟩) lk⟩
    have at_ : ∀ {k n : Nat} {o : Op}, T.v.ip = W (base + k) → codeL (p X.k).l (W (base + k)) = some (o, W (base + n)) → T.v.next = some (o, W (base + n)) := fun ip c => codeL_next C0 (by rw [ip]; exact c)
    rcases lk with ⟨ip, g3⟩ | ⟨ip, g3, f⟩ | ⟨ip, g3, l0⟩ | ⟨ip, g3, l0⟩ | ⟨ip, g3, l0, g0⟩ | ⟨ip, g3⟩ | ⟨ip, g3, h⟩ | ⟨ip, g3, h⟩ | ⟨ip | ⟨ip, g4⟩ | ⟨ip, g4, g0⟩, h⟩
    · -- is a look left?
      obtain ⟨nc, rfl, any, st, ip', x', rfl⟩ := g.opn t (at_ ip (cl D 80 rfl)); cases x'
      exact quiet (on_ R G.codes ⟨Nr.sp, Nr.g, Nr.mem⟩ g5 rfl (.asked rfl g3 (Iff.trans (by simpa [St.get] using (Many.Relay.test0 (T.v.st.g 3)).1) (by rw [g3]; exact W_zero lt))))
    · obtain ⟨nc, rfl, any, st, ip', x', rfl⟩ := g.opn t (at_ ip (cl D 81 rfl)); cases x'
      by_cases l0 : X.left = 0
      · exact quiet (on_ R G.codes Nr g5 rfl (.stop (.inl (if_pos (f.2 l0))) (.inl l0)))
      · exact quiet (on_ R G.codes Nr g5 rfl (.more (if_neg fun h => l0 (f.1 h)) g3 l0))
    · obtain ⟨nc, rfl, any, st, ip', x', rfl⟩ := g.opn t (at_ ip (cl D 82 rfl))
      cases exec_subi.symm.trans x'
      exact quiet (on_ R G.codes ((Solo.Hosted.Near.set Nr 3 (T.v.st.g 3 - 1) (by decide)).fl _) g5 rfl (.less rfl ((BitVec.setWidth_eq _).trans (by rw [g3]; exact W_less l0 lt)) l0))
    · obtain ⟨nc, rfl, any, st, ip', x', rfl⟩ := g.opn t (at_ ip (cl D 83 rfl)); cases x'
      exact quiet (on_ R G.codes (Solo.Hosted.Near.set Nr 0 _ (by decide)) g5 rfl (.turn rfl g3 l0 rfl))
    · -- the others get their turns
      have nc : Plain T := plain_ g0 (by decide)
      obtain ⟨rfl, rfl⟩ := g.call11 t (D.calls C0 ip (by decide +kernel) (by decide +kernel)) g0
      have bx : X.box ≠ .shut := fun h => by rw [h] at w; exact w
      exact ⟨_, .own c (.looks fn bx l0), m.put (o := some ⟨T.v.back (W T.sender), T.at_, T.len, T.only⟩) (.known ⟨G.k, G.only, G.who, G.few, G.own, G.codes, .looks fn R B r8 (Solo.Hosted.Near.set Nr 0 (W T.sender) (by decide)) g5 nn (Nat.lt_of_le_of_lt (Nat.sub_le _ _) lt) (by
        show Mail _ X.box
        generalize X.box = b at w ⊢
        cases b with
        | shut => exact w
        | open_ => exact w
        | full _ => exact w) (.look (ip2 ip) g3)⟩), tl (X' := { X with left := X.left - 1 }) nc set_same (.inl rfl)⟩
    · -- it looks at its word
      obtain ⟨nc, rfl, any, st, ip', x', rfl⟩ := g.opn t (at_ ip (cl D 84 rfl))
      cases (look_at g5 (ri.may_ (a := M) (by decide)).1).symm.trans x'
      refine quiet (on_ R G.codes (Solo.Hosted.Near.set Nr 0 _ (by decide)) g5 rfl (.seen rfl g3 ?_))
      cases eb : X.box with
      | shut => rw [eb] at w; exact w.elim
      | open_ => rw [eb] at w; exact .inl (ext_wd w.2.2)
      | full n =>
        rw [eb] at w
        by_cases n0 : n = none_
        · exact .inl (ext_wd (w.2.trans n0))
        · refine .inr ⟨fun h => n0 ?_, n, rfl, n0⟩
          have := congrArg BitVec.toNat ((ext_wd w.2).symm.trans h)
          rwa [OneCpu.W_nat (w.2 ▸ word_lt _), OneCpu.W_nat (by decide)] at this
    · obtain ⟨nc, rfl, any, st, ip', x', rfl⟩ := g.opn t (at_ ip (cl D 85 rfl)); cases x'
      refine quiet (on_ R G.codes ⟨Nr.sp, Nr.g, Nr.mem⟩ g5 rfl (.sure rfl g3 (h.imp (fun g0 => ?_) fun h => ⟨?_, h.2⟩)))
      · show ((T.v.st.g 0).setWidth 64 == (W none_).setWidth 64) = true
        rw [g0]; exact beq_self_eq_true _
      · show ((T.v.st.g 0).setWidth 64 == (W none_).setWidth 64) = false
        rw [BitVec.setWidth_eq, BitVec.setWidth_eq]; exact beq_eq_false_iff_ne.2 h.1
    · obtain ⟨nc, rfl, any, st, ip', x', rfl⟩ := g.opn t (at_ ip (cl D 86 rfl)); cases x'
      rcases h with f | ⟨f, h⟩
      · exact quiet (on_ R G.codes Nr g5 rfl (.ask (if_pos f) g3))
      · exact quiet (on_ R G.codes Nr g5 rfl (.stop (.inl (if_neg (by rw [f]; decide))) (.inr h)))
    · obtain ⟨nc, rfl, any, st, ip', x', rfl⟩ := g.opn t (at_ ip (cl D 87 rfl)); cases x'
      exact quiet (on_ R G.codes (Solo.Hosted.Near.set Nr 4 _ (by decide)) g5 rfl (.stop (.inr (.inl ⟨rfl, rfl⟩)) h))
    · obtain ⟨nc, rfl, any, st, ip', x', rfl⟩ := g.opn t (at_ ip (cl D 88 rfl)); cases x'
      exact quiet (on_ R G.codes (Solo.Hosted.Near.set Nr 0 _ (by decide)) g5 rfl (.stop (.inr (.inr ⟨rfl, g4, rfl⟩)) h))
    · -- it closes its window
      have a5 : arg T.v 5 = M := arg_W g5 (by decide)
      have a4 : arg T.v 4 = 0 := by unfold arg; rw [g4]; rfl
      have nc : Plain T := plain_ g0 (by decide)
      obtain ⟨rfl, rfl⟩ := g.call2 t (D.calls C0 ip (by decide +kernel) (by decide +kernel)) g0 (by rw [a5]; decide) (by rw [a5]; decide) (by rw [a4]; decide)
      rw [a5, a4]
      obtain ⟨n, wo, bn⟩ : ∃ n, word T.v.st.mem = n ∧ (X.box = .full n ∨ X.box = .open_ ∧ n = none_) := by
        cases eb : X.box with
        | shut => rw [eb] at w; exact w.elim
        | open_ => rw [eb] at w; exact ⟨_, w.2.2, .inr ⟨rfl, rfl⟩⟩
        | full n => rw [eb] at w; exact ⟨n, w.2, .inl rfl⟩
      have w' := after_wait D H ri r8 Nr B ip g5 wo
      rw [← nn] at w'
      refine ⟨_, .own c (.waited fn bn (wo ▸ word_lt _) (fun e => h.resolve_right fun ⟨w1, e1, n1⟩ => ?_) (has_state w')), m.put (o := some (T.opened (T.v.back 0) M 0)) (.known ⟨G.k, G.only, sender_opened _ _ _ _, Nat.le_refl _, G.own, G.codes, .run rfl rfl R w'⟩), tl nc set_same (.inr ⟨_, rfl, by not_it, by not_it⟩)⟩
      rcases bn with b | ⟨b, _⟩ <;> rw [b] at e1 <;> cases e1
      exact n1 e
/-- **Every step of all processes, known or not, is one of the machine of calls with strangers** -/
theorem Matches.step (lt : q < 16) (g : Act N q e N') : ∃ C', MStep kn (Poss p) C q (read e) (written e) C' ∧ Matches kn p S0 N' C' ∧ ∀ {B B'}, N.Few 16 → B.Fit N → Heed N q N' B B' → Tell C q C' B B' := by
  cases c : C q with
  | none =>
    obtain ⟨T, _, t, _⟩ := g.kinds
    have := m q; rw [t, c] at this; cases this
  | some V => cases V with
    | wild => exact m.stranger Y lt c g
    | known X => exact m.native Y ro lt c g
end
/-! ## Part 5. What follows, from any moment on -/
/-- **... with the notes of who has knocked**: whatever all processes do, known or not, is what the machine of calls says, and so is who has knocked at whom -/
theorem Matches.noted (Y : Stock kn p) (ro : ∀ a, S0.wr a = false) {N N' : Net} {B B' : Notes} {C : Town} {es : List Io} (F : N.Few 16) (Ft : B.Fit N) (m : Matches kn p S0 N C) (g : NActs N B es N' B') : ∃ C', NSteps kn (Poss p) C B (read es) (written es) C' B' ∧ Matches kn p S0 N' C' := by
  induction g with
  | nil => exact ⟨_, .nil, m⟩
  | snoc h g ih =>
    obtain ⟨C1, s, m1⟩ := ih
    obtain ⟨F1, F2⟩ := h.fit Ft F
    obtain ⟨C2, t, m2, k⟩ := m1.step Y ro (Pact.few_act (Nat.le_refl _) F2 g.1).1 g.1
    exact ⟨_, by rw [read_app, written_app]; exact s.snoc ⟨t, k F2 F1 g.2⟩, m2⟩
/-- **Whatever all processes do, known or not, is what the machine of calls says**: for all steps of `Act` there are steps of that one, in which the same is read and written, and which lead to the same processes -/
theorem Matches.acts (Y : Stock kn p) (ro : ∀ a, S0.wr a = false) {N N' : Net} {C : Town} {es : List Io} (F : N.Few 16) (m : Matches kn p S0 N C) (g : Acts N es N') : N'.Few 16 ∧ ∃ C', MSteps kn (Poss p) C (read es) (written es) C' ∧ Matches kn p S0 N' C' := by
  induction g with
  | nil => exact ⟨F, _, .nil, m⟩
  | snoc _ g ih =>
    obtain ⟨F1, C1, s, m1⟩ := ih
    obtain ⟨lt, F2⟩ := Pact.few_act (Nat.le_refl _) F1 g
    obtain ⟨C2, t, m2, _⟩ := m1.step Y ro lt g
    exact ⟨F2, _, by rw [read_app, written_app]; exact s.snoc t, m2⟩
/-- a known process is there, and can go on -/
theorem Matches.there (Y : Stock kn p) {N : Net} {C : Town} {c : Nat} {X : Guest} (m : Matches kn p S0 N C) (h : C c = some (.known X)) : ∃ T, N c = some T ∧ Good kn p S0 T X ∧ T.v.Known := by
  have := m c
  generalize N c = n at this ⊢
  rw [h] at this
  cases this with | known G => exact ⟨_, rfl, G, G.known Y⟩
/-- **At any moment** all processes may be taken for strangers: nothing is claimed then -/
def strangers (N : Net) : Town := fun x => (N x).map fun _ => .wild
theorem strangers_match (N : Net) : Matches kn p S0 N (strangers N) := fun x => by
  unfold strangers
  cases N x with
  | none => exact .none
  | some T => exact .wild
/-- **... and a process that begins with the page of a known program can be taken for a known one**, at its first moment, whoever has started it, and whatever has happened before -/
theorem Matches.named (Y : Stock kn p) {N : Net} {C : Town} {c k : Nat} {m : Nat → BitVec 8} (M : Matches kn p S0 N C) (t : N c = some (child base m)) (kk : kn k = true) (h : ∀ i x, (p k).l[i]? = some x → (m i).toNat = x) : Matches kn p S0 N (C.set c (some (.known (fresh k false)))) := by
  have := M.put (q := c) (.known (Good.born Y kk h))
  rwa [put_self t] at this
/-- where the first process begins: with the known programs in their pages, and it may write nowhere -/
structure Starts (kn : Nat → Bool) (p : Nat → Prog) (S0 : View) : Prop where
  code : ∀ {k}, kn k = true → Code S0 (base + 4096 * k) (p k).l
  ip : S0.ip = W base
  ro : ∀ a, S0.wr a = false
/-- **At the beginning** there is one process, known or not -/
def start (kn : Nat → Bool) (q : Nat) : Town := fun x => if x = q then some (if kn 0 then .known (fresh 0 true) else .wild) else none
theorem Stock.begun (Y : Stock kn p) (S : Starts kn p S0) (q : Nat) : Matches kn p S0 (alone q S0) (start kn q) := fun x => by
  unfold alone start
  by_cases h : x = q
  · subst h
    rw [if_pos rfl, if_pos rfl]
    by_cases k : kn 0 = true
    · rw [if_pos k]
      refine .known ⟨k, rfl, by unfold Task.sender; rw [if_neg fun h => h.2 rfl]; rfl, Nat.le_refl _, by show (if kn 0 = true then some 0 else none) = _; rw [if_pos k]; rfl, fun y j s => ?_, .mail rfl rfl rfl ⟨rfl, rfl, rfl⟩ ?_⟩
      · have s : (if kn y then some y else none) = some j := s
        split at s <;> cases s
        rename_i l; exact S.code l
      · unfold On; dsimp only; rw [S.ip]
        exact .one (cl (Y.dressed k) 0 rfl) fun _ => ⟨_, rfl, (loops (Y.dressed k)).1.into (by decide) trivial⟩
    · rw [if_neg k]; exact .wild
  · rw [if_neg h, if_neg h]; exact .none
/-- the image `img`, 64-bit words, has the known programs at the beginning of their pages; whatever is in the others -/
def Has (kn : Nat → Bool) (l : Nat → List Nat) (img : Nat → Nat) : Prop := ∀ k, kn k = true → ∀ j x, (l k)[j]? = some x → img ((4096 * k + j) / 8) / 256 ^ ((4096 * k + j) % 8) % 256 = x
/-- there are such images, with zeros in all other places -/
theorem there_is {l : Nat → List Nat} (lt : ∀ k, kn k = true → k < 16) (h : ∀ k, kn k = true → (l k).length ≤ 4096 ∧ (l k).all (fun x => decide (x < 256)) = true) : ∃ img, Has kn l img ∧ ∀ i, img i < 2 ^ 64 := by
  obtain ⟨img, a, b⟩ := Many.Library.there_is (K := 16) (l := fun k => if kn k then l k else []) fun k _ => by
    by_cases c : kn k = true
    · simp only [if_pos c]; exact h k c
    · simp only [if_neg c]; exact ⟨Nat.zero_le _, rfl⟩
  exact ⟨img, fun k c j x e => a k (lt k c) j x (by simp only [if_pos c]; exact e), b⟩
/-- **So the first process begins with them** -/
theorem first_starts (Y : Stock kn p) {img : Nat → Nat} (h : Has kn (fun k => (p k).l) img) : Starts kn p (Solo.first img) := by
  refine ⟨fun {k} c => ?_, rfl, fun a => ?_⟩
  · intro j x e
    have hb : base = 4194304 := rfl
    have l := (List.getElem?_eq_some_iff.1 e).1
    have := (Y.dressed c).len
    have := Y.lt c
    have s : ∀ i a, i < 65536 → a ≠ .write → Solo.imageAt img (W (base + i)).toNat a = some (img (i / 8)) := fun i a l n => by
      have v : (W (base + i)).toNat = 4194304 + i := OneCpu.W_nat (by omega)
      unfold Solo.imageAt
      rw [v, if_pos ⟨by omega, by omega, n⟩, show ((4194304 + i) / 4096 - 4194304 / 4096) * 512 + (4194304 + i) % 4096 / 8 = i / 8 by omega]
    rw [show base + 4096 * k + j = base + (4096 * k + j) by omega]
    constructor
    · show (Solo.imageAt img _ .exec).isSome = true
      rw [s _ .exec (by omega) nofun]; rfl
    · show (Solo.byteOf (Solo.imageAt img _ .read) (W (base + (4096 * k + j)))).toNat = _
      rw [s _ .read (by omega) nofun]
      unfold Solo.byteOf
      dsimp only
      rw [OneCpu.W_nat (by omega), BitVec.toNat_ofNat, show (base + (4096 * k + j)) % 8 = (4096 * k + j) % 8 by omega]
      exact h k c j x e
  · show (Solo.imageAt img _ .write).isSome = false
    unfold Solo.imageAt; rw [if_neg (by rintro ⟨_, _, h⟩; exact h rfl)]; rfl
end

/-! ## Part 6. A window for one process only -/
section
variable {kn : Nat → Bool} {Poss : Nat → List Call → Prop} {C C' : Town} {q x c : Nat} {X Y : Guest} {i o : List Nat}
/-- **What a known process notices of a step of another one**, known or not: nothing, or that a message has come into its open window, from that one, which may use it -/
theorem MStep.notices (g : MStep kn Poss C q i o C') (ne : q ≠ x) (h : C x = some (.known Y)) : C' x = C x ∨ Y.box = .open_ ∧ ¬ Y.bars q ∧ ∃ w, C' x = some (.known (Y.gets q w)) := by
  cases g with
  | own => exact .inl (set_ne (Ne.symm ne))
  | @mail V V' y Z w _ _ t b _ nb =>
    by_cases e : x = y
    · subst e; cases h.symm.trans t
      exact .inr ⟨b, nb, w, set_same⟩
    · exact .inl ((set_ne e).trans (set_ne (Ne.symm ne)))
  | @birth V V' j Z _ no =>
    have e : x ≠ j := fun e => by rw [← e, h] at no; cases no
    exact .inl ((set_ne e).trans (set_ne (Ne.symm ne)))
/-- **Who may not use the window of a process changes nothing of it**, whatever it does -/
theorem MStep.spared (g : MStep kn Poss C q i o C') (ne : q ≠ x) (h : C x = some (.known Y)) (b : Y.bars q) : C' x = C x := (g.notices ne h).resolve_right fun h => h.2.1 b
/-- **Who may use the open window of a process is heard**: if the known program `c` sends the word `w` to `x`, which has its window open, and takes messages from `c`, then the answer is 0, and `x` has the word, from `c` -/
theorem MStep.heard (g : MStep kn Poss C c i o C') (ne : x ≠ c) (hc : C c = some (.known X)) (h : C x = some (.known Y)) (b : Y.box = .open_) (nb : ¬ Y.bars c) {X' : Guest} {w r : Nat}
    (hc' : C' c = some (.known X')) (s : X'.A = X.A ++ [⟨.send, x, w, r⟩]) : r = 0 ∧ C' x = some (.known (Y.gets c w)) := by
  have no : ∀ {k : Call}, k.fn ≠ .send → X.A ++ [k] = X.A ++ [⟨.send, x, w, r⟩] → False := fun n e => by
    have := List.append_cancel_left e; injection this with e; rw [e] at n; exact n rfl
  have one : X.A = X.A ++ [⟨.send, x, w, r⟩] → False := fun e => by have := congrArg List.length e; simp at this
  cases g with
  | own t a =>
    cases hc.symm.trans t
    rw [set_same] at hc'
    cases a with
    | @sends_not _ to w' r' bx n _ r0 _ p =>
      cases hc'
      have := List.append_cancel_left s; injection this with e; injection e with _ e1 e2 e3
      subst e1 e2 e3
      rcases n with n | n
      · exact absurd n ne
      · rcases n Y h with n | n
        · exact absurd b n
        · exact absurd n nb
    | stay => cases hc'; exact (one s).elim
    | opens => cases hc'; exact (one s).elim
    | again => cases hc'; exact (one s).elim
    | waits => cases hc'; exact (one s).elim
    | looks => cases hc'; exact (one s).elim
    | hears _ f => cases hc'; exact (no (fun e => by have e : X.fn = .send := e; rw [e] at f; rcases f with f | f <;> cases f) s).elim
    | exits => cases hc'
    | _ => cases hc'; exact (no (fun e => by cases e) s).elim
  | @mail V V' y Z w' t n t' b' a nb' =>
    cases hc.symm.trans t
    rw [set_ne (Ne.symm n), set_same] at hc'
    cases a with
    | known _ _ p =>
      cases hc'
      have := List.append_cancel_left s; injection this with e; injection e with _ e1 e2 e3
      subst e1 e2 e3
      cases h.symm.trans t'
      exact ⟨rfl, set_same⟩
  | @birth V V' j Z t n _ a =>
    cases hc.symm.trans t
    rw [set_ne (fun e => by rw [← e, hc] at n; cases n), set_same] at hc'
    cases a with
    | known => cases hc'; exact (no (fun e => by cases e) s).elim
/-- any number of steps, each of a process in `P` -/
inductive Only (kn : Nat → Bool) (Poss : Nat → List Call → Prop) (P : Nat → Prop) (C : Town) : Town → Prop
  | nil : Only kn Poss P C C
  | snoc {C1 q i o C2} : Only kn Poss P C C1 → P q → MStep kn Poss C1 q i o C2 → Only kn Poss P C C2
/-- **Who is waited for is heard at its first try, whoever the others are and whatever they do meanwhile.**  The known program `x` has its window open for `c` only.  Then come any steps of any other processes, known or not.  Nothing of `x` has changed, and now `c` sends it a message: the answer is 0, and the message is there -/
theorem Only.first_try {C1 : Town} (S : Only kn Poss (fun q => q ≠ x ∧ q ≠ c) C C1) (ne : x ≠ c) (h : C x = some (.known Y)) (b : Y.box = .open_) (on : Y.only = c) (c16 : c < 16) :
    C1 x = C x ∧ ∀ {X X' : Guest} {i o C' w r}, C1 c = some (.known X) → MStep kn Poss C1 c i o C' → C' c = some (.known X') → X'.A = X.A ++ [⟨.send, x, w, r⟩] → r = 0 ∧ C' x = some (.known (Y.gets c w)) := by
  have k : C1 x = C x := by
    clear b
    induction S with
    | nil => rfl
    | snoc _ p g ih => exact (g.spared p.1 (ih.trans h) ⟨by omega, by rw [on]; exact Ne.symm p.2⟩).trans ih
  exact ⟨k, fun hc g hc' s => g.heard ne hc (k.trans h) b (fun n => n.2 on) hc' s⟩
/-- **`msg_wait` doesn't give up early.**  While a process waits with it, its own steps are looks, each of which leaves one less; and if it ends without a message that says something, then none is left -/
theorem MStep.patient (g : MStep kn Poss C x i o C') (h : C x = some (.known Y)) (f : Y.fn = .wait) (b : Y.box ≠ .shut) :
    C' x = C x ∨ Y.left ≠ 0 ∧ C' x = some (.known { Y with left := Y.left - 1 }) ∨
      ∃ w, (Y.box = .full w ∨ Y.box = .open_ ∧ w = none_) ∧ (w = none_ → Y.left = 0) ∧ C' x = some (.known { Y.did ⟨.wait, Y.n, 0, w % 2 ^ 32⟩ with by_ := 16 }) := by
  cases g with
  | own t a =>
    cases h.symm.trans t
    rw [set_same]
    cases a with
    | stay => exact .inl h.symm
    | looks _ _ l => exact .inr (.inl ⟨l, rfl⟩)
    | @waited _ w _ bw _ l => exact .inr (.inr ⟨w, bw, l, rfl⟩)
    | hears _ f' => rw [f] at f'; rcases f' with f' | f' <;> cases f'
    | again _ f' => rw [f] at f'; cases f'
    | _ => exact absurd ‹_› b
  | mail t _ _ _ a => cases h.symm.trans t; cases a with | known bx => exact absurd bx b
  | birth t _ _ a => cases h.symm.trans t; cases a with | known bx => exact absurd bx b
/-- **... and it needs nobody to come to its end**: if nothing comes, the looks that are left are enough, and then it says so -/
theorem gives_up : ∀ {C : Town} {Y : Guest}, C x = some (.known Y) → Y.fn = .wait → Y.box = .open_ → Poss Y.k (Y.A ++ [⟨.wait, Y.n, 0, 2 ^ 32 - 1⟩]) →
    ∃ C', MSteps kn Poss C [] [] C' ∧ (∀ y, y ≠ x → C' y = C y) ∧ C' x = some (.known { Y.did ⟨.wait, Y.n, 0, 2 ^ 32 - 1⟩ with by_ := 16, left := 0 }) := by
  suffices key : ∀ (l : Nat) {C : Town} {Y : Guest}, Y.left = l → C x = some (.known Y) → Y.fn = .wait → Y.box = .open_ → Poss Y.k (Y.A ++ [⟨.wait, Y.n, 0, 2 ^ 32 - 1⟩]) →
      ∃ C', MSteps kn Poss C [] [] C' ∧ (∀ y, y ≠ x → C' y = C y) ∧ C' x = some (.known { Y.did ⟨.wait, Y.n, 0, 2 ^ 32 - 1⟩ with by_ := 16, left := 0 }) from fun {C Y} h => key _ rfl h
  intro l
  induction l with
  | zero =>
    intro C Y l h f b p
    refine ⟨_, MSteps.nil.snoc (.own h (.waited (w := none_) f (.inr ⟨b, rfl⟩) (by decide) (fun _ => l) p)), fun y n => set_ne n, ?_⟩
    rw [set_same, ← l]; rfl
  | succ l ih =>
    intro C Y e h f b p
    have g : MStep kn Poss C x [] [] _ := .own h (.looks f (by rw [b]; nofun) (by omega))
    obtain ⟨C', S, o, h'⟩ := ih (C := C.set x (some (.known { Y with left := Y.left - 1 }))) (Y := { Y with left := Y.left - 1 }) (by show Y.left - 1 = l; omega) set_same f b p
    exact ⟨C', (MSteps.nil.snoc g).trans S, fun y n => (o y n).trans (set_ne n), h'⟩
/-! ### Who has said what a program is told -/
/-- **who may send messages to a program that has made these calls**, by what it has said with `msg_only`; 16: everybody.  Nothing but its calls matters -/
def told (A : List Call) : Nat := A.foldl (fun n c => if c.fn = .only ∧ c.r = 0 then min c.a 16 else n) 16
theorem told_snoc {A : List Call} {c : Call} : told (A ++ [c]) = if c.fn = .only ∧ c.r = 0 then min c.a 16 else told A := by unfold told; rw [List.foldl_append]; rfl
/-- **On some steps from `C` to `C'` the process `q` has sent the word `w` to `x`**, when `x` had made the calls `B`, and its window was open -/
def Sent (kn : Nat → Bool) (Poss : Nat → List Call → Prop) (C : Town) (q x : Nat) (B : List Call) (w : Nat) (C' : Town) : Prop :=
  ∃ I1 O1 C1 i o C2 I2 O2 Y, MSteps kn Poss C I1 O1 C1 ∧ MStep kn Poss C1 q i o C2 ∧ MSteps kn Poss C2 I2 O2 C' ∧ q ≠ x ∧ C1 x = some (.known Y) ∧ Y.box = .open_ ∧ Y.A = B ∧ C2 x = some (.known (Y.gets q w))
theorem Sent.ne {B : List Call} {w : Nat} (h : Sent kn Poss C q x B w C') : q ≠ x := by obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, n, _⟩ := h; exact n
theorem Sent.snoc {C1 C2 : Town} {B : List Call} {w q' : Nat} (h : Sent kn Poss C q x B w C1) (g : MStep kn Poss C1 q' i o C2) : Sent kn Poss C q x B w C2 := by
  obtain ⟨I1, O1, D1, i, o, D2, I2, O2, Y, a, b, c, r⟩ := h
  exact ⟨I1, O1, D1, i, o, D2, _, _, Y, a, b, c.snoc g, r⟩
/-- **All that the program `X` with the number `x` was told is true**: after the calls `B` a function has answered with a message; then it was sent to `x` in the meantime, by somebody who was allowed to, **by what `x` had said before**.  (Or it was `msg_wait`, and nothing has come.)  And the same for a message that is in its window -/
structure Honest (kn : Nat → Bool) (Poss : Nat → List Call → Prop) (C : Town) (x : Nat) (C' : Town) (X : Guest) : Prop where
  only : X.only = told X.A
  box : ∀ w, X.box = .full w → ¬ X.bars X.by_ ∧ Sent kn Poss C X.by_ x X.A w C'
  calls : ∀ B c, B ++ [c] <+: X.A → c.fn = .recv ∨ c.fn = .take ∨ c.fn = .wait → c.fn = .wait ∧ c.r = 2 ^ 32 - 1 ∨ ∃ q w, (told B = 16 ∨ told B = q) ∧ w % 2 ^ 32 = c.r ∧ Sent kn Poss C q x B w C'
theorem Honest.fresh {k : Nat} {w : Bool} : Honest kn Poss C x C' (fresh k w) := ⟨rfl, nofun, fun B c h => by
  have := h.length_le
  rw [List.length_append] at this
  exact absurd this (Nat.not_succ_le_zero _)⟩
/-- it has made one more call -/
theorem Honest.did {C1 C2 : Town} (h : Honest kn Poss C x C1 X) (g : MStep kn Poss C1 q i o C2) {c : Call} {X' : Guest} (a : X'.A = X.A ++ [c]) (b : X'.box = .shut) (on : X'.only = if c.fn = .only ∧ c.r = 0 then min c.a 16 else X.only)
    (m : c.fn = .recv ∨ c.fn = .take ∨ c.fn = .wait → c.fn = .wait ∧ c.r = 2 ^ 32 - 1 ∨ ∃ w, X.box = .full w ∧ w % 2 ^ 32 = c.r) : Honest kn Poss C x C2 X' where
  only := by rw [on, a, told_snoc, h.only]
  box w e := by rw [b] at e; cases e
  calls B d p f := by
    rw [a] at p
    rcases List.prefix_concat_iff.1 p with e | p
    · obtain ⟨e1, e2⟩ := List.append_inj' e rfl
      subst e1
      cases List.singleton_inj.1 e2
      refine (m f).imp id fun ⟨w, e, r⟩ => ?_
      obtain ⟨nb, s⟩ := h.box w e
      refine ⟨_, w, ?_, r, s.snoc g⟩
      rw [← h.only]
      exact Decidable.or_iff_not_imp_left.2 fun n => Decidable.byContradiction fun n' => nb ⟨n, n'⟩
    · exact (h.calls B d p f).imp id fun ⟨q, w, a, b, s⟩ => ⟨q, w, a, b, s.snoc g⟩
/-- it has the same calls as before, and the same window or a new one -/
theorem Honest.same {C1 C2 : Town} (h : Honest kn Poss C x C1 X) (g : MStep kn Poss C1 q i o C2) {X' : Guest} (a : X'.A = X.A) (on : X'.only = X.only) (b : X'.box = .open_ ∨ X'.box = X.box ∧ X'.by_ = X.by_) : Honest kn Poss C x C2 X' where
  only := by rw [on, a, h.only]
  box w e := by
    rcases b with b | ⟨b, b'⟩
    · rw [b] at e; cases e
    · rw [b] at e
      obtain ⟨nb, s⟩ := h.box w e
      unfold Guest.bars at nb ⊢
      rw [a, b', on]; exact ⟨nb, s.snoc g⟩
  calls B d p f := by rw [a] at p; exact (h.calls B d p f).imp id fun ⟨q, w, a, b, s⟩ => ⟨q, w, a, b, s.snoc g⟩
theorem Honest.step {C1 C2 : Town} {I O : List Nat} (S : MSteps kn Poss C I O C1) (h : ∀ X, C1 x = some (.known X) → Honest kn Poss C x C1 X) (g : MStep kn Poss C1 q i o C2) : ∀ X, C2 x = some (.known X) → Honest kn Poss C x C2 X := fun X' e => by
  have new : ∀ {z}, newcomer z = .known X' → Honest kn Poss C x C2 X' := fun {z} e => by
    cases z with
    | none => cases e
    | some j => cases e; exact .fresh
  by_cases qx : q = x
  · subst qx
    cases g with
    | @own V i o V' t s =>
      have g : MStep kn Poss C1 q i o (C1.set q V') := .own t s
      rw [set_same] at e
      subst e
      cases s with
      | stay => exact (h _ t).same g rfl rfl (.inr ⟨rfl, rfl⟩)
      | opens => exact (h _ t).same g rfl rfl (.inl rfl)
      | waits => exact (h _ t).same g rfl rfl (.inl rfl)
      | again => exact (h _ t).same g rfl rfl (.inl rfl)
      | looks => exact (h _ t).same g rfl rfl (.inr ⟨rfl, rfl⟩)
      | @hears X w b f _ _ _ =>
        refine (h _ t).did g (c := ⟨X.fn, 0, 0, w % 2 ^ 32⟩) rfl rfl (by rw [if_neg (fun h => by have h := h.1; rcases f with f | f <;> rw [f] at h <;> cases h)]; rfl) fun _ => .inr ⟨w, b, rfl⟩
      | @waited X w f b _ _ _ =>
        refine (h _ t).did g (c := ⟨.wait, X.n, 0, w % 2 ^ 32⟩) rfl rfl (by rw [if_neg (fun h => nomatch h.1)]; rfl) fun _ => ?_
        rcases b with b | ⟨_, rfl⟩
        · exact .inr ⟨w, b, rfl⟩
        · exact .inl ⟨rfl, (by decide : none_ % 2 ^ 32 = 2 ^ 32 - 1)⟩
      | @admits X c b _ _ => exact (h _ t).did g (c := ⟨.only, c, 0, 0⟩) rfl rfl rfl fun f => by rcases f with f | f | f <;> cases f
      | @admits_not X c b _ _ => exact (h _ t).did g (c := ⟨.only, c, 0, 4⟩) rfl rfl rfl fun f => by rcases f with f | f | f <;> cases f
      | wild l => rcases l with l | l <;> cases l
      | speaks _ l => rcases l with l | l <;> cases l
      | _ => exact (h _ t).did g (c := ⟨_, _, _, _⟩) rfl rfl (by rw [if_neg (fun h => nomatch h.1)]; rfl) fun f => by rcases f with f | f | f <;> cases f
    | @mail V V' y Z w t n ty b s nb =>
      have g := MStep.mail (kn := kn) t n ty b s nb
      rw [set_ne (Ne.symm n), set_same] at e
      cases s with
      | known => cases e; exact (h _ t).did g rfl rfl (by rw [if_neg (fun h => nomatch h.1)]; rfl) fun f => by rcases f with f | f | f <;> cases f
      | wild l => rcases l with l | l <;> cases l.symm.trans e
    | @birth V V' j Z t n l s =>
      have g := MStep.birth t n l s
      by_cases ej : q = j
      · subst ej; rw [t] at n; cases n
      rw [set_ne ej, set_same] at e
      cases s with
      | known => cases e; exact (h _ t).did g rfl rfl (by rw [if_neg (fun h => nomatch h.1)]; rfl) fun f => by rcases f with f | f | f <;> cases f
      | wild l => rcases l with l | l <;> cases l.symm.trans e
  · cases k : C1 x with
    | none =>
      cases g with
      | own => rw [set_ne (Ne.symm qx), k] at e; cases e
      | @mail V V' y Z w _ _ t =>
        by_cases ex : x = y
        · subst ex; rw [k] at t; cases t
        · rw [set_ne ex, set_ne (Ne.symm qx), k] at e; cases e
      | @birth V V' j Z _ _ _ s =>
        by_cases ex : x = j
        · subst ex; rw [set_same] at e
          have e := Option.some.inj e
          cases s with
          | known => exact new e
          | wild => exact new e
        · rw [set_ne ex, set_ne (Ne.symm qx), k] at e; cases e
    | some V => cases V with
      | wild =>
        cases g with
        | own => rw [set_ne (Ne.symm qx), k] at e; cases e
        | @mail V V' y Z w _ _ t =>
          by_cases ex : x = y
          · subst ex; rw [k] at t; cases t
          · rw [set_ne ex, set_ne (Ne.symm qx), k] at e; cases e
        | @birth V V' j Z _ no _ s =>
          by_cases ex : x = j
          · subst ex; rw [k] at no; cases no
          · rw [set_ne ex, set_ne (Ne.symm qx), k] at e; cases e
      | known Y =>
        rcases g.notices qx k with s | ⟨b, nb, w, s⟩
        · rw [s, k] at e; cases e
          exact (h _ k).same g rfl rfl (.inr ⟨rfl, rfl⟩)
        · rw [s] at e; cases e
          have H := h _ k
          exact ⟨H.only, fun w' e => by cases e; exact ⟨nb, _, _, _, _, _, _, [], [], Y, S, g, .nil, qx, k, b, rfl, s⟩, fun B d p f => (H.calls B d p f).imp id fun ⟨q, w, a, b, s⟩ => ⟨q, w, a, b, s.snoc g⟩⟩
/-- **What a program is told was sent by somebody who was allowed to send it**, whoever the others are and whatever they do, from its first moment on.  So if it has said that only `c` may send it messages, then what it gets is from `c`, until it says something else -/
theorem honest {C1 : Town} {I O : List Nat} (S : MSteps kn Poss C I O C1) (h : ∀ X, C x = some (.known X) → ∃ k w, X = fresh k w) : ∀ X, C1 x = some (.known X) → Honest kn Poss C x C1 X := by
  induction S with
  | nil => exact fun X e => by obtain ⟨k, w, rfl⟩ := h X e; exact .fresh
  | snoc S g ih => exact Honest.step S ih g
/-- three processes: two known programs, which may do anything, with the numbers 1 and 2, and a stranger with the number 3 -/
def trio : Town := fun x => if x = 1 then some (.known (fresh 1 false)) else if x = 2 then some (.known (fresh 2 false)) else if x = 3 then some .wild else none
/-- **Without it a stranger can be faster**: it uses the window that was meant for the process 2, whose message is refused.  So the hypothesis of `first_try` is needed -/
theorem beaten (kn : Nat → Bool) : ∃ C Y X, MSteps kn (fun _ _ => True) trio [] [] C ∧ C 1 = some (.known Y) ∧ Y.A = [⟨.wait, 5, 0, 13⟩] ∧ C 2 = some (.known X) ∧ X.A = [⟨.send, 1, 7, 5⟩] := by
  have s0 : MSteps kn (fun _ _ => True) trio [] [] trio := .nil
  have s1 := s0.snoc (.own (q := 1) (V := .known (fresh 1 false)) rfl (.waits (n := 5) rfl (by decide) fun _ _ => trivial))
  have s2 := s1.snoc (.mail (q := 3) (x := 1) (w := 13) (V := .wild) rfl (by decide) rfl rfl (.wild (.inr rfl) (by decide)))
  have s3 := s2.snoc (.own (q := 2) (V := .known (fresh 2 false)) rfl (.sends_not (to := 1) (w := 7) (r := 5) rfl (.inr fun Y e => by cases e; exact .inl nofun) (by decide) nofun (by decide) trivial))
  have s4 := s3.snoc (.own (q := 1) rfl (.waited (w := 13) rfl (.inl rfl) (by decide) nofun trivial))
  exact ⟨_, _, _, s4, rfl, rfl, rfl, rfl⟩
/-- **With it the process 2 is heard**: the process 1 says that only 2 may send it messages, and waits; 2 sends, once, and 1 has the message -/
theorem met (kn : Nat → Bool) : ∃ C Y X, MSteps kn (fun _ _ => True) trio [] [] C ∧ C 1 = some (.known Y) ∧ Y.A = [⟨.only, 2, 0, 0⟩, ⟨.wait, 5, 0, 7⟩] ∧ Y.only = 2 ∧ C 2 = some (.known X) ∧ X.A = [⟨.send, 1, 7, 0⟩] := by
  have s0 : MSteps kn (fun _ _ => True) trio [] [] trio := .nil
  have s1 := s0.snoc (.own (q := 1) (V := .known (fresh 1 false)) rfl (.admits (c := 2) rfl (by decide) trivial))
  have s2 := s1.snoc (.own (q := 1) rfl (.waits (n := 5) rfl (by decide) fun _ _ => trivial))
  have s3 := s2.snoc (.own (q := 1) rfl (.looks rfl nofun (by decide)))
  have s4 := s3.snoc (.mail (q := 2) (x := 1) (w := 7) (V := .known (fresh 2 false)) rfl (by decide) rfl rfl (.known rfl (by decide) trivial) fun h => h.2 rfl)
  have s5 := s4.snoc (.own (q := 1) rfl (.waited (w := 7) rfl (.inl rfl) (by decide) nofun trivial))
  exact ⟨_, _, _, s5, rfl, rfl, rfl, rfl, rfl⟩
/-- **... and if it never sends, `msg_wait` ends all the same**, and says that nothing has come -/
theorem given_up (kn : Nat → Bool) : ∃ C Y, MSteps kn (fun _ _ => True) trio [] [] C ∧ C 1 = some (.known Y) ∧ Y.A = [⟨.only, 2, 0, 0⟩, ⟨.wait, 1, 0, 4294967295⟩] := by
  have s0 : MSteps kn (fun _ _ => True) trio [] [] trio := .nil
  have s1 := s0.snoc (.own (q := 1) (V := .known (fresh 1 false)) rfl (.admits (c := 2) rfl (by decide) trivial))
  have s2 := s1.snoc (.own (q := 1) rfl (.waits (n := 1) rfl (by decide) fun _ _ => trivial))
  have s3 := s2.snoc (.own (q := 1) rfl (.looks rfl nofun (by decide)))
  have s4 := s3.snoc (.own (q := 1) rfl (.waited (w := none_) rfl (.inr ⟨rfl, rfl⟩) (by decide) (fun _ => rfl) trivial))
  exact ⟨_, _, s4, rfl, rfl⟩
end
end Many.Mixed
#print axioms Many.Mixed.MStep.spared
#print axioms Many.Mixed.MStep.heard
#print axioms Many.Mixed.Only.first_try
#print axioms Many.Mixed.MStep.patient
#print axioms Many.Mixed.honest
#print axioms Many.Mixed.gives_up
#print axioms Many.Mixed.beaten
#print axioms Many.Mixed.met
#print axioms Many.Mixed.Matches.acts
#print axioms Many.Mixed.Matches.noted
#print axioms Many.Mixed.Good.known
#print axioms Many.Mixed.Matches.named
#print axioms Many.Mixed.first_starts
