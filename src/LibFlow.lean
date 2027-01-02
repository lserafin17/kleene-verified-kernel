-- SPDX-License-Identifier: Apache-2.0
/-
  Compiled programs with the library of `Library.lean` get on: the machine of calls, for fair runs.

  `Library.lean` says what any number of such programs can do together, call by call, and leaves open whose turn it is and who sleeps; `Fair.lean` says what a run of the machine with processes is like on which nobody is forgotten, instruction by instruction.  Here both come together.  For each process there is one more number, its **lag**: how many calls of the kernel it still makes before the next one is a call of its compiled code: for its two pages (2, then 1), or for sleep, when a message has come after it has looked (1).  Then each step of a fair run is one of the machine of calls (`LStep`), and each call of the kernel by a process whose window is closed either is the next call of its program or makes its lag smaller.  So proofs that programs get on never see an instruction either.

    Part 1  the lag of a process (`Lag`), and all processes at one moment of a run (`Fits`)
    Part 2  steps of the machine of calls with lags (`LStep`)
    Part 3  every step of a fair run is one of them (`Fits.step`): pages are given, a process is started if there is a number, and whoever gets a message is awake and will look at it
    Part 4  the rule (`Fair.crew`): if, as long as the goal isn't reached, there is always one process whose next call brings all nearer, and nobody else can undo that, the goal is reached, after at most `16 c (K + 1)` turns

  Nothing here is about `con_get`: the programs don't call it (`NoGet`).  A program that does may sleep for ever.
  Main theorems: Fits.step, Fair.crew.
-/
import Goes
import Flow
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option autoImplicit false
set_option linter.deprecated false
namespace Many.Library
open Machine (Word Reg Flags St Op Env rdN wrN may exec)
open MIR.Calls.Paging.Process.Trap (Io)
open MIR.Calls.Paging.Process.Trap.Entry.Port (onWire)
open Solo (View Code)
open Solo.Hosted (codeL codeL_next codeL_in Ways Near Returned backTo dat top mainA exec_any read_wire written_wire)
open Solo.Parrot (base read written read_app written_app)
open OneCpu (W wd)
open Many.Piped (M sk Dressed Loop AskP word Rich Rts P1 P2 nb On ip2 arg_W page_is back0 rts_back rts_page at_reg ext_wd word_got granted)

/-! ## Part 1. Lags -/
/-- the places of a process that waits for a message, between its look at the word and its question for sleep: it has seen that nothing has come -/
def Stale (v : View) : Prop := v.ip = W (base + 3705) ∧ v.st.g 0 = W none_ ∨ v.ip = W (base + 3709) ∧ Machine.Cond.e.holds v.st.fl = true ∨ v.ip = W (base + 3712) ∨ v.ip = W (base + 3717) ∧ v.st.g 0 = 10
/-- the places from there to its next look -/
def Fresh (v : View) : Prop := v.ip = W (base + 3719) ∨ v.ip = W (base + 3702)
theorem Place.split {v : View} (h : Place v) : Stale v ∨ Fresh v := by
  rcases h with h | h | h | h | h | h
  · exact .inr (.inr h)
  · exact .inl (.inl h)
  · exact .inl (.inr (.inl h))
  · exact .inl (.inr (.inr (.inl h)))
  · exact .inl (.inr (.inr (.inr h)))
  · exact .inr (.inl h)
theorem Stale.place {v : View} (h : Stale v) : Place v := by
  rcases h with h | h | h | h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr (.inl h)))
  · exact .inr (.inr (.inr (.inr (.inl h))))
theorem Fresh.place {v : View} (h : Fresh v) : Place v := h.elim (fun h => .inr (.inr (.inr (.inr (.inr h))))) .inl
/-- how many frames of memory a process has at most when it begins: the first one 65, with the image, the others 5 -/
def cap (X : Actor) : Nat := if X.whole then 65 else 5
section
variable {K : Nat} {p : Nat → Prog} {S0 : View}
/-- what is always true of a process that waits for a message -/
structure Hears (p : Nat → Prog) (S0 : View) (T : Task) (X : Actor) : Prop where
  rts : Rts T.v (P2 (org S0 X))
  z : ∃ z, (p X.k).B X.A (z, W Fn.recv.adr) ∧ may (p X.k).rd 8 (z.g Machine.rsp) = true ∧ Near T.v.st z
  g5 : T.v.st.g 5 = W M
/-- **The lag of a process**: how many calls of the kernel it makes before the next one is a call of its compiled code, as long as its window is closed.  `up`: it is awake; `note`: the kernel has noted that something has happened; `held`: its frames.  As in `Life`:
    * `mail`, `data`: it still has to ask for two pages, or for one;
    * `run`: it is on its way to its next call;
    * `open_`: it waits.  If it sleeps, it does that at the place where it has asked to;
    * `late`: a message has come after it has looked; then the kernel has noted that, and it won't sleep;
    * `soon`: a message has come, and it is about to look -/
inductive Lag (p : Nat → Prog) (S0 : View) (T : Task) (X : Actor) (up note : Prop) (held : Nat) : Nat → Prop
  | mail : T.len = 0 → X.A = [] → X.box = .shut → Rts T.v (org S0 X) → On (p X.k).l (AskP 3584 M fun _ => True) T.v → up → held ≤ cap X → Lag p S0 T X up note held 2
  | data : T.len = 0 → X.A = [] → X.box = .shut → Rts T.v (P1 (org S0 X)) → On (p X.k).l (AskP 3606 dat fun _ => True) T.v → up → held ≤ cap X + 1 → Lag p S0 T X up note held 1
  | run : T.len = 0 → X.box = .shut → Rts T.v (P2 (org S0 X)) → On (p X.k).l (AtCall (p X.k).rd (p X.k).B X.A) T.v → up → held ≤ cap X + 2 → Lag p S0 T X up note held 0
  | open_ : X.box = .open_ → Hears p S0 T X → Mail T .open_ → Stale T.v ∨ Fresh T.v → (¬ up → T.v.ip = W (base + 3719)) → held ≤ cap X + 2 → Lag p S0 T X up note held 0
  | late {w} : X.box = .full w → Hears p S0 T X → Mail T (.full w) → Stale T.v → up → note → held ≤ cap X + 2 → Lag p S0 T X up note held 1
  | soon {w} : X.box = .full w → Hears p S0 T X → Mail T (.full w) → Fresh T.v → up → held ≤ cap X + 2 → Lag p S0 T X up note held 0
/-- what stays the same of a process, whatever it does: its program, and that it is the first one if it has the whole image -/
structure Body (K : Nat) (p : Nat → Prog) (q0 x : Nat) (T : Task) (X : Actor) : Prop where
  k : X.k < K
  all : T.only = 16
  own : shelf K X 0 = some X.k
  codes : Codes K p X T.v
  first : X.whole = true → x = q0
/-- **The processes at one moment of a run are as the calls `C` say, with the lags `n`** -/
def Fits (K : Nat) (p : Nat → Prog) (S0 : View) (q0 : Nat) (a : Moment) (C : Crew) (n : Nat → Nat) : Prop := ∀ x, (a.net x = none ∧ C x = none) ∨ ∃ T X, a.net x = some T ∧ C x = some X ∧ Body K p q0 x T X ∧ Lag p S0 T X (a.up x) (a.note x) (a.held x) (n x)
def upd (n : Nat → Nat) (q m : Nat) : Nat → Nat := fun x => if x = q then m else n x
section
variable {n : Nat → Nat} {q x m : Nat} {C : Crew} {X : Actor}
theorem upd_same : upd n q m q = m := if_pos rfl
theorem upd_ne (h : x ≠ q) : upd n q m x = n x := if_neg h
theorem upd_id (h : n q = m) : upd n q m = n := funext fun x => by unfold upd; split; (rename_i e; rw [e, h]); rfl
theorem set_id (h : C q = some X) : C.set q (some X) = C := funext fun x => by unfold Crew.set; split; (rename_i e; rw [e, h]); rfl
end
section
variable {T : Task} {X : Actor} {u nt u' nt' : Prop} {h h' m : Nat}
theorem Lag.life (L : Lag p S0 T X u nt h m) : Life p S0 T X := by
  cases L with
  | mail a b c d e => exact .mail a b c d e
  | data a b c d e => exact .data a b c d e
  | run a b c d => exact .run a b c d
  | open_ b H w p => obtain ⟨R, ⟨z, a, m, N⟩, g⟩ := H; exact .waits R a m N g (p.elim Stale.place Fresh.place) (b ▸ w)
  | late b H w p => obtain ⟨R, ⟨z, a, m, N⟩, g⟩ := H; exact .waits R a m N g p.place (b ▸ w)
  | soon b H w p => obtain ⟨R, ⟨z, a, m, N⟩, g⟩ := H; exact .waits R a m N g p.place (b ▸ w)
theorem Lag.still (L : Lag p S0 T X u nt h m) (hu : u → u') (hn : nt → nt') (hh : h' ≤ h) : Lag p S0 T X u' nt' h' m := by
  cases L with
  | mail a b c d e f g => exact .mail a b c d e (hu f) (by omega)
  | data a b c d e f g => exact .data a b c d e (hu f) (by omega)
  | run a b c d f g => exact .run a b c d (hu f) (by omega)
  | open_ b H w p f g => exact .open_ b H w p (fun n => f fun k => n (hu k)) (by omega)
  | late b H w p f f' g => exact .late b H w p (hu f) (hn f') (by omega)
  | soon b H w p f g => exact .soon b H w p (hu f) (by omega)
theorem Lag.few (L : Lag p S0 T X u nt h m) : h ≤ cap X + 2 ∧ m ≤ 2 := by cases L <;> exact ⟨by omega, by decide⟩
/-- **whoever isn't waiting is awake** -/
theorem Lag.awake (L : Lag p S0 T X u nt h m) (b : X.box ≠ .open_) : u ∧ T.len = 0 := by
  cases L with
  | mail a _ _ _ _ u => exact ⟨u, a⟩
  | data a _ _ _ _ u => exact ⟨u, a⟩
  | run a _ _ _ u => exact ⟨u, a⟩
  | open_ e => exact absurd e b
  | late _ _ w _ u => exact ⟨u, w.1⟩
  | soon _ _ w _ u => exact ⟨u, w.1⟩
end
section
variable {a : Moment} {C : Crew} {n : Nat → Nat} {q0 q : Nat} {T : Task} {X : Actor}
theorem Body.good {u nt : Prop} {h m : Nat} (B : Body K p q0 q T X) (L : Lag p S0 T X u nt h m) : Good K p S0 T X := ⟨B.k, B.all, B.own, B.codes, L.life⟩
theorem Fits.matches_ (F : Fits K p S0 q0 a C n) : Matches K p S0 a.net C := fun x => (F x).imp id fun ⟨T, X, t, c, B, L⟩ => ⟨T, X, t, c, B.good L⟩
theorem Fits.at_ (F : Fits K p S0 q0 a C n) (t : a.net q = some T) : ∃ X, C q = some X ∧ Body K p q0 q T X ∧ Lag p S0 T X (a.up q) (a.note q) (a.held q) (n q) := by
  rcases F q with ⟨h, _⟩ | ⟨T', X, t', c, B, L⟩
  · rw [h] at t; cases t
  · cases t'.symm.trans t; exact ⟨X, c, B, L⟩
theorem Fits.of (F : Fits K p S0 q0 a C n) (c : C q = some X) : ∃ T, a.net q = some T ∧ Body K p q0 q T X ∧ Lag p S0 T X (a.up q) (a.note q) (a.held q) (n q) := by
  rcases F q with ⟨_, h⟩ | ⟨T, X', t, c', B, L⟩
  · rw [h] at c; cases c
  · cases c'.symm.trans c; exact ⟨T, t, B, L⟩
theorem Fits.none_ (F : Fits K p S0 q0 a C n) : a.net q = none ↔ C q = none := by
  rcases F q with ⟨h, h'⟩ | ⟨T, X', t, c', _⟩
  · rw [h, h']; exact ⟨fun _ => rfl, fun _ => rfl⟩
  · rw [t, c']; exact ⟨nofun, nofun⟩
end

/-! ## Part 2. Steps of the machine of calls with lags -/
/-- **What happens in the turn of the process `q`**, if it does `d` (`Deed` in `Fair.lean`), in words of the machine of calls (`CStep`): `o` is what is written.
    * `still`: an instruction, or an interrupt by a device, of which nothing can be seen;
    * `waits`: it waits for a message, and asks to sleep;
    * `less`: it has asked for a page, and got it, or to sleep, and hasn't slept, since a message has come: its lag is smaller;
    * `hears`: it looks at a message that has come, which is no call;
    * the others are the next call of its program, and its lag was 0.  A message that arrives finds the other one ready to look at it, perhaps after one question for sleep.  A new process is refused only if all 16 numbers are taken, or the page has no program -/
inductive LStep (K : Nat) (Poss : Nat → List Call → Prop) (C : Crew) (n : Nat → Nat) (q : Nat) : Deed → List Nat → Crew → (Nat → Nat) → Prop
  | still {d} : d ≠ .call → LStep K Poss C n q d [] C n
  | waits {X} : C q = some X → X.box = .open_ → LStep K Poss C n q .call [] C n
  | less {X m} : C q = some X → X.box ≠ .open_ → n q = m + 1 → LStep K Poss C n q .call [] C (upd n q m)
  | hears {X w} : C q = some X → X.box = .full w → w < 2 ^ 32 → n q = 0 → Poss X.k (X.A ++ [⟨.recv, 0, 0, w⟩]) → LStep K Poss C n q .op [] (C.set q (some (X.did ⟨.recv, 0, 0, w⟩))) n
  | put {X c} : C q = some X → X.box = .shut → n q = 0 → c < 2 ^ 32 → Poss X.k (X.A ++ [⟨.put, c, 0, 0⟩]) → LStep K Poss C n q .call [c % 256] (C.set q (some (X.did ⟨.put, c, 0, 0⟩))) n
  | opens {X} : C q = some X → X.box = .shut → n q = 0 → (∀ w, w < 2 ^ 32 → Poss X.k (X.A ++ [⟨.recv, 0, 0, w⟩])) → LStep K Poss C n q .call [] (C.set q (some { X with box := .open_ })) n
  | sends {X Y to w m} : C q = some X → X.box = .shut → n q = 0 → to ≠ q → C to = some Y → Y.box = .open_ → w < 2 ^ 32 → m ≤ 1 → Poss X.k (X.A ++ [⟨.send, to, w, 0⟩]) →
      LStep K Poss C n q .call [] ((C.set q (some (X.did ⟨.send, to, w, 0⟩))).set to (some { Y with box := .full w })) (upd n to m)
  | sends_not {X to w r} : C q = some X → X.box = .shut → n q = 0 → (to = q ∨ ∀ Y, C to = some Y → Y.box ≠ .open_) → w < 2 ^ 32 → r ≠ 0 → r < 100 → Poss X.k (X.A ++ [⟨.send, to, w, r⟩]) → LStep K Poss C n q .call [] (C.set q (some (X.did ⟨.send, to, w, r⟩))) n
  | starts {X y j i} : C q = some X → X.box = .shut → n q = 0 → shelf K X y = some j → C i = none → i < 16 → Poss X.k (X.A ++ [⟨.start, y, 0, i⟩]) →
      LStep K Poss C n q .call [] ((C.set q (some (X.did ⟨.start, y, 0, i⟩))).set i (some ⟨j, false, [], .shut⟩)) (upd n i 2)
  | starts_not {X y r} : C q = some X → X.box = .shut → n q = 0 → 16 ≤ r → r < 100 → (shelf K X y ≠ none → ∀ x, x < 16 → C x ≠ none) → Poss X.k (X.A ++ [⟨.start, y, 0, r⟩]) → LStep K Poss C n q .call [] (C.set q (some (X.did ⟨.start, y, 0, r⟩))) n
  | exits {X} : C q = some X → X.box = .shut → n q = 0 → Poss X.k (X.A ++ [⟨.exit, 0, 0, 0⟩]) → LStep K Poss C n q .call [] (C.set q none) n
/-- each of them is a step of the machine of calls -/
theorem LStep.plain {Poss : Nat → List Call → Prop} {C C' : Crew} {n n' : Nat → Nat} {q : Nat} {d : Deed} {o : List Nat} (g : LStep K Poss C n q d o C' n') : CStep K Poss C q [] o C' := by
  cases g with
  | still => exact .stay
  | waits => exact .stay
  | less => exact .stay
  | hears a b c _ d => exact .hears a b c d
  | put a b _ c d => exact .put a b c d
  | opens a b _ c => exact .opens a b c
  | sends a b _ c d e f _ g => exact .sends a b c d e f g
  | sends_not a b _ c d e f g => exact .sends_not a b c d e f g
  | starts a b _ c d e f => exact .starts a b c d e f
  | starts_not a b _ c d _ e => exact .starts_not a b c d e
  | exits a b _ c => exact .exits a b c

/-- it matters only which calls are possible -/
theorem LStep.imp {Poss Poss' : Nat → List Call → Prop} (h : ∀ {k A}, Poss k A → Poss' k A) {C C' : Crew} {n n' : Nat → Nat} {q : Nat} {d : Deed} {o : List Nat} (g : LStep K Poss C n q d o C' n') : LStep K Poss' C n q d o C' n' := by
  cases g with
  | still a => exact .still a
  | waits a b => exact .waits a b
  | less a b c => exact .less a b c
  | hears a b c d e => exact .hears a b c d (h e)
  | put a b c d e => exact .put a b c d (h e)
  | opens a b c d => exact .opens a b c fun w l => h (d w l)
  | sends a b c d e f g i j => exact .sends a b c d e f g i (h j)
  | sends_not a b c d e f g i => exact .sends_not a b c d e f g (h i)
  | starts a b c d e f g => exact .starts a b c d e f (h g)
  | starts_not a b c d e f g => exact .starts_not a b c d e f (h g)
  | exits a b c d => exact .exits a b c (h d)

/-! ## Part 3. Every step of a fair run -/
section
variable {a b : Moment} {C : Crew} {n : Nat → Nat} {q0 q : Nat} {T T' : Task} {X X' : Actor} {d : Deed}
/-- the others are as they were, but for waking up -/
def Rest (q : Nat) (a b : Moment) : Prop := ∀ x, x ≠ q → a.net x ≠ none → (a.up x → b.up x) ∧ (a.note x → b.note x) ∧ b.held x = a.held x
theorem rest_of (c : Change q a b d) : Rest q a b := fun x ne h => by
  cases c with
  | op _ _ _ _ h1 h2 => exact ⟨h1 x h, (h2 x h).1, (h2 x h).2⟩
  | device _ _ h1 h2 => exact ⟨h1 x h, (h2 x h).1, (h2 x h).2⟩
  | call _ _ _ _ _ M => exact ⟨(M.others x ne h).1, (M.others x ne h).2, M.held_others x ne h⟩
theorem Fits.own (F : Fits K p S0 q0 a C n) (R : Rest q a b) (e : b.net = a.net.put q (some T')) {m : Nat} (B : Body K p q0 q T' X') (L : Lag p S0 T' X' (b.up q) (b.note q) (b.held q) m) : Fits K p S0 q0 b (C.set q (some X')) (upd n q m) := fun x => by
  by_cases h : x = q
  · subst h; exact .inr ⟨T', X', by rw [e]; exact put_same, set_same, B, by rw [upd_same]; exact L⟩
  · rw [e, put_ne h, set_ne h, upd_ne h]
    refine (F x).imp id fun ⟨T, X, t, c, B, L⟩ => ⟨T, X, t, c, B, ?_⟩
    obtain ⟨u, v, w⟩ := R x h (by rw [t]; nofun)
    exact L.still u v (Nat.le_of_eq w)
/-- two processes have changed -/
theorem Fits.two (F : Fits K p S0 q0 a C n) (R : Rest q a b) {y : Nat} {T2 : Task} {X2 : Actor} (ne : y ≠ q) (e : b.net = (a.net.put q (some T')).put y (some T2)) {m : Nat} (B : Body K p q0 q T' X') (L : Lag p S0 T' X' (b.up q) (b.note q) (b.held q) (n q)) (B2 : Body K p q0 y T2 X2) (L2 : Lag p S0 T2 X2 (b.up y) (b.note y) (b.held y) m) :
    Fits K p S0 q0 b ((C.set q (some X')).set y (some X2)) (upd n y m) := fun x => by
  by_cases h : x = y
  · subst h; exact .inr ⟨T2, X2, by rw [e]; exact put_same, set_same, B2, by rw [upd_same]; exact L2⟩
  rw [e, put_ne h, set_ne h, upd_ne h]
  by_cases h' : x = q
  · subst h'; exact .inr ⟨T', X', put_same, set_same, B, L⟩
  · rw [put_ne h', set_ne h']
    refine (F x).imp id fun ⟨T, X, t, c, B, L⟩ => ⟨T, X, t, c, B, ?_⟩
    obtain ⟨u, v, w⟩ := R x h' (by rw [t]; nofun)
    exact L.still u v (Nat.le_of_eq w)
theorem Fits.gone (F : Fits K p S0 q0 a C n) (R : Rest q a b) (e : b.net = a.net.put q none) : Fits K p S0 q0 b (C.set q none) n := fun x => by
  by_cases h : x = q
  · subst h; exact .inl ⟨by rw [e]; exact put_same, set_same⟩
  · rw [e, put_ne h, set_ne h]
    refine (F x).imp id fun ⟨T, X, t, c, B, L⟩ => ⟨T, X, t, c, B, ?_⟩
    obtain ⟨u, v, w⟩ := R x h (by rw [t]; nofun)
    exact L.still u v (Nat.le_of_eq w)
/-- the bytes of a program stay, if what is below the page for data does -/
theorem Body.keep (Y : Ready K p) (B : Body K p q0 q T X) {v : View} {i j : Nat} (h : ∀ a : Word, a.toNat / 4096 < 1040 → v.ex a = T.v.ex a ∧ v.st.mem a = T.v.st.mem a) : Body K p q0 q ⟨v, i, j, T.only⟩ X := ⟨B.k, B.all, B.own, Codes.keep Y (fun y j => shelf_k B.k) B.codes h, B.first⟩
theorem Body.code (B : Body K p q0 q T X) : Code T.v base (p X.k).l := B.codes 0 X.k B.own
theorem Body.did_ (B : Body K p q0 q T X) {c : Call} : Body K p q0 q T (X.did c) := ⟨B.k, B.all, B.own, B.codes, B.first⟩
/-- an instruction of a process between its look and its question for sleep -/
theorem Stale.op {l : List Nat} (D : Dressed head tail l) (Cd : Code T.v base l) (H : Hears p S0 T X) (h : Stale T.v) (nc : ¬ T.v.calls) {e : List Io} {v' : View} (g : Solo.Step T.v e v') :
    e = [] ∧ v'.ex = T.v.ex ∧ v'.st.mem = T.v.st.mem ∧ Stale v' ∧ ∀ {i j w_}, Hears p S0 ⟨v', i, j, w_⟩ X := by
  obtain ⟨R, ⟨z, b, m, N⟩, g5⟩ := H
  rcases h with ⟨ip, g0⟩ | ⟨ip, f⟩ | ip | ⟨ip, g0⟩
  · obtain ⟨rfl, any, st, ip', x', rfl⟩ := g.known (codeL_next Cd (by rw [ip]; exact cl D 28 rfl)); cases x'
    exact ⟨rfl, rfl, rfl, .inr (.inl ⟨rfl, by
      show ((T.v.st.g 0).setWidth 64 == (W none_).setWidth 64) = true
      rw [g0]; exact beq_self_eq_true _⟩), fun {i j w_} => ⟨R, ⟨z, b, m, ⟨N.sp, N.g, N.mem⟩⟩, g5⟩⟩
  · obtain ⟨rfl, any, st, ip', x', rfl⟩ := g.known (codeL_next Cd (by rw [ip]; exact cl D 29 rfl)); cases x'
    exact ⟨rfl, rfl, rfl, .inr (.inr (.inl (if_pos f))), fun {i j w_} => ⟨R, ⟨z, b, m, N⟩, g5⟩⟩
  · obtain ⟨rfl, any, st, ip', x', rfl⟩ := g.known (codeL_next Cd (by rw [ip]; exact cl D 31 rfl)); cases x'
    exact ⟨rfl, rfl, rfl, .inr (.inr (.inr ⟨rfl, rfl⟩)), fun {i j w_} => ⟨R, ⟨z, b, m, Solo.Hosted.Near.set N 0 _ (by decide)⟩, g5⟩⟩
  · exact absurd (D.calls Cd ip (by decide +kernel) (by decide +kernel)) nc
/-- it asks to sleep -/
theorem Stale.call {l : List Nat} (D : Dressed head tail l) {v : View} (Cd : Code v base l) (h : Stale v) (cs : v.calls) : v.ip = W (base + 3717) ∧ v.st.g 0 = 10 := by
  have no : ∀ {k n : Nat} {o : Op}, v.ip = W (base + k) → codeL l (W (base + k)) = some (o, W (base + n)) → False := fun ip c => by
    have := codeL_next Cd (by rw [ip]; exact c); rw [View.calls_next cs] at this; cases this
  rcases h with ⟨ip, _⟩ | ⟨ip, _⟩ | ip | h
  · exact (no ip (cl D 28 rfl)).elim
  · exact (no ip (cl D 29 rfl)).elim
  · exact (no ip (cl D 31 rfl)).elim
  · exact h
theorem Fresh.no_call {l : List Nat} (D : Dressed head tail l) {v : View} (Cd : Code v base l) (h : Fresh v) : ¬ v.calls := fun cs => by
  rcases h with ip | ip
  · have := codeL_next Cd (by rw [ip]; exact cl D 32 rfl); rw [View.calls_next cs] at this; cases this
  · have := codeL_next Cd (by rw [ip]; exact cl D 27 rfl); rw [View.calls_next cs] at this; cases this
/-- an instruction on the way to its next look, or that look -/
theorem Fresh.op {l : List Nat} (D : Dressed head tail l) (H : Able l (p X.k).rd (p X.k).wr (p X.k).B) (Cd : Code T.v base l) (h : Fresh T.v) (Hr : Hears p S0 T X) {e : List Io} {v' : View} (g : Solo.Step T.v e v') :
    e = [] ∧ v'.ex = T.v.ex ∧ v'.st.mem = T.v.st.mem ∧ (∀ {i j w_}, Hears p S0 ⟨v', i, j, w_⟩ X) ∧ (v'.ip = W (base + 3702) ∨
      (word T.v.st.mem = none_ → Stale v') ∧ ∀ w, word T.v.st.mem = w → w < 2 ^ 32 → On l (AtCall (p X.k).rd (p X.k).B (X.A ++ [⟨.recv, 0, 0, w⟩])) v') := by
  obtain ⟨R, ⟨z, b, m, N⟩, g5⟩ := Hr
  rcases h with ip | ip
  · obtain ⟨rfl, any, st, ip', x', rfl⟩ := g.known (codeL_next Cd (by rw [ip]; exact cl D 32 rfl)); cases x'
    exact ⟨rfl, rfl, rfl, fun {i j w_} => ⟨R, ⟨z, b, m, N⟩, g5⟩, .inl rfl⟩
  · obtain ⟨rfl, any, st, ip', x', rfl⟩ := g.known (codeL_next Cd (by rw [ip]; exact cl D 27 rfl))
    have ri := rich H R
    have lk : exec ⟨T.v.rd, T.v.wr, any⟩ (W (base + 3705)) (.load .q false 0 ⟨some 5, none, 0⟩) T.v.st = some (T.v.st.put 0 (Machine.extend false (BitVec.ofNat (8 * 8) (rdN T.v.st.mem 8 (W M)))), W (base + 3705)) := by
      show (if may T.v.rd 8 ((⟨some 5, none, 0⟩ : Machine.Addr).at T.v.st) = true then some (T.v.st.put 0 (Machine.extend false (BitVec.ofNat (8 * 8) (rdN T.v.st.mem 8 ((⟨some 5, none, 0⟩ : Machine.Addr).at T.v.st)))), W (base + 3705)) else none) = _
      rw [at_reg g5, if_pos (ri.may_ (a := M) (by decide)).1]
    cases lk.symm.trans x'
    exact ⟨rfl, rfl, rfl, fun {i j w_} => ⟨R, ⟨z, b, m, Solo.Hosted.Near.set N 0 _ (by decide)⟩, g5⟩, .inr ⟨fun wo => .inl ⟨rfl, ext_wd wo⟩, fun w wo lt => after_recv D H ri m N b wo lt⟩⟩
/-- no process ever calls `con_get` -/
def NoGet (K : Nat) (p : Nat → Prog) : Prop := ∀ {k A r}, k < K → ¬ Poss p k (A ++ [⟨.get, 0, 0, r⟩])
theorem nb_base : ∃ x : Word, x.toNat < 2 ^ 47 ∧ x.toNat / 2097152 = 2 ∧ x.toNat / 4096 = 1024 := ⟨W base, by decide, by decide, by decide⟩
/-- at a system call it is there -/
theorem AtCall.calls {l : List Nat} (D : Dressed head tail l) {v : View} (Cd : Code v base l) {rd : Word → Bool} {B : List Call → St × Word → Prop} {A : List Call} (h : AtCall rd B A (v.st, v.ip)) : v.calls := by
  obtain ⟨z, f, _, _, _, h⟩ := h
  cases f with
  | get => rcases h with ⟨ip, _⟩ | ⟨ip, _⟩ <;> exact D.calls Cd ip (by decide +kernel) (by decide +kernel)
  | hear => rcases h with ⟨ip, _⟩ | ⟨ip, _⟩ <;> exact D.calls Cd ip (by decide +kernel) (by decide +kernel)
  | _ => exact D.calls Cd h.1 (by decide +kernel) (by decide +kernel)
/-- the page with its program can be read, and so can those with the programs for others -/
theorem org_page (Ro : Roomy S0) {X : Actor} {y j : Nat} (le : K ≤ 16) (s : shelf K X y = some j) {a : Word} (h : a.toNat / 4096 = 1024 + y) : (org S0 X).rd a = true := by
  have y16 := shelf_lt le s
  have hb : base = 4194304 := rfl
  unfold org
  by_cases w : X.whole = true
  · rw [if_pos w]; exact Ro.image a (by omega) (by omega)
  · rw [if_neg w]
    unfold shelf at s
    rw [if_neg w] at s
    split at s
    · exact decide_eq_true (by omega)
    · cases s
theorem wheres : (W M).toNat = 4325376 ∧ (W dat).toNat = 4259840 ∧ (W base).toNat = 4194304 := by decide
/-- **Every step of a fair run is one of the machine of calls with lags**, and what is written is what has gone over the wire -/
theorem Fits.step (Y : Ready K p) (Ro : Roomy S0) (ng : NoGet K p) (F : Fits K p S0 q0 a C n) (c : Change q a b d) :
    ∃ o C' n', LStep K (Poss p) C n q d o C' n' ∧ Fits K p S0 q0 b C' n' ∧ read b.wire = read a.wire ∧ written b.wire = written a.wire ++ o := by
  have R := rest_of c
  have hM : M = 4325376 := rfl
  have hd : dat = 4259840 := rfl
  have hb : base = 4194304 := rfl
  obtain ⟨wM, wd_, wb⟩ := wheres
  cases c with
  | device u e h1 h2 w =>
    refine ⟨[], C, n, .still nofun, fun x => ?_, by rw [w], by rw [w, List.append_nil]⟩
    rw [e]
    refine (F x).imp id fun ⟨T, X, t, c, B, L⟩ => ⟨T, X, t, c, B, ?_⟩
    have h : a.net x ≠ none := by rw [t]; nofun
    exact L.still (h1 x h) (h2 x h).1 (Nat.le_of_eq (h2 x h).2)
  | @op T u t nc g h1 h2 w =>
    obtain ⟨X, c, B, L⟩ := F.at_ t
    have D := Y.dressed B.k
    have H := Y.able B.k
    have C0 := B.code
    have hq : a.net q ≠ none := by rw [t]; nofun
    have u' := h1 q hq u
    have hh := (h2 q hq).2
    have wi : read b.wire = read a.wire ∧ written b.wire = written a.wire ++ [] := by rw [w, List.append_nil]; exact ⟨rfl, rfl⟩
    generalize hm : n q = m at L
    have quiet : ∀ {T' : Task}, b.net = a.net.put q (some T') → Body K p q0 q T' X → Lag p S0 T' X (b.up q) (b.note q) (b.held q) m → ∃ o C' n', LStep K (Poss p) C n q .op o C' n' ∧ Fits K p S0 q0 b C' n' ∧ read b.wire = read a.wire ∧ written b.wire = written a.wire ++ o := fun e B L =>
      ⟨[], C, n, .still nofun, by have := F.own R e B L; rwa [set_id c, upd_id hm] at this, wi⟩
    have go_ : ∀ {st : St} {ip : Word}, (Rts T.v (org S0 X) ∨ Rts T.v (P1 (org S0 X)) ∨ Rts T.v (P2 (org S0 X))) → (∀ a, T.v.wr a = false → st.mem a = T.v.st.mem a) → Body K p q0 q { T with v := { T.v with st := st, ip := ip } } X :=
      fun R k => B.keep Y fun a l => ⟨rfl, k a (shelf_ro Ro.ro R l)⟩
    cases L with
    | mail z A0 bx Rt w' _ l =>
      rcases way_op t C0 w' g with h | ⟨_, st, ip, e, k, w2⟩
      · exact absurd (D.calls C0 h.1 (by decide +kernel) (by decide +kernel)) nc
      · exact quiet e (go_ (.inl Rt) k) (.mail z A0 bx Rt w2 u' (by omega))
    | data z A0 bx Rt w' _ l =>
      rcases way_op t C0 w' g with h | ⟨_, st, ip, e, k, w2⟩
      · exact absurd (D.calls C0 h.1 (by decide +kernel) (by decide +kernel)) nc
      · exact quiet e (go_ (.inr (.inl Rt)) k) (.data z A0 bx Rt w2 u' (by omega))
    | run z bx Rt w' _ l =>
      rcases way_op t C0 w' g with h | ⟨_, st, ip, e, k, w2⟩
      · exact absurd (AtCall.calls D C0 h) nc
      · exact quiet e (go_ (.inr (.inr Rt)) k) (.run z bx Rt w2 u' (by omega))
    | open_ bx Hr ml p _ l =>
      obtain ⟨v', g', e⟩ := g.own_op t nc
      rcases p with p | p
      · obtain ⟨_, ex, me, p', H'⟩ := Stale.op D C0 Hr p nc g'
        exact quiet e (B.keep Y fun a _ => ⟨congrFun ex a, congrFun me a⟩) (.open_ bx H' ⟨ml.1, ml.2.1, by rw [me]; exact ml.2.2⟩ (.inl p') (fun n => absurd u' n) (by omega))
      · obtain ⟨_, ex, me, H', p'⟩ := Fresh.op D H C0 p Hr g'
        exact quiet e (B.keep Y fun a _ => ⟨congrFun ex a, congrFun me a⟩) (.open_ bx H' ⟨ml.1, ml.2.1, by rw [me]; exact ml.2.2⟩ (p'.elim (fun h => .inr (.inr h)) fun h => .inl (h.1 ml.2.2)) (fun n => absurd u' n) (by omega))
    | late bx Hr ml p _ nt l =>
      obtain ⟨v', g', e⟩ := g.own_op t nc
      obtain ⟨_, ex, me, p', H'⟩ := Stale.op D C0 Hr p nc g'
      exact quiet e (B.keep Y fun a _ => ⟨congrFun ex a, congrFun me a⟩) (.late bx H' ⟨ml.1, by rw [me]; exact ml.2.1, ml.2.2⟩ p' u' ((h2 q hq).1 nt) (by omega))
    | @soon w0 bx Hr ml pl _ l =>
      obtain ⟨v', g', e⟩ := g.own_op t nc
      obtain ⟨_, ex, me, H', p'⟩ := Fresh.op D H C0 pl Hr g'
      have B' : Body K p q0 q { T with v := v' } X := B.keep Y fun a _ => ⟨congrFun ex a, congrFun me a⟩
      rcases p' with p' | ⟨_, p'⟩
      · exact quiet e B' (.soon bx H' ⟨ml.1, by rw [me]; exact ml.2.1, ml.2.2⟩ (.inr p') u' (by omega))
      · have w2 := p' w0 ml.2.1 ml.2.2
        have := F.own R e (X' := X.did ⟨.recv, 0, 0, w0⟩) ⟨B'.k, B'.all, B'.own, B'.codes, B'.first⟩ (.run (held := b.held q) ml.1 rfl (H' (i := 0) (j := 0) (w_ := 16)).rts w2 u' (by show _ ≤ cap X + 2; omega))
        rw [upd_id hm] at this
        exact ⟨[], _, n, .hears c bx ml.2.2 hm (has_state w2), this, wi⟩
  | @call T e u t cs g w Mk =>
    obtain ⟨X, c, B, L⟩ := F.at_ t
    have D := Y.dressed B.k
    have H := Y.able B.k
    have C0 := B.code
    have hq : a.net q ≠ none := by rw [t]; nofun
    have wi : e = [] → read b.wire = read a.wire ∧ written b.wire = written a.wire ++ [] := fun e0 => by
      subst e0; rw [w]; exact ⟨congrArg read (List.append_nil _), (congrArg written (List.append_nil _)).trans (List.append_nil _).symm⟩
    generalize hm : n q = m at L
    have others : ∀ x, x ≠ q → a.net x ≠ none → X.whole = true → a.held x ≤ 12 := fun x ne h w => by
      rcases F x with ⟨h', _⟩ | ⟨T2, X2, t2, c2, B2, L2⟩
      · exact absurd h' h
      have := L2.few.1
      unfold cap at this
      rw [if_neg (fun w2 => ne ((B2.first w2).trans (B.first w).symm))] at this
      omega
    -- it may have a page more
    have room : ∀ {i}, i ≤ 1 → a.held q ≤ cap X + i → a.held q + 1 ≤ 12 ∨ a.held q + 1 ≤ 76 ∧ ∀ x, x ≠ q → a.net x ≠ none → a.held x ≤ 12 := fun {i} hi l => by
      unfold cap at l
      by_cases wh : X.whole = true
      · rw [if_pos wh] at l; exact .inr ⟨by omega, fun x n h => others x n h wh⟩
      · rw [if_neg wh] at l; exact .inl (by omega)
    have here : (org S0 X).rd (W base) = true := org_page Ro Y.le B.own (by rw [wb])
    cases L with
    | mail z A0 bx Rt w' _ l =>
      have h := Piped.On.at_call C0 cs w'
      have g0 : T.v.st.g 0 = 1 := h.2.1
      have a5 : arg T.v 5 = M := arg_W h.2.2.1 (by decide)
      have up := (Mk.self (by rw [g0]; decide) (by rw [g0]; decide)).1
      obtain ⟨gr, hl⟩ := Mk.page g0 (by rw [a5]; decide) (by rw [show T.v.st.g 5 = W M from h.2.2.1, show T.v.rd = _ from Rt.1]; exact org_free Ro (.inl (by rw [wM])))
        ⟨W base, by rw [wb]; decide, by rw [wb, a5]; decide, by rw [show T.v.rd = _ from Rt.1]; exact here⟩ (room (Nat.zero_le _) l)
      obtain ⟨e0, ⟨_, e⟩ | ⟨r, r0, e⟩⟩ := g.call1 t cs g0
      · rw [page_is h (by decide)] at e
        have R2 : Rts ((T.v.back 0).page (M / 4096) true) (P1 (org S0 X)) := rts_page (rts_back Rt)
        have w2 : On (p X.k).l (AskP 3606 dat fun _ => True) ((T.v.back 0).page (M / 4096) true) := by
          show Ways _ _ _ _ (_, T.v.ip + 2)
          rw [ip2 h.1]
          exact (loops D).1.out rfl fun fl => (loops D).2.into (by decide) trivial
        have := F.own R e (B.keep Y (page_off (v := T.v.back 0) (by decide))) (.data z A0 bx R2 w2 up (by omega))
        rw [set_id c] at this
        exact ⟨[], C, _, .less c (by rw [bx]; nofun) hm, this, wi e0⟩
      · exact (granted gr r0 e).elim
    | data z A0 bx Rt w' _ l =>
      have h := Piped.On.at_call C0 cs w'
      have g0 : T.v.st.g 0 = 1 := h.2.1
      have a5 : arg T.v 5 = dat := arg_W h.2.2.1 (by decide)
      have up := (Mk.self (by rw [g0]; decide) (by rw [g0]; decide)).1
      have rd1 : ∀ y : Word, y.toNat / 4096 ≠ 1056 → T.v.rd y = (org S0 X).rd y := fun y h => by rw [show T.v.rd = _ from Rt.1]; exact if_neg h
      obtain ⟨gr, hl⟩ := Mk.page g0 (by rw [a5]; decide) (by rw [show T.v.st.g 5 = W dat from h.2.2.1, rd1 _ (by rw [wd_]; decide)]; exact org_free Ro (.inr (by rw [wd_]; decide)))
        ⟨W base, by rw [wb]; decide, by rw [wb, a5]; decide, by rw [rd1 _ (by rw [wb]; decide)]; exact here⟩ (room (Nat.le_refl _) l)
      obtain ⟨e0, ⟨_, e⟩ | ⟨r, r0, e⟩⟩ := g.call1 t cs g0
      · rw [page_is h (by decide)] at e
        have R2 : Rts ((T.v.back 0).page (dat / 4096) true) (P2 (org S0 X)) := rts_page (rts_back Rt)
        have w2 : On (p X.k).l (AtCall (p X.k).rd (p X.k).B X.A) ((T.v.back 0).page (dat / 4096) true) := by
          show Ways _ _ _ _ (_, T.v.ip + 2)
          rw [ip2 h.1, A0]
          exact (loops D).2.out rfl fun fl => begins D H (rich H R2) fun a e => if_pos e
        have := F.own R e (B.keep Y (page_off (v := T.v.back 0) (by decide))) (.run z bx R2 w2 up (by omega))
        rw [set_id c] at this
        exact ⟨[], C, _, .less c (by rw [bx]; nofun) hm, this, wi e0⟩
      · exact (granted gr r0 e).elim
    | open_ bx Hr ml p _ l =>
      have p := p.resolve_right fun p => Fresh.no_call D C0 p cs
      obtain ⟨ip, g0⟩ := Stale.call D C0 p cs
      obtain ⟨e0, r, _, e⟩ := g.call10 t cs g0
      have hl := Mk.held_self (by rw [g0]; decide)
      obtain ⟨Rt, ⟨y, b1, m8, N⟩, g5⟩ := Hr
      have := F.own R e ⟨B.k, B.all, B.own, B.codes, B.first⟩ (.open_ bx ⟨rts_back Rt, ⟨y, b1, m8, Solo.Hosted.Near.set N 0 r (by decide)⟩, g5⟩ ml (.inr (.inl (ip2 ip))) (fun _ => ip2 ip) (by omega))
      rw [set_id c, upd_id hm] at this
      exact ⟨[], C, n, .waits c bx, this, wi e0⟩
    | late bx Hr ml p _ nt l =>
      obtain ⟨ip, g0⟩ := Stale.call D C0 p cs
      obtain ⟨e0, r, _, e⟩ := g.call10 t cs g0
      have hl := Mk.held_self (by rw [g0]; decide)
      obtain ⟨Rt, ⟨y, b1, m8, N⟩, g5⟩ := Hr
      have := F.own R e ⟨B.k, B.all, B.own, B.codes, B.first⟩ (.soon bx ⟨rts_back Rt, ⟨y, b1, m8, Solo.Hosted.Near.set N 0 r (by decide)⟩, g5⟩ ml (.inl (ip2 ip)) (Mk.nap g0 nt) (by omega))
      rw [set_id c] at this
      exact ⟨[], C, _, .less c (by rw [bx]; nofun) hm, this, wi e0⟩
    | soon bx Hr ml p => exact absurd cs (Fresh.no_call D C0 p)
    | run z bx Rt w' _ l =>
      have ri := rich H Rt
      obtain ⟨y, f, b1, r8, Nr, h⟩ := Piped.On.at_call C0 cs w'
      have did : ∀ {v : View} {c0 : Call}, b.net = a.net.put q (some ⟨v, T.at_, T.len, T.only⟩) → Rts v (P2 (org S0 X)) → Code v base (p X.k).l → (∀ a, v.ex a = T.v.ex a ∧ v.st.mem a = T.v.st.mem a) → On (p X.k).l (AtCall (p X.k).rd (p X.k).B (X.A ++ [c0])) v → b.up q → b.held q ≤ a.held q → Fits K p S0 q0 b (C.set q (some (X.did c0))) n := fun {v c0} e Rt _ me w u hl => by
        have B' : Body K p q0 q ⟨v, T.at_, T.len, T.only⟩ X := B.keep Y fun a _ => me a
        have := F.own R e (X' := X.did c0) ⟨B'.k, B'.all, B'.own, B'.codes, B'.first⟩ (.run (held := b.held q) z rfl Rt w u (by show _ ≤ cap X + 2; omega))
        rwa [upd_id hm] at this
      cases f with
      | get =>
        obtain ⟨_, r'⟩ := returns y (W 0)
        exact absurd ⟨_, H.call .get b1 (r := 0) (Fn.zero _) r'⟩ (ng B.k)
      | put =>
        obtain ⟨ip, g0, g5⟩ := h
        dsimp only at Nr ip g0 g5
        obtain ⟨rfl, e⟩ := g.call7 t cs g0
        have up := (Mk.self (by rw [g0]; decide) (by rw [g0]; decide)).1
        have hl := Mk.held_self (by rw [g0]; decide)
        have w2 := after_put D H ri r8 Nr b1 ip
        refine ⟨_, _, n, .put c bx hm (low_lt (y.g 5)) (has_state w2), did e (rts_back Rt) C0 (fun _ => ⟨rfl, rfl⟩) w2 up hl, ?_, ?_⟩
        · rw [w, read_app, read_wire]; exact List.append_nil _
        · rw [w, written_app, written_wire]
          refine congrArg (written a.wire ++ ·) ?_
          show [(T.v.st.g 5).toNat % 256 % 256] = [low (y.g 5) % 256]
          rw [g5]; unfold low; congr 1; omega
      | recv =>
        obtain ⟨ip, g0, g5, g4, wo⟩ := h
        dsimp only at Nr ip g0 g5 g4 wo
        have a5 : arg T.v 5 = M := arg_W g5 (by decide)
        have a4 : arg T.v 4 = 1 := by unfold arg; rw [g4]; rfl
        obtain ⟨e0, e⟩ := g.call2 t cs g0 (by rw [a5]; decide) (by rw [a5]; decide) (by rw [a4]; decide)
        rw [a5, a4] at e
        have up := (Mk.self (by rw [g0]; decide) (by rw [g0]; decide)).1
        have hl := Mk.held_self (by rw [g0]; decide)
        have := F.own R (T' := ⟨T.v.back 0, M, 1, T.only⟩) (X' := { X with box := .open_ }) e ⟨B.k, B.all, B.own, B.codes, B.first⟩ (.open_ (held := b.held q) rfl ⟨rts_back Rt, ⟨y, b1, r8, Solo.Hosted.Near.set Nr 0 (0 : Word) (by decide)⟩, g5⟩ ⟨rfl, rfl, wo⟩ (.inr (.inr (ip2 ip))) (fun n => absurd up n) (by show _ ≤ cap X + 2; omega))
        rw [upd_id hm] at this
        exact ⟨[], _, n, .opens c bx hm fun w l => (let ⟨_, r'⟩ := returns y (W w); ⟨_, H.call .recv b1 l r'⟩), this, wi e0⟩
      | send =>
        obtain ⟨ip, g0, g5, g4, g3, wo⟩ := h
        dsimp only at Nr ip g0 g5 g4 g3 wo
        have l5 := low_lt (y.g 5)
        have l4 := low_lt (y.g 4)
        have a5 : arg T.v 5 = low (y.g 5) := arg_W g5 (by omega)
        have a4 : arg T.v 4 = M := arg_W g4 (by decide)
        have a3 : arg T.v 3 = 1 := by unfold arg; rw [g3]; rfl
        have up := (Mk.self (by rw [g0]; decide) (by rw [g0]; decide)).1
        have hl := Mk.held_self (by rw [g0]; decide)
        have w2 : ∀ r : Word, r.toNat < 100 → On (p X.k).l (AtCall (p X.k).rd (p X.k).B (X.A ++ [⟨.send, low (y.g 5), low (y.g 4), r.toNat⟩])) (T.v.back r) := fun r l => after_send D H ri r8 Nr b1 ip l
        have win : ∀ {y R Z}, a.net y = some R → C y = some Z → R.len = 0 ∧ Z.box ≠ .open_ ∨ Z.box = .open_ ∧ R.len = 1 ∧ R.at_ = M ∧ ∀ i, i < 8 → R.v.wr (W (M + i)) = true := fun {y R Z} t c => by
          obtain ⟨Z', c', B, L⟩ := F.at_ t
          cases c'.symm.trans c
          exact (B.good L).win Y
        obtain ⟨e0, ⟨Rr, ne, to, o, e⟩ | ⟨r, r0, l, no, e⟩⟩ := g.word t cs g0 z a5 a4 a3 (fun i l => (ri.m _ (by rw [OneCpu.W_nat (by omega)]; omega)).1) (fun _ to => let ⟨_, _, B, _⟩ := F.at_ to; B.all) fun Rr to => by
            obtain ⟨Z, c2, _⟩ := F.at_ to
            exact (win to c2).imp (fun h => h.1) fun h => h.2
        · -- it arrives
          obtain ⟨Z, c2, B2, L2⟩ := F.at_ to
          have bo : Z.box = .open_ := (win to c2).resolve_left (fun h => by omega) |>.1
          have G3 := (B2.good L2).mailed (s := q) Y bo (v := T.v) (by rw [wo]; exact l4)
          rw [wo] at G3
          have B3 : Body K p q0 (low (y.g 5)) ⟨got Rr.v T.v M M 1, q + 1, 0, Rr.only⟩ { Z with box := .full (low (y.g 4)) } := ⟨G3.k, G3.all, G3.own, G3.codes, B2.first⟩
          have ring := Mk.ring (low (y.g 5)) Rr ⟨got Rr.v T.v M M 1, q + 1, 0, Rr.only⟩ ne to (by rw [e]; exact put_same) (by show 0 ≠ Rr.len; omega)
          have hl2 := Mk.held_others (low (y.g 5)) ne (by rw [to]; nofun)
          have B1 : Body K p q0 q ⟨T.v.back 0, T.at_, T.len, T.only⟩ (X.did ⟨.send, low (y.g 5), low (y.g 4), 0⟩) := ⟨B.k, B.all, B.own, B.codes, B.first⟩
          have L1 : Lag p S0 ⟨T.v.back 0, T.at_, T.len, T.only⟩ (X.did ⟨.send, low (y.g 5), low (y.g 4), 0⟩) (b.up q) (b.note q) (b.held q) (n q) := by rw [hm]; exact .run z rfl (rts_back Rt) (w2 0 (by decide)) up (by show _ ≤ cap X + 2; omega)
          obtain ⟨m', m1, L3⟩ : ∃ m', m' ≤ 1 ∧ Lag p S0 ⟨got Rr.v T.v M M 1, q + 1, 0, Rr.only⟩ { Z with box := .full (low (y.g 4)) } (b.up (low (y.g 5))) (b.note (low (y.g 5))) (b.held (low (y.g 5))) m' := by
            generalize n (low (y.g 5)) = k2 at L2
            cases L2 with
            | open_ _ Hr ml s no l2 =>
              obtain ⟨Rt2, ⟨y2, b2, m2, N2⟩, g52⟩ := Hr
              have H2 : Hears p S0 ⟨got Rr.v T.v M M 1, q + 1, 0, Rr.only⟩ { Z with box := .full (low (y.g 4)) } := ⟨Rt2, ⟨y2, b2, m2, N2.other fun x e => if_neg (by omega)⟩, g52⟩
              have ml2 : Mail ⟨got Rr.v T.v M M 1, q + 1, 0, Rr.only⟩ (.full (low (y.g 4))) := ⟨rfl, word_got.trans wo, l4⟩
              rcases s with s | s
              · have upd_ : a.up (low (y.g 5)) := Classical.byContradiction fun n => by
                  have ip := no n
                  have ne : ∀ {i j : Nat}, i < 4096 → j < 4096 → i ≠ j → W (base + i) ≠ W (base + j) := fun {i j} hi hj n e => n (by
                    have := congrArg BitVec.toNat e
                    rw [OneCpu.W_nat (by omega), OneCpu.W_nat (by omega)] at this; omega)
                  rcases s with ⟨h, _⟩ | ⟨h, _⟩ | h | ⟨h, _⟩ <;> exact ne (by decide) (by decide) (by decide) (h.symm.trans ip)
                exact ⟨1, Nat.le_refl _, .late rfl H2 ml2 s ring.1 (ring.2 upd_) (by show _ ≤ cap Z + 2; omega)⟩
              · exact ⟨0, Nat.zero_le _, .soon rfl H2 ml2 s ring.1 (by show _ ≤ cap Z + 2; omega)⟩
            | mail _ _ h => rw [bo] at h; cases h
            | data _ _ h => rw [bo] at h; cases h
            | run _ h => rw [bo] at h; cases h
            | late h => rw [bo] at h; cases h
            | soon h => rw [bo] at h; cases h
          exact ⟨[], _, _, .sends c bx hm ne c2 bo l4 m1 (has_state (w2 0 (by decide))), F.two R ne e B1 L1 B3 L3, wi e0⟩
        · refine ⟨[], _, n, .sends_not c bx hm ?_ l4 (fun h => r0 (BitVec.eq_of_toNat_eq h)) l (has_state (w2 r l)), did e (rts_back Rt) C0 (fun _ => ⟨rfl, rfl⟩) (w2 r l) up hl, wi e0⟩
          refine no.imp id fun no Z c2 o => ?_
          obtain ⟨R2, t2, _⟩ := F.of c2
          have := no _ t2
          rcases win t2 c2 with ⟨_, h⟩ | ⟨_, h, _⟩
          · exact h o
          · omega
      | start =>
        obtain ⟨ip, g0, g5, g4⟩ := h
        dsimp only at Nr ip g0 g5 g4
        have lK := Y.page B.k b1
        have K16 := Y.le
        have a5 : arg T.v 5 = base := arg_W g5 (by decide)
        have a4 : arg T.v 4 = base + 4096 * low (y.g 5) := arg_W g4 (by omega)
        have up := (Mk.self (by rw [g0]; decide) (by rw [g0]; decide)).1
        have hl := Mk.held_self (by rw [g0]; decide)
        have w2 : ∀ r, r < 100 → On (p X.k).l (AtCall (p X.k).rd (p X.k).B (X.A ++ [⟨.start, low (y.g 5), 0, r⟩])) (T.v.back (W r)) := fun r l => after_start D H ri r8 Nr b1 ip l
        have rd2 : ∀ {y : Word}, y.toNat / 4096 < 1040 → T.v.rd y = (org S0 X).rd y := fun {y} h => by
          rw [show T.v.rd = _ from Rt.1]; exact (if_neg (by show ¬ y.toNat / 4096 = 1040; omega)).trans (if_neg (by show ¬ y.toNat / 4096 = 1056; omega))
        have W4 : (W (base + 4096 * low (y.g 5))).toNat = base + 4096 * low (y.g 5) := OneCpu.W_nat (by omega)
        obtain ⟨e0, ⟨i, i16, no, rd, e⟩ | ⟨r, r1, r2, e⟩⟩ := g.call0 t cs g0
        · obtain ⟨j, sj⟩ : ∃ j, shelf K X (low (y.g 5)) = some j := by
            by_cases nw : X.whole = true
            · exact ⟨_, by unfold shelf; rw [if_pos nw, if_pos lK]⟩
            · by_cases y0 : low (y.g 5) = 0
              · exact ⟨_, by unfold shelf; rw [if_neg nw, if_pos y0]⟩
              · exfalso
                have := rd (W (base + 4096 * low (y.g 5))) (by rw [a4, W4])
                rw [rd2 (by rw [W4]; omega)] at this
                unfold org at this
                rw [if_neg nw] at this
                have := of_decide_eq_true this
                rw [W4] at this; omega
          have cn : C i = none := F.none_.1 no
          have iq : i ≠ q := fun h => by rw [h] at no; exact hq no
          have G : Good K p S0 T X := B.good (.run (up := True) (note := True) (held := a.held q) z bx Rt w' trivial l)
          have NG := G.born Y sj
          have pg : arg T.v 4 / 4096 = 1024 + low (y.g 5) := by rw [a4]; omega
          rw [← pg, ← a5] at NG
          have hi : b.net i ≠ none := by rw [e, put_same]; nofun
          have jK := shelf_k B.k sj
          have B2 : Body K p q0 i ⟨newborn T.v (arg T.v 5) (arg T.v 4 / 4096), 0, 0, 16⟩ ⟨j, false, [], .shut⟩ := ⟨NG.k, NG.all, NG.own, NG.codes, nofun⟩
          have L2 : Lag p S0 ⟨newborn T.v (arg T.v 5) (arg T.v 4 / 4096), 0, 0, 16⟩ ⟨j, false, [], .shut⟩ (b.up i) (b.note i) (b.held i) 2 := by
            rw [a5]
            refine .mail rfl rfl rfl ⟨rfl, rfl, rfl⟩ ?_ (Mk.born i no hi) (Mk.held_born i no hi)
            · exact .one (cl (Y.dressed jK) 0 rfl) fun _ => ⟨_, rfl, (loops (Y.dressed jK)).1.into (by decide) trivial⟩
          have B1 : Body K p q0 q ⟨T.v.back (W i), T.at_, T.len, T.only⟩ (X.did ⟨.start, low (y.g 5), 0, i⟩) := ⟨B.k, B.all, B.own, B.codes, B.first⟩
          have L1 : Lag p S0 ⟨T.v.back (W i), T.at_, T.len, T.only⟩ (X.did ⟨.start, low (y.g 5), 0, i⟩) (b.up q) (b.note q) (b.held q) (n q) := by rw [hm]; exact .run z rfl (rts_back Rt) (w2 i (by omega)) up (by show _ ≤ cap X + 2; omega)
          exact ⟨[], _, _, .starts c bx hm sj cn i16 (has_state (w2 i (by omega))), F.two R iq e B1 L1 B2 L2, wi e0⟩
        · have w3 := w2 r.toNat r2
          rw [OneCpu.W_to] at w3
          refine ⟨[], _, n, .starts_not c bx hm r1 r2 (fun sh x x16 cx => ?_) (has_state w3), did e (rts_back Rt) C0 (fun _ => ⟨rfl, rfl⟩) w3 up hl, wi e0⟩
          obtain ⟨j, sj⟩ := Option.ne_none_iff_exists'.1 sh
          have y16 := shelf_lt Y.le sj
          obtain ⟨T', tb, lt⟩ := Mk.start g0 (by rw [a5]; decide) (by rw [a4]; omega) (by rw [show T.v.st.g 4 = _ from g4, rd2 (by rw [W4]; omega)]; exact org_page Ro Y.le sj (by rw [W4]; omega)) ⟨x, x16, F.none_.2 cx⟩
          rw [e, put_same] at tb
          cases tb
          rw [show (T.v.back r).st.g 0 = r from back0 r] at lt
          omega
      | exit =>
        obtain ⟨ip, g0⟩ := h
        obtain ⟨e0, e⟩ := g.call6 t cs g0
        obtain ⟨s', r'⟩ := returns y (W 0)
        exact ⟨[], _, n, .exits c bx hm ⟨_, H.call .exit b1 rfl r'⟩, F.gone R e, wi e0⟩
      | take => exact absurd (Y.plain (f := .take) B.k b1) (by decide)
      | whom => exact absurd (Y.plain (f := .whom) B.k b1) (by decide)
      | knock => exact absurd (Y.plain (f := .knock) B.k b1) (by decide)
      | hear => exact absurd (Y.plain (f := .hear) B.k b1) (by decide)
      | only => exact absurd (Y.plain (f := .only) B.k b1) (by decide)
      | wait => exact absurd (Y.plain (f := .wait) B.k b1) (by decide)
/-! ### Every process gets to a call by its own instructions -/
/-- the way from a place to the next call, while it waits -/
theorem Hears.toward (Y : Ready K p) (Ro : Roomy S0) {v : View} {i j w_ : Nat} (B : Body K p q0 q ⟨v, i, j, w_⟩ X) (Hr : Hears p S0 ⟨v, i, j, w_⟩ X) (wo : word v.st.mem = none_ ∨ word v.st.mem < 2 ^ 32) (h : Place v) : Toward ⟨v, i, j, w_⟩ := by
  have D := Y.dressed B.k
  have H := Y.able B.k
  have nc : ∀ {v : View} {i m : Nat} {o : Op}, Code v base (p X.k).l → v.ip = W (base + i) → codeL (p X.k).l (W (base + i)) = some (o, W (base + m)) → ¬ v.calls := fun C ip c h => by
    have nx := codeL_next C (by rw [ip]; exact c)
    rw [View.calls_next h] at nx; cases nx
  have ready : ∀ {v : View} {i j w_ : Nat}, Code v base (p X.k).l → v.ip = W (base + 3717) → Toward ⟨v, i, j, w_⟩ := fun C ip => .call (D.calls C ip (by decide +kernel) (by decide +kernel))
  have at12 : ∀ {v : View} {i j w_ : Nat}, Code v base (p X.k).l → v.ip = W (base + 3712) → Toward ⟨v, i, j, w_⟩ := fun {v i j w_} C ip => .op (nc C ip (cl D 31 rfl)) fun v' g => by
    obtain ⟨_, any, st, ip', x', rfl⟩ := g.known (codeL_next C (by rw [ip]; exact cl D 31 rfl)); cases x'
    exact ready C rfl
  have at9 : ∀ {v : View} {i j w_ : Nat}, Code v base (p X.k).l → v.ip = W (base + 3709) → Machine.Cond.e.holds v.st.fl = true → Toward ⟨v, i, j, w_⟩ := fun {v i j w_} C ip f => .op (nc C ip (cl D 29 rfl)) fun v' g => by
    obtain ⟨_, any, st, ip', x', rfl⟩ := g.known (codeL_next C (by rw [ip]; exact cl D 29 rfl)); cases x'
    exact at12 C (if_pos f)
  have at5 : ∀ {v : View} {i j w_ : Nat}, Code v base (p X.k).l → v.ip = W (base + 3705) → v.st.g 0 = W none_ → Toward ⟨v, i, j, w_⟩ := fun {v i j w_} C ip g0 => .op (nc C ip (cl D 28 rfl)) fun v' g => by
    obtain ⟨_, any, st, ip', x', rfl⟩ := g.known (codeL_next C (by rw [ip]; exact cl D 28 rfl)); cases x'
    exact at9 C rfl (by
      show ((v.st.g 0).setWidth 64 == (W none_).setWidth 64) = true
      rw [g0]; exact beq_self_eq_true _)
  have stale : ∀ {v : View} {i j w_ : Nat}, Code v base (p X.k).l → Stale v → Toward ⟨v, i, j, w_⟩ := fun C h => by
    rcases h with ⟨ip, g0⟩ | ⟨ip, f⟩ | ip | ⟨ip, _⟩
    · exact at5 C ip g0
    · exact at9 C ip f
    · exact at12 C ip
    · exact ready C ip
  have code : ∀ {v v' : View}, Code v base (p X.k).l → v'.ex = v.ex → v'.st.mem = v.st.mem → Code v' base (p X.k).l := fun C a b j x e => by rw [a, b]; exact C j x e
  have at2 : ∀ {v : View} {i j w_ : Nat}, Code v base (p X.k).l → Hears p S0 ⟨v, i, j, w_⟩ X → (word v.st.mem = none_ ∨ word v.st.mem < 2 ^ 32) → v.ip = W (base + 3702) → Toward ⟨v, i, j, w_⟩ := fun {v i j w_} C Hr wo ip => .op (nc C ip (cl D 27 rfl)) fun v' g => by
    obtain ⟨_, ex, me, H', p'⟩ := Fresh.op (T := ⟨v, i, j, w_⟩) D H C (.inr ip) Hr g
    have C' := code C ex me
    rcases p' with ip' | ⟨w1, w2⟩
    · exfalso
      obtain ⟨_, any, st, ip2, x', rfl⟩ := g.known (codeL_next C (by rw [ip]; exact cl D 27 rfl))
      have e : ip2 = W (base + 3705) := by
        dsimp only [exec] at x'
        split at x' <;> cases x'
        rfl
      have := congrArg BitVec.toNat (e.symm.trans ip')
      have hb : base = 4194304 := rfl
      rw [OneCpu.W_nat (by omega), OneCpu.W_nat (by omega)] at this; omega
    · rcases wo with wo | wo
      · exact stale C' (w1 wo)
      · exact Piped.On.toward (w2 _ rfl wo) rfl rfl rfl C' (fun j l => shelf_ro Ro.ro (X := X) (.inr (.inr (H' (i := i) (j := j) (w_ := 16)).rts)) (by
          have := D.len
          have hb : base = 4194304 := rfl
          rw [OneCpu.W_nat (by omega)]; omega)) fun C h => AtCall.calls D C h
  have C := B.code
  rcases h.split with h | ip | ip
  · exact stale C h
  · refine .op (nc C ip (cl D 32 rfl)) fun v' g => ?_
    obtain ⟨_, ex, me, H', p'⟩ := Fresh.op (T := ⟨v, i, j, w_⟩) D H C (.inl ip) Hr g
    obtain ⟨_, any, st, ip', x', rfl⟩ := g.known (codeL_next C (by rw [ip]; exact cl D 32 rfl)); cases x'
    exact at2 (code C ex me) H' wo rfl
  · exact at2 C Hr wo ip
/-- **Every process gets to its next call of the kernel by its own instructions** -/
theorem Good.toward (Y : Ready K p) (Ro : Roomy S0) (G : Good K p S0 T X) : Toward T := by
  have D := Y.dressed G.k
  have C := G.code
  have ro : (Rts T.v (org S0 X) ∨ Rts T.v (P1 (org S0 X)) ∨ Rts T.v (P2 (org S0 X))) → ∀ j, j < (p X.k).l.length → T.v.wr (W (base + j)) = false := fun R j l => shelf_ro Ro.ro R (by
    have := D.len
    have hb : base = 4194304 := rfl
    rw [OneCpu.W_nat (by omega)]; omega)
  cases G.life with
  | mail _ _ _ R w => exact Piped.On.toward w rfl rfl rfl C (ro (.inl R)) fun C h => D.calls C h.1 (by decide +kernel) (by decide +kernel)
  | data _ _ _ R w => exact Piped.On.toward w rfl rfl rfl C (ro (.inr (.inl R))) fun C h => D.calls C h.1 (by decide +kernel) (by decide +kernel)
  | run _ _ R w => exact Piped.On.toward w rfl rfl rfl C (ro (.inr (.inr R))) fun C h => AtCall.calls D C h
  | @waits z R b m N g5 pl w =>
    refine Hears.toward (q0 := 0) (q := 0) (X := X) Y Ro ⟨G.k, G.all, G.own, G.codes, fun _ => rfl⟩ ⟨R, ⟨z, b, m, N⟩, g5⟩ ?_ pl
    generalize X.box = b at w
    cases b with
    | shut => exact w.elim
    | open_ => exact .inl w.2.2
    | full _ => exact .inr (by rw [w.2.1]; exact w.2.2)
end

/-! ## Part 4. The rule -/
/-- **The machine of calls at one moment**: the calls, the lags, and what has been written since the beginning -/
structure Scene where
  C : Crew
  n : Nat → Nat
  O : List Nat
/-- the moment `a` of a run is as `s` says; `W0` had been written before -/
def Seen (K : Nat) (p : Nat → Prog) (S0 : View) (q0 : Nat) (W0 : List Nat) (a : Moment) (s : Scene) : Prop := Fits K p S0 q0 a s.C s.n ∧ written a.wire = W0 ++ s.O
/-- **The process `q` leads**: as long as `J` holds, its window is closed, and somebody else isn't waiting, unless `q` can't end now; nobody else can change that; and after its next call of the kernel `G` holds.  (Or `G` holds before.) -/
structure Leads_ (K : Nat) (Poss : Nat → List Call → Prop) (q : Nat) (J G : Scene → Prop) : Prop where
  there : ∀ {s}, J s → ∃ X, s.C q = some X ∧ X.box ≠ .open_ ∧ ((∃ x Z, x ≠ q ∧ s.C x = some Z ∧ Z.box ≠ .open_) ∨ ¬ Poss X.k (X.A ++ [⟨.exit, 0, 0, 0⟩]))
  keep : ∀ {s x d o C' n'}, J s → LStep K Poss s.C s.n x d o C' n' → (x = q → d ≠ .call) → J ⟨C', n', s.O ++ o⟩ ∨ G ⟨C', n', s.O ++ o⟩
  call : ∀ {s o C' n'}, J s → LStep K Poss s.C s.n q .call o C' n' → G ⟨C', n', s.O ++ o⟩
section
variable {q0 : Nat} {W0 : List Nat} (Y : Ready K p) (Ro : Roomy S0) (ng : NoGet K p)
include Y Ro ng
theorem Seen.step {a b : Moment} {s : Scene} {q : Nat} {d : Deed} (h : Seen K p S0 q0 W0 a s) (c : Change q a b d) : ∃ o C' n', LStep K (Poss p) s.C s.n q d o C' n' ∧ Seen K p S0 q0 W0 b ⟨C', n', s.O ++ o⟩ := by
  obtain ⟨o, C', n', g, f, _, w⟩ := Fits.step Y Ro ng h.1 c
  exact ⟨o, C', n', g, f, by rw [w, h.2, List.append_assoc]⟩
/-- **The rule of `Fair.lean` for compiled programs with the library**: `Rank c` says that the goal is at most `c` calls of the kernel away.  If then there is always a process that leads, the goal is reached after at most `16 c (K + 1)` turns, on every fair run -/
theorem _root_.Many.Fair.crew {D L : Nat} {m : Nat → Moment} {run : Nat → Nat → Prop} {w : Nat → Nat → Deed} {t : Nat → Nat} (F : Fair D L m run w t) {Rank : Nat → Scene → Prop} {Goal : Scene → Prop} (zero : ∀ {s}, Rank 0 s → Goal s)
    (step : ∀ {c s}, Rank (c + 1) s → Goal s ∨ ∃ q J, J s ∧ Leads_ K (Poss p) q J fun s => Goal s ∨ Rank c s) (c : Nat) {i : Nat} {s : Scene} (h : Seen K p S0 q0 W0 (m i) s) (r : Rank c s) (rx : ∃ x, run i x) (big : t i + c * (16 * (D + 1)) < L) :
    ∃ j s', i ≤ j ∧ (∃ x, run j x) ∧ t j ≤ t i + c * (16 * (D + 1)) ∧ Seen K p S0 q0 W0 (m j) s' ∧ Goal s' := by
  obtain ⟨j, a, b, e, s', f⟩ := F.ranks_at (Rank := fun c i => ∃ s, Seen K p S0 q0 W0 (m i) s ∧ Rank c s) (Goal := fun i => ∃ s, Seen K p S0 q0 W0 (m i) s ∧ Goal s) (fun ⟨s, a, b⟩ => ⟨s, a, zero b⟩) (fun {c i} ⟨s, a, r⟩ _ _ => by
    rcases step r with g | ⟨q, J, j, H⟩
    · exact .inl ⟨s, a, g⟩
    refine .inr ⟨q, fun i => ∃ s, Seen K p S0 q0 W0 (m i) s ∧ J s, ⟨s, a, j⟩, ?_, ?_, ?_, ?_⟩
    · rintro i ⟨s, a, j⟩
      obtain ⟨X, c, b, _⟩ := H.there j
      obtain ⟨T, t, B, l⟩ := a.1.of c
      obtain ⟨u, z⟩ := l.awake b
      exact ⟨u, T, t, z, (B.good l).toward Y Ro⟩
    · rintro i j x ⟨s, a, k⟩ _ _ c nc
      obtain ⟨o, C', n', g, f⟩ := Seen.step Y Ro ng a c
      rcases H.keep k g nc with h | h | h
      · exact .inl ⟨_, f, h⟩
      · exact .inr (.inl ⟨_, f, h⟩)
      · exact .inr (.inr ⟨_, f, h⟩)
    · rintro i T ⟨s, a, k⟩ _ t cs
      obtain ⟨X, c, b, e⟩ := H.there k
      rcases e with ⟨x, Z, ne, cx, bx⟩ | e
      · obtain ⟨Tx, tx, _, l⟩ := a.1.of cx
        exact .inl ⟨x, ne, by rw [tx]; nofun, (l.awake bx).1⟩
      obtain ⟨X', c', B, l⟩ := a.1.at_ t
      cases c.symm.trans c'
      generalize s.n q = nq at l
      refine .inr (.inr ⟨T, t, fun g6 => e ?_, fun g10 => ?_⟩)
      · have D := Y.dressed B.k
        have no : ∀ {v : Word}, T.v.st.g 0 = v → v ≠ 6 → False := fun h n => n (h.symm.trans g6)
        cases l with
        | mail _ _ _ _ w => exact (no (Piped.On.at_call B.code cs w).2.1 (by decide)).elim
        | data _ _ _ _ w => exact (no (Piped.On.at_call B.code cs w).2.1 (by decide)).elim
        | open_ h => exact absurd h b
        | late _ _ _ h => exact (no (h.call D B.code cs).2 (by decide)).elim
        | soon _ _ _ h => exact absurd cs (h.no_call D B.code)
        | run _ _ _ w =>
          obtain ⟨y, f, b1, _, _, h⟩ := Piped.On.at_call B.code cs w
          obtain ⟨_, r'⟩ := returns y (W 0)
          cases f with
          | exit => exact ⟨_, (Y.able B.k).call .exit b1 rfl r'⟩
          | get => rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> exact (no h (by decide)).elim
          | whom => exact absurd (Y.plain (f := .whom) B.k b1) (by decide)
          | knock => exact absurd (Y.plain (f := .knock) B.k b1) (by decide)
          | hear => exact absurd (Y.plain (f := .hear) B.k b1) (by decide)
          | only => exact absurd (Y.plain (f := .only) B.k b1) (by decide)
          | wait => exact absurd (Y.plain (f := .wait) B.k b1) (by decide)
          | _ => exact (no h.2.1 (by decide)).elim
      · have D := Y.dressed B.k
        have no : ∀ {v : Word}, T.v.st.g 0 = v → v ≠ 10 → False := fun h n => n (h.symm.trans g10)
        cases l with
        | mail _ _ _ _ w => exact (no (Piped.On.at_call B.code cs w).2.1 (by decide)).elim
        | data _ _ _ _ w => exact (no (Piped.On.at_call B.code cs w).2.1 (by decide)).elim
        | open_ h => exact absurd h b
        | late _ _ _ _ _ nt => exact nt
        | soon _ _ _ h => exact absurd cs (h.no_call D B.code)
        | run _ _ _ w =>
          obtain ⟨y, f, b1, _, _, h⟩ := Piped.On.at_call B.code cs w
          obtain ⟨_, r'⟩ := returns y (W 0)
          cases f with
          | exit => exact (no h.2 (by decide)).elim
          | get => exact absurd ⟨_, (Y.able B.k).call .get b1 (r := 0) (Fn.zero _) r'⟩ (ng B.k)
          | whom => exact absurd (Y.plain (f := .whom) B.k b1) (by decide)
          | knock => exact absurd (Y.plain (f := .knock) B.k b1) (by decide)
          | hear => exact absurd (Y.plain (f := .hear) B.k b1) (by decide)
          | only => exact absurd (Y.plain (f := .only) B.k b1) (by decide)
          | wait => exact absurd (Y.plain (f := .wait) B.k b1) (by decide)
          | _ => exact (no h.2.1 (by decide)).elim
    · rintro i j ⟨s, a, k⟩ _ _ _ c
      obtain ⟨o, C', n', g, f⟩ := Seen.step Y Ro ng a c
      exact (H.call k g).imp (fun h => ⟨_, f, h⟩) fun h => ⟨_, f, h⟩) c ⟨s, h, r⟩ rx big
  exact ⟨j, s', a, b, e, f⟩
omit ng Ro in
/-- **At the beginning** there is one process, with the first program, awake, and with at most 65 frames -/
theorem Ready.seen {a : Moment} {q : Nat} (B : Starts K p S0) (t : a.net = alone q S0) (u : a.up q) (h : a.held q ≤ 65) : Seen K p S0 q (written a.wire) a ⟨one q, fun _ => 2, []⟩ := by
  refine ⟨fun x => ?_, (List.append_nil _).symm⟩
  by_cases e : x = q
  · subst e
    refine .inr ⟨_, _, by rw [t]; exact if_pos rfl, if_pos rfl, ⟨Y.pos, rfl, if_pos Y.pos, fun y j s => ?_, fun _ => rfl⟩, .mail rfl rfl rfl ⟨rfl, rfl, rfl⟩ ?_ u h⟩
    · have s : (if y < K then some y else none) = some j := s
      split at s <;> cases s
      rename_i l; exact B.code l
    · unfold On; dsimp only; rw [B.ip]
      exact .one (cl (Y.dressed Y.pos) 0 rfl) fun _ => ⟨_, rfl, (loops (Y.dressed Y.pos)).1.into (by decide) trivial⟩
  · exact .inl ⟨by rw [t]; exact if_neg e, if_neg e⟩
end
end
end Many.Library
#print axioms Many.Library.Fits.step
#print axioms Many.Fair.crew
