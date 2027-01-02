-- SPDX-License-Identifier: Apache-2.0
/-
  What is typed is fetched, and comes out of the pipe, when several programs run: the part without compiled code.

  `Typed.lean` and `asm/Heard.lean` say this for a program that is alone: then the program asks again when the kernel has rested.  With a second program that isn't enough.  The first one, which reads, may sleep, while the other one goes on, or is the last one to ask for sleep and so the one that runs when something comes in.  What wakes the first one is the interrupt of the serial port, and the kernel's note that it came.

    Part 1  the interrupt of the port wakes everybody, or is noted (`Once.rung`); when the kernel rests, one process has asked to sleep and all others sleep (`user_dozed`)
    Part 2  the serial port on a fair run (`Listens`), and what is true from one turn to the next one (`Fair.along`)
    Part 3  the first program of the pipe: after an interrupt of the port it is `Alert`, until it has asked for a character: awake, and if it is about to sleep, the kernel has noted that something has happened
    Part 4  then it asks, after a known number of calls (`Pipe.fetches`), and all comes out (`Pipe.pours`); and when the kernel rests, all is out (`Tells.rests`)

  Main theorem: Pipe.pours.  `asm/KernelKeys.lean` has the same about the kernel in the finished file.
-/
import Flow
import Awake
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option autoImplicit false
set_option linter.deprecated false

/-! ## Part 1. The kernel's side -/
namespace MIR.Calls.Paging.Process.Trap.Entry.UserCode
open MIR X86
section
variable {X : PMem} {H0 : FailKAT.Heap Val} {m m' : Mach} {q : Nat}
/-- **When the serial port interrupts, everybody is awake afterwards**, and for whoever was awake the kernel has noted it -/
theorem Once.rung {w : List Io} (O : Once 0 m 3 w m') (R : Reached 0 X H0 m) (nz : m.c ≠ 0) {x : Nat} (l : live 0 m.h x) (l' : live 0 m'.h x) : awake 0 m' x ∧ (awake 0 m x → noted 0 m'.h x) := by
  obtain ⟨r', T, st⟩ := O
  have R1 := T.reached nz R
  have B : Rings 0 x { m with r := r' } (.trap 3) m' := .inr (.inr (.inl rfl))
  have nq : ¬ Quits 0 x { m with r := r' } (.trap 3) := fun ⟨r, w, e, E⟩ => by injection e with e; subst e; exact (quits (s := { m with r := r' }) R1 r E st).1 l'
  exact ⟨wakes R1 st B l', fun w => ring_notes (s := { m with r := r' }) R1 l w st B nq⟩
end
section
variable {u : ULay} {X : PMem} {H0 : FailKAT.Heap Val} {pc : Nat} {m0 : Mach} {l : List Round} {o : List Io}
/-- **When the kernel rests**, and no program has run since the interrupt `e`: then the program has asked to sleep, no one else can run, the kernel has no note for it, and nothing has been written or read -/
theorem user_dozed {s0 s m e s1 k o' s0' s' ob ph} (H : Hist u 0 X H0 pc m0 l o (.code s0 s)) (F : Fine 0 X H0 s m) (i : UStep u.int 0 s (.event e) s1) (P : AlongN u 0 (fun _ _ => False) (.code s0 s1) k o' (.back s0' s')) (g : CStep u 0 (.back s0' s') ob (some ph)) (r : Io.rest ∈ ob) :
    Dozes e.why m.r ∧ (∀ q, Running 0 m q → ¬ noted 0 m.h q ∧ ∀ x, x < 16 → x ≠ q → ¬ awake 0 m x) ∧ o' ++ ob = [.rest] := by
  have md := i.isUser
  have all : Alone 0 m.h → ∀ q, Running 0 m q → ¬ noted 0 m.h q ∧ ∀ x, x < 16 → x ≠ q → ¬ awake 0 m x := fun A q r0 => by
    obtain ⟨S, K, I, _⟩ := F.reached.inv
    have e : num m.h (0 + 131124) = q := (I.sys.num ext_cur).trans (I.running_iff.1 r0).2
    have A1 := A.2.1
    have A2 := A.2.2
    dsimp only at A1 A2
    rw [e] at A1 A2
    exact ⟨fun h => absurd (h.symm.trans A1) (by decide), fun x hx ne w => A2 x hx ne w⟩
  cases (P.along.track (T := Once 0 m e.why) (fun _ _ _ _ _ _ _ n _ => n.elim) (H.go (.user i)) (event_carries (w := []) H F i fun o1 r' m' T st => ⟨r', T, st⟩)).2 with
  | here Q =>
    obtain ⟨_, s2, m2, F2, u2, eh, hw, t⟩ := Q
    have fin : ∀ {r' w h' l'} {a : Nat}, Hears 0 s' ob r' → Runs prog (again 0 s' r') w (.done h' l') → l' 0 = .int a → Dozes e.why m.r ∧ (∀ q, Running 0 m q → ¬ noted 0 m.h q ∧ ∀ x, x < 16 → x ≠ q → ¬ awake 0 m x) ∧ o' ++ ob = [.rest] := fun {r' w h' l' a} Tk R e' => by
      obtain ⟨r2, T', m', st, _⟩ := trap_ready F2 u2 eh (by omega : s'.g 0 < 2 ^ 64) Tk R e'
      obtain ⟨r3, T, _⟩ := t _ r2 m' T' st
      have i : Io.rest ∈ o' ++ ob := List.mem_append.2 (.inr r)
      rw [List.nil_append] at T
      generalize o' ++ ob = oo at T i
      cases T with
      | rest D A => exact ⟨D, all A, rfl⟩
      | quiet => cases i
      | out => cases i with | tail _ h => cases h
      | inp => cases i with | tail _ h => cases h
    generalize eq : some ph = oph at g
    cases g with
    | next _ Tk R e' => exact fin Tk R e'
    | stop _ Tk R e' => exact fin (a := 0) Tk R e'
    | _ => cases eq
end
end MIR.Calls.Paging.Process.Trap.Entry.UserCode

/-! ## Part 2. The serial port on a fair run -/
namespace Many
open MIR.Calls.Paging.Process.Trap (Io)
open Solo.Parrot (read written read_app written_app)
/-- **What the serial port has to do with a fair run**: `ty i` is what has been typed until the moment `i`, and `rang i` says that the port interrupts the program that runs then.
    What has been typed stays typed; all of it but the last character has been read; a process that asks for a character gets one if there is one; and the interrupt wakes everybody, and is noted for whoever is awake -/
structure Listens (L : Nat) (s : Nat → Moment) (run : Nat → Nat → Prop) (w : Nat → Nat → Deed) (t : Nat → Nat) (ty : Nat → List Nat) (rang : Nat → Prop) : Prop where
  typed : ∀ {i j}, i ≤ j → t j < L → ty i <+: ty j
  wire : ∀ {i j}, i ≤ j → t j < L → ∃ z, (s j).wire = (s i).wire ++ z
  last : ∀ {i}, t i < L → read (s i).wire <+: ty i ∧ (ty i).length ≤ (read (s i).wire).length + 1
  hears : ∀ {i j q T}, run i q → Next L run t i j → w q i = .call → (s i).net q = some T → T.v.st.g 0 = 8 → (read (s i).wire).length < (ty i).length → (read (s i).wire).length < (read (s j).wire).length
  device : ∀ {i}, rang i → t i < L → ∃ q, run i q ∧ w q i = .device
  wakes : ∀ {i j}, rang i → Next L run t i j → ∀ x, (s i).net x ≠ none → (s j).net x ≠ none → (s j).up x ∧ ((s i).up x → (s j).note x)
section
variable {K L : Nat} {s : Nat → Moment} {run : Nat → Nat → Prop} {w : Nat → Nat → Deed} {t : Nat → Nat} {ty : Nat → List Nat} {rang : Nat → Prop}
theorem Listens.reads (Li : Listens L s run w t ty rang) {i j : Nat} (le : i ≤ j) (big : t j < L) : read (s i).wire <+: read (s j).wire := by
  obtain ⟨z, e⟩ := Li.wire le big; rw [e, read_app]; exact List.prefix_append _ _
theorem Listens.writes (Li : Listens L s run w t ty rang) {i j : Nat} (le : i ≤ j) (big : t j < L) : written (s i).wire <+: written (s j).wire := by
  obtain ⟨z, e⟩ := Li.wire le big; rw [e, written_app]; exact List.prefix_append _ _
/-- **What is true from one turn to the next one, or until `Q`, which stays**, is true at every later turn -/
theorem Fair.along (F : Fair K L s run w t) {P Q : Nat → Prop} (stay : ∀ {i j}, i ≤ j → t j < L → Q i → Q j) (goes : ∀ {i x}, P i → run i x → t i < L → Goes x (s i) (w x i))
    (step : ∀ {i j x}, P i → run i x → Next L run t i j → Change x (s i) (s j) (w x i) → P j ∨ Q j) : ∀ (d : Nat) {i j : Nat}, j - i = d → i ≤ j → (∃ x, run i x) → (∃ x, run j x) → t j + 1 < L → P i → P j ∨ Q j := fun d => by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro i j ed le ⟨x, rx⟩ rj big a
    by_cases e : i = j
    · subst e; exact .inl a
    have ti := F.mono le
    obtain ⟨k, lk, rk, no, fw, _, c⟩ := F.next rx (by omega) (goes a rx (by omega))
    have kj : k ≤ j := Nat.le_of_not_lt fun h => by obtain ⟨y, ry⟩ := rj; exact no j (by omega) h y ry
    rcases step a rx ⟨lk, rk, no, fw, by omega⟩ c with a' | q
    · exact ih (j - k) (by omega) rfl kj rk rj big a'
    · exact .inr (stay kj (by omega) q)
end
end Many

/-! ## Part 3. The first program after the interrupt -/
namespace Many.Piped
open Machine (Word Reg Flags St Op Env rdN wrN may exec)
open MIR.Calls.Paging.Process.Trap (Io)
open MIR.Calls.Paging.Process.Trap.Entry.Port (onWire)
open Solo (View Code)
open Solo.Hosted (codeL codeL_next codeL_in Ways Body Ask gots puts gots_app puts_app Near Returned backTo dat top getA putA mainA exec_any read_wire written_wire)
open Solo.Parrot (base read written read_app written_app)
open OneCpu (W wd)
open Many.Relay (alone_put pair pair_first pair_second pair_q pair_c alone_second cmp15 test0 not_true lt16 lift)
/-- it is at a system call -/
def CallAt (l : List Nat) (y : St × Word) : Prop := ∃ k, y.2 = W (base + k) ∧ l[k]? = some 0xcd ∧ l[k + 1]? = some 0x80
/-- **The next call isn't the question for sleep**: on its way there, or there -/
def Bright (l : List Nat) (v : View) : Prop := On l (NoNap (CallAt l)) v
/-- **The process `q` is awake, or its next call isn't the question for sleep**.  That is always true of the first program, since it asks for a character after it has slept -/
def Lit (l : List Nat) (q : Nat) (a : Moment) : Prop := ∀ v p n o, a.net q = some ⟨v, p, n, o⟩ → a.up q ∨ Bright l v
/-- **The process `q` won't sleep before it has asked for a character**: it is awake; and the kernel has noted that something has happened, or its next call isn't the question for sleep -/
def Alert (l : List Nat) (q : Nat) (a : Moment) : Prop := a.up q ∧ ∀ v p n o, a.net q = some ⟨v, p, n, o⟩ → a.note q ∨ Bright l v
section
variable {l1 l2 : List Nat} {rd1 wr1 rd2 wr2 : Word → Bool} {B1 B2 : List Ask → St × Word → Prop} {s0 : View} {q k : Nat} {v : View} {T : Task} {A : List Ask} {a b : Moment} {d : Deed} {R0 W0 : List Nat}
theorem CallAt.calls {l : List Nat} (h : CallAt l (v.st, v.ip)) (C : Code v base l) : v.calls := by
  obtain ⟨k, e, h0, h1⟩ := h; exact C.calls e h0 h1
theorem Bright.at_call {l : List Nat} (B : Bright l v) (C : Code v base l) (cs : v.calls) : v.st.g 0 ≠ 10 := (On.at_call C cs B).2
/-- at a system call it is known which one it is -/
theorem bright_call {l : List Nat} {k : Nat} (ip : v.ip = W (base + k)) (h0 : l[k]? = some 0xcd) (h1 : l[k + 1]? = some 0x80) (n : v.st.g 0 ≠ 10) : Bright l v := .here ⟨⟨k, ip, h0, h1⟩, n⟩
variable (X : Pipe l1 l2 rd1 wr1 rd2 wr2 B1 B2)
include X
omit X in
theorem ne10 {n : Word} {y : St × Word} (e : y.1.g 0 = n) (h : n ≠ 10) : y.1.g 0 ≠ 10 := fun e' => h (e.symm.trans e')
theorem Pipe.bright_ask {P i : Nat} {F : (Word → BitVec 8) → Prop} (h0 : sk headA tailA (i + 15) = some 0xcd) (h1 : sk headA tailA (i + 16) = some 0x80) (w : On l1 (AskP i P F) v) : Bright l1 v :=
  w.imp fun y h => .here ⟨⟨_, h.1, X.a.has _ _ h0, X.a.has _ _ h1⟩, ne10 h.2.1 (by decide)⟩
theorem Pipe.bright_child {F : (Word → BitVec 8) → Prop} (w : On l1 (AskC F) v) : Bright l1 v :=
  w.imp fun y h => .here ⟨⟨3621, h.1, X.a.has _ _ (by decide +kernel), X.a.has _ _ (by decide +kernel)⟩, ne10 h.2.1 (by decide)⟩
theorem Pipe.bright_a {c : Nat} (w : On l1 (NoNap (AtA rd1 B1 c A)) v) : Bright l1 v := w.imp fun y h => .here ⟨by
  rcases h.1.2 with ⟨_, _, _, _, ⟨ip, _⟩ | ⟨ip, _⟩⟩ | ⟨_, _, _, _, ip, _⟩
  · exact ⟨36, ip, X.a.has _ _ (by decide +kernel), X.a.has _ _ (by decide +kernel)⟩
  · exact ⟨56, ip, X.a.has _ _ (by decide +kernel), X.a.has _ _ (by decide +kernel)⟩
  · exact ⟨3699, ip, X.a.has _ _ (by decide +kernel), X.a.has _ _ (by decide +kernel)⟩, h.2⟩
/-- **After each call but the question for a character the first program's next call isn't the question for sleep** -/
theorem Pipe.after_call {o : Option Nat} {e : List Io} (F : First l1 l2 rd1 B1 s0 v o A) (C : Code v base l1) (tq : a.net q = some ⟨v, 0, 0, 16⟩) (cs : v.calls) (g : Step a.net q e b.net) (peer : ∀ c, o = some c → c < 16 ∧ c ≠ q ∧ ∃ R, a.net c = some R) :
    v.st.g 0 ≠ 6 ∧ (v.st.g 0 = 8 ∨ ∃ v', b.net q = some ⟨v', 0, 0, 16⟩ ∧ Bright l1 v') := by
  cases F with
  | mail R w =>
    have h := On.at_call C cs w
    have g0 : v.st.g 0 = 1 := h.2.1
    refine ⟨by rw [g0]; decide, .inr ?_⟩
    obtain ⟨_, ⟨_, e⟩ | ⟨r, r0, e⟩⟩ := g.call1 tq cs g0
    · rw [page_is h (by decide)] at e
      exact ⟨_, by rw [e]; exact put_same, X.bright_child (X.a1 h)⟩
    · refine ⟨_, by rw [e]; exact put_same, X.bright_ask (i := 3584) (P := M) (F := Img l2) (by decide +kernel) (by decide +kernel) ?_⟩
      show Ways _ _ _ _ (_, v.ip + 2)
      rw [ip2 h.1]
      exact (dressed_a X.a).1.again (by decide) h.2.2.2.2 (by rw [show (v.back r).st.g 0 = r from back0 r]; exact r0)
  | child R w =>
    have h := On.at_call C cs w
    have g0 : v.st.g 0 = 0 := h.2.1
    refine ⟨by rw [g0]; decide, .inr ?_⟩
    obtain ⟨_, ⟨i, i16, no, _, e⟩ | ⟨r, r1, r2, e⟩⟩ := g.call0 tq cs g0
    · have ne : q ≠ i := fun e => by rw [← e, tq] at no; cases no
      exact ⟨_, by rw [e, put_ne ne]; exact put_same, X.bright_ask (by decide +kernel) (by decide +kernel) (X.a2 R h i16)⟩
    · refine ⟨_, by rw [e]; exact put_same, X.bright_child (F := Img l2) ?_⟩
      show Ways _ _ _ _ (_, v.ip + 2)
      rw [ip2 h.1]
      exact no_child X.a h.2.2.2.2 (by rw [show (v.back r).st.g 0 = r from back0 r]; exact r1)
  | @data c R w =>
    have h := On.at_call C cs w
    have g0 : v.st.g 0 = 1 := h.2.1
    refine ⟨by rw [g0]; decide, .inr ?_⟩
    obtain ⟨_, ⟨_, e⟩ | ⟨r, r0, e⟩⟩ := g.call1 tq cs g0
    · rw [page_is h (by decide)] at e
      exact ⟨_, by rw [e]; exact put_same, X.bright_a (X.a3 R h)⟩
    · refine ⟨_, by rw [e]; exact put_same, X.bright_ask (i := 3637) (P := dat) (F := (kid · = c)) (by decide +kernel) (by decide +kernel) ?_⟩
      show Ways _ _ _ _ (_, v.ip + 2)
      rw [ip2 h.1]
      exact (dressed_a X.a).2.again (by decide) h.2.2.2.2 (by rw [show (v.back r).st.g 0 = r from back0 r]; exact r0)
  | @run c T R w =>
    obtain ⟨kd, ⟨z, b1, m, N, ⟨ip, g0⟩ | ⟨ip, g0⟩⟩ | ⟨z, b1, m, N, ip, g0, g5, g4, g3, wo⟩⟩ := On.at_call C cs w
    · dsimp only at g0; exact ⟨by rw [g0]; decide, .inl g0⟩
    · -- it sleeps, and then it asks for a character
      dsimp only at g0 kd N ip
      refine ⟨by rw [g0]; decide, .inr ?_⟩
      obtain ⟨rfl, r, _, e⟩ := g.call10 tq cs g0
      exact ⟨_, by rw [e]; exact put_same, (X.a5 kd b1 m N ip r).imp fun y h => .here ⟨⟨36, h.2.1, X.a.has _ _ (by decide +kernel), X.a.has _ _ (by decide +kernel)⟩, ne10 h.2.2 (by decide)⟩⟩
    · -- it sends
      dsimp only at g0 kd N ip g5 g4 g3 wo
      refine ⟨by rw [g0]; decide, .inr ?_⟩
      obtain ⟨lt, ne, T', to⟩ := peer c rfl
      have a5 : arg v 5 = c := arg_W g5 (by omega)
      have again : ∀ r : Word, r ≠ 0 → Bright l1 (v.back r) := fun r r0 => X.bright_a (c := c) (A := A) (by
        show Ways _ _ _ _ (_, v.ip + 2)
        rw [ip2 ip]
        refine .one (ca X.a 35 rfl) fun _ => ⟨_, rfl, .one (ca X.a 36 rfl) fun _ => ⟨_, rfl, ?_⟩⟩
        dsimp only
        rw [if_pos (Classical.byContradiction fun f => r0 ((test0 r).2.1 (by simpa [St.get, View.back, St.put] using not_true f)))]
        exact to_send X.a (p2_rich X.ha R) b1 m ((Solo.Hosted.Near.set N 0 r (by decide)).fl _) g4 kd wo)
      obtain ⟨rfl, ⟨j, r, l1', ans, e⟩ | ⟨r, r0, e⟩⟩ := g.call3 tq cs g0 (R := T') (by show arg v 5 ≠ q; rw [a5]; exact ne) (by show a.net (arg v 5) = _; rw [a5]; exact to)
      · refine ⟨v.back r, by rw [e, put_ne (by rw [show arg (Task.mk v 0 0 16).v 5 = c from a5]; exact Ne.symm ne)]; exact put_same, ?_⟩
        rcases ans with ⟨rfl, _⟩ | ⟨r0, _⟩
        · exact X.bright_a (X.a6 R kd b1 m N ip)
        · exact again r r0
      · exact ⟨v.back r, by rw [e]; exact put_same, again r r0⟩
omit X in
/-- where the first program is, whether there are two or not -/
theorem Tells.first (h : Tells l1 l2 rd1 rd2 B1 B2 s0 q R0 W0 a) : ∃ v o A, a.net q = some ⟨v, 0, 0, 16⟩ ∧ Code v base l1 ∧ First l1 l2 rd1 B1 s0 v o A ∧ ∀ c, o = some c → c < 16 ∧ c ≠ q ∧ ∃ R, a.net c = some R := by
  cases h with
  | @one v m h =>
    cases h with
    | mail t u C R w => exact ⟨v, none, [], by rw [t]; exact if_pos rfl, C, .mail R w, nofun⟩
    | child t u C R w => exact ⟨v, none, [], by rw [t]; exact if_pos rfl, C, .child R w, nofun⟩
  | @two k v T A1 A2 x m n ne lt f =>
    refine ⟨v, some k, A1, by rw [f.net]; exact pair_q, ?_⟩
    have pe : ∀ c, some k = some c → c < 16 ∧ c ≠ q ∧ ∃ R, a.net c = some R := fun c e => by cases e; exact ⟨lt, ne, T, by rw [f.net]; exact pair_c ne⟩
    cases f.pre1 with
    | data C R w => exact ⟨C, .data R w, pe⟩
    | run F => exact ⟨F.code, .run F.rts F.on, pe⟩
/-- **Every step keeps `Lit`** -/
theorem Tells.lit {y : Nat} (h : Tells l1 l2 rd1 rd2 B1 B2 s0 q R0 W0 a) (c : Change y a b d) (i : Lit l1 q a) : Lit l1 q b := by
  obtain ⟨v, o, A, tq, C, F, pe⟩ := Tells.first h
  have hq : a.net q ≠ none := by rw [tq]; nofun
  have l := i v 0 0 16 tq
  intro v' p n o_ tb
  by_cases e : y = q
  · subst e
    cases c with
    | op u _ _ _ h1 => exact .inl (h1 y hq u)
    | device u _ h1 => exact .inl (h1 y hq u)
    | @call T' e u t' cs g w Mk =>
      cases tq.symm.trans t'
      obtain ⟨n6, e8 | ⟨v2, e2, B⟩⟩ := X.after_call F C tq cs g pe
      · exact .inl (Mk.self n6 (by show v.st.g 0 ≠ 10; rw [e8]; decide)).1
      · cases tb.symm.trans e2; exact .inr B
  · have same : b.net q = some ⟨v, 0, 0, 16⟩ := by
      cases c with
      | op _ _ _ g => exact g.spares e tq rfl
      | device _ e => rw [e]; exact tq
      | call _ _ _ g => exact g.spares e tq rfl
    have up : a.up q → b.up q := by
      cases c with
      | op _ _ _ _ h1 => exact h1 q hq
      | device _ _ h1 => exact h1 q hq
      | call _ _ _ _ _ Mk => exact (Mk.others q (Ne.symm e) hq).1
    cases tb.symm.trans same
    exact l.imp up id
/-- the next call of the process `q` isn't the question for sleep -/
def _root_.Many.Moment.Wide (l : List Nat) (q : Nat) (a : Moment) : Prop := ∀ v p n o, a.net q = some ⟨v, p, n, o⟩ → Bright l v
/-- this is so until that call -/
theorem Tells.wide (S : Starts l1 l2 s0) {y : Nat} (h : Tells l1 l2 rd1 rd2 B1 B2 s0 q R0 W0 a) (c : Change y a b d) (i : a.Wide l1 q) (no : y = q → d ≠ .call) : b.Wide l1 q := by
  obtain ⟨v, o, A, tq, C, F, pe⟩ := Tells.first h
  have B := i v 0 0 16 tq
  intro v' p n o_ tb
  by_cases e : y = q
  · subst e
    cases c with
    | @op T' u t' nc g h1 h2 =>
      cases tq.symm.trans t'
      have ro : ∀ j, j < l1.length → v.wr (W (base + j)) = false := fun j hj => code_ro X.a.len S.ro (by cases F with | mail R => exact .inl R | child R => exact .inr (.inl R) | data R => exact .inr (.inl R) | run R => exact .inr (.inr R)) hj
      rcases way_op tq C ro B g with h | ⟨_, st, ip, e, C', w'⟩
      · exact absurd (h.1.calls C) nc
      · have : b.net y = some ⟨{ v with st := st, ip := ip }, 0, 0, 16⟩ := by rw [e]; exact put_same
        cases tb.symm.trans this; exact w'
    | device u e h1 h2 => rw [e] at tb; cases tq.symm.trans tb; exact B
    | call => exact absurd rfl (no rfl)
  · have same : b.net q = some ⟨v, 0, 0, 16⟩ := by
      cases c with
      | op _ _ _ g => exact g.spares e tq rfl
      | device _ e => rw [e]; exact tq
      | call _ _ _ g => exact g.spares e tq rfl
    cases tb.symm.trans same; exact B
/-- **Every step keeps `Alert`, but the question for a character** -/
theorem Tells.alert (S : Starts l1 l2 s0) {y : Nat} (h : Tells l1 l2 rd1 rd2 B1 B2 s0 q R0 W0 a) (c : Change y a b d) (i : Alert l1 q a) (no : y = q → d = .call → ∀ T, a.net q = some T → T.v.st.g 0 ≠ 8) : Alert l1 q b := by
  obtain ⟨v, o, A, tq, C, F, pe⟩ := Tells.first h
  have hq : a.net q ≠ none := by rw [tq]; nofun
  obtain ⟨up, l⟩ := i
  have l := l v 0 0 16 tq
  by_cases e : y = q
  · subst e
    cases c with
    | @op T' u t' nc g h1 h2 w =>
      refine ⟨h1 y hq u, fun v' p n o_ tb => l.imp (h2 y hq).1 fun B => ?_⟩
      exact Tells.wide X S h (.op u t' nc g h1 h2 w) (fun v2 p2 n2 _ t2 => by cases tq.symm.trans t2; exact B) (fun _ => nofun) v' p n o_ tb
    | device u e h1 h2 => exact ⟨h1 y hq u, fun v' p n o_ tb => by rw [e] at tb; cases tq.symm.trans tb; exact l.imp (h2 y hq).1 id⟩
    | @call T' e u t' cs g w Mk =>
      cases tq.symm.trans t'
      obtain ⟨n6, e8 | ⟨v2, e2, B⟩⟩ := X.after_call F C tq cs g pe
      · exact absurd e8 (no rfl rfl _ tq)
      refine ⟨?_, fun v' p n o_ tb => by cases tb.symm.trans e2; exact .inr B⟩
      by_cases ten : v.st.g 0 = 10
      · exact Mk.nap ten (l.resolve_right fun B => B.at_call C cs ten)
      · exact (Mk.self n6 ten).1
  · have same : b.net q = some ⟨v, 0, 0, 16⟩ := by
      cases c with
      | op _ _ _ g => exact g.spares e tq rfl
      | device _ e => rw [e]; exact tq
      | call _ _ _ g => exact g.spares e tq rfl
    have un : (a.up q → b.up q) ∧ (a.note q → b.note q) := by
      cases c with
      | op _ _ _ _ h1 h2 => exact ⟨h1 q hq, (h2 q hq).1⟩
      | device _ _ h1 h2 => exact ⟨h1 q hq, (h2 q hq).1⟩
      | call _ _ _ _ _ Mk => exact Mk.others q (Ne.symm e) hq
    exact ⟨un.1 up, fun v' p n o_ tb => by cases tb.symm.trans same; exact l.imp un.2 id⟩
omit X in
/-- as long as it is alert, somebody is awake after each turn -/
theorem Tells.goes {y : Nat} (h : Tells l1 l2 rd1 rd2 B1 B2 s0 q R0 W0 a) (i : Alert l1 q a) (r : ∃ T, a.net y = some T ∧ (d = .call → T.v.calls)) : Goes y a d := by
  obtain ⟨v, o, A, tq, C, F, pe⟩ := Tells.first h
  obtain ⟨up, l⟩ := i
  have l := l v 0 0 16 tq
  by_cases e : y = q
  · subst e
    by_cases c : d = .call
    · obtain ⟨T, t, cs⟩ := r
      cases tq.symm.trans t
      have cs := cs c
      refine .inr (.inr ⟨_, tq, ?_, fun ten => l.resolve_right fun B => B.at_call C cs ten⟩)
      show v.st.g 0 ≠ 6
      cases F with
      | mail _ w => rw [show v.st.g 0 = 1 from (On.at_call C cs w).2.1]; decide
      | child _ w => rw [show v.st.g 0 = 0 from (On.at_call C cs w).2.1]; decide
      | data _ w => rw [show v.st.g 0 = 1 from (On.at_call C cs w).2.1]; decide
      | run _ w =>
        rcases (On.at_call C cs w).2 with ⟨_, _, _, _, ⟨_, g0⟩ | ⟨_, g0⟩⟩ | ⟨_, _, _, _, _, g0, _⟩ <;> (dsimp only at g0; rw [g0]; decide)
    · exact .inr (.inl c)
  · exact .inl ⟨q, Ne.symm e, by rw [tq]; nofun, up⟩

/-! ## Part 4. It asks, and all comes out -/
variable {r : List Nat} {F1 F2 : List Nat → List Nat} {c y : Nat}
omit X in
/-- **All sleep**: the process `y` runs and asks for sleep, there is no note for it, and nobody else is awake -/
def _root_.Many.Moment.Dozing (a : Moment) (y : Nat) : Prop := ∃ T, a.net y = some T ∧ T.v.calls ∧ T.v.st.g 0 = 10 ∧ ¬ a.note y ∧ ∀ x, x ≠ y → a.net x ≠ none → ¬ a.up x
/-- **When all sleep, all is out**: everything that the two functions say about what has been read has been written -/
theorem Tells.rests (Y1 : Says F1 B1) (Y2 : Says F2 B2) (h : Tells l1 l2 rd1 rd2 B1 B2 s0 q R0 W0 a) (z : a.Dozing y) : ∃ i, read a.wire = R0 ++ i ∧ Out F1 F2 i W0 a := by
  obtain ⟨T0, t0, cs, g0, nt, no⟩ := z
  cases h with
  | @one v m h =>
    have t : a.net = alone q v := by cases h <;> assumption
    rw [t] at t0; unfold alone at t0
    split at t0
    · cases t0
      cases h with
      | mail _ _ C _ w => rw [show (Task.mk v 0 0 16).v.st.g 0 = 1 from (On.at_call C cs w).2.1] at g0; exact absurd g0 (by decide)
      | child _ _ C _ w => rw [show (Task.mk v 0 0 16).v.st.g 0 = 0 from (On.at_call C cs w).2.1] at g0; exact absurd g0 (by decide)
    · cases t0
  | @two k v T A1 A2 x m n ne lt f =>
    have tq : a.net q = some ⟨v, 0, 0, 16⟩ := by rw [f.net]; exact pair_q
    have tk : a.net k = some T := by rw [f.net]; exact pair_c ne
    have f' : Two l1 l2 rd1 rd2 B1 B2 s0 q k (gots A1) R0 W0 v T A1 A2 x m n a := ⟨f.net, f.pre1, f.code, f.pre2, f.pass, f.reads, f.writes, List.prefix_rfl, f.all⟩
    have fin : (∃ z, B1 A1 (z, W getA)) → T.len = 1 → ∃ i, read a.wire = R0 ++ i ∧ Out F1 F2 i W0 a := fun ⟨z, b⟩ o => ⟨_, f.reads, f'.out_open Y1 Y2 o (by rw [Y1.whole b]; exact Nat.le_refl _)⟩
    by_cases e : y = q
    · subst e
      cases tq.symm.trans t0
      have o : T.len = 1 := (f.pre2.len.resolve_left fun h => no k ne (by rw [tk]; nofun) (f.pre2.up h.1)).1
      cases f.pre1 with
      | data C _ w => rw [show (Task.mk v 0 0 16).v.st.g 0 = 1 from (On.at_call C cs w).2.1] at g0; exact absurd g0 (by decide)
      | run F =>
        rcases (F.on.at_call F.code cs).2 with ⟨z, b, _⟩ | ⟨_, _, _, _, _, g3, _⟩
        · exact fin ⟨z, b⟩ o
        · dsimp only at g3 g0; rw [g3] at g0; exact absurd g0 (by decide)
    by_cases e' : y = k
    · subst e'
      cases tk.symm.trans t0
      have nq : ¬ a.up q := no q (Ne.symm ne) (by rw [tq]; nofun)
      have g1 : ∃ z, B1 A1 (z, W getA) := by
        cases f.pre1 with
        | data _ _ _ u => exact absurd u nq
        | run F => exact F.asks nq
      refine fin g1 ?_
      cases f.pre2 with
      | mail _ _ _ w => rw [show T0.v.st.g 0 = 1 from (On.at_call f.code cs w).2.1] at g0; exact absurd g0 (by decide)
      | data _ _ _ w => rw [show T0.v.st.g 0 = 1 from (On.at_call f.code cs w).2.1] at g0; exact absurd g0 (by decide)
      | run F =>
        cases F with
        | run _ _ _ w => rcases On.at_call f.code cs w with ⟨_, _, _, _, _, g, _⟩ | ⟨_, _, _, _, _, g, _⟩ <;> (dsimp only at g; rw [g] at g0; exact absurd g0 (by decide))
        | late _ _ n => exact absurd n nt
        | soon _ _ _ _ p => exact absurd cs (X.fresh_no_call f.code p)
        | waits o => exact o
    · rw [f.net] at t0; unfold pair at t0; rw [if_neg e, if_neg e'] at t0; cases t0
/-- **All that the first program has to send has been sent, and now it asks for a character**: after at most `c` calls of its own.  `r`: what it has read until now -/
inductive Last (l1 l2 : List Nat) (rd1 rd2 : Word → Bool) (B1 B2 : List Ask → St × Word → Prop) (s0 : View) (q : Nat) (F1 : List Nat → List Nat) (r R0 W0 : List Nat) (c : Nat) (a : Moment) : Prop
  | one {v : View} {m : Nat} : r = [] → (F1 []).length = 0 → One l1 l2 s0 q R0 W0 v a m → (m = 6 ∧ 5 ≤ c ∨ m = 5 ∧ 4 ≤ c) → Last l1 l2 rd1 rd2 B1 B2 s0 q F1 r R0 W0 c a
  | two {k : Nat} {v : View} {T : Task} {A1 A2 : List Ask} {x : List Nat} {m n : Nat} : k ≠ q → k < 16 → Two l1 l2 rd1 rd2 B1 B2 s0 q k r R0 W0 v T A1 A2 x m n a → gots A1 = r → (F1 r).length ≤ (puts A1).length → (m = 1 ∧ 3 ≤ c ∨ m = 0 ∧ (2 ≤ c ∨ 1 ≤ c ∧ a.Wide l1 q)) →
      Last l1 l2 rd1 rd2 B1 B2 s0 q F1 r R0 W0 c a
omit X in
theorem Two.tells {T : Task} {A1 A2 : List Ask} {x : List Nat} {m n : Nat} (f : Two l1 l2 rd1 rd2 B1 B2 s0 q k r R0 W0 v T A1 A2 x m n a) (ne : k ≠ q) (lt : k < 16) : Tells l1 l2 rd1 rd2 B1 B2 s0 q R0 W0 a := .two ne lt ⟨f.net, f.pre1, f.code, f.pre2, f.pass, f.reads, f.writes, List.nil_prefix, f.all⟩
omit X in
theorem Last.tells (h : Last l1 l2 rd1 rd2 B1 B2 s0 q F1 r R0 W0 c a) : Tells l1 l2 rd1 rd2 B1 B2 s0 q R0 W0 a := by
  cases h with
  | one _ _ h => exact .one h
  | two ne lt f => exact f.tells ne lt
omit X in
theorem Last.reads (h : Last l1 l2 rd1 rd2 B1 B2 s0 q F1 r R0 W0 c a) : read a.wire = R0 ++ r := by
  cases h with
  | one e _ h => rw [e, List.append_nil]; cases h <;> assumption
  | two _ _ f e => rw [← e]; exact f.reads
/-- it gets to its next call by itself -/
theorem Last.toward (S : Starts l1 l2 s0) (h : Last l1 l2 rd1 rd2 B1 B2 s0 q F1 r R0 W0 c a) : ∃ T, a.net q = some T ∧ T.len = 0 ∧ Toward T := by
  cases h with
  | one _ _ h => obtain ⟨t, _, w⟩ := One.toward X S h; exact ⟨_, by rw [t]; exact if_pos rfl, rfl, w⟩
  | two ne _ f => exact ⟨_, by rw [f.net]; exact pair_q, rfl, Pre1.toward X S f.pre1⟩
/-- **Nothing changes that** as long as it doesn't call, and nothing has been read -/
theorem Last.keep (S : Starts l1 l2 s0) (Ro : Room s0) (h : Last l1 l2 rd1 rd2 B1 B2 s0 q F1 r R0 W0 c a) (ch : Change y a b d) (nc : y = q → d ≠ .call) (same : read b.wire = read a.wire) : Last l1 l2 rd1 rd2 B1 B2 s0 q F1 r R0 W0 c b := by
  have te := h.tells
  have rr := h.reads
  cases h with
  | one e e1 h m =>
    obtain ⟨h1, h2⟩ := One.step X (rd1 := rd1) (rd2 := rd2) (B1 := B1) (B2 := B2) S Ro h ch
    obtain ⟨_, h⟩ := h1 fun e => nc (h2 e).1 e
    exact .one e e1 h m
  | two ne lt f e l m =>
    have cnt := fun h => m.imp id fun m => And.imp id (Or.imp id (And.imp id fun w => Tells.wide X S te ch w h)) m
    rcases f.who ch with rfl | rfl | rfl
    · rcases Two.first X S Ro ne lt f ch with ⟨v', A1', m', f', p, lm, em, _⟩ | ⟨dc, _⟩
      · have g : gots A1' = r := by have := f'.reads; rw [same, rr] at this; exact (List.append_cancel_left this).symm
        cases em (nc rfl)
        exact .two ne lt f' g (by rw [p]; exact l) (cnt nc)
      · exact absurd dc (nc rfl)
    · obtain ⟨T', A2', x', n', f', _⟩ := Two.second X Ro ne f ch
      exact .two ne lt f' e l (cnt nc)
    · exact .two ne lt (f.still ne ch) e l (cnt nc)
/-- **Each call brings it nearer to the question** -/
theorem Last.calls (S : Starts l1 l2 s0) (Ro : Room s0) (Y1 : Says F1 B1) (h : Last l1 l2 rd1 rd2 B1 B2 s0 q F1 r R0 W0 (c + 1) a) (ch : Change q a b .call) (n8 : ∀ T, a.net q = some T → T.v.st.g 0 ≠ 8) (same : read b.wire = read a.wire) : Last l1 l2 rd1 rd2 B1 B2 s0 q F1 r R0 W0 c b := by
  have te := h.tells
  have rr := h.reads
  have wide : b.Wide l1 q := by
    obtain ⟨v, o, A, tq, C, F, pe⟩ := Tells.first te
    intro v' p n o_ tb
    cases ch with
    | @call T' e u t' cs g w Mk =>
      cases tq.symm.trans t'
      obtain ⟨_, e8 | ⟨v2, e2, B⟩⟩ := X.after_call F C tq cs g pe
      · exact absurd e8 (n8 _ tq)
      · cases tb.symm.trans e2; exact B
  cases h with
  | one e e1 h m =>
    subst e
    rcases ((One.step X (rd1 := rd1) (rd2 := rd2) (B1 := B1) (B2 := B2) S Ro h ch).2 rfl).2 with ⟨rfl, _, h⟩ | ⟨rfl, _, _, _, ne, lt, h⟩
    · exact .one rfl e1 h (.inr ⟨rfl, by omega⟩)
    · exact .two ne lt h rfl (by rw [e1]; exact Nat.zero_le _) (.inl ⟨rfl, by omega⟩)
  | @two k v T A1 A2 x m n ne lt f e l m0 =>
    rcases Two.first X S Ro ne lt f ch with ⟨v', A1', m', f', p, lm, _, em⟩ | ⟨_, v', T', A1', x', n', f', p, _, rfl, _⟩
    · have g : gots A1' = r := by have := f'.reads; rw [same, rr] at this; exact (List.append_cancel_left this).symm
      obtain ⟨rfl, _⟩ := em rfl
      refine .two ne lt f' g (by rw [p]; exact l) (.inr ⟨rfl, ?_⟩)
      rcases m0 with ⟨_, h⟩ | ⟨rfl, h | ⟨_, w⟩⟩
      · exact .inl (by omega)
      · exact .inr ⟨by omega, wide⟩
      · -- it can only ask for a character, since there is nothing left to send
        exfalso
        have tq : a.net q = some ⟨v, 0, 0, 16⟩ := by rw [f.net]; exact pair_q
        have p1 := f.pre1
        cases p1 with
        | run F =>
          cases ch with
          | call _ t' cs =>
            cases tq.symm.trans t'
            obtain ⟨kd, ⟨_, _, _, _, ⟨_, g0⟩ | ⟨_, g0⟩⟩ | ⟨z, b1, mz, N, ip, _⟩⟩ := F.on.at_call F.code cs
            · exact n8 _ tq g0
            · exact (w v 0 0 16 tq).at_call F.code cs g0
            · obtain ⟨_, b'⟩ := has_a (X.a6 F.rts kd b1 mz N ip).weak
              have := (Y1.part b').length_le
              rw [puts_app, gots_app, List.length_append, show gots [Ask.put ((z.g 5).toNat % 2 ^ 32)] = [] from rfl, List.append_nil, e] at this
              have : (puts A1).length + 1 ≤ (F1 r).length := this
              omega
    · exfalso
      have g : gots A1' = r := by have := f'.reads; rw [same, rr] at this; exact (List.append_cancel_left this).symm
      have := (f'.pre1.has Y1).length_le
      rw [g] at this; omega
omit X in
/-- `Tells.far` for a part of what has been read -/
theorem Tells.far_of (Y1 : Says F1 B1) (Y2 : Says F2 B2) (h : Tells l1 l2 rd1 rd2 B1 B2 s0 q R0 W0 a) (pr : R0 ++ r <+: read a.wire) :
    ∃ o p, written a.wire = W0 ++ o ∧ o <+: F2 p ∧ Far l1 l2 rd1 rd2 B1 B2 s0 q F1 F2 r R0 W0 (3 * ((F1 r).length - p.length) + 6 + ((F2 (F1 r)).length - o.length)) a := by
  cases h with
  | @one v m h =>
    have : m ≤ 6 ∧ read a.wire = R0 ∧ written a.wire = W0 := by cases h <;> exact ⟨by decide, by assumption, by assumption⟩
    obtain rfl : r = [] := by rw [this.2.1] at pr; have := pr.length_le; rw [List.length_append] at this; exact List.eq_nil_of_length_eq_zero (by omega)
    exact ⟨[], [], by rw [this.2.2]; exact (List.append_nil _).symm, List.nil_prefix, .one rfl h (by show _ ≤ 3 * ((F1 []).length - 0) + 6 + ((F2 (F1 [])).length - 0); omega)⟩
  | @two k v T A1 A2 x m n ne lt f =>
    have p2 : gots A2 <+: puts A1 := by rw [f.pass]; exact List.prefix_append _ _
    have m1 : m ≤ 1 := by cases f.pre1 <;> decide
    have n3 : n ≤ 3 := by
      cases f.pre2 with
      | mail => decide
      | data => decide
      | run F => cases F <;> decide
    have has : r <+: gots A1 := by rw [f.reads] at pr; exact (List.prefix_append_right_inj _).1 pr
    exact ⟨puts A2, puts A1, f.writes, (f.pre2.has Y2).trans (Y2.mono p2), .two ne lt ⟨f.net, f.pre1, f.code, f.pre2, f.pass, f.reads, f.writes, has, f.all⟩ (by omega)⟩
omit X in
/-- when all that has been read is out, the first program has sent all: for that the second one has to write something for each character (`st`) -/
theorem Tells.last (Y1 : Says F1 B1) (Y2 : Says F2 B2) (st : ∀ {u v}, u <+: v → (F2 v).length ≤ (F2 u).length → v.length ≤ u.length) (h : Tells l1 l2 rd1 rd2 B1 B2 s0 q R0 W0 a) (e : read a.wire = R0 ++ r) (o : Out F1 F2 r W0 a) :
    Last l1 l2 rd1 rd2 B1 B2 s0 q F1 r R0 W0 5 a := by
  obtain ⟨w, ew, ow⟩ := o
  cases h with
  | @one v m h =>
    have : (m = 6 ∨ m = 5) ∧ read a.wire = R0 ∧ written a.wire = W0 := by cases h <;> exact ⟨by decide, by assumption, by assumption⟩
    obtain rfl : r = [] := by rw [this.2.1] at e; have := congrArg List.length e; rw [List.length_append] at this; exact List.eq_nil_of_length_eq_zero (by omega)
    have w0 : w.length = 0 := by rw [this.2.2] at ew; have := congrArg List.length ew; rw [List.length_append] at this; omega
    have l1 := ow.length_le
    exact .one rfl (by have := st (u := []) (v := F1 []) List.nil_prefix (by omega); exact Nat.le_zero.1 this) h (by omega)
  | @two k v T A1 A2 x m n ne lt f =>
    have g : gots A1 = r := by rw [f.reads] at e; exact List.append_cancel_left e
    have m1 : m ≤ 1 := by cases f.pre1 <;> decide
    obtain rfl : w = puts A2 := by rw [f.writes] at ew; exact (List.append_cancel_left ew).symm
    refine .two ne lt ⟨f.net, f.pre1, f.code, f.pre2, f.pass, f.reads, f.writes, by rw [g]; exact List.prefix_rfl, f.all⟩ g ?_ (by omega)
    have p2 : gots A2 <+: puts A1 := by rw [f.pass]; exact List.prefix_append _ _
    have a1 := f.pre1.has Y1
    rw [g] at a1
    have l1 := ow.length_le
    have l2 := (f.pre2.has Y2).length_le
    exact Nat.le_trans (st (p2.trans a1) (by omega)) p2.length_le
section
variable {K L : Nat} {s : Nat → Moment} {run : Nat → Nat → Prop} {w : Nat → Nat → Deed} {t : Nat → Nat} {ty : Nat → List Nat} {rang : Nat → Prop} {wt : List Nat} {j0 j1 B : Nat}
/-- what is known after the interrupt, until the text `wt` has been read: its last character is in the port -/
structure After (l1 l2 : List Nat) (rd1 rd2 : Word → Bool) (B1 B2 : List Ask → St × Word → Prop) (s0 : View) (q : Nat) (R0 W0 : List Nat) (s : Nat → Moment) (ty : Nat → List Nat) (wt : List Nat) (i : Nat) : Prop where
  tells : Tells l1 l2 rd1 rd2 B1 B2 s0 q R0 W0 (s i)
  alert : Alert l1 q (s i)
  there : wt <+: ty i
  not_yet : (read (s i).wire).length < wt.length
theorem After.step (S : Starts l1 l2 s0) (Ro : Room s0) (Li : Listens L s run w t ty rang) {i j x : Nat} (h : After l1 l2 rd1 rd2 B1 B2 s0 q R0 W0 s ty wt i) (rx : run i x) (N : Next L run t i j) (ch : Change x (s i) (s j) (w x i)) :
    After l1 l2 rd1 rd2 B1 B2 s0 q R0 W0 s ty wt j ∨ wt.length ≤ (read (s j).wire).length := by
  have big : t j < L := by have := N.few; have := N.big; omega
  by_cases d : wt.length ≤ (read (s j).wire).length
  · exact .inr d
  refine .inl ⟨Tells.step X S Ro h.tells ch, Tells.alert X S h.tells ch h.alert fun e c T tq g8 => ?_, h.there.trans (Li.typed (Nat.le_of_lt N.lt) big), by omega⟩
  subst e
  have := Li.hears rx N c tq g8 (by have := h.there.length_le; have := h.not_yet; omega)
  have := (Li.last (i := i) (by have := N.big; omega)).2
  have := h.there.length_le
  omega
omit X in
theorem After.same (Li : Listens L s run w t ty rang) {i j : Nat} (le : i ≤ j) (big : t j < L) (ti : t i < L) (h : After l1 l2 rd1 rd2 B1 B2 s0 q R0 W0 s ty wt i) (h' : After l1 l2 rd1 rd2 B1 B2 s0 q R0 W0 s ty wt j) : read (s j).wire = read (s i).wire := by
  have a := (Li.last ti).2
  have b := h.there.length_le
  have c := h'.not_yet
  exact ((Li.reads le big).eq_of_length_le (by omega)).symm
/-- **What is typed is fetched**: the last character of the text `wt` is in the port, and the port interrupts a program (`ring`).  Then, from any moment `a` on at which the text has been typed, and before `c + 5` more calls have been made, all of it has been read.  `c`: a bound for the calls until all is out that had been read before; `B`: for the turns until somebody runs after the interrupt and after `a` -/
theorem Pipe.fetches (S : Starts l1 l2 s0) (Ro : Room s0) (Y1 : Says F1 B1) (Y2 : Says F2 B2) (st : ∀ {u v}, u <+: v → (F2 v).length ≤ (F2 u).length → v.length ≤ u.length) (F : Fair K L s run w t) (Li : Listens L s run w t ty rang)
    (inv : ∀ {i}, (∃ x, run i x) → t i < L → Tells l1 l2 rd1 rd2 B1 B2 s0 q R0 W0 (s i) ∧ Lit l1 q (s i)) {a : Nat} (ra : ∃ x, run a x) (wa : wt <+: ty a) (ring : rang j0) (un0 : (read (s j0).wire).length < wt.length) (w0 : wt <+: ty j0)
    (cnt : ∀ {i o p}, R0 ++ i <+: wt → written (s a).wire <+: W0 ++ o → o <+: F2 p → 3 * ((F1 i).length - p.length) + 6 + ((F2 (F1 i)).length - o.length) ≤ c) (ta : t a ≤ B) (tr : t j0 + 1 ≤ B) (big : B + (c + 5) * (16 * (K + 1)) + 1 < L) :
    ∃ j, a ≤ j ∧ (∃ x, run j x) ∧ t j ≤ B + (c + 5) * (16 * (K + 1)) ∧ wt <+: read (s j).wire := by
  have en : ∀ {i j}, i ≤ j → t j < L → wt <+: ty i → wt.length ≤ (read (s j).wire).length → wt <+: read (s j).wire := fun {i j} le b h l => List.prefix_of_prefix_length_le (h.trans (Li.typed le b)) (Li.last b).1 l
  -- along the run
  have along : ∀ {i j}, i ≤ j → (∃ x, run i x) → (∃ x, run j x) → t j + 1 < L → After l1 l2 rd1 rd2 B1 B2 s0 q R0 W0 s ty wt i → After l1 l2 rd1 rd2 B1 B2 s0 q R0 W0 s ty wt j ∨ wt.length ≤ (read (s j).wire).length := fun {i j} le ri rj b h =>
    F.along (Q := fun j => wt.length ≤ (read (s j).wire).length) (fun le b h => Nat.le_trans h (Li.reads le b).length_le) (fun {i x} h rx b => by
      obtain ⟨_, T, tx, d⟩ := F.awake b rx
      exact Tells.goes h.tells h.alert ⟨T, tx, fun c => by rw [c] at d; rcases d with d | d | ⟨d, _⟩; (cases d); (exact d.2); (cases d)⟩) (fun h rx N ch => h.step X S Ro Li rx N ch) _ rfl le ri rj b h
  have tB : B + 1 < L := by omega
  -- the first turn after the interrupt
  obtain ⟨q0, r0, d0⟩ := Li.device ring (by omega)
  obtain ⟨j1, l1', r1, no, fw, _, ch⟩ := F.next r0 (by omega) (by rw [d0]; exact .inr (.inl nofun))
  have N1 : Next L run t j0 j1 := ⟨l1', r1, no, fw, by omega⟩
  obtain ⟨te, li⟩ := inv ⟨q0, r0⟩ (by omega)
  have A1 : After l1 l2 rd1 rd2 B1 B2 s0 q R0 W0 s ty wt j1 := by
    rw [d0] at ch
    have te1 := Tells.step X S Ro te ch
    cases ch with
    | device _ e _ _ wi =>
      obtain ⟨v, o, A, tq, _⟩ := Tells.first te
      have tq1 : (s j1).net q = some ⟨v, 0, 0, 16⟩ := by rw [e]; exact tq
      obtain ⟨b1, b2⟩ := Li.wakes ring N1 q (by rw [tq]; nofun) (by rw [tq1]; nofun)
      exact ⟨te1, ⟨b1, fun v' p n o_ tb => by cases tb.symm.trans tq1; exact (li v 0 0 16 tq).imp b2 id⟩, w0.trans (Li.typed (Nat.le_of_lt l1') (by omega)), by rw [wi]; exact un0⟩
  -- the later one of this and `a`
  obtain ⟨i1, ai, ri, ti, A⟩ : ∃ i, a ≤ i ∧ (∃ x, run i x) ∧ t i ≤ B ∧ (After l1 l2 rd1 rd2 B1 B2 s0 q R0 W0 s ty wt i ∨ wt.length ≤ (read (s i).wire).length) := by
    by_cases h : a ≤ j1
    · exact ⟨j1, h, r1, by omega, .inl A1⟩
    · exact ⟨a, Nat.le_refl _, ra, ta, along (by omega) r1 ra (by omega) A1⟩
  rcases A with A | d
  rotate_left
  · exact ⟨i1, ai, ri, by omega, en ai (by omega) wa d⟩
  -- until all that has been read is out
  obtain ⟨i, o, p, e1, e2, p1, p2, Fa⟩ := A.tells.far Y1 Y2
  have iw : R0 ++ i <+: wt := by rw [← e1]; exact List.prefix_of_prefix_length_le (Li.last (by omega)).1 A.there (Nat.le_of_lt A.not_yet)
  have cn := cnt iw (by rw [← e2]; exact Li.writes ai (by omega)) p2
  have m1 : (c + 5) * (16 * (K + 1)) = c * (16 * (K + 1)) + 5 * (16 * (K + 1)) := Nat.add_mul _ _ _
  obtain ⟨j2, l2', r2, t2, ou⟩ := X.flows S Ro Y1 Y2 F (Fa.more cn) ri (by omega)
  rcases along l2' ri r2 (by omega) A with A2 | d
  rotate_left
  · exact ⟨j2, by omega, r2, by omega, en (Nat.le_trans ai l2') (by omega) wa d⟩
  have L2 := A2.tells.last Y1 Y2 st ((A.same Li l2' (by omega) (by omega) A2).trans e1) ou
  -- and then until it asks
  obtain ⟨j3, l3, r3, t3, g⟩ := F.ranks_at (Rank := fun c j => wt.length ≤ (read (s j).wire).length ∨ After l1 l2 rd1 rd2 B1 B2 s0 q R0 W0 s ty wt j ∧ Last l1 l2 rd1 rd2 B1 B2 s0 q F1 i R0 W0 c (s j)) (Goal := fun j => wt.length ≤ (read (s j).wire).length)
    (fun h => h.resolve_right fun ⟨_, h⟩ => by cases h <;> omega) (fun {c i'} h ri' b => by
      rcases h with h | ⟨A, h⟩
      · exact .inl h
      refine .inr ⟨q, fun j => After l1 l2 rd1 rd2 B1 B2 s0 q R0 W0 s ty wt j ∧ Last l1 l2 rd1 rd2 B1 B2 s0 q F1 i R0 W0 (c + 1) (s j), ⟨A, h⟩, fun ⟨A, h⟩ => ⟨A.alert.1, h.toward X S⟩, fun {i j x} ⟨A, h⟩ rx N ch nc => ?_, fun ⟨A, h⟩ _ tq cs => A.tells.goes A.alert ⟨_, tq, fun _ => cs⟩, fun {i j} ⟨A, h⟩ rq N dc ch => ?_⟩
      · have := N.few; have := N.big
        rcases A.step X S Ro Li rx N ch with A' | d
        · exact .inl ⟨A', h.keep X S Ro ch nc (A.same Li (Nat.le_of_lt N.lt) (by omega) (by omega) A')⟩
        · exact .inr (.inl d)
      · have := N.few; have := N.big
        rw [← dc] at ch
        rcases A.step X S Ro Li rq N ch with A' | d
        · refine .inr (.inr ⟨A', h.calls X S Ro Y1 (by rw [← dc]; exact ch) (fun T tq g8 => ?_) (A.same Li (Nat.le_of_lt N.lt) (by omega) (by omega) A')⟩)
          have := Li.hears rq N dc tq g8 (by have := A.there.length_le; have := A.not_yet; omega)
          rw [A.same Li (Nat.le_of_lt N.lt) (by omega) (by omega) A'] at this
          omega
        · exact .inl d) 5 (.inr ⟨A2, L2⟩) r2 (by omega)
  exact ⟨j3, by omega, r3, by omega, en (by omega) (by omega) wa g⟩
/-- **... and comes out**: `r` is what has been read since the beginning when all of the text has been read, and then all that the two functions say about it is written -/
theorem Pipe.pours (S : Starts l1 l2 s0) (Ro : Room s0) (Y1 : Says F1 B1) (Y2 : Says F2 B2) (F : Fair K L s run w t) (Li : Listens L s run w t ty rang) (inv : ∀ {i}, (∃ x, run i x) → t i < L → Tells l1 l2 rd1 rd2 B1 B2 s0 q R0 W0 (s i) ∧ Lit l1 q (s i))
    {a j : Nat} (aj : a ≤ j) (rj : ∃ x, run j x) (wj : R0 ++ r <+: read (s j).wire) (cnt : ∀ {o p}, written (s a).wire <+: W0 ++ o → o <+: F2 p → 3 * ((F1 r).length - p.length) + 6 + ((F2 (F1 r)).length - o.length) ≤ c) (tj : t j ≤ B) (big : B + c * (16 * (K + 1)) < L) :
    ∃ j2, j ≤ j2 ∧ (∃ x, run j2 x) ∧ t j2 ≤ B + c * (16 * (K + 1)) ∧ Out F1 F2 r W0 (s j2) := by
  have tl : t j < L := by have : 0 ≤ c * (16 * (K + 1)) := Nat.zero_le _; omega
  obtain ⟨te, _⟩ := inv rj tl
  obtain ⟨o, p, e2, p2, Fa⟩ := te.far_of Y1 Y2 wj
  obtain ⟨j2, l, r2, t2, ou⟩ := X.flows S Ro Y1 Y2 F (Fa.more (cnt (by rw [← e2]; exact Li.writes aj tl) p2)) rj (by omega)
  exact ⟨j2, l, r2, by omega, ou⟩
end
end
end Many.Piped
#print axioms MIR.Calls.Paging.Process.Trap.Entry.UserCode.user_dozed
#print axioms Many.Piped.Tells.rests
#print axioms Many.Piped.Pipe.fetches
#print axioms Many.Piped.Pipe.pours
