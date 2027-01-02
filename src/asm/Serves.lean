-- SPDX-License-Identifier: LicenseRef-INRIA-CompCert
/-
  What the system calls for processes, memory and messages do, on the machine that executes the bytes in its memory, with a processor that remembers translations.

  `Notices` in Notices.lean has what a program notices of interrupts and of the system calls 5 and 7 to 10.  Here are the others: 0 (a new process), 1 (a page), 2 (a window for a message), 3 (a message) and 4 (a page to execute).
  Two of them concern a second process, which runs before or after the caller does; so what is said here is said about any process at any moment, whether it runs or not: its registers are those of the processor or those that the kernel keeps (`regOf`),
  and what it finds in its memory is what its page tables say, which are bytes of the same memory (`sight`).  For the process that runs, that is what the processor finds, wherever it has the translations from (`Serves.own`).

    Part 1  what is said, in bytes     Part 2  these bytes show a state of Trap.lean (`Shown`)     Part 3  calls, and what follows (`Asked`, `Begun.asked`)     Part 4  the theorems (`Serves`)

  Main theorem: `Begun.serves`, for compiled kernels.  For the running kernel in the finished file see `KernelServes.lean`.
  This file depends on code under INRIA's non-commercial license (see ../README.md).
-/
import Notices
import Served
open Evaluate MIR.Cl MIR.Cl.KernelMain MIR.Calls.Paging MIR.Calls.Paging.Process
open CompCert4Lean CompCert4Lean.Common CompCert4Lean.Common.AST CompCert4Lean.Common.Events CompCert4Lean.Common.Memory CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Lib.Integers
open Machine Lower PlainCalls PlainWorld OutsideNums
open Trap.Entry (Cpu Event)
open Trap.Entry.UserCode (ULay Round Hist Called Kept CStep Phase AlongN Idles entry)
open Trap.Entry.Port (PLay Call onWire Uart)
open Trap.Entry.Tlb (Uses finds)
open OneCpu (Proc XCode Go Act)
open TlbBytes (TFull TStep TLeads Held Current now root)
set_option maxRecDepth 100000
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace KernelRuns
/-- the registers for the second and the third argument -/
abbrev rsi : Reg := 4
abbrev rdx : Reg := 3

/-! ## Part 1. What is said, in bytes -/
/-- **there is a process `q`**: the kernel's table has the frame of its top table -/
def Present (u : ULay) (b : Proc) (q : Nat) : Prop := q < 16 ∧ kword u b (131076 + q) ≠ 0
/-- **What the process `q` finds at the address `va`**, whether it runs or not: what its page tables lead to, by the processor's rules -/
def sight (u : ULay) (b : Proc) (q va : Nat) (a : X86.Acc := .read) : Option Nat := X86.uread (OneCpu.tabs b.st.mem) (kword u b (131076 + q) + 4095) va a
/-- how many frames the page at `va` would cost it: those that the processor doesn't find on its way there, 4 at most -/
def lacks (u : ULay) (b : Proc) (q va : Nat) : Nat := X86.lacking (OneCpu.tabs b.st.mem) 4 (kword u b (131076 + q) + 4095) va
/-- the registers of the program that runs: 16 is the address of its next instruction, 17 its flags -/
def cpuReg (b : Proc) (i : Nat) : Nat := if h : i < 16 then (b.st.g ⟨i, h⟩).toNat else if i = 16 then b.ip.toNat else (b.prog.getD 0).toNat
/-- **the registers of the process `q`**, whether it runs or not: those of the processor, or those that the kernel keeps -/
def regOf (u : ULay) (b : Proc) (q i : Nat) : Nat := if b.cr3 = topOf u b q then cpuReg b i else kword u b (131159 + (q * 18 + i))
theorem regOf_lt (u : ULay) (b : Proc) (q i : Nat) : regOf u b q i < 2 ^ 64 := by
  unfold regOf; split
  · unfold cpuReg; split
    · exact BitVec.isLt _
    · split <;> exact BitVec.isLt _
  · exact OneCpu.rdN_lt _ 8 _
/-- its window for a message, and how many words it has; the kernel's count of its frames -/
def winAt (u : ULay) (b : Proc) (q : Nat) : Nat := kword u b (131092 + q)
def winLen (u : ULay) (b : Proc) (q : Nat) : Nat := kword u b (131108 + q)
/-- **who has used its window since it has opened it**: the number of a process, or 16: nobody.  The kernel has that in five bits of its word about the process -/
def signer (u : ULay) (b : Proc) (q : Nat) : Nat := Trap.author (kword u b (131125 + q))
/-- **who has knocked at it** since it has asked the last time: bit `c` stands for the process `c`.  The kernel has that in 16 bits of its word about the process -/
def knockers (u : ULay) (b : Proc) (q : Nat) : Nat := Trap.named (kword u b (131125 + q))
/-- **who may use its window**: the number of the only process that may, or 16: everybody.  The kernel has that in the last bits of its word about the process -/
def allowed (u : ULay) (b : Proc) (q : Nat) : Nat := Trap.warden (kword u b (131125 + q))
def count (u : ULay) (b : Proc) (q : Nat) : Nat := kword u b (131447 + q)
/-- **its name**: 16 times how many processes with this number there have been, plus the number.  The kernel has that from bit 16 on in another word, which stays when the process is over -/
def title (u : ULay) (b : Proc) (q : Nat) : Nat := kword u b (131463 + q) / 65536 * 16 + q
/-- whether the process `c` has hailed it since it has asked who that is; in bit `c` of the same word -/
def hailedBy (u : ULay) (b : Proc) (q c : Nat) : Bool := (kword u b (131463 + q)).testBit c
/-- none of the processes in `Q` runs.  (A condition on the step from `b` to `b'`, if a program runs in `b`) -/
def Idle (u : ULay) (Q : Nat → Prop) (b _ : Proc) : Prop := ∀ q, Q q → ¬ Who u b q
theorem means_idle {u : ULay} {Q : Nat → Prop} : Means u (Idle u Q) (Idles 0 Q) := fun {b b' c c'} S _ _ _ h q hq w => h q hq (by
  obtain ⟨⟨h1, h2⟩, h3⟩ := w
  have e : kword u b (131076 + q) = num c.h (0 + (131076 + q)) := S.words _ (by omega)
  rw [show 0 + (131076 + q) = 0 + 131076 + q by omega] at e
  exact ⟨h1, by rw [e]; exact h2, by rw [e, S.cr3]; exact h3⟩)

/-! ## Part 2. These bytes show a state of Trap.lean -/
/-- **All that is said here in bytes is what Trap.lean says about the state `m`** -/
structure Shown (u : ULay) (b : Proc) (m : Trap.Mach) : Prop where
  there : ∀ q, Present u b q ↔ live 0 m.h q
  runs : ∀ q, Who u b q ↔ Trap.Running 0 m q
  regs : ∀ {q i}, live 0 m.h q → i < 18 → regOf u b q i = Trap.reg 0 m q i
  cpu : ∀ {i}, i < 18 → cpuReg b i = m.r i
  sees_ : ∀ {q}, live 0 m.h q → ∀ va a, sight u b q va a = Trap.sees 0 m q va a
  cost_ : ∀ {q va}, live 0 m.h q → va < 2 ^ 47 → lacks u b q va = Trap.costs 0 m q va
  at_ : ∀ {q}, q < 16 → winAt u b q = Trap.buf 0 m.h q
  len : ∀ {q}, q < 16 → winLen u b q = Trap.len 0 m.h q
  num_ : ∀ {q}, q < 16 → count u b q = Trap.frames 0 m.h q
  who_ : ∀ {q}, q < 16 → signer u b q = Trap.writer 0 m.h q
  calls_ : ∀ {q}, q < 16 → knockers u b q = Trap.callers 0 m.h q
  may_ : ∀ {q}, q < 16 → allowed u b q = Trap.keeper 0 m.h q
  badge_ : ∀ {q}, q < 16 → kword u b (131463 + q) = Trap.badge 0 m.h q
theorem Mirror.shown {X : X86.PMem} {u : ULay} {b : Proc} {f : Word} {c : Cpu} {m : Trap.Mach} {H0 : FailKAT.Heap MIR.Val} (M : Mirror X u b f c) (F : Trap.Entry.Fine 0 X H0 c m) (h : b.prog = some f) : Shown u b m := by
  have eh : m.h = c.h := F.shows.h
  have w : ∀ i j, i < 131479 → i = j → kword u b i = num m.h j := fun i j hi e => by subst e; rw [eh]; have := M.same.words i hi; rwa [Nat.zero_add] at this
  have hc : b.cr3.toNat = m.c * 4096 := by rw [M.same.cr3]; exact (F.runs M.user).1
  have lv : ∀ q, Present u b q ↔ live 0 m.h q := fun q => by
    constructor
    · intro ⟨a, x⟩; exact ⟨a, by rw [w _ (0 + 131076 + q) (by omega) (by omega)] at x; exact x⟩
    · intro ⟨a, x⟩; exact ⟨a, by rw [w _ (0 + 131076 + q) (by omega) (by omega)]; exact x⟩
  have c3 : ∀ q, q < 16 → kword u b (131076 + q) + 4095 = cr3 0 m.h q := fun q hq => by rw [w _ (0 + 131076 + q) (by omega) (by omega)]; rfl
  have small : ∀ q, live 0 m.h q → cr3 0 m.h q * 4096 < 2 ^ 64 := fun q l => by
    obtain ⟨S, K, I, _⟩ := F.inv
    have l := I.live.1 l
    have := Trap.root_le I.sys.good.1 l
    rw [I.sys.cr3 l]; omega
  have cpu : ∀ {i}, i < 18 → cpuReg b i = m.r i := fun {i} hi => by
    rw [F.shows.r M.user i hi]
    unfold cpuReg Trap.Entry.Cpu.reg
    by_cases a : i < 16
    · rw [dif_pos a, if_pos a]; exact M.same.regs ⟨i, a⟩
    · rw [dif_neg a, if_neg a]
      by_cases e : i = 16
      · rw [if_pos e, if_pos e]; exact M.ip
      · rw [if_neg e, if_neg e, h]; exact M.fl
  have top : ∀ q, live 0 m.h q → (b.cr3 = topOf u b q ↔ m.c = cr3 0 m.h q) := fun q l => by
    unfold topOf; rw [c3 q l.1]
    constructor
    · intro e; have := congrArg BitVec.toNat e; rw [OneCpu.W_nat (small q l), hc] at this; omega
    · intro e; exact BitVec.eq_of_toNat_eq (by rw [OneCpu.W_nat (small q l), hc, e])
  refine ⟨lv, fun q => ?_, fun {q i} l hi => ?_, cpu, fun {q} l va a => ?_, fun {q va} l hv => ?_, fun {q} hq => w _ _ (by omega) (by omega), fun {q} hq => w _ _ (by omega) (by omega), fun {q} hq => w _ _ (by omega) (by omega), fun {q} hq => congrArg Trap.author (w _ _ (by omega) (by omega)), fun {q} hq => congrArg Trap.named (w _ _ (by omega) (by omega)), fun {q} hq => congrArg Trap.warden (w _ _ (by omega) (by omega)), fun {q} hq => w _ _ (by omega) (by omega)⟩
  · constructor
    · intro ⟨a, x, e⟩
      rw [hc, c3 q a] at e
      exact ⟨(lv q).1 ⟨a, x⟩, by omega⟩
    · intro ⟨l, e⟩
      have x := (lv q).2 l
      exact ⟨x.1, x.2, by rw [hc, c3 q x.1, e]⟩
  · have := l.1
    unfold regOf Trap.reg
    by_cases e : m.c = cr3 0 m.h q
    · rw [if_pos e, if_pos ((top q l).2 e)]; exact cpu hi
    · rw [if_neg e, if_neg fun x => e ((top q l).1 x)]; exact w _ _ (by omega) (by omega)
  · unfold sight; rw [c3 q l.1]; exact OneCpu.sight_same M.same F l va a
  · unfold lacks; rw [c3 q l.1]; exact OneCpu.lacks_same M.same F l hv

/-! ## Part 3. Calls, and what follows -/
section
variable {cf : Config.CompilerConfig} {N : Nat} {img : Nat → Nat} {p : X86.Asm.program} {X : X86.PMem} {u : ULay} {y : PLay} {t0 t t1 t' : TFull} {n n' k' : Nat} {e : Event} {Q : Nat → Prop}
variable [End]
/-- **The process `q` calls the kernel, and some time later a program runs**: in `t`, a state that the machine gets to, `q` runs, at an address in the lower half, with the number `nr` of a service in rax, and executes `int 128`.  Then any number of steps follow, of the kernel, of programs and of devices,
    but none of the processes in `Q` runs; and in `t'` a program runs, one of these or another one -/
def Asked (u : ULay) (t0 t t' : TFull) (q nr : Nat) (Q : Nat → Prop) : Prop := ∃ n t1 n' k', RunsT u t0 n t ∧ Interrupted u t (.int 128) t1 ∧ Passes u (Idle u Q) t1 n' k' t' ∧ n + n' < 2 ^ 64 ∧ t'.x.p.prog.isSome ∧
  Who u t.x.p q ∧ t.x.p.ip.toNat < 2 ^ 47 ∧ (t.x.p.st.g rax).toNat = nr
/-- a state in which a program runs shows one of Trap.lean -/
theorem Begun.shows (Bg : Begun cf N img p X u y t0) (R : RunsT u t0 n t) (big : n < 2 ^ 64) (h : t.x.p.prog.isSome) : ∃ m, Shown u t.x.p m ∧ Trap.Reached 0 X (Trap.image 0 img) m ∧ m.c ≠ 0 ∧ ∃ q, Trap.Running 0 m q := by
  obtain ⟨f, ef⟩ := Option.isSome_iff_exists.1 h
  obtain ⟨⟨m1, l, o, s0, c, w, s0', c', Hs, P, M, M', _⟩, _, _⟩ := Bg.later (means_idle (Q := fun _ => False)) R .nil big ef ef
  obtain ⟨_, m, F, _⟩ := OneCpu.user_known Hs M.user
  exact ⟨m, M.shown F ef, F.reached, F.user.1 M.user, (F.runs M.user).2⟩
/-- **Two moments**: the processes that haven't run in between have done nothing -/
theorem Begun.rests_ (Bg : Begun cf N img p X u y t0) (R : RunsT u t0 n t) (P : Passes u (Idle u Q) t n' k' t') (big : n + n' < 2 ^ 64) (h : t.x.p.prog.isSome) (h' : t'.x.p.prog.isSome) :
    ∃ m m', Shown u t.x.p m ∧ Trap.Reached 0 X (Trap.image 0 img) m ∧ Shown u t'.x.p m' ∧ ∀ q, Q q → Trap.Away 0 q m m' := by
  obtain ⟨f, ef⟩ := Option.isSome_iff_exists.1 h
  obtain ⟨f', ef'⟩ := Option.isSome_iff_exists.1 h'
  obtain ⟨⟨m1, l, o, s0, c, w, s0', c', Hs, P, M, M', _⟩, _, _⟩ := Bg.later means_idle R P big ef ef'
  obtain ⟨_, m, F, _⟩ := OneCpu.user_known Hs M.user
  obtain ⟨m', F', A⟩ := Trap.Entry.UserCode.user_rests Hs F M.user P.along M'.user
  exact ⟨m, m', M.shown F ef, F.reached, M'.shown F' ef', A⟩
/-- **Two moments, whatever has happened in between**: a part of a history of Trap.lean -/
theorem Begun.goes_ (Bg : Begun cf N img p X u y t0) (R : RunsT u t0 n t) (P : Passes u (Idle u fun _ => False) t n' k' t') (big : n + n' < 2 ^ 64) (h : t.x.p.prog.isSome) (h' : t'.x.p.prog.isSome) :
    ∃ m m', Shown u t.x.p m ∧ Trap.Reached 0 X (Trap.image 0 img) m ∧ Shown u t'.x.p m' ∧ ∃ acts, Trap.Life 0 m acts m' := by
  obtain ⟨f, ef⟩ := Option.isSome_iff_exists.1 h
  obtain ⟨f', ef'⟩ := Option.isSome_iff_exists.1 h'
  obtain ⟨⟨m1, l, o, s0, c, w, s0', c', Hs, P, M, M', _⟩, _, _⟩ := Bg.later means_idle R P big ef ef'
  obtain ⟨_, m, F, _⟩ := OneCpu.user_known Hs M.user
  obtain ⟨m', F', A⟩ := Trap.Entry.UserCode.user_goes Hs F M.user P.along M'.user
  exact ⟨m, m', M.shown F ef, F.reached, M'.shown F' ef', A⟩
/-- ... and while neither of the two runs, the one waits for the other -/
theorem Begun.waits_ (Bg : Begun cf N img p X u y t0) {q c : Nat} (R : RunsT u t0 n t) (P : Passes u (Idle u (fun x => x = q ∨ x = c)) t n' k' t') (big : n + n' < 2 ^ 64) (h : t.x.p.prog.isSome) (h' : t'.x.p.prog.isSome) :
    ∃ m m', Shown u t.x.p m ∧ Trap.Reached 0 X (Trap.image 0 img) m ∧ Shown u t'.x.p m' ∧ Trap.Expects 0 q c m m' := by
  obtain ⟨f, ef⟩ := Option.isSome_iff_exists.1 h
  obtain ⟨f', ef'⟩ := Option.isSome_iff_exists.1 h'
  obtain ⟨⟨m1, l, o, s0, c, w, s0', c', Hs, P, M, M', _⟩, _, _⟩ := Bg.later means_idle R P big ef ef'
  obtain ⟨_, m, F, _⟩ := OneCpu.user_known Hs M.user
  obtain ⟨m', F', A⟩ := Trap.Entry.UserCode.user_waits Hs F M.user P.along M'.user
  exact ⟨m, m', M.shown F ef, F.reached, M'.shown F' ef', A⟩
/-- **A call**: `trap` has run once for it, with the registers that the program had, and since then the processes that haven't run have done nothing -/
theorem Begun.asked (Bg : Begun cf N img p X u y t0) {q nr : Nat} (A : Asked u t0 t t' q nr Q) (n8 : nr ≠ 8) :
    ∃ m m1 m', Shown u t.x.p m ∧ Trap.Reached 0 X (Trap.image 0 img) m ∧ Trap.Running 0 m q ∧ m.r 16 < 2 ^ 47 ∧ m.r 0 = nr ∧ Trap.Step 0 m (.trap 0) m1 ∧ Shown u t'.x.p m' ∧ ∀ q, Q q → Trap.Away 0 q m1 m' := by
  obtain ⟨n, t1, n', k', R, I, P, big, h', W, low, nr'⟩ := A
  obtain ⟨f, ef⟩ := Option.isSome_iff_exists.1 I.prog
  obtain ⟨f', ef'⟩ := Option.isSome_iff_exists.1 h'
  obtain ⟨⟨m1, l, o, s0, c, c1, w, s0', c', Hs, i, P, M, M', _⟩, _, _⟩ := Bg.between means_idle R I P big ef ef'
  obtain ⟨_, m, F, _⟩ := OneCpu.user_known Hs M.user
  have Sh := M.shown F ef
  have r0 : m.r 0 = nr := (Sh.cpu (by decide)).symm.trans nr'
  obtain ⟨m2, m', st, F', A⟩ := Trap.Entry.UserCode.user_called Hs F i (fun e => n8 (nr'.symm.trans ((M.same.regs rax).trans e))) P.along M'.user
  exact ⟨m, m2, m', Sh, F.reached, (Sh.runs q).1 W, by rw [← Sh.cpu (by decide)]; exact low, r0, st, M'.shown F' ef', A⟩
omit [End] in
/-- what `trap` has left for a process is still there -/
theorem Shown.stays {b : Proc} {m1 m' : Trap.Mach} {H0 : FailKAT.Heap MIR.Val} {q : Nat} (Sh : Shown u b m') (R : Trap.Reached 0 X H0 m1) (l : live 0 m1.h q) (A : Trap.Away 0 q m1 m') :
    Present u b q ∧ (∀ i, i < 18 → regOf u b q i = Trap.reg 0 m1 q i) ∧ winAt u b q = Trap.buf 0 m1.h q ∧ (winLen u b q = Trap.len 0 m1.h q ∨ winLen u b q = 0) ∧ count u b q = Trap.frames 0 m1.h q ∧
    (∀ va, va < 2 ^ 47 → lacks u b q va = Trap.costs 0 m1 q va) ∧ ∀ va a, Outside (Trap.buf 0 m1.h q) (Trap.len 0 m1.h q) va → sight u b q va a = Trap.sees 0 m1 q va a := by
  obtain ⟨l', _, g, v⟩ := Trap.undisturbed R l A
  obtain ⟨w1, w2⟩ := Trap.away_window R l A
  obtain ⟨c1, c2⟩ := Trap.undisturbed_frames R l A
  exact ⟨(Sh.there q).2 l', fun i hi => (Sh.regs l' hi).trans (g i hi), (Sh.at_ l.1).trans w1, by rw [Sh.len l.1]; exact w2, (Sh.num_ l.1).trans c1, fun va hv => (Sh.cost_ l' hv).trans (c2 va),
    fun va a o => (Sh.sees_ l' va a).trans (v va a o)⟩

/-! ## Part 4. The theorems -/
/-- **What the system calls do**, from the state `t0` on, for ever.  `b` and `b'`, where they occur, are the processor and its memory in `t` and `t'`.  Where a statement is about `regOf`, `sight` and the others in `t'`: when the process runs there, these are its registers, and what it finds -/
structure Serves (u : ULay) (t0 : TFull) : Prop where
  /-- **Whenever a program runs, it is one of the kernel's processes, and only one**: `regOf` are the registers of the processor, and what the processor finds for it, wherever it has the translations from, is its `sight` -/
  own : ∀ {n t}, RunsT u t0 n t → n < 2 ^ 64 → t.x.p.prog.isSome → ∃ q, Who u t.x.p q ∧ (∀ q', Who u t.x.p q' → q' = q) ∧ (∀ i, i < 18 → regOf u t.x.p q i = cpuReg t.x.p i) ∧
    ∀ M, Uses t.old M → ∀ va a, finds M (now t.x.p) (root t.x.p) va a = sight u t.x.p q va a
  /-- **A process that doesn't run stays as it is**, whatever the others do, as long as they like: its registers, its memory except in its window, its count, and what pages cost it.  Its window stays, or is closed -/
  rests : ∀ {n t n' k' t' q}, RunsT u t0 n t → Passes u (Idle u (· = q)) t n' k' t' → n + n' < 2 ^ 64 → t.x.p.prog.isSome → t'.x.p.prog.isSome → Present u t.x.p q →
    Present u t'.x.p q ∧ (∀ i, i < 18 → regOf u t'.x.p q i = regOf u t.x.p q i) ∧ winAt u t'.x.p q = winAt u t.x.p q ∧ (winLen u t'.x.p q = winLen u t.x.p q ∨ winLen u t'.x.p q = 0) ∧ count u t'.x.p q = count u t.x.p q ∧
    (∀ va, va < 2 ^ 47 → lacks u t'.x.p q va = lacks u t.x.p q va) ∧ ∀ va a, Beside u t.x.p q va → sight u t'.x.p q va a = sight u t.x.p q va a
  /-- **After a call the caller has its registers**, but for rax, where the answer is.  (Not for service 6, which ends it, and 8, which puts a character into rdi: `reads` in `Notices`) -/
  returns : ∀ {t t' q nr}, Asked u t0 t t' q nr (· = q) → nr ≠ 6 → nr ≠ 8 → Present u t'.x.p q ∧ (regOf u t'.x.p q 0 < 100 ∨ nr = 13 ∧ regOf u t'.x.p q 0 < 2 ^ 16 ∨ nr = 15 ∧ regOf u t'.x.p q 0 < 2 ^ 54) ∧ ∀ i, 1 ≤ i → i < 18 → regOf u t'.x.p q i = cpuReg t.x.p i
  /-- **1, a page** at the address in rdi.  If the answer is 0, the program found nothing there, in no way, and now it has a page of zeros, which it can read, and also write if rsi isn't 0, and else execute.  All the rest is as it was, except in its window; with any other answer, everything is.  It has as many frames
      more as the page costs, and none with any other answer -/
  maps : ∀ {t t' q}, Asked u t0 t t' q 1 (· = q) →
    (regOf u t'.x.p q 0 = 0 → (t.x.p.st.g rdi).toNat < 2 ^ 47 ∧ (∀ a, sight u t.x.p q (t.x.p.st.g rdi).toNat a = none) ∧ ∀ va a, Beside u t.x.p q va → sight u t'.x.p q va a =
      if va / 4096 = (t.x.p.st.g rdi).toNat / 4096 then (if a = .write ∧ (t.x.p.st.g rsi).toNat = 0 ∨ a = .exec ∧ (t.x.p.st.g rsi).toNat ≠ 0 then none else some 0) else sight u t.x.p q va a) ∧
    (regOf u t'.x.p q 0 ≠ 0 → ∀ va a, Beside u t.x.p q va → sight u t'.x.p q va a = sight u t.x.p q va a) ∧
    ((t.x.p.st.g rdi).toNat < 2 ^ 47 → count u t'.x.p q = count u t.x.p q + if regOf u t'.x.p q 0 = 0 then lacks u t.x.p q (t.x.p.st.g rdi).toNat else 0)
  /-- **... and nobody can take that from it**: a program that has nothing at the address in rdi, and with the page no more than 12 frames, gets it, whatever the others have done and do.  (`rests`: its count and the costs stay while others run) -/
  gets : ∀ {t t' q}, Asked u t0 t t' q 1 (· = q) → (t.x.p.st.g rdi).toNat < 2 ^ 47 → sight u t.x.p q (t.x.p.st.g rdi).toNat = none → count u t.x.p q + lacks u t.x.p q (t.x.p.st.g rdi).toNat ≤ 12 → regOf u t'.x.p q 0 = 0
  /-- a page costs four frames at most, and one at most if the process has a page in the same 2 MB -/
  cheap : ∀ {n t q va}, RunsT u t0 n t → n < 2 ^ 64 → t.x.p.prog.isSome → Present u t.x.p q → va < 2 ^ 47 → lacks u t.x.p q va ≤ 4 ∧ ∀ va' a, va' < 2 ^ 47 → va' / 2097152 = va / 2097152 → sight u t.x.p q va' a ≠ none → lacks u t.x.p q va ≤ 1
  /-- **4, a page to execute** at the address in rdi, a copy of the one at the address in rsi -/
  publishes : ∀ {t t' q}, Asked u t0 t t' q 4 (· = q) →
    (regOf u t'.x.p q 0 = 0 → (t.x.p.st.g rdi).toNat < 2 ^ 47 ∧ (∀ a, sight u t.x.p q (t.x.p.st.g rdi).toNat a = none) ∧ ∃ v : Nat → Nat, (∀ va, va / 4096 = (t.x.p.st.g rsi).toNat / 4096 → sight u t.x.p q va = some (v (va % 4096 / 8))) ∧
      ∀ va a, Beside u t.x.p q va → sight u t'.x.p q va a = if va / 4096 = (t.x.p.st.g rdi).toNat / 4096 then (if a = .write then none else some (v (va % 4096 / 8))) else sight u t.x.p q va a) ∧
    (regOf u t'.x.p q 0 ≠ 0 → ∀ va a, Beside u t.x.p q va → sight u t'.x.p q va a = sight u t.x.p q va a)
  /-- **2, a window for a message** of up to rsi words at the address in rdi.  The answer is 0 exactly if the address is divisible by 8 and in the lower half, and the words are at most 512.  Then this is the program's window, unless a message has used it already; and all its memory is as it was, except in this window -/
  opens : ∀ {t t' q}, Asked u t0 t t' q 2 (· = q) →
    (regOf u t'.x.p q 0 = 0 ↔ (t.x.p.st.g rdi).toNat < 2 ^ 47 ∧ (t.x.p.st.g rdi).toNat % 8 = 0 ∧ (t.x.p.st.g rsi).toNat ≤ 512) ∧
    (regOf u t'.x.p q 0 = 0 → winAt u t'.x.p q = (t.x.p.st.g rdi).toNat ∧ (winLen u t'.x.p q = (t.x.p.st.g rsi).toNat ∨ winLen u t'.x.p q = 0) ∧
      ∀ va a, Outside (t.x.p.st.g rdi).toNat (t.x.p.st.g rsi).toNat va → sight u t'.x.p q va a = sight u t.x.p q va a) ∧
    (regOf u t'.x.p q 0 ≠ 0 → winAt u t'.x.p q = winAt u t.x.p q ∧ (winLen u t'.x.p q = winLen u t.x.p q ∨ winLen u t'.x.p q = 0) ∧ ∀ va a, Beside u t.x.p q va → sight u t'.x.p q va a = sight u t.x.p q va a)
  /-- **3, a message** of rdx words at the address in rsi, to another process, whose number is in rdi.  For the sender: its memory is as it was, except in its own window -/
  sends : ∀ {t t' q}, Asked u t0 t t' q 3 (· = q) → (t.x.p.st.g rdi).toNat ≠ q → ∀ va a, Beside u t.x.p q va → sight u t'.x.p q va a = sight u t.x.p q va a
  /-- **For the receiver**: neither of the two has run since the call, and the answer is 0.  Then the receiver was there, its window was large enough, and it is closed; at the beginning of it are the words that the sender had; all the rest of its memory and all its registers are as they were.
      (So that is what it finds when it runs next: with `rests`, also if the sender runs before.) -/
  delivers : ∀ {t t' q q'}, Asked u t0 t t' q 3 (fun x => x = q ∨ x = q') → (t.x.p.st.g rdi).toNat = q' → q' ≠ q → regOf u t'.x.p q 0 = 0 →
    Present u t.x.p q' ∧ Present u t'.x.p q' ∧ 0 < (t.x.p.st.g rdx).toNat ∧ (t.x.p.st.g rdx).toNat ≤ winLen u t.x.p q' ∧ winLen u t'.x.p q' = 0 ∧
    (∀ i, i < (t.x.p.st.g rdx).toNat → sight u t.x.p q ((t.x.p.st.g rsi).toNat + 8 * i) ≠ none ∧ sight u t'.x.p q' (winAt u t.x.p q' + 8 * i) = sight u t.x.p q ((t.x.p.st.g rsi).toNat + 8 * i)) ∧
    (∀ va a, Outside (winAt u t.x.p q') (t.x.p.st.g rdx).toNat va → sight u t'.x.p q' va a = sight u t.x.p q' va a) ∧ ∀ i, i < 18 → regOf u t'.x.p q' i = regOf u t.x.p q' i
  /-- **A message that can be delivered is**: the receiver is there, this program may use its window (service 14), which is large enough, and the receiver can write there, and the sender can read what it sends.  Then the answer is 0 -/
  arrives : ∀ {t t' q q'}, Asked u t0 t t' q 3 (· = q) → (t.x.p.st.g rdi).toNat = q' → q' ≠ q → Present u t.x.p q' → allowed u t.x.p q' = 16 ∨ allowed u t.x.p q' = q → 0 < (t.x.p.st.g rdx).toNat → (t.x.p.st.g rdx).toNat ≤ winLen u t.x.p q' → (t.x.p.st.g rsi).toNat % 8 = 0 → (t.x.p.st.g rsi).toNat < 2 ^ 47 →
    (∀ i, i < (t.x.p.st.g rdx).toNat → sight u t.x.p q ((t.x.p.st.g rsi).toNat + 8 * i) ≠ none) → (∀ i, i < (t.x.p.st.g rdx).toNat → sight u t.x.p q' (winAt u t.x.p q' + 8 * i) .write ≠ none) → regOf u t'.x.p q 0 = 0
  /-- **14, who may use its window**: from now on only the process with the number in rdi, or everybody if that is 16 or more.  The answer is 0, and the kernel's note says so; or it is 4, if there is no such process, and then the note is as it was.  Nothing else has changed -/
  admits : ∀ {t t' q}, Asked u t0 t t' q 14 (· = q) →
    (16 ≤ (t.x.p.st.g rdi).toNat ∨ Present u t.x.p (t.x.p.st.g rdi).toNat → regOf u t'.x.p q 0 = 0 ∧ allowed u t'.x.p q = min (t.x.p.st.g rdi).toNat 16) ∧
    (¬ (16 ≤ (t.x.p.st.g rdi).toNat ∨ Present u t.x.p (t.x.p.st.g rdi).toNat) → regOf u t'.x.p q 0 = 4 ∧ allowed u t'.x.p q = allowed u t.x.p q) ∧ ∀ va a, Beside u t.x.p q va → sight u t'.x.p q va a = sight u t.x.p q va a
  /-- **... and no other program can change that**: as long as the process doesn't run, the note stays -/
  admitted : ∀ {n t n' k' t' q}, RunsT u t0 n t → Passes u (Idle u (· = q)) t n' k' t' → n + n' < 2 ^ 64 → t.x.p.prog.isSome → t'.x.p.prog.isSome → Present u t.x.p q → allowed u t'.x.p q = allowed u t.x.p q
  /-- **A message from a program that may not use the window is refused**, with the answer 5, whatever the message is, and whether the window is open or not -/
  refuses : ∀ {t t' q q'}, Asked u t0 t t' q 3 (· = q) → (t.x.p.st.g rdi).toNat = q' → Present u t.x.p q' → allowed u t.x.p q' ≠ 16 → allowed u t.x.p q' ≠ q → regOf u t'.x.p q 0 = 5
  /-- **So the window is kept for the one that may use it**: as long as neither this one, `c`, nor the process `q` itself runs, the window of `q` is where it was and as large as it was, **whatever all others do and however often they try** -/
  kept : ∀ {n t n' k' t' q c}, RunsT u t0 n t → Passes u (Idle u (fun x => x = q ∨ x = c)) t n' k' t' → n + n' < 2 ^ 64 → t.x.p.prog.isSome → t'.x.p.prog.isSome → Present u t.x.p q → allowed u t.x.p q = c → c < 16 →
    winAt u t'.x.p q = winAt u t.x.p q ∧ winLen u t'.x.p q = winLen u t.x.p q
  /-- **11, who has sent it**: the answer is the kernel's note about the window, and nothing else has changed -/
  tells : ∀ {t t' q}, Asked u t0 t t' q 11 (· = q) → regOf u t'.x.p q 0 = signer u t.x.p q ∧ signer u t.x.p q ≤ 16 ∧ ∀ va a, Beside u t.x.p q va → sight u t'.x.p q va a = sight u t.x.p q va a
  /-- **This note is right, whatever the message says**: the program `q` has sent a message, or a part of it, and neither of the two has run since; then the note about the receiver is `q` -/
  signs : ∀ {t t' q q'}, Asked u t0 t t' q 3 (fun x => x = q ∨ x = q') → (t.x.p.st.g rdi).toNat = q' → Present u t.x.p q' → regOf u t'.x.p q 0 = 0 ∨ 5 < regOf u t'.x.p q 0 → signer u t'.x.p q' = q
  /-- ... it stays, whatever the others do, as long as the process doesn't run -/
  signed : ∀ {n t n' k' t' q}, RunsT u t0 n t → Passes u (Idle u (· = q)) t n' k' t' → n + n' < 2 ^ 64 → t.x.p.prog.isSome → t'.x.p.prog.isSome → Present u t.x.p q → winLen u t.x.p q = 0 → signer u t'.x.p q = signer u t.x.p q
  /-- ... and while the window is open, it is 16 -/
  unsigned : ∀ {n t q}, RunsT u t0 n t → n < 2 ^ 64 → t.x.p.prog.isSome → Present u t.x.p q → winLen u t.x.p q ≠ 0 → signer u t.x.p q = 16
  /-- **12, a knock** at the process with the number in rdi: it is never refused if that one is there (0), else the answer is 4; nothing else has changed for the caller -/
  knocks : ∀ {t t' q}, Asked u t0 t t' q 12 (· = q) → (Present u t.x.p (t.x.p.st.g rdi).toNat → regOf u t'.x.p q 0 = 0) ∧ (¬ Present u t.x.p (t.x.p.st.g rdi).toNat → regOf u t'.x.p q 0 = 4) ∧ ∀ va a, Beside u t.x.p q va → sight u t'.x.p q va a = sight u t.x.p q va a
  /-- **... it is noted for the other one**, `q'`, as long as that one hasn't run, whatever anybody else does -/
  knocked : ∀ {t t' q q'}, Asked u t0 t t' q 12 (· = q') → (t.x.p.st.g rdi).toNat = q' → Present u t.x.p q' → (knockers u t'.x.p q').testBit q = true
  /-- ... and stays noted, also later, as long as it doesn't run -/
  waits : ∀ {n t n' k' t' q c}, RunsT u t0 n t → Passes u (Idle u (· = q)) t n' k' t' → n + n' < 2 ^ 64 → t.x.p.prog.isSome → t'.x.p.prog.isSome → Present u t.x.p q → c < 16 → (knockers u t.x.p q).testBit c = true → (knockers u t'.x.p q).testBit c = true
  /-- **13, who has knocked**: the answer is the kernel's note, and nothing else has changed -/
  heeds : ∀ {t t' q}, Asked u t0 t t' q 13 (· = q) → regOf u t'.x.p q 0 = knockers u t.x.p q ∧ knockers u t.x.p q < 2 ^ 16 ∧ ∀ va a, Beside u t.x.p q va → sight u t'.x.p q va a = sight u t.x.p q va a
  /-- **15, who is the process with the number in rdi**: 0 if there is none; else twice its name, and 1 more if it has hailed the caller, by the kernel's note.  Nothing else has changed for the caller -/
  who : ∀ {t t' q}, Asked u t0 t t' q 15 (· = q) →
    (Present u t.x.p (t.x.p.st.g rdi).toNat → regOf u t'.x.p q 0 = title u t.x.p (t.x.p.st.g rdi).toNat * 2 + (if hailedBy u t.x.p q (t.x.p.st.g rdi).toNat then 1 else 0) ∧ 16 ≤ title u t.x.p (t.x.p.st.g rdi).toNat) ∧
    (¬ Present u t.x.p (t.x.p.st.g rdi).toNat → regOf u t'.x.p q 0 = 0) ∧ ∀ va a, Beside u t.x.p q va → sight u t'.x.p q va a = sight u t.x.p q va a
  /-- **16, it hails the process with the name in rdi**: 0 if there is a process with this name; else the answer is 4.  Nothing else has changed for the caller -/
  hails : ∀ {t t' q}, Asked u t0 t t' q 16 (· = q) →
    (Present u t.x.p ((t.x.p.st.g rdi).toNat % 16) ∧ title u t.x.p ((t.x.p.st.g rdi).toNat % 16) = (t.x.p.st.g rdi).toNat → regOf u t'.x.p q 0 = 0) ∧
    (¬ (Present u t.x.p ((t.x.p.st.g rdi).toNat % 16) ∧ title u t.x.p ((t.x.p.st.g rdi).toNat % 16) = (t.x.p.st.g rdi).toNat) → regOf u t'.x.p q 0 = 4) ∧ ∀ va a, Beside u t.x.p q va → sight u t'.x.p q va a = sight u t.x.p q va a
  /-- **The name of a process stays**, whatever the others do, as long as it doesn't run -/
  titled : ∀ {n t n' k' t' q}, RunsT u t0 n t → Passes u (Idle u (· = q)) t n' k' t' → n + n' < 2 ^ 64 → t.x.p.prog.isSome → t'.x.p.prog.isSome → Present u t.x.p q → title u t'.x.p q = title u t.x.p q
  /-- **0, a new process**, which begins at the address in rdi with a copy of the page at the address in rsi.  For the caller: its memory is as it was, except in its window.  If there is a number for the new process, the addresses are in the lower half and the page is there, then the answer is this number: memory is never missing -/
  launches : ∀ {t t' q}, Asked u t0 t t' q 0 (· = q) → (∀ va a, Beside u t.x.p q va → sight u t'.x.p q va a = sight u t.x.p q va a) ∧
    ((t.x.p.st.g rdi).toNat < 2 ^ 47 → (t.x.p.st.g rsi).toNat < 2 ^ 47 → sight u t.x.p q (t.x.p.st.g rsi).toNat ≠ none → (∃ q', q' < 16 ∧ ¬ Present u t.x.p q') → regOf u t'.x.p q 0 < 16)
  /-- **For the new process**: neither of the two has run since the call, and the answer is `q'`, less than 16.  Then there was no such process, and now there is: its registers are 0, but for the address, which is the one in rdi, and the flags; its window is closed; and in its memory there is one page, where it begins, for
      reading and executing, a copy of the caller's.  Every other access faults.  (So that is what it finds when it runs for the first time, whoever runs before.) -/
  begins : ∀ {t t' q q'}, Asked u t0 t t' q 0 (fun x => x = q ∨ x = q') → regOf u t'.x.p q 0 = q' → q' < 16 →
    ¬ Present u t.x.p q' ∧ Present u t'.x.p q' ∧ (∀ i, i < 18 → regOf u t'.x.p q' i = Trap.fresh (t.x.p.st.g rdi).toNat i) ∧ winLen u t'.x.p q' = 0 ∧
    ∃ v : Nat → Nat, (∀ va, va / 4096 = (t.x.p.st.g rsi).toNat / 4096 → sight u t.x.p q va = some (v (va % 4096 / 8))) ∧
      ∀ va a, sight u t'.x.p q' va a = if va / 4096 = (t.x.p.st.g rdi).toNat / 4096 ∧ a ≠ .write then some (v (va % 4096 / 8)) else none
omit [End] in
theorem Shown.reg {b : Proc} {m : Trap.Mach} (Sh : Shown u b m) (r : Reg) : (b.st.g r).toNat = m.r r.val := by
  have := Sh.cpu (i := r.val) (by omega)
  unfold cpuReg at this; rwa [dif_pos r.isLt] at this
/-- **Main theorem, for compiled kernels** -/
theorem Begun.serves (Bg : Begun cf N img p X u y t0) : Serves u t0 where
  own := fun {n t} R big h => by
    obtain ⟨m, Sh, Rc, nz, q, r⟩ := Bg.shows R big h
    have w := (Sh.runs q).2 r
    obtain ⟨f, ef⟩ := Option.isSome_iff_exists.1 h
    refine ⟨q, w, fun q' w' => ((Trap.who_runs Rc nz).1 ((Sh.runs q').1 w')).trans ((Trap.who_runs Rc nz).1 r).symm, fun i hi => ?_, fun M U va a => ?_⟩
    · rw [Sh.regs r.1 hi, Sh.cpu hi]; exact if_pos r.2
    rw [current_finds (Bg.works n t R big).2.2.2.2 ef U]
    show X86.uread _ (t.x.p.cr3.toNat / 4096) va a = _
    rw [w.2.2, Nat.mul_div_cancel _ (by decide)]; rfl
  rests := fun {n t n' k' t' q} R P big h h' pr => by
    obtain ⟨m, m', Sh, Rc, Sh', A⟩ := Bg.rests_ R P big h h'
    have l := (Sh.there q).1 pr
    obtain ⟨a, b, c, d, e, f, g⟩ := Sh'.stays Rc l (A q rfl)
    refine ⟨a, fun i hi => (b i hi).trans (Sh.regs l hi).symm, c.trans (Sh.at_ l.1).symm, by rw [Sh.len l.1]; exact d, e.trans (Sh.num_ l.1).symm, fun va hv => (f va hv).trans (Sh.cost_ l hv).symm, fun va a o => (g va a ?_).trans (Sh.sees_ l va a).symm⟩
    rw [← Sh.at_ l.1, ← Sh.len l.1]; exact o
  returns := fun {t t' q nr} A n6 n8 => by
    obtain ⟨m, m1, m', Sh, Rc, r, low, nr', st, Sh', Aw⟩ := Bg.asked A n8
    obtain ⟨l1, _, a, b⟩ := Trap.call_returns Rc r low (by omega) st
    obtain ⟨c, g, _⟩ := Sh'.stays (Rc.next st) l1 (Aw q rfl)
    exact ⟨c, by rw [g 0 (by decide), ← nr']; exact a, fun i h1 h2 => by rw [g i h2, b i h1 h2, Sh.cpu h2]⟩
  maps := fun {t t' q} A => by
    obtain ⟨m, m1, m', Sh, Rc, r, low, nr, st, Sh', Aw⟩ := Bg.asked A (by decide)
    have l1 := (Trap.trap_keeps Rc r.1 (.inr (Trap.goes_on low (by omega))) st).1
    obtain ⟨_, g, _, _, c, _, v⟩ := Sh'.stays (Rc.next st) l1 (Aw q rfl)
    obtain ⟨a1, a2, w⟩ := Trap.maps_all Rc r low st nr
    have wq := w q r.1.1
    have bes : ∀ va, Beside u t.x.p q va → Outside (Trap.buf 0 m1.h q) (Trap.len 0 m1.h q) va := fun va o => by rw [wq.1, wq.2, ← Sh.at_ r.1.1, ← Sh.len r.1.1]; exact o
    rw [g 0 (by decide), Sh.reg rdi, Sh.reg rsi]
    refine ⟨fun ok => ?_, fun ne va a o => ?_, fun hv => ?_⟩
    · obtain ⟨b1, b2, b3⟩ := a1 ok
      exact ⟨b1, fun a => (Sh.sees_ r.1 _ a).trans (b2 a), fun va a o => by rw [v va a (bes va o), Sh.sees_ r.1]; exact b3 va a⟩
    · rw [v va a (bes va o), a2 ne, Sh.sees_ r.1]
    · rw [c, Sh.num_ r.1.1, Sh.cost_ r.1 hv]; exact Trap.call_takes Rc r low st (.inl nr)
  gets := fun {t t' q} A => by
    obtain ⟨m, m1, m', Sh, Rc, r, low, nr, st, Sh', Aw⟩ := Bg.asked A (by decide)
    have l1 := (Trap.trap_keeps Rc r.1 (.inr (Trap.goes_on low (by omega))) st).1
    rw [(Sh'.stays (Rc.next st) l1 (Aw q rfl)).2.1 0 (by decide), Sh.reg rdi]
    intro hv nw few
    rw [Sh.sees_ r.1] at nw
    rw [Sh.num_ r.1.1, Sh.cost_ r.1 hv] at few
    exact Trap.call_gets Rc r low st nr hv nw few
  cheap := fun {n t q va} R big h pr hv => by
    obtain ⟨m, Sh, Rc, _⟩ := Bg.shows R big h
    have l := (Sh.there q).1 pr
    rw [Sh.cost_ l hv]
    exact ⟨Trap.costs_most Rc l va, fun va' a hv' near th => Trap.costs_near Rc l hv' near (Sh.sees_ l va' a ▸ th)⟩
  publishes := fun {t t' q} A => by
    obtain ⟨m, m1, m', Sh, Rc, r, low, nr, st, Sh', Aw⟩ := Bg.asked A (by decide)
    have l1 := (Trap.trap_keeps Rc r.1 (.inr (Trap.goes_on low (by omega))) st).1
    obtain ⟨_, g, _, _, _, _, v⟩ := Sh'.stays (Rc.next st) l1 (Aw q rfl)
    obtain ⟨a1, a2, w⟩ := Trap.publishes_all Rc r low st nr
    have wq := w q r.1.1
    have bes : ∀ va, Beside u t.x.p q va → Outside (Trap.buf 0 m1.h q) (Trap.len 0 m1.h q) va := fun va o => by rw [wq.1, wq.2, ← Sh.at_ r.1.1, ← Sh.len r.1.1]; exact o
    rw [g 0 (by decide), Sh.reg rdi, Sh.reg rsi]
    refine ⟨fun ok => ?_, fun ne va a o => ?_⟩
    · obtain ⟨b1, b2, x, b3, b4⟩ := a1 ok
      exact ⟨b1, fun a => (Sh.sees_ r.1 _ a).trans (b2 a), x, fun va h => (Sh.sees_ r.1 _ _).trans (b3 va h), fun va a o => by rw [v va a (bes va o), Sh.sees_ r.1]; exact b4 va a⟩
    · rw [v va a (bes va o), a2 ne, Sh.sees_ r.1]
  opens := fun {t t' q} A => by
    obtain ⟨m, m1, m', Sh, Rc, r, low, nr, st, Sh', Aw⟩ := Bg.asked A (by decide)
    have l1 := (Trap.trap_keeps Rc r.1 (.inr (Trap.goes_on low (by omega))) st).1
    obtain ⟨_, g, wa, wl, _, _, v⟩ := Sh'.stays (Rc.next st) l1 (Aw q rfl)
    obtain ⟨a1, a2, a3, a4, _⟩ := Trap.opens_all Rc r low st nr
    rw [g 0 (by decide), Sh.reg rdi, Sh.reg rsi]
    refine ⟨a1, fun ok => ?_, fun ne => ?_⟩
    · rw [(a2 ok).1] at wa v; rw [(a2 ok).2] at wl v
      exact ⟨wa, wl, fun va a o => by rw [v va a o, a4, Sh.sees_ r.1]⟩
    · rw [(a3 ne).1, ← Sh.at_ r.1.1] at wa v; rw [(a3 ne).2, ← Sh.len r.1.1] at wl v
      exact ⟨wa, wl, fun va a o => by rw [v va a o, a4, Sh.sees_ r.1]⟩
  sends := fun {t t' q} A ne va a o => by
    obtain ⟨m, m1, m', Sh, Rc, r, low, nr, st, Sh', Aw⟩ := Bg.asked A (by decide)
    have l1 := (Trap.trap_keeps Rc r.1 (.inr (Trap.goes_on low (by omega))) st).1
    rw [Sh.reg rdi] at ne
    obtain ⟨a1, a2, _⟩ := Trap.sends_all Rc r low st nr ne
    have wq := a2 q r.1.1 (Ne.symm ne)
    rw [(Sh'.stays (Rc.next st) l1 (Aw q rfl)).2.2.2.2.2.2 va a (by rw [wq.1, wq.2, ← Sh.at_ r.1.1, ← Sh.len r.1.1]; exact o), a1, Sh.sees_ r.1]
  delivers := fun {t t' q q'} A to ne ok => by
    obtain ⟨m, m1, m', Sh, Rc, r, low, nr, st, Sh', Aw⟩ := Bg.asked A (by decide)
    have l1 := (Trap.trap_keeps Rc r.1 (.inr (Trap.goes_on low (by omega))) st).1
    rw [(Sh'.stays (Rc.next st) l1 (Aw q (.inl rfl))).2.1 0 (by decide)] at ok
    have to : m.r 5 = q' := (Sh.reg rdi).symm.trans to
    subst to
    obtain ⟨_, _, a3⟩ := Trap.sends_all Rc r low st nr ne
    obtain ⟨l, l', n0, n1, z, w, v, g⟩ := a3 ok
    obtain ⟨b1, b2, b3, b4, _, _, b7⟩ := Sh'.stays (Rc.next st) l' (Aw _ (.inr rfl))
    rw [z] at b4 b7
    rw [Sh.reg rdx, Sh.reg rsi]
    refine ⟨(Sh.there _).2 l, b1, n0, by rw [Sh.len l.1]; exact n1, b4.elim id id, fun i hi => ?_, fun va a o => ?_, fun i hi => (b2 i hi).trans ((g i hi).trans (Sh.regs l hi).symm)⟩
    · rw [Sh.sees_ r.1, Sh.at_ l.1, b7 _ _ (Trap.outside_closed _ _)]; exact w i hi
    · rw [b7 _ _ (Trap.outside_closed _ _), Sh.sees_ l]; exact v va a (by rw [← Sh.at_ l.1]; exact o)
  arrives := fun {t t' q q'} A to ne pr ad n0 n1 al hv rd wr => by
    obtain ⟨m, m1, m', Sh, Rc, r, low, nr, st, Sh', Aw⟩ := Bg.asked A (by decide)
    have l1 := (Trap.trap_keeps Rc r.1 (.inr (Trap.goes_on low (by omega))) st).1
    rw [(Sh'.stays (Rc.next st) l1 (Aw q rfl)).2.1 0 (by decide)]
    have to : m.r 5 = q' := (Sh.reg rdi).symm.trans to
    subst to
    have l := (Sh.there _).1 pr
    rw [Sh.reg rdx] at n0 n1 rd wr
    rw [Sh.reg rsi] at al hv rd
    rw [Sh.len l.1] at n1
    rw [Sh.at_ l.1] at wr
    rw [Sh.may_ l.1] at ad
    exact Trap.sends_works Rc r low st nr ne l n0 n1 al hv (fun i hi => Sh.sees_ r.1 _ _ ▸ rd i hi) (fun i hi => Sh.sees_ l _ _ ▸ wr i hi) fun b => ad.elim b.2.1 b.2.2
  admits := fun {t t' q} A => by
    obtain ⟨m, m1, m', Sh, Rc, r, low, nr, st, Sh', Aw⟩ := Bg.asked A (by decide)
    have l1 := (Trap.trap_keeps Rc r.1 (.inr (Trap.goes_on low (by omega))) st).1
    obtain ⟨_, g, _, _, _, _, v⟩ := Sh'.stays (Rc.next st) l1 (Aw q rfl)
    obtain ⟨a1, a2, _, _, k⟩ := Trap.call_admits Rc r low st nr
    obtain ⟨_, k1, k2, k3⟩ := (k q).2 r.1
    have nE := Trap.goes_on (r := m.r) low (by omega)
    have nq : ¬ Trap.Quits 0 q m (.trap 0) := fun ⟨_, w, e, E⟩ => nE ((show w = 0 by injection e with e; exact e.symm) ▸ E)
    obtain ⟨b1, b2⟩ := Trap.keeper_step Rc r.1 st nq
    rw [g 0 (by decide), Sh.reg rdi, Sh'.may_ r.1.1, Trap.away_keeper (Rc.next st) l1 (Aw q rfl), Sh.may_ r.1.1, Sh.there]
    exact ⟨fun h => ⟨a1 h, b1 _ ⟨rfl, r, nr, rfl, low, a1 h⟩⟩, fun h => ⟨a2 h, b2 fun c M => by have := M.2.2.2.2.2.symm.trans (a2 h); cases this⟩, fun va a o => by
      rw [v va a (by rw [show Trap.buf 0 m1.h q = Trap.buf 0 m.h q from k1, show Trap.len 0 m1.h q = Trap.len 0 m.h q from k2, ← Sh.at_ r.1.1, ← Sh.len r.1.1]; exact o), k3, Sh.sees_ r.1]⟩
  admitted := fun {n t n' k' t' q} R P big h h' pr => by
    obtain ⟨m, m', Sh, Rc, Sh', A⟩ := Bg.rests_ R P big h h'
    have l := (Sh.there q).1 pr
    rw [Sh'.may_ l.1, Sh.may_ l.1]
    exact Trap.away_keeper Rc l (A q rfl)
  refuses := fun {t t' q q'} A to pr n1 n2 => by
    obtain ⟨m, m1, m', Sh, Rc, r, low, nr, st, Sh', Aw⟩ := Bg.asked A (by decide)
    have l1 := (Trap.trap_keeps Rc r.1 (.inr (Trap.goes_on low (by omega))) st).1
    rw [(Sh'.stays (Rc.next st) l1 (Aw q rfl)).2.1 0 (by decide)]
    have to : m.r 5 = q' := (Sh.reg rdi).symm.trans to
    subst to
    have l := (Sh.there _).1 pr
    rw [Sh.may_ l.1] at n1 n2
    exact (Trap.call_refused Rc r low st nr ⟨l.1, n1, n2⟩).1
  kept := fun {n t n' k' t' q c} R P big h h' pr al hc => by
    obtain ⟨m, m', Sh, Rc, Sh', A⟩ := Bg.waits_ R P big h h'
    have l := (Sh.there q).1 pr
    rw [Sh.may_ l.1] at al
    obtain ⟨_, _, _, a, b⟩ := Trap.stays_open A Rc l hc al
    exact ⟨(Sh'.at_ l.1).trans (a.trans (Sh.at_ l.1).symm), (Sh'.len l.1).trans (b.trans (Sh.len l.1).symm)⟩
  tells := fun {t t' q} A => by
    obtain ⟨m, m1, m', Sh, Rc, r, low, nr, st, Sh', Aw⟩ := Bg.asked A (by decide)
    have l1 := (Trap.trap_keeps Rc r.1 (.inr (Trap.goes_on low (by omega))) st).1
    obtain ⟨_, g, _, _, _, _, v⟩ := Sh'.stays (Rc.next st) l1 (Aw q rfl)
    obtain ⟨a1, _, _, k⟩ := Trap.call_tells Rc r low st nr
    obtain ⟨_, k1, k2, k3⟩ := (k q).2 r.1
    rw [g 0 (by decide), Sh.who_ r.1.1]
    exact ⟨a1, Trap.writer_le Rc r.1, fun va a o => by
      rw [v va a (by rw [show Trap.buf 0 m1.h q = Trap.buf 0 m.h q from k1, show Trap.len 0 m1.h q = Trap.len 0 m.h q from k2, ← Sh.at_ r.1.1, ← Sh.len r.1.1]; exact o), k3, Sh.sees_ r.1]⟩
  signs := fun {t t' q q'} A to pr ok => by
    obtain ⟨m, m1, m', Sh, Rc, r, low, nr, st, Sh', Aw⟩ := Bg.asked A (by decide)
    have nE := Trap.goes_on (r := m.r) low (by omega)
    have l1 := (Trap.trap_keeps Rc r.1 (.inr nE) st).1
    rw [(Sh'.stays (Rc.next st) l1 (Aw q (.inl rfl))).2.1 0 (by decide)] at ok
    have to : m.r 5 = q' := (Sh.reg rdi).symm.trans to
    have M : Trap.Mails 0 q q' m (.trap 0) m1 := ⟨rfl, r, nr, to, low, ok⟩
    have l := (Sh.there _).1 pr
    have l' := (Trap.ends_itself Rc l st M.stays).1
    obtain ⟨S, K, I, _⟩ := Rc.inv
    rw [Sh'.who_ l.1, Trap.away_writer (Rc.next st) l' (Trap.mails_shuts Rc st M).2 (Aw _ (.inr rfl))]
    exact (Trap.writer_step I l st M.stays).1 q M
  signed := fun {n t n' k' t' q} R P big h h' pr z => by
    obtain ⟨m, m', Sh, Rc, Sh', A⟩ := Bg.rests_ R P big h h'
    have l := (Sh.there q).1 pr
    rw [Sh'.who_ l.1, Sh.who_ l.1]
    exact Trap.away_writer Rc l ((Sh.len l.1).symm.trans z) (A q rfl)
  unsigned := fun {n t q} R big h pr z => by
    obtain ⟨m, Sh, Rc, _⟩ := Bg.shows R big h
    have l := (Sh.there q).1 pr
    rw [Sh.who_ l.1]
    exact Trap.open_nobody Rc l (fun e => z ((Sh.len l.1).trans e))
  knocks := fun {t t' q} A => by
    obtain ⟨m, m1, m', Sh, Rc, r, low, nr, st, Sh', Aw⟩ := Bg.asked A (by decide)
    have l1 := (Trap.trap_keeps Rc r.1 (.inr (Trap.goes_on low (by omega))) st).1
    obtain ⟨_, g, _, _, _, _, v⟩ := Sh'.stays (Rc.next st) l1 (Aw q rfl)
    obtain ⟨a1, _, _, _, k⟩ := Trap.call_knocks Rc r low st (.inl nr)
    obtain ⟨_, k1, k2, k3⟩ := (k q).2 r.1
    rw [g 0 (by decide), Sh.reg rdi]
    exact ⟨fun h => (a1 nr).1 ((Sh.there _).1 h), fun h => (a1 nr).2 fun l => h ((Sh.there _).2 l), fun va a o => by
      rw [v va a (by rw [show Trap.buf 0 m1.h q = Trap.buf 0 m.h q from k1, show Trap.len 0 m1.h q = Trap.len 0 m.h q from k2, ← Sh.at_ r.1.1, ← Sh.len r.1.1]; exact o), k3, Sh.sees_ r.1]⟩
  knocked := fun {t t' q q'} A to pr => by
    obtain ⟨m, m1, m', Sh, Rc, r, low, nr, st, Sh', Aw⟩ := Bg.asked A (by decide)
    have to : m.r 5 = q' := (Sh.reg rdi).symm.trans to
    have l := (Sh.there _).1 pr
    have M : Trap.Knocks 0 q q' m (.trap 0) := ⟨rfl, r, nr, to, low, l⟩
    have l' := (Trap.ends_itself Rc l st M.stays).1
    obtain ⟨S, K, I, _⟩ := Rc.inv
    rw [Sh'.calls_ l.1]
    exact Trap.away_callers (Rc.next st) l' r.1.1 (Aw _ rfl) (((Trap.callers_step I l st M.stays).2 q r.1.1).1 M)
  waits := fun {n t n' k' t' q c} R P big h h' pr hc b => by
    obtain ⟨m, m', Sh, Rc, Sh', A⟩ := Bg.rests_ R P big h h'
    have l := (Sh.there q).1 pr
    rw [Sh.calls_ l.1] at b
    rw [Sh'.calls_ l.1]
    exact Trap.away_callers Rc l hc (A q rfl) b
  heeds := fun {t t' q} A => by
    obtain ⟨m, m1, m', Sh, Rc, r, low, nr, st, Sh', Aw⟩ := Bg.asked A (by decide)
    have l1 := (Trap.trap_keeps Rc r.1 (.inr (Trap.goes_on low (by omega))) st).1
    obtain ⟨_, g, _, _, _, _, v⟩ := Sh'.stays (Rc.next st) l1 (Aw q rfl)
    obtain ⟨_, a1, _, _, k⟩ := Trap.call_knocks Rc r low st (.inr nr)
    obtain ⟨_, k1, k2, k3⟩ := (k q).2 r.1
    rw [g 0 (by decide), Sh.calls_ r.1.1]
    exact ⟨a1 nr, Trap.callers_lt Rc r.1, fun va a o => by
      rw [v va a (by rw [show Trap.buf 0 m1.h q = Trap.buf 0 m.h q from k1, show Trap.len 0 m1.h q = Trap.len 0 m.h q from k2, ← Sh.at_ r.1.1, ← Sh.len r.1.1]; exact o), k3, Sh.sees_ r.1]⟩
  who := fun {t t' q} A => by
    obtain ⟨m, m1, m', Sh, Rc, r, low, nr, st, Sh', Aw⟩ := Bg.asked A (by decide)
    have l1 := (Trap.trap_keeps Rc r.1 (.inr (Trap.goes_on low (by omega))) st).1
    obtain ⟨_, g, _, _, _, _, v⟩ := Sh'.stays (Rc.next st) l1 (Aw q rfl)
    obtain ⟨_, _, k⟩ := Trap.call_naming Rc r low st (.inl nr)
    obtain ⟨_, k1, k2, k3⟩ := (k q).2 r.1
    have a := Trap.call_who Rc r low st nr
    rw [g 0 (by decide), Sh.reg rdi]
    refine ⟨fun h => ?_, fun h => a.1 fun l => h ((Sh.there _).2 l), fun va a o => by
      rw [v va a (by rw [show Trap.buf 0 m1.h q = Trap.buf 0 m.h q from k1, show Trap.len 0 m1.h q = Trap.len 0 m.h q from k2, ← Sh.at_ r.1.1, ← Sh.len r.1.1]; exact o), k3, Sh.sees_ r.1]⟩
    have l := (Sh.there _).1 h
    have b := a.2 l
    unfold title hailedBy
    rw [Sh.badge_ l.1, Sh.badge_ r.1.1]; exact b
  hails := fun {t t' q} A => by
    obtain ⟨m, m1, m', Sh, Rc, r, low, nr, st, Sh', Aw⟩ := Bg.asked A (by decide)
    have l1 := (Trap.trap_keeps Rc r.1 (.inr (Trap.goes_on low (by omega))) st).1
    obtain ⟨_, g, _, _, _, _, v⟩ := Sh'.stays (Rc.next st) l1 (Aw q rfl)
    obtain ⟨_, _, k⟩ := Trap.call_naming Rc r low st (.inr nr)
    obtain ⟨_, k1, k2, k3⟩ := (k q).2 r.1
    have a := Trap.call_hails Rc r low st nr
    have lt : m.r 5 % 16 < 16 := Nat.mod_lt _ (by decide)
    rw [g 0 (by decide), Sh.reg rdi, Sh.there, show title u t.x.p (m.r (rdi : Fin 16) % 16) = Trap.nameAt 0 m.h (m.r 5 % 16) by unfold title Trap.nameAt; rw [Sh.badge_ (q := m.r (rdi : Fin 16) % 16) lt]; rfl]
    exact ⟨a.1, a.2, fun va a o => by
      rw [v va a (by rw [show Trap.buf 0 m1.h q = Trap.buf 0 m.h q from k1, show Trap.len 0 m1.h q = Trap.len 0 m.h q from k2, ← Sh.at_ r.1.1, ← Sh.len r.1.1]; exact o), k3, Sh.sees_ r.1]⟩
  titled := fun {n t n' k' t' q} R P big h h' pr => by
    obtain ⟨m, m', Sh, Rc, Sh', A⟩ := Bg.rests_ R P big h h'
    have l := (Sh.there q).1 pr
    unfold title
    rw [Sh'.badge_ l.1, Sh.badge_ l.1]
    exact Trap.away_name Rc l (A q rfl)
  launches := fun {t t' q} A => by
    obtain ⟨m, m1, m', Sh, Rc, r, low, nr, st, Sh', Aw⟩ := Bg.asked A (by decide)
    have l1 := (Trap.trap_keeps Rc r.1 (.inr (Trap.goes_on low (by omega))) st).1
    obtain ⟨_, g, _, _, _, _, v⟩ := Sh'.stays (Rc.next st) l1 (Aw q rfl)
    obtain ⟨a1, a2, _⟩ := Trap.launches_all Rc r low st nr
    have wq := a2 q r.1.1
    rw [g 0 (by decide), Sh.reg rdi, Sh.reg rsi, Sh.sees_ r.1]
    exact ⟨fun va a o => by rw [v va a (by rw [wq.1, wq.2, ← Sh.at_ r.1.1, ← Sh.len r.1.1]; exact o), a1, Sh.sees_ r.1], fun h5 h4 th ⟨q', hq, np⟩ => ((Trap.launch_works Rc r low st nr).2 h5 h4 th ⟨q', hq, fun l => np ((Sh.there q').2 l)⟩).1⟩
  begins := fun {t t' q q'} A ans hq => by
    obtain ⟨m, m1, m', Sh, Rc, r, low, nr, st, Sh', Aw⟩ := Bg.asked A (by decide)
    have l1 := (Trap.trap_keeps Rc r.1 (.inr (Trap.goes_on low (by omega))) st).1
    rw [(Sh'.stays (Rc.next st) l1 (Aw q (.inl rfl))).2.1 0 (by decide)] at ans
    subst ans
    obtain ⟨nl, l', _, fr, x, rd, vw⟩ := Trap.call_starts Rc r low st nr hq
    have z := (Trap.launches_all Rc r low st nr).2.2 hq
    obtain ⟨b1, b2, _, b4, _, _, b7⟩ := Sh'.stays (Rc.next st) l' (Aw _ (.inr rfl))
    rw [z] at b4 b7
    rw [Sh.reg rdi, Sh.reg rsi]
    exact ⟨fun h => nl ((Sh.there _).1 h), b1, fun i hi => (b2 i hi).trans (fr i hi), b4.elim id id, x, fun va h => (Sh.sees_ r.1 _ _).trans (rd va h), fun va a => (b7 va a (Trap.outside_closed _ _)).trans (vw va a)⟩
/-- **The message that a program finds**, whoever runs before.  `q` calls service 3 in `t`; in `ta` a program runs, neither `q` nor the receiver `q'` has run before that, and the answer is 0; and in `t'`, `ta` itself or a later state, the receiver runs for the first time since the call.  Then the
    processor finds in its window, wherever it has the translations from, the words that the sender had in `t` -/
theorem Serves.mail (S : Serves u t0) {ta : TFull} {q q' : Nat} (A : Asked u t0 t ta q 3 (fun x => x = q ∨ x = q')) (to : (t.x.p.st.g rdi).toNat = q') (ne : q' ≠ q) (ok : regOf u ta.x.p q 0 = 0)
    (R : RunsT u t0 n ta) (P : Passes u (Idle u (· = q')) ta n' k' t') (big : n + n' < 2 ^ 64) (h' : t'.x.p.prog.isSome) (w : Who u t'.x.p q') {i : Nat} (hi : i < (t.x.p.st.g rdx).toNat) {M} (U : Uses t'.old M) :
    finds M (now t'.x.p) (root t'.x.p) (winAt u t.x.p q' + 8 * i) .read = sight u t.x.p q ((t.x.p.st.g rsi).toNat + 8 * i) ∧ sight u t.x.p q ((t.x.p.st.g rsi).toNat + 8 * i) ≠ none := by
  obtain ⟨_, b, _, _, z, d, _⟩ := S.delivers A to ne ok
  have ha : ta.x.p.prog.isSome := by obtain ⟨_, _, _, _, _, _, _, _, h, _⟩ := A; exact h
  obtain ⟨x, _, un, _, fd⟩ := S.own (P.runs R) big h'
  obtain rfl := un _ w
  have r := (S.rests R P big ha h' b).2.2.2.2.2.2 (winAt u t.x.p q' + 8 * i) .read (by unfold Beside; rw [show kword u ta.x.p (131108 + q') = 0 from z]; exact Trap.outside_closed _ _)
  exact ⟨(fd M U _ _).trans (r.trans (d i hi).2), (d i hi).1⟩
/-- **What a new program finds when it runs for the first time**, whoever runs before: 0 in all registers, the address that its parent gave, and one page there, a copy of its parent's -/
theorem Serves.birth (S : Serves u t0) {ta : TFull} {q q' : Nat} (A : Asked u t0 t ta q 0 (fun x => x = q ∨ x = q')) (ans : regOf u ta.x.p q 0 = q') (hq : q' < 16)
    (R : RunsT u t0 n ta) (P : Passes u (Idle u (· = q')) ta n' k' t') (big : n + n' < 2 ^ 64) (h' : t'.x.p.prog.isSome) (w : Who u t'.x.p q') :
    (∀ r, t'.x.p.st.g r = 0) ∧ t'.x.p.ip = t.x.p.st.g rdi ∧ t'.x.p.prog = some 514 ∧ ∃ v : Nat → Nat, (∀ va, va / 4096 = (t.x.p.st.g rsi).toNat / 4096 → sight u t.x.p q va = some (v (va % 4096 / 8))) ∧
      ∀ M, Uses t'.old M → ∀ va a, finds M (now t'.x.p) (root t'.x.p) va a = if va / 4096 = (t.x.p.st.g rdi).toNat / 4096 ∧ a ≠ .write then some (v (va % 4096 / 8)) else none := by
  obtain ⟨_, b, g, z, v, rd, d⟩ := S.begins A ans hq
  have ha : ta.x.p.prog.isSome := by obtain ⟨_, _, _, _, _, _, _, _, h, _⟩ := A; exact h
  obtain ⟨x, _, un, rg, fd⟩ := S.own (P.runs R) big h'
  obtain rfl := un _ w
  obtain ⟨_, r1, _, _, _, _, r2⟩ := S.rests R P big ha h' b
  have g : ∀ i, i < 18 → cpuReg t'.x.p i = Trap.fresh (t.x.p.st.g rdi).toNat i := fun i hi => (rg i hi).symm.trans ((r1 i hi).trans (g i hi))
  refine ⟨fun r => BitVec.eq_of_toNat_eq ?_, BitVec.eq_of_toNat_eq (g 16 (by decide)), ?_, v, rd, fun M U va a => (fd M U va a).trans ((r2 va a ?_).trans (d va a))⟩
  · have e := g r.val (by omega)
    unfold cpuReg Trap.fresh at e
    rw [dif_pos r.isLt, if_neg (by omega), if_neg (by omega)] at e; exact e
  · obtain ⟨f, ef⟩ := Option.isSome_iff_exists.1 h'
    have e := g 17 (by decide)
    unfold cpuReg at e
    rw [dif_neg (by decide), if_neg (by decide), ef] at e
    rw [ef]; exact congrArg some (BitVec.eq_of_toNat_eq e)
  · unfold Beside; rw [show kword u ta.x.p (131108 + q') = 0 from z]; exact Trap.outside_closed _ _
end
end KernelRuns
#print axioms KernelRuns.Begun.serves
#print axioms KernelRuns.Serves.mail
#print axioms KernelRuns.Serves.birth
