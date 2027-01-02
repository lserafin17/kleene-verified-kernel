-- SPDX-License-Identifier: Apache-2.0
/-
  The machine code that enters and leaves the kernel.  Trap.lean assumes it (`Step.trap`); here it is written, 71 instructions (72 for the processor, since `cld` stands for `cld` and `clac`), and proved.

    Part 1  the code, as a list; testing/Stub.lean prints it for the assembler
    Part 2  the processor: what these instructions do, the table of interrupts, how the processor enters the kernel
    Part 3  steps of the whole machine, instruction by instruction; programs may do anything a processor lets them do
    Part 4  the code, one instruction after the other: the way in (`enter_run`) and the way out (`leave_run`)
    Part 5  with the compiled functions `trap` and `boot` in between
    Part 6  what holds for the whole machine
    Part 7  examples

  Main theorems: trip (the code does what `Step.trap` says), never_fails, kernel_ends, first_runs, always_mapped, is_reached (so all of Trap.lean applies),
  gives_back (a page that a program gives back is gone), unnoticed (a program doesn't notice an interrupt, as a statement about the processor's registers), same_program and first_stays (what the processor
  fetches for a program doesn't change until it ends, and for the first one it is the image that was linked to the kernel), ends_free (what the end of a program leaves: free memory).
  Trusted: Part 2, which is compared with QEMU instruction by instruction (testing/Trace.lean); that compiled code does what Core MIR says
  and keeps rsp and the stack above it; and the start-up code, which writes the kernel's own tables (`KTab`), and the linker, which puts zeros and the image into the kernel's structure (`Starts.h`, `Starts.img`).  Every access of the kernel to memory goes through the
  page tables that CR3 names; compiled code runs with the kernel's own top table, which nothing changes.  Not covered: interrupts inside the kernel (every gate disables them, so only non-maskable ones are left).
-/
import Trap
open FailKAT
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace MIR.Calls.Paging.Process.Trap.Entry
open MIR X86

/-- `omega` for addresses that are compared with two multiples of a page above `KV`: with the number `KV` behind a variable, which it doesn't compute with -/
macro "komega" : tactic => `(tactic| ((try generalize KV = K at *); omega))
/-! ## Part 1. The machine code -/
/-- The instructions that are needed.  `r` is the number of a general register (0 to 15 in the order of `frame`: rax, rbx, rcx,
    rdx, rsi, rdi, rbp, rsp, r8 to r15), `c` a word of the kernel's structure, `l` a place in the list of instructions.
    `cld` stands for two instructions of the processor, `cld` and `clac` behind it, which clear the flags DF and AC.  (They count as one here: no interrupt comes in between, since the kernel runs with interrupts off.) -/
inductive Instr
  | push (n : Nat) | pushm (c : Nat) | pop (r : Nat)
  | st (c r : Nat) | ld (r c : Nat) | lea (r c : Nat)
  | cld | call (f : String) | test (r : Nat) | jz (l : Nat) | jmp (l : Nat)
  | imm (r n : Nat) | shl (r n : Nat) | cr3 (r : Nat) | iretq | hlt
  deriving DecidableEq, Repr
/-- the word of the kernel's structure where register `i` of the interrupted program is stored -/
abbrev fr (i : Nat) : Nat := 131141 + i
/-- CR3 with the kernel's own top table, in frame 4092 -/
abbrev kcr3 : Nat := 16760832
/-- the selectors of the programs' segments, with privilege level 3 -/
abbrev ucs : Nat := 35
abbrev uss : Nat := 27
/-- **The code.**  0: a system call; 3: the timer; 6: the serial port; 9, 10: something that the program did wrong, without and with an error code from
    the processor; 11: common to all; 41: the way out; 66: nobody can run; 68: the start.  Before `trap` is called, CR3 gets the kernel's own top table. -/
def code : List Instr := [
  .push 0, .push 0, .jmp 11,
  .push 0, .push 1, .jmp 11,
  .push 0, .push 3, .jmp 11,
  .push 0,
  .push 2,
  .st (fr 0) 0, .st (fr 1) 1, .st (fr 2) 2, .st (fr 3) 3, .st (fr 4) 4, .st (fr 5) 5, .st (fr 6) 6, .st (fr 8) 8, .st (fr 9) 9,
  .st (fr 10) 10, .st (fr 11) 11, .st (fr 12) 12, .st (fr 13) 13, .st (fr 14) 14, .st (fr 15) 15,
  .pop 4, .pop 0,                       -- the reason, and the processor's error code
  .pop 0, .st (fr 16) 0,                -- rip
  .pop 0,                               -- cs
  .pop 0, .st (fr 17) 0,                -- rflags
  .pop 0, .st (fr 7) 0,                 -- rsp
  .pop 0,                               -- ss
  .cld, .imm 0 kcr3, .cr3 0, .lea 5 0, .call "trap",    -- .cld: `cld` and `clac`
  .test 0, .jz 66, .shl 0 12, .cr3 0,
  .push uss, .pushm (fr 7), .pushm (fr 17), .push ucs, .pushm (fr 16),
  .ld 1 (fr 1), .ld 2 (fr 2), .ld 3 (fr 3), .ld 4 (fr 4), .ld 5 (fr 5), .ld 6 (fr 6), .ld 8 (fr 8), .ld 9 (fr 9), .ld 10 (fr 10),
  .ld 11 (fr 11), .ld 12 (fr 12), .ld 13 (fr 13), .ld 14 (fr 14), .ld 15 (fr 15), .ld 0 (fr 0),
  .iretq,
  .hlt, .jmp 66,
  .lea 5 0, .call "boot", .jmp 41]

/-! ## Part 2. The processor -/
inductive Mode | user | kern (pc : Nat) | halted
  deriving DecidableEq, Repr
/-- The state of the processor and the memory. -/
structure Cpu where
  X : PMem
  h : Heap Val
  /-- the sixteen general registers -/
  g : Nat → Nat
  /-- rip and rflags; of a program only.  In the kernel, `mode` says where it is, and only three flags matter.  `df`: **the direction flag or AC is set**, for a program can set both, and they are still set when the kernel begins.
      Compiled code relies on the first being clear, and while AC is set the processor would let the kernel read and write the pages of programs (SMAP) -/
  ip : Nat
  fl : Nat
  df : Bool
  zf : Bool
  /-- the whole of CR3 -/
  cr3 : Nat
  /-- the kernel's stack: the word at an address -/
  stk : Nat → Nat
  mode : Mode
/-- where things are: the address of the kernel's structure, the top of the kernel's stack (which the processor knows from the
    task state segment), its size, and how much of it compiled code needs, all in bytes; and the address of each instruction.  All this is
    at `KV` and above: the code in the first two megabytes, which can't be written, the stack behind them, where nothing can be executed, and below the kernel's own tables, and the frames at 16 MB. -/
structure Lay where
  kv : Nat
  top : Nat
  room : Nat
  need : Nat
  loc : Nat → Nat
  frames : kv + 32 = KV + 4096 * 4096
  low : KV + 2097152 + room ≤ top
  high : top ≤ KV + 4092 * 4096
  code : ∀ pc, KV ≤ loc pc ∧ loc pc + 16 ≤ KV + 2097152
  align : top % 16 = 0
  fits : need + 96 ≤ room
  below : room ≤ top
/-- a word on the stack -/
def Lay.on (y : Lay) (a : Nat) : Bool := decide (y.top - y.room ≤ a ∧ a + 8 ≤ y.top ∧ a % 8 = 0)
/-- The flags that a program can have: bits 1 and 9 (interrupts enabled) are set, and the others that aren't its to change are 0,
    among them the level of privilege for input and output (bits 12 and 13).  2444757 has the bits that it can change: CF, PF, AF, ZF, SF, TF, DF,
    OF, NT, RF, AC, ID. -/
def legal (f : Nat) : Bool := f ||| 2444757 == 2445271
/-- **The kernel reaches the address `va`** in this way: the page tables that CR3 names allow it, and lead to the right place -/
def Cpu.at (p : Nat) (s : Cpu) (va : Nat) (a : Acc) : Bool := kern (machine s.X p s.h) (s.cr3 / 4096) va a == some (va - KV)
def pushv (y : Lay) (p : Nat) (s : Cpu) (v : Nat) : Option Cpu :=
  if y.on (s.g 7 - 8) ∧ s.at p (s.g 7 - 8) .write then some { s with g := upd s.g 7 (s.g 7 - 8), stk := upd s.stk (s.g 7 - 8) v } else none
/-- a word of the kernel's structure -/
def word (p : Nat) (h : Heap Val) (c : Nat) : Option Nat := match h (.ptr (p + c)) with | some (.int (.ofNat n)) => some n | _ => none
/-- the same word, read by the processor -/
def rd (y : Lay) (p : Nat) (s : Cpu) (c : Nat) : Option Nat := if s.at p (y.kv + 8 * c) .read then word p s.h c else none
def goto (s : Cpu) (l : Nat) : Cpu := { s with mode := .kern l }
/-- **What an instruction does**, except `call`; `none` is a fault in the kernel, among them those of the page tables, or something else that must not happen. -/
def exec (y : Lay) (p : Nat) (pc : Nat) (s : Cpu) : Instr → Option Cpu
  | .push n => (pushv y p s n).map (goto · (pc + 1))
  | .pushm c => ((rd y p s c).bind (pushv y p s)).map (goto · (pc + 1))
  | .pop r => if y.on (s.g 7) ∧ s.at p (s.g 7) .read then some { s with g := upd (upd s.g 7 (s.g 7 + 8)) r (s.stk (s.g 7)), mode := .kern (pc + 1) } else none
  | .st c r => if (word p s.h c).isSome ∧ s.at p (y.kv + 8 * c) .write then some { s with h := hset s.h (p + c) (.int (s.g r)), mode := .kern (pc + 1) } else none
  | .ld r c => (rd y p s c).map fun v => { s with g := upd s.g r v, mode := .kern (pc + 1) }
  | .lea r c => some { s with g := upd s.g r (y.kv + 8 * c), mode := .kern (pc + 1) }
  | .cld => some { s with df := false, mode := .kern (pc + 1) }
  | .call _ => none
  | .test r => some { s with zf := s.g r == 0, mode := .kern (pc + 1) }
  | .jz l => some (goto s (if s.zf then l else pc + 1))
  | .jmp l => some (goto s l)
  | .imm r n => some { s with g := upd s.g r n, mode := .kern (pc + 1) }
  | .shl r n => some { s with g := upd s.g r (s.g r * 2 ^ n % 2 ^ 64), mode := .kern (pc + 1) }
  -- bits 0 to 11 and 52 to 63 mean something else
  | .cr3 r => if s.g r % 4096 = 0 ∧ s.g r < 2 ^ 52 then some { s with cr3 := s.g r, mode := .kern (pc + 1) } else none
  -- the return to user mode: the processor faults if the address isn't canonical or the selectors are wrong
  | .iretq => let a := s.g 7
    if y.on a ∧ y.on (a + 32) ∧ (List.range 5).all (fun i => s.at p (a + 8 * i) .read) ∧ s.stk a < 2 ^ 47 ∧ s.stk (a + 8) = ucs ∧ legal (s.stk (a + 16)) ∧ s.stk (a + 32) = uss then
      some { s with g := upd s.g 7 (s.stk (a + 24)), ip := s.stk a, fl := s.stk (a + 16), mode := .user } else none
  | .hlt => some { s with mode := .halted }

/-- the exceptions for which the processor stores an error code -/
def hasErr (v : Nat) : Bool := v ∈ [8, 10, 11, 12, 13, 14, 17, 21, 29, 30]
/-- **The interrupt descriptor table**: for each vector where the kernel's code begins, and whether a program may use it with `int`.
    Every gate disables interrupts.  36 is the first serial port, line 4 of the interrupt controller; whatever else comes from a device counts as the timer. -/
def idt (v : Nat) : Nat × Bool := if v = 128 then (0, true) else if v = 36 then (6, false) else if 32 ≤ v then (3, false) else if hasErr v then (10, false) else (9, false)
/-- what interrupts a program: its own instruction `int n`, an exception, or a device -/
inductive Event | int (n : Nat) | exc (v : Nat) | irq (v : Nat)
  deriving DecidableEq, Repr
def Event.ok : Event → Prop | .int n => n < 256 | .exc v => v < 32 | .irq v => 32 ≤ v ∧ v < 256 ∧ v ≠ 128
/-- the vector, and whether there is an error code.  A vector that `int` may not use leads to exception 13. -/
def Event.vec : Event → Nat × Bool | .int n => if (idt n).2 then (n, false) else (13, true) | .exc v => (v, hasErr v) | .irq v => (v, false)
/-- what `trap` should be told -/
def Event.why : Event → Nat | .int n => if n = 128 then 0 else 2 | .exc _ => 2 | .irq v => if v = 36 then 3 else 1
/-- **The processor enters the kernel**: it changes to the kernel's stack and stores five words there, perhaps an error code.
    `cs`, `ss`, `err`: whatever the processor finds or thinks. -/
def deliver (y : Lay) (s : Cpu) (e : Event) (cs ss err : Nat) : Cpu :=
  let k := upd (upd (upd (upd (upd s.stk (y.top - 8) ss) (y.top - 16) (s.g 7)) (y.top - 24) s.fl) (y.top - 32) cs) (y.top - 40) s.ip
  let (v, b) := e.vec
  { s with g := upd s.g 7 (if b then y.top - 48 else y.top - 40), stk := if b then upd k (y.top - 48) err else k, df := s.fl.testBit 10 || s.fl.testBit 18, zf := s.fl.testBit 6, mode := .kern (idt v).1 }

/-! ## Part 3. Steps of the machine -/
/-- **The kernel finds itself**: with these page tables it reaches the first gigabyte of the physical memory at `KV`, with the rights that `kmay` says, no less and no more: it can't write to its code, nor execute anything else.
    Its code, stack and structure are there, and the tables that the processor needs for an interrupt. -/
def Sees (p : Nat) (X : PMem) (h : Heap Val) (cr3 : Nat) : Prop := ∀ a, a < 2 ^ 30 → ∀ acc, kern (machine X p h) (cr3 / 4096) (KV + a) acc = if kmay a acc then some a else none
/-- The kernel's code calls a compiled function correctly: the first argument is the kernel's structure, the stack is aligned
    and has enough room, and the direction flag and AC are clear; and the function finds the kernel's memory **at every moment, whatever it writes to that
    memory**, page tables of programs included. -/
def Ready (y : Lay) (p : Nat) (s : Cpu) : Prop :=
  s.g 5 = y.kv ∧ s.g 7 % 16 = 0 ∧ y.top - y.room + y.need ≤ s.g 7 ∧ s.g 7 ≤ y.top ∧ s.df = false ∧ ∀ h, Sees p s.X h s.cr3
/-- the call, in Core MIR -/
abbrev callee (p : Nat) (f : String) (s : Cpu) : Cfg := enter prog f (some 0) s.h (argL [.ptr p, .int (s.g 4)]) []
def Instr.simple : Instr → Bool | .call _ => false | _ => true
/-- **A step in the kernel**; `none` is a fault or something else that must never happen: an instruction that fails, a wrong
    call, and a compiled function that does something undefined, panics, doesn't end, or
    doesn't answer with a number.  Of the function that is called, only
    this is known: it does what Core MIR says, the answer is in rax, and rsp and the stack above it are as before. -/
inductive KStep (y : Lay) (p : Nat) : Cpu → Option Cpu → Prop
  | one {s pc i} : s.mode = .kern pc → code[pc]? = some i → i.simple = true → KStep y p s (exec y p pc s i)
  | lost {s pc} : s.mode = .kern pc → code[pc]? = none → KStep y p s none
  | wrong {s pc f} : s.mode = .kern pc → code[pc]? = some (.call f) → ¬ Ready y p s → KStep y p s none
  -- the instruction itself can't be fetched (none is longer than 15 bytes)
  | blind {s pc} : s.mode = .kern pc → ¬ (∀ b, b < 16 → s.at p (y.loc pc + b) .exec = true) → KStep y p s none
  | endless {s pc f} : s.mode = .kern pc → code[pc]? = some (.call f) → ¬ Halts prog (callee p f s) → KStep y p s none
  | fail {s pc f w c} : s.mode = .kern pc → code[pc]? = some (.call f) → Runs prog (callee p f s) w c → c = .ub ∨ c = .panic → KStep y p s none
  | odd {s pc f w h' l} : s.mode = .kern pc → code[pc]? = some (.call f) → Runs prog (callee p f s) w (.done h' l) → (∀ a : Nat, l 0 ≠ .int a) → KStep y p s none
  | call {s pc f w h' l g' df zf stk'} {a : Nat} : s.mode = .kern pc → code[pc]? = some (.call f) → Ready y p s →
      Runs prog (callee p f s) w (.done h' l) → l 0 = .int a → g' 0 = a → g' 7 = s.g 7 → (∀ b, s.g 7 ≤ b → stk' b = s.stk b) →
      KStep y p s (some { s with h := h', g := g', df := df, zf := zf, stk := stk', mode := .kern (pc + 1) })
/-- register `i` of a program, in the order of `frame` -/
def Cpu.reg (s : Cpu) (i : Nat) : Nat := if i < 16 then s.g i else if i = 16 then s.ip else s.fl
/-- the state `m` of the machine of `Trap.lean` that belongs to `s` -/
structure Shows (s : Cpu) (m : Mach) : Prop where
  X : m.X = s.X
  h : m.h = s.h
  r : s.mode = .user → ∀ i, i < 18 → m.r i = s.reg i
  c : (if s.mode = .halted then 0 else s.cr3) = m.c * 4096
/-- the same state, as a function -/
def Cpu.mach (s : Cpu) : Mach := ⟨s.X, s.h, s.reg, s.cr3 / 4096⟩
/-- what a program does, or what happens to it -/
inductive Deed | comp | write (va v : Nat) | event (e : Event)
/-- **A step while a program runs.**  It changes its registers in any way, but only those flags that a program can change; it writes
    where its page tables allow; or it is interrupted.  `ip` is the address where it would go on; for an instruction `int`, that is the
    next one. -/
inductive UStep (y : Lay) (p : Nat) : Cpu → Deed → Cpu → Prop
  | comp {s g ip fl} : s.mode = .user → (∀ i, i < 16 → g i < 2 ^ 64) → ip < 2 ^ 64 → legal fl = true → UStep y p s .comp { s with g := g, ip := ip, fl := fl }
  | write {s va v} : s.mode = .user → v < 2 ^ 64 → UStep y p s (.write va v) { s with X := (cpuWrite p s.mach va v).X, h := (cpuWrite p s.mach va v).h }
  | event {s e cs ss err} : s.mode = .user → e.ok → UStep y p s (.event e) (deliver y s e cs ss err)
/-- **A step of the machine**, in the kernel or not.  While a program runs, the processor must be able to enter the kernel at any moment: if the kernel isn't mapped then,
    that is a failure too. -/
inductive Go (y : Lay) (p : Nat) : Cpu → Option Cpu → Prop
  | user {s a s'} : UStep y p s a s' → Go y p s (some s')
  | kern {s o} : KStep y p s o → Go y p s o
  | lost {s} : s.mode = .user → ¬ Sees p s.X s.h s.cr3 → Go y p s none
/-- the processor when the start-up code jumps to the kernel: memory full of zeros where the kernel's structure is, but behind it the image with the first program, an
    empty stack, the kernel's own tables in their place and in use, and the address of the first program in rsi, with room for the 16 pages of the image -/
structure Starts (y : Lay) (p : Nat) (X : PMem) (H0 : Heap Val) (s : Cpu) : Prop where
  tab : KTab X
  X : s.X = X
  h : Join (zeros p) H0 s.h
  img : ∃ img, Image p H0 img
  pc : s.g 4 + 65536 ≤ 2 ^ 47
  sp : s.g 7 = y.top
  df : s.df = false
  cr3 : s.cr3 = kcr3
  mode : s.mode = .kern 68
/-- **what the machine can reach** -/
inductive Reach (y : Lay) (p : Nat) (X : PMem) (H0 : Heap Val) : Cpu → Prop
  | start {s} : Starts y p X H0 s → Reach y p X H0 s
  | go {s s'} : Reach y p X H0 s → Go y p s (some s') → Reach y p X H0 s'

/-- From `s` the kernel's code gets to a state with `Q`: on every path, after finitely many steps, and nothing bad happens on the way. -/
inductive Leads (y : Lay) (p : Nat) (Q : Cpu → Prop) : Cpu → Prop
  | here {s} : Q s → (∀ l, s.mode ≠ .kern l) → Leads y p Q s
  | step {s} : (∃ s', KStep y p s (some s')) → ¬ KStep y p s none → (∀ s', KStep y p s (some s') → Leads y p Q s') → Leads y p Q s

/-! ## Part 4. Every instruction -/
section
variable {y : Lay} {p : Nat} {Q : Cpu → Prop}
theorem KStep.kern {s o} (h : KStep y p s o) : ∃ l, s.mode = .kern l := by cases h <;> exact ⟨_, ‹_›⟩
theorem Sees.at {s : Cpu} (V : Sees p s.X s.h s.cr3) {va} (a) (l : KV + 2097152 ≤ va) (h : va < KV + 2 ^ 30) (n : a ≠ .exec := by nofun) : s.at p va a = true := by
  unfold Cpu.at
  have := V (va - KV) (by omega) a
  rw [show KV + (va - KV) = va by omega, if_pos (kmay_data (by omega) n)] at this
  rw [this]; exact beq_self_eq_true _
theorem Sees.at_code {s : Cpu} (V : Sees p s.X s.h s.cr3) {va} (a) (l : KV ≤ va) (h : va < KV + 2097152) (n : a ≠ .write := by nofun) : s.at p va a = true := by
  unfold Cpu.at
  have := V (va - KV) (by omega) a
  rw [show KV + (va - KV) = va by omega, if_pos (kmay_code (by omega) n)] at this
  rw [this]; exact beq_self_eq_true _
theorem Sees.fetch {s : Cpu} (V : Sees p s.X s.h s.cr3) (pc) : ∀ b, b < 16 → s.at p (y.loc pc + b) .exec = true := fun b h => by
  have := y.code pc
  exact V.at_code _ (by omega) (by omega)
/-- memory is the machine's outside of the kernel's frames, whatever is in the kernel's structure -/
theorem machine_phys (X : PMem) (p h) : ∃ m, machine X p h = phys X m := by
  refine ⟨fun j => num h (p + 4 + j), funext fun k => ?_⟩
  by_cases c : 2097152 ≤ k ∧ k < 2097152 + 131072
  · rw [machine_in c]; exact (if_pos c).symm
  · rw [machine_out c]; exact (if_neg c).symm
/-- **with its own top table the kernel always finds itself** -/
theorem own_sees {X : PMem} (T : KTab X) (h : Heap Val) : Sees p X h kcr3 := fun a l acc => by
  obtain ⟨m, e⟩ := machine_phys X p h
  rw [e]; exact T.kern m l acc
/-- **The two views of the frames agree.**  Word `k` of the frames is at word `4 + k` of the kernel's structure, where compiled code finds it; and that address leads to the
    physical word `2097152 + k`, where `machine`, and so the processor when it translates addresses, finds it. -/
theorem Sees.frame_word {X : PMem} {h : Heap Val} {cr3 k : Nat} (V : Sees p X h cr3) (y : Lay) (hk : k < 131072) (acc) (n : acc ≠ .exec) :
    kern (machine X p h) (cr3 / 4096) (y.kv + 8 * (4 + k)) acc = some (8 * (2097152 + k)) := by
  have := y.frames
  rw [show y.kv + 8 * (4 + k) = KV + 8 * (2097152 + k) by omega]; exact (V _ (by omega) acc).trans (if_pos (kmay_data (by omega) n))
/-- `frame` isn't part of any page table -/
theorem machine_fr {X : PMem} {h : Heap Val} {i n : Nat} : machine X p (hset h (p + fr i) (.int (Int.ofNat n))) = machine X p h := funext fun k => by
  by_cases c : 2097152 ≤ k ∧ k < 2097152 + 131072
  · rw [machine_in c, machine_in c]; exact (num_hset h _ _ n).trans (if_neg (by unfold fr; omega))
  · rw [machine_out c, machine_out c]
theorem Sees.set {X : PMem} {h : Heap Val} {cr3 i n : Nat} (V : Sees p X h cr3) : Sees p X (hset h (p + fr i) (.int (Int.ofNat n))) cr3 := by
  unfold Sees; rw [machine_fr]; exact V
theorem at_five {s : Cpu} (V : Sees p s.X s.h s.cr3) {a} (h1 : KV + 2097152 ≤ a) (h2 : a + 40 ≤ KV + 2 ^ 30) : (List.range 5).all (fun i => s.at p (a + 8 * i) .read) = true :=
  List.all_eq_true.2 fun i hi => by have := List.mem_range.1 hi; exact V.at _ (by omega) (by omega)
theorem and_third {A B C D : Prop} (h : A ∧ B ∧ D) (c : C) : A ∧ B ∧ C ∧ D := ⟨h.1, h.2.1, c, h.2.2⟩
theorem Lay.fr_in (y : Lay) {i} (hi : i < 18) : KV + 2097152 ≤ y.kv + 8 * fr i ∧ y.kv + 8 * fr i < KV + 2 ^ 30 := by
  have := y.frames; unfold fr; omega
theorem Lay.on_in {y : Lay} {a} (h : y.on a = true) : KV + 2097152 ≤ a ∧ a < KV + 2 ^ 30 := by
  have := y.low; have := y.high
  unfold Lay.on at h; rw [decide_eq_true_eq] at h; omega
theorem Lay.low96 (y : Lay) {b : Nat} (T : y.top = b + 96) : KV + 2097152 ≤ b := by
  have := y.low; have := y.fits; komega
theorem Leads.one {s pc i} (V : Sees p s.X s.h s.cr3) (m : s.mode = .kern pc) (c : code[pc]? = some i) (b : i.simple = true)
    (h : ∃ s', exec y p pc s i = some s' ∧ Leads y p Q s') : Leads y p Q s := by
  obtain ⟨s', e, l⟩ := h
  have u : ∀ o, KStep y p s o → o = some s' := fun o k => by
    cases k with
    | one m' c' _ => rw [m] at m'; cases m'; rw [c] at c'; cases c'; exact e
    | lost m' c' => rw [m] at m'; cases m'; rw [c] at c'; cases c'
    | blind m' n => exact absurd (V.fetch _) n
    | _ m' c' => rw [m] at m'; cases m'; rw [c] at c'; cases c'; cases b
  refine .step ⟨s', e ▸ .one m c b⟩ (fun k => ?_) fun t k => ?_
  · cases u _ k
  · cases u _ k; exact l
theorem Leads.imp {Q'} {s} (h : Leads y p Q s) (i : ∀ s, Q s → Q' s) : Leads y p Q' s := by
  induction h with
  | here q n => exact .here (i _ q) n
  | step e n _ ih => exact .step e n ih
theorem on_ok {b k : Nat} (h : y.top = b + 96) (a : k % 8 = 0) (l : k + 8 ≤ 96) : y.on (b + k) = true := by
  have := y.align; have := y.fits; have := y.below
  unfold Lay.on; rw [decide_eq_true_eq]; omega
theorem word_hset (h : Heap Val) (c n c') : word p (hset h (p + c) (.int (Int.ofNat n))) c' = if c' = c then some n else word p h c' := by
  unfold word hset
  by_cases e : c' = c
  · subst e; simp
  · rw [if_neg e]; simp only [Val.ptr.injEq]; rw [if_neg (by omega)]
/-- the 18 words of `frame` are there -/
def Has18 (p : Nat) (h : Heap Val) (f : Nat → Nat) : Prop := ∀ i, i < 18 → word p h (fr i) = some (f i)
end

section
variable {y : Lay} {p : Nat} {Q : Cpu → Prop} {b : Nat} (T : y.top = b + 96)
  {X : PMem} {h : Heap Val} {g stk f : Nat → Nat} {ip fl cr3 pc : Nat} {df zf : Bool}
theorem has_set (H : Has18 p h f) (i n : Nat) (hi : i < 18) : Has18 p (hset h (p + fr i) (.int (Int.ofNat n))) (upd f i n) := fun j hj => by
  rw [word_hset]; unfold upd fr
  by_cases e : j = i
  · rw [if_pos e, if_pos (by omega)]
  · rw [if_neg e, if_neg (by omega)]; exact H j hj
/-! what each instruction does while the 18 words are there and rsp is `b + k`, `b + 96` being the top of the stack -/
theorem i_st {i r} (c : code[pc]? = some (.st (fr i) r)) (hi : i < 18) (V : Sees p X h cr3) (H : Has18 p h f)
    (L : Sees p X (hset h (p + fr i) (.int (Int.ofNat (g r)))) cr3 → Has18 p (hset h (p + fr i) (.int (Int.ofNat (g r)))) (upd f i (g r)) → Leads y p Q ⟨X, hset h (p + fr i) (.int (Int.ofNat (g r))), g, ip, fl, df, zf, cr3, stk, .kern (pc + 1)⟩) :
    Leads y p Q ⟨X, h, g, ip, fl, df, zf, cr3, stk, .kern pc⟩ :=
  .one V rfl c rfl ⟨_, if_pos ⟨by show (word p h (fr i)).isSome = true; rw [H i hi]; rfl, Sees.at (s := ⟨X, h, g, ip, fl, df, zf, cr3, stk, .kern pc⟩) V _ (y.fr_in hi).1 (y.fr_in hi).2⟩, L V.set (has_set H _ _ hi)⟩
theorem i_rd {i} (hi : i < 18) (V : Sees p X h cr3) (H : Has18 p h f) : rd y p ⟨X, h, g, ip, fl, df, zf, cr3, stk, .kern pc⟩ (fr i) = some (f i) :=
  (if_pos (Sees.at (s := ⟨X, h, g, ip, fl, df, zf, cr3, stk, .kern pc⟩) V _ (y.fr_in hi).1 (y.fr_in hi).2)).trans (H i hi)
theorem i_ld {i r} (c : code[pc]? = some (.ld r (fr i))) (hi : i < 18) (V : Sees p X h cr3) (H : Has18 p h f)
    (L : Leads y p Q ⟨X, h, upd g r (f i), ip, fl, df, zf, cr3, stk, .kern (pc + 1)⟩) :
    Leads y p Q ⟨X, h, g, ip, fl, df, zf, cr3, stk, .kern pc⟩ :=
  .one V rfl c rfl ⟨_, (congrArg (Option.map _) (i_rd hi V H) : _), L⟩
include T in
theorem i_pop {r k} (c : code[pc]? = some (.pop r)) (V : Sees p X h cr3) (g7 : g 7 = b + k) (hr : r ≠ 7) (a : k % 8 = 0) (l : k + 8 ≤ 96)
    (L : ∀ g' : Nat → Nat, g' 7 = b + (k + 8) → g' r = stk (b + k) → (∀ i, i ≠ 7 → i ≠ r → g' i = g i) → Leads y p Q ⟨X, h, g', ip, fl, df, zf, cr3, stk, .kern (pc + 1)⟩) :
    Leads y p Q ⟨X, h, g, ip, fl, df, zf, cr3, stk, .kern pc⟩ :=
  have o : y.on (g 7) = true := by rw [g7]; exact on_ok T a l
  .one V rfl c rfl ⟨_, if_pos ⟨o, Sees.at (s := ⟨X, h, g, ip, fl, df, zf, cr3, stk, .kern pc⟩) V _ (Lay.on_in o).1 (Lay.on_in o).2⟩,
    L _ (by rw [upd_ne _ _ hr.symm, upd_same]; show g 7 + 8 = _; omega) (by rw [upd_same]; show stk (g 7) = _; rw [g7]) fun i h7 h => by rw [upd_ne _ _ h, upd_ne _ _ h7]⟩
include T in
theorem i_pushv {k n v} {i : Instr} (c : code[pc]? = some i) (hi : i.simple = true) (V : Sees p X h cr3) (g7 : g 7 = b + n) (hn : n = k + 8) (a : k % 8 = 0) (l : k + 8 ≤ 96)
    (e : exec y p pc ⟨X, h, g, ip, fl, df, zf, cr3, stk, .kern pc⟩ i = (pushv y p ⟨X, h, g, ip, fl, df, zf, cr3, stk, .kern pc⟩ v).map (goto · (pc + 1)))
    (L : ∀ g' : Nat → Nat, g' 7 = b + k → (∀ i, i ≠ 7 → g' i = g i) → Leads y p Q ⟨X, h, g', ip, fl, df, zf, cr3, upd stk (b + k) v, .kern (pc + 1)⟩) :
    Leads y p Q ⟨X, h, g, ip, fl, df, zf, cr3, stk, .kern pc⟩ := by
  have q : g 7 - 8 = b + k := by omega
  have o : y.on (g 7 - 8) = true := by rw [q]; exact on_ok T a l
  refine .one V rfl c hi ⟨_, e.trans (congrArg (Option.map _) (if_pos ⟨o, Sees.at (s := ⟨X, h, g, ip, fl, df, zf, cr3, stk, .kern pc⟩) V _ (Lay.on_in o).1 (Lay.on_in o).2⟩)), ?_⟩
  have := L (upd g 7 (b + k)) (upd_same _ _ _) fun i h => upd_ne _ _ h
  show Leads y p Q ⟨X, h, upd g 7 (g 7 - 8), ip, fl, df, zf, cr3, upd stk (g 7 - 8) v, .kern (pc + 1)⟩
  rw [q]; exact this
include T in
theorem i_push {k n v} (c : code[pc]? = some (.push v)) (V : Sees p X h cr3) (g7 : g 7 = b + n) (hn : n = k + 8) (a : k % 8 = 0) (l : k + 8 ≤ 96)
    (L : ∀ g' : Nat → Nat, g' 7 = b + k → (∀ i, i ≠ 7 → g' i = g i) → Leads y p Q ⟨X, h, g', ip, fl, df, zf, cr3, upd stk (b + k) v, .kern (pc + 1)⟩) :
    Leads y p Q ⟨X, h, g, ip, fl, df, zf, cr3, stk, .kern pc⟩ := i_pushv T c rfl V g7 hn a l rfl L
include T in
theorem i_pushm {k n i} (c : code[pc]? = some (.pushm (fr i))) (hi : i < 18) (V : Sees p X h cr3) (H : Has18 p h f) (g7 : g 7 = b + n) (hn : n = k + 8) (a : k % 8 = 0) (l : k + 8 ≤ 96)
    (L : ∀ g' : Nat → Nat, g' 7 = b + k → (∀ i, i ≠ 7 → g' i = g i) → Leads y p Q ⟨X, h, g', ip, fl, df, zf, cr3, upd stk (b + k) (f i), .kern (pc + 1)⟩) :
    Leads y p Q ⟨X, h, g, ip, fl, df, zf, cr3, stk, .kern pc⟩ :=
  i_pushv T c rfl V g7 hn a l (congrArg (Option.map _) (congrArg (Option.bind · _) (i_rd hi V H) : _)) L
/-- what the stores do together -/
theorem store_all (r : Nat → Nat) : storeRegs p r h =
    [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 7].foldl (fun h i => hset h (p + fr i) (.int (Int.ofNat (r i)))) h := by
  funext x
  cases x with
  | ptr a =>
    simp only [List.foldl, hset, storeRegs, arr, Val.ptr.injEq, fr]
    by_cases c : p + 131141 ≤ a ∧ a < p + 131141 + 18
    · rw [if_pos c]
      obtain ⟨i, rfl⟩ : ∃ i, a = p + 131141 + i := ⟨a - (p + 131141), by omega⟩
      have hi : i < 18 := by omega
      rw [Nat.add_sub_cancel_left]
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Nat.add_assoc]
    · rw [if_neg c]
      repeat rw [if_neg (by omega)]
  | _ => rfl
include T in
/-- **instructions 11 to 39**: the registers are stored, the kernel's own page tables are in use, and everything is ready for the call -/
theorem common_run {why : Nat} (KT : KTab X) (V : Sees p X h cr3) (H : Has18 p h f) (g7 : g 7 = b + 40) (r : Nat → Nat) (hr : ∀ i, i < 16 → i ≠ 7 → r i = g i)
    (s0 : stk (b + 40) = why) (s2 : stk (b + 56) = r 16) (s4 : stk (b + 72) = r 17) (s5 : stk (b + 80) = r 7)
    (L : ∀ g' : Nat → Nat, g' 4 = why → g' 5 = y.kv → g' 7 = y.top →
      Leads y p Q ⟨X, storeRegs p r h, g', ip, fl, false, zf, kcr3, stk, .kern 40⟩) :
    Leads y p Q ⟨X, h, g, ip, fl, df, zf, cr3, stk, .kern 11⟩ := by
  iterate 15 refine i_st rfl (by decide) V H fun V H => ?_
  refine i_pop T rfl V g7 (by decide) (by decide) (by decide) fun g1 a1 b1 c1 => ?_
  refine i_pop T rfl V a1 (by decide) (by decide) (by decide) fun g2 a2 b2 c2 => ?_
  refine i_pop T rfl V a2 (by decide) (by decide) (by decide) fun g3 a3 b3 c3 => ?_
  refine i_st rfl (by decide) V H fun V H => ?_
  refine i_pop T rfl V a3 (by decide) (by decide) (by decide) fun g4 a4 b4 c4 => ?_
  refine i_pop T rfl V a4 (by decide) (by decide) (by decide) fun g5 a5 b5 c5 => ?_
  refine i_st rfl (by decide) V H fun V H => ?_
  refine i_pop T rfl V a5 (by decide) (by decide) (by decide) fun g6 a6 b6 c6 => ?_
  refine i_st rfl (by decide) V H fun V H => ?_
  refine i_pop T rfl V a6 (by decide) (by decide) (by decide) fun g7 a7 b7 c7 => ?_
  refine .one V rfl rfl rfl ⟨_, rfl, ?_⟩
  refine .one V rfl rfl rfl ⟨_, rfl, ?_⟩
  refine .one V rfl rfl rfl ⟨_, if_pos (by show upd g7 0 kcr3 0 % 4096 = 0 ∧ upd g7 0 kcr3 0 < 2 ^ 52; rw [upd_same]; exact ⟨rfl, (by decide : 16760832 < 4503599627370496)⟩), ?_⟩
  refine .one (own_sees KT _) rfl rfl rfl ⟨_, rfl, ?_⟩
  have L := L (upd (upd g7 0 kcr3) 5 y.kv) (by
    rw [upd_ne _ _ (by decide), upd_ne _ _ (by decide), c7 _ (by decide) (by decide), c6 _ (by decide) (by decide), c5 _ (by decide) (by decide), c4 _ (by decide) (by decide),
      c3 _ (by decide) (by decide), c2 _ (by decide) (by decide), b1, s0]) (upd_same _ _ _) (by rw [upd_ne _ _ (by decide), upd_ne _ _ (by decide), a7, T])
  rw [store_all] at L
  simp only [List.foldl] at L
  rw [b3, s2, b5, s4, b6, s5]
  rw [hr 0, hr 1, hr 2, hr 3, hr 4, hr 5, hr 6, hr 8, hr 9, hr 10, hr 11, hr 12, hr 13, hr 14, hr 15] at L
  · exact L
  all_goals decide
end
section
variable {y : Lay} {p : Nat} {Q : Cpu → Prop} {b : Nat} (T : y.top = b + 96)
/-- where the processor enters the kernel -/
theorem Event.entry {e : Event} (o : e.ok) : e.vec.2 = false ∧ ((idt e.vec.1).1 = 0 ∧ e.why = 0 ∨ (idt e.vec.1).1 = 3 ∧ e.why = 1 ∨ (idt e.vec.1).1 = 9 ∧ e.why = 2 ∨ (idt e.vec.1).1 = 6 ∧ e.why = 3) ∨
    e.vec.2 = true ∧ (idt e.vec.1).1 = 10 ∧ e.why = 2 := by
  cases e with
  | int n =>
    by_cases c : n = 128
    · subst c; exact .inl ⟨rfl, .inl ⟨rfl, rfl⟩⟩
    · have : (idt n).2 = false := by unfold idt; rw [if_neg c]; repeat' split
                                     all_goals rfl
      have v : (Event.int n).vec = (13, true) := by show (if (idt n).2 then _ else _) = _; rw [this]; rfl
      rw [v]; exact .inr ⟨rfl, rfl, if_neg c⟩
  | exc v =>
    have o : v < 32 := o
    show hasErr v = false ∧ _ ∨ hasErr v = true ∧ _
    have i : idt v = if hasErr v then (10, false) else (9, false) := by unfold idt; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    cases c : hasErr v with
    | true => exact .inr ⟨rfl, by show (idt v).1 = 10; rw [i, c]; rfl, rfl⟩
    | false => exact .inl ⟨rfl, .inr (.inr (.inl ⟨by show (idt v).1 = 9; rw [i, c]; rfl, rfl⟩))⟩
  | irq v =>
    have o : 32 ≤ v ∧ v < 256 ∧ v ≠ 128 := o
    by_cases c : v = 36
    · subst c; exact .inl ⟨rfl, .inr (.inr (.inr ⟨rfl, rfl⟩))⟩
    refine .inl ⟨rfl, .inr (.inl ⟨?_, if_neg c⟩)⟩
    show (idt v).1 = 3
    unfold idt; rw [if_neg o.2.2, if_neg c, if_pos o.1]
theorem upd_at (f : Nat → Nat) (a c v) : upd f a v c = if c = a then v else f c := rfl
include T in
/-- **The way in**: from the interruption to the call of `trap`. -/
theorem enter_run {s : Cpu} {e : Event} {cs ss err f} (o : e.ok) (KT : KTab s.X) (V : Sees p s.X s.h s.cr3) (H : Has18 p s.h f)
    (L : ∀ g stk zf, g 4 = e.why → g 5 = y.kv → g 7 = y.top →
      Leads y p Q ⟨s.X, storeRegs p s.reg s.h, g, s.ip, s.fl, false, zf, kcr3, stk, .kern 40⟩) : Leads y p Q (deliver y s e cs ss err) := by
  have r : ∀ {g : Nat → Nat}, (∀ i, i ≠ 7 → g i = s.g i) → ∀ i, i < 16 → i ≠ 7 → s.reg i = g i := fun h i hi h7 => by
    rw [h i h7]; exact if_pos hi
  have r7 : s.reg 7 = s.g 7 := rfl
  have r16 : s.reg 16 = s.ip := rfl
  have r17 : s.reg 17 = s.fl := rfl
  unfold deliver
  rw [T, show b + 96 - 8 = b + 88 from rfl, show b + 96 - 16 = b + 80 from rfl, show b + 96 - 24 = b + 72 from rfl, show b + 96 - 32 = b + 64 from rfl,
    show b + 96 - 40 = b + 56 from rfl, show b + 96 - 48 = b + 48 from rfl]
  rcases e.entry o with ⟨h2, h⟩ | ⟨h2, h1, w⟩
  · dsimp only
    rw [h2]
    simp only [Bool.false_eq_true, if_false]
    rcases h with ⟨h1, w⟩ | ⟨h1, w⟩ | ⟨h1, w⟩ | ⟨h1, w⟩ <;> rw [h1] <;> rw [w] at L
    · refine i_push T (n := 56) (k := 48) rfl V (upd_same _ _ _) rfl (by decide) (by decide) fun g1 a1 b1 => ?_
      refine i_push T (n := 48) (k := 40) rfl V a1 rfl (by decide) (by decide) fun g2 a2 b2 => ?_
      refine .one V rfl rfl rfl ⟨_, rfl, ?_⟩
      refine common_run T KT V H a2 s.reg (r fun i h => by show g2 i = _; rw [b2 i h, b1 i h, upd_ne _ _ h]) ?_ ?_ ?_ ?_ fun g' x1 x2 x3 => L g' _ _ x1 x2 x3
      all_goals simp [upd_at, r7, r16, r17]
    · refine i_push T (n := 56) (k := 48) rfl V (upd_same _ _ _) rfl (by decide) (by decide) fun g1 a1 b1 => ?_
      refine i_push T (n := 48) (k := 40) rfl V a1 rfl (by decide) (by decide) fun g2 a2 b2 => ?_
      refine .one V rfl rfl rfl ⟨_, rfl, ?_⟩
      refine common_run T KT V H a2 s.reg (r fun i h => by show g2 i = _; rw [b2 i h, b1 i h, upd_ne _ _ h]) ?_ ?_ ?_ ?_ fun g' x1 x2 x3 => L g' _ _ x1 x2 x3
      all_goals simp [upd_at, r7, r16, r17]
    · refine i_push T (n := 56) (k := 48) rfl V (upd_same _ _ _) rfl (by decide) (by decide) fun g1 a1 b1 => ?_
      refine i_push T (n := 48) (k := 40) rfl V a1 rfl (by decide) (by decide) fun g2 a2 b2 => ?_
      refine common_run T KT V H a2 s.reg (r fun i h => by show g2 i = _; rw [b2 i h, b1 i h, upd_ne _ _ h]) ?_ ?_ ?_ ?_ fun g' x1 x2 x3 => L g' _ _ x1 x2 x3
      all_goals simp [upd_at, r7, r16, r17]
    · refine i_push T (n := 56) (k := 48) rfl V (upd_same _ _ _) rfl (by decide) (by decide) fun g1 a1 b1 => ?_
      refine i_push T (n := 48) (k := 40) rfl V a1 rfl (by decide) (by decide) fun g2 a2 b2 => ?_
      refine .one V rfl rfl rfl ⟨_, rfl, ?_⟩
      refine common_run T KT V H a2 s.reg (r fun i h => by show g2 i = _; rw [b2 i h, b1 i h, upd_ne _ _ h]) ?_ ?_ ?_ ?_ fun g' x1 x2 x3 => L g' _ _ x1 x2 x3
      all_goals simp [upd_at, r7, r16, r17]
  · dsimp only
    rw [h2, h1]; rw [w] at L
    simp only [if_true]
    refine i_push T (n := 48) (k := 40) rfl V (upd_same _ _ _) rfl (by decide) (by decide) fun g2 a2 b2 => ?_
    refine common_run T KT V H a2 s.reg (r fun i h => by show g2 i = _; rw [b2 i h, upd_ne _ _ h]) ?_ ?_ ?_ ?_ fun g' x1 x2 x3 => L g' _ _ x1 x2 x3
    all_goals simp [upd_at, r7, r16, r17]
include T in
/-- **The way out**: from the answer `c` of the compiled function to the next program, or to the end if `c` is 0. -/
theorem leave_run {X : PMem} {h : Heap Val} {g stk f : Nat → Nat} {ip fl cr3 c : Nat} {df zf : Bool} (V : Sees p X h cr3) (V' : c ≠ 0 → Sees p X h (c * 4096)) (H : Has18 p h f) (g0 : g 0 = c) (g7 : g 7 = y.top) (hc : c < 2 ^ 40)
    (low : c ≠ 0 → f 16 < 2 ^ 47) (leg : c ≠ 0 → legal (f 17) = true)
    (L : ∀ s' : Cpu, s'.X = X → s'.h = h → (c = 0 ∧ s'.mode = .halted ∨ c ≠ 0 ∧ s'.mode = .user ∧ s'.cr3 = c * 4096 ∧ ∀ i, i < 18 → s'.reg i = f i) → Q s') :
    Leads y p Q ⟨X, h, g, ip, fl, df, zf, cr3, stk, .kern 41⟩ := by
  refine .one V rfl rfl rfl ⟨_, rfl, ?_⟩
  refine .one V rfl rfl rfl ⟨_, rfl, ?_⟩
  subst g0
  show Leads y p Q ⟨X, h, g, ip, fl, df, g 0 == 0, cr3, stk, .kern (if (g 0 == 0) = true then 66 else 43)⟩
  by_cases z : g 0 = 0
  · rw [z]
    refine .one V rfl rfl rfl ⟨_, rfl, ?_⟩
    exact .here (L _ rfl rfl (.inl ⟨z, rfl⟩)) nofun
  · rw [if_neg (by simpa using z)]
    have m : g 0 * 2 ^ 12 % 2 ^ 64 = g 0 * 4096 := Nat.mod_eq_of_lt (by omega)
    refine .one V rfl rfl rfl ⟨_, rfl, ?_⟩
    show Leads y p Q ⟨X, h, upd g 0 (g 0 * 2 ^ 12 % 2 ^ 64), ip, fl, df, _, cr3, stk, .kern 44⟩
    rw [m]
    refine .one V rfl rfl rfl ⟨_, if_pos (by show upd g 0 (g 0 * 4096) 0 % 4096 = 0 ∧ upd g 0 (g 0 * 4096) 0 < 2 ^ 52; rw [upd_same]; omega), ?_⟩
    show Leads y p Q ⟨X, h, upd g 0 (g 0 * 4096), ip, fl, df, _, upd g 0 (g 0 * 4096) 0, stk, .kern 45⟩
    rw [upd_same]
    have V := V' z
    refine i_push T (n := 96) (k := 88) rfl V (by rw [upd_ne _ _ (by decide), g7, T]) rfl (by decide) (by decide) fun g1 a1 _ => ?_
    refine i_pushm T (n := 88) (k := 80) rfl (by decide) V H a1 rfl (by decide) (by decide) fun g1 a1 _ => ?_
    refine i_pushm T (n := 80) (k := 72) rfl (by decide) V H a1 rfl (by decide) (by decide) fun g1 a1 _ => ?_
    refine i_push T (n := 72) (k := 64) rfl V a1 rfl (by decide) (by decide) fun g1 a1 _ => ?_
    refine i_pushm T (n := 64) (k := 56) rfl (by decide) V H a1 rfl (by decide) (by decide) fun g1 a1 _ => ?_
    iterate 15 refine i_ld rfl (by decide) V H ?_
    refine .one V rfl rfl rfl ⟨_, if_pos (and_third ?_ (at_five ?_ ?_ ?_)), ?_⟩
    rotate_left
    · exact V
    · refine Nat.le_trans (m := b + 56) (Nat.le_trans (y.low96 T) (Nat.le_add_right _ _)) (Nat.le_of_eq ?_)
      simp only [upd_at, reduceIte, Nat.reduceEqDiff, a1]
    · refine Nat.le_trans (Nat.le_of_eq (m := b + 56 + 40) ?_) ?_
      · simp only [upd_at, reduceIte, Nat.reduceEqDiff, a1]
      · have := y.high; omega
    rotate_left
    · simp only [upd_at, reduceIte, Nat.reduceEqDiff, a1]
      have o1 := on_ok T (k := 56) (by decide) (by decide)
      have o2 := on_ok T (k := 88) (by decide) (by decide)
      simp [Nat.add_assoc, o1, o2, low z, leg z]
    · refine .here (L _ rfl rfl (.inr ⟨z, rfl, rfl, fun i hi => ?_⟩)) nofun
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [Cpu.reg, upd_at, a1, Nat.add_assoc]
end

/-! ## Part 5. The compiled functions in between -/
section
variable {p : Nat} {H0 : Heap Val} {S S' : St} {K K' K1 : Kt} {why : Nat}
/-- the flags that the kernel keeps for the programs that can run are flags that a program can have -/
def Flags (K : Kt) : Prop := ∀ q, q < 16 → K.ready q ≠ 0 → legal (K.regs (q * 18 + 17)) = true
theorem Handled.flags (H : Handled S K why S' K1) (O : KOk S K) (hc : K.cur < 16) (f : legal (K.frame 17) = true) (F : Flags K) : Flags K1 := fun q l z => by
  have sv : K.ready q ≠ 0 → legal ((K.saved K.cur).regs (q * 18 + 17)) = true := fun z => by
    by_cases e : K.cur = q
    · subst e; exact (congrArg legal (put_get (by decide))).trans f
    · exact (congrArg legal (put_other e (Nat.le_refl _) (by decide))).trans (F q l z)
  rcases H with ⟨h0, _, a, ha, A, rfl⟩ | ⟨_, _, rfl, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl, a, _, rfl⟩ | ⟨_, _, rfl, a, _, N, rfl⟩ | ⟨_, _, rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩ | ⟨_, _, rfl, a, _, N, rfl⟩ | ⟨_, _, rfl, a, _, _, N, rfl⟩
  · have an : K.ready q ≠ 0 → legal ((K.answered a).regs (q * 18 + 17)) = true := fun z => (congrArg legal (upd_ne _ _ (by omega))).trans (sv z)
    split at z <;> rename_i c
    · rw [if_pos c]
      have z := (Handled.marks O hc c.2 fun e => (Handled.new A c).1 (e ▸ O.ready _ hc (O.run hc))).1 z
      by_cases e : q = a
      · subst e; exact (congrArg legal (put_get (by decide))).trans (show legal 514 = true by decide)
      · rw [started_ready _ _ _ e] at z
        exact (congrArg legal (put_other (Ne.symm e) (Nat.le_refl _) (by decide))).trans (an z)
    · rw [if_neg c]
      exact an ((Handled.kept O hc A l).1 z)
  · exact sv z
  · exact sv ((over_ready O l).1 z).2
  · exact (congrArg legal (upd_ne _ _ (by omega))).trans (sv ((told_ready ((O.word _ hc).2 (O.run hc))).1 z))
  · exact (congrArg legal (upd_ne _ _ (by omega))).trans (sv ((napped_ne N ((O.word _ hc).2 (O.run hc))).1 z))
  · exact sv ((roused_ne (K := K.saved K.cur) (O.word q l).2).1 z)
  · exact (congrArg legal (upd_ne _ _ (by omega))).trans (sv z)
  · exact (congrArg legal (upd_ne _ _ (by omega))).trans (sv ((knocked_ne N (O.word q l).2 ((O.word _ hc).2 (O.run hc))).1 z))
  · exact (congrArg legal (upd_ne _ _ (by omega))).trans (sv ((naming_ne N (O.word q l).2).1 z))
theorem _root_.MIR.Calls.Paging.Process.Sys.word {e h : Heap Val} (I : Sys p e h S) {c n : Nat} (x : e (.ptr (p + c)) = some (.int n)) : word p h c = some n := by
  obtain ⟨_, _, j⟩ := I
  unfold Entry.word
  rcases j (.ptr (p + c)) with ⟨_, q⟩ | ⟨q, _⟩
  · rw [q, x]
  · rw [x] at q; cases q
theorem has18 {h : Heap Val} (I : Sys p (ext p K H0) h S) : Has18 p h K.frame := fun i hi => I.word (by show ext p K H0 (.ptr (p + (131141 + i))) = _; rw [← Nat.add_assoc]; exact ext_fr hi)
theorem has_num {h : Heap Val} {f} (H : Has18 p h f) {i} (hi : i < 18) : num h (p + 131141 + i) = f i := by
  have := H i hi
  unfold Entry.word fr at this
  unfold Process.num
  rw [Nat.add_assoc]
  split at this
  · rename_i e; rw [e]; cases this; rfl
  · cases this
theorem store_congr {r r' : Nat → Nat} {h : Heap Val} (e : ∀ i, i < 18 → r i = r' i) : storeRegs p r h = storeRegs p r' h :=
  arr_congr fun i hi => congrArg Int.ofNat (e i hi)
end
/-- What holds of every state in which a program runs or nobody can: it is a state of the machine of `Trap.lean`. -/
structure Fine (p : Nat) (X : PMem) (H0 : Heap Val) (s : Cpu) (m : Mach) : Prop where
  tab : KTab X
  shows : Shows s m
  reached : Reached p X H0 m
  inv : ∃ S K, Inv p H0 m S K ∧ Flags K
  leg : s.mode = .user → legal s.fl = true
  idle : s.mode = .halted ↔ m.c = 0
  mode : ∀ l, s.mode ≠ .kern l
section
variable {y : Lay} {p : Nat} {X : PMem} {H0 : Heap Val} {Q : Cpu → Prop}
theorem Fine.user {s m} (F : Fine p X H0 s m) : s.mode = .user ↔ m.c ≠ 0 := by
  have := F.idle; have k := F.mode
  constructor
  · intro e z; rw [this.2 z] at e; cases e
  · intro z; cases e : s.mode with
    | user => rfl
    | kern l => exact absurd e (k l)
    | halted => exact absurd (this.1 e) z
theorem Fine.eX {s m} (F : Fine p X H0 s m) : s.X = X := F.shows.X.symm.trans (machine_confined F.reached).1
/-- while a program runs, the kernel is mapped -/
theorem Fine.sees {s m} (F : Fine p X H0 s m) (u : s.mode = .user) : Sees p s.X s.h s.cr3 := fun a l acc => by
  have c := F.shows.c
  rw [if_neg (by rw [u]; nofun)] at c
  rw [c, Nat.mul_div_cancel _ (by decide), ← F.shows.X, ← F.shows.h]
  exact (kernel_mapped F.reached F.tab).1 (F.user.1 u) a acc l
theorem top_eq (y : Lay) : ∃ b, y.top = b + 96 := ⟨y.top - 96, by have := y.fits; have := y.below; omega⟩
/-- after the compiled function: the state of `Trap.lean` that it leaves is the one in which the next program begins -/
theorem after {m' : Mach} {S K} {g stk : Nat → Nat} {ip fl : Nat} {df zf : Bool} {X' : PMem} {h : Heap Val} (KT : KTab X) (I : Inv p H0 m' S K) (F : Flags K) (R : Reached p X H0 m')
    (eX : m'.X = X') (eh : m'.h = h) (er : m'.r = loadRegs p h) (fl17 : m'.c ≠ 0 → legal (m'.r 17) = true) (low : m'.c ≠ 0 → m'.r 16 < 2 ^ 47)
    (g0 : g 0 = m'.c) (g7 : g 7 = y.top) (L : ∀ s', Fine p X H0 s' m' → Q s') :
    Leads y p Q ⟨X', h, g, ip, fl, df, zf, kcr3, stk, .kern 41⟩ := by
  obtain ⟨b, T⟩ := top_eq y
  subst eX eh
  have H : Has18 p m'.h K.frame := has18 I.sys
  have rr : ∀ i, i < 18 → m'.r i = K.frame i := fun i hi => by rw [er]; exact has_num H hi
  have hc : m'.c < 2 ^ 40 := by
    rw [I.top]; unfold St.cr3; split
    · decide
    · have := root_le I.sys.good.1 (I.cur_live (by have := I.ok.cur; omega)); omega
  have eX := (machine_confined R).1
  refine leave_run T (own_sees (eX ▸ KT) _) (fun z a l acc => by rw [Nat.mul_div_cancel _ (by decide)]; exact I.mapped (eX ▸ KT) z l acc) H g0 g7 hc (fun z => rr 16 (by decide) ▸ low z) (fun z => rr 17 (by decide) ▸ fl17 z) fun s' e1 e2 h => L s' ?_
  rcases h with ⟨z, md⟩ | ⟨z, md, ec, er'⟩
  · exact ⟨KT, ⟨e1.symm, e2.symm, fun h => (by rw [md] at h; cases h), by rw [if_pos md, z]⟩, R, ⟨S, K, I, F⟩, by rw [md]; nofun, ⟨fun _ => z, fun _ => md⟩, by rw [md]; nofun⟩
  · exact ⟨KT, ⟨e1.symm, e2.symm, fun _ i hi => (rr i hi).trans (er' i hi).symm, by rw [if_neg (by rw [md]; nofun), ec]⟩, R, ⟨S, K, I, F⟩,
      fun _ => (congrArg _ ((er' 17 (by decide)).trans (rr 17 (by decide)).symm)).trans (fl17 z), ⟨by rw [md]; nofun, fun h => absurd h z⟩, by rw [md]; nofun⟩
end
section
variable {y : Lay} {p : Nat} {X : PMem} {H0 : Heap Val} {Q : Cpu → Prop}
theorem Leads.call {s : Cpu} {pc f} (V : Sees p s.X s.h s.cr3) (m : s.mode = .kern pc) (c : code[pc]? = some (.call f)) (rd : Ready y p s) (hl : Halts prog (callee p f s))
    (ex : ∃ w h' l, ∃ a : Nat, Runs prog (callee p f s) w (.done h' l) ∧ l 0 = .int a)
    (safe : ∀ w c, Runs prog (callee p f s) w c → c ≠ .ub ∧ c ≠ .panic ∧ ∀ h' l, c = .done h' l → ∃ a : Nat, l 0 = .int a)
    (next : ∀ w h' l (a : Nat) g' stk' df zf, Runs prog (callee p f s) w (.done h' l) → l 0 = .int a → g' 0 = a → g' 7 = s.g 7 →
      Leads y p Q ⟨s.X, h', g', s.ip, s.fl, df, zf, s.cr3, stk', .kern (pc + 1)⟩) : Leads y p Q s := by
  refine .step ?_ (fun k => ?_) fun t k => ?_
  · obtain ⟨w, h', l, a, r, e⟩ := ex
    exact ⟨_, .call (df := false) (zf := false) m c rd r e (upd_same s.g 0 a) (upd_ne _ _ (by decide)) fun _ _ => rfl⟩
  · generalize e : (none : Option Cpu) = o at k
    cases k with
    | one m' c' b => rw [m] at m'; cases m'; rw [c] at c'; cases c'; cases b
    | call => cases e
    | lost m' c' => rw [m] at m'; cases m'; rw [c] at c'; cases c'
    | wrong m' c' n => exact n rd
    | blind m' n => exact n (V.fetch _)
    | endless m' c' n => rw [m] at m'; cases m'; rw [c] at c'; cases c'; exact n hl
    | fail m' c' r h => rw [m] at m'; cases m'; rw [c] at c'; cases c'; exact h.elim (safe _ _ r).1 (safe _ _ r).2.1
    | odd m' c' r h => rw [m] at m'; cases m'; rw [c] at c'; cases c'; obtain ⟨a, e⟩ := (safe _ _ r).2.2 _ _ rfl; exact h a e
  · generalize e : some t = o at k
    cases k with
    | one m' c' b => rw [m] at m'; cases m'; rw [c] at c'; cases c'; cases b
    | call m' c' _ r e' g0 g7 _ => rw [m] at m'; cases m'; rw [c] at c'; cases c'; cases e; exact next _ _ _ _ _ _ _ _ r e' g0 g7
    | _ => cases e
theorem Reached.snoc {m m' a} (R : Reached p X H0 m) (h : Trap.Step p m a m') : Reached p X H0 m' :=
  let ⟨pc, s0, as, hp, B, L⟩ := R; ⟨pc, s0, _, hp, B, Life.snoc L h⟩
theorem why_lt : ∀ e : Event, e.why < 2 ^ 64
  | .int n => by show (if n = 128 then 0 else 2) < _; split <;> decide
  | .exc _ => (by decide : 2 < 2 ^ 64)
  | .irq v => by show (if v = 36 then 3 else 1) < _; split <;> decide
/-- the kernel is told that a device has interrupted the program, whichever it was -/
theorem beat_irq (v : Nat) : Beat (.trap (Event.irq v).why) := by
  show Beat (.trap (if v = 36 then 3 else 1))
  split
  · exact .inr rfl
  · exact .inl rfl
theorem irq_ne (v : Nat) : (Event.irq v).why ≠ 0 := by
  show (if v = 36 then 3 else 1) ≠ 0
  split <;> decide
/-- there are four reasons -/
theorem why_lt4 : ∀ e : Event, e.why < 4
  | .int n => by show (if n = 128 then 0 else 2) < _; split <;> decide
  | .exc _ => (by decide : 2 < 4)
  | .irq v => by show (if v = 36 then 3 else 1) < _; split <;> decide
/-- an interrupt by a device doesn't end a program, at an address in the lower half -/
theorem irq_goes_on (v : Nat) {r : Nat → Nat} (low : r 16 < 2 ^ 47) : ¬ Ended (Event.irq v).why r := tick ⟨beat_iff.1 (beat_irq v), low⟩
/-- **An interrupt**: whatever interrupts a program, the kernel's code comes to an end, and then the machine is in a state to which `Step.trap`
    leads.  This is what `Trap.lean` assumes. -/
theorem Fine.trap {s m e cs ss err} (F : Fine p X H0 s m) (u : s.mode = .user) (o : e.ok) :
    Leads y p (fun s' => ∃ m', Fine p X H0 s' m' ∧ Trap.Step p m (.trap e.why) m') (deliver y s e cs ss err) := by
  obtain ⟨b, T⟩ := top_eq y
  have nz := F.user.1 u
  have hw := why_lt e
  obtain ⟨S, K, I, Fl⟩ := F.inv
  have H : Has18 p s.h K.frame := F.shows.h ▸ has18 I.sys
  have KT := F.eX ▸ F.tab
  refine enter_run T o KT (F.sees u) H fun g stk zf g4 g5 g7 => ?_
  have eh : storeRegs p s.reg s.h = storeRegs p m.r m.h := by rw [F.shows.h]; exact store_congr fun i hi => (F.shows.r u i hi).symm
  rw [eh]
  obtain ⟨hl, m1, st⟩ := trap_ends F.reached nz hw
  have ec : ∀ {X ip fl df zf cr3 stk md}, callee p "trap" ⟨X, storeRegs p m.r m.h, g, ip, fl, df, zf, cr3, stk, md⟩ =
      enter prog "trap" (some 0) (storeRegs p m.r m.h) (argL [.ptr p, .int e.why]) [] := by intros; show enter prog "trap" _ _ (argL [.ptr p, .int (g 4)]) _ = _; rw [g4]
  refine .call (f := "trap") (own_sees KT _) rfl rfl ⟨g5, by show g 7 % 16 = 0; rw [g7]; exact y.align, ?_, ?_, rfl, own_sees KT⟩ ?_ ?_ ?_ ?_
  · show y.top - y.room + y.need ≤ g 7
    have := y.fits; have := y.below; omega
  · exact Nat.le_of_eq g7
  · rw [ec]; exact hl
  · rw [ec]; cases st with | trap _ _ R e => exact ⟨_, _, _, _, R, e⟩
  · rw [ec]; intro w c R
    have k := I.call nz hw R
    exact ⟨k.1, k.2.1, fun h' l e => let ⟨a, _, _, e, _⟩ := k.2.2 h' l e; ⟨a, e⟩⟩
  · rw [ec]; intro w h' l a g' stk' df zf R e g0 g7'
    have st : Trap.Step p m (.trap _) ⟨m.X, h', loadRegs p h', a⟩ := .trap nz hw R e
    obtain ⟨S', K1, q, I', _, hc, D, P, G⟩ := I.trap st
    have O : KOk S { K with frame := m.r } := ⟨I.ok.ready, I.ok.alive, I.ok.cur, I.ok.run, I.regs, I.ok.regs, I.ok.low, I.ok.idle, I.ok.share, I.ok.word, I.ok.up, I.ok.tag⟩
    have f17 : legal (m.r 17) = true := by rw [F.shows.r u 17 (by decide)]; exact F.leg u
    have Fl1 := Handled.flags D O hc f17 Fl
    refine after F.tab I' (fun q' l z => by rw [resumed_regs]; rw [resumed_ready] at z; exact Fl1 q' l z) (Reached.snoc F.reached st) F.shows.X rfl rfl (fun z => ?_) (fun z => returns_low F.reached st z)
      g0 (g7'.trans g7) fun s' F' => ⟨_, F', st⟩
    have hq : q < 16 := by have := I'.ok.cur; have := mt I'.halted.2 z; rw [resumed_cur] at *; omega
    have lv := I'.ok.ready q hq (by rw [resumed_ready]; exact P.able hq)
    have gg := G q lv 17 (by decide)
    rw [I'.regq lv (by decide), if_pos (resumed_cur _ _)] at gg
    rw [gg]; exact Fl1 q hq (P.able hq)
/-- **A program computes or writes** -/
theorem Fine.quiet {s m a s'} (F : Fine p X H0 s m) (h : UStep y p s a s') (n : ∀ e, a ≠ .event e) :
    ∃ m' b, Fine p X H0 s' m' ∧ Trap.Step p m b m' ∧ ∀ why, b ≠ .trap why := by
  obtain ⟨S, K, I, Fl⟩ := F.inv
  have nz : s.mode = .user → m.c ≠ 0 := F.user.1
  cases h with
  | @comp g ip fl u hg hi hf =>
    have st : Trap.Step p m (.comp (Cpu.reg { s with g := g, ip := ip, fl := fl })) { m with r := Cpu.reg { s with g := g, ip := ip, fl := fl } } := .comp (nz u) fun i hi' => by
      unfold Cpu.reg; dsimp only
      split
      · exact hg i ‹_›
      · split
        · exact hi
        · have : fl ||| 2444757 = 2445271 := by simpa [legal] using hf
          have : fl ≤ fl ||| 2444757 := Nat.left_le_or
          omega
    refine ⟨{ m with r := Cpu.reg { s with g := g, ip := ip, fl := fl } }, _, ⟨F.tab, ⟨F.shows.X, F.shows.h, fun _ i _ => rfl, F.shows.c⟩, Reached.snoc F.reached st, ?_, fun _ => hf, F.idle, F.mode⟩, st, nofun⟩
    obtain ⟨S', I', _⟩ := I.user st nofun
    exact ⟨S', K, I', Fl⟩
  | @write va v u hv =>
    have st : Trap.Step p m (.write va v) (cpuWrite p m va v) := .write (nz u) hv
    have hc : s.cr3 = m.c * 4096 := by have := F.shows.c; rwa [if_neg (by rw [u]; nofun)] at this
    have e : (cpuWrite p s.mach va v).X = (cpuWrite p m va v).X ∧ (cpuWrite p s.mach va v).h = (cpuWrite p m va v).h ∧ (cpuWrite p m va v).r = m.r ∧ (cpuWrite p m va v).c = m.c := by
      unfold cpuWrite Cpu.mach
      dsimp only
      rw [hc, Nat.mul_div_cancel _ (by decide), ← F.shows.X, ← F.shows.h]
      split
      · exact ⟨rfl, rfl, rfl, rfl⟩
      · split <;> exact ⟨rfl, rfl, rfl, rfl⟩
    refine ⟨_, _, ⟨F.tab, ⟨e.1.symm, e.2.1.symm, fun u i hi => by rw [e.2.2.1]; exact F.shows.r u i hi, by rw [e.2.2.2]; exact F.shows.c⟩, Reached.snoc F.reached st, ?_, F.leg, by rw [e.2.2.2]; exact F.idle, F.mode⟩, st, nofun⟩
    obtain ⟨S', I', _⟩ := I.user st nofun
    exact ⟨S', K, I', Fl⟩
  | event => exact absurd rfl (n _)
end
section
variable {y : Lay} {p : Nat} {X : PMem} {H0 : Heap Val} {Q : Cpu → Prop}
/-- after `boot`: as `Boots.inv`, with what is needed about the flags -/
theorem boots_flags {pc m} (B : Boots p X H0 pc m) (hp : pc + 65536 ≤ 2 ^ 47) : ∃ S K, Inv p H0 m S K ∧ Flags K := by
  obtain ⟨S, K, q, I, _⟩ := B.inv hp
  refine ⟨S, K, I, ?_⟩
  -- the kernel's tables after `boot` are known exactly
  obtain ⟨S', K', a, _, _, I2, _, _, _, _, _, rfl⟩ := B.booted hp
  intro q' l z
  rw [show K.ready q' = _ from (I.sys.num (ext_ready l)).symm.trans (I2.num (ext_ready l)), resumed_ready] at z
  rw [show K.regs (q' * 18 + 17) = _ from (I.sys.num (ext_regs (by omega))).symm.trans (I2.num (ext_regs (by omega))), resumed_regs]
  have : q' = a := Decidable.byContradiction fun c => z (started_ready _ _ _ c)
  subst this
  exact (congrArg legal (put_get (by decide))).trans (show legal 514 = true by decide)
/-- what the first program finds in its memory: the image, for reading and executing, and nothing else -/
def Holds (H0 : Heap Val) (p : Nat) (M : PMem) (c pc : Nat) : Prop := ∀ img, Image p H0 img → ∀ va a,
  uread M c va a = if pc / 4096 ≤ va / 4096 ∧ va / 4096 < pc / 4096 + 16 ∧ a ≠ .write then some (img ((va / 4096 - pc / 4096) * 512 + va % 4096 / 8)) else none
/-- **The start**: from the start-up code's jump to the first program -/
theorem Starts.first {s} (B : Starts y p X H0 s) : Leads y p (fun s' => ∃ m, Fine p X H0 s' m ∧ m.c ≠ 0 ∧ (∀ i, i < 18 → m.r i = fresh (s.g 4) i) ∧ Holds H0 p (machine m.X p m.h) m.c (s.g 4)) s := by
  obtain ⟨X', h, g, ip, fl, df, zf, cr3, stk, md⟩ := s
  obtain ⟨KT, rfl, j, ⟨img, Im⟩, hp, g7, rfl, rfl, rfl⟩ := B
  dsimp only at j hp g7 KT
  refine .one (own_sees KT _) rfl rfl rfl ⟨_, rfl, ?_⟩
  obtain ⟨hl, ⟨m1, B1⟩, safe⟩ := boot_safe (X := X') j Im (pc := g 4) (by omega)
  have e4 : upd g 5 (y.kv + 8 * 0) 4 = g 4 := upd_ne _ _ (by decide)
  have e7 : upd g 5 (y.kv + 8 * 0) 7 = y.top := (upd_ne _ _ (by decide)).trans g7
  have ec : ∀ {X ip fl df zf cr3 stk md}, callee p "boot" ⟨X, h, upd g 5 (y.kv + 8 * 0), ip, fl, df, zf, cr3, stk, md⟩ =
      enter prog "boot" (some 0) h (argL [.ptr p, .int (g 4)]) [] := by intros; show enter prog "boot" _ _ (argL [.ptr p, .int ((upd g 5 (y.kv + 8 * 0) 4 : Nat) : Int)]) _ = _; rw [e4]
  have ans : ∀ w h' l, Runs prog (enter prog "boot" (some 0) h (argL [.ptr p, .int (g 4)]) []) w (.done h' l) → ∃ a : Nat, l 0 = .int a := fun w h' l R => by
    obtain ⟨pre, j1⟩ := boot_pre (pc := g 4) Im j (by omega)
    have ⟨_, _, k⟩ := auto_sound prog_ok ⟨"boot", .boot p St.zero Kt.zero img (g 4) []⟩ rfl rfl pre j1 R
    obtain ⟨_, _, _, a, _, _, e, _⟩ := k _ _ rfl; exact ⟨a, e⟩
  refine .call (f := "boot") (own_sees KT _) rfl rfl ⟨(upd_same g 5 (y.kv + 8 * 0) : _), by show upd g 5 (y.kv + 8 * 0) 7 % 16 = 0; rw [e7]; exact y.align, ?_, ?_, rfl, own_sees KT⟩ ?_ ?_ ?_ ?_
  · show y.top - y.room + y.need ≤ upd g 5 (y.kv + 8 * 0) 7
    have := y.fits; have := y.below; omega
  · exact Nat.le_of_eq e7
  · rw [ec]; exact hl
  · rw [ec]; obtain ⟨w, c, R, ov⟩ := hl.ends
    have ⟨a, b⟩ := safe _ _ R
    cases c with
    | done h' l => obtain ⟨n, e⟩ := ans _ _ _ R; exact ⟨_, _, _, _, R, e⟩
    | run => exact ov.elim
    | panic => exact absurd rfl b
    | ub => exact absurd rfl a
  · rw [ec]; intro w c R
    exact ⟨(safe _ _ R).1, (safe _ _ R).2, fun h' l e => ans _ _ _ (e ▸ R)⟩
  · rw [ec]; intro w h' l a g' stk' df zf R e g0 g7'
    have B : Boots p X' H0 (g 4) ⟨X', h', loadRegs p h', a⟩ := ⟨h, w, h', l, a, ⟨img, Im⟩, j, R, e, rfl⟩
    obtain ⟨S, K, I, Fl⟩ := boots_flags B hp
    obtain ⟨Rc, q, r, _, fr, V⟩ := boot_runs B hp
    have nz := r.2
    refine .one (own_sees KT _) rfl rfl rfl ⟨_, rfl, ?_⟩
    refine after KT I Fl Rc rfl rfl rfl (fun _ => ?_) (fun _ => ?_) g0 (g7'.trans e7) fun s' F => ⟨_, F, by rw [nz]; exact Nat.succ_ne_zero _, fr, fun img Im va a => by rw [nz]; exact V img Im va a⟩
    · rw [fr 17 (by decide)]; show legal 514 = true; decide
    · rw [fr 16 (by decide)]; show g 4 < _; omega
theorem UStep.isUser {s a s'} (h : UStep y p s a s') : s.mode = .user := by cases h <;> assumption
/-- whatever is reached is a state of `Trap.lean`, or the kernel's code is on its way to one -/
theorem Reach.leads {s} (R : Reach y p X H0 s) : Leads y p (fun s' => ∃ m, Fine p X H0 s' m) s := by
  induction R with
  | start B => exact B.first.imp fun _ ⟨_, F, _⟩ => ⟨_, F⟩
  | go _ g ih =>
    generalize e : some _ = o at g
    cases g with
    | user u =>
      cases e
      cases ih with
      | step k => obtain ⟨_, k⟩ := k; obtain ⟨_, k⟩ := k.kern; rw [u.isUser] at k; cases k
      | here F _ =>
        obtain ⟨m, F⟩ := F
        have q := F.quiet u
        cases u with
        | event u o => exact (F.trap u o).imp fun _ ⟨_, F, _⟩ => ⟨_, F⟩
        | _ => obtain ⟨m', _, F', _⟩ := q nofun; exact .here ⟨_, F'⟩ F'.mode
    | kern k =>
      cases ih with
      | here _ n => obtain ⟨_, k⟩ := k.kern; exact absurd k (n _)
      | step _ _ n => exact n _ (e ▸ k)
    | lost => cases e

/-! ## Part 6. What holds for the whole machine -/
/-- **Nothing goes wrong**: whatever programs do and whenever they are interrupted, the kernel's machine code never faults, never calls
    a compiled function wrongly, and never gives a program flags or a stack that aren't its own.  In particular it is always mapped: every instruction, every word on the stack and every word
    of its structure is reached through the page tables that CR3 names. -/
theorem never_fails {s} (R : Reach y p X H0 s) : ¬ Go y p s none := fun g => by
  generalize e : none = o at g
  cases g with
  | user => cases e
  | kern k =>
    subst e
    cases R.leads with
    | here _ n => obtain ⟨_, k⟩ := k.kern; exact n _ k
    | step _ n _ => exact n k
  | lost u n =>
    cases R.leads with
    | here F _ => obtain ⟨m, F⟩ := F; exact n (F.sees u)
    | step k => obtain ⟨_, k⟩ := k; obtain ⟨_, k⟩ := k.kern; rw [u] at k; cases k
/-- **The kernel can be entered at any moment**: while a program runs, its page tables contain the whole kernel, and the program itself finds nothing there. -/
theorem always_mapped {s} (R : Reach y p X H0 s) (u : s.mode = .user) : Sees p s.X s.h s.cr3 ∧ ∀ va a, KV ≤ va → va < 2 ^ 64 → user (machine s.X p s.h) (s.cr3 / 4096) va a = none := by
  cases R.leads with
  | step k => obtain ⟨_, k⟩ := k; obtain ⟨_, k⟩ := k.kern; rw [u] at k; cases k
  | here F _ =>
    obtain ⟨m, F⟩ := F
    refine ⟨F.sees u, fun va a h1 h2 => ?_⟩
    obtain ⟨q, kq⟩ := kernel_knows F.reached (F.user.1 u)
    have hc : s.cr3 = m.c * 4096 := by have := F.shows.c; rwa [if_neg (by rw [u]; nofun)] at this
    obtain ⟨S, K, I, _⟩ := F.inv
    have hk : K.cur < 16 := by have := I.ok.cur; have := mt I.halted.2 (F.user.1 u); omega
    have r := I.running_iff.2 ⟨I.cur_live hk, rfl⟩
    have w := ((kernel_mapped F.reached F.tab).2 _ r.1).2 va a h1 h2
    unfold sees view uread at w
    rw [hc, Nat.mul_div_cancel _ (by decide), ← F.shows.X, ← F.shows.h, r.2]
    simpa using w
/-- **The kernel always comes to an end**: from every state, a program runs or the processor has halted after finitely many steps, on every path. -/
theorem kernel_ends {s} (R : Reach y p X H0 s) : Leads y p (fun s => s.mode = .user ∨ s.mode = .halted) s :=
  R.leads.imp fun s ⟨_, F⟩ => by cases e : s.mode with
    | user => exact .inl rfl
    | halted => exact .inr rfl
    | kern l => exact absurd e (F.mode l)
/-- **While a program runs, the machine is one of `Trap.lean`**, so all theorems there apply. -/
theorem is_reached {s} (R : Reach y p X H0 s) (n : ∀ l, s.mode ≠ .kern l) : ∃ m, Shows s m ∧ Reached p X H0 m := by
  cases R.leads with
  | here F _ => obtain ⟨m, F⟩ := F; exact ⟨m, F.shows, F.reached⟩
  | step k => obtain ⟨_, k⟩ := k; obtain ⟨_, k⟩ := k.kern; exact absurd k (n _)
/-- steps of the kernel's code, one after the other -/
inductive InKernel (y : Lay) (p : Nat) : Cpu → Cpu → Prop
  | nil {s} : InKernel y p s s
  | cons {s s1 s'} : KStep y p s (some s1) → InKernel y p s1 s' → InKernel y p s s'
theorem InKernel.leads {s s'} (k : InKernel y p s s') (L : Leads y p Q s) (n : ∀ l, s'.mode ≠ .kern l) : Q s' := by
  induction k with
  | nil => cases L with
    | here q _ => exact q
    | step k => obtain ⟨_, k⟩ := k; obtain ⟨_, k⟩ := k.kern; exact absurd k (n _)
  | cons k _ ih => cases L with
    | here _ n => obtain ⟨_, k⟩ := k.kern; exact absurd k (n _)
    | step _ _ L => exact ih (L _ k) n
theorem Reach.fine {s} (R : Reach y p X H0 s) (n : ∀ l, s.mode ≠ .kern l) : ∃ m, Fine p X H0 s m := InKernel.nil.leads R.leads n
/-- **The first program does run**: the start-up code's jump leads to it, at the address in rsi, with interrupts enabled and nothing in the
    other registers.  In its memory it finds the image, by the page tables that the processor uses, and nothing else. -/
theorem first_runs {s} (B : Starts y p X H0 s) : ∃ s', InKernel y p s s' ∧ Reach y p X H0 s' ∧ s'.mode = .user ∧ s'.ip = s.g 4 ∧ s'.fl = 514 ∧ (∀ i, i < 16 → s'.g i = 0) ∧ Holds H0 p (machine s'.X p s'.h) (s'.cr3 / 4096) (s.g 4) := by
  have go : ∀ {t}, Leads y p (fun s' => ∃ m, Fine p X H0 s' m ∧ m.c ≠ 0 ∧ (∀ i, i < 18 → m.r i = fresh (s.g 4) i) ∧ Holds H0 p (machine m.X p m.h) m.c (s.g 4)) t → Reach y p X H0 t →
      ∃ s', InKernel y p t s' ∧ Reach y p X H0 s' ∧ s'.mode = .user ∧ s'.ip = s.g 4 ∧ s'.fl = 514 ∧ (∀ i, i < 16 → s'.g i = 0) ∧ Holds H0 p (machine s'.X p s'.h) (s'.cr3 / 4096) (s.g 4) := fun L => by
    induction L with
    | @here t q _ =>
      intro R
      obtain ⟨m, F, nz, fr, V⟩ := q
      have u := F.user.2 nz
      have rg : ∀ i, i < 18 → t.reg i = fresh (s.g 4) i := fun i hi => (F.shows.r u i hi).symm.trans (fr i hi)
      refine ⟨_, .nil, R, u, rg 16 (by decide), rg 17 (by decide), fun i hi => ?_, ?_⟩
      · have := rg i (by omega)
        unfold Cpu.reg fresh at this
        rwa [if_pos hi, if_neg (by omega), if_neg (by omega)] at this
      · have c := F.shows.c
        rw [if_neg (by rw [u]; nofun)] at c
        rw [c, Nat.mul_div_cancel _ (by decide), ← F.shows.X, ← F.shows.h]; exact V
    | step e _ _ ih =>
      intro R
      obtain ⟨t', k⟩ := e
      obtain ⟨s', K, r⟩ := ih t' k (.go R (.kern k))
      exact ⟨s', .cons k K, r⟩
  exact go B.first (.start B)
/-- **`Step.trap` is no longer an assumption.**  A program is interrupted by `e`, in whatever way, and the kernel's code runs until a
    program runs or the processor halts.  Then this is what `Step.trap` says, with the right reason: 0 for `int 128` and for nothing else, 1 for
    a device, 2 for the rest, among them `int` with any other number. -/
theorem trip {s e s1 s'} (R : Reach y p X H0 s) (i : UStep y p s (.event e) s1) (k : InKernel y p s1 s') (n : ∀ l, s'.mode ≠ .kern l) :
    ∃ m m', Shows s m ∧ Reached p X H0 m ∧ Trap.Step p m (.trap e.why) m' ∧ Shows s' m' := by
  obtain ⟨m, F⟩ := R.fine fun l e => by rw [i.isUser] at e; cases e
  cases i with
  | event u o =>
    obtain ⟨m', F', st⟩ := k.leads (F.trap u o) n
    exact ⟨m, m', F.shows, F.reached, st, F'.shows⟩

/-- `Later s s'`: from `s` to `s'` by any number of steps of the machine -/
inductive Later (y : Lay) (p : Nat) : Cpu → Cpu → Prop
  | nil {s} : Later y p s s
  | cons {s s1 s'} : Go y p s (some s1) → Later y p s1 s' → Later y p s s'
theorem Later.life {m0 s s'} (O : Later y p s s') : Leads y p (fun t => ∃ m, Fine p X H0 t m ∧ ∃ as, Life p m0 as m) s → Leads y p (fun t => ∃ m, Fine p X H0 t m ∧ ∃ as, Life p m0 as m) s' := by
  induction O with
  | nil => exact id
  | cons g _ ih =>
    refine fun L => ih ?_
    generalize e : some _ = o at g
    cases g with
    | kern k =>
      cases L with
      | here _ n => obtain ⟨_, k⟩ := k.kern; exact absurd k (n _)
      | step _ _ n => exact n _ (e ▸ k)
    | user u =>
      cases e
      cases L with
      | step k => obtain ⟨_, k⟩ := k; obtain ⟨_, k⟩ := k.kern; rw [u.isUser] at k; cases k
      | here F _ =>
        obtain ⟨m, F, as, A⟩ := F
        have q := F.quiet u
        cases u with
        | event u o => exact (F.trap u o).imp fun _ ⟨_, F, st⟩ => ⟨_, F, _, Life.snoc A st⟩
        | _ => obtain ⟨m', _, F', st, _⟩ := q nofun; exact .here ⟨_, F', _, Life.snoc A st⟩ F'.mode
    | lost => cases e
/-- which process runs, seen from the processor -/
theorem Fine.runs {s m} (F : Fine p X H0 s m) (u : s.mode = .user) : s.cr3 = m.c * 4096 ∧ ∃ q, Running p m q := by
  refine ⟨by have := F.shows.c; rwa [if_neg (by rw [u]; nofun)] at this, ?_⟩
  obtain ⟨S, K, I, _⟩ := F.inv
  have hk : K.cur < 16 := by have := I.ok.cur; have := mt I.halted.2 (F.user.1 u); omega
  exact ⟨_, I.running_iff.2 ⟨I.cur_live hk, rfl⟩⟩
/-- `Lasts c s s'`: from `s` to `s'` by any number of steps of the machine, in none of which the program whose page tables are at `c` ends: it may do whatever it likes, except asking for its end (`int 128`
    with 6 in rax), doing something wrong, or getting to an address in the upper half -/
inductive Lasts (y : Lay) (p c : Nat) : Cpu → Cpu → Prop
  | nil {s} : Lasts y p c s s
  | kern {s s1 s'} : KStep y p s (some s1) → Lasts y p c s1 s' → Lasts y p c s s'
  | user {s a s1 s'} : UStep y p s a s1 → (s.cr3 = c → ∀ e, a = .event e → ¬ Ended e.why s.reg) → Lasts y p c s1 s' → Lasts y p c s s'
theorem Lasts.stays {q m0 s s'} (O : Lasts y p (m0.c * 4096) s s') (R0 : Reached p X H0 m0) (r : Running p m0 q) :
    Leads y p (fun t => ∃ m, Fine p X H0 t m ∧ Stays p q m0 m) s → Leads y p (fun t => ∃ m, Fine p X H0 t m ∧ Stays p q m0 m) s' := by
  induction O with
  | nil => exact id
  | kern k _ ih =>
    refine fun L => ih ?_
    cases L with
    | here _ n => obtain ⟨_, k⟩ := k.kern; exact absurd k (n _)
    | step _ _ n => exact n _ k
  | user u ne _ ih =>
    refine fun L => ih ?_
    cases L with
    | step k => obtain ⟨_, k⟩ := k; obtain ⟨_, k⟩ := k.kern; rw [u.isUser] at k; cases k
    | here F _ =>
      obtain ⟨m, F, A⟩ := F
      have q := F.quiet u
      cases u with
      | @event e _ _ _ u o =>
        refine (F.trap u o).imp fun _ ⟨_, F', st⟩ => ⟨_, F', A.snoc st fun ⟨rr, why, e1, e2⟩ => ?_⟩
        injection e1 with e1; subst e1
        have c := F.shows.c
        rw [if_neg (by rw [u]; nofun), rr.2, (stays_live R0 A r.1).2, ← r.2] at c
        refine ne c.symm.symm e rfl ?_
        unfold Ended at e2 ⊢
        rw [F.shows.r u 16 (by decide), F.shows.r u 0 (by decide)] at e2; exact e2
      | _ => obtain ⟨m', _, F', st, n⟩ := q nofun; exact .here ⟨_, F', A.snoc st fun ⟨_, why, e, _⟩ => n why e⟩ F'.mode
/-- **Programs don't change**, as a statement about the processor.  A program runs, and any number of steps later, of whatever kind, one runs with the same page tables.  If the program hasn't ended in between, this is the same one, and
    every instruction that the processor could fetch for it at some address is still there.  (After its end its top table may belong to another program.) -/
theorem same_program {s s'} (R : Reach y p X H0 s) (u : s.mode = .user) (L : Lasts y p s.cr3 s s') (u' : s'.mode = .user) (c' : s'.cr3 = s.cr3) {va v}
    (h : uread (machine s.X p s.h) (s.cr3 / 4096) va .exec = some v) : uread (machine s'.X p s'.h) (s'.cr3 / 4096) va .exec = some v := by
  obtain ⟨m, F⟩ := R.fine fun l e => by rw [u] at e; cases e
  obtain ⟨hc, q, r⟩ := F.runs u
  cases Lasts.stays (m0 := m) (hc ▸ L) F.reached r (.here ⟨m, F, .nil⟩ F.mode) with
  | step k => obtain ⟨_, k⟩ := k; obtain ⟨_, k⟩ := k.kern; rw [u'] at k; cases k
  | here x _ =>
    obtain ⟨m', F', A⟩ := x
    obtain ⟨hc', _⟩ := F'.runs u'
    rw [hc, Nat.mul_div_cancel _ (by decide), ← F.shows.X, ← F.shows.h, r.2] at h
    obtain ⟨_, e, h'⟩ := text_stays F.reached A r.1 h
    have ec : m'.c = m.c := by omega
    rw [hc', Nat.mul_div_cancel _ (by decide), ← F'.shows.X, ← F'.shows.h, ec, r.2, ← e]
    exact h'
/-- **The first program is the image, as long as it doesn't end**: whenever later its page tables are in use, the processor finds the image where it was put, for every instruction. -/
theorem first_stays {s} (B : Starts y p X H0 s) {img} (Im : Image p H0 img) : ∃ s1, InKernel y p s s1 ∧ s1.mode = .user ∧ s1.ip = s.g 4 ∧
    ∀ s', Lasts y p s1.cr3 s1 s' → s'.mode = .user → s'.cr3 = s1.cr3 → ∀ va, s.g 4 / 4096 ≤ va / 4096 → va / 4096 < s.g 4 / 4096 + 16 →
      uread (machine s'.X p s'.h) (s'.cr3 / 4096) va .exec = some (img ((va / 4096 - s.g 4 / 4096) * 512 + va % 4096 / 8)) := by
  obtain ⟨s1, k, R, u, ip, _, _, V⟩ := first_runs B
  exact ⟨s1, k, u, ip, fun s' L u' c' va h1 h2 => same_program R u L u' c' ((V img Im va .exec).trans (if_pos ⟨h1, h2, nofun⟩))⟩
/-- **The end of a program**, as a statement about the processor.  A program executes `int 128` with 6 in rax, or does something wrong, or is interrupted at an address in the upper half.  When the kernel's machine code has come to its end,
    every frame that the processor could reach for this program, in whatever way, is free, and at least one more.  If nobody is left, the processor halts, and all 256 frames are free: no memory is ever lost. -/
theorem ends_free {s e s1 s'} (R : Reach y p X H0 s) (i : UStep y p s (.event e) s1) (E : Ended e.why s.reg) (k : InKernel y p s1 s') (n : ∀ l, s'.mode ≠ .kern l) :
    nfree p s.h < nfree p s'.h ∧ (∀ va a pa, user (machine s.X p s.h) (s.cr3 / 4096) va a = some pa → ∃ g, g < 256 ∧ pa = (g + 4096) * 4096 + va % 4096 ∧ isFree p s'.h g) ∧
    (s'.mode = .halted → nfree p s'.h = 256) := by
  have u := i.isUser
  obtain ⟨m, F⟩ := R.fine fun l e => by rw [u] at e; cases e
  obtain ⟨hc, q, r⟩ := F.runs u
  have E : Ended e.why m.r := by
    unfold Ended at E ⊢; rw [F.shows.r u 16 (by decide), F.shows.r u 0 (by decide)]; exact E
  cases i with
  | event _ o =>
    obtain ⟨m', F', st⟩ := k.leads (F.trap u o) n
    obtain ⟨_, _, a, b, _⟩ := quits F.reached r E st
    rw [F.shows.h, F'.shows.h] at a
    refine ⟨a, fun va a pa h => ?_, fun h => ?_⟩
    · rw [hc, Nat.mul_div_cancel _ (by decide), ← F.shows.X, ← F.shows.h] at h
      obtain ⟨g, hg, e, _, f⟩ := b va a pa h
      exact ⟨g, hg, e, F'.shows.h ▸ f⟩
    · rw [← F'.shows.h]; exact (halts_empty F'.reached (F'.idle.1 h)).2
/-- `Others c s s'`: from `s` to `s'` by any number of steps of the machine, in which no program runs whose page tables are at `c` -/
inductive Others (y : Lay) (p c : Nat) : Cpu → Cpu → Prop
  | nil {s} : Others y p c s s
  | cons {s s1 s'} : Go y p s (some s1) → (s.mode = .user → s.cr3 ≠ c) → Others y p c s1 s' → Others y p c s s'
/-- while a process does nothing, its top table stays -/
theorem away_cr3 {q m m'} (R : Reached p X H0 m) (l : live p m.h q) (A : Away p q m m') : cr3 p m'.h q = cr3 p m.h q := by
  obtain ⟨S, K, I, -⟩ := R.inv
  clear R
  induction A generalizing S K with
  | nil => rfl
  | cons m n _ ih =>
    have lS := I.live.1 l
    obtain ⟨S1, K1, I1, _, k, _, _⟩ := I.away lS m (n.imp (fun h e => h (I.running_iff.2 ⟨lS, e⟩)) id)
    have k0 := k (2 ^ 60) (.inr (by have := I.sys.good.1.win q lS.1; omega))
    have l1 : S1.live q := ⟨lS.1, by rw [k0.root]; exact lS.2⟩
    rw [ih (I1.live.2 l1) S1 K1 I1, I.sys.cr3 lS, I1.sys.cr3 l1, k0.root]
theorem away_snoc {q m m' m'' a} (A : Away p q m m') (h : Trap.Step p m' a m'') (n : ¬ Running p m' q ∨ Beat a ∧ m'.r 16 < 2 ^ 47) : Away p q m m'' := by
  induction A with
  | nil => exact .cons h n .nil
  | cons a b _ ih => exact .cons a b (ih h n)
theorem Others.away {q m0 s s'} (O : Others y p (m0.c * 4096) s s') (R0 : Reached p X H0 m0) (r : Running p m0 q) :
    Leads y p (fun t => ∃ m, Fine p X H0 t m ∧ Away p q m0 m) s → Leads y p (fun t => ∃ m, Fine p X H0 t m ∧ Away p q m0 m) s' := by
  induction O with
  | nil => exact id
  | cons g ne _ ih =>
    refine fun L => ih ?_
    generalize e : some _ = o at g
    cases g with
    | kern k =>
      cases L with
      | here _ n => obtain ⟨_, k⟩ := k.kern; exact absurd k (n _)
      | step _ _ n => exact n _ (e ▸ k)
    | user u =>
      cases e
      cases L with
      | step k => obtain ⟨_, k⟩ := k; obtain ⟨_, k⟩ := k.kern; rw [u.isUser] at k; cases k
      | here F _ =>
        obtain ⟨m, F, A⟩ := F
        have nr : ¬ Running p m q := fun rr => by
          have c := F.shows.c
          rw [if_neg (by rw [u.isUser]; nofun), rr.2, away_cr3 R0 r.1 A, ← r.2] at c
          exact ne u.isUser c
        have q := F.quiet u
        cases u with
        | event u o => exact (F.trap u o).imp fun _ ⟨_, F, st⟩ => ⟨_, F, away_snoc A st (.inl nr)⟩
        | _ => obtain ⟨m', _, F', st, _⟩ := q nofun; exact .here ⟨_, F', away_snoc A st (.inl nr)⟩ F'.mode
    | lost => cases e
/-- **A program doesn't notice that it is interrupted**, now as a statement about the processor.  A program runs, a device interrupts it, and
    any number of steps later it runs again for the first time: other programs have run, have been interrupted and have called the kernel, and the kernel's
    machine code has run many times.  Then all sixteen general registers, the instruction pointer and the flags are as they were; and
    every word that the program finds in memory is as it was, except in the window that it has opened for a message.  `q` is the program's number. -/
theorem unnoticed {s v s1 s'} (R : Reach y p X H0 s) (low : s.ip < 2 ^ 47) (i : UStep y p s (.event (.irq v)) s1) (O : Others y p s.cr3 s1 s')
    (u' : s'.mode = .user) (c' : s'.cr3 = s.cr3) : (∀ i, i < 16 → s'.g i = s.g i) ∧ s'.ip = s.ip ∧ s'.fl = s.fl ∧
    ∃ q, live p s.h q ∧ ∀ va a, Outside (num s.h (p + 131092 + q)) (num s.h (p + 131108 + q)) va →
      uread (machine s'.X p s'.h) (s'.cr3 / 4096) va a = uread (machine s.X p s.h) (s.cr3 / 4096) va a := by
  have u := i.isUser
  obtain ⟨m, F⟩ := R.fine fun l e => by rw [u] at e; cases e
  have hc : s.cr3 = m.c * 4096 := by have := F.shows.c; rwa [if_neg (by rw [u]; nofun)] at this
  obtain ⟨q, kq⟩ := kernel_knows F.reached (F.user.1 u)
  have r : Running p m q := by
    obtain ⟨S, K, I, _⟩ := F.inv
    have hk : K.cur < 16 := by have := I.ok.cur; have := mt I.halted.2 (F.user.1 u); omega
    have r := I.running_iff.2 ⟨I.cur_live hk, rfl⟩
    have := ((kq _).1 r).1
    exact this ▸ r
  have l16 : m.r 16 < 2 ^ 47 := by rw [F.shows.r u 16 (by decide)]; exact low
  rw [hc] at O
  have L := O.away F.reached r (by
    cases i with
    | event _ o => exact (F.trap u o).imp fun _ ⟨_, F, st⟩ => ⟨_, F, .cons st (.inr ⟨beat_irq v, l16⟩) .nil⟩)
  cases L with
  | step k => obtain ⟨_, k⟩ := k; obtain ⟨_, k⟩ := k.kern; rw [u'] at k; cases k
  | here x _ =>
    obtain ⟨m', F', A⟩ := x
    have hc' : s'.cr3 = m'.c * 4096 := by have := F'.shows.c; rwa [if_neg (by rw [u']; nofun)] at this
    have ec : m'.c = m.c := by omega
    have D := undisturbed F.reached r.1 A
    have r' : m'.c = cr3 p m'.h q := by rw [ec, away_cr3 F.reached r.1 A]; exact r.2
    have rg : ∀ i, i < 18 → s'.reg i = s.reg i := fun i hi => by
      have := D.2.2.1 i hi
      unfold Trap.reg at this
      rw [if_pos r', if_pos r.2] at this
      rw [← F'.shows.r u' i hi, ← F.shows.r u i hi]; exact this
    refine ⟨fun i hi => ?_, rg 16 (by decide), rg 17 (by decide), q, F.shows.h ▸ r.1, fun va a o => ?_⟩
    · have := rg i (by omega); unfold Cpu.reg at this; rwa [if_pos hi, if_pos hi] at this
    · rw [← F.shows.h] at o
      have := D.2.2.2 va a o
      unfold sees view at this
      rw [← r', ← r.2] at this
      rw [hc', hc, Nat.mul_div_cancel _ (by decide), Nat.mul_div_cancel _ (by decide), ← F'.shows.X, ← F'.shows.h, ← F.shows.X, ← F.shows.h]
      exact this
/-- `Others.away` from the moment after a system call -/
theorem Others.after {q m0 s s'} (O : Others y p (m0.c * 4096) s s') (R0 : Reached p X H0 m0) (r : Running p m0 q) (nE : ¬ Ended 0 m0.r) :
    Leads y p (fun t => ∃ m, Fine p X H0 t m ∧ ∃ m1, Trap.Step p m0 (.trap 0) m1 ∧ Away p q m1 m) s → Leads y p (fun t => ∃ m, Fine p X H0 t m ∧ ∃ m1, Trap.Step p m0 (.trap 0) m1 ∧ Away p q m1 m) s' := by
  induction O with
  | nil => exact id
  | cons g ne _ ih =>
    refine fun L => ih ?_
    generalize e : some _ = o at g
    cases g with
    | kern k =>
      cases L with
      | here _ n => obtain ⟨_, k⟩ := k.kern; exact absurd k (n _)
      | step _ _ n => exact n _ (e ▸ k)
    | user u =>
      cases e
      cases L with
      | step k => obtain ⟨_, k⟩ := k; obtain ⟨_, k⟩ := k.kern; rw [u.isUser] at k; cases k
      | here F _ =>
        obtain ⟨m, F, m1, H, A⟩ := F
        have ⟨l1, c1⟩ := trap_keeps R0 r.1 (.inr nE) H
        have nr : ¬ Running p m q := fun rr => by
          have c := F.shows.c
          rw [if_neg (by rw [u.isUser]; nofun), rr.2, away_cr3 (Reached.snoc R0 H) l1 A, c1, ← r.2] at c
          exact ne u.isUser c
        have q := F.quiet u
        cases u with
        | event u o => exact (F.trap u o).imp fun _ ⟨_, F, st⟩ => ⟨_, F, m1, H, away_snoc A st (.inl nr)⟩
        | _ => obtain ⟨m', _, F', st, _⟩ := q nofun; exact .here ⟨_, F', m1, H, away_snoc A st (.inl nr)⟩ F'.mode
    | lost => cases e
/-- **A program gives a page back**, as a statement about the processor.  A program runs, with 5 in rax and an address in rdi, and executes `int 128`.  Any number of steps later it runs again for the first
    time, whatever other programs have done, and finds 0 in rax.  Then there was a page at the address, and now every access there faults; its other registers are as they were; and it finds every other word
    as it was, or a fault where there was one, except in the window that it has opened for a message.  `q` is the program's number. -/
theorem gives_back {s s1 s'} (R : Reach y p X H0 s) (low : s.ip < 2 ^ 47) (nr : s.g 0 = 5) (i : UStep y p s (.event (.int 128)) s1) (O : Others y p s.cr3 s1 s')
    (u' : s'.mode = .user) (c' : s'.cr3 = s.cr3) (ok : s'.g 0 = 0) : uread (machine s.X p s.h) (s.cr3 / 4096) (s.g 5) .read ≠ none ∧
    (∀ va a, va / 4096 = s.g 5 / 4096 → uread (machine s'.X p s'.h) (s'.cr3 / 4096) va a = none) ∧ (∀ i, 1 ≤ i → i < 16 → s'.g i = s.g i) ∧ s'.ip = s.ip ∧ s'.fl = s.fl ∧
    ∃ q, live p s.h q ∧ ∀ va a, va / 4096 ≠ s.g 5 / 4096 → Outside (num s.h (p + 131092 + q)) (num s.h (p + 131108 + q)) va →
      uread (machine s'.X p s'.h) (s'.cr3 / 4096) va a = uread (machine s.X p s.h) (s.cr3 / 4096) va a := by
  have u := i.isUser
  obtain ⟨m, F⟩ := R.fine fun l e => by rw [u] at e; cases e
  obtain ⟨hc, q, r⟩ := F.runs u
  have rm : ∀ i, i < 18 → m.r i = s.reg i := F.shows.r u
  have l16 : m.r 16 < 2 ^ 47 := by rw [rm 16 (by decide)]; exact low
  have r0 : m.r 0 = 5 := (rm 0 (by decide)).trans nr
  have r5 : m.r 5 = s.g 5 := rm 5 (by decide)
  rw [hc] at O
  have L := O.after F.reached r (goes_on l16 (by omega)) (by
    cases i with
    | event _ o => exact (F.trap u o).imp fun _ ⟨_, F, st⟩ => ⟨_, F, _, st, .nil⟩)
  cases L with
  | step k => obtain ⟨_, k⟩ := k; obtain ⟨_, k⟩ := k.kern; rw [u'] at k; cases k
  | here x _ =>
    obtain ⟨m', F', m1, H, A⟩ := x
    have R1 := Reached.snoc F.reached H
    have ⟨l1, c1⟩ := trap_keeps F.reached r.1 (.inr (goes_on l16 (by omega))) H
    have hc' := (F'.runs u').1
    have ec : m'.c = m.c := by omega
    have D := undisturbed R1 l1 A
    have r' : m'.c = cr3 p m'.h q := by rw [ec, away_cr3 R1 l1 A, c1]; exact r.2
    have rg : ∀ i, i < 18 → s'.reg i = reg p m1 q i := fun i hi => by
      have := D.2.2.1 i hi
      rw [← this]; unfold Trap.reg; rw [if_pos r']; exact (F'.shows.r u' i hi).symm
    have ⟨_, _, _, kept⟩ := call_returns F.reached r l16 (by omega) H
    have ok1 : reg p m1 q 0 = 0 := (rg 0 (by decide)).symm.trans ok
    obtain ⟨was, _, V⟩ := call_releases F.reached r l16 H r0 ok1
    obtain ⟨w1, w2⟩ := release_window F.reached r l16 H r0
    have so : ∀ va a, uread (machine s.X p s.h) (s.cr3 / 4096) va a = sees p m q va a := fun va a => by
      unfold sees view; rw [← r.2, hc, Nat.mul_div_cancel _ (by decide), F.shows.X, F.shows.h]
    have sn : ∀ va a, uread (machine s'.X p s'.h) (s'.cr3 / 4096) va a = sees p m' q va a := fun va a => by
      unfold sees view; rw [← r', hc', Nat.mul_div_cancel _ (by decide), F'.shows.X, F'.shows.h]
    rw [r5] at was V
    have rk : ∀ i, 1 ≤ i → i < 18 → s'.reg i = s.reg i := fun i h1 h2 => (rg i h2).trans ((kept i h1 h2).trans (rm i h2))
    refine ⟨by rw [so]; exact was, fun va a e => ?_, fun i h1 h2 => ?_, rk 16 (by decide) (by decide), rk 17 (by decide) (by decide), q, F.shows.h ▸ r.1, fun va a n o => ?_⟩
    · -- the page may lie in the window, but nothing can be written where nothing is mapped
      rw [sn, undisturbed_faults R1 l1 A, V va a, if_pos e]
    · have := rk i h1 (by omega); unfold Cpu.reg at this; rwa [if_pos h2, if_pos h2] at this
    · rw [← F.shows.h, ← w1, ← w2] at o
      rw [sn, so, D.2.2.2 va a o, V va a, if_neg n]
end

/-! ## Part 7. Examples -/
/-- the start is possible: there is a place for everything, and a machine that starts -/
def lay0 : Lay := ⟨KV + 16777184, KV + 2162688, 65536, 60000, fun pc => KV + 1572864 + 16 * (pc % 100), rfl, by decide, by decide, fun pc => by omega, by decide, by decide, by decide⟩
example (p : Nat) (img : Nat → Nat) (h : ∀ i, i < 8192 → img i < 2 ^ 64) : ∃ s, Starts lay0 p X2 (image p img) s :=
  have ⟨Im, h0, j⟩ := image_only (p := p) h
  ⟨⟨X2, h0, fun i => if i = 7 then KV + 2162688 else 4194304, 0, 0, false, false, kcr3, fun _ => 0, .kern 68⟩, tab2, rfl, j, ⟨img, Im⟩, (by decide : 4194304 + 65536 ≤ 2 ^ 47), rfl, rfl, rfl, rfl⟩
/-- **Why CR3 is changed before the call.**  With the page tables of a program, whose top table is one of the kernel's frames, no state is ready for a call: compiled code that
    fills this frame with zeros loses its own memory. -/
example (y : Lay) (p : Nat) (s : Cpu) (h : 4096 ≤ s.cr3 / 4096 ∧ s.cr3 / 4096 < 4352) : ¬ Ready y p s := fun r => by
  have v := r.2.2.2.2.2 (fun _ => none) 0 (by decide) .read
  have z : machine s.X p (fun _ => none) (s.cr3 / 4096 * 512 + 511) = 0 := if_pos (by omega)
  unfold kern at v
  rw [walk_succ, show ix (KV + 0) 3 = 511 by decide, z] at v
  split at v <;> simp [kmay] at v
/-- and a program whose page tables don't contain the kernel makes the machine fail -/
example (y : Lay) (s : Cpu) (u : s.mode = .user) (h : s.cr3 = 4096 * 4096) (z : s.h = fun _ => none) (p : Nat) : Go y p s none := .lost u fun v => by
  have v := v 0 (by decide) .read
  rw [h, z] at v
  have z : machine s.X p (fun _ => none) (4096 * 4096 / 4096 * 512 + 511) = 0 := if_pos (by omega)
  unfold kern at v
  rw [walk_succ, show ix (KV + 0) 3 = 511 by decide, z] at v
  split at v <;> simp [kmay] at v
/-- the timer's vector, used by a program itself, is an error and not the timer, and nobody can pretend that something was typed (`int 36`); and so is every other one but 128 -/
example : (Event.int 32).why = 2 ∧ (idt (Event.int 32).vec.1).1 = 10 ∧ (Event.int 36).why = 2 := by decide
/-- flags with privileges for input and output, or with interrupts disabled, are not legal -/
example : legal 0x3202 = false ∧ legal 0x002 = false ∧ legal 0x202 = true := by decide

#print axioms trip
#print axioms first_runs
#print axioms never_fails
#print axioms always_mapped
#print axioms Sees.frame_word
#print axioms kernel_ends
#print axioms is_reached
#print axioms unnoticed
#print axioms gives_back
#print axioms same_program
#print axioms first_stays
#print axioms ends_free
end MIR.Calls.Paging.Process.Trap.Entry
