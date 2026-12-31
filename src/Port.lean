-- SPDX-License-Identifier: Apache-2.0
/-
  The machine code of `putc`, `getc` and `rest`, the three external functions by which the kernel (`KernelMain.lean` in clight/) writes and reads characters, and waits for one when all programs sleep: 32 instructions, `in`, `out` and `hlt` among them, a model of the
  serial port that they use, and the proof that they do what the kernel's theorems assume of them.

    Part 1  the port
    Part 2  the code, as a list; testing/PortStub.lean prints it for the assembler
    Part 3  what the instructions do
    Part 4  what is true at each instruction
    Part 5  main theorems
    Part 6  examples

  Main theorems: `io_step` (from the call to the return no step fails: no fault, no character written while the port is busy, none fetched when there is none; the next step always exists; and when they return, `Done` holds: the caller finds rsp, the registers that belong to it, its
  whole stack, the direction flag and the page tables as they were, exactly one character has gone out, the low byte of rdi; or the answer is the character that has come in, or 256 if there was none; and `rest` leaves the port as it is, with a character that has come in), `Done.kept` (which is what `Kept` in UserCode.lean asks),
  `io_ends` (`getc` returns after at most nine instructions; so does `putc`, as soon as the port is ready, and `rest`, as soon as something has come in, whatever the port does on its own meanwhile), `rest_halts` (while `rest` waits, the processor halts, after at most thirteen more instructions, again and again), `get_sure` (`getc` answers 256 only if nothing had come in when it was called).
  asm/PortStack.lean puts this code under the compiled kernel.
  Trusted: Parts 1 and 3, on top of Part 2 of Entry.lean.
-/
import UserCode
open FailKAT
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace MIR.Calls.Paging.Process.Trap.Entry.Port
open MIR X86 UserCode

/-! ## Part 1. The port -/
/-- **The first serial port of a PC**, as far as it is used: a 16550 with its registers at 1016 (3F8h) and following, set up by the start-up code (in particular the bit DLAB is 0).  `free`: the register for the next character to be sent is empty.
    `got`: the character that has come in and hasn't been fetched.  `wire`: all that has gone out and has been fetched so far, in one order; that is only for the theorems. -/
structure Uart where
  free : Bool
  got : Option (Fin 256)
  wire : List Io
/-- **What the port does on its own**, at any time and any number of times: it finishes sending; characters come in, also over one that nobody has fetched.  But it doesn't get busy, and no character goes away, unless the processor does something -/
structure Own (d d' : Uart) : Prop where
  wire : d'.wire = d.wire
  free : d.free = true → d'.free = true
  got : d.got.isSome = true → d'.got.isSome = true
/-- `b` can be read from the status register, at 1021 (3FDh): bit 5 says that the next character can be sent, bit 0 that one has come in.  The other bits may be anything -/
def Says (d : Uart) (b : Nat) : Prop := b < 256 ∧ b.testBit 5 = d.free ∧ b.testBit 0 = d.got.isSome
abbrev dataPort : Nat := 1016
abbrev statusPort : Nat := 1021
/-- **Bytes that make the serial port interrupt** when a character has come in: 1 in its second register (0x3f9), for that and nothing else, and 11 in its fifth (0x3fc), which lets its interrupts out.
    With 0 in the second register it doesn't interrupt; with 1 again it does so anew, if a character is there -/
def Arms (p v : Nat) : Prop := p = 0x3f9 ∧ (v = 1 ∨ v = 0) ∨ p = 0x3fc ∧ v = 11
theorem Arms.other {p v : Nat} (h : Arms p v) : p ≠ dataPort ∧ p ≠ statusPort := by rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact ⟨by decide, by decide⟩

/-! ## Part 2. The machine code -/
/-- the instructions: a number into a register; a register into another; a byte from the port dx to al, and from al to the port dx; whether bit `b` of al is 0 (the flag ZF); a jump if so; and return.
    And those with which the processor waits: `table`: the interrupt table for waiting (`true`) or the usual one is loaded (`lidt`); `wait`: interrupts are let in, and the processor halts until one comes (`sti; hlt`); `unwind`: rsp is what it was at the interrupt, a word that the processor has saved (`mov rsp, [rsp + 24]`); and a jump -/
inductive PInstr | movi (r n : Nat) | mov (d r : Nat) | inb | outb | testb (b : Nat) | jz (l : Nat) | ret | table (idle : Bool) | wait | unwind | jmp (l : Nat)
  deriving DecidableEq, Repr
/-- **The code.**  0: `putc`, which waits until the port is ready and writes the low byte of rdi.  8: `getc`, which looks once, and answers 256 if nothing has come in.  17: `rest`, which waits until something has come in, and leaves it there: it looks; if nothing is there, it loads the other interrupt table and halts (27, 28).  Every interrupt leads to 29, where it loads the usual table again, forgets what the processor has saved, and looks again.
    Before it returns it tells the port not to interrupt and then to interrupt again, so that the character is announced once more, to the kernel's usual way in: the interrupt that has ended the waiting is gone.  Register 0 is rax, 3 is rdx, 5 is rdi. -/
def pcode : List PInstr := [
  .movi 3 statusPort, .inb, .testb 5, .jz 1, .mov 0 5, .movi 3 dataPort, .outb, .ret,
  .movi 3 statusPort, .inb, .testb 0, .movi 0 256, .jz 16, .movi 3 dataPort, .movi 0 0, .inb, .ret,
  .movi 3 statusPort, .inb, .testb 0, .jz 27, .movi 3 0x3f9, .movi 0 0, .outb, .movi 0 1, .outb, .ret,
  .table true, .wait, .table false, .unwind, .jmp 17]
/-- a call: of `putc` with a character, of `getc`, or of `rest` -/
inductive Call | put (c : Nat) | get | rest
  deriving DecidableEq, Repr
/-- where the code begins -/
def Call.start : Call → Nat | .put _ => 0 | .get => 8 | .rest => 17
/-- what the kernel's record (`Io`) has for a call that is answered with `x` -/
def Call.io : Call → Nat → List Io | .put c, _ => [.out c] | .get, x => [.inp x] | .rest, _ => [.rest]
/-- what the port has to do with an entry of the kernel's record: the low byte has gone out, or a character has been fetched, but not if the answer was that there is none; nothing while the kernel rests -/
def onWire : Io → Option Io | .out c => some (.out (c % 256)) | .inp x => if x < 256 then some (.inp x) else none | .rest => none

/-! ## Part 3. The processor -/
/-- where the instructions are, in the part of the kernel's memory that `Lay` allows -/
structure PLay where
  loc : Nat → Nat
  code : ∀ pc, KV ≤ loc pc ∧ loc pc + 16 ≤ KV + 2097152
/-- where the machine is: at an instruction, or back in the caller, at the address `ip` -/
inductive At | code (s : Cpu) | back (s : Cpu)
/-- the low byte of a register is replaced -/
def low (x b : Nat) : Nat := x / 256 * 256 + b
def nxt (pc : Nat) (s : Cpu) : Cpu := { s with mode := .kern (pc + 1) }
/-- the instructions that have nothing to do with the port or the stack -/
def plain (pc : Nat) (s : Cpu) : PInstr → Option Cpu
  | .movi r n => some (nxt pc { s with g := upd s.g r n })
  | .mov d r => some (nxt pc { s with g := upd s.g d (s.g r) })
  | .testb b => some (nxt pc { s with zf := !(s.g 0).testBit b })
  | .jz l => some (goto s (if s.zf then l else pc + 1))
  -- which table is loaded isn't in this model; `OneCpu.lean` has it
  | .table _ => some (nxt pc s)
  | .jmp l => some (goto s l)
  | _ => none
/-- at an interrupt in the kernel the processor makes rsp a multiple of 16 and pushes five words, down to this address -/
def below (q : Nat) : Nat := q / 16 * 16 - 40
/-- **What a call needs of the stack**: rsp is in the caller's part of it, and 48 more bytes are free there, for an interrupt while the kernel waits -/
def Roomy (u : ULay) (q : Nat) : Prop := u.all.on q = true ∧ u.lo + 48 ≤ q ∧ q ≤ u.hi
/-- there is room for them on the kernel's stack, and it can be written -/
def Nest (u : ULay) (p : Nat) (s : Cpu) : Prop := ∀ i, i < 5 → u.all.on (below (s.g 7) + 8 * i) = true ∧ s.at p (below (s.g 7) + 8 * i) .write = true
/-- **An interrupt while the kernel waits**: the processor saves where it was, its flags and rsp on the stack in use, since it doesn't come from a program, and goes on at the instruction behind `wait`, to which the interrupt table for waiting leads.  Four of the words may be anything here -/
def nested (pc : Nat) (s : Cpu) (a b c e : Nat) : Cpu :=
  nxt pc { s with g := upd s.g 7 (below (s.g 7)), stk := upd (upd (upd (upd (upd s.stk (below (s.g 7) + 32) a) (below (s.g 7) + 24) (s.g 7)) (below (s.g 7) + 16) b) (below (s.g 7) + 8) c) (below (s.g 7)) e }
/-- **A step**; `none` is a fault, or something else that must never happen -/
inductive PStep (y : PLay) (u : ULay) (p : Nat) : Cpu → Uart → Option (At × Uart) → Prop
  | plain {s d pc i s'} : s.mode = .kern pc → pcode[pc]? = some i → plain pc s i = some s' → PStep y u p s d (some (.code s', d))
  | status {s d pc b} : s.mode = .kern pc → pcode[pc]? = some .inb → s.g 3 % 65536 = statusPort → Says d b → PStep y u p s d (some (.code (nxt pc { s with g := upd s.g 0 (low (s.g 0) b) }), d))
  | fetch {s d pc} {c : Fin 256} : s.mode = .kern pc → pcode[pc]? = some .inb → s.g 3 % 65536 = dataPort → d.got = some c →
      PStep y u p s d (some (.code (nxt pc { s with g := upd s.g 0 (low (s.g 0) c) }), { d with got := none, wire := d.wire ++ [.inp c] }))
  | send {s d pc} : s.mode = .kern pc → pcode[pc]? = some .outb → s.g 3 % 65536 = dataPort → d.free = true →
      PStep y u p s d (some (.code (nxt pc s), { d with free := false, wire := d.wire ++ [.out (s.g 0 % 256)] }))
  -- the port is told whether to interrupt.  Otherwise it does what it did before
  | arm {s d pc} : s.mode = .kern pc → pcode[pc]? = some .outb → Arms (s.g 3 % 65536) (s.g 0 % 256) → PStep y u p s d (some (.code (nxt pc s), d))
  -- the processor halts, and an interrupt comes.  When, isn't said
  | wait {s d pc} (a b c e : Nat) : s.mode = .kern pc → pcode[pc]? = some .wait → Nest u p s → PStep y u p s d (some (.code (nested pc s a b c e), d))
  | unwind {s d pc} : s.mode = .kern pc → pcode[pc]? = some .unwind → u.all.on (s.g 7 + 24) → s.at p (s.g 7 + 24) .read → PStep y u p s d (some (.code (nxt pc { s with g := upd s.g 7 (s.stk (s.g 7 + 24)) }), d))
  | ret {s d pc} : s.mode = .kern pc → pcode[pc]? = some .ret → u.all.on (s.g 7) → s.at p (s.g 7) .read → PStep y u p s d (some (.back { s with ip := s.stk (s.g 7), g := upd s.g 7 (s.g 7 + 8) }, d))
  -- what must not happen: a character is fetched when there is none,
  | early {s d pc} : s.mode = .kern pc → pcode[pc]? = some .inb → s.g 3 % 65536 = dataPort → d.got = none → PStep y u p s d none
  -- one is written while the last one hasn't gone, which would be lost,
  | busy {s d pc} : s.mode = .kern pc → pcode[pc]? = some .outb → s.g 3 % 65536 = dataPort → d.free = false → PStep y u p s d none
  -- another port is used,
  | elsewhere {s d pc} : s.mode = .kern pc → (pcode[pc]? = some .inb ∧ s.g 3 % 65536 ≠ statusPort ∨ pcode[pc]? = some .outb ∧ ¬ Arms (s.g 3 % 65536) (s.g 0 % 256)) → s.g 3 % 65536 ≠ dataPort → PStep y u p s d none
  -- the processor can't save what it has to at an interrupt, or this can't be read again,
  | nostack {s d pc} : s.mode = .kern pc → pcode[pc]? = some .wait → ¬ Nest u p s → PStep y u p s d none
  | nosaved {s d pc} : s.mode = .kern pc → pcode[pc]? = some .unwind → ¬ (u.all.on (s.g 7 + 24) ∧ s.at p (s.g 7 + 24) .read) → PStep y u p s d none
  -- the return address can't be read,
  | noret {s d pc} : s.mode = .kern pc → pcode[pc]? = some .ret → ¬ (u.all.on (s.g 7) ∧ s.at p (s.g 7) .read) → PStep y u p s d none
  -- there is no instruction, or it can't be fetched
  | lost {s d pc} : s.mode = .kern pc → pcode[pc]? = none → PStep y u p s d none
  | blind {s d pc} : s.mode = .kern pc → ¬ (∀ b, b < 16 → s.at p (y.loc pc + b) .exec = true) → PStep y u p s d none

/-! ## Part 4. What is true at each instruction -/
/-- what has gone over the wire when the code returns with `x` in rax: the low byte of rdi, or the character that is the answer -/
def Call.wired (c : Nat) : Call → Nat → List Io | .put _, _ => [.out (c % 256)] | .get, x => (Call.get.io x).filterMap onWire | .rest, _ => []
/-- at instruction `pc`, after a call in state `s0`, when `w` had gone over the wire -/
def Pos (s0 : Cpu) (w : List Io) (s : Cpu) (d : Uart) : Call → Nat → Prop
  | .put _, 0 => d.wire = w
  | .put _, 1 => d.wire = w ∧ s.g 3 = statusPort
  | .put _, 2 => d.wire = w ∧ s.g 3 = statusPort ∧ ((s.g 0).testBit 5 = true → d.free = true)
  | .put _, 3 => d.wire = w ∧ s.g 3 = statusPort ∧ (s.zf = false → d.free = true)
  | .put _, 4 => d.wire = w ∧ d.free = true
  | .put _, 5 => d.wire = w ∧ d.free = true ∧ s.g 0 = s0.g 5
  | .put _, 6 => d.wire = w ∧ d.free = true ∧ s.g 0 = s0.g 5 ∧ s.g 3 = dataPort
  | .put _, 7 => d.wire = w ++ [.out (s0.g 5 % 256)]
  | .get, 8 => d.wire = w
  | .get, 9 => d.wire = w ∧ s.g 3 = statusPort
  | .get, 10 => d.wire = w ∧ ((s.g 0).testBit 0 = true → d.got.isSome = true)
  | .get, 11 => d.wire = w ∧ (s.zf = false → d.got.isSome = true)
  | .get, 12 => d.wire = w ∧ (s.zf = false → d.got.isSome = true) ∧ s.g 0 = 256
  | .get, 13 => d.wire = w ∧ d.got.isSome = true
  | .get, 14 => d.wire = w ∧ d.got.isSome = true ∧ s.g 3 = dataPort
  | .get, 15 => d.wire = w ∧ d.got.isSome = true ∧ s.g 3 = dataPort ∧ s.g 0 = 0
  | .get, 16 => s.g 0 ≤ 256 ∧ d.wire = w ++ (Call.get.io (s.g 0)).filterMap onWire
  | .rest, 17 => d.wire = w
  | .rest, 18 => d.wire = w ∧ s.g 3 = statusPort
  | .rest, 19 => d.wire = w ∧ s.g 3 = statusPort ∧ ((s.g 0).testBit 0 = true → d.got.isSome = true)
  | .rest, 20 => d.wire = w ∧ s.g 3 = statusPort ∧ (s.zf = false → d.got.isSome = true)
  | .rest, 21 => d.wire = w ∧ d.got.isSome = true
  | .rest, 22 => d.wire = w ∧ d.got.isSome = true ∧ s.g 3 = 0x3f9
  | .rest, 23 => d.wire = w ∧ d.got.isSome = true ∧ s.g 3 = 0x3f9 ∧ s.g 0 = 0
  | .rest, 24 => d.wire = w ∧ d.got.isSome = true ∧ s.g 3 = 0x3f9
  | .rest, 25 => d.wire = w ∧ d.got.isSome = true ∧ s.g 3 = 0x3f9 ∧ s.g 0 = 1
  | .rest, 26 => d.wire = w ∧ d.got.isSome = true
  | .rest, 27 => d.wire = w
  | .rest, 28 => d.wire = w
  | .rest, 29 => d.wire = w ∧ s.stk (s.g 7 + 24) = s0.g 7
  | .rest, 30 => d.wire = w ∧ s.stk (s.g 7 + 24) = s0.g 7
  | .rest, 31 => d.wire = w
  | _, _ => False
/-- rsp at an instruction: as at the call, but for the two behind an interrupt -/
def rspAt (s0 : Cpu) (pc : Nat) : Nat := if pc = 29 ∨ pc = 30 then below (s0.g 7) else s0.g 7
/-- **What is true while the code runs**: only rax, rdx and the flags have changed, the stack below the caller's part, and for two instructions rsp -/
structure Busy (s0 : Cpu) (w : List Io) (k : Call) (s : Cpu) (d : Uart) : Prop where
  X : s.X = s0.X
  h : s.h = s0.h
  stk : ∀ a, s0.g 7 ≤ a → s.stk a = s0.stk a
  cr3 : s.cr3 = s0.cr3
  df : s.df = s0.df
  regs : ∀ r, r ≠ 0 → r ≠ 3 → r ≠ 7 → s.g r = s0.g r
  sp : ∀ pc, s.mode = .kern pc → s.g 7 = rspAt s0 pc
  pos : ∃ pc, s.mode = .kern pc ∧ Pos s0 w s d k pc
/-- **What is true when it has returned**: the caller goes on at the address that was on its stack, rsp is right above it, all other registers but rax and rdx, its stack, its memory, the direction flag and CR3 are as they were, and over the wire has gone what the kernel's record says; and `rest` returns only when a character is there -/
structure Done (s0 : Cpu) (w : List Io) (k : Call) (s : Cpu) (d : Uart) : Prop where
  X : s.X = s0.X
  h : s.h = s0.h
  stk : ∀ a, s0.g 7 ≤ a → s.stk a = s0.stk a
  cr3 : s.cr3 = s0.cr3
  df : s.df = s0.df
  ip : s.ip = s0.stk (s0.g 7)
  sp : s.g 7 = s0.g 7 + 8
  regs : ∀ r, r ≠ 0 → r ≠ 3 → r ≠ 7 → s.g r = s0.g r
  ans : k = .get → s.g 0 ≤ 256
  wire : d.wire = w ++ k.wired (s0.g 5) (s.g 0)
  woke : k = .rest → d.got.isSome = true
section
variable {y : PLay} {u : ULay} {p : Nat} {s0 s s' : Cpu} {w : List Io} {k : Call} {d d' : Uart}
theorem Own.refl (d : Uart) : Own d d := ⟨rfl, id, id⟩
theorem Own.trans {a b c : Uart} (h : Own a b) (g : Own b c) : Own a c := ⟨g.wire.trans h.wire, g.free ∘ h.free, g.got ∘ h.got⟩
theorem Busy.start (m : s0.mode = .kern k.start) : Busy s0 d.wire k s0 d :=
  ⟨rfl, rfl, fun _ _ => rfl, rfl, rfl, fun _ _ _ _ => rfl, fun pc e => by rw [m] at e; cases e; cases k <;> rfl, _, m, by cases k <;> rfl⟩
/-- **What the port does on its own doesn't matter**: once it has said that it is ready it stays so -/
theorem Busy.own (B : Busy s0 w k s d) (o : Own d d') : Busy s0 w k s d' := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, pc, m, P⟩ := B
  refine ⟨a1, a2, a3, a4, a5, a6, a7, pc, m, ?_⟩
  unfold Pos at P ⊢
  have := o.wire; have f := o.free; have g := o.got
  split at P <;> simp_all
theorem low_bit {x b i : Nat} (h : b < 256) (l : i < 8) : (low x b).testBit i = b.testBit i := by
  have e : (low x b) % 2 ^ 8 = b := by unfold low; omega
  have := Nat.testBit_mod_two_pow (low x b) 8 i
  rw [e] at this; rw [this]; simp [l]
theorem nx_same {pc r v} : (nxt pc { s with g := upd s.g r v }).g r = v := upd_same _ _ _
theorem nx_ne {pc q r v} (h : q ≠ r) : (nxt pc { s with g := upd s.g r v }).g q = s.g q := upd_ne _ _ h
theorem pcode_lt {pc : Nat} (h : pc < 32) : ∃ i, pcode[pc]? = some i := ⟨_, List.getElem?_eq_getElem (by exact h)⟩
/-- the port can always say something about its state -/
theorem says_some (d : Uart) : ∃ b, Says d b := by
  obtain ⟨f, g, w⟩ := d
  cases f <;> cases g
  · exact ⟨0, by decide, rfl, rfl⟩
  · exact ⟨1, by decide, rfl, rfl⟩
  · exact ⟨32, by decide, rfl, rfl⟩
  · exact ⟨33, by decide, rfl, rfl⟩

/-- what a step can be, by its instruction -/
theorem PStep.inv {pc i x} (m : s.mode = .kern pc) (c : pcode[pc]? = some i) (fet : ∀ b, b < 16 → s.at p (y.loc pc + b) .exec = true) (g : PStep y u p s d x) :
    match i with
    | .inb => (∃ b, s.g 3 % 65536 = statusPort ∧ Says d b ∧ x = some (.code (nxt pc { s with g := upd s.g 0 (low (s.g 0) b) }), d)) ∨
        (∃ c, d.got = some c ∧ x = some (.code (nxt pc { s with g := upd s.g 0 (low (s.g 0) c) }), { d with got := none, wire := d.wire ++ [.inp c] }) ∧ s.g 3 % 65536 = dataPort) ∨ d.got = none ∧ s.g 3 % 65536 = dataPort ∨ s.g 3 % 65536 ≠ statusPort ∧ s.g 3 % 65536 ≠ dataPort
    | .outb => x = some (.code (nxt pc s), { d with free := false, wire := d.wire ++ [.out (s.g 0 % 256)] }) ∧ s.g 3 % 65536 = dataPort ∨ d.free = false ∧ s.g 3 % 65536 = dataPort ∨ Arms (s.g 3 % 65536) (s.g 0 % 256) ∧ x = some (.code (nxt pc s), d) ∨ ¬ Arms (s.g 3 % 65536) (s.g 0 % 256) ∧ s.g 3 % 65536 ≠ dataPort
    | .wait => (∃ a b c e, x = some (.code (nested pc s a b c e), d)) ∨ ¬ Nest u p s
    | .unwind => x = some (.code (nxt pc { s with g := upd s.g 7 (s.stk (s.g 7 + 24)) }), d) ∨ ¬ (u.all.on (s.g 7 + 24) ∧ s.at p (s.g 7 + 24) .read)
    | .ret => x = some (.back { s with ip := s.stk (s.g 7), g := upd s.g 7 (s.g 7 + 8) }, d) ∨ ¬ (u.all.on (s.g 7) ∧ s.at p (s.g 7) .read)
    | i => x = (Port.plain pc s i).map fun s' => (.code s', d) := by
  cases g with
  | plain m' c' e =>
    rw [m] at m'; cases m'; rw [c] at c'; cases c'
    cases i <;> first | (dsimp only; rw [e]; rfl) | (cases e; done)
  | status m' c' a b => rw [m] at m'; cases m'; rw [c] at c'; cases c'; exact .inl ⟨_, a, b, rfl⟩
  | fetch m' c' a b => rw [m] at m'; cases m'; rw [c] at c'; cases c'; exact .inr (.inl ⟨_, b, rfl, a⟩)
  | send m' c' a b => rw [m] at m'; cases m'; rw [c] at c'; cases c'; exact .inl ⟨rfl, a⟩
  | arm m' c' a => rw [m] at m'; cases m'; rw [c] at c'; cases c'; exact .inr (.inr (.inl ⟨a, rfl⟩))
  | wait a b c0 e m' c' n => rw [m] at m'; cases m'; rw [c] at c'; cases c'; exact .inl ⟨a, b, c0, e, rfl⟩
  | unwind m' c' a b => rw [m] at m'; cases m'; rw [c] at c'; cases c'; exact .inl rfl
  | nostack m' c' a => rw [m] at m'; cases m'; rw [c] at c'; cases c'; exact .inr a
  | nosaved m' c' a => rw [m] at m'; cases m'; rw [c] at c'; cases c'; exact .inr a
  | ret m' c' a b => rw [m] at m'; cases m'; rw [c] at c'; cases c'; exact .inl rfl
  | early m' c' a b => rw [m] at m'; cases m'; rw [c] at c'; cases c'; exact .inr (.inr (.inl ⟨b, a⟩))
  | busy m' c' a b => rw [m] at m'; cases m'; rw [c] at c'; cases c'; exact .inr (.inl ⟨b, a⟩)
  | elsewhere m' c' a =>
    rw [m] at m'; cases m'
    rcases c' with ⟨c', b⟩ | ⟨c', b⟩ <;> (rw [c] at c'; cases c')
    · exact .inr (.inr (.inr ⟨b, a⟩))
    · exact .inr (.inr (.inr ⟨b, a⟩))
  | noret m' c' a => rw [m] at m'; cases m'; rw [c] at c'; cases c'; exact .inr a
  | lost m' c' => rw [m] at m'; cases m'; rw [c] at c'; cases c'
  | blind m' n => rw [m] at m'; cases m'; exact absurd fet n

/-! ## Part 5. Main theorems -/
/-- what is asked of a step -/
def Right (y : PLay) (u : ULay) (p : Nat) (s0 : Cpu) (w : List Io) (k : Call) (s : Cpu) (d : Uart) : Prop :=
  ¬ PStep y u p s d none ∧ (∃ x, PStep y u p s d (some x)) ∧ (∀ s' d', PStep y u p s d (some (.code s', d')) → Busy s0 w k s' d') ∧ ∀ s' d', PStep y u p s d (some (.back s', d')) → Done s0 w k s' d'
set_option hygiene false in
/-- rsp stays -/
local macro "sps" : tactic => `(tactic| (intro q e; have e := Mode.kern.inj e; subst e; refine Eq.trans ?_ ((a7 _ m).trans ?_); (first | rfl | exact upd_ne _ _ (by decide)); (first | rfl | (show _ = rspAt s0 (if s.zf then _ else _); split <;> rfl))))
/-- **Every step from the call to the return is right**: none fails, there is always a next one, and after it the code still runs as `Busy` says, or it has returned as `Done` says.  The kernel's memory is mapped (`V`), and the return address is on a stack of the kernel (`o`) -/
theorem io_step (V : Sees p s.X s.h s.cr3) (o : Roomy u (s0.g 7)) (B : Busy s0 w k s d) : Right y u p s0 w k s d := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, pc, m, P⟩ := B
  have i7 := Lay.on_in o.1
  have fet : ∀ b, b < 16 → s.at p (y.loc pc + b) .exec = true := fun b h => by
    have := y.code pc; have kv : KV = 18446744071562067968 := rfl
    exact V.at_code _ (by omega) (by omega)
  have r5 := a6 5 (by decide) (by decide) (by decide)
  -- an instruction that has nothing to do with the port
  have pl : ∀ {i s1}, pcode[pc]? = some i → plain pc s i = some s1 → (match i with | .inb | .outb | .ret | .wait | .unwind => False | _ => True) → Busy s0 w k s1 d → Right y u p s0 w k s d := fun {i s1} c e t B1 => by
    have key : ∀ x, PStep y u p s d x → x = some (.code s1, d) := fun x g => by
      have := g.inv m c fet
      cases i <;> first | exact this.trans (by rw [e]; rfl) | cases t
    exact ⟨fun g => by (cases key _ g), ⟨_, .plain m c e⟩, fun s' d' g => by cases key _ g; exact B1, fun s' d' g => by cases key _ g⟩
  -- the status is read
  have st : pcode[pc]? = some .inb → s.g 3 = statusPort → (∀ b, Says d b → Busy s0 w k (nxt pc { s with g := upd s.g 0 (low (s.g 0) b) }) d) → Right y u p s0 w k s d := fun c e B1 => by
    have e' : s.g 3 % 65536 = statusPort := by rw [e]; rfl
    have key : ∀ x, PStep y u p s d x → ∃ b, Says d b ∧ x = some (.code (nxt pc { s with g := upd s.g 0 (low (s.g 0) b) }), d) := fun x g => by
      have := g.inv m c fet
      rcases this with ⟨b, _, h, e⟩ | ⟨_, _, _, h⟩ | ⟨_, h⟩ | ⟨h, _⟩
      · exact ⟨b, h, e⟩
      · rw [e'] at h; cases h
      · rw [e'] at h; cases h
      · exact absurd e' h
    obtain ⟨b, hb⟩ := says_some d
    exact ⟨fun g => by obtain ⟨_, _, h⟩ := key _ g; (cases h), ⟨_, .status m c e' hb⟩, fun s' d' g => by obtain ⟨b, h, e⟩ := key _ g; cases e; exact B1 b h, fun s' d' g => by obtain ⟨_, _, h⟩ := key _ g; cases h⟩
  -- the return
  have rt : pcode[pc]? = some .ret → rspAt s0 pc = s0.g 7 → (k = .get → s.g 0 ≤ 256) → (d.wire = w ++ k.wired (s0.g 5) (s.g 0)) → (k = .rest → d.got.isSome = true) → Right y u p s0 w k s d := fun c e7 an wi wo => by
    have e7 := (a7 _ m).trans e7
    have rd : u.all.on (s.g 7) = true ∧ s.at p (s.g 7) .read = true := by rw [e7]; exact ⟨o.1, V.at _ i7.1 i7.2⟩
    have key : ∀ x, PStep y u p s d x → x = some (.back { s with ip := s.stk (s.g 7), g := upd s.g 7 (s.g 7 + 8) }, d) := fun x g => (g.inv m c fet).resolve_right fun n => n rd
    refine ⟨fun g => by (cases key _ g), ⟨_, .ret m c rd.1 rd.2⟩, fun s' d' g => by (cases key _ g), fun s' d' g => ?_⟩
    cases key _ g
    exact ⟨a1, a2, a3, a4, a5, by show s.stk (s.g 7) = _; rw [e7, a3 _ (Nat.le_refl _)], by show upd s.g 7 (s.g 7 + 8) 7 = _; rw [upd_same, e7], fun r h0 h3 h7 => (upd_ne _ _ h7).trans (a6 r h0 h3 h7), an, wi, wo⟩
  -- the port is told whether to interrupt
  have ar : pcode[pc]? = some .outb → Arms (s.g 3 % 65536) (s.g 0 % 256) → Busy s0 w k (nxt pc s) d → Right y u p s0 w k s d := fun c A B1 => by
    have key : ∀ x, PStep y u p s d x → x = some (.code (nxt pc s), d) := fun x g => by
      rcases g.inv m c fet with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨h, _⟩
      · exact absurd h A.other.1
      · exact absurd h A.other.1
      · exact h
      · exact absurd A h
    exact ⟨fun g => by (cases key _ g), ⟨_, .arm m c A⟩, fun s' d' g => by cases key _ g; exact B1, fun s' d' g => by cases key _ g⟩
  -- only rax and rdx change
  have ch : ∀ {r v}, (r = 0 ∨ r = 3) → ∀ q, q ≠ 0 → q ≠ 3 → q ≠ 7 → upd s.g r v q = s0.g q := fun h q h0 h3 h7 => (upd_ne _ _ (by omega)).trans (a6 q h0 h3 h7)
  unfold Pos at P
  split at P
  · exact pl rfl rfl trivial ⟨a1, a2, a3, a4, a5, ch (.inr rfl), by sps, _, rfl, P, nx_same⟩
  · exact st rfl P.2 fun b hb => ⟨a1, a2, a3, a4, a5, ch (.inl rfl), by sps, _, rfl, P.1, (nx_ne (by decide)).trans P.2, fun h => by
      have h : (upd s.g 0 (low (s.g 0) b) 0).testBit 5 = true := h
      rw [upd_same, low_bit hb.1 (by decide), hb.2.1] at h; exact h⟩
  · exact pl rfl rfl trivial ⟨a1, a2, a3, a4, a5, a6, by sps, _, rfl, P.1, P.2.1, fun h => P.2.2 (by have h : (!(s.g 0).testBit 5) = false := h; simpa using h)⟩
  · cases z : s.zf
    · exact pl rfl rfl trivial ⟨a1, a2, a3, a4, a5, a6, by sps, 4, by show Mode.kern (if s.zf then 1 else 4) = _; rw [z]; rfl, P.1, P.2.2 z⟩
    · exact pl rfl rfl trivial ⟨a1, a2, a3, a4, a5, a6, by sps, 1, by show Mode.kern (if s.zf then 1 else 4) = _; rw [z]; rfl, P.1, P.2.1⟩
  · exact pl rfl rfl trivial ⟨a1, a2, a3, a4, a5, ch (.inl rfl), by sps, _, rfl, P.1, P.2, nx_same.trans r5⟩
  · exact pl rfl rfl trivial ⟨a1, a2, a3, a4, a5, ch (.inr rfl), by sps, _, rfl, P.1, P.2.1, (nx_ne (by decide)).trans P.2.2, nx_same⟩
  · -- the character goes out
    obtain ⟨w1, fr, g0, g3⟩ := P
    have e' : s.g 3 % 65536 = dataPort := by rw [g3]; rfl
    have key : ∀ x, PStep y u p s d x → x = some (.code (nxt 6 s), { d with free := false, wire := d.wire ++ [.out (s.g 0 % 256)] }) := fun x g => by
      rcases g.inv m rfl fet with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩
      · exact h
      · rw [fr] at h; cases h
      · exact absurd e' h.other.1
      · exact absurd e' h
    exact ⟨fun g => by (cases key _ g), ⟨_, .send m rfl e' fr⟩, fun s' d' g => by cases key _ g; exact ⟨a1, a2, a3, a4, a5, a6, by sps, _, rfl, by show d.wire ++ [Io.out (s.g 0 % 256)] = _; rw [w1, g0]⟩, fun s' d' g => by cases key _ g⟩
  · exact rt rfl rfl nofun P nofun
  · exact pl rfl rfl trivial ⟨a1, a2, a3, a4, a5, ch (.inr rfl), by sps, _, rfl, P, nx_same⟩
  · exact st rfl P.2 fun b hb => ⟨a1, a2, a3, a4, a5, ch (.inl rfl), by sps, _, rfl, P.1, fun h => by
      have h : (upd s.g 0 (low (s.g 0) b) 0).testBit 0 = true := h
      rw [upd_same, low_bit hb.1 (by decide), hb.2.2] at h; exact h⟩
  · exact pl rfl rfl trivial ⟨a1, a2, a3, a4, a5, a6, by sps, _, rfl, P.1, fun h => P.2 (by have h : (!(s.g 0).testBit 0) = false := h; simpa using h)⟩
  · exact pl rfl rfl trivial ⟨a1, a2, a3, a4, a5, ch (.inl rfl), by sps, _, rfl, P.1, P.2, nx_same⟩
  · obtain ⟨w1, gt, g0⟩ := P
    cases z : s.zf
    · exact pl rfl rfl trivial ⟨a1, a2, a3, a4, a5, a6, by sps, 13, by show Mode.kern (if s.zf then 16 else 13) = _; rw [z]; rfl, w1, gt z⟩
    · exact pl rfl rfl trivial ⟨a1, a2, a3, a4, a5, a6, by sps, 16, by show Mode.kern (if s.zf then 16 else 13) = _; rw [z]; rfl, by
        show s.g 0 ≤ 256 ∧ d.wire = w ++ (Call.get.io (s.g 0)).filterMap onWire
        rw [g0, w1]; exact ⟨Nat.le_refl _, (List.append_nil w).symm⟩⟩
  · exact pl rfl rfl trivial ⟨a1, a2, a3, a4, a5, ch (.inr rfl), by sps, _, rfl, P.1, P.2, nx_same⟩
  · exact pl rfl rfl trivial ⟨a1, a2, a3, a4, a5, ch (.inl rfl), by sps, _, rfl, P.1, P.2.1, (nx_ne (by decide)).trans P.2.2, nx_same⟩
  · -- the character is fetched
    obtain ⟨w1, gt, g3, g0⟩ := P
    have e' : s.g 3 % 65536 = dataPort := by rw [g3]; rfl
    obtain ⟨c, gc⟩ := Option.isSome_iff_exists.1 gt
    have key : ∀ x, PStep y u p s d x → x = some (.code (nxt 15 { s with g := upd s.g 0 (low (s.g 0) c) }), { d with got := none, wire := d.wire ++ [.inp c] }) := fun x g => by
      rcases g.inv m rfl fet with ⟨_, h, _⟩ | ⟨c', h, e, _⟩ | ⟨h, _⟩ | ⟨_, h⟩
      · rw [e'] at h; cases h
      · rw [gc] at h; cases h; exact e
      · rw [gc] at h; cases h
      · exact absurd e' h
    refine ⟨fun g => by (cases key _ g), ⟨_, .fetch m rfl e' gc⟩, fun s' d' g => ?_, fun s' d' g => by cases key _ g⟩
    cases key _ g
    refine ⟨a1, a2, a3, a4, a5, ch (.inl rfl), by sps, _, rfl, ?_⟩
    have v : upd s.g 0 (low (s.g 0) c) 0 = c.val := by rw [upd_same, g0]; unfold low; omega
    show upd s.g 0 (low (s.g 0) c) 0 ≤ 256 ∧ d.wire ++ [Io.inp c] = w ++ (Call.get.io (upd s.g 0 (low (s.g 0) c) 0)).filterMap onWire
    rw [v, w1]
    have l := c.isLt
    refine ⟨by omega, ?_⟩
    show _ = w ++ [Io.inp c.val].filterMap onWire
    have : onWire (.inp c.val) = some (.inp c.val) := if_pos l
    rw [List.filterMap_cons_some this]; rfl
  · exact rt rfl rfl (fun _ => P.1) P.2 nofun
  · exact pl rfl rfl trivial ⟨a1, a2, a3, a4, a5, ch (.inr rfl), by sps, _, rfl, P, nx_same⟩
  · exact st rfl P.2 fun b hb => ⟨a1, a2, a3, a4, a5, ch (.inl rfl), by sps, _, rfl, P.1, (nx_ne (by decide)).trans P.2, fun h => by
      have h : (upd s.g 0 (low (s.g 0) b) 0).testBit 0 = true := h
      rw [upd_same, low_bit hb.1 (by decide), hb.2.2] at h; exact h⟩
  · exact pl rfl rfl trivial ⟨a1, a2, a3, a4, a5, a6, by sps, _, rfl, P.1, P.2.1, fun h => P.2.2 (by have h : (!(s.g 0).testBit 0) = false := h; simpa using h)⟩
  · cases z : s.zf
    · exact pl rfl rfl trivial ⟨a1, a2, a3, a4, a5, a6, by sps, 21, by show Mode.kern (if s.zf then 27 else 21) = _; rw [z]; rfl, P.1, P.2.2 z⟩
    · exact pl rfl rfl trivial ⟨a1, a2, a3, a4, a5, a6, by sps, 27, by show Mode.kern (if s.zf then 27 else 21) = _; rw [z]; rfl, P.1⟩
  · exact pl rfl rfl trivial ⟨a1, a2, a3, a4, a5, ch (.inr rfl), by sps, _, rfl, P.1, P.2, nx_same⟩
  · exact pl rfl rfl trivial ⟨a1, a2, a3, a4, a5, ch (.inl rfl), by sps, _, rfl, P.1, P.2.1, (nx_ne (by decide)).trans P.2.2, nx_same⟩
  · exact ar rfl (by rw [P.2.2.1, P.2.2.2]; exact .inl ⟨rfl, .inr rfl⟩) ⟨a1, a2, a3, a4, a5, a6, by sps, _, rfl, P.1, P.2.1, P.2.2.1⟩
  · exact pl rfl rfl trivial ⟨a1, a2, a3, a4, a5, ch (.inl rfl), by sps, _, rfl, P.1, P.2.1, (nx_ne (by decide)).trans P.2.2, nx_same⟩
  · exact ar rfl (by rw [P.2.2.1, P.2.2.2]; exact .inl ⟨rfl, .inl rfl⟩) ⟨a1, a2, a3, a4, a5, a6, by sps, _, rfl, P.1, P.2.1⟩
  · exact rt rfl rfl nofun (P.1.trans (List.append_nil w).symm) fun _ => P.2
  · exact pl rfl rfl trivial ⟨a1, a2, a3, a4, a5, a6, by sps, _, rfl, P⟩
  · -- the processor halts, and an interrupt comes
    have e7 : s.g 7 = s0.g 7 := a7 _ m
    have N : Nest u p s := by
      intro i hi
      obtain ⟨o1, o2, _⟩ := o; have o3 := u.own_in
      unfold Lay.on at o1; rw [decide_eq_true_eq] at o1
      have q : u.all.on (below (s.g 7) + 8 * i) = true := by unfold Lay.on below; rw [e7, decide_eq_true_eq]; omega
      exact ⟨q, V.at _ (Lay.on_in q).1 (Lay.on_in q).2⟩
    have key : ∀ x, PStep y u p s d x → ∃ a b c e, x = some (.code (nested 28 s a b c e), d) := fun x g => (g.inv m rfl fet).resolve_right fun n => n N
    have kv : KV = 18446744071562067968 := rfl
    refine ⟨fun g => by (obtain ⟨_, _, _, _, h⟩ := key _ g; cases h), ⟨_, .wait 0 0 0 0 m rfl N⟩, fun s' d' g => ?_, fun s' d' g => by obtain ⟨_, _, _, _, h⟩ := key _ g; cases h⟩
    obtain ⟨a, b, c, e, h⟩ := key _ g
    cases h
    have b0 : below (s.g 7) + 40 ≤ s0.g 7 := by unfold below; rw [e7]; omega
    refine ⟨a1, a2, fun q hq => ?_, a4, a5, fun r h0 h3 h7 => (upd_ne _ _ h7).trans (a6 r h0 h3 h7), fun pc' e => by cases e; show upd s.g 7 (below (s.g 7)) 7 = below (s0.g 7); rw [upd_same, e7], _, rfl, P, ?_⟩
    · show upd (upd (upd (upd (upd s.stk _ a) _ (s.g 7)) _ b) _ c) _ e q = _
      rw [upd_ne _ _ (by omega), upd_ne _ _ (by omega), upd_ne _ _ (by omega), upd_ne _ _ (by omega), upd_ne _ _ (by omega)]; exact a3 q hq
    · show upd (upd (upd (upd (upd s.stk _ a) _ (s.g 7)) _ b) _ c) _ e (upd s.g 7 (below (s.g 7)) 7 + 24) = _
      rw [upd_same, upd_ne _ _ (by omega), upd_ne _ _ (by omega), upd_ne _ _ (by omega), upd_same]; exact e7
  · exact pl rfl rfl trivial ⟨a1, a2, a3, a4, a5, a6, by sps, _, rfl, P⟩
  · -- rsp comes back
    have e7 : s.g 7 = below (s0.g 7) := a7 _ m
    have rd : u.all.on (s.g 7 + 24) = true ∧ s.at p (s.g 7 + 24) .read = true := by
      obtain ⟨o1, o2, _⟩ := o; have o3 := u.own_in
      unfold Lay.on at o1; rw [decide_eq_true_eq] at o1
      have q : u.all.on (s.g 7 + 24) = true := by unfold Lay.on; rw [e7, decide_eq_true_eq]; unfold below; omega
      exact ⟨q, V.at _ (Lay.on_in q).1 (Lay.on_in q).2⟩
    have key : ∀ x, PStep y u p s d x → x = some (.code (nxt 30 { s with g := upd s.g 7 (s.stk (s.g 7 + 24)) }), d) := fun x g => (g.inv m rfl fet).resolve_right fun n => n rd
    refine ⟨fun g => by (cases key _ g), ⟨_, .unwind m rfl rd.1 rd.2⟩, fun s' d' g => ?_, fun s' d' g => by cases key _ g⟩
    cases key _ g
    exact ⟨a1, a2, a3, a4, a5, fun r h0 h3 h7 => (upd_ne _ _ h7).trans (a6 r h0 h3 h7), fun pc' e => by cases e; show upd s.g 7 (s.stk (s.g 7 + 24)) 7 = s0.g 7; rw [upd_same]; exact P.2, _, rfl, P.1⟩
  · exact pl rfl rfl trivial ⟨a1, a2, a3, a4, a5, a6, by sps, _, rfl, P⟩
  · exact P.elim
/-- **What is true after the return** (`Done`), in the form in which the caller of a function needs it: as `Kept` in UserCode.lean, for a caller that uses the kernel's own page tables -/
theorem Done.kept {s0 s : Cpu} (D : Done s0 w k s d) (T : KTab s0.X) (c : s0.cr3 = kcr3) (f : s0.df = false) : UserCode.Kept u p s0 s where
  ip := D.ip
  sp := D.sp
  regs r m := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    exact D.regs r (by omega) (by omega) (by omega)
  stk a h _ := D.stk a h
  df := D.df.trans f
  sees h := by rw [D.X, D.cr3, c]; exact own_sees T h

/-! ### They come back -/
/-- After at most `n` steps the code has returned, on every path, whatever the port does on its own before each step, and nothing bad happens on the way -/
inductive Ends (y : PLay) (u : ULay) (p : Nat) : Nat → Cpu → Uart → Prop
  | mk {n s d} : (∀ d1, Own d d1 → ¬ PStep y u p s d1 none) → (∀ d1, Own d d1 → ∃ x, PStep y u p s d1 (some x)) → (∀ d1 s' d', Own d d1 → PStep y u p s d1 (some (.code s', d')) → Ends y u p n s' d') → Ends y u p (n + 1) s d
/-- how many steps are left, if the port is ready -/
def rank (s : Cpu) : Nat → Nat
  | 0 => 8 | 1 => 7 | 2 => if (s.g 0).testBit 5 then 6 else 9 | 3 => if s.zf then 8 else 5
  | 17 => 10 | 18 => 9 | 19 => if (s.g 0).testBit 0 then 8 else 17 | 20 => if s.zf then 16 else 7
  | 21 => 6 | 22 => 5 | 23 => 4 | 24 => 3 | 25 => 2 | 26 => 1 | 27 => 15 | 28 => 14 | 29 => 13 | 30 => 12 | 31 => 11 | n => if n < 8 then 8 - n else 17 - n
/-- **nobody has to be waited for**: the port is ready for the next character, for `putc`, or something has come in, for `rest` -/
def Call.ready (d : Uart) : Call → Prop | .put _ => d.free = true | .get => True | .rest => d.got.isSome = true
theorem Call.ready.own (h : k.ready d) (o : Own d d') : k.ready d' := by
  cases k with
  | put => exact o.free h
  | get => trivial
  | rest => exact o.got h
/-- the port is ready for `putc` as long as the character hasn't gone out -/
def Free (k : Call) (pc : Nat) (d : Uart) : Prop := (∃ c, k = .put c ∧ 7 ≤ pc) ∨ k.ready d
theorem ends (V : Sees p s0.X s0.h s0.cr3) (o : Roomy u (s0.g 7)) : ∀ n {s d pc}, Busy s0 w k s d → s.mode = .kern pc → Free k pc d → rank s pc ≤ n → Ends y u p n s d := by
  intro n
  induction n with
  | zero =>
    intro s d pc B m F r
    exfalso
    obtain ⟨_, _, _, _, _, _, _, pc', m', P⟩ := B
    rw [m] at m'; cases m'
    unfold Pos at P
    split at P <;> first | exact P | (simp only [rank] at r; first | omega | (split at r <;> omega) | (exact absurd r (by decide)))
  | succ n ih =>
    intro s d pc B m F r
    have V1 : Sees p s.X s.h s.cr3 := by rw [B.X, B.h, B.cr3]; exact V
    refine .mk (fun d1 ow => (io_step V1 o (B.own ow)).1) (fun d1 ow => (io_step V1 o (B.own ow)).2.1) fun d1 s' d' ow g => ?_
    have B1 := B.own ow
    obtain ⟨nf, ex, co, _⟩ := io_step (y := y) V1 o B1
    have B2 := co _ _ g
    have F1 : Free k pc d1 := F.imp id (·.own ow)
    have fet : ∀ b, b < 16 → s.at p (y.loc pc + b) .exec = true := Classical.byContradiction fun h => nf (.blind m h)
    -- an instruction that has nothing to do with the port
    have pl : ∀ {i s1 pc2}, pcode[pc]? = some i → plain pc s i = some s1 → (match i with | .inb | .outb | .ret | .wait | .unwind => False | _ => True) → s1.mode = .kern pc2 → Free k pc2 d1 → rank s1 pc2 ≤ n → Ends y u p n s' d' := fun {i s1 pc2} c e t e2 f2 r2 => by
      have key : some (At.code s', d') = some (.code s1, d1) := by
        have := g.inv m c fet
        cases i <;> first | exact this.trans (by rw [e]; rfl) | cases t
      cases key; exact ih B2 e2 f2 r2
    obtain ⟨_, _, _, _, _, _, a7, pc', m', P⟩ := B1
    rw [m] at m'; cases m'
    have fr : ∀ {c}, k = .put c → pc < 7 → d1.free = true := fun e l => by
      subst e
      rcases F1 with ⟨_, _, h⟩ | h
      · omega
      · exact h
    have rs : k = .rest → d1.got.isSome = true := fun e => by
      subst e
      rcases F1 with ⟨_, h, _⟩ | h
      · cases h
      · exact h
    unfold Pos at P
    split at P
    · exact pl rfl rfl trivial rfl (.inr (fr rfl (by decide))) (by simp only [rank] at r ⊢; omega)
    · have f := fr rfl (by decide)
      rcases g.inv m rfl fet with ⟨b, _, h, e⟩ | ⟨_, _, _, h⟩ | ⟨_, h⟩ | ⟨h, _⟩
      · cases e
        refine ih B2 rfl (.inr f) ?_
        have e : (upd s.g 0 (low (s.g 0) b) 0).testBit 5 = true := by rw [upd_same, low_bit h.1 (by decide), h.2.1]; exact f
        show (if (upd s.g 0 (low (s.g 0) b) 0).testBit 5 = true then 6 else 9) ≤ n
        rw [if_pos e]; simp only [rank] at r; omega
      · rw [P.2] at h; cases h
      · rw [P.2] at h; cases h
      · rw [P.2] at h; exact absurd rfl h
    · refine pl rfl rfl trivial rfl (.inr (fr rfl (by decide))) ?_
      show (if (!(s.g 0).testBit 5) = true then 8 else 5) ≤ n
      simp only [rank] at r
      cases h : (s.g 0).testBit 5 <;> simp [h] at r ⊢ <;> omega
    · have f := fr rfl (by decide)
      simp only [rank] at r
      cases z : s.zf <;> simp [z] at r
      · exact pl (pc2 := 4) rfl rfl trivial (by show Mode.kern (if s.zf then 1 else 4) = _; rw [z]; rfl) (.inr f) (by show 8 - 4 ≤ n; omega)
      · exact pl (pc2 := 1) rfl rfl trivial (by show Mode.kern (if s.zf then 1 else 4) = _; rw [z]; rfl) (.inr f) (by show 7 ≤ n; omega)
    · exact pl rfl rfl trivial rfl (.inr (fr rfl (by decide))) (by have r : 8 - 4 ≤ n + 1 := r; show 8 - 5 ≤ n; omega)
    · exact pl rfl rfl trivial rfl (.inr (fr rfl (by decide))) (by have r : 8 - 5 ≤ n + 1 := r; show 8 - 6 ≤ n; omega)
    · have e' : s.g 3 % 65536 = dataPort := by rw [P.2.2.2]; rfl
      rcases g.inv m rfl fet with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩
      · cases h; exact ih B2 rfl (.inl ⟨_, rfl, Nat.le_refl _⟩) (by have r : 8 - 6 ≤ n + 1 := r; show 8 - 7 ≤ n; omega)
      · rw [P.2.1] at h; cases h
      · exact absurd e' h.other.1
      · exact absurd e' h
    · exfalso; have h := g.inv m rfl fet
      rcases h with h | h
      · cases h
      · exact nf (.noret m rfl h)
    · exact pl rfl rfl trivial rfl (.inr trivial) (by have r : 17 - 8 ≤ n + 1 := r; show 17 - 9 ≤ n; omega)
    · rcases g.inv m rfl fet with ⟨b, _, h, e⟩ | ⟨_, _, _, h⟩ | ⟨_, h⟩ | ⟨h, _⟩
      · cases e; exact ih B2 rfl (.inr trivial) (by have r : 17 - 9 ≤ n + 1 := r; show 17 - 10 ≤ n; omega)
      · rw [P.2] at h; cases h
      · rw [P.2] at h; cases h
      · rw [P.2] at h; exact absurd rfl h
    · exact pl rfl rfl trivial rfl (.inr trivial) (by have r : 17 - 10 ≤ n + 1 := r; show 17 - 11 ≤ n; omega)
    · exact pl rfl rfl trivial rfl (.inr trivial) (by have r : 17 - 11 ≤ n + 1 := r; show 17 - 12 ≤ n; omega)
    · have r : 17 - 12 ≤ n + 1 := r
      cases z : s.zf
      · exact pl (pc2 := 13) rfl rfl trivial (by show Mode.kern (if s.zf then 16 else 13) = _; rw [z]; rfl) (.inr trivial) (by show 17 - 13 ≤ n; omega)
      · exact pl (pc2 := 16) rfl rfl trivial (by show Mode.kern (if s.zf then 16 else 13) = _; rw [z]; rfl) (.inr trivial) (by show 17 - 16 ≤ n; omega)
    · exact pl rfl rfl trivial rfl (.inr trivial) (by have r : 17 - 13 ≤ n + 1 := r; show 17 - 14 ≤ n; omega)
    · exact pl rfl rfl trivial rfl (.inr trivial) (by have r : 17 - 14 ≤ n + 1 := r; show 17 - 15 ≤ n; omega)
    · have e' : s.g 3 % 65536 = dataPort := by rw [P.2.2.1]; rfl
      rcases g.inv m rfl fet with ⟨_, h, _⟩ | ⟨c', h, e, _⟩ | ⟨h, _⟩ | ⟨_, h⟩
      · rw [e'] at h; cases h
      · cases e; exact ih B2 rfl (.inr trivial) (by have r : 17 - 15 ≤ n + 1 := r; show 17 - 16 ≤ n; omega)
      · have := P.2.1; rw [h] at this; cases this
      · exact absurd e' h
    · exfalso; have h := g.inv m rfl fet
      rcases h with h | h
      · cases h
      · exact nf (.noret m rfl h)
    · exact pl rfl rfl trivial rfl (.inr (rs rfl)) (by have r : 10 ≤ n + 1 := r; show 9 ≤ n; omega)
    · have f := rs rfl
      rcases g.inv m rfl fet with ⟨b, _, h, e⟩ | ⟨_, _, _, h⟩ | ⟨_, h⟩ | ⟨h, _⟩
      · cases e
        refine ih B2 rfl (.inr f) ?_
        have e : (upd s.g 0 (low (s.g 0) b) 0).testBit 0 = true := by rw [upd_same, low_bit h.1 (by decide), h.2.2]; exact f
        show (if (upd s.g 0 (low (s.g 0) b) 0).testBit 0 = true then 8 else 17) ≤ n
        rw [if_pos e]; have r : 9 ≤ n + 1 := r; omega
      · rw [P.2] at h; cases h
      · rw [P.2] at h; cases h
      · rw [P.2] at h; exact absurd rfl h
    · refine pl rfl rfl trivial rfl (.inr (rs rfl)) ?_
      show (if (!(s.g 0).testBit 0) = true then 16 else 7) ≤ n
      simp only [rank] at r
      cases h : (s.g 0).testBit 0 <;> simp [h] at r ⊢ <;> omega
    · have f := rs rfl
      simp only [rank] at r
      cases z : s.zf <;> simp [z] at r
      · exact pl (pc2 := 21) rfl rfl trivial (by show Mode.kern (if s.zf then 27 else 21) = _; rw [z]; rfl) (.inr f) (by show 6 ≤ n; omega)
      · exact pl (pc2 := 27) rfl rfl trivial (by show Mode.kern (if s.zf then 27 else 21) = _; rw [z]; rfl) (.inr f) (by show 15 ≤ n; omega)
    · exact pl rfl rfl trivial rfl (.inr (rs rfl)) (by have r : 6 ≤ n + 1 := r; show 5 ≤ n; omega)
    · exact pl rfl rfl trivial rfl (.inr (rs rfl)) (by have r : 5 ≤ n + 1 := r; show 4 ≤ n; omega)
    · have e' : Arms (s.g 3 % 65536) (s.g 0 % 256) := by rw [P.2.2.1, P.2.2.2]; exact .inl ⟨rfl, .inr rfl⟩
      rcases g.inv m rfl fet with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨h, _⟩
      · exact absurd h e'.other.1
      · exact absurd h e'.other.1
      · cases h; exact ih B2 rfl (.inr (rs rfl)) (by have r : 4 ≤ n + 1 := r; show 3 ≤ n; omega)
      · exact absurd e' h
    · exact pl rfl rfl trivial rfl (.inr (rs rfl)) (by have r : 3 ≤ n + 1 := r; show 2 ≤ n; omega)
    · have e' : Arms (s.g 3 % 65536) (s.g 0 % 256) := by rw [P.2.2.1, P.2.2.2]; exact .inl ⟨rfl, .inl rfl⟩
      rcases g.inv m rfl fet with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨h, _⟩
      · exact absurd h e'.other.1
      · exact absurd h e'.other.1
      · cases h; exact ih B2 rfl (.inr (rs rfl)) (by have r : 2 ≤ n + 1 := r; show 1 ≤ n; omega)
      · exact absurd e' h
    · exfalso; have h := g.inv m rfl fet
      rcases h with h | h
      · cases h
      · exact nf (.noret m rfl h)
    · exact pl rfl rfl trivial rfl (.inr (rs rfl)) (by have r : 15 ≤ n + 1 := r; show 14 ≤ n; omega)
    · rcases g.inv m rfl fet with ⟨_, _, _, _, h⟩ | h
      · cases h; exact ih B2 rfl (.inr (rs rfl)) (by have r : 14 ≤ n + 1 := r; show 13 ≤ n; omega)
      · exact absurd (.nostack m rfl h) nf
    · exact pl rfl rfl trivial rfl (.inr (rs rfl)) (by have r : 13 ≤ n + 1 := r; show 12 ≤ n; omega)
    · rcases g.inv m rfl fet with h | h
      · cases h; exact ih B2 rfl (.inr (rs rfl)) (by have r : 12 ≤ n + 1 := r; show 11 ≤ n; omega)
      · exact absurd (.nosaved m rfl h) nf
    · exact pl rfl rfl trivial rfl (.inr (rs rfl)) (by have r : 11 ≤ n + 1 := r; show 10 ≤ n; omega)
    · exact P.elim
/-- **The code comes to its end**: wherever it is, after at most seventeen more instructions, if nobody has to be waited for (`Call.ready`): `getc` always does, `putc` if the port is ready for the next character, and `rest` if something has come in.  Until then `putc` asks again and again, and `rest` halts, as `io_step` and `rest_halts` say -/
theorem io_ends (V : Sees p s0.X s0.h s0.cr3) (o : Roomy u (s0.g 7)) (B : Busy s0 w k s d) (f : k.ready d) : Ends y u p 17 s d := by
  obtain ⟨pc, m, _⟩ := B.pos
  refine ends V o 17 B m (.inr f) ?_
  unfold rank; split <;> first | decide | (split <;> first | decide | omega)
/-- After at most `n` steps the processor halts, or the code has returned, on every path, whatever the port does -/
inductive Halts (y : PLay) (u : ULay) (p : Nat) : Nat → Cpu → Uart → Prop
  | here {n s d pc} : s.mode = .kern pc → pcode[pc]? = some .wait → Halts y u p n s d
  | step {n s d} : (∀ d1 s' d', Own d d1 → PStep y u p s d1 (some (.code s', d')) → Halts y u p n s' d') → Halts y u p (n + 1) s d
/-- how many steps are left -/
def toHalt (pc : Nat) : Nat := if pc < 27 then 27 - pc else if pc = 27 then 1 else if pc = 28 then 0 else 42 - pc
/-- **While `rest` waits, the processor halts again and again**: wherever it is, at most thirteen more instructions are executed before it halts, or `rest` returns.  So it doesn't ask the port any more than once for each interrupt -/
theorem rest_halts (V : Sees p s0.X s0.h s0.cr3) (o : Roomy u (s0.g 7)) (B : Busy s0 w .rest s d) : Halts y u p 13 s d := by
  have key : ∀ n {s d pc}, Busy s0 w .rest s d → s.mode = .kern pc → 17 ≤ pc → toHalt pc ≤ n → Halts y u p n s d := by
    intro n
    induction n with
    | zero =>
      intro s d pc B m l r
      obtain ⟨_, _, _, _, _, _, _, pc', m', P⟩ := B
      rw [m] at m'; cases m'
      have : pc < 32 := by
        rcases Nat.lt_or_ge pc 32 with h | h
        · exact h
        · unfold Pos at P; split at P <;> first | omega | exact P.elim
      unfold toHalt at r
      obtain rfl : pc = 28 := by split at r <;> (try split at r) <;> (try split at r) <;> omega
      exact .here m rfl
    | succ n ih =>
      intro s d pc B m l r
      have V1 : Sees p s.X s.h s.cr3 := by rw [B.X, B.h, B.cr3]; exact V
      by_cases q : pc = 28
      · subst q; exact .here m rfl
      refine .step fun d1 s' d' ow g => ?_
      have B1 := B.own ow
      obtain ⟨nf, ex, co, _⟩ := io_step (y := y) V1 o B1
      have B2 := co _ _ g
      have fet : ∀ b, b < 16 → s.at p (y.loc pc + b) .exec = true := Classical.byContradiction fun h => nf (.blind m h)
      obtain ⟨_, _, _, _, _, _, _, pc', m', P⟩ := B1
      rw [m] at m'; cases m'
      have done : ∀ {pc2}, s'.mode = .kern pc2 → 17 ≤ pc2 → toHalt pc2 + 1 ≤ toHalt pc → Halts y u p n s' d' := fun {pc2} e2 l2 r2 => ih B2 e2 l2 (by omega)
      have pl : ∀ {i s1 pc2}, pcode[pc]? = some i → plain pc s i = some s1 → (match i with | .inb | .outb | .ret | .wait | .unwind => False | _ => True) → s1.mode = .kern pc2 → 17 ≤ pc2 → toHalt pc2 + 1 ≤ toHalt pc → Halts y u p n s' d' := fun {i s1 pc2} c e t e2 l2 r2 => by
        have key : some (At.code s', d') = some (.code s1, d1) := by
          have := g.inv m c fet
          cases i <;> first | exact this.trans (by rw [e]; rfl) | cases t
        cases key; exact done e2 l2 r2
      generalize ek : Call.rest = k at P
      unfold Pos at P
      split at P <;> first | exact P.elim | (cases ek; done) | (exact absurd l (by decide)) | (exact absurd rfl q) | (exact pl rfl rfl trivial rfl (by decide) (by decide)) | skip
      · rcases g.inv m rfl fet with ⟨b, _, h, e⟩ | ⟨_, _, _, h⟩ | ⟨_, h⟩ | ⟨h, _⟩
        · cases e; exact done rfl (by decide) (by decide)
        · rw [P.2] at h; cases h
        · rw [P.2] at h; cases h
        · rw [P.2] at h; exact absurd rfl h
      · cases z : s.zf
        · exact pl (pc2 := 21) rfl rfl trivial (by show Mode.kern (if s.zf then 27 else 21) = _; rw [z]; rfl) (by decide) (by decide)
        · exact pl (pc2 := 27) rfl rfl trivial (by show Mode.kern (if s.zf then 27 else 21) = _; rw [z]; rfl) (by decide) (by decide)
      all_goals
        have h := g.inv m rfl fet
        dsimp only at h
        first
          | (rcases h with ⟨h, _⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨h, _⟩
             · cases h; exact done rfl (by decide) (by decide)
             · rw [P.2.2.1] at h; cases h
             · cases h; exact done rfl (by decide) (by decide)
             · exact absurd (by rw [P.2.2.1, P.2.2.2]; exact .inl ⟨rfl, by decide⟩) h)
          | (rcases h with h | h
             · cases h <;> exact done rfl (by decide) (by decide)
             · first | exact absurd (.noret m rfl h) nf | exact absurd (.nosaved m rfl h) nf)
  obtain ⟨pc, m, P⟩ := B.pos
  refine key 13 B m ?_ ?_ <;> generalize ek : Call.rest = k at P <;> unfold Pos at P <;> split at P <;> first | exact P.elim | (cases ek; done) | decide
/-- the code runs, any number of steps, and the port does what it likes in between -/
inductive Path (y : PLay) (u : ULay) (p : Nat) (s : Cpu) (d : Uart) : Cpu → Uart → Prop
  | nil : Path y u p s d s d
  | own {s1 d1 d2} : Path y u p s d s1 d1 → Own d1 d2 → Path y u p s d s1 d2
  | go {s1 d1 s2 d2} : Path y u p s d s1 d1 → PStep y u p s1 d1 (some (.code s2, d2)) → Path y u p s d s2 d2
/-- what is true in `getc` if a character was there at the call -/
def Sure (s : Cpu) (d : Uart) : Nat → Prop
  | 8 | 9 => d.got.isSome = true
  | 10 => (s.g 0).testBit 0 = true
  | 11 | 12 => s.zf = false
  | 16 => s.g 0 < 256
  | _ => True
theorem Sure.own {pc} (h : Sure s d pc) (o : Own d d') : Sure s d' pc := by
  unfold Sure at h ⊢
  split at h <;> first | exact o.got h | exact h
theorem sure_step {pc} (V : Sees p s.X s.h s.cr3) (o : Roomy u (s0.g 7)) (B : Busy s0 w .get s d) (m : s.mode = .kern pc) (H : Sure s d pc) :
    (∀ s2 d2, PStep y u p s d (some (.code s2, d2)) → ∃ pc2, s2.mode = .kern pc2 ∧ Sure s2 d2 pc2) ∧ ∀ s2 d2, PStep y u p s d (some (.back s2, d2)) → s2.g 0 < 256 := by
  have nf := (io_step (y := y) V o B).1
  have fet : ∀ b, b < 16 → s.at p (y.loc pc + b) .exec = true := Classical.byContradiction fun h => nf (.blind m h)
  have pl : ∀ {i s1 pc2}, pcode[pc]? = some i → plain pc s i = some s1 → (match i with | .inb | .outb | .ret | .wait | .unwind => False | _ => True) → s1.mode = .kern pc2 → Sure s1 d pc2 →
      (∀ s2 d2, PStep y u p s d (some (.code s2, d2)) → ∃ pc2, s2.mode = .kern pc2 ∧ Sure s2 d2 pc2) ∧ ∀ s2 d2, PStep y u p s d (some (.back s2, d2)) → s2.g 0 < 256 := fun {i s1 pc2} c e t e2 S2 => by
    have key : ∀ x, PStep y u p s d x → x = some (.code s1, d) := fun x g => by
      have := g.inv m c fet
      cases i <;> first | exact this.trans (by rw [e]; rfl) | cases t
    exact ⟨fun s2 d2 g => by (cases key _ g); exact ⟨pc2, e2, S2⟩, fun s2 d2 g => by cases key _ g⟩
  obtain ⟨_, _, _, _, _, _, a7, pc', m', P⟩ := B
  rw [m] at m'; cases m'
  generalize ek : Call.get = k at P
  unfold Pos at P
  split at P <;> first | exact P.elim | (cases ek; done) | skip
  · exact pl rfl rfl trivial rfl (show Sure _ _ 9 from H)
  · have key : ∀ x, PStep y u p s d x → ∃ b, Says d b ∧ x = some (.code (nxt 9 { s with g := upd s.g 0 (low (s.g 0) b) }), d) := fun x g => by
      rcases g.inv m rfl fet with ⟨b, _, h, e⟩ | ⟨_, _, _, h⟩ | ⟨_, h⟩ | ⟨h, _⟩
      · exact ⟨b, h, e⟩
      · rw [P.2] at h; cases h
      · rw [P.2] at h; cases h
      · rw [P.2] at h; exact absurd rfl h
    refine ⟨fun s2 d2 g => ?_, fun s2 d2 g => by (obtain ⟨_, _, h⟩ := key _ g); cases h⟩
    obtain ⟨b, hb, e⟩ := key _ g
    cases e
    refine ⟨10, rfl, ?_⟩
    show (upd s.g 0 (low (s.g 0) b) 0).testBit 0 = true
    rw [upd_same, low_bit hb.1 (by decide), hb.2.2]; exact H
  · refine pl rfl rfl trivial rfl (pc2 := 11) ?_
    show (!(s.g 0).testBit 0) = false
    rw [show (s.g 0).testBit 0 = true from H]; rfl
  · exact pl rfl rfl trivial rfl (show Sure _ _ 12 from H)
  · have z : s.zf = false := H
    exact pl (pc2 := 13) rfl rfl trivial (by show Mode.kern (if s.zf then 16 else 13) = _; rw [z]; rfl) trivial
  · exact pl rfl rfl trivial rfl (show Sure _ _ 14 from trivial)
  · exact pl rfl rfl trivial rfl (show Sure _ _ 15 from trivial)
  · have e' : s.g 3 % 65536 = dataPort := by rw [P.2.2.1]; rfl
    have key : ∀ x, PStep y u p s d x → ∃ c : Fin 256, ∃ d2, x = some (.code (nxt 15 { s with g := upd s.g 0 (low (s.g 0) c) }), d2) := fun x g => by
      rcases g.inv m rfl fet with ⟨_, h, _⟩ | ⟨c', h, e, _⟩ | ⟨h, _⟩ | ⟨_, h⟩
      · rw [e'] at h; cases h
      · exact ⟨c', _, e⟩
      · have := P.2.1; rw [h] at this; cases this
      · exact absurd e' h
    refine ⟨fun s2 d2 g => ?_, fun s2 d2 g => by (obtain ⟨_, _, h⟩ := key _ g); cases h⟩
    obtain ⟨c, _, e⟩ := key _ g
    cases e
    refine ⟨16, rfl, ?_⟩
    show upd s.g 0 (low (s.g 0) c) 0 < 256
    rw [upd_same, P.2.2.2]; have := c.isLt; unfold low; omega
  · have key : ∀ x, PStep y u p s d x → x = some (.back { s with ip := s.stk (s.g 7), g := upd s.g 7 (s.g 7 + 8) }, d) := fun x g => (g.inv m rfl fet).resolve_right fun n => nf (.noret m rfl n)
    exact ⟨fun s2 d2 g => by (cases key _ g), fun s2 d2 g => by (cases key _ g); exact H⟩
/-- **`getc` answers 256 only if nothing was there when it was called**: if a character has come in before the call, the answer is a character.  (Without this the other theorems would allow that it always answers 256) -/
theorem get_sure {s1 : Cpu} {d1 : Uart} (V : Sees p s0.X s0.h s0.cr3) (o : Roomy u (s0.g 7)) (m : s0.mode = .kern Call.get.start) (h : d.got.isSome = true) (P : Path y u p s0 d s d') (g : PStep y u p s d' (some (.back s1, d1))) : s1.g 0 < 256 := by
  have see : ∀ {s d'}, Busy s0 d.wire .get s d' → Sees p s.X s.h s.cr3 := fun B => by rw [B.X, B.h, B.cr3]; exact V
  have key : Busy s0 d.wire .get s d' ∧ ∃ pc, s.mode = .kern pc ∧ Sure s d' pc := by
    clear g
    induction P with
    | nil => exact ⟨.start (k := .get) m, _, m, h⟩
    | own _ ow ih => obtain ⟨B, pc, m, H⟩ := ih; exact ⟨B.own ow, pc, m, H.own ow⟩
    | go _ g ih =>
      obtain ⟨B, pc, m, H⟩ := ih
      exact ⟨(io_step (see B) o B).2.2.1 _ _ g, (sure_step (see B) o B m H).1 _ _ g⟩
  obtain ⟨B, pc, m, H⟩ := key
  exact (sure_step (see B) o B m H).2 _ _ g
end

/-- `rest` never says anything: nothing goes over the wire, and nobody loses a character -/
theorem Done.silent {u : ULay} {s0 s : Cpu} {w : List Io} {d : Uart} (D : Done s0 w .rest s d) : d.wire = w ∧ d.got.isSome = true := ⟨D.wire.trans (List.append_nil w), D.woke rfl⟩

/-! ## Part 6. Examples -/
/-- **Why `putc` has to look first**: if it went right to the instruction `out`, a character could be lost -/
example (y : PLay) (u : ULay) (p : Nat) (s : Cpu) (m : s.mode = .kern 6) (e : s.g 3 = dataPort) : PStep y u p s ⟨false, none, []⟩ none := .busy m rfl (by rw [e]; rfl) rfl
/-- ... and why `getc` has to -/
example (y : PLay) (u : ULay) (p : Nat) (s : Cpu) (m : s.mode = .kern 15) (e : s.g 3 = dataPort) : PStep y u p s ⟨true, none, []⟩ none := .early m rfl (by rw [e]; rfl) rfl
/-- a place for the code -/
def play0 : PLay := ⟨fun pc => KV + 1576960 + 16 * (pc % 100), fun pc => by have kv : KV = 18446744071562067968 := rfl; omega⟩
/-- the hypotheses of the theorems can be met: a call from the stack of `ulay0` -/
example (h : Heap Val) (k : Call) (c : Nat) (d : Uart) : ∃ s0, s0.mode = .kern k.start ∧ s0.g 5 = c ∧ Sees 0 s0.X s0.h s0.cr3 ∧ Roomy ulay0 (s0.g 7) ∧ Busy s0 d.wire k s0 d :=
  ⟨⟨X2, h, fun i => if i = 7 then KV + 2162688 + 65536 else c, 0, 0, false, false, kcr3, fun _ => 0, .kern k.start⟩, rfl, rfl, own_sees tab2 h, ⟨(by decide +kernel : ulay0.all.on (KV + 2162688 + 65536) = true), (by decide +kernel : ulay0.lo + 48 ≤ KV + 2162688 + 65536), (by decide +kernel : KV + 2162688 + 65536 ≤ ulay0.hi)⟩, .start rfl⟩
#print axioms io_step
#print axioms Done.kept
#print axioms io_ends
#print axioms rest_halts
#print axioms get_sure
end MIR.Calls.Paging.Process.Trap.Entry.Port
