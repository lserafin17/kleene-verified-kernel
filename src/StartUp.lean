-- SPDX-License-Identifier: Apache-2.0
/-
  The kernel's start-up code in long mode, and the tables that the processor uses for interrupts, as bytes of the kernel's memory.

  In `OneCpu.lean` an interrupt leads to an address that a parameter of the model says, on a stack that another parameter says.  A real processor finds both in memory: the entry of the interrupt descriptor table, the descriptors in the global descriptor table that it names, and the stack in the task state segment.
  The machine here (`Full`, `Step`) has the registers GDTR, IDTR and TR, reads these tables through the page tables at each interrupt, and looks at the descriptors of the selectors that `iretq` loads.  IDTR can change while the kernel runs: it loads another interrupt table when it halts to wait.  It has the instructions that a kernel needs to set all that up, and the two interrupt controllers (8259), so that it is known which interrupts can come.
  Everything else is the machine of `Decode.lean`, which executes the bytes in its memory.

    Part 1  the instructions that only start-up code uses, and their bytes
    Part 2  the machine
    Part 3  tables in memory; with them this machine does what `Decode.Step` does (`step_same`, `step_there`)
    Part 4  the start-up code (`boot`) and its data
    Part 5  it does what it should (`boots`)

  Trusted: Parts 1 and 2, on top of `Decode.lean` and `OneCpu.lean`.  Not covered: non-maskable interrupts, machine checks, the local and the I/O APIC (which stay as they are after a reset, so that they only hand on what the 8259 sends), that the processor may remember translations (`TlbBytes.lean` adds that), and what comes before the first instruction in long mode (`Early.lean`).
-/
import Decode
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option autoImplicit false
set_option maxRecDepth 100000
set_option linter.deprecated false
namespace StartUp
open MIR.Calls.Paging MIR.Calls.Paging.Process
open MIR.Calls.Paging.Process.Trap.Entry (Event idt hasErr legal kcr3 ucs uss)
open MIR.Calls.Paging.Process.Trap.Entry.UserCode (ULay)
open MIR.Calls.Paging.Process.Trap.Entry.Port (Own)
open Machine (Word Reg Flags Addr rdN wrN may)
open OneCpu (W Proc XOp Act Go Free tabs wd Table)
open Decode (Bytes decode fetch num operand reg bytes Has le right Mono tableAt)

/-! ## Part 1. The instructions -/
/-- **What only start-up code uses**: GDTR from ten bytes in memory (`lidt` is in `Decode.lean`, since the running kernel uses it too); TR from a register; a segment register (`k`: 0 es, 2 ss, 3 ds, 4 fs, 5 gs) from a register; al to a port whose number is in the instruction -/
inductive Sys | lgdt (a : Addr) | ltr (r : Reg) | seg (k : Nat) (r : Reg) | out (p : Nat)
  deriving DecidableEq
/-- their bytes, without prefixes; `a` is the address of the instruction.  For all other bytes there is no answer -/
def decodeSys (B : Bytes) (a : Word) : Option (Sys × Nat) :=
  (B 0).bind fun c =>
  if c = 0xe6 then (B 1).bind fun p => some (.out p, 2)
  else if c = 0x8e then (B 1).bind fun m => if m / 64 = 3 ∧ m / 8 % 8 ∈ [0, 2, 3, 4, 5] then some (.seg (m / 8 % 8) (reg (m % 8)), 2) else none
  else if c = 0x0f then (B 1).bind fun d => (B 2).bind fun m =>
    if d = 0 then (if m / 64 = 3 ∧ m / 8 % 8 = 3 then some (.ltr (reg (m % 8)), 3) else none)
    else if d = 1 ∧ m / 64 ≠ 3 then (operand B 2 0 0 m).bind fun e =>
      if m / 8 % 8 = 2 then some (.lgdt (e.1.to (a + W (2 + e.2))), 2 + e.2) else none
    else none
  else none
theorem mono_sys (a : Word) : Mono fun B => decodeSys B a := by
  unfold decodeSys
  refine .bind (.at _) fun c => ?_
  mono
/-- no bytes have a meaning for both decoders -/
theorem decode_sys {B : Bytes} {a : Word} {r} (h : decode B a = some r) : decodeSys B a = none := by
  cases e : decodeSys B a with
  | none => rfl
  | some s =>
    exfalso
    unfold decodeSys at e
    obtain ⟨c, c0, e⟩ := Option.bind_eq_some_iff.1 e
    unfold decode at h
    rw [c0] at h
    simp only [Option.bind_some] at h
    by_cases h1 : c = 0xe6
    · subst h1
      simp [c0, Decode.hasRM, Decode.plain] at h
    rw [if_neg h1] at e
    by_cases h2 : c = 0x8e
    · subst h2
      simp [c0, Decode.hasRM, Decode.plain] at h
    rw [if_neg h2] at e
    by_cases h3 : c = 0x0f
    · subst h3
      rw [if_pos rfl] at e
      obtain ⟨d, d1, e⟩ := Option.bind_eq_some_iff.1 e
      obtain ⟨m, m1, e⟩ := Option.bind_eq_some_iff.1 e
      by_cases h4 : d = 0
      · subst h4
        simp [c0, d1, Decode.hasRM, Decode.plain] at h
      rw [if_neg h4] at e
      by_cases h5 : d = 1
      · subst h5
        by_cases h6 : m / 64 = 3
        · rw [if_neg (fun h => h.2 h6)] at e; cases e
        rw [if_pos ⟨rfl, h6⟩] at e
        obtain ⟨o, o1, e⟩ := Option.bind_eq_some_iff.1 e
        by_cases h7 : m / 8 % 8 = 2
        · simp [c0, d1, m1, Decode.hasRM, o1] at h
          unfold Decode.withRM at h
          rw [if_neg (by decide)] at h
          cases q : o.1 <;> rw [q] at h <;> dsimp only at h
          · simp at h
          · simp [h7] at h
        · rw [if_neg h7] at e; cases e
      · rw [if_neg (fun h => h5 h.1)] at e; cases e
    · rw [if_neg h3] at e; cases e

/-! ## Part 2. The machine -/
/-- **An interrupt controller**: `next` is the number of the control word that it waits for (2, 3, 4), or 0 if it works; `base`: the vector of its first line; `mask`: bit i is 1 if line i is switched off -/
structure Pic where
  next : Nat
  base : Nat
  mask : Nat
  deriving DecidableEq
/-- a byte for its first port.  Only the beginning of the set-up is covered: edge triggered, two controllers, a fourth control word -/
def Pic.cmd (c : Pic) (v : Nat) : Option Pic := if v = 0x11 then some ⟨2, c.base, 0⟩ else none
/-- ... and for its second port: the vector, the line that connects the two controllers (`wire`), the mode (8086, and no acknowledgement needed), and afterwards the mask -/
def Pic.data (c : Pic) (wire v : Nat) : Option Pic := match c.next with
  | 0 => some { c with mask := v }
  | 2 => some { c with next := 3, base := v / 8 * 8 }
  | 3 => if v = wire then some { c with next := 4 } else none
  | 4 => if v = 3 then some { c with next := 0 } else none
  | _ => none
/-- **The state**: that of `OneCpu.lean`, with IDTR; what lgdt and ltr have loaded; and the two interrupt controllers -/
structure Full where
  p : Proc
  gdt : Table
  tss : Table
  pic1 : Pic
  pic2 : Pic
/-- the 64 bits at an address, if the page tables let the kernel read them -/
def quad (s : Proc) (a : Word) : Option Nat := if may (fun x => s.at x .read) 8 a then some (rdN s.st.mem 8 a) else none

/-! ### Interrupts -/
/-- the descriptor of a selector in the global table -/
def Full.desc (x : Full) (sel : Nat) : Option Nat := if 8 ≤ sel ∧ sel / 4 % 2 = 0 ∧ sel / 8 * 8 + 7 ≤ x.gdt.limit then quad x.p (x.gdt.base + W (sel / 8 * 8)) else none
/-- a segment with these rights: present, for programs or for the kernel (both, and the kind, are in `acc`; it has been used before, so that the processor doesn't write to the table), and `flags`: 10 is code with 64 bits, 12 data.  Others aren't covered -/
def isSeg (d acc flags : Nat) : Bool := decide (d / 2 ^ 40 % 256 = acc) && decide (d / 2 ^ 52 % 16 = flags)
/-- **Where an entry of the interrupt descriptor table leads**, and who may use it with `int`: an interrupt gate (so that no other interrupt comes) that is present, with no stack of its own, to a code segment of the kernel -/
def gateOf (code : Nat → Bool) (a b : Nat) : Option (Word × Nat) :=
  if a / 2 ^ 40 % 32 = 14 ∧ a / 2 ^ 47 % 2 = 1 ∧ a / 2 ^ 32 % 8 = 0 ∧ code (a / 2 ^ 16 % 2 ^ 16) = true then some (W (a % 2 ^ 16 + a / 2 ^ 48 * 2 ^ 16 + b % 2 ^ 32 * 2 ^ 32), a / 2 ^ 45 % 4) else none
def Full.code0 (x : Full) (sel : Nat) : Bool := match x.desc sel with | some d => decide (sel % 8 = 0) && isSeg d 0x9b 10 | none => false
def Full.gate (x : Full) (v : Nat) : Option (Word × Nat) :=
  if 16 * v + 15 ≤ x.p.idtr.limit then (quad x.p (x.p.idtr.base + W (16 * v))).bind fun a => (quad x.p (x.p.idtr.base + W (16 * v + 8))).bind fun b => gateOf x.code0 a b else none
/-- the stack for interrupts, from the task state segment; the processor makes it a multiple of 16 -/
def Full.top (x : Full) : Option Nat := if 11 ≤ x.tss.limit then (quad x.p (x.tss.base + W 4)).map fun t => t / 16 * 16 else none
/-- the vector of an event, and whether there is an error code; `int` with an entry that programs may not use is exception 13 -/
def Full.vec (x : Full) : Event → Option (Nat × Bool)
  | .int n => (x.gate n).map fun g => if g.2 = 3 then (n, false) else (13, true)
  | .exc v => some (v, hasErr v)
  | .irq v => some (v, false)
/-- **The processor enters the kernel** at `loc`, on the stack that ends at `t`; `b`: there is an error code -/
def push (s : Proc) (t : Nat) (loc : Word) (b : Bool) (f cs ss err : Word) : Proc :=
  let k := wrN (wrN (wrN (wrN (wrN s.st.mem 8 (W (t - 8)) ss.toNat) 8 (W (t - 16)) (s.st.g 7).toNat) 8 (W (t - 24)) f.toNat) 8 (W (t - 32)) cs.toNat) 8 (W (t - 40)) s.ip.toNat
  { s with
    st := ⟨fun r => if r = 7 then (if b then W (t - 48) else W (t - 40)) else s.st.g r, ⟨f.toNat.testBit 6, f.toNat.testBit 0, f.toNat.testBit 7, f.toNat.testBit 11⟩, if b then wrN k 8 (W (t - 48)) err.toNat else k⟩
    df := f.toNat.testBit 10 || f.toNat.testBit 18, ip := loc, prog := none }
/-- ... if it finds everything that it needs, and may write to this stack.  Otherwise it would report another exception, and at last give up and reset -/
def Full.enter (x : Full) (f : Word) (e : Event) (cs ss err : Word) : Option Proc :=
  (x.vec e).bind fun v => (x.gate v.1).bind fun g => x.top.bind fun t =>
    if 48 ≤ t ∧ may (fun a => x.p.at a .write) 48 (W (t - 48)) then some (push x.p t g.1 v.2 f cs ss err) else none
/-- **An interrupt with the vector `v` while the kernel waits**, at the address `n` behind `hlt`: the interrupt table in use says where it leads.  It doesn't come from a program, so the processor stays on the stack in use (an entry that asks for another one isn't covered, see `gateOf`) -/
def Full.nest (x : Full) (v : Nat) (n f cs ss : Word) : Option Proc :=
  (x.gate v).bind fun g => if 48 ≤ (x.p.st.g 7).toNat ∧ may (fun a => x.p.at a .write) 40 (W ((x.p.st.g 7).toNat / 16 * 16 - 40)) then some (x.p.nest g.1 n f cs ss) else none
/-- the next instruction is `sti` and `hlt` -/
def Waiting (s : Proc) : Prop := ∃ n, fetch s s.ip = some (.wait, n)
/-- what a controller with the lines `off` switched off can send: its other lines, and line 7 in any case, when a line has gone back before the processor has asked -/
def Pic.sends (c : Pic) (v : Nat) : Prop := ∃ i, i < 8 ∧ v = c.base + i ∧ (c.mask.testBit i = false ∨ i = 7)
/-- **The interrupts that can come from devices.**  From controllers that haven't been set up, anything.  The second one uses line 2 of the first -/
def Full.irq (x : Full) (v : Nat) : Prop := v < 256 ∧ (x.pic1.next ≠ 0 ∨ x.pic2.next ≠ 0 ∨ x.pic1.sends v ∨ x.pic1.mask.testBit 2 = false ∧ x.pic2.sends v)
def Full.comes (x : Full) : Event → Prop | .int n => n < 256 | .exc v => v < 32 | .irq v => x.irq v
/-- the selectors that `iretq` loads are those of segments for programs: code with 64 bits, and data that can be written -/
def Full.segs (x : Full) : Prop := (∃ d, x.desc ucs = some d ∧ isSeg d 0xfb 10 = true) ∧ ∃ d, x.desc uss = some d ∧ isSeg d 0xf3 12 = true
/-- programs can't use any port: the map of ports in the task state segment would begin behind its end -/
def Full.closed (x : Full) : Prop := 103 ≤ x.tss.limit ∧ may (fun a => x.p.at a .read) 2 (x.tss.base + W 102) = true ∧ x.tss.limit < rdN x.p.st.mem 2 (x.tss.base + W 102)

/-! ### Set-up -/
/-- a byte to a port: the two interrupt controllers; and the timer, about which nothing has to be known, since the theorems hold whenever it interrupts.  Other ports aren't covered -/
def Full.port (x : Full) (p v : Nat) : Option Full :=
  if p = 0x20 then (x.pic1.cmd v).map fun c => { x with pic1 := c } else if p = 0xa0 then (x.pic2.cmd v).map fun c => { x with pic2 := c }
  else if p = 0x21 then (x.pic1.data 4 v).map fun c => { x with pic1 := c } else if p = 0xa1 then (x.pic2.data 2 v).map fun c => { x with pic2 := c }
  else if p = 0x40 ∨ p = 0x43 then some x else none
def Full.goto (x : Full) (n : Word) : Full := { x with p := { x.p with ip := n } }
/-- **What the instructions of Part 1 do**; `n` is the address behind them -/
def Full.sys (x : Full) (n : Word) : Sys → Option Full
  | .lgdt a => (tableAt x.p (a.at x.p.st)).map fun t => { x.goto n with gdt := t }
  -- a task state segment of 64 bits that nobody uses yet; from now on its descriptor says that it is in use
  | .ltr r =>
    let k := (x.p.st.g r).toNat % 2 ^ 16
    let q := x.gdt.base + W k
    if 8 ≤ k ∧ k % 8 = 0 ∧ k + 15 ≤ x.gdt.limit then (quad x.p q).bind fun a => (quad x.p (q + 8)).bind fun b =>
      if a / 2 ^ 40 % 256 = 0x89 ∧ a / 2 ^ 48 % 256 = 0 ∧ b < 2 ^ 32 ∧ x.p.at (q + 5) .write then
        some { x.goto n with p := { x.p with ip := n, st := { x.p.st with mem := wrN x.p.st.mem 1 (q + 5) 0x8b } }, tss := ⟨W (a / 2 ^ 16 % 2 ^ 24 + a / 2 ^ 56 * 2 ^ 24 + b * 2 ^ 32), a % 2 ^ 16⟩ }
      else none else none
  -- the selector 0, which the kernel may load into all of these; they mean nothing with 64 bits
  | .seg _ r => if (x.p.st.g r).toNat % 2 ^ 16 = 0 then some (x.goto n) else none
  | .out p => (x.port p ((x.p.st.g 0).toNat % 256)).map (·.goto n)
/-- the instruction of Part 1 that the state finds in its memory at rip -/
def Full.next (x : Full) : Option (Sys × Nat) := decodeSys (bytes x.p.st.mem x.p.ip) x.p.ip
abbrev Full.with (x : Full) (p : Proc) : Full := { x with p := p }
/-- **One step**, while the port does nothing on its own; `none` is a fault, or something else that must never happen -/
inductive Move : Full → Option Full → Prop
  -- the kernel: one step of `OneCpu.lean`, where `u` doesn't matter as long as no program runs and the kernel doesn't wait (`act_any`)
  | run {x p} (u : ULay) : x.p.prog = none → x.next = none → ¬ Waiting x.p → Act u (fetch x.p) x.p (some p) → (p.prog.isSome → x.segs) → Move x (some (x.with p))
  | fail {x} (u : ULay) : x.p.prog = none → x.next = none → ¬ Waiting x.p → Act u (fetch x.p) x.p none → Move x none
  -- the processor halts, and one of the interrupts comes that devices can send
  | wait {x n v} (f cs ss : Word) : x.p.prog = none → fetch x.p x.p.ip = some (.wait, n) → x.irq v → Move x ((x.nest v (n) f cs ss).map x.with)
  -- `iretq` with descriptors that aren't those of a program
  | wrong {x p} (u : ULay) : x.p.prog = none → Act u (fetch x.p) x.p (some p) → p.prog.isSome → ¬ x.segs → Move x none
  | sys {x i n} : x.p.prog = none → x.next = some (i, n) → Move x (x.sys (x.p.ip + W n) i)
  | blind {x} : x.p.prog = none → ¬ (∀ j, j < 16 → x.p.at (x.p.ip + W j) .exec = true) → Move x none
  -- a program: it computes anything, or writes a byte, or is interrupted
  | comp {x f g ip f'} : x.p.prog = some f → legal f'.toNat = true → Move x (some (x.with { x.p with st := { x.p.st with g := g }, ip := ip, prog := some f' }))
  | write {x f va b} : x.p.prog = some f → Move x (some (x.with { x.p with st := { x.p.st with mem := OneCpu.poke x.p.st.mem (x.p.cr3.toNat / 4096) va b } }))
  | event {x f e cs ss err} : x.p.prog = some f → x.comes e → Move x ((x.enter f e cs ss err).map x.with)
  -- it could use a port
  | ports {x f} : x.p.prog = some f → ¬ x.closed → Move x none
/-- the same with another state of the port -/
def Full.uart (x : Full) (d : Trap.Entry.Port.Uart) : Full := x.with { x.p with port := d }
/-- **A step of the machine.**  Before it, the port may have done something on its own -/
inductive Step (x : Full) : Option Full → Prop
  | mk {d o} : Own x.p.port d → Move (x.uart d) o → Step x o
/-- on every path the machine gets to a state with `Q`, after finitely many steps, and nothing fails on the way -/
inductive Leads (Q : Full → Prop) : Full → Prop
  | here {x} : Q x → Leads Q x
  | step {x} : ¬ Step x none → (∃ y, Step x (some y)) → (∀ y, Step x (some y) → Leads Q y) → Leads Q x
theorem Leads.bind {Q Q' : Full → Prop} {x : Full} (h : Leads Q x) (i : ∀ x, Q x → Leads Q' x) : Leads Q' x := by
  induction h with
  | here q => exact i _ q
  | step n e _ ih => exact .step n e ih
theorem Leads.imp {Q Q' : Full → Prop} {x : Full} (h : Leads Q x) (i : ∀ x, Q x → Q' x) : Leads Q' x := h.bind fun x q => .here (i x q)

/-- `Leads`, and on the way the kernel's own page tables are in use, and memory has them (`OneCpu.Calm`), and what `I` says of the page tables in memory holds -/
inductive Along (I : X86.PMem → Prop) (Q : Full → Prop) : Full → Prop
  | here {x} : Q x → Along I Q x
  | step {x} : OneCpu.Calm x.p → I (tabs x.p.st.mem) → ¬ Step x none → (∃ y, Step x (some y)) → (∀ y, Step x (some y) → Along I Q y) → Along I Q x
/-- the same, if there is at least one step to come -/
structure Goes (I : X86.PMem → Prop) (Q : Full → Prop) (x : Full) : Prop where
  calm : OneCpu.Calm x.p
  inv : I (tabs x.p.st.mem)
  safe : ¬ Step x none
  on : ∃ y, Step x (some y)
  next : ∀ y, Step x (some y) → Along I Q y
section
variable {I I' : X86.PMem → Prop} {Q Q' : Full → Prop} {x : Full}
theorem Goes.along (h : Goes I Q x) : Along I Q x := .step h.calm h.inv h.safe h.on h.next
theorem Along.leads (h : Along I Q x) : Leads Q x := by
  induction h with
  | here q => exact .here q
  | step _ _ n e _ ih => exact .step n e ih
theorem Along.bind (h : Along I Q x) (i : ∀ x, Q x → Along I Q' x) : Along I Q' x := by
  induction h with
  | here q => exact i _ q
  | step c v n e _ ih => exact .step c v n e ih
theorem Along.imp (h : Along I Q x) (i : ∀ M, I M → I' M) : Along I' Q x := by
  induction h with
  | here q => exact .here q
  | step c v n e _ ih => exact .step c (i _ v) n e ih
end

/-! ## Part 3. Tables in memory -/
theorem act_any {u u' : ULay} {code} {s : Proc} {o} (p : s.prog = none) (nw : ∀ n, code s.ip ≠ some (.wait, n)) (h : Act u code s o) : Act u' code s o := by
  cases h with
  | plain any p c i => exact .plain any p c i
  | status p c a b => exact .status p c a b
  | fetch p c a b => exact .fetch p c a b
  | send p c a b => exact .send p c a b
  | arm p c a => exact .arm p c a
  | wait f cs ss p c => exact absurd c (nw _)
  | early p c a b => exact .early p c a b
  | busy p c a b => exact .busy p c a b
  | elsewhere p c a => exact .elsewhere p c a
  | lost p c => exact .lost p c
  | blind p n => exact .blind p n
  | comp q l => rw [p] at q; cases q
  | write q => rw [p] at q; cases q
  | event q => rw [p] at q; cases q
  | astray q => rw [p] at q; cases q
  | dark q n => rw [p] at q; cases q
/-- **The tables are right**: with the usual interrupt table every interrupt leads where `idt` in Entry.lean says, on the stack for interrupts that `u` names; with the one for waiting those that devices can send lead to `u.wake`; programs have segments, and no ports; and the interrupts that devices can send are those that `Event.ok` allows -/
structure Set (u : ULay) (x : Full) : Prop where
  gates : x.p.idtr = u.mainT → ∀ v, v < 256 → x.gate v = some (W (u.int.loc (idt v).1), if (idt v).2 then 3 else 0)
  wakes : x.p.idtr = u.idleT → ∀ v, 32 ≤ v → v < 40 → x.gate v = some (W u.wake, 0)
  top : x.top = some u.int.top
  segs : x.segs
  closed : x.closed
  irq : ∀ v, x.irq v → 32 ≤ v ∧ v < 40
  /-- the timer can interrupt -/
  timer : x.irq 32
theorem push_is (u : ULay) (s : Proc) (f : Word) (e : Event) (cs ss err : Word) : push s u.int.top (W (u.int.loc (idt e.vec.1).1)) e.vec.2 f cs ss err = s.deliver u f e cs ss err := rfl
section
variable {u : ULay} {x : Full} {o : Option Full}
theorem vec_is (S : Set u x) (I : x.p.idtr = u.mainT) {e : Event} (h : e.ok) : x.vec e = some e.vec := by
  cases e with
  | int n =>
    show (x.gate n).map _ = _
    rw [S.gates I n h]
    show some _ = some _
    unfold Event.vec
    dsimp only
    cases (idt n).2 <;> rfl
  | exc v => rfl
  | irq v => rfl
theorem vec_lt {e : Event} (h : e.ok) : e.vec.1 < 256 := by
  cases e with
  | int n => have h : n < 256 := h; unfold Event.vec; dsimp only; split <;> dsimp only <;> omega
  | exc v => have h : v < 32 := h; exact Nat.lt_trans h (by decide)
  | irq v => exact h.2.1
/-- the processor enters the kernel as `OneCpu.lean` says -/
theorem enter_is (S : Set u x) (I : x.p.idtr = u.mainT) (V : Free x.p) {f e cs ss err} (h : e.ok) : x.enter f e cs ss err = some (x.p.deliver u f e cs ss err) := by
  have g := OneCpu.geo u
  have k := OneCpu.kv_num
  have l := u.int.low
  unfold Full.enter
  rw [vec_is S I h]
  simp only [Option.bind_some]
  rw [S.gates I _ (vec_lt h), S.top]
  simp only [Option.bind_some]
  have a := u.int.high; have b := u.int.fits
  rw [if_pos ⟨by komega, V.write (by komega) (by komega)⟩]
  exact congrArg some (push_is u x.p f e cs ss err)
/-- an interrupt while the kernel waits is as `OneCpu.lean` says -/
theorem nest_is (S : Set u x) (I : x.p.idtr = u.idleT) {v} (h : x.irq v) {n f cs ss} : x.nest v n f cs ss = x.p.halt u n f cs ss := by
  unfold Full.nest Proc.halt
  rw [S.wakes I v (S.irq v h).1 (S.irq v h).2]
  simp only [Option.bind_some, I, true_and]
/-- one byte is written, elsewhere -/
theorem wr1_other {m : Word → BitVec 8} {a x : Word} {v : Nat} (h : x ≠ a) : wrN m 1 a v x = m x := by
  unfold wrN
  rw [if_neg fun l => h ?_]
  have e : x - a = 0#64 := BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_ofNat]; omega)
  have := BitVec.sub_add_cancel x a
  rw [e] at this; simpa using this.symm
/-- **The page tables protect the kernel's code** also from the instructions of Part 1, of which only `ltr` writes to memory: no step of the kernel changes a byte of the first two megabytes, whatever the next instruction is -/
theorem code_locked (V : Free x.p) (k : x.p.prog = none) {y : Full} (g : Step x (some y)) {a : Word} (h : KV ≤ a.toNat) (h' : a.toNat < KV + 2097152) : y.p.st.mem a = x.p.st.mem a := by
  obtain ⟨w, g⟩ := g
  rename_i d
  have V' : Free (x.uart d).p := V
  have ro : (x.uart d).p.at a .write = false := by
    have := V' _ h (by komega) .write
    rw [OneCpu.W_to] at this; rw [this]; exact decide_eq_false (by omega)
  show _ = (x.uart d).p.st.mem a
  have k : (x.uart d).p.prog = none := k
  generalize x.uart d = z at *
  generalize e : some y = o at g
  cases g with
  | run u _ _ _ c _ => cases e; exact OneCpu.code_locked V' k c h h'
  | wait f cs ss _ _ _ =>
    obtain ⟨p, e1, e2⟩ := Option.map_eq_some_iff.1 e.symm
    subst e2
    obtain ⟨g, _, e1⟩ := Option.bind_eq_some_iff.1 e1
    split at e1
    · next c => cases e1; exact OneCpu.nest_rom c.1 c.2 ro
    · cases e1
  | sys _ _ =>
    rename_i i n _ _
    cases i with
    | lgdt b => obtain ⟨_, _, e⟩ := Option.map_eq_some_iff.1 e.symm; subst e; rfl
    | ltr r =>
      have e := e.symm
      unfold Full.sys at e
      dsimp only at e
      split at e
      · obtain ⟨_, _, e⟩ := Option.bind_eq_some_iff.1 e
        obtain ⟨_, _, e⟩ := Option.bind_eq_some_iff.1 e
        split at e
        · next c =>
          cases e
          exact wr1_other fun q => by rw [q, c.2.2.2] at ro; cases ro
        · cases e
      · cases e
    | seg j r => have e : some y = if _ then _ else _ := e; split at e <;> cases e; rfl
    | out p =>
      obtain ⟨z', e1, e2⟩ := Option.map_eq_some_iff.1 e.symm
      subst e2
      have key : z'.p = z.p := by
        unfold Full.port at e1
        repeat' split at e1
        all_goals first | (obtain ⟨_, _, e1⟩ := Option.map_eq_some_iff.1 e1; subst e1; rfl) | (cases e1; rfl) | cases e1
      show z'.p.st.mem a = _
      rw [key]
  | comp h => cases k.symm.trans h
  | write h => cases k.symm.trans h
  | event h => cases k.symm.trans h
  | _ => cases e
/-- **With these tables, every step is one of `Decode.Step`**, if in the kernel the next instruction isn't one of Part 1, and while a program runs the kernel can reach its memory -/
theorem step_same (S : ∀ d, Set u (x.uart d)) (V : x.p.prog.isSome → Free x.p) (N : x.p.prog = none → x.next = none) (I : x.p.prog.isSome → x.p.idtr = u.mainT) (J : x.p.prog = none → Waiting x.p → x.p.idtr = u.idleT) (h : Step x o) : ∃ o', Decode.Step u x.p o' ∧ o = o'.map x.with := by
  obtain ⟨w, h⟩ := h
  rename_i d
  generalize e : x.uart d = y at h
  have S := S d
  cases h with
  | run u' p n nw a _ => subst e; exact ⟨_, .mk w (act_any p (fun n c => nw ⟨n, c⟩) a), rfl⟩
  | fail u' p n nw a => subst e; exact ⟨_, .mk w (act_any p (fun n c => nw ⟨n, c⟩) a), rfl⟩
  | wait f cs ss p c i =>
    subst e
    refine ⟨_, .mk w (.wait f cs ss p c), ?_⟩
    rw [nest_is S (J p ⟨_, c⟩) i]; rfl
  | wrong u' p a q n => subst e; exact absurd S.segs n
  | sys p i => subst e; have : x.next = some _ := i; rw [N p] at this; cases this
  | blind p n => subst e; exact ⟨none, .mk w (.blind p n), rfl⟩
  | comp p l => subst e; exact ⟨_, .mk w (.comp p l), rfl⟩
  | write p => subst e; exact ⟨_, .mk w (.write p), rfl⟩
  | @event f e' cs ss err p c =>
    subst e
    have ok : e'.ok := by
      cases e' with
      | int n => exact c
      | exc v => exact c
      | irq v => have := S.irq v c; exact ⟨this.1, by omega, by omega⟩
    have i : x.p.prog.isSome := by rw [show x.p.prog = some f from p]; rfl
    rw [enter_is S (I i) (V (by rw [show x.p.prog = some f from p]; rfl)) ok]
    exact ⟨_, .mk w (.event p (I i) ok), rfl⟩
  | ports p n => subst e; exact absurd S.closed n
/-- ... and where that one has a next step, so has this one -/
theorem step_there (S : ∀ d, Set u (x.uart d)) (N : x.p.prog = none → x.next = none) (J : x.p.prog = none → Waiting x.p → x.p.idtr = u.idleT) (h : ∃ b, Decode.Step u x.p (some b)) : ∃ y, Step x (some y) := by
  cases p : x.p.prog with
  | some f => exact ⟨_, .mk (Trap.Entry.Port.Own.refl _) (.write (va := 0) (b := 0) (f := f) p)⟩
  | none =>
    obtain ⟨b, h⟩ := h
    cases h with
    | @mk d _ w a =>
      by_cases q : Waiting x.p
      · obtain ⟨n, c⟩ := q
        have c' : fetch (x.uart d).p (x.uart d).p.ip = some (.wait, n) := c
        have i : (x.uart d).p.idtr = u.idleT := J p ⟨n, c⟩
        have pn : (x.uart d).p.prog = none := p
        change Act u (fetch (x.uart d).p) (x.uart d).p _ at a
        generalize eo : some b = o at a
        cases a with
        | plain any _ k io => cases c'.symm.trans k; cases io
        | wait f cs ss _ k =>
          cases c'.symm.trans k
          have g : Step x _ := .mk w (.wait (x := x.uart d) f cs ss p c' (S d).timer)
          rw [nest_is (S d) i (S d).timer, ← eo] at g; exact ⟨_, g⟩
        | status _ k => cases c'.symm.trans k
        | fetch _ k => cases c'.symm.trans k
        | send _ k => cases c'.symm.trans k
        | arm _ k => cases c'.symm.trans k
        | comp k => cases pn.symm.trans k
        | write k => cases pn.symm.trans k
        | event k => cases pn.symm.trans k
        | _ => cases eo
      · exact ⟨_, .mk w (.run (x := x.uart _) u p (N p) q a fun _ => (S _).segs)⟩
/-- where `Decode.lean` finds an instruction, there is none of Part 1 -/
theorem next_none {r} (h : fetch x.p x.p.ip = some r) : x.next = none := by
  unfold fetch at h
  obtain ⟨_, h, _⟩ := Option.bind_eq_some_iff.1 h
  exact decode_sys h
end

/-! ## Part 4. The start-up code and its data -/
/-- an instruction: one of `OneCpu.lean`, or one of Part 1 -/
inductive BOp | old (o : XOp) | sys (i : Sys)
  deriving DecidableEq
/-- **Where the start-up code and its data are**: the code, with the length of each instruction; ten bytes each for GDTR and IDTR; the two tables and the task state segment; the number for the timer; the upper end of the stack for interrupts; and the interrupt table for waiting, and where all its entries lead -/
structure Book where
  code : Nat
  len : List Nat
  gdtr : Nat
  idtr : Nat
  gdt : Nat
  idt : Nat
  tss : Nat
  div : Nat
  top : Nat
  idle : Nat
  wake : Nat
/-- the kernel's own top table, frame 4092 -/
def ptab : Nat := KV + 16760832
abbrev abs (a : Nat) : Addr := ⟨none, none, W a⟩
/-- **What the interrupt controllers are told**, and through which port: both begin; vectors from 32 and from 40; the second one is at line 2 of the first; no acknowledgement needed; only line 0, the timer, and line 4, the serial port, are switched on.  The last one is for the timer: a number follows, again and again -/
def outs : List (Nat × Nat) := [(0x11, 0x20), (0x11, 0xa0), (32, 0x21), (40, 0xa1), (4, 0x21), (2, 0xa1), (3, 0x21), (3, 0xa1), (0xee, 0x21), (0xff, 0xa1), (0x34, 0x43)]
/-- a number into eax -/
abbrev mv (n : Nat) : BOp := .old (.op (.imm .l 0 (W n)))
/-- **What makes the serial port interrupt** when a character has come in (`Port.Arms`): the number of its register into edx, the byte into eax, and out -/
def arms : List BOp := [.old (.op (.imm .l 3 (W 0x3f9))), mv 1, .old .outb, .old (.op (.imm .l 3 (W 0x3fc))), mv 11, .old .outb]
/-- the usual interrupt table -/
abbrev lidt_ (A : Book) : BOp := .old (.lidt ⟨W A.idt, 4095⟩)
/-- **The start-up code** in long mode, up to the last two instructions, `lea` and `call`: the direction flag; the descriptors, and no segment for the kernel's data; the entry for low addresses in the top table disappears, and CR3 is loaded again; the task state segment and the interrupt table; the interrupt controllers and the timer; and the serial port.  No instruction uses a stack -/
def boot (A : Book) : List BOp :=
  [.old .cld, .sys (.lgdt (abs A.gdtr)), mv 0, .sys (.seg 3 0), .sys (.seg 0 0), .sys (.seg 4 0), .sys (.seg 5 0), .sys (.seg 2 0),
    .old (.op (.store .q (abs ptab) 0)), mv kcr3, .old (.cr3 0), mv 40, .sys (.ltr 0), lidt_ A] ++
  (outs.flatMap fun e => [mv e.1, .sys (.out e.2)]) ++
  [.old (.op (.load .l false 0 (abs A.div))), .sys (.out 0x40), .old (.op (.sh .shr .l 0 8)), .sys (.out 0x40)] ++ arms
/-- the address of an instruction -/
def Book.loc (A : Book) (i : Nat) : Nat := A.code + (A.len.take i).sum
/-- the global descriptor table: nothing; code and data of the kernel; data and code of programs; and the task state segment, before `ltr` -/
def gdtW (A : Book) : List Nat := [0, 0x00af9b000000ffff, 0x00cf93000000ffff, 0x00cff3000000ffff, 0x00affb000000ffff,
  103 + A.tss % 2 ^ 24 * 2 ^ 16 + 0x89 * 2 ^ 40 + A.tss / 2 ^ 24 % 256 * 2 ^ 56, A.tss / 2 ^ 32]
/-- an entry of the interrupt descriptor table, two words: an interrupt gate to `a` with selector 8; `r`: programs may use it -/
def gateW (a : Nat) (r : Bool) : List Nat := [a % 2 ^ 16 + 8 * 2 ^ 16 + (if r then 0xee00 else 0x8e00) * 2 ^ 32 + a / 2 ^ 16 % 2 ^ 16 * 2 ^ 48, a / 2 ^ 32]
def idtW (loc : Nat → Nat) : List Nat := (List.range 256).flatMap fun v => gateW (loc (idt v).1) (idt v).2
/-- the entries of the interrupt table for waiting that are used: the eight interrupts of the first controller, 32 to 39 -/
def idleW (wake : Nat) : List Nat := (List.range 8).flatMap fun _ => gateW wake false
/-- **The data as they are in the file**: address and bytes.  In the task state segment only the stack and the end of the segment (where a map of ports would begin) matter -/
def Book.data (A : Book) (loc : Nat → Nat) : List (Nat × List Nat) :=
  [(A.gdtr, le 2 55 ++ le 8 A.gdt), (A.idtr - 6, [4095 * 2 ^ 48, A.idt].flatMap (le 8)), (A.gdt, (gdtW A).flatMap (le 8)), (A.idt, (idtW loc).flatMap (le 8)), (A.tss + 4, le 8 A.top), (A.tss + 102, le 2 104),
    (A.idle + 512, (idleW A.wake).flatMap (le 8))]
/-- the ten bytes for IDTR, and six zeros in front of them, as two words -/
def Book.words (A : Book) : List (Nat × Nat) := [(A.idtr - 6, 4095 * 2 ^ 48), (A.idtr + 2, A.idt)]
/-- the words in memory that an instruction uses -/
def Book.uses (A : Book) : XOp → List (Nat × Nat) | .lidt _ => A.words | _ => []
/-- the bytes `l` at `a` are the instruction `o`, and the next one is at `n` -/
def right1 (A : Book) (l : List Nat) (a : Word) (o : BOp) (n : Word) : Bool := match o with
  | .old o => right (A.uses o) l a o n
  | .sys i => decide (l.length ≤ 15) && match decodeSys (l[·]?) a with | some (j, k) => decide (a + W k = n) && decide (j = i) | none => false
/-- **The check**: the bytes `t` are the start-up code -/
def agree1 (A : Book) (t : List (List Nat)) : Bool := decide (t.length = (boot A).length) && decide (A.len.length = (boot A).length) && decide (t.map List.length = A.len) &&
  (List.range (boot A).length).all fun i => right1 A (t.getD i []) (W (A.loc i)) ((boot A).getD i (mv 0)) (W (A.loc (i + 1)))
/-- code and data lie below the kernel's own page tables, and don't overlap where something is written -/
structure Book.Fine (A : Book) : Prop where
  code : KV ≤ A.code ∧ A.loc (boot A).length + 16 ≤ KV + 2097152
  gdtr : KV ≤ A.gdtr ∧ A.gdtr + 10 ≤ ptab
  idtr : KV + 6 ≤ A.idtr ∧ A.idtr + 10 ≤ ptab
  gdt : KV + 2097152 ≤ A.gdt ∧ A.gdt + 56 ≤ ptab
  idt : KV ≤ A.idt ∧ A.idt + 4096 ≤ ptab
  tss : KV ≤ A.tss ∧ A.tss + 104 ≤ ptab
  div : KV ≤ A.div ∧ A.div + 4 ≤ ptab
  top : A.top % 16 = 0 ∧ A.top < 2 ^ 64
  idle : KV ≤ A.idle ∧ A.idle + 640 ≤ ptab
  wake : A.wake < 2 ^ 64
  apart : ∀ a n, (a, n) ∈ [(A.code, A.loc (boot A).length - A.code), (A.idtr - 6, 16), (A.idt, 4096), (A.tss, 104), (A.idle, 640)] → a + n ≤ A.gdt ∨ A.gdt + 56 ≤ a
instance (A : Book) : Decidable A.Fine :=
  decidable_of_iff ((KV ≤ A.code ∧ A.loc (boot A).length + 16 ≤ KV + 2097152) ∧ (KV ≤ A.gdtr ∧ A.gdtr + 10 ≤ ptab) ∧ (KV + 6 ≤ A.idtr ∧ A.idtr + 10 ≤ ptab) ∧ (KV + 2097152 ≤ A.gdt ∧ A.gdt + 56 ≤ ptab) ∧ (KV ≤ A.idt ∧ A.idt + 4096 ≤ ptab) ∧
      (KV ≤ A.tss ∧ A.tss + 104 ≤ ptab) ∧ (KV ≤ A.div ∧ A.div + 4 ≤ ptab) ∧ (A.top % 16 = 0 ∧ A.top < 2 ^ 64) ∧ (KV ≤ A.idle ∧ A.idle + 640 ≤ ptab) ∧ A.wake < 2 ^ 64 ∧ ∀ e ∈ [(A.code, A.loc (boot A).length - A.code), (A.idtr - 6, 16), (A.idt, 4096), (A.tss, 104), (A.idle, 640)], e.1 + e.2 ≤ A.gdt ∨ A.gdt + 56 ≤ e.1)
    ⟨fun ⟨a, b, c, d, e, f, g, h, i, j, k⟩ => ⟨a, b, c, d, e, f, g, h, i, j, fun a n m => k (a, n) m⟩, fun ⟨a, b, c, d, e, f, g, h, i, j, k⟩ => ⟨a, b, c, d, e, f, g, h, i, j, fun e m => k e.1 e.2 m⟩⟩
/-- the memory contains the code -/
def HasCode (A : Book) (t : List (List Nat)) (m : Word → BitVec 8) : Prop := ∀ i l, t[i]? = some l → Has m (A.loc i) l

/-! ## Part 5. What the start-up code does -/
theorem le_len : ∀ n v, (le n v).length = n | 0, _ => rfl | n + 1, v => by unfold Decode.le; rw [List.length_cons, le_len]
theorem le_at : ∀ (n v j : Nat), j < n → (le n v)[j]? = some (v / 256 ^ j % 256)
  | n + 1, v, 0, _ => by unfold Decode.le; simp
  | n + 1, v, j + 1, h => by unfold Decode.le; rw [List.getElem?_cons_succ, le_at n _ j (by omega), Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm 256]
/-- a number that is among the bytes -/
theorem has_num {m : Word → BitVec 8} {a : Nat} {l : List Nat} (h : Has m a l) {k n v : Nat} (s : ∀ j, j < n → l[k + j]? = some (v / 256 ^ j % 256)) (lt : v < 256 ^ n) : rdN m n (W (a + k)) = v :=
  OneCpu.rdN_of n _ v lt fun j lj => BitVec.eq_of_toNat_eq (by rw [Nat.add_assoc, h _ _ (s j lj), BitVec.toNat_ofNat])
theorem flat_len : ∀ l : List Nat, (l.flatMap (le 8)).length = 8 * l.length
  | [] => rfl
  | v :: l => by rw [List.flatMap_cons, List.length_append, le_len, flat_len l, List.length_cons]; omega
theorem flat_at : ∀ (l : List Nat) (i j v : Nat), l[i]? = some v → j < 8 → (l.flatMap (le 8))[8 * i + j]? = some (v / 256 ^ j % 256)
  | v :: l, 0, j, _, e, h => by
    cases e
    rw [List.flatMap_cons, List.getElem?_append_left (by rw [le_len]; omega), show 8 * 0 + j = j by omega]; exact le_at 8 v j h
  | w :: l, i + 1, j, v, e, h => by
    rw [List.flatMap_cons, List.getElem?_append_right (by rw [le_len]; omega), le_len, show 8 * (i + 1) + j - 8 = 8 * i + j by omega]; exact flat_at l i j v e h
theorem has_word {m : Word → BitVec 8} {a : Nat} {l : List Nat} (h : Has m a (l.flatMap (le 8))) {i v : Nat} (e : l[i]? = some v) (lt : v < 2 ^ 64) : wd m (a + 8 * i) = v := has_num h (fun j lj => flat_at l i j v e lj) lt
/-- **What the tables contain** after the start-up code, as numbers in the kernel's memory: all of the global table but the first entry and the task state segment's, the interrupt table, the entries of the one for waiting that are used, and what matters of the task state segment -/
structure Tabs (A : Book) (loc : Nat → Nat) (m : Word → BitVec 8) : Prop where
  gdt : ∀ i v, (gdtW A)[i]? = some v → 1 ≤ i → i < 5 → wd m (A.gdt + 8 * i) = v
  idt : ∀ i v, (idtW loc)[i]? = some v → wd m (A.idt + 8 * i) = v
  idle : ∀ i v, (idleW A.wake)[i]? = some v → wd m (A.idle + 512 + 8 * i) = v
  top : wd m (A.tss + 4) = A.top
  ports : rdN m 2 (W (A.tss + 102)) = 104
/-- **What the processor's registers and the interrupt controllers contain**, all the time after the start-up code.  (IDTR changes while the kernel waits) -/
structure Regs (A : Book) (x : Full) : Prop where
  gdt : x.gdt = ⟨W A.gdt, 55⟩
  tss : x.tss = ⟨W A.tss, 103⟩
  pic1 : x.pic1 = ⟨0, 32, 0xee⟩
  pic2 : x.pic2 = ⟨0, 40, 0xff⟩
theorem idle_len (w : Nat) : (idleW w).length = 16 := rfl
theorem idle_at (w : Nat) {v : Nat} (h : 32 ≤ v) (h' : v < 40) : (idleW w)[2 * (v - 32)]? = (gateW w false)[0]? ∧ (idleW w)[2 * (v - 32) + 1]? = (gateW w false)[1]? := by
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl : v = 32 ∨ v = 33 ∨ v = 34 ∨ v = 35 ∨ v = 36 ∨ v = 37 ∨ v = 38 ∨ v = 39 := by omega
  all_goals exact ⟨rfl, rfl⟩
theorem idle_fine {w : Nat} (h : w < 2 ^ 64) : ∀ {i v : Nat}, (idleW w)[i]? = some v → v < 2 ^ 64 := fun {i v} e => by
  obtain ⟨_, _, m⟩ := List.mem_flatMap.1 (List.mem_of_getElem? e)
  simp only [gateW, List.mem_cons, List.not_mem_nil, or_false, Bool.false_eq_true, if_false] at m
  rcases m with rfl | rfl <;> omega
theorem idt_at (loc : Nat → Nat) {v : Nat} (h : v < 256) : (idtW loc)[2 * v]? = (gateW (loc (idt v).1) (idt v).2)[0]? ∧ (idtW loc)[2 * v + 1]? = (gateW (loc (idt v).1) (idt v).2)[1]? := by
  have key : ∀ (l : List Nat) (i v : Nat), l[i]? = some v → ∀ j, j < 2 → (l.flatMap fun v => gateW (loc (idt v).1) (idt v).2)[2 * i + j]? = (gateW (loc (idt v).1) (idt v).2)[j]? := by
    intro l
    induction l with
    | nil => intro i v e; cases e
    | cons w l ih =>
      intro i v e j lj
      cases i with
      | zero => cases e; rw [List.flatMap_cons, List.getElem?_append_left (by show _ < 2; omega), show 2 * 0 + j = j by omega]
      | succ i =>
        rw [List.flatMap_cons, List.getElem?_append_right (by show 2 ≤ _; omega)]
        rw [show 2 * (i + 1) + j - (gateW (loc (idt w).1) (idt w).2).length = 2 * i + j by show 2 * (i + 1) + j - 2 = _; omega]; exact ih i v e j lj
  have e : (List.range 256)[v]? = some v := by rw [List.getElem?_range h]
  exact ⟨key _ v v e 0 (by decide), key _ v v e 1 (by decide)⟩
theorem gate_bits (code : Nat → Bool) (h8 : code 8 = true) {a : Nat} (h : a < 2 ^ 64) (r : Bool) : gateOf code (a % 2 ^ 16 + 8 * 2 ^ 16 + (if r then 0xee00 else 0x8e00) * 2 ^ 32 + a / 2 ^ 16 % 2 ^ 16 * 2 ^ 48) (a / 2 ^ 32) = some (W a, if r then 3 else 0) := by
  obtain ⟨T, hT⟩ : ∃ T, T = (if r then 0xee00 else 0x8e00) := ⟨_, rfl⟩
  have t : T = 0xee00 ∨ T = 0x8e00 := by cases r <;> simp [hT]
  rw [← hT]
  unfold gateOf
  have e8 : (a % 2 ^ 16 + 8 * 2 ^ 16 + T * 2 ^ 32 + a / 2 ^ 16 % 2 ^ 16 * 2 ^ 48) / 2 ^ 16 % 2 ^ 16 = 8 := by omega
  rw [e8, if_pos ⟨by omega, by omega, by omega, h8⟩]
  refine congrArg some (Prod.ext (congrArg W (by omega)) ?_)
  cases r <;> simp only [Bool.false_eq_true, if_false, if_true] at hT ⊢ <;> omega
section
variable {A : Book} {loc : Nat → Nat} {u : ULay} {x : Full}
theorem gdt_fine (A : Book) (h : A.tss < 2 ^ 64) : ∀ {i v : Nat}, (gdtW A)[i]? = some v → v < 2 ^ 64 := fun {i v} e => by
  have m := List.mem_of_getElem? e
  simp only [gdtW, List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
theorem gate_fine (h : ∀ i, loc i < 2 ^ 64) : ∀ {i v : Nat}, (idtW loc)[i]? = some v → v < 2 ^ 64 := fun {i v} e => by
  obtain ⟨w, _, m⟩ := List.mem_flatMap.1 (List.mem_of_getElem? e)
  have := h (idt w).1
  simp only [gateW, List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl
  · split <;> omega
  · omega
theorem quad_at {s : Proc} (V : Free s) {a : Nat} (h : KV ≤ a) (h' : a + 8 ≤ KV + 2 ^ 30) : quad s (W a) = some (wd s.st.mem a) := if_pos (V.read h h')
/-- **With these bytes and registers the tables are right** -/
theorem set_of (F : A.Fine) (R : Regs A x) (T : Tabs A loc x.p.st.mem) (V : Free x.p) (hl : ∀ i, u.int.loc i = loc i) (ht : u.int.top = A.top)
    (hw : u.wake = A.wake) (hm : u.main = (A.idt, 4095)) (hd : u.idle = (A.idle, 639)) : Set u x := by
  have k := OneCpu.kv_num
  have p : ptab = KV + 16760832 := rfl
  have f1 := F.gdt; have f2 := F.idt; have f3 := F.tss; have f4 := F.top; have f5 := F.idle; have f6 := F.wake
  have lt : ∀ i, loc i < 2 ^ 64 := fun i => by have := u.int.code i; rw [hl] at this; omega
  have ds : ∀ i v, (gdtW A)[i]? = some v → 1 ≤ i → i < 5 → ∀ s, s / 8 = i → s / 4 % 2 = 0 → x.desc s = some v := fun i v e h1 h2 s hs h4 => by
    unfold Full.desc
    rw [R.gdt, if_pos ⟨by omega, h4, by show _ ≤ 55; omega⟩]
    show quad x.p (W A.gdt + W _) = _
    rw [OneCpu.W_add, hs, show i * 8 = 8 * i by omega, quad_at V (by omega) (by omega), T.gdt i v e h1 h2]
  have c8 : x.code0 8 = true := by unfold Full.code0; rw [ds 1 _ rfl (by decide) (by decide) 8 rfl rfl]; decide
  refine ⟨fun ii v h => ?_, fun ii v h h' => ?_, ?_, ⟨⟨_, ds 4 _ rfl (by decide) (by decide) ucs rfl rfl, by decide⟩, _, ds 3 _ rfl (by decide) (by decide) uss rfl rfl, by decide⟩, ?_, fun v h => ?_, ?_⟩
  · obtain ⟨e1, e2⟩ := idt_at loc h
    have ii : x.p.idtr = ⟨W A.idt, 4095⟩ := by rw [ii]; unfold Trap.Entry.UserCode.ULay.mainT; rw [hm]
    unfold Full.gate
    rw [ii, if_pos (by show _ ≤ 4095; omega)]
    show (quad x.p (W A.idt + W _)).bind (fun a => (quad x.p (W A.idt + W _)).bind _) = _
    rw [OneCpu.W_add, OneCpu.W_add, quad_at V (by omega) (by omega), quad_at V (by omega) (by omega)]
    simp only [Option.bind_some]
    rw [show A.idt + 16 * v = A.idt + 8 * (2 * v) by omega, show A.idt + (16 * v + 8) = A.idt + 8 * (2 * v + 1) by omega, T.idt _ _ e1, T.idt _ _ e2, hl]
    exact gate_bits _ c8 (lt _) _
  · obtain ⟨e1, e2⟩ := idle_at A.wake h h'
    have ii : x.p.idtr = ⟨W A.idle, 639⟩ := by rw [ii]; unfold Trap.Entry.UserCode.ULay.idleT; rw [hd]
    unfold Full.gate
    rw [ii, if_pos (by show _ ≤ 639; omega)]
    show (quad x.p (W A.idle + W _)).bind (fun a => (quad x.p (W A.idle + W _)).bind _) = _
    rw [OneCpu.W_add, OneCpu.W_add, quad_at V (by omega) (by omega), quad_at V (by omega) (by omega)]
    simp only [Option.bind_some]
    rw [show A.idle + 16 * v = A.idle + 512 + 8 * (2 * (v - 32)) by omega, show A.idle + (16 * v + 8) = A.idle + 512 + 8 * (2 * (v - 32) + 1) by omega, T.idle _ _ e1, T.idle _ _ e2, hw]
    exact gate_bits _ c8 f6 false
  · unfold Full.top
    rw [R.tss, if_pos (by show 11 ≤ 103; decide)]
    show (quad x.p (W A.tss + W 4)).map _ = _
    rw [OneCpu.W_add, quad_at V (by omega) (by omega), T.top, ht]
    exact congrArg some (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero f4.1))
  · unfold Full.closed
    rw [R.tss]
    show 103 ≤ 103 ∧ may _ 2 (W A.tss + W 102) = true ∧ 103 < rdN _ 2 (W A.tss + W 102)
    rw [OneCpu.W_add, T.ports]
    exact ⟨by decide, V.read (by omega) (by omega), by decide⟩
  · obtain ⟨h1, h2⟩ := h
    rw [R.pic1, R.pic2] at h2
    have key : ∀ i, i < 8 → (0xee : Nat).testBit i = false ∨ i = 7 → i = 0 ∨ i = 4 ∨ i = 7 := by decide
    rcases h2 with h | h | ⟨i, l, e, q⟩ | ⟨h, _⟩
    · exact absurd rfl h
    · exact absurd rfl h
    · have := key i l q
      have e : v = 32 + i := e
      omega
    · exact absurd h (by decide)
  · refine ⟨by decide, .inr (.inr (.inl ⟨0, by decide, ?_, .inl ?_⟩))⟩ <;> rw [R.pic1] <;> rfl
end

/-! ### One instruction after the other -/
/-- what a state looks like at instruction `k` of the start-up code: `m` is the memory, `r` rax; then the tables and the two controllers, and what has gone over the wire -/
structure Here (A : Book) (k : Nat) (m : Word → BitVec 8) (r : Word) (g i t : Table) (c1 c2 : Pic) (w : List Trap.Io) (x : Full) : Prop where
  prog : x.p.prog = none
  ip : x.p.ip = W (A.loc k)
  cr3 : x.p.cr3.toNat = kcr3
  df : 1 ≤ k → x.p.df = false
  mem : x.p.st.mem = m
  rax : x.p.st.g 0 = r
  gdt : x.gdt = g
  idt : x.p.idtr = i
  tss : x.tss = t
  pic1 : x.pic1 = c1
  pic2 : x.pic2 = c2
  wire : x.p.port.wire = w
/-- a memory in which the start-up code can run: the kernel's own page tables, and the code -/
structure Mem (I : X86.PMem → Prop) (A : Book) (t : List (List Nat)) (m : Word → BitVec 8) : Prop where
  tab : KTab (tabs m)
  code : HasCode A t m
  inv : I (tabs m)
section
variable {A : Book} {t : List (List Nat)} {k : Nat} {m : Word → BitVec 8} {r : Word} {g i s : Table} {c1 c2 : Pic} {w : List Trap.Io} {x : Full} {I : X86.PMem → Prop} {Q : Full → Prop}
theorem Here.free (H : Here A k m r g i s c1 c2 w x) (G : KTab (tabs m)) : Free x.p := (OneCpu.Calm.mk H.prog H.cr3 (by rw [H.mem]; exact G)).free
theorem loc_le (A : Book) {a b : Nat} (h : a ≤ b) : A.loc a ≤ A.loc b := by
  unfold Book.loc
  have : A.len.take b = A.len.take a ++ (A.len.drop a).take (b - a) := by rw [← List.take_add, Nat.add_sub_cancel' h]
  rw [this, List.sum_append]; omega
theorem code_in (F : A.Fine) {o : BOp} (e : (boot A)[k]? = some o) : KV ≤ A.loc k ∧ A.loc k + 16 ≤ KV + 2097152 := by
  have h := F.code
  have l := (List.getElem?_eq_some_iff.1 e).1
  have := loc_le A (Nat.le_of_lt l)
  have : A.code ≤ A.loc k := by unfold Book.loc; omega
  omega
/-- the bytes at `k` are the instruction -/
theorem at_code (C : agree1 A t = true) {o : BOp} (e : (boot A)[k]? = some o) (G : HasCode A t m) : ∃ l, Has m (A.loc k) l ∧ right1 A l (W (A.loc k)) o (W (A.loc (k + 1))) = true := by
  unfold agree1 at C
  simp only [Bool.and_eq_true, decide_eq_true_eq] at C
  obtain ⟨⟨⟨c1, _⟩, _⟩, c4⟩ := C
  have l := (List.getElem?_eq_some_iff.1 e).1
  have h := List.all_eq_true.1 c4 k (List.mem_range.2 l)
  rw [List.getD_eq_getElem?_getD (l := boot A), e] at h
  have lt : k < t.length := by omega
  have e' : t[k]? = some t[k] := List.getElem?_eq_getElem lt
  rw [List.getD_eq_getElem?_getD, e'] at h
  exact ⟨_, G k _ e', h⟩
theorem no_ex {f : Free x.p} {a : Nat} (h : x.p.ip = W a) (h1 : KV ≤ a) (h2 : a + 16 ≤ KV + 2097152) : ∀ j, j < 16 → x.p.at (x.p.ip + W j) .exec = true := fun j l => by
  rw [h, OneCpu.W_add]; exact f.fetch (by omega) (by omega)
theorem fetch_old (F : A.Fine) (C : agree1 A t = true) (G : Mem I A t m) (H : Here A k m r g i s c1 c2 w x) {o : XOp} (e : (boot A)[k]? = some (.old o))
    (K : ∀ c ∈ A.uses o, rdN x.p.st.mem 8 (W c.1) = c.2 ∧ may (fun a => x.p.at a .read) 8 (W c.1) = true) : fetch x.p x.p.ip = some (o, W (A.loc (k + 1))) := by
  obtain ⟨l, hl, R⟩ := at_code C e G.code
  rw [H.ip]
  exact Decode.fetch_right (cs := A.uses o) R (by rw [H.mem]; exact hl) K
/-- **An instruction of `OneCpu.lean`** -/
theorem goes_old (F : A.Fine) (C : agree1 A t = true) (G : Mem I A t m) (H : Here A k m r g i s c1 c2 w x) {o : XOp} (e : (boot A)[k]? = some (.old o)) (io : o.io = false)
    (K : ∀ c ∈ A.uses o, rdN x.p.st.mem 8 (W c.1) = c.2 ∧ may (fun a => x.p.at a .read) 8 (W c.1) = true)
    (h : ∀ any d, Own x.p.port d → ∃ p, ({ x.p with port := d } : Proc).exec any (W (A.loc (k + 1))) o = some p ∧ p.prog = none ∧ Along I Q (x.with p)) : Goes I Q x := by
  have V := H.free G.tab
  obtain ⟨l1, l2⟩ := code_in F e
  have pt : ptab = KV + 16760832 := rfl
  have ex := no_ex (f := V) H.ip l1 l2
  obtain ⟨l, hl, R⟩ := at_code C e G.code
  have f : fetch x.p x.p.ip = some (o, W (A.loc (k + 1))) := by
    rw [H.ip]
    exact Decode.fetch_right (cs := A.uses o) R (by rw [H.mem]; exact hl) K
  have nx := next_none f
  have key : ∀ {d z}, Own x.p.port d → Move (x.uart d) z → ∃ p, z = some (x.with p) ∧ Along I Q (x.with p) := fun {d z} ow a => by
    have act : ∀ {u z'}, Act u (fetch (x.uart d).p) (x.uart d).p z' → ∃ any, z' = ({ x.p with port := d } : Proc).exec any (W (A.loc (k + 1))) o := fun {u z'} a => by
      have f' : fetch (x.uart d).p (x.uart d).p.ip = some (o, W (A.loc (k + 1))) := f
      have no : ∀ {o' n}, fetch (x.uart d).p (x.uart d).p.ip = some (o', n) → o' = o := fun h => by rw [f'] at h; cases h; rfl
      cases a with
      | plain any p c i => rw [f'] at c; cases c; exact ⟨any, rfl⟩
      | status p c => cases no c; cases io
      | fetch p c => cases no c; cases io
      | send p c => cases no c; cases io
      | arm p c => cases no c; cases io
      | wait _ _ _ p c => cases no c; cases io
      | early p c => cases no c; cases io
      | busy p c => cases no c; cases io
      | elsewhere p c => rcases c with ⟨c, _⟩ | ⟨c, _⟩ <;> (cases no c; cases io)
      | lost p c => rw [f'] at c; cases c
      | blind p n => exact absurd ex n
      | comp q l => exact absurd (H.prog.symm.trans q) nofun
      | write q => exact absurd (H.prog.symm.trans q) nofun
      | event q => exact absurd (H.prog.symm.trans q) nofun
      | astray q => exact absurd (H.prog.symm.trans q) nofun
      | dark q n => exact absurd (H.prog.symm.trans q) nofun
    cases a with
    | wait _ _ _ p c => rw [show fetch (x.uart d).p (x.uart d).p.ip = some (o, W (A.loc (k + 1))) from f] at c; cases c; cases io
    | run u p n _ a _ => obtain ⟨any, q⟩ := act a; obtain ⟨p', q', _, L⟩ := h any d ow; rw [q'] at q; cases q; exact ⟨_, rfl, L⟩
    | fail u p n _ a => obtain ⟨any, q⟩ := act a; obtain ⟨p', q', _, L⟩ := h any d ow; rw [q'] at q; cases q
    | wrong u p a q n => obtain ⟨any, q1⟩ := act a; obtain ⟨p', q', pn, L⟩ := h any d ow; rw [q'] at q1; cases q1; rw [pn] at q; cases q
    | sys p i => rw [show x.next = some _ from i] at nx; cases nx
    | blind p n => exact absurd ex n
    | comp q l => exact absurd (H.prog.symm.trans q) nofun
    | write q => exact absurd (H.prog.symm.trans q) nofun
    | event q e => exact absurd (H.prog.symm.trans q) nofun
    | ports q n => exact absurd (H.prog.symm.trans q) nofun
  refine ⟨⟨H.prog, H.cr3, by rw [H.mem]; exact G.tab⟩, by rw [H.mem]; exact G.inv, fun ⟨ow, a⟩ => ?_, ?_, fun y ⟨ow, a⟩ => ?_⟩
  · obtain ⟨_, q, _⟩ := key ow a; cases q
  · have ow := Trap.Entry.Port.Own.refl x.p.port
    obtain ⟨p, q, pn, _⟩ := h ⟨false, false, false, false⟩ _ ow
    have a : Act Trap.Entry.UserCode.ulay0 (fetch x.p) x.p (some p) := q ▸ .plain _ H.prog f io
    exact ⟨_, .mk ow (.run (x := x) _ H.prog nx (fun ⟨_, c⟩ => by rw [f] at c; cases c; cases io) a fun z => by rw [pn] at z; cases z)⟩
  · obtain ⟨_, q, L⟩ := key ow a; cases q; exact L
theorem go_old (F : A.Fine) (C : agree1 A t = true) (G : Mem I A t m) (H : Here A k m r g i s c1 c2 w x) {o : XOp} (e : (boot A)[k]? = some (.old o)) (io : o.io = false)
    (K : ∀ c ∈ A.uses o, rdN x.p.st.mem 8 (W c.1) = c.2 ∧ may (fun a => x.p.at a .read) 8 (W c.1) = true)
    (h : ∀ any d, Own x.p.port d → ∃ p, ({ x.p with port := d } : Proc).exec any (W (A.loc (k + 1))) o = some p ∧ p.prog = none ∧ Along I Q (x.with p)) : Along I Q x := (goes_old F C G H e io K h).along
/-- **`out`**, with a byte for the serial port that makes it interrupt -/
theorem go_arm (F : A.Fine) (C : agree1 A t = true) (G : Mem I A t m) (H : Here A k m r g i s c1 c2 w x) {p : Nat} (k0 : 1 ≤ k) (d3 : x.p.st.g 3 = W p) (e : (boot A)[k]? = some (.old .outb)) (ar : Trap.Entry.Port.Arms (p % 2 ^ 64 % 65536) (r.toNat % 256))
    (h : ∀ y, Here A (k + 1) m r g i s c1 c2 w y → Along I Q y) : Along I Q x := by
  have V := H.free G.tab
  obtain ⟨l1, l2⟩ := code_in F e
  have pt : ptab = KV + 16760832 := rfl
  have ex := no_ex (f := V) H.ip l1 l2
  obtain ⟨l, hl, R⟩ := at_code C e G.code
  have f : fetch x.p x.p.ip = some (.outb, W (A.loc (k + 1))) := by
    rw [H.ip]
    exact Decode.fetch_right (cs := []) R (by rw [H.mem]; exact hl) (fun _ h => by cases h)
  have nx := next_none f
  have ar : Trap.Entry.Port.Arms ((x.p.st.g 3).toNat % 65536) ((x.p.st.g 0).toNat % 256) := by rw [d3, H.rax, BitVec.toNat_ofNat]; exact ar
  have nd : (x.p.st.g 3).toNat % 65536 ≠ Trap.Entry.Port.dataPort := ar.other.1
  have act : ∀ {d u z'}, Act u (fetch (x.uart d).p) (x.uart d).p z' → z' = some { x.p with port := d, ip := W (A.loc (k + 1)) } := fun {d u z'} a => by
    have f' : fetch (x.uart d).p (x.uart d).p.ip = some (.outb, W (A.loc (k + 1))) := f
    cases a with
    | plain any p c i => rw [f'] at c; cases c; cases i
    | status p c => rw [f'] at c; cases c
    | fetch p c => rw [f'] at c; cases c
    | send p c a => exact absurd a nd
    | arm p c a => rw [f'] at c; cases c; rfl
    | wait _ _ _ p c => rw [f'] at c; cases c
    | early p c a => exact absurd a nd
    | busy p c a => exact absurd a nd
    | elsewhere p c => rcases c with ⟨c, _⟩ | ⟨_, c⟩; rw [f'] at c; cases c; exact absurd ar c
    | lost p c => rw [f'] at c; cases c
    | blind p n => exact absurd ex n
    | comp q l => exact absurd (H.prog.symm.trans q) nofun
    | write q => exact absurd (H.prog.symm.trans q) nofun
    | event q => exact absurd (H.prog.symm.trans q) nofun
    | astray q => exact absurd (H.prog.symm.trans q) nofun
    | dark q n => exact absurd (H.prog.symm.trans q) nofun
  have key : ∀ {d z}, Own x.p.port d → Move (x.uart d) z → z = some (x.with { x.p with port := d, ip := W (A.loc (k + 1)) }) := fun {d z} ow a => by
    cases a with
    | wait _ _ _ p c => rw [show fetch (x.uart d).p (x.uart d).p.ip = some (.outb, W (A.loc (k + 1))) from f] at c; cases c
    | run u p n _ a _ => cases act a; rfl
    | fail u p n _ a => cases act a
    | wrong u p a q n => cases act a; rw [show x.p.prog = none from H.prog] at q; cases q
    | sys p i => rw [show x.next = some _ from i] at nx; cases nx
    | blind p n => exact absurd ex n
    | comp q l => exact absurd (H.prog.symm.trans q) nofun
    | write q => exact absurd (H.prog.symm.trans q) nofun
    | event q e => exact absurd (H.prog.symm.trans q) nofun
    | ports q n => exact absurd (H.prog.symm.trans q) nofun
  refine .step ⟨H.prog, H.cr3, by rw [H.mem]; exact G.tab⟩ (by rw [H.mem]; exact G.inv) (fun ⟨ow, a⟩ => ?_) ?_ fun y ⟨ow, a⟩ => ?_
  · cases key ow a
  · exact ⟨_, .mk (Trap.Entry.Port.Own.refl x.p.port) (.run (x := x) Trap.Entry.UserCode.ulay0 H.prog nx (fun ⟨_, c⟩ => by rw [f] at c; cases c) (.arm H.prog f ar) fun z => by rw [show x.p.prog = none from H.prog] at z; cases z)⟩
  · cases key ow a
    exact h _ ⟨H.prog, rfl, H.cr3, fun _ => H.df k0, H.mem, H.rax, H.gdt, H.idt, H.tss, H.pic1, H.pic2, ow.wire.trans H.wire⟩
/-- a step of the kernel that doesn't fail is an instruction -/
theorem act_has {u : ULay} {code} {b b' : Proc} (p : b.prog = none) (a : Act u code b (some b')) : (code b.ip).isSome := by
  generalize e : some b' = z at a
  cases a with
  | plain any p c i => rw [c]; rfl
  | status p c => rw [c]; rfl
  | fetch p c => rw [c]; rfl
  | send p c => rw [c]; rfl
  | arm p c => rw [c]; rfl
  | wait _ _ _ p c => rw [c]; rfl
  | early p c => rw [c]; rfl
  | busy p c => rw [c]; rfl
  | elsewhere p c => rcases c with ⟨c, _⟩ | ⟨c, _⟩ <;> (rw [c]; rfl)
  | lost p c => cases e
  | blind p n => cases e
  | comp q l => rw [p] at q; cases q
  | write q => rw [p] at q; cases q
  | event q => rw [p] at q; cases q
  | astray q => rw [p] at q; cases q
  | dark q n => rw [p] at q; cases q
/-- **An instruction of Part 1** -/
theorem go_sys (F : A.Fine) (C : agree1 A t = true) (G : Mem I A t m) (H : Here A k m r g i s c1 c2 w x) {o : Sys} (e : (boot A)[k]? = some (.sys o))
    (h : ∀ d, Own x.p.port d → ∃ y, (x.uart d).sys (W (A.loc (k + 1))) o = some y ∧ Along I Q y) : Along I Q x := by
  have V := H.free G.tab
  obtain ⟨l1, l2⟩ := code_in F e
  have pt : ptab = KV + 16760832 := rfl
  have ex := no_ex (f := V) H.ip l1 l2
  obtain ⟨l, hl, R⟩ := at_code C e G.code
  obtain ⟨n, nx, en⟩ : ∃ n, x.next = some (o, n) ∧ x.p.ip + W n = W (A.loc (k + 1)) := by
    unfold right1 at R
    simp only [Bool.and_eq_true, decide_eq_true_eq] at R
    obtain ⟨len, R⟩ := R
    split at R
    · next j n q =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at R
      obtain ⟨en, rfl⟩ := R
      refine ⟨n, ?_, by rw [H.ip]; exact en⟩
      unfold Full.next
      rw [H.ip, H.mem]
      refine mono_sys _ _ _ (fun j v ev => ?_) _ q
      have := (List.getElem?_eq_some_iff.1 ev).1
      unfold bytes; rw [if_pos (by omega), OneCpu.W_add, hl j v ev]
    · cases R
  have key : ∀ {d z}, Own x.p.port d → Move (x.uart d) z → z = (x.uart d).sys (W (A.loc (k + 1))) o := fun {d z} ow a => by
    have nx' : (x.uart d).next = some (o, n) := nx
    cases a with
    | wait _ _ _ p c => rw [next_none c] at nx'; cases nx'
    | run u p n _ a _ => rw [nx'] at n; cases n
    | fail u p n _ a => rw [nx'] at n; cases n
    | wrong u p a q n' =>
      have f : (fetch (x.uart d).p (x.uart d).p.ip).isSome := by
        exact act_has p a
      obtain ⟨_, f⟩ := Option.isSome_iff_exists.1 f
      rw [next_none f] at nx'; cases nx'
    | sys p i =>
      rw [nx'] at i; cases i
      exact congrArg (fun a => (x.uart d).sys a o) en
    | blind p n => exact absurd ex n
    | comp q l => exact absurd (H.prog.symm.trans q) nofun
    | write q => exact absurd (H.prog.symm.trans q) nofun
    | event q e => exact absurd (H.prog.symm.trans q) nofun
    | ports q n => exact absurd (H.prog.symm.trans q) nofun
  refine .step ⟨H.prog, H.cr3, by rw [H.mem]; exact G.tab⟩ (by rw [H.mem]; exact G.inv) (fun ⟨ow, a⟩ => ?_) ?_ fun y ⟨ow, a⟩ => ?_
  · obtain ⟨_, q, _⟩ := h _ ow; have := key ow a; rw [q] at this; cases this
  · have ow := Trap.Entry.Port.Own.refl x.p.port
    obtain ⟨y, q, _⟩ := h _ ow
    refine ⟨y, .mk ow ?_⟩
    have := Move.sys (x := x.uart x.p.port) H.prog nx
    rw [show (x.uart x.p.port).p.ip + W n = _ from en, q] at this
    exact this
  · obtain ⟨y', q, L⟩ := h _ ow; have := key ow a; rw [q] at this; cases this; exact L
section
variable (F : A.Fine) (C : agree1 A t = true) (G : Mem I A t m) (H : Here A k m r g i s c1 c2 w x)
include F C G H
theorem go_cld (e : (boot A)[k]? = some (.old .cld)) (h : ∀ y, Here A (k + 1) m r g i s c1 c2 w y → Along I Q y) : Along I Q x :=
  go_old F C G H e rfl nofun fun _ d o => ⟨_, rfl, H.prog, h _ ⟨H.prog, rfl, H.cr3, fun _ => rfl, H.mem, H.rax, H.gdt, H.idt, H.tss, H.pic1, H.pic2, o.wire.trans H.wire⟩⟩
theorem go_mv (k0 : 1 ≤ k) {n : Nat} (e : (boot A)[k]? = some (mv n)) (l : n < 2 ^ 32) (h : ∀ y, Here A (k + 1) m (W n) g i s c1 c2 w y → Along I Q y) : Along I Q x :=
  go_old F C G H e rfl nofun fun _ d o => ⟨_, rfl, H.prog, h _ ⟨H.prog, rfl, H.cr3, fun _ => H.df k0, H.mem, by
    show ((W n).setWidth 32).setWidth 64 = W n
    refine BitVec.eq_of_toNat_eq ?_
    rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, OneCpu.W_nat (by omega)]; omega, H.gdt, H.idt, H.tss, H.pic1, H.pic2, o.wire.trans H.wire⟩⟩
/-- the three instructions that write one of these bytes -/
theorem go_port (k0 : 1 ≤ k) {p v : Nat} (e1 : (boot A)[k]? = some (.old (.op (.imm .l 3 (W p))))) (e2 : (boot A)[k + 1]? = some (mv v)) (e3 : (boot A)[k + 1 + 1]? = some (.old .outb)) (lp : p < 2 ^ 32) (l : v < 2 ^ 32)
    (ar : Trap.Entry.Port.Arms (p % 2 ^ 64 % 65536) (v % 256)) (h : ∀ y, Here A (k + 1 + 1 + 1) m (W v) g i s c1 c2 w y → Along I Q y) : Along I Q x := by
  have small : ∀ {n : Nat}, n < 2 ^ 32 → ((W n).setWidth 32).setWidth 64 = W n := fun {n} l => by
    refine BitVec.eq_of_toNat_eq ?_
    rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, OneCpu.W_nat (by omega)]; omega
  refine go_old F C G H e1 rfl nofun fun _ d o => ⟨_, rfl, H.prog, ?_⟩
  have H1 : Here A (k + 1) m r g i s c1 c2 w (x.with { x.p with port := d, st := x.p.st.put 3 ((W p).setWidth 32), ip := W (A.loc (k + 1)) }) :=
    ⟨H.prog, rfl, H.cr3, fun _ => H.df k0, H.mem, H.rax, H.gdt, H.idt, H.tss, H.pic1, H.pic2, o.wire.trans H.wire⟩
  refine go_old F C G H1 e2 rfl nofun fun _ d' o' => ⟨_, rfl, H1.prog, ?_⟩
  refine go_arm F C G (k := k + 1 + 1) (r := W v) (p := p) ⟨H1.prog, rfl, H1.cr3, fun _ => H1.df (by omega), H1.mem, small l, H1.gdt, H1.idt, H1.tss, H1.pic1, H1.pic2, o'.wire.trans H1.wire⟩ (by omega) (small lp) e3 ?_ h
  rw [OneCpu.W_nat (by omega)]; exact ar
theorem go_seg (k0 : 1 ≤ k) {j : Nat} (e : (boot A)[k]? = some (.sys (.seg j 0))) (z : r = W 0) (h : ∀ y, Here A (k + 1) m r g i s c1 c2 w y → Along I Q y) : Along I Q x :=
  go_sys F C G H e fun d o => ⟨_, if_pos (by show (x.p.st.g 0).toNat % _ = 0; rw [H.rax, z]; decide), h _ ⟨H.prog, rfl, H.cr3, fun _ => H.df k0, H.mem, H.rax, H.gdt, H.idt, H.tss, H.pic1, H.pic2, o.wire.trans H.wire⟩⟩
theorem goes_cr3 (k0 : 1 ≤ k) (e : (boot A)[k]? = some (.old (.cr3 0))) (z : r = W kcr3) (h : ∀ y, Here A (k + 1) m r g i s c1 c2 w y → Along I Q y) : Goes I Q x :=
  goes_old F C G H e rfl nofun fun _ d o => ⟨_, if_pos (by show (x.p.st.g 0).toNat % _ = 0 ∧ (x.p.st.g 0).toNat < _; rw [H.rax, z]; decide), H.prog, h _ ⟨H.prog, rfl, by show (x.p.st.g 0).toNat = _; rw [H.rax, z]; decide, fun _ => H.df k0, H.mem, H.rax, H.gdt, H.idt, H.tss, H.pic1, H.pic2, o.wire.trans H.wire⟩⟩
theorem go_cr3 (k0 : 1 ≤ k) (e : (boot A)[k]? = some (.old (.cr3 0))) (z : r = W kcr3) (h : ∀ y, Here A (k + 1) m r g i s c1 c2 w y → Along I Q y) : Along I Q x := (goes_cr3 F C G H k0 e z h).along
theorem go_store (k0 : 1 ≤ k) {a : Nat} (e : (boot A)[k]? = some (.old (.op (.store .q (abs a) 0)))) (ha : KV + 2097152 ≤ a ∧ a + 8 ≤ KV + 2 ^ 30) (h : ∀ y, Here A (k + 1) (wrN m 8 (W a) r.toNat) r g i s c1 c2 w y → Along I Q y) : Along I Q x :=
  have V := H.free G.tab
  have a0 : (abs a).at x.p.st = W a := by simp [Addr.at]
  go_old F C G H e rfl nofun fun any d o => ⟨{ x.p with port := d, st := { x.p.st with mem := wrN x.p.st.mem 8 (W a) (x.p.st.g 0).toNat }, ip := W (A.loc (k + 1)) }, by
      show (Machine.exec (x.p.env any) _ (.store .q (abs a) 0) x.p.st).map _ = _
      unfold Machine.exec
      dsimp only
      rw [a0, if_pos (show may (x.p.env any).wr 8 (W a) = true from V.write ha.1 ha.2)]; rfl,
    H.prog, h _ ⟨H.prog, rfl, H.cr3, fun _ => H.df k0, by show wrN x.p.st.mem 8 (W a) (x.p.st.g 0).toNat = _; rw [H.mem, H.rax], H.rax, H.gdt, H.idt, H.tss, H.pic1, H.pic2, o.wire.trans H.wire⟩⟩
theorem go_load (k0 : 1 ≤ k) {a : Nat} (e : (boot A)[k]? = some (.old (.op (.load .l false 0 (abs a))))) (ha : KV ≤ a ∧ a + 4 ≤ KV + 2 ^ 30) (h : ∀ r y, Here A (k + 1) m r g i s c1 c2 w y → Along I Q y) : Along I Q x :=
  have V := H.free G.tab
  have a0 : (abs a).at x.p.st = W a := by simp [Addr.at]
  go_old F C G H e rfl nofun fun any d o => ⟨{ x.p with port := d, st := x.p.st.put 0 (Machine.extend false (BitVec.ofNat (8 * 4) (rdN x.p.st.mem 4 (W a)))), ip := W (A.loc (k + 1)) }, by
      show (Machine.exec (x.p.env any) _ (.load .l false 0 (abs a)) x.p.st).map _ = _
      unfold Machine.exec
      dsimp only
      rw [a0, if_pos (show may (x.p.env any).rd 4 (W a) = true from V.read ha.1 ha.2)]; rfl,
    H.prog, h _ _ ⟨H.prog, rfl, H.cr3, fun _ => H.df k0, H.mem, rfl, H.gdt, H.idt, H.tss, H.pic1, H.pic2, o.wire.trans H.wire⟩⟩
theorem go_shr (k0 : 1 ≤ k) (e : (boot A)[k]? = some (.old (.op (.sh .shr .l 0 8)))) (h : ∀ r y, Here A (k + 1) m r g i s c1 c2 w y → Along I Q y) : Along I Q x :=
  go_old F C G H e rfl nofun fun any d o => ⟨_, rfl, H.prog, h _ _ ⟨H.prog, rfl, H.cr3, fun _ => H.df k0, H.mem, rfl, H.gdt, H.idt, H.tss, H.pic1, H.pic2, o.wire.trans H.wire⟩⟩
theorem go_out (k0 : 1 ≤ k) {p : Nat} {d1 d2 : Pic} (e : (boot A)[k]? = some (.sys (.out p))) (z : ∀ y : Full, y.pic1 = c1 → y.pic2 = c2 → y.port p (r.toNat % 256) = some { y with pic1 := d1, pic2 := d2 })
    (h : ∀ y, Here A (k + 1) m r g i s d1 d2 w y → Along I Q y) : Along I Q x :=
  go_sys F C G H e fun d o => ⟨{ (x.uart d).goto (W (A.loc (k + 1))) with pic1 := d1, pic2 := d2 }, by show ((x.uart d).port p ((x.p.st.g 0).toNat % 256)).map _ = _; rw [H.rax, z (x.uart d) H.pic1 H.pic2]; rfl,
    h _ ⟨H.prog, rfl, H.cr3, fun _ => H.df k0, H.mem, H.rax, H.gdt, H.idt, H.tss, rfl, rfl, o.wire.trans H.wire⟩⟩
omit F C in
/-- ten bytes with limit and address -/
theorem table_at {a b n : Nat} (h : Has m a (le 2 n ++ le 8 b)) (ln : n < 2 ^ 16) (lb : b < 2 ^ 64) (ha : KV ≤ a ∧ a + 10 ≤ KV + 2 ^ 30) : tableAt x.p ((abs a).at x.p.st) = some ⟨W b, n⟩ := by
  have V := H.free G.tab
  have a0 : (abs a).at x.p.st = W a := by simp [Addr.at]
  unfold tableAt
  rw [a0, if_pos (V.read ha.1 ha.2), H.mem]
  have e1 : rdN m 2 (W a) = n := has_num (k := 0) h (fun j lj => by rw [Nat.zero_add, List.getElem?_append_left (by rw [le_len]; omega)]; exact le_at 2 n j lj) ln
  have e2 : rdN m 8 (W a + 2) = b := by
    have : W a + 2 = W (a + 2) := OneCpu.W_add a 2
    rw [this]
    exact has_num (k := 2) h (fun j lj => by rw [List.getElem?_append_right (by rw [le_len]; omega), le_len, Nat.add_sub_cancel_left]; exact le_at 8 b j lj) lb
  rw [e1, e2]
theorem go_lgdt (k0 : 1 ≤ k) {a b n : Nat} (e : (boot A)[k]? = some (.sys (.lgdt (abs a)))) (l : Has m a (le 2 n ++ le 8 b)) (ln : n < 2 ^ 16) (lb : b < 2 ^ 64) (ha : KV ≤ a ∧ a + 10 ≤ KV + 2 ^ 30) (h : ∀ y, Here A (k + 1) m r ⟨W b, n⟩ i s c1 c2 w y → Along I Q y) : Along I Q x :=
  go_sys F C G H e fun d o => ⟨{ (x.uart d).goto (W (A.loc (k + 1))) with gdt := ⟨W b, n⟩ }, by show (tableAt x.p ((abs a).at x.p.st)).map _ = _; rw [table_at G H l ln lb ha]; rfl,
    h _ ⟨H.prog, rfl, H.cr3, fun _ => H.df k0, H.mem, H.rax, rfl, H.idt, H.tss, H.pic1, H.pic2, o.wire.trans H.wire⟩⟩
theorem go_lidt (k0 : 1 ≤ k) (e : (boot A)[k]? = some (lidt_ A)) (l : Has m (A.idtr - 6) ([4095 * 2 ^ 48, A.idt].flatMap (le 8))) (lb : A.idt < 2 ^ 64) (ha : KV + 6 ≤ A.idtr ∧ A.idtr + 10 ≤ KV + 2 ^ 30) (h : ∀ y, Here A (k + 1) m r g ⟨W A.idt, 4095⟩ s c1 c2 w y → Along I Q y) : Along I Q x := by
  have V := H.free G.tab
  have w1 := has_word l (i := 0) rfl (by decide)
  have w2 := has_word l (i := 1) rfl lb
  rw [Nat.mul_zero, Nat.add_zero] at w1
  rw [show A.idtr - 6 + 8 * 1 = A.idtr + 2 by omega] at w2
  exact go_old F C G H e rfl (fun c hc => by
      simp only [Book.uses, Book.words, List.mem_cons, List.not_mem_nil, or_false] at hc
      rw [H.mem]
      rcases hc with rfl | rfl
      · exact ⟨w1, V.read (by omega) (by omega)⟩
      · exact ⟨w2, V.read (by dsimp only; omega) (by dsimp only; omega)⟩)
    fun _ d o => ⟨_, rfl, H.prog, h _ ⟨H.prog, rfl, H.cr3, fun _ => H.df k0, H.mem, H.rax, H.gdt, rfl, H.tss, H.pic1, H.pic2, o.wire.trans H.wire⟩⟩
omit F C G H in
theorem ltr_at {y : Full} {n : Word} {b q v v' : Nat} (V : Free y.p) (k40 : (y.p.st.g 0).toNat % 2 ^ 16 = 40) (z : y.gdt = ⟨W b, 55⟩) (hb : KV + 2097152 ≤ b ∧ b + 56 ≤ KV + 2 ^ 30)
    (w1 : wd y.p.st.mem (b + 40) = v) (w2 : wd y.p.st.mem (b + 48) = v') (h1 : v / 2 ^ 40 % 256 = 0x89) (h2 : v / 2 ^ 48 % 256 = 0) (h3 : v % 2 ^ 16 = 103) (h5 : v' < 2 ^ 32) (h4 : v / 2 ^ 16 % 2 ^ 24 + v / 2 ^ 56 * 2 ^ 24 + v' * 2 ^ 32 = q) :
    y.sys n (.ltr 0) = some { y.goto n with p := { y.p with ip := n, st := { y.p.st with mem := wrN y.p.st.mem 1 (W (b + 45)) 0x8b } }, tss := ⟨W q, 103⟩ } := by
  have kv := OneCpu.kv_num
  have q0 : y.gdt.base + W ((y.p.st.g 0).toNat % 2 ^ 16) = W (b + 40) := by rw [z, k40]; exact OneCpu.W_add b 40
  have p8 : W (b + 40) + 8 = W (b + 48) := OneCpu.W_add (b + 40) 8
  have p5 : W (b + 40) + 5 = W (b + 45) := OneCpu.W_add (b + 40) 5
  unfold Full.sys
  dsimp only
  rw [q0, p8, p5, k40, z, if_pos ⟨by decide, by decide, by show _ ≤ 55; decide⟩, quad_at V (by omega) (by omega), quad_at V (by omega) (by omega), w1, w2]
  simp only [Option.bind_some]
  rw [if_pos ⟨h1, h2, h5, (V _ (by omega) (by omega) .write).trans (kmay_data (by omega) nofun)⟩, h3, h4]
omit F C G H in
/-- the descriptor of the task state segment, taken apart -/
theorem tss_bits (q : Nat) (h : q < 2 ^ 64) : ∀ v, v = 103 + q % 2 ^ 24 * 2 ^ 16 + 0x89 * 2 ^ 40 + q / 2 ^ 24 % 256 * 2 ^ 56 → v / 2 ^ 40 % 256 = 0x89 ∧ v / 2 ^ 48 % 256 = 0 ∧ v % 2 ^ 16 = 103 ∧ v / 2 ^ 16 % 2 ^ 24 + v / 2 ^ 56 * 2 ^ 24 + q / 2 ^ 32 * 2 ^ 32 = q := fun v e => by
  have b1 : v / 2 ^ 16 % 2 ^ 24 = q % 2 ^ 24 := by omega
  have b2 : v / 2 ^ 56 = q / 2 ^ 24 % 256 := by omega
  refine ⟨by omega, by omega, by omega, ?_⟩
  rw [b1, b2]; clear b1 b2 e; omega
theorem go_ltr (k0 : 1 ≤ k) {b q : Nat} (e : (boot A)[k]? = some (.sys (.ltr 0))) (z : r = W 40) (z' : g = ⟨W b, 55⟩) (hb : KV + 2097152 ≤ b ∧ b + 56 ≤ KV + 2 ^ 30) (lq : q < 2 ^ 64)
    (w1 : wd m (b + 40) = 103 + q % 2 ^ 24 * 2 ^ 16 + 0x89 * 2 ^ 40 + q / 2 ^ 24 % 256 * 2 ^ 56) (w2 : wd m (b + 48) = q / 2 ^ 32) (h : ∀ y, Here A (k + 1) (wrN m 1 (W (b + 45)) 0x8b) r g i ⟨W q, 103⟩ c1 c2 w y → Along I Q y) : Along I Q x :=
  go_sys F C G H e fun d o => have ⟨h1, h2, h3, h4⟩ := tss_bits q lq _ rfl
    ⟨_, ltr_at (y := x.uart d) (H.free G.tab) (by show (x.p.st.g 0).toNat % 2 ^ 16 = 40; rw [H.rax, z]; decide) (H.gdt.trans z') hb ((congrArg (wd · (b + 40)) H.mem).trans w1) ((congrArg (wd · (b + 48)) H.mem).trans w2) h1 h2 h3 (by omega) h4,
    h _ ⟨H.prog, rfl, H.cr3, fun _ => H.df k0, by show wrN x.p.st.mem 1 _ _ = _; rw [H.mem], H.rax, H.gdt, H.idt, rfl, H.pic1, H.pic2, o.wire.trans H.wire⟩⟩
end
end

/-! ### All of it -/
/-- the memory after the start-up code: the first entry of the kernel's own top table is 0, and the descriptor of the task state segment says that it is in use -/
def after (A : Book) (m : Word → BitVec 8) : Word → BitVec 8 := wrN (wrN m 8 (W ptab) 0) 1 (W (A.gdt + 45)) 0x8b
/-- **The start-up code begins**: it comes next, the kernel's own page tables are in use and in memory, and memory contains the code and its data as they are in the file.  Nothing is asked of other registers, of the direction flag, of GDTR, IDTR and TR, and of the interrupt controllers; but no interrupt comes before a program runs, so the flag for them has to be 0 -/
structure Begins (A : Book) (loc : Nat → Nat) (t : List (List Nat)) (x : Full) : Prop where
  prog : x.p.prog = none
  ip : x.p.ip = W A.code
  cr3 : x.p.cr3.toNat = kcr3
  tab : KTab (tabs x.p.st.mem)
  code : HasCode A t x.p.st.mem
  data : ∀ e ∈ A.data loc, Has x.p.st.mem e.1 e.2
/-- **What it leaves**: the next instruction is the one behind it; the direction flag is clear; the kernel's own page tables are in use; the tables for interrupts are right; and memory is as it was, but for nine bytes -/
structure Done (A : Book) (loc : Nat → Nat) (x0 x : Full) : Prop where
  prog : x.p.prog = none
  ip : x.p.ip = W (A.loc (boot A).length)
  cr3 : x.p.cr3.toNat = kcr3
  df : x.p.df = false
  mem : x.p.st.mem = after A x0.p.st.mem
  tab : KTab (tabs x.p.st.mem)
  regs : Regs A x
  idt : x.p.idtr = ⟨W A.idt, 4095⟩
  tabs : Tabs A loc x.p.st.mem
  wire : x.p.port.wire = x0.p.port.wire
theorem wr1_out {m : Word → BitVec 8} {a v : Nat} {x : Word} (h : a < 2 ^ 64) (o : x.toNat ≠ a) : wrN m 1 (W a) v x = m x := by
  unfold wrN
  have := x.isLt
  rw [← OneCpu.W_to x, OneCpu.W_sub (by omega) (by omega), OneCpu.W_to, if_neg (by split <;> omega)]
section
variable {A : Book} {loc : Nat → Nat} {t : List (List Nat)} {m : Word → BitVec 8} {x : Full}
/-- the bytes that change -/
theorem after_out (F : A.Fine) {x : Word} (h1 : x.toNat < ptab ∨ ptab + 8 ≤ x.toNat) (h2 : x.toNat ≠ A.gdt + 45) : after A m x = m x := by
  have k := OneCpu.kv_num
  have p : ptab = KV + 16760832 := rfl
  have := F.gdt
  unfold after
  rw [wr1_out (by omega) h2, OneCpu.wr_out (by omega) h1]
theorem has_keep {m m' : Word → BitVec 8} {a : Nat} {l : List Nat} (h : Has m a l) (big : a + l.length ≤ 2 ^ 64) (s : ∀ x : Word, a ≤ x.toNat → x.toNat < a + l.length → m' x = m x) : Has m' a l := fun j v e => by
  have := (List.getElem?_eq_some_iff.1 e).1
  rw [s _ (by rw [OneCpu.W_nat (by omega)]; omega) (by rw [OneCpu.W_nat (by omega)]; omega)]; exact h j v e
/-- if `m'` has the same bytes as `m`, but for the first entry of the top table, the page tables are still right -/
theorem tab_first {m m' : Word → BitVec 8} (T : KTab (tabs m)) (s : ∀ x : Word, ptab + 8 ≤ x.toNat → x.toNat < ptab + 12288 → m' x = m x) : KTab (tabs m') := by
  have k := OneCpu.kv_num
  have p : ptab = KV + 16760832 := rfl
  have key : ∀ q, 2095105 ≤ q → q < 2096640 → tabs m' q = tabs m q := fun q h1 h2 => by
    unfold OneCpu.tabs; rw [if_pos (by omega), if_pos (by omega)]
    exact OneCpu.rdN_congr 8 _ fun j l => s _ (by rw [OneCpu.W_nat (by omega)]; omega) (by rw [OneCpu.W_nat (by omega)]; omega)
  exact ⟨(key _ (by omega) (by omega)).trans T.top, (key _ (by omega) (by omega)).trans T.l3, fun i hi => (key _ (by omega) (by omega)).trans (T.l2 i hi), fun i hi n => (key _ (by omega) (by omega)).trans (T.no3 i hi n), fun i hi n => (key _ (by omega) (by omega)).trans (T.no4 i hi n)⟩
theorem code_keep (C : agree1 A t = true) (F : A.Fine) {m m' : Word → BitVec 8} (G : HasCode A t m) (s : ∀ x : Word, A.code ≤ x.toNat → x.toNat < A.loc (boot A).length → m' x = m x) : HasCode A t m' := fun i l e => by
  have k := OneCpu.kv_num
  have p : ptab = KV + 16760832 := rfl
  have c := F.code
  unfold agree1 at C
  simp only [Bool.and_eq_true, decide_eq_true_eq] at C
  obtain ⟨⟨⟨c1, c2⟩, c3⟩, _⟩ := C
  have lt := (List.getElem?_eq_some_iff.1 e).1
  have q : A.loc (i + 1) = A.loc i + l.length := by
    have : A.len[i]? = some l.length := by rw [← c3, List.getElem?_map, e]; rfl
    unfold Book.loc
    rw [List.take_add_one, this, List.sum_append]
    simp only [Option.toList_some, List.sum_singleton]; omega
  have := loc_le A (show i + 1 ≤ (boot A).length by omega)
  have : A.code ≤ A.loc i := by unfold Book.loc; omega
  exact has_keep (G i l e) (by omega) fun x h1 h2 => s x (by omega) (by omega)
theorem up {a : Nat} (h : a ≤ ptab) : a ≤ KV + 2 ^ 30 := Nat.le_trans h (Nat.add_le_add_left (by decide) KV)
theorem idt_len (loc : Nat → Nat) : (idtW loc).length = 512 := by
  have : ∀ l : List Nat, (l.flatMap fun v => gateW (loc (idt v).1) (idt v).2).length = 2 * l.length := fun l => by
    induction l with
    | nil => rfl
    | cons a l ih => rw [List.flatMap_cons, List.length_append, ih, List.length_cons]; show 2 + _ = _; omega
  exact (this _).trans (by rw [List.length_range])
/-- the first entry of the top table is 0 at the end -/
theorem shut_clear {m : Word → BitVec 8} : NoLow (tabs (wrN m 8 (W ptab) 0)) := by
  have k := OneCpu.kv_num
  unfold NoLow OneCpu.tabs
  rw [if_pos (by decide)]
  exact OneCpu.wd_same (a := ptab) (v := 0) (by decide) (by decide)
theorem shut_after (F : A.Fine) {m : Word → BitVec 8} : NoLow (tabs (after A m)) := by
  have k := OneCpu.kv_num
  have p : ptab = KV + 16760832 := rfl
  have := F.gdt
  refine Eq.trans ?_ (shut_clear (m := m))
  unfold OneCpu.tabs
  rw [if_pos (by decide), if_pos (by decide)]
  refine OneCpu.rdN_congr 8 (KV + 8 * (4092 * 512)) fun j l => ?_
  unfold after
  exact wr1_out (by omega) (by rw [OneCpu.W_nat (by omega)]; omega)
/-- **The start-up code does its work**, on every path, and nothing fails on the way; and all the time the kernel's own page tables are in use, and in memory.  There is a moment when it is about to write CR3 (for the second time, since Early.lean has done it once), and has cleared the entry for low addresses;
    from then on this entry is 0 -/
theorem boots_twice (F : A.Fine) (C : agree1 A t = true) (hl : ∀ i, loc i < 2 ^ 64) (B : Begins A loc t x) :
    Along (fun _ => True) (fun y => (y.p.prog = none ∧ ∃ r n, fetch y.p y.p.ip = some (.cr3 r, n)) ∧ Goes NoLow (Done A loc x) y) x := by
  obtain ⟨x0, e0⟩ : ∃ x0, x0 = x := ⟨x, rfl⟩
  have kv := OneCpu.kv_num
  have pt : ptab = KV + 16760832 := rfl
  have f1 := F.gdt; have f2 := F.idt; have f3 := F.tss; have f4 := F.gdtr; have f5 := F.idtr; have f6 := F.div; have f7 := F.top; have f9 := F.idle; have f10 := F.wake; have f8 := F.code
  have ap : ∀ a n, (a, n) ∈ [(A.code, A.loc (boot A).length - A.code), (A.idtr - 6, 16), (A.idt, 4096), (A.tss, 104), (A.idle, 640)] → a + n ≤ A.gdt ∨ A.gdt + 56 ≤ a := F.apart
  have a1 := ap _ _ (List.mem_cons_self); have a2 := ap (A.idtr - 6) 16 (by simp); have a3 := ap A.idt 4096 (by simp); have a4 := ap A.tss 104 (by simp); have a5 := ap A.idle 640 (by simp)
  have dt := B.data
  simp only [Book.data, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at dt
  obtain ⟨d1, d2, d3, d4, d5, d6, d7⟩ := dt
  -- the memory at the beginning, without the entry for low addresses, and at the end
  obtain ⟨m0, hm0⟩ : ∃ m0, m0 = x.p.st.mem := ⟨_, rfl⟩
  rw [← hm0] at d1 d2 d3 d4 d5 d6 d7
  obtain ⟨m1, hm1⟩ : ∃ m1, m1 = wrN m0 8 (W ptab) 0 := ⟨_, rfl⟩
  obtain ⟨m2, hm2⟩ : ∃ m2, m2 = wrN m1 1 (W (A.gdt + 45)) 0x8b := ⟨_, rfl⟩
  have s1 : ∀ z : Word, z.toNat < ptab ∨ ptab + 8 ≤ z.toNat → m1 z = m0 z := fun z h => by rw [hm1]; exact OneCpu.wr_out (by omega) h
  have s2 : ∀ z : Word, z.toNat ≠ A.gdt + 45 → m2 z = m1 z := fun z h => by rw [hm2]; exact wr1_out (by omega) h
  have s3 : ∀ z : Word, z.toNat < ptab ∨ ptab + 8 ≤ z.toNat → z.toNat ≠ A.gdt + 45 → m2 z = m0 z := fun z h h' => (s2 z h').trans (s1 z h)
  have e2 : m2 = after A x.p.st.mem := by rw [hm2, hm1, hm0]; rfl
  have G0 : Mem (fun _ => True) A t m0 := ⟨hm0 ▸ B.tab, hm0 ▸ B.code, trivial⟩
  have Gt : Mem (fun _ => True) A t m1 := ⟨tab_first G0.tab fun z h _ => s1 z (.inr h), code_keep C F G0.code fun z h1 h2 => s1 z (by omega), trivial⟩
  have G1 : Mem NoLow A t m1 := ⟨Gt.tab, Gt.code, by rw [hm1]; exact shut_clear⟩
  have G2 : Mem NoLow A t m2 := ⟨tab_first G1.tab fun z h _ => s2 z (by omega), code_keep C F G1.code fun z h1 h2 => s2 z (by omega), by rw [e2]; exact shut_after F⟩
  have gl : ((gdtW A).flatMap (le 8)).length = 56 := by rw [flat_len]; rfl
  have g1 : Has m1 A.gdt ((gdtW A).flatMap (le 8)) := has_keep d3 (by omega) fun z h1 h2 => s1 z (by omega)
  have w1 := has_word g1 (i := 5) rfl (by omega)
  have w2 := has_word g1 (i := 6) rfl (by omega)
  have rl : ([4095 * 2 ^ 48, A.idt].flatMap (le 8)).length = 16 := by rw [flat_len]; rfl
  have l2 : Has m2 (A.idtr - 6) ([4095 * 2 ^ 48, A.idt].flatMap (le 8)) := has_keep d2 (by omega) fun z h1 h2 => s3 z (by omega) (by omega)
  have il := idt_len loc
  have T : Tabs A loc m2 := by
    refine ⟨fun i v e h1 h2 => ?_, fun i v e => ?_, fun i v e => ?_, ?_, ?_⟩
    · refine (OneCpu.rdN_congr 8 _ fun j lj => s2 _ ?_).trans (has_word g1 e (gdt_fine A (by omega) e))
      rw [OneCpu.W_nat (by omega)]; omega
    · have li := (List.getElem?_eq_some_iff.1 e).1
      refine (OneCpu.rdN_congr 8 _ fun j lj => s3 _ ?_ ?_).trans (has_word d4 e (gate_fine hl e)) <;> rw [OneCpu.W_nat (by omega)] <;> omega
    · have li := (List.getElem?_eq_some_iff.1 e).1
      rw [idle_len] at li
      refine (OneCpu.rdN_congr 8 _ fun j lj => s3 _ ?_ ?_).trans (has_word d7 e (idle_fine f10 e)) <;> rw [OneCpu.W_nat (by omega)] <;> omega
    · refine (OneCpu.rdN_congr 8 _ fun j lj => s3 _ ?_ ?_).trans (has_num (k := 0) (n := 8) d5 (fun j lj => by rw [Nat.zero_add]; exact le_at 8 _ j lj) f7.2) <;> rw [OneCpu.W_nat (by omega)] <;> omega
    · refine (OneCpu.rdN_congr 2 _ fun j lj => s3 _ ?_ ?_).trans (has_num (k := 0) (n := 2) d6 (fun j lj => by rw [Nat.zero_add]; exact le_at 2 104 j lj) (by decide)) <;> rw [OneCpu.W_nat (by omega)] <;> omega
  have H : Here A 0 m0 (x.p.st.g 0) x.gdt x.p.idtr x.tss x0.pic1 x0.pic2 x.p.port.wire x := ⟨B.prog, by rw [B.ip]; unfold Book.loc; simp, B.cr3, fun h => absurd h (by decide), hm0.symm, rfl, rfl, rfl, rfl, by rw [e0], by rw [e0], rfl⟩
  refine go_cld F C G0 H rfl fun x H => ?_
  refine go_lgdt F C G0 H (by decide) rfl d1 (by decide) (by omega) ⟨f4.1, up f4.2⟩ fun x H => ?_
  refine go_mv F C G0 H (by decide) rfl (by decide) fun x H => ?_
  refine go_seg F C G0 H (by decide) rfl rfl fun x H => ?_
  refine go_seg F C G0 H (by decide) rfl rfl fun x H => ?_
  refine go_seg F C G0 H (by decide) rfl rfl fun x H => ?_
  refine go_seg F C G0 H (by decide) rfl rfl fun x H => ?_
  refine go_seg F C G0 H (by decide) rfl rfl fun x H => ?_
  refine go_store F C G0 H (by decide) rfl ⟨by decide, by decide⟩ fun x H => ?_
  rw [show wrN m0 8 (W ptab) (W 0).toNat = m1 from hm1.symm] at H
  refine go_mv F C Gt H (by decide) rfl (by decide) fun x H => ?_
  refine .here ⟨⟨H.prog, 0, _, fetch_old F C G1 H (o := .cr3 0) rfl fun _ h => by cases h⟩, ?_⟩
  refine goes_cr3 F C G1 H (by decide) rfl rfl fun x H => ?_
  refine go_mv F C G1 H (by decide) rfl (by decide) fun x H => ?_
  refine go_ltr F C G1 H (by decide) rfl rfl rfl ⟨f1.1, up f1.2⟩ (by omega) w1 w2 fun x H => ?_
  rw [← hm2] at H
  refine go_lidt F C G2 H (by decide) rfl l2 (by omega) ⟨f5.1, up f5.2⟩ fun x H => ?_
  refine go_mv F C G2 H (by decide) rfl (by decide) fun x H => ?_
  refine go_out (d1 := ⟨2, x0.pic1.base, 0⟩) (d2 := x0.pic2) F C G2 H (by decide) rfl (by rintro ⟨_, _, _, _, _⟩ rfl rfl; rfl) fun x H => ?_
  refine go_mv F C G2 H (by decide) rfl (by decide) fun x H => ?_
  refine go_out (d1 := ⟨2, x0.pic1.base, 0⟩) (d2 := ⟨2, x0.pic2.base, 0⟩) F C G2 H (by decide) rfl (by rintro ⟨_, _, _, _, _⟩ rfl rfl; rfl) fun x H => ?_
  refine go_mv F C G2 H (by decide) rfl (by decide) fun x H => ?_
  refine go_out (d1 := ⟨3, 32, 0⟩) (d2 := ⟨2, x0.pic2.base, 0⟩) F C G2 H (by decide) rfl (by rintro ⟨_, _, _, _, _⟩ rfl rfl; rfl) fun x H => ?_
  refine go_mv F C G2 H (by decide) rfl (by decide) fun x H => ?_
  refine go_out (d1 := ⟨3, 32, 0⟩) (d2 := ⟨3, 40, 0⟩) F C G2 H (by decide) rfl (by rintro ⟨_, _, _, _, _⟩ rfl rfl; rfl) fun x H => ?_
  refine go_mv F C G2 H (by decide) rfl (by decide) fun x H => ?_
  refine go_out (d1 := ⟨4, 32, 0⟩) (d2 := ⟨3, 40, 0⟩) F C G2 H (by decide) rfl (by rintro ⟨_, _, _, _, _⟩ rfl rfl; rfl) fun x H => ?_
  refine go_mv F C G2 H (by decide) rfl (by decide) fun x H => ?_
  refine go_out (d1 := ⟨4, 32, 0⟩) (d2 := ⟨4, 40, 0⟩) F C G2 H (by decide) rfl (by rintro ⟨_, _, _, _, _⟩ rfl rfl; rfl) fun x H => ?_
  refine go_mv F C G2 H (by decide) rfl (by decide) fun x H => ?_
  refine go_out (d1 := ⟨0, 32, 0⟩) (d2 := ⟨4, 40, 0⟩) F C G2 H (by decide) rfl (by rintro ⟨_, _, _, _, _⟩ rfl rfl; rfl) fun x H => ?_
  refine go_mv F C G2 H (by decide) rfl (by decide) fun x H => ?_
  refine go_out (d1 := ⟨0, 32, 0⟩) (d2 := ⟨0, 40, 0⟩) F C G2 H (by decide) rfl (by rintro ⟨_, _, _, _, _⟩ rfl rfl; rfl) fun x H => ?_
  refine go_mv F C G2 H (by decide) rfl (by decide) fun x H => ?_
  refine go_out (d1 := ⟨0, 32, 0xee⟩) (d2 := ⟨0, 40, 0⟩) F C G2 H (by decide) rfl (by rintro ⟨_, _, _, _, _⟩ rfl rfl; rfl) fun x H => ?_
  refine go_mv F C G2 H (by decide) rfl (by decide) fun x H => ?_
  refine go_out (d1 := ⟨0, 32, 0xee⟩) (d2 := ⟨0, 40, 0xff⟩) F C G2 H (by decide) rfl (by rintro ⟨_, _, _, _, _⟩ rfl rfl; rfl) fun x H => ?_
  refine go_mv F C G2 H (by decide) rfl (by decide) fun x H => ?_
  refine go_out (d1 := ⟨0, 32, 0xee⟩) (d2 := ⟨0, 40, 0xff⟩) F C G2 H (by decide) rfl (by rintro ⟨_, _, _, _, _⟩ rfl rfl; rfl) fun x H => ?_
  refine go_load F C G2 H (by decide) rfl ⟨f6.1, up f6.2⟩ fun r x H => ?_
  refine go_out F C G2 H (by decide) rfl (by rintro ⟨_, _, _, _, _⟩ rfl rfl; rfl) fun x H => ?_
  refine go_shr F C G2 H (by decide) rfl fun r x H => ?_
  refine go_out F C G2 H (by decide) rfl (by rintro ⟨_, _, _, _, _⟩ rfl rfl; rfl) fun x H => ?_
  refine go_port F C G2 H (by decide) rfl rfl rfl (by decide) (by decide) (.inl ⟨by decide, by decide⟩) fun x H => ?_
  refine go_port F C G2 H (by decide) rfl rfl rfl (by decide) (by decide) (.inr ⟨by decide, by decide⟩) fun x H => ?_
  exact .here ⟨H.prog, H.ip, H.cr3, H.df (by decide), H.mem.trans e2, by rw [H.mem]; exact G2.tab, ⟨H.gdt, H.tss, H.pic1, H.pic2⟩, H.idt, by rw [H.mem]; exact T, H.wire⟩
/-- ... all of it as one way -/
theorem boots_along (F : A.Fine) (C : agree1 A t = true) (hl : ∀ i, loc i < 2 ^ 64) (B : Begins A loc t x) : Along (fun _ => True) (Done A loc x) x :=
  (boots_twice F C hl B).bind fun _ h => h.2.along.imp fun _ _ => trivial
/-- **The start-up code does its work**, on every path, and nothing fails on the way -/
theorem boots (F : A.Fine) (C : agree1 A t = true) (hl : ∀ i, loc i < 2 ^ 64) (B : Begins A loc t x) : Leads (Done A loc x) x := (boots_along F C hl B).leads
end
end StartUp
#print axioms StartUp.step_same
#print axioms StartUp.step_there
#print axioms StartUp.boots
#print axioms StartUp.boots_twice
#print axioms StartUp.code_locked
