-- SPDX-License-Identifier: Apache-2.0
/-
  One processor and one memory for all of the kernel's code: that of the compiler, and the kernel's own, `user`, `putc`, `getc` and `rest`.

  `Machine.lean` has the compiler's instructions, on registers of 64 bits and one memory of bytes.  `UserCode.lean` and `Port.lean` have the kernel's own code, on numbers and on a memory in parts: the kernel's structure, the stacks, the rest.
  Here both run on the first of these memories.  All that `user` and the other two need is instructions of `Machine.lean`, except `cld`, a write to CR3, `iretq`, `in`, `out`, `lidt`, and `sti` with `hlt`, which are added.  The page tables are bytes of the same memory: every access and every instruction fetched is
  translated by the tables that CR3 names, as they are at this moment, the kernel's own ones in frames 4092 to 4094 included.  A program in user mode computes anything, writes single bytes where its page tables allow it, and is interrupted at any time; the port does what it likes between any two steps.

    Part 1  bytes and words                        Part 6  compiled code on the same machine
    Part 2  the machine (`Proc`, `Act`, `Go`)      Part 7  `putc`, `getc` and `rest`
    Part 3  the code of `user`, the same state     Part 8  what the caller finds
            in both models (`Same`)                Part 9  the hypotheses can be met
    Part 4  every instruction; programs
    Part 5  one call of `user`

  Main theorems.  `user_run`, `Inside.safe`: whatever happens in a call of `user`, no step fails, there is a next one, and what the bytes show is a state of `UserCode.lean` with the same history, so that all theorems there and in `Trap.lean` hold for it.  `user_ends`, `user_interrupted`: it gets to a program, and back after an interrupt.
  `Back.caller`, `Back.rest`: when it returns, compiled code finds rsp, its registers, the page tables, and every byte that isn't in the kernel's structure, `user`'s own, or in its part of the stack; that was an assumption before (`Rest` in asm/KernelUser.lean).
  `code_locked`, `write_fails`, `fetch_fails`: the page tables let the kernel execute only the first two megabytes and write only behind them, so no instruction of the kernel changes its code, whatever it is.
  `io_run`, `Doing.safe`, `io_returns`: the same for `putc`, `getc` and `rest`; `io_halts`: while `rest` waits, the processor halts.  `compiled_go`: where compiled code has a next step in the model of `Machine.lean`, this machine makes it, through the kernel's page tables, and nothing else can happen.  `possible`: all hypotheses can be met.
  Trusted: Part 2, on top of `Machine.lean`; `idt`, `legal` in Entry.lean, `walk` in Paging.lean, and the port in Port.lean.  Not covered: that the processor may remember translations (`TlbBytes.lean` adds that, on top of `StartUp.lean`).
-/
import Port
import Machine

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace OneCpu
open MIR X86 MIR.Calls MIR.Calls.Paging MIR.Calls.Paging.Process
open MIR.Calls.Paging.Process.Trap (Reached Life Io storeRegs loadRegs Mach cpuWrite)
open MIR.Calls.Paging.Process.Trap.Entry (legal Cpu Instr Lay Mode Event Sees kcr3 fr idt ucs uss word deliver UStep Fine)
open MIR.Calls.Paging.Process.Trap.Entry.UserCode (UInstr ULay ucode uexec Called Kept Phase Hist Round Saved Stable Begins)
open MIR.Calls.Paging.Process.Trap.Entry
open MIR.Calls.Paging.Process.Trap.Entry.Port (Uart Own Says PLay PInstr pcode dataPort statusPort Arms Roomy below)
open FailKAT (Heap)
open Machine (Word Reg Flags Env rdN wrN may)

/-! ## Part 1. Bytes and words -/
abbrev W (n : Nat) : Word := BitVec.ofNat 64 n
/-- the word at an address, as a number -/
abbrev wd (m : Word → BitVec 8) (a : Nat) : Nat := rdN m 8 (W a)
theorem W_nat {p : Nat} (h : p < 2 ^ 64) : (W p).toNat = p := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt h
theorem W_add (p j : Nat) : W p + W j = W (p + j) := (BitVec.ofNat_add p j).symm
theorem W_to (x : Word) : W x.toNat = x := by simp
theorem W_sub {p q : Nat} (hp : p < 2 ^ 64) (hq : q < 2 ^ 64) : (W p - W q).toNat = if q ≤ p then p - q else 2 ^ 64 + p - q := by
  rw [BitVec.toNat_sub, W_nat hp, W_nat hq]; split <;> omega
theorem rdN_lt (m : Word → BitVec 8) : ∀ n a, rdN m n a < 256 ^ n
  | 0, _ => Nat.one_pos
  | n + 1, a => by have := (m a).isLt; have := rdN_lt m n (a + 1); unfold rdN; rw [Nat.pow_succ]; omega
theorem wd_lt (m a) : wd m a < 2 ^ 64 := rdN_lt m 8 _
theorem rdN_congr {m m' : Word → BitVec 8} : ∀ (n a : Nat), (∀ j, j < n → m (W (a + j)) = m' (W (a + j))) → rdN m n (W a) = rdN m' n (W a)
  | 0, _, _ => rfl
  | n + 1, a, h => by
    unfold rdN
    rw [show m (W a) = m' (W a) from h 0 (Nat.succ_pos _), show W a + 1 = W (a + 1) from W_add a 1, rdN_congr (m := m) (m' := m') n (a + 1) fun j l => by have := h (j + 1) (by omega); rwa [show a + (j + 1) = a + 1 + j by omega] at this]
/-- the bytes of a number, one after the other -/
theorem rdN_of {m : Word → BitVec 8} : ∀ (n a v : Nat), v < 256 ^ n → (∀ j, j < n → m (W (a + j)) = BitVec.ofNat 8 (v / 256 ^ j)) → rdN m n (W a) = v
  | 0, a, v, h, _ => by have : v < 1 := h; unfold rdN; omega
  | n + 1, a, v, h, e => by
    unfold rdN
    rw [show W a + 1 = W (a + 1) from W_add a 1, rdN_of n (a + 1) (v / 256) (by rw [Nat.pow_succ] at h; omega) fun j l => by
      rw [show a + 1 + j = a + (j + 1) by omega, e (j + 1) (by omega), Nat.pow_succ, Nat.mul_comm, Nat.div_div_eq_div_mul],
      show m (W a) = _ from e 0 (Nat.succ_pos _), BitVec.toNat_ofNat]
    simp; omega
theorem wr_in {m : Word → BitVec 8} {a j v : Nat} (h : a + 8 < 2 ^ 64) (l : j < 8) : wrN m 8 (W a) v (W (a + j)) = BitVec.ofNat 8 (v / 256 ^ j) := by
  unfold wrN; rw [W_sub (by omega) (by omega), if_pos (Nat.le_add_right a j), Nat.add_sub_cancel_left, if_pos l]
/-- a byte that isn't written -/
theorem wr_out {m : Word → BitVec 8} {a v : Nat} {x : Word} (h : a + 8 < 2 ^ 64) (o : x.toNat < a ∨ a + 8 ≤ x.toNat) : wrN m 8 (W a) v x = m x := by
  unfold wrN
  have := x.isLt
  rw [← W_to x, W_sub (by omega) (by omega), W_to, if_neg (by split <;> omega)]
theorem wd_same {m : Word → BitVec 8} {a v : Nat} (h : a + 8 < 2 ^ 64) (l : v < 2 ^ 64) : wd (wrN m 8 (W a) v) a = v := rdN_of 8 a v l fun _ => wr_in h
theorem wd_other {m : Word → BitVec 8} {a b v : Nat} (h : a + 8 < 2 ^ 64) (h' : b + 8 < 2 ^ 64) (o : b + 8 ≤ a ∨ a + 8 ≤ b) : wd (wrN m 8 (W a) v) b = wd m b :=
  rdN_congr 8 b fun j l => wr_out h (by rw [W_nat (by omega)]; omega)
theorem wd_upd {m : Word → BitVec 8} {a b v : Nat} (h : a + 8 < 2 ^ 64) (h' : b + 8 < 2 ^ 64) (l : v < 2 ^ 64) (o : b = a ∨ b + 8 ≤ a ∨ a + 8 ≤ b) : wd (wrN m 8 (W a) v) b = if b = a then v else wd m b := by
  split
  · rename_i e; subst e; exact wd_same h l
  · exact wd_other h h' (by omega)
theorem may_W {f : Word → Bool} : ∀ (n p : Nat), (∀ j, j < n → f (W (p + j)) = true) → may f n (W p) = true
  | 0, _, _ => rfl
  | n + 1, p, h => by
    unfold may
    rw [show f (W p) = true from h 0 (Nat.succ_pos _), show W p + 1 = W (p + 1) from W_add p 1, may_W n (p + 1) fun j l => by have := h (j + 1) (Nat.succ_lt_succ l); rwa [show p + (j + 1) = p + 1 + j by omega] at this]
    rfl

/-! ## Part 2. The machine -/
/-- **The physical memory, as the processor's page walks see it**: one gigabyte, which the kernel has at `KV`.  Word `k` of it is the eight bytes at `KV + 8 * k` -/
def tabs (m : Word → BitVec 8) : PMem := fun k => if k < 2 ^ 27 then wd m (KV + 8 * k) else 0
/-- a table that a register of the processor names: address and limit (the last byte that belongs to the table) -/
structure Table where
  base : Word
  limit : Nat
  deriving DecidableEq
/-- the interrupt tables of the layout: the usual one, and the one for waiting -/
def _root_.MIR.Calls.Paging.Process.Trap.Entry.UserCode.ULay.mainT (u : ULay) : Table := ⟨W u.main.1, u.main.2⟩
def _root_.MIR.Calls.Paging.Process.Trap.Entry.UserCode.ULay.idleT (u : ULay) : Table := ⟨W u.idle.1, u.idle.2⟩
/-- an instruction: one of `Machine.lean`; or one that only a kernel uses: `cld`, which stands for `cld` and `clac` together, a register to CR3, `iretq`, a byte from the port dx to al and from al to the port dx; `lidt`, with the table that it finds in memory; and `sti` and `hlt` together: interrupts are let in, and the processor halts until one comes.
    (These two are one instruction here, since after `sti` the processor lets no interrupt in before the next instruction has been executed.  So the interrupt can't come before `hlt`, and be missed) -/
inductive XOp | op (o : Machine.Op) | cld | cr3 (r : Reg) | iretq | inb | outb | lidt (t : Table) | wait
/-- **The state**: registers, flags and memory as in `Machine.lean`; `df`: the direction flag or AC is set (as in Entry.lean); CR3; the address of the next instruction; `prog`: nothing while the kernel runs, and rflags while a program runs; the serial port; and IDTR, the interrupt table in use -/
structure Proc where
  st : Machine.St
  df : Bool
  cr3 : Word
  ip : Word
  prog : Option Word
  port : Uart
  idtr : Table
/-- the page tables that CR3 names let the kernel get at the byte `a`, and it is where the kernel has it: in the gigabyte that there is, which the kernel has at `KV` -/
def Proc.at (s : Proc) (a : Word) (acc : Acc) : Bool := decide (KV ≤ a.toNat ∧ a.toNat < KV + 2 ^ 30) && kern (tabs s.st.mem) (s.cr3.toNat / 4096) a.toNat acc == some (a.toNat - KV)
theorem Proc.at_iff {s : Proc} {a : Word} {acc : Acc} : s.at a acc = true ↔ (KV ≤ a.toNat ∧ a.toNat < KV + 2 ^ 30) ∧ kern (tabs s.st.mem) (s.cr3.toNat / 4096) a.toNat acc = some (a.toNat - KV) := by
  unfold Proc.at; rw [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
def Proc.env (s : Proc) (any : Flags) : Env := ⟨fun a => s.at a .read, fun a => s.at a .write, any⟩
/-- the return to user mode: five words from the stack.  The processor faults if the address isn't canonical or the selectors are wrong -/
def Proc.iret (s : Proc) : Option Proc :=
  let w := fun i => rdN s.st.mem 8 (s.st.g 7 + W (8 * i))
  if may (fun a => s.at a .read) 40 (s.st.g 7) ∧ w 0 < 2 ^ 47 ∧ w 1 = ucs ∧ legal (w 2) ∧ w 4 = uss then some { s with st := s.st.put 7 (W (w 3)), ip := W (w 0), prog := some (W (w 2)) } else none
/-- what depends on something outside -/
def XOp.io : XOp → Bool | .inb | .outb | .wait => true | _ => false
/-- **What an instruction does** that has nothing to do with the port; `n` is the address behind it; `none` is a fault -/
def Proc.exec (s : Proc) (any : Flags) (n : Word) : XOp → Option Proc
  | .op o => (Machine.exec (s.env any) n o s.st).map fun x => { s with st := x.1, ip := x.2 }
  | .cld => some { s with df := false, ip := n }
  | .cr3 r => if (s.st.g r).toNat % 4096 = 0 ∧ (s.st.g r).toNat < 2 ^ 52 then some { s with cr3 := s.st.g r, ip := n } else none
  | .iretq => s.iret
  | .lidt t => some { s with idtr := t, ip := n }
  | _ => none
/-- the low byte of a register is replaced -/
def Proc.al (s : Proc) (b : Nat) : Machine.St := s.st.put 0 (W (Trap.Entry.Port.low (s.st.g 0).toNat b))
/-- **The processor enters the kernel**, as `deliver` in Entry.lean says, on bytes.  `top` is the stack for interrupts, `loc` says where the kernel's code is -/
def Proc.deliver (u : ULay) (s : Proc) (f : Word) (e : Event) (cs ss err : Word) : Proc :=
  let t := u.int.top
  let k := wrN (wrN (wrN (wrN (wrN s.st.mem 8 (W (t - 8)) ss.toNat) 8 (W (t - 16)) (s.st.g 7).toNat) 8 (W (t - 24)) f.toNat) 8 (W (t - 32)) cs.toNat) 8 (W (t - 40)) s.ip.toNat
  { s with
    st := ⟨fun r => if r = 7 then (if e.vec.2 then W (t - 48) else W (t - 40)) else s.st.g r, ⟨f.toNat.testBit 6, f.toNat.testBit 0, f.toNat.testBit 7, f.toNat.testBit 11⟩, if e.vec.2 then wrN k 8 (W (t - 48)) err.toNat else k⟩
    df := f.toNat.testBit 10 || f.toNat.testBit 18, ip := W (u.int.loc (idt e.vec.1).1), prog := none }
/-- **An interrupt while the kernel waits**: it doesn't come from a program, so the processor stays on the stack in use, makes rsp a multiple of 16 there, saves ss, rsp, rflags, cs and `n`, the address behind `hlt`, and goes on at `loc`, with interrupts off again.  Three of these words may be anything here -/
def Proc.nest (s : Proc) (loc n f cs ss : Word) : Proc :=
  let t := (s.st.g 7).toNat / 16 * 16
  { s with
    st := ⟨fun r => if r = 7 then W (t - 40) else s.st.g r, s.st.fl, wrN (wrN (wrN (wrN (wrN s.st.mem 8 (W (t - 8)) ss.toNat) 8 (W (t - 16)) (s.st.g 7).toNat) 8 (W (t - 24)) f.toNat) 8 (W (t - 32)) cs.toNat) 8 (W (t - 40)) n.toNat⟩
    ip := loc }
/-- ... if the interrupt table for waiting is loaded, all of whose entries lead to `u.wake`, and the stack can be written.  Otherwise it would report an exception, or go on as if it came from a program -/
def Proc.halt (u : ULay) (s : Proc) (n f cs ss : Word) : Option Proc :=
  if s.idtr = u.idleT ∧ 48 ≤ (s.st.g 7).toNat ∧ may (fun a => s.at a .write) 40 (W ((s.st.g 7).toNat / 16 * 16 - 40)) then some (s.nest (W u.wake) n f cs ss) else none
/-- the memory after a program has tried to write the byte `b` at `va`; its page tables, which are in this memory too, say where that is, and whether it may -/
def poke (m : Word → BitVec 8) (root : Nat) (va : Word) (b : BitVec 8) : Word → BitVec 8 :=
  match user (tabs m) root va.toNat .write with | some pa => if pa < 2 ^ 30 then fun x => if x = W (KV + pa) then b else m x else m | none => m
/-- the kernel's instructions with their addresses -/
abbrev XCode := Word → Option (XOp × Word)
/-- **One step**, while the port does nothing on its own; `none` is a fault, or something else that must never happen -/
inductive Act (u : ULay) (code : XCode) : Proc → Option Proc → Prop
  -- the kernel
  | plain {s o n} (any : Flags) : s.prog = none → code s.ip = some (o, n) → o.io = false → Act u code s (s.exec any n o)
  | status {s n b} : s.prog = none → code s.ip = some (.inb, n) → (s.st.g 3).toNat % 65536 = statusPort → Says s.port b → Act u code s (some { s with st := s.al b, ip := n })
  | fetch {s n} {c : Fin 256} : s.prog = none → code s.ip = some (.inb, n) → (s.st.g 3).toNat % 65536 = dataPort → s.port.got = some c →
      Act u code s (some { s with st := s.al c, ip := n, port := { s.port with got := none, wire := s.port.wire ++ [.inp c] } })
  | send {s n} : s.prog = none → code s.ip = some (.outb, n) → (s.st.g 3).toNat % 65536 = dataPort → s.port.free = true →
      Act u code s (some { s with ip := n, port := { s.port with free := false, wire := s.port.wire ++ [.out ((s.st.g 0).toNat % 256)] } })
  -- otherwise the port does what it did before.  When it interrupts isn't said: `event` allows it at any moment
  | arm {s n} : s.prog = none → code s.ip = some (.outb, n) → Arms ((s.st.g 3).toNat % 65536) ((s.st.g 0).toNat % 256) → Act u code s (some { s with ip := n })
  -- the processor halts, and an interrupt comes.  When, isn't said
  | wait {s n} (f cs ss : Word) : s.prog = none → code s.ip = some (.wait, n) → Act u code s (s.halt u n f cs ss)
  | early {s n} : s.prog = none → code s.ip = some (.inb, n) → (s.st.g 3).toNat % 65536 = dataPort → s.port.got = none → Act u code s none
  | busy {s n} : s.prog = none → code s.ip = some (.outb, n) → (s.st.g 3).toNat % 65536 = dataPort → s.port.free = false → Act u code s none
  | elsewhere {s n} : s.prog = none → (code s.ip = some (.inb, n) ∧ (s.st.g 3).toNat % 65536 ≠ statusPort ∨ code s.ip = some (.outb, n) ∧ ¬ Arms ((s.st.g 3).toNat % 65536) ((s.st.g 0).toNat % 256)) → (s.st.g 3).toNat % 65536 ≠ dataPort → Act u code s none
  | lost {s} : s.prog = none → code s.ip = none → Act u code s none
  -- an instruction has at most 15 bytes
  | blind {s} : s.prog = none → ¬ (∀ j, j < 16 → s.at (s.ip + W j) .exec = true) → Act u code s none
  -- a program: it computes anything, or writes a byte, or is interrupted
  | comp {s f g ip f'} : s.prog = some f → legal f'.toNat = true → Act u code s (some { s with st := { s.st with g := g }, ip := ip, prog := some f' })
  | write {s f va b} : s.prog = some f → Act u code s (some { s with st := { s.st with mem := poke s.st.mem (s.cr3.toNat / 4096) va b } })
  | event {s f e cs ss err} : s.prog = some f → s.idtr = u.mainT → e.ok → Act u code s (some (s.deliver u f e cs ss err))
  -- a program runs, and an interrupt would lead to another place, since the usual interrupt table isn't loaded
  | astray {s f} : s.prog = some f → s.idtr ≠ u.mainT → Act u code s none
  -- a program runs, and the processor couldn't enter the kernel, or the kernel would have other rights than `kmay` says
  | dark {s f} : s.prog = some f → ¬ (∀ a, a < 2 ^ 30 → ∀ acc, kern (tabs s.st.mem) (s.cr3.toNat / 4096) (KV + a) acc = if kmay a acc then some a else none) → Act u code s none
/-- **A step of the machine.**  Before it, the port may have done something on its own -/
inductive Go (u : ULay) (code : XCode) (s : Proc) : Option Proc → Prop
  | mk {d o} : Own s.port d → Act u code { s with port := d } o → Go u code s o

/-- only `lidt` changes the interrupt table in use -/
theorem act_idt {u : ULay} {code : XCode} {s s' : Proc} (no : ∀ t n, code s.ip ≠ some (.lidt t, n)) (g : Act u code s (some s')) : s'.idtr = s.idtr := by
  generalize e : some s' = o at g
  cases g with
  | @plain i n any _ c _ =>
    cases i with
    | op o => obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 e.symm; rfl
    | cld => cases e; rfl
    | cr3 r => have e : _ = if _ then _ else _ := e; split at e <;> cases e; rfl
    | iretq => have e : _ = if _ then _ else _ := e; split at e <;> cases e; rfl
    | lidt t => exact absurd c (no _ _)
    | _ => cases e
  | wait => have e : _ = if _ then _ else _ := e; split at e <;> cases e; rfl
  | _ => cases e <;> rfl

/-! ## Part 3. The code of `user` in this machine -/
/-- a register's number -/
abbrev R (r : Nat) : Reg := ⟨r % 16, Nat.mod_lt _ (by decide)⟩
/-- an address that is a number -/
abbrev abs (a : Nat) : Machine.Addr := ⟨none, none, W a⟩
/-- an instruction of `Entry.lean` or `UserCode.lean`, as the printers write it.  (`call`, `hlt` and three others don't occur in the code of `user`.) -/
def tr (u : ULay) : UInstr → Option XOp
  | .old (.push n) => some (.op (.pushi (W n)))
  | .old (.pushm c) => some (.op (.pushm (abs (u.int.kv + 8 * c))))
  | .old (.pop r) => some (.op (.pop (R r)))
  | .old (.st c r) => some (.op (.store .q (abs (u.int.kv + 8 * c)) (R r)))
  | .old (.ld r c) => some (.op (.load .q false (R r) (abs (u.int.kv + 8 * c))))
  | .old .cld => some .cld
  | .old (.jmp l) => some (.op (.jmp (W (u.int.loc l))))
  | .old (.imm r n) => some (.op (.imm .q (R r) (W n)))
  | .old (.shl r n) => some (.op (.sh .shl .q (R r) n))
  | .old (.cr3 r) => some (.cr3 (R r))
  | .old .iretq => some .iretq
  | .old _ => none
  | .pushr r => some (.op (.push (R r)))
  | .mov d r => some (.op (.mov .q (R d) (R r)))
  | .stsp => some (.op (.store .q (abs u.ksp) 7))
  | .ldsp => some (.op (.load .q false 7 (abs u.ksp)))
  | .ret => some (.op .ret)
/-- the code of `user` is where the layout says -/
def Placed (u : ULay) (code : XCode) : Prop := ∀ pc i, ucode[pc]? = some i → ∃ o, tr u i = some o ∧ code (W (u.int.loc pc)) = some (o, W (u.int.loc (pc + 1)))
theorem ucode_len : ucode.length = 79 := by decide

/-- **The flags DF and AC are clear**, but for the first instructions after an interrupt: in the kernel `df` is false, or one of the instructions 0 to 36 of `user` comes next, of which the last one clears both -/
def Clear (u : ULay) (b : Proc) : Prop := b.prog = none → b.df = false ∨ ∃ i, i < 37 ∧ b.ip = W (u.int.loc i)
/-- the instructions of the way in, up to `cld` -/
def wayIn : UInstr → Bool | .old (.push _) => true | .old (.jmp 11) => true | .old (.st _ _) => true | .old (.pop _) => true | _ => false
/-- **Every step keeps it so**, whoever makes it -/
theorem clear_act {u : ULay} {code : XCode} (P : Placed u code) {b b' : Proc} (C : Clear u b) (g : Act u code b (some b')) : Clear u b' := by
  intro q'
  generalize e : some b' = o at g
  cases h : b.prog with
  | some f =>
    cases g with
    | event q i ok =>
      cases e
      refine .inr ⟨(idt _).1, ?_, rfl⟩
      unfold idt; repeat' split
      all_goals decide
    | comp q l => cases e; cases q'
    | write q => cases e; exact absurd (h.symm.trans q') nofun
    | astray => cases e
    | dark => cases e
    | plain _ q => exact absurd (h.symm.trans q) nofun
    | status q => exact absurd (h.symm.trans q) nofun
    | fetch q => exact absurd (h.symm.trans q) nofun
    | send q => exact absurd (h.symm.trans q) nofun
    | arm q => exact absurd (h.symm.trans q) nofun
    | wait _ _ _ q => exact absurd (h.symm.trans q) nofun
    | _ => cases e
  | none =>
    rcases C h with d | ⟨i, li, ip⟩
    · left
      cases g with
      | @plain o n any _ c _ =>
        cases o with
        | op o => obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 e.symm; exact d
        | cld => cases e; rfl
        | cr3 r => have e : _ = if _ then _ else _ := e; split at e <;> cases e; exact d
        | iretq => have e : _ = if _ then _ else _ := e; split at e <;> cases e; cases q'
        | lidt t => cases e; exact d
        | _ => cases e
      | wait => have e : _ = if _ then _ else _ := e; split at e <;> cases e; exact d
      | comp q => exact absurd (h.symm.trans q) nofun
      | write q => exact absurd (h.symm.trans q) nofun
      | event q => exact absurd (h.symm.trans q) nofun
      | status => cases e; exact d
      | fetch => cases e; exact d
      | send => cases e; exact d
      | arm => cases e; exact d
      | _ => cases e
    · obtain ⟨x, hx⟩ : ∃ x, ucode[i]? = some x := ⟨_, List.getElem?_eq_getElem (by rw [ucode_len]; omega)⟩
      obtain ⟨o, to, co⟩ := P i x hx
      rw [← ip] at co
      have io : o.io = false := by
        cases x with
        | old j => cases j <;> cases to <;> rfl
        | _ => cases to; rfl
      have key : ∃ any, b.exec any (W (u.int.loc (i + 1))) o = some b' := by
        cases g with
        | plain any p c _ => rw [co] at c; cases c; exact ⟨any, e.symm⟩
        | status _ c => rw [co] at c; cases c; cases io
        | fetch _ c => rw [co] at c; cases c; cases io
        | send _ c => rw [co] at c; cases c; cases io
        | arm _ c => rw [co] at c; cases c; cases io
        | wait _ _ _ _ c => rw [co] at c; cases c; cases io
        | comp q => exact absurd (h.symm.trans q) nofun
        | write q => exact absurd (h.symm.trans q) nofun
        | event q => exact absurd (h.symm.trans q) nofun
        | _ => cases e
      obtain ⟨any, k⟩ := key
      -- the way in: words are pushed, popped and stored, or it goes on at 11
      have w : ∀ i, i < 36 → ∀ x, ucode[i]? = some x → (∃ n, x = .old (.push n)) ∨ x = .old (.jmp 11) ∨ (∃ c r, x = .old (.st c r)) ∨ ∃ r, x = .old (.pop r) := fun i l x e => by
        have := List.all_eq_true.1 (by decide +kernel : (List.range 36).all (fun i => match ucode[i]? with | some x => wayIn x | none => false) = true) i (List.mem_range.2 l)
        rw [e] at this
        have this : wayIn x = true := this
        unfold wayIn at this
        split at this
        · exact .inl ⟨_, rfl⟩
        · exact .inr (.inl rfl)
        · exact .inr (.inr (.inl ⟨_, _, rfl⟩))
        · exact .inr (.inr (.inr ⟨_, rfl⟩))
        · cases this
      by_cases l : i = 36
      · subst l
        cases hx
        cases to; cases k; exact .inl rfl
      · right
        rcases w i (by omega) x hx with ⟨n, rfl⟩ | rfl | ⟨c, r, rfl⟩ | ⟨r, rfl⟩
        · cases to
          obtain ⟨y, k', rfl⟩ := Option.map_eq_some_iff.1 k
          have k' : (if _ then some (_, W (u.int.loc (i + 1))) else none) = some y := k'
          split at k' <;> cases k'; exact ⟨i + 1, by omega, rfl⟩
        · cases to; cases k; exact ⟨11, by decide, rfl⟩
        · cases to
          obtain ⟨y, k', rfl⟩ := Option.map_eq_some_iff.1 k
          have k' : (if _ then some (_, W (u.int.loc (i + 1))) else none) = some y := k'
          split at k' <;> cases k'; exact ⟨i + 1, by omega, rfl⟩
        · cases to
          obtain ⟨y, k', rfl⟩ := Option.map_eq_some_iff.1 k
          have k' : (if _ then some (_, W (u.int.loc (i + 1))) else none) = some y := k'
          split at k' <;> cases k'; exact ⟨i + 1, by omega, rfl⟩

/-! ### The same state in both models -/
/-- **`b` shows what `c` shows**: registers, the words of the kernel's structure, those of the two stacks and of `ksp`, the kernel's own page tables, and CR3 -/
structure Same (u : ULay) (p : Nat) (b : Proc) (c : Cpu) : Prop where
  regs : ∀ r : Reg, (b.st.g r).toNat = c.g r.val
  words : ∀ i, i < 131479 → wd b.st.mem (u.int.kv + 8 * i) = num c.h (p + i)
  stack : ∀ q, u.all.on q = true → wd b.st.mem q = c.stk q
  ktab : ∀ k, 2095104 ≤ k → k < 2096640 → wd b.st.mem (KV + 8 * k) = c.X k
  cr3 : b.cr3.toNat = c.cr3
/-- ... and it is at the same place -/
def There (u : ULay) (b : Proc) (c : Cpu) : Prop := match c.mode with
  | .kern pc => b.prog = none ∧ b.ip = W (u.int.loc pc) ∧ b.df = c.df
  | .user => ∃ f, b.prog = some f ∧ f.toNat = c.fl ∧ b.ip.toNat = c.ip
  | .halted => False
/-- the bytes that are neither in the kernel's structure, nor `user`'s own (96 of the stack for interrupts and the word `ksp`), nor among the 88 below `sp` -/
def Out (u : ULay) (sp : Nat) (x : Word) : Prop :=
  (x.toNat < u.int.kv ∨ u.int.kv + 8 * 131479 ≤ x.toNat) ∧ (x.toNat < u.int.top - 96 ∨ u.int.top ≤ x.toNat) ∧ (x.toNat < u.ksp ∨ u.ksp + 8 ≤ x.toNat) ∧ (x.toNat + 88 < sp ∨ sp ≤ x.toNat)
def Stay (u : ULay) (sp : Nat) (m m' : Word → BitVec 8) : Prop := ∀ x, Out u sp x → m' x = m x
theorem kv_num : KV = 18446744071562067968 := rfl
/-- where things are -/
structure Geo (u : ULay) : Prop where
  kv : u.int.kv = KV + 16777184
  hi : u.all.top ≤ KV + 16760832
  lo : KV + 2097152 ≤ u.all.top - u.all.room
  fit : u.all.room ≤ u.all.top
  al : u.int.top % 16 = 0
  i96 : 96 ≤ u.int.top
theorem geo (u : ULay) : Geo u := by
  have a := u.int.frames; have b := u.all.high; have c := u.all.low; have d := u.all.below; have e := u.int.align; have f := u.int.fits; have g := u.int.below
  exact ⟨by komega, by komega, by komega, d, e, by komega⟩
theorem on_iff {u : ULay} {q : Nat} : u.all.on q = true ↔ u.all.top - u.all.room ≤ q ∧ q + 8 ≤ u.all.top ∧ q % 8 = 0 := by unfold Lay.on; rw [decide_eq_true_eq]
section
variable {u : ULay} {p : Nat} {b : Proc} {c : Cpu}
theorem Same.put (S : Same u p b c) (r : Reg) (v : Word) {n : Nat} (e : v.toNat = n) {i d po pr ip fl df zf md it} :
    Same u p ⟨b.st.put r v, d, b.cr3, i, pr, po, it⟩ ⟨c.X, c.h, upd c.g r.val n, ip, fl, df, zf, c.cr3, c.stk, md⟩ := by
  refine ⟨fun q => ?_, S.words, S.stack, S.ktab, S.cr3⟩
  show (if q = r then v.setWidth 64 else b.st.g q).toNat = if q.val = r.val then n else c.g q.val
  by_cases h : q = r
  · rw [if_pos h, if_pos (congrArg _ h), BitVec.setWidth_eq, e]
  · rw [if_neg h, if_neg (fun e => h (Fin.ext e))]; exact S.regs q
theorem Same.sp (S : Same u p b c) : b.st.g Machine.rsp = W (c.g 7) := (W_to _).symm.trans (congrArg W (S.regs 7))
theorem Same.push (S : Same u p b c) {q v : Nat} (o : u.all.on q = true) (l : v < 2 ^ 64) : Same u p { b with st := { b.st with mem := wrN b.st.mem 8 (W q) v } } { c with stk := upd c.stk q v } := by
  have G := geo u; have k := kv_num; obtain ⟨o1, o2, o3⟩ := on_iff.1 o
  obtain ⟨g1, g2, g3, g4, _, _⟩ := G
  refine ⟨S.regs, fun i h => ?_, fun a h => ?_, fun j h1 h2 => ?_, S.cr3⟩
  · exact (wd_other (by omega) (by omega) (by omega)).trans (S.words i h)
  · obtain ⟨h1, h2, h3⟩ := on_iff.1 h
    refine (wd_upd (by omega) (by omega) l (by omega)).trans ?_
    show _ = if a = q then v else c.stk a
    rw [S.stack a h]
  · exact (wd_other (by omega) (by omega) (by omega)).trans (S.ktab j h1 h2)
theorem Same.word (S : Same u p b c) {i v : Nat} (h : i < 131479) (l : v < 2 ^ 64) : Same u p { b with st := { b.st with mem := wrN b.st.mem 8 (W (u.int.kv + 8 * i)) v } } { c with h := hset c.h (p + i) (.int (Int.ofNat v)) } := by
  obtain ⟨g1, g2, g3, g4, _, _⟩ := geo u
  have k := kv_num
  refine ⟨S.regs, fun j hj => ?_, fun a h => ?_, fun j h1 h2 => ?_, S.cr3⟩
  · refine (wd_upd (by omega) (by omega) l (by omega)).trans ?_
    show _ = num (hset c.h (p + i) (.int (v : Nat))) (p + j)
    rw [num_hset, S.words j hj]
    by_cases e : j = i
    · subst e; rw [if_pos rfl, if_pos rfl]
    · rw [if_neg (by omega), if_neg (by omega)]
  · obtain ⟨h1, h2, h3⟩ := on_iff.1 h
    exact (wd_other (by omega) (by omega) (by omega)).trans (S.stack a h)
  · exact (wd_other (by omega) (by omega) (by omega)).trans (S.ktab j h1 h2)
theorem Same.tabs_in (S : Same u p b c) {k : Nat} (h : 2097152 ≤ k ∧ k < 2097152 + 131072) : tabs b.st.mem k = machine c.X p c.h k := by
  obtain ⟨g1, _⟩ := geo u
  rw [machine_in h]
  unfold tabs
  rw [if_pos (by omega), show KV + 8 * k = u.int.kv + 8 * (4 + (k - 2097152)) by omega, S.words _ (by omega), Nat.add_assoc]
theorem Same.tables (S : Same u p b c) (T : KTab c.X) : KTab (tabs b.st.mem) := by
  have key : ∀ k, 2095104 ≤ k → k < 2096640 → tabs b.st.mem k = c.X k := fun k h1 h2 => by
    unfold tabs; rw [if_pos (by omega)]; exact S.ktab k h1 h2
  exact ⟨(key _ (by omega) (by omega)).trans T.top, (key _ (by omega) (by omega)).trans T.l3, fun i hi => (key _ (by omega) (by omega)).trans (T.l2 i hi), fun i hi n => (key _ (by omega) (by omega)).trans (T.no3 i hi n), fun i hi n => (key _ (by omega) (by omega)).trans (T.no4 i hi n)⟩
/-- the page tables in use are the kernel's own, or those whose top table is frame `r`, one of the kernel's 256, with the kernel's entry -/
def Root (r : Nat) (p : Nat) (c : Cpu) : Prop := 4096 ≤ r ∧ r < 4352 ∧ machine c.X p c.h (r * 512 + 511) = kent
/-- **The kernel finds itself**, through page tables that are bytes of the same memory, with the rights that `kmay` says -/
theorem Same.sees (S : Same u p b c) (T : KTab c.X) {r} (Ro : Root r p c) (e : c.cr3 = kcr3 ∨ c.cr3 = r * 4096) : ∀ a, a < 2 ^ 30 → ∀ acc, kern (tabs b.st.mem) (b.cr3.toNat / 4096) (KV + a) acc = if kmay a acc then some a else none := fun a l acc => by
  refine kern_iff (S.tables T) ?_ l acc
  rw [S.cr3]
  rcases e with e | e
  · rw [e]; exact (S.tables T).top
  · rw [e, Nat.mul_div_cancel _ (by decide), S.tabs_in (by have := Ro.1; have := Ro.2.1; omega)]; exact Ro.2.2
theorem at_of (V : ∀ a, a < 2 ^ 30 → ∀ acc, kern (tabs b.st.mem) (b.cr3.toNat / 4096) (KV + a) acc = if kmay a acc then some a else none) {a} (h : KV ≤ a) (h' : a < KV + 2 ^ 30) (acc) : b.at (W a) acc = kmay (a - KV) acc := by
  have k := kv_num
  have := V (a - KV) (by omega) acc
  rw [show KV + (a - KV) = a by omega] at this
  cases q : kmay (a - KV) acc with
  | true => rw [q, if_pos rfl] at this; rw [Proc.at_iff, W_nat (by omega)]; exact ⟨⟨h, h'⟩, this⟩
  | false =>
    rw [q, if_neg nofun] at this
    cases e : b.at (W a) acc with
    | false => rfl
    | true => rw [Proc.at_iff, W_nat (by omega), this] at e; cases e.2
end

/-! ## Part 4. Every instruction

### Where the code of `user` is, and what is in rsp -/
/-- how many bytes are in use at each instruction, below the top of the stack for interrupts (up to 40), or below the caller's rsp (from 41 on) -/
def depths : List Nat := [40, 48, 56, 40, 48, 56, 40, 48, 56, 40, 48, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 56, 48, 40, 32, 32, 24, 16, 16, 8, 8, 0, 0, 0, 0, 0,
  48, 40, 32, 24, 16, 8, 0, 0, 8, 16, 24, 32, 40, 48, 48, 48, 48, 48, 56, 64, 72, 80, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88]
abbrev dep (pc : Nat) : Nat := depths.getD pc 0
/-- which register an instruction changes, besides rsp -/
def sets : UInstr → Option Nat
  | .old (.pop r) | .old (.ld r _) | .old (.imm r _) | .old (.shl r _) | .mov r _ => some r
  | _ => none
/-- one of the 18 words for registers in the kernel's structure -/
abbrev isFr (c : Nat) : Prop := 131141 ≤ c ∧ c < 131159
/-- nothing special happens here to rax, rsi, CR3 or the choice of the stack -/
abbrev usual (pc : Nat) : Prop := pc ∉ [37, 38, 39, 40, 47, 54, 55, 56, 57, 78]
/-- what is computed about the code: at instruction `pc`, which is `i` -/
def fits (pc : Nat) (i : UInstr) : Bool :=
  decide (pc < 79) && (match i with
  | .old (.push n) => decide (usual pc ∧ n < 2 ^ 31 ∧ dep (pc + 1) = dep pc + 8)
  | .old (.pushm c) => decide (usual pc ∧ isFr c ∧ dep (pc + 1) = dep pc + 8)
  | .pushr r => decide (usual pc ∧ r < 16 ∧ dep (pc + 1) = dep pc + 8)
  | .old (.pop r) => decide (usual pc ∧ r < 16 ∧ r ≠ 7 ∧ dep pc = dep (pc + 1) + 8)
  | .old (.st c r) => decide (usual pc ∧ isFr c ∧ r < 16 ∧ dep (pc + 1) = dep pc)
  | .old (.ld r c) => decide (usual pc ∧ isFr c ∧ r < 16 ∧ r ≠ 7 ∧ dep (pc + 1) = dep pc)
  | .old .cld => decide (usual pc ∧ dep (pc + 1) = dep pc)
  | .old (.jmp l) => decide (l = 11 ∧ pc < 41 ∧ dep l = dep pc)
  | .old (.imm r n) => decide (r = 0 ∧ n = kcr3 ∧ pc = 37)
  | .old (.shl r n) => decide (r = 0 ∧ n = 12 ∧ pc = 56)
  | .old (.cr3 r) => decide (r = 0 ∧ (pc = 38 ∨ pc = 57))
  | .old .iretq => decide (pc = 78)
  | .mov d r => decide (d = 0 ∧ r = 4 ∧ (pc = 39 ∨ pc = 55))
  | .stsp => decide (pc = 54)
  | .ldsp => decide (pc = 40)
  | .ret => decide (pc = 47)
  | _ => false) && decide (dep pc ≤ 88 ∧ (pc < 41 → dep pc ≤ 56) ∧ (48 ≤ pc → pc < 55 → sets i ≠ some 4))
theorem all_fit : (List.range 79).all (fun pc => match ucode[pc]? with | some i => fits pc i | none => false) = true := by decide +kernel
theorem fit_at {pc i} (h : ucode[pc]? = some i) : fits pc i = true := by
  have l : pc < 79 := by
    have := (List.getElem?_eq_some_iff.1 h).1; rwa [ucode_len] at this
  have := List.all_eq_true.1 all_fit pc (List.mem_range.2 l)
  rwa [h] at this
/-- **What is true at instruction `pc`** of the code, in a call that began in state `s0` -/
structure Where (u : ULay) (s0 c : Cpu) (pc : Nat) : Prop where
  lt : pc < 79
  sp : c.g 7 + dep pc = if pc < 41 then u.int.top else s0.g 7
  ksp : pc < 41 → c.stk u.ksp + 48 = s0.g 7
  cr3 : c.cr3 = if pc < 39 ∨ 58 ≤ pc then s0.g 4 * 4096 else kcr3
  r4 : 48 ≤ pc → pc ≤ 55 → c.g 4 = s0.g 4
  r0 : (pc = 38 → c.g 0 = kcr3) ∧ (pc = 56 → c.g 0 = s0.g 4) ∧ (pc = 57 → c.g 0 = s0.g 4 * 4096)
section
variable {u : ULay} {p : Nat} {b : Proc} {c c' s0 : Cpu} {pc : Nat} {i : UInstr} {o : XOp}
theorem Where.next (w : Where u s0 c pc) (n : usual pc) (l : pc + 1 < 79) (sp : c'.g 7 + dep (pc + 1) = c.g 7 + dep pc) (st : pc < 41 → c'.stk u.ksp = c.stk u.ksp) (cr : c'.cr3 = c.cr3) (r4 : 48 ≤ pc → pc < 55 → c'.g 4 = c.g 4) : Where u s0 c' (pc + 1) := by
  simp only [usual, List.mem_cons, List.not_mem_nil, or_false, not_or] at n
  have a := w.sp; have b := w.cr3
  refine ⟨l, ?_, fun h => (congrArg (· + 48) (st (by omega))).trans (w.ksp (by omega)), ?_, fun h1 h2 => (r4 (by omega) (by omega)).trans (w.r4 (by omega) (by omega)), by omega, by omega, by omega⟩
  · rw [sp, a]
    by_cases h : pc < 41
    · rw [if_pos h, if_pos (by omega)]
    · rw [if_neg h, if_neg (by omega)]
  · rw [cr, b]
    by_cases h : pc < 39 ∨ 58 ≤ pc
    · rw [if_pos h, if_pos (by omega)]
    · rw [if_neg h, if_neg (by omega)]
/-- every address of the kernel can be used as `kmay` says, and in no other way -/
def Free (b : Proc) : Prop := ∀ a, KV ≤ a → a < KV + 2 ^ 30 → ∀ acc, b.at (W a) acc = kmay (a - KV) acc
theorem Free.fetch (V : Free b) {a : Nat} (h : KV ≤ a) (h' : a < KV + 2097152) : b.at (W a) .exec = true := (V a h (by komega) .exec).trans (kmay_code (by komega) nofun)
theorem Free.read (V : Free b) {a n : Nat} (h : KV ≤ a) (h' : a + n ≤ KV + 2 ^ 30) : may (fun a => b.at a .read) n (W a) = true := may_W n a fun j l => V _ (by omega) (by omega) .read
theorem Free.write (V : Free b) {a n : Nat} (h : KV + 2097152 ≤ a) (h' : a + n ≤ KV + 2 ^ 30) : may (fun a => b.at a .write) n (W a) = true :=
  may_W n a fun j l => (V _ (by komega) (by komega) .write).trans (kmay_data (by komega) nofun)
theorem Free.rd (V : Free b) {a n : Nat} (h : KV ≤ a) (h' : a + n ≤ KV + 2 ^ 30) {any : Flags} : Machine.may (b.env any).rd n (W a) = true := V.read h h'
theorem Free.wr (V : Free b) {a n : Nat} (h : KV + 2097152 ≤ a) (h' : a + n ≤ KV + 2 ^ 30) {any : Flags} : Machine.may (b.env any).wr n (W a) = true := V.write h h'
/-- a push, on both sides -/
theorem push_ok (S : Same u p b c) (V : Free b) {v : Nat} (l : v < 2 ^ 64) (o : u.all.on (c.g 7 - 8) = true) (any : Flags) (n : Word) {d ip fl df zf md po pr i it} :
    (if may (b.env any).wr 8 (b.st.g Machine.rsp - 8) then some ({ b.st.put Machine.rsp (b.st.g Machine.rsp - 8) with mem := wrN b.st.mem 8 (b.st.g Machine.rsp - 8) v }, n) else none) =
      some (({ b.st.put 7 (W (c.g 7 - 8)) with mem := wrN b.st.mem 8 (W (c.g 7 - 8)) v } : Machine.St), n) ∧
    Same u p ⟨{ b.st.put 7 (W (c.g 7 - 8)) with mem := wrN b.st.mem 8 (W (c.g 7 - 8)) v }, d, b.cr3, i, pr, po, it⟩ ⟨c.X, c.h, upd c.g 7 (c.g 7 - 8), ip, fl, df, zf, c.cr3, upd c.stk (c.g 7 - 8) v, md⟩ := by
  have k := kv_num
  obtain ⟨g1, g2, g3, g4, _, _⟩ := geo u
  obtain ⟨o1, o2, o3⟩ := on_iff.1 o
  have e : (b.st.g 7).toNat = c.g 7 := S.regs 7
  have q : b.st.g Machine.rsp - 8 = W (c.g 7 - 8) := BitVec.eq_of_toNat_eq (by
    have := (b.st.g 7).isLt
    rw [BitVec.toNat_sub, W_nat (by omega), show (8 : Word).toNat = 8 from rfl]
    show (2 ^ 64 - 8 + (b.st.g 7).toNat) % 2 ^ 64 = _
    omega)
  rw [q]
  exact ⟨if_pos (V.write (by omega) (by omega)), (S.put 7 (W (c.g 7 - 8)) (W_nat (by omega))).push o l⟩
theorem Stay.refl {sp m} : Stay u sp m m := fun _ _ => rfl
theorem Stay.trans {sp m m' m''} (h : Stay u sp m m') (g : Stay u sp m' m'') : Stay u sp m m'' := fun x o => (g x o).trans (h x o)
/-- eight bytes in one of the four places -/
theorem Stay.wr {sp a v : Nat} {m : Word → BitVec 8} (h : a + 8 < 2 ^ 64) (o : u.int.kv ≤ a ∧ a + 8 ≤ u.int.kv + 8 * 131479 ∨ u.int.top - 96 ≤ a ∧ a + 8 ≤ u.int.top ∨ a = u.ksp ∨ sp ≤ a + 88 ∧ a + 8 ≤ sp) : Stay u sp m (wrN m 8 (W a) v) :=
  fun x ⟨o1, o2, o3, o4⟩ => wr_out h (by omega)
/-- **What one instruction leaves** -/
structure Next (u : ULay) (p : Nat) (s0 : Cpu) (b : Proc) (c : Cpu) (i : UInstr) (b' : Proc) (c' : Cpu) : Prop where
  same : Same u p b' c'
  stay : Stay u (s0.g 7) b.st.mem b'.st.mem
  port : b'.port = b.port
  X : c'.X = c.X
  mach : machine c'.X p c'.h = machine c.X p c.h
  ret : i = .ret → b'.prog = none ∧ b'.df = c'.df ∧ b'.ip.toNat = c'.ip
  go : i ≠ .ret → There u b' c' ∧ match c'.mode with | .kern pc' => Where u s0 c' pc' | _ => c'.cr3 = s0.g 4 * 4096
/-- where a push goes -/
theorem Where.room (C : Called u s0) (w : Where u s0 c pc) (l : dep (pc + 1) = dep pc + 8) (h : (pc < 41 → pc + 1 < 41 ∧ dep (pc + 1) ≤ 56) ∧ dep (pc + 1) ≤ 88) :
    (u.int.top - 96 ≤ c.g 7 - 8 ∧ c.g 7 - 8 + 8 ≤ u.int.top ∧ pc < 41 ∨ s0.g 7 ≤ c.g 7 - 8 + 88 ∧ c.g 7 - 8 + 8 ≤ s0.g 7 ∧ 41 ≤ pc) ∧ 8 ≤ c.g 7 := by
  obtain ⟨g1, g2, g3, g4, _, g6⟩ := geo u
  have a := w.sp; have b := C.lo; have d := u.own_in; have k := kv_num
  have e := u.int_in
  split at a <;> omega
theorem R_val {r : Nat} (h : r < 16) : (R r).val = r := Nat.mod_eq_of_lt h
theorem abs_at {a : Nat} {s : Machine.St} : (abs a).at s = W a := by simp [Machine.Addr.at]
theorem stk_other {q v : Nat} {f : Nat → Nat} {a : Nat} (h : a ≠ q) : upd f q v a = f a := MIR.Calls.upd_ne _ _ h
/-- a push of `v`, whatever `v` is -/
theorem push_next (S : Same u p b c) (V : Free b) (C : Called u s0) (w : Where u s0 c pc) (md : c.mode = .kern pc) (Th : b.prog = none ∧ b.df = c.df) {v : Nat} (l : v < 2 ^ 64) (n : usual pc) (d8 : dep (pc + 1) = dep pc + 8) (l1 : pc + 1 < 79)
    (d : dep (pc + 1) ≤ 88 ∧ (pc + 1 < 41 → dep (pc + 1) ≤ 56)) (ni : i ≠ .ret) {o' : Machine.Op} {any}
    (ex : (if may (b.env any).wr 8 (b.st.g Machine.rsp - 8) then some ({ b.st.put Machine.rsp (b.st.g Machine.rsp - 8) with mem := wrN b.st.mem 8 (b.st.g Machine.rsp - 8) v }, W (u.int.loc (pc + 1))) else none : Option (Machine.St × Word)) = Machine.exec (b.env any) (W (u.int.loc (pc + 1))) o' b.st)
    (e : (Trap.Entry.pushv u.all p c v).map (Trap.Entry.goto · (pc + 1)) = some c') :
    ∃ b', b.exec any (W (u.int.loc (pc + 1))) (.op o') = some b' ∧ Next u p s0 b c i b' c' := by
  unfold Trap.Entry.pushv at e
  split at e
  case isFalse => cases e
  rename_i h
  cases e
  obtain ⟨g1, g2, g3, g4, _, g6⟩ := geo u
  obtain ⟨o1, o2, o3⟩ := on_iff.1 h.1
  have k := kv_num
  have n' := n
  simp only [usual, List.mem_cons, List.not_mem_nil, or_false, not_or] at n'
  obtain ⟨r1, r2⟩ := w.room C d8 ⟨fun h => ⟨by omega, d.2 (by omega)⟩, d.1⟩
  have ksp := u.int_ksp
  have Q := fun d' ip' fl df' zf md po pr i => push_ok S V l h.1 any (W (u.int.loc (pc + 1))) (d := d') (ip := ip') (fl := fl) (df := df') (zf := zf) (md := md) (po := po) (pr := pr) (i := i) (it := b.idtr)
  refine ⟨⟨{ b.st.put 7 (W (c.g 7 - 8)) with mem := wrN b.st.mem 8 (W (c.g 7 - 8)) v }, b.df, b.cr3, W (u.int.loc (pc + 1)), b.prog, b.port, b.idtr⟩, ?_, ?_⟩
  · show (Machine.exec _ _ _ _).map _ = _
    rw [← ex, (Q b.df 0 0 true true .user b.port none 0).1]; rfl
  · refine ⟨(Q _ _ _ _ _ _ _ _ _).2, Stay.wr (by omega) (by omega), rfl, rfl, rfl, fun h => absurd h ni, fun _ => ⟨⟨Th.1, rfl, Th.2⟩, ?_⟩⟩
    refine w.next n l1 ?_ (fun h => stk_other (by omega)) rfl fun _ _ => MIR.Calls.upd_ne c.g (k := 7) (i := 4) (c.g 7 - 8) (by decide)
    show upd c.g 7 (c.g 7 - 8) 7 + _ = _
    rw [MIR.Calls.upd_same]; omega
/-- reading a word of the structure -/
theorem word_num {h : Heap Val} {k n : Nat} (e : word p h k = some n) : num h (p + k) = n := by
  unfold word at e
  unfold num
  split at e
  · rename_i a; rw [a]; cases e; rfl
  · cases e
/-- how the processor reads a word at an address that is a number -/
theorem load_ok (V : Free b) {a : Nat} (h : KV ≤ a) (h' : a + 8 ≤ KV + 2 ^ 30) (r : Reg) (any : Flags) (n : Word) :
    Machine.exec (b.env any) n (.load .q false r (abs a)) b.st = some (b.st.put r (W (wd b.st.mem a)), n) := by
  show (if may _ 8 ((abs a).at b.st) then _ else _) = _
  rw [abs_at, if_pos (V.rd h h')]
  show some (b.st.put r (Machine.extend false (BitVec.ofNat 64 (rdN b.st.mem 8 (W a)))), n) = _
  unfold Machine.extend; rw [if_neg (by decide), BitVec.setWidth_eq]
theorem store_ok (V : Free b) {a : Nat} (h : KV + 2097152 ≤ a) (h' : a + 8 ≤ KV + 2 ^ 30) (r : Reg) (any : Flags) (n : Word) :
    Machine.exec (b.env any) n (.store .q (abs a) r) b.st = some ({ b.st with mem := wrN b.st.mem 8 (W a) (b.st.g r).toNat }, n) := by
  show (if may _ 8 ((abs a).at b.st) then _ else _) = _
  rw [abs_at, if_pos (V.wr h h')]
/-- an instruction that changes one register but rsp, and perhaps flags -/
theorem put_next (S : Same u p b c) (Th : b.prog = none ∧ b.df = c.df) (ni : i ≠ .ret) {r n : Nat} {x : Word} {fl : Flags} (hr : r < 16) (e : x.toNat = n) (w : Where u s0 { c with g := upd c.g r n, mode := .kern (pc + 1) } (pc + 1)) :
    Next u p s0 b c i ⟨⟨(b.st.put (R r) x).g, fl, b.st.mem⟩, b.df, b.cr3, W (u.int.loc (pc + 1)), b.prog, b.port, b.idtr⟩ { c with g := upd c.g r n, mode := .kern (pc + 1) } := by
  have := S.put (R r) x e (i := 0) (d := true) (po := b.port) (pr := none) (ip := 0) (fl := 0) (df := true) (zf := true) (md := .user) (it := b.idtr)
  rw [R_val hr] at this
  exact ⟨⟨this.regs, S.words, S.stack, S.ktab, S.cr3⟩, .refl, rfl, rfl, rfl, fun h => absurd h ni, fun _ => ⟨⟨Th.1, rfl, Th.2⟩, w⟩⟩
theorem next_lt (n : usual pc) (l : pc < 79) : pc + 1 < 79 := by simp only [usual, List.mem_cons, List.not_mem_nil, or_false, not_or] at n; omega
theorem upd7 {f : Nat → Nat} {r v : Nat} (h : r ≠ 7) : upd f r v 7 = f 7 := MIR.Calls.upd_ne f (k := r) (i := 7) v (Ne.symm h)
/-- **Every instruction of `user` does in one model what it does in the other** -/
theorem step_ok (S : Same u p b c) (V : Free b) (C : Called u s0) (r4 : s0.g 4 < 4352) (w : Where u s0 c pc) (md : c.mode = .kern pc) (Th : b.prog = none ∧ b.df = c.df) (hi : ucode[pc]? = some i) (e : uexec u p pc c i = some c') (T : tr u i = some o) (any : Flags) :
    ∃ b', b.exec any (W (u.int.loc (pc + 1))) o = some b' ∧ Next u p s0 b c i b' c' := by
  have F := fit_at hi
  have l76 := w.lt
  obtain ⟨g1, g2, g3, g4, _, g6⟩ := geo u
  have k := kv_num
  have kv := u.kv
  have ksp1 := on_iff.1 u.ksp_in
  have ksp2 := u.int_ksp
  unfold fits at F
  simp only [Bool.and_eq_true, decide_eq_true_eq] at F
  obtain ⟨⟨_, F⟩, D1, D2, D3⟩ := F
  -- the instruction goes on with the next one, and only a register but rsp changes, or nothing
  have dn : ∀ pc, pc < 79 → dep pc ≤ 88 ∧ (pc < 41 → dep pc ≤ 56) := by decide
  cases i with
  | old j =>
    cases j with
    | push n =>
      cases T
      obtain ⟨n1, n2, n3⟩ := of_decide_eq_true F
      have l1 := next_lt n1 l76
      refine push_next (i := .old (.push n)) (o' := .pushi (W n)) S V C w md Th (v := n) (by omega) n1 n3 l1 (dn _ l1) nofun ?_ e
      conv => lhs; rw [← W_nat (p := n) (by omega)]
      rfl
    | pushm q =>
      cases T
      obtain ⟨n1, n2, n3⟩ := of_decide_eq_true F
      have l1 := next_lt n1 l76
      have e : ((Trap.Entry.rd u.all p c q).bind (Trap.Entry.pushv u.all p c)).map (Trap.Entry.goto · (pc + 1)) = some c' := e
      cases x : Trap.Entry.rd u.all p c q with
      | none => rw [x] at e; cases e
      | some v =>
        rw [x] at e
        unfold Trap.Entry.rd at x
        split at x
        case isFalse => cases x
        have wn := (S.words q (by omega)).trans (word_num x)
        refine push_next (i := .old (.pushm q)) (o' := .pushm (abs (u.int.kv + 8 * q))) S V C w md Th (v := v) (by rw [← wn]; exact wd_lt _ _) n1 n3 l1 (dn _ l1) nofun ?_ e
        show _ = if may (b.env any).rd 8 ((abs (u.int.kv + 8 * q)).at b.st) = true then (if may (b.env any).wr 8 (b.st.g Machine.rsp - 8) = true then
          some ({ b.st.put Machine.rsp (b.st.g Machine.rsp - 8) with mem := wrN b.st.mem 8 (b.st.g Machine.rsp - 8) (rdN b.st.mem 8 ((abs (u.int.kv + 8 * q)).at b.st)) }, W (u.int.loc (pc + 1))) else none) else none
        rw [abs_at, if_pos (V.rd (by komega) (by komega)), show rdN b.st.mem 8 (W (u.int.kv + 8 * q)) = v from wn]
    | pop r =>
      cases T
      obtain ⟨n1, n2, n3, n4⟩ := of_decide_eq_true F
      have l1 := next_lt n1 l76
      have e : (if _ then _ else _) = some c' := e
      split at e
      case isFalse => cases e
      rename_i h
      cases e
      obtain ⟨o1, o2, o3⟩ := on_iff.1 h.1
      have e7 := S.sp
      have S1 := S.put 7 (W (c.g 7) + 8) (n := c.g 7 + 8) (by rw [show (8 : Word) = W 8 from rfl, W_add, W_nat (by omega)]) (i := 0) (d := true) (po := b.port) (pr := none) (ip := 0) (fl := 0) (df := true) (zf := true) (md := .user) (it := b.idtr)
      have S2 := S1.put (R r) (W (wd b.st.mem (c.g 7))) (n := c.stk (c.g 7)) (by rw [W_nat (wd_lt _ _)]; exact S.stack _ h.1) (i := 0) (d := true) (po := b.port) (pr := none) (ip := 0) (fl := 0) (df := true) (zf := true) (md := .user) (it := b.idtr)
      rw [R_val n2] at S2
      refine ⟨⟨(b.st.put 7 (W (c.g 7) + 8)).put (R r) (W (wd b.st.mem (c.g 7))), b.df, b.cr3, W (u.int.loc (pc + 1)), b.prog, b.port, b.idtr⟩, ?_, ⟨⟨S2.regs, S.words, S.stack, S.ktab, S.cr3⟩, .refl, rfl, rfl, rfl, nofun, fun _ => ⟨⟨Th.1, rfl, Th.2⟩, ?_⟩⟩⟩
      · show (if may _ 8 (b.st.g Machine.rsp) then some ((b.st.put Machine.rsp (b.st.g Machine.rsp + 8)).put _ (BitVec.ofNat 64 (rdN b.st.mem 8 (b.st.g Machine.rsp))), _) else none).map _ = _
        rw [e7, if_pos (V.rd (by komega) (by komega))]; rfl
      · refine w.next n1 l1 ?_ (fun _ => rfl) rfl fun h1 h2 => ?_
        · show upd (upd c.g 7 (c.g 7 + 8)) r _ 7 + _ = _
          rw [upd7 n3, MIR.Calls.upd_same]; omega
        · show upd (upd c.g 7 (c.g 7 + 8)) r _ 4 = _
          rw [MIR.Calls.upd_ne _ _ fun h => D3 h1 h2 (by rw [h]; rfl), MIR.Calls.upd_ne _ _ (by decide)]
    | st q r =>
      cases T
      obtain ⟨n1, n2, n3, n4⟩ := of_decide_eq_true F
      have l1 := next_lt n1 l76
      have e : (if _ then _ else _) = some c' := e
      split at e
      case isFalse => cases e
      cases e
      have x : (b.st.g (R r)).toNat = c.g r := (S.regs _).trans (congrArg _ (R_val n3))
      have S1 := S.word (i := q) (v := c.g r) (by omega) (by rw [← x]; exact (b.st.g _).isLt)
      refine ⟨⟨{ b.st with mem := wrN b.st.mem 8 (W (u.int.kv + 8 * q)) (c.g r) }, b.df, b.cr3, W (u.int.loc (pc + 1)), b.prog, b.port, b.idtr⟩, ?_, ⟨⟨S1.regs, S1.words, S1.stack, S1.ktab, S1.cr3⟩, .wr (by omega) (by omega), rfl, rfl, ?_, nofun, fun _ => ⟨⟨Th.1, rfl, Th.2⟩, ?_⟩⟩⟩
      · show (Machine.exec _ _ (.store .q (abs (u.int.kv + 8 * q)) (R r)) _).map _ = _
        rw [store_ok V (by omega) (by omega), x]; rfl
      · obtain ⟨j, rfl⟩ : ∃ j, q = fr j := ⟨q - 131141, by unfold fr; omega⟩
        exact Trap.Entry.machine_fr
      · exact w.next n1 l1 (by rw [n4]) (fun _ => rfl) rfl fun _ _ => rfl
    | ld r q =>
      cases T
      obtain ⟨n1, n2, n3, n4, n5⟩ := of_decide_eq_true F
      have l1 := next_lt n1 l76
      have e : (Trap.Entry.rd u.all p c q).map _ = some c' := e
      cases x : Trap.Entry.rd u.all p c q with
      | none => rw [x] at e; cases e
      | some v =>
        rw [x] at e; cases e
        unfold Trap.Entry.rd at x
        split at x
        case isFalse => cases x
        have wn := (S.words q (by omega)).trans (word_num x)
        refine ⟨_, ?_, put_next (i := .old (.ld r q)) (fl := b.st.fl) (x := W (wd b.st.mem (u.int.kv + 8 * q))) S Th nofun n3 (by rw [W_nat (wd_lt _ _), wn]) ?_⟩
        · show (Machine.exec _ _ (.load .q false (R r) (abs (u.int.kv + 8 * q))) _).map _ = _
          rw [load_ok V (by komega) (by komega)]; rfl
        · exact w.next n1 l1 (by rw [n5]; exact congrArg (· + _) (upd7 n4)) (fun _ => rfl) rfl fun h1 h2 => MIR.Calls.upd_ne _ _ fun h => D3 h1 h2 (by rw [h]; rfl)
    | cld =>
      cases T; cases e
      obtain ⟨n1, n2⟩ := of_decide_eq_true F
      exact ⟨_, rfl, ⟨⟨S.regs, S.words, S.stack, S.ktab, S.cr3⟩, .refl, rfl, rfl, rfl, nofun, fun _ => ⟨⟨Th.1, rfl, rfl⟩, w.next n1 (next_lt n1 l76) (by rw [n2]) (fun _ => rfl) rfl fun _ _ => rfl⟩⟩⟩
    | jmp l =>
      cases T; cases e
      obtain ⟨rfl, n2, n3⟩ := of_decide_eq_true F
      have a := w.sp; have q := w.cr3; have z := w.ksp n2
      have n4 : pc < 37 := by
        have : ∀ pc, pc < 41 → 37 ≤ pc → dep 11 ≠ dep pc := by decide
        exact Decidable.byContradiction fun h => this pc n2 (by omega) n3
      rw [if_pos n2] at a; rw [if_pos (by omega)] at q
      exact ⟨_, rfl, ⟨⟨S.regs, S.words, S.stack, S.ktab, S.cr3⟩, .refl, rfl, rfl, rfl, nofun, fun _ => ⟨⟨Th.1, rfl, Th.2⟩, ⟨by omega, by rw [n3]; exact a, fun _ => z, q, by omega, by omega, by omega, by omega⟩⟩⟩⟩
    | imm r n =>
      cases T; cases e
      obtain ⟨rfl, rfl, rfl⟩ := of_decide_eq_true F
      refine ⟨_, rfl, put_next (i := .old (.imm 0 kcr3)) (pc := 37) (r := 0) (n := kcr3) (x := W kcr3) (fl := b.st.fl) S Th nofun (by decide) (by decide) ⟨by decide, w.sp, fun _ => w.ksp (by decide), w.cr3, by omega, fun _ => MIR.Calls.upd_same c.g 0 kcr3, by omega, by omega⟩⟩
    | shl r n =>
      cases T; cases e
      obtain ⟨rfl, rfl, rfl⟩ := of_decide_eq_true F
      have g0 := w.r0.2.1 rfl
      have x : (b.st.g 0).toNat = c.g 0 := S.regs 0
      refine ⟨_, rfl, put_next (i := .old (.shl 0 12)) (pc := 56) (r := 0) (fl := any) S Th nofun (by decide) ?_ ⟨by decide, w.sp, by omega, w.cr3, by omega, by omega, by omega, fun _ => ?_⟩⟩
      · show ((BitVec.setWidth 64 (b.st.g 0)) <<< (12 % 64)).toNat = _
        rw [BitVec.setWidth_eq, BitVec.toNat_shiftLeft, x, Nat.shiftLeft_eq]
      · show upd c.g 0 (c.g 0 * 2 ^ 12 % 2 ^ 64) 0 = _
        rw [MIR.Calls.upd_same, g0, Nat.mod_eq_of_lt (by omega)]
    | cr3 r =>
      cases T
      obtain ⟨rfl, n2⟩ := of_decide_eq_true F
      have e : (if _ then _ else _) = some c' := e
      split at e
      case isFalse => cases e
      rename_i h
      cases e
      have x : (b.st.g 0).toNat = c.g 0 := S.regs 0
      refine ⟨_, if_pos (by show (b.st.g 0).toNat % _ = 0 ∧ (b.st.g 0).toNat < _; rw [x]; exact h), ⟨⟨S.regs, S.words, S.stack, S.ktab, x⟩, .refl, rfl, rfl, rfl, nofun, fun _ => ⟨⟨Th.1, rfl, Th.2⟩, ?_⟩⟩⟩
      have a := w.sp
      rcases n2 with rfl | rfl
      · exact ⟨by decide, a, fun _ => w.ksp (by decide), w.r0.1 rfl, by omega, by omega, by omega, by omega⟩
      · exact ⟨by decide, a, by omega, w.r0.2.2 rfl, by omega, by omega, by omega, by omega⟩
    | iretq =>
      cases T
      obtain rfl := of_decide_eq_true F
      have e : (if _ then _ else _) = some c' := e
      split at e
      case isFalse => cases e
      rename_i h
      cases e
      obtain ⟨a1, a2, _, a4, a5, a6, a7⟩ := h
      obtain ⟨o1, o2, o3⟩ := on_iff.1 a1
      obtain ⟨o4, o5, o6⟩ := on_iff.1 a2
      have e7 : b.st.g 7 = W (c.g 7) := S.sp
      have rw : ∀ i, i < 5 → rdN b.st.mem 8 (b.st.g 7 + W (8 * i)) = c.stk (c.g 7 + 8 * i) := fun i hi => by
        rw [e7, W_add]; exact S.stack _ (on_iff.2 ⟨by omega, by omega, by omega⟩)
      have lt : ∀ i, rdN b.st.mem 8 (b.st.g 7 + W (8 * i)) < 2 ^ 64 := fun i => rdN_lt _ 8 _
      have S1 := S.put 7 (W (rdN b.st.mem 8 (b.st.g 7 + W (8 * 3)))) (n := c.stk (c.g 7 + 24)) (by rw [W_nat (lt 3), rw 3 (by decide)]) (i := 0) (d := true) (po := b.port) (pr := none) (ip := 0) (fl := 0) (df := true) (zf := true) (md := .user) (it := b.idtr)
      refine ⟨_, if_pos ⟨by rw [e7]; exact V.read (by komega) (by komega), Nat.lt_of_le_of_lt (Nat.le_of_eq (rw 0 (by decide))) a4, (rw 1 (by decide)).trans a5, (congrArg legal (rw 2 (by decide))).trans a6, (rw 4 (by decide)).trans a7⟩,
        ⟨⟨S1.regs, S.words, S.stack, S.ktab, S.cr3⟩, .refl, rfl, rfl, rfl, nofun, fun _ => ⟨⟨_, rfl, by rw [W_nat (lt 2), rw 2 (by decide)], (W_nat (lt 0)).trans (rw 0 (by decide))⟩, w.cr3⟩⟩⟩
    | _ => cases T
  | pushr r =>
    cases T
    obtain ⟨n1, n2, n3⟩ := of_decide_eq_true F
    have l1 := next_lt n1 l76
    have x : (b.st.g (R r)).toNat = c.g r := (S.regs _).trans (congrArg _ (R_val n2))
    exact push_next (i := .pushr r) (o' := .push (R r)) S V C w md Th (v := c.g r) (by rw [← x]; exact (b.st.g _).isLt) n1 n3 l1 (dn _ l1) nofun (by rw [← x]; rfl) e
  | mov d r =>
    cases T; cases e
    obtain ⟨rfl, rfl, n⟩ := of_decide_eq_true F
    refine ⟨_, rfl, put_next (i := .mov 0 4) (r := 0) (n := c.g 4) (fl := b.st.fl) S Th nofun (by decide) (by show (BitVec.setWidth 64 (b.st.g 4)).toNat = _; rw [BitVec.setWidth_eq]; exact S.regs 4) ?_⟩
    have a := w.sp; have q := w.cr3
    rcases n with rfl | rfl
    · exact ⟨by decide, a, fun _ => w.ksp (by decide), q, by omega, by omega, by omega, by omega⟩
    · exact ⟨by decide, a, by omega, q, by omega, by omega, fun _ => (MIR.Calls.upd_same c.g 0 (c.g 4)).trans (w.r4 (by decide) (by decide)), by omega⟩
  | stsp =>
    cases T
    obtain rfl := of_decide_eq_true F
    have e : (if _ then _ else _) = some c' := e
    split at e
    case isFalse => cases e
    cases e
    have x : (b.st.g 7).toNat = c.g 7 := S.regs 7
    have S1 := S.push (q := u.ksp) (v := c.g 7) u.ksp_in (by rw [← x]; exact (b.st.g _).isLt)
    refine ⟨⟨{ b.st with mem := wrN b.st.mem 8 (W u.ksp) (c.g 7) }, b.df, b.cr3, W (u.int.loc 55), b.prog, b.port, b.idtr⟩, ?_, ⟨⟨S1.regs, S1.words, S1.stack, S1.ktab, S1.cr3⟩, .wr (by omega) (by omega), rfl, rfl, rfl, nofun, fun _ => ⟨⟨Th.1, rfl, Th.2⟩, ?_⟩⟩⟩
    · show (Machine.exec _ _ (.store .q (abs u.ksp) 7) _).map _ = _
      rw [store_ok V (by komega) (by komega), x]; rfl
    · exact ⟨by decide, w.sp, by omega, w.cr3, fun _ _ => w.r4 (by decide) (by decide), by omega, by omega, by omega⟩
  | ldsp =>
    cases T
    obtain rfl := of_decide_eq_true F
    have e : (if _ then _ else _) = some c' := e
    split at e
    case isFalse => cases e
    cases e
    refine ⟨_, ?_, put_next (i := .ldsp) (pc := 40) (r := 7) (n := c.stk u.ksp) (fl := b.st.fl) (x := W (wd b.st.mem u.ksp)) S Th nofun (by decide) (by rw [W_nat (wd_lt _ _)]; exact S.stack _ u.ksp_in) ?_⟩
    · show (Machine.exec _ _ (.load .q false 7 (abs u.ksp)) _).map _ = _
      rw [load_ok V (by komega) (by komega)]; rfl
    · exact ⟨by decide, by show upd c.g 7 (c.stk u.ksp) 7 + 48 = _; rw [MIR.Calls.upd_same]; exact w.ksp (by decide), by omega, w.cr3, by omega, by omega, by omega, by omega⟩
  | ret =>
    cases T
    have e : (if _ then _ else _) = some c' := e
    split at e
    case isFalse => cases e
    rename_i h
    cases e
    obtain ⟨o1, o2, o3⟩ := on_iff.1 h.1
    have e7 := S.sp
    have S1 := S.put 7 (W (c.g 7) + 8) (n := c.g 7 + 8) (by rw [show (8 : Word) = W 8 from rfl, W_add, W_nat (by omega)]) (i := 0) (d := true) (po := b.port) (pr := none) (ip := 0) (fl := 0) (df := true) (zf := true) (md := .user) (it := b.idtr)
    refine ⟨⟨b.st.put 7 (W (c.g 7) + 8), b.df, b.cr3, W (wd b.st.mem (c.g 7)), b.prog, b.port, b.idtr⟩, ?_, ⟨⟨S1.regs, S.words, S.stack, S.ktab, S.cr3⟩, .refl, rfl, rfl, rfl, fun _ => ⟨Th.1, Th.2, by rw [W_nat (wd_lt _ _)]; exact S.stack _ h.1⟩, fun h => absurd rfl h⟩⟩
    show (if may _ 8 (b.st.g Machine.rsp) then some (b.st.put Machine.rsp (b.st.g Machine.rsp + 8), BitVec.ofNat 64 (rdN b.st.mem 8 (b.st.g Machine.rsp))) else none).map _ = _
    rw [e7, if_pos (V.rd (by komega) (by komega))]; rfl
end

/-! ### Programs, and the way into the kernel -/
section
variable {u : ULay} {p : Nat} {X : PMem} {H0 : Heap Val} {pc : Nat} {m0 : Mach} {l : List Round} {io : List Io} {s0 c : Cpu} {b : Proc}
theorem Hist.begins {ph} (H : Hist u p X H0 pc m0 l io ph) : ∃ s, Begins u p X H0 pc m0 s := by induction H with | start B => exact ⟨_, B⟩ | go _ _ ih => exact ih
/-- the top table of the program that runs is one of the kernel's 256 frames, and has the kernel's entry -/
theorem reached_root {m : Mach} (Rc : Reached p X H0 m) (nz : m.c ≠ 0) : 4096 ≤ m.c ∧ m.c < 4352 ∧ ∀ Y, machine Y p m.h (m.c * 512 + 511) = kent := by
  obtain ⟨S, K, I, _⟩ := Rc.inv
  have hc : K.cur < 16 := by have := I.ok.cur; have := mt I.halted.2 nz; omega
  have lv := I.cur_live hc
  have e := (I.running lv).2 rfl
  rw [I.sys.cr3 lv] at e
  obtain ⟨⟨hr, w, ow⟩, G⟩ := And.intro (I.sys.good.1.space _ lv) I.sys.good.2
  refine ⟨by omega, by omega, fun Y => ?_⟩
  rw [I.sys.machine, e, show (S.root K.cur - 1 + 4096) * 512 + 511 = 2097152 + ((S.root K.cur - 1) * 512 + 511) by omega, phys_in (by omega)]
  exact G.kernel _ _ hr ow rfl
/-- **the call**, and the memory with which it was made -/
theorem call_known {s} (H : Hist u p X H0 pc m0 l io (.code s0 s)) : Called u s0 ∧ KTab X ∧ 4096 ≤ s0.g 4 ∧ s0.g 4 < 4352 ∧ ∀ Y, machine Y p s0.h (s0.g 4 * 512 + 511) = kent := by
  obtain ⟨s1, B⟩ := Hist.begins H
  have key : ∀ {l}, Trap.Entry.UserCode.Rounds p X m0 l io (Trap.Entry.UserCode.handed p X s0.h (s0.g 4)) → s0.g 4 ≠ 0 → 4096 ≤ s0.g 4 ∧ s0.g 4 < 4352 ∧ ∀ Y, machine Y p s0.h (s0.g 4 * 512 + 511) = kent := fun R nz => by
    obtain ⟨as, L⟩ := R.life B.ready.1.reached
    exact reached_root (Trap.Entry.UserCode.Reached.life B.ready.1.reached L) nz
  obtain ⟨ph, Q, s', e⟩ := H.leads.same.some
  rcases e with rfl | rfl
  · obtain ⟨C, _, md, O, m, as, F, L, U⟩ := Q
    have nz := F.user.1 md
    rw [Trap.Entry.UserCode.life_c L U] at nz
    exact ⟨C, B.tab, key O nz⟩
  · obtain ⟨C, _, _, O, _, _, _, _, ok⟩ := Q
    exact ⟨C, B.tab, key O ok.1⟩
/-- while a program runs: the caller's registers wait on its stack, and the state is one of Trap.lean -/
theorem user_known (H : Hist u p X H0 pc m0 l io (.code s0 c)) (md : c.mode = .user) : Saved u s0 c.stk ∧ ∃ m, Fine p X H0 c m ∧ m.c = s0.g 4 := by
  cases H.leads with
  | step m' => rw [md] at m'; cases m'
  | here Q => obtain ⟨_, S, _, _, m, as, F, L, U⟩ := Q; exact ⟨S, m, F, Trap.Entry.UserCode.life_c L U⟩
theorem Fine.root {m} (F : Fine p X H0 c m) (md : c.mode = .user) : Root m.c p c ∧ c.cr3 = m.c * 4096 := by
  obtain ⟨a, b, k⟩ := reached_root F.reached (F.user.1 md)
  exact ⟨⟨a, b, by rw [← F.shows.h]; exact k _⟩, (F.runs md).1⟩
/-- **A program's page tables say the same** in the memory of bytes as in the other model -/
theorem user_same {m} (S : Same u p b c) (F : Fine p X H0 c m) (md : c.mode = .user) (va a) : user (tabs b.st.mem) (b.cr3.toNat / 4096) va a = user (machine c.X p c.h) (c.cr3 / 4096) va a := by
  obtain ⟨S', K, I, _⟩ := F.inv
  have hc : K.cur < 16 := by have := I.ok.cur; have := mt I.halted.2 (F.user.1 md); omega
  have lv := I.cur_live hc
  have e := (I.running lv).2 rfl
  rw [I.sys.cr3 lv] at e
  have q : tabs b.st.mem = phys (tabs b.st.mem) S'.m := funext fun k => by
    by_cases h : 2097152 ≤ k ∧ k < 2097152 + 131072
    · rw [S.tabs_in h, ← F.shows.h, I.sys.machine]; unfold phys; rw [if_pos h, if_pos h]
    · unfold phys; rw [if_neg h]
  rw [S.cr3, (F.runs md).1, Nat.mul_div_cancel _ (by decide), q, ← F.shows.h, I.sys.machine, e]
  exact I.sys.good.2.user_congr (fun _ _ _ _ _ _ _ => rfl) (I.sys.good.1.space _ lv) _ _ va a
/-- and what it can reach is in the kernel's frames -/
theorem user_in {m} (F : Fine p X H0 c m) (md : c.mode = .user) {va a pa} (h : user (machine c.X p c.h) (c.cr3 / 4096) va a = some pa) : 16777216 ≤ pa ∧ pa < 17825792 := by
  obtain ⟨S', K, I, _⟩ := F.inv
  have hc : K.cur < 16 := by have := I.ok.cur; have := mt I.halted.2 (F.user.1 md); omega
  have lv := I.cur_live hc
  have e := (I.running lv).2 rfl
  rw [I.sys.cr3 lv] at e
  rw [(F.runs md).1, Nat.mul_div_cancel _ (by decide), ← F.shows.h, I.sys.machine, e] at h
  obtain ⟨g, w, hg, _, rfl, _⟩ := I.sys.good.2.user_own (I.sys.good.1.space _ lv) h
  omega
/-- **A program writes a byte**: in the other model it writes the word that this byte is in, with the other bytes as they were -/
theorem poke_ok {m} (S : Same u p b c) (F : Fine p X H0 c m) (md : c.mode = .user) (sp : Nat) (va : Word) (x : BitVec 8) : ∃ v, v < 2 ^ 64 ∧
    Same u p { b with st := { b.st with mem := poke b.st.mem (b.cr3.toNat / 4096) va x } } { c with X := (cpuWrite p c.mach va.toNat v).X, h := (cpuWrite p c.mach va.toNat v).h } ∧ Stay u sp b.st.mem (poke b.st.mem (b.cr3.toNat / 4096) va x) := by
  have us := user_same S F md va.toNat .write
  unfold poke
  rw [us]
  cases q : user (machine c.X p c.h) (c.cr3 / 4096) va.toNat .write with
  | none =>
    have e : cpuWrite p c.mach va.toNat 0 = c.mach := by unfold cpuWrite; rw [show user (machine c.mach.X p c.mach.h) c.mach.c va.toNat .write = none from q]
    exact ⟨0, by decide, by rw [e]; exact S, .refl⟩
  | some pa =>
    have r := user_in F md q
    have k := kv_num
    obtain ⟨g1, g2, g3, g4, _, _⟩ := geo u
    have in_ := u.int_in; have kb := on_iff.1 u.ksp_in; have ow := u.own_in
    dsimp only
    rw [if_pos (by omega)]
    -- a byte somewhere else
    have far : ∀ y : Word, y.toNat ≠ KV + pa → (if y = W (KV + pa) then x else b.st.mem y) = b.st.mem y := fun y h => if_neg fun e => h (by rw [e, W_nat (by omega)])
    have wfar : ∀ a, a + 8 < 2 ^ 64 → (a + 8 ≤ KV + pa ∨ KV + pa < a) → wd (fun y => if y = W (KV + pa) then x else b.st.mem y) a = wd b.st.mem a := fun a h o =>
      rdN_congr 8 a fun j lj => far _ (by rw [W_nat (by omega)]; omega)
    obtain ⟨v, hv⟩ : ∃ v, wd (fun y => if y = W (KV + pa) then x else b.st.mem y) (KV + pa / 8 * 8) = v := ⟨_, rfl⟩
    have e : cpuWrite p c.mach va.toNat v = { c.mach with h := hset c.h (p + 4 + (pa / 8 - 2097152)) (.int (v : Int)) } := by
      unfold cpuWrite; rw [show user (machine c.mach.X p c.mach.h) c.mach.c va.toNat .write = some pa from q]; exact if_pos (by omega)
    refine ⟨v, hv ▸ wd_lt _ _, ?_, fun y ⟨o1, _⟩ => far y (by omega)⟩
    rw [e]
    refine ⟨S.regs, fun i hi => ?_, fun a h => ?_, fun j h1 h2 => ?_, S.cr3⟩
    · refine Eq.trans ?_ (num_hset c.h _ _ v).symm
      by_cases h : i = 4 + (pa / 8 - 2097152)
      · rw [if_pos (by omega), ← hv, show u.int.kv + 8 * i = KV + pa / 8 * 8 by omega]
      · rw [if_neg (by omega)]; exact (wfar _ (by omega) (by omega)).trans (S.words i hi)
    · obtain ⟨h1, h2, h3⟩ := on_iff.1 h
      exact (wfar _ (by omega) (by omega)).trans (S.stack a h)
    · exact (wfar _ (by omega) (by omega)).trans (S.ktab j h1 h2)
/-- **The processor enters the kernel** in both models in the same way -/
theorem deliver_ok (S : Same u p b c) (C : Called u s0) (Sv : Saved u s0 c.stk) (cr : c.cr3 = s0.g 4 * 4096) {f : Word} (hf : f.toNat = c.fl) (ip : b.ip.toNat = c.ip) {e : Event} (ok : e.ok) (cs ss err : Word) :
    Same u p (b.deliver u f e cs ss err) (deliver u.int c e cs.toNat ss.toNat err.toNat) ∧ There u (b.deliver u f e cs ss err) (deliver u.int c e cs.toNat ss.toNat err.toNat) ∧ Stay u (s0.g 7) b.st.mem (b.deliver u f e cs ss err).st.mem ∧
    ∃ pc, (deliver u.int c e cs.toNat ss.toNat err.toNat).mode = .kern pc ∧ Where u s0 (deliver u.int c e cs.toNat ss.toNat err.toNat) pc := by
  have k := kv_num
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := geo u
  have in_ := u.int_in; have kb := on_iff.1 u.ksp_in; have ki := u.int_ksp
  have o : ∀ j, j = 8 ∨ j = 16 ∨ j = 24 ∨ j = 32 ∨ j = 40 ∨ j = 48 → u.all.on (u.int.top - j) = true := fun j h => on_iff.2 (by omega)
  have x7 : (b.st.g 7).toNat = c.g 7 := S.regs 7
  have S5 := ((((S.push (o 8 (by omega)) ss.isLt).push (o 16 (by omega)) (x7 ▸ (b.st.g 7).isLt)).push (o 24 (by omega)) (hf ▸ f.isLt)).push (o 32 (by omega)) cs.isLt).push (o 40 (by omega)) (ip ▸ b.ip.isLt)
  have Y5 : Stay u (s0.g 7) b.st.mem _ := ((((Stay.refl.trans (.wr (a := u.int.top - 8) (v := ss.toNat) (by omega) (by omega))).trans (.wr (a := u.int.top - 16) (v := c.g 7) (by omega) (by omega))).trans (.wr (a := u.int.top - 24) (v := c.fl) (by omega) (by omega))).trans
    (.wr (a := u.int.top - 32) (v := cs.toNat) (by omega) (by omega))).trans (.wr (a := u.int.top - 40) (v := c.ip) (by omega) (by omega))
  -- rsp, and an address where the code begins
  have fin : ∀ {m stk j df1 df2 zf2 fl2 q pr po it} {md : Mode}, Same u p { b with st := { b.st with mem := m } } { c with stk := stk } → (j = 40 ∨ j = 48) →
      Same u p ⟨⟨fun r => if r = 7 then W (u.int.top - j) else b.st.g r, fl2, m⟩, df1, b.cr3, q, pr, po, it⟩ ⟨c.X, c.h, upd c.g 7 (u.int.top - j), c.ip, c.fl, df2, zf2, c.cr3, stk, md⟩ := fun {m stk j _ _ _ _ _ _ _ _ _} S hj => by
    refine ⟨fun r => ?_, S.words, S.stack, S.ktab, S.cr3⟩
    show (if r = 7 then W (u.int.top - j) else b.st.g r).toNat = if r.val = 7 then _ else c.g r.val
    by_cases h : r = 7
    · subst h; exact W_nat (by omega)
    · have h' : r.val ≠ 7 := fun e => h (Fin.ext e)
      rw [if_neg h, if_neg h']; exact S.regs r
  have wh : ∀ {q j stk zf df}, (q = 0 ∧ j = 40 ∨ q = 3 ∧ j = 40 ∨ q = 9 ∧ j = 40 ∨ q = 6 ∧ j = 40 ∨ q = 10 ∧ j = 48) → stk u.ksp = c.stk u.ksp → Where u s0 ⟨c.X, c.h, upd c.g 7 (u.int.top - j), c.ip, c.fl, df, zf, c.cr3, stk, .kern q⟩ q := fun {q j stk zf df} h e => by
    have dq : dep q = j ∧ q < 11 := by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    refine ⟨by omega, ?_, fun _ => (congrArg (· + 48) e).trans Sv.ksp, by rw [if_pos (by omega)]; exact cr, by omega, by omega, by omega, by omega⟩
    show upd c.g 7 (u.int.top - j) 7 + dep q = _
    rw [MIR.Calls.upd_same, if_pos (by omega)]; omega
  have k5 : ∀ {v1 v2 v3 v4 v5 : Nat}, upd (upd (upd (upd (upd c.stk (u.int.top - 8) v1) (u.int.top - 16) v2) (u.int.top - 24) v3) (u.int.top - 32) v4) (u.int.top - 40) v5 u.ksp = c.stk u.ksp := by
    intros; simp only [Trap.Entry.upd_at]; repeat rw [if_neg (by omega)]
  unfold Proc.deliver There deliver
  dsimp only
  rw [hf, x7, ip]
  rcases Trap.Entry.Event.entry ok with ⟨h2, h⟩ | ⟨h2, h, _⟩
  · rw [h2]
    simp only [Bool.false_eq_true, if_false]
    exact ⟨fin S5 (.inl rfl), by simp, Y5, _, rfl, wh (by rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> simp) k5⟩
  · rw [h2, h]
    simp only [if_true]
    refine ⟨fin (S5.push (o 48 (by omega)) err.isLt) (.inr rfl), by simp, Y5.trans (.wr (by omega) (by omega)), _, rfl, wh (by simp) ?_⟩
    show upd _ _ _ _ = _
    exact (MIR.Calls.upd_ne _ _ (by omega)).trans k5
end

/-! ## Part 5. One call of `user` -/
/-- **`user` runs, or a program**, in a call that began in state `s0`, when memory was `mem0`: `b` shows the state `c` of the other model, which has this history -/
structure Inside (u : ULay) (p : Nat) (X : PMem) (H0 : Heap Val) (pc : Nat) (m0 : Mach) (l : List Round) (io : List Io) (s0 : Cpu) (mem0 : Word → BitVec 8) (b : Proc) (c : Cpu) : Prop where
  hist : Hist u p X H0 pc m0 l io (.code s0 c)
  same : Same u p b c
  there : There u b c
  X : c.X = X
  root : Root (s0.g 4) p c
  pos : match c.mode with | .kern q => Where u s0 c q | _ => c.cr3 = s0.g 4 * 4096
  stay : Stay u (s0.g 7) mem0 b.st.mem
  idt : b.idtr = u.mainT
/-- **`user` has returned**: the caller goes on at `b.ip` -/
structure Back (u : ULay) (p : Nat) (X : PMem) (H0 : Heap Val) (pc : Nat) (m0 : Mach) (l : List Round) (io : List Io) (s0 : Cpu) (mem0 : Word → BitVec 8) (b : Proc) (c : Cpu) : Prop where
  hist : Hist u p X H0 pc m0 l io (.back s0 c)
  same : Same u p b c
  prog : b.prog = none
  df : b.df = c.df
  ip : b.ip.toNat = c.ip
  /-- the kernel's own page tables are in use -/
  cr3 : b.cr3.toNat = kcr3
  stay : Stay u (s0.g 7) mem0 b.st.mem
  idt : b.idtr = u.mainT
section
variable {u : ULay} {p : Nat} {X : PMem} {H0 : Heap Val} {pc : Nat} {m0 : Mach} {l : List Round} {io : List Io} {s0 c : Cpu} {b : Proc} {mem0 : Word → BitVec 8} {code : XCode}
/-- the call -/
theorem Inside.start (H : Hist u p X H0 pc m0 l io (.code s0 s0)) (S : Same u p b s0) (eX : s0.X = X) (h1 : b.prog = none) (h2 : b.ip = W (u.int.loc Trap.Entry.UserCode.entry)) (h3 : b.df = s0.df) (h4 : b.idtr = u.mainT) : Inside u p X H0 pc m0 l io s0 b.st.mem b s0 := by
  obtain ⟨C, T, r1, r2, r3⟩ := call_known H
  refine ⟨H, S, ?_, eX, ⟨r1, r2, r3 _⟩, ?_, .refl, h4⟩
  · unfold There; rw [C.mode]; exact ⟨h1, h2, h3⟩
  · rw [C.mode]; show Where u s0 s0 48; exact ⟨by decide, rfl, by omega, C.cr3, fun _ _ => rfl, by omega, by omega, by omega⟩
theorem Inside.port (I : Inside u p X H0 pc m0 l io s0 mem0 b c) (d : Uart) : Inside u p X H0 pc m0 l io s0 mem0 { b with port := d } c :=
  ⟨I.hist, ⟨I.same.regs, I.same.words, I.same.stack, I.same.ktab, I.same.cr3⟩, I.there, I.X, I.root, I.pos, I.stay, I.idt⟩
/-- the kernel can be reached all the time -/
theorem Inside.sees (I : Inside u p X H0 pc m0 l io s0 mem0 b c) : ∀ a, a < 2 ^ 30 → ∀ acc, kern (tabs b.st.mem) (b.cr3.toNat / 4096) (KV + a) acc = if kmay a acc then some a else none := by
  have T := (call_known I.hist).2.1
  refine I.same.sees (I.X ▸ T) I.root ?_
  have := I.pos
  split at this
  · rw [this.cr3]; split; exact .inr rfl; exact .inl rfl
  · exact .inr this
theorem tr_io {i o} (h : tr u i = some o) : o.io = false := by
  cases i with
  | old j => cases j <;> cases h <;> rfl
  | _ => cases h; rfl
theorem tr_lidt {i o} (h : tr u i = some o) (t) : o ≠ .lidt t := by
  cases i with
  | old j => cases j <;> cases h <;> nofun
  | _ => cases h; nofun
theorem Hist.step {c'} (H : Hist u p X H0 pc m0 l io (.code s0 c)) {ph} (g : Trap.Entry.UserCode.CStep u p (.code s0 c) [] (some ph)) (e : ph = .code s0 c' ∨ ph = .back s0 c') : Hist u p X H0 pc m0 l io ph := by
  have := H.go g
  rwa [List.append_nil, show l ++ Phase.round (.code s0 c) = l from List.append_nil l] at this
/-- **One step on the memory of bytes is one step of the other model**, and none fails -/
theorem Inside.act (P : Placed u code) (I : Inside u p X H0 pc m0 l io s0 mem0 b c) {ob} (g : Act u code b ob) : ∃ b', ob = some b' ∧
    ((∃ c', Trap.Entry.UserCode.CStep u p (.code s0 c) [] (some (.code s0 c')) ∧ Inside u p X H0 pc m0 l io s0 mem0 b' c') ∨ ∃ c', Trap.Entry.UserCode.CStep u p (.code s0 c) [] (some (.back s0 c')) ∧ Back u p X H0 pc m0 l io s0 mem0 b' c') := by
  obtain ⟨C, T, r1, r2, r3⟩ := call_known I.hist
  have V0 := I.sees
  have V : Free b := fun a h h' acc => at_of V0 h h' acc
  have nf := Trap.Entry.UserCode.user_never_fails (o1 := []) I.hist
  have Th := I.there; have Ps := I.pos
  unfold There at Th
  cases md : c.mode with
  | halted => rw [md] at Th; cases Th
  | kern q =>
    rw [md] at Th Ps
    dsimp only at Th Ps
    obtain ⟨t1, t2, t3⟩ := Th
    obtain ⟨i, hi⟩ : ∃ i, ucode[q]? = some i := ⟨_, List.getElem?_eq_getElem (by rw [ucode_len]; exact Ps.lt)⟩
    obtain ⟨o, eo, co⟩ := P q i hi
    rw [← t2] at co
    have ti : ∀ {b'}, ob = some b' → b'.idtr = u.mainT := fun {b'} e => (act_idt (fun t n h => tr_lidt eo t (by cases co.symm.trans h; rfl)) (e ▸ g)).trans I.idt
    cases g with
    | plain any _ co' _ =>
      cases co.symm.trans co'
      cases e : uexec u p q c i with
      | none =>
        refine absurd ?_ nf
        by_cases h : i = .ret
        · subst h; have := Trap.Entry.UserCode.CStep.ret (u := u) (p := p) (s0 := s0) md hi; rwa [e] at this
        · have := Trap.Entry.UserCode.CStep.one (u := u) (p := p) (s0 := s0) md hi h; rwa [e] at this
      | some c' =>
        obtain ⟨b', ex, N⟩ := step_ok I.same V C r2 Ps md ⟨t1, t3⟩ hi e eo any
        refine ⟨b', ex, ?_⟩
        by_cases h : i = .ret
        · subst h
          have g := Trap.Entry.UserCode.CStep.ret (u := u) (p := p) (s0 := s0) md hi
          rw [e] at g
          obtain ⟨a1, a2, a3⟩ := N.ret rfl
          have q47 : q = 47 := by
            have := fit_at hi
            unfold fits at this
            simp only [Bool.and_eq_true, decide_eq_true_eq] at this
            exact this.1.2
          have ecr : c'.cr3 = c.cr3 := by
            have e : (if _ then _ else _) = some c' := e
            split at e
            · cases e; rfl
            · cases e
          exact .inr ⟨c', g, Hist.step I.hist g (.inr rfl), N.same, a1, a2, a3, N.same.cr3.trans (ecr.trans (by have := Ps.cr3; subst q47; exact this)), I.stay.trans N.stay, ti ex⟩
        · have g := Trap.Entry.UserCode.CStep.one (u := u) (p := p) (s0 := s0) md hi h
          rw [e] at g
          obtain ⟨a1, a2⟩ := N.go h
          refine .inl ⟨c', g, Hist.step I.hist g (.inl rfl), N.same, a1, N.X.trans I.X, ⟨r1, r2, ?_⟩, a2, I.stay.trans N.stay, ti ex⟩
          rw [N.mach]; exact I.root.2.2
    | status _ co' => cases co.symm.trans co'; cases tr_io eo
    | fetch _ co' => cases co.symm.trans co'; cases tr_io eo
    | send _ co' => cases co.symm.trans co'; cases tr_io eo
    | arm _ co' => cases co.symm.trans co'; cases tr_io eo
    | wait _ _ _ _ co' => cases co.symm.trans co'; cases tr_io eo
    | early _ co' => cases co.symm.trans co'; cases tr_io eo
    | busy _ co' => cases co.symm.trans co'; cases tr_io eo
    | elsewhere _ co' => rcases co' with ⟨co', _⟩ | ⟨co', _⟩ <;> (cases co.symm.trans co'; cases tr_io eo)
    | lost _ co' => cases co.symm.trans co'
    | blind _ n =>
      refine absurd (fun j hj => ?_) n
      have := u.int.code q; have k := kv_num
      rw [t2, W_add]; exact V.fetch (by omega) (by omega)
    | comp h => cases t1.symm.trans h
    | write h => cases t1.symm.trans h
    | event h => cases t1.symm.trans h
    | astray h => cases t1.symm.trans h
    | dark h => cases t1.symm.trans h
  | user =>
    rw [md] at Th Ps
    dsimp only at Th Ps
    obtain ⟨f, t1, t2, t3⟩ := Th
    obtain ⟨Sv, m, F, em⟩ := user_known I.hist md
    -- after a step of the program
    have go : ∀ {a c' b'}, UStep u.int p c a c' → c'.mode = .user → c'.X = c.X → Same u p b' c' → There u b' c' → c'.cr3 = c.cr3 → Stay u (s0.g 7) b.st.mem b'.st.mem → b'.idtr = b.idtr →
        ∃ c', Trap.Entry.UserCode.CStep u p (.code s0 c) [] (some (.code s0 c')) ∧ Inside u p X H0 pc m0 l io s0 mem0 b' c' := fun {a c' b'} g md' eX S' T' cr St' it => by
      have g : Trap.Entry.UserCode.CStep u p (.code s0 c) [] (some (.code s0 c')) := .user g
      have H' := Hist.step (c' := c') I.hist g (.inl rfl)
      obtain ⟨_, m', F', em'⟩ := user_known H' md'
      exact ⟨c', g, H', S', T', eX.trans I.X, em' ▸ (Fine.root F' md').1, by rw [md']; exact cr.trans Ps, I.stay.trans St', it.trans I.idt⟩
    cases g with
    | plain _ h => cases t1.symm.trans h
    | status h => cases t1.symm.trans h
    | fetch h => cases t1.symm.trans h
    | send h => cases t1.symm.trans h
    | arm h => cases t1.symm.trans h
    | wait _ _ _ h => cases t1.symm.trans h
    | early h => cases t1.symm.trans h
    | busy h => cases t1.symm.trans h
    | elsewhere h => cases t1.symm.trans h
    | lost h => cases t1.symm.trans h
    | blind h => cases t1.symm.trans h
    | @comp _ g ip f' h leg =>
      have g1 := UStep.comp (y := u.int) (p := p) (s := c) (g := fun i => (g (R i)).toNat) (ip := ip.toNat) (fl := f'.toNat) md (fun i _ => (g (R i)).isLt) ip.isLt leg
      refine ⟨_, rfl, .inl (go g1 md rfl ⟨fun r => ?_, I.same.words, I.same.stack, I.same.ktab, I.same.cr3⟩ ?_ rfl .refl rfl)⟩
      · show (g r).toNat = (g (R r.val)).toNat
        rw [show R r.val = r from Fin.ext (Nat.mod_eq_of_lt r.isLt)]
      · unfold There; dsimp only; rw [md]; exact ⟨f', rfl, rfl, rfl⟩
    | @write _ va x h =>
      obtain ⟨v, lv, S', St'⟩ := poke_ok I.same F md (s0.g 7) va x
      have g1 := UStep.write (y := u.int) (p := p) (s := c) (va := va.toNat) (v := v) md lv
      refine ⟨_, rfl, .inl (go g1 md ?_ S' ?_ rfl St' rfl)⟩
      · have Q := Hist.step (c' := _) I.hist (.user g1) (.inl rfl)
        obtain ⟨_, _, F', _⟩ := user_known Q md
        exact F'.eX.trans I.X.symm
      · unfold There; dsimp only; rw [md]; exact ⟨f, t1, t2, t3⟩
    | @event f' e cs ss err h _ ok =>
      cases t1.symm.trans h
      obtain ⟨S', T', St', q, md', w⟩ := deliver_ok I.same C Sv Ps t2 t3 ok cs ss err
      have g1 : Trap.Entry.UserCode.CStep u p (.code s0 c) [] (some (.code s0 _)) := .user (.event (cs := cs.toNat) (ss := ss.toNat) (err := err.toNat) md ok)
      exact ⟨_, rfl, .inl ⟨_, g1, Hist.step (c' := _) I.hist g1 (.inl rfl), S', T', I.X, I.root, by rw [md']; exact w, I.stay.trans St', I.idt⟩⟩
    | astray _ n => exact absurd I.idt n
    | dark h n => exact absurd V0 n
/-- nothing goes wrong, and there is a next step -/
theorem Inside.safe (P : Placed u code) (I : Inside u p X H0 pc m0 l io s0 mem0 b c) : ¬ Go u code b none ∧ ∃ b', Go u code b (some b') := by
  constructor
  · intro ⟨_, g⟩
    obtain ⟨_, e, _⟩ := (I.port _).act P g
    cases e
  · have key : ∃ ob, Act u code b ob := by
      have Th := I.there; have Ps := I.pos
      unfold There at Th
      split at Th <;> rename_i md
      · rw [md] at Ps; dsimp only at Ps
        obtain ⟨o, eo, co⟩ := P _ _ (List.getElem?_eq_getElem (by rw [ucode_len]; exact Ps.lt))
        exact ⟨_, .plain ⟨true, true, true, true⟩ Th.1 (Th.2.1 ▸ co) (tr_io eo)⟩
      · obtain ⟨f, h, _⟩ := Th
        exact ⟨_, .comp (g := b.st.g) (ip := 0) (f' := 514) h (by decide)⟩
      · cases Th
    obtain ⟨ob, g⟩ := key
    obtain ⟨b', rfl, _⟩ := I.act P g
    exact ⟨b', .mk (Trap.Entry.Port.Own.refl _) g⟩
/-- a step, while the port does what it likes -/
theorem Inside.go (P : Placed u code) (I : Inside u p X H0 pc m0 l io s0 mem0 b c) {b'} (g : Go u code b (some b')) :
    (∃ c', Trap.Entry.UserCode.CStep u p (.code s0 c) [] (some (.code s0 c')) ∧ Inside u p X H0 pc m0 l io s0 mem0 b' c') ∨ ∃ c', Trap.Entry.UserCode.CStep u p (.code s0 c) [] (some (.back s0 c')) ∧ Back u p X H0 pc m0 l io s0 mem0 b' c' := by
  obtain ⟨_, g⟩ := g
  obtain ⟨_, e, h⟩ := (I.port _).act P g
  cases e; exact h
end
/-- any number of steps -/
inductive Run (u : ULay) (code : XCode) (x : Proc) : Proc → Prop
  | nil : Run u code x x
  | snoc {y z} : Run u code x y → Go u code y (some z) → Run u code x z
/-- from here the machine gets to a state with `Q`: on every path, after finitely many steps, and nothing bad happens on the way -/
inductive Leads (u : ULay) (code : XCode) (Q : Proc → Prop) : Proc → Prop
  | here {b} : Q b → Leads u code Q b
  | step {b} : ¬ Go u code b none → (∃ b', Go u code b (some b')) → (∀ b', Go u code b (some b') → Leads u code Q b') → Leads u code Q b
theorem Leads.imp {u code Q Q' b} (h : Leads u code Q b) (i : ∀ b, Q b → Q' b) : Leads u code Q' b := by
  induction h with
  | here q => exact .here (i _ q)
  | step n e _ ih => exact .step n e ih
section
variable {u : ULay} {p : Nat} {X : PMem} {H0 : Heap Val} {pc : Nat} {m0 : Mach} {l : List Round} {io : List Io} {s0 c : Cpu} {b b0 : Proc} {mem0 : Word → BitVec 8} {code : XCode}
/-- **Any run from a call of `user`**, whatever programs do, whenever they are interrupted, and whatever the port does meanwhile: either `user` or a program still runs, and then nothing goes wrong and there is a next step (`Inside.safe`); or `user` has returned, at some moment, as `Back` says -/
theorem user_run (P : Placed u code) (I : Inside u p X H0 pc m0 l io s0 mem0 b0 c) (g : Run u code b0 b) :
    (∃ c, Inside u p X H0 pc m0 l io s0 mem0 b c) ∨ ∃ b1 c, Run u code b0 b1 ∧ Back u p X H0 pc m0 l io s0 mem0 b1 c ∧ Run u code b1 b := by
  induction g with
  | nil => exact .inl ⟨c, I⟩
  | snoc r g ih =>
    rcases ih with ⟨c, I⟩ | ⟨b1, c, r1, B, r2⟩
    · rcases I.go P g with ⟨c', _, I'⟩ | ⟨c', _, B⟩
      · exact .inl ⟨c', I'⟩
      · exact .inr ⟨_, c', .snoc r g, B, .nil⟩
    · exact .inr ⟨b1, c, r1, B, .snoc r2 g⟩
/-- what the code of `user` gets to in the other model, it gets to here -/
theorem Inside.leads (P : Placed u code) {Q : Phase → Prop} (I : Inside u p X H0 pc m0 l io s0 mem0 b c) (L : Trap.Entry.UserCode.Lead u p Q (.code s0 c)) :
    Leads u code (fun b' => (∃ c', Q (.code s0 c') ∧ Inside u p X H0 pc m0 l io s0 mem0 b' c') ∨ ∃ c', Q (.back s0 c') ∧ Back u p X H0 pc m0 l io s0 mem0 b' c') b := by
  generalize e : Phase.code s0 c = ph at L
  induction L generalizing b c with
  | here q => subst e; exact .here (.inl ⟨c, q, I⟩)
  | step _ _ _ k ih =>
    cases e
    refine .step (I.safe P).1 (I.safe P).2 fun b' g => ?_
    rcases I.go P g with ⟨c', g, I'⟩ | ⟨c', g, B⟩
    · exact ih _ g I' rfl
    · cases k _ g with
      | here q => exact .here (.inr ⟨c', q, B⟩)
/-- **It always comes to an end**: a program runs, or `user` has returned -/
theorem user_ends (P : Placed u code) (I : Inside u p X H0 pc m0 l io s0 mem0 b c) :
    Leads u code (fun b' => (b'.prog.isSome ∧ ∃ c', Inside u p X H0 pc m0 l io s0 mem0 b' c') ∨ ∃ c', Back u p X H0 pc m0 l io s0 mem0 b' c') b :=
  (I.leads P (Trap.Entry.UserCode.user_ends I.hist)).imp fun b' h => by
    rcases h with ⟨c', q, I'⟩ | ⟨c', _, B⟩
    · rcases q with ⟨s', e, md⟩ | ⟨s', e⟩
      · cases e
        have := I'.there
        unfold There at this; rw [md] at this
        obtain ⟨f, h, _⟩ := this
        exact .inl ⟨by rw [h]; rfl, c', I'⟩
      · cases e
    · exact .inr ⟨c', B⟩
/-- **An interrupt ends the call**: a program runs and is interrupted by `e`.  Then `user` returns, with the right reason in rax -/
theorem user_interrupted (P : Placed u code) (I : Inside u p X H0 pc m0 l io s0 mem0 b c) {f} (h : b.prog = some f) {e : Event} (ok : e.ok) (cs ss err : Word) :
    Leads u code (fun b' => ∃ c', Back u p X H0 pc m0 l io s0 mem0 b' c' ∧ (b'.st.g 0).toNat = e.why) (b.deliver u f e cs ss err) := by
  have Th := I.there
  unfold There at Th
  cases md : c.mode with
  | kern q => rw [md] at Th; cases h.symm.trans Th.1
  | halted => rw [md] at Th; cases Th
  | user =>
    rw [md] at Th
    obtain ⟨f', t1, t2, t3⟩ := Th
    cases t1.symm.trans h
    obtain ⟨C, T, r1, r2, r3⟩ := call_known I.hist
    obtain ⟨Sv, m, F, em⟩ := user_known I.hist md
    have Ps := I.pos; rw [md] at Ps
    obtain ⟨S', T', St', q, md', w⟩ := deliver_ok I.same C Sv Ps t2 t3 ok cs ss err
    have g1 := UStep.event (y := u.int) (p := p) (cs := cs.toNat) (ss := ss.toNat) (err := err.toNat) md ok
    have I' : Inside u p X H0 pc m0 l io s0 mem0 (b.deliver u f e cs ss err) _ := ⟨Hist.step (c' := _) I.hist (.user g1) (.inl rfl), S', T', I.X, I.root, by rw [md']; exact w, I.stay.trans St', I.idt⟩
    refine (I'.leads P (Trap.Entry.UserCode.user_returns I.hist g1)).imp fun b' h => ?_
    rcases h with ⟨c', ⟨_, e, _⟩, _⟩ | ⟨c', ⟨s', e, g0, _⟩, B⟩
    · cases e
    · cases e; exact ⟨c', B, (B.same.regs 0).trans g0⟩
end

/-! ## Part 6. Compiled code on the same machine -/
section
theorem may_mono {f g : Word → Bool} (h : ∀ a, f a = true → g a = true) : ∀ {n a}, may f n a = true → may g n a = true
  | 0, _, _ => rfl
  | n + 1, a, k => by
    unfold may at k ⊢
    rw [Bool.and_eq_true] at k ⊢
    exact ⟨h _ k.1, may_mono h k.2⟩
theorem may_byte {f : Word → Bool} : ∀ {n a}, may f n a = true → ∀ x : Word, (x - a).toNat < n → f x = true
  | 0, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, a, k, x, h => by
    unfold may at k
    rw [Bool.and_eq_true] at k
    by_cases e : x = a
    · subst e; exact k.1
    · refine may_byte k.2 x ?_
      have : (x - a).toNat ≠ 0 := fun z => e (by
        have : x - a = 0#64 := BitVec.eq_of_toNat_eq z
        rw [← BitVec.sub_add_cancel x a, this, BitVec.zero_add])
      rw [show x - (a + 1) = x - a - 1 by apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub, BitVec.toNat_add]; omega, BitVec.toNat_sub, show (1 : Word).toNat = 1 from rfl]
      omega
variable {E E' : Env} {n : Word} {o : Machine.Op} {s : Machine.St} {x : Machine.St × Word}
/-- more may be read and written: the same happens -/
theorem exec_mono (r : ∀ a, E.rd a = true → E'.rd a = true) (w : ∀ a, E.wr a = true → E'.wr a = true) (y : E.any = E'.any) (h : Machine.exec E n o s = some x) : Machine.exec E' n o s = some x := by
  have R : ∀ {k a}, may E.rd k a = true → may E'.rd k a = true := may_mono r
  have Wr : ∀ {k a}, may E.wr k a = true → may E'.wr k a = true := may_mono w
  cases o <;> simp only [Machine.exec, y] at h ⊢ <;> first
    | exact h
    | (split at h
       · rename_i c; first
         | (rw [if_pos (R c)]; exact h)
         | (rw [if_pos (Wr c)]; exact h)
         | (rw [if_pos ⟨R c.1, Wr c.2⟩]; exact h)
         | (split at h
            · rename_i c'; rw [if_pos (R c), if_pos (Wr c')]; exact h
            · cases h)
       · cases h)
/-- whether there is a result doesn't depend on the flags that the model leaves open -/
theorem exec_any {any : Flags} (h : Machine.exec E n o s = some x) : ∃ x', Machine.exec ⟨E.rd, E.wr, any⟩ n o s = some x' := by
  cases o <;> simp only [Machine.exec] at h ⊢ <;> first
    | exact ⟨_, rfl⟩
    | (split at h
       · rename_i c; first
         | (rw [if_pos c]; exact ⟨_, rfl⟩)
         | (rw [if_pos c]; split at h
            · rename_i c'; rw [if_pos c']; exact ⟨_, rfl⟩
            · cases h)
         | exact ⟨_, rfl⟩
       · cases h)
/-- bytes that may not be written stay -/
theorem exec_rom (h : Machine.exec E n o s = some x) {a : Word} (w : E.wr a = false) : x.1.mem a = s.mem a := by
  have key : ∀ {k v} {q : Word}, may E.wr k q = true → wrN s.mem k q v a = s.mem a := fun {k v q} m => by
    unfold wrN
    split
    · rename_i c; rw [may_byte m a c] at w; cases w
    · rfl
  cases o <;> simp only [Machine.exec] at h <;> first
    | (cases h; rfl)
    | (cases h; split <;> rfl)
    | (split at h
       · rename_i c; first
         | (cases h; first | rfl | exact key c | exact key c.2)
         | (split at h
            · rename_i c'; cases h; exact key c'
            · cases h)
       · cases h)
end
/-- the instructions of compiled code are in the machine's code -/
def Carries (code : XCode) (cc : Machine.Code) : Prop := ∀ a o n, cc a = some (o, n) → code a = some (.op o, n)
/-- **What compiled code may use**: only the kernel's gigabyte; its instructions are in the first two megabytes, and it may not write there, nor to the kernel's own page tables, frames 4092 to 4094 -/
structure Rights (rd wr : Word → Bool) (cc : Machine.Code) : Prop where
  rd : ∀ a, rd a = true → KV ≤ a.toNat ∧ a.toNat < KV + 2 ^ 30
  wr : ∀ a, wr a = true → KV + 2097152 ≤ a.toNat ∧ a.toNat < KV + 2 ^ 30 ∧ (a.toNat < KV + 16760832 ∨ KV + 16773120 ≤ a.toNat)
  code : ∀ a, cc a ≠ none → KV ≤ a.toNat ∧ a.toNat + 16 ≤ KV + 2097152
/-- the processor as compiled code has it: in the kernel, with the kernel's own page tables -/
structure Calm (b : Proc) : Prop where
  prog : b.prog = none
  cr3 : b.cr3.toNat = kcr3
  tab : KTab (tabs b.st.mem)
theorem Calm.free {b} (C : Calm b) : Free b := fun a h h' acc => at_of (fun a l acc => kern_iff C.tab (by rw [C.cr3]; exact C.tab.top) l acc) h h' acc
theorem Free.at {b} (V : Free b) {a : Word} (h : KV ≤ a.toNat ∧ a.toNat < KV + 2 ^ 30) (acc) : b.at a acc = kmay (a.toNat - KV) acc := by have := V _ h.1 h.2 acc; rwa [W_to] at this
/-- the kernel's own tables, if nothing writes to them -/
theorem tab_keep {m m' : Word → BitVec 8} (T : KTab (tabs m)) (h : ∀ x : Word, KV + 16760832 ≤ x.toNat → x.toNat < KV + 16773120 → m' x = m x) : KTab (tabs m') := by
  have k := kv_num
  have key : ∀ q, 2095104 ≤ q → q < 2096640 → tabs m' q = tabs m q := fun q h1 h2 => by
    unfold tabs; rw [if_pos (by omega), if_pos (by omega)]
    exact rdN_congr 8 _ fun j l => h _ (by rw [W_nat (by omega)]; omega) (by rw [W_nat (by omega)]; omega)
  exact ⟨(key _ (by omega) (by omega)).trans T.top, (key _ (by omega) (by omega)).trans T.l3, fun i hi => (key _ (by omega) (by omega)).trans (T.l2 i hi), fun i hi n => (key _ (by omega) (by omega)).trans (T.no3 i hi n), fun i hi n => (key _ (by omega) (by omega)).trans (T.no4 i hi n)⟩
/-- compiled code writes only where it may -/
theorem step_rom {cc : Machine.Code} {rd wr : Word → Bool} {x y : Machine.St × Word} (h : Machine.Step rd wr cc x y) {a : Word} (w : wr a = false) : y.1.mem a = x.1.mem a := by
  cases h with | go _ e => exact exec_rom e w
theorem may_at {f : Word → Bool} : ∀ {n a}, may f n a = true → ∀ j, j < n → f (a + W j) = true
  | 0, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, a, m, j, h => by
    unfold may at m; rw [Bool.and_eq_true] at m
    cases j with
    | zero => rw [show W 0 = 0#64 from rfl, BitVec.add_zero]; exact m.1
    | succ j => have := may_at m.2 j (by omega); rwa [show a + 1 + W j = a + W (j + 1) from by rw [BitVec.add_assoc, show (1 : Word) = W 1 from rfl, W_add, Nat.add_comm]] at this
/-- what the processor saves at an interrupt while the kernel waits doesn't reach a byte that can't be written -/
theorem nest_rom {s : Proc} {loc n f cs ss : Word} (c1 : 48 ≤ (s.st.g 7).toNat) (c2 : may (fun a => s.at a .write) 40 (W ((s.st.g 7).toNat / 16 * 16 - 40)) = true) {x : Word} (ro : s.at x .write = false) : (s.nest loc n f cs ss).st.mem x = s.st.mem x := by
  have ne : ∀ j, j < 40 → x ≠ W ((s.st.g 7).toNat / 16 * 16 - 40 + j) := fun j hj q => by
    have := may_at c2 j hj
    rw [W_add, ← q, ro] at this; cases this
  have l := (s.st.g 7).isLt
  have o : ∀ i, i < 5 → x.toNat < (s.st.g 7).toNat / 16 * 16 - 40 + 8 * i ∨ (s.st.g 7).toNat / 16 * 16 - 40 + 8 * i + 8 ≤ x.toNat := fun i hi => Classical.byContradiction fun n =>
    ne (x.toNat - ((s.st.g 7).toNat / 16 * 16 - 40)) (by omega) (by rw [show (s.st.g 7).toNat / 16 * 16 - 40 + (x.toNat - ((s.st.g 7).toNat / 16 * 16 - 40)) = x.toNat by omega, W_to])
  have o0 := o 0 (by decide); have o1 := o 1 (by decide); have o2 := o 2 (by decide); have o3 := o 3 (by decide); have o4 := o 4 (by decide)
  show wrN (wrN (wrN (wrN (wrN s.st.mem 8 _ _) 8 _ _) 8 _ _) 8 _ _) 8 _ _ x = _
  rw [wr_out (by omega) (by omega), wr_out (by omega) (by omega), wr_out (by omega) (by omega), wr_out (by omega) (by omega), wr_out (by omega) (by omega)]
/-- **The page tables protect the kernel's code**: as long as they are as `Calm` and `Inside.sees` say, no instruction of the kernel can change a byte of the first two megabytes, whatever code runs; the machine fails if one tries that -/
theorem code_locked {u : ULay} {code : XCode} {s s' : Proc} (V : Free s) (k : s.prog = none) (g : Act u code s (some s')) {x : Word} (h : KV ≤ x.toNat) (h' : x.toNat < KV + 2097152) : s'.st.mem x = s.st.mem x := by
  have ro : s.at x .write = false := by
    have := V _ h (by komega) .write
    rw [W_to] at this; rw [this]; exact decide_eq_false (by omega)
  generalize e : some s' = o at g
  cases g with
  | plain any _ _ _ =>
    rename_i i n _ _ _
    cases i with
    | op o =>
      obtain ⟨y, e1, e2⟩ := Option.map_eq_some_iff.1 e.symm
      subst e2; exact exec_rom e1 ro
    | cld => cases e; rfl
    | cr3 r => have e : _ = if _ then _ else _ := e; split at e <;> cases e; rfl
    | iretq => have e : _ = if _ then _ else _ := e; split at e <;> cases e; rfl
    | lidt t => cases e; rfl
    | _ => cases e
  | status => cases e; rfl
  | fetch => cases e; rfl
  | send => cases e; rfl
  | arm => cases e; rfl
  | wait f cs ss _ _ =>
    have e : _ = if _ then _ else _ := e
    split at e
    · next c =>
      cases e; exact nest_rom c.2.1 c.2.2 ro
    · cases e
  | comp h => cases k.symm.trans h
  | write h => cases k.symm.trans h
  | event h => cases k.symm.trans h
  | _ => cases e
/-- so these rights are used: the machine fails if the next instruction would write to the code, even if it is one that compiled code or `user` has elsewhere ... -/
theorem write_fails {u : ULay} {code : XCode} {s : Proc} (V : Free s) (k : s.prog = none) {a : Nat} {r : Reg} {n : Word} (c : code s.ip = some (.op (.store .q (abs a) r), n)) (h : KV ≤ a) (h' : a < KV + 2097152) : Act u code s none := by
  have ro : s.at (W a) .write = false := (V a h (by komega) .write).trans (decide_eq_false (by komega))
  have g : Act u code s _ := .plain (u := u) ⟨true, true, true, true⟩ k c rfl
  have e : s.exec ⟨true, true, true, true⟩ n (.op (.store .q (abs a) r)) = none := by
    show Option.map _ (if may _ 8 ((abs a).at s.st) then _ else _) = _
    rw [abs_at, if_neg]
    · rfl
    · show ¬ (s.at (W a) .write && _) = true
      rw [ro]; nofun
  rwa [e] at g
/-- ... and if the next instruction lies among the data -/
theorem fetch_fails {u : ULay} {code : XCode} {s : Proc} (V : Free s) (k : s.prog = none) (h : KV + 2097152 ≤ s.ip.toNat) (h' : s.ip.toNat < KV + 2 ^ 30) : Act u code s none := .blind k fun q => by
  have q := q 0 (by decide)
  have := V _ (by komega) h' .exec
  rw [W_to] at this
  rw [show s.ip + W 0 = s.ip by simp, this] at q
  exact absurd (of_decide_eq_true q) (by omega)
/-- the three frames with the kernel's own page tables contain `X` -/
def Tables (X : PMem) (m : Word → BitVec 8) : Prop := ∀ k, 2095104 ≤ k → k < 2096640 → wd m (KV + 8 * k) = X k
theorem Tables.keep {X : PMem} {m m' : Word → BitVec 8} (T : Tables X m) (h : ∀ x : Word, KV + 16760832 ≤ x.toNat → x.toNat < KV + 16773120 → m' x = m x) : Tables X m' := fun q h1 h2 => by
  have k := kv_num
  exact (rdN_congr 8 _ fun j l => h _ (by rw [W_nat (by omega)]; omega) (by rw [W_nat (by omega)]; omega)).trans (T q h1 h2)
/-- **Compiled code leaves the kernel's own page tables alone** -/
theorem Tables.step {X : PMem} {cc : Machine.Code} {rd wr : Word → Bool} {x y : Machine.St × Word} (F : Rights rd wr cc) (h : Machine.Step rd wr cc x y) (T : Tables X x.1.mem) : Tables X y.1.mem := T.keep fun a h1 h2 => step_rom h (by
  cases q : wr a with
  | false => rfl
  | true => have := (F.wr a q).2.2; omega)
/-- **Where compiled code has a next step in the model of `Machine.lean`, the machine makes it**, with every access through the page tables, which are in the same memory; nothing else can happen, and it stays so -/
theorem compiled_go {u : ULay} {code : XCode} {cc : Machine.Code} {rd wr : Word → Bool} {b : Proc} (F : Rights rd wr cc) (Ca : Carries code cc) (C : Calm b) (h : ∃ y, Machine.Step rd wr cc (b.st, b.ip) y) :
    (∃ b', Go u code b (some b')) ∧ ∀ ob, Go u code b ob → ∃ b', ob = some b' ∧ Machine.Step rd wr cc (b.st, b.ip) (b'.st, b'.ip) ∧ Calm b' ∧ b'.df = b.df ∧ b'.cr3 = b.cr3 ∧ Own b.port b'.port ∧ b'.idtr = b.idtr := by
  obtain ⟨y, h⟩ := h
  cases h with
  | @go _ _ o n any0 _ c0 e0 =>
  have co := Ca _ _ _ c0
  have ex : ∀ (d : Uart) (any : Flags), ∃ x, Proc.exec { b with port := d } any n (.op o) = some { b with st := x.1, ip := x.2, port := d } ∧ Machine.exec ⟨rd, wr, any⟩ n o b.st = some x := fun d any => by
    obtain ⟨x, e⟩ := exec_any (any := any) e0
    have V : Free { b with port := d } := Calm.free ⟨C.prog, C.cr3, C.tab⟩
    refine ⟨x, ?_, e⟩
    show (Machine.exec _ n o b.st).map _ = _
    rw [exec_mono (E := ⟨rd, wr, any⟩) (E' := Proc.env { b with port := d } any) (fun a h => V.at (F.rd a h) .read) (fun a h => (V.at ⟨by have := (F.wr a h).1; komega, (F.wr a h).2.1⟩ .write).trans (kmay_data (by have := (F.wr a h).1; komega) nofun)) rfl e]; rfl
  constructor
  · obtain ⟨x, e, _⟩ := ex b.port ⟨true, true, true, true⟩
    have g : Act u code b _ := .plain ⟨true, true, true, true⟩ C.prog co rfl
    rw [show Proc.exec b _ n (.op o) = _ from e] at g
    exact ⟨_, .mk (Trap.Entry.Port.Own.refl _) g⟩
  · intro ob ⟨w, g⟩
    rename_i d
    cases g with
    | plain any _ co' _ =>
      cases co.symm.trans co'
      obtain ⟨x, e, e'⟩ := ex d any
      refine ⟨_, e, .go c0 e', ⟨C.prog, C.cr3, tab_keep C.tab fun a h1 h2 => exec_rom e' ?_⟩, rfl, rfl, w, rfl⟩
      cases q : wr a with
      | false => exact q
      | true => have := (F.wr a q).2.2; omega
    | status _ co' => cases co.symm.trans co'
    | fetch _ co' => cases co.symm.trans co'
    | send _ co' => cases co.symm.trans co'
    | arm _ co' => cases co.symm.trans co'
    | wait _ _ _ _ co' => cases co.symm.trans co'
    | early _ co' => cases co.symm.trans co'
    | busy _ co' => cases co.symm.trans co'
    | elsewhere _ co' => rcases co' with ⟨co', _⟩ | ⟨co', _⟩ <;> cases co.symm.trans co'
    | lost _ co' => cases co.symm.trans co'
    | blind _ nx =>
      refine absurd (fun j hj => ?_) nx
      have := F.code b.ip (by rw [c0]; nofun)
      have k := kv_num
      have V : Free { b with port := d } := Calm.free ⟨C.prog, C.cr3, C.tab⟩
      show Proc.at _ (b.ip + W j) _ = true
      rw [← W_to b.ip, W_add]; exact V.fetch (by omega) (by omega)
    | comp h => cases C.prog.symm.trans h
    | write h => cases C.prog.symm.trans h
    | event h => cases C.prog.symm.trans h
    | astray h => cases C.prog.symm.trans h
    | dark h => cases C.prog.symm.trans h

/-! ## Part 7. `putc`, `getc` and `rest` on the same machine -/
/-- an instruction of `Port.lean`, as the printer writes it -/
def trp (u : ULay) (y : PLay) : PInstr → XOp
  | .movi r n => .op (.imm .q (R r) (W n))
  | .mov d r => .op (.mov .q (R d) (R r))
  | .inb => .inb
  | .outb => .outb
  | .testb k => .op (.testi .l 0 (W (2 ^ k)))
  | .jz l => .op (.jcc .e (W (y.loc l)))
  | .ret => .op .ret
  | .table t => .lidt (if t then u.idleT else u.mainT)
  | .wait => .wait
  | .unwind => .op (.load .q false 7 ⟨some 7, none, W 24⟩)
  | .jmp l => .op (.jmp (W (y.loc l)))
/-- their code is where the layout says, and the interrupt table for waiting leads behind `wait` -/
def PlacedIo (u : ULay) (y : PLay) (code : XCode) : Prop := (∀ pc i, pcode[pc]? = some i → code (W (y.loc pc)) = some (trp u y i, W (y.loc (pc + 1)))) ∧ W u.wake = W (y.loc 29)
/-- what is computed about it -/
def pfits : PInstr → Bool
  | .movi r n => decide (r < 16 ∧ n < 2 ^ 32)
  | .mov d r => decide (d < 16 ∧ r < 16)
  | .testb k => decide (k < 32)
  | _ => true
theorem pfit_at {pc : Nat} {i} (h : pcode[pc]? = some i) : pfits i = true := List.all_eq_true.1 (by decide : pcode.all pfits = true) i (List.mem_of_getElem? h)
/-- at these two instructions the interrupt table for waiting is loaded -/
def idleAt (q : Nat) : Bool := q == 28 || q == 29
def tabAt (u : ULay) (q : Nat) : Table := if idleAt q then u.idleT else u.mainT
/-- the instruction `i` at `q` leaves the right table loaded for the next one -/
def steady (q : Nat) : PInstr → Bool
  | .table t => idleAt (q + 1) == t
  | .wait => q == 28
  | .ret => !idleAt q
  | .jz l => idleAt l == idleAt q && idleAt (q + 1) == idleAt q
  | .jmp l => idleAt l == idleAt q
  | _ => idleAt (q + 1) == idleAt q
theorem steady_at {pc : Nat} {i} (h : pcode[pc]? = some i) : steady pc i = true := by
  have l : pc < 32 := (List.getElem?_eq_some_iff.1 h).1
  have := List.all_eq_true.1 (by decide : (List.range 32).all (fun q => match pcode[q]? with | some i => steady q i | none => false) = true) pc (List.mem_range.2 l)
  rwa [h] at this
open Trap.Entry.Port (Busy Done Call PStep At nxt)
/-- **`putc`, `getc` or `rest` runs**, after a call in state `s0`, when `w` had gone over the wire: `b` shows the state `c` of `Port.lean`, and memory is what it was, but for 48 bytes of the stack below the caller's -/
structure Doing (y : PLay) (u : ULay) (p : Nat) (s0 : Cpu) (w : List Io) (k : Call) (mem0 : Word → BitVec 8) (b : Proc) (c : Cpu) : Prop where
  busy : Busy s0 w k c b.port
  same : Same u p b c
  prog : b.prog = none
  df : b.df = c.df
  zf : b.st.fl.zf = c.zf
  ip : ∀ q, c.mode = .kern q → b.ip = W (y.loc q)
  mem : ∀ x : Word, x.toNat + 48 < s0.g 7 ∨ s0.g 7 ≤ x.toNat → b.st.mem x = mem0 x
  idt : ∀ q, c.mode = .kern q → b.idtr = tabAt u q
/-- it has returned: `Done`, on bytes -/
structure Did (u : ULay) (p : Nat) (s0 : Cpu) (w : List Io) (k : Call) (mem0 : Word → BitVec 8) (b : Proc) (c : Cpu) : Prop where
  done : Done s0 w k c b.port
  same : Same u p b c
  prog : b.prog = none
  df : b.df = c.df
  ip : b.ip.toNat = c.ip
  mem : ∀ x : Word, x.toNat + 48 < s0.g 7 ∨ s0.g 7 ≤ x.toNat → b.st.mem x = mem0 x
  idt : b.idtr = u.mainT
section
variable {y : PLay} {u : ULay} {p : Nat} {s0 c : Cpu} {w : List Io} {k : Call} {b : Proc} {mem0 : Word → BitVec 8} {code : XCode}
theorem testb_zf (v : Word) {k : Nat} (h : k < 32) : (Machine.andFlags (v.setWidth 32) ((W (2 ^ k)).setWidth 32)).zf = !v.toNat.testBit k := by
  show (v.setWidth 32 &&& (W (2 ^ k)).setWidth 32 == 0#32) = _
  have e : (W (2 ^ k)).setWidth 32 = BitVec.twoPow 32 k := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, W_nat (Nat.pow_lt_pow_right (by decide) (by omega)), BitVec.toNat_twoPow]
  have g : (v.setWidth 32).getLsbD k = v.toNat.testBit k := by
    rw [BitVec.getLsbD_setWidth, decide_eq_true h, Bool.true_and]; rfl
  rw [e, BitVec.and_twoPow, g]
  cases v.toNat.testBit k with
  | false => rfl
  | true =>
    rw [if_pos rfl]
    have : BitVec.twoPow 32 k ≠ 0#32 := fun h' => by
      have := congrArg BitVec.toNat h'
      rw [BitVec.toNat_twoPow, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) h)] at this
      have := Nat.two_pow_pos k
      simp_all
    simpa using this
theorem Doing.start (m : s0.mode = .kern k.start) (S : Same u p b s0) (h1 : b.prog = none) (h2 : b.ip = W (y.loc k.start)) (h3 : b.df = s0.df) (h4 : b.st.fl.zf = s0.zf) (h5 : b.idtr = u.mainT) : Doing y u p s0 b.port.wire k b.st.mem b s0 :=
  ⟨.start m, S, h1, h3, h4, fun q e => by rw [m] at e; cases e; exact h2, fun _ _ => rfl, fun q e => by rw [m] at e; cases e; cases k <;> exact h5⟩
theorem Doing.port (I : Doing y u p s0 w k mem0 b c) {d : Uart} (o : Own b.port d) : Doing y u p s0 w k mem0 { b with port := d } c :=
  ⟨I.busy.own o, ⟨I.same.regs, I.same.words, I.same.stack, I.same.ktab, I.same.cr3⟩, I.prog, I.df, I.zf, I.ip, I.mem, I.idt⟩
theorem Doing.calm (T : KTab s0.X) (cr : s0.cr3 = kcr3) (I : Doing y u p s0 w k mem0 b c) : Calm b := ⟨I.prog, I.same.cr3.trans (I.busy.cr3.trans cr), I.same.tables (I.busy.X ▸ T)⟩
/-- **One step of `putc` or `getc` on bytes is one step of `Port.lean`**, and none fails -/
theorem Doing.act (P : PlacedIo u y code) (T : KTab s0.X) (cr : s0.cr3 = kcr3) (on_ : Roomy u (s0.g 7)) (I : Doing y u p s0 w k mem0 b c) {ob} (g : Act u code b ob) : ∃ b', ob = some b' ∧
    ((∃ c', PStep y u p c b.port (some (.code c', b'.port)) ∧ Doing y u p s0 w k mem0 b' c') ∨ ∃ c', PStep y u p c b.port (some (.back c', b'.port)) ∧ Did u p s0 w k mem0 b' c') := by
  have V : Free b := (I.calm T cr).free
  have Va : Sees p c.X c.h c.cr3 := by rw [I.busy.X, I.busy.h, I.busy.cr3, cr]; exact Trap.Entry.own_sees T _
  obtain ⟨R1, R2, R3, R4⟩ := Trap.Entry.Port.io_step (y := y) Va on_ I.busy
  obtain ⟨q, md, Pq⟩ := I.busy.pos
  have S := I.same
  obtain ⟨i, hi⟩ : ∃ i, pcode[q]? = some i := by
    cases h : pcode[q]? with
    | some i => exact ⟨i, rfl⟩
    | none => exact absurd (.lost md h) R1
  have t2 := I.ip q md
  have co := P.1 q i hi
  rw [← t2] at co
  have St := steady_at hi
  have ti := I.idt q md
  have F := pfit_at hi
  have g0 : (b.st.g 0).toNat = c.g 0 := S.regs 0
  have g3 : (b.st.g 3).toNat = c.g 3 := S.regs 3
  have kv := kv_num
  -- a register changes, and perhaps the port does something
  have put : ∀ {r n : Nat} {x : Word} {d : Uart}, r < 16 → x.toNat = n → idleAt (q + 1) = idleAt q → PStep y u p c b.port (some (.code (nxt q { c with g := upd c.g r n }), d)) →
      Doing y u p s0 w k mem0 { b with st := b.st.put (R r) x, ip := W (y.loc (q + 1)), port := d } (nxt q { c with g := upd c.g r n }) := fun {r n x d} hr e sq g => by
    have := S.put (R r) x e (i := 0) (d := true) (po := d) (pr := none) (ip := 0) (fl := 0) (df := true) (zf := true) (md := .user) (it := b.idtr)
    rw [R_val hr] at this
    exact ⟨R3 _ _ g, ⟨this.regs, S.words, S.stack, S.ktab, S.cr3⟩, I.prog, I.df, I.zf, fun q' e => by cases e; rfl, I.mem, fun q' e => by cases e; unfold tabAt; rw [sq]; exact ti⟩
  have low : ∀ {x : Nat}, x < 256 → (W (Trap.Entry.Port.low (b.st.g 0).toNat x)).toNat = Trap.Entry.Port.low (c.g 0) x := fun {x} h => by
    have := (b.st.g 0).isLt
    rw [g0] at this ⊢
    exact W_nat (by unfold Trap.Entry.Port.low; omega)
  cases g with
  | plain any _ co' io_ =>
    cases co.symm.trans co'
    cases i with
    | movi r n =>
      obtain ⟨n1, n2⟩ := of_decide_eq_true F
      have g : PStep y u p c b.port _ := .plain md hi rfl
      refine ⟨_, rfl, .inl ⟨_, g, ?_⟩⟩
      have := put (x := (W n).setWidth 64) n1 (by rw [BitVec.setWidth_eq]; exact W_nat (by omega)) (by simpa [steady] using St) g
      exact this
    | mov d r =>
      obtain ⟨n1, n2⟩ := of_decide_eq_true F
      have g : PStep y u p c b.port _ := .plain md hi rfl
      refine ⟨_, rfl, .inl ⟨_, g, ?_⟩⟩
      exact put (x := (b.st.g (R r)).setWidth 64) n1 (by rw [BitVec.setWidth_eq]; exact (S.regs _).trans (congrArg _ (R_val n2))) (eq_of_beq St) g
    | testb j =>
      have n1 : j < 32 := of_decide_eq_true F
      have g : PStep y u p c b.port _ := .plain md hi rfl
      refine ⟨_, rfl, .inl ⟨_, g, R3 _ _ g, ⟨S.regs, S.words, S.stack, S.ktab, S.cr3⟩, I.prog, I.df, ?_, fun q' e => by cases e; rfl, I.mem, fun q' e => by cases e; unfold tabAt; rw [eq_of_beq St]; exact ti⟩⟩
      exact (testb_zf _ n1).trans (by rw [g0]; rfl)
    | jz l =>
      have g : PStep y u p c b.port _ := .plain md hi rfl
      refine ⟨_, rfl, .inl ⟨_, g, R3 _ _ g, ⟨S.regs, S.words, S.stack, S.ktab, S.cr3⟩, I.prog, I.df, I.zf, fun q' e => ?_, I.mem, fun q' e => ?_⟩⟩
      · cases e
        show (if b.st.fl.zf = true then _ else _) = _
        rw [I.zf]; split <;> rfl
      · cases e
        have St : (idleAt l == idleAt q && idleAt (q + 1) == idleAt q) = true := St
        rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at St
        show b.idtr = tabAt u (if c.zf then l else q + 1)
        unfold tabAt; split <;> simp only [St.1, St.2] <;> exact ti
    | jmp l =>
      have g : PStep y u p c b.port _ := .plain md hi rfl
      exact ⟨_, rfl, .inl ⟨_, g, R3 _ _ g, ⟨S.regs, S.words, S.stack, S.ktab, S.cr3⟩, I.prog, I.df, I.zf, fun q' e => by cases e; rfl, I.mem, fun q' e => by cases e; unfold tabAt; rw [eq_of_beq St]; exact ti⟩⟩
    | table t =>
      have g : PStep y u p c b.port _ := .plain md hi rfl
      exact ⟨_, rfl, .inl ⟨_, g, R3 _ _ g, ⟨S.regs, S.words, S.stack, S.ktab, S.cr3⟩, I.prog, I.df, I.zf, fun q' e => by cases e; rfl, I.mem, fun q' e => by cases e; unfold tabAt; rw [eq_of_beq St]⟩⟩
    | unwind =>
      have ro : u.all.on (c.g 7 + 24) = true ∧ c.at p (c.g 7 + 24) .read = true := Classical.byContradiction fun h => R1 (.nosaved md hi h)
      obtain ⟨o1, o2, o3⟩ := on_iff.1 ro.1
      obtain ⟨g1, g2, g3, g4, _, g6⟩ := geo u
      have g : PStep y u p c b.port _ := .unwind md hi ro.1 ro.2
      have ea : Machine.Addr.at ⟨some 7, none, W 24⟩ b.st = W (c.g 7 + 24) := by
        have e7 : b.st.g 7 = W (c.g 7) := S.sp
        show b.st.g 7 + (0 + W 24) = _
        rw [e7, show (0 : Word) + W 24 = W 24 from BitVec.zero_add _, W_add]
      have v : wd b.st.mem (c.g 7 + 24) = c.stk (c.g 7 + 24) := S.stack _ ro.1
      refine ⟨{ b with st := b.st.put 7 ((W (wd b.st.mem (c.g 7 + 24))).setWidth 64), ip := W (y.loc (q + 1)) }, ?_, .inl ⟨_, g, put (r := 7) (x := (W (wd b.st.mem (c.g 7 + 24))).setWidth 64) (by decide) (by rw [BitVec.setWidth_eq, W_nat (wd_lt _ _), v]) (eq_of_beq St) g⟩⟩
      show (if may (b.env any).rd 8 (Machine.Addr.at ⟨some 7, none, W 24⟩ b.st) then some (b.st.put 7 (Machine.extend false (BitVec.ofNat (8 * 8) (rdN b.st.mem 8 (Machine.Addr.at ⟨some 7, none, W 24⟩ b.st)))), W (y.loc (q + 1))) else none).map _ = _
      rw [ea, if_pos (V.rd (by komega) (by komega))]; rfl
    | inb => cases io_
    | outb => cases io_
    | wait => cases io_
    | ret =>
      have ro : u.all.on (c.g 7) = true ∧ c.at p (c.g 7) .read = true := Classical.byContradiction fun h => R1 (.noret md hi h)
      obtain ⟨o1, o2, o3⟩ := on_iff.1 ro.1
      obtain ⟨g1, g2, g3, g4, _, g6⟩ := geo u
      have g : PStep y u p c b.port _ := .ret md hi ro.1 ro.2
      have e7 := S.sp
      have S1 := S.put 7 (W (c.g 7) + 8) (n := c.g 7 + 8) (by rw [show (8 : Word) = W 8 from rfl, W_add, W_nat (by omega)]) (i := 0) (d := true) (po := b.port) (pr := none) (ip := 0) (fl := 0) (df := true) (zf := true) (md := .user) (it := b.idtr)
      refine ⟨⟨b.st.put 7 (W (c.g 7) + 8), b.df, b.cr3, W (wd b.st.mem (c.g 7)), b.prog, b.port, b.idtr⟩, ?_, .inr ⟨_, g, R4 _ _ g, ⟨S1.regs, S.words, S.stack, S.ktab, S.cr3⟩, I.prog, I.df, ?_, I.mem, ti.trans (by unfold tabAt; rw [show idleAt q = false by simpa [steady] using St]; rfl)⟩⟩
      · show (if may _ 8 (b.st.g Machine.rsp) then some (b.st.put Machine.rsp (b.st.g Machine.rsp + 8), BitVec.ofNat 64 (rdN b.st.mem 8 (b.st.g Machine.rsp))) else none).map _ = _
        rw [e7, if_pos (V.rd (by komega) (by komega))]; rfl
      · exact (W_nat (wd_lt _ _)).trans (S.stack _ ro.1)
  | @status n x _ co' e s =>
    cases i <;> cases co.symm.trans co'
    rw [g3] at e
    have g : PStep y u p c b.port _ := .status md hi e s
    exact ⟨_, rfl, .inl ⟨_, g, put (by decide) (low s.1) (eq_of_beq St) g⟩⟩
  | @fetch n x _ co' e s =>
    cases i <;> cases co.symm.trans co'
    rw [g3] at e
    have g : PStep y u p c b.port _ := .fetch md hi e s
    exact ⟨_, rfl, .inl ⟨_, g, put (by decide) (low x.isLt) (eq_of_beq St) g⟩⟩
  | send _ co' e s =>
    cases i <;> cases co.symm.trans co'
    rw [g3] at e
    have g : PStep y u p c b.port _ := .send md hi e s
    rw [← g0] at g
    exact ⟨_, rfl, .inl ⟨_, g, R3 _ _ g, ⟨S.regs, S.words, S.stack, S.ktab, S.cr3⟩, I.prog, I.df, I.zf, fun q' e => by cases e; rfl, I.mem, fun q' e => by cases e; unfold tabAt; rw [eq_of_beq St]; exact ti⟩⟩
  | arm _ co' e =>
    cases i <;> cases co.symm.trans co'
    rw [g3] at e
    rw [g0] at e
    have g : PStep y u p c b.port _ := .arm md hi e
    exact ⟨_, rfl, .inl ⟨_, g, R3 _ _ g, ⟨S.regs, S.words, S.stack, S.ktab, S.cr3⟩, I.prog, I.df, I.zf, fun q' e => by cases e; rfl, I.mem, fun q' e => by cases e; unfold tabAt; rw [eq_of_beq St]; exact ti⟩⟩
  | @wait n f cs ss _ co' =>
    cases i <;> cases co.symm.trans co'
    have N : Trap.Entry.Port.Nest u p c := Classical.byContradiction fun h => R1 (.nostack md hi h)
    have q28 : q = 28 := eq_of_beq St
    subst q28
    have e7 : (b.st.g 7).toNat = c.g 7 := S.regs 7
    have o : ∀ i, i < 5 → u.all.on (below (c.g 7) + 8 * i) = true := fun i h => (N i h).1
    obtain ⟨g1, g2, g3, g4, _, g6⟩ := geo u
    have o0 := on_iff.1 (o 0 (by decide)); have o4 := on_iff.1 (o 4 (by decide))
    have eb : below (c.g 7) = c.g 7 / 16 * 16 - 40 := rfl
    have s7 : c.g 7 = s0.g 7 := I.busy.sp _ md
    have a8 := (on_iff.1 on_.1).2.2
    have g : PStep y u p c b.port _ := .wait ss.toNat f.toNat cs.toNat (W (y.loc 29)).toNat md hi N
    have S5 := ((((S.push (o 4 (by decide)) ss.isLt).push (o 3 (by decide)) (e7 ▸ (b.st.g 7).isLt)).push (o 2 (by decide)) f.isLt).push (o 1 (by decide)) cs.isLt).push (o 0 (by decide)) (W (y.loc 29)).isLt
    have S6 := S5.put 7 (W (below (c.g 7))) (n := below (c.g 7)) (W_nat (by omega)) (i := 0) (d := true) (po := b.port) (pr := none) (ip := 0) (fl := 0) (df := true) (zf := true) (md := .user) (it := b.idtr)
    have hv : b.halt u (W (y.loc 29)) f cs ss = some (b.nest (W u.wake) (W (y.loc 29)) f cs ss) := if_pos ⟨ti, by rw [e7]; omega, V.write (by rw [e7]; omega) (by rw [e7]; omega)⟩
    have em : (b.nest (W u.wake) (W (y.loc 29)) f cs ss).st.mem = wrN (wrN (wrN (wrN (wrN b.st.mem 8 (W (below (c.g 7) + 8 * 4)) ss.toNat) 8 (W (below (c.g 7) + 8 * 3)) (c.g 7)) 8 (W (below (c.g 7) + 8 * 2)) f.toNat) 8 (W (below (c.g 7) + 8 * 1)) cs.toNat) 8 (W (below (c.g 7) + 8 * 0)) (W (y.loc 29)).toNat := by
      unfold Proc.nest; dsimp only
      rw [e7, show c.g 7 / 16 * 16 - 8 = below (c.g 7) + 8 * 4 by omega, show c.g 7 / 16 * 16 - 16 = below (c.g 7) + 8 * 3 by omega, show c.g 7 / 16 * 16 - 24 = below (c.g 7) + 8 * 2 by omega, show c.g 7 / 16 * 16 - 32 = below (c.g 7) + 8 * 1 by omega, show c.g 7 / 16 * 16 - 40 = below (c.g 7) + 8 * 0 by omega]
    have er : ∀ r, (b.nest (W u.wake) (W (y.loc 29)) f cs ss).st.g r = (b.st.put 7 (W (below (c.g 7)))).g r := fun r => by
      show (if r = 7 then W ((b.st.g 7).toNat / 16 * 16 - 40) else b.st.g r) = if r = 7 then (W (below (c.g 7))).setWidth 64 else b.st.g r
      rw [e7, BitVec.setWidth_eq]; rfl
    refine ⟨_, hv, .inl ⟨_, g, R3 _ _ g, ⟨fun r => (congrArg BitVec.toNat (er r)).trans (S6.regs r), fun i h => ?_, fun a h => ?_, fun j h1 h2 => ?_, S.cr3⟩, I.prog, I.df, I.zf, fun q' e => by cases e; exact P.2, fun x hx => ?_, fun q' e => by cases e; exact ti⟩⟩
    · rw [em]; exact S5.words i h
    · rw [em]; exact S5.stack a h
    · rw [em]; exact S5.ktab j h1 h2
    · rw [em, wr_out (by omega) (by omega), wr_out (by omega) (by omega), wr_out (by omega) (by omega), wr_out (by omega) (by omega), wr_out (by omega) (by omega)]; exact I.mem x hx
  | early _ co' e s =>
    cases i <;> cases co.symm.trans co'
    rw [g3] at e; exact absurd (.early md hi e s) R1
  | busy _ co' e s =>
    cases i <;> cases co.symm.trans co'
    rw [g3] at e; exact absurd (.busy md hi e s) R1
  | elsewhere _ co' e =>
    rw [g3] at co' e
    rcases co' with ⟨co', a⟩ | ⟨co', a⟩ <;> cases i <;> cases co.symm.trans co'
    · exact absurd (.elsewhere md (.inl ⟨hi, a⟩) e) R1
    · rw [g0] at a; exact absurd (.elsewhere md (.inr ⟨hi, a⟩) e) R1
  | lost _ co' => cases co.symm.trans co'
  | blind _ n =>
    refine absurd (fun j hj => ?_) n
    have := y.code q
    rw [t2, W_add]; exact V.fetch (by omega) (by omega)
  | comp h => cases I.prog.symm.trans h
  | write h => cases I.prog.symm.trans h
  | event h => cases I.prog.symm.trans h
  | astray h => cases I.prog.symm.trans h
  | dark h => cases I.prog.symm.trans h
/-- there is a next step, also if the port does nothing on its own -/
theorem Doing.acts (P : PlacedIo u y code) (T : KTab s0.X) (cr : s0.cr3 = kcr3) (on_ : Roomy u (s0.g 7)) (I : Doing y u p s0 w k mem0 b c) : ∃ b', Act u code b (some b') := by
  have key : ∃ ob, Act u code b ob := by
    obtain ⟨q, md, Pq⟩ := I.busy.pos
    have Va : Sees p c.X c.h c.cr3 := by rw [I.busy.X, I.busy.h, I.busy.cr3, cr]; exact Trap.Entry.own_sees T _
    obtain ⟨R1, ⟨x, R2⟩, _⟩ := Trap.Entry.Port.io_step (y := y) Va on_ I.busy
    have g3 : (b.st.g 3).toNat = c.g 3 := I.same.regs 3
    have co := fun i (hi : pcode[q]? = some i) => (I.ip q md) ▸ P.1 q i hi
    generalize ex : some x = ox at R2
    cases R2 with
    | @plain _ i _ md' hi e =>
      cases md.symm.trans md'
      refine ⟨_, .plain ⟨true, true, true, true⟩ I.prog (co i hi) ?_⟩
      cases i <;> first | rfl | cases e
    | status md' hi e s' => cases md.symm.trans md'; exact ⟨_, .status I.prog (co _ hi) (g3 ▸ e) s'⟩
    | fetch md' hi e s' => cases md.symm.trans md'; exact ⟨_, .fetch I.prog (co _ hi) (g3 ▸ e) s'⟩
    | arm md' hi e => cases md.symm.trans md'; exact ⟨_, .arm I.prog (co _ hi) (g3 ▸ (show (b.st.g 0).toNat = c.g 0 from I.same.regs 0) ▸ e)⟩
    | wait _ _ _ _ md' hi => cases md.symm.trans md'; exact ⟨_, .wait 0 0 0 I.prog (co _ hi)⟩
    | unwind md' hi => cases md.symm.trans md'; exact ⟨_, .plain ⟨true, true, true, true⟩ I.prog (co _ hi) rfl⟩
    | send md' hi e s' => cases md.symm.trans md'; exact ⟨_, .send I.prog (co _ hi) (g3 ▸ e) s'⟩
    | ret md' hi => cases md.symm.trans md'; exact ⟨_, .plain ⟨true, true, true, true⟩ I.prog (co _ hi) rfl⟩
    | _ => cases ex
  obtain ⟨ob, g⟩ := key
  obtain ⟨b', rfl, _⟩ := I.act P T cr on_ g
  exact ⟨b', g⟩
theorem Doing.safe (P : PlacedIo u y code) (T : KTab s0.X) (cr : s0.cr3 = kcr3) (on_ : Roomy u (s0.g 7)) (I : Doing y u p s0 w k mem0 b c) : ¬ Go u code b none ∧ ∃ b', Go u code b (some b') := by
  constructor
  · intro ⟨o, g⟩
    obtain ⟨_, e, _⟩ := (I.port o).act P T cr on_ g
    cases e
  · obtain ⟨b', g⟩ := I.acts P T cr on_
    exact ⟨b', .mk (Trap.Entry.Port.Own.refl _) g⟩
theorem Doing.go (P : PlacedIo u y code) (T : KTab s0.X) (cr : s0.cr3 = kcr3) (on_ : Roomy u (s0.g 7)) (I : Doing y u p s0 w k mem0 b c) {b'} (g : Go u code b (some b')) :
    ∃ d, Own b.port d ∧ ((∃ c', PStep y u p c d (some (.code c', b'.port)) ∧ Doing y u p s0 w k mem0 b' c') ∨ ∃ c', PStep y u p c d (some (.back c', b'.port)) ∧ Did u p s0 w k mem0 b' c') := by
  obtain ⟨o, g⟩ := g
  obtain ⟨_, e, h⟩ := (I.port o).act P T cr on_ g
  cases e; exact ⟨_, o, h⟩
/-- **Any run from a call of `putc` or `getc`**: it still runs, and then nothing goes wrong and there is a next step (`Doing.safe`); or it has returned, at some moment, as `Did` says -/
theorem io_run {b0 : Proc} (P : PlacedIo u y code) (T : KTab s0.X) (cr : s0.cr3 = kcr3) (on_ : Roomy u (s0.g 7)) (I : Doing y u p s0 w k mem0 b0 c) (g : Run u code b0 b) :
    (∃ c, Doing y u p s0 w k mem0 b c) ∨ ∃ b1 c, Run u code b0 b1 ∧ Did u p s0 w k mem0 b1 c ∧ Run u code b1 b := by
  induction g with
  | nil => exact .inl ⟨c, I⟩
  | snoc r g ih =>
    rcases ih with ⟨c, I⟩ | ⟨b1, c, r1, B, r2⟩
    · obtain ⟨_, _, h⟩ := I.go P T cr on_ g
      rcases h with ⟨c', _, I'⟩ | ⟨c', _, B⟩
      · exact .inl ⟨c', I'⟩
      · exact .inr ⟨_, c', .snoc r g, B, .nil⟩
    · exact .inr ⟨b1, c, r1, B, .snoc r2 g⟩
/-- **`getc` always returns, `putc` as soon as the port is ready, and `rest` as soon as something has come in** -/
theorem io_returns (P : PlacedIo u y code) (T : KTab s0.X) (cr : s0.cr3 = kcr3) (on_ : Roomy u (s0.g 7)) (I : Doing y u p s0 w k mem0 b c) (f : k.ready b.port) :
    Leads u code (fun b' => ∃ c', Did u p s0 w k mem0 b' c') b := by
  have E := Trap.Entry.Port.io_ends (p := p) (y := y) (by rw [cr]; exact Trap.Entry.own_sees T _) on_ I.busy f
  clear f
  generalize 17 = n at E
  generalize ed : b.port = d at E
  induction E generalizing b with
  | mk _ _ _ ih =>
    subst ed
    refine .step (I.safe P T cr on_).1 (I.safe P T cr on_).2 fun b' g => ?_
    obtain ⟨d, o, h⟩ := I.go P T cr on_ g
    rcases h with ⟨c', g, I'⟩ | ⟨c', _, B⟩
    · exact ih _ _ _ o g I' rfl
    · exact .here ⟨c', B⟩
/-- **While `rest` waits, the processor halts**: from everywhere in it the machine gets to the instruction `sti; hlt` (28), or `rest` returns, on every path, after finitely many steps (at most thirteen, `rest_halts`) -/
theorem io_halts (P : PlacedIo u y code) (T : KTab s0.X) (cr : s0.cr3 = kcr3) (on_ : Roomy u (s0.g 7)) (I : Doing y u p s0 w .rest mem0 b c) :
    Leads u code (fun b' => (∃ c', Doing y u p s0 w .rest mem0 b' c' ∧ c'.mode = .kern 28) ∨ ∃ c', Did u p s0 w .rest mem0 b' c') b := by
  have E := Trap.Entry.Port.rest_halts (p := p) (y := y) (by rw [cr]; exact Trap.Entry.own_sees T _) on_ I.busy
  generalize 13 = n at E
  generalize ed : b.port = d at E
  induction E generalizing b with
  | @here _ _ _ q md hi =>
    have : q = 28 := eq_of_beq (steady_at hi)
    subst this; exact .here (.inl ⟨_, I, md⟩)
  | step _ ih =>
    subst ed
    refine .step (I.safe P T cr on_).1 (I.safe P T cr on_).2 fun b' g => ?_
    obtain ⟨d, o, h⟩ := I.go P T cr on_ g
    rcases h with ⟨c', g, I'⟩ | ⟨c', _, B⟩
    · exact ih _ _ _ o g I' rfl
    · exact .here (.inr ⟨c', B⟩)
/-- after it, compiled code can go on -/
theorem Did.calm (T : KTab s0.X) (cr : s0.cr3 = kcr3) (D : Did u p s0 w k mem0 b c) : Calm b := ⟨D.prog, D.same.cr3.trans (D.done.cr3.trans cr), D.same.tables (D.done.X ▸ T)⟩
end

/-! ## Part 8. What the caller finds, on bytes -/
section
variable {u : ULay} {p : Nat} {X : PMem} {H0 : Heap Val} {pc : Nat} {m0 : Mach} {l : List Round} {io : List Io} {s0 c : Cpu} {b b0 : Proc} {code : XCode}
/-- the word at an address, as a word -/
abbrev rd8 (m : Word → BitVec 8) (a : Word) : Word := BitVec.ofNat 64 (rdN m 8 a)
/-- **After the return compiled code can go on**: the kernel runs, with its own page tables, which are in memory as they were (`Calm`, as `compiled_go` needs it); the direction flag is clear; rsp is 8 higher, and it goes on where `call` has said; rbx, rbp and r12 to r15 are what they were;
    and every byte of the memory that isn't in the kernel's structure, not `user`'s own, and not among the 88 below rsp, is what it was -/
theorem Back.caller (B : Back u p X H0 pc m0 l io s0 b0.st.mem b c) (S : Same u p b0 s0) : Calm b ∧ b.df = false ∧ b.st.g 7 = b0.st.g 7 + 8 ∧ b.ip = rd8 b0.st.mem (b0.st.g 7) ∧
    (∀ r : Reg, r.val ∈ Trap.Entry.UserCode.callee → b.st.g r = b0.st.g r) ∧ Stay u (b0.st.g 7).toNat b0.st.mem b.st.mem := by
  obtain ⟨K, eX, _⟩ := Trap.Entry.UserCode.history_back B.hist
  obtain ⟨s1, Bg⟩ := Hist.begins B.hist
  have C : Called u s0 := by
    cases B.hist.leads with
    | here Q => exact Q.1
  have e7 : (b0.st.g 7).toNat = s0.g 7 := S.regs 7
  have k := kv_num
  obtain ⟨g1, g2, g3, g4, _, g6⟩ := geo u
  have o := C.lo; have h := C.hi; have ow := u.own_in; have al := C.al
  refine ⟨⟨B.prog, B.cr3, B.same.tables (eX ▸ Bg.tab)⟩, B.df.trans K.df, ?_, ?_, fun r m => BitVec.eq_of_toNat_eq ((B.same.regs r).trans ((K.regs _ m).trans (S.regs r).symm)), e7 ▸ B.stay⟩
  · apply BitVec.eq_of_toNat_eq
    have : (b.st.g 7).toNat = c.g 7 := B.same.regs 7
    rw [this, K.sp, BitVec.toNat_add, e7, show (8 : Word).toNat = 8 from rfl]; omega
  · apply BitVec.eq_of_toNat_eq
    rw [B.ip, K.ip, ← S.stack (s0.g 7) (on_iff.2 ⟨by omega, by omega, al⟩), show b0.st.g 7 = W (s0.g 7) from S.sp]
    exact (W_nat (wd_lt _ _)).symm
/-- the bytes that belong to `user` alone: 96 of the stack for interrupts, and the word where it keeps rsp -/
def ownBytes (u : ULay) (x : Word) : Bool := decide (u.int.top - 96 ≤ x.toNat ∧ x.toNat < u.int.top ∨ u.ksp ≤ x.toNat ∧ x.toNat < u.ksp + 8)
/-- **All other bytes stay**, in the form that asm/KernelUser.lean asks for: `a` is the address of the kernel's structure, and 96 bytes of the stack are those from 88 below rsp to the return address, which is unchanged too -/
theorem Back.rest (B : Back u p X H0 pc m0 l io s0 b0.st.mem b c) (S : Same u p b0 s0) {a : Word} (ea : a.toNat = u.int.kv) :
    ∀ x : Word, ownBytes u x = false → (x.toNat < a.toNat ∨ a.toNat + 8 * 131479 ≤ x.toNat) → (x.toNat + 96 < (b0.st.g 7).toNat + 8 ∨ (b0.st.g 7).toNat + 8 ≤ x.toNat) → b.st.mem x = b0.st.mem x := fun x h1 h2 h3 => by
  have e7 : (b0.st.g 7).toNat = s0.g 7 := S.regs 7
  have h1 := of_decide_eq_false h1
  exact B.stay x ⟨by omega, by omega, by omega, by omega⟩
/-- **What the return shows**: rax has the answer, and the words of the kernel's structure are those that the history has -/
theorem Back.shows (B : Back u p X H0 pc m0 l io s0 b0.st.mem b c) : (∀ r : Reg, (b.st.g r).toNat = c.g r.val) ∧ (∀ i, i < 131479 → wd b.st.mem (u.int.kv + 8 * i) = num c.h (p + i)) ∧ ∃ m, Round.ok p X ⟨s0.h, s0.g 4, c.h, c.g 0⟩ m :=
  ⟨B.same.regs, B.same.words, (Trap.Entry.UserCode.history_back B.hist).2.2.2⟩
/-- the kernel's own page tables are what they were, so the next call finds them -/
theorem Back.tables (B : Back u p X H0 pc m0 l io s0 b0.st.mem b c) : Tables X b.st.mem := (Trap.Entry.UserCode.history_back B.hist).2.1 ▸ B.same.ktab
/-- the state of the other model that a state on bytes shows, when the kernel's structure has the contents `h` -/
def shown (b : Proc) (X : PMem) (h : Heap Val) (md : Mode) : Cpu := ⟨X, h, fun i => (b.st.g (R i)).toNat, 0, 0, b.df, b.st.fl.zf, b.cr3.toNat, fun q => wd b.st.mem q, md⟩
theorem same_shown {h : Heap Val} (hw : ∀ i, i < 131479 → wd b.st.mem (u.int.kv + 8 * i) = num h (p + i)) (ht : Tables X b.st.mem) (md : Mode) : Same u p b (shown b X h md) :=
  ⟨fun r => by show _ = (b.st.g (R r.val)).toNat; rw [show R r.val = r from Fin.ext (Nat.mod_eq_of_lt r.isLt)], hw, fun _ _ => rfl, ht, rfl⟩
end

/-! ## Part 9. The hypotheses can be met -/
/-- memory with given words, `F j` at the address `8 * j` -/
def bytes (F : Nat → Nat) (x : Word) : BitVec 8 := BitVec.ofNat 8 (F (x.toNat / 8) / 256 ^ (x.toNat % 8))
theorem wd_bytes {F : Nat → Nat} {j a : Nat} (e : a = 8 * j) (h : a + 8 < 2 ^ 64) (l : F j < 2 ^ 64) : wd (bytes F) a = F j := rdN_of 8 a _ l fun i hi => by
  unfold bytes; rw [W_nat (by omega), show (a + i) / 8 = j by omega, show (a + i) % 8 = i by omega]
/-- **Every state of the other model can be shown on bytes**, if its numbers have 64 bits -/
theorem exists_same (u : ULay) (p : Nat) (c : Cpu) (hg : ∀ r, r < 16 → c.g r < 2 ^ 64) (hw : ∀ i, i < 131479 → num c.h (p + i) < 2 ^ 64) (hs : ∀ q, c.stk q < 2 ^ 64) (hx : ∀ k, c.X k < 2 ^ 64) (hc : c.cr3 < 2 ^ 64) (ip : Word) (d : Uart) (it : Table) :
    ∃ b, Same u p b c ∧ b.prog = none ∧ b.ip = ip ∧ b.df = c.df ∧ b.st.fl.zf = c.zf ∧ b.port = d ∧ b.idtr = it := by
  obtain ⟨g1, g2, g3, g4, _, g6⟩ := geo u
  have k := kv_num
  let F : Nat → Nat := fun j => if 2305843009213693952 - 268435456 + 2097148 ≤ j ∧ j < 2305843009213693952 - 268435456 + 2097148 + 131479 then num c.h (p + (j - (2305843009213693952 - 268435456 + 2097148)))
    else if u.all.on (8 * j) = true then c.stk (8 * j) else c.X (j - (2305843009213693952 - 268435456))
  have lt : ∀ j, F j < 2 ^ 64 := fun j => by
    show (if _ then _ else if _ then _ else _) < _
    split
    · exact hw _ (by omega)
    · split
      · exact hs _
      · exact hx _
  refine ⟨⟨⟨fun r => W (c.g r.val), ⟨c.zf, false, false, false⟩, bytes F⟩, c.df, W c.cr3, ip, none, d, it⟩, ⟨fun r => W_nat (hg _ r.isLt), fun i hi => ?_, fun q h => ?_, fun j h1 h2 => ?_, W_nat hc⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · refine (wd_bytes (j := 2305843009213693952 - 268435456 + 2097148 + i) (by omega) (by omega) (lt _)).trans ?_
    show (if _ then _ else _) = _
    rw [if_pos (by omega), show 2305843009213693952 - 268435456 + 2097148 + i - (2305843009213693952 - 268435456 + 2097148) = i by omega]
  · obtain ⟨h1, h2, h3⟩ := on_iff.1 h
    refine (wd_bytes (j := q / 8) (by omega) (by omega) (lt _)).trans ?_
    show (if _ then _ else if _ then _ else _) = _
    rw [if_neg (by omega), show 8 * (q / 8) = q by omega, if_pos h]
  · refine (wd_bytes (j := 2305843009213693952 - 268435456 + j) (by omega) (by omega) (lt _)).trans ?_
    show (if _ then _ else if _ then _ else _) = _
    rw [if_neg (by omega), if_neg (fun h => by have := on_iff.1 h; omega), show 2305843009213693952 - 268435456 + j - (2305843009213693952 - 268435456) = j by omega]
/-- a place for all the kernel's own code -/
def code0 : XCode := fun a => match (List.range 79).find? (fun q => W (UserCode.ulay0.int.loc q) == a) with
  | some q => ((ucode[q]?).bind (tr UserCode.ulay0)).map (·, W (UserCode.ulay0.int.loc (q + 1)))
  | none => match (List.range 32).find? (fun q => W (Port.play0.loc q) == a) with
    | some q => (pcode[q]?).map fun i => (trp UserCode.ulay0 Port.play0 i, W (Port.play0.loc (q + 1)))
    | none => none
theorem placed0 : Placed UserCode.ulay0 code0 ∧ PlacedIo UserCode.ulay0 Port.play0 code0 := by
  constructor
  · intro q i hi
    have l : q < 79 := by have := (List.getElem?_eq_some_iff.1 hi).1; rwa [ucode_len] at this
    have f : (List.range 79).find? (fun r => W (UserCode.ulay0.int.loc r) == W (UserCode.ulay0.int.loc q)) = some q := by
      have : ∀ q, q < 79 → (List.range 79).find? (fun r => W (UserCode.ulay0.int.loc r) == W (UserCode.ulay0.int.loc q)) = some q := by decide +kernel
      exact this q l
    have t : ∀ i ∈ ucode, (tr UserCode.ulay0 i).isSome = true := by decide +kernel
    obtain ⟨o, e⟩ := Option.isSome_iff_exists.1 (t i (List.mem_of_getElem? hi))
    refine ⟨o, e, ?_⟩
    unfold code0; rw [f]; dsimp only; rw [hi]; show ((tr _ i).map _) = _; rw [e]; rfl
  · refine ⟨fun q i hi => ?_, rfl⟩
    have l : q < 32 := (List.getElem?_eq_some_iff.1 hi).1
    have f : ∀ q, q < 32 → (List.range 79).find? (fun r => W (UserCode.ulay0.int.loc r) == W (Port.play0.loc q)) = none ∧ (List.range 32).find? (fun r => W (Port.play0.loc r) == W (Port.play0.loc q)) = some q := by decide +kernel
    unfold code0; rw [(f q l).1, (f q l).2]; dsimp only; rw [hi]; rfl
theorem X2_lt (k : Nat) : X2 k < 2 ^ 64 := by
  unfold X2; split; decide; split; decide; split
  · unfold kpage; split <;> omega
  · decide
/-- **The hypotheses of the theorems can be met**, for every image of the first program: a place for the code, and a state on bytes in which `user` is called for the first time -/
theorem possible (p : Nat) (img : Nat → Nat) (h : ∀ i, i < 8192 → img i < 2 ^ 64) : ∃ m s b, Inside UserCode.ulay0 p X2 (Trap.image p img) 4194304 m [] [] s b.st.mem b s := by
  obtain ⟨Im, h0, j⟩ := Trap.image_only (p := p) h
  obtain ⟨_, ⟨m, B⟩, _⟩ := Trap.boot_safe (X := X2) j Im (pc := 4194304) (by decide)
  have C : Called UserCode.ulay0 ⟨X2, m.h, fun i => if i = 7 then KV + 2162688 + 65536 else m.c, 0, 0, false, false, kcr3, fun _ => 0, .kern UserCode.entry⟩ :=
    ⟨rfl, (by decide : (KV + 2162688 + 65536) % 8 = 0), (by decide : KV + 2162688 + 16 + 88 ≤ KV + 2162688 + 65536), (by decide : KV + 2162688 + 65536 + 8 ≤ KV + 2162688 + 65552), rfl⟩
  have Bg : Begins UserCode.ulay0 p X2 (Trap.image p img) 4194304 m _ := ⟨tab2, by decide, B, C, rfl, rfl, rfl⟩
  have Rd := Bg.ready
  have rt := reached_root Rd.1.reached Rd.2
  obtain ⟨b, S, b1, b2, b3, _, _, b4⟩ := exists_same UserCode.ulay0 p ⟨X2, m.h, fun i => if i = 7 then KV + 2162688 + 65536 else m.c, 0, 0, false, false, kcr3, fun _ => 0, .kern UserCode.entry⟩ (fun r _ => by show (if r = 7 then _ else m.c) < _; split; decide; omega) (fun i hi => by
      obtain ⟨n, e, l⟩ := UserCode.reached_fits Rd.1.reached i hi
      have : num m.h (p + i) = n := by unfold num; rw [e]; rfl
      exact Nat.lt_of_le_of_lt (Nat.le_of_eq this) l) (fun _ => (by decide : 0 < 2 ^ 64)) (fun k => by
      exact X2_lt k) (by decide : kcr3 < 2 ^ 64) (W (UserCode.ulay0.int.loc UserCode.entry)) ⟨true, none, []⟩ UserCode.ulay0.mainT
  exact ⟨m, _, b, .start (.start Bg) S rfl b1 b2 b3 b4⟩
end OneCpu
#print axioms OneCpu.user_run
#print axioms OneCpu.Inside.safe
#print axioms OneCpu.user_ends
#print axioms OneCpu.user_interrupted
#print axioms OneCpu.Back.caller
#print axioms OneCpu.Back.rest
#print axioms OneCpu.Back.shows
#print axioms OneCpu.Doing.safe
#print axioms OneCpu.io_run
#print axioms OneCpu.io_returns
#print axioms OneCpu.io_halts
#print axioms OneCpu.compiled_go
#print axioms OneCpu.placed0
#print axioms OneCpu.possible
#print axioms OneCpu.clear_act
#print axioms OneCpu.code_locked
#print axioms OneCpu.write_fails
#print axioms OneCpu.fetch_fails
