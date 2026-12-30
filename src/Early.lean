-- SPDX-License-Identifier: Apache-2.0
/-
  The first instructions of the kernel: from the state in which a loader starts it, 32 bits and no paging, to 64 bits with the kernel's own page tables, at `start64`, where StartUp.lean begins.

  The loader follows the PVH boot protocol (Xen's "x86/HVM direct boot ABI"): protected mode, flat segments of 32 bits, paging off, CR4 is 0, interrupts off, and all other registers are unspecified.  So nothing is asked of them here.
  `State` has the control registers and the mode; memory is that of `OneCpu.lean`, in which the byte `a` of the physical memory is at `KV + a`.  An address is translated by the page tables as soon as paging is on.

  `front_runs`: the fifteen instructions `front` lead to `start64`, nothing fails on the way, and then the control registers have the values that `kern` in Paging.lean assumes (WP, NXE, and neither SMEP nor SMAP).  `run_mem`: memory stays as the loader has left it.
  Trusted: Part 1.  Each instruction is modelled only for the values that occur; for others there is no answer.
-/
import StartUp
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option autoImplicit false
set_option maxRecDepth 100000
namespace Early
open MIR.Calls.Paging MIR.Calls.Paging.Process
open MIR.Calls.Paging.Process.Trap.Entry (kcr3)
open Machine (Word Reg rdN)
open OneCpu (W wd)
open Decode (Bytes num reg Has le Mono)
open StartUp (Full Book Table ptab isSeg)

/-! ## Part 1. The machine -/
/-- **The instructions**: `cli`; a number into a register, of 32 bits (`imm`) or 64 (`big`); a register into CR0, CR3 or CR4; `wrmsr`; `lgdt` with an address; the jump to another code segment; and a jump to the address in a register -/
inductive Ins | cli | imm (r : Reg) (n : Nat) | cr (k : Nat) (r : Reg) | wrmsr | lgdt (a : Nat) | far (sel off : Nat) | big (r : Reg) (n : Nat) | jmp (r : Reg)
  deriving DecidableEq
/-- what bytes mean with 32 bits, and how many they are -/
def decode32 (B : Bytes) : Option (Ins × Nat) :=
  (B 0).bind fun c =>
  if c = 0xfa then some (.cli, 1)
  else if c / 8 = 23 then (num B 1 4).bind fun v => some (.imm (reg (c % 8)) v, 5)
  else if c = 0xea then (num B 1 4).bind fun v => (num B 5 2).bind fun s => some (.far s v, 7)
  else if c = 0x0f then (B 1).bind fun d =>
    if d = 0x30 then some (.wrmsr, 2)
    else (B 2).bind fun m =>
      if d = 0x22 ∧ m / 64 = 3 then some (.cr (m / 8 % 8) (reg (m % 8)), 3)
      else if d = 1 ∧ m = 0x15 then (num B 3 4).bind fun v => some (.lgdt v, 7) else none
  else none
/-- ... and with 64 -/
def decode64 (B : Bytes) : Option (Ins × Nat) :=
  (B 0).bind fun c => (B 1).bind fun d =>
  if c = 0x48 ∧ d / 8 = 23 then (num B 2 8).bind fun v => some (.big (reg (d % 8)) v, 10)
  else if c = 0xff ∧ d / 8 = 28 then some (.jmp (reg (d % 8)), 2) else none
/-- **The state**: that of `StartUp.lean`, the control registers, EFER, and whether the code segment is one of 64 bits -/
structure State where
  x : Full
  cr0 : Nat
  cr4 : Nat
  efer : Nat
  wide : Bool
/-- **Paging is on**, and set up as `kern` in Paging.lean assumes: CR0 has PG, WP, EM and PE; CR4 has only PAE; EFER has NXE, LMA and LME -/
def State.long (s : State) : Prop := s.cr0 = 0x80010005 ∧ s.cr4 = 0x20 ∧ s.efer = 0xd00
instance (s : State) : Decidable s.long := by unfold State.long; infer_instance
def State.paged (s : State) : Bool := s.cr0.testBit 31
/-- the physical address -/
def State.lin (s : State) (a : Nat) (acc : X86.Acc) : Option Nat := if s.paged then (if s.long then X86.kern (OneCpu.tabs s.x.p.st.mem) (s.x.p.cr3.toNat / 4096) a acc else none) else some a
/-- a byte; there is one gigabyte of memory in the model -/
def State.byte (s : State) (a : Nat) (acc : X86.Acc) : Option Nat := (s.lin a acc).bind fun pa => if pa < 2 ^ 30 then some (s.x.p.st.mem (W (KV + pa))).toNat else none
/-- `n` bytes from `a` on, the lowest one first -/
def State.read (s : State) : Nat → Nat → Option Nat
  | 0, _ => some 0
  | n + 1, a => (s.byte a .read).bind fun b => (s.read n (a + 1)).bind fun r => some (b + 256 * r)
/-- the bytes at the next instruction, at most 15 -/
def State.code (s : State) : Bytes := fun j => if j < 15 then s.byte (s.x.p.ip.toNat + j) .exec else none
def State.goto (s : State) (n : Word) : State := { s with x := s.x.goto n }
def State.set (s : State) (r : Reg) (v n : Word) : State := { s with x := { s.x with p := { s.x.p with ip := n, st := s.x.p.st.put r v } } }
/-- eax, ... -/
def State.low (s : State) (r : Reg) : Nat := (s.x.p.st.g r).toNat % 2 ^ 32
/-- **What an instruction does**; `n` is the address behind it -/
def State.exec (s : State) (n : Word) : Ins → Option State
  | .cli => some (s.goto n)
  | .imm r v => some (s.set r (W v) n)
  | .big r v => some (s.set r (W v) n)
  -- paging is switched on when PAE is on and EFER asks for 64 bits; then the processor sets LMA, and is still in a segment of 32 bits
  | .cr 0 r => if s.low r = 0x80010005 ∧ s.paged = false ∧ s.cr4 = 0x20 ∧ s.efer = 0x900 then some { s.goto n with cr0 := 0x80010005, efer := 0xd00 } else none
  | .cr 3 r => if s.paged = false ∧ s.low r % 4096 = 0 then some { s with x := { s.x with p := { s.x.p with ip := n, cr3 := W (s.low r) } } } else none
  | .cr 4 r => if s.paged = false ∧ s.low r = 0x20 then some { s.goto n with cr4 := 0x20 } else none
  | .cr _ _ => none
  -- the register EFER: no-execute and long mode, and not the instruction `syscall`
  | .wrmsr => if s.paged = false ∧ s.low 2 = 0xc0000080 ∧ s.low 3 = 0 ∧ s.low 0 = 0x900 then some { s.goto n with efer := 0x900 } else none
  -- six bytes
  | .lgdt a => (s.read 2 a).bind fun l => (s.read 4 (a + 2)).bind fun b => some { s with x := { s.x.goto n with gdt := ⟨W b, l⟩ } }
  -- into a code segment of 64 bits of the kernel
  | .far k v => if s.long ∧ 8 ≤ k ∧ k % 8 = 0 ∧ k + 7 ≤ s.x.gdt.limit then (s.read 8 (s.x.gdt.base.toNat + k)).bind fun d => if isSeg d 0x9b 10 = true then some { s.goto (W v) with wide := true } else none else none
  | .jmp r => some (s.goto (s.x.p.st.g r))
/-- **One step**: the instruction in memory at eip or rip is executed; `none` is a fault, or something that this model doesn't cover -/
def State.next (s : State) : Option State := ((if s.wide then decode64 else decode32) s.code).bind fun r => s.exec (s.x.p.ip + W r.2) r.1
def run : Nat → State → Option State
  | 0, s => some s
  | n + 1, s => s.next.bind (run n)

/-- the physical address of what the kernel sees at `a` -/
def phys (a : Nat) : Nat := a - KV
/-! ## Part 2. The code -/
/-- where it is, as addresses at which the kernel sees it later: the code with the lengths of its instructions, six bytes for `lgdt`, and the table that maps low addresses for the time when these instructions run at their physical addresses -/
structure Front where
  code : Nat
  len : List Nat
  gdtr : Nat
  low : Nat
def Front.loc (F : Front) (i : Nat) : Nat := F.code + (F.len.take i).sum
/-- **The code**, which ends with a jump to `start64` -/
def front (F : Front) (A : Book) : List Ins :=
  [.cli, .imm 0 (phys ptab), .cr 3 0, .imm 0 0x20, .cr 4 0, .imm 2 0xc0000080, .imm 0 0x900, .imm 3 0, .wrmsr, .imm 0 0x80010005, .cr 0 0, .lgdt (phys F.gdtr), .far 8 (phys (F.loc 13)), .big 0 A.code, .jmp 0]
/-- its data: limit and physical address of the global table; and the two entries for low addresses, which lead to the same large pages as the kernel's own -/
def Front.data (F : Front) (A : Book) : List (Nat × List Nat) := [(F.gdtr, le 2 55 ++ le 4 (phys A.gdt)), (F.low, le 8 (4093 * 4096 + 35)), (ptab, le 8 (phys F.low + 35))]
/-- **The check**: the bytes `t` are this code; the last two instructions are read with 64 bits -/
def agree32 (F : Front) (A : Book) (t : List (List Nat)) : Bool := decide (t.length = 15) && decide (t.map List.length = F.len) &&
  (List.range 15).all fun i => decide ((if i < 13 then decode32 else decode64) ((t.getD i [])[·]?) = some ((front F A).getD i .cli, (t.getD i []).length)) && decide ((t.getD i []).length ≤ 15)
structure Front.Fine (F : Front) (A : Book) : Prop where
  code : KV ≤ F.code ∧ F.loc 15 + 16 ≤ ptab
  gdtr : KV ≤ F.gdtr ∧ F.gdtr + 6 ≤ ptab
  low : KV ≤ F.low ∧ F.low + 8 ≤ ptab ∧ F.low % 4096 = 0
instance (F A) : Decidable (Front.Fine F A) := decidable_of_iff ((KV ≤ F.code ∧ F.loc 15 + 16 ≤ ptab) ∧ (KV ≤ F.gdtr ∧ F.gdtr + 6 ≤ ptab) ∧ (KV ≤ F.low ∧ F.low + 8 ≤ ptab ∧ F.low % 4096 = 0)) ⟨fun ⟨a, b, c⟩ => ⟨a, b, c⟩, fun ⟨a, b, c⟩ => ⟨a, b, c⟩⟩

/-! ## Part 3. What it does -/
theorem phys_is (a : Nat) : phys a = a - KV := rfl
attribute [local irreducible] phys
theorem mono32 : Mono decode32 := by unfold decode32; mono
theorem mono64 : Mono decode64 := by unfold decode64; mono
/-- a table's entry that leads to frame `f` -/
theorem entry_bits {f : Nat} (h : f < 2 ^ 40) : (f * 4096 + 35).testBit 0 = true ∧ (f * 4096 + 35).testBit 7 = false ∧ (f * 4096 + 35).testBit 1 = true ∧ (f * 4096 + 35).testBit 63 = false ∧ (f * 4096 + 35).testBit 5 = true ∧ X86.frame (f * 4096 + 35) = f := by
  refine ⟨bit_is ?_, bit_is ?_, bit_is ?_, bit_is ?_, bit_is ?_, ?_⟩
  any_goals (first | simp only [Bool.toNat_true] | simp only [Bool.toNat_false]); omega
  unfold X86.frame; omega
/-- **Low addresses are mapped to themselves**, as long as the first entry of the top table leads to the table in frame `f` -/
theorem low_walk {M : X86.PMem} {f a : Nat} (T : KTab M) (hf : f < 2 ^ 40) (h1 : M (4092 * 512) = f * 4096 + 35) (h2 : M (f * 512) = 4093 * 4096 + 35) (h : a < 2 ^ 30) : ∃ u, X86.walk M 4 4092 a = some ⟨a, true, u, true, true⟩ := by
  have i3 : X86.ix a 3 = 0 := by unfold X86.ix; rw [show 2 ^ (12 + 9 * 3) = 549755813888 from rfl]; omega
  have i2 : X86.ix a 2 = 0 := by unfold X86.ix; rw [show 2 ^ (12 + 9 * 2) = 1073741824 from rfl]; omega
  have i1 : X86.ix a 1 = a / 2097152 := by unfold X86.ix; rw [show 2 ^ (12 + 9 * 1) = 2097152 from rfl]; omega
  have hi : a / 2097152 < 512 := by omega
  obtain ⟨f0, f7, f1, f63, f5, fr⟩ := entry_bits hf
  obtain ⟨g0, g7, g1, g63, g5, gr⟩ := entry_bits (f := 4093) (by decide)
  rw [walk_succ, i3, show M (4092 * 512 + 0) = _ from h1]
  simp only [f0, f7, f1, f63, f5, fr]
  rw [walk_succ, i2, show M (f * 512 + 0) = _ from h2]
  simp only [g0, g7, g1, g63, g5, gr]
  rw [walk_succ, i1, T.l2 _ hi]
  generalize hq : a / 2097152 = q at hi
  have b0 : (q * 2097152 + 227).testBit 0 = true := bit_is (by simp only [Bool.toNat_true]; omega)
  have b7 : (q * 2097152 + 227).testBit 7 = true := bit_is (by simp only [Bool.toNat_true]; omega)
  have b1 : (q * 2097152 + 227).testBit 1 = true := bit_is (by simp only [Bool.toNat_true]; omega)
  have b5 : (q * 2097152 + 227).testBit 5 = true := bit_is (by simp only [Bool.toNat_true]; omega)
  have b6 : (q * 2097152 + 227).testBit 6 = true := bit_is (by simp only [Bool.toNat_true]; omega)
  have b63 : (q * 2097152 + 227).testBit 63 = false := bit_is (by simp only [Bool.toNat_false]; omega)
  have fr : X86.frame (q * 2097152 + 227) = q * 512 := by unfold X86.frame; omega
  simp only [b0, b7, b1, b5, b6, b63, fr]
  have al : ¬ (q * 512 / 2 % 2 ^ (9 * 1 - 1) ≠ 0) := by omega
  have pa : q * 512 * 4096 / 2 ^ (12 + 9 * 1) * 2 ^ (12 + 9 * 1) + a % 2 ^ (12 + 9 * 1) = a := by rw [show 2 ^ (12 + 9 * 1) = 2097152 from rfl]; omega
  simp [al, pa]
theorem low_kern {M : X86.PMem} {f a : Nat} (T : KTab M) (hf : f < 2 ^ 40) (h1 : M (4092 * 512) = f * 4096 + 35) (h2 : M (f * 512) = 4093 * 4096 + 35) (h : a < 2 ^ 30) (acc) : X86.kern M 4092 a acc = some a := by
  obtain ⟨u, w⟩ := low_walk T hf h1 h2 h
  unfold X86.kern; rw [w, if_pos (.inl (by omega))]; simp
/-- **The loader has started the kernel**: 32 bits, paging off, the first instruction is next, and memory contains the code, its data and the kernel's own page tables.  Nothing is asked of EFER, CR4 or any other register -/
structure Loaded (F : Front) (A : Book) (t : List (List Nat)) (s : State) : Prop where
  prog : s.x.p.prog = none
  ip : s.x.p.ip = W (phys F.code)
  off : s.paged = false
  narrow : s.wide = false
  tab : KTab (OneCpu.tabs s.x.p.st.mem)
  code : ∀ i l, t[i]? = some l → Has s.x.p.st.mem (F.loc i) l
  data : ∀ e ∈ F.data A, Has s.x.p.st.mem e.1 e.2
  gdt : Has s.x.p.st.mem A.gdt ((StartUp.gdtW A).flatMap (le 8))
/-- **What the code leaves**: `start64` is next, with 64 bits and the kernel's own page tables; memory is as it was, and nothing has gone over the wire -/
structure Ready (A : Book) (s0 s : State) : Prop where
  prog : s.x.p.prog = none
  ip : s.x.p.ip = W A.code
  cr3 : s.x.p.cr3.toNat = kcr3
  long : s.long
  wide : s.wide = true
  mem : s.x.p.st.mem = s0.x.p.st.mem
  port : s.x.p.port = s0.x.p.port
section
variable {F : Front} {A : Book} {t : List (List Nat)} {s s0 : State} {k : Nat} {m : Word → BitVec 8}
/-- a state at instruction `k`, whose address is `ad k`: every low address leads to itself -/
structure Pos (ad : Nat → Word) (k : Nat) (s0 s : State) : Prop where
  prog : s.x.p.prog = none
  ip : s.x.p.ip = ad k
  wide : s.wide = decide (13 ≤ k)
  mem : s.x.p.st.mem = s0.x.p.st.mem
  port : s.x.p.port = s0.x.p.port
  lin : ∀ a, a < 2 ^ 30 → ∀ acc, s.lin a acc = some a
theorem byte_at {ad : Nat → Word} (P : Pos ad k s0 s) {a : Nat} (h : a < 2 ^ 30) (acc) : s.byte a acc = some (s0.x.p.st.mem (W (KV + a))).toNat := by
  unfold State.byte
  rw [P.lin a h acc, Option.bind_some, if_pos h, P.mem]
theorem read_at {ad : Nat → Word} (P : Pos ad k s0 s) : ∀ (n a : Nat), a + n ≤ 2 ^ 30 → s.read n a = some (rdN s0.x.p.st.mem n (W (KV + a)))
  | 0, a, _ => rfl
  | n + 1, a, h => by
    unfold State.read rdN
    rw [byte_at P (by omega), read_at P n (a + 1) (by omega), show W (KV + a) + 1 = W (KV + (a + 1)) from OneCpu.W_add (KV + a) 1]
    rfl
theorem loc_le (F : Front) {a b : Nat} (h : a ≤ b) : F.loc a ≤ F.loc b := by
  unfold Front.loc
  have : F.len.take b = F.len.take a ++ (F.len.drop a).take (b - a) := by rw [← List.take_add, Nat.add_sub_cancel' h]
  rw [this, List.sum_append]; omega
/-- **The next instruction is the one in the list** -/
theorem next_is {ad : Nat → Word} (had : ∀ k, ad k = W (phys (F.loc k))) (Fi : F.Fine A) (C : agree32 F A t = true) (L : Loaded F A t s0) (P : Pos ad k s0 s) (h : k < 15) {i : Ins} (e : (front F A)[k]? = some i) : s.next = s.exec (ad (k + 1)) i := by
  have kv := OneCpu.kv_num
  have pt : ptab = KV + 16760832 := rfl
  have k1 := phys_is (F.loc k); have k2 := phys_is (F.loc (k + 1))
  obtain ⟨c1, c2⟩ := Fi.code
  unfold agree32 at C
  simp only [Bool.and_eq_true, decide_eq_true_eq] at C
  obtain ⟨⟨l1, l2⟩, l3⟩ := C
  have q := List.all_eq_true.1 l3 k (List.mem_range.2 h)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at q
  obtain ⟨q1, q2⟩ := q
  have ev : t[k]? = some t[k] := List.getElem?_eq_getElem (by omega)
  have eg : t.getD k [] = t[k] := by rw [List.getD_eq_getElem?_getD, ev]; rfl
  rw [eg] at q1 q2
  rw [List.getD_eq_getElem?_getD, e, Option.getD_some] at q1
  have b0 : F.code ≤ F.loc k := by unfold Front.loc; omega
  have b1 := loc_le F (show k + 1 ≤ 15 by omega)
  have b2 : F.loc (k + 1) = F.loc k + t[k].length := by
    have : F.len[k]? = some t[k].length := by rw [← l2, List.getElem?_map, ev]; rfl
    unfold Front.loc
    rw [List.take_add_one, this, List.sum_append]
    simp only [Option.toList_some, List.sum_singleton]; omega
  have ipn : s.x.p.ip.toNat = phys (F.loc k) := by rw [P.ip, had, OneCpu.W_nat (by omega)]
  have co : ∀ j x, t[k][j]? = some x → s.code j = some x := fun j x ex => by
    have := (List.getElem?_eq_some_iff.1 ex).1
    unfold State.code
    rw [if_pos (by omega), ipn, byte_at P (by omega), show KV + (phys (F.loc k) + j) = F.loc k + j by omega, L.code k _ ev j x ex]
  have d : (if s.wide then decode64 else decode32) s.code = some (i, t[k].length) := by
    rw [P.wide]
    by_cases w : k < 13
    · rw [if_pos w] at q1
      rw [if_neg (by simp only [decide_eq_true_eq]; omega)]; exact mono32 _ _ co _ q1
    · rw [if_neg w] at q1
      rw [if_pos (by simp only [decide_eq_true_eq]; omega)]; exact mono64 _ _ co _ q1
  unfold State.next
  rw [d, Option.bind_some]
  dsimp only
  rw [P.ip, had, had, OneCpu.W_add, show phys (F.loc k) + t[k].length = phys (F.loc (k + 1)) by omega]
theorem paged_of {s s' : State} (h : s.cr0 = s'.cr0) (o : s'.paged = false) : s.paged = false := by unfold State.paged at o ⊢; rw [h]; exact o
theorem lin_off {s : State} (h : s.paged = false) (a acc) : s.lin a acc = some a := by unfold State.lin; rw [h]; rfl
theorem low_set {s : State} {r q : Reg} {v : Nat} {n : Word} (h : v < 2 ^ 32) : (s.set r (W v) n).low q = if q = r then v else s.low q := by
  unfold State.low
  show ((if q = r then (W v).setWidth 64 else s.x.p.st.g q) : Word).toNat % 2 ^ 32 = _
  split
  · rw [BitVec.setWidth_eq, OneCpu.W_nat (by omega)]; omega
  · rfl
/-- **From the loader to `start64`** -/
theorem front_runs (Fi : F.Fine A) (Af : A.Fine) (C : agree32 F A t = true) (L : Loaded F A t s0) : ∃ s, run 15 s0 = some s ∧ Ready A s0 s := by
  have kv := OneCpu.kv_num
  have pt : ptab = KV + 16760832 := rfl
  have k1 := phys_is ptab; have k2 := phys_is F.low; have k3 := phys_is F.gdtr; have k4 := phys_is A.gdt
  obtain ⟨c1, c2⟩ := Fi.code; obtain ⟨g1, g2⟩ := Fi.gdtr; obtain ⟨w1, w2, w3⟩ := Fi.low
  have a1 := Af.gdt; have a2 := Af.code
  have ty : A.code < 2 ^ 64 := by have := StartUp.loc_le A (Nat.zero_le (StartUp.boot A).length); have : A.loc 0 = A.code := by unfold Book.loc; simp
                                  omega
  have dt := L.data
  simp only [Front.data, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at dt
  obtain ⟨d1, d2, d3⟩ := dt
  -- the kernel must not compute with these addresses
  obtain ⟨ad, had⟩ : ∃ ad : Nat → Word, ∀ k, ad k = W (phys (F.loc k)) := ⟨_, fun _ => rfl⟩
  obtain ⟨vt, ht⟩ : ∃ v, v = phys ptab := ⟨_, rfl⟩
  obtain ⟨vg, hg⟩ : ∃ v, v = phys A.gdt := ⟨_, rfl⟩
  have nx := fun {k s} (P : Pos ad k s0 s) (h : k < 15) {i} (e : (front F A)[k]? = some i) => next_is had Fi C L P h e
  have go : ∀ {k n i} {s s' z : State}, Pos ad k s0 s → k < 15 → (front F A)[k]? = some i → s.exec (ad (k + 1)) i = some s' → run n s' = some z → run (n + 1) s = some z := fun P h e x r => by
    unfold run; rw [nx P h e, x, Option.bind_some, r]
  -- a number into a register, while paging is off
  have im : ∀ {k s} {r : Reg} {v : Nat}, Pos ad k s0 s → s.paged = false → k + 1 < 13 → Pos ad (k + 1) s0 (s.set r (W v) (ad (k + 1))) := fun {k s r v} P o h =>
    ⟨P.prog, rfl, by rw [show (s.set r (W v) _).wide = s.wide from rfl, P.wide]; simp; omega, P.mem, P.port, fun a _ acc => lin_off (paged_of (s' := s) rfl o) a acc⟩
  have P0 : Pos ad 0 s0 s0 := ⟨L.prog, by rw [L.ip, had]; unfold Front.loc; simp, by rw [L.narrow]; rfl, rfl, rfl, fun a _ acc => lin_off L.off a acc⟩
  -- cli
  obtain ⟨s1, h1⟩ : ∃ s1, s1 = s0.goto (ad 1) := ⟨_, rfl⟩
  have o1 : s1.paged = false := paged_of (by rw [h1]; rfl) L.off
  have P1 : Pos ad 1 s0 s1 := ⟨by rw [h1]; exact L.prog, by rw [h1]; rfl, by rw [h1]; show s0.wide = _; rw [L.narrow]; rfl, by rw [h1]; rfl, by rw [h1]; rfl, fun a _ acc => lin_off o1 a acc⟩
  -- the top table into CR3
  obtain ⟨s2, h2⟩ : ∃ s2, s2 = s1.set 0 (W vt) (ad 2) := ⟨_, rfl⟩
  have o2 : s2.paged = false := paged_of (by rw [h2]; rfl) o1
  have P2 : Pos ad 2 s0 s2 := h2 ▸ im P1 o1 (by decide)
  have e2 : s2.low 0 = 16760832 := by rw [h2, low_set (by omega), if_pos rfl]; omega
  obtain ⟨s3, h3⟩ : ∃ s3, s3 = ({ s2 with x := { s2.x with p := { s2.x.p with ip := ad 3, cr3 := W (s2.low 0) } } } : State) := ⟨_, rfl⟩
  have o3 : s3.paged = false := paged_of (by rw [h3]) o2
  have P3 : Pos ad 3 s0 s3 := ⟨by rw [h3]; exact P2.prog, by rw [h3], by rw [h3]; exact P2.wide, by rw [h3]; exact P2.mem, by rw [h3]; exact P2.port, fun a _ acc => lin_off o3 a acc⟩
  have r3 : s3.x.p.cr3 = W 16760832 := by rw [h3]; exact congrArg W e2
  -- PAE
  obtain ⟨s4, h4⟩ : ∃ s4, s4 = s3.set 0 (W 0x20) (ad 4) := ⟨_, rfl⟩
  have o4 : s4.paged = false := paged_of (by rw [h4]; rfl) o3
  have P4 : Pos ad 4 s0 s4 := h4 ▸ im P3 o3 (by decide)
  have e4 : s4.low 0 = 0x20 := by rw [h4, low_set (by decide), if_pos rfl]
  obtain ⟨s5, h5⟩ : ∃ s5, s5 = ({ s4.goto (ad 5) with cr4 := 0x20 } : State) := ⟨_, rfl⟩
  have o5 : s5.paged = false := paged_of (by rw [h5]; rfl) o4
  have P5 : Pos ad 5 s0 s5 := ⟨by rw [h5]; exact P4.prog, by rw [h5]; rfl, by rw [h5]; exact P4.wide, by rw [h5]; exact P4.mem, by rw [h5]; exact P4.port, fun a _ acc => lin_off o5 a acc⟩
  -- EFER
  obtain ⟨s6, h6⟩ : ∃ s6, s6 = s5.set 2 (W 0xc0000080) (ad 6) := ⟨_, rfl⟩
  have o6 : s6.paged = false := paged_of (by rw [h6]; rfl) o5
  have P6 : Pos ad 6 s0 s6 := h6 ▸ im P5 o5 (by decide)
  obtain ⟨s7, h7⟩ : ∃ s7, s7 = s6.set 0 (W 0x900) (ad 7) := ⟨_, rfl⟩
  have o7 : s7.paged = false := paged_of (by rw [h7]; rfl) o6
  have P7 : Pos ad 7 s0 s7 := h7 ▸ im P6 o6 (by decide)
  obtain ⟨s8, h8⟩ : ∃ s8, s8 = s7.set 3 (W 0) (ad 8) := ⟨_, rfl⟩
  have o8 : s8.paged = false := paged_of (by rw [h8]; rfl) o7
  have P8 : Pos ad 8 s0 s8 := h8 ▸ im P7 o7 (by decide)
  have e8 : s8.low 2 = 0xc0000080 ∧ s8.low 3 = 0 ∧ s8.low 0 = 0x900 := by
    refine ⟨?_, ?_, ?_⟩
    · rw [h8, low_set (by decide), if_neg (by decide), h7, low_set (by decide), if_neg (by decide), h6, low_set (by decide), if_pos rfl]
    · rw [h8, low_set (by decide), if_pos rfl]
    · rw [h8, low_set (by decide), if_neg (by decide), h7, low_set (by decide), if_pos rfl]
  obtain ⟨s9, h9⟩ : ∃ s9, s9 = ({ s8.goto (ad 9) with efer := 0x900 } : State) := ⟨_, rfl⟩
  have o9 : s9.paged = false := paged_of (by rw [h9]; rfl) o8
  have P9 : Pos ad 9 s0 s9 := ⟨by rw [h9]; exact P8.prog, by rw [h9]; rfl, by rw [h9]; exact P8.wide, by rw [h9]; exact P8.mem, by rw [h9]; exact P8.port, fun a _ acc => lin_off o9 a acc⟩
  -- paging
  obtain ⟨s10, h10⟩ : ∃ s10, s10 = s9.set 0 (W 0x80010005) (ad 10) := ⟨_, rfl⟩
  have o10 : s10.paged = false := paged_of (by rw [h10]; rfl) o9
  have P10 : Pos ad 10 s0 s10 := h10 ▸ im P9 o9 (by decide)
  have e10 : s10.low 0 = 0x80010005 ∧ s10.cr4 = 0x20 ∧ s10.efer = 0x900 ∧ s10.x.p.cr3 = W 16760832 := by
    refine ⟨by rw [h10, low_set (by decide), if_pos rfl], ?_, by rw [h10, h9]; rfl, ?_⟩
    · rw [h10, h9, h8, h7, h6, h5]; rfl
    · rw [h10, h9, h8, h7, h6, h5, h4]; exact r3
  obtain ⟨s11, h11⟩ : ∃ s11, s11 = ({ s10.goto (ad 11) with cr0 := 0x80010005, efer := 0xd00 } : State) := ⟨_, rfl⟩
  have lg : s11.long := by rw [h11]; exact ⟨rfl, e10.2.1, rfl⟩
  have pg_of : ∀ {s : State}, s.cr0 = 0x80010005 → s.paged = true := fun h => by unfold State.paged; rw [h]; decide
  have pg : s11.paged = true := pg_of lg.1
  have m11 : s11.x.p.st.mem = s0.x.p.st.mem := by rw [h11]; exact P10.mem
  have r11 : s11.x.p.cr3 = W 16760832 := by rw [h11]; exact e10.2.2.2
  have tb : ∀ a v, KV ≤ a → a < KV + 2 ^ 30 → a % 8 = 0 → v < 2 ^ 64 → Has s0.x.p.st.mem a (le 8 v) → OneCpu.tabs s0.x.p.st.mem ((a - KV)/8) = v := fun a v h1 h2 h3 h4 h => by
    unfold OneCpu.tabs
    rw [if_pos (by omega), show KV + 8 * ((a - KV)/8) = a + 0 by omega]
    exact StartUp.has_num (k := 0) h (fun j lj => by rw [Nat.zero_add]; exact StartUp.le_at 8 v j lj) h4
  have li : ∀ s : State, s.long → s.paged = true → s.x.p.st.mem = s0.x.p.st.mem → s.x.p.cr3 = W 16760832 → ∀ a, a < 2 ^ 30 → ∀ acc, s.lin a acc = some a := fun s l p m r a h acc => by
    unfold State.lin
    rw [p, if_pos rfl, if_pos l, m, r, show (W 16760832).toNat / 4096 = 4092 by decide]
    refine low_kern (f := (phys F.low) / 4096) L.tab (by omega) ?_ ?_ h acc
    · have := tb ptab (phys F.low + 35) (by omega) (by omega) (by omega) (by omega) d3
      rw [show (ptab - KV) / 8 = 4092 * 512 by omega] at this
      rw [this]; omega
    · have := tb F.low (4093 * 4096 + 35) (by omega) (by omega) (by omega) (by decide) d2
      rwa [show (F.low - KV) / 8 = (phys F.low) / 4096 * 512 by omega] at this
  have P11 : Pos ad 11 s0 s11 := ⟨by rw [h11]; exact P10.prog, by rw [h11]; rfl, by rw [h11]; exact P10.wide, m11, by rw [h11]; exact P10.port, li s11 lg pg m11 r11⟩
  -- the global table
  have gb : vg < 2 ^ 32 := by omega
  have q1 : s11.read 2 (phys F.gdtr) = some 55 := by
    rw [read_at P11 2 _ (by omega), show KV + (phys F.gdtr) = F.gdtr + 0 by omega]
    exact congrArg some (StartUp.has_num (k := 0) d1 (fun j lj => by rw [Nat.zero_add, List.getElem?_append_left (by rw [StartUp.le_len]; omega)]; exact StartUp.le_at 2 55 j lj) (by decide))
  have q2 : s11.read 4 (phys F.gdtr + 2) = some vg := by
    rw [hg, read_at P11 4 _ (by omega), show KV + (phys F.gdtr + 2) = F.gdtr + 2 by omega]
    exact congrArg some (StartUp.has_num (k := 2) d1 (fun j lj => by rw [List.getElem?_append_right (by rw [StartUp.le_len]; omega), StartUp.le_len, Nat.add_sub_cancel_left]; exact StartUp.le_at 4 _ j lj) (hg ▸ gb))
  obtain ⟨s12, h12⟩ : ∃ s12, s12 = ({ s11 with x := { s11.x.goto (ad 12) with gdt := ⟨W vg, 55⟩ } } : State) := ⟨_, rfl⟩
  have l12 : s12.long := by rw [h12]; exact lg
  have p12 : s12.paged = true := pg_of l12.1
  have m12 : s12.x.p.st.mem = s0.x.p.st.mem := by rw [h12]; exact m11
  have r12 : s12.x.p.cr3 = W 16760832 := by rw [h12]; exact r11
  have g12 : s12.x.gdt = ⟨W vg, 55⟩ := by rw [h12]
  have P12 : Pos ad 12 s0 s12 := ⟨by rw [h12]; exact P11.prog, by rw [h12]; rfl, by rw [h12]; exact P11.wide, m12, by rw [h12]; exact P11.port, li s12 l12 p12 m12 r12⟩
  -- 64 bits
  have q3 : s12.read 8 (s12.x.gdt.base.toNat + 8) = some 0x00af9b000000ffff := by
    rw [g12, show (W vg).toNat = vg from OneCpu.W_nat (by omega), read_at P12 8 _ (by omega), show KV + (vg + 8) = A.gdt + 8 * 1 by omega]
    exact congrArg some (StartUp.has_word L.gdt (i := 1) rfl (by decide))
  obtain ⟨s13, h13⟩ : ∃ s13, s13 = ({ s12.goto (ad 13) with wide := true } : State) := ⟨_, rfl⟩
  have l13 : s13.long := by rw [h13]; exact l12
  have p13 : s13.paged = true := pg_of l13.1
  have m13 : s13.x.p.st.mem = s0.x.p.st.mem := by rw [h13]; exact m12
  have r13 : s13.x.p.cr3 = W 16760832 := by rw [h13]; exact r12
  have P13 : Pos ad 13 s0 s13 := ⟨by rw [h13]; exact P12.prog, by rw [h13]; rfl, by rw [h13]; rfl, m13, by rw [h13]; exact P12.port, li s13 l13 p13 m13 r13⟩
  obtain ⟨s14, h14⟩ : ∃ s14, s14 = s13.set 0 (W A.code) (ad 14) := ⟨_, rfl⟩
  have l14 : s14.long := by rw [h14]; exact l13
  have p14 : s14.paged = true := pg_of l14.1
  have m14 : s14.x.p.st.mem = s0.x.p.st.mem := by rw [h14]; exact m13
  have r14 : s14.x.p.cr3 = W 16760832 := by rw [h14]; exact r13
  have P14 : Pos ad 14 s0 s14 := ⟨by rw [h14]; exact P13.prog, by rw [h14]; rfl, by rw [h14]; exact P13.wide, m14, by rw [h14]; exact P13.port, li s14 l14 p14 m14 r14⟩
  have e14 : s14.x.p.st.g 0 = W A.code := by rw [h14]; show (W A.code).setWidth 64 = _; simp
  refine ⟨s14.goto (s14.x.p.st.g 0), ?_, ⟨P14.prog, e14, by show s14.x.p.cr3.toNat = _; rw [r14]; decide, l14, P14.wide, m14, P14.port⟩⟩
  refine go P0 (by decide) rfl (congrArg some h1.symm) ?_
  refine go P1 (by decide) rfl (s' := s2) (by rw [h2, ht]; rfl) ?_
  refine go P2 (by decide) rfl (s' := s3) (by rw [h3]; exact if_pos ⟨o2, by rw [e2]⟩) ?_
  refine go P3 (by decide) rfl (congrArg some h4.symm) ?_
  refine go P4 (by decide) rfl (s' := s5) (by rw [h5]; exact if_pos ⟨o4, e4⟩) ?_
  refine go P5 (by decide) rfl (congrArg some h6.symm) ?_
  refine go P6 (by decide) rfl (congrArg some h7.symm) ?_
  refine go P7 (by decide) rfl (congrArg some h8.symm) ?_
  refine go P8 (by decide) rfl (s' := s9) (by rw [h9]; exact if_pos ⟨o8, e8⟩) ?_
  refine go P9 (by decide) rfl (congrArg some h10.symm) ?_
  refine go P10 (by decide) rfl (s' := s11) (by rw [h11]; exact if_pos ⟨e10.1, o10, e10.2.1, e10.2.2.1⟩) ?_
  refine go P11 (by decide) rfl (s' := s12) (by rw [h12]; show (s11.read 2 _).bind _ = _; rw [q1, Option.bind_some, q2]; rfl) ?_
  refine go P12 (by decide) rfl (s' := s13) (by rw [h13, had 13]; show (if _ then (s12.read 8 _).bind _ else none) = _; rw [if_pos ⟨l12, by decide, by decide, by rw [g12]; show _ ≤ 55; decide⟩, q3, Option.bind_some, if_pos (by decide)]) ?_
  refine go P13 (by decide) rfl (congrArg some h14.symm) ?_
  exact go (n := 0) P14 (by decide) rfl rfl rfl
end

/-! ## Part 4. Memory on the way -/
/-- none of these instructions writes to memory -/
theorem exec_mem {s s' : State} {n : Word} {i : Ins} (h : s.exec n i = some s') : s'.x.p.st.mem = s.x.p.st.mem := by
  unfold State.exec at h
  split at h
  · cases h; rfl
  · cases h; rfl
  · cases h; rfl
  · split at h <;> cases h; rfl
  · split at h <;> cases h; rfl
  · split at h <;> cases h; rfl
  · cases h
  · split at h <;> cases h; rfl
  · obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
    cases h; rfl
  · split at h
    · obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
      split at h <;> cases h; rfl
    · cases h
  · cases h; rfl
/-- **Until the end of this part memory is as the loader has left it**, so the page tables were the same all the time -/
theorem run_mem : ∀ {k : Nat} {s s' : State}, run k s = some s' → s'.x.p.st.mem = s.x.p.st.mem
  | 0, _, _, h => by cases h; rfl
  | k + 1, s, s', h => by
    obtain ⟨z, e, h⟩ := Option.bind_eq_some_iff.1 (show s.next.bind (run k) = some s' from h)
    obtain ⟨_, _, e⟩ := Option.bind_eq_some_iff.1 (show ((if s.wide then decode64 else decode32) s.code).bind _ = some z from e)
    exact (run_mem h).trans (exec_mem e)
end Early
#print axioms Early.front_runs
#print axioms Early.run_mem
