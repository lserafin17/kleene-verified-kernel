-- SPDX-License-Identifier: Apache-2.0
/-
  The bytes of the instructions: which instruction of `OneCpu.lean` the processor finds in memory.

  `decode` reads the bytes at an address as the processor does (Intel's manual, volume 2, chapter 2 and the opcode map): the prefixes 66 and REX, one or two bytes of opcode, ModRM, SIB, a displacement and a constant.  It knows the kinds of instructions that occur in the kernel, and some more; for all other bytes it has no answer.
  `Proc.fetch` is the instruction that a state finds at an address in its own memory, of which the processor reads at most 15 bytes.  `Step` is the machine of `OneCpu.lean` with it: no code is given from outside; what is executed are bytes of the same memory in which data, stacks and page tables are.

  A few instructions take a constant of 64 bits from memory (`Ins.bin`, `cmp`, `test`).  `Machine.lean` has no such instructions; what is executed is the instruction with the number that is there at this moment, if the page tables let the kernel read it.
  `testb` with a constant below 128 is the same as `testl` with this constant; other instructions on parts of registers aren't covered.

  Trusted: this decoder.  `asm/testing/places.py bytes` compares it with `objdump`, on the kernel's instructions and on random bytes.

  `decode_more`: more bytes behind an instruction change nothing.  `go_same`: where the memory contains the instruction that a given code has, the two machines do the same.
-/
import OneCpu
set_option linter.unusedVariables false
set_option autoImplicit false
namespace Decode
open Machine (Word Reg Bin Sh Cond Width Size Addr Op rdN may)
open OneCpu (W Proc XOp XCode Go Act Table)
deriving instance DecidableEq for Machine.Addr
deriving instance DecidableEq for Machine.Op
deriving instance DecidableEq for OneCpu.XOp

/-! ## The decoder -/
/-- what bytes can mean: an instruction; one with 64 bits whose second operand is in memory; or `lidt`, with the address of the ten bytes that it reads -/
inductive Ins | x (o : XOp) | bin (o : Bin) (d : Reg) (a : Addr) | cmp (d : Reg) (a : Addr) | test (d : Reg) (a : Addr) | lidt (a : Addr)
  deriving DecidableEq
/-- the bytes from an address on, as far as they are known -/
abbrev Bytes := Nat → Option Nat
/-- the processor's number of a register, as a register: rax, rcx, rdx, rbx, rsp, rbp, rsi, rdi, r8, ..., r15 -/
def reg (n : Nat) : Reg := match n with
  | 0 => 0 | 1 => 2 | 2 => 3 | 3 => 1 | 4 => 7 | 5 => 6 | 6 => 4 | 7 => 5 | n => ⟨n % 16, Nat.mod_lt _ (by decide)⟩
/-- `n` bytes from the `k`-th on, the lowest one first -/
def num (B : Bytes) (k : Nat) : Nat → Option Nat
  | 0 => some 0
  | n + 1 => (B k).bind fun b => (num B (k + 1) n).bind fun r => some (b + 256 * r)
/-- a number of `n` bytes, extended to 64 bits with its sign -/
def sx (n v : Nat) : Word := W (if v < 2 ^ (8 * n - 1) then v else v + (2 ^ 64 - 2 ^ (8 * n)))
/-- **An operand**: a register, by its number; or an address, `rel`: relative to the next instruction -/
inductive RM | r (n : Nat) | m (rel : Bool) (a : Addr)
def RM.to (next : Word) : RM → Addr
  | .m true a => { a with disp := a.disp + next }
  | .m false a => a
  | .r _ => ⟨none, none, 0⟩
/-- the displacement that `mod` asks for -/
def disp (B : Bytes) (k md : Nat) : Option (Word × Nat) :=
  if md = 0 then some (0, 0) else if md = 1 then (num B k 1).bind fun v => some (sx 1 v, 1) else (num B k 4).bind fun v => some (sx 4 v, 4)
/-- the operand that begins with the ModRM byte `m` at `k`, and how many bytes it has; `rx`, `rb`: 8 or 0, from REX -/
def operand (B : Bytes) (k rx rb m : Nat) : Option (RM × Nat) :=
  if m / 64 = 3 then some (.r (m % 8 + rb), 1)
  else if m % 8 = 4 then (B (k + 1)).bind fun s =>
    let i := if s / 8 % 8 + rx = 4 then none else some (reg (s / 8 % 8 + rx), W (2 ^ (s / 64)))
    if s % 8 = 5 ∧ m / 64 = 0 then (num B (k + 2) 4).bind fun v => some (.m false ⟨none, i, sx 4 v⟩, 6)
    else (disp B (k + 2) (m / 64)).bind fun d => some (.m false ⟨some (reg (s % 8 + rb)), i, d.1⟩, 2 + d.2)
  else if m % 8 = 5 ∧ m / 64 = 0 then (num B (k + 1) 4).bind fun v => some (.m true ⟨none, none, sx 4 v⟩, 5)
  else (disp B (k + 1) (m / 64)).bind fun d => some (.m false ⟨some (reg (m % 8 + rb)), none, d.1⟩, 1 + d.2)
def cond : Nat → Option Cond
  | 2 => some .b | 3 => some .ae | 4 => some .e | 5 => some .ne | 6 => some .be | 7 => some .a | 12 => some .l | 13 => some .ge | 14 => some .le | 15 => some .g | _ => none
/-- arithmetic by its number; 7 is `cmp` -/
def bin : Nat → Option Bin | 0 => some .add | 1 => some .or | 4 => some .and | 5 => some .sub | 6 => some .xor | _ => none
def sh : Nat → Option Sh | 1 => some .ror | 4 => some .shl | 5 => some .shr | 7 => some .sar | _ => none
/-- a constant of 32 bits for an instruction of this width -/
def im (w : Width) (n v : Nat) : Word := match w with | .q => sx n v | .l => ((sx n v).setWidth 32).setWidth 64
def alui (g : Nat) (w : Width) (d : Reg) (v : Word) : Option Op := if g = 7 then some (.cmpi w d v) else (bin g).bind fun o => some (.bini o w d v)
def op (o : Op) (n : Nat) : Option (Ins × Nat) := some (.x (.op o), n)
/-- a register of 8 bits: without REX the numbers 4 to 7 are other ones (ah, ...) -/
def low (rex : Bool) (n : Nat) : Bool := rex || decide (n < 4)
/-- **Instructions with an operand**: `c` is the opcode, with 256 added for those that begin with 0f; `p`: the prefix 66; `rex`: there is a REX; `g`: the middle field of ModRM, `r`: the same as a register's number; `e`: the operand; the bytes behind it begin at `k`, and `a` is the address of the instruction -/
def withRM (B : Bytes) (a : Word) (p rex : Bool) (w : Width) (c g r : Nat) (e : RM) (k : Nat) : Option (Ins × Nat) :=
  if p then (match e with | .m _ _ => if c = 0x89 ∧ w = .l then op (.store .w (e.to (a + W k)) (reg r)) k else none | _ => none)
  else match e with
  | .r n =>
    if c < 0x40 then
      if c % 8 = 1 then (if c / 8 = 7 then op (.cmp w (reg n) (reg r)) k else (bin (c / 8)).bind fun o => op (.bin o w (reg n) (reg r)) k)
      else if c % 8 = 3 then (if c / 8 = 7 then op (.cmp w (reg r) (reg n)) k else (bin (c / 8)).bind fun o => op (.bin o w (reg r) (reg n)) k)
      else none
    else match c with
    | 0x81 => (num B k 4).bind fun v => (alui g w (reg n) (im w 4 v)).bind fun o => op o (k + 4)
    | 0x83 => (num B k 1).bind fun v => (alui g w (reg n) (im w 1 v)).bind fun o => op o (k + 1)
    | 0x89 => op (.mov w (reg n) (reg r)) k
    | 0x8b => op (.mov w (reg r) (reg n)) k
    | 0x63 => if w = .q then op (.sxd (reg r) (reg n)) k else none
    | 0x85 => op (.test w (reg n) (reg r)) k
    | 0x69 => if r = n then (num B k 4).bind fun v => op (.bini .imul w (reg n) (im w 4 v)) (k + 4) else none
    | 0x6b => if r = n then (num B k 1).bind fun v => op (.bini .imul w (reg n) (im w 1 v)) (k + 1) else none
    | 0xc7 => if g = 0 then (num B k 4).bind fun v => op (.imm w (reg n) (im w 4 v)) (k + 4) else none
    | 0xc1 => (sh g).bind fun o => (B k).bind fun v => op (.sh o w (reg n) v) (k + 1)
    | 0xd1 => (sh g).bind fun o => op (.sh o w (reg n) 1) k
    | 0xd3 => (sh g).bind fun o => op (.shc o w (reg n)) k
    | 0xf7 => match g with
      | 0 => (num B k 4).bind fun v => op (.testi w (reg n) (im w 4 v)) (k + 4)
      | 2 => op (.not w (reg n)) k | 3 => op (.neg w (reg n)) k | 4 => op (.mul w false (reg n)) k | 5 => op (.mul w true (reg n)) k
      | 6 => op (.div w false (reg n)) k | 7 => op (.div w true (reg n)) k | _ => none
    | 0x1af => op (.bin .imul w (reg r) (reg n)) k
    | 0x1b6 => if w = .l ∧ low rex n then op (.ext .b false (reg r) (reg n)) k else none
    | 0x1be => if w = .l ∧ low rex n then op (.ext .b true (reg r) (reg n)) k else none
    | 0x1b7 => if w = .l then op (.ext .w false (reg r) (reg n)) k else none
    | 0x1bf => if w = .l then op (.ext .w true (reg r) (reg n)) k else none
    | 0x122 => if r = 3 then some (.x (.cr3 (reg n)), k) else none
    | c => if c / 16 = 0x14 ∧ w = .q then (cond (c % 16)).bind fun q => op (.cmov q (reg r) (reg n)) k
      else if c / 16 = 0x19 ∧ low rex n then (cond (c % 16)).bind fun q => op (.setb q (reg n)) k else none
  | .m _ _ =>
    let e := e.to (a + W k)
    match c with
    | 0x89 => op (.store (match w with | .l => .l | .q => .q) e (reg r)) k
    | 0x8b => op (.load (match w with | .l => .l | .q => .q) false (reg r) e) k
    | 0x88 => if low rex r then op (.store .b e (reg r)) k else none
    | 0x8d => op (.lea w (reg r) e) k
    | 0x1b6 => if w = .l then op (.load .b false (reg r) e) k else none
    | 0x1be => if w = .l then op (.load .b true (reg r) e) k else none
    | 0x1b7 => if w = .l then op (.load .w false (reg r) e) k else none
    | 0x1bf => if w = .l then op (.load .w true (reg r) e) k else none
    | 0xff => if g = 6 then op (.pushm e) k else none
    | 0x8f => if g = 0 then op (.popm e) k else none
    | 0x85 => if w = .q then some (.test (reg r) e, k) else none
    | 0x1af => if w = .q then some (.bin .imul (reg r) e, k) else none
    | 0x3b => if w = .q then some (.cmp (reg r) e, k) else none
    | 0x101 => if g = 3 then some (.lidt e, k) else none
    | c => if c < 0x40 ∧ c % 8 = 3 ∧ w = .q then (bin (c / 8)).bind fun o => some (.bin o (reg r) e, k) else none
/-- the opcodes behind which there is a ModRM byte, as far as they are known here -/
def hasRM (c : Nat) : Bool :=
  if c < 0x40 then c % 8 == 1 || c % 8 == 3
  else if c < 0x100 then [0x63, 0x69, 0x6b, 0x81, 0x83, 0x85, 0x88, 0x89, 0x8b, 0x8d, 0x8f, 0xc1, 0xc7, 0xd1, 0xd3, 0xf7, 0xff].contains c
  else [0x14, 0x19].contains (c / 16) || [0x101, 0x122, 0x1af, 0x1b6, 0x1b7, 0x1be, 0x1bf].contains c
/-- **Instructions without an operand**; the bytes behind the opcode begin at `k`; `rb`: 8 or 0 -/
def plain (B : Bytes) (a : Word) (w : Width) (rb c k : Nat) : Option (Ins × Nat) :=
  let rel (n : Nat) (o : Word → Op) : Option (Ins × Nat) := (num B k n).bind fun v => op (o (sx n v + (a + W (k + n)))) (k + n)
  if c < 0x40 then (if c % 8 = 5 then (num B k 4).bind fun v => (alui (c / 8) w 0 (im w 4 v)).bind fun o => op o (k + 4) else none)
  else match c with
  | 0x68 => (num B k 4).bind fun v => op (.pushi (sx 4 v)) (k + 4)
  | 0x6a => (num B k 1).bind fun v => op (.pushi (sx 1 v)) (k + 1)
  | 0x90 => if rb = 0 then op .nop k else none
  | 0x99 => op (.sxa w) k
  | 0xa8 => (B k).bind fun v => if v < 128 then op (.testi .l 0 (W v)) (k + 1) else none
  | 0xa9 => (num B k 4).bind fun v => op (.testi w 0 (im w 4 v)) (k + 4)
  | 0xc3 => op .ret k
  | 0xcf => if w = .q then some (.x .iretq, k) else none
  | 0xe8 => rel 4 .call
  | 0xe9 => rel 4 .jmp
  | 0xeb => rel 1 .jmp
  | 0xec => some (.x .inb, k)
  | 0xee => some (.x .outb, k)
  -- `cld`, only together with `clac`: see `OneCpu.XOp`
  | 0xfc => (num B k 3).bind fun v => if v = 0xca010f then some (.x .cld, k + 3) else none
  -- `sti`, only together with `hlt`: see `OneCpu.XOp`
  | 0xfb => (B k).bind fun v => if v = 0xf4 then some (.x .wait, k + 1) else none
  | c => match c / 8 with
    | 10 => op (.push (reg (c % 8 + rb))) k
    | 11 => op (.pop (reg (c % 8 + rb))) k
    | 23 => match w with
      | .l => (num B k 4).bind fun v => op (.imm .l (reg (c % 8 + rb)) (W v)) (k + 4)
      | .q => (num B k 8).bind fun v => op (.imm .q (reg (c % 8 + rb)) (W v)) (k + 8)
    | _ => if c / 16 = 7 then (cond (c % 16)).bind fun q => rel 1 (.jcc q)
      else if c / 16 = 0x18 then (cond (c % 16)).bind fun q => rel 4 (.jcc q) else none
/-- **What the bytes at the address `a` mean**, and how many they are -/
def decode (B : Bytes) (a : Word) : Option (Ins × Nat) :=
  (B 0).bind fun b0 =>
  let k0 := if b0 = 0x66 then 1 else 0
  (B k0).bind fun b1 =>
  let rex := decide (b1 / 16 = 4)
  let k1 := if rex then k0 + 1 else k0
  let w : Width := if rex ∧ b1 / 8 % 2 = 1 then .q else .l
  let bit (n : Nat) : Nat := if rex ∧ b1 / n % 2 = 1 then 8 else 0
  (B k1).bind fun c0 =>
  (if c0 = 0x0f then (B (k1 + 1)).bind fun c => some (256 + c, k1 + 2) else some (c0, k1 + 1)).bind fun ck =>
  if hasRM ck.1 then (B ck.2).bind fun m => (operand B ck.2 (bit 2) (bit 1) m).bind fun e => withRM B a (decide (k0 = 1)) rex w ck.1 (m / 8 % 8) (m / 8 % 8 + bit 4) e.1 (ck.2 + e.2)
  else if k0 = 1 then none else plain B a w (bit 1) ck.1 ck.2

/-! ## More bytes change nothing -/
/-- `f` finds the same if more bytes are known -/
def Mono {α : Type} (f : Bytes → Option α) : Prop := ∀ B B' : Bytes, (∀ j x, B j = some x → B' j = some x) → ∀ r, f B = some r → f B' = some r
theorem Mono.const {α : Type} (x : Option α) : Mono fun _ => x := fun _ _ _ _ h => h
theorem Mono.at (k : Nat) : Mono fun B => B k := fun _ _ h r e => h k r e
theorem Mono.bind {α β : Type} {f : Bytes → Option α} {g : Bytes → α → Option β} (hf : Mono f) (hg : ∀ x, Mono fun B => g B x) : Mono fun B => (f B).bind (g B) := fun B B' h r e => by
  obtain ⟨x, e1, e2⟩ := Option.bind_eq_some_iff.1 e
  exact Option.bind_eq_some_iff.2 ⟨x, hf B B' h x e1, hg x B B' h r e2⟩
theorem Mono.ite {α : Type} {c : Prop} [Decidable c] {f g : Bytes → Option α} (hf : Mono f) (hg : Mono g) : Mono fun B => if c then f B else g B := by split <;> assumption
theorem Mono.num (n : Nat) : ∀ k, Mono fun B => num B k n := by
  induction n with
  | zero => exact fun k => .const _
  | succ n ih => exact fun k => .bind (.at k) fun b => .bind (ih _) fun r => .const _
theorem Mono.disp (k md : Nat) : Mono fun B => disp B k md := .ite (.const _) (.ite (.bind (.num _ _) fun _ => .const _) (.bind (.num _ _) fun _ => .const _))
theorem Mono.operand (k rx rb m : Nat) : Mono fun B => operand B k rx rb m :=
  .ite (.const _) (.ite (.bind (.at _) fun s => .ite (.bind (.num _ _) fun _ => .const _) (.bind (.disp _ _) fun _ => .const _)) (.ite (.bind (.num _ _) fun _ => .const _) (.bind (.disp _ _) fun _ => .const _)))
macro "mono" : tactic => `(tactic| repeat' first | exact Mono.const _ | exact Mono.at _ | exact Mono.num _ _ | exact Mono.operand _ _ _ _ | refine Mono.ite ?_ ?_ | refine Mono.bind ?_ fun _ => ?_ | split)
theorem Mono.withRM (a : Word) (p rex w c g r e k) : Mono fun B => withRM B a p rex w c g r e k := by unfold Decode.withRM; mono
theorem Mono.plain (a : Word) (w rb c k) : Mono fun B => plain B a w rb c k := by unfold Decode.plain; dsimp only; mono
theorem Mono.decode (a : Word) : Mono fun B => decode B a := by
  unfold Decode.decode; dsimp only
  refine .bind (.at _) fun _ => .bind (.at _) fun _ => .bind (.at _) fun _ => .bind (.ite (.bind (.at _) fun _ => .const _) (.const _)) fun _ => ?_
  exact .ite (.bind (.at _) fun _ => .bind (.operand _ _ _ _) fun _ => .withRM _ _ _ _ _ _ _ _ _) (.ite (.const _) (.plain _ _ _ _ _))
/-- **If the bytes that are known are an instruction, it is there whatever follows** -/
theorem decode_more {B B' : Bytes} {a : Word} {r} (h : decode B a = some r) (g : ∀ j x, B j = some x → B' j = some x) : decode B' a = some r := Mono.decode a B B' g r h

/-! ## The machine that reads its instructions from memory -/
/-- the bytes of an instruction at `a`; the processor takes at most 15 -/
def bytes (m : Word → BitVec 8) (a : Word) : Bytes := fun j => if j < 15 then some (m (a + W j)).toNat else none
/-- the 64 bits at an address, if the page tables let the kernel read them -/
def quad (s : Proc) (a : Addr) : Option Word := if may (fun x => s.at x .read) 8 (a.at s.st) then some (W (rdN s.st.mem 8 (a.at s.st))) else none
/-- address and limit of a table, from ten bytes: the limit comes first, with two bytes -/
def tableAt (s : Proc) (a : Word) : Option Table := if may (fun x => s.at x .read) 10 a then some ⟨W (rdN s.st.mem 8 (a + 2)), rdN s.st.mem 2 a⟩ else none
/-- what is executed: a second operand in memory is read at this moment -/
def resolve (s : Proc) : Ins → Option XOp
  | .x o => some o
  | .bin o d a => (quad s a).map fun v => .op (.bini o .q d v)
  | .cmp d a => (quad s a).map fun v => .op (.cmpi .q d v)
  | .test d a => (quad s a).map fun v => .op (.testi .q d v)
  | .lidt a => (tableAt s (a.at s.st)).map .lidt
/-- **The instruction that the state `s` finds in its memory** at an address, and the address behind it -/
def fetch (s : Proc) : XCode := fun a => (decode (bytes s.st.mem a) a).bind fun r => (resolve s r.1).map fun o => (o, a + W r.2)
/-- **One step of the machine of `OneCpu.lean` that executes the bytes in its memory** -/
def Step (u : MIR.Calls.Paging.Process.Trap.Entry.UserCode.ULay) (s : Proc) (o : Option Proc) : Prop := Go u (fetch s) s o
/-- a step depends on the code only at the address of the next instruction, and only while no program runs -/
theorem go_same {u} {code code' : XCode} {s : Proc} {o} (h : s.prog = none → code s.ip = code' s.ip) (g : Go u code s o) : Go u code' s o := by
  obtain ⟨w, g⟩ := g
  refine ⟨w, ?_⟩
  cases g with
  | plain any p c i => exact .plain any p ((h p).symm.trans c) i
  | status p c a b => exact .status p ((h p).symm.trans c) a b
  | fetch p c a b => exact .fetch p ((h p).symm.trans c) a b
  | send p c a b => exact .send p ((h p).symm.trans c) a b
  | arm p c a => exact .arm p ((h p).symm.trans c) a
  | wait f cs ss p c => exact .wait f cs ss p ((h p).symm.trans c)
  | early p c a b => exact .early p ((h p).symm.trans c) a b
  | busy p c a b => exact .busy p ((h p).symm.trans c) a b
  | elsewhere p c a => exact .elsewhere p (c.imp (fun c => ⟨(h p).symm.trans c.1, c.2⟩) fun c => ⟨(h p).symm.trans c.1, c.2⟩) a
  | lost p c => exact .lost p ((h p).symm.trans c)
  | blind p n => exact .blind p n
  | comp p l => exact .comp p l
  | write p => exact .write p
  | event p i e => exact .event p i e
  | astray p n => exact .astray p n
  | dark p n => exact .dark p n
/-- the memory `m` contains the bytes `l` from the address `a` on -/
def Has (m : Word → BitVec 8) (a : Nat) (l : List Nat) : Prop := ∀ j x, l[j]? = some x → (m (W (a + j))).toNat = x
theorem fetch_of {s : Proc} {a : Nat} {l : List Nat} {i : Ins} {n : Nat} {o : XOp} (H : Has s.st.mem a l) (len : l.length ≤ 15) (d : decode (l[·]?) (W a) = some (i, n)) (r : resolve s i = some o) : fetch s (W a) = some (o, W a + W n) := by
  unfold fetch
  rw [decode_more d fun j x e => ?_]
  · show (resolve s i).map _ = _
    rw [r]; rfl
  · have := (List.getElem?_eq_some_iff.1 e).1
    unfold bytes; rw [if_pos (by omega), OneCpu.W_add, H j x e]

/-! ## An assembler for the same instructions

  Nothing has to be proved about it: for the kernel its answers are decoded again (`right`), by computation. -/
/-- the processor's number of a register -/
def hw (r : Reg) : Nat := [0, 3, 1, 2, 6, 7, 5, 4, 8, 9, 10, 11, 12, 13, 14, 15].getD r.val 0
/-- the `n` lowest bytes of a number -/
def le : Nat → Nat → List Nat | 0, _ => [] | n + 1, v => v % 256 :: le n (v / 256)
/-- does it fit into `n` signed bytes, as a number of `b` bits? -/
def fit (b n v : Nat) : Bool := decide (v < 2 ^ (8 * n - 1)) || decide (2 ^ b - 2 ^ (8 * n - 1) ≤ v)
/-- opcode `c` with the operand `e` and the middle field `r`; `t`: how many bytes follow, `n`: the address behind the instruction, `f`: with REX in any case -/
def enc1 (w : Width) (c r : Nat) (e : Reg ⊕ Addr) (n : Nat) (f : Bool := false) : List Nat :=
  let q := if w = .q then 8 else 0
  let c' := if c < 256 then [c] else [0x0f, c - 256]
  let go (x b : Nat) (l : List Nat) := (let y := q + r / 8 * 4 + x / 8 * 2 + b / 8; if y = 0 ∧ !f then [] else [0x40 + y]) ++ c' ++ l
  let g := r % 8 * 8
  match e with
  | .inl d => go 0 (hw d) [0xc0 + g + hw d % 8]
  | .inr ⟨none, none, d⟩ => go 0 0 ([g + 5] ++ le 4 (d.toNat + 2 ^ 64 - n))
  | .inr ⟨none, some (i, s), d⟩ => go (hw i) 0 ([g + 4, s.toNat.log2 * 64 + hw i % 8 * 8 + 5] ++ le 4 d.toNat)
  | .inr ⟨some b, i, d⟩ =>
    let b := hw b
    let (m, l) := if d = 0 ∧ b % 8 ≠ 5 then (0, []) else if fit 64 1 d.toNat then (0x40, le 1 d.toNat) else (0x80, le 4 d.toNat)
    match i with
    | some (i, s) => go (hw i) b ([m + g + 4, s.toNat.log2 * 64 + hw i % 8 * 8 + b % 8] ++ l)
    | none => go 0 b ((if b % 8 = 4 then [m + g + 4, 0x24] else [m + g + b % 8]) ++ l)
def condN : Cond → Nat | .b => 2 | .ae => 3 | .e => 4 | .ne => 5 | .be => 6 | .a => 7 | .l => 12 | .ge => 13 | .le => 14 | .g => 15
def binN : Bin → Nat | .add => 0 | .or => 1 | .and => 4 | .sub => 5 | .xor => 6 | .imul => 0
def shN : Sh → Nat | .ror => 1 | .shl => 4 | .shr => 5 | .sar => 7
/-- arithmetic with a constant, by its number; one that doesn't fit is in memory, `cs` says where -/
def encI (cs : List (Nat × Nat)) (w : Width) (g : Nat) (d : Reg) (v n : Nat) : List Nat :=
  let v := v % 2 ^ w.bits
  if fit w.bits 1 v then enc1 w 0x83 g (.inl d) n ++ le 1 v else if w = .q ∧ !fit 64 4 v then enc1 .q (8 * g + 3) (hw d) (.inr ⟨none, none, W (at_ cs v)⟩) n
  else if d = 0 then (if w = .q then [0x48] else []) ++ [8 * g + 5] ++ le 4 v else enc1 w 0x81 g (.inl d) n ++ le 4 v
where at_ (cs : List (Nat × Nat)) (v : Nat) : Nat := ((cs.find? fun c => c.2 == v).map (·.1)).getD 0
/-- **The bytes of an instruction at `a`**, if the next one is at `n`, as the GNU assembler writes them; which of two forms of a jump or a constant, the length says -/
def enc (cs : List (Nat × Nat)) (a n : Nat) : XOp → List Nat
  | .cld => [0xfc, 0x0f, 0x01, 0xca] | .iretq => [0x48, 0xcf] | .inb => [0xec] | .outb => [0xee]
  | .cr3 r => enc1 .l 0x122 3 (.inl r) n
  | .wait => [0xfb, 0xf4]
  -- `cs` has the last eight of the ten bytes, and where they are
  | .lidt t => enc1 .l 0x101 3 (.inr ⟨none, none, W (encI.at_ cs t.base.toNat - 2)⟩) n
  | .op o => match o with
    | .mov w d s => enc1 w 0x89 (hw s) (.inl d) n
    | .imm .l d v => (if hw d < 8 then [] else [0x41]) ++ [0xb8 + hw d % 8] ++ le 4 v.toNat
    | .imm .q d v => if n - a = 10 then [0x48 + hw d / 8, 0xb8 + hw d % 8] ++ le 8 v.toNat else enc1 .q 0xc7 0 (.inl d) n ++ le 4 v.toNat
    | .lea w d e => enc1 w 0x8d (hw d) (.inr e) n
    | .load .q _ d e => enc1 .q 0x8b (hw d) (.inr e) n
    | .load .l _ d e => enc1 .l 0x8b (hw d) (.inr e) n
    | .load .b s d e => enc1 .l (if s then 0x1be else 0x1b6) (hw d) (.inr e) n
    | .load .w s d e => enc1 .l (if s then 0x1bf else 0x1b7) (hw d) (.inr e) n
    | .store .q e s => enc1 .q 0x89 (hw s) (.inr e) n
    | .store .l e s => enc1 .l 0x89 (hw s) (.inr e) n
    | .store .w e s => 0x66 :: enc1 .l 0x89 (hw s) (.inr e) n
    | .store .b e s => enc1 .l 0x88 (hw s) (.inr e) n (decide (4 ≤ hw s))
    | .ext .b s d r => enc1 .l (if s then 0x1be else 0x1b6) (hw d) (.inl r) n (decide (4 ≤ hw r))
    | .ext _ s d r => enc1 .l (if s then 0x1bf else 0x1b7) (hw d) (.inl r) n
    | .sxd d r => enc1 .q 0x63 (hw d) (.inl r) n
    | .not w d => enc1 w 0xf7 2 (.inl d) n | .neg w d => enc1 w 0xf7 3 (.inl d) n
    | .bin .imul w d s => enc1 w 0x1af (hw d) (.inl s) n
    | .bin o w d s => enc1 w (8 * binN o + 1) (hw s) (.inl d) n
    | .bini .imul w d v => let v := v.toNat % 2 ^ w.bits
      if fit w.bits 1 v then enc1 w 0x6b (hw d) (.inl d) n ++ le 1 v else if w = .q ∧ !fit 64 4 v then enc1 .q 0x1af (hw d) (.inr ⟨none, none, W (encI.at_ cs v)⟩) n else enc1 w 0x69 (hw d) (.inl d) n ++ le 4 v
    | .bini o w d v => encI cs w (binN o) d v.toNat n
    | .sh o w d k => if k = 1 then enc1 w 0xd1 (shN o) (.inl d) n else enc1 w 0xc1 (shN o) (.inl d) n ++ [k]
    | .shc o w d => enc1 w 0xd3 (shN o) (.inl d) n
    | .mul w s r => enc1 w 0xf7 (if s then 5 else 4) (.inl r) n | .div w s r => enc1 w 0xf7 (if s then 7 else 6) (.inl r) n
    | .sxa .l => [0x99] | .sxa .q => [0x48, 0x99]
    | .cmp w x y => enc1 w 0x39 (hw y) (.inl x) n
    | .cmpi w x v => encI cs w 7 x v.toNat n
    | .test w x y => enc1 w 0x85 (hw y) (.inl x) n
    | .testi w x v => if n - a = 2 then 0xa8 :: le 1 v.toNat else if w = .q ∧ !fit 64 4 v.toNat then enc1 .q 0x85 (hw x) (.inr ⟨none, none, W (encI.at_ cs v.toNat)⟩) n
      else if x = 0 then (if w = .q then [0x48] else []) ++ [0xa9] ++ le 4 v.toNat else enc1 w 0xf7 0 (.inl x) n ++ le 4 v.toNat
    | .cmov c d s => enc1 .q (0x140 + condN c) (hw d) (.inl s) n
    | .setb c d => enc1 .l (0x190 + condN c) 0 (.inl d) n (decide (4 ≤ hw d))
    | .nop => [0x90] | .ret => [0xc3]
    | .jmp t => if n - a = 2 then 0xeb :: le 1 (t.toNat + 2 ^ 64 - n) else 0xe9 :: le 4 (t.toNat + 2 ^ 64 - n)
    | .jcc c t => if n - a = 2 then (0x70 + condN c) :: le 1 (t.toNat + 2 ^ 64 - n) else 0x0f :: (0x80 + condN c) :: le 4 (t.toNat + 2 ^ 64 - n)
    | .call t => 0xe8 :: le 4 (t.toNat + 2 ^ 64 - n)
    | .push r => (if hw r < 8 then [] else [0x41]) ++ [0x50 + hw r % 8]
    | .pop r => (if hw r < 8 then [] else [0x41]) ++ [0x58 + hw r % 8]
    | .pushi v => if n - a = 2 then 0x6a :: le 1 v.toNat else 0x68 :: le 4 v.toNat
    | .pushm e => enc1 .l 0xff 6 (.inr e) n
    | .popm e => enc1 .l 0x8f 0 (.inr e) n
/-- what has been decoded is the instruction `o`, or the same with its constant in memory at one of the places `cs`; for `lidt` the ten bytes are the last two of one of these words, and another one behind it -/
def good (cs : List (Nat × Nat)) : Ins → XOp → Bool
  | .x o', o => decide (o' = o)
  | .bin b d ⟨none, none, c⟩, .op (.bini b' .q d' v) => decide (b = b') && decide (d = d') && cs.any fun x => decide (x.1 = c.toNat) && decide (x.2 = v.toNat)
  | .cmp d ⟨none, none, c⟩, .op (.cmpi .q d' v) => decide (d = d') && cs.any fun x => decide (x.1 = c.toNat) && decide (x.2 = v.toNat)
  | .test d ⟨none, none, c⟩, .op (.testi .q d' v) => decide (d = d') && cs.any fun x => decide (x.1 = c.toNat) && decide (x.2 = v.toNat)
  | .lidt ⟨none, none, c⟩, .lidt t => (cs.any fun x => decide (x.1 + 6 = c.toNat) && decide (x.2 / 2 ^ 48 = t.limit)) && cs.any fun x => decide (x.1 = c.toNat + 2) && decide (x.2 = t.base.toNat)
  | _, _ => false
/-- **The bytes `l` at `a` are the instruction `o`**, and the next one is at `n` -/
def right (cs : List (Nat × Nat)) (l : List Nat) (a : Word) (o : XOp) (n : Word) : Bool := decide (l.length ≤ 15) && match decode (l[·]?) a with
  | some (i, k) => decide (a + W k = n) && good cs i o
  | none => false
/-- the ten bytes, from two words -/
theorem table_of {s : Proc} {a c : Word} {t : Table} {v : Nat} (ea : a + 1 + 1 + 1 + 1 + 1 + 1 = c) (h1 : rdN s.st.mem 8 a = v) (l : v / 2 ^ 48 = t.limit) (m1 : may (fun x => s.at x .read) 8 a = true) (h2 : rdN s.st.mem 8 (c + 2) = t.base.toNat) (m2 : may (fun x => s.at x .read) 8 (c + 2) = true) : tableAt s c = some t := by
  subst ea
  have m : may (fun x => s.at x .read) 10 (a + 1 + 1 + 1 + 1 + 1 + 1) = true := by
    rw [show (2 : Word) = 1 + 1 from rfl, ← BitVec.add_assoc] at m2
    simp only [may, Bool.and_eq_true] at m1 m2 ⊢
    exact ⟨m1.2.2.2.2.2.2.1, m1.2.2.2.2.2.2.2.1, m2⟩
  have e : rdN s.st.mem 2 (a + 1 + 1 + 1 + 1 + 1 + 1) = t.limit := by
    have q : rdN s.st.mem 8 a = (s.st.mem a).toNat + 256 * ((s.st.mem (a + 1)).toNat + 256 * ((s.st.mem (a + 1 + 1)).toNat + 256 * ((s.st.mem (a + 1 + 1 + 1)).toNat + 256 * ((s.st.mem (a + 1 + 1 + 1 + 1)).toNat + 256 * ((s.st.mem (a + 1 + 1 + 1 + 1 + 1)).toNat + 256 * rdN s.st.mem 2 (a + 1 + 1 + 1 + 1 + 1 + 1)))))) := rfl
    have b0 := (s.st.mem a).isLt; have b1 := (s.st.mem (a + 1)).isLt; have b2 := (s.st.mem (a + 1 + 1)).isLt; have b3 := (s.st.mem (a + 1 + 1 + 1)).isLt; have b4 := (s.st.mem (a + 1 + 1 + 1 + 1)).isLt; have b5 := (s.st.mem (a + 1 + 1 + 1 + 1 + 1)).isLt
    omega
  unfold tableAt
  rw [if_pos m, h2, OneCpu.W_to, e]
theorem fetch_right {cs : List (Nat × Nat)} {l : List Nat} {a : Nat} {o : XOp} {n : Word} {s : Proc} (R : right cs l (W a) o n = true) (H : Has s.st.mem a l)
    (K : ∀ c ∈ cs, rdN s.st.mem 8 (W c.1) = c.2 ∧ may (fun x => s.at x .read) 8 (W c.1) = true) : fetch s (W a) = some (o, n) := by
  unfold right at R
  rw [Bool.and_eq_true, decide_eq_true_eq] at R
  obtain ⟨len, R⟩ := R
  cases d : decode (l[·]?) (W a) with
  | none => rw [d] at R; cases R
  | some r =>
    obtain ⟨i, k⟩ := r
    rw [d] at R
    simp only [Bool.and_eq_true, decide_eq_true_eq] at R
    obtain ⟨rfl, g⟩ := R
    refine fetch_of H len d ?_
    have q : ∀ {c v : Word}, (cs.any fun x => decide (x.1 = c.toNat) && decide (x.2 = v.toNat)) = true → quad s ⟨none, none, c⟩ = some v := fun {c v} h => by
      obtain ⟨x, m, e⟩ := List.any_eq_true.1 h
      rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at e
      obtain ⟨k1, k2⟩ := K x m
      rw [e.1, OneCpu.W_to] at k1 k2
      have a0 : Addr.at ⟨none, none, c⟩ s.st = c := by simp [Addr.at]
      unfold quad
      rw [a0, if_pos k2, k1, e.2, OneCpu.W_to]
    unfold good at g
    split at g
    · obtain rfl := of_decide_eq_true g; rfl
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at g
      obtain ⟨⟨rfl, rfl⟩, g⟩ := g
      show (quad s _).map _ = _
      rw [q g]; rfl
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at g
      obtain ⟨rfl, g⟩ := g
      show (quad s _).map _ = _
      rw [q g]; rfl
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at g
      obtain ⟨rfl, g⟩ := g
      show (quad s _).map _ = _
      rw [q g]; rfl
    · rename_i c t
      rw [Bool.and_eq_true] at g
      obtain ⟨g1, g2⟩ := g
      obtain ⟨x, m, e⟩ := List.any_eq_true.1 g1
      obtain ⟨x', m', e'⟩ := List.any_eq_true.1 g2
      rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at e e'
      obtain ⟨k1, k2⟩ := K x m
      obtain ⟨k3, k4⟩ := K x' m'
      have p2 : W (c.toNat + 2) = c + 2 := by rw [← OneCpu.W_add, OneCpu.W_to]; rfl
      have pa : W x.1 + 1 + 1 + 1 + 1 + 1 + 1 = c := by
        show W x.1 + W 1 + W 1 + W 1 + W 1 + W 1 + W 1 = c
        simp only [OneCpu.W_add]
        rw [show x.1 + 1 + 1 + 1 + 1 + 1 + 1 = c.toNat by omega, OneCpu.W_to]
      rw [e'.1, p2] at k3 k4
      show (tableAt s (Addr.at ⟨none, none, c⟩ s.st)).map _ = _
      rw [show Addr.at ⟨none, none, c⟩ s.st = c by simp [Addr.at], table_of pa k1 e.2 k2 (k3.trans e'.2) k4]; rfl
    · cases g
end Decode
#print axioms Decode.fetch_right
#print axioms Decode.go_same
