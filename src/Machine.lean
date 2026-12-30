-- SPDX-License-Identifier: Apache-2.0
/-
  Instructions of an x86-64 processor on numbers: 16 registers of 64 bits, four flags, and a memory of bytes with 64-bit addresses.

  Nothing here knows about Rust, Clight or CompCert.  Covered are the instructions that a compiler makes for programs with integers and pointers: moves, loads and stores, arithmetic
  with 32 and 64 bits, comparisons, jumps, calls and returns.  `asm/LowerSound.lean` and `asm/LowerFrames.lean` prove that CompCert's assembly semantics is right about this model, and `testing/insn/` compares it with a
  real processor, instruction by instruction.

  Where the manual leaves flags undefined, or where nobody needs them, the model says nothing: `Env.any` is what the processor leaves there, and it can be anything.  What isn't modelled at all, such as an
  access that the page tables forbid (`Env.rd`, `Env.wr`) or a division whose result doesn't fit, has no result (`none`).

  Conventions: `exec E nxt o s` is the state after the instruction `o`, and the address where the processor goes on; `nxt` is the address behind `o`.
-/
namespace Machine
abbrev Word := BitVec 64
/-- the registers, in the order of `Entry.lean`: rax, rbx, rcx, rdx, rsi, rdi, rbp, rsp, r8, ..., r15 -/
abbrev Reg := Fin 16
abbrev rax : Reg := 0
abbrev rcx : Reg := 2
abbrev rdx : Reg := 3
abbrev rsp : Reg := 7
structure Flags where
  zf : Bool
  cf : Bool
  sf : Bool
  of : Bool
  deriving DecidableEq, Repr
structure St where
  g : Reg → Word
  fl : Flags
  mem : Word → BitVec 8
/-- what an instruction depends on besides the state: which bytes may be read and written, and what the processor leaves in the flags where this model doesn't say it -/
structure Env where
  rd : Word → Bool
  wr : Word → Bool
  any : Flags

/-! ## Memory: the lowest byte first -/
/-- the `n` bytes at `a`, as a number -/
def rdN (m : Word → BitVec 8) : Nat → Word → Nat
  | 0, _ => 0
  | n + 1, a => (m a).toNat + 256 * rdN m n (a + 1)
/-- the memory after the `n` lowest bytes of `v` have been written at `a` -/
def wrN (m : Word → BitVec 8) (n : Nat) (a : Word) (v : Nat) : Word → BitVec 8 := fun x => if (x - a).toNat < n then BitVec.ofNat 8 (v / 256 ^ (x - a).toNat) else m x
/-- all `n` bytes at `a` have the right `p` -/
def may (p : Word → Bool) : Nat → Word → Bool
  | 0, _ => true
  | n + 1, a => p a && may p n (a + 1)

/-! ## Instructions -/
/-- 32 or 64 bits -/
inductive Width | l | q
  deriving DecidableEq, Repr
abbrev Width.bits : Width → Nat | .l => 32 | .q => 64
/-- `base + index * scale + disp` -/
structure Addr where
  base : Option Reg
  index : Option (Reg × Word)
  disp : Word
  deriving Repr
inductive Bin | add | sub | and | or | xor | imul
  deriving DecidableEq, Repr
inductive Sh | shl | shr | sar | ror
  deriving DecidableEq, Repr
/-- the size of what is loaded or stored, in bytes -/
inductive Size | b | w | l | q
  deriving DecidableEq, Repr
abbrev Size.bytes : Size → Nat | .b => 1 | .w => 2 | .l => 4 | .q => 8
/-- equal, not equal; below, below or equal, above or equal, above (without sign); less, less or equal, greater or equal, greater (with sign) -/
inductive Cond | e | ne | b | be | ae | a | l | le | ge | g
  deriving DecidableEq, Repr
inductive Op
  | mov (w : Width) (d s : Reg)
  | imm (w : Width) (d : Reg) (n : Word)
  | lea (w : Width) (d : Reg) (a : Addr)
  /-- `sx`: extended to 32 bits with the sign (movsb, movsw), else with zeros -/
  | load (z : Size) (sx : Bool) (d : Reg) (a : Addr)
  | store (z : Size) (a : Addr) (s : Reg)
  /-- the low 8 or 16 bits of `s`, extended to 32 -/
  | ext (z : Size) (sx : Bool) (d s : Reg)
  /-- movslq -/
  | sxd (d s : Reg)
  | neg (w : Width) (d : Reg)
  | not (w : Width) (d : Reg)
  | bin (o : Bin) (w : Width) (d s : Reg)
  | bini (o : Bin) (w : Width) (d : Reg) (n : Word)
  | sh (o : Sh) (w : Width) (d : Reg) (n : Nat)
  /-- by the number in cl -/
  | shc (o : Sh) (w : Width) (d : Reg)
  /-- rdx:rax := rax * s -/
  | mul (w : Width) (sg : Bool) (s : Reg)
  /-- the sign of rax into rdx (cltd, cqto) -/
  | sxa (w : Width)
  /-- rdx:rax by s, the quotient into rax, the remainder into rdx -/
  | div (w : Width) (sg : Bool) (s : Reg)
  | cmp (w : Width) (a b : Reg)
  | cmpi (w : Width) (a : Reg) (n : Word)
  | test (w : Width) (a b : Reg)
  | testi (w : Width) (a : Reg) (n : Word)
  | cmov (c : Cond) (d s : Reg)
  /-- the lowest byte of `d` becomes 0 or 1 -/
  | setb (c : Cond) (d : Reg)
  | nop
  | jmp (t : Word)
  | jcc (c : Cond) (t : Word)
  | call (t : Word)
  | ret
  | push (s : Reg)
  | pushi (n : Word)
  /-- the 8 bytes at an address, which is worked out with rsp as it is before -/
  | pushm (a : Addr)
  | pop (d : Reg)
  /-- to an address that is worked out with rsp as it is afterwards -/
  | popm (a : Addr)
  deriving Repr

/-! ## What they do -/
def Cond.holds : Cond → Flags → Bool
  | .e, f => f.zf | .ne, f => !f.zf
  | .b, f => f.cf | .be, f => f.cf || f.zf | .ae, f => !f.cf | .a, f => !(f.cf || f.zf)
  | .l, f => f.sf != f.of | .le, f => f.sf != f.of || f.zf | .ge, f => f.sf == f.of | .g, f => f.sf == f.of && !f.zf
def Bin.on {n : Nat} : Bin → BitVec n → BitVec n → BitVec n
  | .add, x, y => x + y | .sub, x, y => x - y | .and, x, y => x &&& y | .or, x, y => x ||| y | .xor, x, y => x ^^^ y | .imul, x, y => x * y
/-- the processor uses the lowest 5 or 6 bits of the number of places -/
def Sh.on {n : Nat} (o : Sh) (x : BitVec n) (k : Nat) : BitVec n := match o with
  | .shl => x <<< (k % n) | .shr => x >>> (k % n) | .sar => x.sshiftRight (k % n) | .ror => x.rotateRight (k % n)
/-- the flags after `x - y` -/
def subFlags {n : Nat} (x y : BitVec n) : Flags where
  zf := x == y
  cf := x.ult y
  sf := (x - y).msb
  of := decide (x.toInt - y.toInt < -2 ^ (n - 1) ∨ 2 ^ (n - 1) ≤ x.toInt - y.toInt)
/-- the flags after `x & y` -/
def andFlags {n : Nat} (x y : BitVec n) : Flags := ⟨x &&& y == 0#n, false, (x &&& y).msb, false⟩
/-- the two halves of the product, the upper one first -/
def mulOn {n : Nat} (sg : Bool) (x y : BitVec n) : BitVec n × BitVec n :=
  if sg then (BitVec.ofInt n (x.toInt * y.toInt / 2 ^ n), BitVec.ofInt n (x.toInt * y.toInt)) else (BitVec.ofNat n (x.toNat * y.toNat / 2 ^ n), BitVec.ofNat n (x.toNat * y.toNat))
/-- quotient and remainder of `hi:lo` by `d`; the processor raises an exception if `d` is 0 or the quotient doesn't fit -/
def divOn {n : Nat} (sg : Bool) (hi lo d : BitVec n) : Option (BitVec n × BitVec n) :=
  if d = 0#n then none
  else if sg then
    let a := hi.toInt * 2 ^ n + lo.toNat
    if -2 ^ (n - 1) ≤ a.tdiv d.toInt ∧ a.tdiv d.toInt < 2 ^ (n - 1) then some (BitVec.ofInt n (a.tdiv d.toInt), BitVec.ofInt n (a.tmod d.toInt)) else none
  else
    let a := hi.toNat * 2 ^ n + lo.toNat
    if a / d.toNat < 2 ^ n then some (BitVec.ofNat n (a / d.toNat), BitVec.ofNat n (a % d.toNat)) else none
/-- the lowest `n` bits of a register -/
def St.get (s : St) (n : Nat) (r : Reg) : BitVec n := (s.g r).setWidth n
/-- a result of `n` bits goes into a register; the rest of it becomes 0 -/
def St.put {n : Nat} (s : St) (r : Reg) (v : BitVec n) : St := { s with g := fun q => if q = r then v.setWidth 64 else s.g q }
def Addr.at (a : Addr) (s : St) : Word := (a.base.elim 0 s.g) + ((a.index.elim 0 fun x => s.g x.1 * x.2) + a.disp)
/-- a number of `n` bits as the processor extends it when it loads: to 32 bits, with the sign or without, and to 64 with zeros -/
def extend (sx : Bool) {n : Nat} (v : BitVec n) : Word := if sx then (v.signExtend 32).setWidth 64 else v.setWidth 64
/-- **One instruction**: the state after it, and the address where the processor goes on -/
def exec (E : Env) (nxt : Word) (o : Op) (s : St) : Option (St × Word) :=
  let to (s : St) : Option (St × Word) := some (s, nxt)
  let push (v : Nat) : Option (St × Word) := if may E.wr 8 (s.g rsp - 8) then some ({ s.put rsp (s.g rsp - 8) with mem := wrN s.mem 8 (s.g rsp - 8) v }, nxt) else none
  let un (s : St) : Option (St × Word) := some ({ s with fl := E.any }, nxt)
  match o with
  | .mov w d r => to (s.put d (s.get w.bits r))
  | .imm w d n => to (s.put d (n.setWidth w.bits))
  | .lea w d a => to (s.put d ((a.at s).setWidth w.bits))
  | .load z sx d a => if may E.rd z.bytes (a.at s) then to (s.put d (extend sx (BitVec.ofNat (8 * z.bytes) (rdN s.mem z.bytes (a.at s))))) else none
  | .store z a r => if may E.wr z.bytes (a.at s) then to { s with mem := wrN s.mem z.bytes (a.at s) (s.g r).toNat } else none
  | .ext z sx d r => to (s.put d (extend sx (s.get (8 * z.bytes) r)))
  | .sxd d r => to (s.put d ((s.get 32 r).signExtend 64))
  | .neg w d => un (s.put d (-s.get w.bits d))
  | .not w d => to (s.put d (~~~s.get w.bits d))
  | .bin o w d r => un (s.put d (o.on (s.get w.bits d) (s.get w.bits r)))
  | .bini o w d n => un (s.put d (o.on (s.get w.bits d) (n.setWidth w.bits)))
  | .sh o w d n => un (s.put d (o.on (s.get w.bits d) n))
  | .shc o w d => un (s.put d (o.on (s.get w.bits d) (s.get 8 rcx).toNat))
  | .mul w sg r => let p := mulOn sg (s.get w.bits rax) (s.get w.bits r); un ((s.put rdx p.1).put rax p.2)
  | .sxa w => to (s.put rdx ((s.get w.bits rax).sshiftRight (w.bits - 1)))
  | .div w sg r => match divOn sg (s.get w.bits rdx) (s.get w.bits rax) (s.get w.bits r) with
    | some p => un ((s.put rdx p.2).put rax p.1)
    | none => none
  | .cmp w a b => to { s with fl := subFlags (s.get w.bits a) (s.get w.bits b) }
  | .cmpi w a n => to { s with fl := subFlags (s.get w.bits a) (n.setWidth w.bits) }
  | .test w a b => to { s with fl := andFlags (s.get w.bits a) (s.get w.bits b) }
  | .testi w a n => to { s with fl := andFlags (s.get w.bits a) (n.setWidth w.bits) }
  | .cmov c d r => to (if c.holds s.fl then s.put d (s.g r) else s)
  | .setb c d => to (s.put d (s.g d &&& ~~~255#64 ||| if c.holds s.fl then 1#64 else 0#64))
  | .nop => to s
  | .jmp t => some (s, t)
  | .jcc c t => some (s, if c.holds s.fl then t else nxt)
  | .call t => if may E.wr 8 (s.g rsp - 8) then some ({ s.put rsp (s.g rsp - 8) with mem := wrN s.mem 8 (s.g rsp - 8) nxt.toNat }, t) else none
  | .ret => if may E.rd 8 (s.g rsp) then some (s.put rsp (s.g rsp + 8), BitVec.ofNat 64 (rdN s.mem 8 (s.g rsp))) else none
  | .push r => push (s.g r).toNat
  | .pushi n => push n.toNat
  | .pushm a => if may E.rd 8 (a.at s) then push (rdN s.mem 8 (a.at s)) else none
  | .pop d => if may E.rd 8 (s.g rsp) then to ((s.put rsp (s.g rsp + 8)).put d (BitVec.ofNat 64 (rdN s.mem 8 (s.g rsp)))) else none
  | .popm a =>
    let s' := s.put rsp (s.g rsp + 8)
    if may E.rd 8 (s.g rsp) ∧ may E.wr 8 (a.at s') then to { s' with mem := wrN s.mem 8 (a.at s') (rdN s.mem 8 (s.g rsp)) } else none

/-! ## Programs: `code a` is the instruction at the address `a`, and the address behind it -/
abbrev Code := Word → Option (Op × Word)
/-- a step, whatever the processor leaves in the flags where the model doesn't say it -/
inductive Step (rd wr : Word → Bool) (code : Code) : St × Word → St × Word → Prop
  | go {s ip o nxt any s'} : code ip = some (o, nxt) → exec ⟨rd, wr, any⟩ nxt o s = some s' → Step rd wr code (s, ip) s'
inductive Steps (rd wr : Word → Bool) (code : Code) : St × Word → St × Word → Prop
  | nil {x} : Steps rd wr code x x
  | cons {x y z} : Step rd wr code x y → Steps rd wr code y z → Steps rd wr code x z
theorem Steps.trans {rd wr code x y z} (h : Steps rd wr code x y) (g : Steps rd wr code y z) : Steps rd wr code x z := by
  induction h with
  | nil => exact g
  | cons a _ ih => exact .cons a (ih g)
/-- the instructions `os` lie from `a` to `b` -/
def At (code : Code) : Word → List Op → Word → Prop
  | a, [], b => a = b
  | a, o :: os, b => ∃ n, code a = some (o, n) ∧ At code n os b
end Machine
