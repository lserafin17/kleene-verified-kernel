-- SPDX-License-Identifier: LicenseRef-INRIA-CompCert
/-
  CompCert's assembly instructions as instructions on numbers.
  This file depends on code under INRIA's non-commercial license (see ../README.md).
-/
import Machine
import CompCert4Lean.X86.Asm
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace Lower
open CompCert4Lean CompCert4Lean.Common CompCert4Lean.Common.AST CompCert4Lean.Common.Globalenvs CompCert4Lean.Common.Memory CompCert4Lean.Common.Values CompCert4Lean.Common.Memtype
open CompCert4Lean.Lib.Integers
open CompCert4Lean.Common.Memdata (memval)
open CompCert4Lean.X86.Asm (instruction addrmode testcond ireg regset)
open CompCert4Lean.Foundation.Numbers.Rocq.Coq (intOfZ zOfInt intOfZ_zOfInt zOfInt_intOfZ posToNat Z)
open Machine

/-! ## Part 1. The translation -/
/-- a number of CompCert's semantics as a bit vector -/
def bv {n : Nat} (x : WordCore.Word n) : BitVec n := .ofFin x.toFin
def reg : ireg → Reg
  | .RAX => 0 | .RBX => 1 | .RCX => 2 | .RDX => 3 | .RSI => 4 | .RDI => 5 | .RBP => 6 | .RSP => 7
  | .R8 => 8 | .R9 => 9 | .R10 => 10 | .R11 => 11 | .R12 => 12 | .R13 => 13 | .R14 => 14 | .R15 => 15
def cond : testcond → Option Cond
  | .Cond_e => some .e | .Cond_ne => some .ne | .Cond_b => some .b | .Cond_be => some .be | .Cond_ae => some .ae | .Cond_a => some .a
  | .Cond_l => some .l | .Cond_le => some .le | .Cond_ge => some .ge | .Cond_g => some .g | .Cond_p => none | .Cond_np => none
/-- the same for the types of CompCert's values -/
def bi (x : int) : BitVec 32 := bv (n := 32) x
def bl (x : int64) : BitVec 64 := bv (n := 64) x
def bvp (o : ptrofs) : BitVec 64 := bv (n := 64) o
/-- `sym` says where the linker has put each global variable and function -/
def addr (sym : ident → Word) : addrmode → Machine.Addr
  | .Addrmode b i c => ⟨b.map reg, i.map fun x => (reg x.1, bl (Int64.repr x.2)), match c with | .inl n => bl (Int64.repr n) | .inr (id, o) => sym id + bvp o⟩
/-- a number as a 64-bit operand; the instruction takes its lower half if it works on 32 bits -/
def imm32 (n : int) : Word := (bi n).setWidth 64
/-- **The instructions of the processor for one of CompCert's.**  `lab` says where labels are.  Not covered are the instructions that make and remove frames, calls and returns, those for
    floating-point numbers, jumps through registers and tables, and the few that CompCert's semantics gives no meaning. -/
def lower (sym : ident → Word) (lab : X86.Asm.label → Option Word) : instruction → Option (List Op)
  | .Pmov_rr d s => some [.mov .q (reg d) (reg s)]
  | .Pmovl_ri d n => some [.imm .l (reg d) (imm32 n)] | .Pmovq_ri d n => some [.imm .q (reg d) (bl n)]
  | .Pmov_rs d id => some [.lea .q (reg d) ⟨none, none, sym id⟩]
  | .Pmovl_rm d a => some [.load .l false (reg d) (addr sym a)] | .Pmovq_rm d a => some [.load .q false (reg d) (addr sym a)]
  | .Pmovl_mr a s => some [.store .l (addr sym a) (reg s)] | .Pmovq_mr a s => some [.store .q (addr sym a) (reg s)]
  | .Pmov_rm_a d a => some [.load .q false (reg d) (addr sym a)] | .Pmov_mr_a a s => some [.store .q (addr sym a) (reg s)]
  | .Pmovb_mr a s => some [.store .b (addr sym a) (reg s)] | .Pmovw_mr a s => some [.store .w (addr sym a) (reg s)]
  | .Pmovzb_rr d s => some [.ext .b false (reg d) (reg s)] | .Pmovzb_rm d a => some [.load .b false (reg d) (addr sym a)]
  | .Pmovsb_rr d s => some [.ext .b true (reg d) (reg s)] | .Pmovsb_rm d a => some [.load .b true (reg d) (addr sym a)]
  | .Pmovzw_rr d s => some [.ext .w false (reg d) (reg s)] | .Pmovzw_rm d a => some [.load .w false (reg d) (addr sym a)]
  | .Pmovsw_rr d s => some [.ext .w true (reg d) (reg s)] | .Pmovsw_rm d a => some [.load .w true (reg d) (addr sym a)]
  | .Pmovzl_rr d s => some [.mov .l (reg d) (reg s)] | .Pmovsl_rr d s => some [.sxd (reg d) (reg s)]
  | .Pmovls_rr _ => some []
  | .Pleal d a => some [.lea .l (reg d) (addr sym a)] | .Pleaq d a => some [.lea .q (reg d) (addr sym a)]
  | .Pnegl d => some [.neg .l (reg d)] | .Pnegq d => some [.neg .q (reg d)]
  | .Paddl_ri d n => some [.bini .add .l (reg d) (imm32 n)] | .Paddq_ri d n => some [.bini .add .q (reg d) (bl n)]
  | .Psubl_rr d s => some [.bin .sub .l (reg d) (reg s)] | .Psubq_rr d s => some [.bin .sub .q (reg d) (reg s)]
  | .Pimull_rr d s => some [.bin .imul .l (reg d) (reg s)] | .Pimulq_rr d s => some [.bin .imul .q (reg d) (reg s)]
  | .Pimull_ri d n => some [.bini .imul .l (reg d) (imm32 n)] | .Pimulq_ri d n => some [.bini .imul .q (reg d) (bl n)]
  | .Pimull_r s => some [.mul .l true (reg s)] | .Pimulq_r s => some [.mul .q true (reg s)]
  | .Pmull_r s => some [.mul .l false (reg s)] | .Pmulq_r s => some [.mul .q false (reg s)]
  | .Pcltd => some [.sxa .l] | .Pcqto => some [.sxa .q]
  | .Pdivl s => some [.div .l false (reg s)] | .Pdivq s => some [.div .q false (reg s)]
  | .Pidivl s => some [.div .l true (reg s)] | .Pidivq s => some [.div .q true (reg s)]
  | .Pandl_rr d s => some [.bin .and .l (reg d) (reg s)] | .Pandq_rr d s => some [.bin .and .q (reg d) (reg s)]
  | .Pandl_ri d n => some [.bini .and .l (reg d) (imm32 n)] | .Pandq_ri d n => some [.bini .and .q (reg d) (bl n)]
  | .Porl_rr d s => some [.bin .or .l (reg d) (reg s)] | .Porq_rr d s => some [.bin .or .q (reg d) (reg s)]
  | .Porl_ri d n => some [.bini .or .l (reg d) (imm32 n)] | .Porq_ri d n => some [.bini .or .q (reg d) (bl n)]
  | .Pxorl_r d => some [.bin .xor .l (reg d) (reg d)] | .Pxorq_r d => some [.bin .xor .q (reg d) (reg d)]
  | .Pxorl_rr d s => some [.bin .xor .l (reg d) (reg s)] | .Pxorq_rr d s => some [.bin .xor .q (reg d) (reg s)]
  | .Pxorl_ri d n => some [.bini .xor .l (reg d) (imm32 n)] | .Pxorq_ri d n => some [.bini .xor .q (reg d) (bl n)]
  | .Pnotl d => some [.not .l (reg d)] | .Pnotq d => some [.not .q (reg d)]
  | .Psall_ri d n => some [.sh .shl .l (reg d) n.val] | .Psalq_ri d n => some [.sh .shl .q (reg d) n.val]
  | .Pshrl_ri d n => some [.sh .shr .l (reg d) n.val] | .Pshrq_ri d n => some [.sh .shr .q (reg d) n.val]
  | .Psarl_ri d n => some [.sh .sar .l (reg d) n.val] | .Psarq_ri d n => some [.sh .sar .q (reg d) n.val]
  | .Prorl_ri d n => some [.sh .ror .l (reg d) n.val] | .Prorq_ri d n => some [.sh .ror .q (reg d) n.val]
  | .Psall_rcl d => some [.shc .shl .l (reg d)] | .Psalq_rcl d => some [.shc .shl .q (reg d)]
  | .Pshrl_rcl d => some [.shc .shr .l (reg d)] | .Pshrq_rcl d => some [.shc .shr .q (reg d)]
  | .Psarl_rcl d => some [.shc .sar .l (reg d)] | .Psarq_rcl d => some [.shc .sar .q (reg d)]
  | .Pcmpl_rr a b => some [.cmp .l (reg a) (reg b)] | .Pcmpq_rr a b => some [.cmp .q (reg a) (reg b)]
  | .Pcmpl_ri a n => some [.cmpi .l (reg a) (imm32 n)] | .Pcmpq_ri a n => some [.cmpi .q (reg a) (bl n)]
  | .Ptestl_rr a b => some [.test .l (reg a) (reg b)] | .Ptestq_rr a b => some [.test .q (reg a) (reg b)]
  | .Ptestl_ri a n => some [.testi .l (reg a) (imm32 n)] | .Ptestq_ri a n => some [.testi .q (reg a) (bl n)]
  | .Pcmov c d s => (cond c).map fun c => [.cmov c (reg d) (reg s)]
  | .Psetcc c d => (cond c).map fun c => [.setb c (reg d), .ext .b false (reg d) (reg d)]
  | .Pjmp_l l => (lab l).map fun t => [.jmp t]
  | .Pjcc c l => (cond c).bind fun c => (lab l).map fun t => [.jcc c t]
  | .Plabel _ => some []
  | _ => none
end Lower
