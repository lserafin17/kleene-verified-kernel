-- SPDX-License-Identifier: LicenseRef-INRIA-CompCert
/-
  The running kernel (51 functions, compiled by the verified compiler) uses its return addresses for nothing but returning, without and with CompCert's optimizations, for every image of the first program.
  This file depends on code under INRIA's non-commercial license (see ../README.md).

  Main theorems: `kernel_stills`, `kernel_covered` (computed checks: nothing but the two instructions for frames writes to rsp; every instruction is one of those that `Lower.lean` and `PlainCalls.lean` have on numbers, frames have the form of CompCert's, nobody calls the first function, and it doesn't end with a jump),
  `kernel_any` (whatever the places for return addresses show, the kernel does exactly the same on a machine with `stack` bytes of stack, on which frames have to be made and removed in order), `kernel_lively` (it never stops showing something, unless it ends),
  and the same in the namespace `Opt`.
-/
import KernelStack
import PlainWorld
open Evaluate MIR.Cl MIR.Cl.KernelMain MIR.Calls.Paging MIR.Calls.Paging.Process
open CompCert4Lean CompCert4Lean.Common CompCert4Lean.Common.AST CompCert4Lean.Common.Events
open CompCert4Lean.Common.Behaviors (program_behaves not_wrong)
open Prototype (cfg optimizedCfg selectionFor inlineCfg)
open AnyReturn (Any.semantics Fine)
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace KernelRuns
/-- a check on the result of the compiler's last pass -/
def okR (f : X86.Asm.program → Bool) : Errors.res X86.Asm.program → Bool | .OK p => f p | .Error _ => false
theorem okR_ok {f r tp} (h : okR f r = true) (e : r = .OK tp) : f tp = true := by subst e; exact h
variable {img : Nat → Nat} {X : X86.PMem} {U : World} {sh : Foundation.Numbers.Rocq.Coq.Z → Values.val → Values.val}
theorem asm_is (img : Nat → Nat) : X86.Asmgen.transf_program (L9 img) = .OK (kernelAsm img) := by
  obtain ⟨tp, h⟩ := isOK_iff.1 (last img)
  have r := run_of rfl rfl rfl rfl rfl (L1.eq img) (L2.eq img) (L3.eq img) (L4.eq img) (L5.eq img) (L6.eq img) (L7.eq img) (L8.eq img) (L9.eq img) h
  rw [show kernelAsm img = tp from asmBy_eq (mk := mk img) (clightOf_ok (L0.eq ())) r]; exact h
theorem stillsR (img : Nat → Nat) : okR AnyReturn.stills (X86.Asmgen.transf_program (L9 img)) = true := by kernel_true
theorem coveredR (img : Nat → Nat) : okR PlainCalls.covered (X86.Asmgen.transf_program (L9 img)) = true := by kernel_true
/-- nothing but the two instructions for frames writes to rsp -/
theorem kernel_stills (img : Nat → Nat) : AnyReturn.stills (kernelAsm img) = true := okR_ok (stillsR img) (asm_is img)
/-- **every instruction of the kernel is covered** -/
theorem kernel_covered (img : Nat → Nat) : PlainCalls.covered (kernelAsm img) = true := okR_ok (coveredR img) (asm_is img)
/-- **The compiled kernel uses a return address for nothing but returning.**  Whatever the places for return addresses show, it does what it does in CompCert's semantics -/
theorem kernel_any (F : Fine sh) (law : Lawful X img U) (hi : ∀ i, i < 8192 → img i < 2 ^ 64) {beh} :
    program_behaves (Any.semantics cfg (outer U) need sh stack (kernelAsm img)) beh ↔ program_behaves (X86.Asm.semantics cfg (outer U) (kernelAsm img)) beh := by
  obtain ⟨fs, c, t⟩ := kernel_compiled img
  exact AnyReturn.any_iff F t (kernel_fits img) (kernel_stills img) (clight_safe c law hi)
theorem kernel_lively (F : Fine sh) (law : Lawful X img U) (hi : ∀ i, i < 8192 → img i < 2 ^ 64) : PlainWorld.Lively cfg (outer U) need sh 496 (kernelAsm img) := fun beh h => by
  obtain ⟨_, _, ⟨t, _, e, _⟩ | ⟨T, e, _⟩⟩ := kernel_asm (kernel_compiled img) law hi (by decide) ((kernel_any F law hi).1 h)
  · exact .inl ⟨t, _, e⟩
  · exact .inr ⟨T, e⟩

/-! ## The same with CompCert's optimizations -/
namespace Opt
theorem asm_is (img : Nat → Nat) : X86.Asmgen.transf_program (L9 img) = .OK (kernelAsm img) := by
  obtain ⟨tp, h⟩ := isOK_iff.1 (last img)
  have r := run_opt_of rfl rfl rfl rfl rfl (L1.eq img) (L2.eq img) (L3.eq img) (L4.eq img) (L5.eq img) (cse_eq img) (dead_eq img) (L6.eq img) (alloc_eq img) (L8.eq img) (L9.eq img) h
  rw [show kernelAsm img = tp from asmBy_eq (mk := mk img) (clightOf_ok (L0.eq ())) r]; exact h
theorem stillsR (img : Nat → Nat) : okR AnyReturn.stills (X86.Asmgen.transf_program (L9 img)) = true := by kernel_true
theorem coveredR (img : Nat → Nat) : okR PlainCalls.covered (X86.Asmgen.transf_program (L9 img)) = true := by kernel_true
theorem kernel_stills (img : Nat → Nat) : AnyReturn.stills (kernelAsm img) = true := okR_ok (stillsR img) (asm_is img)
theorem kernel_covered (img : Nat → Nat) : PlainCalls.covered (kernelAsm img) = true := okR_ok (coveredR img) (asm_is img)
theorem kernel_any (F : Fine sh) (law : Lawful X img U) (hi : ∀ i, i < 8192 → img i < 2 ^ 64) {beh} :
    program_behaves (Any.semantics optimizedCfg (outer U) need sh stack (kernelAsm img)) beh ↔ program_behaves (X86.Asm.semantics optimizedCfg (outer U) (kernelAsm img)) beh := by
  obtain ⟨fs, c, t⟩ := kernel_opt_compiled img
  exact AnyReturn.any_iff F t (kernel_fits img) (kernel_stills img) (clight_safe c law hi)
theorem kernel_lively (F : Fine sh) (law : Lawful X img U) (hi : ∀ i, i < 8192 → img i < 2 ^ 64) : PlainWorld.Lively optimizedCfg (outer U) need sh 464 (kernelAsm img) := fun beh h => by
  obtain ⟨_, _, ⟨t, _, e, _⟩ | ⟨T, e, _⟩⟩ := kernel_asm (kernel_opt_compiled img) law hi (by decide) ((kernel_any F law hi).1 h)
  · exact .inl ⟨t, _, e⟩
  · exact .inr ⟨T, e⟩
end Opt
end KernelRuns
#print axioms KernelRuns.kernel_any
#print axioms KernelRuns.kernel_covered
#print axioms KernelRuns.Opt.kernel_any
#print axioms KernelRuns.Opt.kernel_covered
