-- SPDX-License-Identifier: LicenseRef-INRIA-CompCert
/-
  A bound for the stack of the running kernel (51 functions, compiled by the verified compiler), without and with
  CompCert's optimizations, for every image of the first program.
  This file depends on code under INRIA's non-commercial license (see ../README.md).

  `need` says what the external functions need: `user` 96 bytes, that is the return address and the 88 bytes that `Called` in
  `UserCode.lean` asks for; and 416 for `putc`, `getc` and `rest`, whose machine code isn't verified: as much as doesn't change the bound,
  because the kernel calls them from its main loop.

  Main theorems: `kernel_fits` (the check; the bound is the number `stack`), `kernel_bounded` (on a machine with that many
  bytes of stack the kernel does exactly what it does with an unlimited one), `kernel_small` (so it does what `kernel_runs` says), `kernel_never_exceeds` (at no moment are more in use),
  and the same in the namespace `Opt`.
-/
import StackTable
import KernelCompiledOpt
open Evaluate MIR.Cl MIR.Cl.KernelMain MIR.Calls.Paging MIR.Calls.Paging.Process
open CompCert4Lean CompCert4Lean.Common CompCert4Lean.Common.AST CompCert4Lean.Common.Events
open CompCert4Lean.Common.Behaviors (program_behaves not_wrong)
open Prototype (cfg optimizedCfg selectionFor inlineCfg)
open StackBound (checkR cost Bounded.semantics Uses needs)
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace KernelRuns
/-- **what the kernel's external functions need**, the return address included -/
def need : external_function → Int
  | .EF_external nm _ => if nm = userName then 96 else 416
  | _ => 0
/-- the result of the compiler's last pass is the program that `asmBy` names -/
theorem asmBy_eq {cfg : Config.CompilerConfig} {H : Hints} {M : TModule} {mk : List Cfrontend.Clight.function → Cfrontend.Clight.program} {fs tp} (c : compile halt M = some fs) (r : Evaluate.run cfg H (mk fs) = .OK tp) : asmBy cfg H M mk = tp := by unfold asmBy; rw [c]; dsimp only; rw [r]
variable {img : Nat → Nat} {X : X86.PMem} {U : World}

stack_table T, stack := need, X86.Asmgen.transf_program (L9 fun _ => 0)
theorem kernel_checkR (img : Nat → Nat) : checkR T need stack (X86.Asmgen.transf_program (L9 img)) = true := by kernel_true
/-- **The check**: `stack` bytes are enough for the kernel, whatever the image -/
theorem kernel_fits (img : Nat → Nat) : StackBound.check (cost T) need stack (kernelAsm img) = true := by
  obtain ⟨tp, h⟩ := isOK_iff.1 (last img)
  have r := run_of rfl rfl rfl rfl rfl (L1.eq img) (L2.eq img) (L3.eq img) (L4.eq img) (L5.eq img) (L6.eq img) (L7.eq img) (L8.eq img) (L9.eq img) h
  have e : kernelAsm img = tp := asmBy_eq (mk := mk img) (clightOf_ok (L0.eq ())) r
  rw [e]; exact StackBound.checkR_ok (kernel_checkR img) h
/-- the Clight program never goes wrong -/
theorem clight_safe {fs} (c : compile halt TrapC.progT = some fs) (law : Lawful X img U) (hi : ∀ i, i < 8192 → img i < 2 ^ 64) : ∀ beh, program_behaves (Cfrontend.Clight.semantics2 (outer U) (progK fs img pc)) beh → not_wrong beh := fun beh h => by
  obtain ⟨_, _, ⟨_, _, e, _⟩ | ⟨_, e, _⟩⟩ := kernel_behaves c law hi (by decide) h <;> subst e <;> trivial
/-- **The compiled kernel on a machine with `stack` bytes of stack** does exactly what it does with an unlimited stack.  So `kernel_runs` and all theorems of `KernelAsm.lean` hold for it, and it never runs out of stack. -/
theorem kernel_bounded (law : Lawful X img U) (hi : ∀ i, i < 8192 → img i < 2 ^ 64) {beh} :
    program_behaves (Bounded.semantics cfg (outer U) need stack (kernelAsm img)) beh ↔ program_behaves (X86.Asm.semantics cfg (outer U) (kernelAsm img)) beh := by
  obtain ⟨fs, c, t⟩ := kernel_compiled img
  exact StackBound.bounded_iff t (kernel_fits img) (clight_safe c law hi)
/-- **The kernel on a small stack**: with only `stack` bytes the assembly program has a behaviour, and its every behaviour is a history of the running system, finite and then exit code 0, or infinite, as in `kernel_runs` -/
theorem kernel_small (law : Lawful X img U) (hi : ∀ i, i < 8192 → img i < 2 ^ 64) :
    (∃ beh, program_behaves (Bounded.semantics cfg (outer U) need stack (kernelAsm img)) beh) ∧
    ∀ beh, program_behaves (Bounded.semantics cfg (outer U) need stack (kernelAsm img)) beh → ∃ s0, Trap.Boots 0 X (Trap.image 0 img) pc s0 ∧
      ((∃ t s, beh = .Terminates t (I 0) ∧ Told X img U s0 t s ∧ s.c = 0) ∨ ∃ T, beh = .Reacts T ∧ ∀ n, Sofar X img U s0 ((List.range n).map T)) :=
  ⟨Behaviors.program_behaves_exists _, fun _ h => kernel_asm (kernel_compiled img) law hi (by decide) ((kernel_bounded law hi).1 h)⟩
/-- **At no moment are more than `stack` bytes in use**: after any run from the start, whatever programs do, for any number of system calls and interrupts; and when `user`, `putc`, `getc` or `rest` is called, there is still room for what it needs -/
theorem kernel_never_exceeds (law : Lawful X img U) (hi : ∀ i, i < 8192 → img i < 2 ^ 64) {s0 t s n} (i : X86.Asm.initial_state (kernelAsm img) s0) (h : Uses cfg (outer U) (Globalenvs.Genv.globalenv (kernelAsm img)) s0 t s n) :
    n ≤ stack ∧ ∀ t' s', X86.Asm.step cfg (outer U) (Globalenvs.Genv.globalenv (kernelAsm img)) s t' s' → t' ≠ E0 → n + needs need (Globalenvs.Genv.globalenv (kernelAsm img)) s ≤ stack := by
  obtain ⟨fs, c, t⟩ := kernel_compiled img
  exact StackBound.never_exceeds t (kernel_fits img) (clight_safe c law hi) i h
/-- the bound -/
theorem stack_is : stack = 496 := rfl

/-! ## The same with CompCert's optimizations -/
namespace Opt
stack_table T, stack := need, X86.Asmgen.transf_program (L9 fun _ => 0)
theorem kernel_checkR (img : Nat → Nat) : checkR T need stack (X86.Asmgen.transf_program (L9 img)) = true := by kernel_true
theorem kernel_fits (img : Nat → Nat) : StackBound.check (cost T) need stack (kernelAsm img) = true := by
  obtain ⟨tp, h⟩ := isOK_iff.1 (last img)
  have r := run_opt_of rfl rfl rfl rfl rfl (L1.eq img) (L2.eq img) (L3.eq img) (L4.eq img) (L5.eq img) (cse_eq img) (dead_eq img) (L6.eq img) (alloc_eq img) (L8.eq img) (L9.eq img) h
  have e : kernelAsm img = tp := asmBy_eq (mk := mk img) (clightOf_ok (L0.eq ())) r
  rw [e]; exact StackBound.checkR_ok (kernel_checkR img) h
theorem kernel_bounded (law : Lawful X img U) (hi : ∀ i, i < 8192 → img i < 2 ^ 64) {beh} :
    program_behaves (Bounded.semantics optimizedCfg (outer U) need stack (kernelAsm img)) beh ↔ program_behaves (X86.Asm.semantics optimizedCfg (outer U) (kernelAsm img)) beh := by
  obtain ⟨fs, c, t⟩ := kernel_opt_compiled img
  exact StackBound.bounded_iff t (kernel_fits img) (clight_safe c law hi)
theorem kernel_small (law : Lawful X img U) (hi : ∀ i, i < 8192 → img i < 2 ^ 64) :
    (∃ beh, program_behaves (Bounded.semantics optimizedCfg (outer U) need stack (kernelAsm img)) beh) ∧
    ∀ beh, program_behaves (Bounded.semantics optimizedCfg (outer U) need stack (kernelAsm img)) beh → ∃ s0, Trap.Boots 0 X (Trap.image 0 img) pc s0 ∧
      ((∃ t s, beh = .Terminates t (I 0) ∧ Told X img U s0 t s ∧ s.c = 0) ∨ ∃ T, beh = .Reacts T ∧ ∀ n, Sofar X img U s0 ((List.range n).map T)) :=
  ⟨Behaviors.program_behaves_exists _, fun _ h => kernel_asm (kernel_opt_compiled img) law hi (by decide) ((kernel_bounded law hi).1 h)⟩
theorem kernel_never_exceeds (law : Lawful X img U) (hi : ∀ i, i < 8192 → img i < 2 ^ 64) {s0 t s n} (i : X86.Asm.initial_state (kernelAsm img) s0) (h : Uses optimizedCfg (outer U) (Globalenvs.Genv.globalenv (kernelAsm img)) s0 t s n) :
    n ≤ stack ∧ ∀ t' s', X86.Asm.step optimizedCfg (outer U) (Globalenvs.Genv.globalenv (kernelAsm img)) s t' s' → t' ≠ E0 → n + needs need (Globalenvs.Genv.globalenv (kernelAsm img)) s ≤ stack := by
  obtain ⟨fs, c, t⟩ := kernel_opt_compiled img
  exact StackBound.never_exceeds t (kernel_fits img) (clight_safe c law hi) i h
theorem stack_is : stack = 464 := rfl
end Opt
#print axioms kernel_fits
#print axioms kernel_bounded
#print axioms kernel_small
#print axioms kernel_never_exceeds
#print axioms Opt.kernel_fits
#print axioms Opt.kernel_bounded
#print axioms Opt.kernel_small
#print axioms Opt.kernel_never_exceeds
end KernelRuns
