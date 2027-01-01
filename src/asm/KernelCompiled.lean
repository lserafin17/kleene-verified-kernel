-- SPDX-License-Identifier: LicenseRef-INRIA-CompCert
/-
  The running kernel (processes, system calls, interrupts, scheduler, console; 52 functions) as one
  given assembly program, without the assumption that compilation succeeds.
  This file depends on code under INRIA's non-commercial license (see ../README.md).

  Lean's kernel runs the compiler on it pass by pass (`Stages.lean`), with the image of the first
  program as a variable: the code doesn't depend on it.  The first program starts at 0x400000, as in the
  tests in QEMU (`testing/boot/`), and CompCert's optimizations are off.

  This takes a few minutes and 5 GB of memory.

  Main theorem: `kernel_compiled`.  What follows from it is in `KernelRuns.lean`.
-/
import Stages
import KernelAsm
open Evaluate MIR.Cl MIR.Cl.KernelMain MIR.Calls.Paging MIR.Calls.Paging.Process
open CompCert4Lean CompCert4Lean.Common CompCert4Lean.Backend
open CompCert4Lean.Common.Behaviors (program_behaves)
open Prototype (cfg selectionFor inlineCfg)
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace KernelRuns
/-- where the first program starts -/
def pc : Nat := 0x400000
/-- the whole Clight program, with the image `img` as its first program -/
def mk (img : Nat → Nat) (fs : List Cfrontend.Clight.function) : Cfrontend.Clight.program := progK fs img pc
/-- the kernel's structure, the only global variable, as all passes after the first see it -/
def gv (img : Nat → Nat) : AST.globvar Unit := { gvar_info := (), gvar_init := (kernelV img).gvar_init, gvar_readonly := false, gvar_volatile := false }
compiler_hints H := cfg, clightBy TrapC.progT (mk fun _ => 0)

/-! ## One pass after the other; the results are terms, for any image -/
literal L0 := fun (_ : Unit) => clightOf TrapC.progT at () with fun _ => ()
literal L1 := fun (img : Nat → Nat) => Cfrontend.Cshmgen.transl_program (mk img (L0 ())) at (fun _ => 0) with gv
literal L2 := fun (img : Nat → Nat) => Cfrontend.Cminorgen.transl_program (L1 img) at (fun _ => 0) with gv
literal L3 := fun (img : Nat → Nat) => Selection.sel_program cfg (selectionFor cfg) (L2 img) at (fun _ => 0) with gv
literal L4 := fun (img : Nat → Nat) => RTLgen.transl_program (L3 img) at (fun _ => 0) with gv
literal L5 := fun (img : Nat → Nat) => Inlining.transf_program inlineCfg (L4 img) at (fun _ => 0) with gv
literal L6 := fun (img : Nat → Nat) => Unusedglob.transform_program (Renumber.transf_program (L5 img)) at (fun _ => 0) with gv
-- register allocation, six definitions at a time: at once it needs more than 6 GB of memory
pieces A 6 10 := fun _ => Allocation.transf_fundef false cfg H.ra of L6 at (fun _ => 0) with gv
def L7 (img : Nat → Nat) : LTL.program := withDefs (L6 img) (A img)
theorem L7.eq (img) : Allocation.transf_program false cfg H.ra (L6 img) = .OK (L7 img) := over_partial (A.eq img)
literal L8 := fun (img : Nat → Nat) => Linearize.transf_program false H.en (Tunneling.tunnel_program (L7 img)) at (fun _ => 0) with gv
literal L9 := fun (img : Nat → Nat) => Stacking.transf_program cfg (CleanupLabels.transf_program (L8 img)) at (fun _ => 0) with gv
theorem last (img : Nat → Nat) : isOK (X86.Asmgen.transf_program (L9 img)) = true := by kernel_true

/-! ## The result -/
/-- **the kernel in assembly**, with the image `img` as its first program -/
def kernelAsm (img : Nat → Nat) : X86.Asm.program := asmBy cfg H TrapC.progT (mk img)
/-- **Compilation succeeds**, for every image, with result `kernelAsm img`. -/
theorem kernel_compiled (img : Nat → Nat) : CompiledKernel false cfg (selectionFor cfg) inlineCfg H.ra H.en img pc (kernelAsm img) := by
  obtain ⟨tp, h⟩ := isOK_iff.1 (last img)
  exact asmBy_of (M := TrapC.progT) (mk := mk img) (clightOf_ok (L0.eq ())) (isOK_iff.2 ⟨tp, run_of rfl rfl rfl rfl rfl (L1.eq img) (L2.eq img) (L3.eq img) (L4.eq img) (L5.eq img) (L6.eq img) (L7.eq img) (L8.eq img) (L9.eq img) h⟩)
#print axioms kernel_compiled
end KernelRuns
