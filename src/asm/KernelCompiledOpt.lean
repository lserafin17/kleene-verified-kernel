-- SPDX-License-Identifier: LicenseRef-INRIA-CompCert
/-
  The running kernel as one given assembly program, with CompCert's optimizations switched on (tail
  calls, constant propagation, common subexpressions, dead code), as in most of the tests in QEMU.
  This file depends on code under INRIA's non-commercial license (see ../README.md).

  As `KernelCompiled.lean`; the analyses behind the optimizations are run by Lean's kernel too.
  This takes a few minutes and 5 GB of memory.

  Main theorem: `kernel_opt_compiled`.
-/
import KernelCompiled
open Evaluate MIR.Cl MIR.Cl.KernelMain
open CompCert4Lean CompCert4Lean.Common CompCert4Lean.Common.Errors CompCert4Lean.Backend
open Prototype (optimizedCfg selectionFor inlineCfg)
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace KernelRuns.Opt
compiler_hints H := optimizedCfg, clightBy TrapC.progT (mk fun _ => 0)
-- the first two passes don't depend on the configuration: `L1`, `L2` of KernelCompiled.lean
literal L3 := fun (img : Nat → Nat) => Selection.sel_program optimizedCfg (selectionFor optimizedCfg) (L2 img) at (fun _ => 0) with gv
literal L4 := fun (img : Nat → Nat) => RTLgen.transl_program (L3 img) at (fun _ => 0) with gv
literal L5 := fun (img : Nat → Nat) => Inlining.transf_program inlineCfg (Tailcall.transf_program optimizedCfg (L4 img)) at (fun _ => 0) with gv
literal R1 := fun (img : Nat → Nat) => (.OK (Renumber.transf_program (L5 img)) : res RTL.program) at (fun _ => 0) with gv
pieces C 6 10 := fun img => (fun f => .OK (Constprop.transf_fundef false optimizedCfg (ValueAnalysis.romem_for optimizedCfg (R1 img)) (Constprop.helpers_for (R1 img)) f) : RTL.fundef → res RTL.fundef)
  of R1 at (fun _ => 0) with gv
literal R2 := fun (img : Nat → Nat) => (.OK (Renumber.transf_program (withDefs (R1 img) (C img))) : res RTL.program) at (fun _ => 0) with gv
pieces S 6 10 := fun img => CSE.transf_fundef optimizedCfg (AST.prog_defmap (R2 img)) (ValueAnalysis.romem_for optimizedCfg (R2 img)) of R2 at (fun _ => 0) with gv
literal Q1 := fun (img : Nat → Nat) => (.OK (withDefs (R2 img) (S img)) : res RTL.program) at (fun _ => 0) with gv
pieces D 6 10 := fun img => Deadcode.transf_fundef optimizedCfg (AST.prog_defmap (Q1 img)) (ValueAnalysis.romem_for optimizedCfg (Q1 img)) of Q1 at (fun _ => 0) with gv
literal L6 := fun (img : Nat → Nat) => Unusedglob.transform_program (withDefs (Q1 img) (D img)) at (fun _ => 0) with gv
pieces A 6 10 := fun _ => Allocation.transf_fundef false optimizedCfg H.ra of L6 at (fun _ => 0) with gv
literal L8 := fun (img : Nat → Nat) => Linearize.transf_program false H.en (Tunneling.tunnel_program (withDefs (L6 img) (A img))) at (fun _ => 0) with gv
literal L9 := fun (img : Nat → Nat) => Stacking.transf_program optimizedCfg (CleanupLabels.transf_program (L8 img)) at (fun _ => 0) with gv
theorem last (img : Nat → Nat) : isOK (X86.Asmgen.transf_program (L9 img)) = true := by kernel_true

theorem constprop_eq (img) : Renumber.transf_program (Constprop.transf_program false optimizedCfg (R1 img)) = R2 img := by
  have h : Constprop.transf_program false optimizedCfg (R1 img) = withDefs (R1 img) (C img) := over_total (C.eq img)
  rw [h]; exact Errors.res.OK.inj (R2.eq img)
theorem cse_eq (img) : CSE.transf_program optimizedCfg (Renumber.transf_program (Constprop.transf_program false optimizedCfg (Renumber.transf_program (L5 img)))) = .OK (Q1 img) := by
  rw [show Renumber.transf_program (L5 img) = R1 img from Errors.res.OK.inj (R1.eq img), constprop_eq]
  exact (over_partial (S.eq img)).trans (Q1.eq img)
theorem dead_eq (img) : Deadcode.transf_program optimizedCfg (Q1 img) = .OK (withDefs (Q1 img) (D img)) := over_partial (D.eq img)
theorem alloc_eq (img) : Allocation.transf_program false optimizedCfg H.ra (L6 img) = .OK (withDefs (L6 img) (A img)) := over_partial (A.eq img)

/-- **the kernel in assembly, optimized**, with the image `img` as its first program -/
def kernelAsm (img : Nat → Nat) : X86.Asm.program := asmBy optimizedCfg H TrapC.progT (mk img)
/-- **Compilation succeeds**, for every image, with result `Opt.kernelAsm img`. -/
theorem kernel_opt_compiled (img : Nat → Nat) : CompiledKernel false optimizedCfg (selectionFor optimizedCfg) inlineCfg H.ra H.en img pc (kernelAsm img) := by
  obtain ⟨tp, h⟩ := isOK_iff.1 (last img)
  exact asmBy_of (M := TrapC.progT) (mk := mk img) (clightOf_ok (L0.eq ())) (isOK_iff.2 ⟨tp, run_opt_of rfl rfl rfl rfl rfl (L1.eq img) (L2.eq img) (L3.eq img) (L4.eq img) (L5.eq img)
    (cse_eq img) (dead_eq img) (L6.eq img) (alloc_eq img) (L8.eq img) (L9.eq img) h⟩)
#print axioms kernel_opt_compiled
end KernelRuns.Opt
