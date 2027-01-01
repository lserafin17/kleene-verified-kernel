-- SPDX-License-Identifier: LicenseRef-INRIA-CompCert
/-
  The check of a compiled program for the kernel (`fits` in `GuestLib.lean`), pass by pass.

  Lean's kernel keeps what it has computed until a theorem is finished.  So when it runs the whole compiler and the check in one theorem, as in `GuestGuard.lean`, a program with 1,300 bytes of code needs more memory than a machine with 8 GB has.
  Here each pass of the compiler is a theorem of its own, as for the kernel in `KernelCompiled.lean` (`literal` and `pieces` in `Stages.lean`), register allocation is one for each function, and the check comes last, on the result of the last pass but one.  For `scribe` the passes need 1.9 GB then, and the check, most of which is decoding the bytes, 5.6 GB; for bigger programs that could be cut into pieces, too.
  `guest_stages cfg, M, mk` does all that for the module `M`, in a namespace of its own, where `cfg` and `H` are the configuration and the hints, and proves `staged`: whatever check a program passes that comes out of the last pass, it passes as the result of the whole compiler.  The number is that of the definitions, external functions included.

  Main theorem: `okR_staged`, `okR_staged_opt`; the commands `guest_stages`, `guest_stages_opt`.
  This file depends on code under INRIA's non-commercial license (see ../README.md).
-/
import Guest
import Stages
open Evaluate MIR.Cl
open CompCert4Lean CompCert4Lean.Common CompCert4Lean.Common.Errors CompCert4Lean.Backend
open Guest (asmK)
set_option autoImplicit false
set_option linter.unusedVariables false
namespace GuestStages
/-- the translation to Clight, with a result that `literal` accepts -/
def clightOfX (M : TModule) (X : List Ext) : res (List Cfrontend.Clight.function) := match compileX halt M X with | some fs => .OK fs | none => .Error []
theorem clightOfX_ok {M : TModule} {X : List Ext} {fs} (h : clightOfX M X = .OK fs) : compileX halt M X = some fs := by
  unfold clightOfX at h; cases c : compileX halt M X <;> rw [c] at h <;> cases h; rfl
/-- **If the compiler comes to what the last pass makes of `p9`**, then a check of that is one of the compiler's result -/
theorem okR_staged {cfg : Config.CompilerConfig} {H : Hints} {M : TModule} {X : List Ext} {mk : List Cfrontend.Clight.function → Cfrontend.Clight.program} {fs} {p9 : Mach.program} {f : X86.Asm.program → Bool}
    (c : clightOfX M X = .OK fs) (r : ∀ {tp}, X86.Asmgen.transf_program p9 = .OK tp → run cfg H (mk fs) = .OK tp) (h : KernelRuns.okR f (X86.Asmgen.transf_program p9) = true) : KernelRuns.okR f (asmK cfg H M X mk) = true := by
  unfold asmK; rw [clightOfX_ok c]; dsimp only; rw [← run_eq]
  cases e : X86.Asmgen.transf_program p9 with
  | Error m => rw [e] at h; cases h
  | OK tp => rw [r e]; rw [e] at h; exact h
/-- **The compiler as a sequence of passes**, with all optimizations but that of calls at the end of a function, as `run_opt_of` in `Stages.lean` with that one -/
theorem run_opt_of' {cfg : Config.CompilerConfig} {H : Hints} {p : Cfrontend.Clight.program} {p1 p2 p3 p4 p5 p6 p7 p8 p9 q1 q2 tp}
    (o1 : Driver.Compopts.optim_tailcalls cfg = false) (o2 : Driver.Compopts.optim_constprop cfg = true) (o3 : Driver.Compopts.optim_CSE cfg = true)
    (o4 : Driver.Compopts.optim_redundancy cfg = true) (o5 : Driver.Compopts.debug cfg = false)
    (h1 : Cfrontend.Cshmgen.transl_program p = .OK p1) (h2 : Cfrontend.Cminorgen.transl_program p1 = .OK p2)
    (h3 : Selection.sel_program cfg (Prototype.selectionFor cfg) p2 = .OK p3) (h4 : RTLgen.transl_program p3 = .OK p4)
    (h5 : Inlining.transf_program Prototype.inlineCfg p4 = .OK p5)
    (k1 : CSE.transf_program cfg (Renumber.transf_program (Constprop.transf_program false cfg (Renumber.transf_program p5))) = .OK q1)
    (k2 : Deadcode.transf_program cfg q1 = .OK q2) (h6 : Unusedglob.transform_program q2 = .OK p6)
    (h7 : Allocation.transf_program false cfg H.ra p6 = .OK p7) (h8 : Linearize.transf_program false H.en (Tunneling.tunnel_program p7) = .OK p8)
    (h9 : Stacking.transf_program cfg (CleanupLabels.transf_program p8) = .OK p9) (h10 : X86.Asmgen.transf_program p9 = .OK tp) : run cfg H p = .OK tp := by
  unfold run Driver.Compiler.transf_clight2_program Driver.Compiler.transf_cminor_program Driver.Compiler.transf_rtl_program
  simp only [Driver.Compiler.apply_partial, Driver.Compiler.apply_total, Driver.Compiler.partial_if, Driver.Compiler.total_if, Driver.Compiler.time, Driver.Compiler.print,
    o1, o2, o3, o4, o5, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, k1, k2, Bool.false_eq_true, ite_true, ite_false]
set_option hygiene false in
/-- **All passes but the last one** for the module `M`, in the current namespace, where `H` are the hints for `cfg`; `k`: the number of definitions that the program has then.  Then `staged` -/
macro "guest_stages " c:term ", " M:term ", " mk:term ", " k:num : command => `(
  literal L0 := fun (_ : Unit) => GuestStages.clightOfX $M MIR.Cl.Lib.exts at () with fun _ => ()
  literal L1 := fun (_ : Unit) => Cfrontend.Cshmgen.transl_program ($mk (L0 ())) at () with fun _ => ()
  literal L2 := fun (_ : Unit) => Cfrontend.Cminorgen.transl_program (L1 ()) at () with fun _ => ()
  literal L3 := fun (_ : Unit) => Backend.Selection.sel_program $c (Prototype.selectionFor $c) (L2 ()) at () with fun _ => ()
  literal L4 := fun (_ : Unit) => Backend.RTLgen.transl_program (L3 ()) at () with fun _ => ()
  literal L5 := fun (_ : Unit) => Backend.Inlining.transf_program Prototype.inlineCfg (L4 ()) at () with fun _ => ()
  literal L6 := fun (_ : Unit) => Backend.Unusedglob.transform_program (Backend.Renumber.transf_program (L5 ())) at () with fun _ => ()
  pieces A 1 $k := fun _ => Backend.Allocation.transf_fundef false $c H.ra of L6 at () with fun _ => ()
  def L7 (_ : Unit) : Backend.LTL.program := withDefs (L6 ()) (A ())
  theorem L7.eq : Backend.Allocation.transf_program false $c H.ra (L6 ()) = .OK (L7 ()) := over_partial (A.eq ())
  literal L8 := fun (_ : Unit) => Backend.Linearize.transf_program false H.en (Backend.Tunneling.tunnel_program (L7 ())) at () with fun _ => ()
  literal L9 := fun (_ : Unit) => Backend.Stacking.transf_program $c (Backend.CleanupLabels.transf_program (L8 ())) at () with fun _ => ()
  theorem staged {f : X86.Asm.program → Bool} (h : KernelRuns.okR f (X86.Asmgen.transf_program (L9 ())) = true) : KernelRuns.okR f (Guest.asmK $c H $M MIR.Cl.Lib.exts $mk) = true :=
    GuestStages.okR_staged (L0.eq ()) (run_of rfl rfl rfl rfl rfl (L1.eq ()) (L2.eq ()) (L3.eq ()) (L4.eq ()) (L5.eq ()) (L6.eq ()) L7.eq (L8.eq ()) (L9.eq ())) h)
set_option hygiene false in
/-- ... and with optimizations -/
macro "guest_stages_opt " c:term ", " M:term ", " mk:term ", " k:num : command => `(
  literal L0 := fun (_ : Unit) => GuestStages.clightOfX $M MIR.Cl.Lib.exts at () with fun _ => ()
  literal L1 := fun (_ : Unit) => Cfrontend.Cshmgen.transl_program ($mk (L0 ())) at () with fun _ => ()
  literal L2 := fun (_ : Unit) => Cfrontend.Cminorgen.transl_program (L1 ()) at () with fun _ => ()
  literal L3 := fun (_ : Unit) => Backend.Selection.sel_program $c (Prototype.selectionFor $c) (L2 ()) at () with fun _ => ()
  literal L4 := fun (_ : Unit) => Backend.RTLgen.transl_program (L3 ()) at () with fun _ => ()
  literal L5 := fun (_ : Unit) => Backend.Inlining.transf_program Prototype.inlineCfg (L4 ()) at () with fun _ => ()
  literal K1 := fun (_ : Unit) => Backend.CSE.transf_program $c (Backend.Renumber.transf_program (Backend.Constprop.transf_program false $c (Backend.Renumber.transf_program (L5 ())))) at () with fun _ => ()
  literal K2 := fun (_ : Unit) => Backend.Deadcode.transf_program $c (K1 ()) at () with fun _ => ()
  literal L6 := fun (_ : Unit) => Backend.Unusedglob.transform_program (K2 ()) at () with fun _ => ()
  pieces A 1 $k := fun _ => Backend.Allocation.transf_fundef false $c H.ra of L6 at () with fun _ => ()
  def L7 (_ : Unit) : Backend.LTL.program := withDefs (L6 ()) (A ())
  theorem L7.eq : Backend.Allocation.transf_program false $c H.ra (L6 ()) = .OK (L7 ()) := over_partial (A.eq ())
  literal L8 := fun (_ : Unit) => Backend.Linearize.transf_program false H.en (Backend.Tunneling.tunnel_program (L7 ())) at () with fun _ => ()
  literal L9 := fun (_ : Unit) => Backend.Stacking.transf_program $c (Backend.CleanupLabels.transf_program (L8 ())) at () with fun _ => ()
  theorem staged {f : X86.Asm.program → Bool} (h : KernelRuns.okR f (X86.Asmgen.transf_program (L9 ())) = true) : KernelRuns.okR f (Guest.asmK $c H $M MIR.Cl.Lib.exts $mk) = true :=
    GuestStages.okR_staged (L0.eq ()) (GuestStages.run_opt_of' rfl rfl rfl rfl rfl (L1.eq ()) (L2.eq ()) (L3.eq ()) (L4.eq ()) (L5.eq ()) (K1.eq ()) (K2.eq ()) (L6.eq ()) L7.eq (L8.eq ()) (L9.eq ())) h)
#print axioms okR_staged
#print axioms run_opt_of'
end GuestStages
