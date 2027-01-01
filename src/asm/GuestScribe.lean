-- SPDX-License-Identifier: LicenseRef-INRIA-CompCert
/-
  The program that uses the store of `GuestStore.lean` (`scribe` in `Store.lean`): as there, but pass by pass (`GuestStages.lean`): at once it needs more than 6 GB of memory.

  This file depends on code under INRIA's non-commercial license (see ../README.md).
-/
import GuestLocks
import GuestStages
import StoreClight
open Evaluate MIR.Cl
open CompCert4Lean CompCert4Lean.Common CompCert4Lean.Common.AST CompCert4Lean.Common.Events
open Prototype (cfg)
open Machine
open MIR.Cl.Lib (exts)
open MIR.Store
open GuestLib (need fits layout Follows mk Been)
open Guest (asmByX clightByX asmK dataEnd Rt)
open StackBound (cost)
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.deprecated false
namespace GuestStore

/-! ## A client of the store -/
namespace Scribe
compiler_hints H := cfg, clightByX Store.scribeT exts mk
def asm : X86.Asm.program := asmByX cfg H Store.scribeT exts mk
stack_table Tb, stackI := need, run cfg H (clightByX Store.scribeT exts mk)
numbers stack : Nat := stackI.toNat
numbers T : List (Nat × List Nat) := layout asm
numbers hi : Nat := dataEnd asm T
numbers text : List Nat := GuestLib.text asm T
guest_stages cfg, Store.scribeT, mk, 8
theorem checked : KernelRuns.okR (fun p => fits T text hi stack p && StackBound.check (cost Tb) need (stack : Nat) p) (asmK cfg H Store.scribeT exts mk) = true := staged (by kernel_true)
def prog : Many.Library.Prog := ⟨text, Rt hi stack, Rt hi stack, Been T hi stack asm⟩
theorem follows : Follows scribeP prog := GuestLib.follows_of KernelRuns.sysv GuestLib.conv scribe_plain (Store.scribe_clight (io_isIO _)) (by decide +kernel) checked
namespace Opt
/-- as for the line editor -/
abbrev cfg : Config.CompilerConfig := Guest.Tty.Opt.cfg
compiler_hints H := cfg, clightByX Store.scribeT exts mk
def asm : X86.Asm.program := asmByX cfg H Store.scribeT exts mk
stack_table Tb, stackI := need, run cfg H (clightByX Store.scribeT exts mk)
numbers stack : Nat := stackI.toNat
numbers T : List (Nat × List Nat) := layout asm
numbers hi : Nat := dataEnd asm T
numbers text : List Nat := GuestLib.text asm T
guest_stages_opt cfg, Store.scribeT, mk, 8
theorem checked : KernelRuns.okR (fun p => fits T text hi stack p && StackBound.check (cost Tb) need (stack : Nat) p) (asmK cfg H Store.scribeT exts mk) = true := staged (by kernel_true)
def prog : Many.Library.Prog := ⟨text, Rt hi stack, Rt hi stack, Been T hi stack asm⟩
theorem follows : Follows scribeP prog := GuestLib.follows_of Guest.Tty.Opt.sysv GuestLocks.convOpt scribe_plain (Store.scribe_clight (io_isIO _)) (by decide +kernel) checked
end Opt
#eval (stack, hi, T.map fun x => x.2.sum, Opt.stack, Opt.T.map fun x => x.2.sum)
end Scribe
end GuestStore
#print axioms GuestStore.Scribe.follows
#print axioms GuestStore.Scribe.Opt.follows
