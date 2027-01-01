-- SPDX-License-Identifier: LicenseRef-INRIA-CompCert
/-
  The client of the lock server of `GuestGuard.lean`: as there.

  This file depends on code under INRIA's non-commercial license (see ../README.md).
-/
import GuestLocks
import GuardClight
open Evaluate MIR.Cl
open CompCert4Lean CompCert4Lean.Common CompCert4Lean.Common.AST CompCert4Lean.Common.Events
open Prototype (cfg)
open Machine
open MIR.Cl.Lib (exts)
open MIR.Guard
open GuestLib (need fits layout Follows mk Been)
open Guest (asmByX clightByX asmK dataEnd Rt)
open StackBound (cost)
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.deprecated false
namespace GuestGuard

/-! ## A client -/
namespace Member
compiler_hints H := cfg, clightByX Guard.memberT exts mk
def asm : X86.Asm.program := asmByX cfg H Guard.memberT exts mk
stack_table Tb, stackI := need, run cfg H (clightByX Guard.memberT exts mk)
numbers stack : Nat := stackI.toNat
numbers T : List (Nat × List Nat) := layout asm
numbers hi : Nat := dataEnd asm T
numbers text : List Nat := GuestLib.text asm T
theorem checked : KernelRuns.okR (fun p => fits T text hi stack p && StackBound.check (cost Tb) need (stack : Nat) p) (asmK cfg H Guard.memberT exts mk) = true := by kernel_true
def prog : Many.Library.Prog := ⟨text, Rt hi stack, Rt hi stack, Been T hi stack asm⟩
theorem follows : Follows memberP prog := GuestLib.follows_of KernelRuns.sysv GuestLib.conv member_plain (Guard.member_clight (io_isIO _)) (by decide +kernel) checked
namespace Opt
/-- as for the line editor -/
abbrev cfg : Config.CompilerConfig := Guest.Tty.Opt.cfg
compiler_hints H := cfg, clightByX Guard.memberT exts mk
def asm : X86.Asm.program := asmByX cfg H Guard.memberT exts mk
stack_table Tb, stackI := need, run cfg H (clightByX Guard.memberT exts mk)
numbers stack : Nat := stackI.toNat
numbers T : List (Nat × List Nat) := layout asm
numbers hi : Nat := dataEnd asm T
numbers text : List Nat := GuestLib.text asm T
theorem checked : KernelRuns.okR (fun p => fits T text hi stack p && StackBound.check (cost Tb) need (stack : Nat) p) (asmK cfg H Guard.memberT exts mk) = true := by kernel_true
def prog : Many.Library.Prog := ⟨text, Rt hi stack, Rt hi stack, Been T hi stack asm⟩
theorem follows : Follows memberP prog := GuestLib.follows_of Guest.Tty.Opt.sysv GuestLocks.convOpt member_plain (Guard.member_clight (io_isIO _)) (by decide +kernel) checked
end Opt
#eval (stack, hi, T.map fun x => x.2.sum, Opt.stack, Opt.T.map fun x => x.2.sum)
end Member
end GuestGuard
#print axioms GuestGuard.Member.follows
#print axioms GuestGuard.Member.Opt.follows
