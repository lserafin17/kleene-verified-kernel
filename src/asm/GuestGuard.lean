-- SPDX-License-Identifier: LicenseRef-INRIA-CompCert
/-
  The lock server that goes by who has sent a message (`Guard.lean`), a Rust program, verified with the logic of this project and compiled by the verified compiler, without and with optimizations, with the library of `Library.lean` around it.

  Lean's kernel has run the compiler and decoded the bytes (`checked`).  That takes half a minute and up to 6 GB of memory for each, so the client is in a file of its own, `GuestMember.lean`.  What both do in one image, among others, is in `GuestAmong.lean`.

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

/-! ## The lock server -/
namespace Server
compiler_hints H := cfg, clightByX Guard.guardT exts mk
def asm : X86.Asm.program := asmByX cfg H Guard.guardT exts mk
stack_table Tb, stackI := need, run cfg H (clightByX Guard.guardT exts mk)
numbers stack : Nat := stackI.toNat
numbers T : List (Nat × List Nat) := layout asm
numbers hi : Nat := dataEnd asm T
numbers text : List Nat := GuestLib.text asm T
theorem checked : KernelRuns.okR (fun p => fits T text hi stack p && StackBound.check (cost Tb) need (stack : Nat) p) (asmK cfg H Guard.guardT exts mk) = true := by kernel_true
def prog : Many.Library.Prog := ⟨text, Rt hi stack, Rt hi stack, Been T hi stack asm⟩
theorem follows : Follows guardP prog := GuestLib.follows_of KernelRuns.sysv GuestLib.conv guard_plain (Guard.guard_clight (io_isIO _)) (by decide +kernel) checked
namespace Opt
/-- as for the line editor -/
abbrev cfg : Config.CompilerConfig := Guest.Tty.Opt.cfg
compiler_hints H := cfg, clightByX Guard.guardT exts mk
def asm : X86.Asm.program := asmByX cfg H Guard.guardT exts mk
stack_table Tb, stackI := need, run cfg H (clightByX Guard.guardT exts mk)
numbers stack : Nat := stackI.toNat
numbers T : List (Nat × List Nat) := layout asm
numbers hi : Nat := dataEnd asm T
numbers text : List Nat := GuestLib.text asm T
theorem checked : KernelRuns.okR (fun p => fits T text hi stack p && StackBound.check (cost Tb) need (stack : Nat) p) (asmK cfg H Guard.guardT exts mk) = true := by kernel_true
def prog : Many.Library.Prog := ⟨text, Rt hi stack, Rt hi stack, Been T hi stack asm⟩
theorem follows : Follows guardP prog := GuestLib.follows_of Guest.Tty.Opt.sysv GuestLocks.convOpt guard_plain (Guard.guard_clight (io_isIO _)) (by decide +kernel) checked
end Opt
#eval (stack, hi, T.map fun x => x.2.sum, Opt.stack, Opt.T.map fun x => x.2.sum)
end Server
end GuestGuard
#print axioms GuestGuard.Server.follows
#print axioms GuestGuard.Server.Opt.follows
