-- SPDX-License-Identifier: LicenseRef-INRIA-CompCert
/-
  The store (`Store.lean`), a Rust program with an array of its own, verified with the logic of this project and compiled by the verified compiler, without and with optimizations, with the library of `Library.lean` around it.

  The array is static data of the compiled program, behind the code and the stack, in the one page that the program asks the kernel for; a start function passes its address.
  Lean's kernel has run the compiler and decoded the bytes (`checked`).  The program that uses the store is in a file of its own, `GuestScribe.lean`.  What both do in one image, among others, is in `GuestStoreAmong.lean`.

  This file depends on code under INRIA's non-commercial license (see ../README.md).
-/
import GuestLocks
import StoreClight
open Evaluate MIR.Cl
open CompCert4Lean CompCert4Lean.Common CompCert4Lean.Common.AST CompCert4Lean.Common.Events
open Prototype (cfg)
open Machine
open MIR.Cl.Lib (exts)
open MIR.Store
open GuestLib (need fits layout Follows Been)
open Guest (asmByX clightByX asmK dataEnd Rt)
open StackBound (cost)
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.deprecated false
namespace GuestStore

/-! ## The store -/
namespace Server
/-- the store with its array, and a start function -/
abbrev mk (fs : List Cfrontend.Clight.function) : Cfrontend.Clight.program := progSX fs exts 0 Store.entry Store.Buf
compiler_hints H := cfg, clightByX Store.storeT exts mk
def asm : X86.Asm.program := asmByX cfg H Store.storeT exts mk
stack_table Tb, stackI := need, run cfg H (clightByX Store.storeT exts mk)
numbers stack : Nat := stackI.toNat
numbers T : List (Nat × List Nat) := layout asm
numbers hi : Nat := dataEnd asm T
numbers text : List Nat := GuestLib.text asm T
theorem checked : KernelRuns.okR (fun p => fits T text hi stack p && StackBound.check (cost Tb) need (stack : Nat) p) (asmK cfg H Store.storeT exts mk) = true := by kernel_true
def prog : Many.Library.Prog := ⟨text, Rt hi stack, Rt hi stack, Been T hi stack asm⟩
theorem follows : Follows storeP prog := GuestLib.follows_with mk KernelRuns.sysv GuestLib.conv store_plain (Store.store_clight (io_isIO _)) (by decide +kernel) checked
namespace Opt
/-- as for the line editor -/
abbrev cfg : Config.CompilerConfig := Guest.Tty.Opt.cfg
compiler_hints H := cfg, clightByX Store.storeT exts mk
def asm : X86.Asm.program := asmByX cfg H Store.storeT exts mk
stack_table Tb, stackI := need, run cfg H (clightByX Store.storeT exts mk)
numbers stack : Nat := stackI.toNat
numbers T : List (Nat × List Nat) := layout asm
numbers hi : Nat := dataEnd asm T
numbers text : List Nat := GuestLib.text asm T
theorem checked : KernelRuns.okR (fun p => fits T text hi stack p && StackBound.check (cost Tb) need (stack : Nat) p) (asmK cfg H Store.storeT exts mk) = true := by kernel_true
def prog : Many.Library.Prog := ⟨text, Rt hi stack, Rt hi stack, Been T hi stack asm⟩
theorem follows : Follows storeP prog := GuestLib.follows_with mk Guest.Tty.Opt.sysv GuestLocks.convOpt store_plain (Store.store_clight (io_isIO _)) (by decide +kernel) checked
end Opt
#eval (stack, hi, T.map fun x => x.2.sum, Opt.stack, Opt.T.map fun x => x.2.sum)
end Server
end GuestStore
#print axioms GuestStore.Server.follows
#print axioms GuestStore.Server.Opt.follows
