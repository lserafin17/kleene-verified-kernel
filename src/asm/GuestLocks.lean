-- SPDX-License-Identifier: LicenseRef-INRIA-CompCert
/-
  A lock server and its clients in Rust (`Locks.lean`), each verified with the logic of this project and compiled by the verified compiler, by itself, in three pages of one image, with the library of `Library.lean` around each of them.

  Lean's kernel has run the compiler and decoded the bytes for each (`checked`).
  `locks_safe`: on the machine of `Many.lean`, whatever else is in the image, no process ever does anything forbidden or unknown, however many there are.
  `locks_lines`: at every moment, what has been written are whole lines, each by one client.
  `locks_can`: there are steps in which any number of lines are written.
  `KernelLocks.lean` has the same about the kernel in the finished file.

  This file depends on code under INRIA's non-commercial license (see ../README.md).
-/
import GuestTty
import GuestLib
import LockClight
import LocksGo
open Evaluate MIR.Cl
open CompCert4Lean CompCert4Lean.Common CompCert4Lean.Common.AST CompCert4Lean.Common.Events
open Prototype (cfg)
open Machine
open MIR.Cl.Lib (exts)
open MIR.Locks
open GuestLib (need fits layout Follows mk Been)
open Guest (asmByX clightByX asmK dataEnd Rt)
open StackBound (cost)
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.deprecated false
namespace GuestLocks
theorem convOpt : GuestLib.Conv Guest.Tty.Opt.cfg := ⟨(fun f h => by cases f <;> first | rfl | cases h), (fun f h => by cases f <;> first | rfl | cases h), fun f h => by cases f <;> first | rfl | cases h⟩

/-! ## The lock server -/
namespace Keeper
compiler_hints H := cfg, clightByX Locks.keeperT exts mk
def asm : X86.Asm.program := asmByX cfg H Locks.keeperT exts mk
stack_table Tb, stackI := need, run cfg H (clightByX Locks.keeperT exts mk)
numbers stack : Nat := stackI.toNat
numbers T : List (Nat × List Nat) := layout asm
numbers hi : Nat := dataEnd asm T
numbers text : List Nat := GuestLib.text asm T
theorem checked : KernelRuns.okR (fun p => fits T text hi stack p && StackBound.check (cost Tb) need (stack : Nat) p) (asmK cfg H Locks.keeperT exts mk) = true := by kernel_true
def prog : Many.Library.Prog := ⟨text, Rt hi stack, Rt hi stack, Been T hi stack asm⟩
theorem follows : Follows keeperP prog := GuestLib.follows_of KernelRuns.sysv GuestLib.conv keeper_plain (Locks.keeper_clight (io_isIO _)) (by decide +kernel) checked
namespace Opt
/-- as for the line editor -/
abbrev cfg : Config.CompilerConfig := Guest.Tty.Opt.cfg
compiler_hints H := cfg, clightByX Locks.keeperT exts mk
def asm : X86.Asm.program := asmByX cfg H Locks.keeperT exts mk
stack_table Tb, stackI := need, run cfg H (clightByX Locks.keeperT exts mk)
numbers stack : Nat := stackI.toNat
numbers T : List (Nat × List Nat) := layout asm
numbers hi : Nat := dataEnd asm T
numbers text : List Nat := GuestLib.text asm T
theorem checked : KernelRuns.okR (fun p => fits T text hi stack p && StackBound.check (cost Tb) need (stack : Nat) p) (asmK cfg H Locks.keeperT exts mk) = true := by kernel_true
def prog : Many.Library.Prog := ⟨text, Rt hi stack, Rt hi stack, Been T hi stack asm⟩
theorem follows : Follows keeperP prog := GuestLib.follows_of Guest.Tty.Opt.sysv convOpt keeper_plain (Locks.keeper_clight (io_isIO _)) (by decide +kernel) checked
end Opt
#eval (stack, hi, T.map fun x => x.2.sum, Opt.stack, Opt.T.map fun x => x.2.sum)
end Keeper

/-! ## A client -/
namespace Writer
compiler_hints H := cfg, clightByX Locks.writerT exts mk
def asm : X86.Asm.program := asmByX cfg H Locks.writerT exts mk
stack_table Tb, stackI := need, run cfg H (clightByX Locks.writerT exts mk)
numbers stack : Nat := stackI.toNat
numbers T : List (Nat × List Nat) := layout asm
numbers hi : Nat := dataEnd asm T
numbers text : List Nat := GuestLib.text asm T
theorem checked : KernelRuns.okR (fun p => fits T text hi stack p && StackBound.check (cost Tb) need (stack : Nat) p) (asmK cfg H Locks.writerT exts mk) = true := by kernel_true
def prog : Many.Library.Prog := ⟨text, Rt hi stack, Rt hi stack, Been T hi stack asm⟩
theorem follows : Follows writerP prog := GuestLib.follows_of KernelRuns.sysv GuestLib.conv writer_plain (Locks.writer_clight (io_isIO _)) (by decide +kernel) checked
namespace Opt
/-- as for the line editor -/
abbrev cfg : Config.CompilerConfig := Guest.Tty.Opt.cfg
compiler_hints H := cfg, clightByX Locks.writerT exts mk
def asm : X86.Asm.program := asmByX cfg H Locks.writerT exts mk
stack_table Tb, stackI := need, run cfg H (clightByX Locks.writerT exts mk)
numbers stack : Nat := stackI.toNat
numbers T : List (Nat × List Nat) := layout asm
numbers hi : Nat := dataEnd asm T
numbers text : List Nat := GuestLib.text asm T
theorem checked : KernelRuns.okR (fun p => fits T text hi stack p && StackBound.check (cost Tb) need (stack : Nat) p) (asmK cfg H Locks.writerT exts mk) = true := by kernel_true
def prog : Many.Library.Prog := ⟨text, Rt hi stack, Rt hi stack, Been T hi stack asm⟩
theorem follows : Follows writerP prog := GuestLib.follows_of Guest.Tty.Opt.sysv convOpt writer_plain (Locks.writer_clight (io_isIO _)) (by decide +kernel) checked
end Opt
#eval (stack, hi, T.map fun x => x.2.sum, Opt.stack, Opt.T.map fun x => x.2.sum)
end Writer

/-! ## The first program -/
namespace Starter
compiler_hints H := cfg, clightByX Locks.starterT exts mk
def asm : X86.Asm.program := asmByX cfg H Locks.starterT exts mk
stack_table Tb, stackI := need, run cfg H (clightByX Locks.starterT exts mk)
numbers stack : Nat := stackI.toNat
numbers T : List (Nat × List Nat) := layout asm
numbers hi : Nat := dataEnd asm T
numbers text : List Nat := GuestLib.text asm T
theorem checked : KernelRuns.okR (fun p => fits T text hi stack p && StackBound.check (cost Tb) need (stack : Nat) p) (asmK cfg H Locks.starterT exts mk) = true := by kernel_true
def prog : Many.Library.Prog := ⟨text, Rt hi stack, Rt hi stack, Been T hi stack asm⟩
theorem follows : Follows starterP prog := GuestLib.follows_of KernelRuns.sysv GuestLib.conv starter_plain (Locks.starter_clight (io_isIO _)) (by decide +kernel) checked
namespace Opt
/-- as for the line editor -/
abbrev cfg : Config.CompilerConfig := Guest.Tty.Opt.cfg
compiler_hints H := cfg, clightByX Locks.starterT exts mk
def asm : X86.Asm.program := asmByX cfg H Locks.starterT exts mk
stack_table Tb, stackI := need, run cfg H (clightByX Locks.starterT exts mk)
numbers stack : Nat := stackI.toNat
numbers T : List (Nat × List Nat) := layout asm
numbers hi : Nat := dataEnd asm T
numbers text : List Nat := GuestLib.text asm T
theorem checked : KernelRuns.okR (fun p => fits T text hi stack p && StackBound.check (cost Tb) need (stack : Nat) p) (asmK cfg H Locks.starterT exts mk) = true := by kernel_true
def prog : Many.Library.Prog := ⟨text, Rt hi stack, Rt hi stack, Been T hi stack asm⟩
theorem follows : Follows starterP prog := GuestLib.follows_of Guest.Tty.Opt.sysv convOpt starter_plain (Locks.starter_clight (io_isIO _)) (by decide +kernel) checked
end Opt
#eval (stack, hi, T.map fun x => x.2.sum, Opt.stack, Opt.T.map fun x => x.2.sum)
end Starter

/-! ## All three in one image -/
open Many (Net alone Steps)
open Many.Library (Prog Ready In Poss)
open Many.Mutex (Allowed Whole)
open Solo.Parrot (read written)
open Solo (first)
/-- the program in each page; each compiled without or with optimizations -/
def prog (o0 o1 o2 : Bool) : Nat → Prog
  | 0 => if o0 then Starter.Opt.prog else Starter.prog
  | 1 => if o1 then Keeper.Opt.prog else Keeper.prog
  | 2 => if o2 then Writer.Opt.prog else Writer.prog
  | _ => ⟨[], fun _ => false, fun _ => false, fun _ _ => False⟩
section
variable {o0 o1 o2 : Bool}
theorem p0 : Follows starterP (prog o0 o1 o2 0) := by cases o0; exact Starter.follows; exact Starter.Opt.follows
theorem p1 : Follows keeperP (prog o0 o1 o2 1) := by cases o1; exact Keeper.follows; exact Keeper.Opt.follows
theorem p2 : Follows writerP (prog o0 o1 o2 2) := by cases o2; exact Writer.follows; exact Writer.Opt.follows
/-- their calls follow the protocols -/
theorem allowed {k A} (h : Poss (prog o0 o1 o2) k A) : Allowed k A := by
  obtain ⟨z, h⟩ := h
  match k, h with
  | 0, h => exact p0.ok h
  | 1, h => exact p1.ok h
  | 2, h => exact p2.ok h
  | k + 3, h => exact h.elim
theorem three {k : Nat} (h : k < 3) : k = 0 ∨ k = 1 ∨ k = 2 := by omega
theorem ready : Ready 3 (prog o0 o1 o2) where
  pos := by decide
  le := by decide
  dressed h := by rcases three h with rfl | rfl | rfl; exact p0.dressed; exact p1.dressed; exact p2.dressed
  able h := by rcases three h with rfl | rfl | rfl; exact p0.able; exact p1.able; exact p2.able
  page {k A z} h b := by
    have a : Many.Library.Able (prog o0 o1 o2 k).l (prog o0 o1 o2 k).rd (prog o0 o1 o2 k).wr (prog o0 o1 o2 k).B := by rcases three h with rfl | rfl | rfl; exact p0.able; exact p1.able; exact p2.able
    obtain ⟨s', r⟩ := Guest.returns z (OneCpu.W 0)
    exact Many.Mutex.starts_known (allowed ⟨_, a.call .start b (r := 0) (Many.Library.Fn.zero _) r⟩)
  plain {k A z} h := by
    have a : Many.Library.Able (prog o0 o1 o2 k).l (prog o0 o1 o2 k).rd (prog o0 o1 o2 k).wr (prog o0 o1 o2 k).B := by rcases three h with rfl | rfl | rfl; exact p0.able; exact p1.able; exact p2.able
    obtain ⟨s', r⟩ := Guest.returns z (OneCpu.W 0)
    exact ⟨fun b => Many.Mutex.plain_known (allowed ⟨_, a.call .take b (r := 0) (Many.Library.Fn.zero _) r⟩) (.inl rfl), fun b => Many.Mutex.plain_known (allowed ⟨_, a.call .whom b (r := 0) (Many.Library.Fn.zero _) r⟩) (.inr rfl)⟩
end
/-- **the image has the three programs** in its first three pages, each compiled without or with optimizations; whatever is in the rest -/
def LocksIn (img : Nat → Nat) : Prop := ∃ o0 o1 o2, In 3 (fun k => (prog o0 o1 o2 k).l) img
/-- there are such images, for each choice -/
theorem locks_there (o0 o1 o2 : Bool) : ∃ img, In 3 (fun k => (prog o0 o1 o2 k).l) img ∧ ∀ i, img i < 2 ^ 64 :=
  Many.Library.there_is fun k h => by rcases three h with rfl | rfl | rfl; exact ⟨p0.dressed.len, p0.bytes⟩; exact ⟨p1.dressed.len, p1.bytes⟩; exact ⟨p2.dressed.len, p2.bytes⟩
section
variable {img : Nat → Nat} (h : LocksIn img) {q : Nat}
include h
/-- **No process ever does anything that is forbidden or unknown**, whatever is in the rest of the image, and however many processes are started -/
theorem locks_safe : Many.Safe (alone q (first img)) := by
  obtain ⟨_, _, _, h⟩ := h
  exact ready.safe (Many.Library.first_starts ready h)
/-- **Mutual exclusion**: at every moment, whoever's turn it was, what has been written are whole lines, one after the other, each by one client; of the last one perhaps only the beginning -/
theorem locks_lines {es : List MIR.Calls.Paging.Process.Trap.Io} {N : Net} (g : Steps (alone q (first img)) es N) : Whole (written es) := by
  obtain ⟨_, _, _, h⟩ := h
  obtain ⟨_, s, _⟩ := ready.calls (Many.Library.first_starts ready h) g
  exact Many.Mutex.lines_whole (s.imp allowed)
/-- **They do write**: for every process number `c` but that of the first process there are steps in which `3 n` lines are written, by clients with this number, one after the other -/
theorem locks_can (hq : q < 16) {c : Nat} (hc : c < 16) (ne : c ≠ q) (n : Nat) : ∃ es N, Steps (alone q (first img)) es N ∧ written es = (List.replicate (3 * n) c).flatMap Many.Mutex.line := by
  obtain ⟨_, _, _, h⟩ := h
  obtain ⟨kk, k16, kq, kc⟩ : ∃ kk, kk < 16 ∧ kk ≠ q ∧ kk ≠ c := by
    by_cases a : 0 ≠ q ∧ 0 ≠ c
    · exact ⟨0, by decide, a⟩
    · by_cases b : 1 ≠ q ∧ 1 ≠ c
      · exact ⟨1, by decide, b⟩
      · exact ⟨2, by decide, by omega, by omega⟩
  obtain ⟨_, ⟨es, N, s, w, _⟩, _⟩ := Many.Mutex.gets_lines ready (Many.Library.first_roomy img) allowed (q := q) (Many.Library.first_starts ready h) kc hc k16 (Ne.symm kq) (Ne.symm ne) n
  exact ⟨es, N, s, w⟩
end
end GuestLocks
#print axioms GuestLocks.ready
#print axioms GuestLocks.locks_there
#print axioms GuestLocks.locks_safe
#print axioms GuestLocks.locks_lines
#print axioms GuestLocks.locks_can
