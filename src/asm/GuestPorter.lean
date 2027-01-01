-- SPDX-License-Identifier: LicenseRef-INRIA-CompCert
/-
  The porter (`Porter.lean`), a Rust program that answers everybody who knocks, verified with the logic of this project and compiled by the verified compiler, without and with optimizations, with the library of `Library.lean` around it; in page 1 of an image.  **Nothing is asked of the other 15 pages.**

  Lean's kernel has run the compiler and decoded the bytes (`checked`).
  `porter_on`: on the machine of `NAct` in `Notes.lean`, where a process may be a stranger that does anything to itself and knocks at anybody: nobody who has knocked at the porter is forgotten, and nobody is answered who hasn't.
  `KernelPorter.lean` has the same about the kernel in the finished file.

  This file depends on code under INRIA's non-commercial license (see ../README.md).
-/
import GuestLocks
import PorterClight
import PorterAmong
open Evaluate MIR.Cl
open CompCert4Lean CompCert4Lean.Common CompCert4Lean.Common.AST CompCert4Lean.Common.Events
open Prototype (cfg)
open Machine
open MIR.Cl.Lib (exts)
open MIR.Porter
open GuestLib (need fits layout Follows mk Been)
open Guest (asmByX clightByX asmK dataEnd Rt)
open StackBound (cost)
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.deprecated false
namespace GuestPorter

/-! ## The program -/
compiler_hints H := cfg, clightByX Porter.porterT exts mk
def asm : X86.Asm.program := asmByX cfg H Porter.porterT exts mk
stack_table Tb, stackI := need, run cfg H (clightByX Porter.porterT exts mk)
numbers stack : Nat := stackI.toNat
numbers T : List (Nat × List Nat) := layout asm
numbers hi : Nat := dataEnd asm T
numbers text : List Nat := GuestLib.text asm T
theorem checked : KernelRuns.okR (fun p => fits T text hi stack p && StackBound.check (cost Tb) need (stack : Nat) p) (asmK cfg H Porter.porterT exts mk) = true := by kernel_true
def prog : Many.Library.Prog := ⟨text, Rt hi stack, Rt hi stack, Been T hi stack asm⟩
theorem follows : Follows porterP prog := GuestLib.follows_of KernelRuns.sysv GuestLib.conv porter_plain (Porter.porter_clight (io_isIO _)) (by decide +kernel) checked
namespace Opt
/-- as for the line editor -/
abbrev cfg : Config.CompilerConfig := Guest.Tty.Opt.cfg
compiler_hints H := cfg, clightByX Porter.porterT exts mk
def asm : X86.Asm.program := asmByX cfg H Porter.porterT exts mk
stack_table Tb, stackI := need, run cfg H (clightByX Porter.porterT exts mk)
numbers stack : Nat := stackI.toNat
numbers T : List (Nat × List Nat) := layout asm
numbers hi : Nat := dataEnd asm T
numbers text : List Nat := GuestLib.text asm T
theorem checked : KernelRuns.okR (fun p => fits T text hi stack p && StackBound.check (cost Tb) need (stack : Nat) p) (asmK cfg H Porter.porterT exts mk) = true := by kernel_true
def prog : Many.Library.Prog := ⟨text, Rt hi stack, Rt hi stack, Been T hi stack asm⟩
theorem follows : Follows porterP prog := GuestLib.follows_of Guest.Tty.Opt.sysv GuestLocks.convOpt porter_plain (Porter.porter_clight (io_isIO _)) (by decide +kernel) checked
end Opt
#eval (stack, hi, T.map fun x => x.2.sum, Opt.stack, Opt.T.map fun x => x.2.sum)

/-! ## In an image, and whatever is in the rest -/
open Many (Net NActs Notes child)
open Many.Mixed (Town Stock Matches NSteps Poss)
open Many.Mixed.Porter (At Listed Answered Knocked)
open Solo.Parrot (read written)
/-- the page of which the program is known -/
def kn : Nat → Bool := fun k => k = 1
/-- the porter, compiled without or with optimizations -/
def prog_ (o : Bool) : Nat → Many.Library.Prog := fun _ => if o then Opt.prog else prog
section
variable {o : Bool}
theorem p1 {k : Nat} : Follows porterP (prog_ o k) := by cases o; exact follows; exact Opt.follows
theorem stock : Stock kn (prog_ o) where
  lt h := by have := of_decide_eq_true h; omega
  dressed _ := p1.dressed
  able _ := p1.able
end
/-- **the image has the porter** in page 1, compiled without or with optimizations; whatever is in the rest -/
def PorterIn (o : Bool) (img : Nat → Nat) : Prop := Many.Mixed.Has kn (fun k => (prog_ o k).l) img
/-- there are such images -/
theorem porter_there (o : Bool) : ∃ img, PorterIn o img ∧ ∀ i, img i < 2 ^ 64 := Many.Mixed.there_is (fun _ h => stock (o := o) |>.lt h) fun _ _ => ⟨p1.dressed.len, p1.bytes⟩
/-- **The town `C` is how all processes `N` can be seen**, each as a stranger, or as a porter with the calls that it has made; and the process `q` is a porter -/
structure Seen (o : Bool) (S0 : Solo.View) (N : Net) (C : Town) (q : Nat) : Prop where
  fits : Matches kn (prog_ o) S0 N C
  porter : ∃ s, At 1 C q s
section
variable {o : Bool} {S0 : Solo.View} {N N' : Net} {B B' : Notes} {C : Town} {q : Nat} {m : Nat → BitVec 8}
/-- **At its first moment the porter can be seen so**, whatever has happened before, and whoever has started it -/
theorem Seen.first (t : N q = some (child Solo.Parrot.base m)) (h : ∀ i x, (prog_ o 1).l[i]? = some x → (m i).toNat = x) : ∃ C, Seen o S0 N C q :=
  ⟨_, (Many.Mixed.strangers_match N).named stock t rfl h, _, Many.Mixed.Porter.at_first Many.Mixed.set_same⟩
theorem Seen.few (h : Seen o S0 N C q) (F : N.Few 16) : C.Few 16 := fun q l => by
  have := h.fits q
  rw [F q l] at this
  cases e : C q with
  | none => rfl
  | some _ => rw [e] at this; cases this
/-- **Whatever anybody does**, known or not: `q` stays the porter; who is on its list stays there, or is answered; and who is there later has knocked himself, or was there -/
theorem porter_on (ro : ∀ a, S0.wr a = false) (F : N.Few 16) (Ft : B.Fit N) (h : Seen o S0 N C q) {es : List MIR.Calls.Paging.Process.Trap.Io} (g : NActs N B es N' B') :
    ∃ C', NSteps kn (Poss (prog_ o)) C B (read es) (written es) C' B' ∧ Seen o S0 N' C' q ∧
      (∀ c, Listed 1 C B q c → Listed 1 C' B' q c ∨ Answered kn (Poss (prog_ o)) 1 C B q c C' B') ∧ ∀ c, Listed 1 C' B' q c → Listed 1 C B q c ∨ Knocked kn (Poss (prog_ o)) C B c q C' B' := by
  obtain ⟨C', s, m⟩ := h.fits.noted stock ro F Ft g
  obtain ⟨_, a⟩ := h.porter
  have pg : ∀ {A}, Poss (prog_ o) 1 A → porterP.Ok (Many.Library.evs A) := fun ⟨_, h⟩ => p1.ok h
  have sm := fun x => (Ft x).1
  exact ⟨C', s, ⟨m, Many.Mixed.Porter.At.steps pg (h.few F) sm a s⟩, fun c l => Many.Mixed.Porter.Listed.steps pg (h.few F) sm l s, fun c l => Many.Mixed.Porter.listed_true pg (h.few F) sm a s l⟩
end
end GuestPorter
#print axioms GuestPorter.follows
#print axioms GuestPorter.Opt.follows
#print axioms GuestPorter.porter_there
#print axioms GuestPorter.porter_on
