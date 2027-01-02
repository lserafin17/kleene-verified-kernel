-- SPDX-License-Identifier: LicenseRef-INRIA-CompCert
/-
  The desk (`Desk.lean`), a Rust program that hears everybody who knocks, one at a time, verified with the logic of this project and compiled by the verified compiler, without and with optimizations, with the library of `Library.lean` around it; in page 1 of an image.  **Nothing is asked of the other 15 pages.**

  Lean's kernel has run the compiler and decoded the bytes (`checked`).
  `Seen`: all processes on the machine of `Act` in `Pact.lean`, where a process may be a stranger that does anything to itself and sends anything to anybody, as the machine of calls sees them, from the first moment of a desk on.  `Seen.true_`: what stands behind a letter was said by the process with that letter, when it had been called in.  `Seen.alone`: while the desk waits for one process, nobody else can do anything to it.
  `KernelDesk.lean` has the same about the kernel in the finished file.

  This file depends on code under INRIA's non-commercial license (see ../README.md).
-/
import GuestLocks
import DeskClight
import DeskAmong
open Evaluate MIR.Cl
open CompCert4Lean CompCert4Lean.Common CompCert4Lean.Common.AST CompCert4Lean.Common.Events
open Prototype (cfg)
open Machine
open MIR.Cl.Lib (exts)
open MIR.Desk
open GuestLib (need fits layout Follows mk Been)
open Guest (asmByX clightByX asmK dataEnd Rt)
open StackBound (cost)
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.deprecated false
namespace GuestDesk

/-! ## The program -/
compiler_hints H := cfg, clightByX Desk.deskT exts mk
def asm : X86.Asm.program := asmByX cfg H Desk.deskT exts mk
stack_table Tb, stackI := need, run cfg H (clightByX Desk.deskT exts mk)
numbers stack : Nat := stackI.toNat
numbers T : List (Nat × List Nat) := layout asm
numbers hi : Nat := dataEnd asm T
numbers text : List Nat := GuestLib.text asm T
theorem checked : KernelRuns.okR (fun p => fits T text hi stack p && StackBound.check (cost Tb) need (stack : Nat) p) (asmK cfg H Desk.deskT exts mk) = true := by kernel_true
def prog : Many.Library.Prog := ⟨text, Rt hi stack, Rt hi stack, Been T hi stack asm⟩
theorem follows : Follows deskP prog := GuestLib.follows_of KernelRuns.sysv GuestLib.conv desk_plain (Desk.desk_clight (io_isIO _)) (by decide +kernel) checked
namespace Opt
/-- as for the line editor -/
abbrev cfg : Config.CompilerConfig := Guest.Tty.Opt.cfg
compiler_hints H := cfg, clightByX Desk.deskT exts mk
def asm : X86.Asm.program := asmByX cfg H Desk.deskT exts mk
stack_table Tb, stackI := need, run cfg H (clightByX Desk.deskT exts mk)
numbers stack : Nat := stackI.toNat
numbers T : List (Nat × List Nat) := layout asm
numbers hi : Nat := dataEnd asm T
numbers text : List Nat := GuestLib.text asm T
theorem checked : KernelRuns.okR (fun p => fits T text hi stack p && StackBound.check (cost Tb) need (stack : Nat) p) (asmK cfg H Desk.deskT exts mk) = true := by kernel_true
def prog : Many.Library.Prog := ⟨text, Rt hi stack, Rt hi stack, Been T hi stack asm⟩
theorem follows : Follows deskP prog := GuestLib.follows_of Guest.Tty.Opt.sysv GuestLocks.convOpt desk_plain (Desk.desk_clight (io_isIO _)) (by decide +kernel) checked
end Opt
#eval (stack, hi, T.map fun x => x.2.sum, Opt.stack, Opt.T.map fun x => x.2.sum)

/-! ## In an image, and whatever is in the rest -/
open Many (Net Acts child)
open Many.Mixed (Town Stock Matches MStep MSteps Poss Guest Who fresh Sent)
open Many.Library (evs)
open Solo.Parrot (read written)
/-- the page of which the program is known -/
def kn : Nat → Bool := fun k => k = 1
/-- the desk, compiled without or with optimizations -/
def prog_ (o : Bool) : Nat → Many.Library.Prog := fun _ => if o then Opt.prog else prog
section
variable {o : Bool}
theorem p1 {k : Nat} : Follows deskP (prog_ o k) := by cases o; exact follows; exact Opt.follows
theorem stock : Stock kn (prog_ o) where
  lt h := by have := of_decide_eq_true h; omega
  dressed _ := p1.dressed
  able _ := p1.able
theorem pg {A : List Many.Library.Call} : Poss (prog_ o) 1 A → deskP.Ok (evs A) := fun ⟨_, h⟩ => p1.ok h
end
/-- **the image has the desk** in page 1, compiled without or with optimizations; whatever is in the rest -/
def DeskIn (o : Bool) (img : Nat → Nat) : Prop := Many.Mixed.Has kn (fun k => (prog_ o k).l) img
/-- there are such images -/
theorem desk_there (o : Bool) : ∃ img, DeskIn o img ∧ ∀ i, img i < 2 ^ 64 := Many.Mixed.there_is (fun _ h => stock (o := o) |>.lt h) fun _ _ => ⟨p1.dressed.len, p1.bytes⟩
/-- **The town `C` is how all processes `N` can be seen**, each as a stranger, or as a desk with the calls that it has made; `C0` is how they could be seen when the process `q` began, which is a desk; and steps of the machine of calls lead from `C0` to `C` -/
structure Seen (o : Bool) (S0 : Solo.View) (N : Net) (C0 C : Town) (q : Nat) : Prop where
  fits : Matches kn (prog_ o) S0 N C
  began : C0 q = some (.known (fresh 1 false))
  since : ∃ I O, MSteps kn (Poss (prog_ o)) C0 I O C
section
variable {o : Bool} {S0 : Solo.View} {N N' : Net} {C0 C : Town} {q : Nat} {m : Nat → BitVec 8}
/-- **At its first moment a desk can be seen so**, whatever has happened before, and whoever has started it -/
theorem Seen.first (t : N q = some (child Solo.Parrot.base m)) (h : ∀ i x, (prog_ o 1).l[i]? = some x → (m i).toNat = x) : ∃ C, Seen o S0 N C C q :=
  ⟨_, (Many.Mixed.strangers_match N).named stock t rfl h, Many.Mixed.set_same, [], [], .nil⟩
/-- **... and after any steps of anybody**, known or not -/
theorem Seen.later (ro : ∀ a, S0.wr a = false) (F : N.Few 16) (h : Seen o S0 N C0 C q) {es : List MIR.Calls.Paging.Process.Trap.Io} (g : Acts N es N') : ∃ C', MSteps kn (Poss (prog_ o)) C (read es) (written es) C' ∧ Seen o S0 N' C0 C' q := by
  obtain ⟨_, C', s, m⟩ := h.fits.acts stock ro F g
  obtain ⟨I, O, a⟩ := h.since
  exact ⟨C', s, m, h.began, _, _, a.trans s⟩
/-- it is still there, and its calls follow its protocol -/
theorem Seen.there (h : Seen o S0 N C0 C q) : ∃ X, C q = some (.known X) ∧ X.k = 1 ∧ deskP.Ok (evs X.A) := by
  obtain ⟨_, _, a⟩ := h.since
  exact Many.Mixed.Desk.desk_stays pg h.began rfl ⟨_, rfl⟩ a
/-- **What stands behind a letter was said by the process with that number, when it had been called in**: `desk_true` -/
theorem Seen.true_ (h : Seen o S0 N C0 C q) {X : Guest} (e : C q = some (.known X)) {A : List Many.Library.Call} {w c a : Nat} (p : A <+: X.A) (r : deskP.run (evs A) = some (.say w c a)) :
    c < 16 ∧ c ≠ q ∧ ∃ B v, B <+: A ∧ deskP.run (evs B) = some (.wait w c) ∧ v % 2 ^ 32 = a ∧ Sent kn (Poss (prog_ o)) C0 c q B v C := by
  obtain ⟨_, _, s⟩ := h.since
  exact Many.Mixed.Desk.desk_true h.began s e p r
/-- **While it waits for one process, nobody else can do anything to it**: `called_in` -/
theorem Seen.alone (h : Seen o S0 N C0 C q) {X : Guest} (e : C q = some (.known X)) {w c : Nat} (r : deskP.run (evs X.A) = some (.wait w c)) (op : X.box = .open_) :
    X.only = c ∧ ∀ {p i u C'}, p ≠ q → p ≠ c → MStep kn (Poss (prog_ o)) C p i u C' → C' q = C q := by
  obtain ⟨_, _, s⟩ := h.since
  refine ⟨?_, (Many.Mixed.Desk.called_in h.began s e r op).1⟩
  have H := Many.Mixed.honest s (fun X e => ⟨1, _, by cases h.began.symm.trans e; rfl⟩) X e
  exact H.only.trans (Many.Mixed.Desk.named_told r rfl).1
end
end GuestDesk
#print axioms GuestDesk.follows
#print axioms GuestDesk.Opt.follows
#print axioms GuestDesk.desk_there
#print axioms GuestDesk.Seen.true_
#print axioms GuestDesk.Seen.alone
