-- SPDX-License-Identifier: LicenseRef-INRIA-CompCert
/-
  The store and the program that uses it, in Rust (`Store.lean`), in the pages 1 and 2 of an image.  **Nothing is asked of the other 14 pages**, the first one with the first program included.

  `store_keeps`: on the machine of `Act` in `Pact.lean`, where a process may be a stranger that does anything to itself and sends anything to anybody: if every client of the store `k` finds there what it has put there, then that stays so.
  `Seen.right`, `Seen.kept`, `Seen.writes`: what that means.
  `KernelStore.lean` has the same about the kernel in the finished file.

  This file depends on code under INRIA's non-commercial license (see ../README.md).
-/
import GuestStore
import GuestScribe
import StoreAmong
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

/-! ## Both in one image, and whatever is in the rest -/
open Many (Net Acts child)
open Many.Library (Prog)
open Many.Mixed (Town Stock Matches MSteps Poss Starts)
open Many.Mixed.Store (InOrder Right notes wrote text Uses busy soon St)
open Solo.Parrot (read written)
open Solo (first)
/-- the pages of which the program is known -/
def kn : Nat → Bool := fun k => k = 1 || k = 2
/-- these programs; each compiled without or with optimizations -/
def prog (o1 o2 : Bool) : Nat → Prog
  | 1 => if o1 then Server.Opt.prog else Server.prog
  | _ => if o2 then Scribe.Opt.prog else Scribe.prog
section
variable {o1 o2 : Bool}
theorem p1 : Follows storeP (prog o1 o2 1) := by cases o1; exact Server.follows; exact Server.Opt.follows
theorem p2 : Follows scribeP (prog o1 o2 2) := by cases o2; exact Scribe.follows; exact Scribe.Opt.follows
theorem two {k : Nat} (h : kn k = true) : k = 1 ∨ k = 2 := by simpa [kn] using h
theorem stock : Stock kn (prog o1 o2) where
  lt h := by rcases two h with rfl | rfl <;> decide
  dressed h := by rcases two h with rfl | rfl; exact p1.dressed; exact p2.dressed
  able h := by rcases two h with rfl | rfl; exact p1.able; exact p2.able
end
/-- **the image has the two programs** in the pages 1 and 2, each compiled without or with optimizations; whatever is in the rest -/
def StoreIn (o1 o2 : Bool) (img : Nat → Nat) : Prop := Many.Mixed.Has kn (fun k => (prog o1 o2 k).l) img
/-- there are such images, for each choice -/
theorem store_there (o1 o2 : Bool) : ∃ img, StoreIn o1 o2 img ∧ ∀ i, img i < 2 ^ 64 :=
  Many.Mixed.there_is (fun _ h => stock (o1 := o1) (o2 := o2) |>.lt h) fun k h => by rcases two h with rfl | rfl; exact ⟨p1.dressed.len, p1.bytes⟩; exact ⟨p2.dressed.len, p2.bytes⟩
/-- **The town `C` is how all processes `N` can be seen**, each as a stranger, or as one of the two programs with the calls that it has made; and the clients of the store `k` find in it what they have put there -/
structure Seen (o1 o2 : Bool) (S0 : Solo.View) (N : Net) (C : Town) (k : Nat) : Prop where
  fits : Matches kn (prog o1 o2) S0 N C
  order : InOrder 1 2 C k
section
variable {o1 o2 : Bool} {S0 : Solo.View} {N N' : Net} {C : Town} {k c : Nat} {m : Nat → BitVec 8}
/-- **At its first moment the store can be seen so**, whatever has happened before, and whoever has started it -/
theorem Seen.first (t : N k = some (child Solo.Parrot.base m)) (h : ∀ i x, (prog o1 o2 1).l[i]? = some x → (m i).toNat = x) : ∃ C, Seen o1 o2 S0 N C k :=
  ⟨_, (Many.Mixed.strangers_match N).named stock t rfl h, Many.Mixed.Store.tidy_first N⟩
/-- **... and every client at its first moment**, whoever has started it -/
theorem Seen.client (h : Seen o1 o2 S0 N C k) (ne : c ≠ k) (t : N c = some (child Solo.Parrot.base m)) (b : ∀ i x, (prog o1 o2 2).l[i]? = some x → (m i).toNat = x) : Seen o1 o2 S0 N (C.set c (some (.known (Many.Mixed.fresh 2 false)))) k :=
  ⟨h.fits.named stock t rfl b, h.order.named (fun _ => Many.Mixed.Store.scribe_client) ne⟩
theorem Seen.few (h : Seen o1 o2 S0 N C k) (F : N.Few 16) : C.Few 16 := fun q l => by
  have := h.fits q
  rw [F q l] at this
  cases e : C q with
  | none => rfl
  | some _ => rw [e] at this; cases this
/-- **Every answer that a client has got from the store about one of its own words was right** -/
theorem Seen.right (h : Seen o1 o2 S0 N C k) (F : N.Few 16) {X : Many.Mixed.Guest} (e : C c = some (.known X)) (ck : c ≠ k) (l : X.k = 2) : Right scribeP busy k X.A := h.order.right (h.few F) e ck l
/-- **What a client has put into its words is in the store**, as soon as the store has looked at the message that it has now -/
theorem Seen.kept (h : Seen o1 o2 S0 N C k) (F : N.Few 16) {X G : Many.Mixed.Guest} (e : C c = some (.known X)) (ck : c ≠ k) (l : X.k = 2) (g : C k = some (.known G)) {t : SSt} (i : St G t) {j v : Nat} (j16 : j < 16) (n : notes k X.A j = some v) : soon G t (16 * c + j) = v :=
  h.order.kept (h.few F) e ck l g i j16 n
/-- **What a client has written is the beginning of its text**, all of which it gets from the store -/
theorem Seen.writes (h : Seen o1 o2 S0 N C k) (F : N.Few 16) {X : Many.Mixed.Guest} (e : C c = some (.known X)) (ck : c ≠ k) (l : X.k = 2) {s : CSt} (r : scribeP.run (Many.Library.evs X.A) = some s) {me : Nat} (u : Uses me k s) : wrote X.A <+: text me := h.order.writes (h.few F) e ck l r u
/-- **That stays so, whatever anybody does**, known or not: any number of steps lead to a town in which it is so, and in which each process has made the calls that it has made -/
theorem store_keeps (ro : ∀ a, S0.wr a = false) (F : N.Few 16) (h : Seen o1 o2 S0 N C k) {es : List MIR.Calls.Paging.Process.Trap.Io} (g : Acts N es N') : N'.Few 16 ∧ ∃ C', MSteps kn (Poss (prog o1 o2)) C (read es) (written es) C' ∧ Seen o1 o2 S0 N' C' k := by
  obtain ⟨F', C', s, m⟩ := h.fits.acts stock ro F g
  exact ⟨F', C', s, m, h.order.steps (fun _ => Many.Mixed.Store.scribe_client) (fun ⟨_, h⟩ => p1.ok h) (fun e ⟨_, h⟩ => p2.ok (e ▸ h)) (h.few F) s⟩
end
end GuestStore
#print axioms GuestStore.store_there
#print axioms GuestStore.Seen.writes
#print axioms GuestStore.store_keeps
