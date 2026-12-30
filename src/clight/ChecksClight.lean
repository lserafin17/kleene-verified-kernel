-- SPDX-License-Identifier: Apache-2.0
/-
  Removing checks that can't fail, in front of the translation to Clight.  What is proved in Checks.lean
  for Core MIR goes with types, and whole programs keep their proved behaviour.

    dropT_refines, freeC_refines    a verified module without the checks that `D` selects refines it, from the start
                           of the program; `freeC` also merges and prunes blocks
    freeC_safe             ... for functions proved never to panic, by the proof about the original
-/
import OptClight
import Checks
open FailKAT
namespace MIR.Cl
open MIR MIR.Calls
open CompCert4Lean.Lib CompCert4Lean.Common CompCert4Lean.Common.Values
open CompCert4Lean.Common.Events (E0)
open CompCert4Lean.Common.Behaviors (program_behaves)
open CompCert4Lean.Cfrontend CompCert4Lean.Cfrontend.Clight
open CompCert4Lean.Cfrontend.Ctypes hiding fundef program
set_option linter.unusedVariables false

theorem fnwise_mapB (φ) (M : Module) : Fnwise M (mapB φ M) := ⟨fun g fn => ⟨fn.nargs, fn.body.mapIdx (φ g)⟩, fun _ _ => rfl, rfl⟩
/-- leave out the checks that `D` selects -/
def dropT (D : String → Nat → Bool) (M : TModule) : TModule := withCode M (drop D M.erase)
/-- leave out checks, then merge and prune blocks.  If the result were outside the subset of the translation,
    the module would stay as it is. -/
def freeC (P : statement) (D : String → Nat → Bool) (M : TModule) : TModule :=
  if (compile P (dropT D M)).isSome then optC P (dropT D M) else M
theorem dropT_at {D} {M : TModule} {a0} (R : RefinesAt (drop D M.erase) M.erase a0) : TRefinesAt (dropT D M) M a0 :=
  withCode_refinesAt (fnwise_mapB _ _) R
theorem freeC_at {P D} {M : TModule} {f hp vs} (R : RefinesAt (drop D M.erase) M.erase (start f hp vs)) :
    TRefinesAt (freeC P D M) M (start f hp vs) := by
  unfold freeC; split
  · exact ((optC_refines P _).at _ _ _).trans (dropT_at R)
  · exact (TRefines.refl M).at _ _ _
/-- **Removing checks never makes the translation fail.** -/
theorem compiles_freeC {P : statement} {D} {M : TModule} (h : (compile P M).isSome = true) : (compile P (freeC P D M)).isSome = true := by
  unfold freeC; split
  · exact compiles_optC (by assumption)
  · exact h
section
variable {P : statement} {D : String → Nat → Bool} {M : TModule} {S : Spec}
/-- **Verified without a panic at the selected checks, compiled without them.** -/
theorem freeC_refines (vc : Calls.VC (harden D M.erase) S) (x0 : S.Inst) {fn vs h1 H0 h} (lk : M.erase.lookup x0.1 = some fn)
    (len : vs.length = fn.nargs) (pre : S.pre x0 vs h1 []) (j : Join h1 H0 h) : TRefinesAt (freeC P D M) M (start x0.1 h vs) :=
  freeC_at (drop_refines D vc x0 lk len pre j)
/-- **The same for functions that are proved never to panic**, by the proof about the original. -/
theorem freeC_safe (vc : Calls.VC M.erase S) (np : ∀ (x : S.Inst) l, D x.1 l = true → (∃ vs h w, S.pre x vs h w) → ¬ S.mp x)
    (x0 : S.Inst) {fn vs h1 H0 h} (lk : M.erase.lookup x0.1 = some fn) (len : vs.length = fn.nargs) (pre : S.pre x0 vs h1 []) (j : Join h1 H0 h) :
    TRefinesAt (freeC P D M) M (start x0.1 h vs) := freeC_at (drop_safe D vc np x0 lk len pre j)
end

#print axioms compiles_freeC
#print axioms freeC_refines
#print axioms freeC_safe
end MIR.Cl
