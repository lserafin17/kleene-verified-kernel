-- SPDX-License-Identifier: LicenseRef-INRIA-CompCert
/-
  Verified code without the checks that can't fail, down to x86-64 assembly.  Depends on code under INRIA's
  non-commercial license (see ../README.md).

    asm_free_behaves, asm_free_static_behaves
                         verify a module, compile it without checks: every behaviour of the assembly satisfies what
                         was proved
-/
import OptAsm
import ChecksClight
open FailKAT
namespace MIR.Cl
open MIR MIR.Calls
open CompCert4Lean CompCert4Lean.Common
open CompCert4Lean.Common.Events (E0)
open CompCert4Lean.Common.Behaviors (program_behaves)
set_option linter.unusedVariables false
section
variable {complete : Bool} {cfg : Config.CompilerConfig} {sel : Backend.Selection.SelectionOracle}
  {inl : Backend.Inlining.InliningConfig} {ra : Backend.Allocation.RegallocOracle} {en : Backend.Linearize.EnumerationService}
  {xi : ExternalCalls.ExternalCalls} {M : TModule} {S : ASpec} {N : Nat} {mn : Nat} {g : String} {F : TFn}
  {γ : S.G g} {tp : X86.Asm.program} {T : Ty} {D : String → Nat → Bool}
/-- **Verify, remove checks, compile.**  `D` selects checks in functions whose specification allows no panic; they are not
    in the assembly `tp`, and the conclusion is that of `asm_behaves`. -/
theorem asm_free_behaves (a : AVC M.erase S N) (np : ∀ (x : Σ f, S.G f) l, D x.1 l = true → (∃ vs h w, S.pre x vs h w) → ¬ S.mp x)
    (C : Compiled complete cfg sel inl ra en (freeC halt D M) mn tp) (I : IsMain M mn g F) (len : F.fn.nargs = 0)
    (pre : S.pre ⟨g, γ⟩ [] hempty []) {beh} (h : program_behaves (X86.Asm.semantics cfg xi tp) beh) :
    (∃ r h1', beh = .Terminates E0 (Cl.I r) ∧ i32.In r ∧ S.post ⟨g, γ⟩ (.int r) h1' []) ∨ beh = .Diverges E0 :=
  asm_ref_behaves (γ := γ) (freeC_safe a.vc np ⟨g, γ⟩ I.look len.symm pre (H0 := hempty) fun _ => .inl ⟨rfl, rfl⟩) C I a pre h
theorem asm_free_static_behaves (a : AVC M.erase S N) (np : ∀ (x : Σ f, S.G f) l, D x.1 l = true → (∃ vs h w, S.pre x vs h w) → ¬ S.mp x)
    (C : CompiledStatic complete cfg sel inl ra en (freeC halt D M) mn F T tp) (I : IsStatic M mn g F T) (len : F.fn.nargs = 1)
    (pre : S.pre ⟨g, γ⟩ [.ptr 0] (zeroH T) []) {beh} (h : program_behaves (X86.Asm.semantics cfg xi tp) beh) :
    (∃ r, beh = .Terminates E0 (Cl.I r) ∧ i32.In r ∧ ∃ h1', S.post ⟨g, γ⟩ (.int r) h1' []) ∨ beh = .Diverges E0 :=
  asm_ref_static_behaves (γ := γ) (freeC_safe a.vc np ⟨g, γ⟩ I.look len.symm pre (H0 := hempty) fun _ => .inr ⟨rfl, rfl⟩) C I a pre h
end
#print axioms asm_free_behaves
#print axioms asm_free_static_behaves
end MIR.Cl
