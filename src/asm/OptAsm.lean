-- SPDX-License-Identifier: LicenseRef-INRIA-CompCert
/-
  Optimized Core MIR, down to x86-64 assembly.  Depends on code under INRIA's non-commercial license (see
  ../README.md).

    asm_opt_behaves, asm_opt_terminates, asm_opt_static_behaves, asm_opt_static_terminates
                          verify the original, compile the optimized module
    asm_opt_same, asm_opt_static_same
                          no specification: the assembly of the optimized module and that of the original have the
                          same behaviours, if `main` has no undefined behaviour
    asm_ref_behaves, ...  the same for refinement from the start of the program only (`TRefinesAt`), from which
                          the theorems above follow; CheckAsm.lean uses them
-/
import AsmLink
import OptClight
open FailKAT
namespace MIR.Cl
open MIR MIR.Calls
open CompCert4Lean CompCert4Lean.Common
open CompCert4Lean.Common.Events (E0)
open CompCert4Lean.Common.Behaviors (program_behaves)
set_option linter.unusedVariables false

section
variable {complete complete' : Bool} {cfg cfg' : Config.CompilerConfig} {sel sel' : Backend.Selection.SelectionOracle}
  {inl inl' : Backend.Inlining.InliningConfig} {ra ra' : Backend.Allocation.RegallocOracle} {en en' : Backend.Linearize.EnumerationService}
  {xi : ExternalCalls.ExternalCalls} {M M' : TModule} {S : ASpec} {N : Nat} {mn : Nat} {g : String} {F : TFn}
  {γ : S.G g} {tp tp' : X86.Asm.program} {T : Ty}
/-- **Verified, optimized, compiled.** `M` is verified; `M'` is any refinement of it, such as
    `optC halt M`; `tp` is the assembly of `M'`.  The conclusion is that of `asm_behaves`. -/
theorem asm_ref_behaves (R : TRefinesAt M' M (mainA g)) (C : Compiled complete cfg sel inl ra en M' mn tp) (I : IsMain M mn g F)
    (a : AVC M.erase S N) (pre : S.pre ⟨g, γ⟩ [] hempty []) {beh} (h : program_behaves (X86.Asm.semantics cfg xi tp) beh) :
    (∃ r h1', beh = .Terminates E0 (Cl.I r) ∧ i32.In r ∧ S.post ⟨g, γ⟩ (.int r) h1' []) ∨ beh = .Diverges E0 := by
  obtain ⟨F', I'⟩ := R.isMain I
  exact asm_behaves_of (γ := γ) C I' (C.elim fun _ c => R.main_does c.1 I a pre) pre h
theorem asm_opt_behaves (R : TRefines M' M) (C : Compiled complete cfg sel inl ra en M' mn tp) (I : IsMain M mn g F)
    (a : AVC M.erase S N) (pre : S.pre ⟨g, γ⟩ [] hempty []) {beh} (h : program_behaves (X86.Asm.semantics cfg xi tp) beh) :
    (∃ r h1', beh = .Terminates E0 (Cl.I r) ∧ i32.In r ∧ S.post ⟨g, γ⟩ (.int r) h1' []) ∨ beh = .Diverges E0 := asm_ref_behaves (γ := γ) (R.at _ _ _) C I a pre h
/-- a run of the original gives the exit code of the optimized assembly -/
theorem asm_ref_terminates (R : TRefinesAt M' M (mainA g)) (C : Compiled complete cfg sel inl ra en M' mn tp) (I : IsMain M mn g F) {h s} {r : Int}
    (run : Calls.Runs M.erase (main0 M g) [] (.done h s)) (e : s 0 = .int r)
    {beh} (hb : program_behaves (X86.Asm.semantics cfg xi tp) beh) : beh = .Terminates E0 (Cl.I r) := by
  obtain ⟨F', I'⟩ := R.isMain I
  exact asm_terminates C I' ((R.ref.halts_iff (c := .done h s) trivial).2 run) e hb
theorem asm_opt_terminates (R : TRefines M' M) (C : Compiled complete cfg sel inl ra en M' mn tp) (I : IsMain M mn g F) {h s} {r : Int}
    (run : Calls.Runs M.erase (main0 M g) [] (.done h s)) (e : s 0 = .int r)
    {beh} (hb : program_behaves (X86.Asm.semantics cfg xi tp) beh) : beh = .Terminates E0 (Cl.I r) := asm_ref_terminates (R.at _ _ _) C I run e hb
/-- the same for a kernel with static memory -/
theorem asm_ref_static_behaves (R : TRefinesAt M' M (staticA g T)) (C : CompiledStatic complete cfg sel inl ra en M' mn F T tp) (I : IsStatic M mn g F T)
    (a : AVC M.erase S N) (pre : S.pre ⟨g, γ⟩ [.ptr 0] (zeroH T) []) {beh} (h : program_behaves (X86.Asm.semantics cfg xi tp) beh) :
    (∃ r, beh = .Terminates E0 (Cl.I r) ∧ i32.In r ∧ ∃ h1', S.post ⟨g, γ⟩ (.int r) h1' []) ∨ beh = .Diverges E0 := by
  obtain ⟨F', I', q⟩ := R.isStatic I
  have C' : CompiledStatic complete cfg sel inl ra en M' mn F' T tp := let ⟨fs, c, t⟩ := C; ⟨fs, c, by rw [q]; exact t⟩
  exact asm_static_behaves_of (γ := γ) C' I' (C.elim fun _ c => R.static_does c.1 I a pre) pre h
theorem asm_opt_static_behaves (R : TRefines M' M) (C : CompiledStatic complete cfg sel inl ra en M' mn F T tp) (I : IsStatic M mn g F T)
    (a : AVC M.erase S N) (pre : S.pre ⟨g, γ⟩ [.ptr 0] (zeroH T) []) {beh} (h : program_behaves (X86.Asm.semantics cfg xi tp) beh) :
    (∃ r, beh = .Terminates E0 (Cl.I r) ∧ i32.In r ∧ ∃ h1', S.post ⟨g, γ⟩ (.int r) h1' []) ∨ beh = .Diverges E0 := asm_ref_static_behaves (γ := γ) (R.at _ _ _) C I a pre h
theorem asm_ref_static_terminates (R : TRefinesAt M' M (staticA g T)) (C : CompiledStatic complete cfg sel inl ra en M' mn F T tp) (I : IsStatic M mn g F T)
    {h s} {r : Int} (run : Calls.Runs M.erase (static0 M g T) [] (.done h s)) (e : s 0 = .int r)
    {beh} (hb : program_behaves (X86.Asm.semantics cfg xi tp) beh) : beh = .Terminates E0 (Cl.I r) := by
  obtain ⟨F', I', q⟩ := R.isStatic I
  have C' : CompiledStatic complete cfg sel inl ra en M' mn F' T tp := let ⟨fs, c, t⟩ := C; ⟨fs, c, by rw [q]; exact t⟩
  exact asm_static_terminates C' I' ((R.ref.halts_iff (c := .done h s) trivial).2 run) e hb
theorem asm_opt_static_terminates (R : TRefines M' M) (C : CompiledStatic complete cfg sel inl ra en M' mn F T tp) (I : IsStatic M mn g F T)
    {h s} {r : Int} (run : Calls.Runs M.erase (static0 M g T) [] (.done h s)) (e : s 0 = .int r)
    {beh} (hb : program_behaves (X86.Asm.semantics cfg xi tp) beh) : beh = .Terminates E0 (Cl.I r) := asm_ref_static_terminates (R.at _ _ _) C I run e hb

/-- if a Clight program has one possible behaviour, and it isn't undefined, so has its assembly -/
theorem asm_one {p : Cfrontend.Clight.program} {b} (c : Driver.Compiler.transf_clight2_program complete cfg sel inl ra en p = .OK tp)
    (nw : b = .Diverges E0 ∨ ∃ r, b = .Terminates E0 (Cl.I r)) (H : ∀ beh, program_behaves (Cfrontend.Clight.semantics2 xi p) beh → beh = b)
    (beh) (h : program_behaves (X86.Asm.semantics cfg xi tp) beh) : beh = b := by
  obtain ⟨b', hb, im⟩ := asm_prog c h
  cases H _ hb
  rcases im with e | ⟨t, e, _⟩
  · exact e.symm
  · rcases nw with rfl | ⟨r, rfl⟩ <;> cases e
/-- **Optimizing changes nothing that can be observed**, down to assembly, and nothing has to be verified except
    that `main` has no undefined behaviour.  `tp` comes from the module, `tp'` from the optimized
    one, and the compiler may use other options and heuristics for each. -/
theorem asm_ref_same (R : TRefinesAt M' M (mainA g)) (C : Compiled complete cfg sel inl ra en M mn tp) (C' : Compiled complete' cfg' sel' inl' ra' en' M' mn tp')
    (I : IsMain M mn g F) (nu : ∀ w, ¬ Calls.Runs M.erase (main0 M g) w .ub) {beh} :
    program_behaves (X86.Asm.semantics cfg' xi tp') beh ↔ program_behaves (X86.Asm.semantics cfg xi tp) beh := by
  obtain ⟨fs, c, t⟩ := C; obtain ⟨fs', c', t'⟩ := C'
  obtain ⟨b, nw, h', h⟩ := R.main_one (xi := xi) c c' I nu
  exact same_of (asm_one t' nw h') (asm_one t nw h)
theorem asm_opt_same (R : TRefines M' M) (C : Compiled complete cfg sel inl ra en M mn tp) (C' : Compiled complete' cfg' sel' inl' ra' en' M' mn tp')
    (I : IsMain M mn g F) (nu : ∀ w, ¬ Calls.Runs M.erase (main0 M g) w .ub) {beh} :
    program_behaves (X86.Asm.semantics cfg' xi tp') beh ↔ program_behaves (X86.Asm.semantics cfg xi tp) beh := asm_ref_same (R.at _ _ _) C C' I nu
theorem asm_ref_static_same (R : TRefinesAt M' M (staticA g T)) (C : CompiledStatic complete cfg sel inl ra en M mn F T tp)
    (C' : CompiledStatic complete' cfg' sel' inl' ra' en' M' mn F T tp') (I : IsStatic M mn g F T)
    (nu : ∀ w, ¬ Calls.Runs M.erase (static0 M g T) w .ub) {beh} :
    program_behaves (X86.Asm.semantics cfg' xi tp') beh ↔ program_behaves (X86.Asm.semantics cfg xi tp) beh := by
  obtain ⟨fs, c, t⟩ := C; obtain ⟨fs', c', t'⟩ := C'
  obtain ⟨b, nw, h', h⟩ := R.static_one (xi := xi) c c' I nu
  exact same_of (asm_one t' nw h') (asm_one t nw h)
theorem asm_opt_static_same (R : TRefines M' M) (C : CompiledStatic complete cfg sel inl ra en M mn F T tp)
    (C' : CompiledStatic complete' cfg' sel' inl' ra' en' M' mn F T tp') (I : IsStatic M mn g F T)
    (nu : ∀ w, ¬ Calls.Runs M.erase (static0 M g T) w .ub) {beh} :
    program_behaves (X86.Asm.semantics cfg' xi tp') beh ↔ program_behaves (X86.Asm.semantics cfg xi tp) beh := asm_ref_static_same (R.at _ _ _) C C' I nu
end

#print axioms asm_opt_behaves
#print axioms asm_opt_terminates
#print axioms asm_opt_static_behaves
#print axioms asm_opt_static_terminates
#print axioms asm_opt_same
#print axioms asm_opt_static_same
end MIR.Cl
