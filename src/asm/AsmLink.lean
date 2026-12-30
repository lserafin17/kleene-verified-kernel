-- SPDX-License-Identifier: LicenseRef-INRIA-CompCert
/-
  The last link: from Clight to x86-64 assembly, by CompCert4Lean's compiler theorem.
  This file depends on code under INRIA's non-commercial license (see ../README.md).

  Main theorems: `asm_behaves`, `asm_terminates` for programs whose `main` has no arguments,
  `asm_static_behaves`, `asm_static_terminates` for kernels started with a static structure or array,
  and `asm_boot_behaves`, `asm_boot_terminates` for a static array of integers.
-/
import ClightMain
import ClightBoot
import CompCert4Lean.Driver.ClightCompiler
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
  {xi : ExternalCalls.ExternalCalls} {M : TModule} {S : ASpec} {N : Nat} {fs : List Cfrontend.Clight.function} {mn : Nat} {g : String} {F : TFn}
  {γ : S.G g} {tp : X86.Asm.program}
/-- `tp` is what the compiler makes of the module.  Its heuristics (register allocation and so on)
    are arbitrary: they are checked, not trusted. -/
def Compiled (complete : Bool) (cfg : Config.CompilerConfig) (sel : Backend.Selection.SelectionOracle)
    (inl : Backend.Inlining.InliningConfig) (ra : Backend.Allocation.RegallocOracle) (en : Backend.Linearize.EnumerationService)
    (M : TModule) (mn : Nat) (tp : X86.Asm.program) : Prop :=
  ∃ fs, compile halt M = some fs ∧
    Driver.Compiler.transf_clight2_program complete cfg sel inl ra en (progE fs mn) = .OK tp

theorem asm_prog {p : Cfrontend.Clight.program} (c : Driver.Compiler.transf_clight2_program complete cfg sel inl ra en p = .OK tp)
    {beh} (h : program_behaves (X86.Asm.semantics cfg xi tp) beh) :
    ∃ b, program_behaves (Cfrontend.Clight.semantics2 xi p) b ∧ Behaviors.behavior_improves b beh :=
  Behaviors.backward_simulation_behavior_improves _ _
    (Driver.Compiler.transf_clight2_program_correct complete cfg sel inl ra en xi p tp c) beh h
theorem asm_clight (c : Driver.Compiler.transf_clight2_program complete cfg sel inl ra en (progE fs mn) = .OK tp)
    {beh} (h : program_behaves (X86.Asm.semantics cfg xi tp) beh) :
    ∃ b, program_behaves (Cfrontend.Clight.semantics2 xi (progE fs mn)) b ∧ Behaviors.behavior_improves b beh :=
  Behaviors.backward_simulation_behavior_improves _ _
    (Driver.Compiler.transf_clight2_program_correct complete cfg sel inl ra en xi (progE fs mn) tp c) beh h

/-- **From the Kleene algebra to assembly.** Take a Rust module verified with the logic, whose
    `main` takes no arguments and returns an `i32`, and compile it.  Whatever the assembly program
    does, it is one of two things: it ends without any event, with an exit code that satisfies
    `main`'s postcondition, or it runs forever, silently. -/
theorem asm_behaves_of (C : Compiled complete cfg sel inl ra en M mn tp) (I : IsMain M mn g F) (a : Does M.erase S ⟨g, γ⟩ [] hempty hempty)
    (pre : S.pre ⟨g, γ⟩ [] hempty []) {beh} (h : program_behaves (X86.Asm.semantics cfg xi tp) beh) :
    (∃ r h1', beh = .Terminates E0 (Cl.I r) ∧ i32.In r ∧ S.post ⟨g, γ⟩ (.int r) h1' []) ∨ beh = .Diverges E0 := by
  obtain ⟨fs, c, t⟩ := C
  obtain ⟨b, hb, im⟩ := asm_clight t h
  have B := main_behaves_of (γ := γ) c I a pre hb
  rcases im with rfl | ⟨t, rfl, _⟩
  · exact B
  · rcases B with ⟨_, _, e, _⟩ | e <;> cases e
/-- the same from verification conditions -/
theorem asm_behaves (C : Compiled complete cfg sel inl ra en M mn tp) (I : IsMain M mn g F) (a : AVC M.erase S N)
    (pre : S.pre ⟨g, γ⟩ [] hempty []) {beh} (h : program_behaves (X86.Asm.semantics cfg xi tp) beh) :
    (∃ r h1', beh = .Terminates E0 (Cl.I r) ∧ i32.In r ∧ S.post ⟨g, γ⟩ (.int r) h1' []) ∨ beh = .Diverges E0 :=
  asm_behaves_of (γ := γ) C I (C.elim fun _ c => main_does c.1 I a pre) pre h
/-- If `main` is known to end with result `r`, then so does the assembly program, always. -/
theorem asm_terminates (C : Compiled complete cfg sel inl ra en M mn tp) (I : IsMain M mn g F) {h s} {r : Int}
    (run : Calls.Runs M.erase (Calls.enter M.erase g (some 0) hempty (argL []) []) [] (.done h s)) (e : s 0 = .int r)
    {beh} (hb : program_behaves (X86.Asm.semantics cfg xi tp) beh) : beh = .Terminates E0 (Cl.I r) := by
  obtain ⟨fs, c, t⟩ := C
  obtain ⟨b, hb, im⟩ := asm_clight t hb
  cases main_terminates c I run e hb
  rcases im with rfl | ⟨t, e, _⟩
  · rfl
  · cases e

/-- `tp` is what the compiler makes of the module together with the start function, which passes a
    static array of `n` zeros of type `t` to function number `mn`. -/
def CompiledBoot (complete : Bool) (cfg : Config.CompilerConfig) (sel : Backend.Selection.SelectionOracle)
    (inl : Backend.Inlining.InliningConfig) (ra : Backend.Allocation.RegallocOracle) (en : Backend.Linearize.EnumerationService)
    (M : TModule) (mn : Nat) (F : TFn) (t : ITy) (n : Nat) (tp : X86.Asm.program) : Prop :=
  ∃ fs, compile halt M = some fs ∧
    Driver.Compiler.transf_clight2_program complete cfg sel inl ra en (progB fs mn F t n) = .OK tp
variable {t : ITy} {n : Nat}
/-- **A verified kernel with memory of its own, in assembly.** Whatever it does, it ends without any
    event, with an exit code that satisfies the entry function's postcondition, or it runs forever,
    silently. -/
theorem asm_boot_behaves (C : CompiledBoot complete cfg sel inl ra en M mn F t n tp) (I : IsEntry M mn g F t n) (a : AVC M.erase S N)
    (pre : S.pre ⟨g, γ⟩ [.ptr 0] (bootHeap n) []) {beh} (h : program_behaves (X86.Asm.semantics cfg xi tp) beh) :
    (∃ r, beh = .Terminates E0 (Cl.I r) ∧ i32.In r ∧ ∃ h1', S.post ⟨g, γ⟩ (.int r) h1' []) ∨ beh = .Diverges E0 := by
  obtain ⟨fs, c, t⟩ := C
  obtain ⟨b, hb, im⟩ := asm_prog t h
  have B := boot_behaves (γ := γ) c I a pre hb
  rcases im with rfl | ⟨t, rfl, _⟩
  · exact B
  · rcases B with ⟨_, e, _⟩ | e <;> cases e
theorem asm_boot_terminates (C : CompiledBoot complete cfg sel inl ra en M mn F t n tp) (I : IsEntry M mn g F t n) {h s} {r : Int}
    (run : Calls.Runs M.erase (Calls.enter M.erase g (some 0) (bootHeap n) (argL [.ptr 0]) []) [] (.done h s)) (e : s 0 = .int r)
    {beh} (hb : program_behaves (X86.Asm.semantics cfg xi tp) beh) : beh = .Terminates E0 (Cl.I r) := by
  obtain ⟨fs, c, t⟩ := C
  obtain ⟨b, hb, im⟩ := asm_prog t hb
  cases boot_terminates c I run e hb
  rcases im with rfl | ⟨t, e, _⟩
  · rfl
  · cases e

/-- `tp` is what the compiler makes of the module together with the start function, which passes a
    static `T`, all zeros, to function number `mn`. -/
def CompiledStatic (complete : Bool) (cfg : Config.CompilerConfig) (sel : Backend.Selection.SelectionOracle)
    (inl : Backend.Inlining.InliningConfig) (ra : Backend.Allocation.RegallocOracle) (en : Backend.Linearize.EnumerationService)
    (M : TModule) (mn : Nat) (F : TFn) (T : Ty) (tp : X86.Asm.program) : Prop :=
  ∃ fs, compile halt M = some fs ∧
    Driver.Compiler.transf_clight2_program complete cfg sel inl ra en (progS fs mn F T) = .OK tp
variable {T : Ty}
/-- **A verified kernel with a static structure, in assembly.** As `asm_boot_behaves`. -/
theorem asm_static_behaves_of (C : CompiledStatic complete cfg sel inl ra en M mn F T tp) (I : IsStatic M mn g F T) (a : Does M.erase S ⟨g, γ⟩ [.ptr 0] hempty (zeroH T))
    (pre : S.pre ⟨g, γ⟩ [.ptr 0] (zeroH T) []) {beh} (h : program_behaves (X86.Asm.semantics cfg xi tp) beh) :
    (∃ r, beh = .Terminates E0 (Cl.I r) ∧ i32.In r ∧ ∃ h1', S.post ⟨g, γ⟩ (.int r) h1' []) ∨ beh = .Diverges E0 := by
  obtain ⟨fs, c, t⟩ := C
  obtain ⟨b, hb, im⟩ := asm_prog t h
  have B := static_behaves_of (γ := γ) c I a pre hb
  rcases im with rfl | ⟨t, rfl, _⟩
  · exact B
  · rcases B with ⟨_, e, _⟩ | e <;> cases e
/-- the same from verification conditions -/
theorem asm_static_behaves (C : CompiledStatic complete cfg sel inl ra en M mn F T tp) (I : IsStatic M mn g F T) (a : AVC M.erase S N)
    (pre : S.pre ⟨g, γ⟩ [.ptr 0] (zeroH T) []) {beh} (h : program_behaves (X86.Asm.semantics cfg xi tp) beh) :
    (∃ r, beh = .Terminates E0 (Cl.I r) ∧ i32.In r ∧ ∃ h1', S.post ⟨g, γ⟩ (.int r) h1' []) ∨ beh = .Diverges E0 :=
  asm_static_behaves_of (γ := γ) C I (C.elim fun _ c => static_does c.1 I a pre) pre h
theorem asm_static_terminates (C : CompiledStatic complete cfg sel inl ra en M mn F T tp) (I : IsStatic M mn g F T) {h s} {r : Int}
    (run : Calls.Runs M.erase (Calls.enter M.erase g (some 0) (zeroH T) (argL [.ptr 0]) []) [] (.done h s)) (e : s 0 = .int r)
    {beh} (hb : program_behaves (X86.Asm.semantics cfg xi tp) beh) : beh = .Terminates E0 (Cl.I r) := by
  obtain ⟨fs, c, t⟩ := C
  obtain ⟨b, hb, im⟩ := asm_prog t hb
  cases static_terminates c I run e hb
  rcases im with rfl | ⟨t, e, _⟩
  · rfl
  · cases e
end
#print axioms asm_static_behaves
#print axioms asm_static_terminates
#print axioms asm_boot_behaves
#print axioms asm_boot_terminates
#print axioms asm_behaves
#print axioms asm_terminates
end MIR.Cl
