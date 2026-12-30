-- SPDX-License-Identifier: LicenseRef-INRIA-CompCert
/-
  Programs with input and output, down to x86-64 assembly.
  This file depends on code under INRIA's non-commercial license (see ../README.md).

  Main theorems: `asm_io_behaves`, `asm_io_verified`, `asm_io_loud` for all programs, `asm_static_io_behaves` for those with static memory;
  `echo_asm`, `filter_asm` for the programs of Echo.lean and `tty_asm` for that of Tty.lean.
-/
import AsmLink
import EchoClight
import TtyClight
open FailKAT
namespace MIR.Cl
open MIR MIR.Calls
open CompCert4Lean CompCert4Lean.Common
open CompCert4Lean.Common.Behaviors (program_behaves)
set_option linter.unusedVariables false

section
variable {complete : Bool} {cfg : Config.CompilerConfig} {sel : Backend.Selection.SelectionOracle}
  {inl : Backend.Inlining.InliningConfig} {ra : Backend.Allocation.RegallocOracle} {en : Backend.Linearize.EnumerationService}
  {xi : ExternalCalls.ExternalCalls} {M : TModule} {X : List Ext} {mn : Nat} {g : String} {F : TFn} {tp : X86.Asm.program}
/-- `tp` is what the compiler makes of the module and the functions that it declares -/
def CompiledX (complete : Bool) (cfg : Config.CompilerConfig) (sel : Backend.Selection.SelectionOracle)
    (inl : Backend.Inlining.InliningConfig) (ra : Backend.Allocation.RegallocOracle) (en : Backend.Linearize.EnumerationService)
    (M : TModule) (X : List Ext) (mn : Nat) (tp : X86.Asm.program) : Prop :=
  ∃ fs, compileX halt M X = some fs ∧ Driver.Compiler.transf_clight2_program complete cfg sel inl ra en (progX fs X mn) = .OK tp
theorem asm_from {p : Cfrontend.Clight.program} (c : Driver.Compiler.transf_clight2_program complete cfg sel inl ra en p = .OK tp)
    (nw : ∀ {b}, program_behaves (Cfrontend.Clight.semantics2 xi p) b → ∀ t, b ≠ .Goes_wrong t)
    {beh} (h : program_behaves (X86.Asm.semantics cfg xi tp) beh) : program_behaves (Cfrontend.Clight.semantics2 xi p) beh := by
  obtain ⟨b, hb, im⟩ := asm_prog c h
  rcases im with rfl | ⟨t, rfl, _⟩
  · exact hb
  · exact absurd rfl (nw hb t)
/-- **Every behaviour of the assembly is one of the module**, with the same events, if the module does nothing undefined. -/
theorem asm_io_behaves (hx : IsIO xi X) (C : CompiledX complete cfg sel inl ra en M X mn tp) (I : IsMain M mn g F)
    (nu : ∀ w c, Calls.Runs M.erase (Calls.enter M.erase g (some 0) hempty (argL []) []) w c → c ≠ .ub)
    {beh} (h : program_behaves (X86.Asm.semantics cfg xi tp) beh) : Shows M.erase X (Calls.enter M.erase g (some 0) hempty (argL []) []) beh := by
  obtain ⟨fs, c, t⟩ := C
  exact io_behaves hx c I nu (asm_from t (fun hb t e => by subst e; cases io_behaves hx c I nu hb) h)
/-- **From the Kleene algebra to assembly, with input and output.** See `io_verified`. -/
theorem asm_io_verified (hx : IsIO xi X) (C : CompiledX complete cfg sel inl ra en M X mn tp) (I : IsMain M mn g F) {S : Spec} (vc : Calls.VC M.erase S) {γ : S.G g}
    (pre : S.pre ⟨g, γ⟩ [] hempty []) {beh} (h : program_behaves (X86.Asm.semantics cfg xi tp) beh) :
    (∃ t w r h1, beh = .Terminates t (Cl.I r) ∧ EvT X w t ∧ i32.In r ∧ S.post ⟨g, γ⟩ (.int r) h1 w) ∨
    (∃ t w, beh = .Diverges t ∧ EvT X w t ∧ (S.mp ⟨g, γ⟩ ∨ ∃ c, Calls.Runs M.erase (Calls.enter M.erase g (some 0) hempty (argL []) []) w c ∧
      ∃ r : Calls.InfRun M.erase c, ∀ n, r.e n = [])) ∨
    (∃ T, beh = .Reacts T ∧ ∀ n, ∃ w, EvT X w (first T n) ∧ ((∃ x l h s, S.J x l h s w) ∨ ∃ r h, S.post ⟨g, γ⟩ r h w)) := by
  obtain ⟨fs, c, t⟩ := C
  exact io_verified hx c I vc pre (asm_from t (fun hb t e => by
    subst e; rcases io_verified hx c I vc pre hb with ⟨_, _, _, _, e, _⟩ | ⟨_, _, e, _⟩ | ⟨_, e, _⟩ <;> cases e) h)
/-- the same for a program that is never silent for long and may not panic -/
theorem asm_io_loud (hx : IsIO xi X) (C : CompiledX complete cfg sel inl ra en M X mn tp) (I : IsMain M mn g F) {S : Spec} (vc : Calls.VC M.erase S) {γ : S.G g}
    (pre : S.pre ⟨g, γ⟩ [] hempty []) (np : ¬ S.mp ⟨g, γ⟩) {r : String → Nat → Nat} (lo : loudOK M.erase r = true) {beh} (h : program_behaves (X86.Asm.semantics cfg xi tp) beh) :
    (∃ t w r h1, beh = .Terminates t (Cl.I r) ∧ EvT X w t ∧ i32.In r ∧ S.post ⟨g, γ⟩ (.int r) h1 w) ∨
    (∃ T, beh = .Reacts T ∧ ∀ n, ∃ w, EvT X w (first T n) ∧ ((∃ x l h s, S.J x l h s w) ∨ ∃ r h, S.post ⟨g, γ⟩ r h w)) := by
  obtain ⟨fs, c, t⟩ := C
  exact io_loud hx c I vc pre np lo (asm_from t (fun hb t e => by
    subst e; rcases io_verified hx c I vc pre hb with ⟨_, _, _, _, e, _⟩ | ⟨_, _, e, _⟩ | ⟨_, e, _⟩ <;> cases e) h)

open MIR.Echo in
/-- **`echo` in assembly**, for any answers of the environment: it never ends, fails or falls silent, and at any moment it has written what it has read, zeros
    left out, except possibly for the last input. -/
theorem echo_asm (hx : IsIO xi Echo.exts) (C : CompiledX complete cfg sel inl ra en Echo.progT Echo.exts 0 tp) {beh} (h : program_behaves (X86.Asm.semantics cfg xi tp) beh) :
    ∃ T, beh = .Reacts T ∧ ∀ n, ∃ w o, EvT Echo.exts w (first T n) ∧ EchoH o w ∧ (answers "dev_read" w).filter (· ≠ 0) = written "dev_write" w ++ o.toList := by
  obtain ⟨fs, c, t⟩ := C
  obtain ⟨T, e, q⟩ := Echo.echo_clight hx c (asm_from t (fun hb t e => by subst e; obtain ⟨_, e, _⟩ := Echo.echo_clight hx c hb; cases e) h)
  exact ⟨T, e, fun n => let ⟨w, o, ev, h⟩ := q n; ⟨w, o, ev, h, h.io⟩⟩
open MIR.Echo in
/-- **`filter` in assembly**: it ends with exit code 0 as soon as an answer is negative, and until then it goes on; at any moment it has written what it has read, in
    capitals, except possibly for the last input. -/
theorem filter_asm (hx : IsIO xi Echo.exts) (C : CompiledX complete cfg sel inl ra en Echo.progT Echo.exts 2 tp) {beh} (h : program_behaves (X86.Asm.semantics cfg xi tp) beh) :
    (∃ t w k, beh = .Terminates t (Cl.I 0) ∧ k < 0 ∧ EvT Echo.exts (w ++ [("con_get", [], k)]) t ∧ FiltH none w ∧ (answers "con_get" w).map conv = written "con_put" w) ∨
    ∃ T, beh = .Reacts T ∧ ∀ n, ∃ w o, EvT Echo.exts w (first T n) ∧ FiltH o w ∧ (answers "con_get" w).map conv = written "con_put" w ++ o.toList.map conv := by
  obtain ⟨fs, c, t⟩ := C
  rcases Echo.filter_clight hx c (asm_from t (fun hb t e => by subst e; rcases Echo.filter_clight hx c hb with ⟨_, _, e, _⟩ | ⟨_, e, _⟩ <;> cases e) h) with
    ⟨t, _, e, ev, w, k, neg, h, rfl⟩ | ⟨T, e, q⟩
  · exact .inl ⟨t, w, k, e, neg, ev, h, by simpa using h.io⟩
  · exact .inr ⟨T, e, fun n => let ⟨w, o, ev, h⟩ := q n; ⟨w, o, ev, h, h.io⟩⟩

/-- `tp` is what the compiler makes of the module, the functions that it declares, and a start function that passes a static `T`, all zeros -/
def CompiledSX (complete : Bool) (cfg : Config.CompilerConfig) (sel : Backend.Selection.SelectionOracle)
    (inl : Backend.Inlining.InliningConfig) (ra : Backend.Allocation.RegallocOracle) (en : Backend.Linearize.EnumerationService)
    (M : TModule) (X : List Ext) (mn : Nat) (F : TFn) (T : Ty) (tp : X86.Asm.program) : Prop :=
  ∃ fs, compileX halt M X = some fs ∧ Driver.Compiler.transf_clight2_program complete cfg sel inl ra en (progSX fs X mn F T) = .OK tp
/-- **Every behaviour of the assembly is one of the module**, with the same events, for programs with static memory. -/
theorem asm_static_io_behaves {T : Ty} (hx : IsIO xi X) (C : CompiledSX complete cfg sel inl ra en M X mn F T tp) (I : IsStatic M mn g F T)
    (nu : ∀ w c, Calls.Runs M.erase (Calls.enter M.erase g (some 0) (zeroH T) (argL [.ptr 0]) []) w c → c ≠ .ub)
    {beh} (h : program_behaves (X86.Asm.semantics cfg xi tp) beh) : Shows M.erase X (Calls.enter M.erase g (some 0) (zeroH T) (argL [.ptr 0]) []) beh := by
  obtain ⟨fs, c, t⟩ := C
  exact static_io_behaves hx c I nu (asm_from t (fun hb t e => by subst e; cases static_io_behaves hx c I nu hb) h)
/-- **The line editor in assembly**, with its static buffer, whatever is typed: it ends with exit code 0 after a negative answer, or it goes on for ever; it
    never fails and never falls silent; at every moment it has written the beginning of what the specification says about the input so far, and all of it
    whenever it asks for more input and at the end. -/
theorem tty_asm (hx : IsIO xi Tty.exts) (C : CompiledSX complete cfg sel inl ra en Tty.progT Tty.exts 1 Tty.entry Tty.Buf tp) {beh}
    (h : program_behaves (X86.Asm.semantics cfg xi tp) beh) : Tty.Edits beh := by
  obtain ⟨fs, c, t⟩ := C
  exact Tty.tty_clight hx c (asm_from t (fun hb t e => by subst e; rcases Tty.tty_clight hx c hb with ⟨_, _, e, _⟩ | ⟨_, e, _⟩ <;> cases e) h)
end
#print axioms asm_static_io_behaves
#print axioms tty_asm
#print axioms asm_io_behaves
#print axioms asm_io_verified
#print axioms asm_io_loud
#print axioms echo_asm
#print axioms filter_asm
end MIR.Cl
