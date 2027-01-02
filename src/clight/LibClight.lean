-- SPDX-License-Identifier: Apache-2.0
/-
  Programs that use the library of `Library.lean`, as whole Clight programs.

  `ext`: how its twelve functions are declared in Rust.  `Keeps P beh`: a behaviour that goes on for ever, and at every moment the history of its calls follows the protocol `P` (`Locks.lean`).
  Main theorem: `keeps_clight`: what was verified in the logic with `spec P f I` (`Locks.lean`) holds for every behaviour of the Clight program, whatever the answers of the library are.
-/
import IOSim
import Library
import Locks
open FailKAT
namespace MIR.Cl.Lib
open MIR MIR.Calls MIR.Locks
open CompCert4Lean.Common
open CompCert4Lean.Common.Behaviors (program_behaves program_behavior)
open CompCert4Lean.Cfrontend CompCert4Lean.Cfrontend.Clight
/-- how the functions of the library are declared in Rust -/
def ext : Many.Library.Fn → Ext
  | .get => ⟨"con_get", [], .int i32⟩
  | .put => ⟨"con_put", [.int u8], .unit⟩
  | .recv => ⟨"msg_recv", [], .int u32⟩
  | .send => ⟨"msg_send", [.int u32, .int u32], .int u32⟩
  | .start => ⟨"proc_start", [.int u32], .int u32⟩
  | .exit => ⟨"proc_exit", [], .unit⟩
  | .take => ⟨"msg_take", [], .int u32⟩
  | .whom => ⟨"msg_from", [], .int u32⟩
  | .knock => ⟨"knock", [.int u32], .int u32⟩
  | .hear => ⟨"knocks", [], .int u32⟩
  | .only => ⟨"msg_only", [.int u32], .int u32⟩
  | .wait => ⟨"msg_wait", [.int u32], .int u32⟩
def fns : List Many.Library.Fn := [.get, .put, .recv, .send, .start, .exit, .take, .whom, .knock, .hear, .only, .wait]
theorem fns_all (f : Many.Library.Fn) : f ∈ fns := by cases f <;> decide
/-- all declarations, in this order -/
def exts : List Ext := fns.map ext
/-- **What a program does that keeps to the protocol `P`**, in either language: it goes on for ever, and at every moment the history of its calls follows `P` -/
def Keeps {σ : Type} (P : Proto σ) (beh : program_behavior) : Prop := ∃ T, beh = .Reacts T ∧ ∀ n, ∃ w, EvT exts w (first T n) ∧ P.Ok w
/-- for any specification by which the main function never returns -/
theorem keeps_spec {σ : Type} {P : Proto σ} {xi : ExternalCalls.ExternalCalls} {M : TModule} {fs : List function} {g : String} {F : TFn} {S : ASpec} {r : String → Nat → Nat} (hx : IsIO xi exts) (c : compileX halt M exts = some fs) (m : IsMain M 0 g F)
    (ok : AVC M.erase S 20) (H : HistOK S P.Ok) (γ : S.G g) (pre : S.pre ⟨g, γ⟩ [] hempty []) (np : ∀ r h w, ¬ S.post ⟨g, γ⟩ r h w) (lo : loudOK M.erase r = true) {beh} (h : program_behaves (semantics2 xi (progX fs exts 0)) beh) : Keeps P beh := by
  rcases Cl.io_loud hx c m ok.vc (γ := γ) pre (H.mp _) lo h with ⟨_, _, _, _, _, _, _, p⟩ | ⟨T, e, q⟩
  · exact (np _ _ _ p).elim
  · refine ⟨T, e, fun n => ?_⟩
    obtain ⟨w, ev, q⟩ := q n
    refine ⟨w, ev, ?_⟩
    rcases q with ⟨x, l, h, s, j⟩ | ⟨_, _, p⟩
    · exact (cond_hist H 20).2 _ _ _ _ j
    · exact (np _ _ _ p).elim
theorem keeps_clight {σ : Type} {P : Proto σ} {xi : ExternalCalls.ExternalCalls} {M : TModule} {fs : List function} {g : String} {F : TFn} {I} {r : String → Nat → Nat} (hx : IsIO xi exts) (c : compileX halt M exts = some fs) (m : IsMain M 0 g F)
    (ok : AVC M.erase (spec P g I) 20) (H : HistOK (spec P g I) P.Ok) (lo : loudOK M.erase r = true) {beh} (h : program_behaves (semantics2 xi (progX fs exts 0)) beh) : Keeps P beh :=
  keeps_spec hx c m ok H .main ⟨rfl, rfl, rfl, rfl⟩ (fun _ _ _ p => p) lo h
#print axioms keeps_clight
end MIR.Cl.Lib
