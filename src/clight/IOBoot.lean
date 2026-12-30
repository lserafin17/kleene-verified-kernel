-- SPDX-License-Identifier: Apache-2.0
/-
  Programs with input and output that have static memory of their own: a start function passes a structure or an array, all zero, to an entry
  function of the module, which may call external functions.

  Main theorems: `static_io_behaves` (every behaviour is one of the module, with the same events), `Shows.good` (what follows from facts about the
  module's executions).
-/
import IOSim
import ClightBoot
open FailKAT
namespace MIR.Cl
open MIR MIR.Calls
open CompCert4Lean.Foundation.Numbers.Rocq.Coq (zOfInt Z intOfZ)
open CompCert4Lean.Lib CompCert4Lean.Common CompCert4Lean.Common.Values
open CompCert4Lean.Lib.Maps
open CompCert4Lean.Lib.Coqlib (list_norepet)
open CompCert4Lean.Common.Memory (mem)
open CompCert4Lean.Common.AST (ident cc_default)
open CompCert4Lean.Common.Behaviors (program_behaves program_behavior)
open CompCert4Lean.Cfrontend CompCert4Lean.Cfrontend.Clight
open CompCert4Lean.Cfrontend.Ctypes hiding fundef program
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-- the number of the start function: the first that the other functions leave free; the static memory has the next one -/
def startNX (fs : List function) (X : List Ext) : Nat := fs.length + X.length + helpers.length
/-- the start function: `return entry(&memory);` -/
def startX (fs : List function) (X : List Ext) (mn : Nat) (F : TFn) (T : Ty) : function :=
  { fn_return := cC, fn_callconv := cc_default, fn_params := [], fn_vars := [], fn_temps := [(pos 0, cC)],
    fn_body := .Ssequence
      (.Scall (some (pos 0)) (.Evar (fid mn) (fnTy ⟨fid mn, F.params, F.ret⟩))
        [.Eaddrof (.Evar (fid (startNX fs X + 1)) (cT T)) (.Tpointer (cT T) noattr)])
      (.Sreturn (some (.Etempvar (pos 0) cC))) }
/-- the module, the functions that it declares, a start function and a static `T` -/
def progSX (fs : List function) (X : List Ext) (mn : Nat) (F : TFn) (T : Ty) : Clight.program :=
  { prog_defs := (fid (startNX fs X), .Gfun (.Internal (startX fs X mn F T))) :: (fid (startNX fs X + 1), .Gvar (zeroS T)) :: defsX 0 fs X,
    prog_public := [fid (startNX fs X)], prog_main := fid (startNX fs X),
    prog_types := [], prog_comp_env := _, prog_comp_env_eq := rfl }
theorem defsD_lt : ∀ {X : List Ext} {i x}, x ∈ (defsD i X).map Prod.fst → ∃ j, j < i + (X.length + helpers.length) ∧ x = fid j
  | [], i, x, h => by obtain ⟨j, a, b⟩ := helpers_lt h; exact ⟨j, by simp only [List.length_nil]; omega, b⟩
  | e :: X, i, x, h => by
    simp only [defsD, List.map_cons, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨i, by simp only [List.length_cons]; omega, rfl⟩
    · obtain ⟨j, a, b⟩ := defsD_lt h; exact ⟨j, by simp only [List.length_cons] at a ⊢; omega, b⟩
theorem defsX_lt : ∀ {fs : List function} {X : List Ext} {i x}, x ∈ (defsX i fs X).map Prod.fst → ∃ j, j < i + startNX fs X ∧ x = fid j
  | [], X, i, x, h => by obtain ⟨j, a, b⟩ := defsD_lt h; exact ⟨j, by simp only [startNX, List.length_nil]; omega, b⟩
  | f :: fs, X, i, x, h => by
    simp only [defsX, List.map_cons, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨i, by simp only [startNX, List.length_cons]; omega, rfl⟩
    · obtain ⟨j, a, b⟩ := defsX_lt h; exact ⟨j, by simp only [startNX, List.length_cons] at a ⊢; omega, b⟩

section
variable {xi : ExternalCalls.ExternalCalls} {M : TModule} {X : List Ext} {fs : List function} {mn : Nat} {g : String} {F : TFn} {T : Ty}
theorem bootX_norep : list_norepet ((progSX fs X mn F T).prog_defs.map Prod.fst) := by
  refine .cons _ (fun h => ?_) (.cons _ (fun h => ?_) defsX_norep)
  · rcases List.mem_cons.1 h with h | h
    · have := pos_inj h; omega
    · obtain ⟨j, a, b⟩ := defsX_lt h; have := pos_inj b; omega
  · obtain ⟨j, a, b⟩ := defsX_lt h; have := pos_inj b; omega
theorem bootX_find {id d} (h : (id, d) ∈ (progSX fs X mn F T).prog_defs) :
    ∃ b, Globalenvs.Genv.find_symbol (globalenv (progSX fs X mn F T)).genv_genv id = some b ∧
      Globalenvs.Genv.find_def (globalenv (progSX fs X mn F T)).genv_genv b = some d :=
  (Globalenvs.Genv.find_def_symbol _ _ (program_of_program (progSX fs X mn F T)) _ _).1
    (AST.prog_defmap_norepet _ _ (program_of_program (progSX fs X mn F T)) _ _ bootX_norep h)
theorem bootX_linked (c : compileX halt M X = some fs) : LinkedX halt (globalenv (progSX fs X mn F T)) M X := by
  obtain ⟨⟨h1, h2⟩, c⟩ := ite_some' c
  refine ⟨fun g sg h => ?_, fun i e h => ?_, h1, h2⟩
  · obtain ⟨j, G, a, b, rfl⟩ := sigsFrom_get h
    obtain ⟨cf, k1, k2⟩ := fnsE_get c a
    obtain ⟨bk, q1, q2⟩ := bootX_find (mn := mn) (F := F) (T := T) (.tail _ (.tail _ (defsX_fn (i := 0) (X := X) k1)))
    exact ⟨bk, cf, G, q1, (Globalenvs.Genv.find_funct_ptr_iff _ _ _ _ _).2 q2, decl_look b, rfl, rfl, k2⟩
  · obtain ⟨bk, q1, q2⟩ := bootX_find (mn := mn) (F := F) (T := T) (.tail _ (.tail _ (defsX_ext (i := 0) (fs := fs) h)))
    rw [Nat.zero_add, fnsE_len c] at q1
    exact ⟨bk, q1, (Globalenvs.Genv.find_funct_ptr_iff _ _ _ _ _).2 q2⟩
/-- where the entry function returns to -/
def startXK (fs : List function) (X : List Ext) (mn : Nat) (F : TFn) (T : Ty) (le : temp_env) : cont :=
  .Kcall (some (pos 0)) (startX fs X mn F T) empty_env le (.Kseq (.Sreturn (some (.Etempvar (pos 0) cC))) .Kstop)
theorem bootX_back {ge : genv} {μ : MemMap} {le : temp_env} : Back xi ge μ (.int i32) (startXK fs X mn F T le) := ⟨nofun, fun v cv m V => by
  cases v <;> try exact V.elim
  rename_i r
  refine ⟨r, 3, m, rfl, V.1, ?_⟩
  rw [show cv = .Vint (Cl.I r) from V.2]
  exact .step (.step_returnstate _ _ _ _ _ _ _) (.step (.step_skip_seq _ _ _ _ _ _)
    (.one (.step_return_1 _ _ _ _ _ _ _ _ _ (.eval_Etempvar _ _ _ (PTree.gss _ _ _)) (cast_id (t := i32) m rfl V.1) rfl)))⟩

/-- **A program with input, output and static memory, at the level of Clight.** If the module does nothing undefined when it is started with a `T` full of
    zeros, whatever its external functions answer, then every behaviour of the Clight program is one of the module, with the same events. -/
theorem static_io_behaves (hx : IsIO xi X) (c : compileX halt M X = some fs) (I : IsStatic M mn g F T)
    (nu : ∀ w c, Calls.Runs M.erase (Calls.enter M.erase g (some 0) (zeroH T) (argL [.ptr 0]) []) w c → c ≠ .ub)
    {beh} (h : program_behaves (semantics2 xi (progSX fs X mn F T)) beh) : Shows M.erase X (Calls.enter M.erase g (some 0) (zeroH T) (argL [.ptr 0]) []) beh := by
  have Lk := bootX_linked (mn := mn) (F := F) (T := T) c
  obtain ⟨_, c'⟩ := ite_some' c
  obtain ⟨cf, k1, k2⟩ := fnsE_get c' I.at_
  have Y := facts k2
  obtain ⟨bs, q1, q2⟩ := bootX_find (fs := fs) (X := X) (F := F) (T := T) (mn := mn) (.head _)
  have q2 := (Globalenvs.Genv.find_funct_ptr_iff _ _ _ _ _).2 q2
  obtain ⟨b, d1, d2⟩ := bootX_find (fs := fs) (X := X) (F := F) (T := T) (mn := mn) (.tail _ (.head _))
  cases h with
  | program_goes_initially_wrong no =>
    obtain ⟨m0, h0⟩ := Globalenvs.Genv.init_mem_exists _ _ (program_of_program (progSX fs X mn F T)) (by
      intro id v h
      rcases List.mem_cons.1 h with h | h
      · cases h
      rcases List.mem_cons.1 h with h | h
      · cases h
        exact ⟨⟨⟨zOfInt 0, rfl⟩, trivial⟩, fun i o h => by
          rcases List.mem_cons.1 h with h | h <;> cases h⟩
      · exact absurd h defsX_var)
    exact absurd (.intro bs _ m0 h0 q1 q2 rfl) (no _)
  | program_runs s _ hs hb =>
    obtain ⟨b', f, m0, h0, h1, h2, _⟩ := hs
    cases q1.symm.trans h1
    cases q2.symm.trans h2
    have own : ∃ fn, M.erase.lookup g = some fn := ⟨_, I.look⟩
    -- the start function, up to the call
    obtain ⟨le, st⟩ : ∃ le, Steps xi (globalenv (progSX fs X mn F T)) 3 (.Callstate (.Internal (startX fs X mn F T)) [] .Kstop m0)
        (.Callstate (.Internal cf) [.Vptr b Integers.Ptrofs.zero] (startXK fs X mn F T le) m0) := by
      obtain ⟨bk, r1, r2⟩ := bootX_find (F := F) (T := T) (mn := mn) (.tail _ (.tail _ (defsX_fn (i := 0) (X := X) k1)))
      rw [Nat.zero_add] at r1
      have ft : type_of_function cf = fnTy ⟨fid mn, F.params, F.ret⟩ := by
        unfold type_of_function fnTy; rw [Y.params, hid_types, Y.ret, Y.cc]
      refine ⟨_, .step (.step_internal_function _ _ _ _ empty_env _ m0 ⟨.nil _, .nil _, fun _ _ h => (by cases h), .nil _ _, rfl⟩)
        (.step (.step_seq _ _ _ _ _ _ _) (.one (.step_call _ _ _ _ _ _ _ _ (hidT F.ret ++ F.params.flatMap cTs) (cT F.ret) cc_default (.Vptr bk Integers.Ptrofs.zero)
          _ (.Internal cf) rfl ?_ ?_ ?_ ft)))⟩
      · exact .eval_Elvalue _ _ _ _ _ (.eval_Evar_global _ _ _ (PTree.gempty _ _) r1) (.deref_loc_reference rfl)
      · rw [I.args, I.ret]
        exact .cons _ _ _ _ _ _ _ (.eval_Eaddrof _ _ _ _ (.eval_Evar_global _ _ _ (PTree.gempty _ _) d1)) rfl (.nil)
      · exact (Globalenvs.Genv.find_funct_find_funct_ptr _ _ _ _).trans ((Globalenvs.Genv.find_funct_ptr_iff _ _ _ _ _).2 r2)
    obtain ⟨S1, ⟨n, _, p⟩, ms⟩ := call_ok (xi := xi) (ge := globalenv (progSX fs X mn F T)) (P := halt) (M := decl M X) (μ := sMap b T) (R0 := .int i32)
      (K0 := startXK fs X mn F T le) (D := fun a => a < cells T) (m0 := m0) (hv := []) (cvs := [.Vptr b Integers.Ptrofs.zero]) (vs := [.ptr 0]) (Bs := []) (rp := none) (kF := [])
      (h := zeroH T) (m := m0) (K := startXK fs X mn F T le) rfl (⟨decl_look I.look, k2⟩ : IsFn halt (decl M X) g F cf)
      (by rw [I.args]; exact (show Args (sMap b T) [.ptr T] [.ptr 0] [.Vptr b Integers.Ptrofs.zero] from ⟨⟨b, _, static_ptr I.ok I.agg, rfl⟩, trivial⟩).toV) (by unfold Hid; rw [I.ret]; rfl)
      (.init (static_mem_of I.ok I.size h0 d2) (fun a h => by
        refine Classical.byContradiction fun l => h ?_
        show ((lay T 0)[a]?).map _ = none
        rw [List.getElem?_eq_none (by rw [lay_len]; exact Nat.le_of_not_lt l)]; rfl))
      (by rw [I.ret]; exact ⟨rfl, rfl, rfl, .inr rfl⟩) (enter_decl own) (nu _ _ (.refl _))
    exact shows_of (K0 := startXK fs X mn F T le) rfl bootX_back hx Lk (static_sep I.ok I.size) nu
      (S := .Callstate (.Internal (startX fs X mn F T)) [] .Kstop m0) (D := fun a => a < cells T) (m0 := m0)
      ⟨[], .nil, .inl ⟨_, S1, st.trans p, .inl ⟨_, .refl _, .enter own (fun fr h => by cases h), ms⟩⟩⟩ hb
end

/-- **From facts about the module's executions to the program.** If the module never does anything undefined, never panics and is never silent for long, `P` holds
    of its history at every moment and `Q` of its result, then the program ends with a result and a history as `Q` and `P` say, or goes on for ever with
    infinitely many events, and `P` holds after any number of them. -/
theorem Shows.good {M : Module} {X : List Ext} {c0 : Calls.Cfg} {beh} (h : Shows M X c0 beh) {P : List Ev → Prop} {Q : Int → List Ev → Prop}
    (np : ∀ w, ¬ Calls.Runs M c0 w .panic) (hP : ∀ w c, Calls.Runs M c0 w c → P w) (hQ : ∀ w h s r, Calls.Runs M c0 w (.done h s) → s 0 = .int r → Q r w)
    {r : String → Nat → Nat} (lo : loudOK M r = true) :
    (∃ t w r, beh = .Terminates t (Cl.I r) ∧ EvT X w t ∧ i32.In r ∧ P w ∧ Q r w) ∨ ∃ T, beh = .Reacts T ∧ ∀ n, ∃ w, EvT X w (first T n) ∧ P w := by
  cases h with
  | ends ev r e i => exact .inl ⟨_, _, _, rfl, ev, i, hP _ _ r, hQ _ _ _ _ r e⟩
  | panics _ r => exact absurd r (np _)
  | silent _ _ i q => exact absurd q (loud lo i)
  | reacts q => exact .inr ⟨_, rfl, fun n => let ⟨w, c, ev, r⟩ := q n; ⟨w, ev, hP _ _ r⟩⟩
#print axioms static_io_behaves
#print axioms Shows.good
end MIR.Cl
