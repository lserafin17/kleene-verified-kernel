-- SPDX-License-Identifier: Apache-2.0
/-
  Starting a kernel.  The start function passes static memory, all zeros, to an entry function of the
  verified module, and returns its result as the exit code.  So whole programs can have memory of
  their own: a structure or an array.

  Main theorems: `static_behaves`, `static_terminates`, and for arrays of integers (special cases)
  `boot_behaves`, `boot_terminates`.
-/
import ClightMain
import Layout
open FailKAT
namespace MIR.Cl
open MIR MIR.Calls
open CompCert4Lean.Foundation.Numbers.Rocq.Coq (zOfInt posOfNat posToNat positive Z intOfZ intOfZ_injective zOfInt_intOfZ)
open CompCert4Lean.Lib CompCert4Lean.Common CompCert4Lean.Common.Values
open CompCert4Lean.Lib.Integers (ptrofs)
open CompCert4Lean.Lib.Maps
open CompCert4Lean.Lib.Coqlib (list_norepet)
open CompCert4Lean.Common.Memory (mem)
open CompCert4Lean.Common.AST (ident cc_default)
open CompCert4Lean.Common.Events (E0 trace)
open CompCert4Lean.Common.Behaviors (program_behaves program_behavior state_behaves)
open CompCert4Lean.Cfrontend CompCert4Lean.Cfrontend.Clight
open CompCert4Lean.Cfrontend.Ctypes hiding fundef program
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! ## What a program does, from what its start state does -/
section
variable {xi : ExternalCalls.ExternalCalls} {p : Clight.program} {S0 : state} {Q : Int → Prop}
/-- the end of a run with exit code `r` -/
def Final (Q : Int → Prop) (s : state) : Prop := ∃ r m', s = .Returnstate (.Vint (Cl.I r)) .Kstop m' ∧ Q r
theorem safe_far {ge : genv} (far : ∀ n, ∃ k S', Steps xi ge k S0 S' ∧ (Final Q S' ∨ Halted S' ∨ n ≤ k))
    {n s} (r : Reach xi ge n S0 s) : (∃ s', step2 xi ge s E0 s') ∨ Final Q s := by
  obtain ⟨k, S', st, q⟩ := far (n + 1)
  by_cases l : n < k
  · have := on_path r st (by omega)
    cases e : k - n with
    | zero => omega
    | succ j => rw [e] at this; cases this with | step q _ => exact .inl ⟨_, q⟩
  · have p := past_path r st (by omega)
    rcases q with ⟨r', m', rfl, q⟩ | q | q
    · generalize n - k = j at p
      cases p with
      | refl => exact .inr ⟨r', m', rfl, q⟩
      | step q _ => cases q
    · obtain ⟨s', q, _⟩ := (Halted.stay p q).step (xi := xi) (ge := ge); exact .inl ⟨s', q⟩
    · omega
theorem behaves_of (ex : ∃ s, initial_state p s) (ini : ∀ s, initial_state p s → ∀ n s', Reach xi (globalenv p) n s s' →
      (∃ s2, step2 xi (globalenv p) s' E0 s2) ∨ Final Q s') {beh} (h : program_behaves (semantics2 xi p) beh) :
    (∃ r, beh = .Terminates E0 (Cl.I r) ∧ Q r) ∨ beh = .Diverges E0 := by
  cases h with
  | program_goes_initially_wrong no => exact absurd ex.choose_spec (no _)
  | program_runs s0 _ hs hb =>
    have safe := fun {n s} (r : Reach xi (globalenv p) n s0 s) => ini s0 hs n s r
    have quiet : ∀ n s t s', Reach xi (globalenv p) n s0 s → step2 xi (globalenv p) s t s' → t = E0 := by
      intro n s t s' r st
      rcases safe r with ⟨_, st'⟩ | ⟨_, _, rfl, _⟩
      · exact (E0_det st' st).1
      · cases st
    cases hb with
    | state_terminates t s' r st fin =>
      obtain ⟨n, re⟩ := star_reach st
      cases star_E0 st quiet
      cases fin
      rcases safe re with ⟨_, st'⟩ | ⟨r, m', e, q⟩
      · cases st'
      · cases e; exact .inl ⟨r, rfl, q⟩
    | state_diverges t s' st _ => cases star_E0 st quiet; exact .inr rfl
    | state_reacts T hr => obtain ⟨_, _, st, ne⟩ := reacts hr; exact absurd (star_E0 st quiet) ne
    | state_goes_wrong t s' st no nf =>
      obtain ⟨n, re⟩ := star_reach st
      rcases safe re with ⟨_, st'⟩ | ⟨r, m', rfl, _⟩
      · exact absurd st' (no _ _)
      · exact absurd (.intro _ _) (nf (Cl.I r))
end

/-! ## The program -/
/-- numbers of the start function and of the array: the first two that the other functions leave free -/
def startN (fs : List function) : Nat := fs.length + helpers.length
/-- the start function: `return entry(&memory);` -/
def startS (fs : List function) (mn : Nat) (F : TFn) (T : Ty) : function :=
  { fn_return := cC, fn_callconv := cc_default, fn_params := [], fn_vars := [], fn_temps := [(pos 0, cC)],
    fn_body := .Ssequence
      (.Scall (some (pos 0)) (.Evar (fid mn) (fnTy ⟨fid mn, F.params, F.ret⟩))
        [.Eaddrof (.Evar (fid (startN fs + 1)) (cT T)) (.Tpointer (cT T) noattr)])
      (.Sreturn (some (.Etempvar (pos 0) cC))) }
/-- a `T`, all zero.  The memory model only looks at the size. -/
def zeroS (T : Ty) : AST.globvar type :=
  { gvar_info := match T with | .arr E n => if comp E then .Tarray cB (zOfInt (size T)) noattr else .Tarray (cT E) (zOfInt n) noattr | _ => .Tarray cB (zOfInt (size T)) noattr,
    gvar_init := [.Init_space (zOfInt (size T : Nat))], gvar_readonly := false, gvar_volatile := false }
/-- the module with a start function and a static `T` -/
def progS (fs : List function) (mn : Nat) (F : TFn) (T : Ty) : Clight.program :=
  { prog_defs := (fid (startN fs), .Gfun (.Internal (startS fs mn F T))) :: (fid (startN fs + 1), .Gvar (zeroS T)) :: defsE 0 fs,
    prog_public := [fid (startN fs)], prog_main := fid (startN fs),
    prog_types := [], prog_comp_env := _, prog_comp_env_eq := rfl }

theorem helpers_lt : ∀ {hs i x}, x ∈ (helpersE i hs).map Prod.fst → ∃ j, j < i + hs.length ∧ x = fid j
  | [], i, x, h => by simp [helpersE] at h
  | (n, a, r) :: hs, i, x, h => by
    simp only [helpersE, List.map_cons, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨i, by simp, rfl⟩
    · obtain ⟨j, a, b⟩ := helpers_lt h; exact ⟨j, by simp only [List.length_cons]; omega, b⟩
theorem defs_lt : ∀ {fs i x}, x ∈ (defsE i fs).map Prod.fst → ∃ j, j < i + startN fs ∧ x = fid j
  | [], i, x, h => by obtain ⟨j, a, b⟩ := helpers_lt h; exact ⟨j, by simp only [startN, List.length_nil]; omega, b⟩
  | f :: fs, i, x, h => by
    simp only [defsE, List.map_cons, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨i, by simp only [startN, List.length_cons]; omega, rfl⟩
    · obtain ⟨j, a, b⟩ := defs_lt h; exact ⟨j, by simp only [startN, List.length_cons] at a ⊢; omega, b⟩

section boot
variable {xi : ExternalCalls.ExternalCalls} {M : TModule} {S : ASpec} {N : Nat} {fs : List function} {mn : Nat} {g : String} {F : TFn} {γ : S.G g}
  {T : Ty}
theorem boot_norep : list_norepet ((progS fs mn F T).prog_defs.map Prod.fst) := by
  refine .cons _ (fun h => ?_) (.cons _ (fun h => ?_) defs_norep)
  · rcases List.mem_cons.1 h with h | h
    · have := pos_inj h; omega
    · obtain ⟨j, a, b⟩ := defs_lt h; have := pos_inj b; omega
  · obtain ⟨j, a, b⟩ := defs_lt h; have := pos_inj b; omega
theorem boot_find {id d} (h : (id, d) ∈ (progS fs mn F T).prog_defs) :
    ∃ b, Globalenvs.Genv.find_symbol (globalenv (progS fs mn F T)).genv_genv id = some b ∧
      Globalenvs.Genv.find_def (globalenv (progS fs mn F T)).genv_genv b = some d := by
  have := AST.prog_defmap_norepet _ _ (program_of_program (progS fs mn F T)) _ _ boot_norep h
  exact (Globalenvs.Genv.find_def_symbol _ _ (program_of_program (progS fs mn F T)) _ _).1 this
theorem boot_linked (c : compile halt M = some fs) : Linked halt (globalenv (progS fs mn F T)) M := by
  intro g sg h
  obtain ⟨j, G, a, b, rfl⟩ := sigsFrom_get h
  obtain ⟨cf, k1, k2⟩ := fnsE_get c a
  obtain ⟨bk, q1, q2⟩ := boot_find (mn := mn) (F := F) (T := T) (.tail _ (.tail _ (defs_mem (i := 0) k1)))
  exact ⟨bk, cf, G, q1, (Globalenvs.Genv.find_funct_ptr_iff _ _ _ _ _).2 q2, b, rfl, rfl, k2⟩

def agg : Ty → Bool | .arr _ _ | .fnil | .fcons _ _ => true | _ => false
/-- function number `mn` can be the entry function, with a static `T` -/
structure IsStatic (M : TModule) (mn : Nat) (g : String) (F : TFn) (T : Ty) : Prop where
  at_ : M[mn]? = some (g, F)
  look : M.erase.lookup g = some F.fn
  args : F.params = [.ptr T]
  ret : F.ret = .int i32
  ok : okS T = true
  agg : agg T = true
  size : size T < 2 ^ 63
/-- the static memory lies in block `b`, from its start on; its Core MIR addresses are 0, 1, ... -/
def sMap (b : block) (T : Ty) : MemMap := fun a => (lay T 0)[a]?.map fun q => (b, eofs .bool Integers.Ptrofs.zero q.1, q.2)
theorem lo_cell {T : Ty} (o : okS T = true) (s : size T < 2 ^ 63) {i x : Nat} {E : Ty} (h : (lay T 0)[i]? = some (x, E)) :
    lo (eofs .bool Integers.Ptrofs.zero x) = x := by
  obtain ⟨sE, le, _⟩ := lay_get o h
  have := (esz_P2 sE).pos
  rw [lo_eofs (T := .bool) (n := size T) (by show 1 * _ < _; omega) (by omega)]
  show ((1 : Nat) : Int) * x = x; omega
theorem sMap_some {b T a c} (h : sMap b T a = some c) : ∃ x E, (lay T 0)[a]? = some (x, E) ∧ c = (b, eofs .bool Integers.Ptrofs.zero x, E) := by
  obtain ⟨⟨x, E⟩, e, rfl⟩ := map_some h; exact ⟨x, E, e, rfl⟩
theorem static_sep {b T} (o : okS T = true) (s : size T < 2 ^ 63) : Sep (sMap b T) := by
  intro a a' b1 o1 T1 b2 o2 T2 ne h1 h2
  obtain ⟨x, E, l1, e1⟩ := sMap_some h1; obtain ⟨y, E', l2, e2⟩ := sMap_some h2
  cases e1; cases e2
  refine .inr ?_
  rw [lo_cell o s l1, lo_cell o s l2, sz_ok (lay_get o l1).1, sz_ok (lay_get o l2).1]
  rcases Nat.lt_or_gt_of_ne ne with h | h
  · have := lay_sep o l1 l2 h; exact .inl (by omega)
  · have := lay_sep o l2 l1 h; exact .inr (by omega)
/-- the initial memory of any program with a static `T`, all zero, holds it -/
theorem static_mem_of {p : Clight.program} {T : Ty} {b m0} (o : okS T = true) (s : size T < 2 ^ 63)
    (hm : Globalenvs.Genv.init_mem (program_of_program p) = some m0)
    (hd : Globalenvs.Genv.find_def (globalenv p).genv_genv b = some (.Gvar (zeroS T))) :
    MR (sMap b T) (zeroH T) m0 := by
  have C := Globalenvs.Genv.init_mem_characterization_gen _ _ _ _ hm b _ hd
  obtain ⟨C1, _, C3, _⟩ := C
  have C3 := (C3 rfl).1
  intro a v h
  obtain ⟨⟨x, E⟩, l, rfl⟩ := map_some h
  obtain ⟨sE, le, al⟩ := lay_get o l
  have ep := (esz_P2 sE).pos
  have L := lo_cell o s l
  unfold lo at L
  have SZ : intOfZ (Memdata.size_chunk (ch E)) = esz E := sz_ok sE
  have dv : ∃ k, Integers.Ptrofs.unsigned (eofs .bool Integers.Ptrofs.zero x) =
      CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.mul (Memdata.align_chunk (ch E)) k := by
    obtain ⟨k, e⟩ := al
    exact ⟨zOfInt k, intOfZ_injective (by rw [L, zmul, iz, align_ok sE, e]; exact Int.natCast_mul _ _)⟩
  have k1 : sMap b T a = some (b, eofs .bool Integers.Ptrofs.zero x, E) := by unfold sMap; rw [l]; rfl
  refine ⟨b, _, E, k1, sE, ⟨fun i hi => ?_, dv⟩, fun nu => ?_⟩
  · refine C1 i ⟨?_, ?_⟩
    · have := hi.1
      have : intOfZ (Integers.Ptrofs.unsigned (eofs .bool Integers.Ptrofs.zero x)) ≤ intOfZ i := this
      show (0 : Int) ≤ intOfZ i
      rw [L] at this; omega
    · have := hi.2
      have : intOfZ i < intOfZ (CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.add _ _) := this
      rw [zadd, L, SZ] at this
      show intOfZ i < intOfZ (AST.init_data_list_size [.Init_space (zOfInt (size T : Nat))])
      have Y : intOfZ (AST.init_data_list_size [.Init_space (zOfInt (size T : Nat))]) = (size T : Nat) := by
        refine (zadd _ _).trans ?_
        show intOfZ (AST.init_data_size (.Init_space (zOfInt (size T : Nat)))) + 0 = _
        show intOfZ (if intOfZ (zOfInt ((size T : Nat) : Int)) ≤ (0 : Int) then zOfInt 0 else zOfInt ((size T : Nat) : Int)) + 0 = _
        split
        · rename_i q; rw [iz] at q ⊢; omega
        · rw [iz]; omega
      rw [Y]; omega
  · have := C3 (ch E) (Integers.Ptrofs.unsigned (eofs .bool Integers.Ptrofs.zero x)) ?_ ?_ dv
    · cases E with
      | int t =>
        refine ⟨encI t 0, Eq.trans this ?_, ?_, rfl⟩
        · rcases okI_cases sE with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
        · rcases okI_cases sE with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      | bool => exact ⟨.Vint (Cl.I 0), Eq.trans this rfl, rfl⟩
      | ptr T => exact absurd rfl nu
      | _ => cases sE
    · show (0 : Int) ≤ intOfZ _; rw [L]; omega
    · show intOfZ (CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.add _ _) ≤ intOfZ (CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.add _ _)
      rw [zadd, zadd, L, SZ, iz]; show _ ≤ (0 : Int) + _; omega
/-- the initial memory holds the static `T`, all zero -/
theorem static_mem {T : Ty} {b m0} (o : okS T = true) (s : size T < 2 ^ 63)
    (hm : Globalenvs.Genv.init_mem (program_of_program (progS fs mn F T)) = some m0)
    (hd : Globalenvs.Genv.find_def (globalenv (progS fs mn F T)).genv_genv b = some (.Gvar (zeroS T))) :
    MR (sMap b T) (zeroH T) m0 := static_mem_of o s hm hd
/-- the start function passes a pointer to a whole `T` -/
theorem static_ptr {T : Ty} {b} (o : okS T = true) (ag : agg T = true) : PR (sMap b T) T 0 b Integers.Ptrofs.zero := by
  have k : ∀ {i x : Nat} {E : Ty}, (lay T 0)[i]? = some (x, E) → sMap b T (0 + i) = some (b, eofs .bool Integers.Ptrofs.zero x, E) := by
    intro i x E h; rw [Nat.zero_add]; unfold sMap; rw [h]; rfl
  cases T with
  | arr E n => intro i x E h; exact k h
  | fcons T Ts => intro i x E h; exact k h
  | fnil => trivial
  | _ => cases ag

/-- where the entry function returns to -/
def startK (fs : List function) (mn : Nat) (F : TFn) (T : Ty) (le : temp_env) : cont :=
  .Kcall (some (pos 0)) (startS fs mn F T) empty_env le (.Kseq (.Sreturn (some (.Etempvar (pos 0) cC))) .Kstop)
/-- the start function, up to the call -/
theorem boot_in (c : compile halt M = some fs) (I : IsStatic M mn g F T) {cf} (k2 : fnE halt (sigsFrom 0 M) F = some cf) (k1 : fs[mn]? = some cf)
    {b} (hb : Globalenvs.Genv.find_symbol (globalenv (progS fs mn F T)).genv_genv (fid (startN fs + 1)) = some b) (m0 : mem) :
    ∃ le, Steps xi (globalenv (progS fs mn F T)) 3 (.Callstate (.Internal (startS fs mn F T)) [] .Kstop m0)
      (.Callstate (.Internal cf) [.Vptr b Integers.Ptrofs.zero] (startK fs mn F T le) m0) := by
  obtain ⟨bk, q1, q2⟩ := boot_find (F := F) (T := T) (mn := mn) (.tail _ (.tail _ (defs_mem (i := 0) k1)))
  rw [Nat.zero_add] at q1
  have ft : type_of_function cf = fnTy ⟨fid mn, F.params, F.ret⟩ := by
    have Y := facts k2
    unfold type_of_function fnTy; rw [Y.params, hid_types, Y.ret, Y.cc]
  refine ⟨_, .step (.step_internal_function _ _ _ _ empty_env _ m0 ⟨.nil _, .nil _, fun _ _ h => (by cases h), .nil _ _, rfl⟩)
    (.step (.step_seq _ _ _ _ _ _ _) (.one (.step_call _ _ _ _ _ _ _ _ (hidT F.ret ++ F.params.flatMap cTs) (cT F.ret) cc_default (.Vptr bk Integers.Ptrofs.zero)
      _ (.Internal cf) rfl ?_ ?_ ?_ ft)))⟩
  · exact .eval_Elvalue _ _ _ _ _ (.eval_Evar_global _ _ _ (PTree.gempty _ _) q1) (.deref_loc_reference rfl)
  · rw [I.args, I.ret]
    exact .cons _ _ _ _ _ _ _ (.eval_Eaddrof _ _ _ _ (.eval_Evar_global _ _ _ (PTree.gempty _ _) hb)) rfl (.nil)
  · exact (Globalenvs.Genv.find_funct_find_funct_ptr _ _ _ _).trans ((Globalenvs.Genv.find_funct_ptr_iff _ _ _ _ _).2 q2)
/-- the start function, after the call -/
theorem boot_out {ge : genv} {le : temp_env} {r : Int} {m' : mem} (h : i32.In r) :
    Steps xi ge 3 (.Returnstate (.Vint (Cl.I r)) (startK fs mn F T le) m') (.Returnstate (.Vint (Cl.I r)) .Kstop m') :=
  .step (.step_returnstate _ _ _ _ _ _ _) (.step (.step_skip_seq _ _ _ _ _ _)
    (.one (.step_return_1 _ _ _ _ _ _ _ _ _ (.eval_Etempvar _ _ _ (PTree.gss _ _ _)) (cast_id (t := i32) m' rfl h) rfl)))
theorem boot_start (c : compile halt M = some fs) (I : IsStatic M mn g F T) (pre : S.pre ⟨g, γ⟩ [.ptr 0] (zeroH T) []) :
    ∃ cf, fnE halt (sigsFrom 0 M) F = some cf ∧ fs[mn]? = some cf ∧
      (∃ s, initial_state (progS fs mn F T) s) ∧
      ∀ s, initial_state (progS fs mn F T) s → ∃ m0 b, s = .Callstate (.Internal (startS fs mn F T)) [] .Kstop m0 ∧
        Globalenvs.Genv.find_symbol (globalenv (progS fs mn F T)).genv_genv (fid (startN fs + 1)) = some b ∧
        CallPre halt M S ⟨g, γ⟩ F cf (sMap b T) (fun a => a < cells T) [.ptr 0] [.Vptr b Integers.Ptrofs.zero] (zeroH T) hempty (zeroH T) m0 := by
  obtain ⟨cf, k1, k2⟩ := fnsE_get c I.at_
  obtain ⟨bs, q1, q2⟩ := boot_find (fs := fs) (F := F) (T := T) (mn := mn) (.head _)
  have q2 := (Globalenvs.Genv.find_funct_ptr_iff _ _ _ _ _).2 q2
  obtain ⟨b, d1, d2⟩ := boot_find (fs := fs) (F := F) (T := T) (mn := mn) (.tail _ (.head _))
  refine ⟨cf, k2, k1, ?_, ?_⟩
  · obtain ⟨m0, h0⟩ := Globalenvs.Genv.init_mem_exists _ _ (program_of_program (progS fs mn F T)) (by
      intro id v h
      rcases List.mem_cons.1 h with h | h
      · cases h
      rcases List.mem_cons.1 h with h | h
      · cases h
        exact ⟨⟨⟨zOfInt 0, rfl⟩, trivial⟩, fun i o h => by
          rcases List.mem_cons.1 h with h | h <;> cases h⟩
      · have H : ∀ {hs : List (String × List type × type)} {i : Nat}, (id, AST.globdef.Gvar v) ∉ helpersE i hs := by
          intro hs; induction hs with
          | nil => intro i h; cases h
          | cons f fs ih => intro i h; cases h with | tail _ h => exact ih h
        have : ∀ {fs : List function} {i : Nat}, (id, AST.globdef.Gvar v) ∉ defsE i fs := by
          intro fs; induction fs with
          | nil => intro i h; exact H h
          | cons f fs ih => intro i h; cases h with | tail _ h => exact ih h
        exact absurd h this)
    exact ⟨_, .intro bs _ m0 h0 q1 q2 rfl⟩
  · rintro s ⟨b', f, m0, h0, h1, h2, _⟩
    cases q1.symm.trans h1
    cases q2.symm.trans h2
    refine ⟨m0, b, rfl, d1, ⟨I.look, k2⟩, ?_, pre, fun _ => ?_, static_mem I.ok I.size h0 d2, fun a h => ?_, static_sep I.ok I.size, .inr (by rw [I.ret]; rfl)⟩
    · rw [I.args]
      exact ⟨⟨b, _, static_ptr I.ok I.agg, rfl⟩, trivial⟩
    · exact .inr ⟨rfl, rfl⟩
    · refine Classical.byContradiction fun l => h ?_
      show ((lay T 0)[a]?).map _ = none
      rw [List.getElem?_eq_none (by rw [lay_len]; exact Nat.le_of_not_lt l)]; rfl

/-- **A verified kernel, at the level of Clight.** Started with a static `T`, all zero, that
    meets the entry function's precondition, it ends without events, with an exit code that satisfies the
    postcondition, or it runs forever, silently.  It is never undefined. -/
theorem static_behaves_of (c : compile halt M = some fs) (I : IsStatic M mn g F T) (a : Does M.erase S ⟨g, γ⟩ [.ptr 0] hempty (zeroH T))
    (pre : S.pre ⟨g, γ⟩ [.ptr 0] (zeroH T) []) {beh} (h : program_behaves (semantics2 xi (progS fs mn F T)) beh) :
    (∃ r, beh = .Terminates E0 (Cl.I r) ∧ i32.In r ∧ ∃ h1', S.post ⟨g, γ⟩ (.int r) h1' []) ∨ beh = .Diverges E0 := by
  obtain ⟨cf, k2, k1, ex, ini⟩ := boot_start (γ := γ) c I pre
  refine behaves_of ex (fun s hs n' s' re => ?_) h
  obtain ⟨m0, b, rfl, hb, C⟩ := ini s hs
  refine safe_far (fun n => ?_) re
  obtain ⟨le, st1⟩ := boot_in (xi := xi) c I k2 k1 hb m0
  obtain ⟨k, S', st2, q⟩ := run_far_of (xi := xi) (K0 := startK fs mn F T le) halt_noLab rfl (boot_linked c) a C n
  rcases q with ⟨cv, m', rfl, v, h1', _, p, V, _⟩ | ⟨_, cf', k', en, le', m', rfl⟩ | q
  · have V := V (by rw [I.ret]; nofun)
    rw [I.ret] at V
    obtain ⟨r, rfl⟩ : ∃ r, v = .int r := by cases v <;> first | exact V.elim | exact ⟨_, rfl⟩
    obtain ⟨V1, V2⟩ := V
    have V2 : cv = .Vint (Cl.I r) := V2
    subst V2
    exact ⟨_, _, (st1.trans st2).trans (boot_out V1), .inl ⟨r, m', rfl, V1, h1', p⟩⟩
  · exact ⟨_, _, st1.trans st2, .inr (.inl ⟨cf', k', en, le', m', .inl rfl⟩)⟩
  · exact ⟨_, _, st1.trans st2, .inr (.inr (by omega))⟩

theorem static_does (c : compile halt M = some fs) (I : IsStatic M mn g F T) (a : AVC M.erase S N) (pre : S.pre ⟨g, γ⟩ [.ptr 0] (zeroH T) []) :
    Does M.erase S ⟨g, γ⟩ [.ptr 0] hempty (zeroH T) := by
  obtain ⟨cf, _, _, ⟨s, i⟩, hi⟩ := boot_start (γ := γ) c I pre
  obtain ⟨_, _, _, _, C⟩ := hi _ i; exact pre_does C a
/-- the same from verification conditions -/
theorem static_behaves (c : compile halt M = some fs) (I : IsStatic M mn g F T) (a : AVC M.erase S N)
    (pre : S.pre ⟨g, γ⟩ [.ptr 0] (zeroH T) []) {beh} (h : program_behaves (semantics2 xi (progS fs mn F T)) beh) :
    (∃ r, beh = .Terminates E0 (Cl.I r) ∧ i32.In r ∧ ∃ h1', S.post ⟨g, γ⟩ (.int r) h1' []) ∨ beh = .Diverges E0 :=
  static_behaves_of (γ := γ) c I (static_does c I a pre) pre h

/-- if the start state is on a finite silent path to an end with result `r`, then that is all the program does -/
theorem terminates_of {p : Clight.program} {r : Int} (ex : ∃ s, initial_state p s)
    (path : ∀ s, initial_state p s → ∃ n m', Steps xi (globalenv p) n s (.Returnstate (.Vint (Cl.I r)) .Kstop m')) {beh}
    (h : program_behaves (semantics2 xi p) beh) : beh = .Terminates E0 (Cl.I r) := by
  have far : ∀ s, initial_state p s → ∀ n, ∃ k S', Steps xi (globalenv p) k s S' ∧ (Final (· = r) S' ∨ Halted S' ∨ n ≤ k) :=
    fun s hs n => let ⟨k, m', st⟩ := path s hs; ⟨k, _, st, .inl ⟨r, m', rfl, rfl⟩⟩
  rcases behaves_of ex (fun s hs n s' re => safe_far (far s hs) re) h with ⟨_, e, rfl⟩ | rfl
  · exact e
  · exfalso
    cases h with
    | program_runs s _ hs hb =>
      obtain ⟨k, m', st⟩ := path s hs
      cases hb with
      | state_diverges t s1 st1 fo =>
        obtain ⟨n, re⟩ := star_reach st1
        have w : ∃ j, Steps xi (globalenv p) j s1 (.Returnstate (.Vint (Cl.I r)) .Kstop m') := by
          by_cases l : n ≤ k
          · exact ⟨_, on_path re st l⟩
          · have q := past_path re st (by omega)
            cases e : n - k with
            | zero => omega
            | succ j => rw [e] at q; cases q with | step q _ => cases q
        obtain ⟨j, w⟩ := w
        clear re st1 st
        induction j generalizing s1 with
        | zero => cases w; obtain ⟨_, q, _⟩ := silent fo; cases q
        | succ j ih =>
          cases w with
          | step q w =>
            obtain ⟨_, q', fo'⟩ := silent fo
            obtain ⟨_, rfl⟩ := E0_det q q'
            exact ih _ fo' w
/-- **A kernel whose run is known**: if Core MIR reaches the end of the entry function with result
    `r`, then ending with exit code `r`, without events, is all that the program can do. -/
theorem static_terminates (c : compile halt M = some fs) (I : IsStatic M mn g F T) {h s} {r : Int}
    (run : Calls.Runs M.erase (Calls.enter M.erase g (some 0) (zeroH T) (argL [.ptr 0]) []) [] (.done h s)) (e : s 0 = .int r)
    {beh} (hb : program_behaves (semantics2 xi (progS fs mn F T)) beh) : beh = .Terminates E0 (Cl.I r) := by
  let S0 : ASpec := { G := fun _ => Unit, pre := fun _ _ _ _ => True, post := fun _ _ _ _ => True }
  obtain ⟨cf, k2, k1, ex, ini⟩ := boot_start (S := S0) (γ := ()) c I trivial
  refine terminates_of ex (fun s hs => ?_) hb
  obtain ⟨m0, b, rfl, hb, C⟩ := ini s hs
  obtain ⟨le, st1⟩ := boot_in (xi := xi) c I k2 k1 hb m0
  have ne : Calls.enter M.erase g (some 0) (zeroH T) (argL [.ptr 0]) [] ≠ .ub := by
    intro q; rw [q] at run
    have : ∀ {w c}, Calls.Runs M.erase .ub w c → c = .ub := by
      intro w c h; induction h with
      | refl => rfl
      | snoc _ d ih => rw [ih] at d; cases d
    cases this run
  obtain ⟨S1, ⟨k1, _, st2⟩, ms1⟩ := call_ok (xi := xi) (ge := globalenv (progS fs mn F T)) (P := halt) (R0 := F.ret) (K0 := startK fs mn F T le) (D := fun a => a < cells T) (m0 := m0) (hv := []) (Bs := []) (rp := none)
    rfl C.fn C.args.toV (by unfold Hid; rw [ret_slots C.ret]; rfl) (.init C.mem C.dom)
    (show StackR halt M (sMap b T) F.ret (startK fs mn F T le) m0 m0 [] F.ret none [] (startK fs mn F T le) from ⟨rfl, rfl, rfl, C.ret⟩) rfl ne
  obtain ⟨_, k2, S2, st3, cv, m', rfl, _, V⟩ := sim_runs (xi := xi) halt_noLab rfl (boot_linked c) C.sep run ms1 nofun
  have V := V (by rw [I.ret]; nofun)
  rw [I.ret, e] at V
  obtain ⟨V1, V2⟩ := V
  have V2 : cv = .Vint (Cl.I r) := V2
  subst V2
  exact ⟨_, m', ((st1.trans st2).trans st3).trans (boot_out V1)⟩
end boot

/-! ## Arrays of integers, as in the first version of this file -/
/-- the start function: `return entry(&array);` -/
def startE (fs : List function) (mn : Nat) (F : TFn) (t : ITy) : function :=
  { fn_return := cC, fn_callconv := cc_default, fn_params := [], fn_vars := [], fn_temps := [(pos 0, cC)],
    fn_body := .Ssequence
      (.Scall (some (pos 0)) (.Evar (fid mn) (fnTy ⟨fid mn, F.params, F.ret⟩))
        [.Eaddrof (.Evar (fid (startN fs + 1)) (cI t)) (.Tpointer (cI t) noattr)])
      (.Sreturn (some (.Etempvar (pos 0) cC))) }
/-- `n` integers of type `t`, all zero -/
def zeros (t : ITy) (n : Nat) : AST.globvar type :=
  { gvar_info := .Tarray (cI t) (zOfInt n) noattr, gvar_init := [.Init_space (zOfInt (esz (.int t) * n : Nat))],
    gvar_readonly := false, gvar_volatile := false }
/-- the module with a start function and a static array of `n` zeros -/
def progB (fs : List function) (mn : Nat) (F : TFn) (t : ITy) (n : Nat) : Clight.program :=
  { prog_defs := (fid (startN fs), .Gfun (.Internal (startE fs mn F t))) :: (fid (startN fs + 1), .Gvar (zeros t n)) :: defsE 0 fs,
    prog_public := [fid (startN fs)], prog_main := fid (startN fs),
    prog_types := [], prog_comp_env := _, prog_comp_env_eq := rfl }

/-- function number `mn` can be the entry function, with an array of `n` integers of type `t` -/
structure IsEntry (M : TModule) (mn : Nat) (g : String) (F : TFn) (t : ITy) (n : Nat) : Prop where
  at_ : M[mn]? = some (g, F)
  look : M.erase.lookup g = some F.fn
  args : F.params = [.ptr (.arr (.int t) n)]
  ret : F.ret = .int i32
  ok : okI t = true
  size : esz (.int t) * n < 2 ^ 63
/-- the entry function's memory -/
def bootHeap (n : Nat) : Heap Val := arr 0 n (fun _ => 0) hempty
section
variable {xi : ExternalCalls.ExternalCalls} {M : TModule} {S : ASpec} {N : Nat} {fs : List function} {mn : Nat} {g : String} {F : TFn} {γ : S.G g}
  {t : ITy} {n : Nat}
theorem size_ints (o : okI t = true) (n : Nat) : size (.arr (.int t) n) = esz (.int t) * n := by
  have p := (esz_P2 (T := .int t) o).pos
  show (0 + esz (.int t) * n + esz (.int t) - 1) / esz (.int t) * esz (.int t) = _
  rw [show 0 + esz (.int t) * n + esz (.int t) - 1 = (esz (.int t) - 1) + esz (.int t) * n by omega, Nat.add_mul_div_left _ _ p,
    Nat.div_eq_of_lt (by omega), Nat.zero_add, Nat.mul_comm]
theorem progB_eq (o : okI t = true) : progB fs mn F t n = progS fs mn F (.arr (.int t) n) := by
  have : zeros t n = zeroS (.arr (.int t) n) := by unfold zeros zeroS; rw [size_ints o]; rfl
  unfold progB; rw [this]; rfl
theorem IsEntry.static (I : IsEntry M mn g F t n) : IsStatic M mn g F (.arr (.int t) n) :=
  ⟨I.at_, I.look, I.args, I.ret, I.ok, rfl, by rw [size_ints I.ok]; exact I.size⟩
/-- `static_behaves` for an array of integers -/
theorem boot_behaves (c : compile halt M = some fs) (I : IsEntry M mn g F t n) (a : AVC M.erase S N)
    (pre : S.pre ⟨g, γ⟩ [.ptr 0] (bootHeap n) []) {beh} (h : program_behaves (semantics2 xi (progB fs mn F t n)) beh) :
    (∃ r, beh = .Terminates E0 (Cl.I r) ∧ i32.In r ∧ ∃ h1', S.post ⟨g, γ⟩ (.int r) h1' []) ∨ beh = .Diverges E0 := by
  rw [progB_eq I.ok] at h
  exact static_behaves (γ := γ) c I.static a (by rw [zeroH_ints]; exact pre) h
/-- `static_terminates` for an array of integers -/
theorem boot_terminates (c : compile halt M = some fs) (I : IsEntry M mn g F t n) {h s} {r : Int}
    (run : Calls.Runs M.erase (Calls.enter M.erase g (some 0) (bootHeap n) (argL [.ptr 0]) []) [] (.done h s)) (e : s 0 = .int r)
    {beh} (hb : program_behaves (semantics2 xi (progB fs mn F t n)) beh) : beh = .Terminates E0 (Cl.I r) := by
  rw [progB_eq I.ok] at hb
  exact static_terminates c I.static (by rw [zeroH_ints]; exact run) e hb
end
#print axioms static_behaves
#print axioms static_terminates
#print axioms boot_behaves
#print axioms boot_terminates
end MIR.Cl
