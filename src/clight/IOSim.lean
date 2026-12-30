-- SPDX-License-Identifier: Apache-2.0
/-
  Translated functions that call external ones: the simulation with events, and what a whole program with a `main` can do.

  In Core MIR a call of a function that the module lacks is external: it shows an event and returns any value of its type.  In Clight the
  program declares that function as external.  This file proves that every behaviour of the Clight program is one of the module, with
  the same events: it ends with the same result, or panics, or runs forever, with finitely many events or infinitely many.

  Main definitions: `Ext`, `compileX`, `progX`, `Shows`.  Main theorems: `ext_call` (one external call), `io_behaves`,
  `io_verified` (what the logic says about the program), `io_loud` (the same for programs that are never silent for long).
-/
import IOCall
import ClightMain
import Loud
open FailKAT
namespace MIR.Cl
open MIR MIR.Calls
open CompCert4Lean.Foundation.Numbers.Rocq.Coq (zOfInt Z intOfZ)
open CompCert4Lean.Lib CompCert4Lean.Common CompCert4Lean.Common.Values
open CompCert4Lean.Lib.Maps
open CompCert4Lean.Lib.Coqlib (list_norepet)
open CompCert4Lean.Common.Memory (mem)
open CompCert4Lean.Common.AST (ident cc_default proj_xtype)
open CompCert4Lean.Common.Events (E0 trace Eapp traceinf Eappinf eventval event eventval_list_match eventval_type eventval_valid)
open CompCert4Lean.Common.Behaviors (program_behaves program_behavior state_behaves)
open CompCert4Lean.Cfrontend CompCert4Lean.Cfrontend.Clight
open CompCert4Lean.Cfrontend.Ctypes hiding fundef program
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! ## Declared functions -/
/-- Which declarations the theorems cover: arguments are integers or Booleans, results integers or nothing.  (Pointers may be declared,
    but passing one is undefined in Core MIR.) -/
def Ext.ok (e : Ext) : Bool := e.params.all scal && (match e.ret with | .int t => okI t | .unit => true | _ => false)
/-- a declaration as an entry of a module, with no body; it serves only to look up names and types -/
def Ext.fn (e : Ext) : TFn := ⟨⟨e.params.length, []⟩, e.ret :: e.params⟩
def decl (M : TModule) (X : List Ext) : TModule := M ++ X.map fun e => (e.name, e.fn)
def Ext.fd (e : Ext) : Clight.fundef := .External (.EF_external (cstr e.name) e.sg) (e.params.map cT) (cT e.ret) cc_default
/-- the type that a call in MIR gives for its result -/
def retT : Option ITy → Ty | none => .unit | some t => .int t
/-- every external call has the declared result type -/
def callsOK (M : TModule) (X : List Ext) : Bool :=
  M.all fun p => p.2.fn.body.all fun b => match b.2 with
    | .call g _ _ ty _ => (M.erase.lookup g).isSome || X.all fun e => e.name != g || retT ty == e.ret
    | _ => true
/-- **The translation of a module that uses the functions declared in `X`.** -/
def compileX (P : statement) (M : TModule) (X : List Ext) : Option (List function) :=
  if X.all Ext.ok ∧ callsOK M X then fnsE P (sigsFrom 0 (decl M X)) M else none

theorem lookup_app {β} (g : String) : ∀ (A B : List (String × β)), (A ++ B).lookup g = ((A.lookup g).or (B.lookup g))
  | [], B => by simp
  | (a, x) :: A, B => by
    simp only [List.cons_append, List.lookup]
    split
    · rfl
    · exact lookup_app g A B
theorem decl_look {M : TModule} {X : List Ext} {g fn} (h : M.erase.lookup g = some fn) : (decl M X).erase.lookup g = some fn := by
  unfold decl TModule.erase at *; rw [List.map_append, lookup_app, h]; rfl
theorem decl_blk {M : TModule} {X : List Ext} {f l fn} (h : M.erase.lookup f = some fn) : blk (decl M X).erase f l = blk M.erase f l := by
  unfold MIR.Calls.blk; rw [decl_look h, h]
theorem sigs_app (g : String) : ∀ (M N : TModule) (i : Nat), sigsFrom i (M ++ N) g = (sigsFrom i M g).or (sigsFrom (i + M.length) N g)
  | [], N, i => by simp [sigsFrom]
  | (f, F) :: M, N, i => by
    simp only [List.cons_append, sigsFrom]
    split
    · rfl
    · rw [sigs_app g M N (i + 1), List.length_cons, show i + 1 + M.length = i + (M.length + 1) by omega]
theorem sigs_none (g : String) : ∀ (M : TModule) (i : Nat), sigsFrom i M g = none ↔ M.erase.lookup g = none
  | [], i => by simp [sigsFrom, TModule.erase]
  | (f, F) :: M, i => by
    simp only [sigsFrom, TModule.erase, List.map_cons, List.lookup]
    cases h : g == f
    · exact sigs_none g M (i + 1)
    · simp
/-- the signature of a function that the module lacks comes from a declaration -/
theorem sigs_ext {M : TModule} {X : List Ext} {g sg} (n : M.erase.lookup g = none) (h : sigsFrom 0 (decl M X) g = some sg) :
    ∃ i e, X[i]? = some e ∧ e.name = g ∧ sg = ⟨fid (M.length + i), e.params, e.ret⟩ := by
  unfold decl at h
  rw [sigs_app, (sigs_none g M 0).2 n, Option.none_or] at h
  obtain ⟨j, F, a, _, rfl⟩ := sigsFrom_get h
  rw [List.getElem?_map] at a
  cases e : X[j]? with
  | none => rw [e] at a; cases a
  | some x =>
    rw [e] at a; cases a
    refine ⟨j, x, e, rfl, ?_⟩
    simp [TFn.params, TFn.ret, Ext.fn]
theorem sigs_int {M : TModule} {X : List Ext} {g fn} (n : M.erase.lookup g = some fn) : ∃ sg, sigsFrom 0 M g = some sg ∧ sigsFrom 0 (decl M X) g = some sg := by
  cases h : sigsFrom 0 M g with
  | none => rw [(sigs_none g M 0).1 h] at n; cases n
  | some sg => exact ⟨sg, rfl, by unfold decl; rw [sigs_app, h]; rfl⟩

/-- the program contains the translated module, and declares the functions of `X` as external -/
structure LinkedX (P : statement) (ge : genv) (M : TModule) (X : List Ext) : Prop where
  own : ∀ g sg, sigsFrom 0 M g = some sg → FoundAt P ge (decl M X) g sg
  ext : ∀ (i : Nat) e, X[i]? = some e → ∃ b, Globalenvs.Genv.find_symbol ge.genv_genv (fid (M.length + i)) = some b ∧
    Globalenvs.Genv.find_funct_ptr ge.genv_genv b = some e.fd
  ok : X.all Ext.ok = true
  calls : callsOK M X = true

/-! ## One external call -/
/-- the integers `ns` are the values `vs` -/
inductive Ints : List Val → List Int → Prop
  | nil : Ints [] []
  | cons {v n vs ns} : toInt v = some n → Ints vs ns → Ints (v :: vs) (n :: ns)
theorem evArgs_vals {s : Loc'} : ∀ {as ns}, evArgs s as = some ns → ∃ vs, evVals s as = some vs ∧ Ints vs ns
  | [], ns, h => by cases h; exact ⟨[], rfl, .nil⟩
  | o :: os, ns, h => by
    unfold evArgs at h
    obtain ⟨v, hv, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨n, hn, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨ns', h', rfl⟩ := map_some h
    obtain ⟨vs, e, i⟩ := evArgs_vals h'
    exact ⟨v :: vs, by unfold evVals; rw [hv]; simp [e], .cons hn i⟩
/-- the arguments of an external call, as CompCert's events show them -/
theorem args_ev {μ : MemMap} (ge : Globalenvs.Senv.t) : ∀ {Ts : List Ty} {vs ns cvs}, Ts.all scal = true → ArgsV μ Ts vs cvs → Ints vs ns →
    eventval_list_match ge (encEs Ts ns) ((Ts.map cT).map fun T => proj_xtype (argtype_of_type T)) cvs ∧ Ts.length = ns.length
  | [], [], _, cvs, _, A, .nil => by cases A; exact ⟨.evl_match_nil, rfl⟩
  | T :: Ts, v :: vs, _, cvs, sc, ⟨c, cs, rest, e, len, r, A⟩, .cons (n := n) (ns := ns) hn i => by
    subst e
    simp only [List.all_cons, Bool.and_eq_true] at sc
    obtain ⟨g, l⟩ := args_ev ge sc.2 A i
    have z : cs = [] := by
      have := scal_slots sc.1; rw [this] at len; exact List.length_eq_zero_iff.1 len
    subst z
    refine ⟨.evl_match_cons _ _ _ _ _ _ ?_ g, congrArg (· + 1) l⟩
    cases T with
    | int t =>
      have r : VR μ (.int t) v c := r.2
      cases v <;> try exact r.elim
      cases hn
      rw [r.2]
      rcases okI_cases sc.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> constructor
    | bool =>
      have r : VR μ .bool v c := r.2
      cases v with
      | bool b =>
        have r : c = .Vint (Cl.I (bi b)) := r
        cases hn; rw [r]; exact .ev_match_int _
      | _ => exact r.elim
    | ptr T =>
      have r : VR μ (.ptr T) v c := r.2
      cases v <;> first | (cases hn; done) | exact r.elim
    | _ => cases sc.1

section
variable {xi : ExternalCalls.ExternalCalls} {ge : genv} {P : statement} {M : TModule} {X : List Ext} {μ : MemMap} {R0 : Ty} {K0 : cont}
  {D : Nat → Prop} {m0 : mem}
/-- **An external call.** Clight gets, silently, to the call with the same arguments.  Whatever the environment answers, it goes on, silently,
    to a state that matches again. -/
theorem ext_call (hP : noLab P) (Lk : LinkedX P ge M X) {f g as d ty l h s kF S ns} (n : M.erase.lookup g = none) (ea : evArgs s as = some ns)
    (H : MS P (decl M X) μ R0 K0 D m0 (.run f [] (.call g as d ty l) h s kF) S) :
    ∃ e ∈ X, e.name = g ∧ e.params.length = ns.length ∧ ∃ cvs K m, Plus xi ge S (.Callstate e.fd cvs K m) ∧
      (∀ ge', eventval_list_match ge' (encEs e.params ns) (e.sg.sig_args.map proj_xtype) cvs) ∧
      ∀ v k rv c, (match e.ret with | .int t => v = .int k ∧ t.In k ∧ rv = encI t k | _ => v = .unit) →
        Calls.enter (decl M X).erase f (some l) h (up s d v) kF = c → c ≠ .ub →
        ∃ S', Plus xi ge (.Returnstate rv K m) S' ∧ MS P (decl M X) μ R0 K0 D m0 c S' := by
  obtain ⟨F, cf, ts, sB, k, en, le, m, b, I, T, Q, rfl, H, hb, Rk⟩ := H
  cases Q
  obtain ⟨L', Me, Bs, Bs', rp, E, R, St⟩ := H
  simp only [termE] at T; split at T <;> try cases T
  rename_i sg gs; split at T <;> try cases T
  rename_i gd; obtain ⟨gd, idn⟩ := gd; split at T <;> cases T
  rename_i es k1
  obtain ⟨i, e, xe, en1, rfl⟩ := sigs_ext n gs
  obtain ⟨bk, fs, ff⟩ := Lk.ext i e xe
  have mem := List.mem_of_getElem? xe
  have ok := List.all_eq_true.1 Lk.ok e mem
  unfold Ext.ok at ok; rw [Bool.and_eq_true] at ok
  obtain ⟨vs, ev, iv⟩ := evArgs_vals ea
  obtain ⟨cvs, Es, A⟩ := evals_ok (ge := ge) (e := en) (m := m) L' k1 ev
  have rs : slots e.ret = [] := by have := ok.2; cases r : e.ret <;> rw [r] at this <;> first | rfl | cases this
  have fl : e.params.flatMap cTs = e.params.map cT := by
    have : ∀ Ts : List Ty, Ts.all scal = true → Ts.flatMap cTs = Ts.map cT := by
      intro Ts h; induction Ts with
      | nil => rfl
      | cons T Ts ih =>
        simp only [List.all_cons, Bool.and_eq_true] at h
        rw [List.flatMap_cons, List.map_cons, ih h.2, show cTs T = [cT T] by unfold cTs; rw [scal_slots h.1]; rfl]; rfl
    exact this _ ok.1
  have ft : fnTy ⟨fid (M.length + i), e.params, e.ret⟩ = .Tfunction (e.params.map cT) (cT e.ret) cc_default := by
    unfold fnTy hidT; simp only; rw [if_pos rs, fl]; rfl
  refine ⟨e, mem, en1, (args_ev (Globalenvs.Genv.to_senv ge.genv_genv) ok.1 A iv).2, cvs,
    .Kcall (if e.ret = .unit then none else some (tid d false)) cf en le (.Kseq (aftE (bufN F.tys) e.ret d l) k), m, ?_, fun ge' => ?_, ?_⟩
  · refine .cons (.step_seq _ _ _ _ _ _ _) (.one ?_)
    simp only [if_pos rs, List.nil_append]
    refine .step_call _ _ _ _ _ _ _ _ (e.params.map cT) (cT e.ret) cc_default (.Vptr bk Integers.Ptrofs.zero) cvs e.fd ?_ ?_ (fl ▸ Es) ?_ rfl
    · show Cop.classify_fun (fnTy _) = _; rw [ft]; rfl
    · exact .eval_Elvalue _ _ _ _ _ (.eval_Evar_global _ _ _ (E.glob idn) fs) (.deref_loc_reference (by show access_mode (fnTy _) = _; rw [ft]; rfl))
    · exact (Globalenvs.Genv.find_funct_find_funct_ptr _ _ _ _).trans ff
  · have := (args_ev ge' ok.1 A iv).1
    unfold Ext.sg signature_of_type
    simpa [List.map_map, Function.comp_def] using this
  · intro v z rv c hv hen nu
    have hv0 : v ≠ .uninit := by
      cases r : e.ret <;> rw [r] at hv <;> first | (rw [hv.1]; nofun) | (rw [hv]; nofun)
    have J' : Ini F l (up s d v) := by
      intro hA u'
      by_cases z0 : d = 0
      · subst z0; simpa [up] using hv0
      · simp only [up, if_neg (Ne.symm z0)]
        refine hb ?_ u'
        have := Rk.2 (l, b || d == 0) (by simp [succs, initSs]) hA
        simpa [z0] using this
    have L3 : LR μ F.tys (up s d v) (set_opttemp (if e.ret = .unit then none else some (tid d false)) rv le) ∧
        PTree.get rid (set_opttemp (if e.ret = .unit then none else some (tid d false)) rv le) = PTree.get rid le := by
      by_cases u : e.ret = .unit
      · rw [if_pos u]; have gd : F.tys[d]? = some e.ret := gd; rw [u] at gd; exact ⟨L'.unit gd, rfl⟩
      · rw [if_neg u]
        refine ⟨L'.change .tid fun U gu _ => ?_, (Off.tid : Off d _ _).rid⟩
        have gd : F.tys[d]? = some e.ret := gd
        rw [gd] at gu; cases gu
        have o2 := ok.2
        cases r : e.ret <;> rw [r] at hv o2 u <;> first | exact absurd rfl u | (cases o2; done) | skip
        exact .scal (cv := rv) o2 (PTree.gss _ _ _) (by rw [hv.1, hv.2.2]; exact ⟨hv.2.1, rfl⟩)
    obtain ⟨S', st', ms⟩ := enter_ok (xi := xi) (ge := ge) hP I (⟨L3.1, Me, _, _, _, E, fun q => by rw [L3.2]; exact R q, St⟩ : Here P (decl M X) μ R0 K0 D m0 F h _ kF en _ m k) J' hen nu
    exact ⟨S', .cons (.step_returnstate _ _ _ _ _ _ _) (.cons (.step_skip_seq _ _ _ _ _ _) (by unfold aftE; rw [if_pos rs]; exact .one st')), ms⟩
end

/-! ## Any execution of the Clight program -/
/-- the function that runs, and those that wait, are the module's own, and the terminator is one of the function's -/
def InM (M : TModule) : Calls.Cfg → Prop
  | .run f _ t _ _ k => (∃ fn, M.erase.lookup f = some fn ∧ ∃ b ∈ fn.body, b.2 = t) ∧ ∀ fr ∈ k, ∃ fn, M.erase.lookup fr.f = some fn
  | _ => True
theorem InM.enter {M : TModule} {f l h s k} (a : ∃ fn, M.erase.lookup f = some fn) (b : ∀ fr ∈ k, ∃ fn, M.erase.lookup fr.f = some fn) :
    InM M (Calls.enter M.erase f l h s k) := by
  cases l with
  | none => trivial
  | some l =>
    simp only [Calls.enter]
    cases e : blk M.erase f l with
    | none => trivial
    | some b' =>
      obtain ⟨fn, lk⟩ := a
      refine ⟨⟨fn, lk, b', ?_, rfl⟩, b⟩
      unfold MIR.Calls.blk at e; rw [lk] at e; exact List.mem_of_getElem? e
theorem enter_decl {M : TModule} {X : List Ext} {f l h s k} (a : ∃ fn, M.erase.lookup f = some fn) :
    Calls.enter (decl M X).erase f l h s k = Calls.enter M.erase f l h s k := by
  obtain ⟨fn, lk⟩ := a
  cases l with
  | none => rfl
  | some l => simp only [Calls.enter, decl_blk lk]
/-- how a terminator continues, for a function of the module -/
theorem next_to {M : TModule} {f s k t f' l' k' s'} (i : InM M (.run f [] t h s k)) (e : next M.erase f s k t = .to f' l' k' s') :
    (∃ fn, M.erase.lookup f' = some fn) ∧ ∀ fr ∈ k', ∃ fn, M.erase.lookup fr.f = some fn := by
  obtain ⟨⟨fn, lk, _⟩, w⟩ := i
  unfold next at e; split at e <;> try cases e
  · exact ⟨⟨fn, lk⟩, w⟩
  · split at e <;> cases e
    · exact ⟨⟨fn, lk⟩, w⟩
    · exact ⟨w _ (.head _), fun fr h => w fr (.tail _ h)⟩
  · rename_i q
    obtain ⟨fn', lk', _⟩ := stepM_call q
    refine ⟨⟨fn', lk'⟩, fun fr h => ?_⟩
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨fn, lk⟩
    · exact w fr h
/-- a terminator that isn't an external call does the same with the declarations added -/
theorem next_decl {M : TModule} {X : List Ext} {f s k t} (n : ∀ g as d ty l, t = .call g as d ty l → ∃ fn, M.erase.lookup g = some fn) :
    next (decl M X).erase f s k t = next M.erase f s k t := by
  have : stepM (decl M X).erase s t = stepM M.erase s t := by
    cases t with
    | call g as d ty l => obtain ⟨fn, lk⟩ := n _ _ _ _ _ rfl; simp only [stepM, lk, decl_look lk]
    | _ => rfl
  unfold next; rw [this]
/-- an external call, or none -/
theorem ext_or {M : TModule} (s : Loc') (t : Term) (f k) : (∃ g as d ty l, t = .call g as d ty l ∧ M.erase.lookup g = none ∧
      ((∃ ns, evArgs s as = some ns ∧ next M.erase f s k t = .ext g ns d ty l) ∨ next M.erase f s k t = .ub)) ∨
    ((∀ g as d ty l, t = .call g as d ty l → ∃ fn, M.erase.lookup g = some fn) ∧ ∀ g ns d ty l, next M.erase f s k t ≠ .ext g ns d ty l) := by
  cases t with
  | call g as d ty l =>
    cases lk : M.erase.lookup g with
    | none =>
      refine .inl ⟨g, as, d, ty, l, rfl, lk, ?_⟩
      cases ea : evArgs s as with
      | none => exact .inr (by simp only [next, stepM, lk, stepT, ea])
      | some ns => exact .inl ⟨ns, rfl, by simp only [next, stepM, lk, stepT, ea]⟩
    | some fn =>
      refine .inr ⟨fun g' _ _ _ _ e => by cases e; exact ⟨fn, lk⟩, fun g' ns d' ty' l' e => ?_⟩
      simp only [next, stepM, lk] at e
      cases ev : evVals s as with
      | none => rw [ev] at e; cases e
      | some vs => rw [ev] at e; by_cases q : vs.length = fn.nargs <;> simp only [q, if_true, if_false] at e <;> cases e
  | switch o us other =>
    refine .inr ⟨fun _ _ _ _ _ e => (by cases e), fun g ns d ty l e => ?_⟩
    simp only [next, stepM, stepT] at e
    cases h1 : (evO s o).bind toInt with
    | none => rw [h1] at e; cases e
    | some n => rw [h1] at e; simp only at e; cases h2 : pick n us other <;> rw [h2] at e <;> cases e
  | assert o b l =>
    refine .inr ⟨fun _ _ _ _ _ e => (by cases e), fun g ns d ty l' e => ?_⟩
    simp only [next, stepM, stepT] at e
    cases h1 : evO s o with
    | none => rw [h1] at e; cases e
    | some v => rw [h1] at e; cases v <;> try cases e
                rename_i b'; by_cases q : b' = b <;> simp only [q, if_true, if_false] at e <;> cases e
  | ret => exact .inr ⟨fun _ _ _ _ _ e => (by cases e), fun g ns d ty l e => by cases k <;> cases e⟩
  | _ => exact .inr ⟨fun _ _ _ _ _ e => (by cases e), fun g ns d ty l e => by cases e⟩

section
variable {xi : ExternalCalls.ExternalCalls} {ge : genv} {P : statement} {M : TModule} {X : List Ext} {μ : MemMap} {R0 : Ty} {K0 : cont}
  {D : Nat → Prop} {m0 : mem}
/-- a silent step of the module -/
theorem own_step (hP : noLab P) (hK : call_cont K0 = K0) (Lk : LinkedX P ge M X) (Sp : Sep μ) {f ss t h s k c e S} (i : InM M (.run f ss t h s k))
    (n : ss = [] → (∀ g as d ty l, t = .call g as d ty l → ∃ fn, M.erase.lookup g = some fn) ∧ ∀ g ns d ty l, next M.erase f s k t ≠ .ext g ns d ty l)
    (d : Calls.Step M.erase (.run f ss t h s k) e c) (nu : c ≠ .ub) (H : MS P (decl M X) μ R0 K0 D m0 (.run f ss t h s k) S) :
    e = [] ∧ InM M c ∧ ∃ S', Plus xi ge S S' ∧ MS P (decl M X) μ R0 K0 D m0 c S' := by
  have d' : Calls.Step (decl M X).erase (.run f ss t h s k) e c ∧ InM M c := by
    cases d with
    | stmt q => exact ⟨.stmt q, i.1, i.2⟩
    | stmtUB q => exact absurd rfl nu
    | to q =>
      obtain ⟨a, b⟩ := next_to i q
      exact ⟨enter_decl (X := X) a ▸ .to ((next_decl (n rfl).1).trans q), .enter a b⟩
    | panic q => exact ⟨.panic ((next_decl (n rfl).1).trans q), trivial⟩
    | ub q => exact absurd rfl nu
    | ext q => exact absurd q ((n rfl).2 _ _ _ _ _)
  obtain ⟨d', i'⟩ := d'
  obtain ⟨e1, S', p, ms⟩ := sim_at (xi := xi) (ge := ge) hP hK Sp (fun f1 t1 h1 s1 k1 q g as d ty l qt sg gs => by
    cases q
    obtain ⟨fn, lk⟩ := (n rfl).1 _ _ _ _ _ qt
    obtain ⟨sg', a, b⟩ := sigs_int (X := X) lk
    rw [gs] at b; cases b
    exact Lk.own g _ a) d' nu H
  exact ⟨e1, i', S', p, ms⟩
end

/-- the external functions that `X` declares are input and output -/
def IsIO (xi : ExternalCalls.ExternalCalls) (X : List Ext) : Prop :=
  ∀ e ∈ X, xi.external.sem (cstr e.name) e.sg = IOSem (cstr e.name) e.sg
theorem io_isIO (X) : IsIO io X := fun _ _ => rfl

section
variable (xi : ExternalCalls.ExternalCalls) (ge : genv) (M : TModule) (X : List Ext) (μ : MemMap) (R0 : Ty) (K0 : cont)
  (D : Nat → Prop) (m0 : mem) (c0 : Calls.Cfg)
/-- before an external call: the Clight state, the events so far, and what comes after an answer -/
def AtExt (w : List Ev) (S : state) : Prop :=
  ∃ f g as d ty l h s k ns, Calls.Runs M.erase c0 w (.run f [] (.call g as d ty l) h s k) ∧ InM M (.run f [] (.call g as d ty l) h s k) ∧
    next M.erase f s k (.call g as d ty l) = .ext g ns d ty l ∧
    ∃ e ∈ X, e.name = g ∧ retT ty = e.ret ∧ e.params.length = ns.length ∧ ∃ cvs K m, S = .Callstate e.fd cvs K m ∧
      (∀ ge', eventval_list_match ge' (encEs e.params ns) (e.sg.sig_args.map proj_xtype) cvs) ∧
      ∀ v k' rv c, (match e.ret with | .int t => v = .int k' ∧ t.In k' ∧ rv = encI t k' | _ => v = .unit) →
        Calls.enter (decl M X).erase f (some l) h (up s d v) k = c → c ≠ .ub →
        ∃ S', Plus xi ge (.Returnstate rv K m) S' ∧ MS halt (decl M X) μ R0 K0 D m0 c S'
/-- a Clight state on the way to one that matches -/
def OnWay (w : List Ev) (n : Nat) (S : state) : Prop :=
  ∃ S', Steps xi ge n S S' ∧ ((∃ c, Calls.Runs M.erase c0 w c ∧ InM M c ∧ MS halt (decl M X) μ R0 K0 D m0 c S') ∨ AtExt xi ge M X μ R0 K0 D m0 c0 w S')
/-- the module has ended, and the program is on the way to its own end, with the same result -/
def Ending (w : List Ev) (S : state) : Prop :=
  ∃ h s r n m, Calls.Runs M.erase c0 w (.done h s) ∧ s 0 = .int r ∧ i32.In r ∧ Steps xi ge n S (.Returnstate (.Vint (Cl.I r)) .Kstop m)
/-- where the state can be after the events `w` of the module: on the way to a matching one, or to the end, or, if the module has panicked, in the
    endless loop -/
def Track (w : List Ev) (S : state) : Prop :=
  (∃ n, OnWay xi ge M X μ R0 K0 D m0 c0 w n S) ∨ Ending xi ge M c0 w S ∨ (Halted S ∧ Calls.Runs M.erase c0 w .panic)
/-- **The invariant**: the events so far are those of an execution of the module, and the state keeps track of it -/
def Inv (t : trace) (S : state) : Prop := ∃ w, EvT X w t ∧ Track xi ge M X μ R0 K0 D m0 c0 w S
/-- whoever called the module's function, in `K0`, ends the program silently with its result as the exit code -/
def Back : Prop := R0 ≠ .unit ∧ ∀ v cv m, VR μ R0 v cv → ∃ r n m', v = .int r ∧ i32.In r ∧ Steps xi ge n (.Returnstate cv K0 m) (.Returnstate (.Vint (Cl.I r)) .Kstop m')
theorem back_stop : Back xi ge μ (.int i32) .Kstop := ⟨nofun, fun v cv m V => by
  cases v <;> try exact V.elim
  rename_i r; exact ⟨r, 0, m, rfl, V.1, by rw [V.2]; exact .refl _⟩⟩
end
section
variable {xi : ExternalCalls.ExternalCalls} {ge : genv} {M : TModule} {X : List Ext} {μ : MemMap} {R0 : Ty} {K0 : cont}
  {D : Nat → Prop} {m0 : mem} {c0 : Calls.Cfg}
theorem Inv.runs {t S} (I : Inv xi ge M X μ R0 K0 D m0 c0 t S) : ∃ w c, EvT X w t ∧ Calls.Runs M.erase c0 w c := by
  obtain ⟨w, ev, ⟨n, S', _, ⟨c, r, _⟩ | ⟨f, g, as, d, ty, l, h, s, k, ns, r, _⟩⟩ | ⟨h, s, _, _, _, r, _⟩ | ⟨_, r⟩⟩ := I <;> exact ⟨w, _, ev, r⟩
/-- the four things that a state with the invariant can be -/
inductive Now (xi : ExternalCalls.ExternalCalls) (ge : genv) (M : TModule) (X : List Ext) (μ : MemMap) (R0 : Ty) (K0 : cont)
    (D : Nat → Prop) (m0 : mem) (c0 : Calls.Cfg) (w : List Ev) (S : state) : Prop
  | go {S'} : step2 xi ge S E0 S' → Track xi ge M X μ R0 K0 D m0 c0 w S' → Now xi ge M X μ R0 K0 D m0 c0 w S
  | ext : AtExt xi ge M X μ R0 K0 D m0 c0 w S → Now xi ge M X μ R0 K0 D m0 c0 w S
  | fin {r m h s} : S = .Returnstate (.Vint (Cl.I r)) .Kstop m → Calls.Runs M.erase c0 w (.done h s) → s 0 = .int r → i32.In r → Now xi ge M X μ R0 K0 D m0 c0 w S
  | panic : Halted S → Calls.Runs M.erase c0 w .panic → Now xi ge M X μ R0 K0 D m0 c0 w S
theorem OnWay.plus {w S S1} (p : Plus xi ge S S1) (h : OnWay xi ge M X μ R0 K0 D m0 c0 w 0 S1) : Now xi ge M X μ R0 K0 D m0 c0 w S := by
  obtain ⟨n, l, st⟩ := p
  obtain ⟨S', z, h⟩ := h
  cases z
  cases st with
  | refl => omega
  | step a b => exact .go a (.inl ⟨_, _, b, h⟩)
theorem Ending.now {w S} (h : Ending xi ge M c0 w S) : Now xi ge M X μ R0 K0 D m0 c0 w S := by
  obtain ⟨h, s, r, n, m, rn, e, i, st⟩ := h
  cases st with
  | refl => exact .fin rfl rn e i
  | step a b => exact .go a (.inr (.inl ⟨h, s, r, _, m, rn, e, i, b⟩))
theorem calls_ty (Lk : LinkedX halt ge M X) {f g as d ty l h s k e} (i : InM M (.run f [] (.call g as d ty l) h s k)) (n : M.erase.lookup g = none)
    (mem : e ∈ X) (en : e.name = g) : retT ty = e.ret := by
  obtain ⟨⟨fn, lk, b, hb, eb⟩, _⟩ := i
  have := lookup_mem lk
  unfold TModule.erase at this
  obtain ⟨p, mp, ep⟩ := List.mem_map.1 this
  cases ep
  have q := List.all_eq_true.1 (List.all_eq_true.1 Lk.calls p mp) b hb
  rw [eb] at q
  simp only [n, Option.isSome_none, Bool.false_or] at q
  have := List.all_eq_true.1 q e mem
  simpa [en] using this
theorem OnWay.now (hK : call_cont K0 = K0) (bk : Back xi ge μ R0 K0) (Lk : LinkedX halt ge M X) (Sp : Sep μ) (nu : ∀ w c, Calls.Runs M.erase c0 w c → c ≠ .ub)
    {w n S} (h : OnWay xi ge M X μ R0 K0 D m0 c0 w n S) : Now xi ge M X μ R0 K0 D m0 c0 w S := by
  obtain ⟨S', st, h⟩ := h
  cases st with
  | step a b => exact .go a (.inl ⟨_, _, b, h⟩)
  | refl =>
    rcases h with ⟨c, r, i, ms⟩ | h
    · cases c with
      | ub => exact absurd rfl (nu _ _ r)
      | panic => obtain ⟨cf, k, e, le, m, rfl⟩ := ms; exact .panic ⟨cf, k, e, le, m, .inl rfl⟩ r
      | done h s =>
        obtain ⟨cv, m, rfl, _, V⟩ := ms
        obtain ⟨x, n, m', e, i, st⟩ := bk.2 _ _ m (V bk.1)
        exact Ending.now ⟨h, s, x, n, m', r, e, i, st⟩
      | run f ss t h s k =>
        have own : (ss = [] → (∀ g as d ty l, t = .call g as d ty l → ∃ fn, M.erase.lookup g = some fn) ∧ ∀ g ns d ty l, next M.erase f s k t ≠ .ext g ns d ty l) →
            Now xi ge M X μ R0 K0 D m0 c0 w S := fun q => by
          obtain ⟨e, c', d⟩ := Calls.progress M.erase f ss t h s k
          have r' := Calls.Runs.snoc r d
          obtain ⟨rfl, i', S1, p, ms'⟩ := own_step (xi := xi) halt_noLab hK Lk Sp i q d (nu _ _ r') ms
          rw [List.append_nil] at r'
          exact OnWay.plus p ⟨S1, .refl _, .inl ⟨c', r', i', ms'⟩⟩
        cases ss with
        | cons => exact own nofun
        | nil =>
          rcases ext_or (M := M) s t f k with ⟨g, as, d, ty, l, rfl, n, ⟨ns, ea, nx⟩ | nx⟩ | q
          · obtain ⟨e, mem, en, len, cvs, K, m, p, ar, back⟩ := ext_call (xi := xi) halt_noLab Lk n ea ms
            exact OnWay.plus p ⟨_, .refl _, .inr ⟨f, g, as, d, ty, l, h, s, k, ns, r, i, nx, e, mem, en, calls_ty Lk i n mem en, len, cvs, K, m, rfl, ar, back⟩⟩
          · exact absurd rfl (nu _ _ (.snoc r (.ub nx)))
          · exact own fun _ => q
    · exact .ext h
theorem Inv.now (hK : call_cont K0 = K0) (bk : Back xi ge μ R0 K0) (Lk : LinkedX halt ge M X) (Sp : Sep μ) (nu : ∀ w c, Calls.Runs M.erase c0 w c → c ≠ .ub)
    {t S} (h : Inv xi ge M X μ R0 K0 D m0 c0 t S) : ∃ w, EvT X w t ∧ Now xi ge M X μ R0 K0 D m0 c0 w S := by
  obtain ⟨w, ev, ⟨n, h⟩ | h | ⟨h, r⟩⟩ := h
  · exact ⟨w, ev, h.now hK bk Lk Sp nu⟩
  · exact ⟨w, ev, h.now⟩
  · exact ⟨w, ev, .panic h r⟩
theorem AtExt.loud (hx : IsIO xi X) {w S t S'} (h : AtExt xi ge M X μ R0 K0 D m0 c0 w S) (st : step2 xi ge S t S') : t ≠ E0 := by
  obtain ⟨f, g, as, d, ty, l, h, s, k, ns, r, i, nx, e, mem, en, rt, len, cvs, K, m, rfl, ar, back⟩ := h
  cases st with
  | step_external_function _ _ _ _ _ _ _ rv _ m' hc =>
    have hc : IOSem (cstr e.name) e.sg (Globalenvs.Genv.to_senv ge.genv_genv) cvs m t rv m' := by rw [← hx e mem]; exact hc
    cases hc; nofun
/-- what an external call does in Clight, and in the module -/
theorem AtExt.step (Lk : LinkedX halt ge M X) (hx : IsIO xi X) (nu : ∀ w c, Calls.Runs M.erase c0 w c → c ≠ .ub) {w t0 S t S'} (ev : EvT X w t0) (h : AtExt xi ge M X μ R0 K0 D m0 c0 w S) (st : step2 xi ge S t S') :
    Inv xi ge M X μ R0 K0 D m0 c0 (Eapp t0 t) S' := by
  obtain ⟨f, g, as, d, ty, l, h, s, k, ns, r, i, nx, e, mem, en, rt, len, cvs, K, m, rfl, ar, back⟩ := h
  cases st with
  | step_external_function _ _ _ _ _ _ _ rv _ m' hc =>
    have hc : IOSem (cstr e.name) e.sg (Globalenvs.Genv.to_senv ge.genv_genv) cvs m t rv m' := by rw [← hx e mem]; exact hc
    cases hc with
    | intro args a get tya valid =>
      cases Events.eventval_list_match_determ_2 _ _ _ _ get _ (ar _)
      -- the answer in the module
      have ok := List.all_eq_true.1 Lk.ok e mem
      unfold Ext.ok at ok; rw [Bool.and_eq_true] at ok
      have ans : ∃ v k', IsRet ty v k' ∧ (match e.ret with | .int t => v = .int k' ∧ t.In k' ∧ resV e.sg.sig_res a = encI t k' | _ => v = .unit) ∧
          (match e.ret with | .int t => k' = ansN t a | _ => k' = 0) := by
        have o := ok.2
        have q : eventval_type a = proj_xtype (rettype_of_type (cT e.ret)) := tya
        have q' : resV e.sg.sig_res a = resV (rettype_of_type (cT e.ret)) a := rfl
        rw [q']
        cases h1 : e.ret <;> rw [h1] at o q rt <;> first | (cases o; done) | skip
        · rename_i t'
          cases ty with
          | none => cases rt
          | some t2 =>
            cases rt
            obtain ⟨a1, a2⟩ := ans_ok o q
            exact ⟨_, _, ⟨rfl, a2⟩, ⟨rfl, a2, a1⟩, rfl⟩
        · cases ty with
          | none => exact ⟨_, _, ⟨rfl, rfl⟩, rfl, rfl⟩
          | some t2 => cases rt
      obtain ⟨v, k', ir, hv, hk⟩ := ans
      have r' := Calls.Runs.snoc r (.ext nx ir)
      have own : ∃ fn, M.erase.lookup f = some fn := let ⟨⟨fn, lk, _⟩, _⟩ := i; ⟨fn, lk⟩
      obtain ⟨S1, ⟨n, _, p⟩, ms⟩ := back v k' (resV e.sg.sig_res a) _ hv (enter_decl own) (nu _ _ r')
      exact ⟨_, ev.app (.cons ⟨e, mem, en, len, a, by rw [en], tya, hk⟩ .nil), .inl ⟨n, S1, p, .inl ⟨_, r', .enter own i.2, ms⟩⟩⟩
theorem Inv.step (hK : call_cont K0 = K0) (hx : IsIO xi X) (Lk : LinkedX halt ge M X) (Sp : Sep μ) (nu : ∀ w c, Calls.Runs M.erase c0 w c → c ≠ .ub)
    (bk : Back xi ge μ R0 K0) {t0 S t S'} (h : Inv xi ge M X μ R0 K0 D m0 c0 t0 S) (st : step2 xi ge S t S') : Inv xi ge M X μ R0 K0 D m0 c0 (Eapp t0 t) S' := by
  obtain ⟨w, ev, h⟩ := h.now hK bk Lk Sp nu
  have e0 : Eapp t0 E0 = t0 := List.append_nil _
  cases h with
  | go a b => obtain ⟨rfl, rfl⟩ := E0_det a st; rw [e0]; exact ⟨w, ev, b⟩
  | ext h => exact h.step Lk hx nu ev st
  | fin e _ _ _ => subst e; cases st
  | panic h r =>
    obtain ⟨s', a, h'⟩ := h.step (xi := xi) (ge := ge)
    obtain ⟨rfl, rfl⟩ := E0_det a st; rw [e0]; exact ⟨w, ev, .inr (.inr ⟨h', r⟩)⟩
end

/-! ## Behaviours -/
/-- the first `n` events of an infinite trace -/
def first (T : traceinf) (n : Nat) : trace := (List.range n).map T
/-- **A behaviour of a program whose `main` returns an `i32`, seen from the module**, which starts in `c0`: it ends when the module does, after the
    same events and with the same result; or it runs forever without further events, because the module panics or does the same; or it
    runs forever with infinitely many events, and the first `n` are those of an execution of the module, for every `n`.  "Undefined" is missing. -/
inductive Shows (M : Module) (X : List Ext) (c0 : Calls.Cfg) : program_behavior → Prop
  | ends {t w h s r} : EvT X w t → Calls.Runs M c0 w (.done h s) → s 0 = .int r → i32.In r → Shows M X c0 (.Terminates t (Cl.I r))
  | panics {t w} : EvT X w t → Calls.Runs M c0 w .panic → Shows M X c0 (.Diverges t)
  | silent {t w c} : EvT X w t → Calls.Runs M c0 w c → (r : Calls.InfRun M c) → (∀ n, r.e n = []) → Shows M X c0 (.Diverges t)
  | reacts {T} : (∀ n, ∃ w c, EvT X w (first T n) ∧ Calls.Runs M c0 w c) → Shows M X c0 (.Reacts T)

theorem first_app (T' : traceinf) : ∀ (t : trace) (k : Nat), k ≤ t.length → first (Eappinf t T') k = t.take k
  | [], 0, _ => rfl
  | [], k + 1, h => by simp at h
  | e :: t, 0, _ => rfl
  | e :: t, k + 1, h => by
    have := first_app T' t k (by simpa using h)
    unfold first at this ⊢
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.take_succ_cons, ← this]; rfl
theorem app_inf (T : traceinf) : ∀ (a b : trace), Eappinf (Eapp a b) T = Eappinf a (Eappinf b T)
  | [], _ => rfl
  | e :: a, b => by
    show Events.Econsinf e (Eappinf (Eapp a b) T) = Events.Econsinf e (Eappinf a (Eappinf b T)); rw [app_inf T a b]
theorem EvT.take {X w t} (h : EvT X w t) : ∀ k, EvT X (w.take k) (List.take k t) := by
  induction h with
  | nil => intro k; cases k <;> exact .nil
  | cons e _ ih => intro k; cases k with
    | zero => exact .nil
    | succ k => exact .cons e (ih k)
theorem EvT.len {X w t} (h : EvT X w t) : w.length = List.length t := by
  induction h with
  | nil => rfl
  | cons _ _ ih => exact congrArg (· + 1) ih
/-- an execution passes through all shorter histories -/
theorem runs_take {M : Module} {c0 w c} (h : Calls.Runs M c0 w c) : ∀ k, ∃ c', Calls.Runs M c0 (w.take k) c' := by
  induction h with
  | refl => intro k; exact ⟨_, by rw [List.take_nil]; exact .refl _⟩
  | @snoc w c' e c'' r d ih =>
    intro k
    have l : e.length ≤ 1 := by cases d <;> simp
    by_cases q : k ≤ w.length
    · obtain ⟨c1, r1⟩ := ih k; exact ⟨c1, by rw [List.take_append_of_le_length q]; exact r1⟩
    · exact ⟨c'', by rw [List.take_of_length_le (by rw [List.length_append]; omega)]; exact .snoc r d⟩

section
variable {xi : ExternalCalls.ExternalCalls} {ge : genv} {M : TModule} {X : List Ext} {μ : MemMap} {R0 : Ty} {K0 : cont}
  {D : Nat → Prop} {m0 : mem} {c0 : Calls.Cfg}
theorem silent_steps : ∀ {n a b}, Steps xi ge n a b → Smallstep.forever_silent (step2 xi) ge a → Smallstep.forever_silent (step2 xi) ge b
  | _, _, _, .refl _, h => h
  | _, _, _, .step q r, h => by
    obtain ⟨b, q', h'⟩ := silent h
    obtain ⟨_, rfl⟩ := E0_det q q'
    exact silent_steps r h'
/-- if Clight runs forever without events, so does the module, unless it panics -/
theorem silent_run (hK : call_cont K0 = K0) (Lk : LinkedX halt ge M X) (Sp : Sep μ) (hx : IsIO xi X) (bk : Back xi ge μ R0 K0) (nu : ∀ w c, Calls.Runs M.erase c0 w c → c ≠ .ub) {w S n}
    (f : Smallstep.forever_silent (step2 xi) ge S) (h : OnWay xi ge M X μ R0 K0 D m0 c0 w n S) :
    Calls.Runs M.erase c0 w .panic ∨ ∃ c, Calls.Runs M.erase c0 w c ∧ ∃ r : Calls.InfRun M.erase c, ∀ n, r.e n = [] := by
  by_cases np : Calls.Runs M.erase c0 w .panic
  · exact .inl np
  let Q : Calls.Cfg → Prop := fun c => Calls.Runs M.erase c0 w c ∧ InM M c ∧ ∃ S', Smallstep.forever_silent (step2 xi) ge S' ∧ MS halt (decl M X) μ R0 K0 D m0 c S'
  have go : ∀ c, Q c → ∃ c', Calls.Step M.erase c [] c' ∧ Q c' := by
    rintro c ⟨r, i, S', f', ms⟩
    cases c with
    | ub => exact absurd rfl (nu _ _ r)
    | panic => exact absurd r np
    | done h s =>
      obtain ⟨cv, m, rfl, _, V⟩ := ms
      obtain ⟨_, _, _, _, _, st⟩ := bk.2 _ _ m (V bk.1)
      obtain ⟨_, q, _⟩ := silent (silent_steps st f'); cases q
    | run f ss t h s k =>
      have own : (ss = [] → (∀ g as d ty l, t = .call g as d ty l → ∃ fn, M.erase.lookup g = some fn) ∧ ∀ g ns d ty l, next M.erase f s k t ≠ .ext g ns d ty l) →
          ∃ c', Calls.Step M.erase (.run f ss t h s k) [] c' ∧ Q c' := fun q => by
        obtain ⟨e, c', d⟩ := Calls.progress M.erase f ss t h s k
        have r' := Calls.Runs.snoc r d
        obtain ⟨rfl, i', S1, ⟨n, _, p⟩, ms'⟩ := own_step (xi := xi) halt_noLab hK Lk Sp i q d (nu _ _ r') ms
        rw [List.append_nil] at r'
        exact ⟨c', d, r', i', S1, silent_steps p f', ms'⟩
      cases ss with
      | cons => exact own nofun
      | nil =>
        rcases ext_or (M := M) s t f k with ⟨g, as, d, ty, l, rfl, n, ⟨ns, ea, nx⟩ | nx⟩ | q
        · obtain ⟨e, mem, en, len, cvs, K, m, ⟨j, _, p⟩, ar, back⟩ := ext_call (xi := xi) halt_noLab Lk n ea ms
          obtain ⟨_, st, _⟩ := silent (silent_steps p f')
          exact absurd rfl (AtExt.loud (w := w) (R0 := R0) (K0 := K0) (D := D) (m0 := m0) (μ := μ) hx
            ⟨f, g, as, d, ty, l, h, s, k, ns, r, i, nx, e, mem, en, calls_ty Lk i n mem en, len, cvs, K, m, rfl, ar, back⟩ st)
        · exact absurd rfl (nu _ _ (.snoc r (.ub nx)))
        · exact own fun _ => q
  obtain ⟨S', st, h⟩ := h
  have f' := silent_steps st f
  rcases h with ⟨c, r, i, ms⟩ | h
  · let next : {c // Q c} → {c // Q c} := fun c => ⟨(go c.1 c.2).choose, (go c.1 c.2).choose_spec.2⟩
    let seq : Nat → {c // Q c} := fun n => Nat.rec ⟨c, r, i, S', f', ms⟩ (fun _ c => next c) n
    exact .inr ⟨c, r, ⟨fun n => (seq n).1, fun _ => [], rfl, fun n => (go (seq n).1 (seq n).2).choose_spec.1⟩, fun _ => rfl⟩
  · obtain ⟨_, st, _⟩ := silent f'
    exact absurd rfl (h.loud hx st)

theorem inv_star (hK : call_cont K0 = K0) (hx : IsIO xi X) (Lk : LinkedX halt ge M X) (Sp : Sep μ) (nu : ∀ w c, Calls.Runs M.erase c0 w c → c ≠ .ub)
    (bk : Back xi ge μ R0 K0) {S t S'} (st : Smallstep.star (step2 xi) ge S t S') : ∀ {t0}, Inv xi ge M X μ R0 K0 D m0 c0 t0 S → Inv xi ge M X μ R0 K0 D m0 c0 (Eapp t0 t) S' := by
  induction st with
  | star_refl s => intro t0 h; rw [show Eapp t0 E0 = t0 from List.append_nil _]; exact h
  | star_step s1 t1 s2 t2 s3 t q _ e ih =>
    intro t0 h
    rw [e, show Eapp t0 (Eapp t1 t2) = Eapp (Eapp t0 t1) t2 from (List.append_assoc _ _ _).symm]
    exact ih (h.step hK hx Lk Sp nu bk q)
theorem reacts_far {S T} (h : Smallstep.forever_reactive (step2 xi) ge S T) : ∀ n, ∃ t b T', Smallstep.star (step2 xi) ge S t b ∧ T = Eappinf t T' ∧
    n ≤ List.length t ∧ Smallstep.forever_reactive (step2 xi) ge b T' := by
  intro n
  induction n with
  | zero => exact ⟨E0, S, T, .star_refl _, rfl, Nat.zero_le _, h⟩
  | succ n ih =>
    obtain ⟨t, b, T', st, rfl, l, h'⟩ := ih
    obtain ⟨t2, b2, T2, st2, ne, rfl, h2⟩ : ∃ t2 b2 T2, Smallstep.star (step2 xi) ge b t2 b2 ∧ t2 ≠ E0 ∧ T' = Eappinf t2 T2 ∧ Smallstep.forever_reactive (step2 xi) ge b2 T2 :=
      Smallstep.forever_reactive_casesOn (motive := fun a T => ∃ t b T2, Smallstep.star (step2 xi) ge a t b ∧ t ≠ E0 ∧ T = Eappinf t T2 ∧ Smallstep.forever_reactive (step2 xi) ge b T2)
        (fun _ b t T2 st ne h => ⟨t, b, T2, st, ne, rfl, h⟩) h'
    refine ⟨Eapp t t2, b2, T2, Smallstep.star_trans _ _ _ _ _ _ _ st _ _ _ st2 rfl, (app_inf _ _ _).symm, ?_, h2⟩
    have : 0 < List.length t2 := List.length_pos_iff.2 ne
    rw [show List.length (Eapp t t2) = List.length t + List.length t2 from List.length_append]; omega
end

/-- **Every behaviour of the Clight program is one of the module.** -/
theorem shows_of {xi : ExternalCalls.ExternalCalls} {p : Clight.program} {M : TModule} {X : List Ext} {μ : MemMap} {R0 : Ty} {K0 : cont} {D : Nat → Prop} {m0 : mem} {c0 : Calls.Cfg}
    (hK : call_cont K0 = K0) (bk : Back xi (globalenv p) μ R0 K0) (hx : IsIO xi X) (Lk : LinkedX halt (globalenv p) M X) (Sp : Sep μ) (nu : ∀ w c, Calls.Runs M.erase c0 w c → c ≠ .ub) {S beh}
    (h : Inv xi (globalenv p) M X μ R0 K0 D m0 c0 E0 S) (hb : state_behaves (semantics2 xi p) S beh) : Shows M.erase X c0 beh := by
  have far := fun {t S'} (st : Smallstep.star (step2 xi) (globalenv p) S t S') => (inv_star hK hx Lk Sp nu bk st h).now hK bk Lk Sp nu
  cases hb with
  | state_terminates t s' r st fin =>
    cases fin
    obtain ⟨w, ev, n⟩ := far st
    cases n with
    | go a _ => cases a
    | ext h => obtain ⟨f, g, as, d, ty, l, h, s, k, ns, r, i, nx, e, mem, en, rt, len, cvs, K, m, q, _⟩ := h; cases q
    | fin q r e i => cases q; exact .ends ev r e i
    | panic h _ => obtain ⟨_, _, _, _, _, q | q | q⟩ := h <;> cases q
  | state_diverges t s' st f =>
    obtain ⟨w, ev, ⟨n, o⟩ | ⟨_, _, _, _, _, _, _, _, q⟩ | ⟨_, r⟩⟩ := inv_star hK hx Lk Sp nu bk st h
    · rcases silent_run hK Lk Sp hx bk nu f o with r | ⟨c, r, i, q⟩
      · exact .panics ev r
      · exact .silent ev r i q
    · obtain ⟨_, q', _⟩ := silent (silent_steps q f); cases q'
    · exact .panics ev r
  | state_reacts T f =>
    refine .reacts fun n => ?_
    obtain ⟨t, b, T', st, rfl, l, _⟩ := reacts_far f n
    obtain ⟨w, c, ev, r⟩ := (inv_star hK hx Lk Sp nu bk st h).runs
    obtain ⟨c', r'⟩ := runs_take r n
    exact ⟨_, c', by rw [first_app _ _ _ l]; exact ev.take n, r'⟩
  | state_goes_wrong t s' st no nf =>
    obtain ⟨w, ev, n⟩ := far st
    cases n with
    | go a _ => exact absurd a (no _ _)
    | ext h =>
      obtain ⟨f, g, as, d, ty, l, h, s, k, ns, r, i, nx, e, mem, en, rt, len, cvs, K, m, rfl, ar, _⟩ := h
      -- some answer exists
      have : ∃ a, eventval_type a = proj_xtype e.sg.sig_res ∧ ∀ ge, eventval_valid ge a := by
        have ok := List.all_eq_true.1 Lk.ok e mem
        unfold Ext.ok at ok; rw [Bool.and_eq_true] at ok
        have o := ok.2
        show ∃ a, eventval_type a = proj_xtype (rettype_of_type (cT e.ret)) ∧ _
        cases h1 : e.ret <;> rw [h1] at o <;> first | (cases o; done) | skip
        · rcases okI_cases o with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            first | exact ⟨.EVint (Cl.I 0), rfl, fun _ => trivial⟩ | exact ⟨.EVlong (Cl.L 0), rfl, fun _ => trivial⟩
        · exact ⟨.EVint (Cl.I 0), rfl, fun _ => trivial⟩
      obtain ⟨a, ta, va⟩ := this
      have hc : xi.external.sem (cstr e.name) e.sg (Globalenvs.Genv.to_senv (globalenv p).genv_genv) cvs m
          [.Event_syscall (cstr e.name) (encEs e.params ns) a] (resV e.sg.sig_res a) m := by
        rw [hx e mem]; exact .intro _ _ _ a (ar _) ta (va _)
      exact absurd (.step_external_function (.EF_external (cstr e.name) e.sg) _ _ _ cvs K m _ _ m hc) (no _ _)
    | fin q _ _ _ => subst q; exact absurd (.intro _ _) (nf (Cl.I _))
    | panic h _ => obtain ⟨s', a, _⟩ := h.step (xi := xi) (ge := globalenv p); exact absurd a (no _ _)

/-! ## Whole programs -/
/-- the program's declarations, and CompCert's run-time helpers behind them -/
def defsD : Nat → List Ext → List (ident × AST.globdef Clight.fundef type)
  | i, [] => helpersE i helpers
  | i, e :: X => (fid i, .Gfun e.fd) :: defsD (i + 1) X
def defsX : Nat → List function → List Ext → List (ident × AST.globdef Clight.fundef type)
  | i, [], X => defsD i X
  | i, f :: fs, X => (fid i, .Gfun (.Internal f)) :: defsX (i + 1) fs X
/-- the translated functions and the declared ones as a Clight program; `main` is function number `m` -/
def progX (fs : List function) (X : List Ext) (m : Nat) : Clight.program :=
  { prog_defs := defsX 0 fs X, prog_public := (List.range fs.length).map fid, prog_main := fid m,
    prog_types := [], prog_comp_env := _, prog_comp_env_eq := rfl }
theorem defsD_names : ∀ {X : List Ext} {i x}, x ∈ (defsD i X).map Prod.fst → ∃ j, i ≤ j ∧ x = fid j
  | [], i, x, h => helpers_names h
  | e :: X, i, x, h => by
    simp only [defsD, List.map_cons, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨i, Nat.le_refl _, rfl⟩
    · obtain ⟨j, a, b⟩ := defsD_names h; exact ⟨j, by omega, b⟩
theorem defsD_norep : ∀ {X : List Ext} {i}, list_norepet ((defsD i X).map Prod.fst)
  | [], i => helpers_norep
  | e :: X, i => .cons _ (fun h => by
      obtain ⟨j, a, b⟩ := defsD_names h; have := pos_inj b; omega) defsD_norep
theorem defsX_names : ∀ {fs : List function} {X : List Ext} {i x}, x ∈ (defsX i fs X).map Prod.fst → ∃ j, i ≤ j ∧ x = fid j
  | [], X, i, x, h => defsD_names h
  | f :: fs, X, i, x, h => by
    simp only [defsX, List.map_cons, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨i, Nat.le_refl _, rfl⟩
    · obtain ⟨j, a, b⟩ := defsX_names h; exact ⟨j, by omega, b⟩
theorem defsX_norep : ∀ {fs : List function} {X : List Ext} {i}, list_norepet ((defsX i fs X).map Prod.fst)
  | [], X, i => defsD_norep
  | f :: fs, X, i => .cons _ (fun h => by
      obtain ⟨j, a, b⟩ := defsX_names h; have := pos_inj b; omega) defsX_norep
theorem defsX_fn : ∀ {fs : List function} {X : List Ext} {i j : Nat} {cf : function}, fs[j]? = some cf → (fid (i + j), .Gfun (.Internal cf)) ∈ defsX i fs X
  | [], X, i, j, cf, h => by simp at h
  | f :: fs, X, i, j, cf, h => by
    cases j with
    | zero => simp at h; subst h; exact List.mem_cons_self
    | succ j => refine List.mem_cons_of_mem _ ?_; rw [show i + (j + 1) = i + 1 + j by omega]; exact defsX_fn (by simpa using h)
theorem defsD_ext : ∀ {X : List Ext} {i j : Nat} {e : Ext}, X[j]? = some e → (fid (i + j), .Gfun e.fd) ∈ defsD i X
  | [], i, j, e, h => by simp at h
  | x :: X, i, j, e, h => by
    cases j with
    | zero => simp at h; subst h; exact List.mem_cons_self
    | succ j => refine List.mem_cons_of_mem _ ?_; rw [show i + (j + 1) = i + 1 + j by omega]; exact defsD_ext (by simpa using h)
theorem defsX_ext : ∀ {fs : List function} {X : List Ext} {i j : Nat} {e : Ext}, X[j]? = some e → (fid (i + fs.length + j), .Gfun e.fd) ∈ defsX i fs X
  | [], X, i, j, e, h => defsD_ext h
  | f :: fs, X, i, j, e, h => by
    refine List.mem_cons_of_mem _ ?_
    rw [show i + (f :: fs).length + j = i + 1 + fs.length + j by simp; omega]; exact defsX_ext h
theorem defsX_var {id v} : ∀ {fs : List function} {X : List Ext} {i : Nat}, (id, AST.globdef.Gvar v) ∉ defsX i fs X := by
  have h0 : ∀ {hs : List (String × List type × type)} {i : Nat}, (id, AST.globdef.Gvar v) ∉ helpersE i hs := by
    intro hs; induction hs with
    | nil => intro i h; cases h
    | cons f fs ih => intro i h; cases h with | tail _ h => exact ih h
  have h1 : ∀ {X : List Ext} {i : Nat}, (id, AST.globdef.Gvar v) ∉ defsD i X := by
    intro X; induction X with
    | nil => intro i h; exact h0 h
    | cons f fs ih => intro i h; cases h with | tail _ h => exact ih h
  intro fs; induction fs with
  | nil => intro X i h; exact h1 h
  | cons f fs ih => intro X i h; cases h with | tail _ h => exact ih h
theorem fnsE_len {P Sg} : ∀ {M : TModule} {fs}, fnsE P Sg M = some fs → fs.length = M.length
  | [], fs, c => by cases c; rfl
  | (g, F) :: M, fs, c => by
    simp only [fnsE] at c; split at c <;> cases c
    rename_i f fs k1 k2; exact congrArg (· + 1) (fnsE_len k2)

section
variable {M : TModule} {X : List Ext} {fs : List function} {mn : Nat} {g : String} {F : TFn}
theorem find_X {id d} (h : (id, d) ∈ defsX 0 fs X) : ∃ b, Globalenvs.Genv.find_symbol (globalenv (progX fs X mn)).genv_genv id = some b ∧
    Globalenvs.Genv.find_def (globalenv (progX fs X mn)).genv_genv b = some d :=
  (Globalenvs.Genv.find_def_symbol _ _ (program_of_program (progX fs X mn)) _ _).1 (AST.prog_defmap_norepet _ _ (program_of_program (progX fs X mn)) _ _ defsX_norep h)
theorem linkedX {P} (c : compileX P M X = some fs) : LinkedX P (globalenv (progX fs X mn)) M X := by
  obtain ⟨⟨h1, h2⟩, c⟩ := ite_some' c
  refine ⟨fun g sg h => ?_, fun i e h => ?_, h1, h2⟩
  · obtain ⟨j, F, a, b, rfl⟩ := sigsFrom_get h
    obtain ⟨cf, k1, k2⟩ := fnsE_get c a
    obtain ⟨bk, q1, q2⟩ := find_X (mn := mn) (defsX_fn (i := 0) (X := X) k1)
    exact ⟨bk, cf, F, q1, (Globalenvs.Genv.find_funct_ptr_iff _ _ _ _ _).2 q2, decl_look b, rfl, rfl, k2⟩
  · obtain ⟨bk, q1, q2⟩ := find_X (mn := mn) (defsX_ext (i := 0) (fs := fs) h)
    rw [Nat.zero_add, fnsE_len c] at q1
    exact ⟨bk, q1, (Globalenvs.Genv.find_funct_ptr_iff _ _ _ _ _).2 q2⟩

/-- **A program with input and output, at the level of Clight.** If the module does nothing undefined, whatever its functions are answered, then every
    behaviour of the Clight program is one of the module, with the same events. -/
theorem io_behaves {xi : ExternalCalls.ExternalCalls} (hx : IsIO xi X) (c : compileX halt M X = some fs) (I : IsMain M mn g F)
    (nu : ∀ w c, Calls.Runs M.erase (Calls.enter M.erase g (some 0) hempty (argL []) []) w c → c ≠ .ub)
    {beh} (h : program_behaves (semantics2 xi (progX fs X mn)) beh) : Shows M.erase X (Calls.enter M.erase g (some 0) hempty (argL []) []) beh := by
  have Lk := linkedX (mn := mn) c
  obtain ⟨_, c'⟩ := ite_some' c
  obtain ⟨cf, k1, k2⟩ := fnsE_get c' I.at_
  have mem := defsX_fn (i := 0) (X := X) k1
  rw [Nat.zero_add] at mem
  obtain ⟨b, q1, q2⟩ := find_X (mn := mn) mem
  have q2 := (Globalenvs.Genv.find_funct_ptr_iff _ _ _ _ _).2 q2
  have Y := facts k2
  cases h with
  | program_goes_initially_wrong no =>
    obtain ⟨m0, h0⟩ := Globalenvs.Genv.init_mem_exists _ _ (program_of_program (progX fs X mn)) (fun id v h => absurd h defsX_var)
    refine absurd (.intro b _ m0 h0 q1 q2 ?_) (no _)
    show type_of_function cf = _
    unfold type_of_function; rw [Y.params, hid_types, Y.ret, Y.cc, I.args, I.ret]; rfl
  | program_runs s _ hs hb =>
    obtain ⟨b', f, m0, h0, h1, h2, _⟩ := hs
    cases q1.symm.trans h1
    cases q2.symm.trans h2
    have own : ∃ fn, M.erase.lookup g = some fn := ⟨_, I.look⟩
    obtain ⟨S1, ⟨n, _, p⟩, ms⟩ := call_ok (xi := xi) (ge := globalenv (progX fs X mn)) (P := halt) (M := decl M X) (μ := fun _ => none) (R0 := .int i32) (K0 := .Kstop) (D := fun _ => False) (m0 := m0)
      (hv := []) (cvs := []) (vs := []) (Bs := []) (rp := none) (kF := []) (h := hempty) (m := m0) (K := .Kstop) rfl
      (⟨decl_look I.look, k2⟩ : IsFn halt (decl M X) g F cf) (by rw [I.args]; rfl) (by unfold Hid; rw [I.ret]; rfl)
      (.init (fun a v h => by cases h) (fun a h => absurd rfl h)) (by rw [I.ret]; exact ⟨rfl, rfl, rfl, .inr rfl⟩) (enter_decl own) (nu _ _ (.refl _))
    exact shows_of (K0 := .Kstop) rfl (back_stop _ _ _) hx Lk (fun _ _ _ _ _ _ _ _ _ h => by cases h) nu
      (S := .Callstate (.Internal cf) [] .Kstop m0) (μ := fun _ => none) (D := fun _ => False) (m0 := m0)
      ⟨[], .nil, .inl ⟨n, S1, p, .inl ⟨_, .refl _, .enter own (fun fr h => by cases h), ms⟩⟩⟩ hb

/-- **What the logic says about such a program**, for all that it does.  It ends with the postcondition, for the events that it has shown; or it
    is silent for ever after some events, which takes a panic that the specification allows or an endless loop of the module; or it goes on
    for ever, and after any number of events the annotation of some block holds, which is where a specification of infinite histories comes from. -/
theorem io_verified {xi : ExternalCalls.ExternalCalls} (hx : IsIO xi X) (c : compileX halt M X = some fs) (I : IsMain M mn g F) {S : Spec} (vc : Calls.VC M.erase S) {γ : S.G g}
    (pre : S.pre ⟨g, γ⟩ [] hempty []) {beh} (h : program_behaves (semantics2 xi (progX fs X mn)) beh) :
    (∃ t w r h1, beh = .Terminates t (Cl.I r) ∧ EvT X w t ∧ i32.In r ∧ S.post ⟨g, γ⟩ (.int r) h1 w) ∨
    (∃ t w, beh = .Diverges t ∧ EvT X w t ∧ (S.mp ⟨g, γ⟩ ∨ ∃ c, Calls.Runs M.erase (Calls.enter M.erase g (some 0) hempty (argL []) []) w c ∧
      ∃ r : Calls.InfRun M.erase c, ∀ n, r.e n = [])) ∨
    (∃ T, beh = .Reacts T ∧ ∀ n, ∃ w, EvT X w (first T n) ∧ ((∃ x l h s, S.J x l h s w) ∨ ∃ r h, S.post ⟨g, γ⟩ r h w)) := by
  have len : ([] : List Val).length = F.fn.nargs := by
    obtain ⟨_, c'⟩ := ite_some' c
    obtain ⟨cf, _, k2⟩ := fnsE_get c' I.at_
    rw [← (facts k2).plen, I.args]; rfl
  have good := fun {w c} (r : Calls.Runs M.erase (Calls.enter M.erase g (some 0) hempty (argL []) []) w c) =>
    module_sound vc ⟨g, γ⟩ I.look len pre (fun _ => .inl ⟨rfl, rfl⟩ : Join hempty hempty hempty) r
  cases io_behaves hx c I (fun _ _ r => (good r).noUB) h with
  | ends ev r e i => obtain ⟨h1, _, p⟩ := (good r).post _ _ rfl; rw [e] at p; exact .inl ⟨_, _, _, h1, rfl, ev, i, p⟩
  | panics ev r => exact .inr (.inl ⟨_, _, rfl, ev, .inl ((good r).panics rfl)⟩)
  | silent ev r i q => exact .inr (.inl ⟨_, _, rfl, ev, .inr ⟨_, r, i, q⟩⟩)
  | reacts q => exact .inr (.inr ⟨_, rfl, fun n => let ⟨w, c, ev, r⟩ := q n; ⟨w, ev, (good r).events⟩⟩)
end
/-- **The same for a program that is never silent for long** (`loudOK`, a computed check) and may not panic: it ends with the postcondition, or
    it goes on for ever with infinitely many events. -/
theorem io_loud {M : TModule} {X : List Ext} {fs : List function} {mn : Nat} {g : String} {F : TFn} {xi : ExternalCalls.ExternalCalls} (hx : IsIO xi X)
    (c : compileX halt M X = some fs) (I : IsMain M mn g F) {S : Spec} (vc : Calls.VC M.erase S) {γ : S.G g}
    (pre : S.pre ⟨g, γ⟩ [] hempty []) (np : ¬ S.mp ⟨g, γ⟩) {r : String → Nat → Nat} (lo : loudOK M.erase r = true) {beh} (h : program_behaves (semantics2 xi (progX fs X mn)) beh) :
    (∃ t w r h1, beh = .Terminates t (Cl.I r) ∧ EvT X w t ∧ i32.In r ∧ S.post ⟨g, γ⟩ (.int r) h1 w) ∨
    (∃ T, beh = .Reacts T ∧ ∀ n, ∃ w, EvT X w (first T n) ∧ ((∃ x l h s, S.J x l h s w) ∨ ∃ r h, S.post ⟨g, γ⟩ r h w)) := by
  rcases io_verified hx c I vc pre h with h | ⟨_, _, _, _, mp | ⟨_, _, i, q⟩⟩ | h
  · exact .inl h
  · exact absurd mp np
  · exact absurd q (loud lo i)
  · exact .inr h
#print axioms ext_call
#print axioms io_behaves
#print axioms io_verified
#print axioms io_loud
end MIR.Cl
