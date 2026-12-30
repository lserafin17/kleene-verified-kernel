-- SPDX-License-Identifier: Apache-2.0
/-
  Refinement in front of the translation to Clight.  Optimize a verified module, translate the result,
  and everything proved about the original holds of the Clight program, with no new verification.
  And without any specification: if `main` of the original has no undefined behaviour, the
  optimized program has exactly the behaviours of the unoptimized one.

  Main theorems, for any typed module M' that refines M (`TRefines`), in particular for
  `optC halt M`, the optimized module:
    TRefines.main_behaves, TRefines.static_behaves      from verification conditions of M
    TRefines.main_terminates, TRefines.static_terminates    from a run of M
    main_exact, static_exact                            what a translated program does, without a specification
    TRefines.main_same, TRefines.static_same            the same behaviours before and after
    compiles_optC                                       optimizing never makes the translation fail
  Each is proved for refinement from the start of the program only (`TRefinesAt.main_behaves`, ...), which
  ChecksClight.lean needs, where the specification is part of the reason for the refinement.
-/
import ClightBoot
import Optimize
open FailKAT
namespace MIR.Cl
open MIR MIR.Calls
open CompCert4Lean.Lib CompCert4Lean.Common CompCert4Lean.Common.Values
open CompCert4Lean.Common.Memory (mem)
open CompCert4Lean.Common.Events (E0 trace)
open CompCert4Lean.Common.Behaviors (program_behaves program_behavior program_behaves_exists)
open CompCert4Lean.Cfrontend CompCert4Lean.Cfrontend.Clight
open CompCert4Lean.Cfrontend.Ctypes hiding fundef program
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! ## Part 1. The optimizer changes functions one by one -/
/-- `N` is `M` with the code of each function changed, but not its name or number of arguments -/
def Fnwise (M N : Module) : Prop := ∃ φ : String → Fn → Fn, (∀ g f, (φ g f).nargs = f.nargs) ∧ N = M.map fun p => (p.1, φ p.1 p.2)
theorem Fnwise.refl (M) : Fnwise M M := ⟨fun _ f => f, fun _ _ => rfl, by simp⟩
theorem Fnwise.trans {M N K} : Fnwise M N → Fnwise N K → Fnwise M K
  | ⟨φ, a, e⟩, ⟨ψ, b, e'⟩ => ⟨fun g f => ψ g (φ g f), fun g f => (b _ _).trans (a _ _), by rw [e', e, List.map_map]; rfl⟩
theorem fnwise_setB (M f l b) : Fnwise M (setB M f l b) :=
  ⟨fun g fn => if g = f then ⟨fn.nargs, fn.body.set l b⟩ else fn, fun g fn => by dsimp only; split <;> rfl, by
    unfold setB; refine List.map_congr_left fun p _ => ?_
    dsimp only; split <;> rfl⟩
theorem fnwise_merge (M f l) : Fnwise M (merge M f l) := by
  unfold merge; split
  · split
    · exact .refl M
    · split
      · exact fnwise_setB ..
      · exact .refl M
  · exact .refl M
theorem fnwise_optimize (M) : Fnwise M (optimize M) := by
  refine .trans (N := mergeAll M) ?_ ⟨fun _ fn => ⟨fn.nargs, pruneP fn.body⟩, fun _ _ => rfl, rfl⟩
  unfold mergeAll
  induction keys M with
  | nil => exact .refl M
  | cons p ks i => exact i.trans (fnwise_merge _ _ _)

/-! ## Part 2. Refinement of typed modules -/
/-- `M'` refines `M`, and has the same functions at the same positions, with the same types of locals -/
structure TRefines (M' M : TModule) : Prop where
  ref : Refines M'.erase M.erase
  fn : ∀ {i : Nat} {g : String} {F : TFn}, M[i]? = some (g, F) → M.erase.lookup g = some F.fn →
    ∃ c : Fn, c.nargs = F.fn.nargs ∧ M'[i]? = some (g, ⟨c, F.tys⟩) ∧ M'.erase.lookup g = some c
theorem TRefines.refl (M : TModule) : TRefines M M := ⟨.refl _, fun {_ _ F} h k => ⟨F.fn, rfl, h, k⟩⟩
theorem TRefines.trans {M2 M1 M0 : TModule} (h : TRefines M2 M1) (g : TRefines M1 M0) : TRefines M2 M0 :=
  ⟨h.ref.trans g.ref, fun a b =>
    let ⟨c, e, a1, b1⟩ := g.fn a b
    let ⟨c', e', a2, b2⟩ := h.fn a1 b1
    ⟨c', e'.trans e, a2, b2⟩⟩
/-- the same for the executions that start in `a0` only (`RefinesAt` in Refine.lean).  The theorems of Parts 3
    and 4 are proved for this, and hold for `TRefines` as a special case. -/
structure TRefinesAt (M' M : TModule) (a0 : Calls.A) : Prop where
  ref : RefinesAt M'.erase M.erase a0
  fn : ∀ {i : Nat} {g : String} {F : TFn}, M[i]? = some (g, F) → M.erase.lookup g = some F.fn →
    ∃ c : Fn, c.nargs = F.fn.nargs ∧ M'[i]? = some (g, ⟨c, F.tys⟩) ∧ M'.erase.lookup g = some c
theorem TRefines.at {M' M : TModule} (h : TRefines M' M) (f hp vs) : TRefinesAt M' M (start f hp vs) := ⟨h.ref.at f hp vs, h.fn⟩
theorem TRefinesAt.trans {M2 M1 M0 : TModule} {a0} (h : TRefinesAt M2 M1 a0) (g : TRefinesAt M1 M0 a0) : TRefinesAt M2 M0 a0 :=
  ⟨h.ref.trans g.ref, fun a b =>
    let ⟨c, e, a1, b1⟩ := g.fn a b
    let ⟨c', e', a2, b2⟩ := h.fn a1 b1
    ⟨c', e'.trans e, a2, b2⟩⟩
/-- `main` starts here -/
abbrev mainA (g : String) : Calls.A := start g hempty []
/-- an entry function with a static `T` starts here -/
abbrev staticA (g : String) (T : Ty) : Calls.A := start g (zeroH T) [.ptr 0]
/-- the functions of `N` with the types of `M` -/
def withCode (M : TModule) (N : Module) : TModule := (M.zip N).map fun q => (q.1.1, ⟨q.2.2, q.1.2.tys⟩)
theorem withCode_map (φ : String → Fn → Fn) : ∀ M : TModule,
    withCode M (M.erase.map fun p => (p.1, φ p.1 p.2)) = M.map fun p => (p.1, ⟨φ p.1 p.2.fn, p.2.tys⟩)
  | [] => rfl
  | p :: M => congrArg _ (withCode_map φ M)
theorem lookup_map (φ : String → Fn → Fn) (g : String) : ∀ M : Module,
    (M.map fun p => (p.1, φ p.1 p.2)).lookup g = (M.lookup g).map (φ g)
  | [] => rfl
  | (n, fn) :: M => by
    simp only [List.map, List.lookup]
    cases e : g == n
    · exact lookup_map φ g M
    · rw [eq_of_beq e]; rfl
/-- the code of `withCode M N` is that of `N`, function by function -/
theorem withCode_spec {M : TModule} {N : Module} (h : Fnwise M.erase N) : (withCode M N).erase = N ∧
    ∀ {i : Nat} {g : String} {F : TFn}, M[i]? = some (g, F) → M.erase.lookup g = some F.fn →
      ∃ c : Fn, c.nargs = F.fn.nargs ∧ (withCode M N)[i]? = some (g, ⟨c, F.tys⟩) ∧ (withCode M N).erase.lookup g = some c := by
  obtain ⟨φ, a, rfl⟩ := h
  have e : (withCode M (M.erase.map fun p => (p.1, φ p.1 p.2))).erase = M.erase.map fun p => (p.1, φ p.1 p.2) := by
    rw [withCode_map]; unfold TModule.erase; rw [List.map_map, List.map_map]; rfl
  refine ⟨e, fun {i g F} h k => ⟨φ g F.fn, a _ _, ?_, ?_⟩⟩
  · rw [withCode_map, List.getElem?_map, h]; rfl
  · rw [e, lookup_map, k]; rfl
theorem withCode_refines {M : TModule} {N : Module} (h : Fnwise M.erase N) (R : Refines N M.erase) : TRefines (withCode M N) M :=
  ⟨by rw [(withCode_spec h).1]; exact R, (withCode_spec h).2⟩
theorem withCode_refinesAt {M : TModule} {N : Module} {a0} (h : Fnwise M.erase N) (R : RefinesAt N M.erase a0) : TRefinesAt (withCode M N) M a0 :=
  ⟨by rw [(withCode_spec h).1]; exact R, (withCode_spec h).2⟩

/-- the optimized module, with its types -/
def optT (M : TModule) : TModule := withCode M (optimize M.erase)
/-- **The optimization in front of the translation.**  If the result were outside the subset of the
    translation, the module would stay as it is. -/
def optC (P : statement) (M : TModule) : TModule := if (compile P (optT M)).isSome then optT M else M
theorem optT_refines (M : TModule) : TRefines (optT M) M := withCode_refines (fnwise_optimize _) (optimize_refines _)
theorem optC_refines (P : statement) (M : TModule) : TRefines (optC P M) M := by
  unfold optC; split
  · exact optT_refines M
  · exact .refl M
/-- **Optimizing never makes the translation fail.** -/
theorem compiles_optC {P : statement} {M : TModule} (h : (compile P M).isSome = true) : (compile P (optC P M)).isSome = true := by
  unfold optC; split
  · assumption
  · exact h

/-! ## Part 3. What was proved of the original holds of the optimized program -/
/-- **A refinement does what the original does**, in every call.  No verification conditions. -/
theorem _root_.MIR.Calls.RefinesAt.does {M' M : Module} {S : ASpec} {x0 : Σ f, S.G f} {vs H0 h} (R : RefinesAt M' M (start x0.1 h vs))
    (d : Does M S x0 vs H0 h) : Does M' S x0 vs H0 h := fun w c r =>
  ⟨fun e => (d w c (R.exec (by rw [e]; trivial) r)).1 e, fun e => (d w c (R.exec (by rw [e]; trivial) r)).2.1 e,
    fun h' s' e => (d w c (R.exec (by rw [e]; trivial) r)).2.2 h' s' e⟩
theorem _root_.MIR.Calls.Refines.does {M' M : Module} (R : Refines M' M) {S : ASpec} {x0 : Σ f, S.G f} {vs H0 h}
    (d : Does M S x0 vs H0 h) : Does M' S x0 vs H0 h := (R.at _ _ _).does d

section
variable {xi : ExternalCalls.ExternalCalls} {M M' : TModule} {S : ASpec} {N : Nat} {fs fs' : List function} {mn : Nat} {g : String} {F : TFn}
  {γ : S.G g} {T : Ty}
theorem TRefinesAt.isMain {a0} (R : TRefinesAt M' M a0) (I : IsMain M mn g F) : ∃ F', IsMain M' mn g F' := by
  obtain ⟨c, e, a, b⟩ := R.fn I.at_ I.look
  exact ⟨_, a, b, by have := I.args; unfold TFn.params at this ⊢; rw [e]; exact this, I.ret⟩
theorem TRefinesAt.isStatic {a0} (R : TRefinesAt M' M a0) (I : IsStatic M mn g F T) :
    ∃ F', IsStatic M' mn g F' T ∧ ∀ fs, progS fs mn F' T = progS fs mn F T := by
  obtain ⟨c, e, a, b⟩ := R.fn I.at_ I.look
  have p : TFn.params ⟨c, F.tys⟩ = F.params := by unfold TFn.params; rw [e]
  refine ⟨_, ⟨a, b, p.trans I.args, I.ret, I.ok, I.agg, I.size⟩, fun fs => ?_⟩
  have : startS fs mn ⟨c, F.tys⟩ T = startS fs mn F T := by unfold startS; rw [p]; rfl
  unfold progS; rw [this]

theorem TRefines.isMain (R : TRefines M' M) (I : IsMain M mn g F) : ∃ F', IsMain M' mn g F' := (R.at g hempty []).isMain I
theorem TRefines.isStatic (R : TRefines M' M) (I : IsStatic M mn g F T) :
    ∃ F', IsStatic M' mn g F' T ∧ ∀ fs, progS fs mn F' T = progS fs mn F T := (R.at g hempty []).isStatic I
theorem TRefinesAt.main_does (R : TRefinesAt M' M (mainA g)) (c : compile halt M' = some fs) (I : IsMain M mn g F) (a : AVC M.erase S N)
    (pre : S.pre ⟨g, γ⟩ [] hempty []) : Does M'.erase S ⟨g, γ⟩ [] hempty hempty := by
  obtain ⟨k, e, h1, h2⟩ := R.fn I.at_ I.look
  obtain ⟨cf, _, k2⟩ := fnsE_get c h1
  have p : TFn.params ⟨k, F.tys⟩ = F.params := by unfold TFn.params; rw [e]
  have len := (facts k2).plen
  rw [p, I.args] at len
  exact R.ref.does (a.does _ I.look (len.trans e) pre fun _ => .inl ⟨rfl, rfl⟩)
theorem TRefines.main_does (R : TRefines M' M) (c : compile halt M' = some fs) (I : IsMain M mn g F) (a : AVC M.erase S N)
    (pre : S.pre ⟨g, γ⟩ [] hempty []) : Does M'.erase S ⟨g, γ⟩ [] hempty hempty := (R.at _ _ _).main_does c I a pre
theorem TRefinesAt.static_does (R : TRefinesAt M' M (staticA g T)) (c : compile halt M' = some fs) (I : IsStatic M mn g F T) (a : AVC M.erase S N)
    (pre : S.pre ⟨g, γ⟩ [.ptr 0] (zeroH T) []) : Does M'.erase S ⟨g, γ⟩ [.ptr 0] hempty (zeroH T) := by
  obtain ⟨k, e, h1, h2⟩ := R.fn I.at_ I.look
  obtain ⟨cf, _, k2⟩ := fnsE_get c h1
  have p : TFn.params ⟨k, F.tys⟩ = F.params := by unfold TFn.params; rw [e]
  have len := (facts k2).plen
  rw [p, I.args] at len
  exact R.ref.does (a.does _ I.look (len.trans e) pre fun _ => .inr ⟨rfl, rfl⟩)
theorem TRefines.static_does (R : TRefines M' M) (c : compile halt M' = some fs) (I : IsStatic M mn g F T) (a : AVC M.erase S N)
    (pre : S.pre ⟨g, γ⟩ [.ptr 0] (zeroH T) []) : Does M'.erase S ⟨g, γ⟩ [.ptr 0] hempty (zeroH T) := (R.at _ _ _).static_does c I a pre
/-- **Verify the original, run the optimized program** (Clight).  Compare `main_behaves`. -/
theorem TRefinesAt.main_behaves (R : TRefinesAt M' M (mainA g)) (c : compile halt M' = some fs) (I : IsMain M mn g F)
    (a : AVC M.erase S N) (pre : S.pre ⟨g, γ⟩ [] hempty [])
    {beh} (h : program_behaves (semantics2 xi (progE fs mn)) beh) :
    (∃ r h1', beh = .Terminates E0 (Cl.I r) ∧ i32.In r ∧ S.post ⟨g, γ⟩ (.int r) h1' []) ∨ beh = .Diverges E0 := by
  obtain ⟨F', I'⟩ := R.isMain I
  exact main_behaves_of (γ := γ) c I' (R.main_does c I a pre) pre h
theorem TRefines.main_behaves (R : TRefines M' M) (c : compile halt M' = some fs) (I : IsMain M mn g F)
    (a : AVC M.erase S N) (pre : S.pre ⟨g, γ⟩ [] hempty [])
    {beh} (h : program_behaves (semantics2 xi (progE fs mn)) beh) :
    (∃ r h1', beh = .Terminates E0 (Cl.I r) ∧ i32.In r ∧ S.post ⟨g, γ⟩ (.int r) h1' []) ∨ beh = .Diverges E0 := (R.at _ _ _).main_behaves (γ := γ) c I a pre h
/-- a run of the original gives the exit code of the optimized program -/
theorem TRefinesAt.main_terminates (R : TRefinesAt M' M (mainA g)) (c : compile halt M' = some fs) (I : IsMain M mn g F) {h s} {r : Int}
    (run : Calls.Runs M.erase (Calls.enter M.erase g (some 0) hempty (argL []) []) [] (.done h s)) (e : s 0 = .int r)
    {beh} (hb : program_behaves (semantics2 xi (progE fs mn)) beh) : beh = .Terminates E0 (Cl.I r) := by
  obtain ⟨F', I'⟩ := R.isMain I
  exact Cl.main_terminates c I' ((R.ref.halts_iff (c := .done h s) trivial).2 run) e hb
theorem TRefines.main_terminates (R : TRefines M' M) (c : compile halt M' = some fs) (I : IsMain M mn g F) {h s} {r : Int}
    (run : Calls.Runs M.erase (Calls.enter M.erase g (some 0) hempty (argL []) []) [] (.done h s)) (e : s 0 = .int r)
    {beh} (hb : program_behaves (semantics2 xi (progE fs mn)) beh) : beh = .Terminates E0 (Cl.I r) := (R.at _ _ _).main_terminates c I run e hb
/-- the same for a kernel with static memory -/
theorem TRefinesAt.static_behaves (R : TRefinesAt M' M (staticA g T)) (c : compile halt M' = some fs) (I : IsStatic M mn g F T)
    (a : AVC M.erase S N) (pre : S.pre ⟨g, γ⟩ [.ptr 0] (zeroH T) [])
    {beh} (h : program_behaves (semantics2 xi (progS fs mn F T)) beh) :
    (∃ r, beh = .Terminates E0 (Cl.I r) ∧ i32.In r ∧ ∃ h1', S.post ⟨g, γ⟩ (.int r) h1' []) ∨ beh = .Diverges E0 := by
  obtain ⟨F', I', e⟩ := R.isStatic I
  rw [← e] at h
  exact static_behaves_of (γ := γ) c I' (R.static_does c I a pre) pre h
theorem TRefines.static_behaves (R : TRefines M' M) (c : compile halt M' = some fs) (I : IsStatic M mn g F T)
    (a : AVC M.erase S N) (pre : S.pre ⟨g, γ⟩ [.ptr 0] (zeroH T) [])
    {beh} (h : program_behaves (semantics2 xi (progS fs mn F T)) beh) :
    (∃ r, beh = .Terminates E0 (Cl.I r) ∧ i32.In r ∧ ∃ h1', S.post ⟨g, γ⟩ (.int r) h1' []) ∨ beh = .Diverges E0 := (R.at _ _ _).static_behaves (γ := γ) c I a pre h
theorem TRefinesAt.static_terminates (R : TRefinesAt M' M (staticA g T)) (c : compile halt M' = some fs) (I : IsStatic M mn g F T) {h s} {r : Int}
    (run : Calls.Runs M.erase (Calls.enter M.erase g (some 0) (zeroH T) (argL [.ptr 0]) []) [] (.done h s)) (e : s 0 = .int r)
    {beh} (hb : program_behaves (semantics2 xi (progS fs mn F T)) beh) : beh = .Terminates E0 (Cl.I r) := by
  obtain ⟨F', I', e'⟩ := R.isStatic I
  rw [← e'] at hb
  exact Cl.static_terminates c I' ((R.ref.halts_iff (c := .done h s) trivial).2 run) e hb
theorem TRefines.static_terminates (R : TRefines M' M) (c : compile halt M' = some fs) (I : IsStatic M mn g F T) {h s} {r : Int}
    (run : Calls.Runs M.erase (Calls.enter M.erase g (some 0) (zeroH T) (argL [.ptr 0]) []) [] (.done h s)) (e : s 0 = .int r)
    {beh} (hb : program_behaves (semantics2 xi (progS fs mn F T)) beh) : beh = .Terminates E0 (Cl.I r) := (R.at _ _ _).static_terminates c I run e hb
end

/-! ## Part 4. Without a specification: exactly the same behaviours

The specification used here says only what the module itself does, so nothing has to be verified. -/
/-- in the call that starts in `c0`: it returns `v` only where the module does, and it may panic -/
def selfSpec (M : Module) (c0 : Calls.Cfg) : ASpec :=
  { G := fun _ => Unit, pre := fun _ _ _ _ => True, post := fun _ v h w => ∃ s, s 0 = v ∧ Calls.Runs M c0 w (.done h s), mp := fun _ => True }
section
variable {P : statement} {ge : genv} {M : TModule} {S : ASpec} {x0 : Σ f, S.G f} {F : TFn} {cf : function}
  {vs : List Val} {cvs : List val} {h1 H0 h : Heap Val} {m : mem} {μ : MemMap} {D : Nat → Prop}
/-- the result of a finished call has the type of the function's result -/
theorem run_value (xi : ExternalCalls.ExternalCalls) (hP : noLab P) (Lk : Linked P ge M) (C : CallPre P M S x0 F cf μ D vs cvs h1 H0 h m) (nu : F.ret ≠ .unit)
    {w h' s'} (run : Calls.Runs M.erase (Calls.enter M.erase x0.1 (some 0) h (argL vs) []) w (.done h' s')) : ∃ cv, VR μ F.ret (s' 0) cv := by
  have ne : Calls.enter M.erase x0.1 (some 0) h (argL vs) [] ≠ .ub := by
    intro q; rw [q] at run
    have : ∀ {w c}, Calls.Runs M.erase .ub w c → c = .ub := by
      intro w c h; induction h with
      | refl => rfl
      | snoc _ d ih => rw [ih] at d; cases d
    cases this run
  obtain ⟨S1, ⟨k1, _, st1⟩, ms1⟩ := call_ok (xi := xi) (ge := ge) (P := P) (R0 := F.ret) (K0 := .Kstop) (D := D) (m0 := m) (hv := []) (Bs := []) (rp := none)
    rfl C.fn C.args.toV (by unfold Hid; rw [ret_slots C.ret]; rfl) (.init C.mem C.dom)
    (show StackR P M μ F.ret .Kstop m m [] F.ret none [] .Kstop from ⟨rfl, rfl, rfl, C.ret⟩) rfl ne
  obtain ⟨_, k2, S2, st2, cv, m', rfl, _, V⟩ := sim_runs (xi := xi) hP rfl Lk C.sep run ms1 nofun
  exact ⟨cv, V nu⟩
end

/-- a program with only one possible behaviour, compared with another one -/
theorem same_of {L1 L2 : Smallstep.semantics} {b : program_behavior} (h1 : ∀ beh, program_behaves L1 beh → beh = b)
    (h2 : ∀ beh, program_behaves L2 beh → beh = b) {beh} : program_behaves L1 beh ↔ program_behaves L2 beh := by
  obtain ⟨b1, e1⟩ := program_behaves_exists L1
  obtain ⟨b2, e2⟩ := program_behaves_exists L2
  cases h1 _ e1; cases h2 _ e2
  exact ⟨fun h => h1 _ h ▸ e2, fun h => h2 _ h ▸ e1⟩

section
variable {xi : ExternalCalls.ExternalCalls} {M M' : TModule} {fs fs' : List function} {mn : Nat} {g : String} {F : TFn} {T : Ty}
/-- the start of `main` -/
abbrev main0 (M : TModule) (g : String) : Calls.Cfg := Calls.enter M.erase g (some 0) hempty (argL []) []
/-- the start of an entry function with a static `T` -/
abbrev static0 (M : TModule) (g : String) (T : Ty) : Calls.Cfg := Calls.enter M.erase g (some 0) (zeroH T) (argL [.ptr 0]) []

/-- **What a translated program does, without a specification.** If `main` never has undefined
    behaviour, the Clight program ends with exit code `r` when `main` returns `r`, and otherwise
    (`main` panics, or runs forever) it runs forever.  It has no other behaviour. -/
theorem main_exact (c : compile halt M = some fs) (I : IsMain M mn g F) (nu : ∀ w, ¬ Calls.Runs M.erase (main0 M g) w .ub) :
    (∃ r h s, Calls.Runs M.erase (main0 M g) [] (.done h s) ∧ s 0 = .int r ∧
      ∀ beh, program_behaves (semantics2 xi (progE fs mn)) beh → beh = .Terminates E0 (Cl.I r)) ∨
    ((∀ h s, ¬ Calls.Runs M.erase (main0 M g) [] (.done h s)) ∧
      ∀ beh, program_behaves (semantics2 xi (progE fs mn)) beh → beh = .Diverges E0) := by
  by_cases ex : ∃ h s, Calls.Runs M.erase (main0 M g) [] (.done h s)
  · obtain ⟨h, s, run⟩ := ex
    obtain ⟨cf, ⟨m0, i0⟩, hi⟩ := main_start (S := selfSpec M.erase (main0 M g)) (γ := ()) c I trivial
    obtain ⟨m, _, C⟩ := hi _ i0
    obtain ⟨cv, V⟩ := run_value xi halt_noLab (linked c mn) C (by rw [I.ret]; nofun) run
    rw [I.ret] at V
    cases e : s 0 <;> rw [e] at V <;> try exact V.elim
    exact .inl ⟨_, h, s, run, e, fun beh hb => main_terminates c I run e hb⟩
  · refine .inr ⟨fun h s r => ex ⟨h, s, r⟩, fun beh hb => ?_⟩
    rcases main_behaves_of (S := selfSpec M.erase (main0 M g)) (γ := ()) c I
      (fun w c r => ⟨fun e => nu w (e ▸ r), fun _ => trivial, fun h' s' e => ⟨h', fun _ => .inr ⟨rfl, rfl⟩, s', rfl, e ▸ r⟩⟩)
      trivial hb with ⟨r, h1, _, _, s, _, run⟩ | e
    · exact (ex ⟨h1, s, run⟩).elim
    · exact e
/-- the same for a kernel with static memory -/
theorem static_exact (c : compile halt M = some fs) (I : IsStatic M mn g F T) (nu : ∀ w, ¬ Calls.Runs M.erase (static0 M g T) w .ub) :
    (∃ r h s, Calls.Runs M.erase (static0 M g T) [] (.done h s) ∧ s 0 = .int r ∧
      ∀ beh, program_behaves (semantics2 xi (progS fs mn F T)) beh → beh = .Terminates E0 (Cl.I r)) ∨
    ((∀ h s, ¬ Calls.Runs M.erase (static0 M g T) [] (.done h s)) ∧
      ∀ beh, program_behaves (semantics2 xi (progS fs mn F T)) beh → beh = .Diverges E0) := by
  by_cases ex : ∃ h s, Calls.Runs M.erase (static0 M g T) [] (.done h s)
  · obtain ⟨h, s, run⟩ := ex
    obtain ⟨cf, _, _, ⟨s0, i0⟩, hi⟩ := boot_start (S := selfSpec M.erase (static0 M g T)) (γ := ()) c I trivial
    obtain ⟨m, b, _, _, C⟩ := hi _ i0
    obtain ⟨cv, V⟩ := run_value xi halt_noLab (boot_linked (mn := mn) (F := F) (T := T) c) C (by rw [I.ret]; nofun) run
    rw [I.ret] at V
    cases e : s 0 <;> rw [e] at V <;> try exact V.elim
    exact .inl ⟨_, h, s, run, e, fun beh hb => static_terminates c I run e hb⟩
  · refine .inr ⟨fun h s r => ex ⟨h, s, r⟩, fun beh hb => ?_⟩
    rcases static_behaves_of (S := selfSpec M.erase (static0 M g T)) (γ := ()) c I
      (fun w c r => ⟨fun e => nu w (e ▸ r), fun _ => trivial, fun h' s' e => ⟨h', fun _ => .inr ⟨rfl, rfl⟩, s', rfl, e ▸ r⟩⟩)
      trivial hb with ⟨r, _, _, h1, s, _, run⟩ | e
    · exact (ex ⟨h1, s, run⟩).elim
    · exact e

/-- both programs have one and the same possible behaviour, and it is not undefined -/
theorem TRefinesAt.main_one (R : TRefinesAt M' M (mainA g)) (c : compile halt M = some fs) (c' : compile halt M' = some fs') (I : IsMain M mn g F)
    (nu : ∀ w, ¬ Calls.Runs M.erase (main0 M g) w .ub) : ∃ b, (b = .Diverges E0 ∨ ∃ r, b = .Terminates E0 (Cl.I r)) ∧
      (∀ beh, program_behaves (semantics2 xi (progE fs' mn)) beh → beh = b) ∧
      ∀ beh, program_behaves (semantics2 xi (progE fs mn)) beh → beh = b := by
  obtain ⟨F', I'⟩ := R.isMain I
  rcases main_exact (xi := xi) c I nu with ⟨r, h, s, run, e, H⟩ | ⟨no, H⟩
  · exact ⟨_, .inr ⟨r, rfl⟩, fun _ hb => R.main_terminates c' I run e hb, H⟩
  · rcases main_exact (xi := xi) c' I' (fun w r => nu w (R.ref.exec (c := .ub) trivial r)) with ⟨r, h, s, run, _⟩ | ⟨_, H'⟩
    · exact (no h s (R.ref.exec (c := .done h s) trivial run)).elim
    · exact ⟨_, .inl rfl, H', H⟩
theorem TRefines.main_one (R : TRefines M' M) (c : compile halt M = some fs) (c' : compile halt M' = some fs') (I : IsMain M mn g F)
    (nu : ∀ w, ¬ Calls.Runs M.erase (main0 M g) w .ub) : ∃ b, (b = .Diverges E0 ∨ ∃ r, b = .Terminates E0 (Cl.I r)) ∧
      (∀ beh, program_behaves (semantics2 xi (progE fs' mn)) beh → beh = b) ∧
      ∀ beh, program_behaves (semantics2 xi (progE fs mn)) beh → beh = b := (R.at _ _ _).main_one c c' I nu
theorem TRefinesAt.static_one (R : TRefinesAt M' M (staticA g T)) (c : compile halt M = some fs) (c' : compile halt M' = some fs') (I : IsStatic M mn g F T)
    (nu : ∀ w, ¬ Calls.Runs M.erase (static0 M g T) w .ub) : ∃ b, (b = .Diverges E0 ∨ ∃ r, b = .Terminates E0 (Cl.I r)) ∧
      (∀ beh, program_behaves (semantics2 xi (progS fs' mn F T)) beh → beh = b) ∧
      ∀ beh, program_behaves (semantics2 xi (progS fs mn F T)) beh → beh = b := by
  obtain ⟨F', I', e'⟩ := R.isStatic I
  rcases static_exact (xi := xi) c I nu with ⟨r, h, s, run, e, H⟩ | ⟨no, H⟩
  · exact ⟨_, .inr ⟨r, rfl⟩, fun _ hb => R.static_terminates c' I run e hb, H⟩
  · rcases static_exact (xi := xi) c' I' (fun w r => nu w (R.ref.exec (c := .ub) trivial r)) with ⟨r, h, s, run, _⟩ | ⟨_, H'⟩
    · exact (no h s (R.ref.exec (c := .done h s) trivial run)).elim
    · rw [e'] at H'; exact ⟨_, .inl rfl, H', H⟩
theorem TRefines.static_one (R : TRefines M' M) (c : compile halt M = some fs) (c' : compile halt M' = some fs') (I : IsStatic M mn g F T)
    (nu : ∀ w, ¬ Calls.Runs M.erase (static0 M g T) w .ub) : ∃ b, (b = .Diverges E0 ∨ ∃ r, b = .Terminates E0 (Cl.I r)) ∧
      (∀ beh, program_behaves (semantics2 xi (progS fs' mn F T)) beh → beh = b) ∧
      ∀ beh, program_behaves (semantics2 xi (progS fs mn F T)) beh → beh = b := (R.at _ _ _).static_one c c' I nu
/-- **The same behaviours, before and after.** Nothing about the module has to be verified, except that
    its `main` has no undefined behaviour. -/
theorem TRefinesAt.main_same (R : TRefinesAt M' M (mainA g)) (c : compile halt M = some fs) (c' : compile halt M' = some fs') (I : IsMain M mn g F)
    (nu : ∀ w, ¬ Calls.Runs M.erase (main0 M g) w .ub) {beh} :
    program_behaves (semantics2 xi (progE fs' mn)) beh ↔ program_behaves (semantics2 xi (progE fs mn)) beh :=
  let ⟨_, _, a, b⟩ := R.main_one c c' I nu
  same_of a b
theorem TRefines.main_same (R : TRefines M' M) (c : compile halt M = some fs) (c' : compile halt M' = some fs') (I : IsMain M mn g F)
    (nu : ∀ w, ¬ Calls.Runs M.erase (main0 M g) w .ub) {beh} :
    program_behaves (semantics2 xi (progE fs' mn)) beh ↔ program_behaves (semantics2 xi (progE fs mn)) beh := (R.at _ _ _).main_same c c' I nu
theorem TRefinesAt.static_same (R : TRefinesAt M' M (staticA g T)) (c : compile halt M = some fs) (c' : compile halt M' = some fs') (I : IsStatic M mn g F T)
    (nu : ∀ w, ¬ Calls.Runs M.erase (static0 M g T) w .ub) {beh} :
    program_behaves (semantics2 xi (progS fs' mn F T)) beh ↔ program_behaves (semantics2 xi (progS fs mn F T)) beh :=
  let ⟨_, _, a, b⟩ := R.static_one c c' I nu
  same_of a b
theorem TRefines.static_same (R : TRefines M' M) (c : compile halt M = some fs) (c' : compile halt M' = some fs') (I : IsStatic M mn g F T)
    (nu : ∀ w, ¬ Calls.Runs M.erase (static0 M g T) w .ub) {beh} :
    program_behaves (semantics2 xi (progS fs' mn F T)) beh ↔ program_behaves (semantics2 xi (progS fs mn F T)) beh := (R.at _ _ _).static_same c c' I nu
end
#print axioms optC_refines
#print axioms compiles_optC
#print axioms TRefines.main_behaves
#print axioms TRefines.static_behaves
#print axioms TRefines.main_terminates
#print axioms TRefines.static_terminates
#print axioms main_exact
#print axioms static_exact
#print axioms TRefines.main_same
#print axioms TRefines.static_same
end MIR.Cl
