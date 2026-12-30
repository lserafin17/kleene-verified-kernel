-- SPDX-License-Identifier: Apache-2.0
/-
  What the simulation gives: properties proved of the Rust code in the Kleene algebra hold of every
  execution of the Clight code.

  Main theorems: `sim`, `clight_outcome`, `clight_safe`, `linked`.  The versions ending in `_of` start
  from what the module does (`Does`) instead of verification conditions.
-/
import CSim
import Auto
open FailKAT
namespace MIR.Cl
open MIR MIR.Calls
open CompCert4Lean.Foundation.Numbers.Rocq.Coq (zOfInt posOfNat posToNat positive Z intOfZ posToNat_posOfNat)
open CompCert4Lean.Lib
open CompCert4Lean.Lib.Integers (ptrofs)
open CompCert4Lean.Lib.Maps
open CompCert4Lean.Lib.Coqlib (list_norepet list_disjoint)
open CompCert4Lean.Common.AST (ident cc_default memory_chunk)
open CompCert4Lean.Common.Values
open CompCert4Lean.Common.Memory (mem)
open CompCert4Lean.Common
open CompCert4Lean.Common.Events (E0 trace)
open CompCert4Lean.Cfrontend
open CompCert4Lean.Cfrontend.Clight hiding step
open CompCert4Lean.Cfrontend.Ctypes hiding fundef program
open CompCert4Lean.Cfrontend.Cop
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

variable {xi : ExternalCalls.ExternalCalls} {ge : genv} {P : statement} {M : TModule} {μ : MemMap} {R0 : Ty} {K0 : cont}
  {D : Nat → Prop} {m0 : mem}

/-- **Simulation**, one step, if what is called in this step is known to be there. -/
theorem sim_at (hP : noLab P) (hK : call_cont K0 = K0) (Sp : Sep μ) {c e c' S}
    (Lk : ∀ f t h s k, c = .run f [] t h s k → CallsFound P ge M t)
    (d : Calls.Step M.erase c e c') (nu : c' ≠ .ub) (h : MS P M μ R0 K0 D m0 c S) :
    e = [] ∧ ∃ S', Plus xi ge S S' ∧ MS P M μ R0 K0 D m0 c' S' := by
  cases c with
  | done => cases d
  | panic => cases d
  | ub => cases d
  | run f ss t h1 s kF =>
    obtain ⟨F, cf, ts, sB, k, en, le, m, b, I, T, Q, rfl, H, hb, Rk⟩ := h
    cases ss with
    | nil => cases Q; exact term_ok_at hP hK (Lk _ _ _ _ _ rfl) I T H hb Rk d nu
    | cons st ss =>
      cases ds : stepS st h1 s with
      | none => cases d <;> rename_i d <;> rw [ds] at d <;> first | exact absurd rfl nu | cases d
      | some q =>
        obtain ⟨h2, s2⟩ := q
        cases d <;> rename_i d <;> rw [ds] at d <;> cases d
        simp only [seqE] at Q; split at Q <;> cases Q
        rename_i a r k1 k2
        obtain ⟨L', Me, Bs, Bs', rp, E, R, St⟩ := H
        obtain ⟨le', m', pl, L2, M2, rd, pb⟩ := stmt_ok (xi := xi) (ge := ge) (rest := r) (cf := cf) (k := k) (e := en) Sp L' Me k1 ds
        refine ⟨rfl, _, pl, F, cf, ts, r, k, en, le', m', initS st b, I, T, k2, rfl,
          ⟨L2, M2, Bs, Bs', rp, E.mono fun b _ v => pb b v, fun q => by rw [rd]; exact R q, St.mono fun b _ v => pb b v⟩, fun i u => ?_, Rk⟩
        -- `_0` stays initialized
        have keep : ∀ x v, s2 = up s x v → (x = 0 → v ≠ .uninit) → (x ≠ 0 → b = true) → s2 0 ≠ .uninit := by
          intro x v e1 h1 h2
          by_cases z : x = 0
          · rw [e1, z]; simpa [up] using h1 z
          · rw [e1]; simp only [up, if_neg (Ne.symm z)]; exact hb (h2 z) u
        cases st with
        | store p o =>
          have : s2 = s := by
            cases q : s p <;> simp only [stepS, q] at ds <;> try cases ds
            obtain ⟨_, _, ds⟩ := Option.bind_eq_some_iff.1 ds
            obtain ⟨_, _, ds⟩ := map_some ds; cases ds; rfl
          rw [this]; exact hb i u
        | dead x =>
          cases ds
          refine keep x .uninit rfl (fun z => ?_) (fun z => ?_)
          · subst z; cases i
          · cases x with | zero => exact absurd rfl z | succ => exact i
        | set x rv =>
          obtain ⟨v, ev, ds⟩ := map_some ds; cases ds
          refine keep x v rfl (fun z => ?_) (fun z => ?_)
          · subst z
            have g0 := ret0 (facts I.tr).ne
            have vt := (facts I.tr).rval.resolve_left u
            by_cases ie : ∃ t V, F.ret = .enm t V
            · obtain ⟨t, V, eR⟩ := ie
              rw [eR] at g0
              have k1' : (if okE (.enm t V) ∧ usesR 0 rv = false then
                  (aggE F.tys t V rv).map fun p => .Ssequence (.Sset (tid 0 false) p.1) (setS 0 0 p.2) else none) = some a := by
                cases rv <;> simp only [stmtE, g0] at k1 <;> first | exact k1 | (split at k1 <;> first | (rename_i q; cases q.1) | cases k1)
              obtain ⟨⟨o, _⟩, k1'⟩ := ite_some' k1'
              obtain ⟨⟨a1, es⟩, k3, _⟩ := map_some k1'
              obtain ⟨_, _, _, _, _, d2, vs, _, _, rfl, _⟩ := agg_ok (e := empty_env) (ge := ge) (m := m) L' o k3 ev
              nofun
            have sc : scal F.ret = true := by
              unfold valT at vt; rw [Bool.or_eq_true] at vt
              refine vt.resolve_right fun q => ?_
              cases eR : F.ret <;> rw [eR] at q <;> first | (cases q; done) | exact ie ⟨_, _, eR⟩
            have : ∃ ex, rvE F.tys F.ret rv = some ex := by
              cases rv <;> simp only [stmtE, g0] at k1
              case ovf =>
                split at k1
                · rename_i q; rw [Option.some.inj q.1] at sc; cases sc
                · cases k1
              all_goals
                clear vt ie
                revert k1 sc u
                generalize F.ret = T
                intro u sc k1
                cases T <;> first | exact absurd rfl u | cases sc | skip
                all_goals
                  obtain ⟨_, k1⟩ := ite_some' (show (if scal _ = true then (rvE F.tys _ _).map (.Sset (tid 0 false)) else none) = some a from k1)
                  obtain ⟨ex, h, _⟩ := map_some k1; exact ⟨ex, h⟩
            obtain ⟨ex, k3⟩ := this
            obtain ⟨cv, _, r⟩ := rvE_ok (e := empty_env) (ge := ge) L' Me.cells sc k3 ev
            exact r.init
          · cases x with | zero => exact absurd rfl z | succ => exact i

/-- **Simulation.** Every step of the module that isn't undefined behaviour is matched by one or
    more Clight steps, silent ones, and the states match again. -/
theorem sim (hP : noLab P) (hK : call_cont K0 = K0) (Lk : Linked P ge M) (Sp : Sep μ) {c e c' S}
    (d : Calls.Step M.erase c e c') (nu : c' ≠ .ub) (h : MS P M μ R0 K0 D m0 c S) :
    e = [] ∧ ∃ S', Plus xi ge S S' ∧ MS P M μ R0 K0 D m0 c' S' :=
  sim_at hP hK Sp (fun _ _ _ _ _ _ g _ _ _ _ _ sg h => Lk g sg h) d nu h

theorem no_ub_step {c e c'} (d : Calls.Step M.erase c e c') : c ≠ .ub := by rintro rfl; cases d
theorem sim_runs (hP : noLab P) (hK : call_cont K0 = K0) (Lk : Linked P ge M) (Sp : Sep μ) {c w c' S}
    (d : Calls.Runs M.erase c w c') (h : MS P M μ R0 K0 D m0 c S) (nu : c' ≠ .ub) :
    w = [] ∧ ∃ n S', Steps xi ge n S S' ∧ MS P M μ R0 K0 D m0 c' S' := by
  induction d with
  | refl => exact ⟨rfl, 0, S, .refl _, h⟩
  | snoc _ d ih =>
    obtain ⟨rfl, n, S1, s1, h1⟩ := ih (no_ub_step d)
    obtain ⟨rfl, S2, ⟨k, _, s2⟩, h2⟩ := sim (xi := xi) hP hK Lk Sp d nu h1
    exact ⟨rfl, n + k, S2, s1.trans s2, h2⟩

/-! ## Determinism of the Clight code -/
theorem E0_det {S a t b} (h1 : step2 xi ge S E0 a) (h2 : step2 xi ge S t b) : t = E0 ∧ a = b := by
  obtain ⟨m, e⟩ := step2_determ xi ge h1 h2
  have : t = E0 := by
    generalize hE : (E0 : trace) = e0 at m
    cases m <;> first | rfl | cases hE
  exact ⟨this, e this.symm⟩
/-- `n` steps, with whatever events -/
inductive Reach (xi : ExternalCalls.ExternalCalls) (ge : genv) : Nat → state → state → Prop
  | refl s : Reach xi ge 0 s s
  | step {n a t b c} : step2 xi ge a t b → Reach xi ge n b c → Reach xi ge (n + 1) a c
/-- an execution stays on a silent path while the path lasts -/
theorem on_path : ∀ {n k a b c}, Reach xi ge n a b → Steps xi ge k a c → n ≤ k → Steps xi ge (k - n) b c
  | 0, k, _, _, c, .refl _, h, _ => h
  | n + 1, 0, _, _, _, _, _, l => by omega
  | n + 1, k + 1, a, b, c, .step q r, .step q' r', l => by
    obtain ⟨_, rfl⟩ := E0_det q' q
    rw [Nat.add_sub_add_right]; exact on_path r r' (by omega)
theorem past_path : ∀ {n k a b c}, Reach xi ge n a b → Steps xi ge k a c → k ≤ n → Reach xi ge (n - k) c b
  | n, 0, _, b, _, h, .refl _, _ => h
  | 0, k + 1, _, _, _, _, _, l => by omega
  | n + 1, k + 1, a, b, c, .step q r, .step q' r', l => by
    obtain ⟨_, rfl⟩ := E0_det q' q
    rw [Nat.add_sub_add_right]; exact past_path r r' (by omega)
theorem Steps.prefix : ∀ {k n a c}, Steps xi ge k a c → n ≤ k → ∃ b, Steps xi ge n a b
  | _, 0, a, _, _, _ => ⟨a, .refl _⟩
  | k + 1, n + 1, _, _, .step q r, h => let ⟨b, g⟩ := r.prefix (n := n) (by omega); ⟨b, .step q g⟩

/-! ## Verified code -/

/-- What the module does in one call, of the function `x0.1` in memory `h`, of which `H0` belongs to others:
    nothing undefined, a panic only where the specification allows it, and a return only with the
    postcondition, with `H0` untouched.  This is all that the theorems below need to know.  Verification
    conditions give it (`AVC.does`), and so does refinement (`OptClight.lean`). -/
def Does (M : Module) (S : ASpec) (x0 : Σ f, S.G f) (vs : List Val) (H0 h : Heap Val) : Prop :=
  ∀ w c, Calls.Runs M (Calls.enter M x0.1 (some 0) h (argL vs) []) w c →
    c ≠ .ub ∧ (c = .panic → S.mp x0) ∧ ∀ h' s', c = .done h' s' → ∃ h1', Join h1' H0 h' ∧ S.post x0 (s' 0) h1' w
theorem _root_.MIR.Calls.AVC.does {M : Module} {S : ASpec} {N : Nat} (a : AVC M S N) (x0 : Σ f, S.G f) {fn vs h1 H0 h}
    (lk : M.lookup x0.1 = some fn) (len : vs.length = fn.nargs) (pre : S.pre x0 vs h1 []) (j : Join h1 H0 h) :
    Does M S x0 vs H0 h := fun _ _ r => auto_sound a x0 lk len pre j r

/-- The result of a verified call, seen from Clight: `cv` is the returned value, `m'` the memory.
    `v` and `h1'` are the Rust value and memory that the postcondition speaks about. -/
def Post (S : ASpec) (x0 : Σ f, S.G f) (μ : MemMap) (D : Nat → Prop) (R : Ty) (H0 : Heap Val) (m : mem) (cv : val) (m' : mem) : Prop :=
  ∃ v h1' h', S.post x0 v h1' [] ∧ (R ≠ .unit → VR μ R v cv) ∧ Join h1' H0 h' ∧ MR μ h' m' ∧
    Memory.Mem.unchanged_on (Out μ D) m m'

section verified
variable {S : ASpec} {N : Nat} {x0 : Σ f, S.G f} {F : TFn} {cf : function} {vs : List Val} {cvs : List val}
  {h1 H0 h : Heap Val} {m : mem}
/-- what a caller has to establish: arguments and memory match, and the precondition holds -/
structure CallPre (P : statement) (M : TModule) (S : ASpec) (x0 : Σ f, S.G f) (F : TFn) (cf : function)
    (μ : MemMap) (D : Nat → Prop) (vs : List Val) (cvs : List val) (h1 H0 h : Heap Val) (m : mem) : Prop where
  fn : IsFn P M x0.1 F cf
  args : Args μ F.params vs cvs
  pre : S.pre x0 vs h1 []
  split : Join h1 H0 h
  mem : MR μ h m
  dom : ∀ a, h (.ptr a) ≠ none → D a
  sep : Sep μ
  -- results in registers: a function that returns an enum can only be called from inside the module
  ret : F.ret = .unit ∨ scal F.ret = true

theorem ret_slots {R : Ty} (h : R = .unit ∨ scal R = true) : slots R = [] := h.elim (fun u => by rw [u]; rfl) scal_slots
/-- for every `n`: the call returns or panics, or it runs for at least `n` steps -/
theorem run_far_of (hP : noLab P) (hK : call_cont K0 = K0) (Lk : Linked P ge M) (a : Does M.erase S x0 vs H0 h)
    (C : CallPre P M S x0 F cf μ D vs cvs h1 H0 h m) (n : Nat) :
    ∃ k S', Steps xi ge k (.Callstate (.Internal cf) cvs K0 m) S' ∧
      ((∃ cv m', S' = .Returnstate cv K0 m' ∧ Post S x0 μ D F.ret H0 m cv m') ∨
        (S.mp x0 ∧ ∃ cf' k' en le m', S' = .State cf' P k' en le m') ∨ n ≤ k) := by
  have sound : ∀ {w c}, Calls.Runs M.erase (Calls.enter M.erase x0.1 (some 0) h (argL vs) []) w c → _ :=
    fun r => a _ _ r
  have Me : MemR μ D m h m := .init C.mem C.dom
  obtain ⟨S1, ⟨k1, p1, st1⟩, ms1⟩ := call_ok (xi := xi) (ge := ge) (R0 := F.ret) (K0 := K0) (hv := []) (Bs := []) (rp := none) hK C.fn C.args.toV (by unfold Hid; rw [ret_slots C.ret]; rfl) Me
    (show StackR P M μ F.ret K0 m m [] F.ret none [] K0 from ⟨rfl, rfl, rfl, C.ret⟩) rfl (sound (.refl _)).1
  have main : ∃ k S' c, Steps xi ge k (.Callstate (.Internal cf) cvs K0 m) S' ∧
      Calls.Runs M.erase (Calls.enter M.erase x0.1 (some 0) h (argL vs) []) [] c ∧ MS P M μ F.ret K0 D m c S' ∧
      ((∀ f ss t h s k, c ≠ .run f ss t h s k) ∨ n ≤ k) := by
    induction n with
    | zero => exact ⟨k1, S1, _, st1, .refl _, ms1, .inr (Nat.zero_le _)⟩
    | succ n ih =>
      obtain ⟨k, S', c, st, r, ms, q⟩ := ih
      by_cases w : ∀ f ss t h s k, c ≠ .run f ss t h s k
      · exact ⟨k, S', c, st, r, ms, .inl w⟩
      · have : ∃ f ss t h s k, c = .run f ss t h s k := by
          cases c <;> first | exact ⟨_, _, _, _, _, _, rfl⟩ | exact absurd (fun _ _ _ _ _ _ => nofun) w
        obtain ⟨f, ss, t, h', s, kk, rfl⟩ := this
        obtain ⟨e, c', d⟩ := Calls.progress M.erase f ss t h' s kk
        have r' := Calls.Runs.snoc r d
        obtain ⟨rfl, S2, ⟨k2, p2, st2⟩, ms2⟩ := sim (xi := xi) hP hK Lk C.sep d (sound r').1 ms
        exact ⟨k + k2, S2, c', st.trans st2, r', ms2, .inr (by
          rcases q with q | q
          · exact absurd rfl (q _ _ _ _ _ _)
          · omega)⟩
  obtain ⟨k, S', c, st, r, ms, q⟩ := main
  obtain ⟨u, p, g⟩ := sound r
  refine ⟨k, S', st, ?_⟩
  cases c with
  | run => rcases q with q | q
           · exact absurd rfl (q _ _ _ _ _ _)
           · exact .inr (.inr q)
  | ub => exact absurd rfl u
  | panic => obtain ⟨cf', k', en, le, m', rfl⟩ := ms; exact .inr (.inl ⟨p rfl, _, _, _, _, _, rfl⟩)
  | done h' s' =>
    obtain ⟨cv, m', rfl, Me', V⟩ := ms
    obtain ⟨h1', j, q⟩ := g h' s' rfl
    exact .inl ⟨cv, m', rfl, _, h1', h', q, V, j, Me'.cells, Me'.frame⟩

theorem pre_does (C : CallPre P M S x0 F cf μ D vs cvs h1 H0 h m) (a : AVC M.erase S N) : Does M.erase S x0 vs H0 h :=
  a.does x0 C.fn.look (by rw [← C.args.len]; exact (facts C.fn.tr).plen) C.pre C.split
/-- the same from verification conditions -/
theorem run_far (hP : noLab P) (hK : call_cont K0 = K0) (Lk : Linked P ge M) (a : AVC M.erase S N)
    (C : CallPre P M S x0 F cf μ D vs cvs h1 H0 h m) (n : Nat) :
    ∃ k S', Steps xi ge k (.Callstate (.Internal cf) cvs K0 m) S' ∧
      ((∃ cv m', S' = .Returnstate cv K0 m' ∧ Post S x0 μ D F.ret H0 m cv m') ∨
        (S.mp x0 ∧ ∃ cf' k' en le m', S' = .State cf' P k' en le m') ∨ n ≤ k) := run_far_of hP hK Lk (pre_does C a) C n

/-- **What verified code does after translation.** Called from Clight, it returns with the
    postcondition, or it panics where the specification allows that, or it runs forever.  All its
    steps are silent, and it is deterministic (`E0_det`), so there is nothing else it can do. -/
theorem clight_outcome_of (hP : noLab P) (hK : call_cont K0 = K0) (Lk : Linked P ge M) (a : Does M.erase S x0 vs H0 h)
    (C : CallPre P M S x0 F cf μ D vs cvs h1 H0 h m) :
    (∃ n cv m', Steps xi ge n (.Callstate (.Internal cf) cvs K0 m) (.Returnstate cv K0 m') ∧ Post S x0 μ D F.ret H0 m cv m') ∨
    (S.mp x0 ∧ ∃ n cf' k' en le m', Steps xi ge n (.Callstate (.Internal cf) cvs K0 m) (.State cf' P k' en le m')) ∨
    (∀ n, ∃ S', Steps xi ge n (.Callstate (.Internal cf) cvs K0 m) S') := by
  by_cases h1 : ∃ n cv m', Steps xi ge n (.Callstate (.Internal cf) cvs K0 m) (.Returnstate cv K0 m') ∧ Post S x0 μ D F.ret H0 m cv m'
  · exact .inl h1
  by_cases h2 : S.mp x0 ∧ ∃ n cf' k' en le m', Steps xi ge n (.Callstate (.Internal cf) cvs K0 m) (.State cf' P k' en le m')
  · exact .inr (.inl h2)
  refine .inr (.inr fun n => ?_)
  obtain ⟨k, S', st, q⟩ := run_far_of (xi := xi) hP hK Lk a C n
  rcases q with ⟨cv, m', rfl, p⟩ | ⟨mp, cf', k', en, le, m', rfl⟩ | q
  · exact absurd ⟨k, cv, m', st, p⟩ h1
  · exact absurd ⟨mp, k, cf', k', en, le, m', st⟩ h2
  · exact st.prefix q

/-- the same from verification conditions -/
theorem clight_outcome (hP : noLab P) (hK : call_cont K0 = K0) (Lk : Linked P ge M) (a : AVC M.erase S N)
    (C : CallPre P M S x0 F cf μ D vs cvs h1 H0 h m) :
    (∃ n cv m', Steps xi ge n (.Callstate (.Internal cf) cvs K0 m) (.Returnstate cv K0 m') ∧ Post S x0 μ D F.ret H0 m cv m') ∨
    (S.mp x0 ∧ ∃ n cf' k' en le m', Steps xi ge n (.Callstate (.Internal cf) cvs K0 m) (.State cf' P k' en le m')) ∨
    (∀ n, ∃ S', Steps xi ge n (.Callstate (.Internal cf) cvs K0 m) S') := clight_outcome_of hP hK Lk (pre_does C a) C

theorem halt_noLab : noLab halt := fun l k => by unfold halt find_label; rw [noLab.skip, noLab.skip]
/-- the states of the endless loop that a panic ends in -/
def Halted (s : state) : Prop := ∃ f k e le m, s = .State f halt k e le m ∨
  s = .State f .Sskip (.Kloop1 .Sskip .Sskip k) e le m ∨ s = .State f .Sskip (.Kloop2 .Sskip .Sskip k) e le m
theorem Halted.step {s} (h : Halted s) : ∃ s', step2 xi ge s E0 s' ∧ Halted s' := by
  obtain ⟨f, k, e, le, m, rfl | rfl | rfl⟩ := h
  · exact ⟨_, .step_loop _ _ _ _ _ _ _, f, k, e, le, m, .inr (.inl rfl)⟩
  · exact ⟨_, .step_skip_or_continue_loop1 _ _ _ _ _ _ _ _ (.inl rfl), f, k, e, le, m, .inr (.inr rfl)⟩
  · exact ⟨_, .step_skip_loop2 _ _ _ _ _ _ _, f, k, e, le, m, .inl rfl⟩
theorem Halted.stay : ∀ {n s s'}, Reach xi ge n s s' → Halted s → Halted s'
  | _, _, _, .refl _, h => h
  | _, _, _, .step q r, h => by
    obtain ⟨s2, q', h'⟩ := h.step (xi := xi) (ge := ge)
    obtain ⟨_, rfl⟩ := E0_det q' q; exact Halted.stay r h'
/-- **Safety, for every execution.** With "loop forever" as the panic action, no Clight execution
    of verified code gets stuck: every reachable state can take another step, or is the final state
    and satisfies the postcondition. -/
theorem clight_safe_of (Lk : Linked halt ge M) (a : Does M.erase S x0 vs H0 h)
    (C : CallPre halt M S x0 F cf μ D vs cvs h1 H0 h m) {n s} (r : Reach xi ge n (.Callstate (.Internal cf) cvs .Kstop m) s) :
    (∃ s', step2 xi ge s E0 s') ∨ ∃ cv m', s = .Returnstate cv .Kstop m' ∧ Post S x0 μ D F.ret H0 m cv m' := by
  obtain ⟨k, S', st, q⟩ := run_far_of (xi := xi) (K0 := .Kstop) halt_noLab rfl Lk a C (n + 1)
  by_cases l : n < k
  · have := on_path r st (by omega)
    cases e : k - n with
    | zero => omega
    | succ j => rw [e] at this; cases this with | step q _ => exact .inl ⟨_, q⟩
  · have p := past_path r st (by omega)
    rcases q with ⟨cv, m', rfl, p'⟩ | ⟨mp, cf', k', en, le, m', rfl⟩ | q
    · generalize n - k = j at p
      cases p with
      | refl => exact .inr ⟨cv, m', rfl, p'⟩
      | step q _ => cases q
    · obtain ⟨s', q, _⟩ := (Halted.stay p ⟨cf', k', en, le, m', .inl rfl⟩).step (xi := xi) (ge := ge)
      exact .inl ⟨s', q⟩
    · omega
/-- the same from verification conditions -/
theorem clight_safe (Lk : Linked halt ge M) (a : AVC M.erase S N)
    (C : CallPre halt M S x0 F cf μ D vs cvs h1 H0 h m) {n s} (r : Reach xi ge n (.Callstate (.Internal cf) cvs .Kstop m) s) :
    (∃ s', step2 xi ge s E0 s') ∨ ∃ cv m', s = .Returnstate cv .Kstop m' ∧ Post S x0 μ D F.ret H0 m cv m' :=
  clight_safe_of Lk (pre_does C a) C r
end verified

/-! ## The translated module as a program -/
theorem fnsE_get {P Sg} : ∀ {M : TModule} {fs : List function} {i : Nat} {g : String} {F : TFn}, fnsE P Sg M = some fs → M[i]? = some (g, F) →
    ∃ cf, fs[i]? = some cf ∧ fnE P Sg F = some cf
  | [], fs, i, g, F, c, h => by simp at h
  | (g0, F0) :: M, fs, i, g, F, c, h => by
    simp only [fnsE] at c; split at c <;> cases c
    rename_i f fs k1 k2
    cases i with
    | zero => simp at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨f, rfl, k1⟩
    | succ i => simpa using fnsE_get k2 (by simpa using h)
theorem sigsFrom_get : ∀ {M : TModule} {i : Nat} {g : String} {sg : Sig}, sigsFrom i M g = some sg →
    ∃ j F, M[j]? = some (g, F) ∧ M.erase.lookup g = some F.fn ∧ sg = ⟨fid (i + j), F.params, F.ret⟩
  | [], i, g, sg, h => by cases h
  | (f, F) :: M, i, g, sg, h => by
    unfold sigsFrom at h; split at h
    · rename_i e; cases h; have := eq_of_beq e; subst this
      exact ⟨0, F, rfl, by simp [TModule.erase], rfl⟩
    · rename_i e
      obtain ⟨j, F', a, b, c⟩ := sigsFrom_get h
      refine ⟨j + 1, F', by simpa using a, ?_, by rw [c]; congr 2; omega⟩
      simp only [TModule.erase, List.map_cons, List.lookup_cons]
      rw [show (g == f) = false by simpa using e]; exact b
theorem defs_mem : ∀ {fs : List function} {i j : Nat} {cf : function}, fs[j]? = some cf → (fid (i + j), .Gfun (.Internal cf)) ∈ defsE i fs
  | [], i, j, cf, h => by simp at h
  | f :: fs, i, j, cf, h => by
    cases j with
    | zero => simp at h; subst h; exact List.mem_cons_self
    | succ j =>
      refine List.mem_cons_of_mem _ ?_
      rw [show i + (j + 1) = i + 1 + j by omega]; exact defs_mem (by simpa using h)
theorem helpers_names : ∀ {hs i x}, x ∈ (helpersE i hs).map Prod.fst → ∃ j, i ≤ j ∧ x = fid j
  | [], i, x, h => by simp [helpersE] at h
  | (n, a, r) :: hs, i, x, h => by
    simp only [helpersE, List.map_cons, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨i, Nat.le_refl _, rfl⟩
    · obtain ⟨j, a, b⟩ := helpers_names h; exact ⟨j, by omega, b⟩
theorem helpers_norep : ∀ {hs i}, list_norepet ((helpersE i hs).map Prod.fst)
  | [], i => .nil _
  | (n, a, r) :: hs, i => .cons _ (fun h => by
      obtain ⟨j, a, b⟩ := helpers_names h; have := pos_inj b; omega) helpers_norep
theorem defs_names : ∀ {fs i x}, x ∈ (defsE i fs).map Prod.fst → ∃ j, i ≤ j ∧ x = fid j
  | [], i, x, h => helpers_names h
  | f :: fs, i, x, h => by
    simp only [defsE, List.map_cons, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨i, Nat.le_refl _, rfl⟩
    · obtain ⟨j, a, b⟩ := defs_names h; exact ⟨j, by omega, b⟩
theorem defs_norep : ∀ {fs i}, list_norepet ((defsE i fs).map Prod.fst)
  | [], i => helpers_norep
  | f :: fs, i => .cons _ (fun h => by
      obtain ⟨j, a, b⟩ := defs_names h; have := pos_inj b; omega) defs_norep
/-- In the program made of the translated functions, every function is found under its name. -/
theorem linked {fs} (c : compile P M = some fs) (n : Nat) : Linked P (globalenv (progE fs n)) M := by
  intro g sg h
  obtain ⟨j, F, a, b, rfl⟩ := sigsFrom_get h
  obtain ⟨cf, k1, k2⟩ := fnsE_get c a
  have mem := defs_mem (i := 0) k1
  have := AST.prog_defmap_norepet _ _ (program_of_program (progE fs n)) _ _ defs_norep mem
  obtain ⟨bk, q1, q2⟩ := (Globalenvs.Genv.find_def_symbol _ _ (program_of_program (progE fs n)) _ _).1 this
  exact ⟨bk, cf, F, q1, (Globalenvs.Genv.find_funct_ptr_iff _ _ _ _ _).2 q2, b, rfl, rfl, k2⟩
#print axioms sim
#print axioms clight_outcome
#print axioms clight_safe
#print axioms linked
end MIR.Cl
