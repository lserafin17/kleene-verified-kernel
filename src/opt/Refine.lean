-- SPDX-License-Identifier: Apache-2.0
/-
  Refinement of Core MIR modules, stated and proved in the Kleene algebra.

  A module means an iteration over its blocks (Calls.lean).  A fault keeps the program counter, so an
  optimization that moves code between blocks can't preserve the meaning exactly.  `forget` is the
  action that forgets the counter of a fault, and nothing else.  M' refines M when every step of M',
  followed by `forget`, is one or more such steps of M:   r · S' ≤ S S*,  where r is an invariant of M'.

  `RefinesAt M' M a` asks this only for the executions that start in `a`, so that r may also contain what
  verification has shown about them (Checks.lean).  Each result below is proved for `RefinesAt`; the
  theorem with the same name about `Refines` follows from it.

  Main results, for `Refines M' M`
    Refines.trans       : refinements compose
    Refines.sound       : what was proved of M in the logic holds of every execution of M'
    Refines.exec        : no specification needed: every result, panic or undefined behaviour of M', with
                          its events, is one of M
    Refines.terminates  : if every execution of M ends, so does every execution of M'
    Refines.halts_iff   : a call without external events returns a result in M' iff it does in M
  The steps about iteration are proved by the tactic `kat`.
-/
import Calls
import Terminate
import KATTactic
open FailKAT
namespace MIR.Calls
open MIR
set_option linter.unusedVariables false

/-! ## Part 1. Algebra: facts about iteration, all by `kat` -/
section algebra
variable {K B : Type} [TOps B] [KAT K B]
/-- one or more times -/
abbrev plus (p : K) : K := p * star p
theorem plus_mono {p q : K} (h : p ≼ q) : plus p ≼ plus q := mul_le h (star_mono h)
theorem plus_plus (p : K) : plus (plus p) = plus p := by kat
theorem star_of_plus (p : K) : star (plus p) = star p := by kat
/-- one step or two steps -/
theorem two_steps (p : K) : p + p * p ≼ plus p := by kat
/-- under an invariant the guard can be tested before every step -/
theorem guard_plus {r : B} {p : K} (h : J r * p * J (TOps.neg r) = 0) : J r * plus p = plus (J r * p) := by
  kat [h]
theorem guard_star {r : B} {p : K} (h : J r * p * J (TOps.neg r) = 0) : J r * star p ≼ star (J r * p) := by
  kat [h]
theorem inv_plus {r : B} {p : K} (h : J r * p * J (TOps.neg r) = 0) : J r * plus p * J (TOps.neg r) = 0 := by
  kat [h]
theorem inv_and {r r' : B} {p : K} (h : J r * p * J (TOps.neg r) = 0)
    (h' : J r' * (J r * p) * J (TOps.neg r') = 0) :
    J (TOps.and r r') * p * J (TOps.neg (TOps.and r r')) = 0 := by kat [h, h']
/-- the invariant rule, when tolerated faults may move among themselves -/
theorem triple_iter {M B X : Type} [TOps B] [SepKAT M B X] {g b : B} {p : M} (h : Triple g b p b)
    (hg : J g * p * J (TOps.neg g) = 0) : Triple g b (star p) b := by kat [h, hg]
end algebra

/-! ## Part 2. Faults that forget the counter -/
/-- in a fault state, set the program counter to anything -/
def forget : R := fun a b => a = b ∨ (a.1.1.1 ≠ none ∧ b.1.1 = a.1.1 ∧ b.2 = a.2 ∧ b.1.2.f = a.1.2.f ∧
  b.1.2.k = a.1.2.k ∧ b.1.2.w = a.1.2.w)
theorem forget.tag {a b : A} : forget a b → b.1.1.1 = a.1.1.1
  | .inl e => e ▸ rfl | .inr h => congrArg Prod.fst h.2.1
theorem forget.ok {a b : A} (h : forget a b) (o : a.1.1.1 = none) : b = a := h.elim Eq.symm fun h => (h.1 o).elim
theorem forget.w {a b : A} : forget a b → b.1.2.w = a.1.2.w
  | .inl e => e ▸ rfl | .inr h => h.2.2.2.2.2
theorem forget.trans {a b c : A} (h : forget a b) (g : forget b c) : forget a c := by
  rcases h with rfl | ⟨n, h1, h2, h3, h4, h5⟩
  · exact g
  · rcases g with rfl | ⟨_, g1, g2, g3, g4, g5⟩
    · exact .inr ⟨n, h1, h2, h3, h4, h5⟩
    · exact .inr ⟨n, g1.trans h1, g2.trans h2, g3.trans h3, g4.trans h4, g5.trans h5⟩
/-- one block step of a module, up to the counter of a fault -/
def stepF (M : Module) : R := sumB M (keys M) * forget
theorem one_forget : (1 : R) ≼ forget := rel_le.2 fun _ _ h => .inl h
theorem sum_stepF (M) : sumB M (keys M) ≼ stepF M := le_g one_forget _

theorem sumB_flt {M : Module} {a b : A} (n : a.1.1.1 ≠ none) : ∀ {ks}, sumB M ks a b ↔ b = a := by
  intro ks
  have e := congrFun (congrFun (sumB_prog M ks) a) b
  constructor
  · intro h; exact (Eq.mp e ⟨a, ⟨rfl, n⟩, h⟩).1.symm
  · rintro rfl
    obtain ⟨m, ⟨e, _⟩, h⟩ := Eq.mpr e ⟨rfl, n⟩
    exact (show m = b from e.symm) ▸ h
theorem semB_flt {M : Module} {ss t} {a b : A} (n : a.1.1.1 ≠ none) : semB M ss t a b ↔ b = a := by
  have e := congrFun (congrFun (semB_prog M ss t) a) b
  constructor
  · intro h; exact (Eq.mp e ⟨a, ⟨rfl, n⟩, h⟩).1.symm
  · rintro rfl
    obtain ⟨m, ⟨e, _⟩, h⟩ := Eq.mpr e ⟨rfl, n⟩
    exact (show m = b from e.symm) ▸ h
/-- the state `a` with undefined behaviour raised -/
abbrev bad (a : A) : A := (((some .ub, a.1.1.2), a.1.2), a.2)
/-- what one step from an ok state is -/
theorem sumB_ok {M : Module} {a b : A} (o : a.1.1.1 = none) : ∀ {ks}, sumB M ks a b →
    ∃ l, a.1.2.pc = some l ∧ ((∃ bl, blk M a.1.2.f l = some bl ∧ semB M bl.1 bl.2 a b) ∨
      (blk M a.1.2.f l = none ∧ b = bad a))
  | [], h => by
    obtain ⟨h, q⟩ := G1_elim h
    obtain ⟨l, p, e⟩ := q o
    rcases act_ok h o with ⟨_, h⟩ | ⟨_, h⟩ | ⟨h, _⟩
    · exact h.elim
    · exact ⟨l, p, .inr ⟨e, h⟩⟩
    · exact h.elim
  | (f, l) :: ks, h => by
    simp only [sumB] at h
    cases e : blk M f l with
    | none => rw [e] at h; exact sumB_ok o h
    | some bl =>
      rw [e] at h
      rcases h with h | h
      · obtain ⟨h, q⟩ := G1_elim h
        obtain ⟨q1, q2⟩ := q o
        exact ⟨l, q2, .inl ⟨bl, by rw [q1]; exact e, h⟩⟩
      · exact sumB_ok o h
theorem stepF_ok {M : Module} {a b : A} (o : a.1.1.1 = none) (h : stepF M a b) :
    ∃ l m, a.1.2.pc = some l ∧ forget m b ∧ ((∃ bl, blk M a.1.2.f l = some bl ∧ semB M bl.1 bl.2 a m) ∨
      (blk M a.1.2.f l = none ∧ m = bad a)) := by
  obtain ⟨m, h, g⟩ := h
  obtain ⟨l, p, q⟩ := sumB_ok o h
  exact ⟨l, m, p, g, q⟩
theorem stepF_block {M : Module} {l bl} {a m b : A} (o : a.1.1.1 = none) (p : a.1.2.pc = some l)
    (e : blk M a.1.2.f l = some bl) (h : semB M bl.1 bl.2 a m) (g : forget m b) : stepF M a b :=
  ⟨m, sumB_block e o ⟨rfl, p⟩ h _ (mem_keys e), g⟩
theorem stepF_missing {M : Module} {l} {a b : A} (o : a.1.1.1 = none) (p : a.1.2.pc = some l)
    (e : blk M a.1.2.f l = none) (g : forget (bad a) b) : stepF M a b :=
  ⟨_, sumB_missing o ⟨l, p, e⟩ _, g⟩
theorem stepF_flt {M : Module} {a b : A} (n : a.1.1.1 ≠ none) : stepF M a b ↔ forget a b :=
  ⟨fun ⟨m, h, g⟩ => (sumB_flt n).1 h ▸ g, fun g => ⟨a, (sumB_flt n).2 rfl, g⟩⟩

/-! ## Part 3. Refinement -/
/-- the state in which a call of `f` starts -/
abbrev start (f : String) (h : Heap Val) (vs : List Val) : A := st h ⟨f, some 0, [], []⟩ (argL vs)
/-- **Refinement**: under an invariant `r` that holds at the start of every call, each block step of
    `M'` is one or more block steps of `M`, up to the counter in faults. -/
structure Refines (M' M : Module) : Prop where
  sig : ∀ f, (M'.lookup f).map Fn.nargs = (M.lookup f).map Fn.nargs
  steps : ∃ r : A → Prop, (∀ f h vs, r (start f h vs)) ∧ (J r * stepF M' * J (TOps.neg r) : R) = 0 ∧
    (J r * stepF M' : R) ≼ plus (stepF M)
theorem Refines.refl (M) : Refines M M :=
  ⟨fun _ => rfl, TOps.tt, fun _ _ _ => trivial, by kat, by kat⟩
/-- **Refinements compose.** -/
theorem Refines.trans {M2 M1 M0 : Module} (h : Refines M2 M1) (g : Refines M1 M0) : Refines M2 M0 := by
  obtain ⟨s2, r2, i2, c2, le2⟩ := h
  obtain ⟨s1, r1, i1, c1, le1⟩ := g
  refine ⟨fun f => (s2 f).trans (s1 f), TOps.and r2 r1, fun f h vs => ⟨i2 f h vs, i1 f h vs⟩, ?_, ?_⟩
  · refine inv_and c2 (le_zero ?_)
    rw [← inv_plus c1]; exact mul_le_r _ (mul_le_l _ le2)
  · rw [J_and, J_comm, FailKAT.mul_assoc]
    refine le_trans (mul_le_l _ le2) ?_
    rw [guard_plus c1, ← plus_plus (stepF M0)]; exact plus_mono le1
/-- **Refinement from one start.**  The same, for the executions that start in `a0` only, so the invariant
    has to hold only there. -/
structure RefinesAt (M' M : Module) (a0 : A) : Prop where
  sig : ∀ f, (M'.lookup f).map Fn.nargs = (M.lookup f).map Fn.nargs
  steps : ∃ r : A → Prop, r a0 ∧ (J r * stepF M' * J (TOps.neg r) : R) = 0 ∧ (J r * stepF M' : R) ≼ plus (stepF M)
/-- a refinement is one from every start of a call -/
theorem Refines.at {M' M : Module} (h : Refines M' M) (f hp vs) : RefinesAt M' M (start f hp vs) :=
  let ⟨r, i, c, le⟩ := h.steps
  ⟨h.sig, r, i f hp vs, c, le⟩
theorem RefinesAt.trans {M2 M1 M0 : Module} {a0} (h : RefinesAt M2 M1 a0) (g : RefinesAt M1 M0 a0) : RefinesAt M2 M0 a0 := by
  obtain ⟨s2, r2, i2, c2, le2⟩ := h
  obtain ⟨s1, r1, i1, c1, le1⟩ := g
  refine ⟨fun f => (s2 f).trans (s1 f), TOps.and r2 r1, ⟨i2, i1⟩, ?_, ?_⟩
  · refine inv_and c2 (le_zero ?_)
    rw [← inv_plus c1]; exact mul_le_r _ (mul_le_l _ le2)
  · rw [J_and, J_comm, FailKAT.mul_assoc]
    refine le_trans (mul_le_l _ le2) ?_
    rw [guard_plus c1, ← plus_plus (stepF M0)]; exact plus_mono le1
theorem RefinesAt.star {M' M : Module} {a0} (h : RefinesAt M' M a0) : ∃ r : A → Prop, r a0 ∧
    (J r * sem M' : R) ≼ FailKAT.star (stepF M) := by
  obtain ⟨_, r, i, c, le⟩ := h
  refine ⟨r, i, le_trans (mul_le_l _ (star_mono (sum_stepF M'))) (le_trans (guard_star c) ?_)⟩
  rw [← star_of_plus (stepF M)]; exact star_mono le
/-- every state that `M'` reaches from the start, `M` reaches, up to the counter in faults -/
theorem RefinesAt.reach {M' M : Module} {a0} (h : RefinesAt M' M a0) {b} (r : sem M' a0 b) :
    FailKAT.star (stepF M) a0 b := by
  obtain ⟨r', i, le⟩ := h.star
  exact rel_le.1 le _ _ ⟨_, ⟨rfl, i⟩, r⟩
theorem Refines.reach {M' M : Module} (h : Refines M' M) {f hp vs b} (r : sem M' (start f hp vs) b) :
    FailKAT.star (stepF M) (start f hp vs) b := (h.at f hp vs).reach r

/-! ## Part 4. Verified properties carry over -/
variable {M M' : Module} {S : Spec}
theorem inv_stepF (vc : VC M S) {x0 : S.Inst} {H0} :
    Triple (tolG (S.mp x0)) (Inv M S x0 H0) (FailKAT.star (stepF M)) (Inv M S x0 H0) := by
  refine triple_iter (triple_model fun a b i ⟨m, h, g⟩ => ?_) ?_
  · rcases triple_use (inv_sum vc (keys M)) i h with q | q
    · exact .inl (g.ok q.1 ▸ q)
    · exact .inr ⟨g.tag.trans q.1, q.2⟩
  · refine rel_ext fun a b => ⟨?_, fun h => h.elim⟩
    rintro ⟨m, ⟨_, ⟨rfl, t⟩, h⟩, rfl, n⟩
    have := (stepF_flt (M := M) (fun o => by rw [t.1] at o; cases o)).1 h
    exact n ⟨this.tag.trans t.1, t.2⟩
/-- **Soundness for refinements.** If `M` meets its verification conditions and `M'` refines `M`, then
    every execution of `M'` has the properties that `module_sound` gives for `M`. -/
theorem RefinesAt.sound (vc : VC M S) (x0 : S.Inst) {fn vs h1 H0 h} (R : RefinesAt M' M (start x0.1 h vs))
    (lk : M.lookup x0.1 = some fn) (len : vs.length = fn.nargs) (pre : S.pre x0 vs h1 []) (j : Join h1 H0 h)
    {w c} (H : Runs M' (enter M' x0.1 (some 0) h (argL vs) []) w c) : Good S x0 H0 w c := by
  have hI : Inv M S x0 H0 (start x0.1 h vs) :=
    ⟨rfl, x0, rfl, ⟨fn, lk⟩, h1, H0, j, vc.entry x0 fn vs h1 [] lk len pre, rfl, rfl⟩
  have T := fun b r => triple_use (a' := b) (inv_stepF vc) hI (R.reach r)
  have E : ∀ {h' c s}, sem M' (start x0.1 h vs) (st h' c s) →
      (∃ x l h s, S.J x l h s c.w) ∨ ∃ r h, S.post x0 r h c.w := fun {h' c s} r => by
    rcases T _ r with ⟨_, q⟩ | ⟨p, _⟩
    · have q : (match c.pc with
        | some l => ∃ x : S.Inst, x.1 = c.f ∧ (∃ fn, M.lookup x.1 = some fn) ∧ ∃ h1 hr, Join h1 hr h' ∧
            S.J x l h1 s c.w ∧ StackOK M S x0 H0 c.k hr x
        | none => ∃ h1, Join h1 H0 h' ∧ S.post x0 (s 0) h1 c.w) := q
      split at q
      · obtain ⟨x, _, _, h1, _, _, q, _⟩ := q; exact .inl ⟨x, _, h1, s, q⟩
      · obtain ⟨h1, _, q⟩ := q; exact .inr ⟨_, h1, q⟩
    · cases p
  cases adequacy H with
  | run r _ _ => exact ⟨nofun, nofun, nofun, E r⟩
  | done r =>
    refine ⟨nofun, nofun, fun h s e => ?_, E r⟩
    cases e
    rcases T _ r with ⟨_, q⟩ | ⟨p, _⟩
    · exact q
    · cases p
  | panic r r' o =>
    refine ⟨nofun, fun _ => ?_, nofun, E r⟩
    rcases T _ r' with ⟨p, _⟩ | ⟨_, g⟩
    · rw [o] at p; cases p
    · exact g
  | ub r r' o =>
    rcases T _ r' with ⟨p, _⟩ | ⟨p, _⟩
    · rw [o] at p; cases p
    · rw [o] at p; cases p
theorem Refines.sound (R : Refines M' M) (vc : VC M S) (x0 : S.Inst) {fn vs h1 H0 h}
    (lk : M.lookup x0.1 = some fn) (len : vs.length = fn.nargs) (pre : S.pre x0 vs h1 []) (j : Join h1 H0 h)
    {w c} (H : Runs M' (enter M' x0.1 (some 0) h (argL vs) []) w c) : Good S x0 H0 w c :=
  (R.at _ _ _).sound vc x0 lk len pre j H
/-- the same at every moment of an infinite execution -/
theorem Refines.infinite (R : Refines M' M) (vc : VC M S) (x0 : S.Inst) {fn vs h1 H0 h}
    (lk : M.lookup x0.1 = some fn) (len : vs.length = fn.nargs) (pre : S.pre x0 vs h1 []) (j : Join h1 H0 h)
    (r : InfRun M' (enter M' x0.1 (some 0) h (argL vs) [])) (n : Nat) :
    Good S x0 H0 (r.events n) (r.c n) := by
  refine R.sound vc x0 lk len pre j ?_
  induction n with
  | zero => rw [r.start]; exact .refl _
  | succ n i => exact .snoc i (r.step n)

/-! ## Part 5. From the algebra back to executions

`adequacy` in Calls.lean says that every execution is accounted for by a run in the algebra.  Here is
the converse, so that refinement can be stated for executions alone, without a specification. -/

/-- one or more steps, with their events -/
inductive Path (M : Module) : Cfg → List Ev → Cfg → Prop
  | one {c e c'} : Step M c e c' → Path M c e c'
  | cons {c e c' w c''} : Step M c e c' → Path M c' w c'' → Path M c (e ++ w) c''
theorem Path.runs {c w c'} (p : Path M c w c') : ∀ {c0 w0}, Runs M c0 w0 c → Runs M c0 (w0 ++ w) c' := by
  induction p with
  | one s => exact fun r => .snoc r s
  | cons s _ i => intro c0 w0 r; rw [← List.append_assoc]; exact i (.snoc r s)
/-- the configuration that a state of the algebra stands for -/
def cfgOf (M : Module) (a : A) : Cfg :=
  match a.1.1.1 with
  | none => enter M a.1.2.f a.1.2.pc a.1.1.2 a.2 a.1.2.k
  | some .panic => .panic
  | some .ub => .ub
theorem cfgOf_forget {a b : A} (g : forget a b) : cfgOf M b = cfgOf M a := by
  rcases g with rfl | ⟨n, h, _⟩
  · rfl
  · unfold cfgOf; rw [h]
    cases e : a.1.1.1 with
    | none => exact (n e).elim
    | some x => cases x <;> rfl
/-- a block, run from a state inside it -/
theorem semB_path : ∀ {ss t} {a b : A}, a.1.1.1 = none → semB M ss t a b →
    ∃ w, b.1.2.w = a.1.2.w ++ w ∧ Path M (.run a.1.2.f ss t a.1.1.2 a.2 a.1.2.k) w (cfgOf M b)
  | [], t, a, b, o, h => by
    have h : semT M t a b := h
    unfold semT at h
    rcases act_ok h o with ⟨o', eh, ⟨f, l, k, e, c⟩ | ⟨g, vs, d, ty, l, v, n, e, hr, es, c⟩⟩ | ⟨e, eb⟩ | ⟨e, eb⟩
    · refine ⟨[], by rw [c]; simp, .one ?_⟩
      unfold cfgOf; rw [o', c, eh]; exact .to e
    · refine ⟨[(g, vs, n)], by rw [c], .one ?_⟩
      unfold cfgOf; rw [o', c, eh, es]; exact .ext e hr
    · refine ⟨[], by rw [eb]; simp, .one ?_⟩
      rw [eb]; exact .ub e
    · refine ⟨[], by rw [eb]; simp, .one ?_⟩
      rw [eb]; exact .panic e
  | i :: ss, t, a, b, o, ⟨m, h, h'⟩ => by
    rcases act_ok h o with ⟨o', e, c⟩ | ⟨e, em⟩ | ⟨e, _⟩
    · obtain ⟨w, q, p⟩ := semB_path o' h'
      refine ⟨w, by rw [q, c], .cons (e := []) (.stmt e) ?_⟩
      rw [c] at p; exact p
    · have n : m.1.1.1 ≠ none := by rw [em]; nofun
      have := (semB_flt n).1 h'
      subst this
      refine ⟨[], by rw [em]; simp, .one ?_⟩
      rw [em]; exact .stmtUB e
    · exact e.elim
/-- a block step is one or more steps of the program; only faults, and jumps to a missing block, stand
    still -/
theorem stepF_path {a b : A} (h : stepF M a b) : ∃ w, b.1.2.w = a.1.2.w ++ w ∧
    (Path M (cfgOf M a) w (cfgOf M b) ∨ (w = [] ∧ cfgOf M b = cfgOf M a ∧ b.1.1.1 ≠ none)) := by
  by_cases o : a.1.1.1 = none
  · obtain ⟨l, m, p, g, ⟨bl, e, h⟩ | ⟨e, em⟩⟩ := stepF_ok o h
    · obtain ⟨w, q, r⟩ := semB_path o h
      refine ⟨w, by rw [g.w, q], .inl ?_⟩
      rw [cfgOf_forget g]
      have : cfgOf M a = .run a.1.2.f bl.1 bl.2 a.1.1.2 a.2 a.1.2.k := by
        unfold cfgOf; rw [o, p]; simp only [enter, e]
      rw [this]; exact r
    · have : cfgOf M a = .ub := by unfold cfgOf; rw [o, p]; simp only [enter, e]
      refine ⟨[], by rw [g.w, em]; simp, .inr ⟨rfl, ?_, by rw [g.tag, em]; nofun⟩⟩
      rw [cfgOf_forget g, this, em]; rfl
  · have g := (stepF_flt o).1 h
    exact ⟨[], by rw [g.w]; simp, .inr ⟨rfl, cfgOf_forget g, by rw [g.tag]; exact o⟩⟩
/-- **The converse of adequacy**: what the algebra reaches is reached by an execution. -/
theorem star_runs {a b : A} (h : FailKAT.star (stepF M) a b) : ∃ w, b.1.2.w = a.1.2.w ++ w ∧
    ∀ {c0 w0}, Runs M c0 w0 (cfgOf M a) → Runs M c0 (w0 ++ w) (cfgOf M b) := by
  change RTC (stepF M) a b at h
  induction h with
  | refl => exact ⟨[], by simp, fun r => by simpa using r⟩
  | step s _ i =>
    obtain ⟨w, q, r⟩ := i
    obtain ⟨w', q', r'⟩ := stepF_path s
    refine ⟨w' ++ w, by rw [q, q', List.append_assoc], fun {c0 w0} r0 => ?_⟩
    rw [← List.append_assoc]; apply r
    rcases r' with p | ⟨rfl, e, _⟩
    · exact p.runs r0
    · rw [e]; simpa using r0

/-- where an execution stands: at `b`, or inside the block that starts at `b` -/
inductive Pos (M : Module) (b : A) : Cfg → Prop
  | run {f l pre rest t h0 s0 k w h s} : b = st h0 ⟨f, some l, k, w⟩ s0 → blk M f l = some (pre ++ rest, t) →
      semL pre b (st h ⟨f, some l, k, w⟩ s) → Pos M b (.run f rest t h s k)
  | done {f k w h s} : b = st h ⟨f, none, k, w⟩ s → Pos M b (.done h s)
  | panic : b.1.1.1 = some .panic → Pos M b .panic
  | ub : b.1.1.1 = some .ub → Pos M b .ub
theorem pos_enter {a : A} {h f l k w s} (r : sem M a (st h ⟨f, l, k, w⟩ s)) :
    ∃ b, sem M a b ∧ b.1.2.w = w ∧ Pos M b (enter M f l h s k) := by
  cases l with
  | none => exact ⟨_, r, rfl, .done rfl⟩
  | some l =>
    cases e : blk M f l with
    | some b => simp only [enter, e]; exact ⟨_, r, rfl, .run (pre := []) rfl e rfl⟩
    | none =>
      simp only [enter, e]
      exact ⟨_, RTC.snoc r (sumB_missing rfl ⟨l, rfl, e⟩ _), rfl, .ub rfl⟩
/-- adequacy, with the events of a fault recorded in the state of the fault itself -/
theorem adequacy_pos {h f l k s w c} (H : Runs M (enter M f l h s k) w c) :
    ∃ b, sem M (st h ⟨f, l, k, []⟩ s) b ∧ b.1.2.w = w ∧ Pos M b c := by
  generalize h0 : enter M f l h s k = c0 at H
  induction H with
  | refl => subst h0; exact pos_enter (.refl _)
  | @snoc w c' e c'' _ hs ih =>
    obtain ⟨b, r, ew, p⟩ := ih
    cases p with
    | done => cases hs
    | panic => cases hs
    | ub => cases hs
    | @run f l pre rest t h0 s0 k w' h s eb hP hL =>
      subst eb
      have ew : w' = w := ew
      subst ew
      have fin : ∀ b, semB M rest t (st h ⟨f, some l, k, w'⟩ s) b → sem M _ b := fun b g =>
        RTC.snoc r (sumB_block hP rfl ⟨rfl, rfl⟩ (semB_split M _ _ _ _ _ _ hL g) _ (mem_keys hP))
      cases hs with
      | @stmt _ i ss _ _ _ _ h' s' e =>
        rw [List.append_nil]
        exact ⟨_, r, rfl, .run (pre := pre ++ [i]) rfl (by simpa using hP) (semL_snoc _ _ _ _ _ hL (.inl ⟨rfl, rfl, e, rfl⟩))⟩
      | @stmtUB _ i ss _ _ _ _ e =>
        rw [List.append_nil]
        have n : (bad (st h ⟨f, some l, k, w'⟩ s)).1.1.1 ≠ none := nofun
        exact ⟨_, fin _ ⟨_, .inr (.inl ⟨rfl, e, rfl⟩), (semB_flt n).2 rfl⟩, rfl, .ub rfl⟩
      | @to _ _ _ _ _ f' l' k' s' e =>
        rw [List.append_nil]
        exact pos_enter (fin (st h ⟨f', l', k', w'⟩ s') (.inl ⟨rfl, rfl, rfl, .inl ⟨f', l', k', e, rfl⟩⟩))
      | panic e =>
        rw [List.append_nil]
        exact ⟨_, fin _ (.inr (.inr (.inl ⟨rfl, e, rfl⟩))), rfl, .panic rfl⟩
      | ub e =>
        rw [List.append_nil]
        exact ⟨_, fin _ (.inr (.inl ⟨rfl, e, rfl⟩)), rfl, .ub rfl⟩
      | @ext _ _ _ _ _ g vs d ty l' v n e hr =>
        exact pos_enter (fin (st h ⟨f, some l', k, w' ++ [(g, vs, n)]⟩ (up s d v))
          (.inl ⟨rfl, rfl, rfl, .inr ⟨g, vs, d, ty, l', v, n, e, hr, rfl, rfl⟩⟩))

/-- finished: returned, panicked, or undefined behaviour -/
def Final : Cfg → Prop
  | .run .. => False
  | _ => True
theorem Pos.final {b : A} {c} (p : Pos M b c) (t : Final c) (M0 : Module) : cfgOf M0 b = c := by
  cases p with
  | run => exact t.elim
  | done e => subst e; rfl
  | panic e => unfold cfgOf; rw [e]
  | ub e => unfold cfgOf; rw [e]
/-- **Refinement for executions, without any specification.** Whatever `M'` ends in (a result with its
    memory, a panic, undefined behaviour), `M` can end in too, with the same events. -/
theorem RefinesAt.exec {f h vs w c} (R : RefinesAt M' M (start f h vs)) (t : Final c)
    (H : Runs M' (enter M' f (some 0) h (argL vs) []) w c) :
    Runs M (enter M f (some 0) h (argL vs) []) w c := by
  obtain ⟨b, r, ew, p⟩ := adequacy_pos H
  obtain ⟨w', q, g⟩ := star_runs (R.reach r)
  have : w' = w := by rw [ew] at q; exact q.symm
  subst this
  have := g (.refl _)
  rw [p.final t M] at this; exact this
theorem Refines.exec (R : Refines M' M) {f h vs w c} (t : Final c)
    (H : Runs M' (enter M' f (some 0) h (argL vs) []) w c) :
    Runs M (enter M f (some 0) h (argL vs) []) w c := (R.at f h vs).exec t H
/-- ... and the events of an unfinished execution of `M'` are those of some execution of `M`. -/
theorem RefinesAt.events {f h vs w c} (R : RefinesAt M' M (start f h vs))
    (H : Runs M' (enter M' f (some 0) h (argL vs) []) w c) :
    ∃ c', Runs M (enter M f (some 0) h (argL vs) []) w c' := by
  obtain ⟨b, r, ew, p⟩ := adequacy_pos H
  obtain ⟨w', q, g⟩ := star_runs (R.reach r)
  have : w' = w := by rw [ew] at q; exact q.symm
  subst this
  exact ⟨_, g (.refl _)⟩
theorem Refines.events (R : Refines M' M) {f h vs w c}
    (H : Runs M' (enter M' f (some 0) h (argL vs) []) w c) :
    ∃ c', Runs M (enter M f (some 0) h (argL vs) []) w c' := (R.at f h vs).events H

/-! ## Part 6. Termination -/
/-- every execution from `c` ends -/
def Ends (M : Module) (c : Cfg) : Prop := Acc (fun c' c => ∃ e, Step M c e c') c
/-- a block step that ends in an ok state, backwards -/
def okS (M : Module) : A → A → Prop := fun b a => stepF M a b ∧ b.1.1.1 = none
theorem Path.trans {c w c'} (p : Path M c w c') : Relation.TransGen (fun c' c => ∃ e, Step M c e c') c' c := by
  induction p with
  | one s => exact .single ⟨_, s⟩
  | cons s _ i => exact i.tail ⟨_, s⟩
theorem ends_acc {c} (h : Ends M c) : ∀ a : A, a.1.1.1 = none → cfgOf M a = c → Acc (okS M) a := by
  replace h := h.transGen
  induction h with
  | intro c _ i =>
    rintro a o rfl
    refine .intro _ fun b ⟨s, o'⟩ => ?_
    obtain ⟨w, _, p | ⟨_, _, n⟩⟩ := stepF_path s
    · exact i _ p.trans b o' rfl
    · exact (n o').elim
/-- steps that end in an ok state pass through ok states only -/
theorem plus_ok {a b : A} (h : (plus (stepF M) : R) a b) (o : b.1.1.1 = none) : Relation.TransGen (okS M) b a := by
  obtain ⟨m, s, r⟩ := h
  change RTC (stepF M) m b at r
  have : m.1.1.1 = none ∧ ∀ x, stepF M x m → Relation.TransGen (okS M) b x := by
    clear s
    induction r with
    | refl => exact ⟨o, fun x s => .single ⟨s, o⟩⟩
    | @step c d e s _ i =>
      obtain ⟨o', i⟩ := i o
      have oc : c.1.1.1 = none := Classical.byContradiction fun n => n (((stepF_flt n).1 s).tag ▸ o')
      exact ⟨oc, fun x s' => (i _ s).tail ⟨s', oc⟩⟩
  exact this.2 a s
theorem ends_run {f t k} {l : Nat} {w : List Ev} : ∀ {rest pre : List Stmt} {h s} {a : A}, a.1.1.1 = none → a.1.2 = ⟨f, some l, k, w⟩ →
    blk M f l = some (pre ++ rest, t) → semL pre a (st h ⟨f, some l, k, w⟩ s) →
    (∀ b, sumB M (keys M) a b → b.1.1.1 = none → Ends M (cfgOf M b)) → Ends M (.run f rest t h s k)
  | [], pre, h, s, a, o, ea, hP, hL, i => by
    have fin : ∀ b, semB M [] t (st h ⟨f, some l, k, w⟩ s) b → b.1.1.1 = none → Ends M (cfgOf M b) := fun b g =>
      i b (sumB_block hP o ⟨by rw [ea], by rw [ea]⟩ (semB_split M _ _ _ _ _ _ hL g) _ (mem_keys hP))
    refine .intro _ fun c ⟨e, d⟩ => ?_
    cases d with
    | @to _ _ _ _ _ f' l' k' s' e => exact fin (st h ⟨f', l', k', w⟩ s') (.inl ⟨rfl, rfl, rfl, .inl ⟨f', l', k', e, rfl⟩⟩) rfl
    | panic e => exact .intro _ fun _ ⟨_, d⟩ => nomatch d
    | ub e => exact .intro _ fun _ ⟨_, d⟩ => nomatch d
    | @ext _ _ _ _ _ g vs d ty l' v n e hr =>
      exact fin (st h ⟨f, some l', k, w ++ [(g, vs, n)]⟩ (up s d v)) (.inl ⟨rfl, rfl, rfl, .inr ⟨g, vs, d, ty, l', v, n, e, hr, rfl, rfl⟩⟩) rfl
  | j :: rest, pre, h, s, a, o, ea, hP, hL, i => by
    refine .intro _ fun c ⟨e, d⟩ => ?_
    cases d with
    | stmt e => exact ends_run (pre := pre ++ [j]) o ea (by simpa using hP) (semL_snoc _ _ _ _ _ hL (.inl ⟨rfl, rfl, e, rfl⟩)) i
    | stmtUB e => exact .intro _ fun _ ⟨_, d⟩ => nomatch d
theorem acc_ends {a : A} (h : Acc (okS M) a) (o : a.1.1.1 = none) : Ends M (cfgOf M a) := by
  induction h with
  | intro a _ i =>
    have e0 : cfgOf M a = enter M a.1.2.f a.1.2.pc a.1.1.2 a.2 a.1.2.k := by unfold cfgOf; rw [o]
    rw [e0]
    cases p : a.1.2.pc with
    | none => exact .intro _ fun _ ⟨_, d⟩ => nomatch d
    | some l =>
      cases e : blk M a.1.2.f l with
      | none => simp only [enter, e]; exact .intro _ fun _ ⟨_, d⟩ => nomatch d
      | some b =>
        simp only [enter, e]
        have ea : a.1.2 = ⟨a.1.2.f, some l, a.1.2.k, a.1.2.w⟩ := by rw [← p]
        refine ends_run (pre := []) (a := a) (w := a.1.2.w) o ea e ?_ fun b s o' => i b ⟨⟨b, s, .inl rfl⟩, o'⟩ o'
        show a = _
        rw [← ea]; exact Calls.eta a o
/-- **Refinement preserves termination.** If every execution of a call ends in `M`, so it does in `M'`. -/
theorem RefinesAt.terminates {f h vs} (R : RefinesAt M' M (start f h vs))
    (H : Ends M (enter M f (some 0) h (argL vs) [])) : Ends M' (enter M' f (some 0) h (argL vs) []) := by
  obtain ⟨_, r, i, c, le⟩ := R
  have key : ∀ a : A, Acc (Relation.TransGen (okS M)) a → r a → Acc (okS M') a := by
    intro a h
    induction h with
    | intro a _ ih =>
      intro ra
      refine .intro _ fun b ⟨s, o⟩ => ih b (plus_ok (rel_le.1 le _ _ ⟨a, ⟨rfl, ra⟩, s⟩) o) ?_
      exact Classical.byContradiction fun n =>
        Eq.mp (congrFun (congrFun c a) b) ⟨b, ⟨a, ⟨rfl, ra⟩, s⟩, rfl, n⟩
  exact acc_ends (key (start f h vs) (ends_acc H (start f h vs) rfl rfl).transGen i) rfl
theorem Refines.terminates (R : Refines M' M) {f h vs}
    (H : Ends M (enter M f (some 0) h (argL vs) [])) : Ends M' (enter M' f (some 0) h (argL vs) []) :=
  (R.at f h vs).terminates H
/-- where every execution ends, some execution reaches an end -/
theorem Ends.final {c} (h : Ends M c) : ∀ {c0 w0}, Runs M c0 w0 c → ∃ w c', Final c' ∧ Runs M c0 w c' := by
  induction h with
  | intro c _ i =>
    intro c0 w0 r
    cases c with
    | run f ss t h s k => obtain ⟨e, c', d⟩ := progress M f ss t h s k; exact i c' ⟨e, d⟩ (.snoc r d)
    | done h s => exact ⟨_, .done h s, trivial, r⟩
    | panic => exact ⟨_, .panic, trivial, r⟩
    | ub => exact ⟨_, .ub, trivial, r⟩
/-- a silent step is the only possible one -/
theorem step_det {c c1 c2 e} (h : Step M c [] c1) (g : Step M c e c2) : e = [] ∧ c2 = c1 := by
  cases h <;> cases g <;> simp_all
theorem runs_split : ∀ {c0 w c}, Runs M c0 w c → w = [] → Final c → Ends M c0 ∧
    ∀ {w' c'}, Runs M c0 w' c' → Final c' → w' = [] ∧ c' = c := by
  have base : ∀ c, Final c → ∀ {e c'}, ¬ Step M c e c' := fun c t e c' d => by cases d <;> exact t
  -- a silent execution meets every other one
  have meet : ∀ {c0 w c}, Runs M c0 w c → w = [] → Final c → ∀ {w' c'}, Runs M c0 w' c' →
      w' = [] ∧ Runs M c' [] c := by
    intro c0 w c r ew t w' c' r'
    induction r' with
    | refl => exact ⟨rfl, ew ▸ r⟩
    | @snoc w1 c1 e c2 _ d i =>
      obtain ⟨rfl, r1⟩ := i
      -- the first step of `r1` is the step taken
      have : ∀ {a w b}, Runs M a w b → w = [] → a = b ∨ ∃ m, Step M a [] m ∧ Runs M m [] b := by
        intro a w b r
        induction r with
        | refl => exact fun _ => .inl rfl
        | @snoc w x e y r s i =>
          intro h
          obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.1 h
          rcases i rfl with rfl | ⟨m, s', r'⟩
          · exact .inr ⟨y, s, .refl _⟩
          · exact .inr ⟨m, s', .snoc r' s⟩
      rcases this r1 rfl with rfl | ⟨m, s, r2⟩
      · exact (base _ t d).elim
      · obtain ⟨rfl, rfl⟩ := step_det s d; exact ⟨rfl, r2⟩
  intro c0 w c r ew t
  refine ⟨?_, fun r' t' => ?_⟩
  · have : ∀ {a w}, Runs M a w c → w = [] → Ends M a := by
      intro a w r
      have back : ∀ {a w b}, Runs M a w b → w = [] → Ends M b → Ends M a := by
        intro a w b r
        induction r with
        | refl => exact fun _ h => h
        | snoc _ s i =>
          intro h g
          obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.1 h
          exact i rfl (.intro _ fun x ⟨e, s'⟩ => (step_det s s').2 ▸ g)
      exact fun h => back r h (.intro _ fun x ⟨e, s⟩ => (base _ t s).elim)
    exact this r ew
  · obtain ⟨rfl, q⟩ := meet r ew t r'
    refine ⟨rfl, ?_⟩
    have : ∀ {a w b}, Runs M a w b → Final a → b = a := by
      intro a w b r
      induction r with
      | refl => exact fun _ => rfl
      | snoc _ s i => intro t; have := i t; subst this; exact (base _ t s).elim
    exact (this q t').symm
/-- **Same results.** For calls that end without external events, refinement is equivalence: `M'` ends in
    `c` exactly when `M` does. -/
theorem RefinesAt.halts_iff {f h vs c} (R : RefinesAt M' M (start f h vs)) (t : Final c) :
    Runs M' (enter M' f (some 0) h (argL vs) []) [] c ↔ Runs M (enter M f (some 0) h (argL vs) []) [] c := by
  refine ⟨R.exec t, fun H => ?_⟩
  obtain ⟨e, det⟩ := runs_split H rfl t
  obtain ⟨w, c', t', r⟩ := (R.terminates e).final (.refl _)
  obtain ⟨rfl, rfl⟩ := det (R.exec t' r) t'
  exact r
theorem Refines.halts_iff (R : Refines M' M) {f h vs c} (t : Final c) :
    Runs M' (enter M' f (some 0) h (argL vs) []) [] c ↔ Runs M (enter M f (some 0) h (argL vs) []) [] c :=
  (R.at f h vs).halts_iff t

#print axioms Refines.trans
#print axioms RefinesAt.trans
#print axioms RefinesAt.sound
#print axioms RefinesAt.exec
#print axioms RefinesAt.terminates
#print axioms RefinesAt.halts_iff
#print axioms Refines.sound
#print axioms Refines.infinite
#print axioms star_runs
#print axioms Refines.exec
#print axioms Refines.events
#print axioms Refines.terminates
#print axioms Refines.halts_iff
end MIR.Calls
