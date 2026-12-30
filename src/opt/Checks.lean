-- SPDX-License-Identifier: Apache-2.0
/-
  Removing run-time checks that verification shows can't fail.

  A compiler can't do this by itself, because the reason lies in the specification: a loop invariant, or a
  precondition that every caller meets.  Here the verification conditions are the invariant of the
  refinement (`RefinesAt` in Refine.lean).

    drop D M      the checks (`assert`) selected by `D` become plain jumps
    harden D M    the same checks, but failing is undefined behaviour instead of a panic

  Main results
    drop_refines     if the hardened module meets its verification conditions, then, from every call that meets
                     its precondition, the module without the checks refines the original
    harden_refines   ... and the original refines the hardened module, so that nothing has to be verified twice
    drop_safe        a function that is proved never to panic needs no further proof: all its checks can go
    drop_same        together, for calls without external events: the same results, panics included
    dropOpt_refines  dropping first, then merging and pruning blocks (Optimize.lean)

  `D` may name any set of checks.  Only checks on a flag that the same block computes as a Boolean
  (`flagB`) are touched; rustc's checks for overflow, division by zero and array bounds are of this form.
-/
import Optimize
open FailKAT
namespace MIR.Calls
open MIR
set_option linter.unusedVariables false
set_option linter.deprecated false
variable {M : Module} {S : Spec}

/-! ## Part 1. Changing blocks under an invariant -/
/-- change every block; labels, names and numbers of arguments stay -/
def mapB (φ : String → Nat → Block → Block) (M : Module) : Module :=
  M.map fun p => (p.1, ⟨p.2.nargs, p.2.body.mapIdx (φ p.1)⟩)
theorem lookup_mapB (φ f) : ∀ M : Module, (mapB φ M).lookup f = (M.lookup f).map fun fn => ⟨fn.nargs, fn.body.mapIdx (φ f)⟩
  | [] => rfl
  | (n, fn) :: M => by
    have i := lookup_mapB φ f M
    unfold mapB at i ⊢
    simp only [List.map, List.lookup]
    cases e : f == n
    · exact i
    · rw [eq_of_beq e]; rfl
theorem sig_mapB (φ M) : SameSig (mapB φ M) M := fun f => by rw [lookup_mapB]; cases M.lookup f <;> rfl
theorem blk_mapB (φ M f l) : blk (mapB φ M) f l = (blk M f l).map (φ f l) := by
  unfold blk; rw [lookup_mapB]; cases M.lookup f with
  | none => rfl
  | some fn => simp only [Option.map_some, Option.bind_some, List.getElem?_mapIdx]

/-- block `b'` does nothing that `b` doesn't, wherever the annotation of `N` holds at this label.  The rest
    `h2` of the memory, the call stack and the events are arbitrary. -/
def Below (N : Module) (S : Spec) (f : String) (l : Nat) (b' b : Block) : Prop :=
  ∀ (x : S.Inst), x.1 = f → ∀ {h1 h2 h : Heap Val} {s w k m}, Join h1 h2 h → S.J x l h1 s w →
    semB N b'.1 b'.2 (st h ⟨f, some l, k, w⟩ s) m → semB N b.1 b.2 (st h ⟨f, some l, k, w⟩ s) m
/-- **Changing blocks under the verification conditions.**  `N` meets its conditions; `M'` and `M` differ
    from it block by block.  If each new block does only what the blocks of `N` and `M` do, wherever the
    annotation of `N` holds, then `M'` refines `M` from every call that meets its precondition. -/
theorem under_refines {N M' : Module} (vc : VC N S) (g' : SameSig M' N) (g : SameSig M N)
    (H : ∀ f l b', blk M' f l = some b' → ∃ bn b, blk N f l = some bn ∧ blk M f l = some b ∧ Below N S f l b' bn ∧ Below N S f l b' b)
    (Hn : ∀ f l, blk M' f l = none → blk N f l = none)
    (x0 : S.Inst) {fn vs h1 H0 h} (lk : N.lookup x0.1 = some fn) (len : vs.length = fn.nargs) (pre : S.pre x0 vs h1 [])
    (j : Join h1 H0 h) : RefinesAt M' M (start x0.1 h vs) := by
  have key : ∀ {a b : A}, a.1.1.1 = none → Inv N S x0 H0 a → stepF M' a b → stepF N a b ∧ stepF M a b := by
    intro a b o I st0
    obtain ⟨l, m, p, f, q⟩ := stepF_ok o st0
    obtain ⟨_, I⟩ := I
    rw [p] at I
    obtain ⟨x, xf, ⟨fx, lx⟩, k1, hr, jj, hJ, _⟩ := I
    rcases q with ⟨b', e, sb⟩ | ⟨e, _⟩
    · obtain ⟨bn, b0, en, eb, B1, B2⟩ := H _ _ _ e
      have ea : a = st a.1.1.2 ⟨a.1.2.f, some l, a.1.2.k, a.1.2.w⟩ a.2 := by
        rw [← p]; exact Calls.eta a o
      rw [g'.semB_eq] at sb
      rw [ea] at sb
      have s1 := B1 x xf jj hJ sb
      have s2 := B2 x xf jj hJ sb
      rw [← ea] at s1 s2
      exact ⟨stepF_block o p en s1 f, stepF_block o p eb (by rw [g.semB_eq]; exact s2) f⟩
    · exfalso
      have := vc.block x fx l k1 a.2 a.1.2.w lx hJ
      have n := Hn _ _ e
      unfold blk at n; rw [← xf, lx] at n
      have n : fx.body[l]? = none := n
      rw [n] at this; exact this
  refine ⟨fun f => (g' f).trans (g f).symm, fun a => a.1.1.1 = none → Inv N S x0 H0 a, fun _ => ?_, ?_, ?_⟩
  · exact ⟨rfl, x0, rfl, ⟨fn, lk⟩, h1, H0, j, vc.entry x0 fn vs h1 [] lk len pre, rfl, rfl⟩
  · refine rel_ext fun a b => ⟨?_, fun h => h.elim⟩
    rintro ⟨_, ⟨_, ⟨rfl, r⟩, s⟩, rfl, n⟩
    refine n fun ob => ?_
    by_cases o : a.1.1.1 = none
    · have T := triple_use (inv_stepF vc (x0 := x0) (H0 := H0)) (r o) (rel_le.1 (le_star (stepF N)) _ _ (key o (r o) s).1)
      exact T.resolve_right fun q => by rw [q.1] at ob; cases ob
    · exact (o (((stepF_flt o).1 s).tag ▸ ob)).elim
  · refine le_trans (rel_le.2 fun a b ⟨_, ⟨rfl, r⟩, s⟩ => ?_) (le_g (one_le_star _) (stepF M))
    by_cases o : a.1.1.1 = none
    · exact (key o (r o) s).2
    · exact (stepF_flt o).2 ((stepF_flt o).1 s)

/-! ## Part 2. Flags that are certainly Boolean -/
/-- what is known of a local: `false`, it holds a Boolean; `true`, it holds a pair with a Boolean second part -/
abbrev Kinds := List (Nat × Bool)
def isB (E : Kinds) : Opnd → Bool
  | .copy x => E.contains (x, false)
  | .fld x true => E.contains (x, true)
  | .const (.bool _) => true
  | _ => false
def kindR (E : Kinds) : Rv → Option Bool
  | .use o => if isB E o then some false else none
  | .bin op _ a b =>
    match op with
    | .eq | .ne | .lt | .le | .gt | .ge => some false
    | .and | .or | .xor => if isB E a || isB E b then some false else none
    | _ => none
  | .ovf .. => some true
  | .not _ => some false
  | _ => none
def kindS (E : Kinds) : Stmt → Kinds
  | .set x r => (match kindR E r with | some k => [(x, k)] | none => []) ++ E.filter fun p => p.1 ≠ x
  | .dead x => E.filter fun p => p.1 ≠ x
  | .store .. => E
/-- after the statements, `o` certainly holds a Boolean -/
def flagB (E : Kinds) : List Stmt → Opnd → Bool
  | [], o => isB E o
  | i :: ss, o => flagB (kindS E i) ss o
def HasK (s : Loc') (x : Nat) (k : Bool) : Prop := if k then ∃ v b, s x = .pair v (.bool b) else ∃ b, s x = .bool b
def KOK (E : Kinds) (s : Loc') : Prop := ∀ x k, (x, k) ∈ E → HasK s x k
theorem isB_ok {E s o v} (K : KOK E s) (h : isB E o = true) (e : evO s o = some v) : ∃ b, v = .bool b := by
  unfold isB at h
  split at h
  · obtain ⟨b, q⟩ : ∃ b, s _ = .bool b := K _ false (by simpa using h)
    simp only [evO, q] at e; exact ⟨b, (Option.some.inj e).symm⟩
  · obtain ⟨u, b, q⟩ : ∃ u b, s _ = .pair u (.bool b) := K _ true (by simpa using h)
    simp only [evO, q] at e; exact ⟨b, (Option.some.inj e).symm⟩
  · exact ⟨_, (Option.some.inj e).symm⟩
  · cases h
theorem kindR_ok {E h s r v k} (K : KOK E s) (e : kindR E r = some k) (ev : evR h s r = some v) :
    if k then ∃ u b, v = .pair u (.bool b) else ∃ b, v = .bool b := by
  cases r with
  | use o =>
    simp only [kindR] at e; split at e
    · cases e; exact isB_ok K (by assumption) ev
    · cases e
  | not o =>
    cases e; simp only [evR] at ev
    split at ev
    · exact ⟨_, (Option.some.inj ev).symm⟩
    · cases ev
  | ovf op t a b =>
    cases e
    simp only [evR, Option.bind_eq_some_iff] at ev
    obtain ⟨u, _, u', _, ev⟩ := ev
    unfold evOvf at ev; split at ev
    · simp only [Option.map_eq_some_iff] at ev
      obtain ⟨_, _, ev⟩ := ev; exact ⟨_, _, ev.symm⟩
    · cases ev
  | bin op t a b =>
    simp only [evR, Option.bind_eq_some_iff] at ev
    obtain ⟨u, eu, u', eu', ev⟩ := ev
    have cmp : (op = .eq ∨ op = .ne ∨ op = .lt ∨ op = .le ∨ op = .gt ∨ op = .ge) → ∃ b, v = .bool b := by
      intro c
      unfold evBin at ev
      rcases c with rfl | rfl | rfl | rfl | rfl | rfl <;> split at ev <;> cases ev <;> exact ⟨_, rfl⟩
    have lg : (op = .and ∨ op = .or ∨ op = .xor) → (isB E a || isB E b) = true → ∃ b, v = .bool b := by
      intro c i
      rw [Bool.or_eq_true] at i
      unfold evBin at ev
      rcases i with i | i
      · obtain ⟨b, rfl⟩ := isB_ok K i eu
        rcases c with rfl | rfl | rfl <;> split at ev <;> cases ev <;> first | exact ⟨_, rfl⟩ | simp_all
      · obtain ⟨b, rfl⟩ := isB_ok K i eu'
        rcases c with rfl | rfl | rfl <;> split at ev <;> cases ev <;> first | exact ⟨_, rfl⟩ | simp_all
    cases op <;> simp only [kindR] at e <;> first
      | (cases e; exact cmp (by simp))
      | (split at e <;> cases e; exact lg (by simp) (by assumption))
      | cases e
  | _ => cases e
theorem kindS_ok {E i h s h' s'} (K : KOK E s) (e : stepS i h s = some (h', s')) : KOK (kindS E i) s' := by
  have flt : ∀ {x v}, KOK (E.filter fun p => p.1 ≠ x) (up s x v) := by
    intro x v y k m
    obtain ⟨m, n⟩ := List.mem_filter.1 m
    have n : y ≠ x := by simpa using n
    have := K y k m
    unfold HasK at this ⊢; unfold up; rw [if_neg n]; exact this
  cases i with
  | dead x => cases e; exact flt
  | store p o =>
    simp only [stepS] at e; split at e
    · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at e
      obtain ⟨_, _, _, _, e⟩ := e; cases e; exact K
    · cases e
  | set x r =>
    simp only [stepS, Option.map_eq_some_iff] at e
    obtain ⟨v, ev, e⟩ := e; cases e
    intro y k m
    unfold kindS at m
    rcases List.mem_append.1 m with m | m
    · split at m
      · rename_i k' ek
        cases List.mem_singleton.1 m
        have := kindR_ok K ek ev
        unfold HasK; simp only [up, if_true]; exact this
      · cases m
    · exact flt y k m

/-! ## Part 3. The checks -/
/-- does `D` select the check at the end of this block?  Then: flag, expected value, continuation. -/
def pickC (D : String → Nat → Bool) (f : String) (l : Nat) (b : Block) : Option (Opnd × Bool × Nat) :=
  match b.2 with
  | .assert o e n => if D f l && flagB [] b.1 o then some (o, e, n) else none
  | _ => none
/-- a check whose failure is undefined behaviour: `switch` without a case for the other value -/
def must (o : Opnd) (e : Bool) (n : Nat) : Term := .switch o [(if e then 1 else 0, n)] none
/-- leave out the checks selected by `D` -/
def drop (D : String → Nat → Bool) : Module → Module :=
  mapB fun f l b => match pickC D f l b with | some (_, _, n) => (b.1, .goto n) | none => b
/-- let the checks selected by `D` be undefined behaviour when they fail -/
def harden (D : String → Nat → Bool) : Module → Module :=
  mapB fun f l b => match pickC D f l b with | some (o, e, n) => (b.1, must o e n) | none => b
theorem pickC_some {D f l b o e n} (h : pickC D f l b = some (o, e, n)) :
    b.2 = .assert o e n ∧ flagB [] b.1 o = true := by
  unfold pickC at h
  split at h
  · rename_i q
    split at h
    · rename_i c; cases h; rw [Bool.and_eq_true] at c; exact ⟨q, c.2⟩
    · cases h
  · cases h

theorem semT_congr {t t' : Term} {a m : A} (e : next M a.1.2.f a.2 a.1.2.k t = next M a.1.2.f a.2 a.1.2.k t')
    (h : semT M t a m) : semT M t' a m := by
  unfold semT act at h ⊢; simp only [← e]; exact h
/-- three ways to go on when the flag has the expected value -/
theorem next_must {N : Module} {o e n} (f s k) (ev : evO s o = some (.bool e)) : next N f s k (must o e n) = next N f s k (.goto n) := by
  unfold next must; simp only [stepM, stepT, ev]
  cases e <;> simp [toInt, pick]
theorem next_assert {N : Module} {o e n} (f s k) (ev : evO s o = some (.bool e)) : next N f s k (.assert o e n) = next N f s k (.goto n) := by
  unfold next; simp only [stepM, stepT, ev]; simp
/-- **The heart.**  Where the hardened block has no undefined behaviour, its flag has the expected value, also
    in a larger memory; so the terminator can be replaced by any other that does the same for this value. -/
theorem check_same {N : Module} {x : S.Inst} {o : Opnd} {e : Bool} {n : Nat} {t t' : Term}
    (H0 : ∀ f s k, evO s o = some (.bool e) → next N f s k t = next N f s k t') : ∀ {ss : List Stmt} {E : Kinds}
    {h1 h2 h : Heap Val} {s : Loc'} {w c} {m : A}, KOK E s → flagB E ss o = true → Join h1 h2 h →
    wpB N S x ss (must o e n) h1 s w → semB N ss t (st h c s) m → semB N ss t' (st h c s) m
  | [], E, h1, h2, h, s, w, c, m, K, F, j, W, H => by
    refine semT_congr (H0 _ _ _ ?_) H
    show evO s o = _
    unfold wpB must at W
    simp only [stepM, stepT] at W
    cases eo : evO s o with
    | none => rw [eo] at W; exact W.elim
    | some v =>
      obtain ⟨b, rfl⟩ := isB_ok K F eo
      rw [eo] at W
      cases b <;> cases e <;> simp [toInt, pick] at W ⊢
  | i :: ss, E, h1, h2, h, s, w, c, m, K, F, j, W, ⟨a, H, H'⟩ => by
    unfold wpB at W
    cases e1 : stepS i h1 s with
    | none => rw [e1] at W; exact W.elim
    | some p =>
      obtain ⟨h1', s'⟩ := p
      rw [e1] at W
      obtain ⟨h', j', e'⟩ := stepS_frame j e1
      refine ⟨a, H, ?_⟩
      rcases act_ok H rfl with ⟨o', q, qc⟩ | ⟨q, _⟩ | ⟨q, _⟩
      · have q : stepS i h s = some (a.1.1.2, a.2) := q
        rw [e'] at q
        have qa : a = st h' c s' := by
          rw [Calls.eta a o']; cases q; rw [show a.1.2 = c from qc]; rfl
        subst qa
        exact check_same H0 (kindS_ok K e') F j' W H'
      · have q : stepS i h s = none := q
        rw [e'] at q; cases q
      · exact q.elim

theorem kok_nil (s) : KOK [] s := fun _ _ m => nomatch m
theorem vc_blk {N : Module} (vc : VC N S) {x : S.Inst} {l h s w b} (e : blk N x.1 l = some b) (hJ : S.J x l h s w) :
    wpB N S x b.1 b.2 h s w := by
  unfold blk at e
  cases lk : N.lookup x.1 with
  | none => rw [lk] at e; cases e
  | some fn =>
    rw [lk] at e
    have := vc.block x fn l h s w lk hJ
    have e : fn.body[l]? = some b := e
    rw [e] at this; exact this
section main
variable {D : String → Nat → Bool}
theorem sig_drop : SameSig (drop D M) M := sig_mapB _ _
theorem sig_harden : SameSig (harden D M) M := sig_mapB _ _
theorem harden_lookup {f fn} (lk : M.lookup f = some fn) : ∃ fn', (harden D M).lookup f = some fn' ∧ fn'.nargs = fn.nargs := by
  unfold harden; rw [lookup_mapB, lk]; exact ⟨_, rfl, rfl⟩
/-- the three versions of a block, where the hardened module meets its conditions -/
theorem blocks (vc : VC (harden D M) S) {f l b} (e : blk M f l = some b) : ∃ bn bd, blk (harden D M) f l = some bn ∧
    blk (drop D M) f l = some bd ∧ Below (harden D M) S f l bd bn ∧ Below (harden D M) S f l bd b := by
  have eh : blk (harden D M) f l = _ := blk_mapB _ M f l
  have ed : blk (drop D M) f l = _ := blk_mapB _ M f l
  rw [e] at eh ed
  simp only [Option.map_some] at eh ed
  cases p : pickC D f l b with
  | none =>
    rw [p] at eh ed
    exact ⟨_, _, eh, ed, fun _ _ _ _ _ _ _ _ _ _ _ h => h, fun _ _ _ _ _ _ _ _ _ _ _ h => h⟩
  | some q =>
    obtain ⟨o, ex, n⟩ := q
    rw [p] at eh ed
    obtain ⟨ssb, tb⟩ := b
    obtain ⟨rfl, F⟩ := pickC_some p
    refine ⟨_, _, eh, ed, ?_, ?_⟩
    · rintro x rfl h1 h2 h s w k m j hJ H
      exact check_same (fun f s k ev => (next_must f s k ev).symm) (kok_nil s) F j (vc_blk vc eh hJ) H
    · rintro x rfl h1 h2 h s w k m j hJ H
      exact check_same (fun f s k ev => (next_assert f s k ev).symm) (kok_nil s) F j (vc_blk vc eh hJ) H
variable (D) in
/-- **Checks that can't fail can go.**  If the hardened module meets its verification conditions, then from
    every call that meets its precondition, in any larger memory, the module without the checks refines
    the original. -/
theorem drop_refines (vc : VC (harden D M) S) (x0 : S.Inst) {fn vs h1 H0 h} (lk : M.lookup x0.1 = some fn)
    (len : vs.length = fn.nargs) (pre : S.pre x0 vs h1 []) (j : Join h1 H0 h) :
    RefinesAt (drop D M) M (start x0.1 h vs) := by
  obtain ⟨fn', lk', na⟩ := harden_lookup (D := D) lk
  refine under_refines vc (fun f => (sig_drop f).trans (sig_harden f).symm) (fun f => (sig_harden f).symm)
    (fun f l b' e => ?_) (fun f l e => ?_) x0 lk' (len.trans na.symm) pre j
  · cases eb : blk M f l with
    | none => unfold drop at e; rw [blk_mapB, eb] at e; cases e
    | some b =>
      obtain ⟨bn, bd, e1, e2, B1, B2⟩ := blocks vc eb
      rw [e] at e2; cases e2
      exact ⟨bn, b, e1, rfl, B1, B2⟩
  · unfold drop at e; unfold harden; rw [blk_mapB] at e ⊢
    cases eb : blk M f l with
    | none => rfl
    | some b => rw [eb] at e; cases e
variable (D) in
/-- **The original refines the hardened module**, so what is verified of the hardened one holds of the original. -/
theorem harden_refines (vc : VC (harden D M) S) (x0 : S.Inst) {fn vs h1 H0 h} (lk : M.lookup x0.1 = some fn)
    (len : vs.length = fn.nargs) (pre : S.pre x0 vs h1 []) (j : Join h1 H0 h) :
    RefinesAt M (harden D M) (start x0.1 h vs) := by
  obtain ⟨fn', lk', na⟩ := harden_lookup (D := D) lk
  refine under_refines vc (fun f => (sig_harden f).symm) (fun _ => rfl) (fun f l b e => ?_) (fun f l e => ?_) x0 lk' (len.trans na.symm) pre j
  · have eh : blk (harden D M) f l = _ := blk_mapB _ M f l
    rw [e] at eh
    refine ⟨_, _, eh, eh, ?_⟩
    rw [and_self]
    dsimp only at eh ⊢
    cases p : pickC D f l b with
    | none => exact fun _ _ _ _ _ _ _ _ _ _ _ h => h
    | some q =>
      obtain ⟨o, ex, n⟩ := q
      simp only [Option.map_some, p] at eh
      obtain ⟨ssb, tb⟩ := b
      obtain ⟨rfl, F⟩ := pickC_some p
      rintro x rfl h1 h2 h s w k m j hJ H
      exact check_same (fun f s k ev => (next_assert f s k ev).trans (next_must f s k ev).symm) (kok_nil s) F j (vc_blk vc eh hJ) H
  · unfold harden; rw [blk_mapB, e]; rfl

/-! ## Part 4. Functions that never panic -/
theorem wpB_sig {M' : Module} (h : SameSig M' M) (x : S.Inst) : ∀ ss t hp s w, wpB M' S x ss t hp s w = wpB M S x ss t hp s w
  | [], t, hp, s, w => by unfold wpB; rw [h.stepM_eq]
  | i :: ss, t, hp, s, w => by
    unfold wpB; cases stepS i hp s with
    | none => rfl
    | some p => exact wpB_sig h x ss t _ _ w
theorem wpB_must {x : S.Inst} (np : ¬ S.mp x) {o e n} : ∀ ss hp s w, wpB M S x ss (.assert o e n) hp s w → wpB M S x ss (must o e n) hp s w
  | [], hp, s, w, W => by
    unfold wpB at W ⊢; unfold must
    simp only [stepM, stepT] at W ⊢
    cases eo : evO s o with
    | none => rw [eo] at W; exact W
    | some v =>
      rw [eo] at W
      cases v <;> try exact W.elim
      rename_i b
      cases b <;> cases e <;> simp [toInt, pick] at W ⊢ <;> first | exact W | exact np W
  | i :: ss, hp, s, w, W => by
    unfold wpB at W ⊢
    cases e1 : stepS i hp s with
    | none => rw [e1] at W; exact W
    | some p => rw [e1] at W; exact wpB_must np ss _ _ w W
/-- the specification for those auxiliary values only with which a function can be called at all -/
def _root_.MIR.Calls.Spec.met (S : Spec) : Spec where
  G f := { γ : S.G f // ∃ vs h w, S.pre ⟨f, γ⟩ vs h w }
  pre x := S.pre ⟨x.1, x.2.1⟩
  post x := S.post ⟨x.1, x.2.1⟩
  mp x := S.mp ⟨x.1, x.2.1⟩
  J x := S.J ⟨x.1, x.2.1⟩
theorem wpB_met (x : S.met.Inst) : ∀ ss t hp s w, wpB M S ⟨x.1, x.2.1⟩ ss t hp s w → wpB M S.met x ss t hp s w
  | [], t, hp, s, w, W => by
    unfold wpB at W ⊢
    split at W <;> rename_i e <;> (try simp only [e]) <;> try exact W
    obtain ⟨γ, m, h1, h2, j, p, k⟩ := W
    exact ⟨⟨γ, _, _, _, p⟩, m, h1, h2, j, p, k⟩
  | i :: ss, t, hp, s, w, W => by
    unfold wpB at W ⊢
    split at W <;> rename_i e <;> (try simp only [e])
    · exact wpB_met x ss t _ _ w W
    · exact W
theorem VC.met (vc : VC M S) : VC M S.met where
  entry x fn vs h w lk len pre := vc.entry ⟨x.1, x.2.1⟩ fn vs h w lk len pre
  block x fn l h s w lk hJ := by
    have W := vc.block ⟨x.1, x.2.1⟩ fn l h s w lk hJ
    split at W <;> rename_i e <;> (try simp only [e])
    · exact wpB_met x _ _ _ _ _ W
    · exact W
/-- Where `D` selects checks only in functions whose specification allows no panic, the conditions of the
    original give those of the hardened module. -/
theorem harden_vc (vc : VC M S) (np : ∀ (x : S.Inst) l, D x.1 l = true → ¬ S.mp x) : VC (harden D M) S where
  entry x fn vs h w lk len pre := by
    unfold harden at lk; rw [lookup_mapB] at lk
    cases e : M.lookup x.1 with
    | none => rw [e] at lk; cases lk
    | some fn0 => rw [e] at lk; cases lk; exact vc.entry x fn0 vs h w e len pre
  block x fn l h s w lk hJ := by
    unfold harden at lk; rw [lookup_mapB] at lk
    cases e : M.lookup x.1 with
    | none => rw [e] at lk; cases lk
    | some fn0 =>
      rw [e] at lk; cases lk
      have W := vc.block x fn0 l h s w e hJ
      simp only [List.getElem?_mapIdx]
      cases eb : fn0.body[l]? with
      | none => rw [eb] at W; exact W
      | some b =>
        rw [eb] at W
        simp only [Option.map_some]
        rw [wpB_sig sig_harden]
        cases p : pickC D x.1 l b with
        | none => exact W
        | some q =>
          obtain ⟨o, ex, n⟩ := q
          obtain ⟨ssb, tb⟩ := b
          have d : D x.1 l = true := by
            unfold pickC at p; split at p
            · split at p
              · rename_i c; rw [Bool.and_eq_true] at c; exact c.1
              · cases p
            · cases p
          obtain ⟨rfl, _⟩ := pickC_some p
          exact wpB_must (np x l d) ssb h s w W

variable (D) in
/-- **No further proof for functions that never panic**: all their checks can go, by the conditions already
    proved for the original. -/
theorem drop_safe (vc : VC M S) (np : ∀ (x : S.Inst) l, D x.1 l = true → (∃ vs h w, S.pre x vs h w) → ¬ S.mp x)
    (x0 : S.Inst) {fn vs h1 H0 h} (lk : M.lookup x0.1 = some fn) (len : vs.length = fn.nargs) (pre : S.pre x0 vs h1 []) (j : Join h1 H0 h) :
    RefinesAt (drop D M) M (start x0.1 h vs) :=
  drop_refines (S := S.met) D (harden_vc vc.met fun x l d => np ⟨x.1, x.2.1⟩ l d x.2.2) ⟨x0.1, x0.2, _, _, _, pre⟩ lk len pre j

/-! ## Part 5. What follows for executions -/
variable (D) in
/-- leave out the checks, then merge and prune blocks -/
def dropOpt (M : Module) : Module := optimize (drop D M)
variable (D) in
theorem dropOpt_refines (vc : VC (harden D M) S) (x0 : S.Inst) {fn vs h1 H0 h} (lk : M.lookup x0.1 = some fn)
    (len : vs.length = fn.nargs) (pre : S.pre x0 vs h1 []) (j : Join h1 H0 h) :
    RefinesAt (dropOpt D M) M (start x0.1 h vs) :=
  ((optimize_refines _).at _ _ _).trans (drop_refines D vc x0 lk len pre j)
variable (D) in
/-- **What was verified holds without the checks.** -/
theorem dropOpt_sound (vc : VC (harden D M) S) (x0 : S.Inst) {fn vs h1 H0 h} (lk : M.lookup x0.1 = some fn)
    (len : vs.length = fn.nargs) (pre : S.pre x0 vs h1 []) (j : Join h1 H0 h)
    {w c} (H : Runs (dropOpt D M) (enter (dropOpt D M) x0.1 (some 0) h (argL vs) []) w c) : Good S x0 H0 w c := by
  obtain ⟨fn', lk', na⟩ := harden_lookup (D := D) lk
  exact ((dropOpt_refines D vc x0 lk len pre j).trans (harden_refines D vc x0 lk len pre j)).sound vc x0 lk' (len.trans na.symm) pre j H
variable (D) in
/-- **Nothing else changes**: from a call that meets the precondition, and without external events, the module
    without the checks ends in `c` (a result with its memory, or a panic from a check that stays) exactly
    when the original does. -/
theorem drop_same (vc : VC (harden D M) S) (x0 : S.Inst) {fn vs h1 H0 h} (lk : M.lookup x0.1 = some fn)
    (len : vs.length = fn.nargs) (pre : S.pre x0 vs h1 []) (j : Join h1 H0 h) {c} (t : Final c) :
    Runs (dropOpt D M) (enter (dropOpt D M) x0.1 (some 0) h (argL vs) []) [] c ↔ Runs M (enter M x0.1 (some 0) h (argL vs) []) [] c :=
  (dropOpt_refines D vc x0 lk len pre j).halts_iff t
end main

/-- the number of checks left in a module -/
def checks (M : Module) : Nat := (M.map fun p => (p.2.body.filter fun b => match b.2 with | .assert .. => true | _ => false).length).sum

#print axioms under_refines
#print axioms drop_refines
#print axioms harden_refines
#print axioms harden_vc
#print axioms drop_safe
#print axioms dropOpt_sound
#print axioms drop_same
end MIR.Calls
