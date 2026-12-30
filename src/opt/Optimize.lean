-- SPDX-License-Identifier: Apache-2.0
/-
  Two optimizations of Core MIR modules, proved to be refinements (Refine.lean).

    merge M f l   block l of f ends in `goto m`: append block m to it (block m stays, for other jumps)
    prune M       blocks that no path from the start of their function reaches become `unreachable`
    optimize M    all merges, last blocks first, then prune

  Main results: merge_refines, prune_refines, optimize_refines, and what follows from them for every
  module: optimize_sound, optimize_halts.
-/
import Refine
open FailKAT
namespace MIR.Calls
open MIR
set_option linter.unusedVariables false
variable {M M' : Module}

/-! ## Part 1. Blocks under a change of the module and of the counter -/
/-- the same functions with the same numbers of arguments, so calls behave the same -/
def SameSig (M' M : Module) : Prop := ∀ f, (M'.lookup f).map Fn.nargs = (M.lookup f).map Fn.nargs
theorem SameSig.stepM_eq (h : SameSig M' M) (s t) : stepM M' s t = stepM M s t := by
  cases t with
  | call g as d ty l =>
    have := h g
    simp only [stepM]
    cases e : M.lookup g <;> cases e' : M'.lookup g <;> rw [e, e'] at this
    · cases this
    · cases this
    · simp only [Option.map_some, Option.some.injEq] at this; simp only [this]
  | _ => rfl
theorem SameSig.next_eq (h : SameSig M' M) (f s k t) : next M' f s k t = next M f s k t := by
  unfold next; rw [h.stepM_eq]
theorem SameSig.semB_eq (h : SameSig M' M) : ∀ ss t, semB M' ss t = semB M ss t
  | [], t => by show semT M' t = semT M t; unfold semT; simp only [h.next_eq]
  | i :: ss, t => by show semS i * semB M' ss t = _; rw [h.semB_eq ss t]; rfl

/-- the state `a` with another program counter -/
def atPc (a : A) (l : Option Nat) : A := ((a.1.1, ⟨a.1.2.f, l, a.1.2.k, a.1.2.w⟩), a.2)
/-- **A block doesn't read the counter, and sets it unless it faults.** -/
theorem semB_atPc : ∀ {ss t} {a b : A} (l), a.1.1.1 = none → semB M ss t a b →
    ∃ m, semB M ss t (atPc a l) m ∧ forget m b
  | [], t, a, b, l, o, h => by
    have h : semT M t a b := h
    show ∃ m, semT M t (atPc a l) m ∧ _
    unfold semT at h ⊢
    rcases act_ok h o with ⟨o', eh, r⟩ | ⟨e, eb⟩ | ⟨e, eb⟩
    · exact ⟨b, .inl ⟨o, o', eh, r⟩, .inl rfl⟩
    · exact ⟨bad (atPc a l), .inr (.inl ⟨o, e, rfl⟩), .inr ⟨nofun, by rw [eb]; rfl, by rw [eb]; rfl, by rw [eb]; rfl, by rw [eb]; rfl, by rw [eb]; rfl⟩⟩
    · exact ⟨_, .inr (.inr (.inl ⟨o, e, rfl⟩)), .inr ⟨nofun, by rw [eb]; rfl, by rw [eb]; rfl, by rw [eb]; rfl, by rw [eb]; rfl, by rw [eb]; rfl⟩⟩
  | i :: ss, t, a, b, l, o, ⟨m, h, h'⟩ => by
    rcases act_ok h o with ⟨o', e, c⟩ | ⟨e, em⟩ | ⟨e, _⟩
    · obtain ⟨m', g, g'⟩ := semB_atPc l o' h'
      refine ⟨m', ⟨atPc m l, .inl ⟨o, o', e, ?_⟩, g⟩, g'⟩
      show (⟨m.1.2.f, l, m.1.2.k, m.1.2.w⟩ : Ctl) = _
      rw [c]; rfl
    · have n : m.1.1.1 ≠ none := by rw [em]; nofun
      have eb := (semB_flt n).1 h'
      subst eb
      have n' : (bad (atPc a l)).1.1.1 ≠ none := nofun
      refine ⟨_, ⟨bad (atPc a l), .inr (.inl ⟨o, e, rfl⟩), (semB_flt n').2 rfl⟩, .inr ⟨nofun, ?_, ?_, ?_, ?_, ?_⟩⟩ <;>
        rw [em] <;> rfl
    · exact e.elim
/-- straight-line code, then the rest of a block -/
theorem semB_unsplit : ∀ {ss r t} {a b : A}, semB M (ss ++ r) t a b → ∃ m, semL ss a m ∧ semB M r t m b
  | [], r, t, a, b, h => ⟨a, rfl, h⟩
  | i :: ss, r, t, a, b, ⟨n, h, h'⟩ => let ⟨m, g, g'⟩ := semB_unsplit h'; ⟨m, ⟨n, h, g⟩, g'⟩
theorem semL_flt : ∀ {ss} {a m : A}, a.1.1.1 ≠ none → semL ss a m → m = a
  | [], a, m, n, h => by have h : a = m := h; exact h.symm
  | i :: ss, a, m, n, ⟨x, h, h'⟩ => by
    have : x = a := by
      rcases h with ⟨o, _⟩ | ⟨o, _⟩ | ⟨o, _⟩ | ⟨_, e⟩
      · exact (n o).elim
      · exact (n o).elim
      · exact (n o).elim
      · exact e
    subst this; exact semL_flt n h'
/-- straight-line code keeps the control state, unless it faults -/
theorem semL_ctl : ∀ {ss} {a m : A}, a.1.1.1 = none → semL ss a m → m.1.1.1 = none → m.1.2 = a.1.2
  | [], a, m, o, h, _ => by have h : a = m := h; rw [h]
  | i :: ss, a, m, o, ⟨n, h, h'⟩, o' => by
    rcases act_ok h o with ⟨on, e, c⟩ | ⟨e, en⟩ | ⟨e, _⟩
    · exact (semL_ctl on h' o').trans c
    · have nn : n.1.1.1 ≠ none := by rw [en]; nofun
      rw [semL_flt nn h'] at o'; exact (nn o').elim
    · exact e.elim

/-! ## Part 2. The general pattern: every new block is one or two old ones -/
theorem steps_of_blocks (sg : SameSig M' M)
    (H : ∀ {a b : A} {l bl} {m : A}, a.1.1.1 = none → a.1.2.pc = some l → blk M' a.1.2.f l = some bl →
      semB M bl.1 bl.2 a m → forget m b → (stepF M + stepF M * stepF M : R) a b)
    (Hn : ∀ f l, blk M' f l = none → blk M f l = none) : Refines M' M := by
  refine ⟨sg, TOps.tt, fun _ _ _ => trivial, by kat, ?_⟩
  refine le_trans ?_ (two_steps (stepF M))
  refine rel_le.2 fun a b ⟨_, ⟨rfl, _⟩, h⟩ => ?_
  by_cases o : a.1.1.1 = none
  · obtain ⟨l, m, p, g, ⟨bl, e, h⟩ | ⟨e, em⟩⟩ := stepF_ok o h
    · rw [sg.semB_eq] at h; exact H o p e h g
    · exact .inl (stepF_missing o p (Hn _ _ e) (em ▸ g))
  · exact .inl ((stepF_flt o).2 ((stepF_flt o).1 h))

/-! ## Part 3. Merging a block with the one it jumps to -/
/-- replace one block -/
def setB (M : Module) (f : String) (l : Nat) (b : Block) : Module :=
  M.map fun p => if p.1 = f then (p.1, ⟨p.2.nargs, p.2.body.set l b⟩) else p
theorem lookup_setB (f l b g) : ∀ M : Module, (setB M f l b).lookup g =
    (M.lookup g).map fun fn => if g = f then ⟨fn.nargs, fn.body.set l b⟩ else fn
  | [] => rfl
  | (n, fn) :: M => by
    have i := lookup_setB f l b g M
    unfold setB at i ⊢
    simp only [List.map, List.lookup]
    by_cases h : n = f
    · subst h
      simp only [if_true]
      by_cases q : g = n
      · subst q; simp
      · have : (g == n) = false := by simpa using q
        simp only [this]; exact i
    · simp only [if_neg h]
      by_cases q : g = n
      · subst q; simp [h]
      · have : (g == n) = false := by simpa using q
        simp only [this]; exact i
theorem sig_setB (M f l b) : SameSig (setB M f l b) M := fun g => by
  rw [lookup_setB]; cases M.lookup g with
  | none => rfl
  | some fn => simp only [Option.map_some]; split <;> rfl
theorem blk_setB (M f l b g m) : blk (setB M f l b) g m =
    if g = f ∧ m = l then (blk M f l).map fun _ => b else blk M g m := by
  unfold blk; rw [lookup_setB]
  cases e : M.lookup g with
  | none =>
    split
    · rename_i h; subst h; simp only [e, Option.map_none, Option.bind_none]; split <;> rfl
    · rename_i h; rw [if_neg fun q => h q.1]; rfl
  | some fn =>
    simp only [Option.map_some, Option.bind_some]
    by_cases h : g = f
    · subst h
      simp only [if_true, true_and]
      by_cases q : m = l
      · subst q; simp only [if_true, e, Option.bind_some, List.getElem?_set_self']
        cases fn.body[m]? <;> rfl
      · rw [if_neg q, List.getElem?_set_ne (Ne.symm q)]
    · rw [if_neg h, if_neg fun q => h q.1]

/-- block `l` of `f` ends in a jump to another block: append that block -/
def merge (M : Module) (f : String) (l : Nat) : Module :=
  match blk M f l with
  | some (ss, .goto m) =>
    if m = l then M else match blk M f m with
      | some (ss', t) => setB M f l (ss ++ ss', t)
      | none => M
  | _ => M
/-- the algebraic heart: the new block is the old one, a jump, and the block jumped to -/
theorem merge_path {ss ss' : List Stmt} {t : Term} {l n : Nat} {a m b : A} (o : a.1.1.1 = none) (p : a.1.2.pc = some l)
    (e : blk M a.1.2.f l = some (ss, .goto n)) (e' : blk M a.1.2.f n = some (ss', t))
    (h : semB M (ss ++ ss') t a m) (g : forget m b) : (stepF M * stepF M : R) a b := by
  obtain ⟨m1, h1, h2⟩ := semB_unsplit h
  by_cases o1 : m1.1.1.1 = none
  · have c := semL_ctl o h1 o1
    obtain ⟨m', h3, g'⟩ := semB_atPc (some n) o1 h2
    have j : semB M ss (.goto n) a (atPc m1 (some n)) := by
      have := semB_split M ss [] (.goto n) a m1 (atPc m1 (some n)) h1
        (.inl ⟨o1, o1, rfl, .inl ⟨m1.1.2.f, some n, m1.1.2.k, rfl, rfl⟩⟩)
      simpa using this
    refine ⟨atPc m1 (some n), stepF_block o p e j (.inl rfl), ?_⟩
    refine stepF_block (l := n) (bl := (ss', t)) o1 rfl ?_ h3 (g'.trans g)
    show blk M m1.1.2.f n = _
    rw [c]; exact e'
  · have em := (semB_flt o1).1 h2
    subst em
    have j : semB M ss (.goto n) a m := by
      have := semB_split M ss [] (.goto n) a m m h1 ((semB_flt o1).2 rfl)
      simpa using this
    exact ⟨m, stepF_block o p e j (.inl rfl), (stepF_flt o1).2 g⟩
/-- **Merging refines.** -/
theorem merge_refines (M : Module) (f : String) (l : Nat) : Refines (merge M f l) M := by
  unfold merge
  split
  · rename_i ss n e
    split
    · exact .refl M
    · split
      · rename_i ss' t e'
        refine steps_of_blocks (sig_setB _ _ _ _) (fun {a b k bl m} o p eb h g => ?_) fun g k => ?_
        · rw [blk_setB] at eb
          split at eb
          · rename_i q
            rw [← q.1] at e e' eb
            rw [q.2] at p
            rw [e] at eb; cases eb
            exact .inr (merge_path o p e e' h g)
          · exact .inl (stepF_block o p eb h g)
        · rw [blk_setB]; split
          · rename_i q; rw [q.1, q.2, e]; nofun
          · exact id
      · exact .refl M
  · exact .refl M

/-! ## Part 4. Removing dead blocks -/
/-- the blocks that a terminator can continue with, in the same function -/
def succs : Term → List Nat
  | .goto l => [l]
  | .switch _ ts o => ts.map Prod.snd ++ o.toList
  | .ret => []
  | .assert _ _ l => [l]
  | .call _ _ _ _ l => [l]
  | .unreachable => []
def next1 (P : Prog) (R : List Nat) : List Nat :=
  (R ++ R.flatMap fun l => match P[l]? with | some b => succs b.2 | none => []).eraseDups
/-- blocks reached from block 0 in at most as many jumps as there are blocks -/
def reach (P : Prog) : List Nat := (List.range P.length).foldl (fun R _ => next1 P R) [0]
/-- does the set contain block 0 and all successors of its members?  It is computed rather than proved that
    `reach` has this property; if the check failed, nothing would be removed. -/
def closed (P : Prog) (R : List Nat) : Bool :=
  R.contains 0 && R.all fun l => match P[l]? with | some b => (succs b.2).all R.contains | none => true
def alive (P : Prog) (l : Nat) : Bool := !closed P (reach P) || (reach P).contains l
theorem alive_zero (P : Prog) : alive P 0 = true := by
  unfold alive; cases h : closed P (reach P) with
  | false => rfl
  | true => unfold closed at h; rw [Bool.and_eq_true] at h; simpa using h.1
theorem alive_succ {P : Prog} {l b m} (h : alive P l = true) (e : P[l]? = some b) (hm : m ∈ succs b.2) :
    alive P m = true := by
  unfold alive at *
  cases c : closed P (reach P) with
  | false => rfl
  | true =>
    rw [c] at h
    unfold closed at c; rw [Bool.and_eq_true, List.all_eq_true] at c
    have := c.2 l (by simpa using h)
    rw [e] at this
    simpa using List.all_eq_true.1 this m hm
def pruneP (P : Prog) : Prog :=
  let R := reach P
  let c := closed P R
  P.mapIdx fun i b => if !c || R.contains i then b else ([], .unreachable)
/-- blocks that nothing reaches become `unreachable` -/
def prune (M : Module) : Module := M.map fun p => (p.1, ⟨p.2.nargs, pruneP p.2.body⟩)
theorem lookup_prune (f) : ∀ M : Module, (prune M).lookup f = (M.lookup f).map fun fn => ⟨fn.nargs, pruneP fn.body⟩
  | [] => rfl
  | (n, fn) :: M => by
    have i := lookup_prune f M
    unfold prune at i ⊢
    simp only [List.map, List.lookup]
    cases f == n
    · exact i
    · rfl
theorem sig_prune (M) : SameSig (prune M) M := fun f => by
  rw [lookup_prune]; cases M.lookup f <;> rfl
theorem pruneP_get (P : Prog) (l) : (pruneP P)[l]? = P[l]?.map fun b => if alive P l then b else ([], .unreachable) := by
  unfold pruneP alive; simp only [List.getElem?_mapIdx]
/-- label `l` of function `f` is not removed -/
def Live (M : Module) (f : String) (l : Nat) : Prop := ∀ fn, M.lookup f = some fn → alive fn.body l = true
theorem blk_prune {f l} (h : Live M f l) : blk (prune M) f l = blk M f l := by
  unfold blk; rw [lookup_prune]
  cases e : M.lookup f with
  | none => rfl
  | some fn =>
    simp only [Option.map_some, Option.bind_some, pruneP_get, h fn e, if_true]
    cases fn.body[l]? <;> rfl
theorem Live.zero (f) : Live M f 0 := fun fn _ => alive_zero _
theorem Live.succ {f l b m} (h : Live M f l) (e : blk M f l = some b) (hm : m ∈ succs b.2) : Live M f m := fun fn e' => by
  unfold blk at e; rw [e'] at e; exact alive_succ (h fn e') e hm

theorem pick_mem {n l} : ∀ {ts : List (Int × Nat)} {o}, pick n ts o = some l → l ∈ ts.map Prod.snd ++ o.toList
  | [], o, h => by have h : o = some l := h; simp [h]
  | (m, k) :: ts, o, h => by
    unfold pick at h; split at h
    · cases h; simp
    · have := pick_mem h; simp only [List.map_cons, List.cons_append, List.mem_cons]; exact .inr this
theorem stepT_go {s t l} (h : stepT s t = .go (some l)) : l ∈ succs t := by
  cases t <;> simp only [stepT] at h <;> (repeat' split at h) <;> cases h <;> simp_all [succs]
  exact List.mem_append.1 (pick_mem (by assumption)) |>.imp (by simp) (by simp)
theorem stepT_ext {s t g vs d ty l} (h : stepT s t = .ext g vs d ty l) : l ∈ succs t := by
  cases t <;> simp only [stepT] at h <;> (repeat' split at h) <;> cases h <;> simp [succs]
/-- where control goes next -/
theorem next_live {f s k t} (H : ∀ m ∈ succs t, Live M f m) (K : ∀ fr ∈ k, Live M fr.f fr.l) :
    (∀ {f' l' k' s'}, next M f s k t = .to f' l' k' s' → (∀ l, l' = some l → Live M f' l) ∧ ∀ fr ∈ k', Live M fr.f fr.l) ∧
    (∀ {g vs d ty l}, next M f s k t = .ext g vs d ty l → Live M f l) := by
  have base : ∀ {r}, stepM M s t = .base r → stepT s t = r ∨ r = .ub := by
    intro r h; cases t <;> simp only [stepM] at h
    case call => (repeat' split at h) <;> cases h <;> first | exact .inr rfl | exact .inl rfl
    all_goals cases h; exact .inl rfl
  unfold next
  constructor
  · intro f' l' k' s' h
    split at h
    · rename_i l e
      cases h
      rcases base e with e | e
      · exact ⟨fun l q => by cases q; exact H _ (stepT_go e), K⟩
      · cases e
    · cases k with
      | nil => cases h; exact ⟨nofun, K⟩
      | cons fr k =>
        cases h
        exact ⟨fun l q => by cases q; exact K fr (by simp), fun x hx => K x (by simp [hx])⟩
    · cases h
    · cases h
    · cases h
    · rename_i g vs d l e
      cases h
      refine ⟨fun l q => by cases q; exact .zero _, fun x hx => ?_⟩
      rcases List.mem_cons.1 hx with rfl | hx
      · have : l ∈ succs t := by
          cases t <;> simp only [stepM] at e <;> (repeat' split at e) <;> cases e; simp [succs]
        exact H _ this
      · exact K x hx
  · intro g vs d ty l h
    split at h
    · cases h
    · cases k <;> cases h
    · cases h
    · cases h
    · rename_i e
      cases h
      rcases base e with e | e
      · exact H _ (stepT_ext e)
      · cases e
    · cases h
/-- the invariant: only live labels, also in the call stack -/
def AllLive (M : Module) : A → Prop := fun a =>
  a.1.1.1 ≠ none ∨ ((∀ l, a.1.2.pc = some l → Live M a.1.2.f l) ∧ ∀ fr ∈ a.1.2.k, Live M fr.f fr.l)
theorem semB_live : ∀ {ss t} {a b : A}, a.1.1.1 = none → semB M ss t a b → (∀ m ∈ succs t, Live M a.1.2.f m) →
    (∀ fr ∈ a.1.2.k, Live M fr.f fr.l) → AllLive M b
  | [], t, a, b, o, h, H, K => by
    have h : semT M t a b := h
    unfold semT at h
    rcases act_ok h o with ⟨_, _, ⟨f, l, k, e, c⟩ | ⟨g, vs, d, ty, l, v, n, e, _, _, c⟩⟩ | ⟨_, e⟩ | ⟨_, e⟩
    · have := (next_live H K).1 e
      right; rw [c]; exact this
    · right; rw [c]; exact ⟨fun l q => by cases q; exact (next_live H K).2 e, K⟩
    · left; rw [e]; nofun
    · left; rw [e]; nofun
  | i :: ss, t, a, b, o, ⟨m, h, h'⟩, H, K => by
    rcases act_ok h o with ⟨o', _, c⟩ | ⟨_, em⟩ | ⟨e, _⟩
    · exact semB_live o' h' (by rw [c]; exact H) (by rw [c]; exact K)
    · have n : m.1.1.1 ≠ none := by rw [em]; nofun
      rw [(semB_flt n).1 h']; exact .inl n
    · exact e.elim
/-- **Removing dead blocks refines.** Its invariant is the one that `Refines.steps` allows for. -/
theorem prune_refines (M : Module) : Refines (prune M) M := by
  have key : ∀ {a b : A}, AllLive M a → stepF (prune M) a b → stepF M a b ∧ AllLive M b := by
    intro a b L h
    by_cases o : a.1.1.1 = none
    · obtain ⟨L1, L2⟩ := L.resolve_left fun n => n o
      obtain ⟨l, m, p, g, q⟩ := stepF_ok o h
      rw [blk_prune (L1 l p)] at q
      rcases q with ⟨bl, e, h⟩ | ⟨e, em⟩
      · rw [(sig_prune M).semB_eq] at h
        refine ⟨stepF_block o p e h g, ?_⟩
        rcases semB_live o h (fun _ => (L1 l p).succ e) L2 with n | n
        · exact .inl (by rw [g.tag]; exact n)
        · rcases g with rfl | ⟨n, t, _⟩
          · exact .inr n
          · exact .inl (by rw [t]; exact n)
      · exact ⟨stepF_missing o p e (em ▸ g), .inl (by rw [g.tag, em]; nofun)⟩
    · have g := (stepF_flt o).1 h
      exact ⟨(stepF_flt o).2 g, .inl (by rw [g.tag]; exact o)⟩
  refine ⟨sig_prune M, AllLive M, fun f h vs => .inr ⟨fun l q => by cases q; exact .zero _, nofun⟩, ?_, ?_⟩
  · refine rel_ext fun a b => ⟨?_, fun h => h.elim⟩
    rintro ⟨_, ⟨_, ⟨rfl, L⟩, h⟩, rfl, n⟩
    exact n (key L h).2
  · refine le_trans (rel_le.2 fun a b ⟨_, ⟨rfl, L⟩, h⟩ => (key L h).1) (le_trans (le_add_l _ _) (two_steps (stepF M)))

/-! ## Part 5. The whole pass -/
def mergeAll (M : Module) : Module := (keys M).foldr (fun p M => merge M p.1 p.2) M
theorem mergeAll_refines (M : Module) : Refines (mergeAll M) M := by
  unfold mergeAll
  induction keys M with
  | nil => exact .refl M
  | cons p ks i => exact (merge_refines _ _ _).trans i
/-- **The optimization**: merge blocks, last ones first, then remove what has become dead. -/
def optimize (M : Module) : Module := prune (mergeAll M)
theorem optimize_refines (M : Module) : Refines (optimize M) M := (prune_refines _).trans (mergeAll_refines M)

/-- **Every verified property survives the optimization.** -/
theorem optimize_sound {S : Spec} (vc : VC M S) (x0 : S.Inst) {fn vs h1 H0 h} (lk : M.lookup x0.1 = some fn)
    (len : vs.length = fn.nargs) (pre : S.pre x0 vs h1 []) (j : Join h1 H0 h)
    {w c} (H : Runs (optimize M) (enter (optimize M) x0.1 (some 0) h (argL vs) []) w c) : Good S x0 H0 w c :=
  (optimize_refines M).sound vc x0 lk len pre j H
/-- **And so do the results**, verified or not, of every call that ends without external events. -/
theorem optimize_halts (M : Module) {f h vs c} (t : Final c) :
    Runs (optimize M) (enter (optimize M) f (some 0) h (argL vs) []) [] c ↔ Runs M (enter M f (some 0) h (argL vs) []) [] c :=
  (optimize_refines M).halts_iff t

#print axioms merge_refines
#print axioms prune_refines
#print axioms optimize_refines
#print axioms optimize_sound
#print axioms optimize_halts
end MIR.Calls
