-- SPDX-License-Identifier: Apache-2.0
/-
  Core MIR with calls between functions, including recursion.

    Part 1  modules of functions, small-step semantics with an explicit call stack
    Part 2  meaning in the algebra: one iteration over all blocks of all functions
    Part 3  adequacy: every execution, stopped anywhere, is accounted for
    Part 4  modular verification: one specification per function, on the memory it uses
    Part 5  soundness, through the frame rule and the star rule of the algebra

  Main theorems: progress, adequacy, module_sound, module_infinite.
-/
import CoreMIR
open FailKAT
namespace MIR.Calls
open MIR
set_option linter.unusedVariables false

/-! ## Part 1. Semantics -/

structure Fn where
  nargs : Nat
  body : Prog
/-- a program: named functions.  A call to a name not listed here is external. -/
abbrev Module := List (String × Fn)
/-- what is needed to resume a caller: its name, where the result goes, where to continue,
    and its locals -/
structure Frame where
  f : String
  d : Nat
  l : Nat
  s : Loc'

def blk (M : Module) (f : String) (l : Nat) : Option Block := (M.lookup f).bind fun fn => fn.body[l]?
/-- locals on entry: `_1, _2, ...` hold the arguments, everything else is uninitialised -/
def argL (vs : List Val) : Loc' := fun i => if i = 0 then .uninit else (vs[i - 1]?).getD .uninit
def evVals (s : Loc') : List Opnd → Option (List Val)
  | [] => some []
  | o :: os => (evO s o).bind fun v => (evVals s os).map (v :: ·)

inductive TR
  | base (r : TRes)
  | call (g : String) (vs : List Val) (d l : Nat)
def stepM (M : Module) (s : Loc') : Term → TR
  | .call g as d ty l =>
    match M.lookup g with
    | some fn =>
      match evVals s as with
      | some vs => if vs.length = fn.nargs then .call g vs d l else .base .ub
      | none => .base .ub
    | none => .base (stepT s (.call g as d ty l))
  | t => .base (stepT s t)
/-- where control goes: function, label (`none`: the outermost function returned), stack, locals -/
inductive Next
  | to (f : String) (l : Option Nat) (k : List Frame) (s : Loc')
  | panic | ub
  | ext (g : String) (vs : List Int) (d : Nat) (ty : Option ITy) (l : Nat)
def next (M : Module) (f : String) (s : Loc') (k : List Frame) (t : Term) : Next :=
  match stepM M s t with
  | .base (.go (some l)) => .to f (some l) k s
  | .base (.go none) =>
    match k with
    | [] => .to f none [] s
    | fr :: k => .to fr.f (some fr.l) k (up fr.s fr.d (s 0))
  | .base .panic => .panic
  | .base .ub => .ub
  | .base (.ext g vs d ty l) => .ext g vs d ty l
  | .call g vs d l => .to g (some 0) (⟨f, d, l, s⟩ :: k) (argL vs)

inductive Cfg
  | run (f : String) (ss : List Stmt) (t : Term) (h : Heap Val) (s : Loc') (k : List Frame)
  | done (h : Heap Val) (s : Loc')
  | panic
  | ub
def enter (M : Module) (f : String) (l : Option Nat) (h : Heap Val) (s : Loc') (k : List Frame) : Cfg :=
  match l with
  | none => .done h s
  | some l => match blk M f l with | some b => .run f b.1 b.2 h s k | none => .ub

inductive Step (M : Module) : Cfg → List Ev → Cfg → Prop
  | stmt {f st ss t h s k h' s'} : stepS st h s = some (h', s') →
      Step M (.run f (st :: ss) t h s k) [] (.run f ss t h' s' k)
  | stmtUB {f st ss t h s k} : stepS st h s = none → Step M (.run f (st :: ss) t h s k) [] .ub
  | to {f t h s k f' l' k' s'} : next M f s k t = .to f' l' k' s' →
      Step M (.run f [] t h s k) [] (enter M f' l' h s' k')
  | panic {f t h s k} : next M f s k t = .panic → Step M (.run f [] t h s k) [] .panic
  | ub {f t h s k} : next M f s k t = .ub → Step M (.run f [] t h s k) [] .ub
  | ext {f t h s k g vs d ty l v n} : next M f s k t = .ext g vs d ty l → IsRet ty v n →
      Step M (.run f [] t h s k) [(g, vs, n)] (enter M f (some l) h (up s d v) k)
inductive Runs (M : Module) : Cfg → List Ev → Cfg → Prop
  | refl c : Runs M c [] c
  | snoc {c w c' e c''} : Runs M c w c' → Step M c' e c'' → Runs M c (w ++ e) c''

/-- a running program is never silently stuck -/
theorem progress (M : Module) (f ss t h s k) : ∃ e c, Step M (.run f ss t h s k) e c := by
  cases ss with
  | cons st ss =>
    cases e : stepS st h s with
    | none => exact ⟨_, _, .stmtUB e⟩
    | some p => exact ⟨_, _, .stmt e⟩
  | nil =>
    cases e : next M f s k t with
    | to => exact ⟨_, _, .to e⟩
    | panic => exact ⟨_, _, .panic e⟩
    | ub => exact ⟨_, _, .ub e⟩
    | ext g vs d ty l => obtain ⟨v, n, r⟩ := ret_exists ty; exact ⟨_, _, .ext e r⟩

/-- interpreter, for testing -/
def exec (M : Module) : Nat → List Int → Cfg → List Ev → Cfg × List Ev
  | 0, _, c, w => (c, w)
  | n + 1, inp, .run f (st :: ss) t h s k, w =>
    match stepS st h s with
    | some (h', s') => exec M n inp (.run f ss t h' s' k) w | none => (.ub, w)
  | n + 1, inp, .run f [] t h s k, w =>
    match next M f s k t with
    | .to f' l' k' s' => exec M n inp (enter M f' l' h s' k') w
    | .panic => (.panic, w) | .ub => (.ub, w)
    | .ext g vs d none l => exec M n inp (enter M f (some l) h (up s d .unit) k) (w ++ [(g, vs, 0)])
    | .ext g vs d (some ty) l =>
      match inp with
      | [] => (.run f [] t h s k, w)
      | i :: inp =>
        if ty.In i then exec M n inp (enter M f (some l) h (up s d (.int i)) k) (w ++ [(g, vs, i)])
        else (.run f [] t h s k, w)
  | _ + 1, _, c, w => (c, w)
/-- What the interpreter computes is an execution of the semantics, so testing the interpreter
    tests the semantics that the theorems are about. -/
theorem exec_runs (M : Module) {c0} : ∀ (n : Nat) (inp : List Int) (c : Cfg) (w : List Ev),
    Runs M c0 w c → Runs M c0 (exec M n inp c w).2 (exec M n inp c w).1
  | 0, _, _, _, H => H
  | n + 1, inp, .done h s, w, H => H
  | n + 1, inp, .panic, w, H => H
  | n + 1, inp, .ub, w, H => H
  | n + 1, inp, .run f (i :: ss) t h s k, w, H => by
    unfold exec
    cases e : stepS i h s with
    | none => simpa using Runs.snoc H (.stmtUB e)
    | some p => exact exec_runs M n inp _ w (by simpa using Runs.snoc H (.stmt (h' := p.1) (s' := p.2) e))
  | n + 1, inp, .run f [] t h s k, w, H => by
    unfold exec
    cases e : next M f s k t with
    | to f' l' k' s' => exact exec_runs M n inp _ w (by simpa using Runs.snoc H (.to e))
    | panic => simpa using Runs.snoc H (.panic e)
    | ub => simpa using Runs.snoc H (.ub e)
    | ext g vs d ty l =>
      cases ty with
      | none => exact exec_runs M n inp _ _ (.snoc H (.ext e ⟨rfl, rfl⟩))
      | some ty =>
        cases inp with
        | nil => exact H
        | cons i inp =>
          simp only
          split
          · rename_i hi; exact exec_runs M n inp _ _ (.snoc H (.ext e ⟨rfl, hi⟩))
          · exact H

/-! ## Part 2. The algebra

The heap model of `FailKAT` with one more component `C`, untouched by ∗: here the control
state (current function, label, call stack, events). -/

section model
variable {E C X D : Type}
abbrev HC (E C X D : Type) := StT ((Option E × Heap D) × C) X D
def cSep (b r : HC E C X D → Prop) : HC E C X D → Prop := fun a =>
  a.1.1.1 = none ∧ ∃ h1 h2, Join h1 h2 a.1.1.2 ∧ b (((none, h1), a.1.2), a.2) ∧ r (((none, h2), a.1.2), a.2)
def cWand (r b : HC E C X D → Prop) : HC E C X D → Prop := fun a =>
  a.1.1.1 = none ∧ ∀ h' h, Join a.1.1.2 h' h → r (((none, h'), a.1.2), a.2) → b (((none, h), a.1.2), a.2)
theorem eta (a : HC E C X D) (o : a.1.1.1 = none) : a = (((none, a.1.1.2), a.1.2), a.2) :=
  Prod.ext (Prod.ext (Prod.ext o rfl) rfl) rfl

noncomputable instance ctlSep : SepKAT (Rel (HC E C X D)) (HC E C X D → Prop) X where
  toCylKAT := storeCyl
  okk := fun a => a.1.1.1 = none
  ok_c x := congrArg _ (test_eq fun a =>
    ⟨fun ⟨_, h, p⟩ => (congrArg (fun t => t.1.1) h.1).trans p, fun p => ⟨a, ⟨rfl, fun _ _ => rfl⟩, p⟩⟩)
  box := hBox
  box_iff x p b := by
    constructor
    · intro h
      refine rel_ext fun a e => ⟨?_, fun h => h.elim⟩
      rintro ⟨m, h1, rfl, h2⟩
      refine h2 fun b' hb' => Classical.byContradiction fun nb => ?_
      exact Eq.mp (congrFun (congrFun h a) b') ⟨b', ⟨m, h1, hb'⟩, rfl, nb⟩
    · intro h
      refine rel_ext fun a e => ⟨?_, fun h => h.elim⟩
      rintro ⟨m, ⟨n, h1, h2⟩, rfl, nb⟩
      exact Eq.mp (congrFun (congrFun h a) n) ⟨n, h1, rfl, fun hb => nb (hb m h2)⟩
  emp := fun a => a.1.1.1 = none ∧ a.1.1.2 = fun _ => none
  sep := cSep
  wand := cWand
  sep_comm b r := congrArg _ (test_eq fun a =>
    ⟨fun ⟨o, h1, h2, j, p, q⟩ => ⟨o, h2, h1, j.comm, q, p⟩,
     fun ⟨o, h1, h2, j, p, q⟩ => ⟨o, h2, h1, j.comm, q, p⟩⟩)
  sep_assoc b r t := congrArg _ (test_eq fun a => by
    constructor
    · rintro ⟨o, h12, h3, j, ⟨_, h1, h2, i, p, q⟩, s⟩
      obtain ⟨h23, u, v⟩ := i.assoc j
      exact ⟨o, h1, h23, v, p, rfl, h2, h3, u, q, s⟩
    · rintro ⟨o, h1, h23, j, p, _, h2, h3, i, q, s⟩
      obtain ⟨h12, u, v⟩ := i.comm.assoc j.comm
      exact ⟨o, h12, h3, v.comm, ⟨rfl, h1, h2, u.comm, p, q⟩, s⟩)
  sep_emp b := congrArg _ (test_eq fun a => by
    constructor
    · rintro ⟨o, h1, h2, j, p, _, e⟩
      have e' : h2 = fun _ => none := e
      subst e'
      refine ⟨o, ?_⟩
      have : a = (((none, h1), a.1.2), a.2) := (eta a o).trans (by rw [j.empty_eq])
      rw [this]; exact p
    · rintro ⟨o, p⟩
      exact ⟨o, a.1.1.2, _, Join.empty _, (eta a o) ▸ p, rfl, rfl⟩)
  sep_ok b r := rel_ext fun a e =>
    ⟨fun ⟨_, ⟨h, p⟩, h', _⟩ => ⟨h.trans h', p⟩, fun ⟨h, p⟩ => ⟨a, ⟨rfl, p⟩, h, p.1⟩⟩
  sep_wand b r t := by
    refine Iff.trans rel_le (Iff.trans ?_ rel_le.symm)
    constructor
    · rintro H a e ⟨rfl, o, p⟩
      refine ⟨rfl, o, fun h' h j q => ?_⟩
      exact (H (((none, h), a.1.2), a.2) _ ⟨rfl, rfl, a.1.1.2, h', j, (eta a o) ▸ p, q⟩).2
    · rintro H a e ⟨rfl, o, h1, h2, j, p, q⟩
      have w := (H (((none, h1), a.1.2), a.2) _ ⟨rfl, rfl, p⟩).2.2 h2 a.1.1.2 j q
      exact ⟨rfl, (eta a o) ▸ w⟩
  sep_c x b r hr := congrArg _ (test_eq fun a => by
    have R : ∀ a a' : HC E C X D, agr (· = x) a a' → r a' → r a := fun a a' g p =>
      (Eq.mp (congrFun (congrFun hr a) a) ⟨rfl, a', g, p⟩).2
    constructor
    · rintro ⟨m, g, o, h1, h2, j, p, q⟩
      have t : a.1 = m.1 := g.1
      refine ⟨(congrArg (fun t => t.1.1) t).trans o, h1, h2, (congrArg (fun t => t.1.2) t) ▸ j,
        ⟨(((none, h1), m.1.2), m.2), ⟨by rw [t], g.2⟩, p⟩, R _ (((none, h2), m.1.2), m.2) ⟨by rw [t], g.2⟩ q⟩
    · rintro ⟨o, h1, h2, j, ⟨m, g, p⟩, q⟩
      have t : ((none, h1), a.1.2) = m.1 := g.1
      refine ⟨(a.1, m.2), ⟨rfl, g.2⟩, o, h1, h2, j, ?_, ?_⟩
      · show b (((none, h1), a.1.2), m.2)
        rw [t]; exact p
      · exact R _ (((none, h2), a.1.2), a.2) ⟨rfl, fun y hy => (g.2 y hy).symm⟩ q)
end model

structure Ctl where
  f : String
  pc : Option Nat
  k : List Frame
  w : List Ev
abbrev A := HC Flt Ctl Nat Val
abbrev R := Rel A
def st (h : Heap Val) (c : Ctl) (s : Loc') : A := (((none, h), c), s)

def act (Rs : Heap Val → Ctl → Loc' → Heap Val → Ctl → Loc' → Prop)
    (U : Heap Val → Ctl → Loc' → Prop) (Pn : Ctl → Loc' → Prop) : R := fun a b =>
  (a.1.1.1 = none ∧ b.1.1.1 = none ∧ Rs a.1.1.2 a.1.2 a.2 b.1.1.2 b.1.2 b.2) ∨
  (a.1.1.1 = none ∧ U a.1.1.2 a.1.2 a.2 ∧ b = (((some .ub, a.1.1.2), a.1.2), a.2)) ∨
  (a.1.1.1 = none ∧ Pn a.1.2 a.2 ∧ b = (((some .panic, a.1.1.2), a.1.2), a.2)) ∨
  (a.1.1.1 ≠ none ∧ b = a)
def semS (i : Stmt) : R :=
  act (fun h c s h' c' s' => stepS i h s = some (h', s') ∧ c' = c)
    (fun h _ s => stepS i h s = none) (fun _ _ => False)
def semT (M : Module) (t : Term) : R :=
  act (fun h c s h' c' s' => h' = h ∧
      ((∃ f l k, next M c.f s c.k t = .to f l k s' ∧ c' = ⟨f, l, k, c.w⟩) ∨
       (∃ g vs d ty l v n, next M c.f s c.k t = .ext g vs d ty l ∧ IsRet ty v n ∧ s' = up s d v ∧
          c' = ⟨c.f, some l, c.k, c.w ++ [(g, vs, n)]⟩)))
    (fun _ c s => next M c.f s c.k t = .ub) (fun c s => next M c.f s c.k t = .panic)
def semB (M : Module) : List Stmt → Term → R
  | [], t => semT M t
  | i :: ss, t => semS i * semB M ss t
abbrev G1 (q : A → Prop) : R := lift (FailKAT.K R) (J q)
def at_ (f : String) (l : Nat) : A → Prop := fun a => a.1.2.f = f ∧ a.1.2.pc = some l
def missing (M : Module) : A → Prop := fun a => ∃ l, a.1.2.pc = some l ∧ blk M a.1.2.f l = none
def keys (M : Module) : List (String × Nat) :=
  M.flatMap fun p => (List.range p.2.body.length).map fun l => (p.1, l)
def sumB (M : Module) : List (String × Nat) → R
  | [] => G1 (missing M) * act (fun _ _ _ _ _ _ => False) (fun _ _ _ => True) (fun _ _ => False)
  | (f, l) :: ks =>
    match blk M f l with
    | some b => G1 (at_ f l) * semB M b.1 b.2 + sumB M ks
    | none => sumB M ks
/-- **Meaning of a module**: iterate `Σ_{f,l} [at f, l] · block`, over all functions at once. -/
def sem (M : Module) : R := FailKAT.star (sumB M (keys M))

/-! ## Part 3. Adequacy -/

theorem act_ok {Rs U Pn} {a b : A} (h : act Rs U Pn a b) (o : a.1.1.1 = none) :
    (b.1.1.1 = none ∧ Rs a.1.1.2 a.1.2 a.2 b.1.1.2 b.1.2 b.2) ∨
      (U a.1.1.2 a.1.2 a.2 ∧ b = (((some .ub, a.1.1.2), a.1.2), a.2)) ∨
      (Pn a.1.2 a.2 ∧ b = (((some .panic, a.1.1.2), a.1.2), a.2)) := by
  rcases h with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨n, _⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr h)
  · exact (n o).elim
theorem act_flt {Rs U Pn} (a : A) (n : a.1.1.1 ≠ none) : act Rs U Pn a a := .inr (.inr (.inr ⟨n, rfl⟩))
theorem G1_intro {q : A → Prop} {p : R} {a b : A} (o : a.1.1.1 = none) (hq : q a) (h : p a b) :
    (G1 q * p : R) a b := ⟨a, .inr ⟨a, ⟨rfl, o⟩, rfl, hq⟩, h⟩
theorem G1_elim {q : A → Prop} {p : R} {a b : A} (h : (G1 q * p : R) a b) :
    p a b ∧ (a.1.1.1 = none → q a) := by
  obtain ⟨m, x | ⟨m', ⟨e, o⟩, e', hq⟩, h⟩ := h
  · obtain ⟨e, n⟩ := x; subst e; exact ⟨h, fun o => (n o).elim⟩
  · subst e; subst e'; exact ⟨h, fun _ => hq⟩

theorem lookup_mem {f : String} {fn : Fn} : ∀ {M : Module}, M.lookup f = some fn → (f, fn) ∈ M
  | (g, x) :: M, h => by
    simp only [List.lookup] at h
    split at h
    · rename_i e; cases h; have := eq_of_beq e; subst this; simp
    · exact List.mem_cons_of_mem _ (lookup_mem h)
theorem mem_keys {M : Module} {f l b} (h : blk M f l = some b) : (f, l) ∈ keys M := by
  unfold blk at h
  cases e : M.lookup f with
  | none => rw [e] at h; cases h
  | some fn =>
    rw [e] at h
    have hl : l < fn.body.length := (List.getElem?_eq_some_iff.1 h).1
    exact List.mem_flatMap.2 ⟨(f, fn), lookup_mem e, List.mem_map.2 ⟨l, List.mem_range.2 hl, rfl⟩⟩
theorem sumB_block {M : Module} {f l b} (h : blk M f l = some b) {a a' : A} (o : a.1.1.1 = none)
    (p : at_ f l a) (s : semB M b.1 b.2 a a') : ∀ ks, (f, l) ∈ ks → sumB M ks a a'
  | (f', l') :: ks, hm => by
    rcases List.mem_cons.1 hm with e | e
    · cases e; simp only [sumB, h]; exact .inl (G1_intro o p s)
    · have := sumB_block h o p s ks e
      simp only [sumB]
      cases blk M f' l' with
      | some b' => exact .inr this
      | none => exact this
theorem sumB_missing {M : Module} {a : A} (o : a.1.1.1 = none) (p : missing M a) :
    ∀ ks, sumB M ks a (((some .ub, a.1.1.2), a.1.2), a.2)
  | [] => G1_intro o p (.inr (.inl ⟨o, trivial, rfl⟩))
  | (f, l) :: ks => by
    simp only [sumB]
    cases blk M f l with
    | some b => exact .inr (sumB_missing o p ks)
    | none => exact sumB_missing o p ks

def semL : List Stmt → R
  | [] => fun a b => a = b
  | i :: ss => semS i * semL ss
theorem semL_snoc : ∀ (ss : List Stmt) (i : Stmt) (a m b : A), semL ss a m → semS i m b →
    semL (ss ++ [i]) a b
  | [], i, a, m, b, h, g => by have h : a = m := h; subst h; exact ⟨b, g, rfl⟩
  | s :: ss, i, a, m, b, ⟨n, h, h'⟩, g => ⟨n, h, semL_snoc ss i n m b h' g⟩
theorem semB_split (M) : ∀ (ss r : List Stmt) (t : Term) (a m b : A), semL ss a m → semB M r t m b →
    semB M (ss ++ r) t a b
  | [], r, t, a, m, b, h, g => by have h : a = m := h; subst h; exact g
  | s :: ss, r, t, a, m, b, ⟨n, h, h'⟩, g => ⟨n, h, semB_split M ss r t n m b h' g⟩

/-- `c`, reached with events `w`, is accounted for by algebraic runs from `a`. -/
inductive Rep (M : Module) (a : A) : Cfg → List Ev → Prop
  | run {f l pre rest t h0 s0 k w h s} : sem M a (st h0 ⟨f, some l, k, w⟩ s0) →
      blk M f l = some (pre ++ rest, t) →
      semL pre (st h0 ⟨f, some l, k, w⟩ s0) (st h ⟨f, some l, k, w⟩ s) → Rep M a (.run f rest t h s k) w
  | done {f k w h s} : sem M a (st h ⟨f, none, k, w⟩ s) → Rep M a (.done h s) w
  /-- a fault happened after a block start with the same events -/
  | panic {b : A} {h c s} : sem M a (st h c s) → sem M a b → b.1.1.1 = some .panic → Rep M a .panic c.w
  | ub {b : A} {h c s} : sem M a (st h c s) → sem M a b → b.1.1.1 = some .ub → Rep M a .ub c.w

theorem rep_enter {M : Module} {a : A} {h f l k w s} (r : sem M a (st h ⟨f, l, k, w⟩ s)) :
    Rep M a (enter M f l h s k) w := by
  cases l with
  | none => exact .done r
  | some l =>
    cases e : blk M f l with
    | some b => simp only [enter, e]; exact .run (pre := []) r e rfl
    | none =>
      simp only [enter, e]
      exact .ub (c := ⟨f, some l, k, w⟩) r (RTC.snoc r (sumB_missing rfl ⟨l, rfl, e⟩ _)) rfl

/-- **Adequacy.** Every finite execution, stopped at any point, also inside a callee. -/
theorem adequacy {M : Module} {h f l k s w c} (H : Runs M (enter M f l h s k) w c) :
    Rep M (st h ⟨f, l, k, []⟩ s) c w := by
  generalize h0 : enter M f l h s k = c0 at H
  induction H with
  | refl => subst h0; exact rep_enter (.refl _)
  | @snoc w c' e c'' _ hs ih =>
    cases ih with
    | done => cases hs
    | panic => cases hs
    | ub => cases hs
    | @run f l pre rest t h0 s0 k w h s r hP hL =>
      have fin : ∀ b, semB M rest t (st h ⟨f, some l, k, w⟩ s) b → sem M _ b := fun b g =>
        RTC.snoc r (sumB_block hP rfl ⟨rfl, rfl⟩ (semB_split M _ _ _ _ _ _ hL g) _ (mem_keys hP))
      cases hs with
      | @stmt _ i ss _ _ _ _ h' s' e =>
        rw [List.append_nil]
        exact .run (pre := pre ++ [i]) r (by simpa using hP) (semL_snoc _ _ _ _ _ hL (.inl ⟨rfl, rfl, e, rfl⟩))
      | @stmtUB _ i ss _ _ _ _ e =>
        rw [List.append_nil]
        let x : A := (((some .ub, h), ⟨f, some l, k, w⟩), s)
        have nx : x.1.1.1 ≠ none := nofun
        have stay : ∀ (ss : List Stmt) (t : Term), semB M ss t x x := by
          intro ss t; induction ss with
          | nil => show semT M t x x; unfold semT; exact act_flt x nx
          | cons _ _ i => exact ⟨x, act_flt x nx, i⟩
        exact .ub (b := x) (c := ⟨f, some l, k, w⟩) r (fin x ⟨x, .inr (.inl ⟨rfl, e, rfl⟩), stay _ _⟩) rfl
      | @to _ _ _ _ _ f' l' k' s' e =>
        rw [List.append_nil]
        exact rep_enter (fin (st h ⟨f', l', k', w⟩ s') (.inl ⟨rfl, rfl, rfl, .inl ⟨f', l', k', e, rfl⟩⟩))
      | panic e =>
        rw [List.append_nil]
        exact .panic (b := (((some .panic, h), ⟨f, some l, k, w⟩), s)) (c := ⟨f, some l, k, w⟩) r
          (fin _ (.inr (.inr (.inl ⟨rfl, e, rfl⟩)))) rfl
      | ub e =>
        rw [List.append_nil]
        exact .ub (b := (((some .ub, h), ⟨f, some l, k, w⟩), s)) (c := ⟨f, some l, k, w⟩) r
          (fin _ (.inr (.inl ⟨rfl, e, rfl⟩))) rfl
      | @ext _ _ _ _ _ g vs d ty l' v n e hr =>
        exact rep_enter (fin (st h ⟨f, some l', k, w ++ [(g, vs, n)]⟩ (up s d v))
          (.inl ⟨rfl, rfl, rfl, .inr ⟨g, vs, d, ty, l', v, n, e, hr, rfl, rfl⟩⟩))

/-! ## Part 4. Modular verification -/

/-- Specifications.  `G f` is the type of auxiliary values of function `f`; an `Inst` is a
    function with a choice of them.  Heaps in `pre`, `post` and `J` are only the memory the
    function uses. -/
structure Spec where
  G : String → Type
  pre : (Σ f, G f) → List Val → Heap Val → List Ev → Prop
  post : (Σ f, G f) → Val → Heap Val → List Ev → Prop
  /-- when the function is allowed to panic -/
  mp : (Σ f, G f) → Prop
  /-- the annotation of each block -/
  J : (Σ f, G f) → Nat → Heap Val → Loc' → List Ev → Prop
abbrev Spec.Inst (S : Spec) := Σ f, S.G f

/-- weakest precondition of a block for the function instance `x` -/
def wpB (M : Module) (S : Spec) (x : S.Inst) : List Stmt → Term → Heap Val → Loc' → List Ev → Prop
  | [], t, h, s, w =>
    match stepM M s t with
    | .base (.go (some l)) => S.J x l h s w
    | .base (.go none) => S.post x (s 0) h w
    | .base .panic => S.mp x
    | .base .ub => False
    | .base (.ext g vs d ty l) => ∀ v n, IsRet ty v n → S.J x l h (up s d v) (w ++ [(g, vs, n)])
    -- a call: give the callee the part `h1` it needs, keep `h2`, and use only its specification
    | .call g vs d l => ∃ γ : S.G g, (S.mp ⟨g, γ⟩ → S.mp x) ∧ ∃ h1 h2, Join h1 h2 h ∧
        S.pre ⟨g, γ⟩ vs h1 w ∧ ∀ r h1' h' w', Join h1' h2 h' → S.post ⟨g, γ⟩ r h1' w' →
          S.J x l h' (up s d r) w'
  | i :: ss, t, h, s, w =>
    match stepS i h s with
    | some (h', s') => wpB M S x ss t h' s' w
    | none => False

/-- **Verification conditions**, one function at a time.  Bodies are checked against the
    specifications of what they call, themselves included. -/
structure VC (M : Module) (S : Spec) : Prop where
  entry : ∀ (x : S.Inst) fn vs h w, M.lookup x.1 = some fn → vs.length = fn.nargs →
    S.pre x vs h w → S.J x 0 h (argL vs) w
  block : ∀ (x : S.Inst) fn l h s w, M.lookup x.1 = some fn → S.J x l h s w →
    match fn.body[l]? with | some b => wpB M S x b.1 b.2 h s w | none => False

/-! ## Part 5. Soundness -/

/-- locality towards a class `Fr` of frames; closure proofs as for `Loc` -/
structure LocF {M B X : Type} [TOps B] [SepKAT M B X] (Fr : B → Prop) (g : B) (p : M) : Prop where
  prog : flt (FailKAT.K M) * p = flt (FailKAT.K M)
  frame : ∀ b r, (J b : M) ≼ J (FailKAT.K M) → Fr r →
    (J (SepKAT.sep M (SepKAT.box p (TOps.or b g)) r) : M) ≼ J (SepKAT.box p (TOps.or (SepKAT.sep M b r) g))
section
variable {M B X : Type} [TOps B] [SepKAT M B X] {Fr : B → Prop} {g : B}
theorem LocF.rule {p : M} (L : LocF Fr g p) {b e r : B} (he : (J e : M) ≼ J (FailKAT.K M)) (hr : Fr r)
    (h : Triple g b p e) : Triple g (SepKAT.sep M b r) p (SepKAT.sep M e r) :=
  box_le.1 (le_trans (sep_mono_l r (box_le.2 h)) (L.frame e r he hr))
theorem LocF.seq (hg : (J g : M) ≼ flt (FailKAT.K M)) {p q : M} (P : LocF Fr g p) (Q : LocF Fr g q) :
    LocF Fr g (p * q) where
  prog := by rw [← FailKAT.mul_assoc, P.prog, Q.prog]
  frame b r hb hr := by
    rw [box_seq p q (TOps.or (SepKAT.sep M b r) g)]
    have H : (J (SepKAT.box (p * q) (TOps.or b g)) : M)
        ≼ J (SepKAT.box p (TOps.or (TOps.and (FailKAT.K M) (SepKAT.box q (TOps.or b g))) g)) := by
      rw [box_seq]; exact box_mono p (box_split Q.prog hb)
    refine le_trans (sep_mono_l r H) ?_
    refine le_trans (P.frame _ r (J_and_le_l _ _) hr) (box_mono p (J_or_le ?_ ?_))
    · rw [sep_k]; exact Q.frame b r hb hr
    · exact fault_box hg Q.prog (J_or_r _ _)
end

/-- frames that speak only about the heap -/
def HeapOnly (r : A → Prop) : Prop := ∀ a b : A, a.1.1 = b.1.1 → r a → r b
def tolG (G : Prop) : A → Prop := fun a => a.1.1.1 = some .panic ∧ G
theorem tolG_flt (G : Prop) : (J (tolG G) : R) ≼ flt (FailKAT.K R) :=
  rel_le.2 fun _ _ ⟨h, p, _⟩ => ⟨h, fun o : _ = none => by rw [p] at o; cases o⟩
theorem act_prog {Rs U Pn} : flt (FailKAT.K R) * act Rs U Pn = flt (FailKAT.K R) :=
  rel_ext fun a b => by
    constructor
    · rintro ⟨_, ⟨rfl, n⟩, h⟩
      rcases h with ⟨o, _⟩ | ⟨o, _⟩ | ⟨o, _⟩ | ⟨_, e⟩
      · exact (n o).elim
      · exact (n o).elim
      · exact (n o).elim
      · exact ⟨e.symm, n⟩
    · rintro ⟨rfl, n⟩; exact ⟨a, ⟨rfl, n⟩, act_flt a n⟩
theorem loc_act {G : Prop} {Rs U Pn}
    (safe : ∀ {h1 h2 h : Heap Val} {c s}, Join h1 h2 h → U h c s → U h1 c s)
    (step : ∀ {h1 h2 h h' : Heap Val} {c s c' s'}, Join h1 h2 h → ¬ U h1 c s → Rs h c s h' c' s' →
      ∃ h1', Join h1' h2 h' ∧ Rs h1 c s h1' c' s') :
    LocF HeapOnly (tolG G) (act Rs U Pn : R) where
  prog := act_prog
  frame b r hb hr := by
    refine rel_le.2 ?_
    rintro a _ ⟨rfl, o, h1, h2, j, w, q⟩
    have hb' : ∀ a, b a → a.1.1.1 = none := fun a p => (rel_le.1 hb a a ⟨rfl, p⟩).2
    have safe1 : ¬ U h1 a.1.2 a.2 := fun f => by
      rcases w (((some .ub, h1), a.1.2), a.2) (.inr (.inl ⟨rfl, f, rfl⟩)) with p | ⟨p, _⟩
      · cases hb' _ p
      · cases p
    refine ⟨rfl, fun b' hs => ?_⟩
    rcases act_ok hs o with ⟨o', rr⟩ | ⟨f, _⟩ | ⟨f, e⟩
    · obtain ⟨h1', j', r'⟩ := step j safe1 rr
      left
      refine ⟨o', h1', h2, j', ?_, hr (((none, h2), a.1.2), a.2) _ rfl q⟩
      rcases w (((none, h1'), b'.1.2), b'.2) (.inl ⟨rfl, rfl, r'⟩) with p | ⟨p, _⟩
      · exact p
      · cases p
    · exact (safe1 (safe j f)).elim
    · right
      rcases w (((some .panic, h1), a.1.2), a.2) (.inr (.inr (.inl ⟨rfl, f, rfl⟩))) with p | ⟨_, g⟩
      · cases hb' _ p
      · rw [e]; exact ⟨rfl, g⟩
theorem loc_S (G : Prop) (i : Stmt) : LocF HeapOnly (tolG G) (semS i) :=
  loc_act
    (fun {h1 h2 h c s} j f => by
      cases e : stepS i h1 s with
      | none => rfl
      | some p => obtain ⟨h', _, e'⟩ := stepS_frame j e; rw [e'] at f; cases f)
    (fun {h1 h2 h h' c s c' s'} j n ⟨e, p⟩ => by
      cases e1 : stepS i h1 s with
      | none => exact (n e1).elim
      | some x =>
        obtain ⟨h1', s1⟩ := x
        obtain ⟨h'', j', e'⟩ := stepS_frame j e1
        rw [e'] at e; cases e; exact ⟨h1', j', rfl, p⟩)
theorem loc_T (G : Prop) (M t) : LocF HeapOnly (tolG G) (semT M t) :=
  loc_act (fun _ f => f) (fun {h1 h2 h h' c s c' s'} j _ ⟨e, r⟩ => ⟨h1, by rw [e]; exact j, rfl, r⟩)
/-- **Every block is local**, whatever it calls. -/
theorem loc_B (G : Prop) (M) : ∀ ss t, LocF HeapOnly (tolG G) (semB M ss t)
  | [], t => loc_T G M t
  | i :: ss, t => (loc_S G i).seq (tolG_flt G) (loc_B G M ss t)

theorem triple_model {g b e : A → Prop} {p : R}
    (h : ∀ a a', b a → p a a' → e a' ∨ g a') : Triple g b p e :=
  rel_ext fun _ _ => ⟨fun ⟨_, ⟨_, ⟨q, r⟩, s⟩, _, n⟩ => by subst q; exact n (h _ _ r s), fun h => h.elim⟩
theorem triple_use {g b e : A → Prop} {p : R} (h : Triple g b p e) {a a' : A} (ha : b a)
    (r : p a a') : e a' ∨ g a' := Classical.byContradiction fun n =>
  Eq.mp (congrFun (congrFun h a) a') ⟨a', ⟨a, ⟨rfl, ha⟩, r⟩, rfl, n⟩

variable {M : Module} {S : Spec}
/-- what the caller in frame `fr`, as instance `y` with private memory `h2`, needs of `x` -/
def Resume (S : Spec) (x y : S.Inst) (l d : Nat) (s : Loc') (h2 : Heap Val) : Prop :=
  ∀ r h1' h' w', Join h1' h2 h' → S.post x r h1' w' → S.J y l h' (up s d r) w'
/-- The call stack is in order: every suspended caller owns its own part of the memory `hr` and
    can continue once its callee meets its specification.  `H0` is memory outside the program. -/
def StackOK (M : Module) (S : Spec) (x0 : S.Inst) (H0 : Heap Val) : List Frame → Heap Val → S.Inst → Prop
  | [], hr, x => x = x0 ∧ hr = H0
  | fr :: k, hr, x => ∃ y : S.Inst, y.1 = fr.f ∧ (∃ fn, M.lookup y.1 = some fn) ∧ (S.mp x → S.mp y) ∧
      ∃ h2 hr', Join h2 hr' hr ∧ StackOK M S x0 H0 k hr' y ∧ Resume S x y fr.l fr.d fr.s h2
theorem StackOK.mp {x0 : S.Inst} {H0} : ∀ {k hr} {x : S.Inst}, StackOK M S x0 H0 k hr x → S.mp x → S.mp x0
  | [], _, _, ⟨e, _⟩, h => e ▸ h
  | _ :: _, _, _, ⟨_, _, _, m, _, _, _, q, _⟩, h => q.mp (m h)

/-- the invariant of a whole running program -/
def Inv (M : Module) (S : Spec) (x0 : S.Inst) (H0 : Heap Val) : A → Prop := fun a =>
  a.1.1.1 = none ∧
  match a.1.2.pc with
  | some l => ∃ x : S.Inst, x.1 = a.1.2.f ∧ (∃ fn, M.lookup x.1 = some fn) ∧ ∃ h1 hr, Join h1 hr a.1.1.2 ∧
      S.J x l h1 a.2 a.1.2.w ∧ StackOK M S x0 H0 a.1.2.k hr x
  | none => ∃ h1, Join h1 H0 a.1.1.2 ∧ S.post x0 (a.2 0) h1 a.1.2.w

/-- before a block, on the memory of the current function only -/
def Pre (M : Module) (S : Spec) (x : S.Inst) (k : List Frame) (ss : List Stmt) (t : Term) : A → Prop := fun a =>
  a.1.1.1 = none ∧ a.1.2.f = x.1 ∧ a.1.2.k = k ∧ wpB M S x ss t a.1.1.2 a.2 a.1.2.w
/-- after a block, on the memory of the current function only -/
def Post (M : Module) (S : Spec) (x : S.Inst) (k : List Frame) : A → Prop := fun a =>
  a.1.1.1 = none ∧
  ((∃ l, a.1.2.pc = some l ∧ a.1.2.f = x.1 ∧ a.1.2.k = k ∧ S.J x l a.1.1.2 a.2 a.1.2.w) ∨
   (∃ r, S.post x r a.1.1.2 a.1.2.w ∧
     match k with
     | [] => a.1.2.pc = none ∧ a.2 0 = r
     | fr :: k' => a.1.2.pc = some fr.l ∧ a.1.2.f = fr.f ∧ a.1.2.k = k' ∧ a.2 = up fr.s fr.d r) ∨
   (∃ (y : S.Inst) (fn : Fn) (vs : List Val) (d l : Nat) (s : Loc') (h1 h2 : Heap Val),
     M.lookup y.1 = some fn ∧ vs.length = fn.nargs ∧ a.1.2.f = y.1 ∧ a.1.2.pc = some 0 ∧
     a.1.2.k = ⟨x.1, d, l, s⟩ :: k ∧ a.2 = argL vs ∧ (S.mp y → S.mp x) ∧ Join h1 h2 a.1.1.2 ∧
     S.pre y vs h1 a.1.2.w ∧ Resume S y x l d s h2))

theorem triple_S {G : Prop} (x : S.Inst) (k i ss t) :
    Triple (tolG G) (Pre M S x k (i :: ss) t) (semS i) (Pre M S x k ss t) :=
  triple_model fun a a' ⟨o, hf, hk, h⟩ g => by
    unfold wpB at h
    rcases act_ok g o with ⟨o', e, c⟩ | ⟨e, _⟩ | ⟨f, _⟩
    · rw [e] at h; left; exact ⟨o', by rw [c]; exact hf, by rw [c]; exact hk, by rw [c]; exact h⟩
    · rw [e] at h; exact h.elim
    · exact f.elim
theorem stepM_call {s : Loc'} {t g vs d l} (h : stepM M s t = .call g vs d l) :
    ∃ fn, M.lookup g = some fn ∧ vs.length = fn.nargs := by
  unfold stepM at h
  split at h
  · split at h
    · split at h
      · split at h
        · cases h; exact ⟨_, by assumption, by assumption⟩
        · cases h
      · cases h
    · cases h
  · cases h
theorem triple_T {G : Prop} (x : S.Inst) (hG : S.mp x → G) (k t) :
    Triple (tolG G) (Pre M S x k [] t) (semT M t) (Post M S x k) :=
  triple_model fun a a' ⟨o, hf, hk, h⟩ g => by
    unfold wpB at h
    rcases act_ok g o with ⟨o', eh, r⟩ | ⟨e, _⟩ | ⟨e, ea⟩
    · left; refine ⟨o', ?_⟩
      rw [hf, hk] at r
      unfold next at r
      split at h <;> rename_i q
      · -- goto
        rw [q] at r
        rcases r with ⟨f, l, k, e, c⟩ | ⟨_, _, _, _, _, _, _, e, _⟩
        · injection e with e1 e2 e3 e4
          left
          exact ⟨_, by rw [c]; exact e2.symm, by rw [c]; exact e1.symm, by rw [c]; exact e3.symm,
            by rw [c, eh, ← e4]; exact h⟩
        · cases e
      · -- return
        rw [q] at r
        right; left; refine ⟨a.2 0, ?_, ?_⟩
        · rcases r with ⟨f, l, k', e, c⟩ | ⟨_, _, _, _, _, _, _, e, _⟩
          · rw [eh, c]; exact h
          · cases k <;> cases e
        · cases k with
          | nil =>
            rcases r with ⟨f, l, k', e, c⟩ | ⟨_, _, _, _, _, _, _, e, _⟩
            · have e : Next.to x.1 none [] a.2 = .to f l k' a'.2 := e
              injection e with e1 e2 e3 e4
              exact ⟨by rw [c]; exact e2.symm, by rw [← e4]⟩
            · cases e
          | cons fr k1 =>
            rcases r with ⟨f, l, k', e, c⟩ | ⟨_, _, _, _, _, _, _, e, _⟩
            · have e : Next.to fr.f (some fr.l) k1 (up fr.s fr.d (a.2 0)) = .to f l k' a'.2 := e
              injection e with e1 e2 e3 e4
              exact ⟨by rw [c]; exact e2.symm, by rw [c]; exact e1.symm, by rw [c]; exact e3.symm, e4.symm⟩
            · cases e
      · rw [q] at r; rcases r with ⟨_, _, _, e, _⟩ | ⟨_, _, _, _, _, _, _, e, _⟩ <;> cases e
      · exact h.elim
      · -- external call
        rw [q] at r
        rcases r with ⟨_, _, _, e, _⟩ | ⟨g, vs, d, ty, l, v, n, e, hr, es, c⟩
        · cases e
        · cases e; left
          exact ⟨_, by rw [c], by rw [c], by rw [c], by rw [c, eh, es]; exact h v n hr⟩
      · -- call
        rename_i g vs d l
        obtain ⟨γ, m, h1, h2, j, p, rs⟩ := h
        obtain ⟨fn, lk, len⟩ := stepM_call q
        rw [q] at r
        rcases r with ⟨f, l', k', e, c⟩ | ⟨_, _, _, _, _, _, _, e, _⟩
        · injection e with e1 e2 e3 e4
          right; right
          exact ⟨⟨g, γ⟩, fn, vs, d, l, a.2, h1, h2, lk, len, by rw [c]; exact e1.symm, by rw [c]; exact e2.symm,
            by rw [c]; exact e3.symm, e4.symm, m, by rw [eh]; exact j, by rw [c]; exact p, rs⟩
        · cases e
    · -- undefined behaviour is excluded
      exfalso
      unfold next at e
      rw [hk] at e
      split at h <;> rename_i q <;> rw [q] at e
      · cases e
      · cases k <;> cases e
      · cases e
      · exact h
      · cases e
      · cases e
    · -- panic
      right; rw [ea]; refine ⟨rfl, hG ?_⟩
      unfold next at e
      rw [hk] at e
      split at h <;> rename_i q <;> rw [q] at e
      · cases e
      · cases k <;> cases e
      · exact h
      · exact h.elim
      · cases e
      · cases e
theorem semB_prog (M) : ∀ ss t, flt (FailKAT.K R) * semB M ss t = flt (FailKAT.K R) :=
  fun ss t => (loc_B True M ss t).prog
theorem triple_B {G : Prop} (x : S.Inst) (hG : S.mp x → G) (k) :
    ∀ ss t, Triple (tolG G) (Pre M S x k ss t) (semB M ss t) (Post M S x k)
  | [], t => triple_T x hG k t
  | i :: ss, t => triple_seq (tolG_flt G) (semB_prog M ss t) (triple_S x k i ss t) (triple_B x hG k ss t)

/-- the frame: the memory of everybody else is exactly `hr` -/
def rest (hr : Heap Val) : A → Prop := fun a => a.1.1.1 = none ∧ a.1.1.2 = hr
theorem rest_heapOnly (hr) : HeapOnly (rest hr) := fun a b e ⟨o, h⟩ => ⟨by rw [← e]; exact o, by rw [← e]; exact h⟩
/-- **One block preserves the invariant**: verify it on its own memory, then frame. -/
theorem inv_block (vc : VC M S) {x0 : S.Inst} {H0 f l b} (hb : blk M f l = some b) :
    Triple (tolG (S.mp x0)) (fun a => Inv M S x0 H0 a ∧ at_ f l a) (semB M b.1 b.2) (Inv M S x0 H0) :=
  triple_model fun a a' ⟨⟨o, h⟩, ef, ep⟩ g => by
    rw [ep] at h
    obtain ⟨x, xf, ⟨fn, lk⟩, h1, hr, j, hJ, hS⟩ := h
    have wp := vc.block x fn l h1 a.2 a.1.2.w lk hJ
    have hb' : fn.body[l]? = some b := by
      unfold blk at hb; rw [← ef, ← xf, lk] at hb; exact hb
    rw [hb'] at wp
    have he : (J (Post M S x a.1.2.k) : R) ≼ J (FailKAT.K R) := rel_le.2 fun _ _ ⟨h, o, _⟩ => ⟨h, o⟩
    have T := (loc_B (S.mp x0) M b.1 b.2).rule he (rest_heapOnly hr)
      (triple_B x hS.mp a.1.2.k b.1 b.2)
    rcases triple_use T (a := a) ⟨o, h1, hr, j, ⟨rfl, xf.symm, rfl, wp⟩, rfl, rfl⟩ g with
      ⟨o', h1', hr', j', ⟨_, P⟩, _, e⟩ | t
    · left
      have e : hr' = hr := e
      subst e
      refine ⟨o', ?_⟩
      rcases P with ⟨l', p, q, qk, h⟩ | ⟨r, h, m⟩ | ⟨y, fn', vs, d, l', s, u1, u2, lk', len, yf, p, qk, es, mm, i, pr, rs⟩
      · have p : a'.1.2.pc = some l' := p
        rw [p]; exact ⟨x, q.symm, ⟨fn, lk⟩, h1', hr', j', h, by rw [show a'.1.2.k = a.1.2.k from qk]; exact hS⟩
      · cases hk : a.1.2.k with
        | nil =>
          rw [hk] at m hS
          obtain ⟨p, q⟩ := m; obtain ⟨e1, e2⟩ := hS
          have p : a'.1.2.pc = none := p
          rw [p]; subst e1; subst e2; exact ⟨h1', j', by rw [show a'.2 0 = r from q]; exact h⟩
        | cons fr k =>
          rw [hk] at m hS
          obtain ⟨p, q, qk, es⟩ := m
          obtain ⟨y, yf, yl, _, h2, hr2, i, hS', rs⟩ := hS
          obtain ⟨h12, i1, i2⟩ := i.comm.assoc j'.comm
          have p : a'.1.2.pc = some fr.l := p
          rw [p]
          refine ⟨y, yf.trans q.symm, yl, h12, hr2, i2.comm, ?_, by rw [show a'.1.2.k = k from qk]; exact hS'⟩
          rw [show a'.2 = up fr.s fr.d r from es]; exact rs r h1' h12 _ i1.comm h
      · have p : a'.1.2.pc = some 0 := p
        rw [p]
        obtain ⟨h23, i1, i2⟩ := i.assoc j'
        refine ⟨y, yf.symm, ⟨fn', lk'⟩, u1, h23, i2, ?_, ?_⟩
        · rw [show a'.2 = argL vs from es]; exact vc.entry y fn' vs u1 _ lk' len pr
        · rw [show a'.1.2.k = ⟨x.1, d, l', s⟩ :: a.1.2.k from qk]
          exact ⟨x, rfl, ⟨fn, lk⟩, mm, u2, hr', i1, hS, rs⟩
    · exact .inr t
theorem inv_sum (vc : VC M S) {x0 : S.Inst} {H0} :
    ∀ ks, Triple (tolG (S.mp x0)) (Inv M S x0 H0) (sumB M ks) (Inv M S x0 H0)
  | [] => triple_model fun a a' ⟨o, h⟩ g => by
      obtain ⟨_, q⟩ := G1_elim g
      obtain ⟨l, p, e⟩ := q o
      rw [p] at h
      obtain ⟨x, xf, ⟨fn, lk⟩, h1, hr, j, hJ, _⟩ := h
      have := vc.block x fn l h1 a.2 a.1.2.w lk hJ
      unfold blk at e; rw [← xf, lk] at e
      have e : fn.body[l]? = none := e
      rw [e] at this; exact this.elim
  | (f, l) :: ks => by
      simp only [sumB]
      cases hb : blk M f l with
      | none => exact inv_sum vc ks
      | some b =>
        refine triple_choice (triple_model fun a a' ha g => ?_) (inv_sum vc ks)
        obtain ⟨g, q⟩ := G1_elim g
        exact triple_use (inv_block vc hb) ⟨ha, q ha.1⟩ g
theorem sumB_prog (M) : ∀ ks, flt (FailKAT.K R) * sumB M ks = flt (FailKAT.K R)
  | [] => by
      show flt (FailKAT.K R) * (G1 _ * _) = _
      rw [← FailKAT.mul_assoc, flt_lift, act_prog]
  | (f, l) :: ks => by
      simp only [sumB]
      cases blk M f l with
      | none => exact sumB_prog M ks
      | some b =>
        show flt (FailKAT.K R) * (G1 _ * _ + _) = _
        rw [FailKAT.mul_add, ← FailKAT.mul_assoc, flt_lift, semB_prog, sumB_prog M ks, FailKAT.add_idem]
/-- the invariant holds throughout, by the star rule of the algebra -/
theorem inv_sem (vc : VC M S) {x0 : S.Inst} {H0} :
    Triple (tolG (S.mp x0)) (Inv M S x0 H0) (sem M) (Inv M S x0 H0) :=
  triple_star (tolG_flt _) (sumB_prog M _) (inv_sum vc _)

/-- what is known about a configuration reached with events `w` from a call of `x0` -/
structure Good (S : Spec) (x0 : S.Inst) (H0 : Heap Val) (w : List Ev) (c : Cfg) : Prop where
  noUB : c ≠ .ub
  panics : c = .panic → S.mp x0
  /-- on return: the postcondition holds of the function's own memory; the rest is untouched -/
  post : ∀ h s, c = .done h s → ∃ h1, Join h1 H0 h ∧ S.post x0 (s 0) h1 w
  /-- after exactly these events some block annotation, or the postcondition, held -/
  events : (∃ x l h s, S.J x l h s w) ∨ ∃ r h, S.post x0 r h w

/-- **Main theorem.** If every function meets its verification conditions, then calling any
    function `x0` with its precondition, in any larger memory, gives executions that never reach
    undefined behaviour, panic only if `x0` may, and return only with its postcondition.
    Recursion and executions stopped inside a callee are included. -/
theorem module_sound (vc : VC M S) (x0 : S.Inst) {fn vs h1 H0 h} (lk : M.lookup x0.1 = some fn)
    (len : vs.length = fn.nargs) (pre : S.pre x0 vs h1 []) (j : Join h1 H0 h)
    {w c} (H : Runs M (enter M x0.1 (some 0) h (argL vs) []) w c) : Good S x0 H0 w c := by
  have hI : Inv M S x0 H0 (st h ⟨x0.1, some 0, [], []⟩ (argL vs)) :=
    ⟨rfl, x0, rfl, ⟨fn, lk⟩, h1, H0, j, vc.entry x0 fn vs h1 [] lk len pre, rfl, rfl⟩
  have T := fun b r => triple_use (a' := b) (inv_sem vc) hI r
  have E : ∀ {h' c s}, sem M (st h ⟨x0.1, some 0, [], []⟩ (argL vs)) (st h' c s) →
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

structure InfRun (M : Module) (c0 : Cfg) where
  c : Nat → Cfg
  e : Nat → List Ev
  start : c 0 = c0
  step : ∀ n, Step M (c n) (e n) (c (n + 1))
def InfRun.events {M c0} (r : InfRun M c0) : Nat → List Ev
  | 0 => []
  | n + 1 => r.events n ++ r.e n
/-- the same guarantees at every moment of an infinite execution -/
theorem module_infinite (vc : VC M S) (x0 : S.Inst) {fn vs h1 H0 h} (lk : M.lookup x0.1 = some fn)
    (len : vs.length = fn.nargs) (pre : S.pre x0 vs h1 []) (j : Join h1 H0 h)
    (r : InfRun M (enter M x0.1 (some 0) h (argL vs) [])) (n : Nat) :
    Good S x0 H0 (r.events n) (r.c n) := by
  refine module_sound vc x0 lk len pre j ?_
  induction n with
  | zero => rw [r.start]; exact .refl _
  | succ n i => exact .snoc i (r.step n)

#print axioms progress
#print axioms exec_runs
#print axioms adequacy
#print axioms module_sound
#print axioms module_infinite
end MIR.Calls
