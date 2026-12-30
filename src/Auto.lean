-- SPDX-License-Identifier: Apache-2.0
/-
  Automation for Core MIR with calls.

    Part 1  only loop heads need annotations; every other condition is computed
    Part 2  soundness, by reduction to `Calls.lean`
    Part 3  tactics:
      mir_run                 runs the code up to a call, an annotated block or a return
      mir_loop k              the same from a loop head; `k : Has s [...]` gives the known locals
      mir_call γ with p [S]   uses the callee's specification with auxiliary values `γ`, then runs on
      mir_auto [S]            `mir_run`, then closes what arithmetic and computation can close
      mir_arith, mir_close, mir_split   finish goals about integers, values and memory
    The tactics only build proofs for Lean to check; nothing about them has to be trusted.
-/
import Calls
open FailKAT
namespace MIR.Calls
open MIR
set_option linter.unusedVariables false
set_option linter.deprecated false

/-! ## Part 1. Conditions computed from a few cut points -/

abbrev Cond := Heap Val → Loc' → List Ev → Prop
/-- A specification with annotations only at chosen blocks (`cut`), normally loop heads. -/
structure ASpec where
  G : String → Type
  pre : (Σ f, G f) → List Val → Heap Val → List Ev → Prop
  post : (Σ f, G f) → Val → Heap Val → List Ev → Prop
  mp : (Σ f, G f) → Prop := fun _ => False
  cut : (Σ f, G f) → Nat → Option Cond := fun _ _ => none

variable (M : Module) (S : ASpec)
/-- What a caller must show at a call, and what it may use afterwards. -/
def CallOK (x : Σ f, S.G f) (g : String) (vs : List Val) (h : Heap Val) (w : List Ev)
    (Q : Val → Heap Val → List Ev → Prop) : Prop :=
  ∃ γ : S.G g, (S.mp ⟨g, γ⟩ → S.mp x) ∧ ∃ h1 h2, Join h1 h2 h ∧ S.pre ⟨g, γ⟩ vs h1 w ∧
    ∀ r h1' h' w', Join h1' h2 h' → S.post ⟨g, γ⟩ r h1' w' → Q r h' w'
/-- weakest precondition of a block, given the conditions `K` of its successors -/
def wpK (x : Σ f, S.G f) (K : Nat → Cond) : List Stmt → Term → Cond
  | [], t, h, s, w =>
    match stepM M s t with
    | .base (.go (some l)) => K l h s w
    | .base (.go none) => S.post x (s 0) h w
    | .base .panic => S.mp x
    | .base .ub => False
    | .base (.ext g vs d ty l) => ∀ v n, IsRet ty v n → K l h (up s d v) (w ++ [(g, vs, n)])
    | .call g vs d l => CallOK S x g vs h w fun r h' w' => K l h' (up s d r) w'
  | i :: ss, t, h, s, w =>
    match stepS i h s with
    | some (h', s') => wpK x K ss t h' s' w
    | none => False
mutual
/-- the condition of block `l`: its annotation if it has one, else computed; `n` bounds the
    number of blocks followed -/
def condAt (x : Σ f, S.G f) : Nat → Nat → Cond
  | n, l, h, s, w => match S.cut x l with | some I => I h s w | none => body x n l h s w
termination_by n => (n, 1)
/-- the condition computed from the code of block `l` -/
def body (x : Σ f, S.G f) : Nat → Nat → Cond
  | 0, _, _, _, _ => False
  | n + 1, l, h, s, w =>
    match blk M x.1 l with
    | some b => wpK M S x (condAt x n) b.1 b.2 h s w
    | none => False
termination_by n => (n, 0)
end

/-- **The remaining obligations**: one per function, and one per annotated block. -/
structure AVC (N : Nat) : Prop where
  entry : ∀ (x : Σ f, S.G f) fn vs h w, M.lookup x.1 = some fn → vs.length = fn.nargs →
    S.pre x vs h w → condAt M S x N 0 h (argL vs) w
  loops : ∀ (x : Σ f, S.G f) l I h s w, S.cut x l = some I → I h s w → body M S x N l h s w

/-! ## Part 2. Soundness -/
/-- the fully annotated specification -/
@[reducible] def ASpec.full (N : Nat) : Spec := ⟨S.G, S.pre, S.post, S.mp, fun x l => condAt M S x N l⟩

variable {M S}
theorem wpK_mono {x : Σ f, S.G f} {K K' : Nat → Cond} (hK : ∀ l h s w, K l h s w → K' l h s w) :
    ∀ ss t h s w, wpK M S x K ss t h s w → wpK M S x K' ss t h s w
  | [], t, h, s, w, H => by
    unfold wpK at H ⊢
    split at H <;> rename_i e <;> (try simp only [e])
    · exact hK _ _ _ _ H
    · exact H
    · exact H
    · exact H
    · exact fun v n r => hK _ _ _ _ (H v n r)
    · obtain ⟨γ, m, h1, h2, j, p, k⟩ := H
      exact ⟨γ, m, h1, h2, j, p, fun r a b c d e => hK _ _ _ _ (k r a b c d e)⟩
  | i :: ss, t, h, s, w, H => by
    unfold wpK at H ⊢
    split at H <;> rename_i e <;> (try simp only [e])
    · exact wpK_mono hK ss t _ _ w H
    · exact H
theorem cond_mono {x : Σ f, S.G f} : ∀ n l h s w,
    (condAt M S x n l h s w → condAt M S x (n + 1) l h s w) ∧ (body M S x n l h s w → body M S x (n + 1) l h s w)
  | 0, l, h, s, w => by
    have b : body M S x 0 l h s w → body M S x 1 l h s w := fun H => by unfold body at H; exact H.elim
    refine ⟨fun H => ?_, b⟩
    unfold condAt at H ⊢; split at H <;> rename_i e <;> (try simp only [e])
    · exact H
    · exact b H
  | n + 1, l, h, s, w => by
    have b : body M S x (n + 1) l h s w → body M S x (n + 2) l h s w := fun H => by
      unfold body at H ⊢; split at H <;> rename_i e <;> (try simp only [e])
      · exact wpK_mono (fun l h s w => (cond_mono n l h s w).1) _ _ _ _ _ H
      · exact H
    refine ⟨fun H => ?_, b⟩
    unfold condAt at H ⊢; split at H <;> rename_i e <;> (try simp only [e])
    · exact H
    · exact b H
theorem wpB_full {N} {x : Σ f, S.G f} : ∀ ss t h s w,
    wpK M S x (condAt M S x N) ss t h s w → wpB M (S.full M N) x ss t h s w
  | [], t, h, s, w, H => by
    unfold wpK at H; unfold wpB
    split at H <;> rename_i e <;> (try simp only [e]) <;> exact H
  | i :: ss, t, h, s, w, H => by
    unfold wpK at H; unfold wpB
    split at H <;> rename_i e <;> (try simp only [e])
    · exact wpB_full ss t _ _ w H
    · exact H
/-- The remaining obligations give all the verification conditions of `Calls.lean`. -/
theorem AVC.vc {N} (a : AVC M S N) : VC M (S.full M N) where
  entry := a.entry
  block x fn l h s w lk H := by
    have H : condAt M S x N l h s w := H
    have B : body M S x N l h s w := by
      unfold condAt at H; split at H <;> rename_i e
      · exact a.loops x l _ h s w e H
      · exact H
    cases N with
    | zero => unfold body at B; exact B.elim
    | succ n =>
      unfold body blk at B
      rw [show M.lookup x.1 = some fn from lk] at B
      simp only [Option.bind_some] at B
      split at B <;> rename_i e
      · try simp only [e]
        exact wpB_full _ _ _ _ _ (wpK_mono (fun l h s w => (cond_mono n l h s w).1) _ _ _ _ _ B)
      · exact B.elim

/-- **Soundness**: as `module_sound`, from annotations at loop heads only. -/
theorem auto_sound {N} (a : AVC M S N) (x0 : Σ f, S.G f) {fn vs h1 H0 h} (lk : M.lookup x0.1 = some fn)
    (len : vs.length = fn.nargs) (pre : S.pre x0 vs h1 []) (j : Join h1 H0 h)
    {w c} (H : Runs M (enter M x0.1 (some 0) h (argL vs) []) w c) :
    c ≠ .ub ∧ (c = .panic → S.mp x0) ∧
      ∀ h' s', c = .done h' s' → ∃ h1', Join h1' H0 h' ∧ S.post x0 (s' 0) h1' w :=
  let g := module_sound a.vc (S := S.full M N) x0 lk len pre j H
  ⟨g.noUB, g.panics, g.post⟩

/-! ## Part 3. Symbolic execution -/

/-! ### Explicit memories: `pt a v h` is `h` with cell `a` holding `v` -/
def hempty : Heap Val := fun _ => none
def pt (a : Nat) (v : Val) (h : Heap Val) : Heap Val := fun x => if x = .ptr a then some v else h x
/-- remove a cell -/
def hdel (a : Nat) (h : Heap Val) : Heap Val := fun x => if x = .ptr a then none else h x
/-- the part of `h` outside `k` -/
def hdiff (h k : Heap Val) : Heap Val := fun x => match k x with | none => h x | some _ => none
/-- union -/
def hu (h k : Heap Val) : Heap Val := fun x => match h x with | none => k x | some v => some v
/-- `k` is part of `h` -/
def Sub (k h : Heap Val) : Prop := ∀ x v, k x = some v → h x = some v

theorem pt_same (a v h) : pt a v h (.ptr a) = some v := if_pos rfl
theorem pt_ne {a b : Nat} (v h) (n : a ≠ b) : pt b v h (.ptr a) = h (.ptr a) :=
  if_neg fun e => n (by injection e)
theorem set_same (a u v h) : hset (pt a u h) a v = pt a v h :=
  funext fun x => by unfold hset pt; split <;> rfl
theorem set_ne {a b : Nat} (u v h) (n : a ≠ b) : hset (pt b u h) a v = pt b u (hset h a v) :=
  funext fun x => by
    unfold hset pt
    by_cases p : x = .ptr a
    · subst p; simp [n]
    · simp [p]
theorem pt_swap {a b : Nat} (u v h) (n : a ≠ b) : pt a u (pt b v h) = pt b v (pt a u h) :=
  funext fun x => by
    unfold pt; split <;> split <;> try rfl
    rename_i p q; exact (n (by have := p.symm.trans q; injection this)).elim
theorem del_same (a v h) : hdel a (pt a v h) = hdel a h :=
  funext fun x => by unfold hdel pt; split <;> rfl
theorem del_ne {a b : Nat} (v h) (n : a ≠ b) : hdel a (pt b v h) = pt b v (hdel a h) :=
  funext fun x => by
    unfold hdel pt
    by_cases p : x = .ptr a
    · subst p; simp [n]
    · simp [p]
theorem del_empty (a) : hdel a hempty = hempty := funext fun x => by unfold hdel hempty; split <;> rfl
theorem diff_empty (h) : hdiff h hempty = h := rfl
theorem diff_pt (h a v k) : hdiff h (pt a v k) = hdel a (hdiff h k) :=
  funext fun x => by unfold hdiff hdel pt; by_cases e : x = .ptr a <;> simp [e]
theorem hu_empty (h) : hu hempty h = h := rfl
theorem hu_pt (a v h k) : hu (pt a v h) k = pt a v (hu h k) :=
  funext fun x => by unfold hu pt; by_cases e : x = .ptr a <;> simp [e]
theorem sub_empty (h) : Sub hempty h := fun _ _ e => by cases e
theorem sub_pt {a v k h} (e : h (.ptr a) = some v) (s : Sub k h) : Sub (pt a v k) h := fun x u q => by
  unfold pt at q; split at q
  · rename_i p; subst p; cases q; exact e
  · exact s x u q
theorem sub_refl (h) : Sub h h := fun _ _ e => e
theorem Join.of_sub {k h : Heap Val} (s : Sub k h) : Join k (hdiff h k) h := fun x => by
  unfold hdiff
  cases e : k x with
  | none => exact .inl ⟨rfl, rfl⟩
  | some v => exact .inr ⟨rfl, s x v e⟩
theorem Join.eq_hu {h k j : Heap Val} (i : Join h k j) : j = hu h k := funext fun x => by
  unfold hu
  rcases i x with ⟨a, b⟩ | ⟨a, b⟩
  · rw [a]; exact b
  · cases e : h x with
    | none => rw [b, e, a]
    | some v => rw [b, e]
theorem diff_self (h) : hdiff h h = hempty := funext fun x => by unfold hdiff hempty; cases e : h x <;> simp [e]
theorem hu_right (h) : hu h hempty = h := funext fun x => by unfold hu hempty; cases e : h x <;> simp [e]

/-! ### Arrays: `arr a n f h` is `h` with the integers `f 0, ..., f (n-1)` in the cells from `a` on -/
def arr (a n : Nat) (f : Nat → Int) (h : Heap Val) : Heap Val := fun x =>
  match x with | .ptr p => if a ≤ p ∧ p < a + n then some (.int (f (p - a))) else h x | _ => h x
def upd {V : Type} (f : Nat → V) (k : Nat) (v : V) : Nat → V := fun i => if i = k then v else f i
theorem arr_get {a n k f h} (l : k < n) : arr a n f h (.ptr (a + k)) = some (.int (f k)) := by
  simp [arr, l]
theorem arr_ne {a n p f h} (l : p < a ∨ a + n ≤ p) : arr a n f h (.ptr p) = h (.ptr p) :=
  if_neg (by omega)
theorem arr_set {a n k f h v} (l : k < n) : hset (arr a n f h) (a + k) (.int v) = arr a n (upd f k v) h :=
  funext fun x => by
    unfold hset
    by_cases e : x = .ptr (a + k)
    · subst e; rw [if_pos rfl]; simp [arr, upd, l]
    · rw [if_neg e]
      cases x with
      | ptr p =>
        have : p ≠ a + k := fun q => e (congrArg _ q)
        simp only [arr, upd]; split
        · rw [if_neg (by omega)]
        · rfl
      | _ => rfl
theorem arr_set_ne {a n p f h v} (l : p < a ∨ a + n ≤ p) : hset (arr a n f h) p v = arr a n f (hset h p v) :=
  funext fun x => by
    unfold hset arr
    cases x with
    | ptr q => by_cases e : q = p
               · subst e; simp [show ¬ (a ≤ q ∧ q < a + n) by omega]
               · simp [e]
    | _ => simp
/-- two functions that agree below `n` describe the same array -/
theorem arr_congr {a n f g h} (e : ∀ i, i < n → f i = g i) : arr a n f h = arr a n g h :=
  funext fun x => by
    cases x with
    | ptr p => simp only [arr]; split
               · rw [e _ (by omega)]
               · rfl
    | _ => rfl
theorem upd_same {V : Type} (f : Nat → V) (k v) : upd f k v k = v := if_pos rfl
theorem upd_ne {V : Type} (f : Nat → V) {k i} (v) (n : i ≠ k) : upd f k v i = f i := if_neg n
theorem upd_cast (f : Nat → Nat) (k v : Nat) : upd (fun i => (f i : Int)) k (v : Int) = fun i => ((upd f k v i : Nat) : Int) :=
  funext fun i => by unfold upd; split <;> rfl
/-! Taking an array out of a memory for a call, and putting it back. -/
theorem diff_pt_arr {a n b f v h} (l : b < a ∨ a + n ≤ b) :
    hdiff (pt b v h) (arr a n f hempty) = pt b v (hdiff h (arr a n f hempty)) := funext fun x => by
  unfold hdiff pt
  by_cases e : x = .ptr b
  · subst e; rw [arr_ne l]; simp [hempty]
  · simp only [if_neg e]
theorem diff_arr_arr {a n b m f g h} (l : b + m ≤ a ∨ a + n ≤ b) :
    hdiff (arr b m g h) (arr a n f hempty) = arr b m g (hdiff h (arr a n f hempty)) := funext fun x => by
  cases x with
  | ptr p =>
    by_cases q : b ≤ p ∧ p < b + m
    · have e : arr a n f hempty (.ptr p) = none := arr_ne (by omega)
      unfold hdiff; rw [e]; simp [arr, q]
    · unfold hdiff; simp only [arr, if_neg q]
  | _ => rfl
theorem diff_arr_same {a n f g h} : hdiff (arr a n g h) (arr a n f hempty) = hdiff h (arr a n f hempty) :=
  funext fun x => by
    cases x with
    | ptr p => unfold hdiff arr hempty; by_cases q : a ≤ p ∧ p < a + n <;> simp [q]
    | _ => rfl
theorem hempty_diff (k) : hdiff hempty k = hempty := funext fun x => by unfold hdiff hempty; split <;> rfl
theorem hu_arr {a n f h k} : hu (arr a n f h) k = arr a n f (hu h k) := funext fun x => by
  cases x with
  | ptr p => unfold hu arr; by_cases q : a ≤ p ∧ p < a + n <;> simp [q]
  | _ => rfl
theorem sub_arr {a n f k h} (e : ∀ i, i < n → h (.ptr (a + i)) = some (.int (f i))) (s : Sub k h) : Sub (arr a n f k) h := fun x u q => by
  cases x with
  | ptr p =>
    unfold arr at q; dsimp only at q; split at q
    · rename_i l; cases q
      have := e (p - a) (by omega); rwa [show a + (p - a) = p by omega] at this
    · exact s _ u q
  | _ => exact s _ u q
/-- pieces of memory in another order -/
theorem arr_pt {a n b f v h} (l : b < a ∨ a + n ≤ b) : arr a n f (pt b v h) = pt b v (arr a n f h) := funext fun x => by
  cases x with
  | ptr p =>
    unfold pt; by_cases e : p = b
    · subst e; simp [arr, show ¬ (a ≤ p ∧ p < a + n) by omega]
    · simp [arr, e]
  | _ => simp [arr, pt]
theorem arr_arr {a n b m f g h} (l : b + m ≤ a ∨ a + n ≤ b) : arr a n f (arr b m g h) = arr b m g (arr a n f h) := funext fun x => by
  cases x with
  | ptr p => simp only [arr]; split <;> split <;> first | rfl | omega
  | _ => rfl
/-- an index within bounds -/
theorem elem_in {n k : Int} {α} {x : α} (h : 0 ≤ k) (l : k < n) :
    (if 0 ≤ k ∧ k < n then some x else none) = some x := if_pos ⟨h, l⟩
theorem elem_in' {n k : Int} {α} {x : α} (l : k < n) : (if k < n then some x else none) = some x := if_pos l

/-- **Calls**: choose the auxiliary values; the memory split and the memory afterwards follow. -/
theorem CallOK.intro {S : ASpec} {x : Σ f, S.G f} {g vs h w Q} (γ : S.G g) (k : Heap Val)
    (pre : S.pre ⟨g, γ⟩ vs k w) (sub : Sub k h) (mp : S.mp ⟨g, γ⟩ → S.mp x)
    (cont : ∀ r k' w', S.post ⟨g, γ⟩ r k' w' → Q r (hu k' (hdiff h k)) w') : CallOK S x g vs h w Q :=
  ⟨γ, mp, k, hdiff h k, Join.of_sub sub, pre, fun r k' h' w' j p => by rw [Join.eq_hu j]; exact cont r k' w' p⟩

/-- the four things to check at a call, for a chosen part `k` of the memory -/
structure CallGoal (S : ASpec) (x : Σ f, S.G f) (g : String) (vs : List Val) (h : Heap Val) (w : List Ev)
    (Q : Val → Heap Val → List Ev → Prop) (γ : S.G g) (k : Heap Val) : Prop where
  pre : S.pre ⟨g, γ⟩ vs k w
  sub : Sub k h
  mp : S.mp ⟨g, γ⟩ → S.mp x
  cont : ∀ r k' w', S.post ⟨g, γ⟩ r k' w' → Q r (hu k' (hdiff h k)) w'
theorem CallGoal.ok {S : ASpec} {x : Σ f, S.G f} {g vs h w Q} (γ : S.G g)
    (c : ∃ k, CallGoal S x g vs h w Q γ k) : CallOK S x g vs h w Q :=
  let ⟨k, a⟩ := c
  .intro γ k a.pre a.sub a.mp a.cont

/-! ### Reusing a verified function in another module

A function that calls nothing means the same in every module, so its obligations carry over. -/
def leafT : Term → Bool | .call .. => false | _ => true
theorem condAt_leaf {M M' : Module} {S S' : ASpec} {f : String} {γ : S.G f} {γ' : S'.G f} {fn : Fn} (e : M.lookup f = some fn) (e' : M'.lookup f = some fn)
    (lf : fn.body.all (fun b => leafT b.2) = true) (cut : S.cut ⟨f, γ⟩ = S'.cut ⟨f, γ'⟩) (post : S.post ⟨f, γ⟩ = S'.post ⟨f, γ'⟩)
    (mp : S.mp ⟨f, γ⟩ = S'.mp ⟨f, γ'⟩) : ∀ n l, condAt M S ⟨f, γ⟩ n l = condAt M' S' ⟨f, γ'⟩ n l ∧ body M S ⟨f, γ⟩ n l = body M' S' ⟨f, γ'⟩ n l := by
  have wp : ∀ (K : Nat → Cond) t, leafT t = true → ∀ ss h s w, wpK M S ⟨f, γ⟩ K ss t h s w = wpK M' S' ⟨f, γ'⟩ K ss t h s w := by
    intro K t lt ss
    induction ss with
    | nil =>
      intro h s w; unfold wpK
      have : stepM M s t = stepM M' s t := by cases t <;> first | rfl | cases lt
      have nc : ∀ g vs d l, stepM M' s t ≠ .call g vs d l := by intro g vs d l; cases t <;> first | (cases lt; done) | (intro q; cases q)
      rw [this]
      cases q : stepM M' s t with
      | base r =>
        cases r with
        | go l => cases l <;> simp only [post]
        | _ => simp only [mp]
      | call g vs d l => exact absurd q (nc _ _ _ _)
    | cons i ss ih =>
      intro h s w; unfold wpK
      cases stepS i h s with
      | none => rfl
      | some p => exact ih _ _ _
  have cnd : ∀ n l, body M S ⟨f, γ⟩ n l = body M' S' ⟨f, γ'⟩ n l → condAt M S ⟨f, γ⟩ n l = condAt M' S' ⟨f, γ'⟩ n l := by
    intro n l q; funext h s w; unfold condAt; rw [cut, q]
  intro n
  induction n with
  | zero => exact fun l => ⟨cnd 0 l (by funext h s w; unfold body; rfl), by funext h s w; unfold body; rfl⟩
  | succ n ih =>
    intro l
    have b : body M S ⟨f, γ⟩ (n + 1) l = body M' S' ⟨f, γ'⟩ (n + 1) l := by
      funext h s w; unfold body
      have B : blk M f l = fn.body[l]? := by unfold blk; rw [e]; rfl
      have B' : blk M' f l = fn.body[l]? := by unfold blk; rw [e']; rfl
      simp only [B, B']
      cases q : fn.body[l]? with
      | none => rfl
      | some b =>
        have lt := List.all_eq_true.1 lf b (List.mem_of_getElem? q)
        simp only
        rw [wp _ _ lt, show condAt M S ⟨f, γ⟩ n = condAt M' S' ⟨f, γ'⟩ n from funext fun l => (ih l).1]
    exact ⟨cnd _ _ b, b⟩

/-! ### Arithmetic -/
theorem in_u8 (n : Int) : ITy.In ⟨false, 8⟩ n ↔ 0 ≤ n ∧ n ≤ 255 := Iff.rfl
theorem in_u16 (n : Int) : ITy.In ⟨false, 16⟩ n ↔ 0 ≤ n ∧ n ≤ 65535 := Iff.rfl
theorem in_u32 (n : Int) : ITy.In ⟨false, 32⟩ n ↔ 0 ≤ n ∧ n ≤ 4294967295 := Iff.rfl
theorem in_u64 (n : Int) : ITy.In ⟨false, 64⟩ n ↔ 0 ≤ n ∧ n ≤ 18446744073709551615 := Iff.rfl
theorem in_i8 (n : Int) : ITy.In ⟨true, 8⟩ n ↔ -128 ≤ n ∧ n ≤ 127 := Iff.rfl
theorem in_i16 (n : Int) : ITy.In ⟨true, 16⟩ n ↔ -32768 ≤ n ∧ n ≤ 32767 := Iff.rfl
theorem in_i32 (n : Int) : ITy.In ⟨true, 32⟩ n ↔ -2147483648 ≤ n ∧ n ≤ 2147483647 := Iff.rfl
theorem in_i64 (n : Int) : ITy.In ⟨true, 64⟩ n ↔ -9223372036854775808 ≤ n ∧ n ≤ 9223372036854775807 := Iff.rfl
theorem min_le (t : ITy) : t.min ≤ 0 := by
  unfold ITy.min; split
  · exact Int.neg_nonpos_of_nonneg (Int.natCast_nonneg _)
  · exact Int.le_refl _
/-- dividing a number that is not negative by a positive one stays in the type -/
theorem div_in {t : ITy} {a b : Int} {p : Prop} [Decidable p] {α} {x : α} (np : ¬ p) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : t.In a) : (if p ∨ ¬ t.In (a.tdiv b) then none else some x) = some x := by
  refine if_neg fun c => c.elim np fun k => k ⟨Int.le_trans (min_le t) (Int.tdiv_nonneg ha hb), ?_⟩
  exact Int.le_trans (Int.tdiv_le_self b ha) h.2
theorem div_in' {t : ITy} {a b : Int} {p : Prop} [Decidable p] {α} {x : α} (np : ¬ p) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : t.In a) : (if p ∨ ¬ t.In (a / b) then none else some x) = some x :=
  Int.tdiv_eq_ediv_of_nonneg ha ▸ div_in np ha hb h
theorem div_in2 {t : ITy} {a b : Int} {α} {x : α} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : t.In a) : (if t.In (a / b) then some x else none) = some x := by
  have := div_in' (x := x) (p := False) (fun h => h) ha hb h; simpa using this
theorem wrap_in {t : ITy} (b : 0 < t.bits) {n : Int} (h : t.In n) : t.wrap n = n := by
  obtain ⟨sg, bits⟩ := t
  obtain ⟨k, rfl⟩ : ∃ k, bits = k + 1 := ⟨bits - 1, by simp at b; omega⟩
  have p : ((2 ^ (k + 1) : Nat) : Int) = 2 * ((2 ^ k : Nat) : Int) := by rw [Nat.pow_succ]; omega
  have q : (0 : Int) < ((2 ^ k : Nat) : Int) := Int.ofNat_lt.2 (Nat.two_pow_pos k)
  obtain ⟨a, c⟩ := h
  unfold ITy.min at a; unfold ITy.max at c; unfold ITy.wrap ITy.max
  simp only [Nat.add_sub_cancel] at a c ⊢
  rw [p] at *
  generalize ((2 ^ k : Nat) : Int) = m at *
  cases sg with
  | false =>
    simp only [Bool.false_eq_true, if_false, false_and] at a c ⊢
    exact Int.emod_eq_of_lt a (by omega)
  | true =>
    simp only [if_true, true_and] at a c ⊢
    by_cases s : 0 ≤ n
    · rw [Int.emod_eq_of_lt s (by omega), if_neg (by omega)]
    · have e : n % (2 * m) = n + 2 * m := by
        rw [← Int.add_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]
      rw [e, if_pos (by omega)]; omega

/-! ### Bits.  The machine operations, on numbers that are not negative, in terms of `Nat`'s. -/
theorem pat_in {sg : Bool} {b : Nat} {n : Int} (h : 0 ≤ n) (l : n < 2 ^ b) : ITy.pat ⟨sg, b⟩ n = n.toNat := by
  unfold ITy.pat; rw [Int.emod_eq_of_lt h (by rw [Int.natCast_pow]; exact l)]
theorem amt_in {sg : Bool} {b : Nat} {n : Int} (h : 0 ≤ n) (l : n < b) : ITy.amt ⟨sg, b⟩ n = n.toNat := by
  unfold ITy.amt; rw [Int.emod_eq_of_lt h l]
theorem toNat_div (i c : Nat) : ((i : Int) / (no_index (OfNat.ofNat c))).toNat = i / (OfNat.ofNat c) := rfl
theorem toNat_mod (i c : Nat) : ((i : Int) % (no_index (OfNat.ofNat c))).toNat = i % (OfNat.ofNat c) := rfl
theorem tmod_nn {a b : Int} (h : 0 ≤ a) : a.tmod b = a % b := Int.tmod_eq_emod_of_nonneg h
theorem shr_nat (m k : Nat) : (m : Int) / 2 ^ k = ((m >>> k : Nat) : Int) := by
  rw [Nat.shiftRight_eq_div_pow, Int.natCast_ediv, Int.natCast_pow]; rfl
theorem shl_nat (m k : Nat) : (m : Int) * 2 ^ k = ((m <<< k : Nat) : Int) := by
  rw [Nat.shiftLeft_eq, Int.natCast_mul, Int.natCast_pow]; rfl
theorem pat_cast {sg : Bool} {b n : Nat} : ITy.pat ⟨sg, b⟩ (n : Int) = n % 2 ^ b := by
  unfold ITy.pat; rw [← Int.natCast_emod, Int.toNat_natCast]
/-- the bit pattern does not notice wrapping -/
theorem pat_wrap (t : ITy) (n : Int) : t.pat (t.wrap n) = t.pat n := by
  unfold ITy.pat ITy.wrap; simp only; split
  · rw [Int.sub_emod_right, Int.emod_emod]
  · rw [Int.emod_emod]
theorem pat_pow {sg : Bool} {b k : Nat} (h : k < b) : ITy.pat ⟨sg, b⟩ (2 ^ k) = 2 ^ k := by
  have := @pat_cast sg b (2 ^ k)
  rw [Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) h), Int.natCast_pow] at this; exact this
theorem pat_shr {sg : Bool} {b n k : Nat} (h : n < 2 ^ b) : ITy.pat ⟨sg, b⟩ ((n : Int) >>> k) = n >>> k := by
  rw [show (n : Int) >>> k = ((n >>> k : Nat) : Int) from rfl, pat_cast, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) h)]
/-- an unsigned result that fits -/
theorem wrap_nat {b n : Nat} (h : n < 2 ^ b) : ITy.wrap ⟨false, b⟩ (n : Int) = n := by
  unfold ITy.wrap; simp only [Bool.false_eq_true, false_and, if_false]
  exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.2 h)
/-- setting one bit -/
theorem wrap_or_pow {b n k : Nat} (h : n < 2 ^ b) (g : k < b) : ITy.wrap ⟨false, b⟩ ((n ||| 2 ^ k : Nat) : Int) = (n ||| 2 ^ k : Nat) :=
  wrap_nat (Nat.or_lt_two_pow h (Nat.pow_lt_pow_right (by decide) g))
theorem wrap_and {b n k : Nat} (h : n < 2 ^ b) : ITy.wrap ⟨false, b⟩ ((n &&& k : Nat) : Int) = (n &&& k : Nat) :=
  wrap_nat (Nat.lt_of_le_of_lt Nat.and_le_left h)

/-! ### One step of symbolic execution -/
section steps
variable {M : Module} {S : ASpec} {x : Σ f, S.G f} {K : Nat → Cond} {ss : List Stmt} {t : Term}
  {h : Heap Val} {s : Loc'} {w : List Ev}
theorem condAt_code {n l} (hc : S.cut x l = none) (hb : blk M x.1 l = some (ss, t))
    (H : wpK M S x (condAt M S x n) ss t h s w) : condAt M S x (n + 1) l h s w := by
  unfold condAt; rw [hc]; simp only; unfold body; rw [hb]; exact H
theorem condAt_cut {n l I} (hc : S.cut x l = some I) (H : I h s w) : condAt M S x n l h s w := by
  unfold condAt; rw [hc]; exact H
theorem body_code {n l} (hb : blk M x.1 l = some (ss, t))
    (H : wpK M S x (condAt M S x n) ss t h s w) : body M S x (n + 1) l h s w := by
  unfold body; rw [hb]; exact H

/-- the conditions under which `r` evaluates to `v` -/
theorem wp_set {d r} : wpK M S x K (.set d r :: ss) t h s w =
    match evR h s r with | some v => wpK M S x K ss t h (up s d v) w | none => False := by
  conv => lhs; unfold wpK
  simp only [stepS]; cases evR h s r <;> rfl
theorem wp_store {p o} : wpK M S x K (.store p o :: ss) t h s w =
    match s p, evO s o with
    | .ptr a, some v => h (.ptr a) ≠ none ∧ wpK M S x K ss t (hset h a v) s w
    | _, _ => False := by
  conv => lhs; unfold wpK
  simp only [stepS]
  cases s p <;> try rfl
  rename_i a
  cases e : h (.ptr a) <;> cases evO s o <;> simp [e]
theorem wp_dead {d} : wpK M S x K (.dead d :: ss) t h s w = wpK M S x K ss t h (up s d .uninit) w := by
  conv => lhs; unfold wpK
  rfl
theorem wp_goto {l} : wpK M S x K [] (.goto l) h s w = K l h s w := by
  conv => lhs; unfold wpK
  rfl
theorem wp_ret : wpK M S x K [] .ret h s w = S.post x (s 0) h w := by
  conv => lhs; unfold wpK
  rfl
theorem wp_assert {o e l} : wpK M S x K [] (.assert o e l) h s w =
    match evO s o with
    | some (.bool b) => if b = e then K l h s w else S.mp x
    | _ => False := by
  conv => lhs; unfold wpK
  simp only [stepM, stepT]
  cases evO s o with
  | none => rfl
  | some v => cases v <;> try rfl
              rename_i b; by_cases q : b = e <;> simp [q]
/-- choice between successors -/
def sw (n : Int) : List (Int × Nat) → Option Nat → (Nat → Prop) → Prop
  | [], some l, k => k l
  | [], none, _ => False
  | (m, l) :: ts, o, k => if n = m then k l else sw n ts o k
theorem wp_switch {o ts other} : wpK M S x K [] (.switch o ts other) h s w =
    match (evO s o).bind toInt with
    | some n => sw n ts other fun l => K l h s w
    | none => False := by
  conv => lhs; unfold wpK
  simp only [stepM, stepT]
  cases (evO s o).bind toInt with
  | none => rfl
  | some n =>
    simp only
    induction ts with
    | nil => cases other <;> rfl
    | cons p ts i => obtain ⟨m, l⟩ := p; unfold pick sw; by_cases q : n = m <;> simp [q, i]
theorem wp_call {g as d ty l fn vs} (lk : M.lookup g = some fn) (ev : evVals s as = some vs)
    (len : vs.length = fn.nargs)
    (H : CallOK S x g vs h w fun r h' w' => K l h' (up s d r) w') :
    wpK M S x K [] (.call g as d ty l) h s w := by
  have e : stepM M s (.call g as d ty l) = .call g vs d l := by simp only [stepM, lk, ev, len, if_true]
  unfold wpK; rw [e]; exact H
theorem wp_ext {g as d ty l vs} (lk : M.lookup g = none) (ev : evArgs s as = some vs)
    (H : ∀ v n, IsRet ty v n → K l h (up s d v) (w ++ [(g, vs, n)])) :
    wpK M S x K [] (.call g as d ty l) h s w := by
  have e : stepM M s (.call g as d ty l) = .base (.ext g vs d ty l) := by simp only [stepM, lk, stepT, ev]
  unfold wpK; rw [e]; exact H
end steps
theorem sw_bool {b : Bool} {l1 l2 : Nat} {k : Nat → Prop} :
    sw (if b = true then 1 else 0) [(0, l1)] (some l2) k = if b = true then k l2 else k l1 := by
  cases b <;> simp [sw]
theorem ptr_ne_none {a v h} : pt a v h (.ptr a) ≠ none := by rw [pt_same]; nofun

theorem arg1 (v1 : Val) (l) : argL (v1 :: l) 1 = v1 := rfl
theorem arg2 (v1 v2 : Val) (l) : argL (v1 :: v2 :: l) 2 = v2 := rfl
theorem arg3 (v1 v2 v3 : Val) (l) : argL (v1 :: v2 :: v3 :: l) 3 = v3 := rfl
theorem arg4 (v1 v2 v3 v4 : Val) (l) : argL (v1 :: v2 :: v3 :: v4 :: l) 4 = v4 := rfl
theorem arg5 (v1 v2 v3 v4 v5 : Val) (l) : argL (v1 :: v2 :: v3 :: v4 :: v5 :: l) 5 = v5 := rfl
theorem arg6 (v1 v2 v3 v4 v5 v6 : Val) (l) : argL (v1 :: v2 :: v3 :: v4 :: v5 :: v6 :: l) 6 = v6 := rfl
theorem arg7 (v1 v2 v3 v4 v5 v6 v7 : Val) (l) : argL (v1 :: v2 :: v3 :: v4 :: v5 :: v6 :: v7 :: l) 7 = v7 := rfl
theorem arg8 (v1 v2 v3 v4 v5 v6 v7 v8 : Val) (l) : argL (v1 :: v2 :: v3 :: v4 :: v5 :: v6 :: v7 :: v8 :: l) 8 = v8 := rfl
/-- used by rewriting: `refine` or `split` would first try to evaluate `p`, which can run away -/
theorem ite_both {p : Prop} {_ : Decidable p} {a b : Prop} : (if p then a else b) = ((p → a) ∧ (¬ p → b)) := by
  by_cases h : p <;> simp [h]

/-- integer side conditions -/
macro "mir_arith" : tactic => `(tactic|
  first
  | assumption
  | exact Nat.zero_lt_succ _
  | omega
  | (simp only [u8, u16, u32, u64, usize, i8, i16, i32, i64, isize,
      in_u8, in_u16, in_u32, in_u64, in_i8, in_i16, in_i32, in_i64] at *; omega))
/-- drop `wrap` where the result fits -/
macro "mir_wrap" : tactic => `(tactic| simp (disch := mir_arith) only [wrap_in])
/-- compute with explicit stores and memories -/
macro "mir_simp" : tactic => `(tactic|
  simp (disch := first | assumption | omega | (apply Ne.symm; assumption)) [div_in, div_in', div_in2, Int.ofNat_tmod,
    wp_set, wp_store, wp_dead, wp_goto, wp_ret, wp_assert, wp_switch, sw_bool, sw,
    evR, evO, up, arg1, arg2, arg3, arg4, arg5, arg6, arg7, arg8, evBin, evOvf, arith, toInt, evVals, evArgs,
    pt_same, pt_ne, set_same, set_ne, del_same, del_ne, del_empty, diff_empty, diff_pt, hu_empty, hu_pt,
    diff_self, hu_right, elem_in, elem_in', arr_get, arr_set, Int.ofNat_tdiv, tmod_nn, amt_in, toNat_div, toNat_mod, shr_nat, shl_nat, pat_wrap, pat_pow, pat_shr, pat_in,
    wrap_or_pow, wrap_and, Nat.add_zero, arr_ne, arr_set_ne, diff_pt_arr, diff_arr_arr, diff_arr_same, hempty_diff, hu_arr, evL, agg, MIR.tup, nthV])
set_option hygiene false in
/-- one step: enter a block, stop at an annotated one, or split on a condition -/
macro "mir_step" : tactic => `(tactic|
  first
  | (rw [ite_both]; refine And.intro ?_ ?_ <;> intro hc <;> (try mir_wrap) <;>
      (try simp (disch := mir_arith) only [wrap_in] at hc))
  | (refine condAt_cut rfl ?_)
  | (refine condAt_code rfl rfl ?_; try mir_simp)
  | (refine body_code rfl ?_; try mir_simp)
  | (refine wp_call rfl rfl rfl ?_; dsimp only))

/-- run until a call, an annotated block or a return -/
macro "mir_run" : tactic => `(tactic| repeat' mir_step)

/-! ### Stating what is known about locals at a loop head -/
/-- `Has s [(3, v), (4, u)]`: local 3 holds `v` and local 4 holds `u` -/
def Has (s : Loc') : List (Nat × Val) → Prop
  | [] => True
  | (i, v) :: l => s i = v ∧ Has s l
def ups (s : Loc') : List (Nat × Val) → Loc'
  | [] => s
  | (i, v) :: l => up (ups s l) i v
/-- knowing some locals is as good as having just assigned them -/
theorem Has.eq {s : Loc'} : ∀ {l}, Has s l → ups s l = s
  | [], _ => rfl
  | (i, v) :: l, ⟨h, t⟩ => by
    unfold ups; rw [t.eq]
    funext j; unfold up; split
    · rename_i e; rw [e, h]
    · rfl

/-- close a goal about values, memory or integers -/
macro "mir_close" : tactic => `(tactic|
  first
  | assumption
  | rfl
  | mir_arith
  | (refine congrArg Val.int ?_; mir_arith)
  | (refine congrArg Val.bool (decide_eq_decide.2 ?_); mir_arith)
  | (exfalso; mir_arith)
  | (mir_simp; first | done | assumption | rfl | mir_arith))
/-- split conjunctions and close the parts that can be closed; the others are left -/
macro "mir_split" : tactic => `(tactic| repeat' first | mir_close | refine And.intro ?_ ?_)

/-- at a loop head: `mir_loop k`, where `k : Has s [...]`, puts the known locals in and runs the body -/
macro "mir_loop " k:ident : tactic => `(tactic|
  (rw [← Has.eq $k]; clear $k; dsimp only [ups]; mir_run))

set_option hygiene false in
open Lean.Parser.Tactic in
/-- `mir_call γ with pat [S]`: use the callee's specification with auxiliary values `γ`; `pat`
    destructs its postcondition.  Side goals that are not closed automatically are left. -/
macro "mir_call " γ:term " with " p:rintroPat " [" S:ident "]" : tactic => `(tactic| focus
  (refine CallGoal.ok $γ ?_
   apply Exists.intro
   apply CallGoal.mk
   case' pre => dsimp only [$S:ident]; mir_split
   case' sub => repeat first | exact sub_empty _ | exact sub_refl _ | refine sub_pt (by mir_simp) ?_ | refine sub_arr (fun i l => by mir_simp) ?_
   case' cont =>
     intro r k' w' hp
     dsimp only [$S:ident] at hp
     revert hp
     rintro $p
     (try mir_simp)
     mir_run
   case' mp => try dsimp only [$S:ident]
   case' mp => try first | exact id | exact False.elim | exact fun h => h.elim))
/-- `mir_auto [S]`: run, then try to close the remaining goals about the specification `S` -/
macro "mir_auto" " [" S:ident "]" : tactic => `(tactic|
  (mir_run
   all_goals try (exfalso; mir_arith; done)
   all_goals try (dsimp only [$S:ident]; mir_split; done)))
end MIR.Calls
