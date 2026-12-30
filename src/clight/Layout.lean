-- SPDX-License-Identifier: Apache-2.0
/-
  Facts about the layout of structures (`lay` in ClightGen.lean), and memory that is all zeros.
-/
import ClightGen
import Auto
open FailKAT
namespace MIR.Cl
open MIR MIR.Calls
set_option linter.unusedVariables false
set_option linter.deprecated false

/-- the types whose layout is supported -/
def okS (T : Ty) : Bool := okT T
def P2 (a : Nat) : Prop := a = 1 ∨ a = 2 ∨ a = 4 ∨ a = 8
theorem P2.max {a b} (h : P2 a) (g : P2 b) : P2 (max a b) ∧ a ∣ max a b ∧ b ∣ max a b := by
  rcases h with rfl | rfl | rfl | rfl <;> rcases g with rfl | rfl | rfl | rfl <;> simp only [P2] <;> decide
theorem okI_bits {t : ITy} (h : okI t = true) : t.bits = 8 ∨ t.bits = 16 ∨ t.bits = 32 ∨ t.bits = 64 := by
  unfold okI at h; simp only [Bool.or_eq_true, decide_eq_true_eq] at h; omega
theorem esz_P2 {T : Ty} (h : scal T = true) : P2 (esz T) := by
  cases T <;> first | (cases h; done) | skip
  · rcases okI_bits h with e | e | e | e <;> simp [esz, e, P2]
  · exact .inl rfl
  · exact .inr (.inr (.inr rfl))
theorem P2.pos {a} (h : P2 a) : 0 < a := by rcases h with rfl | rfl | rfl | rfl <;> decide
theorem rnd_dvd (d a : Nat) : a ∣ rnd d a := ⟨_, Nat.mul_comm _ _⟩
theorem rnd_le {a : Nat} (d : Nat) (h : 0 < a) : d ≤ rnd d a := by
  unfold rnd
  have e := Nat.div_add_mod (d + a - 1) a; have := Nat.mod_lt (d + a - 1) h
  rw [Nat.mul_comm] at e; omega
/-- arrays whose elements have several cells -/
theorem lay_comp {E : Ty} (f : comp E = true) (n d : Nat) :
    lay (.arr E n) d = (List.range n).flatMap fun i => (lay E 0).map fun p => (d + size E * i + p.1, p.2) := if_pos f
theorem en_comp {E : Ty} (f : comp E = true) (n d : Nat) : en (.arr E n) d = d + size E * n :=
  congrArg (fun x => d + x * n) (if_pos f)
/-- arrays of scalars -/
theorem lay_scal {E : Ty} (f : comp E ≠ true) (n d : Nat) : lay (.arr E n) d = (List.range n).map fun i => (d + esz E * i, E) := if_neg f
theorem en_scal {E : Ty} (f : comp E ≠ true) (n d : Nat) : en (.arr E n) d = d + esz E * n := congrArg (fun x => d + x * n) (if_neg f)
/-- **The layout is sound**: aligned cells of scalar types, in order, without overlap, inside `[d, en T d]`. -/
theorem lay_ok : ∀ (T : Ty) (d : Nat), okT T = true → (isF T = true ∨ al T ∣ d) →
    (∀ q ∈ lay T d, scal q.2 = true ∧ d ≤ q.1 ∧ q.1 + esz q.2 ≤ en T d ∧ esz q.2 ∣ q.1 ∧ esz q.2 ∣ al T) ∧
      (lay T d).Pairwise (fun q r => q.1 + esz q.2 ≤ r.1) ∧ d ≤ en T d ∧ P2 (al T)
  | .int t, d, o, a => ⟨fun q h => by
      cases List.mem_singleton.1 h; exact ⟨o, Nat.le_refl _, Nat.le_refl _, a.resolve_left nofun, Nat.dvd_refl _⟩,
      List.pairwise_singleton _ _, Nat.le_add_right _ _, esz_P2 (T := .int t) o⟩
  | .bool, d, o, a => ⟨fun q h => by
      cases List.mem_singleton.1 h; exact ⟨o, Nat.le_refl _, Nat.le_refl _, a.resolve_left nofun, Nat.dvd_refl _⟩,
      List.pairwise_singleton _ _, Nat.le_add_right _ _, .inl rfl⟩
  | .ptr T, d, o, a => ⟨fun q h => by
      cases List.mem_singleton.1 h; exact ⟨o, Nat.le_refl _, Nat.le_refl _, a.resolve_left nofun, Nat.dvd_refl _⟩,
      List.pairwise_singleton _ _, Nat.le_add_right _ _, .inr (.inr (.inr rfl))⟩
  | .ovf _, _, o, _ => by cases o
  | .unit, _, o, _ => by cases o
  | .enm _ _, _, o, _ => by cases o
  | .vnil, _, o, _ => by cases o
  | .vcons _ _ _, _, o, _ => by cases o
  | .fnil, d, _, _ => ⟨fun _ h => (nomatch h), .nil, Nat.le_refl _, .inl rfl⟩
  | .arr E n, d, o, a => by
    by_cases f : comp E = true
    · -- the elements have several cells: `n` copies of the element's layout, a stride apart
      have a : al E ∣ d := a.resolve_left nofun
      obtain ⟨A1, A2, A3, A4⟩ := lay_ok E 0 o (.inr (Nat.dvd_zero _))
      have r := rnd_le (en E 0) A4.pos
      have dr := rnd_dvd (en E 0) (al E)
      rw [lay_comp f, en_comp f]
      change en E 0 ≤ size E at r
      change al E ∣ size E at dr
      generalize size E = R at r dr ⊢
      refine ⟨fun q h => ?_, ?_, Nat.le_add_right _ _, A4⟩
      · obtain ⟨i, l, h⟩ := List.mem_flatMap.1 h
        obtain ⟨q, h', rfl⟩ := List.mem_map.1 h
        have l := List.mem_range.1 l
        obtain ⟨c1, _, c3, c4, c5⟩ := A1 q h'
        have := Nat.mul_le_mul_left R (show i + 1 ≤ n from l)
        rw [Nat.mul_add] at this
        exact ⟨c1, by dsimp only; omega, by dsimp only; omega, Nat.dvd_add (Nat.dvd_trans c5 (Nat.dvd_add a (Nat.dvd_trans dr (Nat.dvd_mul_right _ _)))) c4, c5⟩
      · refine List.pairwise_flatMap.2 ⟨fun i _ => List.pairwise_map.2 (A2.imp fun h => by dsimp only; omega), List.pairwise_lt_range.imp fun {i j} l q h q' g => ?_⟩
        obtain ⟨q, h', rfl⟩ := List.mem_map.1 h
        obtain ⟨q', _, rfl⟩ := List.mem_map.1 g
        have := (A1 q h').2.2.1
        have := Nat.mul_le_mul_left R (show i + 1 ≤ j from l)
        rw [Nat.mul_add] at this; dsimp only; omega
    have sE : scal E = true := by cases E <;> first | exact o | exact absurd rfl f
    have eE : al E = esz E := by cases E <;> first | rfl | exact absurd rfl f
    have a : esz E ∣ d := eE ▸ (a.resolve_left nofun)
    rw [lay_scal f, en_scal f]
    refine ⟨fun q h => ?_, ?_, Nat.le_add_right _ _, ?_⟩
    · obtain ⟨i, l, rfl⟩ := List.mem_map.1 h
      have l := List.mem_range.1 l
      refine ⟨sE, Nat.le_add_right _ _, ?_, Nat.dvd_add a (Nat.dvd_mul_right _ _), by show esz E ∣ al E; rw [eE]; exact Nat.dvd_refl _⟩
      have := Nat.mul_le_mul_left (esz E) (show i + 1 ≤ n from l)
      rw [Nat.mul_add] at this; show d + esz E * i + esz E ≤ d + esz E * n; omega
    · refine List.pairwise_map.2 (List.pairwise_lt_range.imp fun {i j} l => ?_)
      have := Nat.mul_le_mul_left (esz E) (show i + 1 ≤ j from l)
      rw [Nat.mul_add] at this; show d + esz E * i + esz E ≤ d + esz E * j; omega
    · show P2 (al E); rw [eE]; exact esz_P2 sE
  | .fcons T Ts, d, o, _ => by
    simp only [okT, Bool.and_eq_true] at o
    obtain ⟨⟨o1, o3⟩, o4⟩ := o
    obtain ⟨A1, A2, A3, A4⟩ := lay_ok T 0 o1 (.inr (Nat.dvd_zero _))
    have r1 := rnd_le d A4.pos
    have r2 := rnd_le (en T 0) A4.pos
    obtain ⟨B1, B2, B3, B4⟩ := lay_ok Ts (rnd d (al T) + rnd (en T 0) (al T)) o4 (.inl o3)
    obtain ⟨m1, m2, m3⟩ := A4.max B4
    have B3' : rnd d (al T) + rnd (en T 0) (al T) ≤ en (.fcons T Ts) d := B3
    refine ⟨fun q h => ?_, ?_, by omega, m1⟩
    · rcases List.mem_append.1 h with h | h
      · obtain ⟨q, h', rfl⟩ := List.mem_map.1 h
        obtain ⟨c1, _, c3, c4, c5⟩ := A1 q h'
        refine ⟨c1, ?_, ?_, Nat.dvd_add (Nat.dvd_trans c5 (rnd_dvd _ _)) c4, Nat.dvd_trans c5 m2⟩ <;> dsimp only <;> omega
      · obtain ⟨c1, c2, c3, c4, c5⟩ := B1 q h
        exact ⟨c1, by omega, c3, c4, Nat.dvd_trans c5 m3⟩
    · refine List.pairwise_append.2 ⟨List.pairwise_map.2 (A2.imp fun h => by dsimp only; omega), B2, fun q h r g => ?_⟩
      obtain ⟨q, h', rfl⟩ := List.mem_map.1 h
      have := (A1 q h').2.2.1; have := (B1 r g).2.1
      dsimp only; omega
theorem lay_get {T : Ty} (o : okS T = true) {i x : Nat} {E : Ty} (h : (lay T 0)[i]? = some (x, E)) :
    scal E = true ∧ x + esz E ≤ size T ∧ esz E ∣ x := by
  obtain ⟨A, _, _, p⟩ := lay_ok T 0 o (.inr (Nat.dvd_zero _))
  obtain ⟨a, _, c, d, _⟩ := A _ (List.mem_of_getElem? h)
  exact ⟨a, Nat.le_trans c (rnd_le _ p.pos), d⟩
theorem lay_sep {T : Ty} (o : okS T = true) {i j x y : Nat} {E E' : Ty} (h : (lay T 0)[i]? = some (x, E)) (g : (lay T 0)[j]? = some (y, E')) (l : i < j) :
    x + esz E ≤ y := by
  have := (lay_ok T 0 o (.inr (Nat.dvd_zero _))).2.1
  obtain ⟨l1, e1⟩ := List.getElem?_eq_some_iff.1 h
  obtain ⟨l2, e2⟩ := List.getElem?_eq_some_iff.1 g
  have := List.pairwise_iff_getElem.1 this i j l1 l2 l
  rwa [e1, e2] at this

/-! ## Elements of several cells -/
theorem flat_get {α} {c : Nat} {f : Nat → List α} (hf : ∀ i, (f i).length = c) : ∀ {n i k : Nat}, i < n → k < c →
    ((List.range n).flatMap f)[i * c + k]? = (f i)[k]?
  | 0, _, _, h, _ => by omega
  | n + 1, i, k, h, hk => by
    have len : ((List.range n).flatMap f).length = n * c := by
      rw [List.length_flatMap]; simp [hf, List.map_const']
    rw [List.range_succ, List.flatMap_append]
    by_cases e : i < n
    · have := Nat.mul_le_mul_right c (show i + 1 ≤ n from e)
      rw [Nat.add_mul] at this
      rw [List.getElem?_append_left (by omega)]; exact flat_get hf e hk
    · obtain rfl : i = n := by omega
      rw [List.getElem?_append_right (by omega), len, Nat.add_sub_cancel_left]; simp
/-- the cells of element `i`, among the cells of the array -/
theorem lay_elem {E : Ty} (f : comp E = true) {n i k x : Nat} {F : Ty} (h : i < n) (g : (lay E 0)[k]? = some (x, F)) :
    (lay (.arr E n) 0)[i * cells E + k]? = some (size E * i + x, F) := by
  have l := (List.getElem?_eq_some_iff.1 g).1
  rw [lay_len] at l
  rw [lay_comp f, flat_get (fun i => by rw [List.length_map, lay_len]) h l, List.getElem?_map, g]
  simp

/-! ## Zeros -/
/-- the value of a cell full of zero bytes; a null pointer has no counterpart in Core MIR, so such a
    cell counts as uninitialized -/
def zv : Ty → Val
  | .int _ => .int 0 | .bool => .bool false | _ => .uninit
/-- a `T` full of zeros at address 0 -/
def zeroH (T : Ty) : Heap Val := fun x =>
  match x with | .ptr p => (lay T 0)[p]?.map fun q => zv q.2 | _ => none
/-- cells of the given types, one after another, from address `a` on -/
def zfill : List Ty → Nat → Heap Val → Heap Val
  | [], _, h => h | T :: l, a, h => pt a (zv T) (zfill l (a + 1) h)
/-- the types of the cells -/
def tl (T : Ty) : List Ty := (lay T 0).map Prod.snd
theorem lay_snd : ∀ (T : Ty) (d : Nat), (lay T d).map Prod.snd = tl T
  | .arr E n, d => by
    unfold tl
    by_cases f : comp E = true
    · simp only [lay_comp f, List.map_flatMap, List.map_map]; rfl
    · simp only [lay_scal f, List.map_map]; rfl
  | .fnil, _ => rfl
  | .fcons T Ts, d => by
    unfold tl; simp only [lay, List.map_append, List.map_map]
    rw [lay_snd Ts, lay_snd Ts]; rfl
  | .int _, _ => rfl | .bool, _ => rfl | .ptr _, _ => rfl | .ovf _, _ => rfl | .unit, _ => rfl
  | .enm _ _, _ => rfl | .vnil, _ => rfl | .vcons _ _ _, _ => rfl
theorem tl_cons (T Ts : Ty) : tl (.fcons T Ts) = tl T ++ tl Ts := by
  conv => lhs; unfold tl
  simp only [lay, List.map_append, List.map_map]
  rw [lay_snd Ts]; rfl
theorem tl_ints (t : ITy) (n : Nat) : tl (.arr (.int t) n) = List.replicate n (.int t) := by
  unfold tl; rw [lay_scal (by nofun)]; simp only [List.map_map]
  exact List.eq_replicate_iff.2 ⟨by simp, fun b h => by obtain ⟨_, _, rfl⟩ := List.mem_map.1 h; rfl⟩
theorem zfill_get (l : List Ty) : ∀ a p, zfill l a hempty (.ptr p) = if a ≤ p then l[p - a]?.map zv else none := by
  induction l with
  | nil => intro a p; simp [zfill, hempty]
  | cons T l ih =>
    intro a p; unfold zfill
    by_cases e : p = a
    · subst e; rw [pt_same]; simp
    · rw [pt_ne _ _ e, ih]
      by_cases q : a ≤ p
      · rw [if_pos q, if_pos (by omega), show p - a = (p - (a + 1)) + 1 by omega]; simp
      · rw [if_neg q, if_neg (by omega)]
theorem zeroH_eq (T : Ty) : zeroH T = zfill (tl T) 0 hempty := funext fun x => by
  cases x with
  | ptr p => rw [zfill_get]; simp [zeroH, tl]; rfl
  | _ => 
    have : ∀ l a (x : Val), (∀ p, x ≠ .ptr p) → zfill l a hempty x = none := by
      intro l; induction l with
      | nil => intro a x h; rfl
      | cons T l ih => intro a x h; unfold zfill; exact (if_neg (h a)).trans (ih _ _ h)
    exact (this _ _ _ (fun p h => by cases h)).symm
theorem zfill_app : ∀ (l k : List Ty) (a : Nat) (h : Heap Val), zfill (l ++ k) a h = zfill l a (zfill k (a + l.length) h)
  | [], _, _, _ => rfl
  | T :: l, k, a, h => by
    simp only [List.cons_append, zfill, zfill_app l k, List.length_cons]
    rw [show a + 1 + l.length = a + (l.length + 1) by omega]
theorem zfill_ints (t : ITy) : ∀ (n a : Nat) (h : Heap Val), zfill (List.replicate n (.int t)) a h = arr a n (fun _ => 0) h
  | 0, a, h => funext fun x => by
    cases x <;> simp [zfill, arr]; intro b c; omega
  | n + 1, a, h => by
    rw [List.replicate_succ]; unfold zfill; rw [zfill_ints t n]
    funext x; cases x with
    | ptr p =>
      by_cases e : p = a
      · subst e; rw [pt_same]; simp [arr, zv]
      · rw [pt_ne _ _ e]; simp only [arr]
        by_cases q : a ≤ p ∧ p < a + (n + 1)
        · rw [if_pos q, if_pos (by omega)]
        · rw [if_neg q, if_neg (by omega)]
    | _ => simp [arr, pt]
theorem zeroH_ints (t : ITy) (n : Nat) : zeroH (.arr (.int t) n) = arr 0 n (fun _ => 0) hempty := by
  rw [zeroH_eq, tl_ints, zfill_ints]
end MIR.Cl
