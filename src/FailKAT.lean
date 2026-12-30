-- SPDX-License-Identifier: Apache-2.0
/-
  Embedding FailKAT into ordinary KAT, with failure as a test ("fault states").
  Lean 4, no libraries.  FailKAT is from K. Mamouras, FoSSaCS 2017.

  Main results
    embedding          : FailKAT |- s = t   iff  T s = T t holds in every KAT
    embedding_syntactic: FailKAT |- s = t   iff  KAT |- T s = T t
    tri_eval           : T t evaluates to the matrix [[t_P , t_e * h_e],[0 , 1]]
    tryc_*             : the try-catch axioms, with try-catch defined inside KAT
    atoms_absorb       : forgetful faults satisfy  x * fail <= fail   (FailTKAT)
    collapse           : that law and exact try-catch together force x * w <= w

  Second half: cylindric tests (class CylKAT), assignment, faults that forget variables
    asg_law            : (x := y) b = b[y/x] (x := y), derived from the havoc axioms
    delete_collapse    : a fault world that drops one variable makes all variables equal
    Forgets.catch      : try fail catch q = havoc(l); q
    Forgets.absorb_iff : p is absorbed by the fault iff p changes only variables in l
    Forgets.fail_eq_iff, .dead_store, .handler, handler_strongest
    model_forgets      : a relational model in which all the assumptions hold

  Third part: assignment of arbitrary (possibly partial, self-referential) expressions
    asgE_law, asgE_prog: (x := e) b = b[e/x] (x := e)
    asgE_scratch       : the choice of scratch variable does not matter
    asgE_overwrite, asgE_dead : overwriting and dead stores
    asgC_safe/_fault   : checked assignment, which faults when e has no value
    asgE_model, heap_write : in the store model, asgE evaluates e in the old store

  Fourth part: separating conjunction (class SepKAT) and local reasoning
    frame_rule         : {b} p {e or g}  gives  {b * r} p {e * r or g}, for local p
    Loc.seq/choice/star/while/ite : locality is preserved by every program construct
    Loc.guard/havoc/assign/raise/checked/small : local building blocks
    loc_load/store/free/alloc/assign/panic/checked : the heap model
    incr_small, incr_framed   : a small program verified on one cell, then framed
    no_frame_if_ub_tolerated  : the frame rule fails if memory faults are tolerated
-/
namespace FailKAT

/-! ## Algebras -/

/-- Kleene algebra without `a * 0 = 0`. -/
class WKA (A : Type) extends Add A, Mul A where
  zero : A
  one  : A
  star : A → A
  add_assoc : ∀ a b c : A, a + b + c = a + (b + c)
  add_comm  : ∀ a b : A, a + b = b + a
  add_idem  : ∀ a : A, a + a = a
  zero_add  : ∀ a : A, zero + a = a
  mul_assoc : ∀ a b c : A, a * b * c = a * (b * c)
  one_mul   : ∀ a : A, one * a = a
  mul_one   : ∀ a : A, a * one = a
  add_mul   : ∀ a b c : A, (a + b) * c = a * c + b * c
  mul_add   : ∀ a b c : A, a * (b + c) = a * b + a * c
  zero_mul  : ∀ a : A, zero * a = zero
  star_unfold : ∀ a : A, (one + a * star a) + star a = star a
  star_ind_l  : ∀ a b x : A, (b + a * x) + x = x → star a * b + x = x
  star_ind_r  : ∀ a b x : A, (b + x * a) + x = x → b * star a + x = x
export WKA (star add_assoc add_comm add_idem zero_add mul_assoc one_mul mul_one
  add_mul mul_add zero_mul)

/-- Operations on (names of) tests. Their laws are imposed through `ι` below. -/
class TOps (B : Type) where
  tt : B
  ff : B
  neg : B → B
  and : B → B → B
  or  : B → B → B
open TOps

/-- FailKAT without try-catch: `ffp` is the sort of fail-free elements. -/
class FKAT (A : Type) (B E : outParam Type) [TOps B] extends WKA A where
  ι : B → A
  ι_tt : ι tt = one
  ι_ff : ι ff = zero
  ι_and : ∀ a b, ι (and a b) = ι a * ι b
  ι_or : ∀ a b, ι (or a b) = ι a + ι b
  ι_em : ∀ a, ι a + ι (neg a) = one
  ι_nc : ∀ a, ι a * ι (neg a) = zero
  ι_comm : ∀ a b, ι a * ι b = ι b * ι a
  ffp : A → Prop
  ffp_ι : ∀ b, ffp (ι b)
  ffp_add : ∀ {x y}, ffp x → ffp y → ffp (x + y)
  ffp_mul : ∀ {x y}, ffp x → ffp y → ffp (x * y)
  ffp_star : ∀ {x}, ffp x → ffp (star x)
  ff_mul_zero : ∀ {x}, ffp x → x * zero = zero
  fail : E → A
  fail_mul : ∀ e x, fail e * x = fail e

/-- An ordinary KAT, with the full axiom `a * 0 = 0`. -/
class KAT (K : Type) (B : outParam Type) [TOps B] extends WKA K where
  mul_zero : ∀ a : K, a * zero = zero
  ι : B → K
  ι_tt : ι tt = one
  ι_ff : ι ff = zero
  ι_and : ∀ a b, ι (and a b) = ι a * ι b
  ι_or : ∀ a b, ι (or a b) = ι a + ι b
  ι_em : ∀ a, ι a + ι (neg a) = one
  ι_nc : ∀ a, ι a * ι (neg a) = zero
  ι_comm : ∀ a b, ι a * ι b = ι b * ι a

section order
variable {A : Type} [WKA A]
instance : OfNat A 0 := ⟨WKA.zero⟩
instance : OfNat A 1 := ⟨WKA.one⟩
def le (a b : A) : Prop := a + b = b
infix:50 " ≼ " => le
theorem z_add (a : A) : 0 + a = a := zero_add a
theorem add_z (a : A) : a + 0 = a := by rw [add_comm]; exact zero_add a
theorem o_mul (a : A) : 1 * a = a := one_mul a
theorem mul_o (a : A) : a * 1 = a := mul_one a
theorem z_mul (a : A) : 0 * a = 0 := zero_mul a
instance : Std.Associative (α := A) (· + ·) := ⟨add_assoc⟩
instance : Std.Commutative (α := A) (· + ·) := ⟨add_comm⟩
instance : Std.IdempotentOp (α := A) (· + ·) := ⟨add_idem⟩
instance : Std.Associative (α := A) (· * ·) := ⟨mul_assoc⟩
theorem le_refl (a : A) : a ≼ a := add_idem a
theorem le_trans {a b c : A} (h : a ≼ b) (g : b ≼ c) : a ≼ c := by
  unfold le at *; rw [← g, ← add_assoc, h]
theorem le_antisymm {a b : A} (h : a ≼ b) (g : b ≼ a) : a = b := by
  unfold le at *; rw [← g, add_comm, h]
theorem add_le {a b c : A} (h : a ≼ c) (g : b ≼ c) : a + b ≼ c := by
  unfold le at *; rw [add_assoc, g, h]
theorem le_add_l (a b : A) : a ≼ a + b := by unfold le; ac_rfl
theorem le_add_r (a b : A) : b ≼ a + b := by unfold le; ac_rfl
theorem mul_le_l {a b : A} (c : A) (h : a ≼ b) : c * a ≼ c * b := by
  unfold le at *; rw [← mul_add, h]
theorem mul_le_r {a b : A} (c : A) (h : a ≼ b) : a * c ≼ b * c := by
  unfold le at *; rw [← add_mul, h]
theorem mul_le {a b c d : A} (h : a ≼ b) (g : c ≼ d) : a * c ≼ b * d :=
  le_trans (mul_le_r c h) (mul_le_l b g)
theorem star_unf (a : A) : 1 + a * star a ≼ star a := WKA.star_unfold a
theorem star_l {a b x : A} (h : b + a * x ≼ x) : star a * b ≼ x := WKA.star_ind_l a b x h
theorem star_r {a b x : A} (h : b + x * a ≼ x) : b * star a ≼ x := WKA.star_ind_r a b x h
theorem one_le_star (a : A) : 1 ≼ star a := le_trans (le_add_l _ _) (star_unf a)
theorem mul_star_le (a : A) : a * star a ≼ star a := le_trans (le_add_r _ _) (star_unf a)
theorem le_star (a : A) : a ≼ star a := by
  have := mul_le_l a (one_le_star a); rw [mul_o] at this
  exact le_trans this (mul_star_le a)
theorem star_star_le (a : A) : star a * star a ≼ star a :=
  star_l (add_le (le_refl _) (mul_star_le a))
theorem star_mono {a b : A} (h : a ≼ b) : star a ≼ star b := by
  have := star_l (a := a) (b := 1) (x := star b)
    (add_le (one_le_star b) (le_trans (mul_le_r _ h) (mul_star_le b)))
  rwa [mul_o] at this
/-- If `u` absorbs everything after it, `(x+u)* = x* + x* u`. -/
theorem star_absorb (x u : A) (hu : ∀ t, u * t = u) :
    star (x + u) = star x + star x * u := by
  apply le_antisymm
  · have h : 1 + (x + u) * (star x + star x * u) ≼ star x + star x * u := by
      apply add_le
      · exact le_trans (one_le_star x) (le_add_l _ _)
      · rw [add_mul, hu]
        apply add_le
        · rw [mul_add, ← mul_assoc]
          exact add_le (le_trans (mul_star_le x) (le_add_l _ _))
            (le_trans (mul_le_r _ (mul_star_le x)) (le_add_r _ _))
        · have := mul_le_r u (one_le_star x); rw [o_mul] at this
          exact le_trans this (le_add_r _ _)
    have := star_l h; rwa [mul_o] at this
  · exact add_le (star_mono (le_add_l _ _))
      (le_trans (mul_le (star_mono (le_add_l x u))
        (le_trans (le_add_r x u) (le_star _))) (star_star_le _))
end order

/-! ## Syntax and the FailKAT proof system -/

inductive Tst (P : Type) where
  | prim : P → Tst P
  | tt | ff
  | neg : Tst P → Tst P
  | and : Tst P → Tst P → Tst P
  | or  : Tst P → Tst P → Tst P
instance (P) : TOps (Tst P) := ⟨.tt, .ff, .neg, .and, .or⟩

inductive Tm (S P E : Type) where
  | act : S → Tm S P E
  | tst : Tst P → Tm S P E
  | add : Tm S P E → Tm S P E → Tm S P E
  | mul : Tm S P E → Tm S P E → Tm S P E
  | str : Tm S P E → Tm S P E
  | fail : E → Tm S P E
variable {S P E : Type}
abbrev Tm.zero : Tm S P E := .tst .ff
abbrev Tm.one  : Tm S P E := .tst .tt

/-- syntactically fail-free -/
def FFr : Tm S P E → Prop
  | .act _ => True | .tst _ => True
  | .add s t => FFr s ∧ FFr t | .mul s t => FFr s ∧ FFr t
  | .str s => FFr s | .fail _ => False

open Tm in
/-- `FK s t`: the equation s = t is provable in FailKAT (try-catch-free part).
    For `E = Empty` every term is fail-free and this is exactly KAT. -/
inductive FK : Tm S P E → Tm S P E → Prop
  | refl s : FK s s
  | symm {s t} : FK s t → FK t s
  | trans {s t u} : FK s t → FK t u → FK s u
  | cadd {s s' t t'} : FK s s' → FK t t' → FK (add s t) (add s' t')
  | cmul {s s' t t'} : FK s s' → FK t t' → FK (mul s t) (mul s' t')
  | cstr {s s'} : FK s s' → FK (str s) (str s')
  | add_assoc a b c : FK (add (add a b) c) (add a (add b c))
  | add_comm a b : FK (add a b) (add b a)
  | add_idem a : FK (add a a) a
  | zero_add a : FK (add zero a) a
  | mul_assoc a b c : FK (mul (mul a b) c) (mul a (mul b c))
  | one_mul a : FK (mul one a) a
  | mul_one a : FK (mul a one) a
  | add_mul a b c : FK (mul (add a b) c) (add (mul a c) (mul b c))
  | mul_add a b c : FK (mul a (add b c)) (add (mul a b) (mul a c))
  | zero_mul a : FK (mul zero a) zero
  | star_unfold a : FK (add (add one (mul a (str a))) (str a)) (str a)
  | star_ind_l a b x : FK (add (add b (mul a x)) x) x → FK (add (mul (str a) b) x) x
  | star_ind_r a b x : FK (add (add b (mul x a)) x) x → FK (add (mul b (str a)) x) x
  | t_and a b : FK (tst (.and a b)) (mul (tst a) (tst b))
  | t_or a b : FK (tst (.or a b)) (add (tst a) (tst b))
  | t_em a : FK (add (tst a) (tst (.neg a))) one
  | t_nc a : FK (mul (tst a) (tst (.neg a))) zero
  | t_comm a b : FK (mul (tst a) (tst b)) (mul (tst b) (tst a))
  | ff_mul_zero a : FFr a → FK (mul a zero) zero
  | fail_mul e a : FK (mul (fail e) a) (fail e)

section eval
variable {B : Type} [TOps B]
def evT (vp : P → B) : Tst P → B
  | .prim p => vp p | .tt => tt | .ff => ff
  | .neg a => neg (evT vp a) | .and a b => and (evT vp a) (evT vp b)
  | .or a b => or (evT vp a) (evT vp b)
variable {A : Type} [FKAT A B E]
def ev (va : S → A) (vp : P → B) : Tm S P E → A
  | .act a => va a | .tst b => FKAT.ι (evT vp b)
  | .add s t => ev va vp s + ev va vp t | .mul s t => ev va vp s * ev va vp t
  | .str s => star (ev va vp s) | .fail e => FKAT.fail e
theorem ev_ff (va : S → A) (vp : P → B) (hva : ∀ a, FKAT.ffp (va a)) :
    ∀ t : Tm S P E, FFr t → FKAT.ffp (ev va vp t)
  | .act a, _ => hva a | .tst b, _ => FKAT.ffp_ι _
  | .add s t, h => FKAT.ffp_add (ev_ff va vp hva s h.1) (ev_ff va vp hva t h.2)
  | .mul s t, h => FKAT.ffp_mul (ev_ff va vp hva s h.1) (ev_ff va vp hva t h.2)
  | .str s, h => FKAT.ffp_star (ev_ff va vp hva s h)
  | .fail _, h => h.elim
/-- Soundness of the proof system. -/
theorem sound (va : S → A) (vp : P → B) (hva : ∀ a, FKAT.ffp (va a))
    {s t : Tm S P E} (h : FK s t) : ev va vp s = ev va vp t := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ i j => exact i.trans j
  | cadd _ _ i j => simp only [ev, i, j]
  | cmul _ _ i j => simp only [ev, i, j]
  | cstr _ i => simp only [ev, i]
  | add_assoc => exact add_assoc _ _ _
  | add_comm => exact add_comm _ _
  | add_idem => exact add_idem _
  | zero_add => simp only [ev, evT, FKAT.ι_ff]; exact zero_add _
  | mul_assoc => exact mul_assoc _ _ _
  | one_mul => simp only [ev, evT, FKAT.ι_tt]; exact one_mul _
  | mul_one => simp only [ev, evT, FKAT.ι_tt]; exact mul_one _
  | add_mul => exact add_mul _ _ _
  | mul_add => exact mul_add _ _ _
  | zero_mul => simp only [ev, evT, FKAT.ι_ff]; exact zero_mul _
  | star_unfold => simp only [ev, evT, FKAT.ι_tt]; exact WKA.star_unfold _
  | star_ind_l _ _ _ _ i => exact WKA.star_ind_l _ _ _ i
  | star_ind_r _ _ _ _ i => exact WKA.star_ind_r _ _ _ i
  | t_and => exact FKAT.ι_and _ _
  | t_or => exact FKAT.ι_or _ _
  | t_em => simp only [ev, evT, FKAT.ι_tt]; exact FKAT.ι_em _
  | t_nc => simp only [ev, evT, FKAT.ι_ff]; exact FKAT.ι_nc _
  | t_comm => exact FKAT.ι_comm _ _
  | ff_mul_zero a ha =>
      simp only [ev, evT, FKAT.ι_ff]; exact FKAT.ff_mul_zero (ev_ff va vp hva a ha)
  | fail_mul => exact FKAT.fail_mul _ _
end eval

/-! ## Term models -/

def stp (S P E : Type) : Setoid (Tm S P E) := ⟨FK, .refl, .symm, .trans⟩
def Q (S P E : Type) := Quotient (stp S P E)
abbrev cls (t : Tm S P E) : Q S P E := Quotient.mk (stp S P E) t
theorem cls_eq {s t : Tm S P E} : cls s = cls t ↔ FK s t :=
  ⟨fun h => Quotient.exact (s := stp S P E) h, fun h => Quotient.sound (s := stp S P E) h⟩

instance : FKAT (Q S P E) (Tst P) E where
  add := Quotient.lift₂ (fun s t => cls (.add s t)) (fun _ _ _ _ h g => cls_eq.2 (.cadd h g))
  mul := Quotient.lift₂ (fun s t => cls (.mul s t)) (fun _ _ _ _ h g => cls_eq.2 (.cmul h g))
  star := Quotient.lift (fun s => cls (.str s)) (fun _ _ h => cls_eq.2 (.cstr h))
  zero := cls .zero
  one := cls .one
  add_assoc := by rintro ⟨a⟩ ⟨b⟩ ⟨c⟩; exact cls_eq.2 (.add_assoc a b c)
  add_comm := by rintro ⟨a⟩ ⟨b⟩; exact cls_eq.2 (.add_comm a b)
  add_idem := by rintro ⟨a⟩; exact cls_eq.2 (.add_idem a)
  zero_add := by rintro ⟨a⟩; exact cls_eq.2 (.zero_add a)
  mul_assoc := by rintro ⟨a⟩ ⟨b⟩ ⟨c⟩; exact cls_eq.2 (.mul_assoc a b c)
  one_mul := by rintro ⟨a⟩; exact cls_eq.2 (.one_mul a)
  mul_one := by rintro ⟨a⟩; exact cls_eq.2 (.mul_one a)
  add_mul := by rintro ⟨a⟩ ⟨b⟩ ⟨c⟩; exact cls_eq.2 (.add_mul a b c)
  mul_add := by rintro ⟨a⟩ ⟨b⟩ ⟨c⟩; exact cls_eq.2 (.mul_add a b c)
  zero_mul := by rintro ⟨a⟩; exact cls_eq.2 (.zero_mul a)
  star_unfold := by rintro ⟨a⟩; exact cls_eq.2 (.star_unfold a)
  star_ind_l := by rintro ⟨a⟩ ⟨b⟩ ⟨x⟩ h; exact cls_eq.2 (.star_ind_l a b x (cls_eq.1 h))
  star_ind_r := by rintro ⟨a⟩ ⟨b⟩ ⟨x⟩ h; exact cls_eq.2 (.star_ind_r a b x (cls_eq.1 h))
  ι b := cls (.tst b)
  ι_tt := rfl
  ι_ff := rfl
  ι_and a b := cls_eq.2 (.t_and a b)
  ι_or a b := cls_eq.2 (.t_or a b)
  ι_em a := cls_eq.2 (.t_em a)
  ι_nc a := cls_eq.2 (.t_nc a)
  ι_comm a b := cls_eq.2 (.t_comm a b)
  ffp x := ∃ t, FFr t ∧ x = cls t
  ffp_ι b := ⟨.tst b, trivial, rfl⟩
  ffp_add := by rintro _ _ ⟨s, hs, rfl⟩ ⟨t, ht, rfl⟩; exact ⟨.add s t, ⟨hs, ht⟩, rfl⟩
  ffp_mul := by rintro _ _ ⟨s, hs, rfl⟩ ⟨t, ht, rfl⟩; exact ⟨.mul s t, ⟨hs, ht⟩, rfl⟩
  ffp_star := by rintro _ ⟨s, hs, rfl⟩; exact ⟨.str s, hs, rfl⟩
  ff_mul_zero := by rintro _ ⟨s, hs, rfl⟩; exact cls_eq.2 (.ff_mul_zero s hs)
  fail e := cls (.fail e)
  fail_mul := by rintro e ⟨a⟩; exact cls_eq.2 (.fail_mul e a)

theorem evT_id (b : Tst P) : evT Tst.prim b = b := by
  induction b with
  | prim | tt | ff => rfl
  | neg _ i => simp only [evT, i]; rfl
  | and _ _ i j => simp only [evT, i, j]; rfl
  | or _ _ i j => simp only [evT, i, j]; rfl
theorem ev_cls (t : Tm S P E) : ev (fun a => cls (.act a)) Tst.prim t = cls t := by
  induction t with
  | act | fail => rfl
  | tst b => simp only [ev, evT_id]; rfl
  | add _ _ i j => simp only [ev, i, j]; rfl
  | mul _ _ i j => simp only [ev, i, j]; rfl
  | str _ i => simp only [ev, i]; rfl

/-! ## KATs as FailKATs with no exceptions, and fail-free parts as KATs -/

instance ofKAT {K B : Type} [TOps B] [i : KAT K B] : FKAT K B Empty :=
  { i with ffp := fun _ => True, ffp_ι := fun _ => trivial, ffp_add := fun _ _ => trivial
           ffp_mul := fun _ _ => trivial, ffp_star := fun _ => trivial
           ff_mul_zero := fun _ => i.mul_zero _, fail := nofun, fail_mul := nofun }

def FFpart (A : Type) {B E : Type} [TOps B] [FKAT A B E] := {x : A // FKAT.ffp x}
instance {A B E : Type} [TOps B] [i : FKAT A B E] : KAT (FFpart A) B where
  add x y := ⟨x.1 + y.1, i.ffp_add x.2 y.2⟩
  mul x y := ⟨x.1 * y.1, i.ffp_mul x.2 y.2⟩
  star x := ⟨star x.1, i.ffp_star x.2⟩
  zero := ⟨i.zero, i.ι_ff ▸ i.ffp_ι ff⟩
  one := ⟨i.one, i.ι_tt ▸ i.ffp_ι tt⟩
  add_assoc _ _ _ := Subtype.ext (add_assoc _ _ _)
  add_comm _ _ := Subtype.ext (add_comm _ _)
  add_idem _ := Subtype.ext (add_idem _)
  zero_add _ := Subtype.ext (zero_add _)
  mul_assoc _ _ _ := Subtype.ext (mul_assoc _ _ _)
  one_mul _ := Subtype.ext (one_mul _)
  mul_one _ := Subtype.ext (mul_one _)
  add_mul _ _ _ := Subtype.ext (add_mul _ _ _)
  mul_add _ _ _ := Subtype.ext (mul_add _ _ _)
  zero_mul _ := Subtype.ext (zero_mul _)
  star_unfold _ := Subtype.ext (i.star_unfold _)
  star_ind_l _ _ _ h := Subtype.ext (i.star_ind_l _ _ _ (congrArg Subtype.val h))
  star_ind_r _ _ _ h := Subtype.ext (i.star_ind_r _ _ _ (congrArg Subtype.val h))
  mul_zero x := Subtype.ext (i.ff_mul_zero x.2)
  ι b := ⟨i.ι b, i.ffp_ι b⟩
  ι_tt := Subtype.ext i.ι_tt
  ι_ff := Subtype.ext i.ι_ff
  ι_and _ _ := Subtype.ext (i.ι_and _ _)
  ι_or _ _ := Subtype.ext (i.ι_or _ _)
  ι_em _ := Subtype.ext (i.ι_em _)
  ι_nc _ := Subtype.ext (i.ι_nc _)
  ι_comm _ _ := Subtype.ext (i.ι_comm _ _)

/-! ## Programs inside a KAT: `F * p = F` -/

section programs
variable {M B : Type} [TOps B] [KAT M B] (k : B)
/-- ok states -/
def ok : M := KAT.ι k
/-- fault states -/
def flt : M := KAT.ι (neg k)
theorem ok_add : (ok k : M) + flt k = 1 := KAT.ι_em k
theorem flt_add : (flt k : M) + ok k = 1 := by rw [add_comm]; exact ok_add k
theorem mul_z (a : M) : a * 0 = 0 := KAT.mul_zero a
theorem ok_flt : (ok k : M) * flt k = 0 := KAT.ι_nc k
theorem flt_ok : (flt k : M) * ok k = 0 := (KAT.ι_comm _ _).trans (KAT.ι_nc k)
theorem ok_ok : (ok k : M) * ok k = ok k := by
  have : (ok k : M) * (ok k + flt k) = ok k := by rw [ok_add, mul_o]
  rwa [mul_add, ok_flt, add_z] at this
theorem flt_flt : (flt k : M) * flt k = flt k := by
  have : (flt k : M) * (ok k + flt k) = flt k := by rw [ok_add, mul_o]
  rwa [mul_add, flt_ok, z_add] at this
theorem flt_le_one : (flt k : M) ≼ 1 := by rw [← ok_add k]; exact le_add_r _ _

/-- run `x` from ok states; do nothing from fault states -/
def lift (x : M) : M := flt k + ok k * x
theorem flt_lift (x : M) : flt k * lift k x = flt k := by
  unfold lift; rw [mul_add, flt_flt, ← mul_assoc, flt_ok, z_mul, add_z]
/-- programs = elements that leave fault states alone -/
abbrev Prog := {p : M // flt k * p = flt k}
theorem prog_split (p : M) (h : flt k * p = flt k) : p = flt k + ok k * p := by
  have : (flt k + ok k) * p = p := by rw [flt_add, o_mul]
  rw [add_mul, h] at this; exact this.symm
/-- `flt` is the least program -/
theorem flt_least (p : M) (h : flt k * p = flt k) : flt k ≼ p := by
  have := mul_le_r p (flt_le_one (M := M) k); rwa [h, o_mul] at this
theorem lift_mul (x y : M) (h : ok k * x = ok k * x * ok k) :
    lift k x * lift k y = lift k (x * y) := by
  unfold lift
  rw [add_mul, mul_add, mul_add, flt_flt, ← mul_assoc (flt k), flt_ok, z_mul, add_z,
    ← mul_assoc (ok k * x) (ok k) y, ← h, h, mul_assoc (ok k * x), ok_flt, mul_z, z_add,
    ← h, mul_assoc]
theorem lift_add (x y : M) : lift k x + lift k y = lift k (x + y) := by
  unfold lift; rw [mul_add]; ac_rfl

/-- **Theorem 1.** Programs of any KAT form a FailKAT whose zero is the fault test. -/
@[reducible] def progFKAT (u : E → M) : FKAT (Prog (M := M) k) B E where
  add p q := ⟨p.1 + q.1, by rw [mul_add, p.2, q.2, add_idem]⟩
  mul p q := ⟨p.1 * q.1, by rw [← mul_assoc, p.2, q.2]⟩
  star p := ⟨star p.1, le_antisymm
    (star_r (by rw [p.2, add_idem]; exact le_refl _))
    (by have := mul_le_l (flt k) (one_le_star p.1); rwa [mul_o] at this)⟩
  zero := ⟨flt k, flt_flt k⟩
  one := ⟨1, mul_o _⟩
  add_assoc _ _ _ := Subtype.ext (add_assoc _ _ _)
  add_comm _ _ := Subtype.ext (add_comm _ _)
  add_idem _ := Subtype.ext (add_idem _)
  zero_add p := Subtype.ext (flt_least k p.1 p.2)
  mul_assoc _ _ _ := Subtype.ext (mul_assoc _ _ _)
  one_mul _ := Subtype.ext (one_mul _)
  mul_one _ := Subtype.ext (mul_one _)
  add_mul _ _ _ := Subtype.ext (add_mul _ _ _)
  mul_add _ _ _ := Subtype.ext (mul_add _ _ _)
  zero_mul p := Subtype.ext p.2
  star_unfold _ := Subtype.ext (WKA.star_unfold _)
  star_ind_l _ _ _ h := Subtype.ext (WKA.star_ind_l _ _ _ (congrArg Subtype.val h))
  star_ind_r _ _ _ h := Subtype.ext (WKA.star_ind_r _ _ _ (congrArg Subtype.val h))
  ι b := ⟨lift k (KAT.ι b), flt_lift k _⟩
  ι_tt := Subtype.ext (by
    show lift k _ = (1 : M); rw [KAT.ι_tt]; unfold lift
    exact (congrArg (flt k + ·) (mul_o (ok k))).trans (flt_add k))
  ι_ff := Subtype.ext (by
    show lift k _ = flt k; rw [KAT.ι_ff]; unfold lift
    exact (congrArg (flt k + ·) (mul_z (ok k))).trans (add_z _))
  ι_and a b := Subtype.ext (by
    show lift k _ = lift k _ * lift k _
    rw [KAT.ι_and, lift_mul]
    unfold ok; rw [mul_assoc, KAT.ι_comm a k, ← mul_assoc]
    exact congrArg (· * _) (ok_ok k).symm)
  ι_or a b := Subtype.ext (by
    show lift k _ = lift k _ + lift k _; rw [KAT.ι_or, lift_add])
  ι_em a := Subtype.ext (by
    show lift k _ + lift k _ = (1 : M); rw [lift_add, KAT.ι_em]; unfold lift
    exact (congrArg (flt k + ·) (mul_o (ok k))).trans (flt_add k))
  ι_nc a := Subtype.ext (by
    show lift k _ * lift k _ = flt k
    rw [lift_mul, KAT.ι_nc]
    · unfold lift; exact (congrArg (flt k + ·) (mul_z (ok k))).trans (add_z _)
    · unfold ok; rw [mul_assoc, KAT.ι_comm a k, ← mul_assoc]
      exact congrArg (· * _) (ok_ok k).symm)
  ι_comm a b := Subtype.ext (by
    have h : ∀ c : B, (ok k : M) * KAT.ι c = ok k * KAT.ι c * ok k := fun c => by
      unfold ok; rw [mul_assoc, KAT.ι_comm c k, ← mul_assoc]
      exact congrArg (· * _) (ok_ok k).symm
    show lift k _ * lift k _ = lift k _ * lift k _
    rw [lift_mul _ _ _ (h a), lift_mul _ _ _ (h b), KAT.ι_comm])
  ffp p := p.1 * flt k = flt k
  ffp_ι b := by
    show lift k _ * flt k = flt k
    unfold lift flt ok
    rw [add_mul, mul_assoc, KAT.ι_comm b, ← mul_assoc]
    have h1 := ok_flt (M := M) k; have h2 := flt_flt (M := M) k
    unfold ok flt at h1 h2; rw [h1, h2, z_mul, add_z]
  ffp_add {p q} h g := by show (p.1 + q.1) * _ = _; rw [add_mul, h, g, add_idem]
  ffp_mul {p q} h g := by show p.1 * q.1 * _ = _; rw [mul_assoc, g, h]
  ffp_star {p} h := by
    show star p.1 * _ = _
    apply le_antisymm
    · exact star_l (by rw [h, add_idem]; exact le_refl _)
    · have := mul_le_r (flt k) (one_le_star p.1); rwa [o_mul] at this
  ff_mul_zero h := Subtype.ext h
  fail e := ⟨lift k (u e * flt k), flt_lift k _⟩
  fail_mul e p := Subtype.ext (by
    show lift k _ * p.1 = lift k _
    unfold lift; rw [add_mul, p.2, mul_assoc, mul_assoc, p.2])
end programs

/-! ## The translation -/

/-- `inl` = old symbols, `inr` = new ones: one test `k` ("ok"), one action per exception. -/
def TT : Tst P → Tst (P ⊕ Unit)
  | .prim p => .prim (.inl p) | .tt => .tt | .ff => .ff | .neg a => .neg (TT a)
  | .and a b => .and (TT a) (TT b) | .or a b => .or (TT a) (TT b)
abbrev kT : Tm (S ⊕ E) (P ⊕ Unit) Empty := .tst (.prim (.inr ()))
abbrev fT : Tm (S ⊕ E) (P ⊕ Unit) Empty := .tst (.neg (.prim (.inr ())))
/-- a ↦ F + k a k,  b ↦ F + k b,  fail e ↦ F + k u_e F  (F = ¬k); homomorphic elsewhere -/
def T : Tm S P E → Tm (S ⊕ E) (P ⊕ Unit) Empty
  | .act a => .add fT (.mul kT (.mul (.act (.inl a)) kT))
  | .tst b => .add fT (.mul kT (.tst (TT b)))
  | .fail e => .add fT (.mul kT (.mul (.act (.inr e)) fT))
  | .add s t => .add (T s) (T t)
  | .mul s t => .mul (T s) (T t)
  | .str s => .str (T s)

theorem evT_TT {B : Type} [TOps B] (vp : P ⊕ Unit → B) (b : Tst P) :
    evT vp (TT b) = evT (fun p => vp (.inl p)) b := by
  induction b with
  | prim | tt | ff => rfl
  | neg _ i => simp only [TT, evT, i]
  | and _ _ i j => simp only [TT, evT, i, j]
  | or _ _ i j => simp only [TT, evT, i, j]

section sound
variable {M B : Type} [TOps B] [KAT M B]
/-- T t computes t in the FailKAT of programs. -/
theorem ev_T (va : S ⊕ E → M) (vp : P ⊕ Unit → B) (t : Tm S P E) :
    ev va vp (T t) =
    (letI := progFKAT (vp (.inr ())) (fun e => va (.inr e))
     ev (A := Prog (M := M) (vp (.inr ())))
      (fun a => ⟨lift _ (va (.inl a) * ok (vp (.inr ()))), flt_lift _ _⟩)
      (fun p => vp (.inl p)) t).1 := by
  induction t with
  | act | fail => rfl
  | tst b => simp only [T, ev, evT_TT]; rfl
  | add _ _ i j => simp only [T, ev, i, j]; rfl
  | mul _ _ i j => simp only [T, ev, i, j]; rfl
  | str _ i => simp only [T, ev, i]; rfl
theorem T_sound {s t : Tm S P E} (h : FK s t) (va : S ⊕ E → M) (vp : P ⊕ Unit → B) :
    ev va vp (T s) = ev va vp (T t) := by
  rw [ev_T, ev_T]
  letI := progFKAT (M := M) (vp (.inr ())) (fun e => va (.inr e))
  refine congrArg Subtype.val (sound _ _ (fun a => ?_) h)
  show lift _ _ * flt _ = flt _
  unfold lift
  rw [add_mul, flt_flt, mul_assoc, mul_assoc, ok_flt, mul_z, mul_z, add_z]
end sound

/-! ## The triangular KAT:  [[x, φ], [0, δ]]  with δ diagonal -/

@[ext] structure Tri (K E : Type) where
  x : K
  φ : E → K
  δ : E → K

instance {B : Type} [TOps B] : TOps (B × Bool) where
  tt := (tt, true)
  ff := (ff, false)
  neg p := (neg p.1, !p.2)
  and p q := (and p.1 q.1, p.2 && q.2)
  or p q := (or p.1 q.1, p.2 || q.2)

section tri
variable {K B : Type} [TOps B] [KAT K B]
def bit (b : Bool) : K := if b then 1 else 0
/-- **Theorem 2.** This is a full KAT, including `a * 0 = 0`. -/
instance : KAT (Tri K E) (B × Bool) where
  add p q := ⟨p.x + q.x, fun e => p.φ e + q.φ e, fun e => p.δ e + q.δ e⟩
  mul p q := ⟨p.x * q.x, fun e => p.x * q.φ e + p.φ e * q.δ e, fun e => p.δ e * q.δ e⟩
  zero := ⟨0, fun _ => 0, fun _ => 0⟩
  one := ⟨1, fun _ => 0, fun _ => 1⟩
  star p := ⟨star p.x, fun e => star p.x * (p.φ e * star (p.δ e)), fun e => star (p.δ e)⟩
  add_assoc _ _ _ := Tri.ext (add_assoc _ _ _) (funext fun _ => add_assoc _ _ _)
    (funext fun _ => add_assoc _ _ _)
  add_comm _ _ := Tri.ext (add_comm _ _) (funext fun _ => add_comm _ _)
    (funext fun _ => add_comm _ _)
  add_idem _ := Tri.ext (add_idem _) (funext fun _ => add_idem _) (funext fun _ => add_idem _)
  zero_add _ := Tri.ext (z_add _) (funext fun _ => z_add _) (funext fun _ => z_add _)
  mul_assoc p q r := Tri.ext (mul_assoc _ _ _)
    (funext fun e => by
      show p.x * q.x * r.φ e + (p.x * q.φ e + p.φ e * q.δ e) * r.δ e
        = p.x * (q.x * r.φ e + q.φ e * r.δ e) + p.φ e * (q.δ e * r.δ e)
      simp only [add_mul, mul_add, mul_assoc, add_assoc])
    (funext fun _ => mul_assoc _ _ _)
  one_mul p := Tri.ext (o_mul _)
    (funext fun e => by show 1 * p.φ e + 0 * p.δ e = _; rw [o_mul, z_mul, add_z])
    (funext fun _ => o_mul _)
  mul_one p := Tri.ext (mul_o _)
    (funext fun e => by show p.x * 0 + p.φ e * 1 = _; rw [mul_z, mul_o, z_add])
    (funext fun _ => mul_o _)
  add_mul p q r := Tri.ext (add_mul _ _ _)
    (funext fun e => by
      show (p.x + q.x) * r.φ e + (p.φ e + q.φ e) * r.δ e
        = (p.x * r.φ e + p.φ e * r.δ e) + (q.x * r.φ e + q.φ e * r.δ e)
      rw [add_mul, add_mul]; ac_rfl)
    (funext fun _ => add_mul _ _ _)
  mul_add p q r := Tri.ext (mul_add _ _ _)
    (funext fun e => by
      show p.x * (q.φ e + r.φ e) + p.φ e * (q.δ e + r.δ e)
        = (p.x * q.φ e + p.φ e * q.δ e) + (p.x * r.φ e + p.φ e * r.δ e)
      rw [mul_add, mul_add]; ac_rfl)
    (funext fun _ => mul_add _ _ _)
  zero_mul p := Tri.ext (z_mul _)
    (funext fun e => by show 0 * p.φ e + 0 * p.δ e = _; rw [z_mul, z_mul, z_add])
    (funext fun _ => z_mul _)
  mul_zero p := Tri.ext (mul_z _)
    (funext fun e => by show p.x * 0 + p.φ e * 0 = _; rw [mul_z, mul_z, z_add])
    (funext fun _ => mul_z _)
  star_unfold p := Tri.ext (star_unf _)
    (funext fun e => by
      show (0 + (p.x * (star p.x * (p.φ e * star (p.δ e))) + p.φ e * star (p.δ e)))
        ≼ star p.x * (p.φ e * star (p.δ e))
      rw [z_add]
      apply add_le
      · rw [← mul_assoc]; exact mul_le_r _ (mul_star_le _)
      · have := mul_le_r (p.φ e * star (p.δ e)) (one_le_star p.x); rwa [o_mul] at this)
    (funext fun _ => star_unf _)
  star_ind_l a b y h := by
    have h1 : b.x + a.x * y.x ≼ y.x := congrArg Tri.x h
    have h2 : ∀ e, b.φ e + (a.x * y.φ e + a.φ e * y.δ e) ≼ y.φ e :=
      fun e => congrFun (congrArg Tri.φ h) e
    have h3 : ∀ e, b.δ e + a.δ e * y.δ e ≼ y.δ e := fun e => congrFun (congrArg Tri.δ h) e
    refine Tri.ext (star_l h1) (funext fun e => ?_) (funext fun e => star_l (h3 e))
    show star a.x * b.φ e + star a.x * (a.φ e * star (a.δ e)) * b.δ e ≼ y.φ e
    have h4 : a.φ e * (star (a.δ e) * b.δ e) ≼ a.φ e * y.δ e := mul_le_l _ (star_l (h3 e))
    rw [mul_assoc, ← mul_add, mul_assoc]
    refine star_l (add_le (add_le ?_ ?_) ?_)
    · exact le_trans (le_add_l _ _) (h2 e)
    · exact le_trans h4 (le_trans (le_trans (le_add_r _ _) (le_add_r _ _)) (h2 e))
    · exact le_trans (le_trans (le_add_l _ _) (le_add_r _ _)) (h2 e)
  star_ind_r a b y h := by
    have h1 : b.x + y.x * a.x ≼ y.x := congrArg Tri.x h
    have h2 : ∀ e, b.φ e + (y.x * a.φ e + y.φ e * a.δ e) ≼ y.φ e :=
      fun e => congrFun (congrArg Tri.φ h) e
    have h3 : ∀ e, b.δ e + y.δ e * a.δ e ≼ y.δ e := fun e => congrFun (congrArg Tri.δ h) e
    refine Tri.ext (star_r h1) (funext fun e => ?_) (funext fun e => star_r (h3 e))
    show b.x * (star a.x * (a.φ e * star (a.δ e))) + b.φ e * star (a.δ e) ≼ y.φ e
    rw [← mul_assoc, ← mul_assoc, ← add_mul]
    refine star_r (add_le (add_le ?_ ?_) ?_)
    · exact le_trans (mul_le_r _ (star_r h1))
        (le_trans (le_trans (le_add_l _ _) (le_add_r _ _)) (h2 e))
    · exact le_trans (le_add_l _ _) (h2 e)
    · exact le_trans (le_trans (le_add_r _ _) (le_add_r _ _)) (h2 e)
  ι b := ⟨KAT.ι b.1, fun _ => 0, fun _ => bit b.2⟩
  ι_tt := Tri.ext KAT.ι_tt rfl rfl
  ι_ff := Tri.ext KAT.ι_ff rfl rfl
  ι_and a b := Tri.ext (KAT.ι_and _ _)
    (funext fun e => by show (0:K) = KAT.ι a.1 * 0 + 0 * bit b.2; rw [mul_z, z_mul, z_add])
    (funext fun e => by
      show (bit (a.2 && b.2) : K) = bit a.2 * bit b.2
      cases a.2 <;> cases b.2 <;> simp [bit, z_mul, o_mul])
  ι_or a b := Tri.ext (KAT.ι_or _ _) (funext fun _ => (z_add _).symm)
    (funext fun e => by
      show (bit (a.2 || b.2) : K) = bit a.2 + bit b.2
      cases a.2 <;> cases b.2 <;> simp [bit, z_add, add_z, add_idem])
  ι_em a := Tri.ext (KAT.ι_em _) (funext fun _ => z_add _)
    (funext fun e => by
      show (bit a.2 : K) + bit (!a.2) = 1
      cases a.2 <;> simp [bit, z_add, add_z])
  ι_nc a := Tri.ext (KAT.ι_nc _)
    (funext fun e => by
      show KAT.ι a.1 * 0 + 0 * bit (!a.2) = (0:K); rw [mul_z, z_mul, z_add])
    (funext fun e => by
      show (bit a.2 : K) * bit (!a.2) = 0
      cases a.2 <;> simp [bit, z_mul, o_mul])
  ι_comm a b := Tri.ext (KAT.ι_comm _ _)
    (funext fun e => by
      show KAT.ι a.1 * 0 + 0 * bit b.2 = KAT.ι b.1 * 0 + 0 * (bit a.2 : K)
      simp only [mul_z, z_mul])
    (funext fun e => by
      show (bit a.2 : K) * bit b.2 = bit b.2 * bit a.2
      cases a.2 <;> cases b.2 <;> simp [bit, z_mul, o_mul])
end tri

/-! ## Components of a term -/

/-- normal part -/
def nP : Tm S P E → Tm S P E
  | .act a => .act a | .tst b => .tst b | .fail _ => .zero
  | .add s t => .add (nP s) (nP t) | .mul s t => .mul (nP s) (nP t) | .str s => .str (nP s)
/-- what runs before failing with e -/
def nE [DecidableEq E] (e : E) : Tm S P E → Tm S P E
  | .act _ => .zero | .tst _ => .zero | .fail d => if d = e then .one else .zero
  | .add s t => .add (nE e s) (nE e t)
  | .mul s t => .add (.mul (nP s) (nE e t)) (nE e s)
  | .str s => .mul (.str (nP s)) (nE e s)
theorem nP_ff : ∀ t : Tm S P E, FFr (nP t)
  | .act _ | .tst _ | .fail _ => trivial
  | .add s t | .mul s t => ⟨nP_ff s, nP_ff t⟩ | .str s => nP_ff s
theorem nE_ff [DecidableEq E] (e : E) : ∀ t : Tm S P E, FFr (nE e t)
  | .act _ | .tst _ => trivial
  | .fail d => by unfold nE; split <;> trivial
  | .add s t => ⟨nE_ff e s, nE_ff e t⟩
  | .mul s t => ⟨⟨nP_ff s, nE_ff e t⟩, nE_ff e s⟩ | .str s => ⟨nP_ff s, nE_ff e s⟩

section trieval
variable {A B : Type} [TOps B] [FKAT A B E]
variable (va : S → A) (vp : P → B) (hva : ∀ a, FKAT.ffp (va a)) (h : E → FFpart A)
/-- Actions act on the ok block; u_e moves ok to fault e after running `h e`. -/
def triA [DecidableEq E] : S ⊕ E → Tri (FFpart A) E
  | .inl a => ⟨⟨va a, hva a⟩, fun _ => 0, fun _ => 0⟩
  | .inr e => ⟨0, fun d => if e = d then h e else 0, fun _ => 0⟩
def triP : P ⊕ Unit → B × Bool
  | .inl p => (vp p, false)
  | .inr _ => (tt, false)
def inj (a : S) : FFpart A := ⟨va a, hva a⟩
def evF (t : Tm S P E) (ht : FFr t) : FFpart A := ⟨ev va vp t, ev_ff va vp hva t ht⟩

theorem ff0 : (KAT.ι (neg tt) : FFpart A) = 0 := by
  have := KAT.ι_nc (K := FFpart A) (tt : B); rw [KAT.ι_tt] at this
  exact (o_mul _).symm.trans this
theorem tt1 : (KAT.ι (tt : B) : FFpart A) = 1 := KAT.ι_tt
theorem evT_fst (b : Tst P) : (evT (triP vp) (TT b)).1 = evT vp b := by
  induction b with
  | prim | tt | ff => rfl
  | neg _ i => simp only [TT, evT, ← i]; rfl
  | and _ _ i j => simp only [TT, evT, ← i, ← j]; rfl
  | or _ _ i j => simp only [TT, evT, ← i, ← j]; rfl

/-- **Theorem 3.** The translation evaluates to the block matrix of components.
    `h e = 1`: FailKAT.  `h e = ⊤`: FailTKAT (final state forgotten on failure). -/
theorem tri_eval [DecidableEq E] (t : Tm S P E) :
    ev (triA va hva h) (triP vp) (T t) =
      ⟨evF va vp hva (nP t) (nP_ff t),
       fun e => evF va vp hva (nE e t) (nE_ff e t) * h e, fun _ => 1⟩ := by
  have z0 : ∀ H, evF va vp hva (Tm.zero : Tm S P E) H = 0 := fun _ => Subtype.ext FKAT.ι_ff
  have z1 : ∀ H, evF va vp hva (Tm.one : Tm S P E) H = 1 := fun _ => Subtype.ext FKAT.ι_tt
  have hF : ev (triA va hva h) (triP vp) (fT : Tm (S ⊕ E) (P ⊕ Unit) Empty)
      = ⟨0, fun _ => 0, fun _ => 1⟩ := Tri.ext (ff0 (A := A)) rfl rfl
  have hk : ev (triA va hva h) (triP vp) (kT : Tm (S ⊕ E) (P ⊕ Unit) Empty)
      = ⟨1, fun _ => 0, fun _ => 0⟩ := Tri.ext (tt1 (A := A)) rfl rfl
  induction t with
  | act a =>
    simp only [T, ev] at hF hk ⊢; rw [hF, hk]
    refine Tri.ext ?_ (funext fun e => ?_) (funext fun e => ?_)
    · show (0 : FFpart A) + 1 * (inj va hva a * 1) = _
      rw [z_add, o_mul, mul_o]; rfl
    · show (0 : FFpart A) + (1 * (inj va hva a * 0 + 0 * 0) + 0 * (0 * 0)) = _
      simp only [nE, z0, z_mul, mul_z, z_add]
    · show (1 : FFpart A) + 0 * (0 * 0) = 1
      rw [z_mul, add_z]
  | tst b =>
    simp only [T, ev] at hF hk ⊢; rw [hF, hk]
    refine Tri.ext ?_ (funext fun e => ?_) (funext fun e => ?_)
    · show 0 + 1 * (KAT.ι (evT (triP vp) (TT b)).1 : FFpart A) = _
      rw [z_add, o_mul, evT_fst]; rfl
    · show 0 + (1 * (0 : FFpart A) + 0 * bit _) = _
      simp only [nE, z0, z_mul, mul_z, z_add]
    · show (1 : FFpart A) + 0 * bit _ = 1
      rw [z_mul, add_z]
  | fail d =>
    simp only [T, ev] at hF hk ⊢; rw [hF, hk]
    refine Tri.ext ?_ (funext fun e => ?_) (funext fun e => ?_)
    · show 0 + 1 * ((0 : FFpart A) * 0) = _
      simp only [nP, z0, mul_z, z_add]
    · show 0 + (1 * ((0 : FFpart A) * 0 + (if d = e then h d else 0) * 1) + 0 * (0 * 1)) = _
      simp only [z_mul, z_add, o_mul, mul_o, add_z]
      by_cases hd : d = e
      · subst hd; simp only [nE, if_true, z1, o_mul]
      · simp only [nE, hd, if_false, z0, z_mul]
    · show (1 : FFpart A) + 0 * (0 * 1) = 1
      rw [z_mul, add_z]
  | add s t i j =>
    simp only [T, ev, i, j]
    exact Tri.ext rfl (funext fun e => (add_mul _ _ _).symm) (funext fun e => add_idem _)
  | mul s t i j =>
    simp only [T, ev, i, j]
    refine Tri.ext rfl (funext fun e => ?_) (funext fun e => o_mul _)
    show evF va vp hva (nP s) (nP_ff s) * (evF va vp hva (nE e t) (nE_ff e t) * h e)
        + evF va vp hva (nE e s) (nE_ff e s) * h e * 1 = _
    rw [mul_o, ← mul_assoc, ← add_mul]; rfl
  | str s i =>
    simp only [T, ev, i]
    have s1 : star (1 : FFpart A) = 1 := by
      apply le_antisymm
      · have := star_l (a := (1 : FFpart A)) (b := 1) (x := 1)
          (by rw [o_mul, add_idem]; exact le_refl _)
        rwa [mul_o] at this
      · exact one_le_star _
    refine Tri.ext rfl (funext fun e => ?_) (funext fun e => s1)
    show star (evF va vp hva (nP s) (nP_ff s)) * (evF va vp hva (nE e s) (nE_ff e s) * h e * star 1) = _
    rw [s1, mul_o, ← mul_assoc]; rfl
end trieval

/-! ## Normal form -/

section normal
variable {A B : Type} [TOps B] [FKAT A B E]
def lsum (f : E → A) : List E → A
  | [] => 0
  | e :: l => f e + lsum f l
theorem lsum_add (f g : E → A) (l) : lsum (fun e => f e + g e) l = lsum f l + lsum g l := by
  induction l with
  | nil => exact (z_add _).symm
  | cons e l i => simp only [lsum, i]; ac_rfl
theorem lsum_mul (x : A) (hx : FKAT.ffp x) (f : E → A) (l) :
    lsum (fun e => x * f e) l = x * lsum f l := by
  induction l with
  | nil => exact (FKAT.ff_mul_zero hx).symm
  | cons e l i => simp only [lsum, i, mul_add]
theorem lsum_zero (f : E → A) (l) (h : ∀ e ∈ l, f e = 0) : lsum f l = 0 := by
  induction l with
  | nil => rfl
  | cons e l i =>
    rw [lsum, h e (by simp), z_add]; exact i fun e he => h e (by simp [he])
theorem lsum_absorb (f : E → A) (hf : ∀ e t, f e * t = f e) (l) (t : A) :
    lsum f l * t = lsum f l := by
  induction l with
  | nil => exact z_mul t
  | cons e l i => simp only [lsum, add_mul, hf, i]
theorem lsum_single [DecidableEq E] (d : E) (y : A) (l : List E) (hd : d ∈ l) :
    lsum (fun e => if d = e then y else 0) l = y := by
  induction l with
  | nil => cases hd
  | cons e l i =>
    simp only [lsum]
    by_cases hl : d ∈ l
    · rw [i hl]; split
      · exact add_idem _
      · exact z_add _
    · have : d = e := by simpa [hl] using hd
      subst this
      rw [lsum_zero _ l (fun e he => if_neg (fun h => hl (by rw [h]; exact he))), if_pos rfl, add_z]

/-- every term equals `t_P + Σ_e t_e * fail e` -/
theorem normal_form [DecidableEq E] (va : S → A) (vp : P → B) (hva : ∀ a, FKAT.ffp (va a))
    (l : List E) (hl : ∀ e, e ∈ l) (t : Tm S P E) :
    ev va vp t = ev va vp (nP t) + lsum (fun e => ev va vp (nE e t) * FKAT.fail e) l := by
  have z0 : ev va vp (Tm.zero : Tm S P E) = 0 := FKAT.ι_ff
  have z1 : ev va vp (Tm.one : Tm S P E) = 1 := FKAT.ι_tt
  have ab : ∀ (s : Tm S P E) (y : A), lsum (fun e => ev va vp (nE e s) * FKAT.fail e) l * y
      = lsum (fun e => ev va vp (nE e s) * FKAT.fail e) l := fun s y =>
    lsum_absorb _ (fun e t => by rw [mul_assoc, FKAT.fail_mul]) l y
  induction t with
  | act a =>
    rw [lsum_zero _ l (fun e _ => by simp only [nE]; rw [z0, z_mul]), add_z]; rfl
  | tst b =>
    rw [lsum_zero _ l (fun e _ => by simp only [nE]; rw [z0, z_mul]), add_z]; rfl
  | fail d =>
    have : (fun e => ev va vp (nE e (.fail d : Tm S P E)) * FKAT.fail e)
        = fun e => if d = e then (FKAT.fail d : A) else 0 := funext fun e => by
      by_cases h : d = e
      · subst h; simp only [nE, if_true]; rw [z1, o_mul]
      · simp only [nE, h, if_false]; rw [z0, z_mul]
    rw [this, lsum_single d _ l (hl d)]; simp only [nP]; rw [z0, z_add]; rfl
  | add s t i j =>
    simp only [nP, nE, ev, add_mul]; rw [lsum_add, i, j]; ac_rfl
  | mul s t i j =>
    have hs := ev_ff va vp hva (nP s) (nP_ff s)
    simp only [nP, nE, ev, add_mul, mul_assoc]
    rw [lsum_add, lsum_mul _ hs]
    conv => lhs; rw [i, j]
    rw [add_mul, ab, mul_add]; ac_rfl
  | str s i =>
    have hs := FKAT.ffp_star (ev_ff va vp hva (nP s) (nP_ff s))
    simp only [nP, nE, ev, mul_assoc]
    rw [lsum_mul _ hs]
    conv => lhs; rw [i]
    exact star_absorb _ _ (ab s)
end normal

/-! ## Main theorems -/

/-- **Theorem 4 (embedding).** For finitely many exceptions, an equation is provable in
    FailKAT iff its translation holds in every KAT.  No hypotheses on the new symbols. -/
theorem embedding [DecidableEq E] (l : List E) (hl : ∀ e, e ∈ l) (s t : Tm S P E) :
    FK s t ↔ ∀ (M B : Type) [TOps B] [KAT M B] (va : S ⊕ E → M) (vp : P ⊕ Unit → B),
      ev va vp (T s) = ev va vp (T t) := by
  constructor
  · intro h M B _ _ va vp; exact T_sound h va vp
  · intro h
    let va : S → Q S P E := fun a => cls (.act a)
    have hva : ∀ a, FKAT.ffp (va a) := fun a => ⟨.act a, trivial, rfl⟩
    have key := h (Tri (FFpart (Q S P E)) E) (Tst P × Bool)
      (triA va hva fun _ => 1) (triP Tst.prim)
    rw [tri_eval, tri_eval] at key
    have h1 : ev va Tst.prim (nP s) = ev va Tst.prim (nP t) :=
      congrArg Subtype.val (congrArg Tri.x key)
    have h2 : ∀ e, ev va Tst.prim (nE e s) = ev va Tst.prim (nE e t) := fun e => by
      have := congrFun (congrArg Tri.φ key) e
      simp only [mul_o] at this; exact congrArg Subtype.val this
    apply cls_eq.1
    rw [← ev_cls s, ← ev_cls t]
    rw [normal_form va Tst.prim hva l hl s, normal_form va Tst.prim hva l hl t, h1]
    simp only [h2]

theorem allFF : ∀ t : Tm S P Empty, FFr t
  | .act _ | .tst _ => trivial
  | .add s t | .mul s t => ⟨allFF s, allFF t⟩ | .str s => allFF s

/-- **Theorem 5.** The same, proof system to proof system. -/
theorem embedding_syntactic [DecidableEq E] (l : List E) (hl : ∀ e, e ∈ l) (s t : Tm S P E) :
    FK s t ↔ FK (T s) (T t) := by
  constructor
  · intro h
    let va : S ⊕ E → FFpart (Q (S ⊕ E) (P ⊕ Unit) Empty) :=
      fun a => ⟨cls (.act a), .act a, trivial, rfl⟩
    have key := T_sound h va Tst.prim
    have val : ∀ r : Tm (S ⊕ E) (P ⊕ Unit) Empty, (ev va Tst.prim r).1 = cls r := by
      intro r
      rw [← ev_cls r]
      induction r with
      | act | tst => rfl
      | fail e => exact e.elim
      | add _ _ i j => simp only [ev, ← i, ← j]; rfl
      | mul _ _ i j => simp only [ev, ← i, ← j]; rfl
      | str _ i => simp only [ev, ← i]; rfl
    exact cls_eq.1 (by rw [← val, ← val, key])
  · intro h
    refine (embedding l hl s t).2 fun M B _ _ va vp => ?_
    exact sound (A := M) va vp (fun _ => trivial) h

/-! ## try-catch as a definable operation -/

section trycatch
variable {M B : Type} [TOps B] [KAT M B] (k : B)
/-- `f` = faults of kind e; `v` = the handler's entry, from those faults back to ok.
    From ok: run p, then on a fault of kind e continue with `v * q`. -/
def tryc (f : B) (v p q : M) : M := lift k (p * (KAT.ι (neg f) + KAT.ι f * v * q))
/-- raise a fault of kind `f` -/
def raise (u : M) (f : B) : M := lift k (u * KAT.ι f)

theorem tryc_prog (f : B) (v p q : M) : flt k * tryc k f v p q = flt k := flt_lift k _
theorem ok_lift (x : M) : ok k * lift k x = ok k * x := by
  unfold lift; rw [mul_add, ok_flt, z_add, ← mul_assoc, ok_ok]
theorem sub_neg {f g : B} (h : (KAT.ι f : M) * KAT.ι g = 0) :
    (KAT.ι f : M) * KAT.ι (neg g) = KAT.ι f := by
  have : (KAT.ι f : M) * (KAT.ι g + KAT.ι (neg g)) = KAT.ι f := by
    rw [KAT.ι_em]; exact mul_o _
  rwa [mul_add, h, z_add] at this
/-- (8) -/
theorem tryc_one (f : B) (hf : (ok k : M) * KAT.ι f = 0) (v q : M) :
    tryc k f v 1 q = 1 := by
  unfold tryc lift
  have hs : (ok k : M) * KAT.ι (neg f) = ok k := sub_neg (f := k) hf
  rw [o_mul, mul_add, hs, mul_assoc (KAT.ι f), ← mul_assoc (ok k), hf, z_mul, add_z]
  exact flt_add k
/-- (9) -/
theorem tryc_other (f g : B) (h : (KAT.ι g : M) * KAT.ι f = 0) (u v q : M) :
    tryc k f v (raise k u g) q = raise k u g := by
  unfold tryc
  show flt k + ok k * (lift k (u * KAT.ι g) * _) = _
  rw [← mul_assoc, ok_lift, mul_assoc, mul_assoc, mul_add, sub_neg h, mul_assoc (KAT.ι f),
    ← mul_assoc (KAT.ι g), h, z_mul, add_z]; rfl
/-- (10), graded: catching returns the state up to `r = u_e v_e`, what the fault kept. -/
theorem tryc_same (f : B) (u v q r : M) (huv : ok k * u * KAT.ι f * v = r) :
    tryc k f v (raise k u f) q = flt k + r * q := by
  have ff : (KAT.ι f : M) * KAT.ι f = KAT.ι f := ok_ok f
  unfold tryc
  show flt k + ok k * (lift k (u * KAT.ι f) * _) = _
  rw [← mul_assoc, ok_lift, mul_assoc, mul_assoc, mul_add, KAT.ι_nc]
  rw [show (WKA.zero : M) = 0 from rfl, z_add, mul_assoc (KAT.ι f) v q, ← mul_assoc (KAT.ι f),
    ff, ← huv]
  simp only [mul_assoc]
/-- (10) exactly, when the fault keeps the whole state. -/
theorem tryc_same_exact (f : B) (u v q : M) (huv : ok k * u * KAT.ι f * v = ok k)
    (hq : flt k * q = flt k) : tryc k f v (raise k u f) q = q := by
  rw [tryc_same k f u v q _ huv]; exact (prog_split k q hq).symm
/-- (11), binary -/
theorem tryc_add (f : B) (v p p' q : M) :
    tryc k f v (p + p') q = tryc k f v p q + tryc k f v p' q := by
  unfold tryc; rw [add_mul, lift_add]
theorem ff_comm (p : M) (h1 : flt k * p = flt k) (h2 : p * flt k = flt k) :
    p * ok k = ok k * p := by
  have a : p * ok k = ok k * p * ok k := by
    have : (flt k + ok k) * (p * ok k) = p * ok k := by rw [flt_add, o_mul]
    rw [add_mul, ← mul_assoc, h1, flt_ok, z_add] at this
    rw [mul_assoc]; exact this.symm
  have b : ok k * p = ok k * p * ok k := by
    have : ok k * p * (ok k + flt k) = ok k * p := by rw [ok_add, mul_o]
    rw [mul_add, mul_assoc (ok k) p (flt k), h2, ok_flt, add_z] at this
    exact this.symm
  rw [a, ← b]
/-- (12) -/
theorem tryc_mul (f : B) (v p r q : M) (h1 : flt k * p = flt k) (h2 : p * flt k = flt k) :
    tryc k f v (p * r) q = p * tryc k f v r q := by
  unfold tryc lift
  rw [mul_add p (flt k), h2, ← mul_assoc p (ok k), ff_comm k p h1 h2]; simp only [mul_assoc]

/-- **Atoms.** If the fault forgets the state (every ok-to-ok move is below u v, as when all
    faulting runs end in one state), fail-free code before a failure is absorbed. -/
theorem atoms_absorb (f : B) (u v p : M)
    (hforget : ∀ x : M, ok k * x * ok k ≼ ok k * u * KAT.ι f * v)
    (hv : v * (ok k * u * KAT.ι f) ≼ KAT.ι f)
    (h1 : flt k * p = flt k) (h2 : p * flt k = flt k) :
    p * raise k u f ≼ raise k u f := by
  have ff : (KAT.ι f : M) * KAT.ι f = KAT.ι f := ok_ok f
  unfold raise lift
  rw [mul_add, h2]
  refine add_le (le_add_l _ _) (le_trans ?_ (le_add_r _ _))
  have e : p * (ok k * (u * KAT.ι f)) = ok k * p * ok k * (ok k * u * KAT.ι f) := by
    rw [← mul_assoc p, ff_comm k p h1 h2]
    have h3 : ok k * p = ok k * p * ok k := by
      rw [mul_assoc, ff_comm k p h1 h2, ← mul_assoc, ok_ok]
    conv => lhs; rw [h3]
    have h4 : ok k * p * ok k = ok k * p * ok k * ok k := by rw [mul_assoc _ (ok k), ok_ok]
    conv => lhs; rw [h4]
    simp only [mul_assoc]
  rw [e]
  refine le_trans (mul_le_r _ (hforget p)) ?_
  rw [mul_assoc (ok k * u * KAT.ι f) v]
  have := mul_le_l (ok k * u * KAT.ι f) hv
  refine le_trans this ?_
  rw [mul_assoc (ok k * u), ff, mul_assoc]; exact le_refl _
end trycatch

/-- **Collapse.** Absorption `x * fail e ≼ fail e` is incompatible with exact try-catch:
    it forces `x * w ≼ w`, in particular `x ≼ 1`, for every fail-free `x`. -/
theorem collapse {A B : Type} [TOps B] [FKAT A B E] (e : E) (tr : A → A → A)
    (h10 : ∀ w, tr (FKAT.fail e) w = w)
    (h11 : ∀ p p' w, tr (p + p') w = tr p w + tr p' w)
    (h12 : ∀ x p w, FKAT.ffp x → tr (x * p) w = x * tr p w)
    (habs : ∀ x : A, FKAT.ffp x → x * FKAT.fail e ≼ FKAT.fail e)
    (x : A) (hx : FKAT.ffp x) (w : A) : x * w ≼ w := by
  have := congrArg (tr · w) (habs x hx)
  simp only [h11, h12 _ _ _ hx, h10] at this; exact this


/-! # Cylindric tests, assignment, and faults that forget some variables -/

/-- A KAT with an action `h x` ("set x to anything") per variable, cylindrification `c x`
    on tests, and diagonals `d x y` ("x = y"). Only the axioms below are assumed; the usual
    cylindric laws C1-C4 and the assignment law are theorems. -/
class CylKAT (M : Type) (B X : outParam Type) [TOps B] extends KAT M B where
  h : X → M
  c : X → B → B
  d : X → X → B
  h_one  : ∀ x, one + h x = h x
  h_c    : ∀ x b, h x * ι b * h x = ι (c x b) * h x
  h_comm : ∀ x y, h x * h y = h y * h x
  d_refl  : ∀ x, ι (d x x) = one
  d_trans : ∀ x y z, x ≠ y → x ≠ z → ι (d y z) = ι (c x (and (d y x) (d x z)))
  d_fun   : ∀ x y b, x ≠ y →
    ι (c x (and (d x y) b)) * ι (c x (and (d x y) (neg b))) = zero

section tests
variable {M B : Type} [TOps B] [KAT M B]
abbrev J (b : B) : M := KAT.ι b
theorem J_em (b : B) : (J b : M) + J (neg b) = 1 := KAT.ι_em b
theorem J_nc (b : B) : (J b : M) * J (neg b) = 0 := KAT.ι_nc b
theorem J_cn (b : B) : (J (neg b) : M) * J b = 0 := (KAT.ι_comm _ _).trans (KAT.ι_nc b)
theorem J_idem (b : B) : (J b : M) * J b = J b := ok_ok b
theorem J_comm (a b : B) : (J a : M) * J b = J b * J a := KAT.ι_comm a b
theorem J_and (a b : B) : (J (and a b) : M) = J a * J b := KAT.ι_and a b
theorem J_le_one (b : B) : (J b : M) ≼ 1 := by rw [← J_em b]; exact le_add_l _ _
theorem le_zero {a : M} (h : a ≼ 0) : a = 0 := by unfold le at h; rwa [add_z] at h
theorem J_le_of {a b : B} (h : (J a : M) * J (neg b) = 0) : (J a : M) ≼ J b := by
  have : (J a : M) = J a * J b := by
    have e : (J a : M) * (J b + J (neg b)) = J a := by rw [J_em, mul_o]
    rw [mul_add, h, add_z] at e; exact e.symm
  rw [this]; have := mul_le_r (J b : M) (J_le_one (M := M) a); rwa [o_mul] at this
theorem J_of_le {a b : B} (h : (J a : M) ≼ J b) : (J a : M) * J (neg b) = 0 := by
  have := mul_le_r (J (neg b)) h; rw [J_nc] at this; exact le_zero this
theorem J_mul_of_le {a b : B} (h : (J a : M) ≼ J b) : (J a : M) * J b = J a := by
  have e : (J a : M) * (J b + J (neg b)) = J a := by rw [J_em, mul_o]
  rwa [mul_add, J_of_le h, add_z] at e
theorem le_g {g : M} (hg : 1 ≼ g) (a : M) : a ≼ a * g := by
  have := mul_le_l a hg; rwa [mul_o] at this
theorem g_le {g : M} (hg : 1 ≼ g) (a : M) : a ≼ g * a := by
  have := mul_le_r a hg; rwa [o_mul] at this
/-- tests can be compared after any `g ≥ 1` -/
theorem J_cancel {g : M} (hg : 1 ≼ g) {a b : B} (h : (J a : M) * g ≼ J b * g) :
    (J a : M) ≼ J b := by
  refine J_le_of (le_zero (le_trans (le_g hg _) ?_))
  rw [J_comm a, mul_assoc]
  have := mul_le_l (J (neg b) : M) h
  rwa [← mul_assoc (J (neg b)) (J b), J_cn, z_mul] at this
/-- a test fixed by `g` commutes with `g` -/
theorem fixed_comm {g : M} (hg : 1 ≼ g) {b b' : B} (hb : g * J b * g = J b * g)
    (hn : g * J (neg b) * g = J b' * g) : g * J b = J b * g := by
  have z1 : (J (neg b) : M) * (g * J b) = 0 := by
    apply le_zero; refine le_trans (le_g hg _) ?_
    rw [mul_assoc, hb, ← mul_assoc, J_cn, z_mul]; exact le_refl _
  have z2 : (J b : M) * (g * J (neg b)) = 0 := by
    apply le_zero; refine le_trans (le_g hg _) ?_
    rw [mul_assoc, hn, ← mul_assoc, J_comm b, mul_assoc, ← hb, ← mul_assoc, ← mul_assoc, ← hn]
    have : g * J (neg b) * g * J b * g = g * J (neg b) * (g * J b * g) := by simp only [mul_assoc]
    rw [this, hb, ← mul_assoc, mul_assoc g, J_cn, mul_z, z_mul]; exact le_refl _
  have e1 : g * J b = J b * (g * J b) := by
    have e : ((J b : M) + J (neg b)) * (g * J b) = g * J b := by rw [J_em, o_mul]
    rw [add_mul, z1, add_z] at e; exact e.symm
  have e2 : J b * g = J b * (g * J b) := by
    have e : (J b * g) * ((J b : M) + J (neg b)) = J b * g := by rw [J_em, mul_o]
    rw [mul_add, mul_assoc, mul_assoc, z2, add_z] at e; exact e.symm
  rw [e1, ← e2]
end tests

section cyl
variable {M B X : Type} [TOps B] [CylKAT M B X]
open CylKAT (h c d)
abbrev hv (x : X) : M := CylKAT.h x
theorem h1 (x : X) : (1 : M) ≼ hv x := CylKAT.h_one x
theorem hc (x : X) (b : B) : (hv x : M) * J b * hv x = J (c M x b) * hv x := CylKAT.h_c x b

/-! ### Havoc of a finite set of variables -/
def hs : List X → M
  | [] => 1
  | x :: l => hv x * hs l
variable (M) in
def cs : List X → B → B
  | [], b => b
  | x :: l, b => c M x (cs l b)
theorem hs_one : ∀ l : List X, (1 : M) ≼ hs l
  | [] => le_refl _
  | x :: l => by have := mul_le (h1 (M := M) x) (hs_one l); rwa [o_mul] at this
theorem h_hs (x : X) : ∀ l : List X, (hv x : M) * hs l = hs l * hv x
  | [] => by show _ * (1 : M) = 1 * _; rw [mul_o, o_mul]
  | y :: l => by
      show hv x * (hv y * hs l) = hv y * hs l * hv x
      rw [← mul_assoc, show (hv x : M) * hv y = hv y * hv x from CylKAT.h_comm x y, mul_assoc,
        h_hs x l, mul_assoc]
/-- the set form of the linking axiom -/
theorem hs_c : ∀ (l : List X) (b : B), (hs l : M) * J b * hs l = J (cs M l b) * hs l
  | [], b => by show (1 : M) * J b * 1 = J b * 1; rw [o_mul]
  | x :: l, b => by
      show hv x * hs l * J b * (hv x * hs l) = J (c M x (cs M l b)) * (hv x * hs l)
      rw [h_hs x l]
      have : (hs l : M) * hv x * J b * (hs l * hv x) = hs l * (hv x * J b * (hs l * hv x)) := by
        simp only [mul_assoc]
      rw [← h_hs x l]
      have e : (hv x : M) * hs l * J b * (hs l * hv x) = hv x * (hs l * J b * hs l) * hv x := by
        simp only [mul_assoc]
      have e2 : (hv x : M) * hs l * J b * (hv x * hs l) = hv x * (hs l * J b * hs l) * hv x := by
        rw [h_hs x l]; rw [← h_hs x l, ← e, h_hs x l]
      rw [e2, hs_c l b, ← mul_assoc, mul_assoc _ (hs l), ← h_hs x l, ← mul_assoc, hc, mul_assoc]
theorem hs_idem (l : List X) : (hs l : M) * hs l = hs l := by
  have h2 := hs_c (M := M) l tt
  have t1 : (J tt : M) = 1 := KAT.ι_tt
  rw [t1, mul_o] at h2
  apply le_antisymm
  · rw [h2]; have := mul_le_r (hs l) (J_le_one (M := M) (cs M l tt)); rwa [o_mul] at this
  · exact le_g (hs_one l) _
theorem hs_single (x : X) : (hs [x] : M) = hv x := mul_o _
theorem h_mem {x : X} : ∀ {l : List X}, x ∈ l → (hv x : M) * hs l = hs l
  | y :: l, hx => by
      show hv x * (hv y * hs l) = hv y * hs l
      rcases List.mem_cons.1 hx with e | e
      · subst e; rw [← mul_assoc]
        have := hs_idem (M := M) [x]; rw [hs_single] at this; rw [this]
      · rw [← mul_assoc, show (hv x : M) * hv y = hv y * hv x from CylKAT.h_comm x y, mul_assoc,
          h_mem e]

/-! ### Cylindric laws, derived (stated for sets of variables) -/
theorem cs_ff (l : List X) : (J (cs M l ff) : M) = 0 := by
  apply le_zero; refine le_trans (le_g (hs_one l) _) ?_
  rw [← hs_c, show (J ff : M) = 0 from KAT.ι_ff, mul_z, z_mul]; exact le_refl _
theorem cs_ge (l : List X) (b : B) : (J b : M) ≼ J (cs M l b) := by
  refine J_cancel (hs_one l) ?_
  rw [← hs_c, mul_assoc]; exact g_le (hs_one l) _
theorem cs_mono (l : List X) {a b : B} (h : (J a : M) ≼ J b) :
    (J (cs M l a) : M) ≼ J (cs M l b) := by
  refine J_cancel (hs_one l) ?_
  rw [← hs_c, ← hs_c]; exact mul_le_r _ (mul_le_l _ h)
theorem cs_idem (l : List X) (b : B) : (J (cs M l (cs M l b)) : M) = J (cs M l b) := by
  apply le_antisymm
  · refine J_cancel (hs_one l) ?_
    rw [← hs_c, mul_assoc, ← hs_c, ← mul_assoc, ← mul_assoc, hs_idem]; exact le_refl _
  · exact cs_ge l _
/-- C3 -/
theorem cs_and (l : List X) (a b : B) :
    (J (cs M l (and a (cs M l b))) : M) = J (cs M l a) * J (cs M l b) := by
  have e : (J (cs M l (and a (cs M l b))) : M) * hs l
      = J (and (cs M l a) (cs M l b)) * hs l := by
    rw [← hs_c, J_and, J_and]
    have : (hs l : M) * (J a * J (cs M l b)) * hs l = hs l * J a * (J (cs M l b) * hs l) := by
      simp only [mul_assoc]
    rw [this, ← hs_c, ← mul_assoc, ← mul_assoc, hs_c l a, mul_assoc, mul_assoc, ← mul_assoc (hs l),
      hs_c l b, mul_assoc]
  rw [← J_and]
  exact le_antisymm (J_cancel (hs_one l) (e ▸ le_refl _)) (J_cancel (hs_one l) (e ▸ le_refl _))
/-- C4 -/
theorem c_comm (x y : X) (b : B) : (J (c M x (c M y b)) : M) = J (c M y (c M x b)) := by
  have g1 : (1 : M) ≼ hv x * hv y := by
    have := mul_le (h1 (M := M) x) (h1 (M := M) y); rwa [o_mul] at this
  have key : ∀ x y : X, (J (c M x (c M y b)) : M) * (hv x * hv y)
      = hv x * hv y * J b * (hv x * hv y) := by
    intro x y
    have cm : (hv x : M) * hv y = hv y * hv x := CylKAT.h_comm x y
    rw [← mul_assoc, ← hc, mul_assoc _ (hv x) (hv y), cm, ← mul_assoc, mul_assoc (hv x), ← hc,
      ← cm]
    conv => rhs; rw [cm]
    simp only [mul_assoc]
    rw [← mul_assoc (hv x) (hv y) (J b * _), ← mul_assoc (hv y) (hv x) (J b * _), cm]
  have e : (J (c M x (c M y b)) : M) * (hv x * hv y) = J (c M y (c M x b)) * (hv x * hv y) := by
    have k2 := key y x
    rw [show (hv y : M) * hv x = hv x * hv y from CylKAT.h_comm y x] at k2
    rw [key x y, k2]
  exact le_antisymm (J_cancel g1 (e ▸ le_refl _)) (J_cancel g1 (e ▸ le_refl _))
/-- a test that does not depend on `l` commutes with changing `l` -/
theorem hs_fixed (l : List X) {b : B} (hb : (J (cs M l b) : M) = J b) :
    (hs l : M) * J b = J b * hs l :=
  fixed_comm (hs_one l) (by rw [hs_c, hb]) (hs_c l (neg b))
theorem hs_cs (l : List X) (b : B) : (hs l : M) * J (cs M l b) = J (cs M l b) * hs l :=
  hs_fixed l (cs_idem l b)

/-! ### Assignment -/
/-- `x := y` -/
def asg (x y : X) : M := hv x * J (d M x y)
/-- `b[y/x]` -/
def sub (x y : X) (b : B) : B := c M x (and (d M x y) b)
/-- **Assignment law**, a theorem: `(x := y) b = b[y/x] (x := y)`. -/
theorem asg_law {x y : X} (hxy : x ≠ y) (b : B) :
    (asg x y : M) * J b = J (sub (M := M) x y b) * asg x y := by
  have z1 : (J (sub (M := M) x y b) : M) * (asg x y * J (neg b)) = 0 := by
    apply le_zero; refine le_trans (le_g (h1 x) _) ?_
    unfold asg sub
    have : (J (c M x (and (d M x y) b)) : M) * (hv x * J (d M x y) * J (neg b)) * hv x
        = J (c M x (and (d M x y) b)) * (hv x * J (and (d M x y) (neg b)) * hv x) := by
      rw [J_and]; simp only [mul_assoc]
    rw [this, hc, ← mul_assoc, show (J (c M x (and (d M x y) b)) : M) *
      J (c M x (and (d M x y) (neg b))) = 0 from CylKAT.d_fun x y b hxy, z_mul]
    exact le_refl _
  have z2 : (J (neg (sub (M := M) x y b)) : M) * (asg x y * J b) = 0 := by
    apply le_zero; refine le_trans (le_g (h1 x) _) ?_
    unfold asg sub
    have : (J (neg (c M x (and (d M x y) b))) : M) * (hv x * J (d M x y) * J b) * hv x
        = J (neg (c M x (and (d M x y) b))) * (hv x * J (and (d M x y) b) * hv x) := by
      rw [J_and]; simp only [mul_assoc]
    rw [this, hc, ← mul_assoc, J_cn, z_mul]; exact le_refl _
  have e1 : (asg x y : M) * J b = J (sub (M := M) x y b) * (asg x y * J b) := by
    have e : ((J (sub (M := M) x y b) : M) + J (neg (sub (M := M) x y b))) * (asg x y * J b)
        = asg x y * J b := by rw [J_em, o_mul]
    rw [add_mul, z2, add_z] at e; exact e.symm
  have e2 : (J (sub (M := M) x y b) : M) * asg x y
      = J (sub (M := M) x y b) * (asg x y * J b) := by
    have e : (J (sub (M := M) x y b) : M) * asg x y * (J b + J (neg b))
        = J (sub (M := M) x y b) * asg x y := by rw [J_em, mul_o]
    rw [mul_add, mul_assoc, mul_assoc, z1, add_z] at e; exact e.symm
  rw [e1, ← e2]
theorem c_d {x y : X} (hxy : x ≠ y) : (J (c M x (d M x y)) : M) = 1 := by
  apply le_antisymm (J_le_one _)
  have e : (1 : M) = J (c M x (and (d M y x) (d M x y))) :=
    (CylKAT.d_refl y).symm.trans (CylKAT.d_trans x y y hxy hxy)
  rw [e]
  refine cs_mono (M := M) [x] ?_
  rw [J_and]; have := mul_le_r (J (d M x y) : M) (J_le_one (M := M) (d M y x))
  rwa [o_mul] at this
/-- assigning to a variable that is about to be forgotten does nothing -/
theorem asg_dead {x y : X} (hxy : x ≠ y) {l : List X} (hx : x ∈ l) :
    (asg x y : M) * hs l = hs l := by
  unfold asg; conv => lhs; rw [← h_mem hx]
  rw [← mul_assoc, hc, c_d hxy, o_mul, h_mem hx]
theorem cs_d_one {x y z : X} (hx : z ≠ x) (hy : z ≠ y) : (J (c M z (d M x y)) : M) = J (d M x y) := by
  have e : (J (d M x y) : M) = J (c M z (and (d M x z) (d M z y))) :=
    CylKAT.d_trans z x y hx hy
  have cc : ∀ a b : B, (J a : M) = J b → (J (c M z a) : M) = J (c M z b) := fun a b hab =>
    le_antisymm (cs_mono (M := M) [z] (hab ▸ le_refl _)) (cs_mono (M := M) [z] (hab ▸ le_refl _))
  exact (cc _ _ e).trans ((cs_idem (M := M) [z] (and (d M x z) (d M z y))).trans e.symm)
/-- an equation between surviving variables survives -/
theorem cs_d {x y : X} : ∀ {l : List X}, x ∉ l → y ∉ l → (J (cs M l (d M x y)) : M) = J (d M x y)
  | [], _, _ => rfl
  | z :: l, hx, hy => by
      have i := cs_d (l := l) (fun h => hx (List.mem_cons_of_mem _ h))
        (fun h => hy (List.mem_cons_of_mem _ h))
      have nx : z ≠ x := fun e => hx (e ▸ List.mem_cons_self)
      have ny : z ≠ y := fun e => hy (e ▸ List.mem_cons_self)
      refine Eq.trans ?_ (cs_d_one nx ny)
      exact le_antisymm (cs_mono (M := M) [z] (i ▸ le_refl _)) (cs_mono (M := M) [z] (i ▸ le_refl _))

/-! ### Deleting a variable outright collapses the fault world -/
/-- If changing `x` has no effect in the states `F`, then all variables are equal there. -/
theorem delete_collapse (F : B) (x : X) (hF : (J (c M x F) : M) = J F)
    (hdel : (J F : M) * hv x = J F) (y z : X) : (J F : M) ≼ J (d M y z) := by
  have hcomm : (hv x : M) * J F = J F * hv x := by
    have := hs_fixed (M := M) [x] hF; rwa [hs_single] at this
  have id : ∀ b : B, (J F : M) * J (c M x b) = J F * J b := fun b => by
    have e : (J F : M) * (hv x * J b * hv x) = J F * J b := by
      have : (J F : M) * (hv x * J b * hv x) = J F * hv x * J b * hv x := by simp only [mul_assoc]
      rw [this, hdel, J_comm, mul_assoc, hdel, J_comm]
    rw [hc, ← mul_assoc, J_comm F, mul_assoc, hdel, J_comm] at e; exact e
  have R : ∀ y, x ≠ y → (J F : M) * J (d M x y) = J F := fun y hy => by
    rw [← id, c_d hy, mul_o]
  have L : ∀ y, x ≠ y → (J F : M) * J (d M y x) = J F := fun y hy => by
    have e : (1 : M) = J (c M x (and (d M y x) (d M x y))) :=
      (CylKAT.d_refl y).symm.trans (CylKAT.d_trans x y y hy hy)
    have := id (and (d M y x) (d M x y))
    rw [← e, mul_o, J_and, J_comm (d M y x), ← mul_assoc, R y hy] at this; exact this.symm
  have all : (J F : M) * J (d M y z) = J F := by
    by_cases hy : x = y
    · subst hy
      by_cases hz : x = z
      · subst hz; rw [show (J (d M x x) : M) = 1 from CylKAT.d_refl x, mul_o]
      · exact R z hz
    · by_cases hz : x = z
      · subst hz; exact L y hy
      · rw [show (J (d M y z) : M) = J (c M x _) from CylKAT.d_trans x y z hy hz, id, J_and,
          ← mul_assoc, L y hy, R z hz]
  rw [← all]; have := mul_le_r (J (d M y z) : M) (J_le_one (M := M) F); rwa [o_mul] at this

/-! ### Faults that forget exactly the variables in `l` -/
section forget
variable (k f : B) (u v : M) (l : List X)
/-- `k` = ok, `f` = the fault's states, `u` = raise, `v` = handler entry. -/
structure Forgets : Prop where
  /-- changing a variable neither causes nor repairs a fault -/
  indep : ∀ x : X, (J (c M x k) : M) = J k
  /-- raise then catch = forget `l` -/
  back : ok k * u * J f * v = ok k * hs l
  /-- the raised state has already forgotten `l` -/
  forg : hs l * (ok k * u * J f) ≼ ok k * u * J f
variable {k f u v l}

theorem Forgets.csk (H : Forgets k f u v l) : ∀ l' : List X, (J (cs M l' k) : M) = J k
  | [] => rfl
  | x :: l' => by
      refine Eq.trans ?_ (H.indep x)
      exact le_antisymm (cs_mono (M := M) [x] (H.csk l' ▸ le_refl _))
        (cs_mono (M := M) [x] (H.csk l' ▸ le_refl _))
theorem Forgets.hk (H : Forgets k f u v l) (l' : List X) : (hs l' : M) * ok k = ok k * hs l' :=
  hs_fixed l' (H.csk l')
theorem Forgets.asgk (H : Forgets k f u v l) (x y : X) : (asg x y : M) * ok k = ok k * asg x y := by
  have := H.hk [x]; rw [hs_single] at this
  unfold asg; unfold ok at *
  rw [mul_assoc, show (KAT.ι (d M x y) : M) * KAT.ι k = KAT.ι k * KAT.ι (d M x y) from
    KAT.ι_comm _ _, ← mul_assoc, this, mul_assoc]
theorem Forgets.forg_eq (H : Forgets k f u v l) :
    hs l * (ok k * u * J f) = ok k * u * J f := le_antisymm H.forg (g_le (hs_one l) _)

/-- The assignment law holds between programs, for guards that let faults through. -/
theorem Forgets.asg_prog (H : Forgets k f u v l) {x y : X} (hxy : x ≠ y) (b : B) :
    lift k (asg x y : M) * lift k (J b) = lift k (J (sub (M := M) x y b)) * lift k (asg x y) := by
  have h1 : ok k * (asg x y : M) = ok k * asg x y * ok k := by
    rw [mul_assoc, H.asgk, ← mul_assoc, ok_ok]
  have h2 : ∀ a : B, (ok k : M) * J a = ok k * J a * ok k := fun a => by
    unfold ok; rw [mul_assoc, show (J a : M) * KAT.ι k = KAT.ι k * J a from KAT.ι_comm _ _,
      ← mul_assoc]; exact congrArg (· * _) (ok_ok k).symm
  rw [lift_mul _ _ _ h1, lift_mul _ _ _ (h2 _), asg_law hxy]

/-- **Graded catch**: catching = set the forgotten variables to anything, then the handler. -/
theorem Forgets.catch (H : Forgets k f u v l) (q : M) (hq : flt k * q = flt k) :
    tryc k f v (raise k u f) q = lift k (hs l) * q := by
  rw [tryc_same k f u v q _ H.back]; unfold lift; rw [add_mul, hq]

theorem split_ff (p : M) (h1 : flt k * p = flt k) (h2 : p * flt k = flt k) :
    p * raise k u f = flt k + ok k * p * (ok k * u * J f) := by
  unfold raise lift
  rw [mul_add, h2, ← mul_assoc p, ff_comm k p h1 h2]
  have : ok k * p * (ok k * u * J f) = ok k * (p * ok k) * (u * J f) := by simp only [mul_assoc]
  rw [this, ff_comm k p h1 h2, ← mul_assoc (ok k), ok_ok]
theorem ok_part {a b : M} (h : flt k + ok k * a ≼ flt k + ok k * b) : ok k * a ≼ ok k * b := by
  have := mul_le_l (ok k) h
  rwa [mul_add, mul_add, ok_flt, z_add, z_add, ← mul_assoc, ← mul_assoc, ok_ok] at this

/-- **Graded equality**: two programs agree just before the fault iff they agree up to `l`. -/
theorem Forgets.fail_eq_iff (H : Forgets k f u v l) (p p' : M)
    (h1 : flt k * p = flt k) (h2 : p * flt k = flt k)
    (h1' : flt k * p' = flt k) (h2' : p' * flt k = flt k) :
    p * raise k u f = p' * raise k u f ↔ ok k * p * hs l = ok k * p' * hs l := by
  have back : ∀ p : M, flt k * p = flt k → p * flt k = flt k →
      ok k * (p * raise k u f) * v = ok k * p * hs l := fun p a b => by
    rw [split_ff p a b, mul_add, ok_flt, z_add]
    have : ok k * (ok k * p * (ok k * u * J f)) * v = ok k * ok k * p * (ok k * u * J f * v) := by
      simp only [mul_assoc]
    rw [this, H.back, ok_ok, ← mul_assoc, mul_assoc (ok k) p, ff_comm k p a b, ← mul_assoc, ok_ok]
  constructor
  · intro h; rw [← back p h1 h2, ← back p' h1' h2', h]
  · intro h
    rw [split_ff p h1 h2, split_ff p' h1' h2', ← H.forg_eq, ← mul_assoc (ok k * p),
      ← mul_assoc (ok k * p'), h]

/-- **Graded absorption**: a fail-free program is absorbed by the fault
    iff it changes only forgotten variables. -/
theorem Forgets.absorb_iff (H : Forgets k f u v l) (p : M)
    (h1 : flt k * p = flt k) (h2 : p * flt k = flt k) :
    p * raise k u f ≼ raise k u f ↔ ok k * p ≼ ok k * hs l := by
  constructor
  · intro h
    rw [split_ff p h1 h2] at h
    unfold raise lift at h
    have e : ok k * p * (ok k * u * J f) = ok k * (p * (ok k * u * J f)) := mul_assoc _ _ _
    rw [e] at h
    have := mul_le_r v (ok_part h)
    have e1 : ok k * (p * (ok k * u * J f)) * v = ok k * p * (ok k * u * J f * v) := by
      simp only [mul_assoc]
    have e2 : ok k * (u * KAT.ι f) * v = ok k * u * J f * v := by simp only [mul_assoc]
    rw [e1, e2, H.back, ← mul_assoc, mul_assoc (ok k) p, ff_comm k p h1 h2, ← mul_assoc,
      ok_ok] at this
    exact le_trans (le_g (hs_one l) _) this
  · intro h
    rw [split_ff p h1 h2]
    have := mul_le_r (ok k * u * J f) h
    have e : ok k * (ok k * u * J f) = ok k * u * J f := by
      rw [← mul_assoc, ← mul_assoc, ok_ok]
    rw [mul_assoc (ok k) (hs l), H.forg_eq, e] at this
    unfold raise lift
    rw [← mul_assoc (ok k) u]
    exact add_le (le_add_l _ _) (le_trans this (le_add_r _ _))

/-- Assigning to a forgotten variable just before the fault can be dropped. -/
theorem Forgets.dead_store (H : Forgets k f u v l) {x y : X} (hxy : x ≠ y) (hx : x ∈ l) :
    lift k (asg x y) * raise k u f = raise k u f := by
  have e : ok k * (asg x y : M) * (ok k * u * J f) = ok k * u * J f := by
    rw [← H.forg_eq, mul_assoc (ok k), ← mul_assoc (asg x y), asg_dead hxy hx, H.forg_eq,
      ← mul_assoc, ← mul_assoc, ok_ok]
  have h1 := flt_lift k (asg x y : M)
  have h2 : lift k (asg x y : M) * flt k = flt k := by
    unfold lift; rw [add_mul, flt_flt, ← H.asgk, mul_assoc, ok_flt, mul_z, add_z]
  rw [split_ff _ h1 h2, ok_lift, e]; unfold raise lift; rw [mul_assoc]

/-- **What a handler may assume**: if `b` held at the fault, `∃l. b` holds in the handler. -/
theorem Forgets.handler (H : Forgets k f u v l) (b : B) (q : M) (hq : flt k * q = flt k) :
    tryc k f v (lift k (J b) * raise k u f) q
      = lift k (J b) * (lift k (hs l) * (lift k (J (cs M l b)) * q)) := by
  have okJ : ∀ a : B, (ok k : M) * J a = ok k * J a * ok k := fun a => by
    unfold ok; rw [mul_assoc, show (J a : M) * KAT.ι k = KAT.ι k * J a from KAT.ι_comm _ _,
      ← mul_assoc]; exact congrArg (· * _) (ok_ok k).symm
  have okh : ok k * (hs l : M) = ok k * hs l * ok k := by rw [mul_assoc, H.hk, ← mul_assoc, ok_ok]
  have h2 : lift k (J b : M) * flt k = flt k := by
    unfold lift; rw [add_mul, flt_flt, okJ, mul_assoc, ok_flt, mul_z, add_z]
  rw [tryc_mul k f v _ _ q (flt_lift k _) h2, H.catch q hq]
  rw [← mul_assoc, ← mul_assoc, ← mul_assoc, lift_mul _ _ _ (okJ b)]
  have okbh : ok k * (J b * hs l : M) = ok k * (J b * hs l) * ok k := by
    rw [mul_assoc, mul_assoc, H.hk, ← mul_assoc (J b), show (J b : M) * ok k = ok k * J b from
      KAT.ι_comm _ _, mul_assoc, ← mul_assoc (ok k) (ok k), ok_ok]
  rw [lift_mul _ _ _ okbh, mul_assoc (J b) (hs l), hs_cs, ← mul_assoc, J_mul_of_le (cs_ge l b)]
/-- ... and nothing stronger in general: `∃l. b` is the strongest such test. -/
theorem handler_strongest (l : List X) (a b : B) :
    (J b : M) * hs l * J (neg a) = 0 ↔ (J (cs M l b) : M) ≼ J a := by
  constructor
  · intro h
    refine J_le_of (le_zero ?_)
    refine le_trans (mul_le_r _ (le_g (hs_one l) _)) ?_
    rw [← hs_c, mul_assoc, mul_assoc, ← mul_assoc (J b), h, mul_z]; exact le_refl _
  · intro h
    rw [← J_mul_of_le (cs_ge l b), mul_assoc (J b), ← hs_cs, mul_assoc, mul_assoc,
      J_of_le h, mul_z, mul_z]
end forget
end cyl

/-! ## A concrete model: stores `X → D` tagged ok or with an exception -/

abbrev Rel (S : Type) := S → S → Prop
inductive RTC {S : Type} (r : Rel S) : Rel S
  | refl a : RTC r a a
  | step {a b c} : r a b → RTC r b c → RTC r a c
theorem RTC.snoc {S} {r : Rel S} {a b c} (h : RTC r a b) (g : r b c) : RTC r a c := by
  induction h with
  | refl => exact .step g (.refl _)
  | step x _ i => exact .step x (i g)
instance (S : Type) : TOps (S → Prop) :=
  ⟨fun _ => True, fun _ => False, fun p s => ¬ p s, fun p q s => p s ∧ q s, fun p q s => p s ∨ q s⟩
theorem rel_ext {S} {r t : Rel S} (h : ∀ a b, r a b ↔ t a b) : r = t :=
  funext fun a => funext fun b => propext (h a b)
theorem rel_le {S} {r t : Rel S} : ((fun a b => r a b ∨ t a b) = t) ↔ ∀ a b, r a b → t a b :=
  ⟨fun h a b x => by rw [← h]; exact .inl x,
   fun h => rel_ext fun a b => ⟨fun x => x.elim (h a b) id, .inr⟩⟩

@[reducible] def relKAT (S : Type) : KAT (Rel S) (S → Prop) where
  add r t := fun a b => r a b ∨ t a b
  mul r t := fun a b => ∃ m, r a m ∧ t m b
  zero := fun _ _ => False
  one := fun a b => a = b
  star := RTC
  add_assoc _ _ _ := rel_ext fun _ _ => or_assoc
  add_comm _ _ := rel_ext fun _ _ => or_comm
  add_idem _ := rel_ext fun _ _ => or_self_iff
  zero_add _ := rel_ext fun _ _ => ⟨fun h => h.elim False.elim id, .inr⟩
  mul_assoc _ _ _ := rel_ext fun _ _ =>
    ⟨fun ⟨m, ⟨n, a, b⟩, c⟩ => ⟨n, a, m, b, c⟩, fun ⟨n, a, m, b, c⟩ => ⟨m, ⟨n, a, b⟩, c⟩⟩
  one_mul _ := rel_ext fun a _ => ⟨fun ⟨_, e, h⟩ => e ▸ h, fun h => ⟨a, rfl, h⟩⟩
  mul_one _ := rel_ext fun _ b => ⟨fun ⟨_, h, e⟩ => e ▸ h, fun h => ⟨b, h, rfl⟩⟩
  add_mul _ _ _ := rel_ext fun _ _ =>
    ⟨fun ⟨m, h, g⟩ => h.elim (fun h => .inl ⟨m, h, g⟩) (fun h => .inr ⟨m, h, g⟩),
     fun h => h.elim (fun ⟨m, h, g⟩ => ⟨m, .inl h, g⟩) (fun ⟨m, h, g⟩ => ⟨m, .inr h, g⟩)⟩
  mul_add _ _ _ := rel_ext fun _ _ =>
    ⟨fun ⟨m, h, g⟩ => g.elim (fun g => .inl ⟨m, h, g⟩) (fun g => .inr ⟨m, h, g⟩),
     fun h => h.elim (fun ⟨m, h, g⟩ => ⟨m, h, .inl g⟩) (fun ⟨m, h, g⟩ => ⟨m, h, .inr g⟩)⟩
  zero_mul _ := rel_ext fun _ _ => ⟨fun ⟨_, h, _⟩ => h, fun h => h.elim⟩
  mul_zero _ := rel_ext fun _ _ => ⟨fun ⟨_, _, h⟩ => h, fun h => h.elim⟩
  star_unfold r := rel_le.2 fun a b h => h.elim (fun e => e ▸ .refl a) (fun ⟨_, h, g⟩ => .step h g)
  star_ind_l r t x h := rel_le.2 fun a b ⟨m, h1, h2⟩ => by
    have H := rel_le.1 h
    have aux : ∀ a m, RTC r a m → t m b → x a b := by
      intro a m hr; induction hr with
      | refl => exact fun q => H _ _ (.inl q)
      | step p _ i => exact fun q => H _ _ (.inr ⟨_, p, i q⟩)
    exact aux a m h1 h2
  star_ind_r r t x h := rel_le.2 fun a b ⟨m, h1, h2⟩ => by
    have H := rel_le.1 h
    have aux : ∀ m b, RTC r m b → x a m → x a b := by
      intro m b hr; induction hr with
      | refl => exact id
      | step p _ i => exact fun q => i (H _ _ (.inr ⟨_, q, p⟩))
    exact aux m b h2 (H _ _ (.inl h1))
  ι p := fun a b => a = b ∧ p a
  ι_tt := rel_ext fun _ _ => ⟨fun h => h.1, fun h => ⟨h, trivial⟩⟩
  ι_ff := rel_ext fun _ _ => ⟨fun h => h.2, fun h => h.elim⟩
  ι_and _ _ := rel_ext fun a _ => ⟨fun ⟨e, p, q⟩ => ⟨a, ⟨rfl, p⟩, e, q⟩,
    fun ⟨_, ⟨e, p⟩, e', q⟩ => by subst e; exact ⟨e', p, q⟩⟩
  ι_or _ _ := rel_ext fun _ _ => and_or_left
  ι_em p := rel_ext fun a _ => ⟨fun h => h.elim (·.1) (·.1),
    fun e => (Classical.em (p a)).elim (fun h => .inl ⟨e, h⟩) (fun h => .inr ⟨e, h⟩)⟩
  ι_nc _ := rel_ext fun _ _ => ⟨fun ⟨_, ⟨e, p⟩, _, q⟩ => by subst e; exact q p, fun h => h.elim⟩
  ι_comm _ _ := rel_ext fun a _ =>
    ⟨fun ⟨_, ⟨e, p⟩, e', q⟩ => by subst e; exact ⟨a, ⟨rfl, q⟩, e', p⟩,
     fun ⟨_, ⟨e, p⟩, e', q⟩ => by subst e; exact ⟨a, ⟨rfl, q⟩, e', p⟩⟩

section model
variable (T E X D : Type)
abbrev StT := T × (X → D)
abbrev St := StT (Option E) X D
variable {T E X D}
/-- same tag, and stores agree except possibly on `W` -/
def agr (W : X → Prop) : Rel (StT T X D) := fun a b => a.1 = b.1 ∧ ∀ y, ¬ W y → a.2 y = b.2 y
open Classical in
noncomputable def upd (s : X → D) (x : X) (w : D) : X → D := fun y => if y = x then w else s y
theorem upd_same (s : X → D) (x : X) (w : D) : upd s x w x = w := if_pos rfl
theorem upd_ne (s : X → D) {x y : X} (w : D) (h : y ≠ x) : upd s x w y = s y := if_neg h

noncomputable instance storeCyl : CylKAT (Rel (StT T X D)) (StT T X D → Prop) X where
  toKAT := relKAT _
  h x := agr (· = x)
  c x b := fun a => ∃ a', agr (· = x) a a' ∧ b a'
  d x y := fun a => a.2 x = a.2 y
  h_one x := rel_le.2 fun a b (e : a = b) => by subst e; exact ⟨rfl, fun _ _ => rfl⟩
  h_c x b := rel_ext fun a e => by
    constructor
    · rintro ⟨m, ⟨n, h1, h2, p⟩, h3⟩
      subst h2
      exact ⟨a, ⟨rfl, n, h1, p⟩, h1.1.trans h3.1, fun y hy => (h1.2 y hy).trans (h3.2 y hy)⟩
    · rintro ⟨m, ⟨h1, n, h2, p⟩, h3⟩
      subst h1
      exact ⟨n, ⟨n, h2, rfl, p⟩, h2.1.symm.trans h3.1,
        fun y hy => (h2.2 y hy).symm.trans (h3.2 y hy)⟩
  h_comm := by
    have key : ∀ (x y : X) (a b : StT T X D), (∃ m, agr (· = x) a m ∧ agr (· = y) m b) →
        ∃ m, agr (· = y) a m ∧ agr (· = x) m b := by
      rintro x y a b ⟨m, h1, h2⟩
      by_cases hxy : x = y
      · subst hxy; exact ⟨m, h1, h2⟩
      refine ⟨(a.1, upd a.2 y (b.2 y)), ⟨rfl, fun z hz => (upd_ne _ _ hz).symm⟩,
        h1.1.trans h2.1, fun z hz => ?_⟩
      by_cases h : z = y
      · subst h; exact upd_same _ _ _
      · exact (upd_ne _ _ h).trans ((h1.2 z hz).trans (h2.2 z h))
    exact fun x y => rel_ext fun a b => ⟨key x y a b, key y x a b⟩
  d_refl x := rel_ext fun _ _ => and_iff_left rfl
  d_trans x y z hy hz := rel_ext fun a b => by
    constructor
    · rintro ⟨e, h⟩
      refine ⟨e, (a.1, upd a.2 x (a.2 y)), ⟨rfl, fun w hw => (upd_ne _ _ hw).symm⟩, ?_, ?_⟩
      · exact (upd_ne _ _ (Ne.symm hy)).trans (upd_same _ _ _).symm
      · exact (upd_same _ _ _).trans (h.trans (upd_ne _ _ (Ne.symm hz)).symm)
    · rintro ⟨e, m, h, p, q⟩
      exact ⟨e, (h.2 y (Ne.symm hy)).trans (p.trans (q.trans (h.2 z (Ne.symm hz)).symm))⟩
  d_fun x y b hxy := rel_ext fun a e => by
    refine ⟨?_, fun h => h.elim⟩
    rintro ⟨m, ⟨e1, n, h1, d1, p1⟩, e2, n', h2, d2, p2⟩
    subst e1
    have : n = n' := Prod.ext (h1.1.symm.trans h2.1) (funext fun z => by
      have base : ∀ z, z ≠ x → n.2 z = n'.2 z := fun z hz => (h1.2 z hz).symm.trans (h2.2 z hz)
      by_cases hz : z = x
      · subst hz; exact d1.trans ((base y (Ne.symm hxy)).trans d2.symm)
      · exact base z hz)
    exact p2 (this ▸ p1)

theorem hs_model : ∀ l : List X, (hs l : Rel (StT T X D)) = agr (· ∈ l)
  | [] => rel_ext fun a b => ⟨fun (e : a = b) => e ▸ ⟨rfl, fun _ _ => rfl⟩,
      fun h => Prod.ext h.1 (funext fun y => h.2 y (by simp))⟩
  | x :: l => by
      show ((hv x : Rel (StT T X D)) * hs l) = _
      rw [hs_model l]
      refine rel_ext fun a b => ⟨?_, fun h => ?_⟩
      · rintro ⟨m, h1, h2⟩
        refine ⟨h1.1.trans h2.1, fun y hy => ?_⟩
        exact (h1.2 y fun e => hy (by simp [e])).trans (h2.2 y fun e => hy (by simp [e]))
      · refine ⟨(a.1, upd a.2 x (b.2 x)), ⟨rfl, fun z hz => (upd_ne _ _ hz).symm⟩, h.1,
          fun z hz => ?_⟩
        by_cases e : z = x
        · subst e; exact upd_same _ _ _
        · exact (upd_ne _ _ e).trans (h.2 z (by simp [e, hz]))

/-- raise e: move to tag e, with the variables in `l` set to anything -/
def mU (e : E) (l : List X) : Rel (St E X D) :=
  fun a b => a.1 = none ∧ b.1 = some e ∧ ∀ y, y ∉ l → a.2 y = b.2 y
/-- handler entry: back to ok, same store -/
def mV (e : E) : Rel (St E X D) := fun a b => a.1 = some e ∧ b.1 = none ∧ a.2 = b.2

/-- **The assumptions are consistent**: for every assignment of forgotten variables to
    exceptions, all faults exist together in one KAT of relations on stores. -/
theorem model_forgets (e : E) (l : List X) :
    Forgets (M := Rel (St E X D)) (fun a => a.1 = none) (fun a => a.1 = some e) (mU e l) (mV e) l where
  indep x := rel_ext fun a b => ⟨fun ⟨h, m, g, p⟩ => ⟨h, g.1.trans p⟩,
    fun ⟨h, p⟩ => ⟨h, a, ⟨rfl, fun _ _ => rfl⟩, p⟩⟩
  back := by
    rw [hs_model]
    refine rel_ext fun a b => ⟨?_, ?_⟩
    · rintro ⟨m, ⟨n, ⟨a', ⟨h1, p⟩, h2⟩, h3, _⟩, h4⟩
      subst h1; subst h3
      exact ⟨a, ⟨rfl, p⟩, h2.1.trans h4.2.1.symm, fun y hy => h4.2.2 ▸ h2.2.2 y hy⟩
    · rintro ⟨a', ⟨h1, p⟩, h2⟩
      subst h1
      exact ⟨(some e, b.2), ⟨(some e, b.2), ⟨a, ⟨rfl, p⟩, p, rfl, h2.2⟩, rfl, rfl⟩, rfl, h2.1.symm.trans p, rfl⟩
  forg := by
    rw [hs_model]
    refine rel_le.2 fun a b => ?_
    rintro ⟨m, h0, n, ⟨a', ⟨h1, p⟩, h2⟩, h3, q⟩
    subst h1; subst h3
    exact ⟨n, ⟨a, ⟨rfl, h0.1.trans p⟩, h0.1.trans p, h2.2.1,
      fun y hy => (h0.2 y hy).trans (h2.2.2 y hy)⟩, rfl, q⟩
end model


/-! # General assignment `x := e`, including self-reference such as `x := x + 1` -/

section general
variable {M B X : Type} [TOps B] [CylKAT M B X]
open CylKAT (c d)

theorem h_fixed {x : X} {b : B} (hb : (J (c M x b) : M) = J b) : (hv x : M) * J b = J b * hv x := by
  have := hs_fixed (M := M) [x] hb; rwa [hs_single] at this
theorem h_idem (x : X) : (hv x : M) * hv x = hv x := by
  have := hs_idem (M := M) [x]; rwa [hs_single] at this
theorem hh (x y : X) : (hv x : M) * hv y = hv y * hv x := CylKAT.h_comm x y
theorem c_congr (x : X) {a b : B} (h : (J a : M) = J b) : (J (c M x a) : M) = J (c M x b) :=
  le_antisymm (cs_mono (M := M) [x] (h ▸ le_refl _)) (cs_mono (M := M) [x] (h ▸ le_refl _))
theorem c_idem (x : X) (b : B) : (J (c M x (c M x b)) : M) = J (c M x b) := cs_idem (M := M) [x] b

/-- equality is symmetric (derived) -/
theorem d_symm_le {x y : X} (hxy : x ≠ y) : (J (d M x y) : M) ≼ J (d M y x) := by
  refine J_le_of (le_zero ?_)
  have e : (J (c M x (and (d M x y) (d M y x))) : M) = 1 := by
    have e1 : (1 : M) = J (c M x (and (d M y x) (d M x y))) :=
      (CylKAT.d_refl y).symm.trans (CylKAT.d_trans x y y hxy hxy)
    rw [e1]; exact c_congr x (by rw [J_and, J_and, J_comm])
  have f : (J (c M x (and (d M x y) (d M y x))) : M) * J (c M x (and (d M x y) (neg (d M y x)))) = 0 :=
    CylKAT.d_fun x y _ hxy
  rw [e, o_mul] at f
  rw [← J_and, ← f]; exact cs_ge (M := M) [x] _
theorem d_symm (x y : X) : (J (d M x y) : M) = J (d M y x) := by
  by_cases h : x = y
  · rw [h]
  · exact le_antisymm (d_symm_le h) (d_symm_le (Ne.symm h))
theorem d_tr {x y z : X} (hx : z ≠ x) (hy : z ≠ y) : (J (d M x z) : M) * J (d M z y) ≼ J (d M x y) := by
  rw [← J_and, show (J (d M x y) : M) = _ from CylKAT.d_trans z x y hx hy]
  exact cs_ge (M := M) [z] _

/-- An expression is given by its graph: `g z` is the test "z = e", for `z` not occurring
    in e (`fr z`).  It may be partial. -/
structure IsExp (fr : X → Prop) (g : X → B) : Prop where
  /-- equals may be substituted -/
  leib : ∀ z w, fr z → fr w → z ≠ w → (J (d M z w) : M) * J (g z) = J (d M z w) * J (g w)
  /-- "z = e" depends on no other fresh variable -/
  indep : ∀ z w, fr z → fr w → w ≠ z → (J (c M w (g z)) : M) = J (g z)
  /-- e has at most one value -/
  fn : ∀ z b, fr z → (J (c M z (and (g z) b)) : M) * J (c M z (and (g z) (neg b))) = 0

/-- `x := e`, computed through the scratch variable `z`, which is forgotten afterwards. -/
def asgE (z x : X) (g : X → B) : M := hv z * J (g z) * (hv x * J (d M x z)) * hv z
variable (M) in
/-- `b[e/x]` -/
def subE (z x : X) (g : X → B) (b : B) : B :=
  c M z (and (g z) (c M x (and (d M x z) b)))
variable (M) in
/-- `e` has a value -/
def dom (z : X) (g : X → B) : B := c M z (g z)

/-- choosing a value functionally: `(h; g) b = c(g ∧ b) (h; g)` -/
theorem pick_law (x : X) (g b : B)
    (hfn : (J (c M x (and g b)) : M) * J (c M x (and g (neg b))) = 0) :
    (hv x : M) * J g * J b = J (c M x (and g b)) * (hv x * J g) := by
  have z1 : (J (c M x (and g b)) : M) * (hv x * J g * J (neg b)) = 0 := by
    apply le_zero; refine le_trans (le_g (h1 x) _) ?_
    have : (J (c M x (and g b)) : M) * (hv x * J g * J (neg b)) * hv x
        = J (c M x (and g b)) * (hv x * J (and g (neg b)) * hv x) := by
      rw [J_and]; simp only [mul_assoc]
    rw [this, hc, ← mul_assoc, hfn, z_mul]; exact le_refl _
  have z2 : (J (neg (c M x (and g b))) : M) * (hv x * J g * J b) = 0 := by
    apply le_zero; refine le_trans (le_g (h1 x) _) ?_
    have : (J (neg (c M x (and g b))) : M) * (hv x * J g * J b) * hv x
        = J (neg (c M x (and g b))) * (hv x * J (and g b) * hv x) := by
      rw [J_and]; simp only [mul_assoc]
    rw [this, hc, ← mul_assoc, J_cn, z_mul]; exact le_refl _
  have e1 : (hv x : M) * J g * J b = J (c M x (and g b)) * (hv x * J g * J b) := by
    have e : ((J (c M x (and g b)) : M) + J (neg (c M x (and g b)))) * (hv x * J g * J b)
        = hv x * J g * J b := by rw [J_em, o_mul]
    rw [add_mul, z2, add_z] at e; exact e.symm
  have e2 : (J (c M x (and g b)) : M) * (hv x * J g)
      = J (c M x (and g b)) * (hv x * J g * J b) := by
    have e : (J (c M x (and g b)) : M) * (hv x * J g) * (J b + J (neg b))
        = J (c M x (and g b)) * (hv x * J g) := by rw [J_em, mul_o]
    rw [mul_add, mul_assoc _ (hv x * J g), mul_assoc _ (hv x * J g), z1, add_z] at e
    exact e.symm
  rw [e1, ← e2]

variable {fr : X → Prop} {g : X → B}

/-- the scratch variable is hidden on both sides -/
theorem asgE_hide (z x : X) (g : X → B) :
    (hv z : M) * asgE z x g = asgE z x g ∧ (asgE z x g : M) * hv z = asgE z x g := by
  unfold asgE
  exact ⟨by simp only [← mul_assoc, h_idem], by simp only [mul_assoc, h_idem]⟩

/-- **General assignment law**: `(x := e) b = b[e/x] (x := e)`, for `b` not using the scratch
    variable.  `e` may mention `x`. -/
theorem asgE_law (E : IsExp (M := M) fr g) {z x : X} (hz : fr z) (hxz : x ≠ z) {b : B}
    (hb : (J (c M z b) : M) = J b) :
    (asgE z x g : M) * J b = J (subE M z x g b) * asgE z x g := by
  unfold asgE subE
  rw [mul_assoc _ (hv z), h_fixed hb, ← mul_assoc, mul_assoc _ (hv x * _) (J b),
    pick_law x (d M x z) b (CylKAT.d_fun x z b hxz), ← mul_assoc,
    pick_law z (g z) _ (E.fn z _ hz)]
  simp only [mul_assoc]

/-- For `e` a variable this is the simple assignment. -/
theorem isExp_var (y : X) : IsExp (M := M) (· ≠ y) (fun z => d M z y) where
  leib z w hz hw hzw := by
    have a : (J (d M z w) : M) * J (d M z y) ≼ J (d M w y) := by
      rw [d_symm z w]; exact d_tr hzw hz
    have b : (J (d M z w) : M) * J (d M w y) ≼ J (d M z y) := d_tr (Ne.symm hzw) hw
    have ma := mul_le_l (J (d M z w) : M) a
    have mb := mul_le_l (J (d M z w) : M) b
    rw [← mul_assoc, J_idem] at ma mb
    exact le_antisymm ma mb
  indep z w hz hw hwz := cs_d_one hwz hw
  fn z b hz := CylKAT.d_fun z y b hz
theorem asgE_var {x y z : X} (hxy : x ≠ y) (hzx : z ≠ x) (hzy : z ≠ y) :
    (asgE z x (fun z => d M z y) : M) = hv z * asg x y := by
  have e1 : (hv x : M) * J (d M z y) = J (d M z y) * hv x :=
    h_fixed (cs_d_one (Ne.symm hzx) hxy)
  have e2 : (hv z : M) * J (d M x y) = J (d M x y) * hv z := h_fixed (cs_d_one hzx hzy)
  have e3 : (hv z : M) * (J (d M x z) * J (d M z y)) * hv z = J (d M x y) * hv z := by
    rw [← J_and, hc]
    exact congrArg (· * (hv z : M)) (CylKAT.d_trans z x y hzx hzy).symm
  unfold asgE asg
  calc (hv z : M) * J (d M z y) * (hv x * J (d M x z)) * hv z
      = hv z * (J (d M z y) * hv x) * J (d M x z) * hv z := by simp only [mul_assoc]
    _ = hv x * (hv z * (J (d M x z) * J (d M z y)) * hv z) := by
        rw [← e1, J_comm (d M x z)]; simp only [← mul_assoc]; rw [hh z x]
    _ = hv z * (hv x * J (d M x y)) := by
        rw [e3, ← e2, ← mul_assoc, ← mul_assoc, hh x z]

/-- **The scratch variable does not matter**, once both candidates are hidden. -/
theorem asgE_scratch (E : IsExp (M := M) fr g) {z w x : X} (hz : fr z) (hw : fr w)
    (hzw : z ≠ w) (hxz : x ≠ z) (hxw : x ≠ w) :
    (hv w : M) * asgE z x g = hv z * asgE w x g := by
  have mid : ∀ z w : X, fr z → fr w → z ≠ w → x ≠ z → x ≠ w →
      (hv w : M) * asgE z x g
        = hv z * hv w * (J (d M z w) * (J (g z) * (hv x * J (d M x z)))) * (hv z * hv w) := by
    intro z w hz hw hzw hxz hxw
    have a1 : (hv w : M) * J (g z) = J (g z) * hv w := h_fixed (E.indep z w hz hw (Ne.symm hzw))
    have a2 : (hv w : M) * J (d M x z) = J (d M x z) * hv w :=
      h_fixed (cs_d_one (Ne.symm hxw) (Ne.symm hzw))
    have a3 : (hv w : M) * J (d M z w) * hv w = hv w := by
      rw [hc, c_congr w (d_symm z w), c_d (Ne.symm hzw), o_mul]
    have pull : (hv w : M) * (J (g z) * (hv x * J (d M x z)))
        = J (g z) * (hv x * J (d M x z)) * hv w := by
      rw [← mul_assoc, a1, mul_assoc, ← mul_assoc (hv w) (hv x), hh w x, mul_assoc (hv x) (hv w),
        a2]; simp only [mul_assoc]
    calc (hv w : M) * asgE z x g
        = hv z * hv w * (J (g z) * (hv x * J (d M x z))) * hv z := by
          unfold asgE; rw [hh z w]; simp only [mul_assoc]
      _ = hv z * (hv w * J (d M z w) * hv w) * (J (g z) * (hv x * J (d M x z))) * hv z := by
          rw [a3]
      _ = hv z * hv w * J (d M z w) * (hv w * (J (g z) * (hv x * J (d M x z)))) * hv z := by
          simp only [mul_assoc]
      _ = _ := by rw [pull, hh z w]; simp only [mul_assoc]
  rw [mid z w hz hw hzw hxz hxw, mid w z hw hz (Ne.symm hzw) hxw hxz, hh w z]
  have b1 : (hv x : M) * J (d M z w) = J (d M z w) * hv x := h_fixed (cs_d_one hxz hxw)
  have b2 : (J (d M z w) : M) * J (d M x z) = J (d M z w) * J (d M x w) := by
    have a : (J (d M z w) : M) * J (d M x z) ≼ J (d M x w) := by
      rw [J_comm]; exact d_tr (Ne.symm hxz) hzw
    have b : (J (d M z w) : M) * J (d M x w) ≼ J (d M x z) := by
      rw [J_comm, d_symm z w]; exact d_tr (Ne.symm hxw) (Ne.symm hzw)
    have ma := mul_le_l (J (d M z w) : M) a
    have mb := mul_le_l (J (d M z w) : M) b
    rw [← mul_assoc, J_idem] at ma mb
    exact le_antisymm ma mb
  have core : (J (d M z w) : M) * (J (g z) * (hv x * J (d M x z)))
      = J (d M w z) * (J (g w) * (hv x * J (d M x w))) := by
    have dd : (J (d M z w) : M) = J (d M z w) * J (d M z w) := (J_idem _).symm
    calc (J (d M z w) : M) * (J (g z) * (hv x * J (d M x z)))
        = J (d M z w) * J (g z) * (hv x * J (d M x z)) := by simp only [mul_assoc]
      _ = J (d M z w) * J (g w) * (hv x * J (d M x z)) := by rw [E.leib z w hz hw hzw]
      _ = J (g w) * (hv x * (J (d M z w) * J (d M x z))) := by
          rw [J_comm (d M z w), mul_assoc, ← mul_assoc (J (d M z w)), ← b1]
          simp only [mul_assoc]
      _ = J (g w) * (J (d M z w) * hv x * J (d M x w)) := by rw [b2, ← b1]; simp only [mul_assoc]
      _ = _ := by
          rw [d_symm w z, ← mul_assoc, ← mul_assoc, J_comm (g w)]; simp only [mul_assoc]
  rw [core]

/-! ### Overwriting, partiality and faults -/
/-- running `x := e` and then forgetting `x` only checks that `e` has a value -/
theorem asgE_forget {z x : X} (hxz : x ≠ z) (g : X → B) :
    (asgE z x g : M) * hv x = J (dom M z g) * (hv z * hv x) := by
  unfold asgE dom
  calc (hv z : M) * J (g z) * (hv x * J (d M x z)) * hv z * hv x
      = hv z * J (g z) * (hv x * J (d M x z) * hv x) * hv z := by
        rw [mul_assoc _ (hv z) (hv x), hh z x]; simp only [mul_assoc]
    _ = hv z * J (g z) * hv z * hv x := by
        rw [hc, c_d hxz, o_mul, mul_assoc _ (hv x), hh x z]; simp only [mul_assoc]
    _ = _ := by rw [hc, mul_assoc]
/-- **Overwrite**: `x := e; x := e'` is `x := e'` if `e` always has a value and `e'` does
    not use `x`. -/
theorem asgE_overwrite {g' : X → B} {z x : X} (hxz : x ≠ z)
    (htot : (J (dom M z g) : M) = 1) (hx : (J (c M x (g' z)) : M) = J (g' z)) :
    (asgE z x g : M) * asgE z x g' = asgE z x g' := by
  have e : (hv x : M) * asgE z x g' = asgE z x g' := by
    unfold asgE
    simp only [← mul_assoc]
    rw [hh x z, mul_assoc (hv z) (hv x), h_fixed hx]
    simp only [mul_assoc]
    rw [← mul_assoc (hv x) (hv x), h_idem]
  conv => lhs; rw [← e]
  rw [← mul_assoc, asgE_forget hxz, htot, o_mul, mul_assoc, e, (asgE_hide z x g').1]
/-- assigning any total expression to a variable about to be forgotten does nothing -/
theorem asgE_dead {z x : X} (hxz : x ≠ z) (htot : (J (dom M z g) : M) = 1)
    {l : List X} (hx : x ∈ l) : (asgE z x g : M) * hs l = hv z * hs l := by
  conv => lhs; rw [← h_mem hx]
  rw [← mul_assoc, asgE_forget hxz, htot, o_mul, mul_assoc, h_mem hx]

variable {k f : B} {u v : M} {l : List X}
theorem Forgets.asgEk (H : Forgets k f u v l) (z x : X) (g : X → B) :
    (asgE z x g : M) * ok k = ok k * asgE z x g := by
  have hx := H.hk [x]; have hz := H.hk [z]; rw [hs_single] at hx hz
  have t : ∀ b : B, (J b : M) * ok k = ok k * J b := fun b => KAT.ι_comm _ _
  unfold asgE
  calc (hv z : M) * J (g z) * (hv x * J (d M x z)) * hv z * ok k
      = hv z * J (g z) * hv x * J (d M x z) * (hv z * ok k) := by simp only [mul_assoc]
    _ = hv z * J (g z) * hv x * (J (d M x z) * ok k) * hv z := by rw [hz]; simp only [mul_assoc]
    _ = hv z * J (g z) * (hv x * ok k) * J (d M x z) * hv z := by rw [t]; simp only [mul_assoc]
    _ = hv z * (J (g z) * ok k) * hv x * J (d M x z) * hv z := by rw [hx]; simp only [mul_assoc]
    _ = hv z * ok k * J (g z) * hv x * J (d M x z) * hv z := by rw [t]; simp only [mul_assoc]
    _ = _ := by rw [hz]; simp only [mul_assoc]
theorem ok_test (b : B) : (ok k : M) * J b = ok k * J b * ok k := by
  unfold ok; rw [mul_assoc, show (J b : M) * KAT.ι k = KAT.ι k * J b from KAT.ι_comm _ _,
    ← mul_assoc]; exact congrArg (· * _) (ok_ok k).symm
/-- the general assignment law between programs -/
theorem Forgets.asgE_prog (H : Forgets k f u v l) (E : IsExp (M := M) fr g) {z x : X}
    (hz : fr z) (hxz : x ≠ z) {b : B} (hb : (J (c M z b) : M) = J b) :
    lift k (asgE z x g : M) * lift k (J b) = lift k (J (subE M z x g b)) * lift k (asgE z x g) := by
  have h1 : ok k * (asgE z x g : M) = ok k * asgE z x g * ok k := by
    rw [mul_assoc, H.asgEk, ← mul_assoc, ok_ok]
  rw [lift_mul _ _ _ h1, lift_mul _ _ _ (ok_test _), asgE_law E hz hxz hb]

/-- `x := e`, raising the fault if `e` has no value (overflow, division by zero, ...) -/
def asgC (k f : B) (u : M) (z x : X) (g : X → B) : M :=
  lift k (asgE z x g) + lift k (J (neg (dom M z g)) * u * J f)
/-- under a precondition that gives `e` a value, checked and unchecked assignment agree -/
theorem asgC_safe (u : M) {z x : X} {b : B} (hb : (J b : M) ≼ J (dom M z g)) :
    lift k (J b) * asgC k f u z x g = lift k (J b) * lift k (asgE z x g) := by
  unfold asgC
  rw [mul_add, lift_mul _ _ _ (ok_test _), lift_mul _ _ _ (ok_test _), lift_add,
    ← mul_assoc (J b), ← mul_assoc (J b), J_of_le hb, z_mul, z_mul, add_z]
/-- where `e` has no value, checked assignment is exactly the fault -/
theorem asgC_fault (u : M) {z x : X} {b : B}
    (hb : (J b : M) ≼ J (neg (dom M z g))) :
    lift k (J b) * asgC k f u z x g = lift k (J b) * raise k u f := by
  have s : (asgE z x g : M) = J (dom M z g) * asgE z x g := by
    have e : (hv z : M) * J (g z) = J (dom M z g) * (hv z * J (g z)) := by
      have a : (J (neg (dom M z g)) : M) * (hv z * J (g z)) = 0 := by
        apply le_zero; refine le_trans (le_g (h1 z) _) ?_
        rw [mul_assoc, hc, ← mul_assoc]; unfold dom; rw [J_cn, z_mul]; exact le_refl _
      have b : ((J (dom M z g) : M) + J (neg (dom M z g))) * (hv z * J (g z)) = hv z * J (g z) := by
        rw [J_em, o_mul]
      rw [add_mul, a, add_z] at b; exact b.symm
    unfold asgE; conv => lhs; rw [e]
    simp only [mul_assoc]
  have hb0 : (J b : M) * J (dom M z g) = 0 := by
    rw [← J_mul_of_le hb, mul_assoc, J_cn, mul_z]
  unfold asgC raise
  rw [mul_add, lift_mul _ _ _ (ok_test _), lift_mul _ _ _ (ok_test _), lift_mul _ _ _ (ok_test _),
    lift_add, s, ← mul_assoc (J b), hb0, z_mul, z_add, ← mul_assoc (J b), ← mul_assoc (J b),
    J_mul_of_le hb, mul_assoc]
end general

/-! ## General assignment in the store model -/
section exprmodel
variable {T E X D : Type}
/-- the graph of a (possibly partial) expression on stores -/
def gr (e : (X → D) → Option D) : X → (StT T X D → Prop) := fun z a => e a.2 = some (a.2 z)
/-- `z` does not occur in `e` -/
def notIn (e : (X → D) → Option D) (z : X) : Prop :=
  ∀ s t : X → D, (∀ y, y ≠ z → s y = t y) → e s = e t
theorem isExp_model (e : (X → D) → Option D) :
    IsExp (M := Rel (StT T X D)) (notIn e) (gr (T := T) e) where
  leib z w _ _ _ := rel_ext fun a b => by
    constructor
    · rintro ⟨m, ⟨h, p⟩, h', q⟩; subst h
      exact ⟨a, ⟨rfl, p⟩, h', q.trans (congrArg some p)⟩
    · rintro ⟨m, ⟨h, p⟩, h', q⟩; subst h
      exact ⟨a, ⟨rfl, p⟩, h', q.trans (congrArg some p.symm)⟩
  indep z w _ hw hwz := rel_ext fun a b => by
    constructor
    · rintro ⟨h, m, r, p⟩
      exact ⟨h, (hw _ _ r.2).trans (p.trans (congrArg some (r.2 z (Ne.symm hwz)).symm))⟩
    · rintro ⟨h, p⟩; exact ⟨h, a, ⟨rfl, fun _ _ => rfl⟩, p⟩
  fn z b hz := rel_ext fun a t => by
    refine ⟨?_, fun h => h.elim⟩
    rintro ⟨m, ⟨h, n, r, p, q⟩, h', n', r', p', q'⟩
    subst h
    have base : ∀ y, y ≠ z → n.2 y = n'.2 y := fun y hy => (r.2 y hy).symm.trans (r'.2 y hy)
    have ez : n.2 z = n'.2 z := Option.some.inj (p.symm.trans ((hz _ _ base).trans p'))
    have : n = n' := Prod.ext (r.1.symm.trans r'.1) (funext fun y => by
      by_cases hy : y = z
      · subst hy; exact ez
      · exact base y hy)
    exact q' (this ▸ q)

/-- **Correctness**: `asgE` runs exactly the assignment that evaluates `e` in the OLD store,
    then stores the value in `x`; only the scratch variable is left arbitrary. -/
theorem asgE_model (e : (X → D) → Option D) {z x : X} (hz : notIn e z) (hxz : x ≠ z)
    (a b : StT T X D) :
    (asgE z x (gr e) : Rel (StT T X D)) a b ↔
      a.1 = b.1 ∧ ∃ w, e a.2 = some w ∧ ∀ y, y ≠ z → b.2 y = upd a.2 x w y := by
  constructor
  · rintro ⟨m5, ⟨m2, ⟨m1, r1, e1, p1⟩, m4, r2, e2, p2⟩, r3⟩
    subst e1; subst e2
    refine ⟨r1.1.trans (r2.1.trans r3.1), m1.2 z, (hz _ _ r1.2).trans p1, fun y hy => ?_⟩
    rw [← r3.2 y hy]
    by_cases hx : y = x
    · subst hx; exact (p2.trans (r2.2 z (Ne.symm hxz)).symm).trans (upd_same _ _ _).symm
    · exact ((r2.2 y hx).symm.trans (r1.2 y hy).symm).trans (upd_ne _ _ hx).symm
  · rintro ⟨h, w, he, hb⟩
    let s1 := upd a.2 z w
    have k1 : ∀ y, y ≠ z → a.2 y = s1 y := fun y hy => (upd_ne _ _ hy).symm
    have k2 : ∀ y, ¬ y = x → s1 y = upd s1 x w y := fun y hy => (upd_ne _ _ hy).symm
    refine ⟨(a.1, upd s1 x w), ⟨(a.1, s1), ⟨(a.1, s1), ⟨rfl, k1⟩, rfl, ?_⟩,
      (a.1, upd s1 x w), ⟨rfl, k2⟩, rfl, ?_⟩, h, fun y hy => ?_⟩
    · show e s1 = some (s1 z)
      rw [← hz _ _ k1, he]; exact congrArg some (upd_same _ _ _).symm
    · show upd s1 x w x = upd s1 x w z
      rw [upd_same, upd_ne _ _ (Ne.symm hxz)]; exact (upd_same _ _ _).symm
    · rw [hb y hy]
      by_cases hx : y = x
      · subst hx; exact (upd_same _ _ _).trans (upd_same _ _ _).symm
      · exact (upd_ne _ _ hx).trans ((k1 y hy).symm.trans (upd_ne _ _ hx).symm)

/-- Self-reference: `x := x + 1` on natural-number stores really increments `x`. -/
example {z x : X} (hxz : x ≠ z) (a b : St E X Nat) :
    (asgE z x (gr fun s => some (s x + 1)) : Rel (St E X Nat)) a b →
      b.2 x = a.2 x + 1 := fun h => by
  obtain ⟨_, w, e, p⟩ := (asgE_model _ (fun s t h => by rw [h x hxz]) hxz a b).1 h
  rw [p x hxz, upd_same]; exact (Option.some.inj e).symm

/-- A heap held in one variable: `*p := v` is the self-referential `H := store(H, p, v)`. -/
theorem heap_write (st : D → D → D → Option D) {z H p v : X} (h1 : H ≠ z) (h2 : p ≠ z)
    (h3 : v ≠ z) (a b : St E X D) :
    (asgE z H (gr fun s => st (s H) (s p) (s v)) : Rel (St E X D)) a b ↔
      a.1 = b.1 ∧ ∃ w, st (a.2 H) (a.2 p) (a.2 v) = some w ∧
        ∀ y, y ≠ z → b.2 y = upd a.2 H w y :=
  asgE_model _ (fun s t h => by rw [h H h1, h p h2, h v h3]) h1 a b
end exprmodel


/-! # Separating conjunction and the frame rule -/

/-- CylKAT with an ok-test `okk`, weakest preconditions `box`, and separating conjunction on
    ok states.  `box_iff` for all `x : M`, not just tests, is what makes `box` compose. -/
class SepKAT (M : Type) (B X : outParam Type) [TOps B] extends CylKAT M B X where
  okk : B
  ok_c : ∀ x, ι (c x okk) = ι okk
  box : M → B → B
  box_iff : ∀ (x p : M) (b : B), x * p * ι (neg b) = zero ↔ x * ι (neg (box p b)) = zero
  emp : B
  sep : B → B → B
  wand : B → B → B
  sep_comm : ∀ a b, ι (sep a b) = ι (sep b a)
  sep_assoc : ∀ a b r, ι (sep (sep a b) r) = ι (sep a (sep b r))
  sep_emp : ∀ a, ι (sep a emp) = ι (and okk a)
  sep_ok : ∀ a b, ι (sep a b) * ι okk = ι (sep a b)
  sep_wand : ∀ a r b, ι (sep a r) + ι b = ι b ↔
    ι (and okk a) + ι (wand r b) = ι (wand r b)
  /-- quantifiers pass over assertions that do not mention the variable -/
  sep_c : ∀ x b r, ι (c x r) = ι r → ι (c x (sep b r)) = ι (sep (c x b) r)

section sep
variable {M B X : Type} [TOps B] [SepKAT M B X]
open CylKAT (c d)
open SepKAT (box sep wand emp)
variable (M) in
abbrev K : B := SepKAT.okk M

theorem J_or (a b : B) : (J (or a b) : M) = J a + J b := KAT.ι_or a b
theorem J_and_le_l (a b : B) : (J (and a b) : M) ≼ J a := by
  rw [J_and]; have := mul_le_l (J a : M) (J_le_one (M := M) b); rwa [mul_o] at this
theorem J_and_le_r (a b : B) : (J (and a b) : M) ≼ J b := by
  rw [J_and]; have := mul_le_r (J b : M) (J_le_one (M := M) a); rwa [o_mul] at this
theorem J_le_and {a b e : B} (h : (J a : M) ≼ J b) (g : (J a : M) ≼ J e) :
    (J a : M) ≼ J (and b e) := by
  rw [J_and, ← J_idem a]; exact mul_le h g
theorem J_or_l (a b : B) : (J a : M) ≼ J (or a b) := by rw [J_or]; exact le_add_l _ _
theorem J_or_r (a b : B) : (J b : M) ≼ J (or a b) := by rw [J_or]; exact le_add_r _ _
theorem J_or_le {a b e : B} (h : (J a : M) ≼ J e) (g : (J b : M) ≼ J e) :
    (J (or a b) : M) ≼ J e := by rw [J_or]; exact add_le h g

/-! ### Weakest preconditions -/
theorem box_le {a b : B} {p : M} :
    (J a : M) ≼ J (box p b) ↔ (J a : M) * p * J (neg b) = 0 :=
  ⟨fun h => (SepKAT.box_iff _ _ _).2 (J_of_le h), fun h => J_le_of ((SepKAT.box_iff _ _ _).1 h)⟩
theorem box_self (p : M) (b : B) : (J (box p b) : M) * p * J (neg b) = 0 := box_le.1 (le_refl _)
theorem weaken {x : M} {a b : B} (h : x * J (neg a) = 0) (g : (J a : M) ≼ J b) :
    x * J (neg b) = 0 := by
  have e : x * (J a + J (neg a)) * J (neg b) = x * J (neg b) := by rw [J_em, mul_o]
  rw [mul_add, h, add_z, mul_assoc, J_of_le g, mul_z] at e; exact e.symm
theorem box_mono (p : M) {a b : B} (h : (J a : M) ≼ J b) : (J (box p a) : M) ≼ J (box p b) :=
  box_le.2 (weaken (box_self p a) h)
theorem box_seq (p q : M) (b : B) : (J (box (p * q) b) : M) = J (box p (box q b)) := by
  apply le_antisymm
  · exact box_le.2 ((SepKAT.box_iff _ _ _).1 (by rw [mul_assoc (J _) p q]; exact box_self _ _))
  · refine box_le.2 ?_
    rw [← mul_assoc (J _) p q]; exact (SepKAT.box_iff _ _ _).2 (box_self p _)

/-! ### Laws of separating conjunction -/
theorem sep_adj {a r b : B} : (J (sep M a r) : M) ≼ J b ↔ (J (and (K M) a) : M) ≼ J (wand M r b) :=
  SepKAT.sep_wand a r b
theorem sep_mono_l {a b : B} (r : B) (h : (J a : M) ≼ J b) : (J (sep M a r) : M) ≼ J (sep M b r) :=
  sep_adj.2 (le_trans (J_le_and (J_and_le_l _ _) (le_trans (J_and_le_r _ _) h))
    (sep_adj.1 (le_refl _)))
theorem sep_k (a r : B) : (J (sep M (and (K M) a) r) : M) = J (sep M a r) :=
  le_antisymm (sep_mono_l r (J_and_le_r _ _))
    (sep_adj.2 (le_trans (J_le_and (J_and_le_l _ _) (le_refl _)) (sep_adj.1 (le_refl _))))
theorem sep_le_ok (a r : B) : (J (sep M a r) : M) ≼ J (K M) := by
  have e : (J (sep M a r) : M) * J (K M) = J (sep M a r) := SepKAT.sep_ok a r
  rw [← e, ← J_and]; exact J_and_le_r _ _
/-- only the ok part of `a` counts -/
theorem sep_mono_ok {a b : B} (r : B) (h : (J (and (K M) a) : M) ≼ J b) :
    (J (sep M a r) : M) ≼ J (sep M b r) := by rw [← sep_k a r]; exact sep_mono_l r h
theorem sep_none {a : B} (r : B) (h : (J (and (K M) a) : M) = 0) : (J (sep M a r) : M) = 0 := by
  have : (J (sep M a r) : M) ≼ J ff := sep_adj.2 (by rw [h]; exact z_add _)
  rw [show (J ff : M) = 0 from KAT.ι_ff] at this; exact le_zero this
theorem sep_or (a b r : B) :
    (J (sep M (or a b) r) : M) ≼ J (or (sep M a r) (sep M b r)) := by
  refine sep_adj.2 ?_
  rw [J_and, J_or, mul_add, ← J_and, ← J_and]
  exact add_le (sep_adj.1 (J_or_l _ _)) (sep_adj.1 (J_or_r _ _))

/-! ### Locality -/
variable (M) in
/-- `r` does not mention the variables in `V` -/
def Indep (V : List X) (r : B) : Prop := ∀ x ∈ V, (J (c M x r) : M) = J r
/-- `p` is local, changes only the variables in `V`, and `g` is the set of tolerated faults.
    The frame field is the frame rule in weakest-precondition form. -/
structure Loc (g : B) (V : List X) (p : M) : Prop where
  prog : flt (K M) * p = flt (K M)
  frame : ∀ b r, (J b : M) ≼ J (K M) → Indep M V r →
    (J (sep M (box p (or b g)) r) : M) ≼ J (box p (or (sep M b r) g))

/-- **Frame rule.**  `{b} p {e, or a fault in g}` gives `{b ∗ r} p {e ∗ r, or a fault in g}`. -/
theorem frame_rule {g : B} {V : List X} {p : M} (L : Loc g V p) {b e r : B}
    (he : (J e : M) ≼ J (K M)) (hr : Indep M V r)
    (h : (J b : M) * p * J (neg (or e g)) = 0) :
    (J (sep M b r) : M) * p * J (neg (or (sep M e r) g)) = 0 :=
  box_le.1 (le_trans (sep_mono_l r (box_le.2 h)) (L.frame e r he hr))

theorem Loc.wider {g : B} {V W : List X} {p : M} (L : Loc g V p) (h : ∀ x ∈ V, x ∈ W) :
    Loc g W p := ⟨L.prog, fun b r hb hr => L.frame b r hb fun x hx => hr x (h x hx)⟩

section closure
variable {g : B} (hg : (J g : M) ≼ flt (K M))
include hg
/-- faults already present stay put -/
theorem fault_box {p : M} (hp : flt (K M) * p = flt (K M)) {b : B} (h : (J g : M) ≼ J b) :
    (J g : M) ≼ J (box p b) := by
  refine box_le.2 ?_
  have e : (J g : M) = J g * flt (K M) := (J_mul_of_le (b := neg (K M)) hg).symm
  rw [e, mul_assoc (J g) (flt _) p, hp, ← e]; exact J_of_le h
omit hg in
/-- in fault states, a weakest precondition is just the tolerated faults -/
theorem box_split {p : M} (hp : flt (K M) * p = flt (K M)) {b : B} (hb : (J b : M) ≼ J (K M)) :
    (J (box p (or b g)) : M) ≼ J (or (and (K M) (box p (or b g))) g) := by
  generalize hw : box p (or b g) = w
  have h0 : (J w : M) * p * J (neg (or b g)) = 0 := hw ▸ box_self p _
  have h1 : (J (and w (neg (K M))) : M) ≼ J (or b g) := by
    refine J_le_of ?_
    have : (J (neg (K M)) : M) * (J w * p * J (neg (or b g))) = 0 := by rw [h0, mul_z]
    rw [J_and, J_comm w]
    have hp' : (J (neg (K M)) : M) * p = J (neg (K M)) := hp
    rw [← mul_assoc, ← mul_assoc, J_comm _ w, mul_assoc (J w), hp', J_comm w] at this
    exact this
  have h2 : (J (and w (neg (K M))) : M) ≼ J g := by
    have e := J_mul_of_le h1
    rw [J_or, mul_add] at e
    have z : (J (and w (neg (K M))) : M) * J b = 0 := by
      rw [J_and, mul_assoc, J_comm _ b, J_of_le hb, mul_z]
    rw [z, z_add] at e; rw [← e]
    have := mul_le_r (J g : M) (J_le_one (M := M) (and w (neg (K M)))); rwa [o_mul] at this
  have e : (J w : M) = J (and (K M) w) + J (and w (neg (K M))) := by
    rw [J_and, J_and, J_comm (K M), ← mul_add, J_em, mul_o]
  rw [e, J_or]; exact add_le (le_add_l _ _) (le_trans h2 (le_add_r _ _))

theorem Loc.seq {V W : List X} {p q : M} (P : Loc g V p) (Q : Loc g W q) :
    Loc g (V ++ W) (p * q) where
  prog := by rw [← mul_assoc, P.prog, Q.prog]
  frame b r hb hr := by
    have hV : Indep M V r := fun x hx => hr x (List.mem_append.2 (.inl hx))
    have hW : Indep M W r := fun x hx => hr x (List.mem_append.2 (.inr hx))
    rw [box_seq p q (or (sep M b r) g)]
    have H : (J (box (p * q) (or b g)) : M)
        ≼ J (box p (or (and (K M) (box q (or b g))) g)) := by
      rw [box_seq]; exact box_mono p (box_split Q.prog hb)
    refine le_trans (sep_mono_l r H) ?_
    refine le_trans (P.frame _ r (J_and_le_l _ _) hV) (box_mono p (J_or_le ?_ ?_))
    · rw [sep_k]; exact Q.frame b r hb hW
    · exact fault_box hg Q.prog (J_or_r _ _)
omit hg in
theorem Loc.choice {V W : List X} {p q : M} (P : Loc g V p) (Q : Loc g W q) :
    Loc g (V ++ W) (p + q) where
  prog := by rw [mul_add, P.prog, Q.prog, add_idem]
  frame b r hb hr := by
    have hV : Indep M V r := fun x hx => hr x (List.mem_append.2 (.inl hx))
    have hW : Indep M W r := fun x hx => hr x (List.mem_append.2 (.inr hx))
    have s := box_self (p + q) (or b g)
    rw [mul_add, add_mul] at s
    have s1 : (J (box (p + q) (or b g)) : M) ≼ J (box p (or b g)) :=
      box_le.2 (le_zero (by have := le_add_l (J (box (p + q) (or b g)) * p * J (neg (or b g)))
                              (J (box (p + q) (or b g)) * q * J (neg (or b g)))
                            rwa [s] at this))
    have s2 : (J (box (p + q) (or b g)) : M) ≼ J (box q (or b g)) :=
      box_le.2 (le_zero (by have := le_add_r (J (box (p + q) (or b g)) * p * J (neg (or b g)))
                              (J (box (p + q) (or b g)) * q * J (neg (or b g)))
                            rwa [s] at this))
    refine box_le.2 ?_
    rw [mul_add, add_mul, box_le.1 (le_trans (sep_mono_l r s1) (P.frame b r hb hV)),
      box_le.1 (le_trans (sep_mono_l r s2) (Q.frame b r hb hW)), z_add]
omit hg in
theorem inv_star {p : M} {y : B} (h : (J y : M) * p * J (neg y) = 0) :
    (J y : M) * star p * J (neg y) = 0 := by
  have h1 : (J y : M) * p ≼ p * J y := by
    have e : (J y : M) * p * (J y + J (neg y)) = J y * p := by rw [J_em, mul_o]
    rw [mul_add, h, add_z] at e; rw [← e, mul_assoc]
    have := mul_le_r (p * J y) (J_le_one (M := M) y); rwa [o_mul] at this
  have h2 : (J y : M) * star p ≼ star p * J y := by
    refine star_r (add_le ?_ ?_)
    · have := mul_le_r (J y : M) (one_le_star p); rwa [o_mul] at this
    · rw [mul_assoc]
      refine le_trans (mul_le_l _ h1) ?_
      rw [← mul_assoc]
      exact mul_le_r _ (le_trans (mul_le_l _ (le_star p)) (star_star_le p))
  refine le_zero (le_trans (mul_le_r _ h2) ?_)
  rw [mul_assoc, J_nc, mul_z]; exact le_refl _
/-- **Iteration preserves locality.** -/
theorem Loc.star {V : List X} {p : M} (P : Loc g V p) : Loc g V (star p) where
  prog := (progFKAT (M := M) (E := Empty) (K M) (fun _ => 1)).star ⟨p, P.prog⟩ |>.2
  frame b r hb hr := by
    have ps : flt (K M) * WKA.star p = flt (K M) :=
      (progFKAT (M := M) (E := Empty) (K M) (fun _ => 1)).star ⟨p, P.prog⟩ |>.2
    generalize hI : box (WKA.star p) (or b g) = I
    have h0 : (J I : M) * WKA.star p * J (neg (or b g)) = 0 := hI ▸ box_self _ _
    have post : (J I : M) ≼ J (or b g) := J_le_of (le_zero (by
      have := mul_le_r (J (neg (or b g))) (le_g (one_le_star p) (J I)); rwa [h0] at this))
    have step : (J I : M) ≼ J (box p I) := box_le.2 (by
      rw [← hI]
      refine (SepKAT.box_iff _ _ _).1 (le_zero ?_)
      have := mul_le_r (J (neg (or b g))) (mul_le_l (J I : M) (mul_star_le p))
      rw [h0, ← mul_assoc, ← hI] at this; exact this)
    have spl : (J I : M) ≼ J (or (and (K M) I) g) := hI ▸ box_split ps hb
    have hy1 : (J (sep M I r) : M) ≼ J (box p (or (sep M I r) g)) := by
      refine le_trans (sep_mono_l r (le_trans step (box_mono p spl))) ?_
      refine le_trans (P.frame _ r (J_and_le_l _ _) hr) (box_mono p ?_)
      rw [J_or, J_or, sep_k]; exact le_refl _
    have hy : (J (or (sep M I r) g) : M) * p * J (neg (or (sep M I r) g)) = 0 :=
      box_le.1 (J_or_le hy1 (fault_box hg P.prog (J_or_r _ _)))
    have fin := weaken (inv_star hy) (b := or (sep M b r) g) (J_or_le (le_trans
      (sep_mono_ok r (b := b) (by
        rw [J_and]; have := mul_le_l (J (K M) : M) post
        refine le_trans this ?_
        rw [J_or, mul_add, J_comm (K M) g, show (J g : M) * J (K M) = 0 from by
          have e : (J g : M) = J g * flt (K M) := (J_mul_of_le (b := neg (K M)) hg).symm
          rw [e, mul_assoc]; exact (congrArg _ (flt_ok (K M))).trans (mul_z _), add_z]
        have := mul_le_r (J b : M) (J_le_one (M := M) (K M)); rwa [o_mul] at this))
      (J_or_l _ _)) (J_or_r _ _))
    refine box_le.2 (le_zero ?_)
    rw [← fin]; exact mul_le_r _ (mul_le_r _ (J_or_l _ _))
end closure

/-! ### Local building blocks -/
variable (M) in
/-- `b` does not look at the heap -/
def Pure (b : B) : Prop := ∀ a r, (J (sep M (and b a) r) : M) = J b * J (sep M a r)
theorem Pure.neg {b : B} (h : Pure M b) : Pure M (neg b) := fun a r => by
  apply le_antisymm
  · have z : (J b : M) * J (sep M (and (TOps.neg b) a) r) = 0 := by
      rw [← h]; apply sep_none
      rw [J_and, J_and, J_and, ← mul_assoc (J b), J_nc, z_mul, mul_z]
    have e : ((J b : M) + J (TOps.neg b)) * J (sep M (and (TOps.neg b) a) r)
        = J (sep M (and (TOps.neg b) a) r) := by rw [J_em, o_mul]
    rw [add_mul, z, z_add] at e; rw [← e]
    exact mul_le_l _ (sep_mono_l r (J_and_le_r _ _))
  · have e : (J a : M) ≼ J (or (and b a) (and (TOps.neg b) a)) := by
      rw [J_or, J_and, J_and, ← add_mul, J_em, o_mul]; exact le_refl _
    have := mul_le_l (J (TOps.neg b) : M) (le_trans (sep_mono_l r e) (sep_or _ _ r))
    refine le_trans this ?_
    rw [J_or, mul_add, h, ← mul_assoc, J_cn, z_mul, z_add]
    have := mul_le_r (J (sep M (and (TOps.neg b) a) r) : M) (J_le_one (M := M) (TOps.neg b))
    rwa [o_mul] at this
theorem ok_lift_of {a : B} (h : (J a : M) ≼ J (K M)) (y : M) :
    (J a : M) * lift (K M) y = J a * y := by
  have e : (J a : M) = J a * ok (K M) := (J_mul_of_le h).symm
  rw [e, mul_assoc, ok_lift, ← mul_assoc]
variable (g : B)
/-- `a` ok, `x ≤ e ∨ g`, `g` a fault: then the ok part is in `e` -/
theorem ok_or {a e : B} {g : B} (hg : (J g : M) ≼ flt (K M)) (ha : (J a : M) ≼ J (K M))
    (h : (J a : M) ≼ J (or e g)) : (J a : M) ≼ J e := by
  have x := J_mul_of_le h
  have z : (J a : M) * J g = 0 := by
    rw [← J_mul_of_le ha, mul_assoc, J_comm (K M) g, ← J_mul_of_le (b := TOps.neg (K M)) hg,
      mul_assoc (J g), J_cn, mul_z, mul_z]
  rw [J_or, mul_add, z, add_z] at x; rw [← x]
  have := mul_le_r (J e : M) (J_le_one (M := M) a); rwa [o_mul] at this
/-- guards that do not read the heap -/
theorem Loc.guard {g : B} (hg : (J g : M) ≼ flt (K M)) {b : B} (hb : Pure M b) :
    Loc g [] (lift (K M) (J b) : M) where
  prog := flt_lift _ _
  frame e r _ _ := by
    refine box_le.2 ?_
    generalize hw : box (lift (K M) (J b) : M) (or e g) = w
    have h0 : (J w : M) * lift (K M) (J b) * J (TOps.neg (or e g)) = 0 := hw ▸ box_self _ _
    have h1 : (J (and (K M) (and b w)) : M) ≼ J e := by
      refine ok_or hg (J_and_le_l _ _) (J_le_of ?_)
      have := congrArg (fun y => (J (K M) : M) * y) h0
      simp only [mul_z] at this
      rw [← mul_assoc, ← mul_assoc, J_comm (K M) w, mul_assoc (J w),
        show (J (K M) : M) * lift (K M) (J b) = J (K M) * J b from ok_lift _ _] at this
      rw [J_and, J_and, ← this, J_comm b w, ← mul_assoc, ← mul_assoc, J_comm (K M) w]
    rw [ok_lift_of (sep_le_ok _ _), J_comm, ← hb]
    exact J_of_le (le_trans (sep_mono_ok r h1) (J_or_l _ _))
/-- setting a variable to anything -/
theorem Loc.havoc {g : B} (hg : (J g : M) ≼ flt (K M)) (x : X) :
    Loc g [x] (lift (K M) (hv x) : M) where
  prog := flt_lift _ _
  frame e r _ hr := by
    refine box_le.2 ?_
    generalize hw : box (lift (K M) (hv x) : M) (or e g) = w
    have h0 : (J w : M) * lift (K M) (hv x) * J (TOps.neg (or e g)) = 0 := hw ▸ box_self _ _
    have h1 : (J (and (K M) w) : M) * hs [x] * J (TOps.neg (or e g)) = 0 := by
      have := congrArg (fun y => (J (K M) : M) * y) h0
      simp only [mul_z] at this
      rw [← mul_assoc, ← mul_assoc, ← J_and] at this
      rwa [hs_single, ← ok_lift_of (J_and_le_l _ _)]
    have h2 : (J (c M x (and (K M) w)) : M) ≼ J (or e g) := (handler_strongest [x] _ _).1 h1
    have h3 : (J (c M x (and (K M) w)) : M) ≼ J (K M) := by
      have := cs_mono (M := M) [x] (J_and_le_l (M := M) (K M) w)
      exact le_trans this (by
        show (J (c M x (K M)) : M) ≼ _
        rw [show (J (c M x (K M)) : M) = J (K M) from SepKAT.ok_c x]; exact le_refl _)
    have h4 := ok_or hg h3 h2
    rw [ok_lift_of (sep_le_ok _ _), ← hs_single]
    refine (handler_strongest [x] _ _).2 (le_trans ?_ (J_or_l _ _))
    show (J (c M x (sep M w r)) : M) ≼ _
    have e1 : (J (c M x (sep M w r)) : M) = J (c M x (sep M (and (K M) w) r)) :=
      c_congr x (sep_k w r).symm
    rw [e1, show (J (c M x (sep M (and (K M) w) r)) : M) = _ from
      SepKAT.sep_c x _ r (hr x (by simp))]
    exact sep_mono_l r h4
theorem ok_hv (x : X) : ok (K M) * (hv x : M) = ok (K M) * hv x * ok (K M) := by
  have : (hv x : M) * ok (K M) = ok (K M) * hv x := h_fixed (SepKAT.ok_c x)
  rw [mul_assoc, this, ← mul_assoc, ok_ok]
/-- general assignment is local when `e` does not read the heap -/
theorem Loc.assign {g : B} (hg : (J g : M) ≼ flt (K M)) {z x : X} {e : X → B}
    (h1 : Pure M (e z)) (h2 : Pure M (d M x z)) :
    Loc g [z, x, z] (lift (K M) (asgE z x e) : M) := by
  have E : (lift (K M) (asgE z x e) : M) = lift (K M) (hv z) * (lift (K M) (J (e z)) *
      (lift (K M) (hv x) * (lift (K M) (J (d M x z)) * lift (K M) (hv z)))) := by
    rw [lift_mul _ _ _ (ok_test _), lift_mul _ _ _ (ok_hv _), lift_mul _ _ _ (ok_test _),
      lift_mul _ _ _ (ok_hv _)]
    unfold asgE; simp only [mul_assoc]
  rw [E]
  exact ((Loc.havoc hg z).seq hg ((Loc.guard hg h1).seq hg ((Loc.havoc hg x).seq hg
    ((Loc.guard hg h2).seq hg (Loc.havoc hg z)))))
/-- raising a fault: either tolerated outright or excluded outright by `g`, and never stuck -/
theorem Loc.raise {g f : B} {u : M} (hf : (J f : M) ≼ flt (K M))
    (hk : (J f : M) ≼ J g ∨ (J f : M) * J g = 0)
    (tot : ∀ a : B, (J a : M) ≼ J (K M) → (J a : M) * u * J f = 0 → (J a : M) = 0) :
    Loc g [] (raise (K M) u f) where
  prog := flt_lift _ _
  frame e r he _ := by
    refine box_le.2 ?_
    rcases hk with h | h
    · unfold FailKAT.raise; rw [ok_lift_of (sep_le_ok _ _), mul_assoc, mul_assoc]
      rw [show (KAT.ι f : M) * J (TOps.neg (or (sep M e r) g)) = 0 from
        J_of_le (le_trans h (J_or_r _ _)), mul_z, mul_z]
    · generalize hw : box (FailKAT.raise (K M) u f) (or e g) = w
      have h0 : (J w : M) * FailKAT.raise (K M) u f * J (TOps.neg (or e g)) = 0 :=
        hw ▸ box_self _ _
      have fe : (J f : M) * J (or e g) = 0 := by
        rw [J_or, mul_add, h, add_z, ← J_mul_of_le (b := TOps.neg (K M)) hf, mul_assoc,
          J_comm _ e, J_of_le he, mul_z]
      have fn : (J f : M) * J (TOps.neg (or e g)) = J f := sub_neg fe
      have h1 : (J (and (K M) w) : M) * u * J f = 0 := by
        have := congrArg (fun y => (J (K M) : M) * y) h0
        simp only [mul_z] at this
        rw [← mul_assoc, ← mul_assoc, ← J_and, ] at this
        unfold FailKAT.raise at this
        rw [ok_lift_of (J_and_le_l _ _), mul_assoc, mul_assoc, show (KAT.ι f : M) * J _ = J f from fn,
          ← mul_assoc] at this
        exact this
      rw [sep_none r (tot _ (J_and_le_l _ _) h1), z_mul, z_mul]

/-- **While loops**: `while b do p` is local if `p` is and `b` does not read the heap. -/
def whileK (b : B) (p : M) : M := star (lift (K M) (J b) * p) * lift (K M) (J (neg b))
theorem Loc.while {g : B} (hg : (J g : M) ≼ flt (K M)) {V : List X} {b : B} {p : M}
    (hb : Pure M b) (P : Loc g V p) : Loc g V (whileK b p) :=
  (((((Loc.guard hg hb).seq hg P).star hg).seq hg (Loc.guard hg hb.neg))).wider (by
    intro x hx; simpa using hx)
theorem Loc.ite {g : B} (hg : (J g : M) ≼ flt (K M)) {V W : List X} {b : B} {p q : M}
    (hb : Pure M b) (P : Loc g V p) (Q : Loc g W q) :
    Loc g (V ++ W) (lift (K M) (J b) * p + lift (K M) (J (neg b)) * q) :=
  (((Loc.guard hg hb).seq hg P).choice ((Loc.guard hg hb.neg).seq hg Q)).wider (by
    intro x hx; simpa using hx)

theorem sep_mono_r (a : B) {b e : B} (h : (J b : M) ≼ J e) : (J (sep M a b) : M) ≼ J (sep M a e) := by
  have cm : ∀ a b : B, (J (sep M a b) : M) = J (sep M b a) := SepKAT.sep_comm
  rw [cm a b, cm a e]; exact sep_mono_l a h
theorem sep_swap (a b e : B) : (J (sep M (sep M a b) e) : M) = J (sep M (sep M a e) b) := by
  have cm : ∀ a b : B, (J (sep M a b) : M) = J (sep M b a) := SepKAT.sep_comm
  have as : ∀ a b r : B, (J (sep M (sep M a b) r) : M) = J (sep M a (sep M b r)) := SepKAT.sep_assoc
  rw [as, as]
  exact le_antisymm (sep_mono_r a (cm b e ▸ le_refl _)) (sep_mono_r a (cm b e ▸ le_refl _))
/-- **Small axioms suffice.** A command with `wp(e) = P ∗ (Q −∗ e)` is local. -/
theorem Loc.small {g : B} {p : M} (P Q : B) (hp : flt (K M) * p = flt (K M))
    (hwp : ∀ e : B, (J e : M) ≼ J (K M) →
      (J (and (K M) (box p (or e g))) : M) = J (sep M P (wand M Q e))) : Loc g [] p where
  prog := hp
  frame e r he _ := by
    have wd : (J (sep M (wand M Q e) Q) : M) ≼ J e := sep_adj.2 (J_and_le_r _ _)
    have a : (J (and (K M) (sep M (wand M Q e) r)) : M) ≼ J (wand M Q (sep M e r)) := by
      refine sep_adj.1 ?_
      rw [sep_swap]; exact sep_mono_l r wd
    have a' : (J (sep M (wand M Q e) r) : M) ≼ J (wand M Q (sep M e r)) :=
      le_trans (J_le_and (sep_le_ok _ _) (le_refl _)) a
    have as : ∀ a b r : B, (J (sep M (sep M a b) r) : M) = J (sep M a (sep M b r)) :=
      SepKAT.sep_assoc
    rw [← sep_k]
    have z := hwp e he
    refine le_trans (sep_mono_l r (b := sep M P (wand M Q e)) (by rw [z]; exact le_refl _)) ?_
    rw [as]
    refine le_trans (sep_mono_r P a') ?_
    rw [← hwp _ (sep_le_ok _ _)]; exact J_and_le_r _ _
/-- **Checked assignment is local** (overflow and similar checks), whether or not the panic
    it may raise is tolerated. -/
theorem Loc.checked {g f : B} {u : M} (hg : (J g : M) ≼ flt (K M)) {z x : X} {e : X → B}
    (h1 : Pure M (e z)) (h2 : Pure M (d M x z)) (h3 : Pure M (neg (dom M z e)))
    (R : Loc g [] (FailKAT.raise (K M) u f)) : Loc g [z, x, z] (asgC (K M) f u z x e) := by
  have e2 : (lift (K M) (J (neg (dom M z e)) * u * J f) : M)
      = lift (K M) (J (neg (dom M z e))) * FailKAT.raise (K M) u f := by
    unfold FailKAT.raise; rw [lift_mul _ _ _ (ok_test _), mul_assoc]
  unfold asgC; rw [e2]
  exact ((Loc.assign hg h1 h2).choice ((Loc.guard hg h3).seq hg R)).wider (by
    intro y hy; simpa using hy)
end sep

/-! ## The heap model -/
section heap
set_option linter.unusedVariables false
variable {E X D : Type}
abbrev Heap (D : Type) := D → Option D
/-- `h` is the disjoint union of `h1` and `h2` -/
def Join (h1 h2 h : Heap D) : Prop :=
  ∀ l, (h1 l = none ∧ h l = h2 l) ∨ (h2 l = none ∧ h l = h1 l)
theorem Join.comm {h1 h2 h : Heap D} (j : Join h1 h2 h) : Join h2 h1 h := fun l => (j l).symm
theorem Join.assoc {h1 h2 h3 h12 h : Heap D} (a : Join h1 h2 h12) (b : Join h12 h3 h) :
    ∃ h23, Join h2 h3 h23 ∧ Join h1 h23 h := by
  refine ⟨fun l => match h1 l with | none => h l | some _ => none, fun l => ?_, fun l => ?_⟩
  · show (h2 l = none ∧ (match h1 l with | none => h l | some _ => none) = h3 l) ∨
      (h3 l = none ∧ (match h1 l with | none => h l | some _ => none) = h2 l)
    rcases a l with ⟨x, y⟩ | ⟨x, y⟩ <;> rcases b l with ⟨z, w⟩ | ⟨z, w⟩ <;>
      cases e : h1 l <;> simp_all
  · show (h1 l = none ∧ h l = (match h1 l with | none => h l | some _ => none)) ∨
      ((match h1 l with | none => h l | some _ => none) = none ∧ h l = h1 l)
    rcases a l with ⟨x, y⟩ | ⟨x, y⟩ <;> rcases b l with ⟨z, w⟩ | ⟨z, w⟩ <;>
      cases e : h1 l <;> simp_all
theorem Join.empty (h : Heap D) : Join h (fun _ => none) h := fun _ => .inr ⟨rfl, rfl⟩
theorem Join.empty_eq {h1 h : Heap D} (j : Join h1 (fun _ => none) h) : h = h1 :=
  funext fun l => (j l).elim (fun ⟨a, b⟩ => b.trans a.symm) (·.2)

/-- states: (tag, heap), store.  Tag `none` is ok; `some e` is a fault of kind `e`. -/
abbrev HS (E X D : Type) := StT (Option E × Heap D) X D
def hOk : HS E X D → Prop := fun a => a.1.1 = none
def hSep (b r : HS E X D → Prop) : HS E X D → Prop := fun a =>
  a.1.1 = none ∧ ∃ h1 h2, Join h1 h2 a.1.2 ∧ b ((none, h1), a.2) ∧ r ((none, h2), a.2)
def hWand (r b : HS E X D → Prop) : HS E X D → Prop := fun a =>
  a.1.1 = none ∧ ∀ h' h, Join a.1.2 h' h → r ((none, h'), a.2) → b ((none, h), a.2)
def hBox {S : Type} (p : Rel S) (b : S → Prop) : S → Prop := fun a => ∀ b', p a b' → b b'

theorem test_eq {S : Type} {b r : S → Prop} (h : ∀ a, b a ↔ r a) : b = r :=
  funext fun a => propext (h a)

noncomputable instance heapSep : SepKAT (Rel (HS E X D)) (HS E X D → Prop) X where
  toCylKAT := storeCyl
  okk := hOk
  ok_c x := congrArg _ (test_eq fun a =>
    ⟨fun ⟨_, h, p⟩ => (congrArg Prod.fst h.1).trans p, fun p => ⟨a, ⟨rfl, fun _ _ => rfl⟩, p⟩⟩)
  box := hBox
  box_iff x p b := by
    constructor
    · intro h
      refine rel_ext fun a e => ⟨?_, fun h => h.elim⟩
      rintro ⟨m, h1, rfl, h2⟩
      refine h2 fun b' hb' => Classical.byContradiction fun nb => ?_
      have := congrFun (congrFun h a) b'
      exact Eq.mp this ⟨b', ⟨m, h1, hb'⟩, rfl, nb⟩
    · intro h
      refine rel_ext fun a e => ⟨?_, fun h => h.elim⟩
      rintro ⟨m, ⟨n, h1, h2⟩, rfl, nb⟩
      have := congrFun (congrFun h a) n
      exact Eq.mp this ⟨n, h1, rfl, fun hb => nb (hb m h2)⟩
  emp := fun a => a.1.1 = none ∧ a.1.2 = fun _ => none
  sep := hSep
  wand := hWand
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
      have : a = ((none, h1), a.2) := Prod.ext (Prod.ext o j.empty_eq) rfl
      rw [this]; exact p
    · rintro ⟨o, p⟩
      have : a = ((none, a.1.2), a.2) := Prod.ext (Prod.ext o rfl) rfl
      exact ⟨o, a.1.2, _, Join.empty _, this ▸ p, rfl, rfl⟩)
  sep_ok b r := rel_ext fun a e =>
    ⟨fun ⟨_, ⟨h, p⟩, h', _⟩ => ⟨h.trans h', p⟩, fun ⟨h, p⟩ => ⟨a, ⟨rfl, p⟩, h, p.1⟩⟩
  sep_wand b r t := by
    refine Iff.trans rel_le (Iff.trans ?_ rel_le.symm)
    constructor
    · rintro H a e ⟨rfl, o, p⟩
      refine ⟨rfl, o, fun h' h j q => ?_⟩
      have : a = ((none, a.1.2), a.2) := Prod.ext (Prod.ext o rfl) rfl
      exact (H ((none, h), a.2) _ ⟨rfl, rfl, a.1.2, h', j, this ▸ p, q⟩).2
    · rintro H a e ⟨rfl, o, h1, h2, j, p, q⟩
      have w := (H ((none, h1), a.2) _ ⟨rfl, rfl, p⟩).2.2 h2 a.1.2 j q
      have : a = ((none, a.1.2), a.2) := Prod.ext (Prod.ext o rfl) rfl
      exact ⟨rfl, this ▸ w⟩
  sep_c x b r hr := congrArg _ (test_eq fun a => by
    have R : ∀ a a' : HS E X D, agr (· = x) a a' → r a' → r a := fun a a' g p =>
      (Eq.mp (congrFun (congrFun hr a) a) ⟨rfl, a', g, p⟩).2
    constructor
    · rintro ⟨m, g, o, h1, h2, j, p, q⟩
      have t : a.1 = m.1 := g.1
      exact ⟨(congrArg Prod.fst t).trans o, h1, h2, (congrArg Prod.snd t) ▸ j,
        ⟨((none, h1), m.2), ⟨rfl, g.2⟩, p⟩, R _ ((none, h2), m.2) ⟨rfl, g.2⟩ q⟩
    · rintro ⟨o, h1, h2, j, ⟨m, g, p⟩, q⟩
      have t : (none, h1) = m.1 := g.1
      refine ⟨(a.1, m.2), ⟨rfl, g.2⟩, o, h1, h2, j, ?_, ?_⟩
      · rw [t]; exact p
      · exact R _ ((none, h2), a.2) ⟨rfl, fun y hy => (g.2 y hy).symm⟩ q)

/-- tests that read only the store are pure -/
theorem pure_model (b : (X → D) → Prop) : Pure (Rel (HS E X D)) (fun a => b a.2) := fun t r =>
  rel_ext fun a e => ⟨
    fun ⟨h, o, h1, h2, j, ⟨p, q⟩, s⟩ => ⟨a, ⟨rfl, p⟩, h, o, h1, h2, j, q, s⟩,
    fun ⟨_, ⟨h, p⟩, h', o, h1, h2, j, q, s⟩ => by subst h; exact ⟨h', o, h1, h2, j, ⟨p, q⟩, s⟩⟩

/-- A command on (heap, store): step relation `R`, faulting condition `Fl`, fault kind `ub`.
    States that already carry a fault are left alone. -/
def cmd (ub : E) (R : Heap D → (X → D) → Heap D → (X → D) → Prop)
    (Fl : Heap D → (X → D) → Prop) : Rel (HS E X D) := fun a b =>
  (a.1.1 = none ∧ b.1.1 = none ∧ R a.1.2 a.2 b.1.2 b.2) ∨
  (a.1.1 = none ∧ Fl a.1.2 a.2 ∧ b = ((some ub, a.1.2), a.2)) ∨ (a.1.1 ≠ none ∧ b = a)
/-- tolerated faults, given by kind -/
def tol (G : E → Prop) : HS E X D → Prop := fun a => ∃ e, a.1.1 = some e ∧ G e
theorem tol_flt (G : E → Prop) :
    (J (tol G) : Rel (HS E X D)) ≼ flt (K (Rel (HS E X D))) :=
  rel_le.2 fun _ _ ⟨h, e, p, _⟩ => ⟨h, fun o : _ = none => by rw [p] at o; cases o⟩

theorem indep_model {V : List X} {r : HS E X D → Prop} (h : Indep (Rel (HS E X D)) V r)
    {a b : HS E X D} (g : agr (· ∈ V) a b) (p : r a) : r b := by
  have fix : ∀ l : List X, (∀ x ∈ l, x ∈ V) → (J (cs (Rel (HS E X D)) l r) : Rel (HS E X D)) = J r := by
    intro l; induction l with
    | nil => intro _; rfl
    | cons x l i =>
      intro hl
      exact (c_congr x (i fun y hy => hl y (by simp [hy]))).trans (h x (hl x (by simp)))
  have cm := hs_fixed (M := Rel (HS E X D)) V (fix V fun _ h => h)
  rw [hs_model] at cm
  have := congrFun (congrFun cm a) b
  obtain ⟨_, _, h', q⟩ : (agr (· ∈ V) * J r : Rel (HS E X D)) a b :=
    this ▸ ⟨a, ⟨rfl, p⟩, g⟩
  subst h'; exact q

/-- **Locality in the heap model.**  The three conditions are the usual ones: faults are
    monotone, steps on a larger heap restrict to the part that was safe, and only variables
    in `V` change.  The memory fault itself must not be tolerated. -/
theorem loc_cmd {ub : E} {R Fl} {V : List X} {G : E → Prop} (hG : ¬ G ub)
    (safe : ∀ {h1 h2 h : Heap D} {s}, Join h1 h2 h → Fl h s → Fl h1 s)
    (step : ∀ {h1 h2 h h' : Heap D} {s s' : X → D}, Join h1 h2 h → ¬ Fl h1 s → R h s h' s' →
      ∃ h1', Join h1' h2 h' ∧ R h1 s h1' s')
    (mod : ∀ {h h' : Heap D} {s s' : X → D}, R h s h' s' → ∀ y, y ∉ V → s y = s' y) :
    Loc (tol G) V (cmd ub R Fl : Rel (HS E X D)) where
  prog := rel_ext fun a b => by
    constructor
    · rintro ⟨_, ⟨rfl, n⟩, h⟩
      rcases h with ⟨o, _⟩ | ⟨o, _⟩ | ⟨_, e⟩
      · exact (n o).elim
      · exact (n o).elim
      · exact ⟨e.symm, n⟩
    · rintro ⟨rfl, n⟩; exact ⟨a, ⟨rfl, n⟩, .inr (.inr ⟨n, rfl⟩)⟩
  frame b r hb hr := by
    refine rel_le.2 ?_
    rintro a _ ⟨rfl, o, h1, h2, j, w, q⟩
    have hb' : ∀ a, b a → a.1.1 = none := fun a p => (rel_le.1 hb a a ⟨rfl, p⟩).2
    have safe1 : ¬ Fl h1 a.2 := fun f => by
      rcases w ((some ub, h1), a.2) (.inr (.inl ⟨rfl, f, rfl⟩)) with p | ⟨e, p, g⟩
      · cases hb' _ p
      · cases p; exact hG g
    refine ⟨rfl, fun b' st => ?_⟩
    rcases st with ⟨_, o', rr⟩ | ⟨_, f, _⟩ | ⟨n, _⟩
    · obtain ⟨h1', j', r'⟩ := step j safe1 rr
      left
      refine ⟨o', h1', h2, j', ?_, indep_model hr (a := ((none, h2), a.2)) ⟨rfl, ?_⟩ q⟩
      · rcases w ((none, h1'), b'.2) (.inl ⟨rfl, rfl, r'⟩) with p | ⟨e, p, _⟩
        · exact p
        · cases p
      · intro y hy; exact mod rr y hy
    · exact (safe1 (safe j f)).elim
    · exact (n o).elim

open Classical in
noncomputable def hupd (h : Heap D) (l : D) (w : Option D) : Heap D := fun m => if m = l then w else h m
theorem hupd_same (h : Heap D) (l w) : hupd h l w l = w := if_pos rfl
theorem hupd_ne (h : Heap D) {l m : D} (w) (e : m ≠ l) : hupd h l w m = h m := if_neg e
theorem Join.upd {h1 h2 h : Heap D} (j : Join h1 h2 h) {l : D} (w : Option D) (e : h2 l = none) :
    Join (hupd h1 l w) h2 (hupd h l w) := fun m => by
  by_cases hm : m = l
  · subst hm; exact .inr ⟨e, (hupd_same _ _ _).trans (hupd_same _ _ _).symm⟩
  · rw [hupd_ne _ _ hm, hupd_ne _ _ hm]; exact j m
theorem Join.left {h1 h2 h : Heap D} (j : Join h1 h2 h) {l : D} (e : h1 l ≠ none) :
    h2 l = none ∧ h l = h1 l := (j l).elim (fun p => (e p.1).elim) id

/-- `x := *e` -/
def load (ub : E) (x : X) (e : (X → D) → D) : Rel (HS E X D) :=
  cmd ub (fun h s h' s' => ∃ w, h (e s) = some w ∧ h' = h ∧ s' = upd s x w) (fun h s => h (e s) = none)
/-- `*e := e'` -/
noncomputable def store (ub : E) (e e' : (X → D) → D) : Rel (HS E X D) :=
  cmd ub (fun h s h' s' => h (e s) ≠ none ∧ h' = hupd h (e s) (some (e' s)) ∧ s' = s)
    (fun h s => h (e s) = none)
/-- `free e` -/
noncomputable def free (ub : E) (e : (X → D) → D) : Rel (HS E X D) :=
  cmd ub (fun h s h' s' => h (e s) ≠ none ∧ h' = hupd h (e s) none ∧ s' = s) (fun h s => h (e s) = none)
/-- `x := alloc()`: any free address, holding any value -/
noncomputable def alloc (ub : E) (x : X) : Rel (HS E X D) :=
  cmd ub (fun h s h' s' => ∃ l w, h l = none ∧ h' = hupd h l (some w) ∧ s' = upd s x l)
    (fun _ _ => False)

section local_cmds
variable {ub : E} {G : E → Prop} (hG : ¬ G ub)
include hG
omit hG in
theorem fl_mono {h1 h2 h : Heap D} {l : D} (j : Join h1 h2 h) (e : h l = none) : h1 l = none := by
  rcases j l with p | p
  · exact p.1
  · exact p.2.symm.trans e
theorem loc_load (x : X) (e : (X → D) → D) : Loc (tol G) [x] (load ub x e : Rel (HS E X D)) :=
  loc_cmd hG (fun j f => fl_mono j f)
    (fun {h1 h2 h h' s s'} j sf ⟨w, p, q, t⟩ =>
      ⟨h1, q ▸ j, w, (j.left sf).2.symm.trans p, rfl, t⟩)
    (fun ⟨_, _, _, t⟩ y hy => t ▸ (upd_ne _ _ (by simpa using hy)).symm)
theorem loc_store (e e' : (X → D) → D) : Loc (tol G) [] (store ub e e' : Rel (HS E X D)) :=
  loc_cmd hG (fun j f => fl_mono j f)
    (fun {h1 h2 h h' s s'} j sf ⟨_, q, t⟩ => ⟨_, q ▸ j.upd _ (j.left sf).1, sf, rfl, t⟩)
    (fun ⟨_, _, t⟩ y _ => t ▸ rfl)
theorem loc_free (e : (X → D) → D) : Loc (tol G) [] (free ub e : Rel (HS E X D)) :=
  loc_cmd hG (fun j f => fl_mono j f)
    (fun {h1 h2 h h' s s'} j sf ⟨_, q, t⟩ => ⟨_, q ▸ j.upd _ (j.left sf).1, sf, rfl, t⟩)
    (fun ⟨_, _, t⟩ y _ => t ▸ rfl)
theorem loc_alloc (x : X) : Loc (tol G) [x] (alloc ub x : Rel (HS E X D)) :=
  loc_cmd hG (fun _ f => f)
    (fun {h1 h2 h h' s s'} j _ ⟨l, w, p, q, t⟩ =>
      ⟨_, q ▸ j.upd _ (fl_mono j.comm p), l, w, fl_mono j p, rfl, t⟩)
    (fun ⟨_, _, _, _, t⟩ y hy => t ▸ (upd_ne _ _ (by simpa using hy)).symm)
end local_cmds

/-- `x := e` for an expression on the store -/
theorem loc_assign {G : E → Prop} {z x : X} (e : (X → D) → Option D) :
    Loc (tol G) [z, x, z] (lift (K (Rel (HS E X D))) (asgE z x (gr e)) : Rel (HS E X D)) :=
  Loc.assign (tol_flt G) (pure_model fun s => e s = some (s z)) (pure_model fun s => s x = s z)
/-- raising a fault of kind `e` (a panic, say); heap and store are kept -/
def goto (e : E) : Rel (HS E X D) := fun a b => a.1.1 = none ∧ b = ((some e, a.1.2), a.2)
def isF (e : E) : HS E X D → Prop := fun a => a.1.1 = some e
theorem loc_panic {G : E → Prop} (e : E) :
    Loc (tol G) [] (raise (K (Rel (HS E X D))) (goto e) (isF e) : Rel (HS E X D)) := by
  refine Loc.raise (rel_le.2 fun a b ⟨h, p⟩ => ⟨h, fun o : a.1.1 = none => ?_⟩) ?_ ?_
  · rw [show a.1.1 = some e from p] at o; cases o
  · by_cases h : G e
    · exact .inl (rel_le.2 fun a b ⟨q, p⟩ => ⟨q, e, p, h⟩)
    · refine .inr (rel_ext fun a b => ⟨?_, fun h => h.elim⟩)
      rintro ⟨_, ⟨rfl, p⟩, _, e', p', g⟩
      have : e = e' := Option.some.inj (Eq.trans (Eq.symm p) p')
      exact h (this ▸ g)
  · intro t ht h
    refine rel_ext fun a b => ⟨?_, fun h => h.elim⟩
    rintro ⟨rfl, p⟩
    have o := (rel_le.1 ht a a ⟨rfl, p⟩).2
    exact Eq.mp (congrFun (congrFun h a) ((some e, a.1.2), a.2))
      ⟨_, ⟨a, ⟨rfl, p⟩, o, rfl⟩, rfl, rfl⟩
/-- `x := e` that panics when `e` has no value -/
theorem loc_checked {G : E → Prop} (pn : E) {z x : X} (e : (X → D) → Option D) :
    Loc (tol G) [z, x, z] (asgC (K (Rel (HS E X D))) (isF pn) (goto pn) z x (gr e) :
      Rel (HS E X D)) := by
  refine Loc.checked (tol_flt G) (pure_model fun s => e s = some (s z))
    (pure_model fun s => s x = s z) (Pure.neg ?_) (loc_panic pn)
  have : (dom (Rel (HS E X D)) z (gr e) : HS E X D → Prop)
      = fun a => ∃ s : X → D, (∀ y, y ≠ z → a.2 y = s y) ∧ e s = some (s z) :=
    test_eq fun a => ⟨fun ⟨m, g, p⟩ => ⟨m.2, g.2, p⟩, fun ⟨s, g, p⟩ => ⟨(a.1, s), ⟨rfl, g⟩, p⟩⟩
  rw [this]; exact pure_model fun t => ∃ s : X → D, (∀ y, y ≠ z → t y = s y) ∧ e s = some (s z)

/-! ### A worked example, framed -/
/-- Hoare triple tolerating the faults in `g` -/
def Triple {M B X : Type} [TOps B] [SepKAT M B X] (g b : B) (p : M) (e : B) : Prop :=
  (J b : M) * p * J (neg (or e g)) = 0
theorem triple_model {g b e : HS E X D → Prop} {p : Rel (HS E X D)}
    (h : ∀ a a', b a → p a a' → e a' ∨ g a') : Triple g b p e :=
  rel_ext fun _ _ => ⟨fun ⟨_, ⟨_, ⟨q, r⟩, s⟩, _, n⟩ => by subst q; exact n (h _ _ r s), fun h => h.elim⟩
/-- `e ↦ v`: the heap is exactly one cell -/
def pts (e v : (X → D) → D) : HS E X D → Prop := fun a =>
  a.1.1 = none ∧ a.1.2 (e a.2) = some (v a.2) ∧ ∀ l, l ≠ e a.2 → a.1.2 l = none

/-- `t := *p; *p := t + 1` -/
noncomputable def incr (ub : E) (t p : X) : Rel (HS E X Nat) :=
  load ub t (· p) * store ub (· p) (fun s => s t + 1)
/-- checked on one cell only ... -/
theorem incr_small (ub : E) {t p : X} (htp : p ≠ t) (n : Nat) (g : HS E X Nat → Prop) :
    Triple g (pts (· p) fun _ => n) (incr ub t p) (pts (· p) fun _ => n + 1) :=
  triple_model fun a a' ⟨o, v, z⟩ ⟨m, st, st'⟩ => by
    left
    rcases st with ⟨_, o1, w, q, hm, sm⟩ | ⟨_, f, _⟩ | ⟨n, _⟩
    · have w' : w = n := Option.some.inj (q.symm.trans v)
      subst w'
      have mp : m.2 p = a.2 p := by rw [sm]; exact upd_ne _ _ htp
      have mt : m.2 t = w := by rw [sm]; exact upd_same _ _ _
      rcases st' with ⟨_, o2, _, hh, ss⟩ | ⟨_, f, _⟩ | ⟨n, _⟩
      · refine ⟨o2, ?_, fun l hl => ?_⟩
        · show a'.1.2 (a'.2 p) = _
          rw [hh, ss, hupd_same]; show some (m.2 t + 1) = some (w + 1); rw [mt]
        · have hl' : l ≠ m.2 p := ss ▸ hl
          rw [hh, hupd_ne _ _ hl', hm]; exact z l fun h => hl' (h.trans mp.symm)
      · have f' : m.1.2 (m.2 p) = none := f
        rw [hm, mp] at f'; rw [show a.1.2 (a.2 p) = some w from v] at f'; cases f'
      · exact (n o1).elim
    · rw [show a.1.2 (a.2 p) = some n from v] at f; cases f
    · exact (n o).elim
/-- ... it holds with any other memory present, by the frame rule. -/
theorem incr_framed {ub : E} {G : E → Prop} (hG : ¬ G ub) {t p : X} (htp : p ≠ t) (n : Nat)
    (r : HS E X Nat → Prop) (hr : Indep (Rel (HS E X Nat)) [t] r) :
    Triple (tol G) (hSep (pts (· p) fun _ => n) r) (incr ub t p)
      (hSep (pts (· p) fun _ => n + 1) r) :=
  frame_rule ((loc_load hG t _).seq (tol_flt G) (loc_store hG _ _))
    (rel_le.2 fun _ _ ⟨h, o, _⟩ => ⟨h, o⟩) hr (incr_small ub htp n _)

/-- **Tolerating the memory fault breaks the frame rule**: on the empty heap a load can only
    fault, so it satisfies any postcondition "or a memory fault"; framed, it succeeds. -/
theorem no_frame_if_ub_tolerated (ub : E) (V : List X) (x : X) (d0 : D) :
    ¬ Loc (tol (· = ub)) V (load ub x (fun _ => d0) : Rel (HS E X D)) := fun L => by
  have H := frame_rule L (b := SepKAT.emp (Rel (HS E X D))) (e := fun _ => False)
    (r := fun a => a.1.1 = none ∧ a.1.2 = fun _ => some d0) (rel_le.2 fun _ _ ⟨_, f⟩ => f.elim)
    (fun x _ => congrArg _ (test_eq fun a => ⟨fun ⟨m, g, p, q⟩ =>
      ⟨(congrArg Prod.fst g.1).trans p, (congrArg Prod.snd g.1).trans q⟩,
      fun p => ⟨a, ⟨rfl, fun _ _ => rfl⟩, p⟩⟩))
    (rel_ext fun a b => ⟨fun ⟨m, ⟨a', ⟨h, o, em⟩, st⟩, h', n⟩ => by
      subst h; subst h'
      rcases st with ⟨_, _, w, q, _⟩ | ⟨_, _, e⟩ | ⟨n', _⟩
      · rw [em] at q; cases q
      · exact n (.inr ⟨ub, by rw [e], rfl⟩)
      · exact n' o, fun h => h.elim⟩)
  let s : X → D := fun _ => d0
  let h : Heap D := fun _ => some d0
  have := congrFun (congrFun H ((none, h), s)) ((none, h), upd s x d0)
  refine Eq.mp this ⟨((none, h), upd s x d0), ⟨((none, h), s), ⟨rfl, rfl, fun _ => none, h,
    fun l => .inl ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl, rfl⟩, .inl ⟨rfl, rfl, d0, rfl, rfl, rfl⟩⟩, rfl, ?_⟩
  rintro (⟨_, _, _, _, f, _⟩ | ⟨_, f, _⟩)
  · exact f
  · cases f
end heap

#print axioms embedding
#print axioms embedding_syntactic
#print axioms tri_eval
#print axioms tryc_same_exact
#print axioms atoms_absorb
#print axioms collapse
#print axioms asg_law
#print axioms cs_and
#print axioms c_comm
#print axioms delete_collapse
#print axioms Forgets.asg_prog
#print axioms Forgets.catch
#print axioms Forgets.fail_eq_iff
#print axioms Forgets.absorb_iff
#print axioms Forgets.dead_store
#print axioms Forgets.handler
#print axioms handler_strongest
#print axioms model_forgets
#print axioms asgE_law
#print axioms asgE_var
#print axioms asgE_scratch
#print axioms asgE_overwrite
#print axioms asgE_dead
#print axioms Forgets.asgE_prog
#print axioms asgC_safe
#print axioms asgC_fault
#print axioms isExp_model
#print axioms asgE_model
#print axioms heap_write
#print axioms frame_rule
#print axioms Loc.seq
#print axioms Loc.choice
#print axioms Loc.star
#print axioms Loc.while
#print axioms Loc.ite
#print axioms Loc.guard
#print axioms Loc.havoc
#print axioms Loc.assign
#print axioms Loc.raise
#print axioms Loc.checked
#print axioms Loc.small
#print axioms heapSep
#print axioms loc_cmd
#print axioms loc_load
#print axioms loc_store
#print axioms loc_free
#print axioms loc_alloc
#print axioms loc_assign
#print axioms loc_panic
#print axioms loc_checked
#print axioms incr_small
#print axioms incr_framed
#print axioms no_frame_if_ub_tolerated
end FailKAT
