-- SPDX-License-Identifier: Apache-2.0
/-
  Programs that work together, in the algebra: a law of interference for every Kleene algebra with tests.

  Any number of processes take turns, one step at a time and in any order; all together that is the star of a sum.  Each process has an invariant of its own, and a guarantee: an element of the algebra that says how one of its steps may look to the others.
  If the steps of each process keep its own invariant and are as it guarantees, and if its guarantee keeps the invariants of the others, then all invariants hold after any number of steps.
  So the proof has a part for each process, and no part looks at the steps of two of them.  This is the idea of rely and guarantee (Jones), and of interference freedom (Owicki and Gries), here with one more element, `h`, which forgets a ghost state: something that only the proof has, such as a list of all messages so far.

    `sum`, `each`                 one summand, or one test, for each process
    `interference`                the law
    `interference_post`           what follows for a test that doesn't speak of the ghost state, as an equation with 0
    `oth_needed`                  that the guarantee of each process keeps the invariants of the others can't be left out

  Nothing but the axioms of KAT is used: no model, no states.  `Pact.lean` uses the law for the machine with processes of `Many.lean`.
-/
import FailKAT
set_option autoImplicit false
namespace FailKAT
namespace Rely
open TOps
section
variable {M B P : Type} [TOps B] [KAT M B]
theorem star_r_le (a : M) : star a * a ≼ star a := le_trans (mul_le_l _ (le_star a)) (star_star_le a)
theorem and_l (a b : B) : (J (and a b) : M) ≼ J a := by rw [J_and]; have := mul_le_l (J a : M) (J_le_one (M := M) b); rwa [mul_o] at this
theorem and_r (a b : B) : (J (and a b) : M) ≼ J b := by rw [J_and]; have := mul_le_r (J b : M) (J_le_one (M := M) a); rwa [o_mul] at this
theorem le_and {a b e : B} (h : (J a : M) ≼ J b) (g : (J a : M) ≼ J e) : (J a : M) ≼ J (and b e) := by rw [J_and, ← J_idem a]; exact mul_le h g
/-- a sum with a summand for each process in the list -/
def sum (f : P → M) : List P → M
  | [] => 0
  | p :: l => f p + sum f l
/-- all the tests of the processes in the list, together -/
def each (i : P → B) : List P → B
  | [] => tt
  | p :: l => and (i p) (each i l)
theorem sum_le {f : P → M} {x : M} : ∀ {l : List P}, (∀ p ∈ l, f p ≼ x) → sum f l ≼ x
  | [], _ => z_add _
  | _ :: _, h => add_le (h _ (List.mem_cons_self ..)) (sum_le fun p m => h p (List.mem_cons_of_mem _ m))
theorem le_sum {f : P → M} {p : P} : ∀ {l : List P}, p ∈ l → f p ≼ sum f l
  | _ :: _, .head _ => le_add_l _ _
  | _ :: _, .tail _ h => le_trans (le_sum h) (le_add_r _ _)
theorem mul_sum (x : M) (f : P → M) : ∀ l : List P, x * sum f l = sum (fun p => x * f p) l
  | [] => mul_z x
  | p :: l => by show x * (f p + sum f l) = _; rw [mul_add, mul_sum x f l]; rfl
theorem sum_mul (x : M) (f : P → M) : ∀ l : List P, sum f l * x = sum (fun p => f p * x) l
  | [] => z_mul x
  | p :: l => by show (f p + sum f l) * x = _; rw [add_mul, sum_mul x f l]; rfl
/-- **A test that a step keeps** is also kept by whatever does no more than this step -/
theorem keeps_le {b : B} {x y : M} (h : J b * y ≼ y * J b) (l : x ≼ y) : J b * x ≼ x * J b := by
  have z : J b * x * J (neg b) = 0 := by
    refine le_zero (le_trans (mul_le_r _ (mul_le_l _ l)) (le_trans (mul_le_r _ h) ?_))
    rw [mul_assoc, J_nc, mul_z]; exact le_refl _
  have e : J b * x = J b * x * J b := by
    have e : J b * x * (J b + J (neg b)) = J b * x := by rw [J_em, mul_o]
    rw [mul_add, z, add_z] at e; exact e.symm
  rw [e, mul_assoc]
  have := mul_le_r (x * J b) (J_le_one (M := M) b); rwa [o_mul] at this
theorem each_keeps {i : P → B} {x : M} : ∀ {l : List P}, (∀ p ∈ l, J (i p) * x ≼ x * J (i p)) → J (each i l) * x ≼ x * J (each i l)
  | [], _ => by show KAT.ι tt * x ≼ x * KAT.ι tt; rw [KAT.ι_tt]; show 1 * x ≼ x * 1; rw [o_mul, mul_o]; exact le_refl _
  | p :: l, h => by
    show J (and (i p) (each i l)) * x ≼ x * J (and (i p) (each i l))
    rw [J_and, mul_assoc]
    refine le_trans (mul_le_l _ (each_keeps fun p m => h p (List.mem_cons_of_mem _ m))) ?_
    rw [← mul_assoc, ← mul_assoc]
    exact mul_le_r _ (h p (List.mem_cons_self ..))
theorem each_le (i : P → B) {p : P} : ∀ {l : List P}, p ∈ l → (J (each i l) : M) ≼ J (i p)
  | _ :: _, .head _ => and_l _ _
  | _ :: _, .tail _ h => le_trans (and_r _ _) (each_le i h)
theorem le_each {i : P → B} {b : B} : ∀ {l : List P}, (∀ p ∈ l, (J b : M) ≼ J (i p)) → (J b : M) ≼ J (each i l)
  | [], _ => by show _ ≼ KAT.ι tt; rw [KAT.ι_tt]; exact J_le_one b
  | _ :: _, h => le_and (h _ (List.mem_cons_self ..)) (le_each fun p m => h p (List.mem_cons_of_mem _ m))
/-- one process, and all the others -/
theorem each_split [DecidableEq P] (i : P → B) (q : P) {l : List P} (m : q ∈ l) : (J (each i l) : M) = J (each i (l.filter (· ≠ q))) * J (i q) := by
  rw [← J_and]
  refine le_antisymm (le_and (le_each fun p h => each_le i (List.mem_filter.1 h).1) (each_le i m)) (le_each fun p h => ?_)
  by_cases c : p = q
  · subst c; exact and_r _ _
  · exact le_trans (and_l _ _) (each_le i (List.mem_filter.2 ⟨h, by simpa using c⟩))

/-- **The law of interference**, in every Kleene algebra with tests.

    `s q`: one step of the process `q`; `L`: the processes; `i q`: what `q` knows, its own invariant; `c`: what all of them know; `g q`: what `q` guarantees, as an element of the algebra: how one step of it may look to the others; `h`: forgets the ghost state.

    * `own`: a step of `q`, while all invariants hold, is one that `q` guarantees, for some change of the ghost state, and keeps `c` and the invariant **of `q`**;
    * `oth`: what `q` guarantees keeps the invariant of every other process.

    Then all invariants hold after any number of steps, in any order, and what all of them have done together is guaranteed.  Nobody has to look at two programs at once. -/
theorem interference [DecidableEq P] {L : List P} {c : B} {i : P → B} {s g : P → M} {h : M} (hh : h * h ≼ h) (h1 : 1 ≼ h) (ghost : ∀ q ∈ L, h * s q ≼ s q * h)
    (own : ∀ q ∈ L, J c * J (each i L) * s q ≼ g q * (J c * J (i q)) * h) (oth : ∀ q ∈ L, ∀ p ∈ L, p ≠ q → J (i p) * g q ≼ g q * J (i p)) :
    J c * J (each i L) * star (sum s L) ≼ star (sum g L) * (J c * J (each i L)) * h := by
  -- one step
  have one : ∀ q ∈ L, J c * J (each i L) * s q ≼ g q * (J c * J (each i L)) * h := fun q m => by
    have k : J (each i (L.filter (· ≠ q))) * g q ≼ g q * J (each i (L.filter (· ≠ q))) := each_keeps fun p h => oth q m p (List.mem_filter.1 h).1 (by simpa using (List.mem_filter.1 h).2)
    have e := each_split (M := M) i q m
    generalize each i (L.filter (· ≠ q)) = o at k e
    have e' : (J c : M) * J (each i L) = J o * (J c * J (each i L)) := by
      rw [← mul_assoc, J_comm o c, mul_assoc, e, ← mul_assoc (J o) (J o), J_idem]
    rw [e', mul_assoc (J o)]
    refine le_trans (mul_le_l _ (own q m)) ?_
    rw [← mul_assoc, ← mul_assoc]
    refine le_trans (mul_le_r _ (mul_le_r _ k)) ?_
    rw [mul_assoc (g q), ← mul_assoc (J o), J_comm (M := M) o c, mul_assoc (J c), ← e, ← e']
    exact le_refl (A := M) _
  refine star_r (add_le ?_ ?_)
  · refine le_trans (le_g h1 _) (mul_le_r _ ?_)
    have := mul_le_r (J c * J (each i L) : M) (one_le_star (A := M) (sum g L)); rwa [o_mul] at this
  · rw [mul_sum]
    refine sum_le fun q m => ?_
    rw [mul_assoc _ h, mul_assoc]
    refine le_trans (mul_le_l _ (mul_le_l _ (ghost q m))) ?_
    rw [← mul_assoc (J c * J (each i L))]
    refine le_trans (mul_le_l _ (mul_le_r _ (one q m))) ?_
    rw [mul_assoc _ h h, ← mul_assoc (star _), ← mul_assoc (star _)]
    refine mul_le ?_ hh
    refine mul_le_r _ (le_trans (mul_le_l _ (le_sum m)) ?_)
    exact star_r_le _
/-- what follows from all invariants is true after any number of steps, if it doesn't speak of the ghost state -/
theorem interference_post [DecidableEq P] {L : List P} {c r : B} {i : P → B} {s g : P → M} {h : M} (hh : h * h ≼ h) (h1 : 1 ≼ h) (ghost : ∀ q ∈ L, h * s q ≼ s q * h)
    (own : ∀ q ∈ L, J c * J (each i L) * s q ≼ g q * (J c * J (i q)) * h) (oth : ∀ q ∈ L, ∀ p ∈ L, p ≠ q → J (i p) * g q ≼ g q * J (i p))
    (post : (J c * J (each i L) : M) ≼ J r) (free : J r * h ≼ h * J r) : J c * J (each i L) * star (sum s L) * J (neg r) = 0 := by
  refine le_zero (le_trans (mul_le_r _ (interference hh h1 ghost own oth)) ?_)
  refine le_trans (mul_le_r _ (mul_le_r _ (mul_le_l _ post))) ?_
  rw [mul_assoc (star _)]
  refine le_trans (mul_le_r _ (mul_le_l _ free)) ?_
  rw [mul_assoc, mul_assoc, J_nc, mul_z, mul_z]; exact le_refl _
end
/-- **That the others keep it is needed**: two processes on one bit.  The first one does nothing, and knows that the bit is off; the second one turns it on, and knows nothing.  Each keeps its own invariant, and together they don't keep both -/
theorem oth_needed : ∃ (i : Nat → Bool → Prop) (s : Nat → Rel Bool), let _ := relKAT Bool
    (∀ q ∈ [0, 1], J tt * J (each i [0, 1]) * s q ≼ s q * (J tt * J (i q)) * 1) ∧ ¬ (J tt * J (each i [0, 1]) * star (sum s [0, 1]) ≼ star (sum s [0, 1]) * (J tt * J (each i [0, 1])) * 1) := by
  refine ⟨fun q b => q = 0 → b = false, fun q _ b => q = 1 ∧ b = true, ?_⟩
  refine ⟨fun q m => rel_le.2 fun a b ⟨_, _, h⟩ => ⟨b, ⟨b, h, b, ⟨rfl, trivial⟩, rfl, fun e => ?_⟩, rfl⟩, fun h => ?_⟩
  · rw [h.1] at e; cases e
  · obtain ⟨_, ⟨_, _, _, ⟨rfl, _⟩, e, h, _⟩, e'⟩ := rel_le.1 h false true ⟨false, ⟨false, ⟨rfl, trivial⟩, rfl, fun _ => rfl, nofun, trivial⟩, .step (.inr (.inl ⟨rfl, rfl⟩)) (.refl _)⟩
    subst e; cases e'
    exact absurd (h rfl) (by decide)
end Rely
end FailKAT
#print axioms FailKAT.Rely.interference
#print axioms FailKAT.Rely.interference_post
#print axioms FailKAT.Rely.oth_needed
