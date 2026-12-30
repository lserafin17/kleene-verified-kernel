-- SPDX-License-Identifier: Apache-2.0
/-
  Memory with an array of records: what the logic needs for arrays of structures.

  `recs a n c f h` is `h` with `n` records of `c` cells each, from address `a` on; cell `j` of record `i`
  holds the integer `f i j`.  `Rv.elemK` computes the address of a record, `Rv.field` and `Rv.elem` that of
  a cell in it.  The lemmas are simplification rules, so `mir_run` and the other tactics of Auto.lean use them.
-/
import Auto
open FailKAT
namespace MIR.Calls
open MIR
set_option linter.unusedVariables false
set_option linter.deprecated false

def recs (a n c : Nat) (f : Nat → Nat → Int) (h : Heap Val) : Heap Val := arr a (n * c) (fun k => f (k / c) (k % c)) h
/-- change cell `j` of record `i` -/
def upr (f : Nat → Nat → Int) (i j : Nat) (v : Int) : Nat → Nat → Int := upd f i (upd (f i) j v)

theorem rec_div {i j c : Nat} (m : j < c) : (i * c + j) / c = i := by
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt m, Nat.zero_add]
theorem rec_mod {i j c : Nat} (m : j < c) : (i * c + j) % c = j := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt m]
theorem rec_lt {i j n c : Nat} (l : i < n) (m : j < c) : i * c + j < n * c := by
  have := Nat.mul_le_mul_right c (show i + 1 ≤ n from l); rw [Nat.add_mul] at this; omega
section
variable {a n c i j o r p : Nat} {f : Nat → Nat → Int} {h : Heap Val} {v : Int} {w : Val}
@[simp] theorem recs_get (l : i < n) (m : j < c) : recs a n c f h (.ptr (a + i * c + j)) = some (.int (f i j)) := by
  unfold recs; rw [Nat.add_assoc, arr_get (rec_lt l m), rec_div m, rec_mod m]
@[simp] theorem recs_get0 (l : i < n) (m : 0 < c) : recs a n c f h (.ptr (a + i * c)) = some (.int (f i 0)) := recs_get (j := 0) l m
/-- a cell of an array inside a record -/
@[simp] theorem recs_get2 (l : i < n) (m : o + r < c) : recs a n c f h (.ptr (a + i * c + o + r)) = some (.int (f i (o + r))) := by
  rw [Nat.add_assoc _ o r]; exact recs_get l m
@[simp] theorem recs_set (l : i < n) (m : j < c) : hset (recs a n c f h) (a + i * c + j) (.int v) = recs a n c (upr f i j v) h := by
  unfold recs; rw [Nat.add_assoc, arr_set (rec_lt l m)]
  refine arr_congr fun k _ => ?_
  have cp : 0 < c := by omega
  have e := Nat.div_add_mod k c
  unfold upr upd
  by_cases q : k = i * c + j
  · subst q; rw [if_pos rfl, rec_div m, rec_mod m, if_pos rfl, if_pos rfl]
  · rw [if_neg q]
    by_cases q1 : k / c = i
    · rw [if_pos q1, if_neg (fun q2 => q (by rw [q1, q2, Nat.mul_comm] at e; exact e.symm))]; exact congrArg (fun x => f x (k % c)) q1
    · rw [if_neg q1]
@[simp] theorem recs_set0 (l : i < n) (m : 0 < c) : hset (recs a n c f h) (a + i * c) (.int v) = recs a n c (upr f i 0 v) h := recs_set (j := 0) l m
@[simp] theorem recs_set2 (l : i < n) (m : o + r < c) : hset (recs a n c f h) (a + i * c + o + r) (.int v) = recs a n c (upr f i (o + r) v) h := by
  rw [Nat.add_assoc _ o r]; exact recs_set l m
/-- memory outside of the records -/
@[simp] theorem recs_ne (l : p < a ∨ a + n * c ≤ p) : recs a n c f h (.ptr p) = h (.ptr p) := arr_ne l
@[simp] theorem recs_set_ne (l : p < a ∨ a + n * c ≤ p) : hset (recs a n c f h) p w = recs a n c f (hset h p w) := arr_set_ne l
theorem recs_congr {g : Nat → Nat → Int} (e : ∀ i j, i < n → j < c → f i j = g i j) : recs a n c f h = recs a n c g h :=
  arr_congr fun k l => by
    have cp : 0 < c := Nat.pos_of_ne_zero fun q => by subst q; simp at l
    exact e _ _ (Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact l)) (Nat.mod_lt _ cp)
/-- reading back: the changed cell, another cell of the same record, another record -/
theorem upr_same : upr f i j v i j = v := by unfold upr; rw [upd_same, upd_same]
theorem upr_cell {j' : Nat} (e : j' ≠ j) : upr f i j v i j' = f i j' := by unfold upr; rw [upd_same, upd_ne _ _ e]
theorem upr_rec {i' j' : Nat} (e : i' ≠ i) : upr f i j v i' j' = f i' j' := by unfold upr; rw [upd_ne _ _ e]
end
/-- no two records overlap: each cell belongs to one record only -/
theorem recs_apart {a c i j i' j' : Nat} (m : j < c) (m' : j' < c) (e : a + i * c + j = a + i' * c + j') : i = i' ∧ j = j' := by
  have e : i * c + j = i' * c + j' := by omega
  have d := congrArg (· / c) e; have r := congrArg (· % c) e
  simp only [rec_div m, rec_div m', rec_mod m, rec_mod m'] at d r
  exact ⟨d, r⟩
#print axioms recs_get
#print axioms recs_set
end MIR.Calls
