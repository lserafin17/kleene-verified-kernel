-- SPDX-License-Identifier: LicenseRef-INRIA-CompCert
/-
  A compiled program at the addresses that a linker has chosen, each instruction with its real length.

  `Loads.lean` says when a choice of addresses is possible (`Plan`).  Here the choice is a table: for each definition of the program its address, and for a function the lengths of its instructions, in bytes, as the assembler has made them (`Place`).
  Such a table can be read off the finished file.  `plan_of`: if it passes a few computed checks (`fits`, `sepAll`, `clear`), it is a `Plan`; so all that is asked in `Ready` about addresses holds.
  `Shown`: a memory contains the program's static data, said without CompCert's memory; `shown_same`: that is all that is asked of memory.
  `codeOf`: the machine's whole code as one list that can be computed and printed, so that a test can compare it with the file, instruction by instruction; `codeOf_at`: no instruction hides another.

  This file depends on code under INRIA's non-commercial license (see ../README.md).
-/
import Loads
import OneCpu
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option autoImplicit false
set_option linter.deprecated false
namespace Linked
open CompCert4Lean CompCert4Lean.Lib CompCert4Lean.Lib.Integers CompCert4Lean.Common CompCert4Lean.Common.Values CompCert4Lean.Common.Memory CompCert4Lean.Common.Memtype
open CompCert4Lean.Common.Globalenvs
open CompCert4Lean.X86.Asm (instruction)
open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open Machine Lower PlainCalls PlainWorld Loads
open OneCpu (XOp XCode)

/-! ## The table -/
/-- the address of a function, and the length of each of its instructions; for data one length, their size; for something that is elsewhere, none -/
abbrev Place := Nat × List Nat
/-- the address of the `j`-th instruction -/
def Place.at (t : Place) (j : Nat) : Nat := t.1 + (t.2.take j).sum
/-- the end, at least one byte behind the start -/
def Place.top (t : Place) : Nat := t.1 + max 1 t.2.sum
/-- `n` lengths of less than 16 bytes, written as one number with a hexadecimal digit for each, the first one last -/
def digits : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, x => x % 16 :: digits n (x / 16)
def sep (t t' : Place) : Bool := decide (t.top ≤ t'.1) || decide (t'.top ≤ t.1)
/-- no two of them overlap -/
def sepAll : List Place → Bool
  | [] => true
  | t :: l => l.all (sep t) && sepAll l
theorem sep_at : ∀ {l : List Place}, sepAll l = true → ∀ {i j : Nat} {t t'}, l[i]? = some t → l[j]? = some t' → i ≠ j → t.top ≤ t'.1 ∨ t'.top ≤ t.1
  | [], _, _, _, _, _, h, _, _ => by simp at h
  | x :: l, h, i, j, t, t', hi, hj, ne => by
    unfold sepAll at h
    rw [Bool.and_eq_true] at h
    have key : ∀ {y : Place}, y ∈ l → x.top ≤ y.1 ∨ y.top ≤ x.1 := fun {y} m => by
      have := List.all_eq_true.1 h.1 y m
      unfold sep at this
      rwa [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at this
    cases i with
    | zero =>
      cases j with
      | zero => exact absurd rfl ne
      | succ j => cases hi; exact key (List.mem_of_getElem? (l := l) (i := j) hj)
    | succ i =>
      cases j with
      | zero => cases hj; exact (key (List.mem_of_getElem? (l := l) (i := i) hi)).symm
      | succ j => exact sep_at h.2 (i := i) (j := j) hi hj fun e => ne (congrArg _ e)
theorem take_sum : ∀ (l : List Nat) (j : Nat), (l.take j).sum ≤ l.sum
  | [], _ => by simp
  | _ :: _, 0 => by simp
  | x :: l, j + 1 => by have := take_sum l j; simp only [List.take_succ_cons, List.sum_cons]; omega
theorem take_mono : ∀ (l : List Nat), l.all (fun x => decide (0 < x)) = true → ∀ i j, i < j → j ≤ l.length → (l.take i).sum < (l.take j).sum
  | [], _, i, j, h, h' => by simp at h'; omega
  | x :: l, p, i, j + 1, h, h' => by
    rw [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at p
    cases i with
    | zero => simp only [List.take_zero, List.sum_nil, List.take_succ_cons, List.sum_cons]; omega
    | succ i => have := take_mono l p.2 i j (by omega) (by simpa using h'); simp only [List.take_succ_cons, List.sum_cons]; omega

/-! ## The definitions of a program and its blocks -/
section
variable {F V : Type}
theorem def_nth : ∀ (l : List (AST.ident × AST.globdef F V)) (ge : Genv.t F V) {b g}, Genv.find_def (Genv.add_globals ge l) b = some g → Genv.find_def ge b = some g ∨ posToNat ge.genv_next ≤ posToNat b ∧ ∃ id, l[posToNat b - posToNat ge.genv_next]? = some (id, g)
  | [], _, _, _, h => .inl h
  | d :: l, ge, b, g, h => by
    have e : posToNat (Genv.add_global ge d).genv_next = posToNat ge.genv_next + 1 := succ_nat _
    rcases def_nth l (Genv.add_global ge d) h with h | ⟨h1, id, h2⟩
    · by_cases q : b = ge.genv_next
      · subst q
        have := (Maps.PTree.gss _ _ _ : Genv.find_def (Genv.add_global ge d) ge.genv_next = some d.2).symm.trans h
        cases this
        exact .inr ⟨Nat.le_refl _, d.1, by rw [Nat.sub_self]; rfl⟩
      · exact .inl ((Maps.PTree.gso _ _ q).symm.trans h)
    · rw [e] at h1 h2
      exact .inr ⟨by omega, id, by rw [show posToNat b - posToNat ge.genv_next = (posToNat b - (posToNat ge.genv_next + 1)) + 1 by omega]; exact h2⟩
theorem sym_nth : ∀ (l : List (AST.ident × AST.globdef F V)) (ge : Genv.t F V) {id b}, Genv.find_symbol (Genv.add_globals ge l) id = some b → Genv.find_symbol ge id = some b ∨ posToNat ge.genv_next ≤ posToNat b ∧ ∃ g, l[posToNat b - posToNat ge.genv_next]? = some (id, g)
  | [], _, _, _, h => .inl h
  | d :: l, ge, id, b, h => by
    have e : posToNat (Genv.add_global ge d).genv_next = posToNat ge.genv_next + 1 := succ_nat _
    rcases sym_nth l (Genv.add_global ge d) h with h | ⟨h1, g, h2⟩
    · by_cases q : id = d.1
      · subst q
        have := (Maps.PTree.gss _ _ _ : Genv.find_symbol (Genv.add_global ge d) d.1 = some ge.genv_next).symm.trans h
        cases this
        exact .inr ⟨Nat.le_refl _, d.2, by rw [Nat.sub_self]; rfl⟩
      · exact .inl ((Maps.PTree.gso _ _ q).symm.trans h)
    · rw [e] at h1 h2
      exact .inr ⟨by omega, g, by rw [show posToNat b - posToNat ge.genv_next = (posToNat b - (posToNat ge.genv_next + 1)) + 1 by omega]; exact h2⟩
end
section
variable {p : X86.Asm.program}
theorem def_at {b g} (h : Genv.find_def (Ge p) b = some g) : ∃ id, p.prog_defs[posToNat b - 1]? = some (id, g) := by
  rcases def_nth p.prog_defs (Genv.empty_genv X86.Asm.fundef Unit p.prog_public) h with h | h
  · exact absurd ((Maps.PTree.gempty _ _).symm.trans h) nofun
  · exact h.2
theorem sym_at {id b} (h : Genv.find_symbol (Ge p) id = some b) : ∃ g, p.prog_defs[posToNat b - 1]? = some (id, g) := by
  rcases sym_nth p.prog_defs (Genv.empty_genv X86.Asm.fundef Unit p.prog_public) h with h | h
  · exact absurd ((Maps.PTree.gempty _ _).symm.trans h) nofun
  · exact h.2
end

/-! ## The checks -/
/-- the table belongs to the program: `d` is a definition, `t` its place, `m` the function with which the program begins; `lo` and `hi`: where data may be -/
def fitD (m : AST.ident) (lo hi : Nat) (x : (AST.ident × AST.globdef X86.Asm.fundef Unit) × Place) : Bool := match x.1.2 with
  | .Gfun (.Internal f) => decide (x.2.2.length = ((show List instruction from f.fn_code).map (len (decide (posToNat x.1.1 = posToNat m)))).sum) && x.2.2.all fun n => decide (0 < n)
  | .Gfun (.External _) => x.2.2.isEmpty
  | .Gvar v => !v.gvar_volatile && decide (x.2.2 = [(intOfZ (AST.init_data_list_size v.gvar_init)).toNat]) && decide (lo ≤ x.2.1) && decide (x.2.top ≤ hi)
def fits (T : List Place) (lo hi : Nat) (p : X86.Asm.program) : Bool :=
  decide (p.prog_defs.length = T.length) && (p.prog_defs.zip T).all (fitD p.prog_main lo hi) && decide (p.prog_defs.map fun d => posToNat d.1).Nodup
/-- everything is at addresses that there are, outside of the stack below `top` -/
def clear (T : List Place) (top N : Nat) : Bool := T.all fun t => decide (0 < t.1) && decide (t.top + 1 < 2 ^ 64) && (decide (t.top + N + 16 ≤ top) || decide (top ≤ t.1))
/-- nothing of it is at the address `a` -/
def free (T : List Place) (a : Nat) : Bool := T.all fun t => decide (a < t.1) || decide (t.top ≤ a)
variable (T : List Place)
def tb (b : Values.block) : Place := T[posToNat b - 1]?.getD (0, [])
def base (b : Values.block) : Nat := (tb T b).1
def off (b : Values.block) (j : Nat) : Nat := ((tb T b).2.take j).sum
def room (b : Values.block) : Nat := (tb T b).2.sum
def adr (b : Values.block) : Word := W (base T b)
/-- what the processor may read and write for compiled code: its stack, and the part where its data are -/
def okA (top N lo hi : Nat) (a : Word) : Bool := decide (top ≤ a.toNat + N + 16 ∧ a.toNat < top ∨ lo ≤ a.toNat ∧ a.toNat < hi)
variable {T}
section
variable {p : X86.Asm.program} {m0 : mem} {sb : Values.block} {lo hi top N : Nat}
/-- **The table, seen from a block** -/
theorem at_def (F : fits T lo hi p = true) {b g} (h : Genv.find_def (Ge p) b = some g) : ∃ id, T[posToNat b - 1]? = some (tb T b) ∧ fitD p.prog_main lo hi ((id, g), tb T b) = true ∧ p.prog_defs[posToNat b - 1]? = some (id, g) := by
  unfold fits at F
  simp only [Bool.and_eq_true, decide_eq_true_eq] at F
  obtain ⟨⟨F1, F2⟩, _⟩ := F
  obtain ⟨id, e⟩ := def_at h
  obtain ⟨l, _⟩ := List.getElem?_eq_some_iff.1 e
  have e' : T[posToNat b - 1]? = some (tb T b) := by unfold tb; rw [List.getElem?_eq_getElem (F1 ▸ l)]; rfl
  exact ⟨id, e', List.all_eq_true.1 F2 _ (List.mem_of_getElem? (i := posToNat b - 1) (List.getElem?_zip_eq_some.2 ⟨e, e'⟩)), e⟩
theorem main_id (F : fits T lo hi p = true) (hs : Genv.find_symbol (Ge p) p.prog_main = some sb) {b id g} (e : p.prog_defs[posToNat b - 1]? = some (id, g)) : decide (posToNat id = posToNat p.prog_main) = decide (b = sb) := by
  obtain ⟨g', e'⟩ := sym_at hs
  unfold fits at F
  simp only [Bool.and_eq_true, decide_eq_true_eq] at F
  have nd := F.2
  have p1 := posToNat_positive b; have p2 := posToNat_positive sb
  by_cases q : b = sb
  · subst q
    cases e.symm.trans e'
    rw [decide_eq_true rfl, decide_eq_true rfl]
  · rw [decide_eq_false q]
    refine decide_eq_false fun h => q (posToNat_injective ?_)
    obtain ⟨l1, _⟩ := List.getElem?_eq_some_iff.1 e
    have := (List.getElem?_inj (l := p.prog_defs.map fun d => posToNat d.1) (i := posToNat b - 1) (j := posToNat sb - 1) (by simpa using l1) nd).1 (by rw [List.getElem?_map, List.getElem?_map, e, e']; exact congrArg some h)
    omega
theorem fun_def {b f} (h : Genv.find_funct_ptr (Ge p) b = some f) : Genv.find_def (Ge p) b = some (.Gfun f) := (Genv.find_funct_ptr_iff _ _ _ _ _).1 h
/-- a function has a length for each of its instructions -/
theorem at_fun (F : fits T lo hi p = true) (hs : Genv.find_symbol (Ge p) p.prog_main = some sb) {b} (ne : body p b ≠ []) : T[posToNat b - 1]? = some (tb T b) ∧ (tb T b).2.length = size p sb b ∧ (tb T b).2.all (fun n => decide (0 < n)) = true := by
  unfold body at ne
  split at ne
  · next f hf =>
    obtain ⟨id, h1, h2, h3⟩ := at_def F (fun_def hf)
    unfold fitD at h2
    dsimp only at h2
    rw [Bool.and_eq_true, decide_eq_true_eq] at h2
    refine ⟨h1, h2.1.trans ?_, h2.2⟩
    rw [main_id F hs h3]
    unfold Loads.size before
    rw [List.take_length, show body p b = f.fn_code by unfold body; rw [hf]]
  · exact absurd rfl ne
/-- a block's bytes are where its place is -/
theorem at_perm (F : fits T lo hi p = true) (hm : Genv.init_mem p = some m0) (k : loadable p = true) {b} {o : _root_.Int} {q z} (h : Mem.perm m0 b (zOfInt o) q z) : T[posToNat b - 1]? = some (tb T b) ∧ 0 ≤ o ∧ base T b + o < (tb T b).top := by
  obtain ⟨_, d⟩ := blocks hm
  have v := Mem.perm_valid_block _ _ _ _ _ h
  obtain ⟨g, e⟩ := d b v
  obtain ⟨id, h1, h2, _⟩ := at_def F e
  have G := Genv.init_mem_characterization_gen _ _ p m0 hm b g e
  have o0 := (perms k hm h).2.2.1
  refine ⟨h1, o0, ?_⟩
  unfold Place.top base
  cases g with
  | Gfun f =>
    have := congrArg intOfZ (G.2 _ _ _ h).1
    rw [intOfZ_zOfInt] at this
    have : o = 0 := this
    omega
  | Gvar w =>
    have c : intOfZ (zOfInt o) < intOfZ (AST.init_data_list_size w.gvar_init) := (G.2.1 _ _ _ h).1.2
    rw [intOfZ_zOfInt] at c
    unfold fitD at h2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
    rw [h2.1.1.2]
    simp only [List.sum_cons, List.sum_nil]
    omega
/-- what may be read or written is static data -/
theorem at_data (F : fits T lo hi p = true) (hm : Genv.init_mem p = some m0) {b} {o : _root_.Int} {q z} (h : Mem.perm m0 b (zOfInt o) q z) (n : z ≠ .Nonempty) : lo ≤ base T b ∧ (tb T b).top ≤ hi := by
  obtain ⟨_, d⟩ := blocks hm
  obtain ⟨g, e⟩ := d b (Mem.perm_valid_block _ _ _ _ _ h)
  obtain ⟨id, _, h2, _⟩ := at_def F e
  have G := Genv.init_mem_characterization_gen _ _ p m0 hm b g e
  cases g with
  | Gfun f => exact absurd (G.2 _ _ _ h).2 n
  | Gvar w =>
    unfold fitD at h2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
    exact ⟨h2.1.2, h2.2⟩
/-- **A table that passes the checks is a possible choice of addresses** -/
theorem plan_of [End] (F : fits T lo hi p = true) (S : sepAll T = true) (Cl : clear T top N = true) (k : loadable p = true) (hm : Genv.init_mem p = some m0) (hs : Genv.find_symbol (Ge p) p.prog_main = some sb)
    (z1 : N + 16 < top) (z2 : top + 8 < 2 ^ 64) (st : free T (End.stop).toNat = true) : Plan p sb (base T) (off T) (adr T) m0 top N (okA top N lo hi) (okA top N lo hi) (room T) := by
  have cl : ∀ {i : Nat} {t}, T[i]? = some t → 0 < t.1 ∧ t.top + 1 < 2 ^ 64 ∧ (t.top + N + 16 ≤ top ∨ top ≤ t.1) := fun {i t} h => by
    have := List.all_eq_true.1 Cl t (List.mem_of_getElem? h)
    simpa only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, and_assoc] using this
  have fr : ∀ {i : Nat} {t}, T[i]? = some t → (End.stop).toNat < t.1 ∨ t.top ≤ (End.stop).toNat := fun {i t} h => by
    have := List.all_eq_true.1 st t (List.mem_of_getElem? h)
    simpa only [Bool.or_eq_true, decide_eq_true_eq] using this
  have ap : ∀ {b b' : Values.block} {x x' : Nat}, T[posToNat b - 1]? = some (tb T b) → T[posToNat b' - 1]? = some (tb T b') → base T b + x < (tb T b).top → base T b' + x' < (tb T b').top → base T b + x = base T b' + x' → b = b' ∧ x = x' := fun {b b' x x'} h h' l l' e => by
    have p1 := posToNat_positive b; have p2 := posToNat_positive b'
    by_cases q : posToNat b - 1 = posToNat b' - 1
    · obtain rfl : b = b' := posToNat_injective (by omega)
      exact ⟨rfl, by omega⟩
    · unfold base at *
      rcases sep_at S h h' q with s | s <;> omega
  have inr : ∀ {b x}, x < room T b → base T b + x < (tb T b).top := fun {b x} h => by unfold room at h; unfold base Place.top; omega
  have in0 : ∀ b, base T b + 0 < (tb T b).top := fun b => by unfold base Place.top; omega
  have ex : ∀ {b f}, Genv.find_funct_ptr (Ge p) b = some f → T[posToNat b - 1]? = some (tb T b) := fun hf => let ⟨_, h, _⟩ := at_def F (fun_def hf); h
  have nn : ∀ {b x}, T[posToNat b - 1]? = some (tb T b) → base T b + x < (tb T b).top → (W (base T b + x)).toNat = base T b + x := fun {b x} h l => W_nat (by have := cl h; omega)
  refine ⟨fun b => by unfold off; simp, fun b ne => ?_, fun b b' j j' n n' l l' e => ?_, fun b b' j ef n l hf e => ?_, fun b b' ef ef' hf hf' e => ?_, ⟨fun b j n l e => ?_, fun b ef hf e => ?_⟩, ⟨by omega, z2, fun q h1 h2 => ?_⟩, fun b o q z h => ?_, fun b o q z b' o' q' z' h h' e => ?_, fun b o h => ?_, fun b o h => ?_⟩
  · obtain ⟨_, h2, h3⟩ := at_fun F hs ne
    refine ⟨fun i j l l' => take_mono _ h3 i j l (h2 ▸ l'), ?_⟩
    unfold off room; exact take_sum _ _
  · have a := (at_fun F hs n).1; have a' := (at_fun F hs n').1
    have e := congrArg BitVec.toNat e
    rw [nn a (inr l), nn a' (inr l')] at e
    exact ap a a' (inr l) (inr l') e
  · have a := (at_fun F hs n).1; have a' := ex hf
    have e := congrArg BitVec.toNat e
    rw [nn a (inr l), show base T b' = base T b' + 0 from rfl, nn a' (in0 _)] at e
    obtain ⟨rfl, _⟩ := ap a a' (inr l) (in0 _) e
    exact n (by unfold body; rw [hf])
  · have a := ex hf; have a' := ex hf'
    have e := congrArg BitVec.toNat e
    rw [show base T b = base T b + 0 from rfl, show base T b' = base T b' + 0 from rfl, nn a (in0 _), nn a' (in0 _)] at e
    obtain ⟨rfl, _⟩ := ap a a' (in0 _) (in0 _) e
    cases hf.symm.trans hf'; rfl
  · have a := (at_fun F hs n).1
    have := inr l
    have := fr a
    rw [← e, nn a (inr l)] at this
    unfold base at *; omega
  · have a := ex hf
    have := in0 b
    have := fr a
    rw [← e, show base T b = base T b + 0 from rfl, nn a (in0 _)] at this
    unfold base at *; omega
  · have : okA top N lo hi (W q) = true := decide_eq_true (by rw [W_nat (by omega)]; exact .inl (by omega))
    exact ⟨this, this⟩
  all_goals have ad : ∀ {b}, T[posToNat b - 1]? = some (tb T b) → (adr T b).toNat = base T b := fun {b} h => nn (x := 0) h (in0 b)
  · obtain ⟨a, o0, l⟩ := at_perm F hm k h
    have := cl a
    rw [ad a]; unfold base at *; omega
  · obtain ⟨a, o0, l⟩ := at_perm F hm k h; obtain ⟨a', o0', l'⟩ := at_perm F hm k h'
    rw [ad a, ad a'] at e
    have := ap (x := o.toNat) (x' := o'.toNat) a a' (by omega) (by omega) (by omega)
    exact ⟨this.1, by omega⟩
  all_goals
    obtain ⟨a, o0, l⟩ := at_perm F hm k h
    have r := at_data F hm h (by nofun)
    have := cl a
    refine decide_eq_true (.inr ?_)
    have x := at_nat (adr := adr T) (b := b) o0 (by rw [ad a]; unfold base at *; omega)
    rw [ad a] at x
    omega

/-! ## Memory -/
/-- **The memory `mm` contains the static data `l` at the address `a`**: zeros, and 64-bit numbers with the lowest byte first -/
def Shown (mm : Word → BitVec 8) : List AST.init_data → Nat → Prop
  | [], _ => True
  | .Init_space n :: l, a => (∀ j, j < (intOfZ n).toNat → mm (W (a + j)) = 0) ∧ Shown mm l (a + (intOfZ n).toNat)
  | .Init_int64 x :: l, a => (rdN mm 8 (W a) : _root_.Int) = intOfZ (Int64.unsigned x) ∧ Shown mm l (a + 8)
  | _ :: _, _ => False
theorem list_of {adr : Values.block → Word} {mm : Word → BitVec 8} : ∀ {vl : List Memdata.memval} {a : Nat}, (∀ j c, vl[j]? = some c → Reads adr c (mm (W (a + j)))) → List_ adr mm vl (W a)
  | [], _, _ => trivial
  | c :: vl, a, h => ⟨h 0 c rfl, by
    show List_ adr mm vl (W a + W 1)
    rw [W_add]
    exact list_of fun j c e => by have := h (j + 1) c e; rwa [show a + 1 + j = a + (j + 1) by omega]⟩
theorem list_app {adr : Values.block → Word} {mm : Word → BitVec 8} : ∀ {vl wl : List Memdata.memval} {a : Nat}, List_ adr mm vl (W a) → List_ adr mm wl (W (a + vl.length)) → List_ adr mm (vl ++ wl) (W a)
  | [], _, _, _, h => h
  | c :: vl, wl, a, h, h' => ⟨h.1, by
    have h2 : List_ adr mm vl (W a + W 1) := h.2
    show List_ adr mm (vl ++ wl) (W a + W 1)
    rw [W_add] at h2 ⊢
    exact list_app h2 (by rwa [show a + 1 + vl.length = a + (c :: vl).length by rw [List.length_cons]; omega])⟩
theorem shown_list {ge : Genv.t X86.Asm.fundef Unit} {adr : Values.block → Word} {mm : Word → BitVec 8} : ∀ {l : List AST.init_data} {a : Nat}, Shown mm l a → List_ adr mm (Genv.bytes_of_init_data_list ge l) (W a)
  | [], _, _ => trivial
  | .Init_space n :: l, a, h => by
    have len : (Genv.bytes_of_init_data ge (.Init_space n)).length = (intOfZ n).toNat := List.length_replicate
    refine list_app (list_of fun j c e => ?_) (by rw [len]; exact shown_list h.2)
    have lt := (List.getElem?_eq_some_iff.1 e).1
    rw [len] at lt
    cases List.eq_of_mem_replicate (List.mem_of_getElem? e)
    rw [h.1 j lt]; rfl
  | .Init_int64 x :: l, a, h => by
    have lt8 : ∀ {j c}, (Genv.bytes_of_init_data ge (.Init_int64 x))[j]? = some c → j < 8 := fun {j c} e => (List.getElem?_eq_some_iff.1 e).1
    refine list_app (list_of fun j c e => ?_) (shown_list h.2)
    refine num_at (n := 8) (k := rdN mm 8 (W a)) h.1.symm (lt8 e) e ?_
    have := rd_byte mm 8 (W a) j (lt8 e)
    rw [W_add] at this
    refine BitVec.eq_of_toNat_eq ?_
    rw [← this, BitVec.toNat_ofNat]
  | .Init_int8 _ :: _, _, h | .Init_int16 _ :: _, _, h | .Init_int32 _ :: _, _, h | .Init_float32 _ :: _, _, h | .Init_float64 _ :: _, _, h | .Init_addrof _ _ :: _, _, h => h.elim
theorem getN_at (c : Maps.ZMap.t Memdata.memval) : ∀ (n j : Nat) (p : Z), j < n → (Mem.getN n p c)[j]? = some (Maps.ZMap.get (zOfInt (intOfZ p + j)) c)
  | n + 1, 0, p, _ => by rw [Int.natCast_zero, Int.add_zero, zOfInt_intOfZ]; rfl
  | n + 1, j + 1, p, h => by
    refine (getN_at c n j (ZArith.BinInt.Z.add p (.Zpos .xH)) (Nat.lt_of_succ_lt_succ h)).trans ?_
    rw [zadd, show intOfZ (.Zpos .xH) = 1 from rfl, show intOfZ p + 1 + (j : _root_.Int) = intOfZ p + ((j + 1 : Nat) : _root_.Int) by omega]
/-- **A memory with the static data at their addresses is all that is asked** of memory at the start -/
theorem shown_same (F : fits T lo hi p = true) (k : loadable p = true) (hm : Genv.init_mem p = some m0) {mm : Word → BitVec 8} (D : ∀ b v, Genv.find_def (Ge p) b = some (.Gvar v) → Shown mm v.gvar_init (base T b)) : Same (adr T) m0 mm := fun b o h => by
  obtain ⟨_, d⟩ := blocks hm
  obtain ⟨g, e⟩ := d b (Mem.perm_valid_block _ _ _ _ _ h)
  have G := Genv.init_mem_characterization_gen _ _ p m0 hm b g e
  obtain ⟨id, _, h2, _⟩ := at_def F e
  cases g with
  | Gfun f => exact absurd (G.2 _ _ _ h).2 nofun
  | Gvar v =>
    unfold fitD at h2
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h2
    have lb := G.2.2.2 h2.1.1.1
    have c : intOfZ (zOfInt o) < intOfZ (AST.init_data_list_size v.gvar_init) := (G.2.1 _ _ _ h).1.2
    rw [intOfZ_zOfInt] at c
    obtain ⟨_, _, o0, _⟩ := perms k hm h
    unfold Mem.loadbytes at lb
    split at lb
    · have lb := Option.some.inj lb
      have L := shown_list (ge := Ge p) (adr := adr T) (D b v e)
      rw [show Genv.bytes_of_init_data_list (Ge p) v.gvar_init = _ from lb.symm] at L
      obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le o0
      have gn := getN_at (Maps.PMap.get b m0.mem_contents) (ZArith.BinInt.Z.to_nat (AST.init_data_list_size v.gvar_init)) j .Z0 (by show j < (intOfZ _).toNat; omega)
      rw [show intOfZ .Z0 + (j : _root_.Int) = j from Int.zero_add _] at gn
      have := list_at L gn
      show Reads (adr T) (cell m0 b j) _
      unfold Lower.at_ adr
      rw [BitVec.ofInt_natCast]; exact this
    · cases lb
end

/-! ## The whole code as a list -/
/-- the instructions of one piece of code with their addresses, and where each goes on -/
def items (x : Place × List XOp) : List (Word × XOp × Word) := x.2.zipIdx.map fun (o, j) => (W (x.1.at j), o, W (x.1.at (j + 1)))
/-- the machine's code: at each address the instruction of the list that is there -/
def codeOf (l : List (Place × List XOp)) : XCode := fun a => ((l.flatMap items).find? fun e => e.1 == a).map (·.2)
/-- every piece has a length for each instruction, no length is 0, and ends below 2^64 -/
def Whole (l : List (Place × List XOp)) : Prop := ∀ x ∈ l, x.2.length ≤ x.1.2.length ∧ x.1.2.all (fun n => decide (0 < n)) = true ∧ x.1.top < 2 ^ 64
theorem item_is {x : Place × List XOp} {e} (h : e ∈ items x) : ∃ j o, x.2[j]? = some o ∧ e = (W (x.1.at j), o, W (x.1.at (j + 1))) := by
  obtain ⟨⟨o, j⟩, h', e'⟩ := List.mem_map.1 h
  exact ⟨j, o, by have := List.mem_zipIdx_iff_getElem?.1 h'; simpa using this, e'.symm⟩
theorem item_in {x : Place × List XOp} (w : x.2.length ≤ x.1.2.length ∧ x.1.2.all (fun n => decide (0 < n)) = true ∧ x.1.top < 2 ^ 64) {j o} (h : x.2[j]? = some o) : x.1.at j < x.1.top ∧ (W (x.1.at j)).toNat = x.1.at j := by
  have l := (List.getElem?_eq_some_iff.1 h).1
  have := take_mono _ w.2.1 j _ (Nat.lt_of_lt_of_le l w.1) (Nat.le_refl _)
  rw [List.take_length] at this
  have : x.1.at j < x.1.top := by unfold Place.at Place.top; omega
  exact ⟨this, W_nat (Nat.lt_trans this w.2.2)⟩
/-- **No instruction hides another**: the code at the address of an instruction is this instruction -/
theorem codeOf_at {l : List (Place × List XOp)} (H : Whole l) (S : sepAll (l.map (·.1)) = true) {x} (m : x ∈ l) {j o} (h : x.2[j]? = some o) : codeOf l (W (x.1.at j)) = some (o, W (x.1.at (j + 1))) := by
  have mem : (W (x.1.at j), o, W (x.1.at (j + 1))) ∈ l.flatMap items := List.mem_flatMap.2 ⟨x, m, List.mem_map.2 ⟨(o, j), List.mem_zipIdx_iff_getElem?.2 (by simpa using h), rfl⟩⟩
  unfold codeOf
  cases f : (l.flatMap items).find? fun e => e.1 == W (x.1.at j) with
  | none => exact absurd (List.find?_eq_none.1 f _ mem) (by simp)
  | some e =>
    have e1 : e.1 = W (x.1.at j) := by simpa using List.find?_some f
    obtain ⟨y, my, he⟩ := List.mem_flatMap.1 (List.mem_of_find?_eq_some f)
    obtain ⟨j', o', h', rfl⟩ := item_is he
    obtain ⟨a1, a2⟩ := item_in (H x m) h; obtain ⟨b1, b2⟩ := item_in (H y my) h'
    have q : y.1.at j' = x.1.at j := by rw [← a2, ← b2]; exact congrArg BitVec.toNat e1
    obtain ⟨i, hi⟩ := List.getElem?_of_mem m; obtain ⟨i', hi'⟩ := List.getElem?_of_mem my
    have low : ∀ (t : Place) k, t.1 ≤ t.at k := fun t k => Nat.le_add_right _ _
    by_cases ii : i = i'
    · subst ii
      obtain rfl : x = y := Option.some.inj (hi.symm.trans hi')
      have l1 := (List.getElem?_eq_some_iff.1 h).1; have l2 := (List.getElem?_eq_some_iff.1 h').1
      have mo := take_mono _ (H x m).2.1
      have le := (H x m).1
      have : j = j' := by
        unfold Place.at at q
        rcases Nat.lt_trichotomy j j' with g | g | g
        · have := mo _ _ g (by omega); omega
        · exact g
        · have := mo _ _ g (by omega); omega
      subst this
      cases h.symm.trans h'; rfl
    · have := low x.1 j; have := low y.1 j'
      rcases sep_at S (i := i) (j := i') (t := x.1) (t' := y.1) (by rw [List.getElem?_map, hi]; rfl) (by rw [List.getElem?_map, hi']; rfl) ii with s | s <;> omega
/-- pieces of code at the places of a table: `f i` is what there is at the `i`-th place, if this has any lengths -/
def pieces (f : Nat → List XOp) : Nat → List Place → List (Place × List XOp)
  | _, [] => []
  | i, t :: l => if t.2.isEmpty then pieces f (i + 1) l else (t, f i) :: pieces f (i + 1) l
theorem pieces_places (f : Nat → List XOp) : ∀ (l : List Place) (i : Nat), (pieces f i l).map (·.1) = l.filter fun t => !t.2.isEmpty
  | [], _ => rfl
  | t :: l, i => by unfold pieces; rw [List.filter_cons]; cases h : t.2.isEmpty <;> simp [pieces_places f l (i + 1)]
theorem mem_pieces (f : Nat → List XOp) : ∀ (l : List Place) (i j : Nat) {t : Place}, l[j]? = some t → t.2 ≠ [] → (t, f (i + j)) ∈ pieces f i l
  | t' :: l, i, 0, t, h, n => by cases h; unfold pieces; rw [if_neg (by simpa using n)]; exact List.mem_cons_self
  | t' :: l, i, j + 1, t, h, n => by
    have := mem_pieces f l (i + 1) j (t := t) h n
    rw [show i + 1 + j = i + (j + 1) by omega] at this
    unfold pieces; split
    · exact this
    · exact List.mem_cons_of_mem _ this
theorem pieces_mem (f : Nat → List XOp) : ∀ (l : List Place) (i : Nat) {x}, x ∈ pieces f i l → ∃ j, l[j]? = some x.1 ∧ x.2 = f (i + j)
  | [], _, _, h => by cases h
  | t :: l, i, x, h => by
    have go : x ∈ pieces f (i + 1) l → ∃ j, (t :: l)[j]? = some x.1 ∧ x.2 = f (i + j) := fun h => by
      obtain ⟨j, a, b⟩ := pieces_mem f l (i + 1) h
      exact ⟨j + 1, a, by rw [b]; congr 1; omega⟩
    unfold pieces at h; split at h
    · exact go h
    · cases h with
      | head => exact ⟨0, rfl, rfl⟩
      | tail _ h => exact go h
/-- where there is code there is one of the pieces -/
theorem codeOf_some {l : List (Place × List XOp)} (H : Whole l) {a : Word} (h : codeOf l a ≠ none) : ∃ x ∈ l, x.1.1 ≤ a.toNat ∧ a.toNat < x.1.top := by
  unfold codeOf at h
  cases f : (l.flatMap items).find? fun e => e.1 == a with
  | none => rw [f] at h; exact absurd rfl h
  | some e =>
    have e1 : e.1 = a := by simpa using List.find?_some f
    obtain ⟨y, my, he⟩ := List.mem_flatMap.1 (List.mem_of_find?_eq_some f)
    obtain ⟨j', o', h', rfl⟩ := item_is he
    obtain ⟨b1, b2⟩ := item_in (H y my) h'
    have := congrArg BitVec.toNat e1
    exact ⟨y, my, by rw [← this, b2]; exact Nat.le_add_right _ _, by rw [← this, b2]; exact b1⟩
end Linked
#print axioms Linked.plan_of
#print axioms Linked.shown_same
#print axioms Linked.codeOf_at
