-- SPDX-License-Identifier: LicenseRef-INRIA-CompCert
/-
  External functions on numbers: what they read and write in memory as 64-bit words, and what they have to keep of the registers and the stack.

  `Returns own e s mm s'`: a function that was called in the state `s` has returned in the state `s'`.  Memory is `mm`, but for the `e` bytes of the stack that it may use, the return address included, and for bytes that are its own (`own`), which the program may not even read;
  rsp is 8 bytes higher; and the registers that a function has to keep are what they were.
  `back_num`: if CompCert's semantics has the memory `mm` too, then the processor has again what compiled code has.
  `words_got`, `puts_num`: the words that `UserCall.lean` reads and writes, on numbers.

  This file depends on code under INRIA's non-commercial license (see ../README.md).
-/
import PlainWorld
import UserCall
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option autoImplicit false
set_option linter.deprecated false
namespace OutsideNums
open CompCert4Lean CompCert4Lean.Lib CompCert4Lean.Lib.Integers CompCert4Lean.Common CompCert4Lean.Common.Values CompCert4Lean.Common.Memory CompCert4Lean.Common.Memtype
open CompCert4Lean.X86.Asm (instruction regset)
open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open MIR.Cl (at8 at8_val Words puts bind_some)
open Machine Lower PlainCalls
open AnyReturn (Fr VSt VStep noflags)

/-! ## Words -/
/-- a number of 64 bits as CompCert has it -/
def w64 (x : Word) : int64 := Int64.repr (zOfInt x.toNat)
theorem w64_bl (n : int64) : w64 (bl n) = n := bv_inj (n := 64) (bl_num (bl n))
/-- the `i`-th word from `a` on -/
def got (mm : Word → BitVec 8) (a : Word) (i : Nat) : int64 := w64 (rd8 mm (a + W (8 * i)))
/-- memory after `n` words have been written from `a` on -/
def wrs (mm : Word → BitVec 8) (a : Word) (v : Nat → int64) : Nat → Word → BitVec 8
  | 0 => mm
  | n + 1 => wrN (wrs mm a v n) 8 (a + W (8 * n)) (bl (v n)).toNat
section
variable {rd wr : Word → Bool} {adr : Values.block → Word} {m : mem} {mm : Word → BitVec 8} {b : Values.block} {o : ptrofs} {w : Nat → int64}
/-- the place of a word, as a pointer -/
theorem word_ptr (M : Map rd wr adr m) {i : Nat} {p} (v : Mem.valid_access m .Mint64 b (at8 (Ptrofs.unsigned o) i) p) : ∃ q, Ptrofs.unsigned q = at8 (Ptrofs.unsigned o) i ∧ adr b + bvp q = adr b + bvp o + W (8 * i) := by
  have e : intOfZ (at8 (Ptrofs.unsigned o) i) = (bvp o).toNat + 8 * i := by rw [at8_val]; congr 1; exact un_bv (n := 64) o
  have pe : Mem.perm m b (at8 (Ptrofs.unsigned o) i) .Cur .Nonempty := perm_ne (v.1 _ ⟨_root_.Int.le_refl _, by
    show intOfZ _ < intOfZ (ZArith.BinInt.Z.add _ (Memdata.size_chunk .Mint64)); rw [zadd]; show _ < _ + (8 : _root_.Int); omega⟩)
  rw [show at8 (Ptrofs.unsigned o) i = zOfInt ((bvp o).toNat + 8 * i : Nat) by rw [← zOfInt_intOfZ (at8 (Ptrofs.unsigned o) i), e]; rfl] at pe ⊢
  have := M.inside _ _ pe
  have eq : bvp (Ptrofs.repr (zOfInt ((bvp o).toNat + 8 * i : Nat))) = bvp o + W (8 * i) := by
    refine (bv_int_repr (n := 64) _).trans ?_
    rw [BitVec.ofInt_natCast, BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  refine ⟨Ptrofs.repr (zOfInt ((bvp o).toNat + 8 * i : Nat)), ?_, by rw [eq, BitVec.add_assoc]⟩
  rw [unp, eq]
  congr 1
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
/-- **what compiled code has there is what the processor reads** -/
theorem words_got (M : Map rd wr adr m) (S : Same adr m mm) {n} (h : Words m b (Ptrofs.unsigned o) n w) : ∀ i, i < n → got mm (adr b + bvp o) i = w i := fun i l => by
  obtain ⟨l1, v⟩ := h i l
  obtain ⟨q, q1, q2⟩ := word_ptr M v
  have := (loaded (c := .Mint64) (z := .q) (sx := false) (v := .Vptr b q) M S trivial (show Mem.load .Mint64 m b (Ptrofs.unsigned q) = _ by rw [q1]; exact l1) (rfl : Holds adr (.Vptr b q) (adr b + bvp q))).2
  have e : extend false (BitVec.ofNat (8 * Size.q.bytes) (rdN mm Size.q.bytes (adr b + bvp q))) = rd8 mm (adr b + bvp q) := BitVec.setWidth_eq _
  rw [e, q2] at this
  unfold got
  rw [show rd8 mm (adr b + bvp o + W (8 * i)) = bl (w i) from this]; exact w64_bl _
/-- **what compiled code has after words have been written** -/
theorem puts_num : ∀ {n m m'}, Map rd wr adr m → Same adr m mm → puts b (Ptrofs.unsigned o) w n m = some m' →
    Map rd wr adr m' ∧ Same adr m' (wrs mm (adr b + bvp o) w n) ∧ ∀ a, wr a = false → wrs mm (adr b + bvp o) w n a = mm a
  | 0, m, m', M, S, h => by cases h; exact ⟨M, S, fun _ _ => rfl⟩
  | n + 1, m, m', M, S, h => by
    obtain ⟨m1, h1, h2⟩ := bind_some h
    obtain ⟨M1, S1, R1⟩ := puts_num M S h1
    obtain ⟨q, q1, q2⟩ := word_ptr (o := o) M1 (Mem.store_valid_access_3 _ _ _ _ _ _ h2)
    obtain ⟨y, M2, S2⟩ := stored (c := .Mint64) (z := .q) (sx := false) (v := .Vptr b q) (w := .Vlong (w n)) M1 S1 trivial (show Mem.store .Mint64 m1 b (Ptrofs.unsigned q) _ = _ by rw [q1]; exact h2) (rfl : Holds adr (.Vptr b q) (adr b + bvp q)) (rfl : Holds adr (.Vlong (w n)) (bl (w n)))
    rw [q2] at y S2
    exact ⟨M2, S2, fun a r => (wr_rom y r).trans (R1 a r)⟩
end

/-! ## Registers and the stack -/
/-- the registers that a function has to keep, besides rsp: rbx, rbp, r12 to r15 -/
def kept : List Reg := [1, 6, 12, 13, 14, 15]
/-- **A function has returned**, see above -/
structure Returns (own : Word → Bool) (e : Nat) (s : St) (mm : Word → BitVec 8) (s' : St) : Prop where
  rsp_ : s'.g rsp = s.g rsp + 8
  regs : ∀ r ∈ kept, s'.g r = s.g r
  mem : ∀ a : Word, own a = false → (a.toNat + e < (s.g rsp).toNat + 8 ∨ (s.g rsp).toNat + 8 ≤ a.toNat) → s'.mem a = mm a
/-- that is possible, with any number in rax -/
theorem can_return (own e s mm) (x : Word) : ∃ s', Returns own e s mm s' ∧ s'.g rax = x :=
  ⟨⟨fun r => if r = rsp then s.g rsp + 8 else if r = rax then x else s.g r, s.fl, mm⟩, ⟨by simp, fun r h => by
    have : r ≠ rsp ∧ r ≠ rax := by revert r; decide
    simp [this.1, this.2], fun _ _ _ => rfl⟩, by show (if rax = rsp then s.g rsp + 8 else if rax = rax then x else s.g rax) = x; rw [if_neg (by decide), if_pos rfl]⟩
section
variable {rd wr : Word → Bool} {adr : Values.block → Word} {top N : Nat} {L : List Fr} {rs rs' : regset} {m m' : mem} {s s' : St} {C : Values.block → ptrofs → Word} {t : Bool} {own : Word → Bool}
/-- the return addresses that compiled code can't reach may as well be read-only for it -/
theorem outside_map [End] (Zn : Zone rd wr top N) (R : Num rd wr C top N adr ⟨t, L, rs, m⟩ s) : Map rd (fun a => wr a && !beyond top L a) adr m := by
  have I := R.inv
  obtain ⟨un, fit⟩ : 0 ≤ AnyReturn.used L ∧ AnyReturn.used L ≤ N := used_pos I
  have lo := Zn.low; have hi := Zn.high
  refine ⟨I.map.inside, I.map.apart, I.map.rd, fun b o q => ?_⟩
  have i := I.map.inside b o (perm_ne q)
  have a := at_nat (adr := adr) (b := b) i.1 (by omega)
  rw [I.map.wr b o q, Bool.true_and, Bool.not_eq_true']
  cases g : beyond top L (at_ adr b o) with
  | false => rfl
  | true =>
    have g1 := beyond_low (L := L) I.pos g
    have g2 : (at_ adr b o).toNat < top := by
      have : ∀ {L : List Fr} {a}, (∀ e ∈ fr L, 0 < intOfZ e.2) → beyond top L a = true → (a.toNat : _root_.Int) < top := by
        intro L a
        induction L with
        | nil => exact fun _ h => by cases h
        | cons e L ih =>
          intro p h
          have p2 : ∀ x ∈ fr L, 0 < intOfZ x.2 := fun x m => p x (List.mem_cons_of_mem _ m)
          have u0 := used_nonneg p2
          rw [used_fr] at u0
          unfold beyond at h
          rw [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
          rcases h with ⟨_, h⟩ | h
          · omega
          · exact ih p2 h
      have := this I.pos g; omega
    obtain ⟨z, h1, h2, h3⟩ := I.zone b o (perm_ne q) (by omega) (by omega)
    exact ((beyond_not I.pos R.eight I.placed h1 h2 h3 a).symm.trans g).symm
/-- **After the return the processor has again what compiled code has.**  `mm` is what the function has made of memory, apart from its part of the stack -/
theorem back_num [End] (Zn : Zone rd wr top N) (R : Num rd wr C top N adr ⟨true, L, rs, m⟩ s) {e : Nat} (e8 : 8 ≤ e) (room : AnyReturn.used L + e ≤ N) {mm : Word → BitVec 8} (M' : Map rd (fun a => wr a && !beyond top L a) adr m') (S' : Same adr m' mm)
    (kp : ∀ b o p, Mem.perm m' b o .Cur p → Mem.perm m b o .Cur p) (ro : ∀ a, beyond top L a = true → mm a = s.mem a) (ow : ∀ a, own a = true → rd a = false) (K : Returns own e s mm s')
    (regs : ∀ r, r ≠ .RSP → Holds adr (rs' (.IR r)) (s'.g (reg r))) (sp : rs' (.IR .RSP) = rs (.IR .RSP)) (fl : ∀ c, rs' (.CR c) = .Vundef) : Num rd wr C top N adr ⟨false, L, rs', m'⟩ s' := by
  have I := R.inv
  obtain ⟨un, fit⟩ : 0 ≤ AnyReturn.used L ∧ AnyReturn.used L ≤ N := used_pos I
  have lo := Zn.low; have hi := Zn.high
  have r0 : ((s.g rsp).toNat : _root_.Int) = top - AnyReturn.used L - 8 := R.rsp_
  have I' : Inv rd wr adr top N (fr L) m' := I.keep ⟨M'.inside, M'.apart, M'.rd, fun b o q => (Bool.and_eq_true _ _ ▸ M'.wr b o q).1⟩ kp
  have bit : ∀ c b, Bit (rs' (.CR c)) b := fun c b => by rw [fl]; exact bit_undef _
  refine ⟨I', R.eight, regs, sp.trans R.sp, ?_, bit _ _, bit _ _, bit _ _, bit _ _, fun b o h => ?_, ?_, nofun⟩
  · show ((s'.g rsp).toNat : _root_.Int) = top - AnyReturn.used L - 0
    rw [K.rsp_, BitVec.toNat_add, show (8 : Word).toNat = 8 from rfl]; omega
  · have i := M'.inside b o (perm_ne h)
    have a := at_nat (adr := adr) (b := b) i.1 (by omega)
    have f := fun g => I'.free (o := o) (perm_ne h) g
    rw [used_fr] at f
    dsimp only
    rw [K.mem (at_ adr b o) (by
      cases g : own (at_ adr b o) with
      | false => rfl
      | true => cases (ow _ g).symm.trans (M'.rd b o h)) (by
      rcases (by omega : (top : _root_.Int) - N - 16 ≤ (adr b).toNat + o ∨ ((adr b).toNat : _root_.Int) + o < top - N - 16) with g | g
      · have := f g; omega
      · omega)]
    exact S' b o h
  · refine backs_low hi I.pos (show AnyReturn.used L + 8 ≤ top by omega) (fun q (h1 : (top : _root_.Int) - AnyReturn.used L ≤ q) h2 => ?_) (backs_beyond (mm' := mm) hi I.pos (show AnyReturn.used L + 8 ≤ top by omega) ro R.backs)
    unfold rd8
    exact congrArg _ (rdN_congr 8 _ fun j lj => K.mem _ (by
      rw [W_add]
      cases g : own (W (q + j)) with
      | false => rfl
      | true => cases (ow _ g).symm.trans (Zn.own (q + j) (by omega) (by omega)).1) (by rw [W_add, W_nat (by omega)]; omega))
end
end OutsideNums
#print axioms OutsideNums.back_num
#print axioms OutsideNums.puts_num
