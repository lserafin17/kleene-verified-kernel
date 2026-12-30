-- SPDX-License-Identifier: LicenseRef-INRIA-CompCert
/-
  Numbers, values and memory of CompCert's semantics as numbers and bytes of a processor.
  This file depends on code under INRIA's non-commercial license (see ../README.md).

    Part 1  arithmetic: CompCert's numbers and bit vectors
    Part 2  values: `Holds adr v x` says that a register with the value `v` contains the number `x`, if `adr` says where each block of memory is
    Part 3  memory: `Mem.load` and `Mem.store` are `rdN` and `wrN` of `Machine.lean`
-/
import Lower
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace Lower
open CompCert4Lean CompCert4Lean.Lib CompCert4Lean.Lib.Integers
open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open Machine
/-! ## Part 1. Arithmetic: CompCert's numbers and bit vectors -/
section
variable {n : Nat} (x y : WordCore.Word n)
theorem bv_nat : (bv x).toNat = x.val := rfl
theorem un_val : intOfZ (WordCore.unsigned x) = (x.val : Int) := by
  show intOfZ x.intval = _
  rw [WordCore.intval_eq_of_nat_val]; exact intOfZ_zOfInt _
theorem un_bv : intOfZ (WordCore.unsigned x) = ((bv x).toNat : Int) := un_val x
theorem bv_repr (z : Z) : bv (WordCore.repr n z) = BitVec.ofInt n (intOfZ z) := by
  apply BitVec.eq_of_toNat_eq
  rw [bv_nat, BitVec.toNat_ofInt, ← WordCore.val_repr_of_int, zOfInt_intOfZ]
theorem bv_int_repr (i : Int) : bv (WordCore.repr n (zOfInt i)) = BitVec.ofInt n i := by rw [bv_repr, intOfZ_zOfInt]
theorem bv_nat_repr (k : Nat) : bv (WordCore.repr n (Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.of_nat k)) = BitVec.ofNat n k := by
  rw [bv_repr, show intOfZ (Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.of_nat k) = (k : Int) from intOfZ_zOfInt _, BitVec.ofInt_natCast]
theorem bv_inj {x y : WordCore.Word n} (h : bv x = bv y) : x = y := WordCore.ext_of_val_eq (by rw [← bv_nat, h, bv_nat])
theorem sg_bv (h : n = 32 ∨ n = 64) : intOfZ (WordCore.signed x) = (bv x).toInt := by
  have l := (bv x).isLt
  have u := un_bv x
  unfold WordCore.signed
  simp only []
  rw [WordCore.zltSelect_eq, BitVec.toInt_eq_toNat_cond]
  rcases h with rfl | rfl
  · rw [show intOfZ (two_power_nat (32 - 1)) = 2147483648 from rfl]
    split
    · rw [u, if_pos (by omega)]
    · refine (intOfZ_zOfInt _).trans ?_
      rw [u, if_neg (by omega), show intOfZ (two_power_nat 32) = 4294967296 from rfl]; rfl
  · rw [show intOfZ (two_power_nat (64 - 1)) = 9223372036854775808 from rfl]
    split
    · rw [u, if_pos (by omega)]
    · refine (intOfZ_zOfInt _).trans ?_
      rw [u, if_neg (by omega), show intOfZ (two_power_nat 64) = 18446744073709551616 from rfl]; rfl
theorem bv_add : bv (WordCore.add x y) = bv x + bv y := by
  refine (bv_int_repr _).trans ?_
  rw [un_bv, un_bv, BitVec.ofInt_add, BitVec.ofInt_natCast, BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.setWidth_eq]
theorem ofInt_nat (x : BitVec n) : BitVec.ofInt n (x.toNat : Int) = x := by rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
theorem bv_mul : bv (WordCore.mul x y) = bv x * bv y := by
  refine (bv_int_repr _).trans ?_
  rw [un_bv, un_bv, BitVec.ofInt_mul, ofInt_nat, ofInt_nat]
theorem ofInt_sub' (a b : Int) : BitVec.ofInt n (a - b) = BitVec.ofInt n a - BitVec.ofInt n b := by
  rw [Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg, BitVec.sub_eq_add_neg]
theorem bv_sub : bv (WordCore.sub x y) = bv x - bv y := by
  refine (bv_int_repr _).trans ?_
  rw [un_bv, un_bv, ofInt_sub', ofInt_nat, ofInt_nat]
theorem bv_neg : bv (WordCore.neg x) = -bv x := by
  refine (bv_int_repr _).trans ?_
  rw [un_bv, BitVec.ofInt_neg, ofInt_nat]
theorem bv_and : bv (WordCore.and x y) = bv x &&& bv y := by
  refine (bv_nat_repr _).trans (BitVec.eq_of_toNat_eq ?_)
  rw [BitVec.toNat_ofNat, BitVec.toNat_and]; exact Nat.mod_eq_of_lt (Nat.and_lt_two_pow _ (bv y).isLt)
theorem bv_or : bv (WordCore.or x y) = bv x ||| bv y := by
  refine (bv_nat_repr _).trans (BitVec.eq_of_toNat_eq ?_)
  rw [BitVec.toNat_ofNat, BitVec.toNat_or]; exact Nat.mod_eq_of_lt (Nat.or_lt_two_pow (bv x).isLt (bv y).isLt)
theorem bv_xor : bv (WordCore.xor x y) = bv x ^^^ bv y := by
  refine (bv_nat_repr _).trans (BitVec.eq_of_toNat_eq ?_)
  rw [BitVec.toNat_ofNat, BitVec.toNat_xor]; exact Nat.mod_eq_of_lt (Nat.xor_lt_two_pow (bv x).isLt (bv y).isLt)
theorem bv_not : bv (WordCore.not x) = ~~~bv x := by
  refine (bv_nat_repr _).trans (BitVec.eq_of_toNat_eq ?_)
  have : (bv x ^^^ BitVec.allOnes n) = ~~~bv x := by rw [BitVec.xor_allOnes]
  rw [← this, BitVec.toNat_ofNat, BitVec.toNat_xor, BitVec.toNat_allOnes]
  exact Nat.mod_eq_of_lt (Nat.xor_lt_two_pow (bv x).isLt (by have := Nat.two_pow_pos n; omega))
/-- a number of places -/
theorem bv_shl {k : Z} {m : Nat} (e : intOfZ k = m) : bv (WordCore.repr n (Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.shiftl (WordCore.unsigned x) k)) = bv x <<< m := by
  rw [bv_repr]; unfold Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.shiftl
  rw [if_pos (by omega), intOfZ_zOfInt, e, Int.toNat_natCast, un_bv]
  apply BitVec.eq_of_toNat_eq
  rw [show ((bv x).toNat : Int) * Int.pow 2 m = (((bv x).toNat * 2 ^ m : Nat) : Int) by rw [Int.natCast_mul]; simp; rfl, BitVec.ofInt_natCast, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
theorem bv_shru {k : Z} {m : Nat} (e : intOfZ k = m) : bv (WordCore.repr n (Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.shiftr (WordCore.unsigned x) k)) = bv x >>> m := by
  rw [bv_repr]; unfold Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.shiftr
  rw [if_pos (by omega), intOfZ_zOfInt, e, Int.toNat_natCast, un_bv]
  apply BitVec.eq_of_toNat_eq
  rw [show Int.ediv ((bv x).toNat : Int) (Int.pow 2 m) = (((bv x).toNat / 2 ^ m : Nat) : Int) by rw [Int.natCast_ediv]; simp; rfl, BitVec.ofInt_natCast, BitVec.toNat_ofNat, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (bv x).isLt)
theorem bv_shr (h : n = 32 ∨ n = 64) {k : Z} {m : Nat} (e : intOfZ k = m) : bv (WordCore.repr n (Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.shiftr (WordCore.signed x) k)) = (bv x).sshiftRight m := by
  rw [bv_repr]; unfold Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.shiftr
  rw [if_pos (by omega), intOfZ_zOfInt, e, Int.toNat_natCast, sg_bv x h]
  apply BitVec.eq_of_toInt_eq
  rw [show Int.ediv (bv x).toInt (Int.pow 2 m) = ((bv x).sshiftRight m).toInt by rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]; simp; rfl, BitVec.ofInt_toInt]
theorem bv_ror (h : 0 < n) : bv (WordCore.ror x y) = (bv x).rotateRight ((bv y).toNat % n) := by
  unfold WordCore.ror
  simp only []
  rw [bv_nat_repr, if_neg (by omega), BitVec.rotateRight_def, Nat.mod_mod]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_or, BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft]
  show ((bv x).toNat >>> (y.val % n) ||| (bv x).toNat <<< (n - y.val % n)) % 2 ^ n = _
  rw [Nat.or_mod_two_pow]
  exact congrArg (· ||| _) (Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) (bv x).isLt))
theorem eq_bv : WordCore.eq x y = (bv x == bv y) := by
  unfold WordCore.eq
  by_cases h : x = y
  · subst h; simp
  · have : bv x ≠ bv y := fun e => h (bv_inj e)
    rw [decide_eq_false fun e => h (WordCore.ext e)]
    exact (beq_eq_false_iff_ne.2 this).symm
theorem ltu_bv : WordCore.ltu x y = (bv x).ult (bv y) := by
  unfold WordCore.ltu
  rw [WordCore.zltSelect_eq, un_bv, un_bv]
  unfold BitVec.ult
  split <;> simp <;> omega
theorem lt_bv (h : n = 32 ∨ n = 64) : WordCore.lt x y = (bv x).slt (bv y) := by
  unfold WordCore.lt
  rw [WordCore.zltSelect_eq, sg_bv x h, sg_bv y h]
  unfold BitVec.slt
  split <;> simp <;> omega
theorem bv_zero : bv (WordCore.zero n) = 0#n := bv_nat_repr 0
theorem bv_one : bv (WordCore.one n) = 1#n := bv_nat_repr 1
/-- a flag as a number -/
def b2 (b : Bool) : WordCore.Word n := if b then WordCore.one n else WordCore.zero n
theorem negative_bv (h : n = 32 ∨ n = 64) : WordCore.negative x = b2 (bv x).msb := by
  unfold WordCore.negative b2
  rw [lt_bv _ _ h, bv_zero, BitVec.slt_zero_eq_msb]
theorem half (h : n = 32 ∨ n = 64) : intOfZ (two_power_nat (n - 1)) = 2 ^ (n - 1) ∧ intOfZ (two_power_nat n) = 2 ^ n := by rcases h with rfl | rfl <;> exact ⟨rfl, rfl⟩
theorem sub_overflow_bv (h : n = 32 ∨ n = 64) : WordCore.sub_overflow x y (WordCore.zero n) = b2 (subFlags (bv x) (bv y)).of := by
  unfold WordCore.sub_overflow b2 subFlags
  simp only [WordCore.zltSelect_eq]
  have e1 : ∀ a b : Z, intOfZ (ZArith.BinInt.Z.sub a b) = intOfZ a - intOfZ b := fun _ _ => intOfZ_zOfInt _
  have e2 : ∀ a : Z, intOfZ (ZArith.BinInt.Z.opp a) = - intOfZ a := fun _ => intOfZ_zOfInt _
  rw [e1, e1, e2, e1, sg_bv x h, sg_bv y h, sg_bv _ h, bv_zero, (half h).1, show intOfZ (.Zpos .xH) = 1 from rfl, BitVec.toInt_zero]
  generalize (bv x).toInt = a; generalize (bv y).toInt = b; generalize (2 : Int) ^ (n - 1) = c
  by_cases h1 : a - b - 0 < -c
  · rw [if_pos h1, if_pos (decide_eq_true (.inl (by omega)))]
  · rw [if_neg h1]
    by_cases h2 : c - 1 < a - b - 0
    · rw [if_pos h2, if_pos (decide_eq_true (.inr (by omega)))]
    · rw [if_neg h2, if_neg (by rw [decide_eq_true_eq]; omega)]
end
theorem zdiv {a b : Z} (h : 0 < intOfZ b) : intOfZ (ZArith.BinInt.Z.div a b) = intOfZ a / intOfZ b := by
  unfold ZArith.BinInt.Z.div
  rw [intOfZ_zOfInt]
  show (if intOfZ b = 0 then 0 else if 0 < intOfZ b then Int.ediv (intOfZ a) (intOfZ b) else _) = _
  rw [if_neg (by omega), if_pos h]; rfl
theorem zmod {a b : Z} (h : 0 < intOfZ b) : intOfZ (ZArith.BinInt.Z.modulo a b) = intOfZ a % intOfZ b := by
  unfold ZArith.BinInt.Z.modulo
  rw [intOfZ_zOfInt]
  show (if intOfZ b = 0 then intOfZ a else if 0 < intOfZ b then Int.emod (intOfZ a) (intOfZ b) else _) = _
  rw [if_neg (by omega), if_pos h]; rfl
theorem zmul (a b : Z) : intOfZ (ZArith.BinInt.Z.mul a b) = intOfZ a * intOfZ b := intOfZ_zOfInt _
theorem zadd (a b : Z) : intOfZ (ZArith.BinInt.Z.add a b) = intOfZ a + intOfZ b := intOfZ_zOfInt _
theorem zsub (a b : Z) : intOfZ (ZArith.BinInt.Z.sub a b) = intOfZ a - intOfZ b := intOfZ_zOfInt _
theorem zopp (a : Z) : intOfZ (ZArith.BinInt.Z.opp a) = - intOfZ a := intOfZ_zOfInt _
theorem zquot (a b : Z) : intOfZ (ZArith.BinInt.Z.quot a b) = (intOfZ a).tdiv (intOfZ b) := intOfZ_zOfInt _
/-! the upper half of a product, and division, as CompCert defines them for each of its types of numbers -/
section
variable {n : Nat} (x y z : WordCore.Word n) (h : n = 32 ∨ n = 64)
include h
theorem pow_pos' : 0 < intOfZ (two_power_nat n) := by rw [(half h).2]; exact Int.pow_pos (by decide)
theorem mulhu_bv : bv (WordCore.repr n (ZArith.BinInt.Z.div (ZArith.BinInt.Z.mul (WordCore.unsigned x) (WordCore.unsigned y)) (two_power_nat n))) = (mulOn false (bv x) (bv y)).1 := by
  rw [bv_repr, zdiv (pow_pos' h), zmul, un_bv, un_bv, (half h).2]
  show _ = BitVec.ofNat n _
  rw [← BitVec.ofInt_natCast, Int.natCast_ediv, Int.natCast_mul]; congr 2
theorem mulhs_bv : bv (WordCore.repr n (ZArith.BinInt.Z.div (ZArith.BinInt.Z.mul (WordCore.signed x) (WordCore.signed y)) (two_power_nat n))) = (mulOn true (bv x) (bv y)).1 := by
  rw [bv_repr, zdiv (pow_pos' h), zmul, sg_bv x h, sg_bv y h, (half h).2]; rfl
omit h in
theorem mul_low (sg : Bool) : bv x * bv y = (mulOn sg (bv x) (bv y)).2 := by
  cases sg
  · show _ = BitVec.ofNat n _
    rw [BitVec.ofNat_mul, BitVec.ofNat_toNat, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.setWidth_eq]
  · show _ = BitVec.ofInt n _
    rw [BitVec.ofInt_mul, BitVec.ofInt_toInt, BitVec.ofInt_toInt]
/-- division without sign: `q` is the quotient, if it fits -/
theorem divu_bv (nz : z ≠ WordCore.zero n) (q : ZArith.BinInt.Z.le (ZArith.BinInt.Z.div (ZArith.BinInt.Z.add (ZArith.BinInt.Z.mul (WordCore.unsigned x) (two_power_nat n)) (WordCore.unsigned y)) (WordCore.unsigned z)) (ZArith.BinInt.Z.sub (two_power_nat n) (.Zpos .xH))) :
    divOn false (bv x) (bv y) (bv z) = some (bv (WordCore.repr n (ZArith.BinInt.Z.div (ZArith.BinInt.Z.add (ZArith.BinInt.Z.mul (WordCore.unsigned x) (two_power_nat n)) (WordCore.unsigned y)) (WordCore.unsigned z))),
      bv (WordCore.repr n (ZArith.BinInt.Z.modulo (ZArith.BinInt.Z.add (ZArith.BinInt.Z.mul (WordCore.unsigned x) (two_power_nat n)) (WordCore.unsigned y)) (WordCore.unsigned z)))) := by
  have nz' : bv z ≠ 0#n := fun e => nz (bv_inj (e.trans bv_zero.symm))
  have pz : 0 < (bv z).toNat := Nat.pos_of_ne_zero fun e => nz' (BitVec.eq_of_toNat_eq (by rw [e]; simp))
  have pz' : 0 < intOfZ (WordCore.unsigned z) := by rw [un_bv]; omega
  have q : intOfZ _ ≤ intOfZ _ := q
  rw [zsub, zdiv pz', zadd, zmul, un_bv, un_bv, un_bv, (half h).2, show intOfZ (.Zpos .xH) = 1 from rfl] at q
  have e : ((bv x).toNat : Int) * 2 ^ n + (bv y).toNat = (((bv x).toNat * 2 ^ n + (bv y).toNat : Nat) : Int) := by simp
  rw [e, ← Int.natCast_ediv] at q
  have q : ((bv x).toNat * 2 ^ n + (bv y).toNat) / (bv z).toNat < 2 ^ n := by
    have : ((2 ^ n : Nat) : Int) = 2 ^ n := by simp
    omega
  unfold divOn
  rw [if_neg nz', if_neg (by decide)]
  simp only []
  rw [if_pos q, bv_repr, bv_repr, zdiv pz', zmod pz', zadd, zmul, un_bv, un_bv, un_bv, (half h).2, e, ← Int.natCast_ediv, ← Int.natCast_emod, BitVec.ofInt_natCast, BitVec.ofInt_natCast]
/-- division with sign -/
theorem divs_bv (nz : z ≠ WordCore.zero n) {a q : Z} (ea : a = ZArith.BinInt.Z.add (ZArith.BinInt.Z.mul (WordCore.signed x) (two_power_nat n)) (WordCore.unsigned y)) (eq : q = ZArith.BinInt.Z.quot a (WordCore.signed z))
    (lo : ZArith.BinInt.Z.le (ZArith.BinInt.Z.opp (two_power_nat (n - 1))) q) (hi : ZArith.BinInt.Z.le q (ZArith.BinInt.Z.sub (two_power_nat (n - 1)) (.Zpos .xH))) :
    divOn true (bv x) (bv y) (bv z) = some (bv (WordCore.repr n q), bv (WordCore.repr n (ZArith.BinInt.Z.sub a (ZArith.BinInt.Z.mul q (WordCore.signed z))))) := by
  have nz' : bv z ≠ 0#n := fun e => nz (bv_inj (e.trans bv_zero.symm))
  have ia : intOfZ a = (bv x).toInt * 2 ^ n + (bv y).toNat := by rw [ea, zadd, zmul, sg_bv x h, un_bv, (half h).2]
  have iq : intOfZ q = ((bv x).toInt * 2 ^ n + (bv y).toNat).tdiv (bv z).toInt := by rw [eq, zquot, ia, sg_bv z h]
  have lo : intOfZ _ ≤ intOfZ _ := lo
  have hi : intOfZ _ ≤ intOfZ _ := hi
  rw [zopp, (half h).1] at lo
  rw [zsub, (half h).1, show intOfZ (.Zpos .xH) = 1 from rfl] at hi
  unfold divOn
  rw [if_neg nz', if_pos rfl]
  simp only []
  rw [← iq, if_pos ⟨lo, by omega⟩, bv_repr, bv_repr, zsub, zmul, ia, sg_bv z h, iq, Int.tmod_def, Int.mul_comm (Int.tdiv _ _)]
end
theorem two_nat (k : Nat) : intOfZ (two_p (ZArith.BinInt.Z.of_nat k)) = 2 ^ k := by
  have e : intOfZ (ZArith.BinInt.Z.of_nat k) = (k : Int) := intOfZ_zOfInt _
  show intOfZ (ZArith.BinInt.Z.pow _ _) = _
  unfold ZArith.BinInt.Z.pow
  rw [e, if_neg (by omega), intOfZ_zOfInt, Int.toNat_natCast]; rfl
section
variable (x : int)
theorem zero_ext32 (k : Nat) (h : k < 32) : bi (Integers.Int.zero_ext (ZArith.BinInt.Z.of_nat k) x) = ((bi x).setWidth k).setWidth 32 := by
  have ek : intOfZ (ZArith.BinInt.Z.of_nat k) = (k : Int) := intOfZ_zOfInt _
  have := Integers.Int.zero_ext_mod_proof_api (ZArith.BinInt.Z.of_nat k) x ⟨by show (0 : Int) ≤ intOfZ _; rw [ek]; omega, by show intOfZ _ < intOfZ _; rw [ek]; show (k : Int) < 32; omega⟩
  have := congrArg intOfZ this
  rw [zmod (by rw [two_nat]; exact Int.pow_pos (by decide)), two_nat] at this
  have this : ((bi (Int.zero_ext (ZArith.BinInt.Z.of_nat k) x)).toNat : _root_.Int) = (bi x).toNat % 2 ^ k := (un_bv (n := 32) _).symm.trans (this.trans (congrArg (· % 2 ^ k) (un_bv (n := 32) x)))
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth]
  have l : (bi x).toNat % 2 ^ k < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.mod_le _ _) (bi x).isLt
  rw [Nat.mod_eq_of_lt l]
  have c : ((2 ^ k : Nat) : Int) = 2 ^ k := by simp
  rw [← c, ← Int.natCast_emod] at this
  exact Int.ofNat.inj this
theorem sign_ext32 (k : Nat) (h0 : 0 < k) (h : k < 32) : bi (Integers.Int.sign_ext (ZArith.BinInt.Z.of_nat k) x) = ((bi x).setWidth k).signExtend 32 := by
  have ek : intOfZ (ZArith.BinInt.Z.of_nat k) = (k : Int) := intOfZ_zOfInt _
  have := Integers.Int.sign_ext_shr_shl_proof (ZArith.BinInt.Z.of_nat k) x ⟨by show (0 : Int) < intOfZ _; rw [ek]; omega, by show intOfZ _ ≤ intOfZ _; rw [ek]; show (k : Int) ≤ 32; omega⟩
  rw [this]
  have ey : intOfZ (WordCore.unsigned (WordCore.repr 32 (ZArith.BinInt.Z.sub Integers.Int.zwordsize (ZArith.BinInt.Z.of_nat k)))) = ((32 - k : Nat) : Int) := by
    rw [un_bv, bv_repr, zsub, ek, show intOfZ Integers.Int.zwordsize = 32 from rfl, show (32 : Int) - k = ((32 - k : Nat) : Int) by omega, BitVec.ofInt_natCast, BitVec.toNat_ofNat]
    omega
  refine (bv_shr (n := 32) _ (.inl rfl) ey).trans ?_
  refine (congrArg (·.sshiftRight (32 - k)) (bv_shl (n := 32) x ey)).trans ?_
  show ((bi x) <<< (32 - k)).sshiftRight (32 - k) = _
  generalize bi x = y
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_sshiftRight, BitVec.getLsbD_signExtend, BitVec.msb_eq_getLsbD_last, BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth]
  have e1 : ¬ 32 ≤ i := by omega
  by_cases c : i < k
  · have : 32 - k + i < 32 := by omega
    have : 32 - k + i - (32 - k) = i := by omega
    simp [*]
  · have : ¬ 32 - k + i < 32 := by omega
    have : 32 - 1 - (32 - k) = k - 1 := by omega
    have : 31 - (32 - k) = k - 1 := by omega
    have : ¬ 31 < 32 - k := by omega
    have : 32 - k ≤ 31 := by omega
    have : k - 1 < k := by omega
    simp [*]
end
end Lower

namespace Lower
open CompCert4Lean CompCert4Lean.Lib CompCert4Lean.Lib.Integers CompCert4Lean.Common CompCert4Lean.Common.Values CompCert4Lean.Common.Memory CompCert4Lean.Common.Memtype
open CompCert4Lean.Common.Memdata (memval)
open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open Machine
/-! ## Part 2. Values -/
/-- **What the processor has in a register that contains a value of CompCert's semantics**: of a 32-bit number only the lower half is determined, and of an undefined value nothing.  This is `Holds` of `OneStack.lean`, for bit vectors -/
def Holds (adr : Values.block → Word) : val → Word → Prop
  | .Vundef, _ => True
  | .Vint n, x => x.setWidth 32 = bi n
  | .Vlong n, x => x = bl n
  | .Vfloat f, x => x = bl (Floats.Float.to_bits f)
  | .Vsingle f, x => x.setWidth 32 = bi (Floats.Float32.to_bits f)
  | .Vptr b o, x => x = adr b + bvp o
/-- what a flag is: if it has a value, 1 or 0 -/
def Bit (v : val) (b : Bool) : Prop := ∀ n, v = .Vint n → bi n = if b then 1#32 else 0#32
section
variable {adr : Values.block → Word} {v w : val} {x y : Word}
theorem low (z : BitVec 32) : (z.setWidth 64).setWidth 32 = z := by rw [BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_eq]
theorem h32 {z : BitVec 32} {n : int} (h : z = bi n) : Holds adr (.Vint n) (z.setWidth 64) := (low z).trans h
theorem h64 {z : Word} {n : int64} (h : z = bl n) : Holds adr (.Vlong n) (z.setWidth 64) := (BitVec.setWidth_eq z).trans h
theorem same64 (z : Word) : z.setWidth 64 = z := BitVec.setWidth_eq z
theorem bvp_add (a b : ptrofs) : bvp (Ptrofs.add a b) = bvp a + bvp b := bv_add (n := 64) a b
theorem bvp_sub (a b : ptrofs) : bvp (Ptrofs.sub a b) = bvp a - bvp b := bv_sub (n := 64) a b
theorem repr_un64 (n : int64) : bv (n := 64) (WordCore.repr 64 (@WordCore.unsigned 64 n)) = bl n := (bv_repr (n := 64) _).trans ((congrArg (BitVec.ofInt 64) (un_bv (n := 64) n)).trans (ofInt_nat _))
theorem bvp_of (n : int64) : bvp (Ptrofs.of_int64 n) = bl n := repr_un64 n
theorem bl_of (p : ptrofs) : bl (Ptrofs.to_int64 p) = bvp p := repr_un64 (n := p)
/-- an operation on two numbers of 32 bits, `e` says that it is the right one; other values give an undefined result -/
local macro "two32 " h:ident k:ident e:term : tactic => `(tactic| (cases v <;> cases w <;> first
  | exact trivial
  | exact h32 (by rw [show BitVec.setWidth 32 _ = _ from $h, show BitVec.setWidth 32 _ = _ from $k]; exact $e)))
local macro "two64 " h:ident k:ident e:term : tactic => `(tactic| (cases v <;> cases w <;> first
  | exact trivial
  | exact h64 (by rw [show x = _ from $h, show y = _ from $k, same64, same64]; exact $e)))
theorem h_add (h : Holds adr v x) (k : Holds adr w y) : Holds adr (Val.add v w) ((x.setWidth 32 + y.setWidth 32).setWidth 64) := by two32 h k (bv_add (n := 32) _ _).symm
theorem h_sub (h : Holds adr v x) (k : Holds adr w y) : Holds adr (Val.sub v w) ((x.setWidth 32 - y.setWidth 32).setWidth 64) := by two32 h k (bv_sub (n := 32) _ _).symm
theorem h_mul (h : Holds adr v x) (k : Holds adr w y) : Holds adr (Val.mul v w) ((x.setWidth 32 * y.setWidth 32).setWidth 64) := by two32 h k (bv_mul (n := 32) _ _).symm
theorem h_and (h : Holds adr v x) (k : Holds adr w y) : Holds adr (Val.and v w) ((x.setWidth 32 &&& y.setWidth 32).setWidth 64) := by two32 h k (bv_and (n := 32) _ _).symm
theorem h_or (h : Holds adr v x) (k : Holds adr w y) : Holds adr (Val.or v w) ((x.setWidth 32 ||| y.setWidth 32).setWidth 64) := by two32 h k (bv_or (n := 32) _ _).symm
theorem h_xor (h : Holds adr v x) (k : Holds adr w y) : Holds adr (Val.xor v w) ((x.setWidth 32 ^^^ y.setWidth 32).setWidth 64) := by two32 h k (bv_xor (n := 32) _ _).symm
theorem h_mullo (sg) (h : Holds adr v x) (k : Holds adr w y) : Holds adr (Val.mul v w) ((mulOn sg (x.setWidth 32) (y.setWidth 32)).2.setWidth 64) := by two32 h k ((mul_low (n := 32) _ _ sg).symm.trans (bv_mul (n := 32) _ _).symm)
theorem h_mulhs (h : Holds adr v x) (k : Holds adr w y) : Holds adr (Val.mulhs v w) ((mulOn true (x.setWidth 32) (y.setWidth 32)).1.setWidth 64) := by two32 h k (mulhs_bv (n := 32) _ _ (.inl rfl)).symm
theorem h_mulhu (h : Holds adr v x) (k : Holds adr w y) : Holds adr (Val.mulhu v w) ((mulOn false (x.setWidth 32) (y.setWidth 32)).1.setWidth 64) := by two32 h k (mulhu_bv (n := 32) _ _ (.inl rfl)).symm
theorem h_mull (h : Holds adr v x) (k : Holds adr w y) : Holds adr (Val.mull v w) ((x.setWidth 64 * y.setWidth 64).setWidth 64) := by two64 h k (bv_mul (n := 64) _ _).symm
theorem h_andl (h : Holds adr v x) (k : Holds adr w y) : Holds adr (Val.andl v w) ((x.setWidth 64 &&& y.setWidth 64).setWidth 64) := by two64 h k (bv_and (n := 64) _ _).symm
theorem h_orl (h : Holds adr v x) (k : Holds adr w y) : Holds adr (Val.orl v w) ((x.setWidth 64 ||| y.setWidth 64).setWidth 64) := by two64 h k (bv_or (n := 64) _ _).symm
theorem h_xorl (h : Holds adr v x) (k : Holds adr w y) : Holds adr (Val.xorl v w) ((x.setWidth 64 ^^^ y.setWidth 64).setWidth 64) := by two64 h k (bv_xor (n := 64) _ _).symm
theorem h_mulllo (sg) (h : Holds adr v x) (k : Holds adr w y) : Holds adr (Val.mull v w) ((mulOn sg (x.setWidth 64) (y.setWidth 64)).2.setWidth 64) := by two64 h k ((mul_low (n := 64) _ _ sg).symm.trans (bv_mul (n := 64) _ _).symm)
theorem h_mullhs (h : Holds adr v x) (k : Holds adr w y) : Holds adr (Val.mullhs v w) ((mulOn true (x.setWidth 64) (y.setWidth 64)).1.setWidth 64) := by two64 h k (mulhs_bv (n := 64) _ _ (.inr rfl)).symm
theorem h_mullhu (h : Holds adr v x) (k : Holds adr w y) : Holds adr (Val.mullhu v w) ((mulOn false (x.setWidth 64) (y.setWidth 64)).1.setWidth 64) := by two64 h k (mulhu_bv (n := 64) _ _ (.inr rfl)).symm
/-- **Adding to a pointer is adding to its address** -/
theorem h_addl (h : Holds adr v x) (k : Holds adr w y) : Holds adr (Val.addl v w) (x + y) := by
  cases v <;> cases w <;> first
    | exact trivial
    | (cases h; cases k; first
      | exact (bv_add (n := 64) _ _).symm
      | exact ((BitVec.add_assoc _ _ _).trans (congrArg (adr _ + ·) (by rw [bvp_add, bvp_of])))
      | exact ((BitVec.add_comm _ _).trans ((BitVec.add_assoc _ _ _).trans (congrArg (adr _ + ·) (by rw [bvp_add, bvp_of])))))
theorem h_subl (h : Holds adr v x) (k : Holds adr w y) : Holds adr (Val.subl v w) (x - y) := by
  cases v <;> cases w <;> try exact trivial
  · cases h; cases k; exact (bv_sub (n := 64) _ _).symm
  · cases h; cases k
    show _ = _ + bvp (Ptrofs.sub _ _)
    rw [bvp_sub, bvp_of]
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  · next b o b' o' =>
    show Holds adr (if _ = true then _ else if _ = true then _ else _) _
    rw [if_neg (by decide)]
    split
    · next c =>
      have e : b = b' := by revert c; cases eq_block b b' with | left e => exact fun _ => e | right => exact nofun
      subst e; cases h; cases k
      show _ = bl (Ptrofs.to_int64 (Ptrofs.sub o o'))
      rw [bl_of, bvp_sub]
      generalize adr b = p; generalize bvp o = i; generalize bvp o' = j
      grind
    · exact trivial
theorem h_neg (h : Holds adr v x) : Holds adr (Val.neg v) ((-(x.setWidth 32)).setWidth 64) := by
  cases v <;> first | exact trivial | exact h32 (by rw [show BitVec.setWidth 32 _ = _ from h]; exact (bv_neg (n := 32) _).symm)
theorem h_notint (h : Holds adr v x) : Holds adr (Val.notint v) ((~~~(x.setWidth 32)).setWidth 64) := by
  cases v <;> first | exact trivial | exact h32 (by rw [show BitVec.setWidth 32 _ = _ from h]; exact (bv_not (n := 32) _).symm)
theorem h_negl (h : Holds adr v x) : Holds adr (Val.negl v) ((-(x.setWidth 64)).setWidth 64) := by
  cases v <;> first | exact trivial | exact h64 (by rw [show x = _ from h, same64]; exact (bv_neg (n := 64) _).symm)
theorem h_notl (h : Holds adr v x) : Holds adr (Val.notl v) ((~~~(x.setWidth 64)).setWidth 64) := by
  cases v <;> first | exact trivial | exact h64 (by rw [show x = _ from h, same64]; exact (bv_not (n := 64) _).symm)
theorem narrow (x : Word) {k : Nat} (h : k ≤ 32) : x.setWidth k = (x.setWidth 32).setWidth k := (BitVec.setWidth_setWidth_of_le _ h).symm
theorem h_zero_ext (k : Nat) (l : k < 32) (h : Holds adr v x) : Holds adr (Val.zero_ext (ZArith.BinInt.Z.of_nat k) v) (extend false (x.setWidth k)) := by
  cases v <;> try exact trivial
  show ((x.setWidth k).setWidth 64).setWidth 32 = _
  rw [narrow x (Nat.le_of_lt l), show BitVec.setWidth 32 x = _ from h, BitVec.setWidth_setWidth_of_le _ (by decide)]
  exact (zero_ext32 _ k l).symm
theorem h_sign_ext (k : Nat) (l0 : 0 < k) (l : k < 32) (h : Holds adr v x) : Holds adr (Val.sign_ext (ZArith.BinInt.Z.of_nat k) v) (extend true (x.setWidth k)) := by
  cases v <;> try exact trivial
  show (((x.setWidth k).signExtend 32).setWidth 64).setWidth 32 = _
  rw [low, narrow x (Nat.le_of_lt l), show BitVec.setWidth 32 x = _ from h]
  exact (sign_ext32 _ k l0 l).symm
theorem h_longofintu (h : Holds adr v x) : Holds adr (Val.longofintu v) ((x.setWidth 32).setWidth 64) := by
  cases v <;> try exact trivial
  rw [show BitVec.setWidth 32 x = _ from h]
  refine Eq.trans ?_ ((bv_repr (n := 64) _).trans (congrArg (BitVec.ofInt 64) (un_bv (n := 32) _))).symm
  rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat]; rfl
theorem h_longofint (h : Holds adr v x) : Holds adr (Val.longofint v) (((x.setWidth 32).signExtend 64).setWidth 64) := by
  cases v <;> try exact trivial
  rw [show BitVec.setWidth 32 x = _ from h, same64]
  exact ((bv_repr (n := 64) _).trans (congrArg (BitVec.ofInt 64) (sg_bv (n := 32) _ (.inl rfl)))).symm
theorem h_loword (h : Holds adr v x) : Holds adr (Val.loword v) x := by
  cases v <;> try exact trivial
  cases h
  refine Eq.trans ?_ ((bv_repr (n := 32) _).trans (congrArg (BitVec.ofInt 32) (un_bv (n := 64) _))).symm
  rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat]; rfl
/-! ### Shifts -/
theorem ltu32 {n k : int} (h : Integers.Int.ltu n k = true) : (bi n).toNat < (bi k).toNat := by
  have : (bi n).ult (bi k) = true := (ltu_bv (n := 32) n k).symm.trans h
  simpa [BitVec.ult] using this
theorem amount (n : int) : intOfZ (@WordCore.unsigned 32 n) = ((bi n).toNat : _root_.Int) := un_bv (n := 32) n
/-- the number of places, in cl or as a constant -/
theorem cl (h : y.setWidth 32 = bi n) (l : (bi n).toNat < 256) : (y.setWidth 8).toNat = (bi n).toNat := by
  rw [narrow y (by decide), h, BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt l
/-- CompCert's shifts are defined if the number of places is less than the number of bits; `e` says that the operation is the right one then, and `j` is the number that the processor gets -/
local macro "shift32 " h:ident e:term : tactic => `(tactic| (
  cases v <;> try exact trivial
  show Holds adr (if _ = true then _ else _) _
  split
  · next c =>
    have l := ltu32 c
    refine h32 ?_
    rw [show BitVec.setWidth 32 _ = _ from $h]
    exact (congrArg _ (Nat.mod_eq_of_lt l)).trans $e
  · exact trivial))
local macro "shift64 " h:ident e:term : tactic => `(tactic| (
  cases v <;> try exact trivial
  show Holds adr (if _ = true then _ else _) _
  split
  · next c =>
    have l := ltu32 c
    refine h64 ?_
    rw [show x = _ from $h, same64]
    exact (congrArg _ (Nat.mod_eq_of_lt l)).trans $e
  · exact trivial))
theorem h_shl {n : int} (h : Holds adr v x) : Holds adr (Val.shl v (.Vint n)) ((Sh.on .shl (x.setWidth 32) (bi n).toNat).setWidth 64) := by shift32 h (bv_shl (n := 32) _ (amount n)).symm
theorem h_shru {n : int} (h : Holds adr v x) : Holds adr (Val.shru v (.Vint n)) ((Sh.on .shr (x.setWidth 32) (bi n).toNat).setWidth 64) := by shift32 h (bv_shru (n := 32) _ (amount n)).symm
theorem h_shr {n : int} (h : Holds adr v x) : Holds adr (Val.shr v (.Vint n)) ((Sh.on .sar (x.setWidth 32) (bi n).toNat).setWidth 64) := by shift32 h (bv_shr (n := 32) _ (.inl rfl) (amount n)).symm
theorem h_shll {n : int} (h : Holds adr v x) : Holds adr (Val.shll v (.Vint n)) ((Sh.on .shl (x.setWidth 64) (bi n).toNat).setWidth 64) := by shift64 h (bv_shl (n := 64) _ (amount n)).symm
theorem h_shrlu {n : int} (h : Holds adr v x) : Holds adr (Val.shrlu v (.Vint n)) ((Sh.on .shr (x.setWidth 64) (bi n).toNat).setWidth 64) := by shift64 h (bv_shru (n := 64) _ (amount n)).symm
theorem h_shrl {n : int} (h : Holds adr v x) : Holds adr (Val.shrl v (.Vint n)) ((Sh.on .sar (x.setWidth 64) (bi n).toNat).setWidth 64) := by shift64 h (bv_shr (n := 64) _ (.inr rfl) (amount n)).symm
theorem h_ror {n : int} (h : Holds adr v x) : Holds adr (Val.ror v (.Vint n)) ((Sh.on .ror (x.setWidth 32) (bi n).toNat).setWidth 64) := by
  cases v <;> try exact trivial
  refine h32 ?_
  rw [show BitVec.setWidth 32 _ = _ from h]; exact (bv_ror (n := 32) _ _ (by decide)).symm
theorem h_rorl {n : int} (h : Holds adr v x) : Holds adr (Val.rorl v (.Vint n)) ((Sh.on .ror (x.setWidth 64) (bi n).toNat).setWidth 64) := by
  cases v <;> try exact trivial
  refine h64 ?_
  rw [show x = _ from h, same64]
  refine Eq.trans ?_ (bv_ror (n := 64) _ _ (by decide)).symm
  have : (bv (n := 64) (WordCore.repr 64 (@WordCore.unsigned 32 n))).toNat = (bi n).toNat := by
    rw [bv_repr, amount, BitVec.ofInt_natCast, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (Nat.lt_trans (bi n).isLt (by decide))
  exact congrArg (fun j => (bl _).rotateRight (j % 64)) this.symm
/-- by the number in cl, whatever else is in rcx; for a number of places that is too large, or no number, the result is undefined -/
theorem by_cl {f : val → val → val} {g : Nat → Word} (k : Holds adr w y) (u : ∀ w, (∀ n, w ≠ .Vint n) → f v w = .Vundef) (b : ∀ n, 64 ≤ (bi n).toNat → f v (.Vint n) = .Vundef)
    (h : ∀ n, Holds adr (f v (.Vint n)) (g (bi n).toNat)) : Holds adr (f v w) (g (y.setWidth 8).toNat) := by
  cases w with
  | Vint n =>
    by_cases l : (bi n).toNat < 64
    · rw [cl k (by omega)]; exact h n
    · rw [b n (by omega)]; exact trivial
  | _ => refine (congrArg (Holds adr · _) (u _ ?_)).mpr trivial; intro n h; cases h
theorem no_shift {k : int} (hk : (bi k).toNat ≤ 64) {n : int} (l : 64 ≤ (bi n).toNat) : ¬ Integers.Int.ltu n k = true := fun e => by have := ltu32 e; omega
theorem s_undef {f : val → val → val} (hf : f = Val.shl ∨ f = Val.shr ∨ f = Val.shru ∨ f = Val.shll ∨ f = Val.shrl ∨ f = Val.shrlu) : (∀ w, (∀ n, w ≠ .Vint n) → f v w = .Vundef) ∧ ∀ n, 64 ≤ (bi n).toNat → f v (.Vint n) = .Vundef := by
  constructor
  · intro w h
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;> cases v <;> cases w <;> first | rfl | exact absurd rfl (h _)
  · intro n l
    have a : ¬ Integers.Int.ltu n Integers.Int.iwordsize = true := no_shift (by decide) l
    have b : ¬ Integers.Int.ltu n Int64.iwordsize' = true := no_shift (by decide) l
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;> cases v <;> first | rfl | exact if_neg a | exact if_neg b
/-! ### Division -/
theorem h_div32 {a b d q r : int} {xa xb xd : Word} (sg : Bool) (e : (if sg then Integers.Int.divmods2 a b d else Integers.Int.divmodu2 a b d) = some (q, r)) (h1 : xa.setWidth 32 = bi a) (h2 : xb.setWidth 32 = bi b) (h3 : xd.setWidth 32 = bi d) :
    divOn sg (xa.setWidth 32) (xb.setWidth 32) (xd.setWidth 32) = some (bi q, bi r) := by
  rw [h1, h2, h3]
  cases sg
  · have e : Integers.Int.divmodu2 a b d = some (q, r) := e
    unfold Integers.Int.divmodu2 at e
    split at e
    · cases e
    · next nz _ =>
      dsimp only at e
      split at e
      · next l _ => cases e; exact divu_bv (n := 32) a b d (.inl rfl) nz l
      · cases e
  · have e : Integers.Int.divmods2 a b d = some (q, r) := e
    unfold Integers.Int.divmods2 at e
    split at e
    · cases e
    · next nz _ =>
      dsimp only at e
      split at e
      · next l1 l2 _ _ => cases e; exact divs_bv (n := 32) a b d (.inl rfl) nz rfl rfl l1 l2
      · cases e
theorem h_div64 {a b d q r : int64} {xa xb xd : Word} (sg : Bool) (e : (if sg then Int64.divmods2 a b d else Int64.divmodu2 a b d) = some (q, r)) (h1 : xa = bl a) (h2 : xb = bl b) (h3 : xd = bl d) :
    divOn sg (xa.setWidth 64) (xb.setWidth 64) (xd.setWidth 64) = some (bl q, bl r) := by
  rw [h1, h2, h3, same64, same64, same64]
  cases sg
  · have e : Int64.divmodu2 a b d = some (q, r) := e
    unfold Int64.divmodu2 at e
    split at e
    · cases e
    · next nz _ =>
      dsimp only at e
      split at e
      · next l _ => cases e; exact divu_bv (n := 64) a b d (.inr rfl) nz l
      · cases e
  · have e : Int64.divmods2 a b d = some (q, r) := e
    unfold Int64.divmods2 at e
    split at e
    · cases e
    · next nz _ =>
      dsimp only at e
      split at e
      · next l1 l2 _ _ => cases e; exact divs_bv (n := 64) a b d (.inr rfl) nz rfl rfl l1 l2
      · cases e
end
/-! ## Part 3. Memory -/
/-- the address of the byte `o` in the block `b` -/
def at_ (adr : Values.block → Word) (b : Values.block) (o : _root_.Int) : Word := adr b + BitVec.ofInt 64 o
/-- **Where memory is**: every byte that exists has an address of its own, not at 0 and not at the upper end, and the processor may read and write what compiled code may.  (Functions have one byte in CompCert's memory, that nobody can read.) -/
structure Map (rd wr : Word → Bool) (adr : Values.block → Word) (m : mem) : Prop where
  inside : ∀ b (o : _root_.Int), Mem.perm m b (zOfInt o) .Cur .Nonempty → 0 ≤ o ∧ 0 < (adr b).toNat + o ∧ (adr b).toNat + o + 1 < 2 ^ 64
  apart : ∀ b (o : _root_.Int) b' (o' : _root_.Int), Mem.perm m b (zOfInt o) .Cur .Nonempty → Mem.perm m b' (zOfInt o') .Cur .Nonempty → (adr b).toNat + o = (adr b').toNat + o' → b = b' ∧ o = o'
  rd : ∀ b (o : _root_.Int), Mem.perm m b (zOfInt o) .Cur .Readable → rd (at_ adr b o) = true
  wr : ∀ b (o : _root_.Int), Mem.perm m b (zOfInt o) .Cur .Writable → wr (at_ adr b o) = true
theorem at_nat {adr : Values.block → Word} {b} {o : _root_.Int} (h : 0 ≤ o) (l : (adr b).toNat + o < 2 ^ 64) : ((at_ adr b o).toNat : _root_.Int) = (adr b).toNat + o := by
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h
  unfold at_
  rw [BitVec.ofInt_natCast, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
theorem ptr_at (adr : Values.block → Word) (b) (o : ptrofs) : adr b + bvp o = at_ adr b (bvp o).toNat := by
  unfold at_; rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
theorem unp (o : ptrofs) : Ptrofs.unsigned o = zOfInt ((bvp o).toNat : _root_.Int) := by
  have := un_bv (n := 64) o
  rw [show ((bvp o).toNat : _root_.Int) = _ from this.symm, zOfInt_intOfZ]; rfl
section
variable {rd wr : Word → Bool} {adr : Values.block → Word} {m : mem}
theorem valid_perm {b z} (h : Mem.valid_pointer m b z = true) : Mem.perm m b z .Cur .Nonempty := (Mem.valid_pointer_nonempty_perm m b z).1 h
/-- the address of a pointer that may be compared: also one right behind the end -/
theorem weak_at (M : Map rd wr adr m) {b} {o : ptrofs} (h : (Mem.valid_pointer m b (Ptrofs.unsigned o) || Mem.valid_pointer m b (ZArith.BinInt.Z.sub (Ptrofs.unsigned o) (.Zpos .xH))) = true) :
    (adr b + bvp o).toNat = (adr b).toNat + (bvp o).toNat ∧ 0 < (adr b + bvp o).toNat := by
  have key : 0 < (adr b).toNat + (bvp o).toNat ∧ (adr b).toNat + (bvp o).toNat < 2 ^ 64 := by
    rcases Bool.or_eq_true_iff.1 h with h | h
    · have := valid_perm h
      rw [unp] at this
      have := M.inside _ _ this; omega
    · have := valid_perm h
      rw [unp, show ZArith.BinInt.Z.sub (zOfInt ((bvp o).toNat : _root_.Int)) (.Zpos .xH) = zOfInt ((bvp o).toNat - 1 : _root_.Int) by unfold ZArith.BinInt.Z.sub; rw [intOfZ_zOfInt]; rfl] at this
      have := M.inside _ _ this; omega
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt key.2]; exact ⟨rfl, key.1⟩
/-! ### Comparisons -/
theorem bit_undef (b) : Bit .Vundef b := fun n h => by cases h
theorem bit_opt {o : Option Bool} {b : Bool} (h : ∀ c, o = some c → c = b) : Bit (Val.of_optbool o) b := by
  cases o with
  | none => exact bit_undef _
  | some c => have e := h c rfl; subst e; cases c <;> (intro n e; cases e; rfl)
theorem bit_total {o : Option Bool} {b : Bool} (h : ∀ c, o = some c → c = b) : Bit (Val.maketotal (o.map Val.of_bool)) b := by
  cases o with
  | none => exact bit_undef _
  | some c => have e := h c rfl; subst e; cases c <;> (intro n e; cases e; rfl)
variable {v w : val} {x y : Word}
/-- which of the two flags belongs to a comparison -/
def cf : Integers.comparison → Flags → Option Bool | .Ceq, f => some f.zf | .Clt, f => some f.cf | _, _ => none
theorem c_cmpu (h : Holds adr v x) (k : Holds adr w y) {c b} (e : cf c (subFlags (x.setWidth 32) (y.setWidth 32)) = some b) : Bit (Val.cmpu (Mem.valid_pointer m) c v w) b := by
  refine bit_opt fun a ea => ?_
  cases v <;> cases w <;> try (cases ea; done)
  rw [show BitVec.setWidth 32 x = _ from h, show BitVec.setWidth 32 y = _ from k] at e
  cases c <;> cases e <;> cases ea
  · exact eq_bv (n := 32) _ _
  · exact ltu_bv (n := 32) _ _
theorem b2_bit {b : Bool} : bi (b2 (n := 32) b) = if b then 1#32 else 0#32 := by cases b <;> rfl
/-- a flag computed with 64 bits -/
theorem b2_bit64 {b : Bool} : bi (Integers.Int.repr (Int64.unsigned (b2 (n := 64) b))) = if b then 1#32 else 0#32 := by cases b <;> rfl
theorem c_neg (h : Holds adr v x) (k : Holds adr w y) : Bit (Val.negative (Val.sub v w)) (subFlags (x.setWidth 32) (y.setWidth 32)).sf := by
  cases v <;> cases w <;> try exact bit_undef _
  rw [show BitVec.setWidth 32 x = _ from h, show BitVec.setWidth 32 y = _ from k]
  intro n e; cases e
  refine Eq.trans (congrArg bi (negative_bv (n := 32) _ (.inl rfl))) (b2_bit.trans ?_)
  exact congrArg (fun b : BitVec 32 => if b.msb = true then 1#32 else 0#32) (bv_sub (n := 32) _ _)
theorem c_over (h : Holds adr v x) (k : Holds adr w y) : Bit (Val.sub_overflow v w) (subFlags (x.setWidth 32) (y.setWidth 32)).of := by
  cases v <;> cases w <;> try exact bit_undef _
  rw [show BitVec.setWidth 32 x = _ from h, show BitVec.setWidth 32 y = _ from k]
  intro n e; cases e
  exact Eq.trans (congrArg bi (sub_overflow_bv (n := 32) _ _ (.inl rfl))) b2_bit
theorem c_negl (h : Holds adr v x) (k : Holds adr w y) : Bit (Val.negativel (Val.subl v w)) (subFlags (x.setWidth 64) (y.setWidth 64)).sf := by
  have s := h_subl h k
  rw [same64, same64]
  generalize Val.subl v w = z at s
  cases z <;> try exact bit_undef _
  intro n e; cases e
  refine Eq.trans (congrArg (fun q => bi (Integers.Int.repr (Int64.unsigned q))) (negative_bv (n := 64) _ (.inr rfl))) (b2_bit64.trans ?_)
  rw [show bv _ = x - y from s.symm]; rfl
theorem c_overl (h : Holds adr v x) (k : Holds adr w y) : Bit (Val.subl_overflow v w) (subFlags (x.setWidth 64) (y.setWidth 64)).of := by
  rw [same64, same64]
  cases v <;> cases w <;> try exact bit_undef _
  cases h; cases k
  intro n e; cases e
  exact Eq.trans (congrArg (fun q => bi (Integers.Int.repr (Int64.unsigned q))) (sub_overflow_bv (n := 64) _ _ (.inr rfl))) b2_bit64
/-- different blocks: equal is false, and smaller has no value -/
theorem diff_blocks {c a b} {f : Flags} (e : cf c f = some b) (z : f.zf = false) (h : Val.cmp_different_blocks c = some a) : a = b := by
  cases c <;> cases e <;> cases h; exact z.symm
theorem no_wrap {p i j : Word} (h : (p + i).toNat = p.toNat + i.toNat) (k : (p + j).toNat = p.toNat + j.toNat) : ((p + i == p + j) = (i == j)) ∧ ((p + i).ult (p + j) = i.ult j) := by
  constructor
  · by_cases e : i = j
    · subst e; simp
    · rw [beq_eq_false_iff_ne.2 e, beq_eq_false_iff_ne.2 fun g => e (BitVec.eq_of_toNat_eq (by rw [g] at h; omega))]
  · unfold BitVec.ult; rw [h, k]; exact decide_eq_decide.2 (by omega)
theorem not_null {p : Word} (h : 0 < p.toNat) : (0#64 == p) = false ∧ (p == 0#64) = false := by
  have : p ≠ 0#64 := fun e => by subst e; exact Nat.lt_irrefl _ h
  exact ⟨beq_eq_false_iff_ne.2 this.symm, beq_eq_false_iff_ne.2 this⟩
/-- a comparison with the null pointer -/
theorem is_null {n : int64} (h : Int64.eq n Int64.zero = true) : bl n = 0#64 := by
  have := (eq_bv (n := 64) n Int64.zero).symm.trans h
  exact (eq_of_beq this).trans bv_zero
/-- **Comparing pointers is comparing addresses**, where CompCert's semantics gives a comparison a meaning -/
theorem c_cmplu (M : Map rd wr adr m) (h : Holds adr v x) (k : Holds adr w y) {c b} (e : cf c (subFlags (x.setWidth 64) (y.setWidth 64)) = some b) : Bit (Val.maketotal (Val.cmplu (Mem.valid_pointer m) c v w)) b := by
  refine bit_total fun a ea => ?_
  rw [same64, same64] at e
  cases v <;> cases w <;> try (cases ea; done)
  · cases h; cases k
    cases c <;> cases e <;> cases ea
    · exact eq_bv (n := 64) _ _
    · exact ltu_bv (n := 64) _ _
  · next n p o =>
    have ea : (if _ = true then _ else _) = _ := ea
    split at ea
    · next g =>
      obtain ⟨g1, g2⟩ := Bool.and_eq_true_iff.1 g
      have nl := is_null (Bool.and_eq_true_iff.1 g1).2
      cases h; cases k
      exact diff_blocks e (by rw [nl]; exact (not_null (weak_at M g2).2).1) ea
    · cases ea
  · next p o n =>
    have ea : (if _ = true then _ else _) = _ := ea
    split at ea
    · next g =>
      obtain ⟨g1, g2⟩ := Bool.and_eq_true_iff.1 g
      have nl := is_null (Bool.and_eq_true_iff.1 g1).2
      cases h; cases k
      exact diff_blocks e (by rw [nl]; exact (not_null (weak_at M g2).2).2) ea
    · cases ea
  · next p o p' o' =>
    have ea : (if _ = true then (if _ = true then (if _ = true then _ else _) else (if _ = true then _ else _)) else _) = _ := ea
    rw [if_pos (by decide)] at ea
    cases h; cases k
    split at ea
    · next q =>
      have ep : p = p' := by revert q; cases eq_block p p' with | left e => exact fun _ => e | right => exact nofun
      subst ep
      split at ea
      · next g =>
        obtain ⟨g1, g2⟩ := Bool.and_eq_true_iff.1 g
        have ⟨z1, z2⟩ := no_wrap (weak_at M g1).1 (weak_at M g2).1
        cases c <;> cases e <;> cases ea
        · exact (eq_bv (n := 64) o o').trans z1.symm
        · exact (ltu_bv (n := 64) o o').trans z2.symm
      · cases ea
    · next q =>
      split at ea
      · next g =>
        obtain ⟨g1, g2⟩ := Bool.and_eq_true_iff.1 g
        have ne : p ≠ p' := fun e => q (by cases h : eq_block p p' with | left => rfl | right n => exact absurd e n)
        refine diff_blocks e (beq_eq_false_iff_ne.2 fun q => ne ?_) ea
        have a1 := (weak_at M (Bool.or_eq_true_iff.2 (.inl g1))).1; have a2 := (weak_at M (Bool.or_eq_true_iff.2 (.inl g2))).1
        have g1 := valid_perm g1; have g2 := valid_perm g2
        rw [unp] at g1 g2
        exact (M.apart _ _ _ _ g1 g2 (by rw [q] at a1; omega)).1
      · cases ea
/-- `test` compares with 0 -/
theorem and_flags {n : Nat} (h : n = 32 ∨ n = 64) (x y : BitVec n) : subFlags (x &&& y) 0#n = andFlags x y := by
  unfold subFlags andFlags
  have a := (x &&& y).toInt_lt; have b := (x &&& y).le_toInt
  rw [BitVec.sub_zero, BitVec.toInt_zero, Int.sub_zero]
  congr 1
  · refine decide_eq_false ?_
    rcases h with rfl | rfl <;> omega
/-! ### Bytes -/
/-- byte `j` of a word, the lowest first -/
def byte (x : Word) (j : Nat) : BitVec 8 := .ofNat 8 (x.toNat / 256 ^ j)
/-- **What the processor has in a byte of memory** that contains a value of CompCert's semantics, which keeps pointers as eight fragments, the last one first.  This is `Reads` of `OneStack.lean` -/
def Reads (adr : Values.block → Word) : memval → BitVec 8 → Prop
  | .Undef, _ => True
  | .Byte b, y => y = bv (n := 8) b
  | .Fragment v q k, y => ∃ x, Holds adr v x ∧ y = byte x (Memdata.size_quantity_nat q - 1 - k)
/-- the byte `o` of the block `b` -/
def cell (m : mem) (b : Values.block) (o : _root_.Int) : memval := Maps.ZMap.get (zOfInt o) (Maps.PMap.get b m.mem_contents)
/-- **One memory**: the processor has at each address what compiled code can read there -/
def Same (adr : Values.block → Word) (m : mem) (mm : Word → BitVec 8) : Prop := ∀ b (o : _root_.Int), Mem.perm m b (zOfInt o) .Cur .Readable → Reads adr (cell m b o) (mm (at_ adr b o))
/-- a list of values in memory, from `a` on -/
def List_ (adr : Values.block → Word) (mm : Word → BitVec 8) : List memval → Word → Prop
  | [], _ => True
  | c :: l, a => Reads adr c (mm a) ∧ List_ adr mm l (a + 1)
theorem at_succ (adr : Values.block → Word) (b) (o : _root_.Int) : at_ adr b (o + 1) = at_ adr b o + 1 := by
  unfold at_; rw [BitVec.ofInt_add, ← BitVec.add_assoc]; rfl
theorem same_list {mm} (S : Same adr m mm) {b} : ∀ (n : Nat) (o : _root_.Int), (∀ j : Nat, j < n → Mem.perm m b (zOfInt (o + j)) .Cur .Readable) → List_ adr mm (Mem.getN n (zOfInt o) (Maps.PMap.get b m.mem_contents)) (at_ adr b o)
  | 0, _, _ => trivial
  | n + 1, o, h => by
    refine ⟨S b o (by have := h 0 (Nat.succ_pos _); rwa [Int.natCast_zero, Int.add_zero] at this), ?_⟩
    show List_ adr mm (Mem.getN n (ZArith.BinInt.Z.add (zOfInt o) (.Zpos .xH)) _) _
    rw [← at_succ, show ZArith.BinInt.Z.add (zOfInt o) (.Zpos .xH) = zOfInt (o + 1) by unfold ZArith.BinInt.Z.add; rw [intOfZ_zOfInt]; rfl]
    exact same_list S n (o + 1) fun j l => by have := h (j + 1) (Nat.succ_lt_succ l); rwa [show o + ((j + 1 : Nat) : _root_.Int) = o + 1 + j by omega] at this
theorem may_all {p : Word → Bool} {b} : ∀ (n : Nat) (o : _root_.Int), (∀ j : Nat, j < n → p (at_ adr b (o + j)) = true) → may p n (at_ adr b o) = true
  | 0, _, _ => rfl
  | n + 1, o, h => by
    unfold may
    rw [show p (at_ adr b o) = true by have := h 0 (Nat.succ_pos _); rwa [Int.natCast_zero, Int.add_zero] at this, ← at_succ]
    exact may_all n (o + 1) fun j l => by have := h (j + 1) (Nat.succ_lt_succ l); rwa [show o + ((j + 1 : Nat) : _root_.Int) = o + 1 + j by omega] at this
theorem rdN_lt (mm : Word → BitVec 8) : ∀ (n : Nat) (a : Word), rdN mm n a < 256 ^ n
  | 0, _ => Nat.zero_lt_one
  | n + 1, a => by have := rdN_lt mm n (a + 1); have := (mm a).isLt; unfold rdN; rw [Nat.pow_succ]; omega
/-- numbers that are stored as such -/
theorem rd_bytes {mm : Word → BitVec 8} : ∀ {vl : List memval} {bl a}, Memdata.proj_bytes vl = some bl → List_ adr mm vl a → intOfZ (Memdata.int_of_bytes bl) = (rdN mm vl.length a : _root_.Int)
  | [], bl, a, h, _ => by cases h; rfl
  | .Byte b :: vl, bl, a, h, L => by
    unfold Memdata.proj_bytes at h
    cases e : Memdata.proj_bytes vl with
    | none => rw [e] at h; cases h
    | some bl' =>
      rw [e] at h; cases h
      have ih := rd_bytes e L.2
      refine (zadd _ _).trans ?_
      rw [show intOfZ (ZArith.BinInt.Z.mul _ _) = _ * 256 from zmul _ _, ih]
      have u : intOfZ (@WordCore.unsigned 8 b) = ((mm a).toNat : _root_.Int) := (un_bv (n := 8) b).trans (by rw [show mm a = _ from L.1])
      show intOfZ (@WordCore.unsigned 8 b) + _ = ((rdN mm (vl.length + 1) a : Nat) : _root_.Int)
      rw [show rdN mm (vl.length + 1) a = (mm a).toNat + 256 * rdN mm vl.length (a + 1) from rfl]; omega
  | .Undef :: _, _, _, h, _ => by cases h
  | .Fragment .. :: _, _, _, h, _ => by cases h
/-- byte `j` of what is read -/
theorem rd_byte (mm : Word → BitVec 8) : ∀ (n : Nat) (a : Word) (j : Nat), j < n → rdN mm n a / 256 ^ j % 256 = (mm (a + BitVec.ofNat 64 j)).toNat
  | 0, _, _, l => absurd l (Nat.not_lt_zero _)
  | n + 1, a, 0, _ => by
    have := (mm a).isLt
    unfold rdN; rw [Nat.pow_zero, Nat.div_one, show a + BitVec.ofNat 64 0 = a by simp]; omega
  | n + 1, a, j + 1, l => by
    have := rd_byte mm n (a + 1) j (Nat.lt_of_succ_lt_succ l)
    unfold rdN
    rw [Nat.pow_succ, Nat.mul_comm (256 ^ j), ← Nat.div_div_eq_div_mul, show ((mm a).toNat + 256 * rdN mm n (a + 1)) / 256 = rdN mm n (a + 1) by have := (mm a).isLt; omega, this]
    congr 2
    rw [BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
theorem byte_bit (x : Word) (j k : Nat) (h : k < 8) : (byte x j).getLsbD k = x.getLsbD (8 * j + k) := by
  unfold byte
  rw [BitVec.getLsbD_ofNat, show (256 : Nat) ^ j = 2 ^ (8 * j) by rw [Nat.pow_mul], Nat.testBit_div_two_pow, decide_eq_true h, Bool.true_and, Nat.add_comm]; rfl
/-- eight bytes make a word -/
theorem word_ext {x y : Word} (h : ∀ j, j < 8 → byte x j = byte y j) : x = y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have := congrArg (·.getLsbD (i % 8)) (h (i / 8) (by omega))
  rwa [byte_bit _ _ _ (Nat.mod_lt _ (by decide)), byte_bit _ _ _ (Nat.mod_lt _ (by decide)), Nat.div_add_mod] at this
theorem byte_low (x : Word) (j : Nat) (h : j < 4) : byte ((x.setWidth 32).setWidth 64) j = byte x j := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [byte_bit _ _ _ hi, byte_bit _ _ _ hi]
  rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth, decide_eq_true (by omega), decide_eq_true (by omega)]; rfl
theorem byte_high (x : BitVec 32) (j : Nat) (h : 4 ≤ j) : byte (x.setWidth 64) j = 0#8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [byte_bit _ _ _ hi]
  rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_of_ge x _ (by omega), Bool.and_false]; simp
theorem half_ext {x : Word} {n : BitVec 32} (h : ∀ j, j < 4 → byte x j = byte (n.setWidth 64) j) : x.setWidth 32 = n := by
  have : (x.setWidth 32).setWidth 64 = n.setWidth 64 := word_ext fun j lj => by
    by_cases c : j < 4
    · rw [byte_low x j c, h j c]
    · rw [byte_high _ j (by omega), byte_high _ j (by omega)]
  have := congrArg (BitVec.setWidth 32) this
  rwa [low, low] at this
/-- a word is what a value is, if each of its bytes is -/
theorem holds_bytes {X : Word} (h : ∀ j, j < 8 → ∃ x, Holds adr v x ∧ byte X j = byte x j) : Holds adr v X := by
  have small : ∀ {n : BitVec 32}, (∀ x : Word, Holds adr v x → x.setWidth 32 = n) → X.setWidth 32 = n := fun {n} g => half_ext fun j lj => by
    obtain ⟨x, a, b⟩ := h j (by omega)
    rw [b, ← g x a, byte_low x j lj]
  cases v with
  | Vundef => trivial
  | Vint n => exact small fun _ a => a
  | Vsingle n => exact small fun _ a => a
  | Vlong n => exact word_ext fun j lj => by obtain ⟨x, a, b⟩ := h j lj; rw [b, show x = _ from a]
  | Vfloat n => exact word_ext fun j lj => by obtain ⟨x, a, b⟩ := h j lj; rw [b, show x = _ from a]
  | Vptr p o => exact word_ext fun j lj => by obtain ⟨x, a, b⟩ := h j lj; rw [b, show x = _ from a]
theorem check_all {v q} : ∀ {n : Nat} {vl : List memval}, Memdata.check_value n v q vl = true → ∀ j, j < n → vl[j]? = some (.Fragment v q (n - 1 - j))
  | 0, _, _, j, l => absurd l (Nat.not_lt_zero _)
  | n + 1, .Fragment v' q' n' :: vl, h, j, l => by
    unfold Memdata.check_value at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    have e1 : v = v' := by revert h1; cases Val.eq v v' with | left e => exact fun _ => e | right => exact nofun
    have e2 : q = q' := by revert h2; cases Memdata.quantity_eq q q' with | left e => exact fun _ => e | right => exact nofun
    subst e1 e2 h3
    cases j with
    | zero => rfl
    | succ j => rw [List.getElem?_cons_succ, check_all h4 j (by omega)]; exact congrArg (fun i => some (memval.Fragment v q i)) (by omega)
  | n + 1, [], h, _, _ => by cases h
  | n + 1, .Undef :: _, h, _, _ => by cases h
  | n + 1, .Byte _ :: _, h, _, _ => by cases h
theorem list_at {mm : Word → BitVec 8} : ∀ {vl : List memval} {a : Word} {j : Nat} {c}, List_ adr mm vl a → vl[j]? = some c → Reads adr c (mm (a + BitVec.ofNat 64 j))
  | c :: _, a, 0, _, L, e => by cases e; rw [show a + BitVec.ofNat 64 0 = a by simp]; exact L.1
  | _ :: vl, a, j + 1, c, L, e => by
    have := list_at (vl := vl) (j := j) L.2 e
    rwa [show a + 1 + BitVec.ofNat 64 j = a + BitVec.ofNat 64 (j + 1) by rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega] at this
  | [], _, _, _, _, e => by simp at e
/-- eight fragments: a pointer, or any value that was stored as a whole -/
theorem frag_word {mm : Word → BitVec 8} {vl a} (L : List_ adr mm vl a) (len : vl.length = 8) : Holds adr (Memdata.proj_value .Q64 vl) (BitVec.ofNat 64 (rdN mm 8 a)) := by
  cases vl with
  | nil => cases len
  | cons c vl =>
    cases c with
    | Undef => exact trivial
    | Byte => exact trivial
    | Fragment v q k =>
      show Holds adr (if _ = true then v else _) _
      split
      · next ck =>
        refine holds_bytes fun j lj => ?_
        obtain ⟨x, h1, h2⟩ := list_at L (check_all ck j lj)
        refine ⟨x, h1, ?_⟩
        rw [show Memdata.size_quantity_nat .Q64 - 1 - (Memdata.size_quantity_nat .Q64 - 1 - j) = j by show 8 - 1 - (8 - 1 - j) = j; omega] at h2
        rw [← h2]
        apply BitVec.eq_of_toNat_eq
        have := rd_byte mm 8 a j lj
        have l := rdN_lt mm 8 a
        unfold byte
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show rdN mm 8 a < 2 ^ 64 from l)]; exact this
      · exact trivial
/-- **What is loaded.**  `z`, `sx`: the size, and whether the sign is extended -/
def Chunk : AST.memory_chunk → Size → Bool → Prop
  | .Mint8unsigned, .b, false | .Mint8signed, .b, true | .Mint16unsigned, .w, false | .Mint16signed, .w, true | .Mint32, .l, false | .Mint64, .q, false | .Many64, .q, false => True
  | _, _, _ => False
theorem extend0 {k : Nat} (v : BitVec k) : (extend false v).setWidth 32 = v.setWidth 32 := BitVec.setWidth_setWidth_of_le v (show 32 ≤ 64 by decide)
theorem decoded {mm : Word → BitVec 8} {c z sx vl a} (C : Chunk c z sx) (L : List_ adr mm vl a) (len : vl.length = z.bytes) :
    Holds adr (Memdata.decode_val c vl) (extend sx (BitVec.ofNat (8 * z.bytes) (rdN mm z.bytes a))) := by
  unfold Memdata.decode_val
  cases p : Memdata.proj_bytes vl with
  | some bl =>
    have e := rd_bytes p L
    rw [len] at e
    -- the number that the bytes make, with 32 bits
    have n32 : bi (Integers.Int.repr (Memdata.decode_int bl)) = BitVec.ofNat 32 (rdN mm z.bytes a) := (bv_repr (n := 32) _).trans (by rw [← BitVec.ofInt_natCast]; exact congrArg _ e)
    have cut : ∀ k, k ≤ 32 → (BitVec.ofNat 32 (rdN mm z.bytes a)).setWidth k = BitVec.ofNat k (rdN mm z.bytes a) := fun k h => by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      exact Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 h)
    cases c <;> cases z <;> cases sx <;> try exact C.elim
    · refine Eq.trans ?_ (sign_ext32 _ 8 (by decide) (by decide)).symm
      rw [n32, cut 8 (by decide)]; exact low _
    · refine Eq.trans ?_ (zero_ext32 _ 8 (by decide)).symm
      rw [n32, cut 8 (by decide)]; exact extend0 _
    · refine Eq.trans ?_ (sign_ext32 _ 16 (by decide) (by decide)).symm
      rw [n32, cut 16 (by decide)]; exact low _
    · refine Eq.trans ?_ (zero_ext32 _ 16 (by decide)).symm
      rw [n32, cut 16 (by decide)]; exact extend0 _
    · exact (low _).trans n32.symm
    · refine (BitVec.setWidth_eq _).trans ?_
      exact ((bv_repr (n := 64) _).trans (by rw [← BitVec.ofInt_natCast]; exact congrArg _ e)).symm
    · exact trivial
  | none =>
    cases c <;> cases z <;> cases sx <;> first | exact C.elim | exact trivial | skip
    · have f := frag_word L len
      show Holds adr (Val.load_result .Mint64 (Memdata.proj_value .Q64 vl)) _
      rw [show extend false (BitVec.ofNat (8 * Size.q.bytes) (rdN mm Size.q.bytes a)) = BitVec.ofNat 64 (rdN mm 8 a) from BitVec.setWidth_eq _]
      generalize Memdata.proj_value .Q64 vl = v at f
      cases v <;> first | exact trivial | exact f
    · have f := frag_word L len
      show Holds adr (Val.load_result .Many64 (Memdata.proj_value .Q64 vl)) _
      rw [show extend false (BitVec.ofNat (8 * Size.q.bytes) (rdN mm Size.q.bytes a)) = BitVec.ofNat 64 (rdN mm 8 a) from BitVec.setWidth_eq _]
      generalize Memdata.proj_value .Q64 vl = v at f
      cases v <;> first | exact trivial | exact f
theorem getN_length (c) : ∀ (n : Nat) (p : Z), (Mem.getN n p c).length = n
  | 0, _ => rfl
  | n + 1, p => congrArg (· + 1) (getN_length c n _)
/-- all bytes of an access -/
theorem access {c z sx b p} {o : _root_.Int} (C : Chunk c z sx) (V : Mem.valid_access m c b (zOfInt o) p) : Memdata.size_chunk_nat c = z.bytes ∧ ∀ j : Nat, j < z.bytes → Mem.perm m b (zOfInt (o + j)) .Cur p := by
  have sz : intOfZ (Memdata.size_chunk c) = z.bytes := by cases c <;> cases z <;> cases sx <;> first | exact C.elim | rfl
  refine ⟨by cases c <;> cases z <;> cases sx <;> first | exact C.elim | rfl, fun j lj => V.1 _ ⟨?_, ?_⟩⟩
  · show intOfZ _ ≤ intOfZ _; rw [intOfZ_zOfInt, intOfZ_zOfInt]; omega
  · show intOfZ _ < intOfZ (ZArith.BinInt.Z.add _ _); rw [zadd, intOfZ_zOfInt, intOfZ_zOfInt, sz]; omega
/-- **A load** by compiled code: the processor may read there, and gets a number that is what the value is -/
theorem loaded {mm : Word → BitVec 8} (M : Map rd wr adr m) (S : Same adr m mm) {c z sx} (C : Chunk c z sx) (h : Mem.loadv c m v = some w) (hv : Holds adr v x) :
    may rd z.bytes x = true ∧ Holds adr w (extend sx (BitVec.ofNat (8 * z.bytes) (rdN mm z.bytes x))) := by
  cases v <;> try (cases h; done)
  next b o =>
  have h : Mem.load c m b (Ptrofs.unsigned o) = some w := h
  rw [unp] at h
  have hx : x = at_ adr b (bvp o).toNat := Eq.trans hv (ptr_at adr b o)
  obtain ⟨sz, ps⟩ := access C (Mem.load_valid_access _ _ _ _ _ h)
  have r := Mem.load_result _ _ _ _ _ h
  subst hx
  refine ⟨may_all _ _ fun j lj => M.rd _ _ (ps j lj), ?_⟩
  have L := same_list S z.bytes _ ps
  have r : w = Memdata.decode_val c (Mem.getN (Memdata.size_chunk_nat c) _ _) := r
  rw [r, sz]
  exact decoded C L (getN_length _ _ _)
/-! ### Stores -/
theorem bytes_at : ∀ (n : Nat) (x : Z) (k j : Nat), intOfZ x = (k : _root_.Int) → j < n → (Memdata.bytes_of_int n x)[j]? = some (WordCore.repr 8 (zOfInt (k / 256 ^ j : Nat)))
  | 0, _, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, x, k, 0, e, _ => by
    show some (WordCore.repr 8 x) = _
    rw [Nat.pow_zero, Nat.div_one, ← e, zOfInt_intOfZ]
  | n + 1, x, k, j + 1, e, h => by
    have := bytes_at n (ZArith.BinInt.Z.div x (.Zpos (.xO (.xO (.xO (.xO (.xO (.xO (.xO (.xO .xH)))))))))) (k / 256) j ?_ (Nat.lt_of_succ_lt_succ h)
    · refine Eq.trans this ?_
      rw [Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]
    · rw [zdiv (by decide), e]; rfl
theorem frag_at (v : val) (q) : ∀ (n j : Nat), j < n → (Memdata.inj_value_rec n v q)[j]? = some (.Fragment v q (n - 1 - j))
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, 0, _ => rfl
  | n + 1, j + 1, h => (frag_at v q n j (Nat.lt_of_succ_lt_succ h)).trans (congrArg (fun k => some (memval.Fragment v q k)) (by omega))
theorem undef_at {n j : Nat} {c} (h : (List.replicate n memval.Undef)[j]? = some c) {y} : Reads adr c y := by
  cases List.eq_of_mem_replicate (List.mem_of_getElem? h)
  exact trivial
/-- a number that is stored: its lowest bytes are those of the register -/
theorem num_at {n j : Nat} {z : Z} {k : Nat} {c} {y : BitVec 8} (e : intOfZ z = (k : _root_.Int)) (lj : j < n) (h : (Memdata.inj_bytes (Memdata.bytes_of_int n z))[j]? = some c) (hy : y = BitVec.ofNat 8 (k / 256 ^ j)) : Reads adr c y := by
  unfold Memdata.inj_bytes at h
  rw [List.getElem?_map, bytes_at n z k j e lj] at h
  cases h
  refine hy.trans ?_
  exact ((bv_repr (n := 8) _).trans (by rw [intOfZ_zOfInt, BitVec.ofInt_natCast])).symm
theorem frag8 {v : val} {x : Word} (h : Holds adr v x) {j c} (lj : j < 8) (e : (Memdata.inj_value .Q64 v)[j]? = some c) : Reads adr c (byte x j) := by
  have := (frag_at v .Q64 8 j lj).symm.trans e
  cases this
  exact ⟨x, h, by show _ = byte x (8 - 1 - (8 - 1 - j)); congr 1; omega⟩
/-- **What is stored** -/
theorem encoded {c z sx} (C : Chunk c z sx) (h : Holds adr v x) {j k} (lj : j < z.bytes) (e : (Memdata.encode_val c v)[j]? = some k) : Reads adr k (byte x j) := by
  have n32 : ∀ {n : int}, v = .Vint n → j < 4 → byte x j = BitVec.ofNat 8 ((bi n).toNat / 256 ^ j) := fun e l => by
    subst e
    rw [← byte_low x j l, show BitVec.setWidth 32 x = _ from h]
    unfold byte; rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (bi _).isLt (by decide))]
  cases c <;> cases z <;> cases sx <;> try exact C.elim
  all_goals cases v <;> first
    | exact undef_at e
    | exact frag8 h lj e
    | exact num_at (un_bv (n := 32) _) lj e (n32 rfl (Nat.lt_of_lt_of_le lj (by decide)))
    | exact num_at (un_bv (n := 64) _) lj e (by cases h; rfl)
theorem get_setN : ∀ (vl : List memval) (p : _root_.Int) (c : Maps.ZMap.t memval) (q : _root_.Int),
    Maps.ZMap.get (zOfInt q) (Mem.setN vl (zOfInt p) c) = if p ≤ q ∧ q < p + vl.length then (vl[(q - p).toNat]?).getD (Maps.ZMap.get (zOfInt q) c) else Maps.ZMap.get (zOfInt q) c
  | [], p, c, q => by rw [if_neg (by simp only [List.length_nil]; omega)]; rfl
  | a :: vl, p, c, q => by
    show Maps.ZMap.get (zOfInt q) (Mem.setN vl (ZArith.BinInt.Z.add (zOfInt p) (.Zpos .xH)) _) = _
    rw [show ZArith.BinInt.Z.add (zOfInt p) (.Zpos .xH) = zOfInt (p + 1) by unfold ZArith.BinInt.Z.add; rw [intOfZ_zOfInt]; rfl, get_setN vl (p + 1)]
    by_cases e : q = p
    · subst e
      rw [if_neg (by omega), if_pos (by simp only [List.length_cons]; omega), Int.sub_self]; exact Maps.ZMap.gss_proof _ _ _ _
    · rw [show Maps.ZMap.get (zOfInt q) (Maps.ZMap.set (zOfInt p) a c) = Maps.ZMap.get (zOfInt q) c from Maps.ZMap.gso_proof _ _ _ _ _ fun h => e (by have := congrArg intOfZ h; rwa [intOfZ_zOfInt, intOfZ_zOfInt] at this)]
      by_cases i : p ≤ q ∧ q < p + (a :: vl).length
      · rw [if_pos i, if_pos (by simp only [List.length_cons] at i; omega), show (q - p).toNat = (q - (p + 1)).toNat + 1 by omega, List.getElem?_cons_succ]
      · rw [if_neg i, if_neg (by simp only [List.length_cons] at i; omega)]
/-- **A store** by compiled code: the processor may write there, and afterwards has again what compiled code has, at every address -/
theorem stored {mm : Word → BitVec 8} (M : Map rd wr adr m) (S : Same adr m mm) {c z sx m'} (C : Chunk c z sx) (h : Mem.storev c m v w = some m') (hv : Holds adr v x) (hw : Holds adr w y) :
    may wr z.bytes x = true ∧ Map rd wr adr m' ∧ Same adr m' (wrN mm z.bytes x y.toNat) := by
  cases v <;> try (cases h; done)
  next b o =>
  have h : Mem.store c m b (Ptrofs.unsigned o) w = some m' := h
  rw [unp] at h
  have hx : x = at_ adr b (bvp o).toNat := Eq.trans hv (ptr_at adr b o)
  obtain ⟨sz, ps⟩ := access C (Mem.store_valid_access_3 _ _ _ _ _ _ h)
  have back : ∀ {b o k p}, Mem.perm m' b o k p → Mem.perm m b o k p := fun q => Mem.perm_store_2 _ _ _ _ _ _ h _ _ _ _ q
  have some_ : ∀ {b o p}, Mem.perm m b o .Cur p → Mem.perm m b o .Cur .Nonempty := fun q => Mem.perm_implies _ _ _ _ _ _ q (by cases ‹permission› <;> constructor!)
  subst hx
  refine ⟨may_all _ _ fun j lj => M.wr _ _ (ps j lj), ⟨fun b o q => M.inside b o (back q), fun b o b' o' q q' => M.apart b o b' o' (back q) (back q'), fun b o q => M.rd b o (back q), fun b o q => M.wr b o (back q)⟩, fun b' o' q => ?_⟩
  have q := back q
  have len : (Memdata.encode_val c w).length = z.bytes := (Memdata.encode_val_length c w).trans sz
  have small : z.bytes ≤ 8 := by cases z <;> decide
  have i' := M.inside _ _ (some_ q)
  have a' := at_nat (adr := adr) (b := b') i'.1 (by omega)
  have i0 := M.inside _ _ (some_ (ps 0 (by cases z <;> decide)))
  have a0 := at_nat (adr := adr) (b := b) (o := (bvp o).toNat) (by omega) (by omega)
  have i1 := M.inside _ _ (some_ (ps (z.bytes - 1) (by cases z <;> decide)))
  unfold wrN cell
  rw [Mem.store_mem_contents _ _ _ _ _ _ h]
  generalize ed : (at_ adr b' o' - at_ adr b ↑(bvp o).toNat).toNat = d
  rw [BitVec.toNat_sub] at ed
  by_cases e : d < z.bytes
  · -- one of the bytes that are written
    rw [if_pos e]
    have same := M.apart b' o' b ((bvp o).toNat + d) (some_ q) (some_ (ps d e)) (by omega)
    obtain ⟨rfl, rfl⟩ := same
    rw [Maps.PMap.gss, get_setN, if_pos (by omega), show (((bvp o).toNat : _root_.Int) + d - (bvp o).toNat).toNat = d by omega]
    cases g : (Memdata.encode_val c w)[d]? with
    | none => rw [List.getElem?_eq_none_iff] at g; omega
    | some k => exact encoded C hw e g
  · rw [if_neg e]
    have S := S b' o' q
    by_cases eb : b' = b
    · subst eb
      rw [Maps.PMap.gss, get_setN, if_neg (by omega)]; exact S
    · rw [Maps.PMap.gso _ _ eb]; exact S
end
end Lower
