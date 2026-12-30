-- SPDX-License-Identifier: Apache-2.0
/-
  Facts about CompCert's machine integers, stated with Lean's `Int`, and the meaning of the C
  operators that the translation uses.
-/
import ClightGen
namespace MIR.Cl
open MIR
open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open CompCert4Lean.Lib
open CompCert4Lean.Lib.Integers (WordCore.Word)
open CompCert4Lean.Common.Values
open CompCert4Lean.Cfrontend.Cop
open CompCert4Lean.Cfrontend.Ctypes (type signedness intsize noattr)
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

theorem iz (n : Int) : intOfZ (zOfInt n) = n := intOfZ_zOfInt n
theorem word_ext {b} {x y : WordCore.Word b} (h : intOfZ (Integers.WordCore.unsigned x) = intOfZ (Integers.WordCore.unsigned y)) : x = y :=
  Integers.WordCore.ext (intOfZ_injective h)
theorem unsigned_val {b} (x : WordCore.Word b) : intOfZ (Integers.WordCore.unsigned x) = (x.val : Int) := by
  have : Integers.WordCore.unsigned x = ZArith.BinInt.Z.of_nat x.val := Integers.WordCore.intval_eq_of_nat_val x
  rw [this]; exact iz _
theorem u_repr (b : Nat) (n : Int) : intOfZ (Integers.WordCore.unsigned (Integers.WordCore.repr b (zOfInt n))) = n % (2 ^ b : Nat) := by
  rw [unsigned_val, Integers.WordCore.val_repr_of_int]
  exact Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.ne_of_gt (Int.natCast_pos.2 (Nat.two_pow_pos b))))
theorem uI (n : Int) : intOfZ (Integers.Int.unsigned (I n)) = n % 4294967296 := u_repr 32 n
theorem uL (n : Int) : intOfZ (Integers.Int64.unsigned (L n)) = n % 18446744073709551616 := u_repr 64 n
theorem I_eq {n m : Int} (h : n % 4294967296 = m % 4294967296) : I n = I m :=
  word_ext ((uI n).trans (h.trans (uI m).symm))
theorem L_eq {n m : Int} (h : n % 18446744073709551616 = m % 18446744073709551616) : L n = L m :=
  word_ext ((uL n).trans (h.trans (uL m).symm))
theorem repr32 (z : Z) : Integers.Int.repr z = I (intOfZ z) := by unfold I; rw [zOfInt_intOfZ]
theorem repr64 (z : Z) : Integers.Int64.repr z = L (intOfZ z) := by unfold L; rw [zOfInt_intOfZ]
theorem reprC32 (z : Z) : Integers.WordCore.repr 32 z = I (intOfZ z) := repr32 z
theorem reprC64 (z : Z) : Integers.WordCore.repr 64 z = L (intOfZ z) := repr64 z

theorem two_pow (b : Nat) : intOfZ (two_power_nat b) = (2 ^ b : Nat) := by
  have e : two_power_nat b = ZArith.BinInt.Z.pow (Zpos (.xO .xH)) (ZArith.BinInt.Z.of_nat b) := rfl
  rw [e]; unfold ZArith.BinInt.Z.pow ZArith.BinInt.Z.of_nat
  rw [iz, if_neg (by simp), iz]; simp only [intOfZ, posToNat, Int.ofNat_eq_natCast, Int.toNat_natCast]
  exact (Int.natCast_pow 2 b).symm
theorem zsub (x y : Z) : intOfZ (ZArith.BinInt.Z.sub x y) = intOfZ x - intOfZ y := iz _
theorem zadd (x y : Z) : intOfZ (ZArith.BinInt.Z.add x y) = intOfZ x + intOfZ y := iz _
theorem zmul (x y : Z) : intOfZ (ZArith.BinInt.Z.mul x y) = intOfZ x * intOfZ y := iz _
theorem zquot (x y : Z) : intOfZ (ZArith.BinInt.Z.quot x y) = (intOfZ x).tdiv (intOfZ y) := iz _

theorem zdiv (x y : Z) (h : 0 ≤ intOfZ y) : intOfZ (ZArith.BinInt.Z.div x y) = intOfZ x / intOfZ y := by
  refine (iz _).trans ?_
  show (if intOfZ y = 0 then 0 else if 0 < intOfZ y then intOfZ x / intOfZ y else _) = _
  split
  · rename_i h; rw [h, Int.ediv_zero]
  · rw [if_pos (by omega)]
theorem zmod (x y : Z) (h : 0 ≤ intOfZ y) : intOfZ (ZArith.BinInt.Z.modulo x y) = intOfZ x % intOfZ y := by
  refine (iz _).trans ?_
  show (if intOfZ y = 0 then intOfZ x else if 0 < intOfZ y then intOfZ x % intOfZ y else _) = _
  split
  · rename_i h; rw [h, Int.emod_zero]
  · rw [if_pos (by omega)]

/-- signed reading of a residue -/
def sg32 (n : Int) : Int := if n % 4294967296 < 2147483648 then n % 4294967296 else n % 4294967296 - 4294967296
def sg64 (n : Int) : Int := if n % 18446744073709551616 < 9223372036854775808 then n % 18446744073709551616
  else n % 18446744073709551616 - 18446744073709551616
theorem signed_gen {b} (x : WordCore.Word b) : intOfZ (Integers.WordCore.signed x) =
    if intOfZ (Integers.WordCore.unsigned x) < (2 ^ (b - 1) : Nat) then intOfZ (Integers.WordCore.unsigned x)
    else intOfZ (Integers.WordCore.unsigned x) - (2 ^ b : Nat) := by
  unfold Integers.WordCore.signed
  simp only [Integers.WordCore.zltSelect_eq, two_pow]
  split
  · rfl
  · rw [zsub, two_pow]
theorem sI (n : Int) : intOfZ (Integers.Int.signed (I n)) = sg32 n :=
  (signed_gen (I n)).trans (by rw [show Integers.WordCore.unsigned (I n) = Integers.Int.unsigned (I n) from rfl, uI]; rfl)
theorem sL (n : Int) : intOfZ (Integers.Int64.signed (L n)) = sg64 n :=
  (signed_gen (L n)).trans (by rw [show Integers.WordCore.unsigned (L n) = Integers.Int64.unsigned (L n) from rfl, uL]; rfl)

theorem L_add (a b : Int) : Integers.Int64.add (L a) (L b) = L (a + b) := by
  show Integers.WordCore.repr 64 (ZArith.BinInt.Z.add (Integers.Int64.unsigned (L a)) (Integers.Int64.unsigned (L b))) = _
  rw [reprC64, zadd, uL, uL]; exact L_eq (by omega)
theorem L_sub (a b : Int) : Integers.Int64.sub (L a) (L b) = L (a - b) := by
  show Integers.WordCore.repr 64 (ZArith.BinInt.Z.sub (Integers.Int64.unsigned (L a)) (Integers.Int64.unsigned (L b))) = _
  rw [reprC64, zsub, uL, uL]; exact L_eq (by omega)
theorem L_mul (a b : Int) : Integers.Int64.mul (L a) (L b) = L (a * b) := by
  show Integers.WordCore.repr 64 (ZArith.BinInt.Z.mul (Integers.Int64.unsigned (L a)) (Integers.Int64.unsigned (L b))) = _
  rw [reprC64, zmul, uL, uL]; exact L_eq (Int.mul_emod a b _).symm
theorem L_divs (a b : Int) : Integers.Int64.divs (L a) (L b) = L ((sg64 a).tdiv (sg64 b)) := by
  show Integers.WordCore.repr 64 (ZArith.BinInt.Z.quot (Integers.Int64.signed (L a)) (Integers.Int64.signed (L b))) = _
  rw [reprC64, zquot, sL, sL]
theorem L_mods (a b : Int) : Integers.Int64.mods (L a) (L b) = L ((sg64 a).tmod (sg64 b)) := by
  show Integers.WordCore.repr 64 (ZArith.BinInt.Z.sub (Integers.Int64.signed (L a)) (ZArith.BinInt.Z.mul (ZArith.BinInt.Z.quot (Integers.Int64.signed (L a)) (Integers.Int64.signed (L b))) (Integers.Int64.signed (L b)))) = _
  rw [reprC64, zsub, zmul, zquot, sL, sL]
  congr 1
  have := Int.mul_tdiv_add_tmod (sg64 a) (sg64 b)
  rw [Int.mul_comm]; omega
theorem L_divu (a b : Int) : Integers.Int64.divu (L a) (L b) = L ((a % 18446744073709551616) / (b % 18446744073709551616)) := by
  show Integers.WordCore.repr 64 (ZArith.BinInt.Z.div (Integers.Int64.unsigned (L a)) (Integers.Int64.unsigned (L b))) = _
  rw [reprC64, zdiv _ _ (by rw [uL]; omega), uL, uL]
theorem L_modu (a b : Int) : Integers.Int64.modu (L a) (L b) = L ((a % 18446744073709551616) % (b % 18446744073709551616)) := by
  show Integers.WordCore.repr 64 (ZArith.BinInt.Z.modulo (Integers.Int64.unsigned (L a)) (Integers.Int64.unsigned (L b))) = _
  rw [reprC64, zmod _ _ (by rw [uL]; omega), uL, uL]
theorem eq_gen {b} (x y : WordCore.Word b) : Integers.WordCore.eq x y =
    decide (intOfZ (Integers.WordCore.unsigned x) = intOfZ (Integers.WordCore.unsigned y)) := by
  unfold Integers.WordCore.eq
  exact decide_eq_decide.2 ⟨fun h => congrArg intOfZ h, fun h => intOfZ_injective h⟩
theorem lt_gen {b} (x y : WordCore.Word b) : Integers.WordCore.lt x y =
    decide (intOfZ (Integers.WordCore.signed x) < intOfZ (Integers.WordCore.signed y)) := by
  unfold Integers.WordCore.lt; simp only [Integers.WordCore.zltSelect_eq]; split <;> simp [*]
theorem ltu_gen {b} (x y : WordCore.Word b) : Integers.WordCore.ltu x y =
    decide (intOfZ (Integers.WordCore.unsigned x) < intOfZ (Integers.WordCore.unsigned y)) := by
  unfold Integers.WordCore.ltu; simp only [Integers.WordCore.zltSelect_eq]; split <;> simp [*]

/-! ## Extension from 8 and 16 bits -/
theorem zext (k : Nat) (hk : k < 32) (n : Int) :
    Integers.Int.zero_ext (ZArith.BinInt.Z.of_nat k) (I n) = I (n % (2 ^ k : Nat)) := by
  apply word_ext
  have h := Integers.Int.zero_ext_mod_proof_api (ZArith.BinInt.Z.of_nat k) (I n)
    ⟨by show (0 : Int) ≤ _; rw [show intOfZ (ZArith.BinInt.Z.of_nat k) = k from iz _]; omega,
     by show intOfZ (ZArith.BinInt.Z.of_nat k) < intOfZ (ZArith.BinInt.Z.of_nat 32)
        rw [show intOfZ (ZArith.BinInt.Z.of_nat k) = k from iz _, show intOfZ (ZArith.BinInt.Z.of_nat 32) = (32 : Nat) from iz _]; omega⟩
  refine (congrArg intOfZ h).trans ?_
  have p : intOfZ (two_p (ZArith.BinInt.Z.of_nat k)) = (2 ^ k : Nat) := two_pow k
  rw [zmod _ _ (by rw [p]; exact Int.natCast_nonneg _), p, uI]
  refine Eq.trans ?_ (uI _).symm
  have d : ((2 ^ k : Nat) : Int) ∣ 4294967296 := ⟨(2 ^ (32 - k) : Nat), by
    rw [← Int.natCast_mul, ← Nat.pow_add, show k + (32 - k) = 32 by omega]; rfl⟩
  have pp : (0 : Int) < (2 ^ k : Nat) := Int.natCast_pos.2 (Nat.two_pow_pos k)
  have le : ((2 ^ k : Nat) : Int) ≤ 4294967296 := Int.le_of_dvd (by decide) d
  rw [Int.emod_emod_of_dvd n d, Int.emod_eq_of_lt (Int.emod_nonneg _ (by omega)) (Int.lt_of_lt_of_le (Int.emod_lt_of_pos _ pp) le)]
theorem shlI (a : Int) (k : Nat) (hk : k < 32) :
    Integers.Int.shl (I a) (I k) = I ((a % 4294967296) * (2 ^ k : Nat)) := by
  show Integers.WordCore.repr 32 (ZArith.BinInt.Z.shiftl (Integers.Int.unsigned (I a)) (Integers.Int.unsigned (I k))) = _
  have e : (k : Int) % 4294967296 = k := by omega
  rw [reprC32]; unfold ZArith.BinInt.Z.shiftl
  rw [uI, uI, e, if_pos (by omega), iz, Int.toNat_natCast]
  exact congrArg (fun z => I (_ * z)) (Int.natCast_pow 2 k).symm
theorem shrI (a : Int) (k : Nat) (hk : k < 32) :
    Integers.Int.shr (I a) (I k) = I (sg32 a / (2 ^ k : Nat)) := by
  show Integers.WordCore.repr 32 (ZArith.BinInt.Z.shiftr (Integers.Int.signed (I a)) (Integers.Int.unsigned (I k))) = _
  have e : (k : Int) % 4294967296 = k := by omega
  rw [reprC32]; unfold ZArith.BinInt.Z.shiftr
  rw [uI, sI, e, if_pos (by omega), iz, Int.toNat_natCast]
  exact congrArg (fun z => I (_ / z)) (Int.natCast_pow 2 k).symm
theorem sext (k : Nat) (h0 : 0 < k) (hk : k ≤ 32) (n : Int) :
    Integers.Int.sign_ext (ZArith.BinInt.Z.of_nat k) (I n) =
      Integers.Int.shr (Integers.Int.shl (I n) (I ((32 - k : Nat) : Int))) (I ((32 - k : Nat) : Int)) := by
  have h := Integers.Int.sign_ext_shr_shl_proof (ZArith.BinInt.Z.of_nat k) (I n)
    ⟨by show (0 : Int) < _; rw [show intOfZ (ZArith.BinInt.Z.of_nat k) = k from iz _]; omega,
     by show intOfZ (ZArith.BinInt.Z.of_nat k) ≤ intOfZ (ZArith.BinInt.Z.of_nat 32)
        rw [show intOfZ (ZArith.BinInt.Z.of_nat k) = k from iz _, show intOfZ (ZArith.BinInt.Z.of_nat 32) = (32 : Nat) from iz _]; omega⟩
  refine h.trans ?_
  have e : Integers.Int.repr (ZArith.BinInt.Z.sub Integers.Int.zwordsize (ZArith.BinInt.Z.of_nat k)) = I ((32 - k : Nat) : Int) := by
    rw [repr32, zsub, show intOfZ (ZArith.BinInt.Z.of_nat k) = k from iz _,
      show intOfZ Integers.Int.zwordsize = (32 : Nat) from rfl]
    congr 1; omega
  rw [← e]
theorem sext8 (n : Int) : Integers.Int.sign_ext (ZArith.BinInt.Z.of_nat 8) (I n) =
    I (if n % 256 < 128 then n % 256 else n % 256 - 256) := by
  rw [sext 8 (by decide) (by decide), shlI _ _ (by decide), shrI _ _ (by decide)]
  refine congrArg I ?_
  show sg32 (n % 4294967296 * 16777216) / 16777216 = _
  unfold sg32; split <;> split <;> omega
theorem sext16 (n : Int) : Integers.Int.sign_ext (ZArith.BinInt.Z.of_nat 16) (I n) =
    I (if n % 65536 < 32768 then n % 65536 else n % 65536 - 65536) := by
  rw [sext 16 (by decide) (by decide), shlI _ _ (by decide), shrI _ _ (by decide)]
  refine congrArg I ?_
  show sg32 (n % 4294967296 * 65536) / 65536 = _
  unfold sg32; split <;> split <;> omega

/-! ## Values of each type, and casts -/

/-- how the integer `n` of type `t` is held -/
def encI (t : ITy) (n : Int) : val := if t.bits = 64 then .Vlong (L n) else .Vint (I n)
def bi (b : Bool) : Int := if b then 1 else 0
theorem okI_cases {t : ITy} (h : okI t = true) :
    t = u8 ∨ t = i8 ∨ t = u16 ∨ t = i16 ∨ t = u32 ∨ t = i32 ∨ t = u64 ∨ t = i64 := by
  obtain ⟨sg, b⟩ := t
  simp [okI] at h
  rcases h with ((rfl | rfl) | rfl) | rfl <;> cases sg <;> simp
theorem in_u8 (n : Int) : u8.In n ↔ 0 ≤ n ∧ n ≤ 255 := Iff.rfl
theorem in_u16 (n : Int) : u16.In n ↔ 0 ≤ n ∧ n ≤ 65535 := Iff.rfl
theorem in_u32 (n : Int) : u32.In n ↔ 0 ≤ n ∧ n ≤ 4294967295 := Iff.rfl
theorem in_u64 (n : Int) : u64.In n ↔ 0 ≤ n ∧ n ≤ 18446744073709551615 := Iff.rfl
theorem in_i8 (n : Int) : i8.In n ↔ -128 ≤ n ∧ n ≤ 127 := Iff.rfl
theorem in_i16 (n : Int) : i16.In n ↔ -32768 ≤ n ∧ n ≤ 32767 := Iff.rfl
theorem in_i32 (n : Int) : i32.In n ↔ -2147483648 ≤ n ∧ n ≤ 2147483647 := Iff.rfl
theorem in_i64 (n : Int) : i64.In n ↔ -9223372036854775808 ≤ n ∧ n ≤ 9223372036854775807 := Iff.rfl
theorem w_u8 (n : Int) : u8.wrap n = n % 256 := by simp [ITy.wrap]
theorem w_u16 (n : Int) : u16.wrap n = n % 65536 := by simp [ITy.wrap]
theorem w_u32 (n : Int) : u32.wrap n = n % 4294967296 := by simp [ITy.wrap]
theorem w_u64 (n : Int) : u64.wrap n = n % 18446744073709551616 := by simp [ITy.wrap]
theorem w_i8 (n : Int) : i8.wrap n = if n % 256 > 127 then n % 256 - 256 else n % 256 := by
  show (if (true = true ∧ n % 256 > 127) then _ else _) = _; simp
theorem w_i16 (n : Int) : i16.wrap n = if n % 65536 > 32767 then n % 65536 - 65536 else n % 65536 := by
  show (if (true = true ∧ n % 65536 > 32767) then _ else _) = _; simp
theorem w_i32 (n : Int) : i32.wrap n = if n % 4294967296 > 2147483647 then n % 4294967296 - 4294967296 else n % 4294967296 := by
  show (if (true = true ∧ n % 4294967296 > 2147483647) then _ else _) = _; simp
theorem w_i64 (n : Int) : i64.wrap n =
    if n % 18446744073709551616 > 9223372036854775807 then n % 18446744073709551616 - 18446744073709551616 else n % 18446744073709551616 := by
  show (if (true = true ∧ n % 18446744073709551616 > 9223372036854775807) then _ else _) = _; simp

variable (m : CompCert4Lean.Common.Memory.mem)
theorem i2l_s (n : Int) : cast_int_long .Signed (I n) = L (sg32 n) := by
  show Integers.Int64.repr _ = _; rw [repr64, sI]
theorem i2l_u (n : Int) : cast_int_long .Unsigned (I n) = L (n % 4294967296) := by
  show Integers.Int64.repr _ = _; rw [repr64, uI]
theorem sg32_id {n : Int} (h : -2147483648 ≤ n ∧ n ≤ 2147483647) : sg32 n = n := by unfold sg32; split <;> omega
theorem sg64_id {n : Int} (h : i64.In n) : sg64 n = n := by rw [in_i64] at h; unfold sg64; split <;> omega

theorem widen {t : ITy} (o : okI t = true) {n : Int} (h : t.In n) :
    sem_cast (encI t n) (cI t) (cL t.sg) m = some (.Vlong (L n)) := by
  rcases okI_cases o with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [in_u8] at h
    show some (val.Vlong (cast_int_long .Unsigned (I n))) = _; rw [i2l_u, Int.emod_eq_of_lt] <;> omega
  · rw [in_i8] at h
    show some (val.Vlong (cast_int_long .Signed (I n))) = _; rw [i2l_s, sg32_id]; omega
  · rw [in_u16] at h
    show some (val.Vlong (cast_int_long .Unsigned (I n))) = _; rw [i2l_u, Int.emod_eq_of_lt] <;> omega
  · rw [in_i16] at h
    show some (val.Vlong (cast_int_long .Signed (I n))) = _; rw [i2l_s, sg32_id]; omega
  · rw [in_u32] at h
    show some (val.Vlong (cast_int_long .Unsigned (I n))) = _; rw [i2l_u, Int.emod_eq_of_lt] <;> omega
  · rw [in_i32] at h
    show some (val.Vlong (cast_int_long .Signed (I n))) = _; rw [i2l_s, sg32_id]; omega
  · rfl
  · rfl
/-- narrowing wraps -/
theorem narrow {t : ITy} (o : okI t = true) (sg : Bool) (n : Int) :
    sem_cast (.Vlong (L n)) (cL sg) (cI t) m = some (encI t (t.wrap n)) := by
  have e : Integers.Int.repr (Integers.Int64.unsigned (L n)) = I n := by
    rw [repr32, uL]; exact I_eq (by omega)
  have g : ∀ sz si, some (val.Vint (cast_int_int sz si (Integers.Int.repr (Integers.Int64.unsigned (L n))))) =
      some (val.Vint (cast_int_int sz si (I n))) := fun _ _ => by rw [e]
  rcases okI_cases o with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases sg
  · refine (g .I8 .Unsigned).trans ?_; rw [w_u8]; exact congrArg (some ∘ val.Vint) (zext 8 (by decide) n)
  · refine (g .I8 .Unsigned).trans ?_; rw [w_u8]; exact congrArg (some ∘ val.Vint) (zext 8 (by decide) n)
  · refine (g .I8 .Signed).trans ?_; rw [w_i8]; refine congrArg (some ∘ val.Vint) ((sext8 n).trans (congrArg I ?_)); split <;> split <;> omega
  · refine (g .I8 .Signed).trans ?_; rw [w_i8]; refine congrArg (some ∘ val.Vint) ((sext8 n).trans (congrArg I ?_)); split <;> split <;> omega
  · refine (g .I16 .Unsigned).trans ?_; rw [w_u16]; exact congrArg (some ∘ val.Vint) (zext 16 (by decide) n)
  · refine (g .I16 .Unsigned).trans ?_; rw [w_u16]; exact congrArg (some ∘ val.Vint) (zext 16 (by decide) n)
  · refine (g .I16 .Signed).trans ?_; rw [w_i16]; refine congrArg (some ∘ val.Vint) ((sext16 n).trans (congrArg I ?_)); split <;> split <;> omega
  · refine (g .I16 .Signed).trans ?_; rw [w_i16]; refine congrArg (some ∘ val.Vint) ((sext16 n).trans (congrArg I ?_)); split <;> split <;> omega
  · refine (g .I32 .Unsigned).trans ?_; rw [w_u32]; exact congrArg (some ∘ val.Vint) (I_eq (by omega))
  · refine (g .I32 .Unsigned).trans ?_; rw [w_u32]; exact congrArg (some ∘ val.Vint) (I_eq (by omega))
  · refine (g .I32 .Signed).trans ?_; rw [w_i32]; exact congrArg (some ∘ val.Vint) (I_eq (by split <;> omega))
  · refine (g .I32 .Signed).trans ?_; rw [w_i32]; exact congrArg (some ∘ val.Vint) (I_eq (by split <;> omega))
  · rw [w_u64]; exact congrArg (some ∘ val.Vlong) (L_eq (by omega))
  · rw [w_u64]; exact congrArg (some ∘ val.Vlong) (L_eq (by omega))
  · rw [w_i64]; exact congrArg (some ∘ val.Vlong) (L_eq (by split <;> omega))
  · rw [w_i64]; exact congrArg (some ∘ val.Vlong) (L_eq (by split <;> omega))
/-- a value of the type is unchanged by a cast to its own type -/
theorem cast_id {t : ITy} (o : okI t = true) {n : Int} (h : t.In n) :
    sem_cast (encI t n) (cI t) (cI t) m = some (encI t n) := by
  rcases okI_cases o with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [in_u8] at h; refine congrArg (some ∘ val.Vint) ((zext 8 (by decide) n).trans (I_eq ?_)); show n % 256 % _ = _; omega
  · rw [in_i8] at h; refine congrArg (some ∘ val.Vint) ((sext8 n).trans (I_eq ?_)); split <;> omega
  · rw [in_u16] at h; refine congrArg (some ∘ val.Vint) ((zext 16 (by decide) n).trans (I_eq ?_)); show n % 65536 % _ = _; omega
  · rw [in_i16] at h; refine congrArg (some ∘ val.Vint) ((sext16 n).trans (I_eq ?_)); split <;> omega
  · rfl
  · rfl
  · rfl
  · rfl
theorem bi_u8 (b : Bool) : u8.In (bi b) := by cases b <;> decide
theorem castB (b : Bool) : sem_cast (.Vint (I (bi b))) cC cB m = some (.Vint (I (bi b))) :=
  cast_id m (t := u8) rfl (bi_u8 b)
theorem castBB (b : Bool) : sem_cast (.Vint (I (bi b))) cB cB m = some (.Vint (I (bi b))) :=
  cast_id m (t := u8) rfl (bi_u8 b)
theorem widenB (b : Bool) : sem_cast (.Vint (I (bi b))) cB (cL false) m = some (.Vlong (L (bi b))) :=
  widen m (t := u8) rfl (bi_u8 b)
theorem of_bool_bi (b : Bool) : Val.of_bool b = .Vint (I (bi b)) := by cases b <;> rfl
abbrev eq64 : Integers.int64 → Integers.int64 → Bool := Integers.Int64.eq
theorem eqI (a b : Int) : Integers.Int.eq (I a) (I b) = decide (a % 4294967296 = b % 4294967296) := by
  refine (eq_gen (I a) (I b)).trans (decide_eq_decide.2 ?_)
  rw [show Integers.WordCore.unsigned (I a) = Integers.Int.unsigned (I a) from rfl,
    show Integers.WordCore.unsigned (I b) = Integers.Int.unsigned (I b) from rfl, uI, uI]
theorem boolv (b : Bool) : bool_val (.Vint (I (bi b))) cB m = some b := by
  show some (!Integers.Int.eq (I (bi b)) (I 0)) = _; rw [eqI]; cases b <;> rfl
theorem boolvC (b : Bool) : bool_val (.Vint (I (bi b))) cC m = some b := by
  show some (!Integers.Int.eq (I (bi b)) (I 0)) = _; rw [eqI]; cases b <;> rfl

/-! ## Operators at 64 bits -/

/-- integers that a 64-bit word of this signedness can hold -/
def InL (sg : Bool) (n : Int) : Prop := (if sg then i64 else u64).In n
theorem InL_t : InL true n ↔ -9223372036854775808 ≤ n ∧ n ≤ 9223372036854775807 := in_i64 n
theorem InL_f : InL false n ↔ 0 ≤ n ∧ n ≤ 18446744073709551615 := in_u64 n
theorem InL_of {t : ITy} (o : okI t = true) {n : Int} (h : t.In n) : InL t.sg n := by
  rcases okI_cases o with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [in_u8, in_i8, in_u16, in_i16, in_u32, in_i32, in_u64, in_i64, InL_t, InL_f] at h ⊢ <;> omega

variable (ce : CompCert4Lean.Cfrontend.Ctypes.composite_env)
theorem op_add (sg : Bool) (a b : Int) :
    sem_binary_operation ce .Oadd (.Vlong (L a)) (cL sg) (.Vlong (L b)) (cL sg) m = some (.Vlong (L (a + b))) := by
  rw [← L_add]; cases sg <;> rfl
theorem op_sub (sg : Bool) (a b : Int) :
    sem_binary_operation ce .Osub (.Vlong (L a)) (cL sg) (.Vlong (L b)) (cL sg) m = some (.Vlong (L (a - b))) := by
  rw [← L_sub]; cases sg <;> rfl
theorem op_mul (sg : Bool) (a b : Int) :
    sem_binary_operation ce .Omul (.Vlong (L a)) (cL sg) (.Vlong (L b)) (cL sg) m = some (.Vlong (L (a * b))) := by
  rw [← L_mul]; cases sg <;> rfl

/-! ### Bitwise operators and shifts -/
theorem valL (n : Int) : (L n).val = (n % 18446744073709551616).toNat := by
  have := (unsigned_val (L n)).symm.trans (uL n); omega
theorem iofN (n : Nat) : intOfZ (ZArith.BinInt.Z.of_nat n) = n := iz _
theorem L_and (a b : Int) : Integers.Int64.and (L a) (L b) = L (((a % 18446744073709551616).toNat &&& (b % 18446744073709551616).toNat : Nat) : Int) := by
  show Integers.WordCore.repr 64 (ZArith.BinInt.Z.of_nat (Nat.land (L a).val (L b).val)) = _
  rw [reprC64, iofN, valL, valL]; rfl
theorem L_or (a b : Int) : Integers.Int64.or (L a) (L b) = L (((a % 18446744073709551616).toNat ||| (b % 18446744073709551616).toNat : Nat) : Int) := by
  show Integers.WordCore.repr 64 (ZArith.BinInt.Z.of_nat (Nat.lor (L a).val (L b).val)) = _
  rw [reprC64, iofN, valL, valL]; rfl
theorem L_xor (a b : Int) : Integers.Int64.xor (L a) (L b) = L (((a % 18446744073709551616).toNat ^^^ (b % 18446744073709551616).toNat : Nat) : Int) := by
  show Integers.WordCore.repr 64 (ZArith.BinInt.Z.of_nat (Nat.xor (L a).val (L b).val)) = _
  rw [reprC64, iofN, valL, valL]; rfl
theorem L_shl (a : Int) (k : Nat) (hk : k < 64) : Integers.Int64.shl (L a) (L k) = L (a * (2 ^ k : Nat)) := by
  show Integers.WordCore.repr 64 (ZArith.BinInt.Z.shiftl (Integers.Int64.unsigned (L a)) (Integers.Int64.unsigned (L k))) = _
  have e : (k : Int) % 18446744073709551616 = k := by omega
  rw [reprC64]; unfold ZArith.BinInt.Z.shiftl
  rw [uL, uL, e, if_pos (by omega), iz, Int.toNat_natCast]
  refine (congrArg (fun z => L (_ * z)) (Int.natCast_pow 2 k).symm).trans (L_eq ?_)
  rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
theorem L_shru (a : Int) (k : Nat) (hk : k < 64) : Integers.Int64.shru (L a) (L k) = L (a % 18446744073709551616 / (2 ^ k : Nat)) := by
  show Integers.WordCore.repr 64 (ZArith.BinInt.Z.shiftr (Integers.Int64.unsigned (L a)) (Integers.Int64.unsigned (L k))) = _
  have e : (k : Int) % 18446744073709551616 = k := by omega
  rw [reprC64]; unfold ZArith.BinInt.Z.shiftr
  rw [uL, uL, e, if_pos (by omega), iz, Int.toNat_natCast]
  exact congrArg (fun z => L (_ / z)) (Int.natCast_pow 2 k).symm
theorem L_shr (a : Int) (k : Nat) (hk : k < 64) : Integers.Int64.shr (L a) (L k) = L (sg64 a / (2 ^ k : Nat)) := by
  show Integers.WordCore.repr 64 (ZArith.BinInt.Z.shiftr (Integers.Int64.signed (L a)) (Integers.Int64.unsigned (L k))) = _
  have e : (k : Int) % 18446744073709551616 = k := by omega
  rw [reprC64]; unfold ZArith.BinInt.Z.shiftr
  rw [uL, sL, e, if_pos (by omega), iz, Int.toNat_natCast]
  exact congrArg (fun z => L (_ / z)) (Int.natCast_pow 2 k).symm
theorem ltuL (k : Nat) (hk : k < 64) : Integers.Int64.ltu (L k) Integers.Int64.iwordsize = true := by
  refine (ltu_gen (L k) Integers.Int64.iwordsize).trans (decide_eq_true ?_)
  rw [show Integers.WordCore.unsigned (L k) = Integers.Int64.unsigned (L k) from rfl, uL,
    show intOfZ (Integers.WordCore.unsigned Integers.Int64.iwordsize) = (64 : Int) from u_repr 64 64]
  omega
theorem op_and (sg : Bool) (a b : Int) : sem_binary_operation ce .Oand (.Vlong (L a)) (cL sg) (.Vlong (L b)) (cL sg) m =
    some (.Vlong (L (((a % 18446744073709551616).toNat &&& (b % 18446744073709551616).toNat : Nat) : Int))) := by
  rw [← L_and]; cases sg <;> rfl
theorem op_or (sg : Bool) (a b : Int) : sem_binary_operation ce .Oor (.Vlong (L a)) (cL sg) (.Vlong (L b)) (cL sg) m =
    some (.Vlong (L (((a % 18446744073709551616).toNat ||| (b % 18446744073709551616).toNat : Nat) : Int))) := by
  rw [← L_or]; cases sg <;> rfl
theorem op_xor (sg : Bool) (a b : Int) : sem_binary_operation ce .Oxor (.Vlong (L a)) (cL sg) (.Vlong (L b)) (cL sg) m =
    some (.Vlong (L (((a % 18446744073709551616).toNat ^^^ (b % 18446744073709551616).toNat : Nat) : Int))) := by
  rw [← L_xor]; cases sg <;> rfl
theorem op_shl (sg sg2 : Bool) (a : Int) (k : Nat) (hk : k < 64) :
    sem_binary_operation ce .Oshl (.Vlong (L a)) (cL sg) (.Vlong (L k)) (cL sg2) m = some (.Vlong (L (a * (2 ^ k : Nat)))) := by
  rw [← L_shl a k hk]
  have : sem_binary_operation ce .Oshl (.Vlong (L a)) (cL sg) (.Vlong (L k)) (cL sg2) m =
      if Integers.Int64.ltu (L k) Integers.Int64.iwordsize then some (.Vlong (Integers.Int64.shl (L a) (L k))) else none := by
    cases sg <;> cases sg2 <;> rfl
  rw [this, ltuL k hk]; rfl
theorem op_shr (sg sg2 : Bool) {a : Int} (ha : InL sg a) (k : Nat) (hk : k < 64) :
    sem_binary_operation ce .Oshr (.Vlong (L a)) (cL sg) (.Vlong (L k)) (cL sg2) m = some (.Vlong (L (a / (2 ^ k : Nat)))) := by
  have : sem_binary_operation ce .Oshr (.Vlong (L a)) (cL sg) (.Vlong (L k)) (cL sg2) m =
      if Integers.Int64.ltu (L k) Integers.Int64.iwordsize then
        some (.Vlong (if sg then Integers.Int64.shr (L a) (L k) else Integers.Int64.shru (L a) (L k))) else none := by
    cases sg <;> cases sg2 <;> rfl
  rw [this, ltuL k hk, if_pos rfl]
  cases sg with
  | true => rw [if_pos rfl, L_shr a k hk, sg64_id ha]
  | false =>
    rw [InL_f] at ha
    rw [if_neg (by decide), L_shru a k hk, Int.emod_eq_of_lt ha.1 (by omega)]
theorem eqL (a b : Int) : eq64 (L a) (L b) = decide (a % 18446744073709551616 = b % 18446744073709551616) := by
  refine (eq_gen (L a) (L b)).trans (decide_eq_decide.2 ?_)
  rw [show Integers.WordCore.unsigned (L a) = Integers.Int64.unsigned (L a) from rfl,
    show Integers.WordCore.unsigned (L b) = Integers.Int64.unsigned (L b) from rfl, uL, uL]
theorem op_div (sg : Bool) {a b : Int} (ha : InL sg a) (hb : InL sg b) (n0 : b ≠ 0) (r : InL sg (a.tdiv b)) :
    sem_binary_operation ce .Odiv (.Vlong (L a)) (cL sg) (.Vlong (L b)) (cL sg) m = some (.Vlong (L (a.tdiv b))) := by
  cases sg
  · rw [InL_f] at ha hb
    have e : eq64 (L b) (L 0) = false := by rw [eqL]; exact decide_eq_false (by omega)
    show (if eq64 (L b) (L 0) then none else some (val.Vlong (Integers.Int64.divu (L a) (L b)))) = _
    rw [e, L_divu, Int.emod_eq_of_lt ha.1 (by omega), Int.emod_eq_of_lt hb.1 (by omega), Int.tdiv_eq_ediv_of_nonneg ha.1]; rfl
  · have ha' := ha; have hb' := hb; rw [InL_t] at ha' hb' r
    have e : eq64 (L b) (L 0) = false := by rw [eqL]; exact decide_eq_false (by omega)
    have e2 : (eq64 (L a) (L (-9223372036854775808)) && eq64 (L b) (L (-1))) = false := by
      rw [eqL, eqL, Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]
      by_cases h : a = -9223372036854775808 ∧ b = -1
      · obtain ⟨rfl, rfl⟩ := h; exact absurd r (by decide)
      · omega
    show (if (eq64 (L b) (L 0) || (eq64 (L a) (L (-9223372036854775808)) && eq64 (L b) (L (-1)))) then none
      else some (val.Vlong (Integers.Int64.divs (L a) (L b)))) = _
    rw [e, e2, L_divs, sg64_id ha, sg64_id hb]; rfl
theorem op_mod (sg : Bool) {a b : Int} (ha : InL sg a) (hb : InL sg b) (n0 : b ≠ 0) (r : InL sg (a.tdiv b)) :
    sem_binary_operation ce .Omod (.Vlong (L a)) (cL sg) (.Vlong (L b)) (cL sg) m = some (.Vlong (L (a.tmod b))) := by
  cases sg
  · rw [InL_f] at ha hb
    have e : eq64 (L b) (L 0) = false := by rw [eqL]; exact decide_eq_false (by omega)
    show (if eq64 (L b) (L 0) then none else some (val.Vlong (Integers.Int64.modu (L a) (L b)))) = _
    rw [e, L_modu, Int.emod_eq_of_lt ha.1 (by omega), Int.emod_eq_of_lt hb.1 (by omega), Int.tmod_eq_emod_of_nonneg ha.1]; rfl
  · have ha' := ha; have hb' := hb; rw [InL_t] at ha' hb' r
    have e : eq64 (L b) (L 0) = false := by rw [eqL]; exact decide_eq_false (by omega)
    have e2 : (eq64 (L a) (L (-9223372036854775808)) && eq64 (L b) (L (-1))) = false := by
      rw [eqL, eqL, Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]
      by_cases h : a = -9223372036854775808 ∧ b = -1
      · obtain ⟨rfl, rfl⟩ := h; exact absurd r (by decide)
      · omega
    show (if (eq64 (L b) (L 0) || (eq64 (L a) (L (-9223372036854775808)) && eq64 (L b) (L (-1)))) then none
      else some (val.Vlong (Integers.Int64.mods (L a) (L b)))) = _
    rw [e, e2, L_mods, sg64_id ha, sg64_id hb]; rfl

/-! ## Comparisons -/
def cmpZ : Integers.comparison → Int → Int → Bool
  | .Ceq, a, b => a = b | .Cne, a, b => a ≠ b | .Clt, a, b => a < b | .Cle, a, b => a ≤ b
  | .Cgt, a, b => a > b | .Cge, a, b => a ≥ b
theorem notlt (a b : Int) : (!decide (b < a)) = decide (a ≤ b) := by
  rw [← decide_not]; exact decide_eq_decide.2 Int.not_lt
theorem cmp_sL (c) {a b : Int} (ha : InL true a) (hb : InL true b) : Integers.Int64.cmp c (L a) (L b) = cmpZ c a b := by
  have s := sg64_id (n := a) ha; have t := sg64_id (n := b) hb
  have e : Integers.WordCore.eq (L a) (L b) = decide (a = b) := by
    refine (eqL a b).trans (decide_eq_decide.2 ?_); rw [InL_t] at ha hb; omega
  have l : ∀ x y, Integers.WordCore.lt (L x) (L y) = decide (sg64 x < sg64 y) := fun x y => by
    rw [lt_gen, show Integers.WordCore.signed (L x) = Integers.Int64.signed (L x) from rfl,
      show Integers.WordCore.signed (L y) = Integers.Int64.signed (L y) from rfl, sL, sL]
  cases c
  · exact e
  · show (!Integers.WordCore.eq (L a) (L b)) = _; rw [e]; simp [cmpZ]
  · exact (l a b).trans (by rw [s, t]; rfl)
  · show (!Integers.WordCore.lt (L b) (L a)) = _; rw [l, s, t]; exact notlt _ _
  · exact (l b a).trans (by rw [s, t]; rfl)
  · show (!Integers.WordCore.lt (L a) (L b)) = _; rw [l, s, t]; exact notlt _ _
theorem cmp_uL (c) {a b : Int} (ha : InL false a) (hb : InL false b) : Integers.Int64.cmpu c (L a) (L b) = cmpZ c a b := by
  rw [InL_f] at ha hb
  have s : a % 18446744073709551616 = a := by omega
  have t : b % 18446744073709551616 = b := by omega
  have e : Integers.WordCore.eq (L a) (L b) = decide (a = b) := by
    refine (eqL a b).trans ?_; rw [s, t]
  have l : ∀ x y, Integers.WordCore.ltu (L x) (L y) = decide (x % 18446744073709551616 < y % 18446744073709551616) := fun x y => by
    rw [ltu_gen, show Integers.WordCore.unsigned (L x) = Integers.Int64.unsigned (L x) from rfl,
      show Integers.WordCore.unsigned (L y) = Integers.Int64.unsigned (L y) from rfl, uL, uL]
  cases c
  · exact e
  · show (!Integers.WordCore.eq (L a) (L b)) = _; rw [e]; simp [cmpZ]
  · exact (l a b).trans (by rw [s, t]; rfl)
  · show (!Integers.WordCore.ltu (L b) (L a)) = _; rw [l, s, t]; exact notlt _ _
  · exact (l b a).trans (by rw [s, t]; rfl)
  · show (!Integers.WordCore.ltu (L a) (L b)) = _; rw [l, s, t]; exact notlt _ _
/-- comparison operators of C and the comparisons they stand for -/
def cop : Integers.comparison → binary_operation
  | .Ceq => .Oeq | .Cne => .One | .Clt => .Olt | .Cle => .Ole | .Cgt => .Ogt | .Cge => .Oge
theorem op_cmp (sg : Bool) (c : Integers.comparison) {a b : Int} (ha : InL sg a) (hb : InL sg b) :
    sem_binary_operation ce (cop c) (.Vlong (L a)) (cL sg) (.Vlong (L b)) (cL sg) m = some (.Vint (I (bi (cmpZ c a b)))) := by
  rw [← of_bool_bi]
  cases sg
  · rw [← cmp_uL c ha hb]; cases c <;> rfl
  · rw [← cmp_sL c ha hb]; cases c <;> rfl
/-- comparing the results of two comparisons -/
theorem op_neB (a b : Bool) :
    sem_binary_operation ce .One (.Vint (I (bi a))) cC (.Vint (I (bi b))) cC m = some (.Vint (I (bi (a != b)))) := by
  show some (Val.of_bool (!Integers.Int.eq (I (bi a)) (I (bi b)))) = _
  rw [eqI, of_bool_bi]; cases a <;> cases b <;> rfl
/-- adding a comparison result to an unsigned word -/
theorem op_addB (a : Int) (b : Bool) :
    sem_binary_operation ce .Oadd (.Vlong (L a)) (cL false) (.Vint (I (bi b))) cC m = some (.Vlong (L (a + bi b))) := by
  rw [← L_add]
  have e : cast_int_long .Signed (I (bi b)) = L (bi b) := by rw [i2l_s, sg32_id]; cases b <;> decide
  rw [← e]; rfl

/-! ## Overflow flags -/
theorem wrap_In {t : ITy} (o : okI t = true) (n : Int) : t.In (t.wrap n) := by
  rcases okI_cases o with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [w_u8, w_i8, w_u16, w_i16, w_u32, w_i32, w_u64, w_i64, in_u8, in_i8, in_u16, in_i16, in_u32, in_i32, in_u64, in_i64] <;>
    (try split) <;> omega

/-! ### Bit operations of `t`, computed in 64 bits -/
theorem wrap_congr {t : ITy} {n k : Int} (h : n % (2 ^ t.bits : Nat) = k % (2 ^ t.bits : Nat)) : t.wrap n = t.wrap k := by
  unfold ITy.wrap; rw [h]
theorem pat_64 {t : ITy} (o : okI t = true) (x : Int) : (x % 18446744073709551616).toNat % 2 ^ t.bits = t.pat x := by
  rcases okI_cases o with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> unfold ITy.pat <;> dsimp only <;> omega
theorem pat_lt (t : ITy) (x : Int) : t.pat x < 2 ^ t.bits := by
  unfold ITy.pat
  have := Int.emod_lt_of_pos x (Int.natCast_pos.2 (Nat.two_pow_pos t.bits))
  have := Int.emod_nonneg x (Int.ne_of_gt (Int.natCast_pos.2 (Nat.two_pow_pos t.bits)))
  omega
theorem wrap_bits {t : ITy} (o : okI t = true) (f : Nat → Nat → Nat) (hf : ∀ a b k, f a b % 2 ^ k = f (a % 2 ^ k) (b % 2 ^ k)) (x y : Int) :
    t.wrap ((f (x % 18446744073709551616).toNat (y % 18446744073709551616).toNat : Nat) : Int) = t.wrap ((f (t.pat x) (t.pat y) : Nat) : Int) := by
  refine wrap_congr ?_
  rw [← Int.natCast_emod, ← Int.natCast_emod, hf, pat_64 o, pat_64 o, hf (t.pat x), Nat.mod_eq_of_lt (pat_lt t x), Nat.mod_eq_of_lt (pat_lt t y)]
/-- the shift amount, computed with a mask -/
theorem amt_64 {t : ITy} (o : okI t = true) (y : Int) :
    ((y % 18446744073709551616).toNat &&& (((t.bits : Int) - 1) % 18446744073709551616).toNat) = t.amt y ∧ t.amt y < 64 := by
  have key : ∀ k : Nat, ∀ b : Nat, b = 2 ^ k → k ≤ 6 → ((y % 18446744073709551616).toNat &&& (((b : Int) - 1) % 18446744073709551616).toNat) =
      (y % (b : Int)).toNat ∧ (y % (b : Int)).toNat < 64 := by
    rintro k _ rfl hk
    have p := Nat.two_pow_pos k
    have q : 2 ^ k ≤ 2 ^ 6 := Nat.pow_le_pow_right (by decide) hk
    have d : ((2 ^ k : Nat) : Int) ∣ 18446744073709551616 := ⟨(2 ^ (64 - k) : Nat), by
      rw [← Int.natCast_mul, ← Nat.pow_add, show k + (64 - k) = 64 by omega]; rfl⟩
    have e : ((((2 ^ k : Nat) : Int) - 1) % 18446744073709551616).toNat = 2 ^ k - 1 := by omega
    have a := Int.emod_lt_of_pos y (Int.natCast_pos.2 p)
    have b := Int.emod_nonneg y (Int.ne_of_gt (Int.natCast_pos.2 p))
    refine ⟨?_, by omega⟩
    rw [e, Nat.and_two_pow_sub_one_eq_mod]
    apply Int.ofNat_inj.1
    rw [Int.natCast_emod, Int.toNat_of_nonneg (by omega), Int.emod_emod_of_dvd _ d, Int.toNat_of_nonneg b]
  rcases okI_cases o with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact key 3 8 rfl (by decide)
  · exact key 3 8 rfl (by decide)
  · exact key 4 16 rfl (by decide)
  · exact key 4 16 rfl (by decide)
  · exact key 5 32 rfl (by decide)
  · exact key 5 32 rfl (by decide)
  · exact key 6 64 rfl (by decide)
  · exact key 6 64 rfl (by decide)
/-- shifting right moves a number towards zero, or -1 -/
theorem shr_In {t : ITy} (o : okI t = true) {x : Int} (h : t.In x) (k : Nat) : t.In (x / (2 ^ k : Nat)) := by
  have p : (0 : Int) < (2 ^ k : Nat) := Int.natCast_pos.2 (Nat.two_pow_pos k)
  have a : 0 ≤ x → 0 ≤ x / (2 ^ k : Nat) ∧ x / (2 ^ k : Nat) ≤ x := fun h => ⟨Int.ediv_nonneg h (by omega), Int.ediv_le_self _ h⟩
  have b : x < 0 → x / (2 ^ k : Nat) < 0 ∧ x ≤ x / (2 ^ k : Nat) := fun h => ⟨Int.ediv_neg_of_neg_of_pos h p, by
    refine (Int.le_ediv_iff_mul_le p).2 ?_
    have := Int.mul_le_mul_of_nonpos_left (a := x) (by omega) (show (1 : Int) ≤ (2 ^ k : Nat) by omega)
    omega⟩
  generalize x / ((2 ^ k : Nat) : Int) = q at a b
  rcases okI_cases o with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [in_u8, in_i8, in_u16, in_i16, in_u32, in_i32, in_u64, in_i64] at h ⊢ <;> omega

/-! ### Array elements -/
/-- the offset of element `i` of an array at offset `o` -/
def eofs (T : Ty) (o : Integers.ptrofs) (i : Nat) : Integers.ptrofs :=
  Integers.Ptrofs.add o (Integers.Ptrofs.repr (zOfInt (esz T * i)))
theorem sizeof_ok {T : Ty} (h : scal T = true) : CompCert4Lean.Cfrontend.Ctypes.sizeof ce (cT T) = zOfInt (esz T) := by
  cases T with
  | int t => rcases okI_cases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  | bool => rfl
  | ptr T => rfl
  | _ => cases h
theorem op_elem {T : Ty} (h : scal T = true) (b) (o : Integers.ptrofs) (i : Nat) :
    sem_binary_operation ce .Oadd (.Vptr b o) (.Tpointer (cT T) noattr) (.Vlong (L i)) (cL false) m = some (.Vptr b (eofs T o i)) := by
  have : sem_binary_operation ce .Oadd (.Vptr b o) (.Tpointer (cT T) noattr) (.Vlong (L i)) (cL false) m =
      some (.Vptr b (Integers.Ptrofs.add o (Integers.Ptrofs.mul (Integers.Ptrofs.repr (CompCert4Lean.Cfrontend.Ctypes.sizeof ce (cT T))) (Integers.Ptrofs.of_int64 (L i))))) := by
    cases T <;> first | rfl | cases h
  rw [this, sizeof_ok ce h]
  refine congrArg (fun z => some (val.Vptr b (Integers.Ptrofs.add o z))) ?_
  show Integers.WordCore.repr 64 (ZArith.BinInt.Z.mul (Integers.WordCore.unsigned (Integers.WordCore.repr 64 (zOfInt (esz T))))
    (Integers.WordCore.unsigned (Integers.WordCore.repr 64 (Integers.Int64.unsigned (L i))))) = Integers.WordCore.repr 64 (zOfInt (esz T * i))
  refine word_ext ?_
  rw [show ∀ z, Integers.WordCore.repr 64 z = Integers.WordCore.repr 64 (zOfInt (intOfZ z)) from fun z => by rw [zOfInt_intOfZ]]
  rw [u_repr, zmul, u_repr, show Integers.WordCore.repr 64 (Integers.Int64.unsigned (L i)) = Integers.WordCore.repr 64 (zOfInt (intOfZ (Integers.Int64.unsigned (L i)))) from by rw [zOfInt_intOfZ],
    u_repr, uL, u_repr, Int.emod_emod_of_dvd _ (by decide), ← Int.mul_emod]
/-- offsets in bytes add up -/
theorem eofs_add {T T' : Ty} (o : Integers.ptrofs) {i j k : Nat} (h : esz .bool * i + esz T * j = esz T' * k) :
    eofs T (eofs .bool o i) j = eofs T' o k := by
  refine word_ext ?_
  show intOfZ (Integers.WordCore.unsigned (Integers.WordCore.repr 64 (ZArith.BinInt.Z.add (Integers.WordCore.unsigned
      (Integers.WordCore.repr 64 (ZArith.BinInt.Z.add (Integers.WordCore.unsigned o) (Integers.WordCore.unsigned (Integers.WordCore.repr 64 (zOfInt (esz .bool * i)))))))
      (Integers.WordCore.unsigned (Integers.WordCore.repr 64 (zOfInt (esz T * j)))))))
    = intOfZ (Integers.WordCore.unsigned (Integers.WordCore.repr 64 (ZArith.BinInt.Z.add (Integers.WordCore.unsigned o) (Integers.WordCore.unsigned (Integers.WordCore.repr 64 (zOfInt (esz T' * k)))))))
  rw [← zOfInt_intOfZ (ZArith.BinInt.Z.add _ _), ← zOfInt_intOfZ (ZArith.BinInt.Z.add (Integers.WordCore.unsigned o) (Integers.WordCore.unsigned (Integers.WordCore.repr 64 (zOfInt (esz .bool * i))))),
    ← zOfInt_intOfZ (ZArith.BinInt.Z.add (Integers.WordCore.unsigned o) (Integers.WordCore.unsigned (Integers.WordCore.repr 64 (zOfInt (esz T' * k)))))]
  simp only [u_repr, zadd]
  have h : (esz .bool : Int) * i + esz T * j = esz T' * k := by exact_mod_cast h
  rw [← h]; omega
theorem bne_dec {p q r : Prop} [Decidable p] [Decidable q] [Decidable r] (h : r ↔ ¬ (p ↔ q)) :
    (decide p != decide q) = decide r := by
  by_cases hp : p <;> by_cases hq : q <;> simp_all
theorem flag_add {t : ITy} (o : okI t = true) {a b : Int} (ha : t.In a) (hb : t.In b) :
    (decide (b < 0) != decide (t.wrap (a + b) < a)) = decide (¬ t.In (a + b)) := by
  apply bne_dec
  rcases okI_cases o with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [w_u8, w_i8, w_u16, w_i16, w_u32, w_i32, w_u64, w_i64, in_u8, in_i8, in_u16, in_i16, in_u32, in_i32, in_u64, in_i64] at ha hb ⊢ <;>
    (try split) <;> omega
theorem flag_sub {t : ITy} (o : okI t = true) {a b : Int} (ha : t.In a) (hb : t.In b) :
    (decide (b > 0) != decide (t.wrap (a - b) < a)) = decide (¬ t.In (a - b)) := by
  apply bne_dec
  rcases okI_cases o with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [w_u8, w_i8, w_u16, w_i16, w_u32, w_i32, w_u64, w_i64, in_u8, in_i8, in_u16, in_i16, in_u32, in_i32, in_u64, in_i64] at ha hb ⊢ <;>
    (try split) <;> omega
theorem mul_bd {a b M : Int} (ha : -M ≤ a ∧ a ≤ M) (hb : -M ≤ b ∧ b ≤ M) : -(M * M) ≤ a * b ∧ a * b ≤ M * M := by
  have h : (a * b).natAbs ≤ (M * M).natAbs := by
    rw [Int.natAbs_mul, Int.natAbs_mul]; exact Nat.mul_le_mul (by omega) (by omega)
  have : 0 ≤ M * M := Int.mul_nonneg (by omega) (by omega)
  omega
theorem mul_bd0 {a b M : Int} (ha : 0 ≤ a ∧ a ≤ M) (hb : 0 ≤ b ∧ b ≤ M) : 0 ≤ a * b ∧ a * b ≤ M * M :=
  ⟨Int.mul_nonneg ha.1 hb.1, Int.mul_le_mul ha.2 hb.2 hb.1 (by omega)⟩
/-- up to 32 bits the product is exact at 64 bits -/
theorem mul_InL {t : ITy} (o : okI t = true) (s : t.bits ≤ 32) {a b : Int} (ha : t.In a) (hb : t.In b) : InL t.sg (a * b) := by
  rcases okI_cases o with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [in_u8, in_i8, in_u16, in_i16, in_u32, in_i32, in_u64, in_i64, InL_t, InL_f] at ha hb ⊢
  · have := mul_bd0 (M := 255) ha hb; omega
  · have := mul_bd (M := 128) (by omega) (by omega) (a := a) (b := b); omega
  · have := mul_bd0 (M := 65535) ha hb; omega
  · have := mul_bd (M := 32768) (by omega) (by omega) (a := a) (b := b); omega
  · have := mul_bd0 (M := 4294967295) ha hb; omega
  · have := mul_bd (M := 2147483648) (by omega) (by omega) (a := a) (b := b); omega
  · exact absurd s (by decide)
  · exact absurd s (by decide)
theorem flag_mul {t : ITy} (o : okI t = true) {n : Int} :
    decide (t.wrap n ≠ n) = decide (¬ t.In n) := by
  refine decide_eq_decide.2 ?_
  rcases okI_cases o with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [w_u8, w_i8, w_u16, w_i16, w_u32, w_i32, w_u64, w_i64, in_u8, in_i8, in_u16, in_i16, in_u32, in_i32, in_u64, in_i64] <;>
    (try split) <;> omega
theorem flag_mul64 {a b : Int} (ha : u64.In a) (hb : u64.In b) :
    decide (a > (2 ^ 64 - 1) / (b + bi (decide (b = 0)))) = decide (¬ u64.In (a * b)) := by
  refine decide_eq_decide.2 ?_
  rw [in_u64] at ha hb ⊢
  by_cases h : b = 0
  · subst h; simp [bi]; omega
  · rw [show bi (decide (b = 0)) = 0 by simp [bi, h], Int.add_zero]
    have p : 0 < b := by omega
    have n := Int.mul_nonneg ha.1 hb.1
    have e : a ≤ (2 ^ 64 - 1) / b ↔ a * b ≤ 2 ^ 64 - 1 := Int.le_ediv_iff_mul_le p
    omega
end MIR.Cl
