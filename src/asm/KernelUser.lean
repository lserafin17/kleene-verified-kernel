-- SPDX-License-Identifier: LicenseRef-INRIA-CompCert
/-
  The machine code of `user`, `putc`, `getc` and `rest` does what `KOut` in `KernelCpu.lean` says of these functions.

  Two models of the processor meet here.  `Machine.lean` has compiled code: registers of 64 bits and one memory of bytes.  `Entry.lean`, `UserCode.lean` and `Port.lean` have the kernel's own machine code: numbers in the registers, and memory in parts, the kernel's structure and the stacks as words.
  `View` says that a state of the one shows what a state of the other shows.  `user_code`: whenever `user` returns, after any history of the running system, the two states of compiled code's processor that show the call and the return are one step of `KOut`, in a world `U` that is `Lawful`, the same for all calls so far;
  and it returns to the address that `call` has pushed.  `putc_code` and `getc_code` say that of the other two.

  What is assumed (`Rest`), because the models of the machine code have no word for it: that bytes which are in none of their parts stay as they are, and those between the 96 bytes that `user` may use and the lower end of the stack.
  This file depends on code under INRIA's non-commercial license (see ../README.md).
-/
import KernelCpu
import UserWorld
import Port
open MIR.Cl MIR.Cl.KernelMain MIR.Calls.Paging MIR.Calls.Paging.Process
open CompCert4Lean CompCert4Lean.Common CompCert4Lean.Common.AST CompCert4Lean.Common.Events
open CompCert4Lean.Lib.Integers
open CompCert4Lean.Foundation.Numbers.Rocq.Coq (Z zOfInt intOfZ)
open Machine Lower OutsideNums
open Trap.Entry (Cpu)
open Trap.Entry.UserCode (ULay Kept Round Hist)
set_option maxRecDepth 100000
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace KernelRuns
/-! ## Bytes of words -/
section
variable {mm mm' : Word → BitVec 8} {a x : Word} {v : Nat → int64}
/-- after words have been written: a byte that is in one of them, and one that isn't -/
theorem wrs_in : ∀ {n i j : Nat}, a.toNat + 8 * n < 2 ^ 64 → i < n → j < 8 → wrs mm a v n (a + W (8 * i) + W j) = byte (bl (v i)) j
  | n + 1, i, j, h, hi, hj => by
    have e : ∀ k l : Nat, k ≤ n → l < 8 → (a + W (8 * k) + W l).toNat = a.toNat + 8 * k + l := fun k l h1 h2 => by
      rw [BitVec.toNat_add, BitVec.toNat_add, W_nat (by omega), W_nat (by omega)]; omega
    have e0 : (a + W (8 * n)).toNat = a.toNat + 8 * n := by have := e n 0 (Nat.le_refl _) (by decide); rwa [show W 0 = 0#64 from rfl, BitVec.add_zero, Nat.add_zero] at this
    have ex := e i j (by omega) hj
    unfold wrs wrN
    by_cases q : i = n
    · subst q
      have : (a + W (8 * i) + W j - (a + W (8 * i))).toNat = j := by rw [BitVec.toNat_sub, ex, e0]; omega
      rw [this, if_pos hj]; rfl
    · rw [if_neg (by rw [BitVec.toNat_sub, ex, e0]; omega)]
      exact wrs_in (by omega) (by omega) hj
theorem wrs_out : ∀ {n : Nat}, a.toNat + 8 * n < 2 ^ 64 → (x.toNat < a.toNat ∨ a.toNat + 8 * n ≤ x.toNat) → wrs mm a v n x = mm x
  | 0, _, _ => rfl
  | n + 1, h, o => by
    have e0 : (a + W (8 * n)).toNat = a.toNat + 8 * n := by rw [BitVec.toNat_add, W_nat (by omega)]; omega
    unfold wrs wrN
    rw [if_neg (by rw [BitVec.toNat_sub, e0]; omega)]
    exact wrs_out (by omega) (by omega)
/-- memory that has these words, and otherwise is as it was -/
theorem wrs_is {n : Nat} (h : a.toNat + 8 * n < 2 ^ 64) (g : ∀ i, i < n → rd8 mm' (a + W (8 * i)) = bl (v i)) (o : (x.toNat < a.toNat ∨ a.toNat + 8 * n ≤ x.toNat) → mm' x = mm x) : mm' x = wrs mm a v n x := by
  by_cases q : a.toNat ≤ x.toNat ∧ x.toNat < a.toNat + 8 * n
  · obtain ⟨i, j, hj, e⟩ : ∃ i j, j < 8 ∧ x.toNat = a.toNat + 8 * i + j := ⟨(x.toNat - a.toNat) / 8, (x.toNat - a.toNat) % 8, by omega, by omega⟩
    have ex : x = a + W (8 * i) + W j := BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_add, BitVec.toNat_add, W_nat (by omega), W_nat (by omega)]; omega)
    rw [ex, wrs_in h (by omega) hj]
    have r := rd_byte mm' 8 (a + W (8 * i)) j hj
    rw [rd8_nat, g i (by omega)] at r
    apply BitVec.eq_of_toNat_eq
    rw [← r]; unfold Lower.byte; rw [BitVec.toNat_ofNat]
  · exact (o (by omega)).trans (wrs_out h (by omega)).symm
end

/-! ## Two models of one processor -/
/-- **The same state in both models**: all registers; the words of the kernel's structure, which is at `a`; and the words of the caller's stack from `q0` to `hi` -/
structure View (a : Word) (q0 hi : Nat) (s : Machine.St) (c : Cpu) : Prop where
  regs : ∀ r : Reg, (s.g r).toNat = c.g r.val
  structure_ : ∀ i, i < words → (rd8 s.mem (a + W (8 * i))).toNat = num c.h i
  stack : ∀ q, q0 ≤ q → q + 8 ≤ hi → (rd8 s.mem (W q)).toNat = c.stk q
/-- **All other bytes stay**: those that are neither in the structure nor `user`'s own, nor among the `e` bytes of the stack that it may use -/
def Rest (own : Word → Bool) (e : Nat) (a : Word) (n : Nat) (s s' : Machine.St) : Prop :=
  ∀ x : Word, own x = false → (x.toNat < a.toNat ∨ a.toNat + 8 * n ≤ x.toNat) → (x.toNat + e < (s.g rsp).toNat + 8 ∨ (s.g rsp).toNat + 8 ≤ x.toNat) → s'.mem x = s.mem x
theorem w64_L (x : Word) : w64 x = L x.toNat := rfl
theorem bl_L {x : Word} {n : Nat} (h : x.toNat = n) : x = bl (L n) := by subst h; exact (PlainCalls.bl_num x).symm
section
variable {own : Word → Bool} {U : World} {s s' : Machine.St} {c0 c1 : Cpu} {u : ULay}
theorem regs_eq {a q0 hi} (V0 : View a q0 hi s c0) (V1 : View a q0 hi s' c1) {r : Reg} (h : c1.g r.val = c0.g r.val) : s'.g r = s.g r := BitVec.eq_of_toNat_eq (by rw [V1.regs, V0.regs, h])
/-- **One call of `user`.**  `c0` and `c1` are the states of the machine code when it is called and when it has returned, `s` and `s'` what compiled code's processor shows then.  If the caller finds what it relies on (`Kept`), and the world `U` says what has happened to the words, then that is a step of `KOut`, and it goes on at the address that `call` has pushed -/
theorem user_step (K : Kept u 0 c0 c1) (V0 : View (s.g 5) (c0.g 7) u.hi s c0) (V1 : View (s.g 5) (c0.g 7) u.hi s' c1) (hi : c0.g 7 + 8 ≤ u.hi) (fit : (s.g 5).toNat + 8 * words < 2 ^ 64) (R : Rest own 96 (s.g 5) words s s') {k : int64}
    (does : U (wordsOf words (wd c0.h)) (L (c0.g 4)) (.EVlong k) = (wd c1.h, L (c1.g 0))) :
    KOut own U (.EF_external userName userSg) s [handover userName words (got s.mem (s.g 5)) (w64 (s.g 4)) (.EVlong k)] s' ∧ (rd8 s.mem (s.g rsp)).toNat = c1.ip := by
  have e5 : ∀ i, i < words → got s.mem (s.g 5) i = wd c0.h i := fun i l => by show L _ = L _; rw [V0.structure_ i l]
  have e4 : w64 (s.g 4) = L (c0.g 4) := by rw [w64_L]; exact congrArg (fun n : Nat => L n) (V0.regs 4)
  have ew : wordsOf words (got s.mem (s.g 5)) = wordsOf words (wd c0.h) := wordsOf_congr e5
  constructor
  · refine .user ⟨BitVec.eq_of_toNat_eq ?_, fun r m => regs_eq V0 V1 (K.regs r.val ?_), fun x ox st => ?_⟩ ?_
    · have h1 := V1.regs 7; have h0 := V0.regs 7
      have := (s'.g 7).isLt
      have K7 := K.sp
      rw [BitVec.toNat_add, show (8 : Word).toNat = 8 from rfl]
      show (s'.g 7).toNat = ((s.g 7).toNat + 8) % 2 ^ 64
      have h1 : (s'.g 7).toNat = c1.g 7 := h1
      have h0 : (s.g 7).toNat = c0.g 7 := h0
      omega
    · revert m; revert r; decide
    · rw [ew, e4, does]
      refine wrs_is fit (fun i l => ?_) fun o => R x ox o st
      exact bl_L (V1.structure_ i l)
    · rw [ew, e4, does]; exact bl_L (V1.regs 0)
  · have h := V0.stack (c0.g 7) (Nat.le_refl _) hi
    rw [show W (c0.g 7) = s.g rsp from BitVec.eq_of_toNat_eq (by rw [W_nat (by have := V0.regs 7; have := (s.g 7).isLt; have h : (s.g 7).toNat = c0.g 7 := V0.regs 7; omega)]; exact (V0.regs 7).symm)] at h
    exact h.trans K.ip.symm
/-- **The machine code of `user`, after any history of the running system** (`Hist`: programs do whatever the processor lets them do).  There is one lawful world for all calls so far, and whenever `user` returns, what compiled code's processor shows of the call and the return is a step of `KOut` in this world -/
theorem user_code {X : X86.PMem} {img : Nat → Nat} {pc : Nat} {m0 : Trap.Mach} {l : List Round} {o : List Trap.Io} (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (H : Hist u 0 X (Trap.image 0 img) pc m0 l o (.back c0 c1)) (n : l.length < 2 ^ 64) :
    ∃ U, Lawful X img U ∧ Does U (l ++ [⟨c0.h, c0.g 4, c1.h, c1.g 0⟩]) ∧ ∀ {own : Word → Bool} {s s' : Machine.St}, View (s.g 5) (c0.g 7) u.hi s c0 → View (s.g 5) (c0.g 7) u.hi s' c1 → c0.g 7 + 8 ≤ u.hi → (s.g 5).toNat + 8 * words < 2 ^ 64 → Rest own 96 (s.g 5) words s s' →
      KOut own U (.EF_external userName userSg) s [handover userName words (got s.mem (s.g 5)) (w64 (s.g 4)) (.EVlong (L l.length))] s' ∧ (rd8 s.mem (s.g rsp)).toNat = c1.ip := by
  obtain ⟨⟨U, law, D⟩, _⟩ := user_world hi H (by rw [List.length_append]; exact n)
  exact ⟨U, law, D, fun {own s s'} V0 V1 h fit R => user_step (Trap.Entry.UserCode.history_back H).1 V0 V1 h fit R D.last⟩
/-! ## The serial port -/
open Trap.Entry.Port (Done Call Uart)
theorem port_back {call : Call} {w d} (D : Done c0 w call c1 d) {a} (V0 : View a (c0.g 7) u.hi s c0) (V1 : View a (c0.g 7) u.hi s' c1) (hi : c0.g 7 + 8 ≤ u.hi) (R : Rest own 416 a 0 s s') : Returns own 416 s s.mem s' ∧ (rd8 s.mem (s.g rsp)).toNat = c1.ip := by
  have h1 : (s'.g 7).toNat = c1.g 7 := V1.regs 7
  have h0 : (s.g 7).toNat = c0.g 7 := V0.regs 7
  have l0 := (s.g 7).isLt
  constructor
  · refine ⟨BitVec.eq_of_toNat_eq ?_, fun r m => ?_, fun x ox st => R x ox (by omega) st⟩
    · have := (s'.g 7).isLt
      have K7 := D.sp
      rw [BitVec.toNat_add, show (8 : Word).toNat = 8 from rfl]
      show (s'.g 7).toNat = ((s.g 7).toNat + 8) % 2 ^ 64
      omega
    · have n : r.val ≠ 0 ∧ r.val ≠ 3 ∧ r.val ≠ 7 := by revert m; revert r; decide
      exact regs_eq V0 V1 (D.regs r.val n.1 n.2.1 n.2.2)
  · have h := V0.stack (c0.g 7) (Nat.le_refl _) hi
    rw [show W (c0.g 7) = s.g rsp from BitVec.eq_of_toNat_eq (by rw [W_nat (by omega)]; exact h0.symm)] at h
    exact h.trans D.ip.symm
/-- **The machine code of `putc`**, when it has returned (`Done`; `io_ends` and `io_step` in `Port.lean` say that it does, however long the port is busy) -/
theorem putc_code {w ch d} (D : Done c0 w (.put ch) c1 d) {a} (V0 : View a (c0.g 7) u.hi s c0) (V1 : View a (c0.g 7) u.hi s' c1) (hi : c0.g 7 + 8 ≤ u.hi) (R : Rest own 416 a 0 s s') (k : int) :
    KOut own U (.EF_external putName putSg) s [.Event_syscall putName [.EVlong (w64 (s.g 5))] (.EVint k)] s' ∧ (rd8 s.mem (s.g rsp)).toNat = c1.ip :=
  let ⟨a, b⟩ := port_back D V0 V1 hi R; ⟨.putc a, b⟩
/-- **The machine code of `getc`**: the answer is what is in rax -/
theorem getc_code {w d} (D : Done c0 w .get c1 d) {a} (V0 : View a (c0.g 7) u.hi s c0) (V1 : View a (c0.g 7) u.hi s' c1) (hi : c0.g 7 + 8 ≤ u.hi) (R : Rest own 416 a 0 s s') :
    KOut own U (.EF_external getName getSg) s [.Event_syscall getName [] (.EVlong (L (c1.g 0)))] s' ∧ (rd8 s.mem (s.g rsp)).toNat = c1.ip :=
  let ⟨a, b⟩ := port_back D V0 V1 hi R; ⟨.getc a (bl_L (V1.regs 0)), b⟩
/-- **The machine code of `rest`**, when it has returned, and that is when something has come in -/
theorem rest_code {w d} (D : Done c0 w .rest c1 d) {a} (V0 : View a (c0.g 7) u.hi s c0) (V1 : View a (c0.g 7) u.hi s' c1) (hi : c0.g 7 + 8 ≤ u.hi) (R : Rest own 416 a 0 s s') (k : int) :
    KOut own U (.EF_external restName restSg) s [.Event_syscall restName [] (.EVint k)] s' ∧ (rd8 s.mem (s.g rsp)).toNat = c1.ip :=
  let ⟨a, b⟩ := port_back D V0 V1 hi R; ⟨.rest a, b⟩
end
end KernelRuns
#print axioms KernelRuns.user_step
#print axioms KernelRuns.user_code
#print axioms KernelRuns.putc_code
#print axioms KernelRuns.getc_code
#print axioms KernelRuns.rest_code
