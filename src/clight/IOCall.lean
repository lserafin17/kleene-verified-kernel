-- SPDX-License-Identifier: Apache-2.0
/-
  Input and output: calls of functions that aren't part of the program, for CompCert's theorem.

  A Rust function that is only declared (`extern "C" { fn read() -> u32; }`) gets a meaning in CompCert's terms (`IOSem`):
  a call is one event, which shows the name, the arguments and the answer, and the memory stays as it is.  The answer is
  anything of the right type; that is how a program meets every possible environment.  This file proves the properties that
  CompCert asks of an external function (`io_ok`), so that the compiler's theorem covers it, and relates CompCert's events to those
  of Core MIR (`EvM`).

  Main definitions: `IOSem`, `io`, `EvM`.  Main theorem: `io_ok`.
-/
import CSim
open FailKAT
namespace MIR.Cl
open MIR
open CompCert4Lean.Foundation.Numbers.Rocq.Coq (zOfInt Z intOfZ ZArith.BinInt.Z.of_nat)
open CompCert4Lean.Lib CompCert4Lean.Common CompCert4Lean.Common.Values CompCert4Lean.Common.Events
open CompCert4Lean.Common.Memory
open CompCert4Lean.Common.AST (signature xtype typ proj_xtype cc_default)
open CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Cfrontend.Ctypes (type argtype_of_type rettype_of_type signature_of_type)
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
abbrev CStr := CompCert4Lean.Foundation.RocqString.Rocq.Coq.Strings.String.string

/-! ## The meaning of a call -/
/-- The value that a function with result type `x` returns if the environment answers `r`.  A small type takes the low bits.
    (CompCert also allows the address of a global variable as an answer; that counts as 0.) -/
def resV : xtype → eventval → val
  | .Xvoid, _ => .Vundef
  | .Xint8unsigned, .EVint k => .Vint (Integers.Int.zero_ext (ZArith.BinInt.Z.of_nat 8) k)
  | .Xint8signed, .EVint k => .Vint (Integers.Int.sign_ext (ZArith.BinInt.Z.of_nat 8) k)
  | .Xint16unsigned, .EVint k => .Vint (Integers.Int.zero_ext (ZArith.BinInt.Z.of_nat 16) k)
  | .Xint16signed, .EVint k => .Vint (Integers.Int.sign_ext (ZArith.BinInt.Z.of_nat 16) k)
  | .Xbool, .EVint k => .Vint (if k = Integers.Int.zero then Integers.Int.zero else Integers.Int.one)
  | _, .EVint k => .Vint k
  | _, .EVlong k => .Vlong k
  | _, .EVfloat f => .Vfloat f
  | _, .EVsingle f => .Vsingle f
  | _, .EVptr_global _ _ => .Vlong (L 0)
/-- **A call of the external function `nm` with signature `sg`**: one event with name, arguments and answer. -/
inductive IOSem (nm : CStr) (sg : signature) (ge : Senv.t) : List val → mem → trace → val → mem → Prop
  | intro (vs : List val) (m : mem) (args : List eventval) (r : eventval)
      (get : eventval_list_match ge args (sg.sig_args.map proj_xtype) vs)
      (ty : eventval_type r = proj_xtype sg.sig_res) (valid : eventval_valid ge r) :
      IOSem nm sg ge vs m [.Event_syscall nm args r] (resV sg.sig_res r) m

theorem word_range {b} (x : Integers.WordCore.Word b) : 0 ≤ intOfZ (Integers.WordCore.unsigned x) ∧ intOfZ (Integers.WordCore.unsigned x) < (2 ^ b : Nat) := by
  have h1 : (-1 : Int) < intOfZ x.intval := x.intrange.1
  have h2 : intOfZ x.intval < intOfZ (CompCert4Lean.Foundation.Numbers.Rocq.Coq.two_power_nat b) := x.intrange.2
  rw [two_pow] at h2
  exact ⟨by show 0 ≤ intOfZ x.intval; omega, h2⟩
theorem I_val (k : Integers.int) : k = I (intOfZ (Integers.Int.unsigned k)) :=
  word_ext (Eq.trans (Int.emod_eq_of_lt (word_range k).1 (word_range k).2).symm (uI _).symm)
theorem L_val (k : Integers.int64) : k = L (intOfZ (Integers.Int64.unsigned k)) :=
  word_ext (Eq.trans (Int.emod_eq_of_lt (word_range k).1 (word_range k).2).symm (uL _).symm)
theorem zz (j : Nat) (hj : j < 32) (k : Integers.int) :
    Integers.Int.zero_ext (ZArith.BinInt.Z.of_nat j) k = Integers.Int.zero_ext (ZArith.BinInt.Z.of_nat j) (Integers.Int.zero_ext (ZArith.BinInt.Z.of_nat j) k) := by
  rw [I_val k, zext j hj, zext j hj]; congr 1; exact (Int.emod_emod_of_dvd _ (Int.dvd_refl _)).symm
theorem ss8 (k : Integers.int) : Integers.Int.sign_ext (ZArith.BinInt.Z.of_nat 8) k =
    Integers.Int.sign_ext (ZArith.BinInt.Z.of_nat 8) (Integers.Int.sign_ext (ZArith.BinInt.Z.of_nat 8) k) := by
  rw [I_val k, sext8, sext8]; congr 1; split <;> split <;> omega
theorem ss16 (k : Integers.int) : Integers.Int.sign_ext (ZArith.BinInt.Z.of_nat 16) k =
    Integers.Int.sign_ext (ZArith.BinInt.Z.of_nat 16) (Integers.Int.sign_ext (ZArith.BinInt.Z.of_nat 16) k) := by
  rw [I_val k, sext16, sext16]; congr 1; split <;> split <;> omega
/-- the value has the declared type -/
theorem resV_ty {x r} (h : eventval_type r = proj_xtype x) : Val.has_rettype (resV x r) x := by
  cases x with
  | Xint8unsigned => cases r <;> cases h; exact zz 8 (by decide) _
  | Xint8signed => cases r <;> cases h; exact ss8 _
  | Xint16unsigned => cases r <;> cases h; exact zz 16 (by decide) _
  | Xint16signed => cases r <;> cases h; exact ss16 _
  | Xbool =>
    cases r <;> cases h
    rename_i k
    by_cases z : k = Integers.Int.zero
    · exact .inl (if_pos z)
    · exact .inr (if_neg z)
  | Xvoid => cases r <;> cases h; exact True.intro
  | _ => cases r <;> cases h <;> trivial
theorem resV_inj (f : meminj) (x r) : Val.inject f (resV x r) (resV x r) := by
  cases r <;> cases x <;> constructor

/-- **A possible external function for CompCert.** -/
theorem io_ok (nm : CStr) (sg : signature) : extcall_properties (IOSem nm sg) sg where
  ec_well_typed := by rintro _ _ _ _ _ _ ⟨⟩; exact resV_ty ‹_›
  ec_symbols_preserved := by
    rintro ge1 ge2 _ _ _ _ _ q ⟨⟩
    rename_i args r get ty valid
    exact .intro _ _ _ _ (eventval_list_match_preserved _ _ q.2.1 q.1 _ _ _ get) ty
      (by cases r <;> first | trivial | exact (q.2.1 _).trans valid)
  ec_valid_block := by rintro _ _ _ _ _ _ _ ⟨⟩ v; exact v
  ec_max_perm := by rintro _ _ _ _ _ _ _ _ _ ⟨⟩ _ h; exact h
  ec_readonly := by rintro _ _ _ _ _ _ _ _ _ _ ⟨⟩ _ l _; exact l
  ec_mem_extends := by
    rintro ge _ _ _ _ _ k1 vargs' ⟨⟩ x l
    rename_i args r get ty valid
    exact ⟨_, k1, .intro _ _ _ _ (eventval_list_match_lessdef _ _ _ _ get _ l) ty valid, .lessdef_refl _, x, Mem.unchanged_on_refl _ _⟩
  ec_mem_inject := by
    rintro ge1 ge2 _ _ _ _ _ f k1 vargs' si ⟨⟩ x l
    rename_i args r get ty valid
    exact ⟨f, _, k1, .intro _ _ _ _ (eventval_list_match_inject _ _ _ si _ _ _ get _ l) ty
      (by cases r <;> first | trivial | exact (si.1 _).trans valid), resV_inj _ _ _, x, Mem.unchanged_on_refl _ _, Mem.unchanged_on_refl _ _,
      fun _ _ _ h => h, fun _ _ _ h g => by rw [h] at g; cases g⟩
  ec_trace_length := by rintro _ _ _ _ _ _ ⟨⟩; exact Nat.le_refl _
  ec_receptive := by
    rintro ge _ _ _ _ _ t2 ⟨⟩ h
    rename_i args r get ty valid
    cases h with
    | match_traces_syscall _ _ _ r2 _ v2 same => exact ⟨_, _, .intro _ _ _ _ get (same ▸ ty) v2⟩
  ec_determ := by
    rintro ge _ _ _ _ _ _ _ _ ⟨⟩ H2
    rename_i args r get ty valid
    cases H2 with
    | intro args2 r2 get2 ty2 valid2 =>
      cases eventval_list_match_determ_2 _ _ _ _ get _ get2
      exact ⟨.match_traces_syscall _ _ _ _ valid valid2 (ty.trans ty2.symm), fun h => by injection h with h; injection h with _ _ h; subst h; exact ⟨rfl, rfl⟩⟩

/-- the external functions of a program in which every declared function is input or output -/
def io : ExternalCalls.ExternalCalls where
  external := { sem := IOSem, properties := io_ok }
  inlineAssembly := {
    sem := fun _ _ _ _ _ _ _ _ => False
    properties := fun _ _ => by constructor <;> intros <;> exact False.elim ‹_› }

/-! ## Events of Core MIR and of CompCert -/
/-- a declaration: name, types of the arguments, type of the result -/
structure Ext where
  name : String
  params : List Ty
  ret : Ty
  deriving DecidableEq, Repr
def Ext.sg (g : Ext) : signature := signature_of_type (g.params.map cT) (cT g.ret) cc_default
/-- an integer as an argument in an event -/
def encE (T : Ty) (n : Int) : eventval := match T with
  | .int t => if t.bits = 64 then .EVlong (L n) else .EVint (I n) | _ => .EVint (I n)
def encEs : List Ty → List Int → List eventval
  | T :: Ts, n :: ns => encE T n :: encEs Ts ns | _, _ => []
/-- the integer that an answer means -/
def ansN (t : ITy) : eventval → Int
  | .EVint k => t.wrap (intOfZ (Integers.Int.unsigned k)) | .EVlong k => t.wrap (intOfZ (Integers.Int64.unsigned k)) | _ => t.wrap 0
/-- **The same event** `e` in Core MIR and `e'` in CompCert: the declared name, the same arguments, and the same answer.  The answer of a
    function that returns nothing is 0 in Core MIR, and means nothing in CompCert. -/
def EvM (X : List Ext) (e : Ev) (e' : event) : Prop :=
  ∃ g ∈ X, g.name = e.1 ∧ g.params.length = e.2.1.length ∧ ∃ r, e' = .Event_syscall (cstr e.1) (encEs g.params e.2.1) r ∧
    eventval_type r = proj_xtype g.sg.sig_res ∧ match g.ret with | .int t => e.2.2 = ansN t r | _ => e.2.2 = 0
/-- the same events, one by one -/
inductive EvT (X : List Ext) : List Ev → trace → Prop
  | nil : EvT X [] E0
  | cons {e e' w t} : EvM X e e' → EvT X w t → EvT X (e :: w) (e' :: t)
theorem EvT.app {X w t w' t'} (h : EvT X w t) (g : EvT X w' t') : EvT X (w ++ w') (Eapp t t') := by
  induction h with
  | nil => exact g
  | cons e _ ih => exact .cons e ih
/-- an answer, as the value of a result of type `t` -/
theorem ans_ok {t : ITy} (o : okI t = true) {r : eventval} (h : eventval_type r = proj_xtype (rettype_of_type (cI t))) :
    resV (rettype_of_type (cI t)) r = encI t (ansN t r) ∧ t.In (ansN t r) := by
  refine ⟨?_, by cases r <;> exact wrap_In o _⟩
  rcases okI_cases o with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases r <;> first | (cases h; done) | skip
  · rename_i k; show val.Vint _ = val.Vint _; congr 1; unfold ansN; dsimp only; rw [w_u8]; conv => lhs; rw [I_val k]
    exact zext 8 (by decide) _
  · rename_i k; show val.Vint _ = val.Vint _; congr 1; unfold ansN; dsimp only; rw [w_i8]; conv => lhs; rw [I_val k]
    refine (sext8 _).trans (congrArg I ?_); split <;> split <;> omega
  · rename_i k; show val.Vint _ = val.Vint _; congr 1; unfold ansN; dsimp only; rw [w_u16]; conv => lhs; rw [I_val k]
    exact zext 16 (by decide) _
  · rename_i k; show val.Vint _ = val.Vint _; congr 1; unfold ansN; dsimp only; rw [w_i16]; conv => lhs; rw [I_val k]
    refine (sext16 _).trans (congrArg I ?_); split <;> split <;> omega
  · rename_i k; show val.Vint _ = val.Vint _; congr 1; unfold ansN; dsimp only; rw [w_u32]; conv => lhs; rw [I_val k]
    exact I_eq (by omega)
  · rename_i k; show val.Vint _ = val.Vint _; congr 1; unfold ansN; dsimp only; rw [w_i32]; conv => lhs; rw [I_val k]
    exact I_eq (by split <;> omega)
  · rename_i k; show val.Vlong _ = val.Vlong _; congr 1; unfold ansN; dsimp only; rw [w_u64]; conv => lhs; rw [L_val k]
    exact L_eq (by omega)
  · rfl
  · rename_i k; show val.Vlong _ = val.Vlong _; congr 1; unfold ansN; dsimp only; rw [w_i64]; conv => lhs; rw [L_val k]
    exact L_eq (by split <;> omega)
  · rfl
#print axioms io_ok
end MIR.Cl
