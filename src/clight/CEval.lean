-- SPDX-License-Identifier: Apache-2.0
/-
  Expressions: what the translated operands and right-hand sides evaluate to.
-/
import CArith
import Layout
open FailKAT
namespace MIR.Cl
open MIR MIR.Calls
open CompCert4Lean.Foundation.Numbers.Rocq.Coq (zOfInt posOfNat posToNat positive Z intOfZ posToNat_posOfNat)
open CompCert4Lean.Lib
open CompCert4Lean.Lib.Integers (ptrofs)
open CompCert4Lean.Lib.Maps
open CompCert4Lean.Common.AST (ident cc_default memory_chunk)
open CompCert4Lean.Common.AST.memory_chunk
open CompCert4Lean.Common.Values
open CompCert4Lean.Common.Memory (mem)
open CompCert4Lean.Common
open CompCert4Lean.Cfrontend
open CompCert4Lean.Cfrontend.Clight
open CompCert4Lean.Cfrontend.Ctypes hiding fundef program
open CompCert4Lean.Cfrontend.Cop
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

theorem pos_inj {a b : Nat} (h : pos a = pos b) : a = b := by
  have := congrArg posToNat h
  unfold pos at this
  rw [posToNat_posOfNat (by omega), posToNat_posOfNat (by omega)] at this; omega
theorem tid_inj {x y : Nat} {a b : Bool} (h : tid x a = tid y b) : x = y ∧ a = b := by
  have := pos_inj h
  cases a <;> cases b <;> simp at this ⊢ <;> omega
theorem triN_mono {a b : Nat} (h : a ≤ b) : triN a ≤ triN b := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (Nat.le_add_right _ _)
theorem sid_inj {x y i j : Nat} (h : sid x i = sid y j) : x = y ∧ i = j := by
  have h := pos_inj h
  have lt : ∀ {a b c d : Nat}, a + b < c + d → triN (a + b) + b < triN (c + d) + d := fun {a b c d} l => by
    have := triN_mono (show a + b + 1 ≤ c + d from l)
    have e : triN (a + b + 1) = triN (a + b) + (a + b + 1) := rfl
    omega
  have e : x + i = y + j := by
    rcases Nat.lt_trichotomy (x + i) (y + j) with l | l | l
    · have := lt l; omega
    · exact l
    · have := lt l; omega
  rw [e] at h; omega
theorem tid_sid {x y : Nat} {b : Bool} {j : Nat} : tid x b ≠ sid y j := fun h => by
  have := pos_inj h; cases b <;> simp at this <;> omega
theorem tid_rid {x : Nat} {b : Bool} : tid x b ≠ rid := fun h => by
  have := pos_inj h; cases b <;> simp at this <;> omega
theorem sid_rid {x j : Nat} : sid x j ≠ rid := fun h => by have := pos_inj h; omega

/-! ## Relations between the two languages -/

/-- where each Core MIR address lives, and the type of the cell -/
abbrev MemMap := Nat → Option (block × ptrofs × Ty)
/-- address `a`, seen as a `T`, is the machine address `(b, ofs)`: one cell, or the cells of an array or a
    structure, at the byte offsets that the layout gives them -/
def PR (μ : MemMap) (T : Ty) (a : Nat) (b : block) (ofs : ptrofs) : Prop :=
  match T with
  | .arr E n => ∀ k d F, (lay (.arr E n) 0)[k]? = some (d, F) → μ (a + k) = some (b, eofs .bool ofs d, F)
  | .fcons T Ts => ∀ k d E, (lay (.fcons T Ts) 0)[k]? = some (d, E) → μ (a + k) = some (b, eofs .bool ofs d, E)
  | .fnil => True
  | T => μ a = some (b, ofs, T)
theorem PR.cell {μ T a b ofs} (sc : scal T = true) (h : PR μ T a b ofs) : μ a = some (b, ofs, T) := by
  cases T <;> first | exact h | cases sc
/-- in an array of scalars, the cells are the elements -/
theorem PR.elem {μ E n a b ofs i} (sc : scal E = true) (h : PR μ (.arr E n) a b ofs) (l : i < n) : μ (a + i) = some (b, eofs E ofs i, E) := by
  have f : comp E ≠ true := fun h => by cases E <;> first | (cases sc; done) | cases h
  rw [h i (esz E * i) E (by rw [lay_scal f]; simp [l])]
  have := eofs_add (T := E) (T' := E) ofs (i := 0) (j := i) (k := i) (by omega)
  rw [← this, eofs_add (T := E) (T' := .bool) ofs (i := 0) (j := i) (k := esz E * i) (by show _ = 1 * _; omega)]
/-- a pointer to an array of arrays or structures gives a pointer to each element -/
theorem PR.elemK {μ E n a b ofs i} (f : comp E = true) (h : PR μ (.arr E n) a b ofs) (l : i < n) :
    PR μ E (a + i * cells E) b (eofs .bool ofs (i * size E)) := by
  have key : ∀ k d F, (lay E 0)[k]? = some (d, F) → μ (a + i * cells E + k) = some (b, eofs .bool (eofs .bool ofs (i * size E)) d, F) := by
    intro k d F q
    rw [Nat.add_assoc, h _ _ _ (lay_elem f l q), eofs_add ofs (T := .bool) (T' := .bool) (k := size E * i + d) (by rw [Nat.mul_comm i]; exact (Nat.mul_add _ _ _).symm)]
  cases E <;> first | exact key | trivial | cases f
/-- the cells of a field, among the cells of the structure -/
theorem lay_field {F : Ty} : ∀ (S : Ty) {c d d'}, fieldE S F c d = some d' → ∀ {k x E}, (lay F 0)[k]? = some (x, E) →
    (lay S d)[c + k]? = some (d' + x, E)
  | .fcons T Ts, c, d, d', h, k, x, E, g => by
    unfold fieldE at h; unfold lay
    split at h
    · rename_i q; obtain ⟨rfl, rfl⟩ := q; cases h
      have l := (List.getElem?_eq_some_iff.1 g).1
      rw [Nat.zero_add, List.getElem?_append_left (by simpa using l), List.getElem?_map, g]; rfl
    · split at h
      · rename_i q
        have := lay_field Ts h g
        rw [List.getElem?_append_right (by rw [List.length_map, lay_len]; omega), List.length_map, lay_len]
        rwa [show c + k - cells T = c - cells T + k by omega]
      · cases h
  | .int _, _, _, _, h, _, _, _, _ => by cases h
  | .bool, _, _, _, h, _, _, _, _ => by cases h
  | .ptr _, _, _, _, h, _, _, _, _ => by cases h
  | .ovf _, _, _, _, h, _, _, _, _ => by cases h
  | .unit, _, _, _, h, _, _, _, _ => by cases h
  | .enm _ _, _, _, _, h, _, _, _, _ => by cases h
  | .vnil, _, _, _, h, _, _, _, _ => by cases h
  | .vcons _ _ _, _, _, _, h, _, _, _, _ => by cases h
  | .arr _ _, _, _, _, h, _, _, _, _ => by cases h
  | .fnil, _, _, _, h, _, _, _, _ => by cases h
/-- a pointer to a structure gives a pointer to each field -/
theorem PR.field {μ S F a b ofs c d} (h : PR μ S a b ofs) (g : fieldE S F c 0 = some d) (o : okT F = true) :
    PR μ F (a + c) b (eofs .bool ofs d) := by
  have key : ∀ {k x E}, (lay F 0)[k]? = some (x, E) → μ (a + c + k) = some (b, eofs .bool ofs (d + x), E) := by
    intro k x E q
    have := lay_field S g q
    cases S <;> first | exact (Nat.add_assoc a c k ▸ h _ _ _ this) | cases g
  have add : ∀ x, eofs .bool ofs (d + x) = eofs .bool (eofs .bool ofs d) x := fun x =>
    (eofs_add ofs (by rw [← Nat.mul_add])).symm
  have one : F = F → lay F 0 = [(0, F)] → μ (a + c) = some (b, eofs .bool ofs d, F) := fun _ q =>
    key (k := 0) (x := 0) (by rw [q]; rfl)
  cases F with
  | int t => exact one rfl rfl
  | bool => exact one rfl rfl
  | ptr T => exact one rfl rfl
  | arr E n => intro k x E q; rw [key q, add]
  | fcons T Ts => intro k x E q; rw [key q, add]
  | fnil => trivial
  | _ => cases o
def VR (μ : MemMap) : Ty → Val → val → Prop
  | .int t, .int n, cv => t.In n ∧ cv = encI t n
  | .bool, .bool b, cv => cv = .Vint (I (bi b))
  | .ptr T, .ptr a, cv => ∃ b ofs, PR μ T a b ofs ∧ cv = .Vptr b ofs
  | _, _, _ => False
theorem VR.init {μ T v cv} (h : VR μ T v cv) : v ≠ .uninit := by rintro rfl; cases T <;> exact h

def chI (t : ITy) : memory_chunk :=
  if t.bits = 8 then (if t.sg then Mint8signed else Mint8unsigned)
  else if t.bits = 16 then (if t.sg then Mint16signed else Mint16unsigned)
  else if t.bits = 32 then Mint32 else Mint64
/-- how a cell of this type is accessed -/
def ch : Ty → memory_chunk
  | .int t => chI t | .bool => Mint8unsigned | _ => Mint64

/-! ### Enums by value -/
/-- `c` can be stored, loaded and passed as a `T` without changing, whether or not it means something -/
def Nrm (T : Ty) (c : val) : Prop := (∀ m, sem_cast c (cT T) (cT T) m = some c) ∧ Val.load_result (ch T) c = c
def NL : List Ty → List val → Prop
  | [], [] => True | T :: Ts, c :: cs => Nrm T c ∧ NL Ts cs | _, _ => False
/-- the first of the values `cs` represent `vs` -/
def VL (μ : MemMap) : List Ty → List Val → List val → Prop
  | [], [], _ => True | T :: Ts, v :: vs, c :: cs => VR μ T v c ∧ VL μ Ts vs cs | _, _, _ => False
/-- discriminant `ct` and slots `cs` represent the enum value `v` -/
def AR (μ : MemMap) (t : ITy) (V : Ty) (v : Val) (ct : val) (cs : List val) : Prop :=
  NL (slots V) cs ∧ ∃ d vs off Fs, v = agg d vs ∧ t.In d ∧ ct = encI t d ∧ vari V d 0 = some (off, Fs) ∧ VL μ Fs vs (cs.drop off)

/-- locals: an initialized local is held by its temporary -/
def LRx (μ : MemMap) (le : temp_env) (x : Nat) (v : Val) : Ty → Prop
  | .unit => True
  | .ovf t => ∃ n b, v = .pair (.int n) (.bool b) ∧ t.In n ∧ PTree.get (tid x false) le = some (encI t n) ∧
      PTree.get (tid x true) le = some (.Vint (I (bi b)))
  | .enm t V => ∃ ct cs, PTree.get (tid x false) le = some ct ∧ (∀ j c, cs[j]? = some c → PTree.get (sid x j) le = some c) ∧ AR μ t V v ct cs
  | T => ∃ cv, PTree.get (tid x false) le = some cv ∧ VR μ T v cv
def LR (μ : MemMap) (Γ : Env) (s : Loc') (le : temp_env) : Prop :=
  ∀ x T, Γ[x]? = some T → s x ≠ .uninit → LRx μ le x (s x) T
theorem mode {T : Ty} (h : scal T = true) : access_mode (cT T) = .By_value (ch T) := by
  cases T with
  | int t => rcases okI_cases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  | bool => rfl
  | ptr T => rfl
  | ovf t => cases h
  | unit => cases h
  | _ => cases h
theorem ch_norm {μ T v cv} (h : scal T = true) (r : VR μ T v cv) : Val.load_result (ch T) cv = cv := by
  cases T <;> cases v <;> try exact r.elim
  · rename_i t n
    obtain ⟨i, rfl⟩ := r
    rcases okI_cases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [in_u8] at i; refine congrArg val.Vint ((zext 8 (by decide) n).trans (I_eq ?_)); show n % 256 % _ = _; omega
    · rw [in_i8] at i; refine congrArg val.Vint ((sext8 n).trans (I_eq ?_)); split <;> omega
    · rw [in_u16] at i; refine congrArg val.Vint ((zext 16 (by decide) n).trans (I_eq ?_)); show n % 65536 % _ = _; omega
    · rw [in_i16] at i; refine congrArg val.Vint ((sext16 n).trans (I_eq ?_)); split <;> omega
    · rfl
    · rfl
    · rfl
    · rfl
  · rename_i b
    have r : cv = .Vint (I (bi b)) := r
    subst r
    refine congrArg val.Vint ((zext 8 (by decide) _).trans (I_eq ?_)); cases b <;> rfl
  · obtain ⟨b, ofs, _, rfl⟩ := r; rfl
theorem cast_same {μ T v cv} (h : scal T = true) (r : VR μ T v cv) (m : mem) :
    sem_cast cv (cT T) (cT T) m = some cv := by
  cases T <;> cases v <;> try exact r.elim
  · obtain ⟨i, rfl⟩ := r; exact cast_id m h i
  · rename_i b; have r : cv = .Vint (I (bi b)) := r; subst r; exact castBB m b
  · obtain ⟨b, ofs, _, rfl⟩ := r; rfl

theorem VR.nrm {μ T v c} (h : scal T = true) (r : VR μ T v c) : Nrm T c := ⟨cast_same h r, ch_norm h r⟩
theorem zero_ok {T : Ty} (h : scal T = true) {ge e le m} : ∃ c, eval_expr ge e le m (zeroE T) c ∧ Nrm T c := by
  cases T with
  | int t =>
    have r : VR (fun _ => none) (.int t) (.int 0) (encI t 0) := by
      refine ⟨?_, rfl⟩; rcases okI_cases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    refine ⟨encI t 0, ?_, r.nrm h⟩
    show eval_expr ge e le m (if t.bits = 64 then .Econst_long (L 0) (cI t) else .Econst_int (I 0) (cI t)) _
    unfold encI; split
    · exact .const_long _ _
    · exact .const_int _ _
  | bool => exact ⟨_, .const_int _ _, VR.nrm (μ := fun _ => none) (v := .bool false) rfl rfl⟩
  | ptr T => exact ⟨_, .const_long _ _, fun m => rfl, rfl⟩
  | _ => cases h
theorem NL.len : ∀ {Ts cs}, NL Ts cs → cs.length = Ts.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => congrArg (· + 1) h.2.len
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim
theorem NL.app : ∀ {Ts cs Ts' cs'}, NL Ts cs → NL Ts' cs' → NL (Ts ++ Ts') (cs ++ cs')
  | [], [], _, _, _, g => g
  | _ :: _, _ :: _, _, _, h, g => ⟨h.1, h.2.app g⟩
  | [], _ :: _, _, _, h, _ => h.elim
  | _ :: _, [], _, _, h, _ => h.elim
theorem VL.get {μ} : ∀ {Fs vs cs}, VL μ Fs vs cs → ∀ {i : Nat} {T w}, Fs[i]? = some T → vs[i]? = some w → ∃ c, cs[i]? = some c ∧ VR μ T w c
  | T :: Fs, v :: vs, c :: cs, h, 0, _, _, a, b => by simp at a b; subst a b; exact ⟨c, rfl, h.1⟩
  | T :: Fs, v :: vs, c :: cs, h, i + 1, _, _, a, b => by simpa using h.2.get (i := i) (by simpa using a) (by simpa using b)
  | [], _, _, _, _, _, _, a, _ => by simp at a
  | _ :: _, [], _, h, _, _, _, _, _ => h.elim
  | _ :: _, _ :: _, [], h, _, _, _, _, _ => h.elim
theorem VL.app {μ} : ∀ {Fs vs cs}, VL μ Fs vs cs → ∀ ds, VL μ Fs vs (cs ++ ds)
  | [], [], _, _, _ => trivial
  | _ :: _, _ :: _, _ :: _, h, ds => ⟨h.1, h.2.app ds⟩
  | [], _ :: _, _, h, _ => h.elim
  | _ :: _, [], _, h, _ => h.elim
  | _ :: _, _ :: _, [], h, _ => h.elim
theorem nthV_tup : ∀ (vs : List Val) (i : Nat), nthV (tup vs) i = vs[i]?
  | [], i => by cases i <;> rfl
  | v :: vs, 0 => rfl
  | v :: vs, i + 1 => by show nthV (tup vs) i = _; rw [nthV_tup vs i]; simp
/-- the fields of a variant are some of the slots -/
theorem vari_slots {d off Fs} : ∀ {V n}, vari V d n = some (off, Fs) → ∃ pre post, slots V = pre ++ Fs ++ post ∧ n + pre.length = off := by
  intro V
  induction V with
  | vcons d' G V _ ih =>
    intro n h; unfold vari at h; split at h
    · cases h; exact ⟨[], slots V, rfl, rfl⟩
    · obtain ⟨pre, post, a, b⟩ := ih h
      exact ⟨flds G ++ pre, post, by show flds G ++ slots V = _; rw [a]; simp, by simp; omega⟩
  | _ => intro n h; cases h

/-- the cells of the Core MIR memory, in the Clight memory -/
def MR (μ : MemMap) (h : Heap Val) (m : mem) : Prop :=
  ∀ a v, h (.ptr a) = some v → ∃ b ofs T, μ a = some (b, ofs, T) ∧ scal T = true ∧
    Memory.Mem.valid_access m (ch T) b (Integers.Ptrofs.unsigned ofs) Memtype.Writable ∧
    (v ≠ .uninit → ∃ cv, Memory.Mem.loadv (ch T) m (.Vptr b ofs) = some cv ∧ VR μ T v cv)

theorem ite_some {α} {p : Prop} [Decidable p] {a b : α} (h : (if p then some a else none) = some b) : p ∧ a = b := by
  split at h
  · exact ⟨‹_›, Option.some.inj h⟩
  · cases h
theorem evO_copy {s : Loc'} {x v} (d : evO s (.copy x) = some v) : s x = v ∧ v ≠ .uninit := by
  cases q : s x <;> simp only [evO, q] at d <;> cases d <;> exact ⟨rfl, nofun⟩
theorem evO_fld {s : Loc'} {x b v} (d : evO s (.fld x b) = some v) : ∃ u w, s x = .pair u w ∧ v = if b then w else u := by
  cases q : s x <;> simp only [evO, q] at d <;> cases d; exact ⟨_, _, rfl, rfl⟩
/-- the remainder is never out of range -/
theorem rem_In {t : ITy} (o : okI t = true) {x y : Int} (h : t.In x) : t.In (x.tmod y) := by
  have a : (x.tmod y).natAbs ≤ x.natAbs := by rw [Int.natAbs_tmod]; exact Nat.mod_le _ _
  have b : 0 ≤ x → 0 ≤ x.tmod y := fun h => Int.tmod_nonneg _ h
  have c : x ≤ 0 → x.tmod y ≤ 0 := fun h => by
    have := Int.tmod_nonneg y (a := -x) (by omega); rw [Int.neg_tmod] at this; omega
  rcases okI_cases o with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [in_u8, in_i8, in_u16, in_i16, in_u32, in_i32, in_u64, in_i64] at h ⊢ <;> omega

section
variable {ge : genv} {e : env} {μ : MemMap} {Γ : Env} {s : Loc'} {le : temp_env} {m : mem}
theorem opE_ok (l : LR μ Γ s le) {T o ex v} (c : opE Γ T o = some ex) (d : evO s o = some v) :
    ∃ cv, eval_expr ge e le m ex cv ∧ VR μ T v cv ∧ typeof ex = cT T ∧ scal T = true := by
  cases o with
  | copy x =>
    obtain ⟨⟨g, sc⟩, rfl⟩ := ite_some c
    obtain ⟨rfl, nu⟩ := evO_copy d
    have r := l x T g nu
    have r : ∃ cv, PTree.get (tid x false) le = some cv ∧ VR μ T (s x) cv := by cases T <;> first | exact r | cases sc
    obtain ⟨cv, p, r⟩ := r
    exact ⟨cv, .eval_Etempvar _ _ _ p, r, rfl, sc⟩
  | fld x b =>
    simp only [opE] at c; split at c <;> try cases c
    rename_i t g; obtain ⟨⟨o, rfl⟩, rfl⟩ := ite_some c
    obtain ⟨u, w, p, rfl⟩ := evO_fld d
    obtain ⟨n, f, q, i, g1, g2⟩ := l x _ g (by rw [p]; nofun)
    rw [p] at q; cases q
    cases b
    · exact ⟨_, .eval_Etempvar _ _ _ g1, ⟨i, rfl⟩, rfl, o⟩
    · exact ⟨_, .eval_Etempvar _ _ _ g2, rfl, rfl, rfl⟩
  | vfld x d' i =>
    simp only [opE] at c; split at c <;> try cases c
    rename_i t V g; split at c <;> try cases c
    rename_i off Fs hv
    obtain ⟨⟨gi, _, sc⟩, rfl⟩ := ite_some c
    have nu : s x ≠ .uninit := by intro q; simp only [evO, q] at d; cases d
    obtain ⟨ct, cs, g1, g2, _, d2, vs, off', Fs', p, i2, e2, hv', r⟩ := l x _ g nu
    simp only [evO, p, agg] at d
    have d3 : d2 = d' ∧ nthV (tup vs) i = some v := by
      split at d
      · exact ⟨‹_›, d⟩
      · cases d
    clear d nu
    obtain ⟨rfl, d⟩ := d3
    rw [hv] at hv'; cases hv'
    rw [nthV_tup] at d
    obtain ⟨c, gc, R⟩ := r.get gi d
    rw [List.getElem?_drop] at gc
    exact ⟨c, .eval_Etempvar _ _ _ (g2 _ _ gc), R, rfl, sc⟩
  | const w =>
    obtain rfl : w = v := Option.some.inj d
    cases w with
    | int n =>
      cases T with
      | int t =>
        obtain ⟨h, rfl⟩ := ite_some c
        refine ⟨encI t n, ?_, ⟨h.2, rfl⟩, ?_, h.1⟩
        · unfold encI; split
          · exact .const_long _ _
          · exact .const_int _ _
        · split <;> rfl
      | _ => cases c
    | bool b =>
      obtain ⟨rfl, rfl⟩ := ite_some c
      exact ⟨_, .const_int _ _, rfl, rfl, rfl⟩
    | _ => cases c

/-- an operand widened to 64 bits -/
theorem wid_ok {T v cv ex} (E : eval_expr ge e le m ex cv) (r : VR μ T v cv) (ty : typeof ex = cT T)
    (sc : scal T = true) (np : isPtr T = false) :
    ∃ n, toInt v = some n ∧ InL (isg T) n ∧ eval_expr ge e le m (wid T ex) (.Vlong (L n)) ∧
      typeof (wid T ex) = cL (isg T) := by
  cases T <;> cases v <;> try exact r.elim
  · obtain ⟨i, rfl⟩ := r
    exact ⟨_, rfl, InL_of sc i, .cast _ _ _ _ E (by rw [ty]; exact widen m sc i), rfl⟩
  · rename_i b; have r : cv = .Vint (I (bi b)) := r; subst r
    exact ⟨_, rfl, by show InL false _; rw [InL_f]; cases b <;> decide, .cast _ _ _ _ E (by rw [ty]; exact widenB m b), rfl⟩
  · cases np
theorem bin_ok {op sg a b x y v} (A : eval_expr ge e le m a (.Vlong (L x))) (B : eval_expr ge e le m b (.Vlong (L y)))
    (ta : typeof a = cL sg) (tb : typeof b = cL sg)
    (h : sem_binary_operation ge.genv_cenv op (.Vlong (L x)) (cL sg) (.Vlong (L y)) (cL sg) m = some v) (ty) :
    eval_expr ge e le m (.Ebinop op a b ty) v :=
  .binary _ _ _ _ _ _ _ A B (by rw [ta, tb]; exact h)
theorem cmp_ok {c sg a b x y} (A : eval_expr ge e le m a (.Vlong (L x))) (B : eval_expr ge e le m b (.Vlong (L y)))
    (ta : typeof a = cL sg) (tb : typeof b = cL sg) (hx : InL sg x) (hy : InL sg y) :
    eval_expr ge e le m (cmp (cop c) a b) (.Vint (I (bi (cmpZ c x y)))) :=
  bin_ok A B ta tb (op_cmp m _ sg c hx hy) _
theorem lit_ok (sg n) : eval_expr ge e le m (lit sg n) (.Vlong (L n)) := .const_long _ _
theorem toB {ex b} (E : eval_expr ge e le m ex (.Vint (I (bi b)))) (t : typeof ex = cC) :
    eval_expr ge e le m (.Ecast ex cB) (.Vint (I (bi b))) := .cast _ _ _ _ E (by rw [t]; exact castB m b)
theorem toT {t sg ex n} (o : okI t = true) (E : eval_expr ge e le m ex (.Vlong (L n))) (ty : typeof ex = cL sg) :
    eval_expr ge e le m (.Ecast ex (cI t)) (encI t (t.wrap n)) := .cast _ _ _ _ E (by rw [ty]; exact narrow m o sg n)

/-- arithmetic -/
theorem ar_ok {op c t x y ea eb v} (o : okI t = true) (hx : t.In x) (hy : t.In y) (k : arOp op = some c)
    (d : evBin op t (.int x) (.int y) = some v)
    (A : eval_expr ge e le m ea (.Vlong (L x))) (B : eval_expr ge e le m eb (.Vlong (L y)))
    (ta : typeof ea = cL t.sg) (tb : typeof eb = cL t.sg) :
    ∃ cv, eval_expr ge e le m (.Ecast (bin c t.sg ea eb) (cI t)) cv ∧ VR μ (.int t) v cv := by
  have X := InL_of o hx; have Y := InL_of o hy
  have done : ∀ n, eval_expr ge e le m (bin c t.sg ea eb) (.Vlong (L n)) →
      ∃ cv, eval_expr ge e le m (.Ecast (bin c t.sg ea eb) (cI t)) cv ∧ VR μ (.int t) (.int (t.wrap n)) cv :=
    fun n E => ⟨_, toT o E rfl, wrap_In o n, rfl⟩
  have wid' : ∀ {n}, t.In n → t.wrap n = n := fun {n} i => by
    have := @flag_mul t o n; rw [decide_eq_decide] at this; exact Classical.not_not.1 fun q => this.1 q i
  cases op <;> cases k <;> simp only [evBin] at d
  · cases d; exact done _ (bin_ok A B ta tb (op_add m _ _ x y) _)
  · cases d; exact done _ (bin_ok A B ta tb (op_sub m _ _ x y) _)
  · cases d; exact done _ (bin_ok A B ta tb (op_mul m _ _ x y) _)
  · split at d <;> cases d
    rename_i h; rw [not_or, Classical.not_not] at h
    have := done _ (bin_ok A B ta tb (op_div m _ _ X Y h.1 (InL_of o h.2)) _)
    rwa [wid' h.2] at this
  · split at d <;> cases d
    rename_i h; rw [not_or, Classical.not_not] at h
    have := done _ (bin_ok A B ta tb (op_mod m _ _ X Y h.1 (InL_of o h.2)) _)
    rwa [wid' (rem_In o hx)] at this
  · cases d
    have := done _ (bin_ok A B ta tb (op_and m _ _ x y) _)
    rwa [wrap_bits o (· &&& ·) (fun a b k => Nat.and_mod_two_pow)] at this
  · cases d
    have := done _ (bin_ok A B ta tb (op_or m _ _ x y) _)
    rwa [wrap_bits o (· ||| ·) (fun a b k => Nat.or_mod_two_pow)] at this
  · cases d
    have := done _ (bin_ok A B ta tb (op_xor m _ _ x y) _)
    rwa [wrap_bits o (· ^^^ ·) (fun a b k => Nat.xor_mod_two_pow)] at this
/-- shifts -/
theorem sh_ok {op c t x y ea eb v sg2} (o : okI t = true) (hx : t.In x) (k : shOp op = some c)
    (d : evBin op t (.int x) (.int y) = some v)
    (A : eval_expr ge e le m ea (.Vlong (L x))) (B : eval_expr ge e le m eb (.Vlong (L (t.amt y : Nat))))
    (ta : typeof ea = cL t.sg) (tb : typeof eb = cL sg2) :
    ∃ cv, eval_expr ge e le m (.Ecast (bin c t.sg ea eb) (cI t)) cv ∧ VR μ (.int t) v cv := by
  have X := InL_of o hx
  have lt := (amt_64 o y).2
  cases op <;> cases k <;> cases d
  · exact ⟨_, toT o (.binary _ _ _ _ _ _ _ A B (by rw [ta, tb]; exact op_shl m _ _ _ x _ lt)) rfl, wrap_In o _, rfl⟩
  · have i := shr_In o hx (t.amt y)
    refine ⟨_, toT o (.binary _ _ _ _ _ _ _ A B (by rw [ta, tb]; exact op_shr m _ _ _ X _ lt)) rfl, i, ?_⟩
    have := @flag_mul t o (x / (2 ^ t.amt y : Nat)); rw [decide_eq_decide] at this
    rw [Classical.not_not.1 fun q => this.1 q i]

theorem cm_ok {op c t x y ea eb v} (o : okI t = true) (hx : t.In x) (hy : t.In y) (k : cmOp op = some c)
    (d : evBin op t (.int x) (.int y) = some v)
    (A : eval_expr ge e le m ea (.Vlong (L x))) (B : eval_expr ge e le m eb (.Vlong (L y)))
    (ta : typeof ea = cL t.sg) (tb : typeof eb = cL t.sg) :
    ∃ cv, eval_expr ge e le m (.Ecast (cmp c ea eb) cB) cv ∧ VR μ .bool v cv := by
  have X := InL_of o hx; have Y := InL_of o hy
  cases op <;> cases k <;> cases d
  · exact ⟨_, toB (cmp_ok (c := .Ceq) A B ta tb X Y) rfl, rfl⟩
  · exact ⟨_, toB (cmp_ok (c := .Cne) A B ta tb X Y) rfl, rfl⟩
  · exact ⟨_, toB (cmp_ok (c := .Clt) A B ta tb X Y) rfl, rfl⟩
  · exact ⟨_, toB (cmp_ok (c := .Cle) A B ta tb X Y) rfl, rfl⟩
  · exact ⟨_, toB (cmp_ok (c := .Cgt) A B ta tb X Y) rfl, rfl⟩
  · exact ⟨_, toB (cmp_ok (c := .Cge) A B ta tb X Y) rfl, rfl⟩
theorem bi_InL (b : Bool) : InL false (bi b) := by rw [InL_f]; cases b <;> decide
theorem bb_ok {op x y t ea eb ex v} (k : bbE op ea eb = some ex) (d : evBin op t (.bool x) (.bool y) = some v)
    (A : eval_expr ge e le m ea (.Vlong (L (bi x)))) (B : eval_expr ge e le m eb (.Vlong (L (bi y))))
    (ta : typeof ea = cL false) (tb : typeof eb = cL false) :
    ∃ cv, eval_expr ge e le m (.Ecast ex cB) cv ∧ VR μ .bool v cv := by
  have S := bin_ok A B ta tb (op_add m _ _ (bi x) (bi y)) (cL false)
  have i : InL false (bi x + bi y) := by rw [InL_f]; cases x <;> cases y <;> decide
  cases op <;> cases k <;> cases d
  · exact ⟨_, toB (cmp_ok (c := .Ceq) A B ta tb (bi_InL _) (bi_InL _)) rfl, by cases x <;> cases y <;> rfl⟩
  · exact ⟨_, toB (cmp_ok (c := .Cne) A B ta tb (bi_InL _) (bi_InL _)) rfl, by cases x <;> cases y <;> rfl⟩
  · exact ⟨_, toB (cmp_ok (c := .Ceq) S (lit_ok false 2) rfl rfl i (by rw [InL_f]; decide)) rfl, by cases x <;> cases y <;> rfl⟩
  · exact ⟨_, toB (cmp_ok (c := .Cne) S (lit_ok false 0) rfl rfl i (by rw [InL_f]; decide)) rfl, by cases x <;> cases y <;> rfl⟩
  · exact ⟨_, toB (cmp_ok (c := .Cne) A B ta tb (bi_InL _) (bi_InL _)) rfl, by cases x <;> cases y <;> rfl⟩

theorem dec_ne (a b : Int) : cmpZ .Cne a b = decide (a ≠ b) := rfl
theorem flag_ok {op t x y r ea eb f} (o : okI t = true) (hx : t.In x) (hy : t.In y) (k : flagE op t ea eb = some f)
    (d : arith op x y = some r)
    (A : eval_expr ge e le m ea (.Vlong (L x))) (B : eval_expr ge e le m eb (.Vlong (L y)))
    (ta : typeof ea = cL t.sg) (tb : typeof eb = cL t.sg) :
    eval_expr ge e le m f (.Vint (I (bi (decide (¬ t.In r))))) ∧ typeof f = cC := by
  have X := InL_of o hx; have Y := InL_of o hy
  have Z0 : InL t.sg 0 := by cases t.sg <;> simp only [InL_t, InL_f] <;> decide
  have R : ∀ c n, eval_expr ge e le m (bin c t.sg ea eb) (.Vlong (L n)) →
      eval_expr ge e le m (wid (.int t) (.Ecast (bin c t.sg ea eb) (cI t))) (.Vlong (L (t.wrap n))) := fun c n E =>
    .cast _ _ _ _ (toT o E rfl) (widen m o (wrap_In o n))
  have W : ∀ n, InL t.sg (t.wrap n) := fun n => InL_of o (wrap_In o n)
  cases op <;> cases d <;> simp only [flagE] at k
  · cases k
    refine ⟨?_, rfl⟩
    rw [← flag_add o hx hy]
    exact .binary _ _ _ _ _ _ _ (cmp_ok (c := .Clt) B (lit_ok _ 0) tb rfl Y Z0)
      (cmp_ok (c := .Clt) (R _ _ (bin_ok A B ta tb (op_add m _ _ x y) _)) A rfl ta (W _) X) (op_neB m _ _ _)
  · cases k
    refine ⟨?_, rfl⟩
    rw [← flag_sub o hx hy]
    exact .binary _ _ _ _ _ _ _ (cmp_ok (c := .Cgt) B (lit_ok _ 0) tb rfl Y Z0)
      (cmp_ok (c := .Clt) (R _ _ (bin_ok A B ta tb (op_sub m _ _ x y) _)) A rfl ta (W _) X) (op_neB m _ _ _)
  · split at k
    · rename_i sm
      cases k
      refine ⟨?_, rfl⟩
      rw [← flag_mul o]
      have E := bin_ok A B ta tb (op_mul m _ _ x y) (cL t.sg)
      exact cmp_ok (c := .Cne) (R _ _ E) E rfl rfl (W _) (mul_InL o sm hx hy)
    · rename_i sm
      split at k <;> cases k
      rename_i sg
      have q : t = u64 := by
        rcases okI_cases o with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | rfl | exact absurd rfl sg | exact absurd (by decide) sm
      subst q
      refine ⟨?_, rfl⟩
      rw [← flag_mul64 hx hy]
      have Y' := Y; have X' := X
      rw [show InL u64.sg y ↔ _ from InL_f] at Y'
      have b0 : bi (decide (y = 0)) = if y = 0 then 1 else 0 := by by_cases h : y = 0 <;> simp [h, bi]
      have E1 := cmp_ok (c := .Ceq) B (lit_ok false 0) tb rfl Y Z0
      have E2 : eval_expr ge e le m (bin .Oadd false eb (cmp .Oeq eb (lit false 0))) (.Vlong (L (y + bi (decide (y = 0))))) :=
        .binary _ _ _ _ _ _ _ B E1 (by rw [tb]; exact op_addB m _ _ _)
      have i2 : InL false (y + bi (decide (y = 0))) := by rw [InL_f, b0]; split <;> omega
      have n2 : y + bi (decide (y = 0)) ≠ 0 := by rw [b0]; split <;> omega
      have p2 : 0 < y + bi (decide (y = 0)) := by rw [InL_f] at i2; omega
      have qd : (2 ^ 64 - 1 : Int).tdiv (y + bi (decide (y = 0))) = (2 ^ 64 - 1) / (y + bi (decide (y = 0))) :=
        Int.tdiv_eq_ediv_of_nonneg (by decide)
      have i3 : InL false ((2 ^ 64 - 1 : Int).tdiv (y + bi (decide (y = 0)))) := by
        rw [qd, InL_f]
        exact ⟨Int.ediv_nonneg (by decide) (by omega), Int.le_trans (Int.ediv_le_self _ (by decide)) (by decide)⟩
      have E3 := bin_ok (lit_ok (e := e) (le := le) false (2 ^ 64 - 1)) E2 rfl rfl
        (op_div m _ false (by rw [InL_f]; decide) i2 n2 i3) (cL false)
      rw [qd] at E3 i3
      exact cmp_ok (c := .Cgt) A E3 ta rfl X i3

theorem bind2 {α β γ} {a : Option α} {b : Option β} {f : α → β → Option γ} {v}
    (h : (a.bind fun u => b.bind fun w => f u w) = some v) : ∃ u w, a = some u ∧ b = some w ∧ f u w = some v := by
  cases a <;> cases b <;> simp at h; exact ⟨_, _, rfl, rfl, h⟩
theorem ints {t : ITy} {u w : Val} {a b} (h1 : VR μ (.int t) u a) (h2 : VR μ (.int t) w b) :
    ∃ x y, u = .int x ∧ w = .int y ∧ t.In x ∧ t.In y ∧ okI t = okI t := by
  cases u <;> try exact h1.elim
  cases w <;> try exact h2.elim
  exact ⟨_, _, rfl, rfl, h1.1, h2.1, rfl⟩

/-- shift amounts -/
theorem amt_ok (l : LR μ Γ s le) {t : ITy} (o : okI t = true) {b eb w} (c : amtE Γ t b = some eb) (d : evO s b = some w) :
    ∃ y sg2, w = .int y ∧ eval_expr ge e le m eb (.Vlong (L (t.amt y : Nat))) ∧ typeof eb = cL sg2 := by
  unfold amtE at c; split at c <;> try cases c
  rename_i t2 tO
  cases k : opE Γ (.int t2) b with
  | none => rw [k] at c; cases c
  | some ex =>
    rw [k] at c; cases c
    obtain ⟨xb, Eb, Rb, tb, sb⟩ := opE_ok (e := e) (ge := ge) (m := m) l k d
    cases w <;> try exact Rb.elim
    rename_i y
    obtain ⟨n, q, _, Wb, sb⟩ := wid_ok Eb Rb tb sb rfl; cases q
    refine ⟨y, t2.sg, rfl, ?_, rfl⟩
    have := bin_ok Wb (lit_ok (e := e) (le := le) t2.sg (t.bits - 1)) sb rfl (op_and m _ t2.sg y (t.bits - 1)) (cL t2.sg)
    rwa [(amt_64 o y).1] at this

/-- **Right-hand sides.** -/
theorem rvE_ok {h : Heap Val} (l : LR μ Γ s le) (M : MR μ h m) {T r ex v} (sc : scal T = true) (c : rvE Γ T r = some ex)
    (d : evR h s r = some v) : ∃ cv, eval_expr ge e le m ex cv ∧ VR μ T v cv := by
  cases r with
  | use o => obtain ⟨cv, E, R, _⟩ := opE_ok (e := e) (ge := ge) (m := m) l c d; exact ⟨cv, E, R⟩
  | bin op t a b =>
    obtain ⟨u, w, da, db, d⟩ := bind2 d
    simp only [rvE] at c
    split at c
    · split at c <;> try cases c
      rename_i t' h'; obtain ⟨rfl, o⟩ := h'
      split at c
      · split at c <;> cases c
        rename_i cc ks _ _ ea eb ca cb
        obtain ⟨xa, Ea, Ra, ta, sa⟩ := opE_ok (e := e) (ge := ge) (m := m) l ca da
        cases u <;> try exact Ra.elim
        obtain ⟨n, q, _, Wa, sa⟩ := wid_ok Ea Ra ta sa rfl; cases q
        obtain ⟨y, sg2, rfl, Wb, tb⟩ := amt_ok (e := e) (ge := ge) (m := m) l o cb db
        exact sh_ok o Ra.1 ks d Wa Wb sa tb
      split at c <;> cases c
      rename_i cc ea eb k ca cb
      obtain ⟨xa, Ea, Ra, ta, sa⟩ := opE_ok (e := e) (ge := ge) (m := m) l ca da
      obtain ⟨xb, Eb, Rb, tb, sb⟩ := opE_ok (e := e) (ge := ge) (m := m) l cb db
      obtain ⟨x, y, rfl, rfl, ix, iy, _⟩ := ints Ra Rb
      obtain ⟨n, q, _, Wa, sa⟩ := wid_ok Ea Ra ta sa rfl; cases q
      obtain ⟨n, q, _, Wb, sb⟩ := wid_ok Eb Rb tb sb rfl; cases q
      exact ar_ok o ix iy k d Wa Wb sa sb
    · split at c
      · cases c
        rename_i cc ea eb k ca cb
        obtain ⟨xa, Ea, Ra, ta, sa⟩ := opE_ok (e := e) (ge := ge) (m := m) l ca da
        obtain ⟨xb, Eb, Rb, tb, sb⟩ := opE_ok (e := e) (ge := ge) (m := m) l cb db
        have o : okI t = true := sa
        obtain ⟨x, y, rfl, rfl, ix, iy, _⟩ := ints Ra Rb
        obtain ⟨n, q, _, Wa, sa⟩ := wid_ok Ea Ra ta sa rfl; cases q
        obtain ⟨n, q, _, Wb, sb⟩ := wid_ok Eb Rb tb sb rfl; cases q
        exact cm_ok o ix iy k d Wa Wb sa sb
      · split at c <;> try cases c
        rename_i ea eb ca cb
        obtain ⟨xa, Ea, Ra, ta, sa⟩ := opE_ok (e := e) (ge := ge) (m := m) l ca da
        obtain ⟨xb, Eb, Rb, tb, sb⟩ := opE_ok (e := e) (ge := ge) (m := m) l cb db
        cases u <;> try exact Ra.elim
        cases w <;> try exact Rb.elim
        obtain ⟨n, q, _, Wa, sa⟩ := wid_ok Ea Ra ta sa rfl; cases q
        obtain ⟨n, q, _, Wb, sb⟩ := wid_ok Eb Rb tb sb rfl; cases q
        cases k : bbE op (wid .bool ea) (wid .bool eb) with
        | none => rw [k] at c; cases c
        | some ex => rw [k] at c; cases c; exact bb_ok k d Wa Wb sa sb
    · cases c
  | ovf op t a b => cases c
  | not o =>
    simp only [rvE] at c; split at c <;> try cases c
    rename_i h; subst h
    cases k : opE Γ .bool o with
    | none => rw [k] at c; cases c
    | some ea =>
      rw [k] at c; cases c
      cases q : evO s o with
      | none => simp only [evR, q] at d; cases d
      | some u =>
        obtain ⟨xa, Ea, Ra, ta, sa⟩ := opE_ok (e := e) (ge := ge) (m := m) l k q
        cases u <;> try exact Ra.elim
        rename_i b
        simp only [evR, q] at d; cases d
        obtain ⟨n, q, _, Wa, sa⟩ := wid_ok Ea Ra ta sa rfl; cases q
        exact ⟨_, toB (cmp_ok (c := .Ceq) Wa (lit_ok false 0) sa rfl (bi_InL _) (InL_f.2 (by decide))) rfl, by cases b <;> rfl⟩
  | cast t o =>
    simp only [rvE] at c; split at c <;> try cases c
    rename_i S tO; split at c <;> try cases c
    rename_i h; obtain ⟨rfl, ot, np⟩ := h
    cases k : opE Γ S o with
    | none => rw [k] at c; cases c
    | some ea =>
      rw [k] at c; cases c
      cases q : evO s o with
      | none => simp only [evR, q] at d; cases d
      | some u =>
        obtain ⟨xa, Ea, Ra, ta, sa⟩ := opE_ok (e := e) (ge := ge) (m := m) l k q
        obtain ⟨n, z, _, Wa, sa⟩ := wid_ok Ea Ra ta sa np
        simp only [evR, q, Option.bind_some, z] at d; cases d
        exact ⟨_, toT ot Wa sa, wrap_In ot n, rfl⟩
  | load p =>
    obtain ⟨⟨g, _⟩, rfl⟩ := ite_some c
    cases q : s p <;> simp only [evR, q] at d <;> try cases d
    rename_i a
    have r := l p _ g (by rw [q]; nofun)
    rw [q] at r
    obtain ⟨cp, G, b, ofs, k, rfl⟩ := r
    cases z : h (.ptr a) with
    | none => rw [z] at d; cases d
    | some w =>
      have wv : w = v ∧ w ≠ .uninit := by rw [z] at d; cases w <;> cases d <;> exact ⟨rfl, nofun⟩
      obtain ⟨rfl, nu⟩ := wv
      obtain ⟨b', ofs', T', k', _, _, V⟩ := M a w z
      rw [k.cell sc] at k'; cases k'
      obtain ⟨cv, L', R⟩ := V nu
      exact ⟨cv, .eval_Elvalue _ _ _ _ _ (.eval_Ederef _ _ _ _ (.eval_Etempvar _ _ _ G)) (.deref_loc_value _ _ (mode sc) L'), R⟩
  | elem p i n =>
    simp only [rvE] at c; split at c <;> try cases c
    rename_i E; split at c <;> try cases c
    rename_i h; obtain ⟨g, sE⟩ := h
    cases k : opE Γ (.int u64) i with
    | none => rw [k] at c; cases c
    | some ei =>
      rw [k] at c; cases c
      cases q : s p <;> simp only [evR, q] at d <;> try cases d
      rename_i a
      cases q2 : evO s i with
      | none => rw [q2] at d; cases d
      | some w =>
        obtain ⟨xi, Ei, Ri, ti, si⟩ := opE_ok (e := e) (ge := ge) (m := m) l k q2
        cases w <;> try exact Ri.elim
        rename_i z
        rw [q2] at d; simp only at d
        obtain ⟨⟨z0, z1⟩, rfl⟩ := ite_some d
        have r := l p _ g (by rw [q]; nofun)
        rw [q] at r
        obtain ⟨cp, G, b, ofs, kp, rfl⟩ := r
        obtain ⟨n', q', _, W, tw⟩ := wid_ok Ei Ri ti si rfl; cases q'
        have W : eval_expr ge e le m (wid (.int u64) ei) (.Vlong (L (z.toNat : Int))) := by rwa [Int.toNat_of_nonneg z0]
        refine ⟨_, .binary _ _ _ _ _ _ _ (.eval_Etempvar _ _ _ G) W (by rw [tw]; exact op_elem m _ sE b ofs z.toNat), b, _, ?_, rfl⟩
        have := kp.elem sE (i := z.toNat) (by omega)
        cases E <;> first | exact this | cases sE
  | elemK p i n k0 =>
    simp only [rvE] at c; split at c <;> try cases c
    rename_i E; split at c <;> try cases c
    rename_i h; obtain ⟨g, cE, rfl⟩ := h
    cases k : opE Γ (.int u64) i with
    | none => rw [k] at c; cases c
    | some ei =>
      rw [k] at c; cases c
      cases q : s p <;> simp only [evR, q] at d <;> try cases d
      rename_i a
      cases q2 : evO s i with
      | none => rw [q2] at d; cases d
      | some w =>
        obtain ⟨xi, Ei, Ri, ti, si⟩ := opE_ok (e := e) (ge := ge) (m := m) l k q2
        cases w <;> try exact Ri.elim
        rename_i z
        rw [q2] at d; simp only at d
        obtain ⟨⟨z0, z1⟩, rfl⟩ := ite_some d
        have r := l p _ g (by rw [q]; nofun)
        rw [q] at r
        obtain ⟨cp, G, b, ofs, kp, rfl⟩ := r
        obtain ⟨n', q', _, W, tw⟩ := wid_ok Ei Ri ti si rfl; cases q'
        have W := bin_ok W (lit_ok (e := e) (le := le) false (size E)) tw rfl (op_mul m _ false z (size E)) (cL false)
        rw [show z * (size E : Int) = ((z.toNat * size E : Nat) : Int) by rw [Int.natCast_mul, Int.toNat_of_nonneg z0]] at W
        exact ⟨_, .cast _ _ _ _ (.binary _ _ _ _ _ _ _ (.cast _ _ _ _ (.eval_Etempvar _ _ _ G) rfl) W
          (op_elem m _ (T := .bool) rfl b ofs (z.toNat * size E))) rfl, b, _, kp.elemK cE (by omega), rfl⟩
  | mk d' os => cases c
  | disc x =>
    simp only [rvE] at c; split at c <;> try cases c
    rename_i t V g
    obtain ⟨⟨rfl, _⟩, rfl⟩ := ite_some c
    have nu : s x ≠ .uninit := by intro q; simp only [evR, q] at d; cases d
    obtain ⟨ct, cs, g1, _, _, d2, vs, _, _, p, i2, rfl, _⟩ := l x _ g nu
    simp only [evR, p, agg] at d; cases d
    exact ⟨_, .eval_Etempvar _ _ _ g1, i2, rfl⟩
  | field p k =>
    simp only [rvE] at c; split at c <;> try cases c
    rename_i F S g; split at c <;> try cases c
    rename_i oF
    cases k1 : fieldE S F k 0 with
    | none => rw [k1] at c; cases c
    | some d1 =>
      rw [k1] at c; cases c
      cases q : s p <;> simp only [evR, q] at d <;> cases d
      rename_i a
      have r := l p _ g (by rw [q]; nofun)
      rw [q] at r
      obtain ⟨cp, G, b, ofs, kp, rfl⟩ := r
      have tS : cT S = cB := by cases S <;> first | rfl | cases k1
      refine ⟨_, .cast _ _ _ _ (.binary _ _ _ _ _ _ _ (.eval_Etempvar _ _ _ G) (.const_long _ _)
        (by show sem_binary_operation _ _ _ (.Tpointer (cT S) noattr) _ _ _ = _; rw [tS]; exact op_elem m _ (T := .bool) rfl b ofs d1)) rfl, b, _, kp.field k1 oF, rfl⟩

/-! ### Right-hand sides of enum type -/
def EvL (ge : genv) (e : env) (le : temp_env) (m : mem) : List expr → List val → Prop
  | [], [] => True | a :: as, c :: cs => eval_expr ge e le m a c ∧ EvL ge e le m as cs | _, _ => False
theorem EvL.app : ∀ {as cs bs ds}, EvL ge e le m as cs → EvL ge e le m bs ds → EvL ge e le m (as ++ bs) (cs ++ ds)
  | [], [], _, _, _, g => g
  | _ :: _, _ :: _, _, _, h, g => ⟨h.1, h.2.app g⟩
  | [], _ :: _, _, _, h, _ => h.elim
  | _ :: _, [], _, _, h, _ => h.elim
theorem zeros_ok : ∀ {Ts : List Ty}, Ts.all scal = true → ∃ cs, EvL ge e le m (Ts.map zeroE) cs ∧ NL Ts cs
  | [], _ => ⟨[], trivial, trivial⟩
  | T :: Ts, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    obtain ⟨c, a, b⟩ := zero_ok h.1 (ge := ge) (e := e) (le := le) (m := m)
    obtain ⟨cs, as, bs⟩ := zeros_ok h.2; exact ⟨c :: cs, ⟨a, as⟩, b, bs⟩
theorem flds_ok (l : LR μ Γ s le) : ∀ {Fs os es vs}, Fs.all scal = true → fldsE Γ Fs os = some es → evL s os = some vs →
    ∃ cs, EvL ge e le m es cs ∧ NL Fs cs ∧ VL μ Fs vs cs
  | [], [], es, vs, _, c, d => by cases c; cases d; exact ⟨[], trivial, trivial, trivial⟩
  | [], _ :: _, _, _, _, c, _ => by cases c
  | _ :: _, [], _, _, _, c, _ => by cases c
  | T :: Fs, o :: os, es, vs, sc, c, d => by
    simp only [List.all_cons, Bool.and_eq_true] at sc
    simp only [fldsE] at c; split at c <;> cases c
    rename_i ex es' k1 k2
    unfold evL at d
    cases ev : evO s o with
    | none => rw [ev] at d; cases d
    | some v =>
      rw [ev] at d; simp only [Option.bind_some] at d
      cases ev2 : evL s os with
      | none => rw [ev2] at d; cases d
      | some vs' =>
        rw [ev2] at d; cases d
        obtain ⟨c, E, R, _, _⟩ := opE_ok (e := e) (ge := ge) (m := m) l k1 ev
        obtain ⟨cs, Es, N, V⟩ := flds_ok l sc.2 k2 ev2
        exact ⟨c :: cs, ⟨E, Es⟩, ⟨R.nrm sc.1, N⟩, R, V⟩
theorem slotE_ok {y : Nat} : ∀ {Ts : List Ty} {cs j}, NL Ts cs → (∀ i c, cs[i]? = some c → PTree.get (sid y (j + i)) le = some c) →
    EvL ge e le m (slotE y j Ts) cs
  | [], [], _, _, _ => trivial
  | T :: Ts, c :: cs, j, h, g => ⟨.eval_Etempvar _ _ _ (g 0 c rfl), slotE_ok h.2 fun i c h => by
      have := g (i + 1) c (by simpa using h); rwa [show j + (i + 1) = j + 1 + i by omega] at this⟩
  | [], _ :: _, _, h, _ => h.elim
  | _ :: _, [], _, h, _ => h.elim
theorem okE_all {t V} (h : okE (.enm t V) = true) : okI t = true ∧ (slots V).all scal = true := by
  simpa [okE, Bool.and_eq_true] using h
theorem agg_ok {h : Heap Val} (l : LR μ Γ s le) {t V r a es v} (o : okE (.enm t V) = true) (c : aggE Γ t V r = some (a, es))
    (d : evR h s r = some v) : ∃ ct cs, eval_expr ge e le m a ct ∧ EvL ge e le m es cs ∧ AR μ t V v ct cs := by
  obtain ⟨oi, oa⟩ := okE_all o
  cases r with
  | use o =>
    cases o with
    | copy y =>
      simp only [aggE] at c
      obtain ⟨g, c⟩ := ite_some c; cases c
      obtain ⟨rfl, nu⟩ := evO_copy d
      obtain ⟨ct, cs, g1, g2, A⟩ := l y _ g nu
      exact ⟨ct, cs, .eval_Etempvar _ _ _ g1, slotE_ok A.1 (fun i c h => by rw [Nat.zero_add]; exact g2 i c h), A⟩
    | _ => cases c
  | mk d' os =>
    simp only [aggE] at c; split at c <;> try cases c
    rename_i off Fs hv; split at c <;> try cases c
    rename_i es' k; obtain ⟨di, c⟩ := ite_some c; cases c
    cases ev : evL s os with
    | none => simp only [evR, ev] at d; cases d
    | some vs =>
      simp only [evR, ev] at d; cases d
      obtain ⟨pre, post, sl, len⟩ := vari_slots hv
      rw [Nat.zero_add] at len
      have oa' := oa
      rw [sl, List.all_append, List.all_append, Bool.and_eq_true, Bool.and_eq_true] at oa'
      obtain ⟨⟨o1, o2⟩, o3⟩ := oa'
      obtain ⟨c2, E2, N2, V2⟩ := flds_ok (ge := ge) (e := e) (m := m) l o2 k ev
      obtain ⟨c1, E1, N1⟩ := zeros_ok (ge := ge) (e := e) (le := le) (m := m) o1
      obtain ⟨c3, E3, N3⟩ := zeros_ok (ge := ge) (e := e) (le := le) (m := m) o3
      refine ⟨encI t d', c1 ++ c2 ++ c3, ?_, ?_, ?_, d', vs, off, Fs, rfl, di, rfl, hv, ?_⟩
      · unfold encI; split
        · exact .const_long _ _
        · exact .const_int _ _
      · rw [show (slots V).take off = pre by rw [sl, List.append_assoc, List.take_left' len],
          show (slots V).drop (off + Fs.length) = post by rw [sl, List.drop_left' (by simp; omega)]]
        exact (E1.app E2).app E3
      · rw [sl]; exact (N1.app N2).app N3
      · rw [List.append_assoc, List.drop_left' (by rw [N1.len, len])]; exact V2.app _
  | _ => cases c
end
end MIR.Cl
