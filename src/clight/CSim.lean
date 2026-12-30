-- SPDX-License-Identifier: Apache-2.0
/-
  The simulation: every step of a Core MIR module that isn't undefined behaviour is matched by at
  least one step of the Clight code.
-/
import CEval
import Layout
open FailKAT
namespace MIR.Cl
open MIR MIR.Calls
open CompCert4Lean.Foundation.Numbers.Rocq.Coq (zOfInt posOfNat posToNat positive Z intOfZ posToNat_posOfNat zOfInt_intOfZ)
open CompCert4Lean.Lib
open CompCert4Lean.Lib.Integers (ptrofs)
open CompCert4Lean.Lib.Maps
open CompCert4Lean.Lib.Coqlib (list_norepet list_disjoint)
open CompCert4Lean.Common.AST (ident cc_default memory_chunk)
open CompCert4Lean.Common.Values
open CompCert4Lean.Common.Memory (mem)
open CompCert4Lean.Common
open CompCert4Lean.Common.Events (E0 trace)
open CompCert4Lean.Cfrontend
open CompCert4Lean.Cfrontend.Clight hiding step
open CompCert4Lean.Cfrontend.Ctypes hiding fundef program
open CompCert4Lean.Cfrontend.Cop
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! ## Memory -/

/-- CompCert's binary integers as Lean's -/
abbrev toI (z : Z) : Int := intOfZ z
def lo (o : ptrofs) : Int := intOfZ (Integers.Ptrofs.unsigned o)
def sz (T : Ty) : Int := intOfZ (Memdata.size_chunk (ch T))
/-- different addresses are stored in different places -/
def Sep (μ : MemMap) : Prop := ∀ a a' b o T b' o' T', a ≠ a' → μ a = some (b, o, T) → μ a' = some (b', o', T') →
  b ≠ b' ∨ lo o + sz T ≤ lo o' ∨ lo o' + sz T' ≤ lo o
/-- bytes that belong to none of the cells in `D` -/
def Out (μ : MemMap) (D : Nat → Prop) (b : block) (i : Z) : Prop :=
  ∀ a o T, D a → μ a = some (b, o, T) → ¬ (lo o ≤ intOfZ i ∧ intOfZ i < lo o + sz T)
theorem lo_eofs {T : Ty} {n i : Nat} (s : esz T * n < 2 ^ 63) (h : i < n) : lo (eofs T Integers.Ptrofs.zero i) = esz T * i := by
  have : esz T * i ≤ esz T * n := Nat.mul_le_mul_left _ (by omega)
  have e : eofs T Integers.Ptrofs.zero i = Integers.WordCore.repr 64 (zOfInt ((esz T * i : Nat) : Int)) := by
    refine word_ext ?_
    show intOfZ (Integers.WordCore.unsigned (Integers.WordCore.repr 64 (CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.add
      (Integers.WordCore.unsigned (Integers.WordCore.repr 64 (zOfInt 0))) (Integers.WordCore.unsigned (Integers.WordCore.repr 64 (zOfInt (esz T * i))))))) = _
    rw [← zOfInt_intOfZ (CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.add _ _), u_repr, zadd, u_repr, u_repr]
    refine Eq.trans ?_ (u_repr 64 _).symm
    rw [Int.natCast_mul]; omega
  unfold lo; rw [e]
  refine (u_repr 64 _).trans ?_
  rw [Int.natCast_mul]; omega
theorem sz_ok {T : Ty} (o : scal T = true) : sz T = esz T := by
  cases T with
  | int t => rcases okI_cases o with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  | bool => rfl
  | ptr T => rfl
  | _ => cases o
theorem align_ok {T : Ty} (o : scal T = true) : intOfZ (Memdata.align_chunk (ch T)) = esz T := by
  cases T with
  | int t => rcases okI_cases o with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  | bool => rfl
  | ptr T => rfl
  | _ => cases o
/-- stack buffers: `n` slots of 8 bytes in block `b` -/
def BufOK (m : mem) (b : block) (n : Nat) : Prop :=
  ∀ i, (0 : Int) ≤ intOfZ i → intOfZ i < 8 * (n : Int) → Memory.Mem.perm m b i Memtype.Cur Memtype.Freeable
/-- what no step may break: blocks stay valid, buffers stay usable -/
def PB (m m' : mem) : Prop := ∀ b, Memory.Mem.valid_block m b → Memory.Mem.valid_block m' b ∧ ∀ n, BufOK m b n → BufOK m' b n
theorem PB.rfl' {m} : PB m m := fun _ v => ⟨v, fun _ h => h⟩
theorem PB.trans {a b c} (h : PB a b) (g : PB b c) : PB a c := fun x v =>
  ⟨(g x (h x v).1).1, fun n q => (g x (h x v).1).2 n ((h x v).2 n q)⟩
theorem store_PB {c m b o v m'} (st : Memory.Mem.store c m b o v = some m') : PB m m' := fun b' vb =>
  ⟨Memory.Mem.store_valid_block_1 _ _ _ _ _ _ st _ vb, fun n h i a z => Memory.Mem.perm_store_1 _ _ _ _ _ _ st _ _ _ _ (h i a z)⟩
/-- the cells of `h` are in `m`, and all other memory is as it was in `m0` -/
structure MemR (μ : MemMap) (D : Nat → Prop) (m0 : mem) (h : Heap Val) (m : mem) : Prop where
  cells : MR μ h m
  dom : ∀ a, h (.ptr a) ≠ none → D a
  frame : Memory.Mem.unchanged_on (Out μ D) m0 m
  -- the cells are older than any stack buffer
  old : ∀ a b o T, h (.ptr a) ≠ none → μ a = some (b, o, T) → Memory.Mem.valid_block m0 b
theorem MemR.init {μ D h m} (M : MR μ h m) (d : ∀ a, h (.ptr a) ≠ none → D a) : MemR μ D m h m where
  cells := M
  dom := d
  frame := Memory.Mem.unchanged_on_refl _ _
  old a b o T q k := by
    cases e : h (.ptr a) with
    | none => exact absurd e q
    | some v =>
      obtain ⟨b', o', T', k', sc, va, _⟩ := M a v e
      rw [k] at k'; cases k'
      refine Memory.Mem.perm_valid_block _ _ (Integers.Ptrofs.unsigned o) _ _ (va.1 _ ⟨?_, ?_⟩)
      · show intOfZ _ ≤ intOfZ _; exact Int.le_refl _
      · show intOfZ _ < intOfZ _; rw [zadd]
        have : sz T = esz T := sz_ok sc
        have p := (esz_P2 sc).pos
        unfold sz at this; omega
/-- changes to blocks that are younger than `m0` don't matter -/
theorem MemR.keep {μ D m0 h m m'} (M : MemR μ D m0 h m) (u : Memory.Mem.unchanged_on (fun b _ => Memory.Mem.valid_block m0 b) m m') :
    MemR μ D m0 h m' where
  cells a v g := by
    obtain ⟨b, o, T, k, sc, va, V⟩ := M.cells a v g
    have vb := M.old a b o T (by rw [g]; nofun) k
    refine ⟨b, o, T, k, sc, ⟨fun i hi => Memory.Mem.perm_unchanged_on _ _ _ _ _ _ _ u vb (va.1 i hi), va.2⟩, fun nu => ?_⟩
    obtain ⟨cv, l, r⟩ := V nu
    exact ⟨cv, Memory.Mem.load_unchanged_on _ _ _ _ _ _ _ u (fun _ _ => vb) l, r⟩
  dom := M.dom
  frame := by
    refine Memory.Mem.unchanged_on_implies (fun b i => Out μ D b i ∧ Memory.Mem.valid_block m0 b) _ _ _ ?_ fun b i q v => ⟨q, v⟩
    exact Memory.Mem.unchanged_on_trans _ _ _ _ (Memory.Mem.unchanged_on_implies _ _ _ _ M.frame fun b i q _ => q.1)
      (Memory.Mem.unchanged_on_implies _ _ _ _ u fun b i q _ => q.2)
  old := M.old
theorem store_ok {μ D m0 h m a v b o T cv} (S : Sep μ) (M : MemR μ D m0 h m) (k : μ a = some (b, o, T))
    (al : h (.ptr a) ≠ none) (sc : scal T = true) (r : VR μ T v cv) :
    ∃ m', Memory.Mem.storev (ch T) m (.Vptr b o) cv = some m' ∧ MemR μ D m0 (hset h a v) m' ∧ PB m m' := by
  cases q : h (.ptr a) with
  | none => exact absurd q al
  | some w =>
    obtain ⟨b1, o1, T1, k1, _, va, _⟩ := M.cells a w q
    rw [k] at k1; cases k1
    obtain ⟨m', st⟩ := Memory.Mem.valid_access_store m (ch T) b (Integers.Ptrofs.unsigned o) cv va
    refine ⟨m', st, ⟨fun a' v' g => ?_, fun a' g => ?_, ?_, fun a' b' o' T' g => M.old a' b' o' T' ?_⟩, store_PB st⟩
    · by_cases e : a' = a
      · subst e
        have : v = v' := by simpa [hset] using g
        subst this
        refine ⟨b, o, T, k, sc, Memory.Mem.store_valid_access_1 _ _ _ _ _ _ st _ _ _ _ va, fun _ => ⟨cv, ?_, r⟩⟩
        have := Memory.Mem.load_store_same _ _ _ _ _ _ st
        rw [ch_norm sc r] at this; exact this
      · have g' : h (.ptr a') = some v' := by simpa [hset, e] using g
        obtain ⟨b2, o2, T2, k2, s2, va2, V⟩ := M.cells a' v' g'
        refine ⟨b2, o2, T2, k2, s2, Memory.Mem.store_valid_access_1 _ _ _ _ _ _ st _ _ _ _ va2, fun nu => ?_⟩
        obtain ⟨c2, l2, r2⟩ := V nu
        refine ⟨c2, Eq.trans (Memory.Mem.load_store_other _ _ _ _ _ _ st _ _ _ ?_) l2, r2⟩
        rcases S a' a _ _ _ _ _ _ e k2 k with h | h | h
        · exact .inl h
        · refine .inr (.inl ?_); show intOfZ _ ≤ intOfZ _; rw [zadd]; exact h
        · refine .inr (.inr ?_); show intOfZ _ ≤ intOfZ _; rw [zadd]; exact h
    · by_cases e : a' = a
      · subst e; exact M.dom _ al
      · exact M.dom _ (by simpa [hset, e] using g)
    · refine Memory.Mem.unchanged_on_trans _ _ _ _ M.frame (Memory.Mem.store_unchanged_on _ _ _ _ _ _ _ st fun i hi out => ?_)
      refine out a o T (M.dom _ al) k ⟨hi.1, ?_⟩
      have : intOfZ i < intOfZ (CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.add (Integers.Ptrofs.unsigned o) (Memdata.size_chunk (ch T))) := hi.2
      rw [zadd] at this; exact this
    · intro q; refine g ?_
      by_cases e : a' = a
      · subst e; simp_all
      · simpa [hset, e] using q

/-! ## Locals -/
/-- `le'` differs from `le` at most in the temporaries of local `x` -/
def Off (x : Nat) (le le' : temp_env) : Prop :=
  ∀ i, (∀ b, i ≠ tid x b) → (∀ j, i ≠ sid x j) → PTree.get i le' = PTree.get i le
theorem Off.rfl' {x le} : Off x le le := fun _ _ _ => rfl
theorem Off.trans {x a b c} (h : Off x a b) (g : Off x b c) : Off x a c := fun i p q => (g i p q).trans (h i p q)
theorem Off.tid {x b cv le} : Off x le (PTree.set (Cl.tid x b) cv le) := fun i p _ => PTree.gso _ _ (p b)
theorem Off.sid {x j cv le} : Off x le (PTree.set (Cl.sid x j) cv le) := fun i _ q => PTree.gso _ _ (q j)
theorem Off.get {x y le le'} (h : Off x le le') (n : y ≠ x) :
    (∀ b, PTree.get (Cl.tid y b) le' = PTree.get (Cl.tid y b) le) ∧ ∀ j, PTree.get (Cl.sid y j) le' = PTree.get (Cl.sid y j) le :=
  ⟨fun b => h _ (fun b' q => n (tid_inj q).1) (fun j => tid_sid), fun j => h _ (fun b q => tid_sid q.symm) (fun j' q => n (sid_inj q).1)⟩
theorem Off.rid {x le le'} (h : Off x le le') : PTree.get rid le' = PTree.get rid le := h _ (fun b q => tid_rid q.symm) (fun j q => sid_rid q.symm)
/-- what a local holds depends only on its own temporaries -/
theorem LRx.same {μ le le' x v T} (h1 : ∀ b, PTree.get (tid x b) le' = PTree.get (tid x b) le)
    (h2 : ∀ j, PTree.get (sid x j) le' = PTree.get (sid x j) le) (h : LRx μ le x v T) : LRx μ le' x v T := by
  cases T <;> simp only [LRx, h1, h2] at h ⊢ <;> exact h
theorem LR.change {μ Γ s le le' x v} (l : LR μ Γ s le) (o : Off x le le') (h : ∀ T, Γ[x]? = some T → v ≠ .uninit → LRx μ le' x v T) :
    LR μ Γ (up s x v) le' := by
  intro y U gy nu
  by_cases e : y = x
  · subst e; simp only [up, if_true] at nu ⊢; exact h U gy nu
  · simp only [up, if_neg e] at nu ⊢
    exact (l y U gy nu).same (o.get e).1 (o.get e).2
theorem LRx.scal {μ le x v T cv} (sc : scal T = true) (g : PTree.get (tid x false) le = some cv) (r : VR μ T v cv) : LRx μ le x v T := by
  have : ∃ w, PTree.get (tid x false) le = some w ∧ VR μ T v w := ⟨cv, g, r⟩
  cases T <;> first | exact this | cases sc
theorem LR.set {μ Γ s le x T v cv} (l : LR μ Γ s le) (g : Γ[x]? = some T) (sc : Cl.scal T = true) (r : VR μ T v cv) :
    LR μ Γ (up s x v) (PTree.set (tid x false) cv le) :=
  l.change .tid fun U gu _ => by rw [g] at gu; cases gu; exact .scal sc (PTree.gss _ _ _) r
theorem LR.ovf {μ Γ s le x t n b} (l : LR μ Γ s le) (g : Γ[x]? = some (.ovf t)) (i : t.In n) :
    LR μ Γ (up s x (.pair (.int n) (.bool b))) (PTree.set (tid x true) (.Vint (I (bi b))) (PTree.set (tid x false) (encI t n) le)) :=
  l.change (Off.trans .tid .tid) fun U gu _ => by
    rw [g] at gu; cases gu
    exact ⟨n, b, rfl, i, (PTree.gso _ _ (fun q => by have := (tid_inj q).2; cases this)).trans (PTree.gss _ _ _), PTree.gss _ _ _⟩
theorem LR.off {μ Γ s le le' x} (l : LR μ Γ s le) (o : Off x le le') : LR μ Γ (up s x .uninit) le' := l.change o fun _ _ h => absurd rfl h
theorem LR.half {μ Γ s le x cv} (l : LR μ Γ s le) : LR μ Γ (up s x .uninit) (PTree.set (tid x false) cv le) := l.off .tid
theorem LR.dead {μ Γ s le x} (l : LR μ Γ s le) : LR μ Γ (up s x .uninit) le := l.off .rfl'
theorem LR.unit {μ Γ s le x v} (l : LR μ Γ s le) (g : Γ[x]? = some .unit) : LR μ Γ (up s x v) le :=
  l.change .rfl' fun U gu _ => by rw [g] at gu; cases gu; trivial
theorem evO_up {s : Loc'} {x v o} (u : uses x o = false) : evO (up s x v) o = evO s o := by
  cases o with
  | copy y => simp [uses] at u; simp only [evO, up, if_neg (Ne.symm u)]
  | fld y b => simp [uses] at u; simp only [evO, up, if_neg (Ne.symm u)]
  | vfld y d i => simp [uses] at u; simp only [evO, up, if_neg (Ne.symm u)]
  | const v => rfl
theorem evL_up {s : Loc'} {x v} : ∀ {os : List Opnd}, os.any (uses x) = false → evL (up s x v) os = evL s os
  | [], _ => rfl
  | o :: os, u => by
    simp only [List.any_cons, Bool.or_eq_false_iff] at u
    unfold evL; rw [evO_up u.1, evL_up u.2]
theorem evR_up {s : Loc'} {x v r h} (u : usesR x r = false) : evR h (up s x v) r = evR h s r := by
  cases r with
  | use o => exact evO_up u
  | mk d os => simp only [evR]; rw [evL_up u]
  | _ => cases u

/-! ## Steps -/
section
variable (xi : ExternalCalls.ExternalCalls) (ge : genv)
/-- `n` silent steps -/
inductive Steps : Nat → state → state → Prop
  | refl s : Steps 0 s s
  | step {n a b c} : step2 xi ge a E0 b → Steps n b c → Steps (n + 1) a c
variable {xi ge}
theorem Steps.trans {n k a b c} (h : Steps xi ge n a b) (g : Steps xi ge k b c) : Steps xi ge (n + k) a c := by
  induction h with
  | refl => simpa using g
  | step q _ ih => rw [Nat.add_right_comm]; exact .step q (ih g)
theorem Steps.one {a b} (h : step2 xi ge a E0 b) : Steps xi ge 1 a b := .step h (.refl _)
def Plus (xi : ExternalCalls.ExternalCalls) (ge : genv) (a b : state) : Prop := ∃ n, 0 < n ∧ Steps xi ge n a b
theorem Plus.cons {a b c} (h : step2 xi ge a E0 b) (g : Plus xi ge b c) : Plus xi ge a c :=
  let ⟨n, p, g⟩ := g; ⟨n + 1, by omega, .step h g⟩
theorem Plus.one {a b} (h : step2 xi ge a E0 b) : Plus xi ge a b := ⟨1, by decide, .one h⟩
theorem Plus.steps {n a b c} (h : Steps xi ge n a b) (g : Plus xi ge b c) : Plus xi ge a c :=
  let ⟨k, p, g⟩ := g; ⟨n + k, by omega, h.trans g⟩
theorem Plus.then {n a b c} (h : Plus xi ge a b) (g : Steps xi ge n b c) : Plus xi ge a c :=
  let ⟨k, p, h⟩ := h; ⟨k + n, by omega, h.trans g⟩

/-- Assigning the slots of `x`.  The new values must not depend on the temporaries of `x`. -/
theorem setS_ok {x cf k e m} : ∀ {es : List expr} {cs : List val} {j : Nat} {le : temp_env},
    (∀ le', Off x le le' → EvL ge e le' m es cs) →
    ∃ n le', Steps xi ge n (.State cf (setS x j es) k e le m) (.State cf .Sskip k e le' m) ∧ Off x le le' ∧
      (∀ b, PTree.get (tid x b) le' = PTree.get (tid x b) le) ∧ (∀ i, i < j → PTree.get (sid x i) le' = PTree.get (sid x i) le) ∧
      ∀ i c, cs[i]? = some c → PTree.get (sid x (j + i)) le' = some c
  | [], cs, j, le, h => ⟨0, le, .refl _, .rfl', fun _ => rfl, fun _ _ => rfl, fun i c q => by
      cases cs with
      | nil => simp at q
      | cons => exact (h le .rfl').elim⟩
  | a :: es, [], j, le, h => (h le .rfl').elim
  | a :: es, c :: cs, j, le, h => by
    obtain ⟨n, le', st, o, t, b, g⟩ := setS_ok (cf := cf) (k := k) (e := e) (m := m) (es := es) (cs := cs) (j := j + 1) (le := PTree.set (sid x j) c le)
      fun le' o => (h le' (Off.sid.trans o)).2
    refine ⟨1 + (1 + (1 + n)), le', (Steps.one (.step_seq _ _ _ _ _ _ _)).trans ((Steps.one (.step_set _ _ _ _ _ _ _ _ (h le .rfl').1)).trans
      ((Steps.one (.step_skip_seq _ _ _ _ _ _)).trans st)), Off.sid.trans o, fun b' => (t b').trans (PTree.gso _ _ tid_sid), fun i l =>
      (b i (by omega)).trans (PTree.gso _ _ fun q => by have := (sid_inj q).2; omega), fun i c' q => ?_⟩
    cases i with
    | zero => cases q; exact (b j (by omega)).trans (PTree.gss _ _ _)
    | succ i => rw [show j + (i + 1) = j + 1 + i by omega]; exact g i c' (by simpa using q)
/-- expressions that the translation puts into slots don't depend on another local -/
inductive Ind (x : Nat) : expr → Prop
  | tid {y b T} : y ≠ x → Ind x (.Etempvar (Cl.tid y b) T)
  | sid {y j T} : y ≠ x → Ind x (.Etempvar (Cl.sid y j) T)
  | long {n T} : Ind x (.Econst_long n T)
  | int {n T} : Ind x (.Econst_int n T)
theorem eval_temp {e : env} {le m i T c} (h : eval_expr ge e le m (.Etempvar i T) c) : PTree.get i le = some c := by
  cases h with
  | eval_Etempvar _ _ _ h => exact h
  | eval_Elvalue _ _ _ _ _ h _ => cases h
theorem Ind.ev {x a} (i : Ind x a) {e : env} {le le' m c} (o : Off x le le') (h : eval_expr ge e le m a c) : eval_expr ge e le' m a c := by
  cases i with
  | tid n => exact .eval_Etempvar _ _ _ (((o.get n).1 _).trans (eval_temp h))
  | sid n => exact .eval_Etempvar _ _ _ (((o.get n).2 _).trans (eval_temp h))
  | long =>
    cases h with
    | const_long => exact .const_long _ _
    | eval_Elvalue _ _ _ _ _ h _ => cases h
  | int =>
    cases h with
    | const_int => exact .const_int _ _
    | eval_Elvalue _ _ _ _ _ h _ => cases h
theorem EvL.off {x} {e : env} {le le' m} (o : Off x le le') : ∀ {es cs}, (∀ a ∈ es, Ind x a) → EvL ge e le m es cs → EvL ge e le' m es cs
  | [], [], _, _ => trivial
  | a :: es, c :: cs, i, h => ⟨(i a (.head _)).ev o h.1, h.2.off o fun b q => i b (.tail _ q)⟩
  | [], _ :: _, _, h => h.elim
  | _ :: _, [], _, h => h.elim
theorem slotE_ind {x y} (n : y ≠ x) : ∀ {Ts : List Ty} {j}, ∀ a ∈ slotE y j Ts, Ind x a
  | [], _, _, h => by cases h
  | T :: Ts, j, a, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact .sid n
    · exact slotE_ind n a h
theorem opE_ind {x Γ T o a} (u : uses x o = false) (c : opE Γ T o = some a) : Ind x a := by
  cases o with
  | copy y => obtain ⟨_, rfl⟩ := ite_some c; exact .tid (by simpa [uses, eq_comm] using u)
  | fld y b =>
    simp only [opE] at c; split at c <;> try cases c
    obtain ⟨_, rfl⟩ := ite_some c; exact .tid (by simpa [uses, eq_comm] using u)
  | vfld y d i =>
    simp only [opE] at c; split at c <;> try cases c
    split at c <;> try cases c
    obtain ⟨_, rfl⟩ := ite_some c; exact .sid (by simpa [uses, eq_comm] using u)
  | const w =>
    cases w with
    | int n =>
      cases T with
      | int t => obtain ⟨_, rfl⟩ := ite_some c; split; exact .long; exact .int
      | _ => cases c
    | bool b => obtain ⟨_, rfl⟩ := ite_some c; exact .int
    | _ => cases c
theorem fldsE_ind {x Γ} : ∀ {Fs os es}, os.any (uses x) = false → fldsE Γ Fs os = some es → ∀ a ∈ es, Ind x a
  | [], [], _, _, c, _, h => by cases c; cases h
  | [], _ :: _, _, _, c, _, _ => by cases c
  | _ :: _, [], _, _, c, _, _ => by cases c
  | T :: Fs, o :: os, es, u, c, a, h => by
    simp only [List.any_cons, Bool.or_eq_false_iff] at u
    simp only [fldsE] at c; split at c <;> cases c
    rename_i ex es' k1 k2
    rcases List.mem_cons.1 h with rfl | h
    · exact opE_ind u.1 k1
    · exact fldsE_ind u.2 k2 a h
theorem zeroE_ind {x} : ∀ T, Ind x (zeroE T)
  | .int t => by show Ind x (if t.bits = 64 then .Econst_long (L 0) (cI t) else .Econst_int (I 0) (cI t)); split; exact .long; exact .int
  | .bool => .int
  | .ptr _ => .long | .ovf _ => .long | .unit => .long | .arr _ _ => .long | .fnil => .long | .fcons _ _ => .long
  | .enm _ _ => .long | .vnil => .long | .vcons _ _ _ => .long
theorem aggE_ind {x Γ t V r a es} (u : usesR x r = false) (c : aggE Γ t V r = some (a, es)) : Ind x a ∧ ∀ b ∈ es, Ind x b := by
  cases r with
  | use o =>
    cases o with
    | copy y =>
      obtain ⟨_, c⟩ := ite_some c; cases c
      have n : y ≠ x := by simpa [usesR, uses, eq_comm] using u
      exact ⟨.tid n, slotE_ind n⟩
    | _ => cases c
  | mk d os =>
    simp only [aggE] at c; split at c <;> try cases c
    split at c <;> try cases c
    rename_i es' k; obtain ⟨_, c⟩ := ite_some c; cases c
    refine ⟨by split; exact .long; exact .int, fun b h => ?_⟩
    simp only [List.mem_append, List.mem_map] at h
    rcases h with (⟨_, _, rfl⟩ | h) | ⟨_, _, rfl⟩
    · exact zeroE_ind _
    · exact fldsE_ind u k b h
    · exact zeroE_ind _
  | _ => cases c
/-- an enum value in the temporaries of `x` -/
theorem AR.locs {μ : MemMap} {x le t V v ct cs} (g : PTree.get (tid x false) le = some ct) (gs : ∀ i c, cs[i]? = some c → PTree.get (sid x (0 + i)) le = some c)
    (A : AR μ t V v ct cs) : LRx μ le x v (.enm t V) := ⟨ct, cs, g, fun j c h => by have := gs j c h; rwa [Nat.zero_add] at this, A⟩

theorem ite_some' {α} {p : Prop} [Decidable p] {a : Option α} {b : α} (h : (if p then a else none) = some b) : p ∧ a = some b := by
  split at h
  · exact ⟨‹_›, h⟩
  · cases h
/-- **Statements.** -/
theorem stmt_ok {μ D m0} (S : Sep μ) {Γ s le h m st ss' rest cf k h' s'} {e : env} (l : LR μ Γ s le) (M : MemR μ D m0 h m)
    (c : stmtE Γ st = some ss') (d : stepS st h s = some (h', s')) :
    ∃ le' m', Plus xi ge (.State cf (.Ssequence ss' rest) k e le m) (.State cf rest k e le' m') ∧
      LR μ Γ s' le' ∧ MemR μ D m0 h' m' ∧ PTree.get rid le' = PTree.get rid le ∧ PB m m' := by
  have wrap : ∀ {le' m'}, Plus xi ge (.State cf ss' (.Kseq rest k) e le m) (.State cf .Sskip (.Kseq rest k) e le' m') →
      Plus xi ge (.State cf (.Ssequence ss' rest) k e le m) (.State cf rest k e le' m') := by
    intro le' m' ⟨n, p, q⟩
    exact ⟨1 + n + 1, by omega, ((Steps.one (.step_seq _ _ _ _ _ _ _)).trans q).trans (.one (.step_skip_seq _ _ _ _ _ _))⟩
  have skip : ss' = .Sskip → Plus xi ge (.State cf (.Ssequence ss' rest) k e le m) (.State cf rest k e le m) := by
    rintro rfl
    exact .cons (.step_seq _ _ _ _ _ _ _) (.one (.step_skip_seq _ _ _ _ _ _))
  cases st with
  | dead x => cases c; cases d; exact ⟨le, m, skip rfl, l.dead, M, rfl, .rfl'⟩
  | store p o =>
    simp only [stmtE] at c; split at c <;> try cases c
    rename_i T g; split at c <;> try cases c
    rename_i sc
    cases k1 : opE Γ T o with
    | none => rw [k1] at c; cases c
    | some ex =>
      rw [k1] at c; cases c
      cases q : s p <;> simp only [stepS, q] at d <;> try cases d
      rename_i a
      cases al : h (.ptr a) with
      | none => rw [al] at d; cases d
      | some w =>
        rw [al] at d; simp only [Option.bind_some] at d
        cases ev : evO s o with
        | none => rw [ev] at d; cases d
        | some v =>
          rw [ev] at d; cases d
          obtain ⟨cv, E, R, ty, _⟩ := opE_ok (e := e) (ge := ge) (m := m) l k1 ev
          have r := l p _ g (by rw [q]; nofun)
          rw [q] at r; obtain ⟨cp, G, b, ofs, k2, rfl⟩ := r
          obtain ⟨m', st, M', pb⟩ := store_ok S M (k2.cell sc) (by rw [al]; nofun) sc R
          exact ⟨le, m', wrap (.one (.step_assign _ _ _ _ _ _ _ _ _ _ _ _ _ (.eval_Ederef _ _ _ _ (.eval_Etempvar _ _ _ G)) E
            (by rw [ty]; exact cast_same sc R m) (.assign_loc_value _ _ _ (mode sc) st))), l, M', rfl, pb⟩
  | set x r =>
    by_cases ho : ∃ op t a b, r = .ovf op t a b
    · obtain ⟨op, t, a, b, rfl⟩ := ho
      simp only [stmtE] at c; split at c <;> try cases c
      rename_i h1; obtain ⟨g, o, ua, ub⟩ := h1
      split at c <;> try cases c
      rename_i cc ea eb k1 ca cb
      cases fl : flagE op t (wid (.int t) ea) (wid (.int t) eb) with
      | none => rw [fl] at c; cases c
      | some f =>
        rw [fl] at c; cases c
        cases rr : evR h s (.ovf op t a b) with
        | none => simp only [stepS, rr] at d; cases d
        | some v =>
          simp only [stepS, rr] at d; cases d
          obtain ⟨u, w, da, db, dd⟩ := bind2 rr
          obtain ⟨xa, Ea, Ra, ta, sa⟩ := opE_ok (e := e) (ge := ge) (m := m) l ca da
          obtain ⟨xb, Eb, Rb, tb, sb⟩ := opE_ok (e := e) (ge := ge) (m := m) l cb db
          obtain ⟨x1, y1, rfl, rfl, ix, iy, _⟩ := ints Ra Rb
          simp only [evOvf] at dd
          cases ar : arith op x1 y1 with
          | none => rw [ar] at dd; cases dd
          | some n =>
            rw [ar] at dd; cases dd
            have V : ∃ cv, eval_expr ge e le m (.Ecast (bin cc t.sg (wid (.int t) ea) (wid (.int t) eb)) (cI t)) cv ∧ cv = encI t (t.wrap n) := by
              obtain ⟨n1, q, _, Wa, sa⟩ := wid_ok Ea Ra ta sa rfl; cases q
              obtain ⟨n1, q, _, Wb, sb⟩ := wid_ok Eb Rb tb sb rfl; cases q
              have d2 : evBin op t (.int x1) (.int y1) = some (.int (t.wrap n)) := by
                cases op <;> cases ar <;> rfl
              obtain ⟨cv, E, R⟩ := ar_ok (μ := μ) o ix iy k1 d2 Wa Wb sa sb
              exact ⟨cv, E, R.2⟩
            obtain ⟨_, E1, rfl⟩ := V
            have l' : LR μ Γ (up s x .uninit) (PTree.set (tid x false) (encI t (t.wrap n)) le) := l.half
            obtain ⟨xa, Ea, Ra, ta, sa⟩ := opE_ok (e := e) (ge := ge) (m := m) l' ca ((evO_up ua).trans da)
            obtain ⟨xb, Eb, Rb, tb, sb⟩ := opE_ok (e := e) (ge := ge) (m := m) l' cb ((evO_up ub).trans db)
            obtain ⟨n1, q, _, Wa, sa⟩ := wid_ok Ea Ra ta sa rfl; cases q
            obtain ⟨n1, q, _, Wb, sb⟩ := wid_ok Eb Rb tb sb rfl; cases q
            obtain ⟨E2, t2⟩ := flag_ok o ix iy fl ar Wa Wb sa sb
            exact ⟨_, m, wrap (.cons (.step_seq _ _ _ _ _ _ _) (.cons (.step_set _ _ _ _ _ _ _ _ E1)
              (.cons (.step_skip_seq _ _ _ _ _ _) (.one (.step_set _ _ _ _ _ _ _ _ (toB E2 t2)))))), l.ovf g (wrap_In o _), M, (Off.trans .tid .tid : Off x _ _).rid, .rfl'⟩
    · have c' : (match Γ[x]? with
          | some .unit => match (generalizing := false) r with | .use (.const .unit) => some .Sskip | _ => none
          | some (.enm t V) =>
            if okE (.enm t V) ∧ usesR x r = false then
              (aggE Γ t V r).map fun p => .Ssequence (.Sset (tid x false) p.1) (setS x 0 p.2)
            else none
          | some T => if scal T then (rvE Γ T r).map (.Sset (tid x false)) else none
          | none => none) = some ss' := by
        cases r <;> first | exact absurd ⟨_, _, _, _, rfl⟩ ho | (simp only [stmtE] at c ⊢; exact c)
      cases rr : evR h s r with
      | none => simp only [stepS, rr] at d; cases d
      | some v =>
        simp only [stepS, rr] at d; cases d
        split at c'
        · rename_i g
          split at c' <;> cases c'
          exact ⟨le, m, skip rfl, l.unit g, M, rfl, .rfl'⟩
        · rename_i t V g
          obtain ⟨⟨o, u⟩, c'⟩ := ite_some' c'
          cases k1 : aggE Γ t V r with
          | none => rw [k1] at c'; cases c'
          | some p =>
            rw [k1] at c'; cases c'
            obtain ⟨a, es⟩ := p
            obtain ⟨ct, cs, E, Es, A⟩ := agg_ok (e := e) (ge := ge) (m := m) l o k1 rr
            obtain ⟨_, ies⟩ := aggE_ind u k1
            obtain ⟨n, le', st, of, t1, _, g2⟩ := setS_ok (xi := xi) (ge := ge) (cf := cf) (k := .Kseq rest k) (e := e) (m := m) (x := x) (es := es) (cs := cs) (j := 0)
              (le := PTree.set (tid x false) ct le) fun le' of => Es.off (Off.trans .tid of) ies
            have of' : Off x le le' := Off.trans .tid of
            exact ⟨le', m, wrap (.cons (.step_seq _ _ _ _ _ _ _) (.cons (.step_set _ _ _ _ _ _ _ _ E)
              (Plus.then (.one (.step_skip_seq _ _ _ _ _ _)) st))),
              l.change of' fun U gu _ => by rw [g] at gu; cases gu; exact A.locs ((t1 false).trans (PTree.gss _ _ _)) g2, M, of'.rid, .rfl'⟩
        · rename_i T _ _ g
          split at c' <;> try cases c'
          rename_i sc
          cases k1 : rvE Γ T r with
          | none => rw [k1] at c'; cases c'
          | some ex =>
            rw [k1] at c'; cases c'
            obtain ⟨cv, E, R⟩ := rvE_ok (e := e) (ge := ge) l M.cells sc k1 rr
            exact ⟨_, m, wrap (.one (.step_set _ _ _ _ _ _ _ _ E)), l.set g sc R, M, (Off.tid : Off x _ _).rid, .rfl'⟩
        · cases c'
end

/-! ## Labels -/

/-- the statement contains no label -/
def noLab (s : statement) : Prop := ∀ l k, find_label l s k = none
theorem noLab.seq {a b} (h : noLab a) (g : noLab b) : noLab (.Ssequence a b) := fun l k => by
  unfold find_label; rw [h, g]
theorem noLab.ite {c a b} (h : noLab a) (g : noLab b) : noLab (.Sifthenelse c a b) := fun l k => by
  unfold find_label; rw [h, g]
theorem noLab.set {x a} : noLab (.Sset x a) := fun l k => by unfold find_label; rfl
theorem noLab.assign {x a} : noLab (.Sassign x a) := fun l k => by unfold find_label; rfl
theorem noLab.skip : noLab .Sskip := fun l k => by unfold find_label; rfl
theorem noLab.goto {x} : noLab (.Sgoto x) := fun l k => by unfold find_label; rfl
theorem noLab.ret {x} : noLab (.Sreturn x) := fun l k => by unfold find_label; rfl
theorem noLab.call {x a b} : noLab (.Scall x a b) := fun l k => by unfold find_label; rfl
theorem setS_noLab {x} : ∀ {es j}, noLab (setS x j es)
  | [], _ => .skip | _ :: _, _ => .seq .set setS_noLab
theorem storeS_noLab : ∀ {Ts j}, noLab (storeS j Ts)
  | [], _ => .skip | _ :: _, _ => .seq .assign storeS_noLab
theorem aftE_noLab {N R d l} : noLab (aftE N R d l) := by
  unfold aftE; split
  · exact .goto
  · exact .seq setS_noLab .goto
theorem map_some {α β} {f : α → β} {o : Option α} {b} (h : o.map f = some b) : ∃ a, o = some a ∧ b = f a := by
  cases o <;> cases h; exact ⟨_, rfl, rfl⟩
theorem stmtE_noLab {Γ st s} (c : stmtE Γ st = some s) : noLab s := by
  cases st with
  | dead => cases c; exact .skip
  | store p o =>
    simp only [stmtE] at c; split at c <;> try cases c
    split at c <;> try cases c
    obtain ⟨_, _, rfl⟩ := map_some c; exact .assign
  | set x r =>
    by_cases ho : ∃ op t a b, r = .ovf op t a b
    · obtain ⟨op, t, a, b, rfl⟩ := ho
      simp only [stmtE] at c; split at c <;> try cases c
      split at c <;> try cases c
      obtain ⟨_, _, rfl⟩ := map_some c; exact .seq .set .set
    · have c' : (match Γ[x]? with
          | some .unit => match (generalizing := false) r with | .use (.const .unit) => some .Sskip | _ => none
          | some (.enm t V) =>
            if okE (.enm t V) ∧ usesR x r = false then
              (aggE Γ t V r).map fun p => .Ssequence (.Sset (tid x false) p.1) (setS x 0 p.2)
            else none
          | some T => if scal T then (rvE Γ T r).map (.Sset (tid x false)) else none
          | none => none) = some s := by
        cases r <;> first | exact absurd ⟨_, _, _, _, rfl⟩ ho | (simp only [stmtE] at c ⊢; exact c)
      split at c'
      · split at c' <;> cases c'; exact .skip
      · obtain ⟨_, c'⟩ := ite_some' c'
        obtain ⟨_, _, rfl⟩ := map_some c'; exact .seq .set setS_noLab
      · split at c' <;> try cases c'
        obtain ⟨_, _, rfl⟩ := map_some c'; exact .set
      · cases c'
theorem switchE_noLab {P sg e o} (hP : noLab P) : ∀ {ts s}, switchE P sg e o ts = some s → noLab s
  | [], s, c => by cases o <;> cases c <;> first | exact .goto | exact hP
  | (m, l) :: ts, s, c => by
    unfold switchE at c
    by_cases i : (if sg then i64 else u64).In m
    · rw [if_pos i] at c
      obtain ⟨a, k, rfl⟩ := map_some c; exact .ite .goto (switchE_noLab hP k)
    · rw [if_neg i] at c; cases c
theorem termE_noLab {P Sg Γ R t s} (hP : noLab P) (c : termE P Sg Γ R t = some s) : noLab s := by
  cases t with
  | goto => cases c; exact .goto
  | switch o ts other =>
    simp only [termE] at c; split at c <;> try cases c
    split at c <;> try cases c
    split at c <;> try cases c
    exact switchE_noLab hP c
  | ret =>
    simp only [termE] at c; split at c
    · cases c; exact .ret
    · split at c
      · cases c; exact .ret
      · split at c <;> cases c; exact .seq storeS_noLab .ret
  | assert o e l =>
    obtain ⟨a, k, rfl⟩ := map_some c
    split <;> first | exact .ite .goto hP | exact .ite hP .goto
  | call f as d ty l =>
    simp only [termE] at c; split at c <;> try cases c
    split at c <;> try cases c
    split at c <;> cases c
    exact .seq .call aftE_noLab
  | unreachable => cases c; exact hP
theorem seqE_noLab {Γ t} (ht : noLab t) : ∀ {ss s}, seqE Γ t ss = some s → noLab s
  | [], s, c => by cases c; exact ht
  | i :: ss, s, c => by
    simp only [seqE] at c; split at c <;> cases c
    rename_i a b k1 k2; exact .seq (stmtE_noLab k1) (seqE_noLab ht k2)
theorem blockE_noLab {P Sg Γ R b s} (hP : noLab P) (c : blockE P Sg Γ R b = some s) : noLab s := by
  simp only [blockE] at c; split at c <;> try cases c
  rename_i k; exact seqE_noLab (termE_noLab hP k) c
theorem fl_seq (l : label) (a b : statement) (k : cont) : find_label l (.Ssequence a b) k =
    match find_label l a (.Kseq b k) with | some r => some r | none => find_label l b k := by
  conv => lhs; unfold find_label
  cases find_label l a (.Kseq b k) <;> rfl
theorem fl_here (l : label) (a : statement) (k : cont) : find_label l (.Slabel l a) k = some (a, k) := by
  conv => lhs; unfold find_label
  cases CompCert4Lean.Common.AST.ident_eq l l with
  | left h => rfl
  | right h => exact absurd rfl h
theorem fl_other {l l' : label} (n : l ≠ l') (a : statement) (k : cont) :
    find_label l (.Slabel l' a) k = find_label l a k := by
  conv => lhs; unfold find_label
  cases CompCert4Lean.Common.AST.ident_eq l l' with
  | left h => exact absurd h n
  | right h => rfl
theorem lab_inj {a b} (h : lab a = lab b) : a = b := pos_inj h
/-- a jump to label `l` lands at block `l` -/
theorem find_block {P Sg Γ R} (hP : noLab P) : ∀ {bs n B i b}, bodyE P Sg Γ R n bs = some B → bs[i]? = some b → ∀ k,
    ∃ s k', blockE P Sg Γ R b = some s ∧ find_label (lab (n + i)) B k = some (s, k') ∧ call_cont k' = call_cont k
  | [], n, B, i, b, c, g, k => by simp at g
  | b0 :: bs, n, B, i, b, c, g, k => by
    simp only [bodyE] at c; split at c <;> cases c
    rename_i a r k1 k2
    cases i with
    | zero =>
      simp at g; subst g
      refine ⟨a, .Kseq r k, k1, ?_, rfl⟩
      refine (fl_seq _ _ _ _).trans ?_
      rw [Nat.add_zero, fl_here]
    | succ i =>
      obtain ⟨s, k', q1, q2, q3⟩ := find_block hP k2 (by simpa using g) k
      refine ⟨s, k', q1, ?_, q3⟩
      refine (fl_seq _ _ _ _).trans ?_
      have : find_label (lab (n + (i + 1))) (.Slabel (lab n) a) (.Kseq r k) = none := by
        refine (fl_other (fun h => ?_) _ _).trans ?_
        · have := lab_inj h; omega
        exact blockE_noLab hP k1 _ _
      rw [this, show n + (i + 1) = n + 1 + i by omega]; exact q2

/-! ## Function entry -/
/-- names of the temporaries of local `x` -/
def Of (x : Nat) (i : ident) : Prop := i = tid x false ∨ ∃ j, i = sid x j
theorem slotD_names {x} : ∀ {Ts : List Ty} {j i}, i ∈ var_names (slotD x j Ts) → ∃ k, j ≤ k ∧ i = sid x k
  | [], _, _, h => by simp [slotD, var_names] at h
  | T :: Ts, j, i, h => by
    simp only [slotD, var_names, List.map_cons, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨j, Nat.le_refl _, rfl⟩
    · obtain ⟨k, a, b⟩ := slotD_names (Ts := Ts) h; exact ⟨k, by omega, b⟩
theorem names_app (a b : List (ident × type)) : var_names (a ++ b) = var_names a ++ var_names b := List.map_append
theorem params_names : ∀ {ps n x}, x ∈ var_names (paramsE n ps) → ∃ i, n ≤ i ∧ i < n + ps.length ∧ Of i x
  | [], n, x, h => by simp [paramsE, var_names] at h
  | T :: ps, n, x, h => by
    rw [paramsE, show ∀ a (l : List (ident × type)), var_names (a :: l) = a.1 :: var_names l from fun _ _ => rfl, names_app, List.mem_cons, List.mem_append] at h
    rcases h with rfl | h | h
    · exact ⟨n, Nat.le_refl _, by simp, .inl rfl⟩
    · obtain ⟨k, _, e⟩ := slotD_names h; exact ⟨n, Nat.le_refl _, by simp, .inr ⟨k, e⟩⟩
    · obtain ⟨i, a, b, c⟩ := params_names (ps := ps) h; exact ⟨i, by omega, by simp; omega, c⟩
theorem slotD_norep {x} {rest : List (ident × type)} (h : ∀ i ∈ var_names rest, ∀ j, i ≠ sid x j) (g : list_norepet (var_names rest)) :
    ∀ (Ts : List Ty) (j : Nat), list_norepet (var_names (slotD x j Ts ++ rest))
  | [], _ => g
  | T :: Ts, j => .cons _ (fun q => by
      have q : sid x j ∈ var_names (slotD x (j + 1) Ts ++ rest) := q
      rw [names_app, List.mem_append] at q
      rcases q with q | q
      · obtain ⟨k, a, b⟩ := slotD_names q; have := (sid_inj b).2; omega
      · exact h _ q j rfl) (slotD_norep h g Ts (j + 1))
theorem Of.inj {x y i} (h : Of x i) (g : Of y i) : x = y := by
  rcases h with rfl | ⟨j, rfl⟩ <;> rcases g with g | ⟨k, g⟩
  · exact (tid_inj g).1
  · exact absurd g tid_sid
  · exact absurd g.symm tid_sid
  · exact (sid_inj g).1
theorem Of.rid {x i} (h : Of x i) : i ≠ rid := by rcases h with rfl | ⟨j, rfl⟩; exact tid_rid; exact sid_rid
theorem params_norep : ∀ ps n, list_norepet (var_names (paramsE n ps))
  | [], n => .nil _
  | T :: ps, n => .cons _ (fun h => by
      have h : tid n false ∈ var_names (slotD n 0 (slots T) ++ paramsE (n + 1) ps) := h
      rw [names_app, List.mem_append] at h
      rcases h with h | h
      · obtain ⟨k, _, e⟩ := slotD_names h; exact tid_sid e
      · obtain ⟨i, a, b, c⟩ := params_names (ps := ps) h; have := Of.inj (.inl rfl) c; omega)
    (slotD_norep (fun i q j e => by
      obtain ⟨k, a, b, c⟩ := params_names (ps := ps) q; have := Of.inj c (.inr ⟨j, e⟩); omega) (params_norep ps (n + 1)) _ _)
theorem hidP_norep {R n ps} : list_norepet (var_names (hidP R ++ paramsE n ps)) := by
  unfold hidP; split
  · exact params_norep _ _
  · exact .cons _ (fun h => by obtain ⟨i, _, _, c⟩ := params_names h; exact c.rid rfl) (params_norep _ _)
theorem slotD_types {x} : ∀ (Ts : List Ty) (j : Nat), (slotD x j Ts).map Prod.snd = Ts.map cT
  | [], _ => rfl
  | T :: Ts, j => by simp only [slotD, List.map_cons, slotD_types Ts]
theorem params_types : ∀ ps n, type_of_params (paramsE n ps) = ps.flatMap cTs
  | [], n => rfl
  | T :: ps, n => by
    have := params_types ps (n + 1)
    unfold type_of_params at this ⊢
    simp only [paramsE, List.map_cons, List.map_append, slotD_types, this, List.flatMap_cons, cTs, List.cons_append]
theorem hid_types (R : Ty) (n ps) : type_of_params (hidP R ++ paramsE n ps) = hidT R ++ ps.flatMap cTs := by
  have := params_types ps n
  unfold type_of_params at this ⊢
  unfold hidP hidT; split <;> simp [this]
theorem tempsOf_names {x T i} (h : i ∈ var_names (tempsOf x T)) : (∃ b, i = tid x b) ∨ ∃ j, i = sid x j := by
  have key : i ∈ var_names ((tid x false, cT T) :: slotD x 0 (slots T)) → (∃ b, i = tid x b) ∨ ∃ j, i = sid x j := fun h => by
    rcases List.mem_cons.1 h with h | h
    · exact .inl ⟨_, h⟩
    · obtain ⟨j, _, e⟩ := slotD_names h; exact .inr ⟨j, e⟩
  cases T with
  | ovf t => simp [tempsOf, var_names] at h; rcases h with h | h <;> exact .inl ⟨_, h⟩
  | unit => simp [tempsOf, var_names] at h
  | _ => exact key h
theorem temps_names {F i} (h : i ∈ var_names (temps F)) : ∃ x, ((∃ b, i = tid x b) ∨ ∃ j, i = sid x j) ∧ (x = 0 ∨ F.fn.nargs < x) := by
  simp only [var_names, temps, List.map_flatMap, List.mem_flatMap, List.mem_filter] at h
  obtain ⟨p, ⟨_, q⟩, r⟩ := h
  exact ⟨_, tempsOf_names r, by simpa using q⟩
/-- the arguments of a call match in both languages, for arguments that are scalars -/
def Args (μ : MemMap) : List Ty → List Val → List val → Prop
  | [], [], [] => True
  | T :: Ts, v :: vs, cv :: cvs => VR μ T v cv ∧ Args μ Ts vs cvs
  | _, _, _ => False
/-- a value of type `T`, passed as `c` and then the slots `cs` -/
def VRs (μ : MemMap) (T : Ty) (v : Val) (c : val) (cs : List val) : Prop :=
  match T with | .enm t V => AR μ t V v c cs | T => cs = [] ∧ VR μ T v c
/-- the same for arguments of any type -/
def ArgsV (μ : MemMap) : List Ty → List Val → List val → Prop
  | [], [], cvs => cvs = []
  | T :: Ts, v :: vs, cvs => ∃ c cs rest, cvs = c :: (cs ++ rest) ∧ cs.length = (slots T).length ∧ VRs μ T v c cs ∧ ArgsV μ Ts vs rest
  | _, _, _ => False
theorem Args.toV {μ : MemMap} : ∀ {ps vs cvs}, Args μ ps vs cvs → ArgsV μ ps vs cvs
  | [], [], [], _ => rfl
  | T :: _, v :: _, c :: cvs, h => by
    have r := h.1
    refine ⟨c, [], cvs, rfl, ?_, ?_, h.2.toV⟩
    · cases T <;> first | rfl | exact r.elim
    · cases T <;> first | exact ⟨rfl, r⟩ | exact r.elim
  | [], [], _ :: _, h => h.elim
  | [], _ :: _, _, h => h.elim
  | _ :: _, [], _, h => h.elim
  | _ :: _, _ :: _, [], h => h.elim
theorem VRs.locs {μ : MemMap} {x le T v c cs} (val : valT T = true) (g : PTree.get (tid x false) le = some c)
    (gs : ∀ i c, cs[i]? = some c → PTree.get (sid x (0 + i)) le = some c) (r : VRs μ T v c cs) : LRx μ le x v T := by
  by_cases h : ∃ t V, T = .enm t V
  · obtain ⟨t, V, rfl⟩ := h; exact AR.locs g gs r
  · have sc : scal T = true := by
      unfold valT at val; rw [Bool.or_eq_true] at val
      rcases val with q | q
      · exact q
      · cases T <;> first | (cases q; done) | exact absurd ⟨_, _, rfl⟩ h
    refine .scal sc g ?_
    cases T <;> first | exact r.2 | exact absurd ⟨_, _, rfl⟩ h
theorem scal_slots {T : Ty} (sc : scal T = true) : slots T = [] := by cases T <;> first | rfl | cases sc
theorem VR.toVs {μ : MemMap} {T v c} (sc : scal T = true) (r : VR μ T v c) : VRs μ T v c [] := by cases T <;> first | exact ⟨rfl, r⟩ | cases sc
theorem VRs.len {μ : MemMap} {T v c cs} (val : valT T = true) (r : VRs μ T v c cs) : cs.length = (slots T).length ∧ (slots T).all scal = true := by
  cases T with
  | enm t V =>
    have o : okE (.enm t V) = true := val
    exact ⟨r.1.len, (okE_all o).2⟩
  | _ => first | exact ⟨by rw [r.1]; rfl, rfl⟩ | cases val
/-- the slots of one parameter -/
theorem bind_slots {x} {rest : List (ident × type)} {ds : List val} (Ts : List Ty) : ∀ (cs : List val) (j : Nat) (le0 : temp_env), cs.length = Ts.length →
    ∃ le1, bind_parameter_temps (slotD x j Ts ++ rest) (cs ++ ds) le0 = bind_parameter_temps rest ds le1 ∧ Off x le0 le1 ∧
      (∀ b, PTree.get (tid x b) le1 = PTree.get (tid x b) le0) ∧ (∀ i, i < j → PTree.get (sid x i) le1 = PTree.get (sid x i) le0) ∧
      ∀ i c, cs[i]? = some c → PTree.get (sid x (j + i)) le1 = some c := by
  induction Ts with
  | nil =>
    intro cs j le0 h
    obtain rfl : cs = [] := List.length_eq_zero_iff.1 h
    exact ⟨le0, rfl, .rfl', fun _ => rfl, fun _ _ => rfl, fun i c q => by simp at q⟩
  | cons T Ts ih =>
    intro cs j le0 h
    cases cs with
    | nil => cases h
    | cons c cs =>
      obtain ⟨le1, a, o, t, b, g⟩ := ih cs (j + 1) (PTree.set (sid x j) c le0) (Nat.succ.inj h)
      refine ⟨le1, (show bind_parameter_temps ((sid x j, cT T) :: (slotD x (j + 1) Ts ++ rest)) (c :: (cs ++ ds)) le0 = _ from a), Off.sid.trans o, fun b' => (t b').trans (PTree.gso _ _ tid_sid), fun i l =>
        (b i (by omega)).trans (PTree.gso _ _ fun q => by have := (sid_inj q).2; omega), fun i c' q => ?_⟩
      cases i with
      | zero => rw [List.getElem?_cons_zero] at q; cases q; exact (b j (by omega)).trans (PTree.gss _ _ _)
      | succ i => rw [show j + (i + 1) = j + 1 + i by omega]; exact g i c' (by simpa using q)
/-- parameters hold the arguments on entry -/
theorem bind_ok {μ : MemMap} : ∀ {ps vs cvs}, ArgsV μ ps vs cvs → ∀ n (le0 : temp_env),
    ∃ le, bind_parameter_temps (paramsE n ps) cvs le0 = some le ∧
      (∀ i T v, ps[i]? = some T → vs[i]? = some v → ∃ c cs, VRs μ T v c cs ∧ PTree.get (tid (n + i) false) le = some c ∧
        ∀ j c, cs[j]? = some c → PTree.get (sid (n + i) (0 + j)) le = some c) ∧
      (∀ i, (∀ x, n ≤ x → x < n + ps.length → ¬ Of x i) → PTree.get i le = PTree.get i le0)
  | [], [], _, h, n, le0 => by cases h; exact ⟨le0, rfl, by simp, fun _ _ => rfl⟩
  | T :: ps, v :: vs, _, ⟨c, cs, rest, rfl, len, r, a⟩, n, le0 => by
    obtain ⟨le1, b1, o, t1, _, g1⟩ := bind_slots (x := n) (rest := paramsE (n + 1) ps) (ds := rest) (slots T) cs 0 (PTree.set (tid n false) c le0) len
    obtain ⟨le, h1, h2, h3⟩ := bind_ok a (n + 1) le1
    have keep : ∀ i, Of n i → PTree.get i le = PTree.get i le1 := fun i q => h3 i fun x l _ q' => by have := q.inj q'; omega
    refine ⟨le, b1.trans h1, fun i U w e1 e2 => ?_, fun i h => ?_⟩
    · cases i with
      | zero =>
        simp at e1 e2; subst e1 e2
        exact ⟨c, cs, r, (keep _ (.inl rfl)).trans ((t1 false).trans (PTree.gss _ _ _)), fun j c h => (keep _ (.inr ⟨_, rfl⟩)).trans (g1 j c h)⟩
      | succ i =>
        have := h2 i U w (by simpa using e1) (by simpa using e2)
        rwa [show n + 1 + i = n + (i + 1) by omega] at this
    · refine (h3 i fun x l u => h x (by omega) (by simp; omega)).trans ?_
      have q := h n (Nat.le_refl _) (by simp)
      have q1 : i ≠ tid n false := fun e => q (.inl e)
      have q2 : ∀ j, i ≠ sid n j := fun j e => q (.inr ⟨j, e⟩)
      have : PTree.get i le1 = PTree.get i (PTree.set (tid n false) c le0) := by
        by_cases z : i = tid n true
        · rw [z]; exact t1 true
        · exact o i (fun b => by cases b; exact q1; exact z) q2
      exact this.trans (PTree.gso _ _ q1)
  | [], _ :: _, _, h, _, _ => h.elim
  | _ :: _, [], _, h, _, _ => h.elim
theorem Args.len {μ : MemMap} : ∀ {ps vs cvs}, Args μ ps vs cvs → ps.length = vs.length
  | [], [], [], _ => rfl
  | _ :: _, _ :: _, _ :: _, h => congrArg (· + 1) h.2.len
  | [], [], _ :: _, h => h.elim
  | [], _ :: _, _, h => h.elim
  | _ :: _, [], _, h => h.elim
  | _ :: _, _ :: _, [], h => h.elim
theorem ArgsV.len {μ : MemMap} : ∀ {ps vs cvs}, ArgsV μ ps vs cvs → ps.length = vs.length
  | [], [], _, _ => rfl
  | _ :: _, _ :: _, _, ⟨_, _, _, _, _, _, h⟩ => congrArg (· + 1) h.len
  | [], _ :: _, _, h => h.elim
  | _ :: _, [], _, h => h.elim

/-! ## Stack buffers -/
/-- the offset of slot `j` -/
def so (j : Nat) : Z := Integers.Ptrofs.unsigned (eofs .bool Integers.Ptrofs.zero (8 * j))
theorem so_val {j : Nat} (h : j < 2 ^ 32) : intOfZ (so j) = 8 * (j : Int) := by
  have := lo_eofs (T := .bool) (n := 8 * j + 1) (i := 8 * j) (by show 1 * _ < _; omega) (by omega)
  refine Eq.trans this ?_
  show ((1 : Nat) : Int) * ((8 * j : Nat) : Int) = _; omega
theorem slot_access {m b n j T} (B : BufOK m b n) (sc : scal T = true) (l : j < n) (s : n < 2 ^ 32) :
    Memory.Mem.valid_access m (ch T) b (so j) Memtype.Writable := by
  have e := so_val (j := j) (by omega)
  have z : intOfZ (Memdata.size_chunk (ch T)) = esz T := sz_ok sc
  have p := esz_P2 sc
  have dv : ∃ k : Nat, 8 = esz T * k := by
    rcases p with q | q | q | q <;> rw [q]
    · exact ⟨8, rfl⟩
    · exact ⟨4, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨1, rfl⟩
  obtain ⟨k, hk⟩ := dv
  have le8 : esz T ≤ 8 := Nat.le_of_dvd (by decide) ⟨k, hk⟩
  refine ⟨fun i hi => ?_, zOfInt ((k * j : Nat) : Int), CompCert4Lean.Foundation.Numbers.Rocq.Coq.intOfZ_injective ?_⟩
  · have h1 : intOfZ (so j) ≤ intOfZ i := hi.1
    have h2 : intOfZ i < intOfZ (CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.add (so j) (Memdata.size_chunk (ch T))) := hi.2
    rw [zadd, z] at h2; rw [e] at h1 h2
    exact Memory.Mem.perm_implies _ _ _ _ _ _ (B i (by omega) (by omega)) (by constructor)
  · rw [zmul, iz, align_ok sc, e, Int.natCast_mul, ← Int.mul_assoc, ← Int.natCast_mul, ← hk]; rfl
theorem slot_at {ge : genv} {e : env} {le m p b j T} (E : eval_expr ge e le m p (.Vptr b Integers.Ptrofs.zero)) (t : typeof p = pB) :
    eval_lvalue ge e le m (slotP p j T) b (eofs .bool Integers.Ptrofs.zero (8 * j)) .Full :=
  .eval_Ederef _ _ _ _ (.cast _ _ _ _ (.binary _ _ _ _ _ _ _ E (.const_long _ _)
    (by rw [t]; exact op_elem m _ (T := .bool) rfl b Integers.Ptrofs.zero (8 * j))) rfl)
/-- the slots read from a buffer -/
theorem loads_ok {ge : genv} {e : env} {le m b N} (E : eval_expr ge e le m (bufE N) (.Vptr b Integers.Ptrofs.zero)) :
    ∀ {Ts : List Ty} {cs : List val} {j}, Ts.all scal = true → cs.length = Ts.length →
      (∀ i T c, Ts[i]? = some T → cs[i]? = some c → Memory.Mem.load (ch T) m b (so (j + i)) = some c) → EvL ge e le m (loadE N j Ts) cs
  | [], [], _, _, _, _ => trivial
  | T :: Ts, c :: cs, j, sc, l, h => by
    simp only [List.all_cons, Bool.and_eq_true] at sc
    refine ⟨.eval_Elvalue _ _ _ _ _ (slot_at E rfl) (.deref_loc_value _ _ (mode sc.1) (h 0 T c rfl rfl)),
      loads_ok E sc.2 (by simpa using l) fun i T c a b => ?_⟩
    have := h (i + 1) T c (by simpa using a) (by simpa using b)
    rwa [show j + (i + 1) = j + 1 + i by omega] at this
  | [], _ :: _, _, _, l, _ => by cases l
  | _ :: _, [], _, _, l, _ => by cases l
/-- a buffer other than `b` survives changes to `b` -/
theorem keep_buf {S : block → Prop} {m m' b} (u : Memory.Mem.unchanged_on (fun b _ => S b) m m') (s : S b) (v : Memory.Mem.valid_block m b) :
    Memory.Mem.valid_block m' b ∧ ∀ n, BufOK m b n → BufOK m' b n :=
  ⟨Memory.Mem.valid_block_unchanged_on _ _ _ _ u v, fun n h i a z => Memory.Mem.perm_unchanged_on _ _ _ _ _ _ _ u s (h i a z)⟩
theorem keep_mono {S S' : block → Prop} {m m'} (u : Memory.Mem.unchanged_on (fun b _ => S b) m m') (h : ∀ b, S' b → S b) :
    Memory.Mem.unchanged_on (fun b _ => S' b) m m' := Memory.Mem.unchanged_on_implies _ _ _ _ u fun b _ q _ => h b q
/-- writing the slots of `_0` to the buffer -/
theorem storeS_ok {xi : ExternalCalls.ExternalCalls} {ge : genv} {cf K} {e : env} {le b n} (R : PTree.get rid le = some (.Vptr b Integers.Ptrofs.zero)) (s : n < 2 ^ 32) (Ts : List Ty) :
    ∀ (cs : List val) (j : Nat) (m : mem), NL Ts cs → Ts.all scal = true → (∀ i c, cs[i]? = some c → PTree.get (sid 0 (j + i)) le = some c) →
      BufOK m b n → j + Ts.length ≤ n → Memory.Mem.valid_block m b →
      ∃ k m', Steps xi ge k (.State cf (storeS j Ts) K e le m) (.State cf .Sskip K e le m') ∧ PB m m' ∧ Memory.Mem.unchanged_on (fun b' _ => b' ≠ b) m m' ∧
        (∀ i, i < j → ∀ T, scal T = true → Memory.Mem.load (ch T) m' b (so i) = Memory.Mem.load (ch T) m b (so i)) ∧
        ∀ i T c, Ts[i]? = some T → cs[i]? = some c → Memory.Mem.load (ch T) m' b (so (j + i)) = some c := by
  induction Ts with
  | nil => intro cs j m _ _ _ _ _ _; exact ⟨0, m, .refl _, .rfl', Memory.Mem.unchanged_on_refl _ _, fun _ _ _ _ => rfl, fun i T c h => by simp at h⟩
  | cons T Ts ih =>
    intro cs j m nl sc g B l vb
    cases cs with
    | nil => exact nl.elim
    | cons c cs =>
      simp only [List.all_cons, Bool.and_eq_true] at sc
      simp only [List.length_cons] at l
      obtain ⟨m1, st⟩ := Memory.Mem.valid_access_store m (ch T) b (so j) c (slot_access B sc.1 (show j < n by omega) s)
      have pb := store_PB st
      obtain ⟨k, m', S, pb2, u2, k2, l2⟩ := ih cs (j + 1) m1 nl.2 sc.2 (fun i c h => by
        have := g (i + 1) c (by simpa using h); rwa [show j + (i + 1) = j + 1 + i by omega] at this) ((pb b vb).2 n B) (by omega) (pb b vb).1
      have u1 : Memory.Mem.unchanged_on (fun b' _ => b' ≠ b) m m1 := Memory.Mem.store_unchanged_on _ _ _ _ _ _ _ st fun i _ q => q rfl
      refine ⟨1 + (1 + (1 + k)), m', (Steps.one (.step_seq _ _ _ _ _ _ _)).trans ((Steps.one (.step_assign _ _ _ _ _ _ _ _ _ _ _ _ _
          (slot_at (.eval_Etempvar _ _ _ R) rfl) (.eval_Etempvar _ _ _ (g 0 c rfl)) (nl.1.1 m) (.assign_loc_value _ _ _ (mode sc.1) st))).trans
          ((Steps.one (.step_skip_seq _ _ _ _ _ _)).trans S)), pb.trans pb2, Memory.Mem.unchanged_on_trans _ _ _ _ u1 u2, fun i li U sU => ?_, fun i U d a b' => ?_⟩
      · rw [k2 i (by omega) U sU]
        refine Memory.Mem.load_store_other _ _ _ _ _ _ st _ _ _ (.inr (.inl ?_))
        show intOfZ _ ≤ intOfZ _
        rw [zadd, so_val (by omega), so_val (by omega), show intOfZ (Memdata.size_chunk (ch U)) = esz U from sz_ok sU]
        have : esz U ≤ 8 := by rcases esz_P2 sU with q | q | q | q <;> omega
        omega
      · cases i with
        | zero =>
          simp at a b'; subst a b'
          rw [show j + 0 = j from rfl, k2 j (by omega) T sc.1]
          have := Memory.Mem.load_store_same _ _ _ _ _ _ st
          rw [nl.1.2] at this; exact this
        | succ i => rw [show j + (i + 1) = j + 1 + i by omega]; exact l2 i U d (by simpa using a) (by simpa using b')

/-- the environment of a function with a buffer of `N` slots in block `b` -/
def env1 (N : Nat) (b : block) : env := PTree.set bid (b, bufT N) empty_env
/-- `e` is the environment of a function that needs `N` slots; `Bs` and `Bs'` are the buffers in use
    with and without its own.  Buffers are different from each other and younger than `m0`. -/
def EnvR (m0 : mem) (N : Nat) (e : env) (m : mem) (Bs Bs' : List block) : Prop :=
  (N = 0 ∧ e = empty_env ∧ Bs = Bs') ∨
  (0 < N ∧ ∃ b, e = env1 N b ∧ Bs = b :: Bs' ∧ b ∉ Bs' ∧ ¬ Memory.Mem.valid_block m0 b ∧ Memory.Mem.valid_block m b ∧ BufOK m b N)
theorem EnvR.glob {m0 N e m Bs Bs' i} (E : EnvR m0 N e m Bs Bs') (n : i ≠ bid) : PTree.get i e = none := by
  rcases E with ⟨_, rfl, _⟩ | ⟨_, b, rfl, _⟩
  · exact PTree.gempty _ _
  · exact (PTree.gso _ _ n).trans (PTree.gempty _ _)
theorem EnvR.sub {m0 N e m Bs Bs'} (E : EnvR m0 N e m Bs Bs') : ∀ b ∈ Bs', b ∈ Bs := by
  rcases E with ⟨_, _, rfl⟩ | ⟨_, b, _, rfl, _⟩
  · exact fun _ h => h
  · exact fun _ h => .tail _ h
theorem EnvR.mono {m0 N e m m' Bs Bs'} (E : EnvR m0 N e m Bs Bs') (h : ∀ b ∈ Bs, Memory.Mem.valid_block m b →
    Memory.Mem.valid_block m' b ∧ ∀ n, BufOK m b n → BufOK m' b n) : EnvR m0 N e m' Bs Bs' := by
  rcases E with E | ⟨p, b, e1, rfl, n, o, v, B⟩
  · exact .inl E
  · obtain ⟨v', B'⟩ := h b (.head _) v
    exact .inr ⟨p, b, e1, rfl, n, o, v', B' _ B⟩
theorem EnvR.own {m0 N e m Bs Bs'} (E : EnvR m0 N e m Bs Bs') (p : 0 < N) : ∃ b, e = env1 N b ∧ b ∈ Bs := by
  rcases E with ⟨z, _⟩ | ⟨_, b, e1, rfl, _⟩
  · omega
  · exact ⟨b, e1, .head _⟩
theorem bufE_ok {ge : genv} {N b le m} : eval_expr ge (env1 N b) le m (bufE N) (.Vptr b Integers.Ptrofs.zero) :=
  .eval_Eaddrof _ _ _ _ (.eval_Evar_local _ _ _ (PTree.gss _ _ _))
theorem size_buf (ce) (N : Nat) : intOfZ (CompCert4Lean.Cfrontend.Ctypes.sizeof ce (bufT N)) = 8 * (N : Int) := by
  show intOfZ (CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.mul (CompCert4Lean.Cfrontend.Ctypes.sizeof ce (cL false)) (CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.max (zOfInt 0) (zOfInt N))) = _
  rw [zmul]
  have : intOfZ (CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.max (zOfInt 0) (zOfInt N)) = N := by
    unfold CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.max
    simp only [iz]; first | omega | (split <;> simp only [iz] <;> omega)
  rw [this]; rfl
theorem blocks1 (ge : genv) (N : Nat) (b : block) : blocks_of_env ge (env1 N b) = [(b, zOfInt 0, CompCert4Lean.Cfrontend.Ctypes.sizeof ge.genv_cenv (bufT N))] := rfl
/-- leaving a function frees its own buffer and nothing else -/
theorem EnvR.leave {m0 N e m Bs Bs'} (ge : genv) (E : EnvR m0 N e m Bs Bs') : ∃ m', Memory.Mem.free_list m (blocks_of_env ge e) = some m' ∧
    Memory.Mem.unchanged_on (fun b _ => Memory.Mem.valid_block m0 b ∨ b ∈ Bs') m m' := by
  rcases E with ⟨_, rfl, _⟩ | ⟨_, b, rfl, _, n, o, v, B⟩
  · exact ⟨m, rfl, Memory.Mem.unchanged_on_refl _ _⟩
  · obtain ⟨m', f⟩ := Memory.Mem.range_perm_free m b (zOfInt 0) (CompCert4Lean.Cfrontend.Ctypes.sizeof ge.genv_cenv (bufT N)) (fun i hi => by
      have h1 : intOfZ (zOfInt 0) ≤ intOfZ i := hi.1
      have h2 : intOfZ i < intOfZ _ := hi.2
      rw [iz] at h1; rw [size_buf] at h2; exact B i h1 h2)
    refine ⟨m', by rw [blocks1]; unfold Memory.Mem.free_list; rw [f]; rfl, Memory.Mem.free_unchanged_on _ _ _ _ _ _ f fun i _ q => ?_⟩
    rcases q with q | q
    · exact o q
    · exact n q
/-- entering a function allocates its buffer -/
theorem EnvR.enter {m0 m} (ge : genv) (N : Nat) (Bs : List block) (old : ∀ b, Memory.Mem.valid_block m0 b → Memory.Mem.valid_block m b)
    (V : ∀ b ∈ Bs, Memory.Mem.valid_block m b) : ∃ e m' Bs2, alloc_variables ge empty_env m (if N = 0 then [] else [(bid, bufT N)]) e m' ∧
      EnvR m0 N e m' Bs2 Bs ∧ Memory.Mem.unchanged_on (fun _ _ => True) m m' := by
  by_cases z : N = 0
  · rw [if_pos z]; exact ⟨_, m, Bs, .nil _ _, .inl ⟨z, rfl, rfl⟩, Memory.Mem.unchanged_on_refl _ _⟩
  · rw [if_neg z]
    cases al : Memory.Mem.alloc m (zOfInt 0) (CompCert4Lean.Cfrontend.Ctypes.sizeof ge.genv_cenv (bufT N)) with
    | mk m1 b =>
      have fr := Memory.Mem.fresh_block_alloc _ _ _ _ _ al
      refine ⟨_, m1, b :: Bs, .cons _ _ _ _ _ _ _ _ _ al (.nil _ _), .inr ⟨by omega, b, rfl, rfl, fun q => fr (V b q), fun q => fr (old b q),
        Memory.Mem.valid_new_block _ _ _ _ _ al, fun i a l => Memory.Mem.perm_alloc_2 _ _ _ _ _ al i _ ⟨?_, ?_⟩⟩, Memory.Mem.alloc_unchanged_on _ _ _ _ _ _ al⟩
      · show intOfZ (zOfInt 0) ≤ intOfZ i; rw [iz]; exact a
      · show intOfZ i < intOfZ _; rw [size_buf]; exact l
theorem le_bufN {Γ : Env} {T : Ty} (h : T ∈ Γ) : (slots T).length ≤ bufN Γ := by
  induction Γ with
  | nil => cases h
  | cons U Γ ih =>
    show _ ≤ max (slots U).length (bufN Γ)
    rcases List.mem_cons.1 h with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

/-! ## Matching states -/

/-- `sigsFrom 0 M`, as facts about the program that contains the translated module: each function
    is in the global environment under its name.  Other functions may be there too. -/
def Linked (P : statement) (ge : genv) (M : TModule) : Prop :=
  ∀ g sg, sigsFrom 0 M g = some sg → ∃ b cf F, Globalenvs.Genv.find_symbol ge.genv_genv sg.id = some b ∧
    Globalenvs.Genv.find_funct_ptr ge.genv_genv b = some (.Internal cf) ∧ M.erase.lookup g = some F.fn ∧
    sg.params = F.params ∧ sg.ret = F.ret ∧ fnE P (sigsFrom 0 M) F = some cf

/-- the same for one function `g` with signature `sg` -/
def FoundAt (P : statement) (ge : genv) (M : TModule) (g : String) (sg : Sig) : Prop :=
  ∃ b cf F, Globalenvs.Genv.find_symbol ge.genv_genv sg.id = some b ∧
    Globalenvs.Genv.find_funct_ptr ge.genv_genv b = some (.Internal cf) ∧ M.erase.lookup g = some F.fn ∧
    sg.params = F.params ∧ sg.ret = F.ret ∧ fnE P (sigsFrom 0 M) F = some cf
/-- what `t` calls, if it is a call, is there.  The program may lack other functions of the module, or have
    something else in their place: `IOCall.lean` uses that for external functions. -/
def CallsFound (P : statement) (ge : genv) (M : TModule) (t : Term) : Prop :=
  ∀ g as d ty l, t = .call g as d ty l → ∀ sg, sigsFrom 0 M g = some sg → FoundAt P ge M g sg

/-- function `f` of the module, with its translation -/
structure IsFn (P : statement) (M : TModule) (f : String) (F : TFn) (cf : function) : Prop where
  look : M.erase.lookup f = some F.fn
  tr : fnE P (sigsFrom 0 M) F = some cf
theorem IsFn.blk {P M f F cf l} (h : IsFn P M f F cf) : blk M.erase f l = F.fn.body[l]? := by
  unfold MIR.Calls.blk; rw [h.look]; rfl
structure FnFacts (P : statement) (Sg : Sigs) (F : TFn) (cf : function) : Prop where
  plen : F.params.length = F.fn.nargs
  pval : ∀ T ∈ F.params, valT T = true
  rval : F.ret = .unit ∨ valT F.ret = true
  ne : F.tys ≠ []
  small : bufN F.tys < 2 ^ 32
  init : initOK (initA F.fn.body) F.ret F.fn.body = true
  body : bodyE P Sg F.tys F.ret 0 F.fn.body = some cf.fn_body
  ret : cf.fn_return = cT F.ret
  params : cf.fn_params = hidP F.ret ++ paramsE 1 F.params
  vars : cf.fn_vars = if bufN F.tys = 0 then [] else [(bid, bufT (bufN F.tys))]
  temps : cf.fn_temps = temps F
  cc : cf.fn_callconv = cc_default
theorem facts {P Sg F cf} (h : fnE P Sg F = some cf) : FnFacts P Sg F cf := by
  unfold fnE at h; split at h <;> try cases h
  rename_i c; obtain ⟨a, b, c, d, n, e⟩ := c
  obtain ⟨B, k, rfl⟩ := map_some h
  exact ⟨a, by simpa using b, c, d, n, e, k, rfl, rfl, rfl, rfl, rfl⟩
theorem ret0 {F : TFn} (h : F.tys ≠ []) : F.tys[0]? = some F.ret := by
  unfold TFn.ret; cases e : F.tys with
  | nil => exact absurd e h
  | cons T Ts => rfl
theorem param_ty {F : TFn} {i T} (h : F.params[i]? = some T) : F.tys[i + 1]? = some T := by
  unfold TFn.params at h
  rw [List.getElem?_take] at h; split at h
  · rw [List.getElem?_drop, Nat.add_comm] at h; exact h
  · cases h

/-- what the dataflow result says: if block `l` is marked, `_0` is set there -/
def Ini (F : TFn) (l : Nat) (s : Loc') : Prop := (initA F.fn.body).getD l false = true → F.ret ≠ .unit → s 0 ≠ .uninit
/-- the rest of a block respects the dataflow result, given whether `_0` is set now -/
def RestOK (F : TFn) (ss : List Stmt) (t : Term) (b : Bool) : Prop :=
  (t = .ret → F.ret = .unit ∨ initSs ss b = true) ∧
    ∀ p ∈ succs (initSs ss b) t, (initA F.fn.body).getD p.1 false = true → p.2 = true

section
variable (P : statement) (M : TModule) (μ : MemMap) (R0 : Ty) (K0 : cont)
variable (D : Nat → Prop) (m0 : mem)
/-- the hidden parameter points to the buffer `rp` -/
def RetP (R : Ty) (rp : Option block) (le : temp_env) : Prop :=
  slots R ≠ [] → ∃ b, rp = some b ∧ PTree.get rid le = some (.Vptr b Integers.Ptrofs.zero)
/-- call stacks: `R` is the type of the value that the current function returns, `rp` the buffer
    for its slots, and `Bs` the buffers of the suspended functions -/
def StackR (m : mem) : List block → Ty → Option block → List Frame → cont → Prop
  | Bs, R, _, [], K => R = R0 ∧ K = K0 ∧ Bs = [] ∧ (R0 = .unit ∨ scal R0 = true)
  | Bs, R, rp, fr :: kF, K => ∃ F cf e le k' Bs' rp', IsFn P M fr.f F cf ∧ F.tys[fr.d]? = some R ∧
      K = .Kcall (if R = .unit then none else some (tid fr.d false)) cf e le (.Kseq (aftE (bufN F.tys) R fr.d fr.l) k') ∧
      LR μ F.tys fr.s le ∧ (fr.d ≠ 0 → Ini F fr.l fr.s) ∧ EnvR m0 (bufN F.tys) e m Bs Bs' ∧
      (slots R ≠ [] → ∃ b, rp = some b ∧ b ∈ Bs ∧ e = env1 (bufN F.tys) b) ∧ RetP F.ret rp' le ∧ StackR m Bs' F.ret rp' kF (call_cont k')
/-- a function in the middle of its work: locals, memory, own buffer and call stack -/
def Here (F : TFn) (h : Heap Val) (s : Loc') (kF : List Frame) (e : env) (le : temp_env) (m : mem) (k : cont) : Prop :=
  LR μ F.tys s le ∧ MemR μ D m0 h m ∧ ∃ Bs Bs' rp, EnvR m0 (bufN F.tys) e m Bs Bs' ∧ RetP F.ret rp le ∧ StackR P M μ R0 K0 m0 m Bs' F.ret rp kF (call_cont k)
/-- the Core MIR configuration and the Clight state agree -/
def MS : Calls.Cfg → state → Prop
  | .run f ss t h s kF, S => ∃ F cf ts sB k e le m b, IsFn P M f F cf ∧
      termE P (sigsFrom 0 M) F.tys F.ret t = some ts ∧ seqE F.tys ts ss = some sB ∧
      S = .State cf sB k e le m ∧ Here P M μ R0 K0 D m0 F h s kF e le m k ∧
      (b = true → F.ret ≠ .unit → s 0 ≠ .uninit) ∧ RestOK F ss t b
  | .done h s, S => ∃ cv m, S = .Returnstate cv K0 m ∧ MemR μ D m0 h m ∧ (R0 ≠ .unit → VR μ R0 (s 0) cv)
  | .panic, S => ∃ cf k e le m, S = .State cf P k e le m
  | .ub, _ => True
end

section
variable {xi : ExternalCalls.ExternalCalls} {ge : genv} {P : statement} {M : TModule} {μ : MemMap} {R0 : Ty} {K0 : cont}
  {D : Nat → Prop} {m0 : mem}

theorem init_block {F : TFn} {l b} (h : initOK (initA F.fn.body) F.ret F.fn.body = true) (g : F.fn.body[l]? = some b) :
    RestOK F b.1 b.2 ((initA F.fn.body).getD l false) := by
  unfold initOK at h
  rw [Bool.and_eq_true] at h
  have hb : initB (initA F.fn.body) F.ret l b = true := by
    refine List.all_eq_true.1 h.2 (b, l) ?_
    rw [List.mem_zipIdx_iff_getElem?]; simpa using g
  unfold initB at hb; rw [Bool.and_eq_true] at hb
  refine ⟨fun r => ?_, fun p hp hA => ?_⟩
  · have := hb.1; rw [r] at this; simpa using this
  · have := List.all_eq_true.1 hb.2 p hp; rw [hA] at this; simpa using this
theorem init_zero {F : TFn} (h : initOK (initA F.fn.body) F.ret F.fn.body = true) : (initA F.fn.body).getD 0 false = false := by
  unfold initOK at h; rw [Bool.and_eq_true] at h; simpa using h.1

theorem cc_cc (k : cont) : call_cont (call_cont k) = call_cont k := by
  induction k with
  | Kstop => rfl
  | Kseq _ _ ih => exact ih
  | Kloop1 _ _ _ ih => exact ih
  | Kloop2 _ _ _ ih => exact ih
  | Kswitch _ ih => exact ih
  | Kcall => rfl
theorem pick_mem {n : Int} {b : Bool} {other : Option Nat} : ∀ {us l}, pick n us other = some l →
    (l, b) ∈ (other.map fun l => (l, b)).toList ++ us.map fun p : Int × Nat => (p.2, b)
  | [], l, h => by simp only [pick] at h; subst h; simp
  | (x, l') :: us, l, h => by
    unfold pick at h; split at h
    · cases h; simp
    · have := pick_mem (b := b) h
      simp only [List.mem_append, List.map_cons, List.mem_cons] at this ⊢
      rcases this with h | h
      · exact .inl h
      · exact .inr (.inr h)

variable (hP : noLab P)
theorem StackR.mono {m m' : mem} : ∀ {kF Bs R rp K}, StackR P M μ R0 K0 m0 m Bs R rp kF K → (∀ b ∈ Bs, Memory.Mem.valid_block m b →
    Memory.Mem.valid_block m' b ∧ ∀ n, BufOK m b n → BufOK m' b n) → StackR P M μ R0 K0 m0 m' Bs R rp kF K
  | [], _, _, _, _, h, _ => h
  | fr :: kF, _, _, _, _, ⟨F, cf, e, le, k', Bs', rp', a, b, c, d, i, E, q, r, S⟩, h =>
    ⟨F, cf, e, le, k', Bs', rp', a, b, c, d, i, E.mono h, q, r, S.mono fun b hb => h b (E.sub b hb)⟩
theorem StackR.valid {m : mem} : ∀ {kF Bs R rp K}, StackR P M μ R0 K0 m0 m Bs R rp kF K → ∀ b ∈ Bs, Memory.Mem.valid_block m b ∧ ¬ Memory.Mem.valid_block m0 b
  | [], _, _, _, _, ⟨_, _, e, _⟩, b, h => by rw [e] at h; cases h
  | fr :: kF, _, _, _, _, ⟨F, cf, e, le, k', Bs', rp', _, _, _, _, _, E, _, _, S⟩, b, h => by
    rcases E with ⟨_, _, rfl⟩ | ⟨_, b', _, rfl, _, o, v, _⟩
    · exact S.valid b h
    · rcases List.mem_cons.1 h with rfl | h
      · exact ⟨v, o⟩
      · exact S.valid b h
theorem StackR.cc (hK : call_cont K0 = K0) {m Bs R rp kF K} (h : StackR P M μ R0 K0 m0 m Bs R rp kF K) : call_cont K = K := by
  cases kF with
  | nil => rw [h.2.1]; exact hK
  | cons fr kF => obtain ⟨F, cf, e, le, k', _, _, _, _, rfl, _⟩ := h; rfl
theorem Here.jump {F : TFn} {h s kF e le m k k'} (H : Here P M μ R0 K0 D m0 F h s kF e le m k) (q : call_cont k' = call_cont k) :
    Here P M μ R0 K0 D m0 F h s kF e le m k' := by
  obtain ⟨a, b, Bs, Bs', rp, E, R, S⟩ := H; exact ⟨a, b, Bs, Bs', rp, E, R, q ▸ S⟩

include hP in
theorem jump_ok {f F cf s le h e m kF k l b} (I : IsFn P M f F cf) (H : Here P M μ R0 K0 D m0 F h s kF e le m k) (J : Ini F l s)
    (g : blk M.erase f l = some b) :
    ∃ S', step2 xi ge (.State cf (.Sgoto (lab l)) k e le m) E0 S' ∧ MS P M μ R0 K0 D m0 (.run f b.1 b.2 h s kF) S' := by
  have X := facts I.tr
  rw [I.blk] at g
  obtain ⟨bb, k', q1, q2, q3⟩ := find_block hP X.body g (call_cont k)
  rw [Nat.zero_add] at q2
  unfold blockE at q1; split at q1 <;> try cases q1
  rename_i ts q4
  exact ⟨_, .step_goto _ _ _ _ _ _ _ _ q2, F, cf, ts, bb, k', e, le, m, _, I, q4, q1, rfl, H.jump (by rw [q3, cc_cc]), J, init_block X.init g⟩
include hP in
theorem enter_ok {f F cf s le h e m kF k l c} (I : IsFn P M f F cf) (H : Here P M μ R0 K0 D m0 F h s kF e le m k) (J : Ini F l s)
    (en : Calls.enter M.erase f (some l) h s kF = c) (nu : c ≠ .ub) :
    ∃ S', step2 xi ge (.State cf (.Sgoto (lab l)) k e le m) E0 S' ∧ MS P M μ R0 K0 D m0 c S' := by
  simp only [Calls.enter] at en
  cases g : blk M.erase f l with
  | none => rw [g] at en; exact absurd en.symm nu
  | some b => rw [g] at en; subst en; exact jump_ok hP I H J g

/-- the hidden argument: the address of the buffer `rp`, if the result has slots -/
def Hid (R : Ty) (rp : Option block) (hv : List val) : Prop :=
  if slots R = [] then hv = [] else ∃ b, rp = some b ∧ hv = [.Vptr b Integers.Ptrofs.zero]
/-- **Calls**: entering a function with matching arguments. -/
theorem call_ok (hK : call_cont K0 = K0) {g F cf vs hv cvs h m kF K Bs rp c} (I : IsFn P M g F cf)
    (A : ArgsV μ F.params vs cvs) (HV : Hid F.ret rp hv) (Me : MemR μ D m0 h m) (St : StackR P M μ R0 K0 m0 m Bs F.ret rp kF K)
    (en : Calls.enter M.erase g (some 0) h (argL vs) kF = c) (nu : c ≠ .ub) :
    ∃ S', Plus xi ge (.Callstate (.Internal cf) (hv ++ cvs) K m) S' ∧ MS P M μ R0 K0 D m0 c S' := by
  have X := facts I.tr
  simp only [Calls.enter] at en
  cases gb : blk M.erase g 0 with
  | none => rw [gb] at en; exact absurd en.symm nu
  | some b =>
    rw [gb] at en; subst en
    rw [I.blk] at gb
    obtain ⟨le, h1, R, h2⟩ : ∃ le, bind_parameter_temps (hidP F.ret ++ paramsE 1 F.params) (hv ++ cvs) (create_undef_temps (temps F)) = some le ∧
        RetP F.ret rp le ∧ ∀ i T v, F.params[i]? = some T → vs[i]? = some v → ∃ c cs, VRs μ T v c cs ∧ PTree.get (tid (1 + i) false) le = some c ∧
          ∀ j c, cs[j]? = some c → PTree.get (sid (1 + i) (0 + j)) le = some c := by
      unfold Hid at HV; unfold hidP
      split at HV
      · rename_i z; subst HV
        obtain ⟨le, h1, h2, h3⟩ := bind_ok A 1 (create_undef_temps (temps F))
        exact ⟨le, by rw [if_pos z]; exact h1, fun q => absurd z q, h2⟩
      · rename_i z; obtain ⟨b, rfl, rfl⟩ := HV
        obtain ⟨le, h1, h2, h3⟩ := bind_ok A 1 (PTree.set rid (.Vptr b Integers.Ptrofs.zero) (create_undef_temps (temps F)))
        exact ⟨le, by rw [if_neg z]; exact h1, fun _ => ⟨b, rfl, (h3 rid fun x _ _ q => q.rid rfl).trans (PTree.gss _ _ _)⟩, h2⟩
    obtain ⟨e, m1, Bs2, al, E, u⟩ := EnvR.enter (m0 := m0) ge (bufN F.tys) Bs (fun b v => Memory.Mem.valid_block_unchanged_on _ _ _ _ Me.frame v) (fun b hb => (St.valid b hb).1)
    have L : LR μ F.tys (argL vs) le := by
      intro x T gx nx
      cases x with
      | zero => exact absurd rfl nx
      | succ i =>
        cases gv : vs[i]? with
        | none => exact absurd (by simp [argL, gv]) nx
        | some v =>
          have lt : i < F.params.length := by
            rw [A.len]; exact (List.getElem?_eq_some_iff.1 gv).1
          have gp := List.getElem?_eq_getElem lt
          have := param_ty gp; rw [gx] at this; cases this
          obtain ⟨cv, cs, r, p1, p2⟩ := h2 i _ v gp gv
          rw [show argL vs (i + 1) = v by simp [argL, gv]]
          rw [Nat.add_comm] at p1 p2
          exact r.locs (X.pval _ (List.getElem_mem lt)) p1 p2
    have entry : function_entry2 ge cf (hv ++ cvs) m e le m1 := by
      refine .intro ?_ ?_ ?_ ?_ ?_
      · rw [X.vars]; split
        · exact .nil _
        · exact .cons _ (fun h => by cases h) (.nil _)
      · rw [X.params]; exact hidP_norep
      · rw [X.params, X.temps]
        intro x y hx hy q
        rw [names_app, List.mem_append] at hx
        obtain ⟨j, w1, w⟩ := temps_names hy
        rcases hx with hx | hx
        · unfold hidP at hx; split at hx
          · cases hx
          · simp [var_names] at hx; subst hx
            rcases w1 with ⟨b', e1⟩ | ⟨j', e1⟩
            · exact tid_rid (q.trans e1).symm
            · exact sid_rid (q.trans e1).symm
        · obtain ⟨i, a1, a2, o⟩ := params_names hx
          have := X.plen
          have ij : i = j := by
            rcases o with o | ⟨k1, o⟩ <;> rcases w1 with ⟨b', e1⟩ | ⟨j', e1⟩ <;> rw [q, e1] at o
            · exact (tid_inj o).1.symm
            · exact absurd o.symm tid_sid
            · exact absurd o tid_sid
            · exact (sid_inj o).1.symm
          omega
      · rw [X.vars]; exact al
      · rw [X.params, X.temps]; exact h1
    have B := X.body
    cases eb : F.fn.body with
    | nil => rw [eb] at gb; cases gb
    | cons b0 bs =>
      rw [eb] at B gb; cases gb
      simp only [bodyE] at B; split at B <;> try cases B
      rename_i a r k1 k2
      have eB := Option.some.inj B
      unfold blockE at k1; split at k1 <;> try cases k1
      rename_i ts k3
      refine ⟨_, .cons (.step_internal_function _ _ _ _ _ _ _ entry) (by rw [← eB]; exact .cons (.step_seq _ _ _ _ _ _ _) (.one (.step_label _ _ _ _ _ _ _))),
        F, cf, ts, a, _, e, le, m1, _, I, k3, k1, rfl, ⟨L, Me.keep (keep_mono u fun _ _ => trivial), Bs2, Bs, rp, E, R, ?_⟩, ?_, init_block (l := 0) X.init (by rw [eb]; rfl)⟩
      · show StackR P M μ R0 K0 m0 m1 Bs F.ret rp kF (call_cont K)
        rw [St.cc hK]; exact St.mono fun b _ v => keep_buf u trivial v
      · rw [init_zero X.init]; nofun

/-- the C types of the arguments of one parameter, and that passing them changes nothing -/
theorem EvL.list {e : env} {le m} : ∀ {es : List expr} {Ts : List Ty} {cs : List val}, EvL ge e le m es cs → es.map typeof = Ts.map cT →
    (∀ (i : Nat) (T : Ty) (c : val), Ts[i]? = some T → cs[i]? = some c → sem_cast c (cT T) (cT T) m = some c) → ∀ {es' tys cs'}, eval_exprlist ge e le m es' tys cs' →
    eval_exprlist ge e le m (es ++ es') (Ts.map cT ++ tys) (cs ++ cs')
  | [], [], [], _, _, _, _, _, _, h => h
  | a :: es, T :: Ts, c :: cs, h, t, k, _, _, _, g => by
    simp only [List.map_cons, List.cons.injEq] at t
    exact .cons _ _ _ _ _ _ _ h.1 (by rw [t.1]; exact k 0 T c rfl rfl) (EvL.list h.2 t.2 (fun i T c a b => k (i + 1) T c (by simpa using a) (by simpa using b)) g)
  | [], _ :: _, _, _, t, _, _, _, _, _ => by cases t
  | _ :: _, [], _, _, t, _, _, _, _, _ => by cases t
  | _ :: _, _ :: _, [], h, _, _, _, _, _, _ => h.elim
  | [], [], _ :: _, h, _, _, _, _, _, _ => h.elim
theorem slotE_types {y} : ∀ (Ts : List Ty) (j : Nat), (slotE y j Ts).map typeof = Ts.map cT
  | [], _ => rfl
  | T :: Ts, j => by simp only [slotE, List.map_cons, slotE_types Ts]; rfl
theorem NL.get : ∀ {Ts : List Ty} {cs : List val}, NL Ts cs → ∀ (i : Nat) T c, Ts[i]? = some T → cs[i]? = some c → Nrm T c
  | T :: Ts, c :: cs, h, 0, _, _, a, b => by cases a; cases b; exact h.1
  | T :: Ts, c :: cs, h, i + 1, _, _, a, b => h.2.get i _ _ (by simpa using a) (by simpa using b)
  | [], _, _, _, _, _, a, _ => by simp at a
  | _ :: _, [], h, _, _, _, _, _ => h.elim
theorem evals_ok {Γ s le} {e : env} {m} (L : LR μ Γ s le) : ∀ {Ts os es vs}, opsE Γ Ts os = some es → evVals s os = some vs →
    ∃ cvs, eval_exprlist ge e le m es (Ts.flatMap cTs) cvs ∧ ArgsV μ Ts vs cvs
  | [], [], es, vs, c, d => by cases c; cases d; exact ⟨[], .nil, rfl⟩
  | [], _ :: _, es, vs, c, d => by cases c
  | _ :: _, [], es, vs, c, d => by cases c
  | T :: Ts, o :: os, es, vs, c, d => by
    simp only [opsE] at c; split at c <;> cases c
    rename_i es1 es' k1 k2
    unfold evVals at d
    cases ev : evO s o with
    | none => rw [ev] at d; cases d
    | some v =>
      rw [ev] at d; simp only [Option.bind_some] at d
      obtain ⟨vs', ev2, rfl⟩ := map_some d
      obtain ⟨cvs, Es, A⟩ := evals_ok L k2 ev2
      unfold argE at k1; split at k1
      · rename_i sc
        obtain ⟨a, k3, rfl⟩ := map_some k1
        obtain ⟨cv, E, R, ty, _⟩ := opE_ok (e := e) (ge := ge) (m := m) L k3 ev
        have z : slots T = [] := by cases T <;> first | rfl | cases sc
        refine ⟨cv :: cvs, ?_, cv, [], cvs, rfl, by rw [z]; rfl, ?_, A⟩
        · rw [List.flatMap_cons, show cTs T = [cT T] by unfold cTs; rw [z]; rfl]
          exact .cons _ _ _ _ _ _ _ E (by rw [ty]; exact cast_same sc R m) Es
        · cases T <;> first | exact ⟨rfl, R⟩ | cases sc
      · split at k1 <;> try cases k1
        rename_i t V y _ _
        obtain ⟨o, k3⟩ := ite_some' k1
        obtain ⟨p, k4, e1⟩ := map_some k3
        obtain ⟨a, es2⟩ := p
        subst e1
        obtain ⟨ct, cs, E, Ev, AA⟩ := agg_ok (h := fun _ => none) (e := e) (ge := ge) (m := m) L o k4 (show evR _ s (.use (.copy y)) = some v from ev)
        obtain ⟨_, k5⟩ := ite_some k4
        cases k5
        refine ⟨ct :: (cs ++ cvs), ?_, ct, cs, cvs, rfl, AA.1.len, AA, A⟩
        rw [List.flatMap_cons]
        refine .cons _ _ _ _ _ _ _ E ?_ (EvL.list Ev (slotE_types _ _) (fun i T c a b => (AA.1.get i T c a b).1 m) Es)
        obtain ⟨_, d, vs, off, Fs, _, i, rfl, _⟩ := AA
        exact cast_id m (okE_all o).1 i

theorem switch_ok {cf k le m n ex other} {e : env} {sg : Bool} (E : eval_expr ge e le m ex (.Vlong (L n)))
    (ty : typeof ex = cL sg) (i : InL sg n) : ∀ {ts sw l}, switchE P sg ex other ts = some sw → pick n ts other = some l →
      ∃ j, Steps xi ge j (.State cf sw k e le m) (.State cf (.Sgoto (lab l)) k e le m)
  | [], sw, l, c, d => by
    simp only [pick] at d; subst d; cases c; exact ⟨0, .refl _⟩
  | (x, l') :: ts, sw, l, c, d => by
    unfold switchE at c
    by_cases ix : (if sg then i64 else u64).In x
    · rw [if_pos ix] at c
      obtain ⟨r, k1, rfl⟩ := map_some c
      have C := cmp_ok (c := .Ceq) E (lit_ok sg x) ty rfl i ix
      have st := step_ifthenelse (xi := xi) (ge := ge) (function_entry := function_entry2 ge) cf (cmp .Oeq ex (lit sg x)) (.Sgoto (lab l')) r k e le m _ _ C (boolvC m _)
      unfold pick at d
      by_cases q : n = x
      · rw [if_pos q] at d; cases d
        rw [show cmpZ .Ceq n x = true from decide_eq_true q] at st
        exact ⟨1, .one st⟩
      · rw [if_neg q] at d
        rw [show cmpZ .Ceq n x = false from decide_eq_false q] at st
        obtain ⟨j, S⟩ := switch_ok E ty i k1 d
        exact ⟨j + 1, .step st S⟩
    · rw [if_neg ix] at c; cases c

/-- **Terminators**, if only what is called now is known to be there. -/
theorem term_ok_at (hP : noLab P) (hK : call_cont K0 = K0) {f F cf t ts s le h m kF k b c e} {en : env} (Lk : CallsFound P ge M t)
    (I : IsFn P M f F cf) (T : termE P (sigsFrom 0 M) F.tys F.ret t = some ts) (H : Here P M μ R0 K0 D m0 F h s kF en le m k)
    (hb : b = true → F.ret ≠ .unit → s 0 ≠ .uninit)
    (Rk : RestOK F [] t b) (d : Calls.Step M.erase (.run f [] t h s kF) e c) (nu : c ≠ .ub) :
    e = [] ∧ ∃ S', Plus xi ge (.State cf ts k en le m) S' ∧ MS P M μ R0 K0 D m0 c S' := by
  have X := facts I.tr
  have L' := H.1
  have J : ∀ l, (l, b) ∈ succs b t → Ini F l s := fun l hl hA => hb (Rk.2 (l, b) hl hA)
  -- all terminators but `call`
  have base : ∀ {r}, stepM M.erase s t = .base r → True := fun _ => trivial
  cases t with
  | goto l =>
    cases T; cases d <;> rename_i d <;> cases d
    obtain ⟨S', st, ms⟩ := enter_ok (xi := xi) (ge := ge) hP I H (J l (by simp [succs])) rfl nu
    exact ⟨rfl, S', .one st, ms⟩
  | unreachable => cases d <;> rename_i d <;> first | exact absurd rfl nu | cases d
  | assert o ex l =>
    obtain ⟨a, k1, rfl⟩ := map_some T
    cases ev : evO s o with
    | none =>
      have n : next M.erase f s kF (.assert o ex l) = .ub := by simp only [next, stepM, stepT, ev]
      cases d <;> rename_i d <;> rw [n] at d <;> first | exact absurd rfl nu | cases d
    | some v =>
      obtain ⟨cv, E, R, ty, _⟩ := opE_ok (e := en) (ge := ge) (m := m) L' k1 ev
      cases v <;> try exact R.elim
      rename_i v; have R : cv = .Vint (Cl.I (bi v)) := R; subst R
      have bv : bool_val (.Vint (Cl.I (bi v))) (typeof a) m = some v := by rw [ty]; exact boolv m v
      by_cases q : v = ex
      · subst q
        have n : next M.erase f s kF (.assert o v l) = .to f (some l) kF s := by simp [next, stepM, stepT, ev]
        cases d <;> rename_i d <;> rw [n] at d <;> cases d
        obtain ⟨S', st, ms⟩ := enter_ok (xi := xi) (ge := ge) hP I H (J l (by simp [succs])) rfl nu
        refine ⟨rfl, S', .cons ?_ (.one st), ms⟩
        cases v
        · exact .step_ifthenelse _ _ _ _ _ _ _ _ _ _ E bv
        · exact .step_ifthenelse _ _ _ _ _ _ _ _ _ _ E bv
      · have n : next M.erase f s kF (.assert o ex l) = .panic := by simp [next, stepM, stepT, ev, q]
        cases d <;> rename_i d <;> rw [n] at d <;> cases d
        refine ⟨rfl, .State cf P k en le m, .one ?_, cf, k, en, le, m, rfl⟩
        cases v <;> cases ex <;> first | exact absurd rfl q | exact .step_ifthenelse _ _ _ _ _ _ _ _ _ _ E bv
  | switch o us other =>
    simp only [termE] at T; split at T <;> try cases T
    rename_i U tO; split at T <;> try cases T
    rename_i np; split at T <;> try cases T
    rename_i a k1
    cases ev : evO s o with
    | none =>
      have n : next M.erase f s kF (.switch o us other) = .ub := by simp only [next, stepM, stepT, ev]; rfl
      cases d <;> rename_i d <;> rw [n] at d <;> first | exact absurd rfl nu | cases d
    | some v =>
      obtain ⟨cv, E, R, ty, sc⟩ := opE_ok (e := en) (ge := ge) (m := m) L' k1 ev
      obtain ⟨n, z, i, W, tw⟩ := wid_ok E R ty sc np
      cases pk : pick n us other with
      | none =>
        have n : next M.erase f s kF (.switch o us other) = .ub := by simp only [next, stepM, stepT, ev, Option.bind_some, z, pk]
        cases d <;> rename_i d <;> rw [n] at d <;> first | exact absurd rfl nu | cases d
      | some l =>
        have nx : next M.erase f s kF (.switch o us other) = .to f (some l) kF s := by simp only [next, stepM, stepT, ev, Option.bind_some, z, pk]
        cases d <;> rename_i d <;> rw [nx] at d <;> cases d
        have mem : (l, b) ∈ succs b (.switch o us other) := pick_mem pk
        obtain ⟨S', st, ms⟩ := enter_ok (xi := xi) (ge := ge) hP I H (J l mem) rfl nu
        obtain ⟨j, sw⟩ := switch_ok (xi := xi) (cf := cf) (k := k) W tw i T pk
        exact ⟨rfl, S', ⟨j + 1, by omega, sw.trans (.one st)⟩, ms⟩
  | ret =>
    obtain ⟨_, Me, Bs, Bs', rp, E, R, St⟩ := H
    have n0 : F.ret ≠ .unit → s 0 ≠ .uninit := fun u => hb ((Rk.1 rfl).resolve_left u) u
    -- the callee writes the slots of the result, frees its own buffer, and returns
    have hr : ∃ cv cs m2, Plus xi ge (.State cf ts k en le m) (.Returnstate cv (call_cont k) m2) ∧ (F.ret ≠ .unit → VRs μ F.ret (s 0) cv cs) ∧
        MemR μ D m0 h m2 ∧ StackR P M μ R0 K0 m0 m2 Bs' F.ret rp kF (call_cont k) ∧
        (slots F.ret ≠ [] → ∀ b, rp = some b → ∀ i T c, (slots F.ret)[i]? = some T → cs[i]? = some c → Memory.Mem.load (ch T) m2 b (so i) = some c) := by
      have plain : ∀ {m1}, MemR μ D m0 h m1 → EnvR m0 (bufN F.tys) en m1 Bs Bs' → StackR P M μ R0 K0 m0 m1 Bs' F.ret rp kF (call_cont k) →
          ∃ m2, Memory.Mem.free_list m1 (blocks_of_env ge en) = some m2 ∧ MemR μ D m0 h m2 ∧ StackR P M μ R0 K0 m0 m2 Bs' F.ret rp kF (call_cont k) ∧
            Memory.Mem.unchanged_on (fun b _ => Memory.Mem.valid_block m0 b ∨ b ∈ Bs') m1 m2 := fun Me E St => by
        obtain ⟨m2, fr, uf⟩ := E.leave ge
        exact ⟨m2, fr, Me.keep (keep_mono uf fun _ h => .inl h), St.mono fun b hb v => keep_buf uf (.inr hb) v, uf⟩
      simp only [termE] at T; split at T
      · rename_i u; cases T
        obtain ⟨m2, fr, M2, S2, _⟩ := plain Me E St
        exact ⟨_, [], m2, .one (.step_return_0 _ _ _ _ _ _ fr), fun h => absurd u h, M2, S2, fun h => absurd (by rw [u]; rfl) h⟩
      · rename_i u; split at T
        · cases T
          rename_i q; obtain ⟨g0, sc⟩ := q
          have r := L' 0 _ g0 (n0 u)
          have r : ∃ cv, PTree.get (tid 0 false) le = some cv ∧ VR μ F.ret (s 0) cv := by
            revert r sc; cases F.ret <;> intro sc r <;> first | exact r | cases sc
          obtain ⟨cv, p, r⟩ := r
          obtain ⟨m2, fr, M2, S2, _⟩ := plain Me E St
          exact ⟨cv, [], m2, .one (.step_return_1 _ _ _ _ _ _ _ _ _ (.eval_Etempvar _ _ _ p) (by rw [X.ret]; exact cast_same sc r m) fr),
            fun _ => r.toVs sc, M2, S2, fun h => absurd (scal_slots sc) h⟩
        · split at T <;> cases T
          rename_i q; obtain ⟨g0, o⟩ := q
          obtain ⟨t, V, eR⟩ : ∃ t V, F.ret = .enm t V := by revert o; cases F.ret <;> intro o <;> first | exact ⟨_, _, rfl⟩ | cases o
          rw [eR] at g0 o St R ⊢
          obtain ⟨oi, oa⟩ := okE_all o
          obtain ⟨ct, cs, p, ps, A⟩ := L' 0 _ g0 (n0 u)
          have cst : ∀ m, sem_cast ct (typeof (.Etempvar (tid 0 false) (cT (.enm t V)))) cf.fn_return m = some ct := fun m => by
            obtain ⟨_, d, _, _, _, _, i, rfl, _⟩ := A
            rw [X.ret, eR]; exact cast_id m oi i
          rw [eR] at plain
          by_cases z : slots (.enm t V) = []
          · obtain ⟨m2, fr, M2, S2, _⟩ := plain Me E St
            rw [z]
            exact ⟨ct, cs, m2, .cons (.step_seq _ _ _ _ _ _ _) (.cons (.step_skip_seq _ _ _ _ _ _) (.one (.step_return_1 _ _ _ _ _ _ _ _ _ (.eval_Etempvar _ _ _ p) (cst m) fr))),
              fun _ => A, M2, S2, fun h => absurd rfl h⟩
          · obtain ⟨b, rfl, gr⟩ := R z
            -- the buffer belongs to the caller
            obtain ⟨hB, n, Bk, ln, sm⟩ : b ∈ Bs' ∧ ∃ n, BufOK m b n ∧ 0 + (slots (.enm t V)).length ≤ n ∧ n < 2 ^ 32 := by
              cases kF with
              | nil => obtain ⟨rfl, _, _, q⟩ := St; rcases q with q | q <;> cases q
              | cons fr kF =>
                obtain ⟨F', cf', e', le', k', Bs2, rp', I', gd, _, _, _, E', Q, _⟩ := St
                obtain ⟨b', e1, hb', rfl⟩ := Q z
                cases e1
                have mem := List.mem_of_getElem? gd
                have l := le_bufN mem
                have p0 : 0 < (slots (.enm t V)).length := List.length_pos_iff.2 z
                refine ⟨hb', bufN F'.tys, ?_, by omega, (facts I'.tr).small⟩
                rcases E' with ⟨z', _⟩ | ⟨_, b2, e2, _, _, _, _, B⟩
                · omega
                · have : b2 = b := by
                    have := congrArg (PTree.get bid) e2
                    rw [env1, env1, PTree.gss, PTree.gss] at this
                    cases this; rfl
                  rw [← this]; exact B
            obtain ⟨vb, nb⟩ := St.valid b hB
            obtain ⟨j, m1, S1, pb, u1, _, ld⟩ := storeS_ok (xi := xi) (ge := ge) (cf := cf) (K := .Kseq (.Sreturn (some (.Etempvar (tid 0 false) (cT (.enm t V))))) k) (e := en) gr sm (slots (.enm t V)) cs 0 m A.1 oa
              (fun i c h => by rw [Nat.zero_add]; exact ps i c h) Bk ln vb
            obtain ⟨m2, fr, M2, S2, uf⟩ := plain (Me.keep (keep_mono u1 fun b' v e => nb (e ▸ v))) (E.mono fun b _ v => pb b v) (St.mono fun b _ v => pb b v)
            refine ⟨ct, cs, m2, .cons (.step_seq _ _ _ _ _ _ _) (.steps S1 (.cons (.step_skip_seq _ _ _ _ _ _) (.one (.step_return_1 _ _ _ _ _ _ _ _ _ (.eval_Etempvar _ _ _ p) (cst m1) fr)))),
              fun _ => A, M2, S2, fun _ b' e1 i T c a c' => ?_⟩
            cases e1
            have := ld i T c a c'; rw [Nat.zero_add] at this
            exact Memory.Mem.load_unchanged_on _ _ _ _ _ _ _ uf (fun _ _ => .inr hB) this
    obtain ⟨cv, cs, m2, st, r, M2, S2, ld⟩ := hr
    cases kF with
    | nil =>
      cases d <;> rename_i d <;> cases d
      obtain ⟨e1, e2, _, sc⟩ := S2
      refine ⟨rfl, _, st, cv, m2, by rw [e2], M2, fun h => ?_⟩
      have r := r (by rw [e1]; exact h)
      rw [e1] at r
      have sc := sc.resolve_left h
      revert r sc; cases R0 <;> intro r sc <;> first | exact r.2 | cases sc
    | cons fr kF =>
      cases d <;> rename_i d <;> cases d
      obtain ⟨F', cf', e', le', k', Bs2, rp', I', gd, eK, L2, In, E', Q, R', St'⟩ := S2
      rw [eK] at st
      have J' : Ini F' fr.l (up fr.s fr.d (s 0)) := by
        intro hA u'
        by_cases z0 : fr.d = 0
        · have : F.ret = F'.ret := by
            have a := ret0 (facts I'.tr).ne; rw [z0, a] at gd; exact (Option.some.inj gd).symm
          have := n0 (by rw [this]; exact u')
          simpa [up, z0] using this
        · simp only [up, if_neg (Ne.symm z0)]; exact In z0 hA u'
      have back := fun (S : state) (g : Plus xi ge (.State cf' (aftE (bufN F'.tys) F.ret fr.d fr.l) k' e' (set_opttemp (if F.ret = .unit then none else some (tid fr.d false)) cv le') m2) S) =>
        Plus.then st (Steps.trans (.step (.step_returnstate _ _ _ _ _ _ _) (.one (.step_skip_seq _ _ _ _ _ _))) g.choose_spec.2)
      by_cases z : slots F.ret = []
      · have L3 : LR μ F'.tys (up fr.s fr.d (s 0)) (set_opttemp (if F.ret = .unit then none else some (tid fr.d false)) cv le') ∧
            PTree.get rid (set_opttemp (if F.ret = .unit then none else some (tid fr.d false)) cv le') = PTree.get rid le' := by
          by_cases u : F.ret = .unit
          · rw [if_pos u]; rw [u] at gd; exact ⟨L2.unit gd, rfl⟩
          · rw [if_neg u]
            refine ⟨L2.change .tid fun U gu _ => ?_, (Off.tid : Off fr.d _ _).rid⟩
            rw [gd] at gu; cases gu
            have r := r u
            have c0 : cs = [] := by
              have := (r.len (X.rval.resolve_left u)).1
              rw [z] at this; exact List.length_eq_zero_iff.1 this
            subst c0
            exact r.locs (X.rval.resolve_left u) (PTree.gss _ _ _) (fun i c h => by simp at h)
        obtain ⟨S', st', ms⟩ := enter_ok (xi := xi) (ge := ge) hP I' (⟨L3.1, M2, _, _, _, E', fun q => by rw [L3.2]; exact R' q, St'⟩ : Here P M μ R0 K0 D m0 F' h _ kF e' _ m2 k') J' rfl nu
        exact ⟨rfl, S', back S' (by unfold aftE; rw [if_pos z]; exact .one st'), ms⟩
      · have u : F.ret ≠ .unit := fun u => z (by rw [u]; rfl)
        obtain ⟨b, rfl, _, rfl⟩ := Q z
        have r := r u
        obtain ⟨len, sall⟩ := r.len (X.rval.resolve_left u)
        obtain ⟨j, le3, S3, of, t1, _, g2⟩ := setS_ok (xi := xi) (ge := ge) (cf := cf') (k := .Kseq (.Sgoto (lab fr.l)) k') (e := env1 (bufN F'.tys) b) (m := m2) (x := fr.d)
          (es := loadE (bufN F'.tys) 0 (slots F.ret)) (cs := cs) (j := 0) (le := PTree.set (tid fr.d false) cv le')
          (fun le' _ => loads_ok bufE_ok sall len fun i T c a c' => by rw [Nat.zero_add]; exact ld z b rfl i T c a c')
        have of' : Off fr.d le' le3 := Off.trans .tid of
        have L3 : LR μ F'.tys (up fr.s fr.d (s 0)) le3 := L2.change of' fun U gu _ => by
          rw [gd] at gu; cases gu
          exact r.locs (X.rval.resolve_left u) ((t1 false).trans (PTree.gss _ _ _)) g2
        obtain ⟨S', st', ms⟩ := enter_ok (xi := xi) (ge := ge) hP I' (⟨L3, M2, _, _, _, E', fun q => by rw [of'.rid]; exact R' q, St'⟩ : Here P M μ R0 K0 D m0 F' h _ kF _ _ m2 k') J' rfl nu
        exact ⟨rfl, S', back S' (by
          unfold aftE; rw [if_neg z, if_neg u]
          exact .cons (.step_seq _ _ _ _ _ _ _) (.steps S3 (.cons (.step_skip_seq _ _ _ _ _ _) (.one st')))), ms⟩
  | call g as d' ty l =>
    simp only [termE] at T; split at T <;> try cases T
    rename_i sg gs; split at T <;> try cases T
    rename_i gd; obtain ⟨gd, idn⟩ := gd; split at T <;> cases T
    rename_i es k1
    obtain ⟨bk, cf', G, fs, ff, lk, pe, re, tr⟩ := Lk _ _ _ _ _ rfl _ gs
    have I' : IsFn P M g G cf' := ⟨lk, tr⟩
    cases ev : evVals s as with
    | none =>
      have n : next M.erase f s kF (.call g as d' ty l) = .ub := by simp only [next, stepM, lk, ev]
      cases d <;> rename_i d <;> rw [n] at d <;> first | exact absurd rfl nu | cases d
    | some vs =>
      by_cases ln : vs.length = G.fn.nargs
      · have n : next M.erase f s kF (.call g as d' ty l) = .to g (some 0) (⟨f, d', l, s⟩ :: kF) (argL vs) := by
          simp only [next, stepM, lk, ev, if_pos ln]
        cases d <;> rename_i d <;> rw [n] at d <;> cases d
        obtain ⟨_, Me, Bs, Bs', rp, E, R, St⟩ := H
        obtain ⟨cvs, Es, A⟩ := evals_ok (ge := ge) (e := en) (m := m) L' k1 ev
        have Y := facts tr
        have ft : type_of_function cf' = fnTy sg := by
          unfold type_of_function fnTy; rw [Y.params, hid_types, Y.ret, Y.cc, pe, re]
        rw [pe] at A
        -- the hidden argument
        obtain ⟨hv, rp', HV, Eh, Q⟩ : ∃ hv rp', Hid G.ret rp' hv ∧
            eval_exprlist ge en le m ((if slots sg.ret = [] then [] else [bufE (bufN F.tys)]) ++ es) (hidT sg.ret ++ sg.params.flatMap cTs) (hv ++ cvs) ∧
            (slots sg.ret ≠ [] → ∃ b, rp' = some b ∧ b ∈ Bs ∧ en = env1 (bufN F.tys) b) := by
          unfold Hid hidT; rw [← re]
          by_cases z : slots sg.ret = []
          · simp only [if_pos z]; exact ⟨[], none, rfl, Es, fun h => absurd z h⟩
          · simp only [if_neg z]
            have l := le_bufN (List.mem_of_getElem? gd)
            have p0 : 0 < (slots sg.ret).length := List.length_pos_iff.2 z
            obtain ⟨b, rfl, hb⟩ := E.own (by omega)
            exact ⟨[.Vptr b Integers.Ptrofs.zero], some b, ⟨b, rfl, rfl⟩, .cons _ _ _ _ _ _ _ bufE_ok rfl Es, fun _ => ⟨b, rfl, hb, rfl⟩⟩
        obtain ⟨S', st, ms⟩ := call_ok (xi := xi) (ge := ge) (kF := ⟨f, d', l, s⟩ :: kF)
          (K := .Kcall (if sg.ret = .unit then none else some (tid d' false)) cf en le (.Kseq (aftE (bufN F.tys) sg.ret d' l) k))
          hK I' A HV Me ⟨F, cf, en, le, k, Bs', rp, I, by rw [gd, re], by rw [re], L', fun nz hA => hb (by have := Rk.2 (l, b || d' == 0) (by simp [succs, initSs]) hA; simpa [nz] using this), E, by rw [← re]; exact Q, R, St⟩ rfl nu
        · refine ⟨rfl, S', .cons (.step_seq _ _ _ _ _ _ _) (.cons (.step_call _ _ _ _ _ _ _ _ (hidT sg.ret ++ sg.params.flatMap cTs) (cT sg.ret) cc_default (.Vptr bk Integers.Ptrofs.zero) (hv ++ cvs) (.Internal cf') rfl ?_ Eh ?_ ft) st), ms⟩
          · exact .eval_Elvalue _ _ _ _ _ (.eval_Evar_global _ _ _ (E.glob idn) fs) (.deref_loc_reference rfl)
          · exact (Globalenvs.Genv.find_funct_find_funct_ptr _ _ _ _).trans ff
      · have n : next M.erase f s kF (.call g as d' ty l) = .ub := by simp only [next, stepM, lk, ev, if_neg ln]
        cases d <;> rename_i d <;> rw [n] at d <;> first | exact absurd rfl nu | cases d
/-- **Terminators.** -/
theorem term_ok (hP : noLab P) (hK : call_cont K0 = K0) (Lk : Linked P ge M) {f F cf t ts s le h m kF k b c e} {en : env}
    (I : IsFn P M f F cf) (T : termE P (sigsFrom 0 M) F.tys F.ret t = some ts) (H : Here P M μ R0 K0 D m0 F h s kF en le m k)
    (hb : b = true → F.ret ≠ .unit → s 0 ≠ .uninit)
    (Rk : RestOK F [] t b) (d : Calls.Step M.erase (.run f [] t h s kF) e c) (nu : c ≠ .ub) :
    e = [] ∧ ∃ S', Plus xi ge (.State cf ts k en le m) S' ∧ MS P M μ R0 K0 D m0 c S' :=
  term_ok_at hP hK (fun g _ _ _ _ _ sg h => Lk g sg h) I T H hb Rk d nu
end
end MIR.Cl
