-- SPDX-License-Identifier: Apache-2.0
/-
  The world outside of a kernel as an external function, for CompCert's theorem.

  A kernel that is one closed program hands over to the programs in user mode by calling a function that isn't part of it:
  `why = user(&kernel, cr3)`.  It returns at the next interrupt.  Until then the programs may have changed the kernel's
  memory (their own pages lie there).  This file gives such a call a meaning in CompCert's terms (`UserSem`): it shows all
  that the kernel's memory contains, as one event, and then changes that memory as some `World` says.  And it proves the
  properties that CompCert asks of every external function (`user_ok`), so that the compiler's theorem covers it.

  Main definitions: `World`, `UserSem`, `outside`.  Main theorem: `user_ok`.
-/
import CSim
open FailKAT
namespace MIR.Cl
open CompCert4Lean.Foundation.Numbers.Rocq.Coq (zOfInt Z intOfZ intOfZ_injective zOfInt_intOfZ)
open CompCert4Lean.Lib CompCert4Lean.Common CompCert4Lean.Common.Values CompCert4Lean.Common.Events
open CompCert4Lean.Common.Memory
open CompCert4Lean.Common.Memtype
open CompCert4Lean.Common.AST (signature memory_chunk)
open CompCert4Lean.Common.Globalenvs
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-- the place of word `i` behind `o` -/
def at8 (o : Z) (i : Nat) : Z := zOfInt (intOfZ o + 8 * i)
theorem at8_val (o i) : intOfZ (at8 o i) = intOfZ o + 8 * i := iz _
/-- `n` words `w` lie at `o` in block `b`, and can be written -/
def Words (m : mem) (b : block) (o : Z) (n : Nat) (w : Nat → Integers.int64) : Prop :=
  ∀ i, i < n → Mem.load .Mint64 m b (at8 o i) = some (.Vlong (w i)) ∧ Mem.valid_access m .Mint64 b (at8 o i) Writable
/-- write `n` words `w` at `o` -/
def puts (b : block) (o : Z) (w : Nat → Integers.int64) : Nat → mem → Option mem
  | 0, m => some m
  | n + 1, m => (puts b o w n m).bind fun m1 => Mem.store .Mint64 m1 b (at8 o n) (.Vlong (w n))
/-- **What the world does** when the kernel hands over with the words `ws` in its memory and `c` for CR3: the new words, and the
    reason why the kernel is called again.  `r` stands for everything that the kernel doesn't know: any 64 bits, which CompCert
    calls an event value. -/
abbrev World := (ws : List Integers.int64) → (c : Integers.int64) → (r : eventval) → (Nat → Integers.int64) × Integers.int64
def wordsOf (n : Nat) (w : Nat → Integers.int64) : List Integers.int64 := (List.range n).map w
/-- the event: everything that is in the memory, CR3, and `r` -/
def handover (nm : CompCert4Lean.Foundation.RocqString.Rocq.Coq.Strings.String.string) (n : Nat) (w : Nat → Integers.int64) (c : Integers.int64) (r : eventval) : event :=
  .Event_syscall nm (.EVlong c :: (wordsOf n w).map .EVlong) r
/-- **`user(&kernel, c)`** -/
inductive UserSem (nm : CompCert4Lean.Foundation.RocqString.Rocq.Coq.Strings.String.string) (n : Nat) (U : World) (ge : Senv.t) : List val → mem → trace → val → mem → Prop
  | intro (b : block) (ofs : Integers.ptrofs) (c : Integers.int64) (m : mem) (w : Nat → Integers.int64) (r : eventval) (m' : mem)
      (long : eventval_type r = .Tlong) (valid : eventval_valid ge r) (get : Words m b (Integers.Ptrofs.unsigned ofs) n w) (put : puts b (Integers.Ptrofs.unsigned ofs) (U (wordsOf n w) c r).1 n m = some m') :
      UserSem nm n U ge [.Vptr b ofs, .Vlong c] m [handover nm n w c r] (.Vlong (U (wordsOf n w) c r).2) m'

/-! ## Reading and writing words -/
theorem wordsOf_congr {n w w'} (h : ∀ i, i < n → w i = w' i) : wordsOf n w = wordsOf n w' :=
  List.map_congr_left fun i l => h i (List.mem_range.1 l)
theorem wordsOf_inj {n w w'} (h : wordsOf n w = wordsOf n w') : ∀ i, i < n → w i = w' i := fun i l =>
  List.map_inj_left.1 h i (List.mem_range.2 l)
theorem bind_some {α β} {o : Option α} {f : α → Option β} {b} (h : o.bind f = some b) : ∃ a, o = some a ∧ f a = some b := Option.bind_eq_some_iff.1 h
section
variable {b : block} {o : Z} {w : Nat → Integers.int64}
theorem puts_access : ∀ {n m m'}, puts b o w n m = some m' → ∀ {ch b' z p}, Mem.valid_access m ch b' z p → Mem.valid_access m' ch b' z p
  | 0, m, m', h, _, _, _, _, v => by cases h; exact v
  | n + 1, m, m', h, _, _, _, _, v => by
    obtain ⟨m1, h1, h2⟩ := bind_some h
    exact Mem.store_valid_access_1 _ _ _ _ _ _ h2 _ _ _ _ (puts_access h1 v)
theorem puts_some : ∀ {n m}, (∀ i, i < n → Mem.valid_access m .Mint64 b (at8 o i) Writable) → ∃ m', puts b o w n m = some m'
  | 0, m, _ => ⟨m, rfl⟩
  | n + 1, m, h => by
    obtain ⟨m1, e⟩ := puts_some (n := n) fun i l => h i (by omega)
    obtain ⟨m2, e2⟩ := Mem.valid_access_store m1 .Mint64 b (at8 o n) (.Vlong (w n)) (puts_access e (h n (by omega)))
    exact ⟨m2, by unfold puts; rw [e]; exact e2⟩
theorem puts_block : ∀ {n m m'}, puts b o w n m = some m' → ∀ {b'}, Mem.valid_block m b' → Mem.valid_block m' b'
  | 0, m, m', h, _, v => by cases h; exact v
  | n + 1, m, m', h, _, v => by
    obtain ⟨m1, h1, h2⟩ := bind_some h
    exact Mem.store_valid_block_1 _ _ _ _ _ _ h2 _ (puts_block h1 v)
theorem puts_perm : ∀ {n m m'}, puts b o w n m = some m' → ∀ {b' z k p}, Mem.perm m' b' z k p → Mem.perm m b' z k p
  | 0, m, m', h, _, _, _, _, v => by cases h; exact v
  | n + 1, m, m', h, _, _, _, _, v => by
    obtain ⟨m1, h1, h2⟩ := bind_some h
    exact puts_perm h1 (Mem.perm_store_2 _ _ _ _ _ _ h2 _ _ _ _ v)
theorem puts_same {P : block → Z → Prop} : ∀ {n m m'}, puts b o w n m = some m' → (∀ i, i < n → ∀ z, intOfZ (at8 o i) ≤ intOfZ z → intOfZ z < intOfZ (at8 o i) + 8 → ¬ P b z) →
    Mem.unchanged_on P m m'
  | 0, m, m', h, _ => by cases h; exact Mem.unchanged_on_refl _ _
  | n + 1, m, m', h, q => by
    obtain ⟨m1, h1, h2⟩ := bind_some h
    refine Mem.unchanged_on_trans _ _ _ _ (puts_same h1 fun i l => q i (by omega)) (Mem.store_unchanged_on _ _ _ _ _ _ _ h2 fun z hz => q n (by omega) z hz.1 ?_)
    have := hz.2
    have : intOfZ z < intOfZ (CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.add (at8 o n) (Memdata.size_chunk .Mint64)) := this
    rw [zadd] at this; exact this
/-- the words are there afterwards -/
theorem puts_get : ∀ {n m m'}, puts b o w n m = some m' → ∀ i, i < n → Mem.load .Mint64 m' b (at8 o i) = some (.Vlong (w i))
  | 0, _, _, _, i, l => by omega
  | n + 1, m, m', h, i, l => by
    obtain ⟨m1, h1, h2⟩ := bind_some h
    by_cases e : i = n
    · subst e; exact Mem.load_store_same _ _ _ _ _ _ h2
    · rw [Mem.load_store_other _ _ _ _ _ _ h2 _ _ _ (.inr (.inl ?_))]
      · exact puts_get h1 i (by omega)
      · show intOfZ (CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.add (at8 o i) (Memdata.size_chunk .Mint64)) ≤ intOfZ (at8 o n)
        rw [zadd, at8_val, at8_val]; show _ + (8 : Int) ≤ _; omega
/-- nothing else has changed -/
theorem puts_other : ∀ {n m m'}, puts b o w n m = some m' → ∀ {ch b' z}, (b' ≠ b ∨ intOfZ z + intOfZ (Memdata.size_chunk ch) ≤ intOfZ o ∨ intOfZ o + 8 * n ≤ intOfZ z) →
    Mem.load ch m' b' z = Mem.load ch m b' z
  | 0, _, _, h, _, _, _, _ => by cases h; rfl
  | n + 1, m, m', h, ch, b', z, q => by
    obtain ⟨m1, h1, h2⟩ := bind_some h
    rw [Mem.load_store_other _ _ _ _ _ _ h2 _ _ _ ?_]
    · exact puts_other h1 (q.imp id (Or.imp id fun q => by omega))
    · refine q.imp id (Or.imp (fun q => ?_) fun q => ?_)
      · show intOfZ (CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.add z (Memdata.size_chunk ch)) ≤ intOfZ (at8 o n)
        rw [zadd, at8_val]; omega
      · show intOfZ (CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.add (at8 o n) (Memdata.size_chunk .Mint64)) ≤ intOfZ z
        rw [zadd, at8_val]; show _ + (8 : Int) ≤ _; omega
theorem puts_extends : ∀ {n m m' k}, puts b o w n m = some m' → Mem.«extends» m k → ∃ k', puts b o w n k = some k' ∧ Mem.«extends» m' k'
  | 0, m, m', k, h, x => by cases h; exact ⟨k, rfl, x⟩
  | n + 1, m, m', k, h, x => by
    obtain ⟨m1, h1, h2⟩ := bind_some h
    obtain ⟨k1, e1, x1⟩ := puts_extends h1 x
    obtain ⟨k2, e2, x2⟩ := Mem.store_within_extends _ _ _ _ _ _ _ (.Vlong (w n)) x1 h2 (.lessdef_refl _)
    exact ⟨k2, by unfold puts; rw [e1]; exact e2, x2⟩
theorem at8_add (o d : Z) (i) : CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.add (at8 o i) d = at8 (CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.add o d) i :=
  intOfZ_injective (by rw [zadd, at8_val, at8_val, zadd]; omega)
theorem puts_inject {f b'} {d : Z} (hf : f b = some (b', d)) : ∀ {n m m' k}, puts b o w n m = some m' → Mem.inject f m k →
    ∃ k', puts b' (CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.add o d) w n k = some k' ∧ Mem.inject f m' k'
  | 0, m, m', k, h, x => by cases h; exact ⟨k, rfl, x⟩
  | n + 1, m, m', k, h, x => by
    obtain ⟨m1, h1, h2⟩ := bind_some h
    obtain ⟨k1, e1, x1⟩ := puts_inject hf h1 x
    obtain ⟨k2, e2, x2⟩ := Mem.store_mapped_inject _ _ _ _ _ _ _ _ _ _ (.Vlong (w n)) x1 h2 hf (.inject_long _)
    exact ⟨k2, by unfold puts; rw [e1]; exact (at8_add o d n) ▸ e2, x2⟩
end

/-! ## What CompCert asks of an external function -/
theorem access_perm {m b z z' p} (v : Mem.valid_access m .Mint64 b z p) (h1 : intOfZ z ≤ intOfZ z') (h2 : intOfZ z' < intOfZ z + 8) : Mem.perm m b z' Cur p :=
  v.1 z' ⟨h1, by show intOfZ z' < intOfZ (CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.add z (Memdata.size_chunk .Mint64)); rw [zadd]; exact h2⟩
/-- **`UserSem` is a possible external function for CompCert**, for every world. -/
theorem user_ok (nm n) (U : World) (sg : signature) (hr : sg.sig_res = .Xlong) : extcall_properties (UserSem nm n U) sg where
  ec_well_typed := by rintro _ _ _ _ _ _ ⟨⟩; rw [hr]; trivial
  ec_symbols_preserved := by 
    rintro ge1 ge2 _ _ _ _ _ q ⟨⟩
    refine .intro _ _ _ _ _ _ _ ‹_› ?_ ‹_› ‹_›
    rename_i r _ v _ _; cases r <;> first | trivial | exact (q.2.1 _).trans v
  ec_valid_block := by rintro _ _ _ _ _ _ b ⟨⟩ v; exact puts_block ‹_› v
  ec_max_perm := by rintro _ _ _ _ _ _ b o p ⟨⟩ v h; exact puts_perm ‹_› h
  ec_readonly := by
    rintro _ _ m1 _ _ m2 b o k bytes H v l q
    refine unchanged_on_readonly m1 m2 b o k bytes ?_ v l q
    cases H with
    | intro b ofs c _ w r _ long valid get put =>
      exact puts_same put fun i l z h1 h2 h => h (Mem.perm_cur_max _ _ _ _ (access_perm (get i l).2 h1 h2))
  ec_mem_extends := by
    rintro ge _ m1 _ _ m2 k1 vargs' H x l
    cases H with
    | intro b ofs c _ w r _ long valid get put =>
      cases l with
      | lessdef_list_cons _ v1 _ _ l1 l =>
        cases l with
        | lessdef_list_cons _ v2 _ _ l2 l =>
          cases l; cases l1; cases l2
          obtain ⟨k2, e, x2⟩ := puts_extends put x
          refine ⟨_, k2, .intro b ofs c k1 w r k2 long valid (fun i l => ⟨?_, Mem.valid_access_extends _ _ _ _ _ _ x (get i l).2⟩) e, .lessdef_refl _, x2, ?_⟩
          · obtain ⟨v, a, d⟩ := Mem.load_extends _ _ _ _ _ _ x (get i l).1
            cases d; exact a
          · exact puts_same e fun i l z h1 h2 h => h (Mem.perm_cur_max _ _ _ _ (Mem.perm_implies _ _ _ _ _ _ (access_perm (get i l).2 h1 h2) (perm_any_N _)))
  ec_mem_inject := by
    rintro ge1 ge2 _ m1 _ _ m2 f k1 vargs' si H x l
    cases H with
    | intro b ofs c _ w r _ long valid get put =>
      cases l with
      | inject_list_cons _ v1 _ _ l1 l =>
        cases l with
        | inject_list_cons _ v2 _ _ l2 l =>
          cases l; cases l2
          cases l1 with
          | inject_ptr _ _ b' ofs' d hf ho =>
            subst ho
            -- the address in the other memory; nobody looks at it if there are no words
            have ad : 0 < n → Integers.Ptrofs.unsigned (Integers.Ptrofs.add ofs (Integers.Ptrofs.repr d)) = CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.add (Integers.Ptrofs.unsigned ofs) d := fun p =>
              Mem.address_inject f m1 k1 b ofs b' d Writable x (access_perm (get 0 p).2 (by rw [at8_val]; omega) (by rw [at8_val]; omega)) hf
            have sepr : ∀ b1 b2 delta, f b1 = none → f b1 = some (b2, delta) → ¬ Mem.valid_block m1 b1 ∧ ¬ Mem.valid_block k1 b2 := fun _ _ _ h g => by rw [h] at g; cases g
            have valid2 : eventval_valid ge2 r := by cases r <;> first | trivial | exact (si.1 _).trans valid
            by_cases p : 0 < n
            · obtain ⟨k2, e, x2⟩ := puts_inject hf put x
              rw [← ad p] at e
              refine ⟨f, _, k2, .intro b' _ c k1 w r k2 long valid2 (fun i l => ?_) e, .inject_long _, x2, ?_, ?_, fun _ _ _ h => h, sepr⟩
              · rw [ad p, ← at8_add]
                refine ⟨?_, Mem.valid_access_inject _ _ _ _ _ _ _ _ _ hf x (get i l).2⟩
                obtain ⟨v, a, d⟩ := Mem.load_inject _ _ _ _ _ _ _ _ _ x (get i l).1 hf
                cases d; exact a
              · exact puts_same put fun i l z h1 h2 h => by unfold loc_unmapped at h; rw [hf] at h; cases h
              · refine puts_same e fun i l z h1 h2 h => h b d hf ?_
                rw [ad p, at8_val, zadd] at h1 h2
                refine Mem.perm_cur_max _ _ _ _ (Mem.perm_implies _ _ _ _ _ _ (access_perm (get i l).2 ?_ ?_) (perm_any_N _))
                · show _ ≤ intOfZ (CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.sub z d); rw [at8_val, zsub]; omega
                · show intOfZ (CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.sub z d) < _; rw [at8_val, zsub]; omega
            · obtain rfl : n = 0 := by omega
              cases put
              exact ⟨f, _, k1, .intro b' _ c k1 w r k1 long valid2 (fun i l => absurd l (Nat.not_lt_zero _)) rfl, .inject_long _, x, Mem.unchanged_on_refl _ _, Mem.unchanged_on_refl _ _, fun _ _ _ h => h, sepr⟩
  ec_trace_length := by rintro _ _ _ _ _ _ ⟨⟩; exact Nat.le_refl _
  ec_receptive := by
    rintro ge _ m _ _ m1 t2 H h
    cases H with
    | intro b ofs c _ w r _ long valid get put =>
      cases h with
      | match_traces_syscall _ _ _ r2 _ v2 same =>
        obtain ⟨m2, e⟩ := puts_some (w := (U (wordsOf n w) c r2).1) fun i l => (get i l).2
        exact ⟨_, m2, .intro b ofs c m w r2 m2 (same ▸ long) v2 get e⟩
  ec_determ := by
    rintro ge _ m _ _ m1 _ _ m2 H1 H2
    cases H1 with
    | intro b ofs c _ w r _ long valid get put =>
      cases H2 with
      | intro _ _ _ _ w2 r2 _ long2 valid2 get2 put2 =>
        have e : wordsOf n w2 = wordsOf n w := wordsOf_congr fun i l => by
          have := (get2 i l).1.symm.trans (get i l).1
          injection this with this; injection this
        rw [e] at put2 ⊢
        unfold handover
        rw [e]
        refine ⟨.match_traces_syscall _ _ _ _ valid valid2 (long.trans long2.symm), fun h => ?_⟩
        injection h with h; injection h with _ _ h
        subst h; rw [put] at put2; cases put2; exact ⟨rfl, rfl⟩

/-- the external functions of a kernel whose only one is `user` -/
def outside (nm : CompCert4Lean.Foundation.RocqString.Rocq.Coq.Strings.String.string) (n : Nat) (U : World) (sg : signature) : ExternalCalls.ExternalCalls where
  external := {
    sem := fun nm' sg' ge vs m t v m' => (nm' = nm ∧ sg' = sg ∧ sg.sig_res = .Xlong) ∧ UserSem nm n U ge vs m t v m'
    properties := fun nm' sg' => by
      by_cases h : nm' = nm ∧ sg' = sg ∧ sg.sig_res = .Xlong
      · have := user_ok nm n U sg h.2.2
        rw [h.2.1]
        simpa only [h, true_and, and_true, and_self] using this
      · constructor <;> intros <;> exact absurd (And.left ‹_ ∧ _›) h }
  inlineAssembly := {
    sem := fun _ _ _ _ _ _ _ _ => False
    properties := fun _ _ => by constructor <;> intros <;> exact False.elim ‹_› }
#print axioms user_ok
end MIR.Cl
