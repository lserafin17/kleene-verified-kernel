-- SPDX-License-Identifier: LicenseRef-INRIA-CompCert
/-
  Calls, returns and frames as instructions on numbers: `Pallocframe`, `Pfreeframe`, `Pcall_s`, `Pjmp_s` and `Pret`, which `LowerSound.lean` leaves out.
    Part 1  words in memory
    Part 2  the stack: one part of memory, in which each frame lies right below the one before
    Part 3  what instructions leave alone
    Part 4  single instructions of the processor
    Part 5  the instructions for calls, returns and frames; return addresses as tokens
    Part 6  runs with calls: `calls_run`, `program_ends`
    Part 7  an example, proved from beginning to end: `Calls.seven_on_cpu`
  This file depends on code under INRIA's non-commercial license (see ../README.md).
-/
import LowerSound
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace Lower
open CompCert4Lean CompCert4Lean.Lib CompCert4Lean.Lib.Integers CompCert4Lean.Common CompCert4Lean.Common.Values CompCert4Lean.Common.Memory CompCert4Lean.Common.Memtype
open CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Common.Memdata (memval)
open CompCert4Lean.X86.Asm (instruction addrmode testcond ireg regset nextinstr nextinstr_nf)
open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open Machine

/-! ## Part 1. Bytes and words of a processor's memory -/
section
variable {mm : Word → BitVec 8}
theorem rdN_congr {mm mm' : Word → BitVec 8} : ∀ (n : Nat) (a : Word), (∀ j, j < n → mm (a + BitVec.ofNat 64 j) = mm' (a + BitVec.ofNat 64 j)) → rdN mm n a = rdN mm' n a
  | 0, _, _ => rfl
  | n + 1, a, h => by
    unfold rdN
    have h0 := h 0 (Nat.succ_pos _)
    rw [show a + BitVec.ofNat 64 0 = a by simp] at h0
    rw [h0, rdN_congr (mm := mm) (mm' := mm') n (a + 1) fun j l => by
      have := h (j + 1) (Nat.succ_lt_succ l)
      rw [show a + BitVec.ofNat 64 (j + 1) = a + 1 + BitVec.ofNat 64 j by rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega] at this
      exact this]
/-- the address `p`, a number below 2^64 -/
abbrev W (p : Nat) : Word := BitVec.ofNat 64 p
theorem W_add (p j : Nat) : W p + W j = W (p + j) := (BitVec.ofNat_add p j).symm
theorem W_nat {p : Nat} (h : p < 2 ^ 64) : (W p).toNat = p := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt h
theorem W_sub {p q : Nat} (hp : p < 2 ^ 64) (hq : q < 2 ^ 64) : (W p - W q).toNat = if q ≤ p then p - q else 2 ^ 64 + p - q := by
  rw [BitVec.toNat_sub, W_nat hp, W_nat hq]; split <;> omega
/-- eight bytes that are written are read again -/
theorem rd_wr_same {p : Nat} (hp : p + 8 < 2 ^ 64) (x : Word) : rdN (wrN mm 8 (W p) x.toNat) 8 (W p) = x.toNat := by
  have l := rdN_lt (wrN mm 8 (W p) x.toNat) 8 (W p)
  have : BitVec.ofNat 64 (rdN (wrN mm 8 (W p) x.toNat) 8 (W p)) = x := word_ext fun j lj => by
    have := rd_byte (wrN mm 8 (W p) x.toNat) 8 (W p) j lj
    apply BitVec.eq_of_toNat_eq
    unfold byte
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show rdN _ 8 _ < 2 ^ 64 from l)]
    refine this.trans ?_
    unfold wrN
    rw [show W p + BitVec.ofNat 64 j - W p = BitVec.ofNat 64 j by rw [BitVec.add_comm, BitVec.add_sub_cancel], BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show j < 2 ^ 64 by omega), if_pos lj, BitVec.toNat_ofNat]
  have := congrArg BitVec.toNat this
  rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show rdN _ 8 _ < 2 ^ 64 from l)] at this
/-- ... and others stay -/
theorem rd_wr_other {p q v : Nat} (hp : p + 8 < 2 ^ 64) (hq : q + 8 < 2 ^ 64) (d : p + 8 ≤ q ∨ q + 8 ≤ p) : rdN (wrN mm 8 (W q) v) 8 (W p) = rdN mm 8 (W p) :=
  rdN_congr 8 _ fun j lj => by
    unfold wrN
    rw [W_add, W_sub (by omega) (by omega), if_neg (by split <;> omega)]
theorem may_W {f : Word → Bool} : ∀ (n p : Nat), (∀ j, j < n → f (W (p + j)) = true) → may f n (W p) = true
  | 0, _, _ => rfl
  | n + 1, p, h => by
    unfold may
    rw [show f (W p) = true from h 0 (Nat.succ_pos _), show W p + 1 = W (p + 1) from W_add p 1, may_W n (p + 1) fun j l => by have := h (j + 1) (Nat.succ_lt_succ l); rwa [show p + (j + 1) = p + 1 + j by omega] at this]
    rfl
end

/-! ## Part 2. The stack -/
/-- the frames, the last one first, with the sizes that the compiler gave them: `Frames` of `StackBound.lean` -/
abbrev Frames := List (Values.block × Z)
/-- the size of a frame on the processor, a multiple of 16 -/
def size (z : Z) : _root_.Int := (intOfZ z + 15) / 16 * 16
/-- the bytes in use -/
def used : Frames → _root_.Int
  | [] => 0
  | e :: L => size e.2 + used L
/-- the value of rsp in CompCert's semantics -/
def last : Frames → val
  | [] => Vnullptr
  | e :: _ => .Vptr e.1 Ptrofs.zero
/-- each frame lies right below the one before -/
def Placed (adr : Values.block → Word) (top : Nat) : Frames → Prop
  | [] => True
  | e :: L => ((adr e.1).toNat : _root_.Int) = top - used (e :: L) ∧ Placed adr top L
theorem size_ge (z : Z) : intOfZ z ≤ size z ∧ size z < intOfZ z + 16 ∧ size z % 16 = 0 := by unfold size; omega
theorem used_nonneg : ∀ {L : Frames}, (∀ e ∈ L, 0 < intOfZ e.2) → 0 ≤ used L
  | [], _ => _root_.Int.le_refl _
  | e :: L, h => by have := h e List.mem_cons_self; have := size_ge e.2; have := used_nonneg fun x m => h x (List.mem_cons_of_mem _ m); unfold used; omega
theorem placed_in {adr top} : ∀ {L : Frames}, (∀ e ∈ L, 0 < intOfZ e.2) → Placed adr top L → ∀ {b z}, (b, z) ∈ L → (top : _root_.Int) - used L ≤ (adr b).toNat ∧ (adr b).toNat + intOfZ z ≤ top
  | e :: L, h, P, b, z, m => by
    have p1 := h e List.mem_cons_self; have s1 := size_ge e.2; have u1 := used_nonneg fun x m => h x (List.mem_cons_of_mem _ m)
    have P1 := P.1
    unfold used at P1 ⊢
    cases m with
    | head => dsimp only at *; omega
    | tail _ m => have := placed_in (fun x m => h x (List.mem_cons_of_mem _ m)) P.2 m; omega
/-- **The part of memory in which the stack is**: `N` bytes for frames below `top`, and 16 more, which the instructions for calls and returns use.  The processor may read and write there, and has an address space around it -/
structure Zone (rd wr : Word → Bool) (top N : Nat) : Prop where
  low : 0 < (top : _root_.Int) - N - 16
  high : top + 8 < 2 ^ 64
  own : ∀ p : Nat, (top : _root_.Int) - N - 16 ≤ p → p < top → rd (W p) = true ∧ wr (W p) = true
/-- **What is true of compiled code's memory**, with the frames `L`: every byte has an address of its own; the frames are where `Placed` says, and nothing else is in the part for the stack -/
structure Inv (rd wr : Word → Bool) (adr : Values.block → Word) (top N : Nat) (L : Frames) (m : mem) : Prop where
  map : Map rd wr adr m
  zone : ∀ b (o : _root_.Int), Mem.perm m b (zOfInt o) .Cur .Nonempty → (top : _root_.Int) - N - 16 ≤ (adr b).toNat + o → (adr b).toNat + o < top → ∃ z, (b, z) ∈ L ∧ 0 ≤ o ∧ o < intOfZ z
  placed : Placed adr top L
  fit : used L ≤ N
  pos : ∀ e ∈ L, 0 < intOfZ e.2
section
variable {rd wr : Word → Bool} {adr : Values.block → Word} {top N : Nat} {L : Frames} {m : mem} {mm : Word → BitVec 8}
/-- **Nothing is below the last frame** -/
theorem Inv.free (I : Inv rd wr adr top N L m) {b} {o : _root_.Int} (h : Mem.perm m b (zOfInt o) .Cur .Nonempty) (l : (top : _root_.Int) - N - 16 ≤ (adr b).toNat + o) : (top : _root_.Int) - used L ≤ (adr b).toNat + o := by
  have := used_nonneg I.pos
  rcases (by omega : (adr b).toNat + o < (top : _root_.Int) ∨ (top : _root_.Int) ≤ (adr b).toNat + o) with g | g
  · obtain ⟨z, h1, h2, h3⟩ := I.zone b o h l g
    have := placed_in I.pos I.placed h1; omega
  · omega
theorem perm_ne {b o k p} (h : Mem.perm m b o k p) : Mem.perm m b o k .Nonempty := Mem.perm_implies _ _ _ _ _ _ h (by cases p <;> constructor!)
/-- what the processor writes where compiled code has nothing doesn't matter to it -/
theorem Same.beside (S : Same adr m mm) (M : Map rd wr adr m) {p v : Nat} (hp : p + 8 < 2 ^ 64) (f : ∀ b (o : _root_.Int), Mem.perm m b (zOfInt o) .Cur .Nonempty → (adr b).toNat + o < p ∨ (p : _root_.Int) + 8 ≤ (adr b).toNat + o) :
    Same adr m (wrN mm 8 (W p) v) := fun b o h => by
  have i := M.inside b o (perm_ne h)
  have a := at_nat (adr := adr) (b := b) i.1 (by omega)
  have d := f b o (perm_ne h)
  unfold wrN
  rw [BitVec.toNat_sub, W_nat (by omega), if_neg (by omega)]
  exact S b o h
theorem Zone.may (Zn : Zone rd wr top N) {p : Nat} (h1 : (top : _root_.Int) - N - 16 ≤ p) (h2 : p + 8 ≤ top) : may rd 8 (W p) = true ∧ may wr 8 (W p) = true :=
  ⟨may_W 8 p fun j l => (Zn.own (p + j) (by omega) (by omega)).1, may_W 8 p fun j l => (Zn.own (p + j) (by omega) (by omega)).2⟩
/-- **A new frame** -/
theorem Inv.push (Zn : Zone rd wr top N) (I : Inv rd wr adr top N L m) {sz : Z} (pos : 0 < intOfZ sz) (fit : used ((m.nextblock, sz) :: L) ≤ N) (pl : ((adr m.nextblock).toNat : _root_.Int) = top - used ((m.nextblock, sz) :: L)) :
    Inv rd wr adr top N ((m.nextblock, sz) :: L) (Mem.alloc m .Z0 sz).1 := by
  have r : Mem.alloc m .Z0 sz = ((Mem.alloc m .Z0 sz).1, m.nextblock) := rfl
  have un := used_nonneg I.pos
  have sg := size_ge sz
  have u1 : used ((m.nextblock, sz) :: L) = size sz + used L := rfl
  have hi := Zn.high; have lo := Zn.low
  -- a byte is in the new block, or it was there
  have old : ∀ {b} {o : _root_.Int} {k p}, Mem.perm (Mem.alloc m .Z0 sz).1 b (zOfInt o) k p → (b = m.nextblock ∧ 0 ≤ o ∧ o < intOfZ sz) ∨ Mem.perm m b (zOfInt o) k p := fun {b o k p} h => by
    by_cases e : b = m.nextblock
    · subst e
      have := Mem.perm_alloc_3 _ _ _ _ _ r _ _ _ h
      have a : 0 ≤ intOfZ (zOfInt o) := this.1
      have b : intOfZ (zOfInt o) < intOfZ sz := this.2
      rw [intOfZ_zOfInt] at a b
      exact .inl ⟨rfl, a, b⟩
    · exact .inr (Mem.perm_alloc_4 _ _ _ _ _ r _ _ _ _ h e)
  have own : ∀ {o : _root_.Int}, 0 ≤ o → o < intOfZ sz → rd (at_ adr m.nextblock o) = true ∧ wr (at_ adr m.nextblock o) = true := fun {o} a b => by
    have e := at_nat (adr := adr) (b := m.nextblock) a (by omega)
    have := Zn.own (at_ adr m.nextblock o).toNat (by omega) (by omega)
    rwa [show W (at_ adr m.nextblock o).toNat = at_ adr m.nextblock o by simp] at this
  refine ⟨⟨fun b o h => ?_, fun b o b' o' h h' e => ?_, fun b o h => ?_, fun b o h => ?_⟩, fun b o h h1 h2 => ?_, ⟨pl, I.placed⟩, fit, fun e k => ?_⟩
  · rcases old h with ⟨rfl, h1, h2⟩ | h
    · omega
    · exact I.map.inside b o h
  · rcases old h with ⟨rfl, h1, h2⟩ | h <;> rcases old h' with ⟨rfl, h1', h2'⟩ | h'
    · exact ⟨rfl, by omega⟩
    · have := I.free h' (by omega); omega
    · have := I.free h (by omega); omega
    · exact I.map.apart b o b' o' h h' e
  · rcases old h with ⟨rfl, h1, h2⟩ | h
    · exact (own h1 h2).1
    · exact I.map.rd b o h
  · rcases old h with ⟨rfl, h1, h2⟩ | h
    · exact (own h1 h2).2
    · exact I.map.wr b o h
  · rcases old h with ⟨rfl, h1, h2⟩ | h
    · exact ⟨sz, List.mem_cons_self, h1, h2⟩
    · obtain ⟨z, a, b⟩ := I.zone b o h h1 h2; exact ⟨z, List.mem_cons_of_mem _ a, b⟩
  · cases k with
    | head => exact pos
    | tail _ k => exact I.pos e k
/-- there is nothing in it yet -/
theorem same_alloc (S : Same adr m mm) (sz : Z) : Same adr (Mem.alloc m .Z0 sz).1 mm := fun b o h => by
  have r : Mem.alloc m .Z0 sz = ((Mem.alloc m .Z0 sz).1, m.nextblock) := rfl
  by_cases e : b = m.nextblock
  · subst e
    have : cell (Mem.alloc m .Z0 sz).1 m.nextblock o = .Undef := by
      unfold cell
      rw [show (Mem.alloc m .Z0 sz).1.mem_contents = Maps.PMap.set m.nextblock (Maps.ZMap.init memval.Undef) m.mem_contents from rfl, Maps.PMap.gss]; exact Maps.ZMap.gi_proof _ _ _
    rw [this]; exact trivial
  · have : cell (Mem.alloc m .Z0 sz).1 b o = cell m b o := by
      unfold cell
      rw [show (Mem.alloc m .Z0 sz).1.mem_contents = Maps.PMap.set m.nextblock (Maps.ZMap.init memval.Undef) m.mem_contents from rfl, Maps.PMap.gso _ _ e]
    rw [this]; exact S b o (Mem.perm_alloc_4 _ _ _ _ _ r _ _ _ _ h e)
/-- **A frame goes** -/
theorem Inv.pop {b sz m'} (I : Inv rd wr adr top N ((b, sz) :: L) m) (h : Mem.free m b .Z0 sz = some m') : Inv rd wr adr top N L m' := by
  have back : ∀ {b o k p}, Mem.perm m' b o k p → Mem.perm m b o k p := fun q => Mem.perm_free_3 _ _ _ _ _ h _ _ _ _ q
  have p := I.pos (b, sz) List.mem_cons_self
  have := size_ge sz
  have fit := I.fit
  unfold used at fit
  refine ⟨⟨fun b o q => I.map.inside b o (back q), fun b o b' o' q q' => I.map.apart b o b' o' (back q) (back q'), fun b o q => I.map.rd b o (back q), fun b o q => I.map.wr b o (back q)⟩, fun b' o q h1 h2 => ?_, I.placed.2, by dsimp only at *; omega, fun e k => I.pos e (List.mem_cons_of_mem _ k)⟩
  obtain ⟨z, k, a, c⟩ := I.zone b' o (back q) h1 h2
  cases k with
  | head =>
    refine absurd q (Mem.perm_free_2 _ _ _ _ _ h _ _ _ ⟨?_, ?_⟩)
    · show 0 ≤ intOfZ (zOfInt o); rw [intOfZ_zOfInt]; exact a
    · show intOfZ (zOfInt o) < intOfZ sz; rw [intOfZ_zOfInt]; exact c
  | tail _ k => exact ⟨z, k, a, c⟩
theorem same_free {b sz m'} (S : Same adr m mm) (h : Mem.free m b .Z0 sz = some m') : Same adr m' mm := fun b' o q => by
  have := S b' o (Mem.perm_free_3 _ _ _ _ _ h _ _ _ _ q)
  rw [Mem.free_result _ _ _ _ _ h]; exact this
/-- instructions that make and remove no frame -/
theorem Inv.keep {m'} (I : Inv rd wr adr top N L m) (M : Map rd wr adr m') (f : ∀ b o p, Mem.perm m' b o .Cur p → Mem.perm m b o .Cur p) : Inv rd wr adr top N L m' :=
  ⟨M, fun b o h => I.zone b o (f _ _ _ h), I.placed, I.fit, I.pos⟩
end
/-! ## Part 3. What instructions leave alone -/
section
variable {ge : AGe} {rs rs' : regset} {m m' : mem}
theorem of_load {c a rd} (h : X86.Asm.exec_load ge c m a rs rd = .Next rs' m') : m' = m := by
  unfold X86.Asm.exec_load at h
  split at h <;> cases h; rfl
theorem of_store {c a rd l} (h : X86.Asm.exec_store ge c m a rs rd l = .Next rs' m') : ∃ v w, Mem.storev c m v w = some m' := by
  unfold X86.Asm.exec_store at h
  split at h
  · next e => cases h; exact ⟨_, _, e⟩
  · cases h
theorem of_goto {f l} (h : X86.Asm.goto_label f l rs m = .Next rs' m') : m' = m := by
  unfold X86.Asm.goto_label at h
  split at h
  · cases h
  · split at h
    · cases h; rfl
    · cases h
/-- a covered instruction leaves memory as it is, or stores once -/
theorem plain_mem {f i} (p : plain i = true) (h : X86.Asm.exec_instr ge f i rs m = .Next rs' m') : m' = m ∨ ∃ c v w, Mem.storev c m v w = some m' := by
  cases i <;> try (cases p; done)
  all_goals simp only [X86.Asm.exec_instr] at h
  all_goals first
    | (cases h; exact .inl rfl)
    | exact .inl (of_load h)
    | exact .inr ⟨_, of_store h⟩
    | exact .inl (of_goto h)
    | (repeat' split at h) <;> first | (cases h; done) | (cases h; exact .inl rfl) | exact .inl (of_goto h)
theorem store_keeps {c v w} (h : Mem.storev c m v w = some m') : m'.nextblock = m.nextblock ∧ ∀ {b o k p}, Mem.perm m' b o k p → Mem.perm m b o k p := by
  cases v <;> try (cases h; done)
  exact ⟨Mem.nextblock_store _ _ _ _ _ _ h, fun q => Mem.perm_store_2 _ _ _ _ _ _ h _ _ _ _ q⟩
theorem plain_keeps {f i} (p : plain i = true) (h : X86.Asm.exec_instr ge f i rs m = .Next rs' m') : m'.nextblock = m.nextblock ∧ ∀ {b o k p}, Mem.perm m' b o k p → Mem.perm m b o k p := by
  rcases plain_mem p h with rfl | ⟨_, _, _, h⟩
  · exact ⟨rfl, id⟩
  · exact store_keeps h
end
/-! The processor never changes memory where it may not write -/
theorem may_at {f : Word → Bool} : ∀ (n : Nat) (a : Word), may f n a = true → ∀ j, j < n → f (a + BitVec.ofNat 64 j) = true
  | n + 1, a, h, j, l => by
    unfold may at h
    rw [Bool.and_eq_true] at h
    cases j with
    | zero => rw [show a + BitVec.ofNat 64 0 = a by simp]; exact h.1
    | succ j =>
      have := may_at n _ h.2 j (Nat.lt_of_succ_lt_succ l)
      rwa [show a + 1 + BitVec.ofNat 64 j = a + BitVec.ofNat 64 (j + 1) by rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega] at this
theorem wr_rom {wr : Word → Bool} {mm : Word → BitVec 8} {n a v x} (h : may wr n a = true) (r : wr x = false) : wrN mm n a v x = mm x := by
  unfold wrN
  split
  · next l =>
    have := may_at n a h _ l
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel, r] at this; cases this
  · rfl
/-- memory that can only be read holds `rom` -/
def Rom (wr : Word → Bool) (rom : Word → BitVec 8) (s : St) : Prop := ∀ a, wr a = false → s.mem a = rom a
theorem exec_rom {rd wr : Word → Bool} {rom any nxt o s s' a'} (h : exec ⟨rd, wr, any⟩ nxt o s = some (s', a')) (r : Rom wr rom s) : Rom wr rom s' := by
  cases o <;> simp only [exec] at h
  all_goals first
    | (cases h; exact r)
    | (cases h; split <;> exact r)
    | (repeat' split at h) <;> first
      | (cases h; done)
      | (cases h; exact r)
      | (cases h; exact fun a l => (wr_rom ‹_› l).trans (r a l))
      | (cases h; exact fun a l => (wr_rom (And.right ‹_ ∧ _›) l).trans (r a l))
theorem Leads.rom {rd wr code P rom} {x : St × Word} (h : Leads rd wr code P x) (r : Rom wr rom x.1) : Leads rd wr code (fun y => P y ∧ Rom wr rom y.1) x := by
  induction h with
  | here p => exact .here ⟨p, r⟩
  | step a _ ih => exact .step a fun y g => ih y g (by cases g with | go _ e => exact exec_rom e r)

/-! ## Part 4. Single instructions of the processor -/
/-- eight bytes as a word -/
def rd8 (mm : Word → BitVec 8) (a : Word) : Word := BitVec.ofNat 64 (rdN mm 8 a)
theorem rd8_nat (mm : Word → BitVec 8) (a : Word) : rdN mm 8 a = (rd8 mm a).toNat := by
  unfold rd8; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show rdN mm 8 a < 2 ^ 64 from rdN_lt mm 8 a)]
section
variable {rd wr : Word → Bool} {code : Code} {P : St × Word → Prop} {a n : Word} {s : St}
/-- the address of a number of bytes from rsp -/
abbrev sp_ (d : Word) : Addr := ⟨some rsp, none, d⟩
theorem sp_at (d : Word) : (sp_ d).at s = s.g rsp + d := by simp [Addr.at]
theorem i_lea {d x} (c : code a = some (.lea .q d x, n)) (k : ∀ s' : St, s'.g d = x.at s → (∀ r, r ≠ d → s'.g r = s.g r) → s'.fl = s.fl → s'.mem = s.mem → Leads rd wr code P (s', n)) : Leads rd wr code P (s, a) :=
  one c fun any => ⟨_, rfl, k _ (by simp [St.put]) (fun r h => by simp [St.put, h]) rfl rfl⟩
theorem i_imm {d x} (c : code a = some (.imm .q d x, n)) (k : ∀ s' : St, s'.g d = x → (∀ r, r ≠ d → s'.g r = s.g r) → s'.fl = s.fl → s'.mem = s.mem → Leads rd wr code P (s', n)) : Leads rd wr code P (s, a) :=
  one c fun any => ⟨_, rfl, k _ (by simp [St.put]) (fun r h => by simp [St.put, h]) rfl rfl⟩
theorem i_load {d x} (c : code a = some (.load .q false d x, n)) (w : may rd 8 (x.at s) = true) (k : ∀ s' : St, s'.g d = rd8 s.mem (x.at s) → (∀ r, r ≠ d → s'.g r = s.g r) → s'.fl = s.fl → s'.mem = s.mem → Leads rd wr code P (s', n)) : Leads rd wr code P (s, a) :=
  one c fun any => ⟨_, if_pos w, k _ ((if_pos rfl).trans ((BitVec.setWidth_eq _).trans (BitVec.setWidth_eq _))) (fun r h => by simp [St.put, h]) rfl rfl⟩
theorem i_store {r x} (c : code a = some (.store .q x r, n)) (w : may wr 8 (x.at s) = true) (k : Leads rd wr code P ({ s with mem := wrN s.mem 8 (x.at s) (s.g r).toNat }, n)) : Leads rd wr code P (s, a) :=
  one c fun any => ⟨_, if_pos w, k⟩
theorem i_push {r} (c : code a = some (.push r, n)) (w : may wr 8 (s.g rsp - 8) = true) (k : ∀ s' : St, s'.g rsp = s.g rsp - 8 → (∀ r, r ≠ rsp → s'.g r = s.g r) → s'.fl = s.fl → s'.mem = wrN s.mem 8 (s.g rsp - 8) (s.g r).toNat → Leads rd wr code P (s', n)) : Leads rd wr code P (s, a) :=
  one c fun any => ⟨_, if_pos w, k _ (by simp [St.put]) (fun r h => by simp [St.put, h]) rfl rfl⟩
theorem i_pushi {x} (c : code a = some (.pushi x, n)) (w : may wr 8 (s.g rsp - 8) = true) (k : ∀ s' : St, s'.g rsp = s.g rsp - 8 → (∀ r, r ≠ rsp → s'.g r = s.g r) → s'.fl = s.fl → s'.mem = wrN s.mem 8 (s.g rsp - 8) x.toNat → Leads rd wr code P (s', n)) : Leads rd wr code P (s, a) :=
  one c fun any => ⟨_, if_pos w, k _ (by simp [St.put]) (fun r h => by simp [St.put, h]) rfl rfl⟩
theorem i_pushm {x} (c : code a = some (.pushm x, n)) (r : may rd 8 (x.at s) = true) (w : may wr 8 (s.g rsp - 8) = true) (k : ∀ s' : St, s'.g rsp = s.g rsp - 8 → (∀ r, r ≠ rsp → s'.g r = s.g r) → s'.fl = s.fl → s'.mem = wrN s.mem 8 (s.g rsp - 8) (rd8 s.mem (x.at s)).toNat → Leads rd wr code P (s', n)) : Leads rd wr code P (s, a) :=
  one c fun any => ⟨_, (if_pos r).trans (if_pos w), k _ (by simp [St.put]) (fun r h => by simp [St.put, h]) rfl (by show wrN _ _ _ (rdN _ 8 _) = _; rw [rd8_nat])⟩
theorem i_pop {d} (nd : d ≠ rsp) (c : code a = some (.pop d, n)) (r : may rd 8 (s.g rsp) = true) (k : ∀ s' : St, s'.g rsp = s.g rsp + 8 → s'.g d = rd8 s.mem (s.g rsp) → (∀ r, r ≠ rsp → r ≠ d → s'.g r = s.g r) → s'.fl = s.fl → s'.mem = s.mem → Leads rd wr code P (s', n)) : Leads rd wr code P (s, a) :=
  one c fun any => ⟨_, if_pos r, k _ (by simp [St.put, Ne.symm nd]) (by simp [St.put, rd8]) (fun r h h' => by simp [St.put, h, h']) rfl rfl⟩
theorem i_popm {d : Word} (c : code a = some (.popm (sp_ d), n)) (r : may rd 8 (s.g rsp) = true) (w : may wr 8 (s.g rsp + 8 + d) = true) (k : ∀ s' : St, s'.g rsp = s.g rsp + 8 → (∀ r, r ≠ rsp → s'.g r = s.g r) → s'.fl = s.fl → s'.mem = wrN s.mem 8 (s.g rsp + 8 + d) (rd8 s.mem (s.g rsp)).toNat → Leads rd wr code P (s', n)) : Leads rd wr code P (s, a) := by
  have e : (sp_ d).at (s.put rsp (s.g rsp + 8)) = s.g rsp + 8 + d := by rw [sp_at]; simp [St.put]
  refine one c fun any => ⟨_, if_pos ⟨r, e ▸ w⟩, k _ (by simp [St.put]) (fun r h => by simp [St.put, h]) rfl (by show wrN _ _ _ _ = _; rw [e, rd8_nat])⟩
theorem i_jmp {t} (c : code a = some (.jmp t, n)) (k : Leads rd wr code P (s, t)) : Leads rd wr code P (s, a) := one c fun any => ⟨_, rfl, k⟩
theorem i_ret (c : code a = some (.ret, n)) (r : may rd 8 (s.g rsp) = true) (k : ∀ s' : St, s'.g rsp = s.g rsp + 8 → (∀ r, r ≠ rsp → s'.g r = s.g r) → s'.fl = s.fl → s'.mem = s.mem → Leads rd wr code P (s', rd8 s.mem (s.g rsp))) : Leads rd wr code P (s, a) :=
  one c fun any => ⟨_, if_pos r, k _ (by simp [St.put]) (fun r h => by simp [St.put, h]) rfl rfl⟩
end

/-! ## Part 5. Calls, returns and frames

CompCert's semantics counts instructions, so a return address is a place in the program, `Vptr fb k`, and not the address of an instruction.  Compiled code may store it and compute with it like any other pointer.  So that `Holds` stays right about every value, the processor has the number
`adr fb + k` for it (the *token*), and a return finds the address that belongs to it in a table in memory that is only read. -/
/-- a frame's size, as a number of bytes -/
def bytes (z : Z) : Nat := (size z).toNat
/-- the instructions: `ent` says where functions are, `tab` where the table is; `first`: this is the function with which the program begins; `tok`: the token of the place behind this instruction -/
def frame (ent : AST.ident → Word) (tab : Word) (first : Bool) (tok : Word) : instruction → Option (List Op)
  | .Pallocframe sz ra link => some [.lea .q rsp (sp_ (8 - W (bytes sz))), if first then .imm .q rax 0 else .lea .q rax (sp_ (W (bytes sz))), .pushm (sp_ (W (bytes sz) - 8)), .store .q (sp_ (bvp link + 8)) rax, .popm (sp_ (bvp ra))]
  | .Pfreeframe sz ra _ => some [.pushm (sp_ (bvp ra)), .popm (sp_ (W (bytes sz) - 8)), .lea .q rsp (sp_ (W (bytes sz) - 8))]
  | .Pcall_s id _ => some [.pushi tok, .jmp (ent id)]
  | .Pjmp_s id _ => some [.jmp (ent id)]
  | .Pret => some [.push rax, .load .q false rax (sp_ 8), .load .q false rax ⟨none, some (rax, 8), tab⟩, .store .q (sp_ 8) rax, .pop rax, .ret]
  | _ => none
/-- where the processor is: at the instruction that CompCert's program counter names; at `stop`, if that is the null pointer, with which the program ends -/
def Place (C : Values.block → ptrofs → Word) (stop : Word) (v : val) (a : Word) : Prop := (∀ fb o, v = .Vptr fb o → a = C fb o) ∧ (v = Vnullptr → a = stop)
/-- **The processor has what compiled code has.**  `t`: a return address is on the stack above the last frame, as it is between a call and the new frame, and between the end of the frame and the return -/
structure Rel (rd wr : Word → Bool) (adr : Values.block → Word) (top N : Nat) (t : Bool) (L : Frames) (rs : regset) (m : mem) (s : St) : Prop where
  inv : Inv rd wr adr top N L m
  regs : ∀ r, r ≠ .RSP → Holds adr (rs (.IR r)) (s.g (reg r))
  sp : rs (.IR .RSP) = last L
  rsp_ : ((s.g rsp).toNat : _root_.Int) = top - used L - if t then 8 else 0
  zf : Bit (rs (.CR .ZF)) s.fl.zf
  cf : Bit (rs (.CR .CF)) s.fl.cf
  sf : Bit (rs (.CR .SF)) s.fl.sf
  of : Bit (rs (.CR .OF)) s.fl.of
  same : Same adr m s.mem
  ra : t = true → Holds adr (rs .RA) (rd8 s.mem (s.g rsp))
section
variable {rd wr : Word → Bool} {adr : Values.block → Word} {top N : Nat} {L : Frames} {rs rs' : regset} {m m' : mem} {s : St} {t : Bool}
variable {ge : AGe} {sym : AST.ident → Word} {code : Code} {C : Values.block → ptrofs → Word} {stop : Word} {f : X86.Asm.function} {fb : Values.block} {o : ptrofs}
theorem reg_ne {r : ireg} (h : r ≠ .RSP) : reg r ≠ rsp := fun e => h (reg_inj (b := .RSP) e)
theorem word_of {x : Word} {p : Nat} (h : x.toNat = p) : x = W p := by subst h; simp
theorem back1 {x y z : Word} (h : x + 8 = y + z) : x + (8 - z) = y := by bv_omega
theorem back2 {x y z : Word} (h : x + 8 = y + z) : y + (z - 8) = x := by bv_omega
theorem back3 {y z : Word} : y - 8 + (z + 8) = y + z := by bv_omega
/-- eight bytes from `x` on are `x`'s if they have been written -/
theorem rd8_same {mm : Word → BitVec 8} {p : Nat} (hp : p + 8 < 2 ^ 64) (x : Word) : rd8 (wrN mm 8 (W p) x.toNat) (W p) = x := by unfold rd8; rw [rd_wr_same hp]; simp
/-- a store by compiled code doesn't reach below the last frame -/
theorem store_above (I : Inv rd wr adr top N L m) {c v w x k} (C : Chunk c .q false) (h : Mem.storev c m v w = some m') (hv : Holds adr v x) {q : Nat} {mm : Word → BitVec 8}
    (h1 : (top : _root_.Int) - N - 16 ≤ q) (h2 : (q : _root_.Int) + 8 ≤ top - used L) (hq : q + 8 < 2 ^ 64) : rd8 (wrN mm 8 x k) (W q) = rd8 mm (W q) := by
  cases v <;> try (cases h; done)
  next b o =>
  have h : Mem.store c m b (Ptrofs.unsigned o) w = some m' := h
  rw [unp] at h
  have hx : x = at_ adr b (bvp o).toNat := Eq.trans hv (ptr_at adr b o)
  obtain ⟨_, ps⟩ := access C (Mem.store_valid_access_3 _ _ _ _ _ _ h)
  unfold rd8
  refine congrArg _ (rdN_congr 8 _ fun j lj => ?_)
  unfold wrN
  rw [W_add]
  split
  · next l =>
    exfalso
    generalize e : (W (q + j) - x).toNat = d at l
    have p := perm_ne (ps d l)
    have i := I.map.inside _ _ p
    have a := at_nat (adr := adr) (b := b) i.1 (by omega)
    have : at_ adr b ((bvp o).toNat + d) = W (q + j) := by
      have e' : W (q + j) - x = BitVec.ofNat 64 d := by rw [← e, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      have e' : W (q + j) = x + BitVec.ofNat 64 d := by rw [← e', BitVec.add_comm, BitVec.sub_add_cancel]
      rw [e', hx]
      unfold at_
      rw [BitVec.ofInt_add, ← BitVec.add_assoc, BitVec.ofInt_natCast, BitVec.ofInt_natCast]
    rw [this, W_nat (by omega)] at a
    have := I.free p (by omega)
    omega
  · rfl
theorem fresh (I : Inv rd wr adr top N L m) {q : Nat} (h1 : (top : _root_.Int) - N - 16 ≤ q) (h2 : (q : _root_.Int) + 8 ≤ top - used L) :
    ∀ b (o : _root_.Int), Mem.perm m b (zOfInt o) .Cur .Nonempty → (adr b).toNat + o < q ∨ (q : _root_.Int) + 8 ≤ (adr b).toNat + o := fun b o p => by
  by_cases g : (top : _root_.Int) - N - 16 ≤ (adr b).toNat + o
  · have := I.free p g; omega
  · omega
theorem bytes_int {z : Z} (h : 0 < intOfZ z) : (bytes z : _root_.Int) = size z := by have := size_ge z; unfold bytes; omega
/-- **`Pallocframe`** -/
theorem do_push (Zn : Zone rd wr top N) (R : Rel rd wr adr top N true L rs m s) {sz ra link} (h : X86.Asm.exec_instr ge f (.Pallocframe sz ra link) rs m = .Next rs' m') (pc : rs .PC = .Vptr fb o)
    (pos : 0 < intOfZ sz) (fit : used ((m.nextblock, sz) :: L) ≤ N) (pl : ((adr m.nextblock).toNat : _root_.Int) = top - used ((m.nextblock, sz) :: L)) {first : Bool} (fst : first = true ↔ L = [])
    {ent tab tok ops e} (l : frame ent tab first tok (.Pallocframe sz ra link) = some ops) (c : Machine.At code (C fb o) ops e) (ee : e = C fb (Ptrofs.add o Ptrofs.one)) :
    Leads rd wr code (fun y => Rel rd wr adr top N false ((m.nextblock, sz) :: L) rs' m' y.1 ∧ Place C stop (rs' .PC) y.2) (s, C fb o) := by
  cases l; subst ee
  have I0 := R.inv.push Zn pos fit pl
  have S0 := same_alloc R.same sz
  have un := used_nonneg R.inv.pos
  have sg := size_ge sz
  have u1 : used ((m.nextblock, sz) :: L) = size sz + used L := rfl
  have lo := Zn.low; have hi := Zn.high
  have bi := bytes_int pos
  have r0 := R.rsp_
  have tk := R.ra rfl
  rw [if_pos rfl] at r0
  -- what CompCert's semantics does
  simp only [X86.Asm.exec_instr] at h
  split at h
  · cases h
  next m2 e2 =>
  split at h
  · cases h
  next m3 e3 =>
  cases h
  generalize eA : (adr m.nextblock).toNat = A at pl
  generalize e8 : (s.g rsp).toNat = t8 at r0
  have wA : adr m.nextblock = W A := word_of eA
  have w8 : s.g rsp = W t8 := word_of e8
  rw [w8] at tk
  have sum : W t8 + 8 = W A + W (bytes sz) := by rw [show (8 : Word) = W 8 from rfl, W_add, W_add]; congr 1; omega
  obtain ⟨n1, c1, n2, c2, n3, c3, n4, c4, n5, c5, rfl⟩ := c
  refine i_lea c1 fun s1 g1 o1 f1 q1 => ?_
  have g1 : s1.g rsp = W A := by rw [g1, sp_at, w8]; exact back1 sum
  -- rax gets the value that rsp had in CompCert's semantics
  have two : ∀ {P}, (∀ s2 : St, Holds adr (last L) (s2.g rax) → s2.g rsp = W A → (∀ r, r ≠ rax → r ≠ rsp → s2.g r = s.g r) → s2.fl = s.fl → s2.mem = s.mem → Leads rd wr code P (s2, n2)) → Leads rd wr code P (s1, n1) := by
    intro P k
    cases first with
    | true =>
      have := fst.1 rfl; subst this
      exact i_imm c2 fun s2 g2 o2 f2 q2 => k s2 (by rw [g2]; rfl) (by rw [o2 _ (by decide), g1]) (fun r h h' => by rw [o2 r h, o1 r h']) (f2.trans f1) (q2.trans q1)
    | false =>
      refine i_lea c2 fun s2 g2 o2 f2 q2 => k s2 ?_ (by rw [o2 _ (by decide), g1]) (fun r h h' => by rw [o2 r h, o1 r h']) (f2.trans f1) (q2.trans q1)
      cases L with
      | nil => exact absurd (fst.2 rfl) (by decide)
      | cons e L =>
        have p := R.inv.placed.1
        show s2.g rax = adr e.1 + bvp Ptrofs.zero
        rw [g2, sp_at, g1, show bvp Ptrofs.zero = 0#64 from bv_zero (n := 64), BitVec.add_zero, W_add]
        exact (word_of (by omega)).symm
  refine two fun s2 hx g2 o2 f2 q2 => ?_
  have m8 := Zn.may (p := t8) (by omega) (by omega)
  have mA := Zn.may (p := A - 8) (by omega) (by omega)
  have a8 : W A - 8 = W (A - 8) := by have : W (A - 8) + 8 = W A := (W_add (A - 8) 8).trans (by congr 1; omega); rw [← this, BitVec.add_sub_cancel]
  have x8 : (sp_ (W (bytes sz) - 8)).at s2 = W t8 := by rw [sp_at, g2]; exact back2 sum
  refine i_pushm c3 (by rw [x8]; exact m8.1) (by rw [g2, a8]; exact mA.2) fun s3 g3 o3 f3 q3 => ?_
  rw [x8, g2, a8, q2] at q3
  rw [g2, a8] at g3
  have S3 : Same adr (Mem.alloc m .Z0 sz).1 s3.mem := by rw [q3]; exact S0.beside I0.map (by omega) (fresh I0 (by omega) (by omega))
  have t3 : rd8 s3.mem (W (A - 8)) = rd8 s.mem (W t8) := by rw [q3]; exact rd8_same (by omega) _
  -- the two stores
  have hl : Holds adr (Val.offset_ptr (.Vptr m.nextblock Ptrofs.zero) link) (W A + bvp link) := by
    show W A + bvp link = adr m.nextblock + bvp (Ptrofs.add Ptrofs.zero link)
    rw [bvp_add, show bvp Ptrofs.zero = 0#64 from bv_zero (n := 64), BitVec.zero_add, wA]
  have hr : Holds adr (Val.offset_ptr (.Vptr m.nextblock Ptrofs.zero) ra) (W A + bvp ra) := by
    show W A + bvp ra = adr m.nextblock + bvp (Ptrofs.add Ptrofs.zero ra)
    rw [bvp_add, show bvp Ptrofs.zero = 0#64 from bv_zero (n := 64), BitVec.zero_add, wA]
  have hx3 : Holds adr (rs (.IR .RSP)) (s3.g rax) := by rw [R.sp, o3 _ (by decide)]; exact hx
  have x4 : (sp_ (bvp link + 8)).at s3 = W A + bvp link := by rw [sp_at, g3, ← a8]; exact back3
  obtain ⟨y4, M4, S4⟩ := stored (c := .Mint64) (z := .q) (sx := false) I0.map S3 trivial e2 hl hx3
  have I4 := I0.keep M4 fun b o p => (store_keeps e2).2
  refine i_store c4 (by rw [x4]; exact y4) ?_
  rw [x4]
  have t4 := store_above I0 (c := .Mint64) trivial e2 hl (q := A - 8) (mm := s3.mem) (k := (s3.g rax).toNat) (by omega) (by omega) (by omega)
  rw [t3] at t4
  generalize e4 : ({ s3 with mem := wrN s3.mem 8 (W A + bvp link) (s3.g rax).toNat } : St) = s4
  have g4 : s4.g = s3.g := by subst e4; rfl
  have f4 : s4.fl = s3.fl := by subst e4; rfl
  have q4 : s4.mem = wrN s3.mem 8 (W A + bvp link) (s3.g rax).toNat := by subst e4; rfl
  have S4 : Same adr m2 s4.mem := by rw [q4]; exact S4
  rw [← q4] at t4
  obtain ⟨y5, M5, S5⟩ := stored (c := .Mint64) (z := .q) (sx := false) M4 S4 trivial e3 hr tk
  have x5 : s4.g rsp + 8 + bvp ra = W A + bvp ra := by rw [g4, g3, ← a8, BitVec.sub_add_cancel]
  refine i_popm c5 (by rw [g4, g3]; exact mA.1) (by rw [x5]; exact y5) fun s5 g5 o5 f5 q5 => .here ?_
  rw [g4, g3, ← a8, BitVec.sub_add_cancel] at g5
  rw [x5, g4, g3, t4] at q5
  have fl : s5.fl = s.fl := by rw [f5, f4, f3, f2]
  refine ⟨⟨I4.keep M5 fun b o p => (store_keeps e3).2, fun r nr => ?_, rfl, ?_, fl ▸ R.zf, fl ▸ R.cf, fl ▸ R.sf, fl ▸ R.of, by rw [q5]; exact S5, nofun⟩, ?_⟩
  · have n := reg_ne nr
    rw [o5 _ n, g4, o3 _ n]
    by_cases ea : r = .RAX
    · subst ea; exact (R.sp ▸ hx : Holds adr (rs (.IR .RSP)) _)
    · rw [o2 _ (fun e => ea (reg_inj (b := .RAX) e)) n]
      have : nextinstr (X86.Asm.Pregmap.set (.IR .RAX) (X86.Asm.Pregmap.get (.IR .RSP) rs) (X86.Asm.Pregmap.set (.IR .RSP) (.Vptr m.nextblock Ptrofs.zero) rs)) (.IR r) = rs (.IR r) := by cases r <;> first | rfl | exact absurd rfl ea | exact absurd rfl nr
      exact this ▸ R.regs r nr
  · rw [g5, W_nat (by omega)]; simp only [Bool.false_eq_true, if_false]; omega
  · have : nextinstr (X86.Asm.Pregmap.set (.IR .RAX) (X86.Asm.Pregmap.get (.IR .RSP) rs) (X86.Asm.Pregmap.set (.IR .RSP) (.Vptr m.nextblock Ptrofs.zero) rs)) .PC = .Vptr fb (Ptrofs.add o Ptrofs.one) := congrArg (Val.offset_ptr · Ptrofs.one) pc
    exact ⟨fun fb' o' h => by cases this.symm.trans h; rfl, fun h => by cases this.symm.trans h⟩
theorem pos_tail {e : Values.block × Z} (h : ∀ x ∈ e :: L, 0 < intOfZ x.2) : ∀ x ∈ L, 0 < intOfZ x.2 := fun x m => h x (List.mem_cons_of_mem _ m)
/-- **`Pfreeframe`** -/
theorem do_pop (Zn : Zone rd wr top N) {b sz} (R : Rel rd wr adr top N false ((b, sz) :: L) rs m s) {ra link} (h : X86.Asm.exec_instr ge f (.Pfreeframe sz ra link) rs m = .Next rs' m') (pc : rs .PC = .Vptr fb o)
    (sp : rs' (.IR .RSP) = last L)
    {ent tab first tok ops e} (l : frame ent tab first tok (.Pfreeframe sz ra link) = some ops) (c : Machine.At code (C fb o) ops e) (ee : e = C fb (Ptrofs.add o Ptrofs.one)) :
    Leads rd wr code (fun y => Rel rd wr adr top N true L rs' m' y.1 ∧ Place C stop (rs' .PC) y.2) (s, C fb o) := by
  cases l; subst ee
  have pos := R.inv.pos (b, sz) List.mem_cons_self
  have un := used_nonneg (pos_tail R.inv.pos)
  have sg := size_ge sz
  have u1 : used ((b, sz) :: L) = size sz + used L := rfl
  have fit := R.inv.fit
  have lo := Zn.low; have hi := Zn.high
  have bi := bytes_int (z := sz) pos
  have r0 := R.rsp_
  have pl := R.inv.placed.1
  simp only [Bool.false_eq_true, if_false] at r0
  have esp : rs (.IR .RSP) = .Vptr b Ptrofs.zero := R.sp
  simp only [X86.Asm.exec_instr] at h
  split at h
  · cases h
  next ra' e2 =>
  split at h
  · cases h
  next sp' e3 =>
  rw [show X86.Asm.Pregmap.get (.IR .RSP) rs = .Vptr b Ptrofs.zero from esp] at h e2
  dsimp only at h
  split at h
  · cases h
  next m2 e4 =>
  cases h
  generalize eA : (adr b).toNat = A at pl
  have wA : adr b = W A := word_of eA
  have gA : s.g rsp = W A := word_of (by omega)
  have I2 := R.inv.pop e4
  have S2 := same_free R.same e4
  have hr : Holds adr (Val.offset_ptr (.Vptr b Ptrofs.zero) ra) (W A + bvp ra) := by
    show W A + bvp ra = adr b + bvp (Ptrofs.add Ptrofs.zero ra)
    rw [bvp_add, show bvp Ptrofs.zero = 0#64 from bv_zero (n := 64), BitVec.zero_add, wA]
  obtain ⟨y1, t1⟩ := loaded (c := .Mint64) (z := .q) (sx := false) R.inv.map R.same trivial e2 hr
  have t1 : Holds adr ra' (rd8 s.mem (W A + bvp ra)) := by
    have e : extend false (BitVec.ofNat (8 * Size.q.bytes) (rdN s.mem Size.q.bytes (W A + bvp ra))) = rd8 s.mem (W A + bvp ra) := BitVec.setWidth_eq _
    exact e ▸ t1
  have a8 : W A - 8 = W (A - 8) := by have : W (A - 8) + 8 = W A := (W_add (A - 8) 8).trans (by congr 1; omega); rw [← this, BitVec.add_sub_cancel]
  have mA := Zn.may (p := A - 8) (by omega) (by omega)
  obtain ⟨n1, c1, n2, c2, n3, c3, rfl⟩ := c
  refine i_pushm c1 (by rw [sp_at, gA]; exact y1) (by rw [gA, a8]; exact mA.2) fun s1 g1 o1 f1 q1 => ?_
  rw [sp_at, gA, a8] at q1
  rw [gA, a8] at g1
  have S3 : Same adr m' s1.mem := by rw [q1]; exact S2.beside I2.map (by omega) (fresh I2 (by omega) (by omega))
  have t3 : rd8 s1.mem (W (A - 8)) = rd8 s.mem (W A + bvp ra) := by rw [q1]; exact rd8_same (by omega) _
  -- where the return address is afterwards
  obtain ⟨t8, e8⟩ : ∃ t8 : Nat, (t8 : _root_.Int) = top - used L - 8 := ⟨(top - used L - 8).toNat, by omega⟩
  have sum : W t8 + 8 = W A + W (bytes sz) := by rw [show (8 : Word) = W 8 from rfl, W_add, W_add]; congr 1; omega
  have m8 := Zn.may (p := t8) (by omega) (by omega)
  have x2 : s1.g rsp + 8 + (W (bytes sz) - 8) = W t8 := by rw [g1, ← a8, BitVec.sub_add_cancel]; exact back2 sum
  refine i_popm c2 (by rw [g1]; exact mA.1) (by rw [x2]; exact m8.2) fun s2 g2 o2 f2 q2 => ?_
  rw [x2, g1, t3] at q2
  rw [g1, ← a8, BitVec.sub_add_cancel] at g2
  have S4 : Same adr m' s2.mem := by rw [q2]; exact S3.beside I2.map (by omega) (fresh I2 (by omega) (by omega))
  refine i_lea c3 fun s3 g3 o3 f3 q3 => .here ?_
  have g3 : s3.g rsp = W t8 := by rw [g3, sp_at, g2]; exact back2 sum
  have fl : s3.fl = s.fl := by rw [f3, f2, f1]
  refine ⟨⟨I2, fun r nr => ?_, sp, ?_, fl ▸ R.zf, fl ▸ R.cf, fl ▸ R.sf, fl ▸ R.of, by rw [q3]; exact S4, fun _ => ?_⟩, ?_⟩
  · have n := reg_ne nr
    rw [o3 _ n, o2 _ n, o1 _ n]
    have : nextinstr (X86.Asm.Pregmap.set (.IR .RSP) sp' (X86.Asm.Pregmap.set .RA ra' rs)) (.IR r) = rs (.IR r) := by cases r <;> first | rfl | exact absurd rfl nr
    exact this ▸ R.regs r nr
  · rw [g3, W_nat (by omega), if_pos rfl]; omega
  · rw [g3, q3, q2, rd8_same (by omega)]; exact t1
  · have : nextinstr (X86.Asm.Pregmap.set (.IR .RSP) sp' (X86.Asm.Pregmap.set .RA ra' rs)) .PC = .Vptr fb (Ptrofs.add o Ptrofs.one) := congrArg (Val.offset_ptr · Ptrofs.one) pc
    exact ⟨fun fb' o' h => by cases this.symm.trans h; rfl, fun h => by cases this.symm.trans h⟩
/-- where functions are: `ent` agrees with `C` -/
def Entries (ge : AGe) (C : Values.block → ptrofs → Word) (ent : AST.ident → Word) : Prop := ∀ id b, Genv.find_symbol ge id = some b → ent id = C b Ptrofs.zero
theorem to_entry {ent} (E : Entries ge C ent) (id) : Place C stop (Genv.symbol_address ge id Ptrofs.zero) (ent id) := by
  unfold Genv.symbol_address
  split
  · next b e => exact ⟨fun fb o h => by cases h; exact E id _ e, fun h => by cases h⟩
  · exact ⟨fun _ _ h => (by cases h), fun h => (by cases h)⟩
/-- **`Pcall_s`** -/
theorem do_call (Zn : Zone rd wr top N) (R : Rel rd wr adr top N false L rs m s) {id sg} (h : X86.Asm.exec_instr ge f (.Pcall_s id sg) rs m = .Next rs' m') (pc : rs .PC = .Vptr fb o)
    {ent tab first tok ops e} (E : Entries ge C ent) (ht : tok = adr fb + bvp (Ptrofs.add o Ptrofs.one)) (l : frame ent tab first tok (.Pcall_s id sg) = some ops) (c : Machine.At code (C fb o) ops e) :
    m' = m ∧ Leads rd wr code (fun y => Rel rd wr adr top N true L rs' m' y.1 ∧ Place C stop (rs' .PC) y.2) (s, C fb o) := by
  cases l; cases h
  refine ⟨rfl, ?_⟩
  have un := used_nonneg R.inv.pos
  have fit := R.inv.fit
  have lo := Zn.low; have hi := Zn.high
  have r0 := R.rsp_
  simp only [Bool.false_eq_true, if_false] at r0
  generalize eT : (s.g rsp).toNat = T at r0
  have wT : s.g rsp = W T := word_of eT
  have a8 : W T - 8 = W (T - 8) := by have : W (T - 8) + 8 = W T := (W_add (T - 8) 8).trans (by congr 1; omega); rw [← this, BitVec.add_sub_cancel]
  obtain ⟨n1, c1, n2, c2, rfl⟩ := c
  refine i_pushi c1 (by rw [wT, a8]; exact (Zn.may (by omega) (by omega)).2) fun s1 g1 o1 f1 q1 => i_jmp c2 (.here ?_)
  rw [wT, a8] at g1 q1
  refine ⟨⟨R.inv, fun r nr => ?_, R.sp, ?_, f1 ▸ R.zf, f1 ▸ R.cf, f1 ▸ R.sf, f1 ▸ R.of, by rw [q1]; exact R.same.beside R.inv.map (by omega) (fresh R.inv (by omega) (by omega)), fun _ => ?_⟩, to_entry E id⟩
  · rw [o1 _ (reg_ne nr)]; exact R.regs r nr
  · rw [g1, W_nat (by omega), if_pos rfl]; omega
  · rw [g1, q1, rd8_same (by omega)]
    show Holds adr (Val.offset_ptr (rs .PC) Ptrofs.one) _
    rw [pc]; exact ht
/-- **`Pjmp_s`**, a call at the end of a function -/
theorem do_tail (R : Rel rd wr adr top N true L rs m s) {id sg} (h : X86.Asm.exec_instr ge f (.Pjmp_s id sg) rs m = .Next rs' m')
    {ent tab first tok ops e} (E : Entries ge C ent) (l : frame ent tab first tok (.Pjmp_s id sg) = some ops) (c : Machine.At code (C fb o) ops e) :
    m' = m ∧ Leads rd wr code (fun y => Rel rd wr adr top N true L rs' m' y.1 ∧ Place C stop (rs' .PC) y.2) (s, C fb o) := by
  cases l; cases h
  obtain ⟨n1, c1, rfl⟩ := c
  exact ⟨rfl, i_jmp c1 (.here ⟨⟨R.inv, R.regs, R.sp, R.rsp_, R.zf, R.cf, R.sf, R.of, R.same, R.ra⟩, to_entry E id⟩)⟩
/-- a place to which a function can return: an instruction of the program, or the null pointer -/
def Known (ge : AGe) (v : val) : Prop := v = Vnullptr ∨ ∃ fb f o i, v = .Vptr fb o ∧ Genv.find_funct_ptr ge fb = some (.Internal f) ∧ X86.Asm.find_instr (Ptrofs.unsigned o) f.fn_code = some i
/-- **The table**: at `tab + 8 * token`, in memory that is only read, is the address that belongs to the token -/
def Table (rd wr : Word → Bool) (rom : Word → BitVec 8) (adr : Values.block → Word) (ge : AGe) (C : Values.block → ptrofs → Word) (stop tab : Word) : Prop :=
  ∀ v x, Known ge v → Holds adr v x → may rd 8 (x * 8 + tab) = true ∧ (∀ j, j < 8 → wr (x * 8 + tab + BitVec.ofNat 64 j) = false) ∧ Place C stop v (rd8 rom (x * 8 + tab))
/-- **`Pret`** -/
theorem do_ret (Zn : Zone rd wr top N) (R : Rel rd wr adr top N true L rs m s) (h : X86.Asm.exec_instr ge f .Pret rs m = .Next rs' m') (K : Known ge (rs .RA))
    {ent tab first tok ops e rom} (T : Table rd wr rom adr ge C stop tab) (Ro : Rom wr rom s) (l : frame ent tab first tok .Pret = some ops) (c : Machine.At code (C fb o) ops e) :
    m' = m ∧ Leads rd wr code (fun y => Rel rd wr adr top N false L rs' m' y.1 ∧ Place C stop (rs' .PC) y.2) (s, C fb o) := by
  cases l; cases h
  refine ⟨rfl, ?_⟩
  have un := used_nonneg R.inv.pos
  have fit := R.inv.fit
  have lo := Zn.low; have hi := Zn.high
  have r0 := R.rsp_
  rw [if_pos rfl] at r0
  have tk := R.ra rfl
  generalize e8 : (s.g rsp).toNat = t8 at r0
  have w8 : s.g rsp = W t8 := word_of e8
  rw [w8] at tk
  have a8 : W t8 - 8 = W (t8 - 8) := by have : W (t8 - 8) + 8 = W t8 := (W_add (t8 - 8) 8).trans (by congr 1; omega); rw [← this, BitVec.add_sub_cancel]
  have b8 : W (t8 - 8) + 8 = W t8 := by rw [← a8, BitVec.sub_add_cancel]
  have m8 := Zn.may (p := t8) (by omega) (by omega)
  have mA := Zn.may (p := t8 - 8) (by omega) (by omega)
  obtain ⟨T1, T2, T3⟩ := T _ _ K tk
  obtain ⟨n1, c1, n2, c2, n3, c3, n4, c4, n5, c5, n6, c6, rfl⟩ := c
  refine i_push c1 (by rw [w8, a8]; exact mA.2) fun s1 g1 o1 f1 q1 => ?_
  rw [w8, a8] at g1 q1
  have S1 : Same adr m s1.mem := by rw [q1]; exact R.same.beside R.inv.map (by omega) (fresh R.inv (by omega) (by omega))
  have t1 : rd8 s1.mem (W t8) = rd8 s.mem (W t8) := by rw [q1]; unfold rd8; rw [rd_wr_other (by omega) (by omega) (by omega)]
  have v1 : rd8 s1.mem (W (t8 - 8)) = s.g rax := by rw [q1]; exact rd8_same (by omega) _
  have R1 : Rom wr rom s1 := fun a l => by rw [q1]; exact (wr_rom mA.2 l).trans (Ro a l)
  refine i_load c2 (by rw [sp_at, g1, b8]; exact m8.1) fun s2 g2 o2 f2 q2 => ?_
  rw [sp_at, g1, b8, t1] at g2
  have x3 : (⟨none, some (rax, 8), tab⟩ : Addr).at s2 = rd8 s.mem (W t8) * 8 + tab := by simp [Addr.at, g2]
  refine i_load c3 (by rw [x3]; exact T1) fun s3 g3 o3 f3 q3 => ?_
  rw [x3, q2] at g3
  have g3 : s3.g rax = rd8 rom (rd8 s.mem (W t8) * 8 + tab) := by rw [g3]; unfold rd8; exact congrArg _ (rdN_congr 8 _ fun j lj => R1 _ (T2 j lj))
  have h3 : s3.g rsp = W (t8 - 8) := by rw [o3 _ (by decide), o2 _ (by decide), g1]
  refine i_store c4 (by rw [sp_at, h3, b8]; exact m8.2) ?_
  rw [sp_at, h3, b8, q3, q2, g3]
  generalize e4 : ({ s3 with mem := wrN s1.mem 8 (W t8) (rd8 rom (rd8 s.mem (W t8) * 8 + tab)).toNat } : St) = s4
  have g4 : s4.g = s3.g := by subst e4; rfl
  have f4 : s4.fl = s3.fl := by subst e4; rfl
  have q4 : s4.mem = wrN s1.mem 8 (W t8) (rd8 rom (rd8 s.mem (W t8) * 8 + tab)).toNat := by subst e4; rfl
  have t4 : rd8 s4.mem (W t8) = rd8 rom (rd8 s.mem (W t8) * 8 + tab) := by rw [q4]; exact rd8_same (by omega) _
  have v4 : rd8 s4.mem (W (t8 - 8)) = s.g rax := by rw [← v1, q4]; unfold rd8; rw [rd_wr_other (by omega) (by omega) (by omega)]
  have S4 : Same adr m s4.mem := by rw [q4]; exact S1.beside R.inv.map (by omega) (fresh R.inv (by omega) (by omega))
  refine i_pop (by decide) c5 (by rw [g4, h3]; exact mA.1) fun s5 g5 h5 o5 f5 q5 => ?_
  rw [g4, h3, b8] at g5
  rw [g4, h3, v4] at h5
  refine i_ret c6 (by rw [g5]; exact m8.1) fun s6 g6 o6 f6 q6 => .here ?_
  rw [g5] at g6 ⊢
  rw [q5, t4]
  have fl : s6.fl = s.fl := by rw [f6, f5, f4, f3, f2, f1]
  refine ⟨⟨R.inv, fun r nr => ?_, R.sp, ?_, fl ▸ R.zf, fl ▸ R.cf, fl ▸ R.sf, fl ▸ R.of, by rw [q6, q5]; exact S4, nofun⟩, T3⟩
  · have n := reg_ne nr
    have : s6.g (reg r) = s.g (reg r) := by
      rw [o6 _ n]
      by_cases ea : reg r = rax
      · rw [ea, h5]
      · rw [o5 _ n ea, g4, o3 _ ea, o2 _ ea, o1 _ n]
    rw [this]; exact R.regs r nr
  · rw [g6, show W t8 + 8 = W (t8 + 8) from W_add t8 8, W_nat (by omega)]; simp only [Bool.false_eq_true, if_false]; omega
/-- **The other instructions**, which are covered in `LowerSound.lean` -/
theorem do_plain (K : Linked ge adr sym) (R : Rel rd wr adr top N false L rs m s) (nl : L ≠ []) (pc : rs .PC = .Vptr fb o) {i ops} (p : plain i = true)
    (h : X86.Asm.exec_instr ge f i rs m = .Next rs' m') (sp : rs' (.IR .RSP) = rs (.IR .RSP)) (l : lower sym (labels C fb f) i = some ops) (c : Machine.At code (C fb o) ops (C fb (Ptrofs.add o Ptrofs.one))) :
    Leads rd wr code (fun y => Rel rd wr adr top N false L rs' m' y.1 ∧ Place C stop (rs' .PC) y.2) (s, C fb o) := by
  cases L with
  | nil => exact absurd rfl nl
  | cons e L =>
    have r0 := R.rsp_
    simp only [Bool.false_eq_true, if_false] at r0
    have pl := R.inv.placed.1
    have z : bvp Ptrofs.zero = 0#64 := bv_zero (n := 64)
    have A : Agree adr rs m s := ⟨fun r => by
      by_cases e' : r = .RSP
      · subst e'
        rw [R.sp]
        show s.g rsp = adr e.1 + bvp Ptrofs.zero
        rw [z, BitVec.add_zero]; exact BitVec.eq_of_toNat_eq (by omega)
      · exact R.regs r e', R.zf, R.cf, R.sf, R.of, R.same⟩
    obtain ⟨q, M⟩ := lowered R.inv.map K A pc h l c
    refine q.imp fun y ⟨A', fb', o', e1, e2⟩ => .here ⟨⟨R.inv.keep M fun b o q => (plain_keeps p h).2, fun r _ => A'.regs r, sp.trans R.sp, ?_, A'.zf, A'.cf, A'.sf, A'.of, A'.same, nofun⟩, ?_⟩
    · have g : Holds adr (rs' (.IR .RSP)) (y.1.g rsp) := A'.regs .RSP
      rw [sp, R.sp] at g
      have g : y.1.g rsp = adr e.1 + bvp Ptrofs.zero := g
      rw [g, z, BitVec.add_zero]; simp only [Bool.false_eq_true, if_false]; omega
    · exact ⟨fun _ _ h => by cases e1.symm.trans h; exact e2, fun h => by cases e1.symm.trans h⟩
end

/-! ## Part 6. Runs with calls -/
/-- a state of CompCert's semantics, with the frames that there are, and whether a return address is on the stack above them -/
structure Conf where
  t : Bool
  L : Frames
  rs : regset
  m : mem
/-- the next instruction is `i`, at the place `o` of the function `f` -/
def Now (ge : AGe) (x : Conf) (fb : Values.block) (o : ptrofs) (f : X86.Asm.function) (i : instruction) : Prop :=
  x.rs .PC = .Vptr fb o ∧ Genv.find_funct_ptr ge fb = some (.Internal f) ∧ X86.Asm.find_instr (Ptrofs.unsigned o) f.fn_code = some i
/-- **What is asked of a step of compiled code**, besides that CompCert's semantics allows it.  `start` is the function with which the program begins, `N` the size of the stack.  A function gets its frame before anything else, and there is room for it; it leaves the frame that it got, with the size that this had,
    and rsp as it was; in between, no other instruction changes rsp; returns go to an instruction or end the program -/
inductive Turn (ge : AGe) (start : Values.block) (N : Nat) : Conf → Conf → Prop
  | plain {L rs m rs' m' fb o f i} : L ≠ [] → Now ge ⟨false, L, rs, m⟩ fb o f i → plain i = true → rs' (.IR .RSP) = rs (.IR .RSP) → Turn ge start N ⟨false, L, rs, m⟩ ⟨false, L, rs', m'⟩
  | push {L rs m rs' m' fb o f sz ra link} : Now ge ⟨true, L, rs, m⟩ fb o f (.Pallocframe sz ra link) → 0 < intOfZ sz → used ((m.nextblock, sz) :: L) ≤ N → (fb = start ↔ L = []) → Turn ge start N ⟨true, L, rs, m⟩ ⟨false, (m.nextblock, sz) :: L, rs', m'⟩
  | pop {b sz L rs m rs' m' fb o f ra link} : Now ge ⟨false, (b, sz) :: L, rs, m⟩ fb o f (.Pfreeframe sz ra link) → rs' (.IR .RSP) = last L → Turn ge start N ⟨false, (b, sz) :: L, rs, m⟩ ⟨true, L, rs', m'⟩
  | call {L rs m rs' m' fb o f id sg} : Now ge ⟨false, L, rs, m⟩ fb o f (.Pcall_s id sg) → Turn ge start N ⟨false, L, rs, m⟩ ⟨true, L, rs', m'⟩
  | tail {L rs m rs' m' fb o f id sg} : Now ge ⟨true, L, rs, m⟩ fb o f (.Pjmp_s id sg) → Turn ge start N ⟨true, L, rs, m⟩ ⟨true, L, rs', m'⟩
  | ret {L rs m rs' m' fb o f} : Now ge ⟨true, L, rs, m⟩ fb o f .Pret → Known ge (rs .RA) → Turn ge start N ⟨true, L, rs, m⟩ ⟨false, L, rs', m'⟩
/-- one step of CompCert's semantics, of that kind -/
def Goes (cfg : Config.CompilerConfig) (xi : ExternalCalls.ExternalCalls) (ge : AGe) (start : Values.block) (N : Nat) (x y : Conf) : Prop := (∃ t, X86.Asm.step cfg xi ge (.State x.rs x.m) t (.State y.rs y.m)) ∧ Turn ge start N x y
/-- any number of steps -/
inductive Chain (R : Conf → Conf → Prop) : Conf → Conf → Prop
  | nil {x} : Chain R x x
  | cons {x y z} : R x y → Chain R y z → Chain R x z
/-- **What is in the processor's memory**, and where: the zone for the stack; functions and data at the addresses that the instructions name; each function's instructions; and the table for returns -/
structure Built (rd wr : Word → Bool) (rom : Word → BitVec 8) (ge : AGe) (start : Values.block) (top N : Nat) (sym ent : AST.ident → Word) (C : Values.block → ptrofs → Word) (stop tab : Word) (code : Code) (adr : Values.block → Word) : Prop where
  zone : Zone rd wr top N
  linked : Linked ge adr sym
  entries : Entries ge C ent
  laid : Laid ge sym C code
  frames : ∀ fb f o i ops, Genv.find_funct_ptr ge fb = some (.Internal f) → X86.Asm.find_instr (Ptrofs.unsigned o) f.fn_code = some i → frame ent tab (decide (fb = start)) (adr fb + bvp (Ptrofs.add o Ptrofs.one)) i = some ops → Machine.At code (C fb o) ops (C fb (Ptrofs.add o Ptrofs.one))
  table : Table rd wr rom adr ge C stop tab
/-- the processor is where compiled code is, and has what it has -/
def Is (rd wr : Word → Bool) (rom : Word → BitVec 8) (C : Values.block → ptrofs → Word) (stop : Word) (top N : Nat) (adr : Values.block → Word) (x : Conf) (y : St × Word) : Prop :=
  Rel rd wr adr top N x.t x.L x.rs x.m y.1 ∧ Place C stop (x.rs .PC) y.2 ∧ Rom wr rom y.1
/-- each frame is where the processor puts it -/
def Fits (adr : Values.block → Word) (top : Nat) (x y : Conf) : Prop := y.L.length = x.L.length + 1 → ((adr x.m.nextblock).toNat : _root_.Int) = top - used y.L
section
variable {rd wr : Word → Bool} {rom : Word → BitVec 8} {adr : Values.block → Word} {top N : Nat} {ge : AGe} {start : Values.block} {sym ent : AST.ident → Word} {C : Values.block → ptrofs → Word} {stop tab : Word} {code : Code}
variable {cfg : Config.CompilerConfig} {xi : ExternalCalls.ExternalCalls}
theorem of_step {x : Conf} {fb o f i t s1} (n : Now ge x fb o f i) (nb : ∀ ef args res, i ≠ .Pbuiltin ef args res) (h : X86.Asm.step cfg xi ge (.State x.rs x.m) t s1) : t = Events.E0 ∧ ∃ rs' m', s1 = .State rs' m' ∧ X86.Asm.exec_instr ge f i x.rs x.m = .Next rs' m' := by
  obtain ⟨e1, e2, e3⟩ := n
  obtain ⟨_, _, rs, m⟩ := x
  cases h with
  | exec_step_internal b ofs f' i' _ _ rs' m' h1 h2 h3 h4 => cases e1.symm.trans h1; cases e2.symm.trans h2; cases e3.symm.trans h3; exact ⟨rfl, _, _, rfl, h4⟩
  | exec_step_builtin b ofs f' ef args res _ _ vargs _ vres rs' m' h1 h2 h3 => cases e1.symm.trans h1; cases e2.symm.trans h2; cases e3.symm.trans h3; exact absurd rfl (nb _ _ _)
  | exec_step_external b ef args res _ _ _ rs' m' h1 h2 => cases e1.symm.trans h1; cases e2.symm.trans h2
/-- **One step**, whatever it is -/
theorem goes_num (B : Built rd wr rom ge start top N sym ent C stop tab code adr) {x y} (g : Goes cfg xi ge start N x y) (F : Fits adr top x y) {st} (I : Is rd wr rom C stop top N adr x st) : Leads rd wr code (Is rd wr rom C stop top N adr y) st := by
  obtain ⟨⟨t, h⟩, T⟩ := g
  obtain ⟨R, P, Ro⟩ := I
  obtain ⟨s, a⟩ := st
  suffices Leads rd wr code (fun z => Rel rd wr adr top N y.t y.L y.rs y.m z.1 ∧ Place C stop (y.rs .PC) z.2) (s, a) from (this.rom Ro).imp fun _ q => .here ⟨q.1.1, q.1.2, q.2⟩
  cases T with
  | plain nl n p sp =>
    obtain ⟨_, _, _, e, h⟩ := of_step n (fun _ _ _ e => by subst e; cases p) h
    cases e
    cases P.1 _ _ n.1
    obtain ⟨ops, l, c⟩ := B.laid _ _ _ _ n.2.1 n.2.2 p
    exact do_plain B.linked R nl n.1 p h sp l c
  | push n pos fit st =>
    obtain ⟨_, _, _, e, h⟩ := of_step n (fun _ _ _ => nofun) h
    cases e
    cases P.1 _ _ n.1
    exact do_push (ent := ent) (tab := tab) (tok := 0) B.zone R h n.1 pos fit (F rfl) (decide_eq_true_iff.trans st) rfl (B.frames _ _ _ _ _ n.2.1 n.2.2 rfl) rfl
  | pop n sp =>
    obtain ⟨_, _, _, e, h⟩ := of_step n (fun _ _ _ => nofun) h
    cases e
    cases P.1 _ _ n.1
    exact do_pop (ent := ent) (tab := tab) (tok := 0) (first := false) B.zone R h n.1 sp rfl (B.frames _ _ _ _ _ n.2.1 n.2.2 rfl) rfl
  | call n =>
    obtain ⟨_, _, _, e, h⟩ := of_step n (fun _ _ _ => nofun) h
    cases e
    cases P.1 _ _ n.1
    exact (do_call (first := false) (tab := tab) B.zone R h n.1 B.entries rfl rfl (B.frames _ _ _ _ _ n.2.1 n.2.2 rfl)).2
  | tail n =>
    obtain ⟨_, _, _, e, h⟩ := of_step n (fun _ _ _ => nofun) h
    cases e
    cases P.1 _ _ n.1
    exact (do_tail (tok := 0) (first := false) (tab := tab) R h B.entries rfl (B.frames _ _ _ _ _ n.2.1 n.2.2 rfl)).2
  | ret n k =>
    obtain ⟨_, _, _, e, h⟩ := of_step n (fun _ _ _ => nofun) h
    cases e
    cases P.1 _ _ n.1
    exact (do_ret (tok := 0) (first := false) (ent := ent) B.zone R h k B.table Ro rfl (B.frames _ _ _ _ _ n.2.1 n.2.2 rfl)).2
/-- **Any number of steps** -/
theorem chain_num (B : Built rd wr rom ge start top N sym ent C stop tab code adr) {x y} (g : Chain (fun x y => Goes cfg xi ge start N x y ∧ Fits adr top x y) x y) : ∀ {st}, Is rd wr rom C stop top N adr x st → Leads rd wr code (Is rd wr rom C stop top N adr y) st := by
  induction g with
  | nil => exact .here
  | cons a _ ih => exact fun I => (goes_num B a.1 a.2 I).imp fun _ I => ih I
/-- blocks that there are stay -/
theorem goes_blocks {x y} (g : Goes cfg xi ge start N x y) : (y.m.nextblock = x.m.nextblock ∧ ¬ y.L.length = x.L.length + 1) ∨
    (∃ sz, y.m.nextblock = (Mem.alloc x.m .Z0 sz).1.nextblock ∧ y.L = (x.m.nextblock, sz) :: x.L ∧ 0 < intOfZ sz ∧ used y.L ≤ N) := by
  obtain ⟨⟨t, h⟩, T⟩ := g
  cases T with
  | plain nl n p sp =>
    obtain ⟨_, _, _, e, h⟩ := of_step n (fun _ _ _ e => by subst e; cases p) h
    cases e; exact .inl ⟨(plain_keeps p h).1, by simp⟩
  | push n pos fit st =>
    obtain ⟨_, _, _, e, h⟩ := of_step n (fun _ _ _ => nofun) h
    cases e
    refine .inr ⟨_, ?_, rfl, pos, fit⟩
    simp only [X86.Asm.exec_instr] at h
    split at h
    · cases h
    next m2 e2 =>
    split at h
    · cases h
    next m3 e3 =>
    cases h
    exact (store_keeps e3).1.trans (store_keeps e2).1
  | pop n sp =>
    obtain ⟨_, _, _, e, h⟩ := of_step n (fun _ _ _ => nofun) h
    cases e
    refine .inl ⟨?_, by simp only [List.length_cons]; omega⟩
    simp only [X86.Asm.exec_instr] at h
    split at h
    · cases h
    split at h
    · cases h
    split at h
    · split at h
      · cases h
      next m2 e4 => cases h; exact Mem.nextblock_free _ _ _ _ _ e4
    · cases h
  | call n | tail n | ret n k =>
    obtain ⟨_, _, _, e, h⟩ := of_step n (fun _ _ _ => nofun) h
    cases e; cases h; exact .inl ⟨rfl, by simp⟩
/-- **Every frame of a run can have the address at which the processor puts it.**  A block is never used again, so one choice of addresses does for the whole run; the blocks that there are at the beginning keep theirs -/
theorem place_frames (Zn : Zone rd wr top N) {x y} (g : Chain (Goes cfg xi ge start N) x y) : (∀ e ∈ x.L, 0 < intOfZ e.2) → ∀ adr0 : Values.block → Word, ∃ adr, (∀ b, Mem.valid_block x.m b → adr b = adr0 b) ∧ Chain (fun x y => Goes cfg xi ge start N x y ∧ Fits adr top x y) x y := by
  induction g with
  | nil => exact fun _ adr0 => ⟨adr0, fun _ _ => rfl, .nil⟩
  | @cons x y z a _ ih =>
    intro pos adr0
    rcases goes_blocks a with ⟨e, ne⟩ | ⟨sz, e, eL, ps, fit⟩
    · have posy : ∀ e ∈ y.L, 0 < intOfZ e.2 := fun e' m => by
        have T := a.2
        cases T with
        | push => exact absurd rfl ne
        | pop => exact pos _ (List.mem_cons_of_mem _ m)
        | _ => exact pos _ m
      obtain ⟨adr, h1, h2⟩ := ih posy adr0
      exact ⟨adr, fun b v => h1 b (by unfold Mem.valid_block at v ⊢; rw [e]; exact v), .cons ⟨a, fun l => absurd l ne⟩ h2⟩
    · have posy : ∀ e ∈ y.L, 0 < intOfZ e.2 := fun e' m => by
        rw [eL] at m
        cases m with
        | head => exact ps
        | tail _ m => exact pos _ m
      have r : Mem.alloc x.m .Z0 sz = ((Mem.alloc x.m .Z0 sz).1, x.m.nextblock) := rfl
      have un := used_nonneg posy
      have lo := Zn.low; have hi := Zn.high
      obtain ⟨adr, h1, h2⟩ := ih posy fun b => if b = x.m.nextblock then W (top - used y.L).toNat else adr0 b
      refine ⟨adr, fun b v => ?_, .cons ⟨a, fun _ => ?_⟩ h2⟩
      · rw [h1 b (by have := Mem.valid_block_alloc _ _ _ _ _ r b v; unfold Mem.valid_block at this ⊢; rw [e]; exact this)]
        exact if_neg fun h => by subst h; exact Mem.fresh_block_alloc _ _ _ _ _ r v
      · rw [h1 _ (by have := Mem.valid_new_block _ _ _ _ _ r; unfold Mem.valid_block at this ⊢; rw [e]; exact this), if_pos rfl, W_nat (by omega)]; omega
/-- **Compiled code with calls, instruction by instruction on the processor.**  If CompCert's semantics goes from `x` to `y`, step by step as `Turn` asks, then the processor goes from every state that belongs to `x` to one that belongs to `y`, whatever it leaves in the flags where the model doesn't say it.
    `adr0` says where the blocks of `x` are; where later frames are, no hypothesis says -/
theorem calls_run {x y} (g : Chain (Goes cfg xi ge start N) x y) (Zn : Zone rd wr top N) (pos : ∀ e ∈ x.L, 0 < intOfZ e.2) (adr0 : Values.block → Word) {st}
    (B : ∀ adr, (∀ b, Mem.valid_block x.m b → adr b = adr0 b) → Built rd wr rom ge start top N sym ent C stop tab code adr ∧ Is rd wr rom C stop top N adr x st) :
    ∃ adr, (∀ b, Mem.valid_block x.m b → adr b = adr0 b) ∧ Leads rd wr code (Is rd wr rom C stop top N adr y) st := by
  obtain ⟨adr, h1, h2⟩ := place_frames Zn g pos adr0
  obtain ⟨b, i⟩ := B adr h1
  exact ⟨adr, h1, chain_num b h2 i⟩
/-- **A whole program**: it begins with nothing on the stack but the token 0, and if in CompCert's semantics it ends with the exit code `r`, then the processor gets to `stop` with `r` in eax -/
theorem program_ends {p : X86.Asm.program} {m0 rs m r} (g : Chain (Goes cfg xi (Genv.globalenv p) start N) ⟨true, [], X86.Asm.initial_regset p, m0⟩ ⟨false, [], rs, m⟩) (fin : X86.Asm.final_state (.State rs m) r) (adr0 : Values.block → Word) {s : St}
    (B : ∀ adr, (∀ b, Mem.valid_block m0 b → adr b = adr0 b) → Built rd wr rom (Genv.globalenv p) start top N sym ent C stop tab code adr ∧ Inv rd wr adr top N [] m0 ∧ Same adr m0 s.mem)
    (sp : (s.g rsp).toNat = top - 8) (z : rd8 s.mem (s.g rsp) = 0) (ro : Rom wr rom s) {b} (hm : Genv.find_symbol (Genv.globalenv p) p.prog_main = some b) :
    Leads rd wr code (fun y => y.2 = stop ∧ (y.1.g rax).setWidth 32 = bi r) (s, C b Ptrofs.zero) := by
  have Zn := (B adr0 fun _ _ => rfl).1.zone
  have lo := Zn.low
  obtain ⟨adr, _, l⟩ := calls_run (st := (s, C b Ptrofs.zero)) g Zn nofun adr0 fun adr h => by
    obtain ⟨b1, i, sm⟩ := B adr h
    refine ⟨b1, ⟨i, fun r nr => ?_, rfl, ?_, bit_undef _, bit_undef _, bit_undef _, bit_undef _, sm, fun _ => z⟩, ?_, ro⟩
    · cases r <;> first | exact trivial | exact absurd rfl nr
    · show ((s.g rsp).toNat : _root_.Int) = (top : _root_.Int) - 0 - (if true = true then 8 else 0)
      rw [if_pos rfl]; omega
    · have : X86.Asm.initial_regset p .PC = .Vptr b Ptrofs.zero := by
        show Genv.symbol_address _ _ _ = _
        unfold Genv.symbol_address; rw [hm]
      exact ⟨fun fb o h => by cases this.symm.trans h; rfl, fun h => by cases this.symm.trans h⟩
  cases fin with
  | final_state_intro _ _ _ h1 h2 =>
    exact l.imp fun y ⟨R, P, _⟩ => .here ⟨P.2 h1, by have : Holds adr (rs (.IR .RAX)) _ := R.regs .RAX (by decide); rw [show rs (.IR .RAX) = .Vint r from h2] at this; exact this⟩
end

/-! ## Part 7. An example: `main` calls `g`, which returns 7 -/
namespace Calls
abbrev z8 : ptrofs := Ptrofs.repr (.Zpos (.xO (.xO (.xO .xH))))
abbrev z16 : Z := .Zpos (.xO (.xO (.xO (.xO .xH))))
abbrev b1 : Values.block := .xH
abbrev b2 : Values.block := .xO .xH
abbrev b3 : Values.block := .xI .xH
abbrev b4 : Values.block := .xO (.xO .xH)
def body (i : instruction) : X86.Asm.function := { fn_sig := AST.signature_main, fn_code := [.Pallocframe z16 z8 Ptrofs.zero, i, .Pfreeframe z16 z8 Ptrofs.zero, .Pret] }
abbrev i1 : instruction := .Pcall_s b2 AST.signature_main
abbrev seven : int := Integers.Int.repr (.Zpos (.xI (.xI .xH)))
abbrev i2 : instruction := .Pmovl_ri .RAX seven
def p : X86.Asm.program := { prog_defs := [(b1, .Gfun (.Internal (body i1))), (b2, .Gfun (.Internal (body i2)))], prog_public := [], prog_main := b1 }
def ge : AGe := Genv.globalenv p
def m0 : mem := (Genv.init_mem p).getD Mem.empty
theorem m0_is : Genv.init_mem p = some m0 := rfl
/-- CompCert's semantics, computed -/
def next (x : regset × mem) : Option (regset × mem) := match x.1 .PC with
  | .Vptr fb o => match Genv.find_funct_ptr ge fb with
    | some (.Internal f) => match X86.Asm.find_instr (Ptrofs.unsigned o) f.fn_code with
      | some i => match X86.Asm.exec_instr ge f i x.1 x.2 with | .Next rs' m' => some (rs', m') | .Stuck => none
      | none => none
    | _ => none
  | _ => none
def go : Nat → Option (regset × mem)
  | 0 => some (X86.Asm.initial_regset p, m0)
  | n + 1 => (go n).bind next
def S (n : Nat) : regset × mem := (go n).getD (X86.Asm.initial_regset p, m0)
theorem goes8 : (go 8).isSome = true := by decide +kernel
theorem next_step {cfg xi x y} (h : next x = some y) : ∃ t, X86.Asm.step cfg xi ge (.State x.1 x.2) t (.State y.1 y.2) := by
  unfold next at h
  split at h
  · next fb o e1 =>
    split at h
    · next f e2 =>
      split at h
      · next i e3 =>
        split at h
        · next rs' m' e4 => cases h; exact ⟨_, .exec_step_internal fb o f i _ _ _ _ e1 e2 e3 e4⟩
        · cases h
      · cases h
    · cases h
  · cases h
theorem S_step {cfg xi} {n : Nat} (l : n < 8) : ∃ t, X86.Asm.step cfg xi ge (.State (S n).1 (S n).2) t (.State (S (n + 1)).1 (S (n + 1)).2) := by
  have up : ∀ k n, n + k = 8 → (go n).isSome = true := by
    intro k
    induction k with
    | zero => intro n e; cases e; exact goes8
    | succ k ih =>
      intro n e
      have := ih (n + 1) (by omega)
      cases h : go n with
      | none => unfold go at this; rw [h] at this; cases this
      | some => rfl
  have h1 := up (8 - n) n (by omega)
  have h2 := up (8 - (n + 1)) (n + 1) (by omega)
  obtain ⟨x, e1⟩ := Option.isSome_iff_exists.1 h1
  obtain ⟨y, e2⟩ := Option.isSome_iff_exists.1 h2
  have : next x = some y := by have := e2; unfold go at this; rw [e1] at this; exact this
  unfold S; rw [e1, e2]; exact next_step this
theorem chain {cfg xi} : Chain (Goes cfg xi ge b1 64) ⟨true, [], X86.Asm.initial_regset p, m0⟩ ⟨false, [], (S 8).1, (S 8).2⟩ := by
  have a : ∀ n, n < 8 → ∀ x y : Conf, x.rs = (S n).1 → x.m = (S n).2 → y.rs = (S (n + 1)).1 → y.m = (S (n + 1)).2 → Turn ge b1 64 x y → Goes cfg xi ge b1 64 x y := fun n l x y e1 e2 e3 e4 T => ⟨by rw [e1, e2, e3, e4]; exact S_step l, T⟩
  refine .cons (a 0 (by decide) _ ⟨false, [(b3, z16)], _, _⟩ rfl rfl rfl rfl (.push (fb := b1) (o := Ptrofs.zero) (f := body i1) ⟨rfl, rfl, rfl⟩ (by decide) (by decide) (by decide))) ?_
  refine .cons (a 1 (by decide) _ ⟨true, [(b3, z16)], _, _⟩ rfl rfl rfl rfl (.call (fb := b1) (o := Ptrofs.repr (.Zpos .xH)) (f := body i1) ⟨rfl, rfl, rfl⟩)) ?_
  refine .cons (a 2 (by decide) _ ⟨false, [(b4, z16), (b3, z16)], _, _⟩ rfl rfl rfl rfl (.push (fb := b2) (o := Ptrofs.zero) (f := body i2) ⟨rfl, rfl, rfl⟩ (by decide) (by decide) (by decide))) ?_
  refine .cons (a 3 (by decide) _ ⟨false, [(b4, z16), (b3, z16)], _, _⟩ rfl rfl rfl rfl (.plain (fb := b2) (o := Ptrofs.repr (.Zpos .xH)) (f := body i2) nofun ⟨rfl, rfl, rfl⟩ rfl rfl)) ?_
  refine .cons (a 4 (by decide) _ ⟨true, [(b3, z16)], _, _⟩ rfl rfl rfl rfl (.pop (fb := b2) (o := Ptrofs.repr (.Zpos (.xO .xH))) (f := body i2) ⟨rfl, rfl, rfl⟩ rfl)) ?_
  refine .cons (a 5 (by decide) _ ⟨false, [(b3, z16)], _, _⟩ rfl rfl rfl rfl (.ret (fb := b2) (o := Ptrofs.repr (.Zpos (.xI .xH))) (f := body i2) ⟨rfl, rfl, rfl⟩ (.inr ⟨b1, body i1, Ptrofs.repr (.Zpos (.xO .xH)), _, rfl, rfl, rfl⟩))) ?_
  refine .cons (a 6 (by decide) _ ⟨true, [], _, _⟩ rfl rfl rfl rfl (.pop (fb := b1) (o := Ptrofs.repr (.Zpos (.xO .xH))) (f := body i1) ⟨rfl, rfl, rfl⟩ rfl)) ?_
  refine .cons (a 7 (by decide) _ ⟨false, [], _, _⟩ rfl rfl rfl rfl (.ret (fb := b1) (o := Ptrofs.repr (.Zpos (.xI .xH))) (f := body i1) ⟨rfl, rfl, rfl⟩ (.inl rfl))) ?_
  exact .nil
theorem ends : X86.Asm.final_state (.State (S 8).1 (S 8).2) seven := .final_state_intro _ _ _ rfl rfl
/-! ### The processor's side: 64 bytes for frames below 0x10000, the code of `main` at 0x1000 and that of `g` at 0x1400, 64 addresses for each instruction, the table at 0x2000; the program ends at 0x3000 -/
/-- function `b1` has the tokens 16 to 19, `b2` 32 to 35 -/
def adr0 (b : Values.block) : Word := if b = b1 then 16 else 32
def C (fb : Values.block) (o : ptrofs) : Word := (if fb = b1 then 0x1000 else 0x1400) + 64 * bvp o
def wr (a : Word) : Bool := decide (a.toNat < 0x1000) || decide (0xffb0 ≤ a.toNat ∧ a.toNat < 0x10000)
def rd (a : Word) : Bool := wr a || decide (0x2000 ≤ a.toNat ∧ a.toNat < 0x2400)
/-- the table: what belongs to a token -/
def entry (k : Nat) : Nat := if k = 0 then 0x3000 else if k < 32 then 0x1000 + 64 * (k - 16) else 0x1400 + 64 * (k - 32)
def rom (a : Word) : BitVec 8 := .ofNat 8 (entry ((a.toNat - 0x2000) / 8) / 256 ^ ((a.toNat - 0x2000) % 8))
def sym (id : AST.ident) : Word := adr0 id
def ent (id : AST.ident) : Word := C id Ptrofs.zero
/-- the instructions at an address: one behind the other, and the last one leads to the next instruction of compiled code -/
def put (a : Nat) (ops : List Op) (b : Word) : Option (Op × Word) := (ops[a % 64]?).map fun o => (o, if a % 64 + 1 = ops.length then b else BitVec.ofNat 64 (a + 1))
def opsAt (fb : Values.block) (k : Nat) : List Op := match (show List instruction from (body (if fb = b1 then i1 else i2)).fn_code)[k]? with
  | some i => ((frame ent 0x2000 (decide (fb = b1)) (adr0 fb + BitVec.ofNat 64 (k + 1)) i).orElse fun _ => lower sym (fun _ => none) i).getD []
  | none => []
def code (a : Word) : Option (Op × Word) :=
  if 0x1000 ≤ a.toNat ∧ a.toNat < 0x1100 then put a.toNat (opsAt b1 ((a.toNat - 0x1000) / 64)) (BitVec.ofNat 64 (a.toNat / 64 * 64 + 64))
  else if 0x1400 ≤ a.toNat ∧ a.toNat < 0x1500 then put a.toNat (opsAt b2 ((a.toNat - 0x1400) / 64)) (BitVec.ofNat 64 (a.toNat / 64 * 64 + 64))
  else none
theorem find_nth : ∀ (l : List instruction) (z : Z) (k : Nat), intOfZ z = k → X86.Asm.find_instr z l = l[k]?
  | [], _, _, _ => rfl
  | a :: l, z, k, e => by
    show (match Coqlib.zeq z .Z0 with | .left _ => _ | .right _ => _) = _
    split
    · next h _ => subst h; cases k with | zero => rfl | succ k => simp [intOfZ] at e; omega
    · next h _ =>
      cases k with
      | zero => exact absurd (by have := congrArg zOfInt e; rwa [zOfInt_intOfZ] at this) h
      | succ k => exact (find_nth l _ k (by rw [zsub, e]; show ((k + 1 : Nat) : _root_.Int) - 1 = k; omega)).trans rfl
/-- the places of the program -/
theorem places {fb f o i} (h1 : Genv.find_funct_ptr ge fb = some (.Internal f)) (h2 : X86.Asm.find_instr (Ptrofs.unsigned o) f.fn_code = some i) :
    ∃ k : Nat, k < 4 ∧ bvp o = BitVec.ofNat 64 k ∧ (show List instruction from f.fn_code)[k]? = some i ∧ ((fb = b1 ∧ f = body i1) ∨ (fb = b2 ∧ f = body i2)) := by
  have w : (fb = b1 ∧ f = body i1) ∨ (fb = b2 ∧ f = body i2) := by
    have l : posToNat fb < 3 := ge.genv_defs_range _ ((Genv.find_funct_ptr_iff _ _ ge fb _).1 h1)
    match fb, l, h1 with
    | .xH, _, h1 => cases h1; exact .inl ⟨rfl, rfl⟩
    | .xO .xH, _, h1 => cases h1; exact .inr ⟨rfl, rfl⟩
    | .xI q, l, _ => have := posToNat_positive q; simp only [posToNat] at l; omega
    | .xO (.xI q), l, _ => have := posToNat_positive q; simp only [posToNat] at l; omega
    | .xO (.xO q), l, _ => have := posToNat_positive q; simp only [posToNat] at l; omega
  have h2 := (find_nth _ _ _ (show intOfZ (Ptrofs.unsigned o) = _ from un_bv (n := 64) o)).symm.trans h2
  have len : f.fn_code.length = 4 := by rcases w with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
  have := (List.getElem?_eq_some_iff.1 h2).1
  exact ⟨(bvp o).toNat, by have : (bvp o).toNat < _ := this; omega, by simp, h2, w⟩
/-- the instructions are where they belong -/
theorem code_at : ∀ fb k, k < 4 → (fb = b1 ∨ fb = b2) → Machine.At code ((if fb = b1 then 0x1000 else 0x1400) + 64 * BitVec.ofNat 64 k) (opsAt fb k) ((if fb = b1 then 0x1000 else 0x1400) + 64 * BitVec.ofNat 64 (k + 1)) := by
  intro fb k l h
  rcases h with rfl | rfl <;> match k, l with
    | 0, _ => exact ⟨_, rfl, _, rfl, _, rfl, _, rfl, _, rfl, rfl⟩
    | 1, _ => first | exact ⟨_, rfl, _, rfl, rfl⟩ | exact ⟨_, rfl, rfl⟩
    | 2, _ => exact ⟨_, rfl, _, rfl, _, rfl, rfl⟩
    | 3, _ => exact ⟨_, rfl, _, rfl, _, rfl, _, rfl, _, rfl, _, rfl, rfl⟩
theorem zone : Zone rd wr 0x10000 64 := ⟨by decide, by decide, fun p h1 h2 => by
  have e : (W p).toNat = p := W_nat (by omega)
  have : wr (W p) = true := by unfold wr; rw [e, decide_eq_true (by omega : 0xffb0 ≤ p ∧ p < 0x10000), Bool.or_true]
  exact ⟨by unfold rd; rw [this]; rfl, this⟩⟩
theorem old (b) (h : b = b1 ∨ b = b2) : Mem.valid_block m0 b := by rcases h with rfl | rfl <;> first | exact (by decide : 1 < 3) | exact (by decide : 2 < 3)
theorem next_place (o : ptrofs) {k} (e : bvp o = BitVec.ofNat 64 k) : bvp (Ptrofs.add o Ptrofs.one) = BitVec.ofNat 64 (k + 1) := by rw [bvp_add, e, show bvp Ptrofs.one = BitVec.ofNat 64 1 from bv_one (n := 64), BitVec.ofNat_add_ofNat]
theorem built {adr : Values.block → Word} (h : ∀ b, Mem.valid_block m0 b → adr b = adr0 b) : Built rd wr rom ge b1 0x10000 64 sym ent C 0x3000 0x2000 code adr := by
  have in_ : ∀ {id b}, Genv.find_symbol ge id = some b → b = b1 ∧ id = b1 ∨ b = b2 ∧ id = b2 := fun {id b} e => by
    match id, e with
    | .xH, e => cases e; exact .inl ⟨rfl, rfl⟩
    | .xO .xH, e => cases e; exact .inr ⟨rfl, rfl⟩
    | .xI .xH, e | .xI (.xI _), e | .xI (.xO _), e | .xO (.xI _), e | .xO (.xO _), e => cases e
  refine ⟨zone, fun id b e => ?_, fun id b e => ?_, fun fb f o i h1 h2 h3 => ?_, fun fb f o i ops h1 h2 h3 => ?_, ?_⟩
  · rcases in_ e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact (h _ (old _ (by simp))).symm
  · rcases in_ e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  · obtain ⟨k, l, e, g, w⟩ := places h1 h2
    have c := code_at fb k l (w.imp And.left And.left)
    unfold C; rw [next_place o e, e]
    rcases w with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> match k, l with
      | 0, _ | 1, _ | 2, _ | 3, _ => cases g; first | (cases h3; done) | exact ⟨_, rfl, c⟩
  · obtain ⟨k, l, e, g, w⟩ := places h1 h2
    have c := code_at fb k l (w.imp And.left And.left)
    unfold C; rw [next_place o e] at h3 ⊢; rw [e]
    rw [h fb (old fb (w.imp And.left And.left))] at h3
    rcases w with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> match k, l with
      | 0, _ | 1, _ | 2, _ | 3, _ => cases g; first | (cases h3; done) | (cases h3; exact c)
  · intro v x K H
    rcases K with rfl | ⟨fb, f, o, i, rfl, h1, h2⟩
    · obtain rfl : x = 0 := H
      exact ⟨rfl, by decide, ⟨fun _ _ e => (by cases e), fun _ => rfl⟩⟩
    · obtain ⟨k, l, e, g, w⟩ := places h1 h2
      have H : x = adr fb + bvp o := H
      rw [h fb (old fb (w.imp And.left And.left)), e] at H
      subst H
      refine ⟨?_, ?_, fun fb' o' e' => ?_, fun e => by cases e⟩
      · rcases w with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> match k, l with | 0, _ | 1, _ | 2, _ | 3, _ => rfl
      · rcases w with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> match k, l with | 0, _ | 1, _ | 2, _ | 3, _ => decide
      · cases e'
        unfold C; rw [e]
        rcases w with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> match k, l with | 0, _ | 1, _ | 2, _ | 3, _ => rfl
/-! the memory with which the program begins: one byte for each function -/
def a1 : mem := (Mem.alloc Mem.empty .Z0 (.Zpos .xH)).1
def d1 : mem := (Mem.drop_perm a1 b1 .Z0 (.Zpos .xH) .Nonempty).getD a1
def a2 : mem := (Mem.alloc d1 .Z0 (.Zpos .xH)).1
theorem perms {b} {o : _root_.Int} {k q} (h : Mem.perm m0 b (zOfInt o) k q) : (b = b1 ∨ b = b2) ∧ o = 0 := by
  have h := Mem.perm_drop_4 a2 b2 .Z0 (.Zpos .xH) .Nonempty m0 rfl _ _ _ _ h
  have bound : ∀ {o : _root_.Int}, ZArith.BinInt.Z.le .Z0 (zOfInt o) ∧ ZArith.BinInt.Z.lt (zOfInt o) (.Zpos .xH) → o = 0 := fun {o} h => by
    have a : 0 ≤ intOfZ (zOfInt o) := h.1
    have b : intOfZ (zOfInt o) < 1 := h.2
    rw [intOfZ_zOfInt] at a b; omega
  have h := Mem.perm_alloc_inv _ _ _ _ _ (show Mem.alloc d1 .Z0 (.Zpos .xH) = (a2, b2) from rfl) _ _ _ _ h
  split at h
  · next e _ => exact ⟨.inr e, bound h⟩
  · have h := Mem.perm_drop_4 a1 b1 .Z0 (.Zpos .xH) .Nonempty d1 rfl _ _ _ _ h
    have h := Mem.perm_alloc_inv _ _ _ _ _ (show Mem.alloc Mem.empty .Z0 (.Zpos .xH) = (a1, b1) from rfl) _ _ _ _ h
    split at h
    · next e _ => exact ⟨.inl e, bound h⟩
    · exact absurd (Mem.perm_valid_block _ _ _ _ _ h) (Nat.not_lt.2 (posToNat_positive _))
theorem inv {adr : Values.block → Word} (h : ∀ b, Mem.valid_block m0 b → adr b = adr0 b) : Inv rd wr adr 0x10000 64 [] m0 := by
  have e1 : (adr b1).toNat = 16 := by rw [h _ (old _ (.inl rfl))]; rfl
  have e2 : (adr b2).toNat = 32 := by rw [h _ (old _ (.inr rfl))]; rfl
  have fine : ∀ b (o : _root_.Int) q, Mem.perm m0 b (zOfInt o) .Cur q → wr (at_ adr b o) = true := fun b o q p => by
    obtain ⟨w, rfl⟩ := perms p
    have g : ((at_ adr b 0).toNat : _root_.Int) = (adr b).toNat + 0 := at_nat (by omega) (by omega)
    unfold wr
    rw [decide_eq_true (by rcases w with rfl | rfl <;> omega : (at_ adr b 0).toNat < 0x1000)]; rfl
  refine ⟨⟨fun b o p => ?_, fun b o b' o' p p' e => ?_, fun b o p => ?_, fun b o p => fine b o _ p⟩, fun b o p l1 l2 => ?_, trivial, by decide, nofun⟩
  · obtain ⟨rfl | rfl, rfl⟩ := perms p <;> omega
  · obtain ⟨rfl | rfl, rfl⟩ := perms p <;> obtain ⟨rfl | rfl, rfl⟩ := perms p' <;> first | exact ⟨rfl, rfl⟩ | omega
  · unfold rd; rw [fine b o _ p]; rfl
  · obtain ⟨rfl | rfl, rfl⟩ := perms p <;> omega
/-- **The example on the processor.**  It begins at `main` with rsp = 0xfff8, eight zero bytes there, the table where it belongs, and anything in the other registers and elsewhere in memory; and it gets to the address where the program ends, with 7 in eax -/
theorem seven_on_cpu (cfg : Config.CompilerConfig) (xi : ExternalCalls.ExternalCalls) (s : St) (sp : s.g rsp = 0xfff8) (z : rd8 s.mem 0xfff8 = 0) (ro : Rom wr rom s) : Leads rd wr code (fun y => y.2 = 0x3000 ∧ (y.1.g rax).setWidth 32 = 7#32) (s, 0x1000) := by
  refine program_ends (cfg := cfg) (xi := xi) (p := p) (chain) ends adr0 (fun adr h => ⟨built h, inv h, fun b o p => ?_⟩) (by rw [sp]; rfl) (by rw [sp]; exact z) ro (b := b1) rfl
  have : cell m0 b o = .Undef := by obtain ⟨rfl | rfl, _⟩ := perms p <;> exact Example.undef_cell (z := zOfInt o)
  rw [this]; exact trivial
end Calls
end Lower
#print axioms Lower.calls_run
#print axioms Lower.program_ends
#print axioms Lower.Calls.seven_on_cpu
