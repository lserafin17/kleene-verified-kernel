-- SPDX-License-Identifier: Apache-2.0
/-
  A page table for x86-64: four levels, permission bits, 256 page frames.  The code is what rustc 1.100.1
  makes of the first functions of testing/tests7.rs.

    Part 1  the hardware: how the processor translates addresses, and what programs in user mode can do
    Part 2  the tables that the kernel builds, as frames with roles, and what a walk finds in them
    Part 3  programs in user mode are confined to their own pages; isolation
    Parts 4 to 6  the code, its specification, and its proof
    Part 7  what this says about executions and about the machine's memory
    Part 8  the assumptions can be met, and isolation can fail

  Every address space also has the kernel in it, for itself only, in the last 512 GB (`Good.kern`, `high_none`).  It can write
  only what it can't execute (`kmay`): its code is in the first two megabytes, everything else behind them.

  Main theorems: map_correct, new_space_correct, Mapped.usable, Good.isolation, Good.confined, Good.disjoint, Good.wx,
  and what a page costs, exactly: Mapped.cost, Mapped.enough, Good.need_eq, Good.need_near.
  Not covered: translations that the processor remembers (nothing is ever unmapped here), accessed and dirty bits
  set by the processor (they are all set from the start), interrupts, other processors.
-/
import Frames
open FailKAT
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace X86
/-! ## Part 1. The hardware: address translation of x86-64 in 64-bit mode

Four levels of tables.  Physical memory is a function from the number of a 64-bit word (its address
divided by 8) to its contents.  Assumed: paging on, `CR4.LA57 = 0`, `EFER.NXE = 1`, no protection keys, and
52 physical address bits, so that no address bit is reserved. -/
abbrev PMem := Nat → Nat
/-- a translation: the physical address, and whether it may be written, used in user mode, and
    executed.  `ad`: the processor finds all accessed and dirty bits set, so it writes to no table. -/
structure Tr where
  pa : Nat
  w : Bool
  u : Bool
  x : Bool
  ad : Bool
  deriving DecidableEq, Repr
/-- bits 12 to 51 of an entry: the number of a page frame -/
def frame (e : Nat) : Nat := e / 4096 % 2 ^ 40
/-- which entry of a table of level `l + 1` is used for the address `va` -/
def ix (va l : Nat) : Nat := va / 2 ^ (12 + 9 * l) % 512
/-- Translation of `va`, starting with the table of level `l` in frame `t`; `none` is a page fault.
    Bit 0: present, 1: writable, 2: user, 5: accessed, 6: dirty, 7: large page, 63: not executable. -/
def walk (M : PMem) : Nat → Nat → Nat → Option Tr
  | 0, t, va => some ⟨t * 4096 + va % 4096, true, true, true, true⟩
  | l + 1, t, va =>
    let e := M (t * 512 + ix va l)
    if e.testBit 0 = false then none
    else if l ≠ 0 ∧ e.testBit 7 = true then
      let size := 2 ^ (12 + 9 * l)
      -- level 4 has no large pages, and the address of a large page must be aligned (bit 12 is something else)
      if l = 3 ∨ frame e / 2 % 2 ^ (9 * l - 1) ≠ 0 then none
      else some ⟨frame e * 4096 / size * size + va % size, e.testBit 1, e.testBit 2, !e.testBit 63, e.testBit 5 && e.testBit 6⟩
    else (walk M l (frame e) va).map fun r =>
      ⟨r.pa, e.testBit 1 && r.w, e.testBit 2 && r.u, !e.testBit 63 && r.x, e.testBit 5 && (l != 0 || e.testBit 6) && r.ad⟩
/-- **How many frames are missing** on the way to `va`, from the table of level `l` in frame `t` on: 0 if the walk finds an entry at every level; else the table or page whose entry is
    the first one that isn't present, and everything below it.  (Large pages play no role here: the kernel makes none for programs.) -/
def lacking (M : PMem) : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | l + 1, t, va => if (M (t * 512 + ix va l)).testBit 0 = false then l + 1 else lacking M l (frame (M (t * 512 + ix va l))) va
inductive Acc | read | write | exec
  deriving DecidableEq, Repr
/-- bits 47 to 63 of a valid address are equal -/
def canon (va : Nat) : Prop := va / 2 ^ 47 = 0 ∨ va / 2 ^ 47 = 2 ^ 17 - 1
instance (va) : Decidable (canon va) := inferInstanceAs (Decidable (_ ∨ _))
/-- An access in user mode, when CR3 names frame `root`: the physical address, or `none` for a fault. -/
def user (M : PMem) (root va : Nat) (a : Acc) : Option Nat :=
  if canon va then
    (walk M 4 root va).bind fun r =>
      if r.u ∧ (a = .write → r.w) ∧ (a = .exec → r.x) then some r.pa else none
  else none
/-- a program in user mode reads the word at `va`; `none` is a fault -/
def uread (M : PMem) (root va : Nat) (a : Acc := .read) : Option Nat := (user M root va a).map fun pa => M (pa / 8)
/-- a program in user mode tries to write `v` to the word at `va`; a fault changes nothing -/
def uwrite (M : PMem) (root va v : Nat) : PMem :=
  match user M root va .write with | some pa => fun k => if k = pa / 8 then v else M k | none => M
/-- An access by the kernel itself, at privilege level 0.  Assumed: `CR0.WP = 1`, so that the kernel too can write only where that is allowed; and `CR4.SMEP = CR4.SMAP = 1`,
    so that **it can't use a page that programs may use**: not execute it (SMEP), nor read or write it while the flag AC is 0 (SMAP).  Early.lean proves that the start-up code sets these bits.
    While AC is 1 a real processor lets the kernel read and write more than this says, never less; and what is allowed here leads to the same place.  So "no step fails", with this rule, holds for both values of AC;
    that something is refused may be concluded only while AC is 0: see `Cpu.df` in Entry.lean. -/
def kern (M : PMem) (root va : Nat) (a : Acc) : Option Nat :=
  if canon va then
    (walk M 4 root va).bind fun r => if r.u = false ∧ (a = .write → r.w) ∧ (a = .exec → r.x) then some r.pa else none
  else none
/-- **Where a program may do anything, the kernel may do nothing**, whatever the page tables are -/
theorem user_shut {M : PMem} {root va : Nat} {a : Acc} {pa : Nat} (h : user M root va a = some pa) (acc) : kern M root va acc = none := by
  unfold user at h; unfold kern
  split at h
  · rename_i c
    rw [if_pos c]
    cases w : walk M 4 root va with
    | none => rfl
    | some r =>
      rw [w] at h
      have h : (if r.u ∧ (a = .write → r.w) ∧ (a = .exec → r.x) then some r.pa else none) = some pa := h
      split at h
      · next q => exact if_neg fun e => by rw [q.1] at e; exact absurd e.1 nofun
      · cases h
  · cases h
end X86

namespace MIR.Calls.Paging
open MIR X86

/-! ## Part 2. The tables that the kernel builds -/
/-- The kernel's frame `f` is frame `f + 4096` of the machine.  `phys X m`: the machine's memory, if the
    kernel's 256 frames contain `m` and everything else contains `X`. -/
def phys (X : PMem) (m : Nat → Nat) : PMem := fun k => if 2097152 ≤ k ∧ k < 2097152 + 131072 then m (k - 2097152) else X k
/-- an entry that points to a table (`l ≠ 0`) or a page (`l = 0`) in frame `g` -/
def ent : Nat → Nat → Bool → Nat
  | 0, g, true => (g + 4096) * 4096 + 9223372036854775911
  | 0, g, false => (g + 4096) * 4096 + 101
  | _ + 1, g, _ => (g + 4096) * 4096 + 39
/-- **The kernel's own entry**, the last one of every top table: present, writable, accessed, and not for programs.  It names frame 4094
    of the machine, which the start-up code has filled. -/
def kent : Nat := 4094 * 4096 + 35
/-- where the kernel is mapped: at -2 GB -/
def KV : Nat := 18446744071562067968
/-- **What the kernel may do** at the physical address `a`, which it has at `KV + a`: read everywhere; execute only in the first two megabytes, where its code is; and write only behind them.
    So nothing there can be both written and executed. -/
def kmay (a : Nat) : X86.Acc → Bool | .read => true | .write => decide (2097152 ≤ a) | .exec => decide (a < 2097152)
theorem kmay_data {a acc} (h : 2097152 ≤ a) (n : acc ≠ .exec) : kmay a acc = true := by cases acc; rfl; exact decide_eq_true h; exact absurd rfl n
theorem kmay_code {a acc} (h : a < 2097152) (n : acc ≠ .write) : kmay a acc = true := by cases acc; rfl; exact absurd rfl n; exact decide_eq_true h
/-- the entry for large page `i`: present, accessed, dirty; and the first one is executable, the others writable -/
def kpage (i : Nat) : Nat := if i = 0 then 225 else i * 2097152 + 9223372036854776035
/-- **The kernel's own tables**, in the memory outside of the kernel's 256 frames: the first gigabyte of the physical memory at `KV`, in large pages, of which the first is for code
    and can't be written, and the others are for data and can't be executed.  They are in the file.  Frame 4092 is a top table, for the time when no program runs.  All other entries are 0, so that nothing else is mapped;
    but nothing is said about the first entry of the top table, which the start-up code needs for its first instructions, and clears then (`NoLow`). -/
structure KTab (X : PMem) : Prop where
  top : X (4092 * 512 + 511) = kent
  l3 : X (4094 * 512 + 510) = 4093 * 4096 + 35
  l2 : ∀ i, i < 512 → X (4093 * 512 + i) = kpage i
  no3 : ∀ i, i < 512 → i ≠ 510 → X (4094 * 512 + i) = 0
  no4 : ∀ i, i < 511 → i ≠ 0 → X (4092 * 512 + i) = 0
/-- the entry for low addresses in the kernel's own top table is 0 -/
def NoLow (X : PMem) : Prop := X (4092 * 512) = 0
/-- **All that the kernel may reach**, by its addresses: its gigabyte at `KV`, with the rights that `kmay` says, and nothing else -/
def reach (va : Nat) (acc : X86.Acc) : Option Nat := if KV ≤ va ∧ va < KV + 2 ^ 30 ∧ kmay (va - KV) acc = true then some (va - KV) else none
/-- What a used frame is for: a table of level `l`, or for `l = 0` a page, of the address space whose
    top table is frame `r`.  `π` is the part of the addresses that leads there; `w`: a writable page. -/
structure Role where
  r : Nat
  l : Nat
  π : Nat
  w : Bool
  deriving DecidableEq
/-- **The invariant**: every used frame has exactly one role, and the tables say so; and every top table has the kernel's entry. -/
structure Good (own : Nat → Option Role) (m : Nat → Nat) : Prop where
  /-- an entry is 0, or it points to a frame whose role is to be there -/
  down : ∀ t R l i, t < 256 → own t = some R → R.l = l + 1 → i < 512 → (l = 3 → i ≠ 511) →
    m (t * 512 + i) = 0 ∨ ∃ g w, g < 256 ∧ own g = some ⟨R.r, l, R.π * 512 + i, w⟩ ∧ m (t * 512 + i) = ent l g w
  /-- every used frame except a top table is pointed to, from the right place -/
  up : ∀ g R, g < 256 → own g = some R → R.l ≠ 4 →
    ∃ t w, t < 256 ∧ own t = some ⟨R.r, R.l + 1, R.π / 512, w⟩ ∧ m (t * 512 + R.π % 512) = ent R.l g R.w
  /-- the last entry of a top table is the kernel's -/
  kernel : ∀ t R, t < 256 → own t = some R → R.l = 4 → m (t * 512 + 511) = kent
  top : ∀ t R, t < 256 → own t = some R → R.l ≤ 4 ∧ (R.l = 4 → R.r = t ∧ R.π = 0)
  /-- no two frames have the same role -/
  inj : ∀ a b R w, a < 256 → b < 256 → own a = some R → own b = some { R with w := w } → a = b
/-- frame `r` is the top table of an address space -/
def Space (own : Nat → Option Role) (r : Nat) : Prop := r < 256 ∧ ∃ w, own r = some ⟨r, 4, 0, w⟩

theorem tb (e i : Nat) : e.testBit i = decide (e / 2 ^ i % 2 = 1) := Nat.testBit_eq_decide_div_mod_eq
theorem bit_is {e i : Nat} {b : Bool} (h : e / 2 ^ i % 2 = b.toNat) : e.testBit i = b := by
  rw [tb, h]; cases b <;> rfl
/-- the low bits and bit 63 of an entry -/
def low : Nat → Bool → Nat
  | 0, true => 9223372036854775911 | 0, false => 101 | _ + 1, _ => 39
theorem ent_low (l g w) : ent l g w = (g + 4096) * 4096 + low l w := by cases l <;> cases w <;> rfl
theorem low_or (l w) : low l w = 39 ∨ low l w = 101 ∨ low l w = 9223372036854775911 := by
  cases l <;> cases w <;> simp [low]
theorem ent_facts {l g w} (h : g < 256) : ent l g w ≠ 0 ∧ (ent l g w).testBit 0 = true ∧ (ent l g w).testBit 7 = false ∧
    (ent l g w).testBit 1 = (l != 0 || w) ∧ (ent l g w).testBit 2 = true ∧ (ent l g w).testBit 63 = (l == 0 && w) ∧
    (ent l g w).testBit 5 = true ∧ (l != 0 || (ent l g w).testBit 6) = true ∧ frame (ent l g w) = g + 4096 ∧ ent l g w < 2 ^ 64 := by
  have c : (l ≠ 0 ∧ low l w = 39) ∨ (l = 0 ∧ w = false ∧ low l w = 101) ∨ (l = 0 ∧ w = true ∧ low l w = 9223372036854775911) := by
    cases l <;> cases w <;> simp [low]
  rw [ent_low]
  generalize low l w = q at c
  obtain ⟨x, hx⟩ : ∃ x, (g + 4096) * 4096 = x * 4096 ∧ x = g + 4096 := ⟨_, rfl, rfl⟩
  rw [hx.1]
  have hx := hx.2
  refine ⟨by omega, bit_is ?_, bit_is ?_, bit_is ?_, bit_is ?_, bit_is ?_, bit_is ?_, ?_, ?_, ?_⟩
  · simp only [Bool.toNat_true]; omega
  · simp only [Bool.toNat_false]; omega
  · rcases c with ⟨n, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · rw [show (l != 0 || w) = true by simp [n]]; simp only [Bool.toNat_true]; omega
    · show _ = 0; omega
    · show _ = 1; omega
  · simp only [Bool.toNat_true]; omega
  · rcases c with ⟨n, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · rw [show (l == 0 && w) = false by simp [n]]; simp only [Bool.toNat_false]; omega
    · show _ = 0; omega
    · show _ = 1; omega
  · simp only [Bool.toNat_true]; omega
  · rcases c with ⟨n, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · simp [n]
    · simp only [bne_self_eq_false, Bool.false_or]; exact bit_is (by simp only [Bool.toNat_true]; omega)
    · simp only [bne_self_eq_false, Bool.false_or]; exact bit_is (by simp only [Bool.toNat_true]; omega)
  · unfold frame; omega
  · omega
theorem ent_even {l g w} (h : g < 256) : ent l g w % 2 = 1 := by
  have := low_or l w; rw [ent_low]; omega
theorem phys_in {X m k} (h : k < 131072) : phys X m (2097152 + k) = m k := by
  unfold phys; rw [if_pos (by omega), Nat.add_sub_cancel_left]
theorem ix_lt (va l) : ix va l < 512 := Nat.mod_lt _ (by decide)
/-- the page number of an address below a table of level `l + 1`, one level further down -/
theorem page_step (π va l : Nat) : (π * 512 + ix va l) * 512 ^ l + va / 4096 % 512 ^ l = π * 512 ^ (l + 1) + va / 4096 % 512 ^ (l + 1) := by
  have e : ix va l = va / 4096 / 512 ^ l % 512 := by
    unfold ix; rw [Nat.div_div_eq_div_mul, Nat.pow_add, show 512 = 2 ^ 9 from rfl, ← Nat.pow_mul]
  rw [Nat.pow_succ, Nat.mod_mul, e, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm 512 (512 ^ l), Nat.add_assoc, Nat.mul_comm (512 ^ l) (_ % 512)]
  omega
theorem walk_succ (M l t va) : walk M (l + 1) t va =
    let e := M (t * 512 + ix va l)
    if e.testBit 0 = false then none
    else if l ≠ 0 ∧ e.testBit 7 = true then
      let size := 2 ^ (12 + 9 * l)
      if l = 3 ∨ frame e / 2 % 2 ^ (9 * l - 1) ≠ 0 then none
      else some ⟨frame e * 4096 / size * size + va % size, e.testBit 1, e.testBit 2, !e.testBit 63, e.testBit 5 && e.testBit 6⟩
    else (walk M l (frame e) va).map fun r =>
      ⟨r.pa, e.testBit 1 && r.w, e.testBit 2 && r.u, !e.testBit 63 && r.x, e.testBit 5 && (l != 0 || e.testBit 6) && r.ad⟩ := rfl
theorem walk_ent {M l t va g w} (hg : g < 256) (e : M (t * 512 + ix va l) = ent l g w) : walk M (l + 1) t va =
    (walk M l (g + 4096) va).map fun r => ⟨r.pa, (l != 0 || w) && r.w, r.u, !(l == 0 && w) && r.x, r.ad⟩ := by
  obtain ⟨_, a0, a7, a1, a2, a63, a5, a6, f, _⟩ := ent_facts (l := l) (w := w) hg
  rw [walk_succ, e]; simp only [a0, a7, a1, a2, a63, a5, a6, f]; simp
/-- one step of a walk through a table of the kernel -/
theorem walk_step {X m l t va} (h : t < 256) (e : m (t * 512 + ix va l) = 0 ∨ ∃ g w, g < 256 ∧ m (t * 512 + ix va l) = ent l g w) :
    walk (phys X m) (l + 1) (t + 4096) va = none ∧ m (t * 512 + ix va l) = 0 ∨
    ∃ g w, g < 256 ∧ m (t * 512 + ix va l) = ent l g w ∧ walk (phys X m) (l + 1) (t + 4096) va =
      (walk (phys X m) l (g + 4096) va).map fun r => ⟨r.pa, (l != 0 || w) && r.w, r.u, !(l == 0 && w) && r.x, r.ad⟩ := by
  have i := ix_lt va l
  have rd : phys X m ((t + 4096) * 512 + ix va l) = m (t * 512 + ix va l) := by
    rw [show (t + 4096) * 512 + ix va l = 2097152 + (t * 512 + ix va l) by omega]; exact phys_in (by omega)
  rcases e with e | ⟨g, w, hg, e⟩
  · left; rw [walk_succ, rd, e]; exact ⟨rfl, rfl⟩
  · right; exact ⟨g, w, hg, e, walk_ent hg (rd.trans e)⟩
/-- **What a walk can find**: a fault, or a page of the same address space, with the permissions of its
    role; and it never depends on the memory outside the kernel's frames.  This is about the addresses below the last 512 GB, where the
    kernel is. -/
theorem walk_good {own m} (G : Good own m) (X va) : ∀ l t r π w, t < 256 → own t = some ⟨r, l, π, w⟩ → l ≠ 0 → (l = 4 → ix va 3 ≠ 511) →
    walk (phys X m) l (t + 4096) va = none ∨ ∃ g w', g < 256 ∧ own g = some ⟨r, 0, π * 512 ^ l + va / 4096 % 512 ^ l, w'⟩ ∧
      walk (phys X m) l (t + 4096) va = some ⟨(g + 4096) * 4096 + va % 4096, w', true, !w', true⟩
  | 0, _, _, _, _, _, _, n, _ => absurd rfl n
  | l + 1, t, r, π, w, ht, ho, _, nk => by
    have l4 := (G.top t _ ht ho).1
    have d := G.down t _ l (ix va l) ht ho rfl (ix_lt _ _) (fun e => by subst e; exact nk rfl)
    rcases d with d | ⟨g, w', hg, og, d⟩
    · rcases walk_step (X := X) ht (.inl d) with ⟨h, _⟩ | ⟨g, w, hg, e, _⟩
      · exact .inl h
      · exact absurd (e.symm.trans d) (ent_facts hg).1
    · rcases walk_step (X := X) ht (.inr ⟨g, w', hg, d⟩) with ⟨h, _⟩ | ⟨g2, w2, hg2, e, h⟩
      · exact .inl h
      · -- the entry determines frame and permission
        have q := d.symm.trans e
        have eg : g2 = g := by
          have a := (ent_facts (l := l) (w := w') hg).2.2.2.2.2.2.2.2.1
          have b := (ent_facts (l := l) (w := w2) hg2).2.2.2.2.2.2.2.2.1
          rw [q, b] at a; omega
        subst eg
        cases l with
        | zero =>
          have ew : w' = w2 := by
            have a := (ent_facts (l := 0) (w := w') hg).2.2.2.1
            have b := (ent_facts (l := 0) (w := w2) hg).2.2.2.1
            rw [q, b] at a; simpa using a.symm
          subst ew
          right; refine ⟨g2, w', hg, ?_, by rw [h]; simp [walk]⟩
          rw [← page_step]; simpa [Nat.mod_one] using og
        | succ l =>
          rcases walk_good G X va (l + 1) g2 r _ w' hg og (by omega) (fun e => by dsimp only at l4; omega) with i | ⟨g3, w3, h3, o3, i⟩
          · left; rw [h, i]; rfl
          · right; refine ⟨g3, w3, h3, by rw [← page_step]; exact o3, by rw [h, i]; simp⟩

/-! ### The part of the addresses that belongs to the kernel -/
theorem low_ix {va} (h : va < 2 ^ 47) : ix va 3 ≠ 511 := by
  unfold ix; rw [show 2 ^ (12 + 9 * 3) = 549755813888 from rfl]; omega
/-- **Programs find nothing there** -/
theorem high_none {X m r va a} (hr : r < 256) (k : m (r * 512 + 511) = kent) (h : ix va 3 = 511) : user (phys X m) (r + 4096) va a = none := by
  have rd : phys X m ((r + 4096) * 512 + ix va 3) = kent := by
    rw [h, show (r + 4096) * 512 + 511 = 2097152 + (r * 512 + 511) by omega, phys_in (by omega), k]
  unfold user
  rw [walk_succ, rd]
  simp only [show kent.testBit 0 = true by decide, show kent.testBit 7 = false by decide, show kent.testBit 2 = false by decide]
  split
  · cases walk (phys X m) 3 (frame kent) va <;> simp
  · rfl
/-- the last level: the large page in which `a` is, for any address `va` that has the same lowest 30 bits -/
theorem kwalk2 {M va a} (T : KTab M) (h : a < 2 ^ 30) (i1 : ix va 1 = a / 2097152) (lo : va % 2097152 = a % 2097152) : walk M 2 4093 va = some ⟨a, decide (2097152 ≤ a), false, decide (a < 2097152), true⟩ := by
  have hi : a / 2097152 < 512 := by omega
  rw [walk_succ, i1, T.l2 _ hi]
  by_cases z : a < 2097152
  · have q : a / 2097152 = 0 := by omega
    have pa : va % 2 ^ (12 + 9 * 1) = a := by rw [show 2 ^ (12 + 9 * 1) = 2097152 from rfl]; omega
    rw [q, show kpage 0 = 225 from rfl]
    simp only [show (225 : Nat).testBit 0 = true by decide, show (225 : Nat).testBit 7 = true by decide, show (225 : Nat).testBit 1 = false by decide, show (225 : Nat).testBit 2 = false by decide,
      show (225 : Nat).testBit 5 = true by decide, show (225 : Nat).testBit 6 = true by decide, show (225 : Nat).testBit 63 = false by decide, show frame 225 = 0 by decide, pa]
    simp [z, Nat.not_le.2 z]
  · generalize hq : a / 2097152 = q at hi
    have nz : q ≠ 0 := by omega
    rw [show kpage q = q * 2097152 + 9223372036854776035 from if_neg nz]
    have b0 : (q * 2097152 + 9223372036854776035).testBit 0 = true := bit_is (by simp only [Bool.toNat_true]; omega)
    have b7 : (q * 2097152 + 9223372036854776035).testBit 7 = true := bit_is (by simp only [Bool.toNat_true]; omega)
    have b1 : (q * 2097152 + 9223372036854776035).testBit 1 = true := bit_is (by simp only [Bool.toNat_true]; omega)
    have b2 : (q * 2097152 + 9223372036854776035).testBit 2 = false := bit_is (by simp only [Bool.toNat_false]; omega)
    have b5 : (q * 2097152 + 9223372036854776035).testBit 5 = true := bit_is (by simp only [Bool.toNat_true]; omega)
    have b6 : (q * 2097152 + 9223372036854776035).testBit 6 = true := bit_is (by simp only [Bool.toNat_true]; omega)
    have b63 : (q * 2097152 + 9223372036854776035).testBit 63 = true := bit_is (by simp only [Bool.toNat_true]; omega)
    have fr : frame (q * 2097152 + 9223372036854776035) = q * 512 := by unfold frame; omega
    simp only [b0, b7, b1, b2, b5, b6, b63, fr]
    have al : ¬ (q * 512 / 2 % 2 ^ (9 * 1 - 1) ≠ 0) := by omega
    have pa : q * 512 * 4096 / 2 ^ (12 + 9 * 1) * 2 ^ (12 + 9 * 1) + va % 2 ^ (12 + 9 * 1) = a := by
      rw [show 2 ^ (12 + 9 * 1) = 2097152 from rfl]; omega
    simp [al, pa, z, Nat.not_lt.1 z]
/-- **The kernel finds itself** at `KV`, in every address space whose top table has the kernel's entry -/
theorem kwalk {M root a} (T : KTab M) (e : M (root * 512 + 511) = kent) (h : a < 2 ^ 30) : walk M 4 root (KV + a) = some ⟨a, decide (2097152 ≤ a), false, decide (a < 2097152), true⟩ := by
  have i3 : ix (KV + a) 3 = 511 := by unfold ix KV; rw [show 2 ^ (12 + 9 * 3) = 549755813888 from rfl]; omega
  have i2 : ix (KV + a) 2 = 510 := by unfold ix KV; rw [show 2 ^ (12 + 9 * 2) = 1073741824 from rfl]; omega
  have i1 : ix (KV + a) 1 = a / 2097152 := by unfold ix KV; rw [show 2 ^ (12 + 9 * 1) = 2097152 from rfl]; omega
  rw [walk_succ, i3, e]
  simp only [show kent.testBit 0 = true by decide, show kent.testBit 7 = false by decide, show kent.testBit 2 = false by decide, show kent.testBit 1 = true by decide,
    show kent.testBit 63 = false by decide, show kent.testBit 5 = true by decide, show frame kent = 4094 by decide]
  rw [walk_succ, i2, T.l3]
  simp only [show (4093 * 4096 + 35).testBit 0 = true by decide, show (4093 * 4096 + 35).testBit 7 = false by decide, show (4093 * 4096 + 35).testBit 2 = false by decide,
    show (4093 * 4096 + 35).testBit 1 = true by decide, show (4093 * 4096 + 35).testBit 63 = false by decide, show (4093 * 4096 + 35).testBit 5 = true by decide,
    show frame (4093 * 4096 + 35) = 4093 by decide]
  rw [kwalk2 T h i1 (by unfold KV; omega)]
  simp
theorem kpage_large {i} (h : i < 512) : (kpage i).testBit 7 = true := by
  unfold kpage; split
  · decide
  · exact bit_is (by simp only [Bool.toNat_true]; omega)
theorem KTab.phys {X} (T : KTab X) (m) : KTab (phys X m) :=
  have o : ∀ {k}, k < 2097152 → Paging.phys X m k = X k := fun h => by unfold Paging.phys; rw [if_neg (by omega)]
  ⟨(o (by omega)).trans T.top, (o (by omega)).trans T.l3, fun i hi => (o (by omega)).trans (T.l2 i hi), fun i hi n => (o (by omega)).trans (T.no3 i hi n), fun i hi n => (o (by omega)).trans (T.no4 i hi n)⟩
/-- what the kernel may do there, and nothing else -/
theorem kern_iff {M root a} (T : KTab M) (e : M (root * 512 + 511) = kent) (h : a < 2 ^ 30) (acc) : kern M root (KV + a) acc = if kmay a acc then some a else none := by
  unfold kern; rw [kwalk T e h, if_pos (.inr (by unfold KV; omega))]
  cases acc <;> simp [kmay]
theorem kern_of {M root a} (T : KTab M) (e : M (root * 512 + 511) = kent) (h : a < 2 ^ 30) (acc) (k : kmay a acc = true) : kern M root (KV + a) acc = some a := by
  rw [kern_iff T e h, if_pos k]
/-- **The kernel is mapped in every address space**, at the same place, and with the same rights: it reaches its code for reading and executing, all else for reading and writing, and nothing in any other way -/
theorem Good.kern {own m X r a} (G : Good own m) (S : Space own r) (T : KTab X) (h : a < 2 ^ 30) (acc) : kern (Paging.phys X m) (r + 4096) (KV + a) acc = if kmay a acc then some a else none := by
  obtain ⟨hr, w, o⟩ := S
  refine kern_iff (T.phys m) ?_ h acc
  rw [show (r + 4096) * 512 + 511 = 2097152 + (r * 512 + 511) by omega, phys_in (by omega)]; exact G.kernel r _ hr o rfl
/-- ... and with the kernel's own top table, whatever is in the frames -/
theorem KTab.kern {X a} (T : KTab X) (m) (h : a < 2 ^ 30) (acc) : kern (Paging.phys X m) 4092 (KV + a) acc = if kmay a acc then some a else none :=
  kern_iff (T.phys m) (T.phys m).top h acc
theorem reach_of {va acc} (h : KV ≤ va ∧ va < KV + 2 ^ 30) : reach va acc = if kmay (va - KV) acc then some (va - KV) else none := by
  unfold reach
  by_cases k : kmay (va - KV) acc = true
  · rw [if_pos ⟨h.1, h.2, k⟩, if_pos k]
  · rw [if_neg fun c => k c.2.2, if_neg k]
theorem reach_not {va acc} (h : ¬ (KV ≤ va ∧ va < KV + 2 ^ 30)) : reach va acc = none := if_neg fun c => h ⟨c.1, c.2.1⟩
/-- the last 512 GB, where the entry is `kent`: nothing but the gigabyte at `KV` -/
theorem kern_last {M root va} (T : KTab M) (e : M (root * 512 + 511) = kent) (h : ix va 3 = 511) (acc) : kern M root va acc = reach va acc := by
  by_cases c : KV ≤ va ∧ va < KV + 2 ^ 30
  · have := kern_iff T e (a := va - KV) (by omega) acc
    rw [show KV + (va - KV) = va by omega] at this
    rw [this, reach_of c]
  · rw [reach_not c]
    unfold kern
    split
    · rename_i cn
      have i2 : ix va 2 ≠ 510 := by
        unfold ix at h ⊢; unfold canon at cn; unfold KV at c
        rw [show 2 ^ (12 + 9 * 3) = 549755813888 from rfl] at h; rw [show 2 ^ (12 + 9 * 2) = 1073741824 from rfl]
        omega
      rw [walk_succ, h, e]
      simp only [show kent.testBit 0 = true by decide, show kent.testBit 7 = false by decide, show frame kent = 4094 by decide]
      rw [walk_succ, T.no3 _ (ix_lt _ _) i2]
      rfl
    · rfl
theorem reach_low {va acc} (h : ix va 3 ≠ 511) : reach va acc = none := reach_not fun c => h (by
  unfold ix; unfold KV at c; rw [show 2 ^ (12 + 9 * 3) = 549755813888 from rfl]; omega)
/-- **In the address space of a program the kernel reaches its own gigabyte and nothing else**, at whatever address it tries: the pages of the program are closed to it, and so is all else -/
theorem space_only {own m X r} (G : Good own m) (S : Space own r) (T : KTab X) (va acc) : kern (Paging.phys X m) (r + 4096) va acc = reach va acc := by
  obtain ⟨hr, w, o⟩ := S
  by_cases h : ix va 3 = 511
  · refine kern_last (T.phys m) ?_ h acc
    rw [show (r + 4096) * 512 + 511 = 2097152 + (r * 512 + 511) by omega, phys_in (by omega)]; exact G.kernel r _ hr o rfl
  · rw [reach_low h]
    unfold kern
    split
    · rcases walk_good G X va 4 r r 0 w hr o (by decide) (fun _ => h) with e | ⟨g, w', _, _, e⟩
      · rw [e]; rfl
      · rw [e]; exact if_neg fun q => absurd q.1 nofun
    · rfl
/-- ... and with its own page tables too, when the start-up code has cleared their first entry -/
theorem own_only {X} (T : KTab X) (s : NoLow X) (va acc) : kern X 4092 va acc = reach va acc := by
  by_cases h : ix va 3 = 511
  · exact kern_last T T.top h acc
  · rw [reach_low h]
    unfold kern
    split
    · have z : X (4092 * 512 + ix va 3) = 0 := by
        have := ix_lt va 3
        by_cases z : ix va 3 = 0
        · rw [z]; exact s
        · exact T.no4 _ (by omega) z
      rw [walk_succ, z]; rfl
    · rfl
/-- **Nothing of the kernel's can be both written and executed**, whatever the address -/
theorem kmay_wx {a} : ¬ (kmay a .write = true ∧ kmay a .exec = true) := fun ⟨h, h'⟩ => Nat.not_le.2 (of_decide_eq_true h') (of_decide_eq_true h)

/-! ### Adding one frame to the tables -/
/-- frame `f` filled with zeros -/
def zeroed (m : Nat → Nat) (f : Nat) : Nat → Nat := fun k => if f * 512 ≤ k ∧ k < f * 512 + 512 then 0 else m k
/-- frame `g` gets the role `R` -/
def give (own : Nat → Option Role) (g : Nat) (R : Role) : Nat → Option Role := upd own g (some R)
theorem give_ne {own : Nat → Option Role} {g R t Q} (n : own g = none) (h : own t = some Q) : give own g R t = some Q := by
  unfold give; rw [upd_ne _ _ (fun e => by rw [e, n] at h; cases h)]; exact h
theorem give_inv {own : Nat → Option Role} {g R t Q} (h : give own g R t = some Q) : t = g ∧ Q = R ∨ t ≠ g ∧ own t = some Q := by
  unfold give at h
  by_cases e : t = g
  · subst e; rw [upd_same] at h; cases h; exact .inl ⟨rfl, rfl⟩
  · rw [upd_ne _ _ e] at h; exact .inr ⟨e, h⟩
theorem role_eta {R : Role} {r l π} (a : R.r = r) (b : R.l = l) (c : R.π = π) : R = ⟨r, l, π, R.w⟩ := by cases R; simp_all
/-- only the frames with a role matter -/
theorem Good.congr {own m m'} (G : Good own m) (z : ∀ t R i, own t = some R → i < 512 → m' (t * 512 + i) = m (t * 512 + i)) : Good own m' := by
  refine ⟨fun t R l i ht ho hl hi => ?_, fun a R ha ho hl => ?_, fun t R ht ho hl => ?_, G.top, G.inj⟩
  · rw [z t R i ho hi]; exact G.down t R l i ht ho hl hi
  rotate_left
  · rw [z t R _ ho (by decide)]; exact G.kernel t R ht ho hl
  · obtain ⟨t, w, ht, o, e⟩ := G.up a R ha ho hl
    exact ⟨t, w, ht, o, by rw [z t _ _ o (Nat.mod_lt _ (by decide))]; exact e⟩
/-- a frame without a role can be cleared -/
theorem Good.clear {own m g} (G : Good own m) (n : own g = none) : Good own (zeroed m g) := G.congr fun t R i h l => by
  have : t ≠ g := fun e => by rw [e, n] at h; cases h
  unfold zeroed; rw [if_neg (by omega)]
/-- the tables above a table of level `l` -/
theorem Good.above {own m} (G : Good own m) : ∀ k t r l π w, t < 256 → own t = some ⟨r, l, π, w⟩ → l + k ≤ 4 →
    ∃ a w', a < 256 ∧ own a = some ⟨r, l + k, π / 512 ^ k, w'⟩
  | 0, t, r, l, π, w, ht, ho, _ => ⟨t, w, ht, by simpa using ho⟩
  | k + 1, t, r, l, π, w, ht, ho, h => by
    obtain ⟨a, w1, ha, o⟩ := G.above k t r l π w ht ho (by omega)
    obtain ⟨b, w2, hb, o2, _⟩ := G.up a _ ha o (by show l + k ≠ 4; omega)
    refine ⟨b, w2, hb, ?_⟩
    rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul]; exact o2
/-- the place for an entry is taken only by the frame with that role -/
theorem Good.free_place {own m t r l π w i g w'} (G : Good own m) (ht : t < 256) (ho : own t = some ⟨r, l + 1, π, w⟩) (hi : i < 512)
    (e : m (t * 512 + i) = 0) (hg : g < 256) : own g ≠ some ⟨r, l, π * 512 + i, w'⟩ := fun h => by
  have := (G.top t _ ht ho).1
  obtain ⟨a, wa, ha, oa, ea⟩ := G.up g _ hg h (by show l ≠ 4; dsimp only at this; omega)
  dsimp only at oa ea
  rw [show (π * 512 + i) / 512 = π by omega] at oa
  rw [show (π * 512 + i) % 512 = i by omega] at ea
  obtain rfl := G.inj a t _ w ha ht oa ho
  exact (ent_facts hg).1 (ea.symm.trans e)
/-- **Linking**: a cleared frame `g` without a role is entered at an empty place of a table. -/
theorem Good.link {own m t r l π w i g w'} (G : Good own m) (ht : t < 256) (ho : own t = some ⟨r, l + 1, π, w⟩) (hi : i < 512)
    (e : m (t * 512 + i) = 0) (hg : g < 256) (n : own g = none) (z : ∀ k, k < 512 → m (g * 512 + k) = 0) :
    Good (give own g ⟨r, l, π * 512 + i, w'⟩) (upd m (t * 512 + i) (ent l g w')) where
  down a R l' j ha oa hl hj nk := by
    rcases give_inv oa with ⟨rfl, rfl⟩ | ⟨na, oa'⟩
    · left; rw [upd_ne _ _ (fun q => by
        have : a = t := by omega
        rw [this, ho] at n; cases n)]; exact z j hj
    · by_cases q : a * 512 + j = t * 512 + i
      · obtain ⟨rfl, rfl⟩ : a = t ∧ j = i := by omega
        rw [ho] at oa'; cases oa'; obtain rfl : l' = l := by dsimp only at hl; omega
        right; exact ⟨g, w', hg, upd_same _ _ _, by rw [upd_same]⟩
      · rw [upd_ne _ _ q]
        exact (G.down a R l' j ha oa' hl hj nk).imp id fun ⟨b, wb, hb, ob, eb⟩ => ⟨b, wb, hb, give_ne n ob, eb⟩
  up a R ha oa hl := by
    rcases give_inv oa with ⟨rfl, rfl⟩ | ⟨na, oa'⟩
    · refine ⟨t, w, ht, ?_, ?_⟩
      · dsimp only; rw [show (π * 512 + i) / 512 = π by omega]; exact give_ne n ho
      · dsimp only; rw [show (π * 512 + i) % 512 = i by omega, upd_same]
    · obtain ⟨b, wb, hb, ob, eb⟩ := G.up a R ha oa' hl
      refine ⟨b, wb, hb, give_ne n ob, ?_⟩
      rw [upd_ne _ _ (fun q => (ent_facts ha).1 (eb.symm.trans (by rw [q]; exact e)))]; exact eb
  kernel a R ha oa hl := by
    rcases give_inv oa with ⟨rfl, rfl⟩ | ⟨na, oa'⟩
    · have := (G.top t _ ht ho).1; dsimp only at this hl; omega
    · have k := G.kernel a R ha oa' hl
      rw [upd_ne _ _ (fun q => by rw [q, e] at k; cases k)]; exact k
  top a R ha oa := by
    rcases give_inv oa with ⟨rfl, rfl⟩ | ⟨na, oa'⟩
    · have := (G.top t _ ht ho).1; dsimp only at *; exact ⟨by omega, fun q => by omega⟩
    · exact G.top a R ha oa'
  inj a b R w1 ha hb oa ob := by
    rcases give_inv oa with ⟨rfl, rfl⟩ | ⟨na, oa'⟩ <;> rcases give_inv ob with ⟨rfl, eb⟩ | ⟨nb, ob'⟩
    · rfl
    · exact absurd ob' (G.free_place ht ho hi e hb)
    · cases R; cases eb; exact absurd oa' (G.free_place ht ho hi e ha)
    · exact G.inj a b R w1 ha hb oa' ob'
/-- a frame without a role can become the top table of a new address space, if it has the kernel's entry and nothing else -/
theorem Good.root {own m g} (G : Good own m) (hg : g < 256) (n : own g = none) (z : ∀ k, k < 511 → m (g * 512 + k) = 0) (zk : m (g * 512 + 511) = kent) :
    Good (give own g ⟨g, 4, 0, false⟩) m where
  down a R l' j ha oa hl hj nk := by
    rcases give_inv oa with ⟨rfl, rfl⟩ | ⟨na, oa'⟩
    · exact .inl (z j (by have := nk (by dsimp only at hl; omega); omega))
    · exact (G.down a R l' j ha oa' hl hj nk).imp id fun ⟨b, wb, hb, ob, eb⟩ => ⟨b, wb, hb, give_ne n ob, eb⟩
  up a R ha oa hl := by
    rcases give_inv oa with ⟨rfl, rfl⟩ | ⟨na, oa'⟩
    · exact absurd rfl hl
    · obtain ⟨b, wb, hb, ob, eb⟩ := G.up a R ha oa' hl; exact ⟨b, wb, hb, give_ne n ob, eb⟩
  kernel a R ha oa hl := by
    rcases give_inv oa with ⟨rfl, rfl⟩ | ⟨na, oa'⟩
    · exact zk
    · exact G.kernel a R ha oa' hl
  top a R ha oa := by
    rcases give_inv oa with ⟨rfl, rfl⟩ | ⟨na, oa'⟩
    · exact ⟨Nat.le_refl _, fun _ => ⟨rfl, rfl⟩⟩
    · exact G.top a R ha oa'
  inj a b R w1 ha hb oa ob := by
    -- every role of the space `g` would need `g` as its top table
    have no : ∀ c, c < 256 → c ≠ g → ∀ w, own c ≠ some ⟨g, 4, 0, w⟩ := fun c hc nc w h => nc ((G.top c _ hc h).2 rfl).1.symm
    rcases give_inv oa with ⟨rfl, rfl⟩ | ⟨na, oa'⟩ <;> rcases give_inv ob with ⟨rfl, eb⟩ | ⟨nb, ob'⟩
    · rfl
    · exact absurd ob' (no b hb nb _)
    · cases R; cases eb; exact absurd oa' (no a ha na _)
    · exact G.inj a b R w1 ha hb oa' ob'

/-! ### What a walk sees of a change -/
/-- a walk depends only on the frames that are tables -/
theorem Good.walk_congr {own m m'} (G : Good own m)
    (e : ∀ t R i, t < 256 → own t = some R → R.l ≠ 0 → i < 512 → m' (t * 512 + i) = m (t * 512 + i)) (X X' : PMem) (va) :
    ∀ l t R, t < 256 → own t = some R → R.l = l → (l = 4 → ix va 3 ≠ 511) → walk (phys X' m') l (t + 4096) va = walk (phys X m) l (t + 4096) va
  | 0, _, _, _, _, _, _ => rfl
  | l + 1, t, R, ht, ho, hl, nk => by
    have l4 := (G.top t _ ht ho).1
    have q := e t R _ ht ho (by omega) (ix_lt va l)
    have r1 : phys X m ((t + 4096) * 512 + ix va l) = m (t * 512 + ix va l) := by
      have := ix_lt va l
      rw [show (t + 4096) * 512 + ix va l = 2097152 + (t * 512 + ix va l) by omega]; exact phys_in (by omega)
    have r2 : phys X' m' ((t + 4096) * 512 + ix va l) = m (t * 512 + ix va l) := by
      have := ix_lt va l
      rw [show (t + 4096) * 512 + ix va l = 2097152 + (t * 512 + ix va l) by omega, phys_in (by omega), q]
    rcases G.down t R l _ ht ho hl (ix_lt va l) (fun e => by subst e; exact nk rfl) with d | ⟨g, w, hg, og, d⟩
    · rw [walk_succ, walk_succ, r1, r2, d]; rfl
    · rw [walk_ent hg (r1.trans d), walk_ent hg (r2.trans d), G.walk_congr e X X' va l g _ hg og rfl (fun e => by omega)]
/-- the same for programs, at every address -/
theorem Good.user_congr {own m m' r} (G : Good own m)
    (e : ∀ t R i, t < 256 → own t = some R → R.l ≠ 0 → i < 512 → m' (t * 512 + i) = m (t * 512 + i)) (S : Space own r) (X X' : PMem) (va a) :
    user (phys X' m') (r + 4096) va a = user (phys X m) (r + 4096) va a := by
  obtain ⟨hr, w, o⟩ := S
  by_cases h : ix va 3 = 511
  · have k := G.kernel r _ hr o rfl
    rw [high_none hr k h, high_none hr ((e r _ 511 hr o (show 4 ≠ 0 by decide) (by decide)).trans k) h]
  · unfold user; rw [G.walk_congr e X X' va 4 r _ hr o rfl fun _ => h]
/-- **What linking changes for the processor**: exactly one page of one address space, if a page was
    linked, and nothing at all, if a table was linked. -/
theorem Good.walk_link {own m t r l π w i g w'} (G : Good own m) (ht : t < 256) (ho : own t = some ⟨r, l + 1, π, w⟩) (hi : i < 512)
    (e : m (t * 512 + i) = 0) (hg : g < 256) (n : own g = none) (z : ∀ k, k < 512 → m (g * 512 + k) = 0) (X va) :
    ∀ l' t' r' π' w1, t' < 256 → own t' = some ⟨r', l', π', w1⟩ → (l' = 4 → ix va 3 ≠ 511) →
      walk (phys X (upd m (t * 512 + i) (ent l g w'))) l' (t' + 4096) va =
        if l = 0 ∧ r' = r ∧ π' * 512 ^ l' + va / 4096 % 512 ^ l' = π * 512 + i then
          some ⟨(g + 4096) * 4096 + va % 4096, w', true, !w', true⟩ else walk (phys X m) l' (t' + 4096) va
  | 0, t', r', π', w1, ht', ho', _ => by
    rw [if_neg]; simp only [walk]
    rintro ⟨rfl, rfl, q⟩
    rw [Nat.pow_zero, Nat.mul_one, Nat.mod_one, Nat.add_zero] at q
    subst q; exact G.free_place ht ho hi e ht' ho'
  | l' + 1, t', r', π', w1, ht', ho', nk => by
    have hj := ix_lt va l'
    have lt4 := (G.top t' _ ht' ho').1
    have nj : l' = 3 → ix va l' ≠ 511 := fun e => by subst e; exact nk rfl
    generalize hjj : ix va l' = j at hj
    rw [← page_step, hjj]
    have gt : g ≠ t := fun q => by rw [q, ho] at n; cases n
    by_cases c : t' = t ∧ j = i
    · obtain ⟨rfl, rfl⟩ := c
      rw [ho] at ho'; cases ho'
      have old : walk (phys X m) (l + 1) (t' + 4096) va = none := by
        rcases walk_step (X := X) (m := m) (l := l) (va := va) ht (.inl (by rw [hjj]; exact e)) with ⟨h, _⟩ | ⟨g, w, h1, h2, _⟩
        · exact h
        · rw [hjj, e] at h2; exact absurd h2.symm (ent_facts h1).1
      rw [old]
      have here : upd m (t' * 512 + j) (ent l g w') (t' * 512 + ix va l) = ent l g w' := by rw [hjj, upd_same]
      rcases walk_step (X := X) (m := upd m (t' * 512 + j) (ent l g w')) (l := l) (va := va) ht (.inr ⟨g, w', hg, here⟩) with ⟨_, h⟩ | ⟨g2, w2, h1, h2, h3⟩
      · rw [here] at h; exact absurd h (ent_facts hg).1
      · rw [here] at h2
        have eg : g = g2 := by
          have a := (ent_facts (l := l) (w := w') hg).2.2.2.2.2.2.2.2.1
          have b := (ent_facts (l := l) (w := w2) h1).2.2.2.2.2.2.2.2.1
          rw [h2, b] at a; omega
        subst eg
        rw [h3]
        cases l with
        | zero =>
          have ew : w' = w2 := by
            have a := (ent_facts (l := 0) (w := w') hg).2.2.2.1
            have b := (ent_facts (l := 0) (w := w2) hg).2.2.2.1
            rw [h2, b] at a; simpa using a.symm
          subst ew
          rw [if_pos ⟨rfl, rfl, by rw [Nat.pow_zero, Nat.mul_one, Nat.mod_one, Nat.add_zero]⟩]; simp [walk]
        | succ l =>
          rw [if_neg (fun h => by cases h.1)]
          have ze : upd m (t' * 512 + j) (ent (l + 1) g w') (g * 512 + ix va l) = 0 := by
            have := ix_lt va l
            rw [upd_ne _ _ (by omega)]; exact z _ this
          rcases walk_step (X := X) (m := upd m (t' * 512 + j) (ent (l + 1) g w')) (l := l) (va := va) hg (.inl ze) with ⟨h, _⟩ | ⟨g, w, k1, k2, _⟩
          · rw [h]; rfl
          · rw [ze] at k2; exact absurd k2.symm (ent_facts k1).1
    · have same : upd m (t * 512 + i) (ent l g w') (t' * 512 + ix va l') = m (t' * 512 + ix va l') := by
        rw [hjj]; exact upd_ne _ _ (by omega)
      rcases G.down t' _ l' j ht' ho' rfl hj (hjj ▸ nj) with d | ⟨g1, w2, hg1, og1, d⟩
      · -- nothing here before and after; and then the new page is not below
        have no : ∀ m1 : Nat → Nat, m1 (t' * 512 + ix va l') = 0 → walk (phys X m1) (l' + 1) (t' + 4096) va = none := fun m1 z1 => by
          rcases walk_step (X := X) (m := m1) (l := l') (va := va) ht' (.inl z1) with ⟨h, _⟩ | ⟨g, w, h1, h2, _⟩
          · exact h
          · rw [z1] at h2; exact absurd h2.symm (ent_facts h1).1
        rw [no _ (same.trans (hjj ▸ d)), no _ (hjj ▸ d), if_neg]
        rintro ⟨rfl, rfl, q⟩
        cases l' with
        | zero =>
          rw [Nat.pow_zero, Nat.mul_one, Nat.mod_one, Nat.add_zero] at q
          obtain ⟨rfl, rfl⟩ : π' = π ∧ j = i := by omega
          exact c ⟨G.inj t' t _ w ht' ht ho' ho, rfl⟩
        | succ k =>
          have l4 := (G.top t' _ ht' ho').1
          obtain ⟨a, wa, ha, oa⟩ := G.above k t r' 1 π w ht ho (by dsimp only at l4; omega)
          have p1 : π / 512 ^ k = π' * 512 + j := by
            have : (π * 512 + i) / 512 ^ (k + 1) = π / 512 ^ k := by
              rw [Nat.pow_succ, Nat.mul_comm (512 ^ k), ← Nat.div_div_eq_div_mul]; congr 1; omega
            rw [← this, ← q, Nat.mul_comm, Nat.mul_add_div (Nat.pow_pos (by decide)), Nat.div_eq_of_lt (Nat.mod_lt _ (Nat.pow_pos (by decide))), Nat.add_zero]
          rw [p1] at oa
          obtain ⟨b, wb, hb, ob, eb⟩ := G.up a _ ha oa (by dsimp only at l4 ⊢; omega)
          dsimp only at ob eb
          rw [show (π' * 512 + j) / 512 = π' by omega, show 1 + k + 1 = k + 1 + 1 by omega] at ob
          rw [show (π' * 512 + j) % 512 = j by omega] at eb
          obtain rfl := G.inj b t' _ w1 hb ht' ob ho'
          exact (ent_facts ha).1 (eb.symm.trans d)
      · have ih := G.walk_link (w' := w') ht ho hi e hg n z X va l' g1 _ _ w2 hg1 og1 (fun e => by dsimp only at lt4; omega)
        have st : ∀ m1 : Nat → Nat, m1 (t' * 512 + ix va l') = ent l' g1 w2 → walk (phys X m1) (l' + 1) (t' + 4096) va =
            (walk (phys X m1) l' (g1 + 4096) va).map fun r => ⟨r.pa, (l' != 0 || w2) && r.w, r.u, !(l' == 0 && w2) && r.x, r.ad⟩ := fun m1 h => by
          have rd : phys X m1 ((t' + 4096) * 512 + ix va l') = ent l' g1 w2 := by
            have := ix_lt va l'
            rw [show (t' + 4096) * 512 + ix va l' = 2097152 + (t' * 512 + ix va l') by omega, phys_in (by omega), h]
          exact walk_ent hg1 rd
        rw [st _ (same.trans (hjj ▸ d)), st _ (hjj ▸ d), ih]
        by_cases c2 : l = 0 ∧ r' = r ∧ (π' * 512 + j) * 512 ^ l' + va / 4096 % 512 ^ l' = π * 512 + i
        · rw [if_pos c2, if_pos c2]
          cases l' with
          | zero =>
            obtain ⟨rfl, rfl, q⟩ := c2
            rw [Nat.pow_zero, Nat.mul_one, Nat.mod_one, Nat.add_zero] at q
            dsimp only at og1; rw [q] at og1; exact absurd og1 (G.free_place ht ho hi e hg1)
          | succ => simp
        · rw [if_neg c2, if_neg c2]

/-! ## Part 3. What programs in user mode can do -/
/-- **Every access in user mode** goes to a page of the program's own address space, a write to a
    writable one, and an instruction is only fetched from one that is not writable. -/
theorem Good.user_own {own m r X va a pa} (G : Good own m) (S : Space own r) (h : user (phys X m) (r + 4096) va a = some pa) :
    ∃ g w, g < 256 ∧ own g = some ⟨r, 0, va / 4096 % 2 ^ 36, w⟩ ∧ pa = (g + 4096) * 4096 + va % 4096 ∧
      (a = .write → w = true) ∧ (a = .exec → w = false) := by
  obtain ⟨hr, w0, o⟩ := S
  have nk : ix va 3 ≠ 511 := fun e => by rw [high_none hr (G.kernel r _ hr o rfl) e] at h; cases h
  unfold user at h; split at h
  · rcases walk_good G X va 4 r r 0 w0 hr o (by decide) (fun _ => nk) with e | ⟨g, w, hg, og, e⟩
    · rw [e] at h; cases h
    · rw [e] at h
      simp only [Option.bind_some] at h
      split at h
      · rename_i c; cases h
        exact ⟨g, w, hg, by simpa using og, rfl, c.2.1, fun q => by simpa using c.2.2 q⟩
      · cases h
  · cases h
/-- writing to a page keeps the invariant -/
theorem Good.page {own m g r π w k v} (G : Good own m) (hg : g < 256) (o : own g = some ⟨r, 0, π, w⟩) (hk : k < 512) :
    Good own (upd m (g * 512 + k) v) ∧ ∀ t R i, t < 256 → own t = some R → R.l ≠ 0 → i < 512 → upd m (g * 512 + k) v (t * 512 + i) = m (t * 512 + i) := by
  have e : ∀ t R i, t < 256 → own t = some R → R.l ≠ 0 → i < 512 → upd m (g * 512 + k) v (t * 512 + i) = m (t * 512 + i) := fun t R i ht ho hl hi => by
    refine upd_ne _ _ fun q => ?_
    obtain rfl : t = g := by omega
    rw [o] at ho; cases ho; exact hl rfl
  refine ⟨⟨fun t R l i ht ho hl hi => ?_, fun a R ha ho hl => ?_, fun t R ht ho hl => ?_, G.top, G.inj⟩, e⟩
  · rw [e t R i ht ho (by omega) hi]; exact G.down t R l i ht ho hl hi
  rotate_left
  · rw [e t R _ ht ho (by omega) (by decide)]; exact G.kernel t R ht ho hl
  · obtain ⟨t, w, ht, ot, et⟩ := G.up a R ha ho hl
    exact ⟨t, w, ht, ot, by rw [e t _ _ ht ot (by simp) (Nat.mod_lt _ (by decide))]; exact et⟩
/-- a write by a program in the address space `r` -/
structure UW where
  r : Nat
  va : Nat
  v : Nat
/-- programs in user mode write to memory, one after the other in any order -/
def run (M : PMem) (ws : List UW) : PMem := ws.foldl (fun M x => uwrite M (x.r + 4096) x.va x.v) M
/-- **Programs in user mode are confined.**  Whatever they write, at whatever addresses: nothing outside the
    kernel's frames changes, no table changes, no page of another address space changes, and the
    invariant holds.  In particular the translation of every address stays the same for everybody. -/
theorem Good.confined {own X} : ∀ (ws : List UW) (m : Nat → Nat), Good own m → (∀ x, x ∈ ws → Space own x.r ∧ x.v < 2 ^ 64) →
    ∃ m', run (phys X m) ws = phys X m' ∧ Good own m' ∧ ((∀ k, k < 131072 → m k < 2 ^ 64) → ∀ k, k < 131072 → m' k < 2 ^ 64) ∧
      ∀ t R i, t < 256 → own t = some R → i < 512 → R.l ≠ 0 ∨ R.w = false ∨ (∀ x, x ∈ ws → x.r ≠ R.r) → m' (t * 512 + i) = m (t * 512 + i)
  | [], m, G, _ => ⟨m, rfl, G, id, fun _ _ _ _ _ _ _ => rfl⟩
  | x :: ws, m, G, h => by
    have hx := h x (by simp)
    cases q : user (phys X m) (x.r + 4096) x.va .write with
    | none =>
      obtain ⟨m', a, b, b2, c⟩ := Good.confined (X := X) ws m G fun y hy => h y (by simp [hy])
      refine ⟨m', ?_, b, b2, fun t R i ht ho hi d => c t R i ht ho hi (d.imp id (Or.imp id fun d y hy => d y (by simp [hy])))⟩
      rw [← a]; show run (uwrite _ _ _ _) ws = _; unfold uwrite; rw [q]
    | some pa =>
      obtain ⟨g, w, hg, og, rfl, ww, _⟩ := G.user_own hx.1 q
      have hk : x.va % 4096 / 8 < 512 := by omega
      obtain ⟨G', e'⟩ := G.page (v := x.v) hg og hk
      obtain ⟨m', a, b, b2, c⟩ := Good.confined (X := X) ws _ G' fun y hy => h y (by simp [hy])
      refine ⟨m', ?_, b, fun l => b2 fun k hk' => ?_, fun t R i ht ho hi d => ?_⟩
      · rw [← a]; show run (uwrite _ _ _ _) ws = _; unfold uwrite; rw [q]; congr 1
        funext k
        have ek : ((g + 4096) * 4096 + x.va % 4096) / 8 = 2097152 + (g * 512 + x.va % 4096 / 8) := by omega
        simp only [ek]
        by_cases c : k = 2097152 + (g * 512 + x.va % 4096 / 8)
        · subst c; rw [if_pos rfl, phys_in (by omega), upd_same]
        · rw [if_neg c]; unfold phys; split
          · rw [upd_ne _ _ (by omega)]
          · rfl
      · unfold upd; split
        · exact hx.2
        · exact l k hk'
      · rw [c t R i ht ho hi (d.imp id (Or.imp id fun d y hy => d y (by simp [hy])))]
        refine upd_ne _ _ fun q => ?_
        obtain rfl : t = g := by omega
        rw [og] at ho; cases ho
        rcases d with d | d | d
        · exact d rfl
        · rw [ww rfl] at d; cases d
        · exact d x (by simp) rfl
/-- **Isolation.**  What programs in other address spaces write, a program never sees: every read,
    and every fetch of an instruction, gives what it gave before, or faults as it did before. -/
theorem Good.isolation {own m s X} (G : Good own m) (S : Space own s) (ws : List UW) (h : ∀ x, x ∈ ws → Space own x.r ∧ x.v < 2 ^ 64)
    (other : ∀ x, x ∈ ws → x.r ≠ s) (va : Nat) (a : Acc) :
    uread (run (phys X m) ws) (s + 4096) va a = uread (phys X m) (s + 4096) va a := by
  obtain ⟨m', e, G', _, c⟩ := G.confined (X := X) ws m h
  rw [e]
  have u : user (phys X m') (s + 4096) va a = user (phys X m) (s + 4096) va a :=
    G.user_congr (fun t R i ht ho hl hi => c t R i ht ho hi (.inl hl)) S X X va a
  unfold uread; rw [u]
  cases q : user (phys X m) (s + 4096) va a with
  | none => rfl
  | some pa =>
    obtain ⟨g, w, hg, og, rfl, _, _⟩ := G.user_own S q
    have ek : ((g + 4096) * 4096 + va % 4096) / 8 = 2097152 + (g * 512 + va % 4096 / 8) := by omega
    simp only [Option.map_some, ek]
    rw [phys_in (by omega), phys_in (by omega), c g _ _ hg og (by omega) (.inr (.inr other))]

/-! ## Part 4. The code, as compiled by rustc 1.100.1; `alloc` is the one of `Frames.lean` -/
/-- generated by mir2lean from `clear` -/
def clear : Prog := [
  ([.set 3 (.use (.const (.int (0))))],
    .goto 1),
  ([.set 5 (.use (.copy 3)), .set 4 (.bin .lt usize (.copy 5) (.const (.int (512))))],
    .switch (.copy 4) [(0, 7)] (some 2)),
  ([.set 8 (.ovf .mul usize (.copy 2) (.const (.int (512))))],
    .assert (.fld 8 true) false 3),
  ([.set 7 (.use (.fld 8 false)), .set 9 (.use (.copy 3)), .set 10 (.ovf .add usize (.copy 7) (.copy 9))],
    .assert (.fld 10 true) false 4),
  ([.set 6 (.use (.fld 10 false)), .set 11 (.bin .lt usize (.copy 6) (.const (.int (131072))))],
    .assert (.copy 11) true 5),
  ([.set 13 (.elem 1 (.copy 6) 131072), .store 13 (.const (.int (0))), .set 12 (.ovf .add usize (.copy 3) (.const (.int (1))))],
    .assert (.fld 12 true) false 6),
  ([.set 3 (.use (.fld 12 false))],
    .goto 1),
  ([],
    .ret)]

/-- generated by mir2lean from `new_frame` -/
def new_frame : Prog := [
  ([.set 6 (.field 1 0), .set 2 (.use (.copy 6))],
    .call "alloc" [.copy 2] 0 (some usize) 1),
  ([.set 3 (.bin .lt usize (.copy 0) (.const (.int (256))))],
    .switch (.copy 3) [(0, 3)] (some 2)),
  ([.set 7 (.field 1 4), .set 5 (.use (.copy 7))],
    .call "clear" [.copy 5, .copy 0] 4 none 3),
  ([],
    .ret)]

/-- generated by mir2lean from `new_space` -/
def new_space : Prog := [
  ([],
    .call "new_frame" [.copy 1] 0 (some usize) 1),
  ([.set 2 (.bin .lt usize (.copy 0) (.const (.int (256))))],
    .switch (.copy 2) [(0, 7)] (some 2)),
  ([.set 4 (.cast u32 (.const (.int (12)))), .set 5 (.bin .lt u32 (.copy 4) (.const (.int (64))))],
    .assert (.copy 5) true 3),
  ([.set 3 (.bin .shl u64 (.const (.int (4094))) (.const (.int (12)))), .set 8 (.ovf .mul usize (.copy 0) (.const (.int (512))))],
    .assert (.fld 8 true) false 4),
  ([.set 7 (.use (.fld 8 false)), .set 9 (.ovf .add usize (.copy 7) (.const (.int (511))))],
    .assert (.fld 9 true) false 5),
  ([.set 6 (.use (.fld 9 false)), .set 10 (.bin .lt usize (.copy 6) (.const (.int (131072))))],
    .assert (.copy 10) true 6),
  ([.set 11 (.bin .or u64 (.copy 3) (.const (.int (35)))), .set 12 (.field 1 4), .set 13 (.elem 12 (.copy 6) 131072), .store 13 (.copy 11)],
    .goto 7),
  ([],
    .ret)]

/-- generated by mir2lean from `next_table` -/
def next_table : Prog := [
  ([.set 7 (.ovf .mul usize (.copy 2) (.const (.int (512))))],
    .assert (.fld 7 true) false 1),
  ([.set 6 (.use (.fld 7 false)), .set 8 (.ovf .add usize (.copy 6) (.copy 3))],
    .assert (.fld 8 true) false 2),
  ([.set 5 (.use (.fld 8 false)), .set 9 (.bin .lt usize (.copy 5) (.const (.int (131072))))],
    .assert (.copy 9) true 3),
  ([.set 30 (.field 1 4), .set 31 (.elem 30 (.copy 5) 131072), .set 4 (.load 31), .set 11 (.bin .and u64 (.copy 4) (.const (.int (1)))), .set 10 (.bin .eq u64 (.copy 11) (.const (.int (1))))],
    .switch (.copy 10) [(0, 7)] (some 4)),
  ([.set 14 (.cast u32 (.const (.int (12)))), .set 15 (.bin .lt u32 (.copy 14) (.const (.int (64))))],
    .assert (.copy 15) true 5),
  ([.set 13 (.bin .shr u64 (.copy 4) (.const (.int (12)))), .set 12 (.cast usize (.copy 13)), .set 16 (.ovf .sub usize (.copy 12) (.const (.int (4096))))],
    .assert (.fld 16 true) false 6),
  ([.set 0 (.use (.fld 16 false))],
    .goto 16),
  ([],
    .call "new_frame" [.copy 1] 17 (some usize) 8),
  ([.set 18 (.bin .lt usize (.copy 17) (.const (.int (256))))],
    .switch (.copy 18) [(0, 15)] (some 9)),
  ([.set 21 (.cast u64 (.copy 17)), .set 22 (.ovf .add u64 (.copy 21) (.const (.int (4096))))],
    .assert (.fld 22 true) false 10),
  ([.set 20 (.use (.fld 22 false)), .set 23 (.cast u32 (.const (.int (12)))), .set 24 (.bin .lt u32 (.copy 23) (.const (.int (64))))],
    .assert (.copy 24) true 11),
  ([.set 19 (.bin .shl u64 (.copy 20) (.const (.int (12)))), .set 27 (.ovf .mul usize (.copy 2) (.const (.int (512))))],
    .assert (.fld 27 true) false 12),
  ([.set 26 (.use (.fld 27 false)), .set 28 (.ovf .add usize (.copy 26) (.copy 3))],
    .assert (.fld 28 true) false 13),
  ([.set 25 (.use (.fld 28 false)), .set 29 (.bin .lt usize (.copy 25) (.const (.int (131072))))],
    .assert (.copy 29) true 14),
  ([.set 32 (.bin .or u64 (.copy 19) (.const (.int (39)))), .set 33 (.field 1 4), .set 34 (.elem 33 (.copy 25) 131072), .store 34 (.copy 32)],
    .goto 15),
  ([.set 0 (.use (.copy 17))],
    .goto 16),
  ([],
    .ret)]

/-- generated by mir2lean from `map` -/
def map : Prog := [
  ([.set 7 (.cast u32 (.const (.int (47)))), .set 8 (.bin .lt u32 (.copy 7) (.const (.int (64))))],
    .assert (.copy 8) true 1),
  ([.set 6 (.bin .shl usize (.const (.int (1))) (.const (.int (47)))), .set 5 (.bin .ge usize (.copy 3) (.copy 6))],
    .switch (.copy 5) [(0, 3)] (some 2)),
  ([.set 0 (.use (.const (.int (1))))],
    .goto 31),
  ([.set 11 (.cast u32 (.const (.int (39)))), .set 12 (.bin .lt u32 (.copy 11) (.const (.int (64))))],
    .assert (.copy 12) true 4),
  ([.set 10 (.bin .shr usize (.copy 3) (.const (.int (39))))],
    .call "next_table" [.copy 1, .copy 2, .copy 10] 9 (some usize) 5),
  ([.set 13 (.bin .eq usize (.copy 9) (.const (.int (256))))],
    .switch (.copy 13) [(0, 7)] (some 6)),
  ([.set 0 (.use (.const (.int (3))))],
    .goto 31),
  ([.set 17 (.cast u32 (.const (.int (30)))), .set 18 (.bin .lt u32 (.copy 17) (.const (.int (64))))],
    .assert (.copy 18) true 8),
  ([.set 16 (.bin .shr usize (.copy 3) (.const (.int (30)))), .set 15 (.bin .and usize (.copy 16) (.const (.int (511))))],
    .call "next_table" [.copy 1, .copy 9, .copy 15] 14 (some usize) 9),
  ([.set 19 (.bin .eq usize (.copy 14) (.const (.int (256))))],
    .switch (.copy 19) [(0, 11)] (some 10)),
  ([.set 0 (.use (.const (.int (3))))],
    .goto 31),
  ([.set 23 (.cast u32 (.const (.int (21)))), .set 24 (.bin .lt u32 (.copy 23) (.const (.int (64))))],
    .assert (.copy 24) true 12),
  ([.set 22 (.bin .shr usize (.copy 3) (.const (.int (21)))), .set 21 (.bin .and usize (.copy 22) (.const (.int (511))))],
    .call "next_table" [.copy 1, .copy 14, .copy 21] 20 (some usize) 13),
  ([.set 25 (.bin .eq usize (.copy 20) (.const (.int (256))))],
    .switch (.copy 25) [(0, 15)] (some 14)),
  ([.set 0 (.use (.const (.int (3))))],
    .goto 31),
  ([.set 28 (.ovf .mul usize (.copy 20) (.const (.int (512))))],
    .assert (.fld 28 true) false 16),
  ([.set 27 (.use (.fld 28 false)), .set 31 (.cast u32 (.const (.int (12)))), .set 32 (.bin .lt u32 (.copy 31) (.const (.int (64))))],
    .assert (.copy 32) true 17),
  ([.set 30 (.bin .shr usize (.copy 3) (.const (.int (12)))), .set 29 (.bin .and usize (.copy 30) (.const (.int (511)))), .set 33 (.ovf .add usize (.copy 27) (.copy 29))],
    .assert (.fld 33 true) false 18),
  ([.set 26 (.use (.fld 33 false)), .set 37 (.bin .lt usize (.copy 26) (.const (.int (131072))))],
    .assert (.copy 37) true 19),
  ([.set 48 (.field 1 4), .set 49 (.elem 48 (.copy 26) 131072), .set 36 (.load 49), .set 35 (.bin .and u64 (.copy 36) (.const (.int (1)))), .set 34 (.bin .eq u64 (.copy 35) (.const (.int (1))))],
    .switch (.copy 34) [(0, 21)] (some 20)),
  ([.set 0 (.use (.const (.int (2))))],
    .goto 31),
  ([],
    .call "new_frame" [.copy 1] 38 (some usize) 22),
  ([.set 39 (.bin .eq usize (.copy 38) (.const (.int (256))))],
    .switch (.copy 39) [(0, 24)] (some 23)),
  ([.set 0 (.use (.const (.int (3))))],
    .goto 31),
  ([.set 42 (.cast u64 (.copy 38)), .set 43 (.ovf .add u64 (.copy 42) (.const (.int (4096))))],
    .assert (.fld 43 true) false 25),
  ([.set 41 (.use (.fld 43 false)), .set 44 (.cast u32 (.const (.int (12)))), .set 45 (.bin .lt u32 (.copy 44) (.const (.int (64))))],
    .assert (.copy 45) true 26),
  ([.set 40 (.bin .shl u64 (.copy 41) (.const (.int (12))))],
    .switch (.copy 4) [(0, 28)] (some 27)),
  ([.set 46 (.bin .or u64 (.copy 40) (.const (.int (9223372036854775911))))],
    .goto 29),
  ([.set 46 (.bin .or u64 (.copy 40) (.const (.int (101))))],
    .goto 29),
  ([.set 47 (.bin .lt usize (.copy 26) (.const (.int (131072))))],
    .assert (.copy 47) true 30),
  ([.set 50 (.field 1 4), .set 51 (.elem 50 (.copy 26) 131072), .store 51 (.copy 46), .set 0 (.use (.const (.int (0))))],
    .goto 31),
  ([],
    .ret)]

/-- generated by mir2lean: function name, number of arguments, body -/
def prog : MIR.Calls.Module := [
  ("alloc", ⟨1, Frames.alloc⟩),
  ("clear", ⟨2, clear⟩),
  ("new_frame", ⟨1, new_frame⟩),
  ("new_space", ⟨1, new_space⟩),
  ("next_table", ⟨3, next_table⟩),
  ("map", ⟨4, map⟩)]


/-! ## Part 5. Specifications -/
/-- the cells of a `Phys` at address `p`: the bitmap and the frames -/
def mem (p : Nat) (b m : Nat → Nat) : Heap Val := arr p 4 (fun i => b i) (arr (p + 4) 131072 (fun k => m k) hempty)
/-- **The kernel's memory** at address `p`: the frames contain `m`, and exactly the frames with a role
    are marked as used, and besides them the one named by `x`, if any. -/
def PI (p : Nat) (own : Nat → Option Role) (m : Nat → Nat) (x : Option Nat) (h : Heap Val) : Prop :=
  ∃ b, h = mem p b m ∧ (∀ i, i < 4 → b i < 2 ^ 64) ∧ (∀ f, f < 256 → (Frames.bit b f = true ↔ own f ≠ none ∨ x = some f)) ∧
    Good own m ∧ ∀ k, k < 131072 → m k < 2 ^ 64
/-- frames keep their roles, pages their contents, and top tables the kernel's entry -/
structure Ext (own : Nat → Option Role) (m : Nat → Nat) (own' : Nat → Option Role) (m' : Nat → Nat) : Prop where
  keep : ∀ g R, g < 256 → own g = some R → own' g = some R
  page : ∀ g R i, g < 256 → own g = some R → R.l = 0 → i < 512 → m' (g * 512 + i) = m (g * 512 + i)
  /-- the kernel's entries stay -/
  high : ∀ g R, g < 256 → own g = some R → R.l = 4 → m' (g * 512 + 511) = m (g * 512 + 511)
/-- for the processor nothing changes: every address of every address space is translated as before.  (In the last 512 GB, `ix va 3 = 511`,
    that follows from the invariant: `Good.kern` and `high_none`.) -/
def Same (own : Nat → Option Role) (m m' : Nat → Nat) : Prop :=
  ∀ X r va, Space own r → ix va 3 ≠ 511 → walk (phys X m') 4 (r + 4096) va = walk (phys X m) 4 (r + 4096) va
/-- `va` is translated to the page in frame `g`, writable or else executable -/
def page (g : Nat) (w : Bool) (va : Nat) : Tr := ⟨(g + 4096) * 4096 + va % 4096, w, true, !w, true⟩
/-- how many of the first `n` frames are in use -/
def used (own : Nat → Option Role) : Nat → Nat | 0 => 0 | n + 1 => used own n + if (own n).isSome then 1 else 0
/-- at most `k` more frames are in use -/
def Few (k : Nat) (own own' : Nat → Option Role) : Prop := used own' 256 ≤ used own 256 + k
/-- every frame that is new in `own'` belongs to the address space `s` -/
def Only (s : Nat) (own own' : Nat → Option Role) : Prop := ∀ g Q, g < 256 → own' g = some Q → own g = some Q ∨ Q.r = s
/-- at most `k` more frames are in use, and they belong to `s` -/
def Grew (k s : Nat) (own own' : Nat → Option Role) : Prop := Few k own own' ∧ Only s own own'
/-- how many frames are missing below table `t` for `va` (`X86.lacking`), in the kernel's numbers for frames; what is outside of the kernel's frames plays no role (`Good.miss_eq`) -/
def miss (m : Nat → Nat) (l t va : Nat) : Nat := lacking (phys (fun _ => 0) m) l (t + 4096) va
/-- **What a page costs**: how many frames `map` needs for the page at `va` in the space `s`, the page and the tables that aren't there yet; 0 if there is no such address or if it is mapped already -/
def need (m : Nat → Nat) (s va : Nat) : Nat := if va < 2 ^ 47 then miss m 4 s va else 0
/-- **`map` takes exactly the `k` frames that it needs**, unless its answer `r` is 3; and that is only if so many weren't free -/
def Took (own : Nat → Option Role) (k : Nat) (r : Int) (own' : Nat → Option Role) : Prop := if r = 3 then 256 < used own 256 + k else used own' 256 = used own 256 + k
/-- every frame is in use -/
def Full (own : Nat → Option Role) : Prop := ∀ f, f < 256 → own f ≠ none
/-- **What `map` answers** (`r`) and does, for the page at `va` in the space `s`; `wr`: writable. -/
def Mapped (own : Nat → Option Role) (m : Nat → Nat) (s va : Nat) (wr : Bool) (r : Int) (own' : Nat → Option Role) (m' : Nat → Nat) : Prop :=
  Ext own m own' m' ∧ (Grew 4 s own own' ∧ Took own (need m s va) r own') ∧
  -- there is no such address
  (r = 1 ∧ 2 ^ 47 ≤ va ∧ Same own m m' ∨
  -- it is mapped already
  r = 2 ∧ va < 2 ^ 47 ∧ (∀ X, walk (phys X m) 4 (s + 4096) va ≠ none) ∧ Same own m m' ∨
  -- no frame is left
  r = 3 ∧ va < 2 ^ 47 ∧ Full own' ∧ (∀ X, walk (phys X m) 4 (s + 4096) va = none) ∧ Same own m m' ∨
  -- it was not mapped, and now it is, to a frame that was free and is full of zeros; and no other
  -- address of any address space is translated differently
  r = 0 ∧ va < 2 ^ 47 ∧ (∀ X, walk (phys X m) 4 (s + 4096) va = none) ∧ ∃ g, g < 256 ∧ own g = none ∧
    own' g = some ⟨s, 0, va / 4096, wr⟩ ∧ (∀ i, i < 512 → m' (g * 512 + i) = 0) ∧
    ∀ X s' va', Space own s' → ix va' 3 ≠ 511 → walk (phys X m') 4 (s' + 4096) va' =
      if s' = s ∧ va' / 4096 % 2 ^ 36 = va / 4096 then some (page g wr va') else walk (phys X m) 4 (s' + 4096) va')

inductive Aux
  | lib (x : Frames.Aux)
  | clear (p : Nat) (m : Nat → Nat) (f : Nat) (w : List Ev)
  | newf (p : Nat) (own : Nat → Option Role) (m : Nat → Nat) (w : List Ev)
  | space (p : Nat) (own : Nat → Option Role) (m : Nat → Nat) (w : List Ev)
  | next (p : Nat) (own : Nat → Option Role) (m : Nat → Nat) (t i l : Nat) (R : Role) (w : List Ev)
  | map (p : Nat) (own : Nat → Option Role) (m : Nat → Nat) (s va : Nat) (wr : Bool) (w : List Ev)
def spec : ASpec where
  G _ := Aux
  pre x vs h w := match x.2 with
    | .lib y => x.1 = "alloc" ∧ Frames.spec.pre ⟨x.1, y⟩ vs h w
    | .clear p m f w0 => x.1 = "clear" ∧ vs = [.ptr p, .int f] ∧ f < 256 ∧ h = arr p 131072 (fun k => m k) hempty ∧ w = w0
    | .newf p own m w0 => x.1 = "new_frame" ∧ vs = [.ptr p] ∧ PI p own m none h ∧ w = w0
    | .space p own m w0 => x.1 = "new_space" ∧ vs = [.ptr p] ∧ PI p own m none h ∧ w = w0
    | .next p own m t i l R w0 => x.1 = "next_table" ∧ vs = [.ptr p, .int t, .int i] ∧ PI p own m none h ∧ w = w0 ∧
        t < 256 ∧ i < 512 ∧ own t = some R ∧ R.l = l + 2 ∧ (l = 2 → i ≠ 511)
    | .map p own m s va wr w0 => x.1 = "map" ∧ vs = [.ptr p, .int s, .int va, .bool wr] ∧ PI p own m none h ∧ w = w0 ∧
        Space own s ∧ usize.In va
  post x r h w := match x.2 with
    | .lib y => Frames.spec.post ⟨x.1, y⟩ r h w
    | .clear p m f w0 => h = arr p 131072 (fun k => zeroed m f k) hempty ∧ w = w0
    | .newf p own m w0 => w = w0 ∧ (r = .int 256 ∧ Full own ∧ PI p own m none h ∨
        ∃ f : Nat, f < 256 ∧ r = .int f ∧ own f = none ∧ PI p own (zeroed m f) (some f) h)
    | .space p own m w0 => w = w0 ∧ (r = .int 256 ∧ Full own ∧ PI p own m none h ∨
        ∃ f : Nat, f < 256 ∧ r = .int f ∧ own f = none ∧ ∃ own' m', PI p own' m' none h ∧ Space own' f ∧ Ext own m own' m' ∧ Same own m m' ∧ Grew 1 f own own' ∧
          ∀ X va a, user (phys X m') (f + 4096) va a = none)
    | .next p own m t i l R w0 => w = w0 ∧ ∃ own' m', PI p own' m' none h ∧ Ext own m own' m' ∧ Same own m m' ∧ Grew 1 R.r own own' ∧
        (r = .int 256 ∧ Full own' ∧ (m (t * 512 + i) = 0 ∧ Full own) ∧ m' (t * 512 + i) = 0 ∨
          ∃ g : Nat, ∃ w', g < 256 ∧ r = .int g ∧ own' g = some ⟨R.r, l + 1, R.π * 512 + i, w'⟩ ∧ m' (t * 512 + i) = ent (l + 1) g w' ∧
            -- a frame less is missing for each one more in use
            ∀ va, ix va (l + 1) = i → used own' 256 + miss m' (l + 1) g va = used own 256 + miss m (l + 2) t va)
    | .map p own m s va wr w0 => w = w0 ∧ ∃ (a : Int) (own' : Nat → Option Role) (m' : Nat → Nat), r = .int a ∧ PI p own' m' none h ∧ Mapped own m s va wr a own' m'
  mp x := match x.2 with
    | .lib y => Frames.spec.mp ⟨x.1, y⟩
    | _ => False
  cut x l := match x.2, l with
    | .lib y, l => Frames.spec.cut ⟨x.1, y⟩ l
    | .clear p m f w0, 1 => some fun h s w => x.1 = "clear" ∧ ∃ i : Nat, Has s [(1, .ptr p), (2, .int f), (3, .int i)] ∧ i ≤ 512 ∧ f < 256 ∧
        h = arr p 131072 (fun k => ((if f * 512 ≤ k ∧ k < f * 512 + i then 0 else m k : Nat) : Int)) hempty ∧ w = w0
    | _, _ => none

/-! ## Part 6. The functions, one by one -/
theorem used_give {own : Nat → Option Role} {f R} (n : own f = none) : ∀ k, used (give own f R) k = used own k + if f < k then 1 else 0
  | 0 => rfl
  | k + 1 => by
    unfold used; rw [used_give n k]
    by_cases c : k = f
    · subst c; rw [n, show give own k R k = some R from upd_same _ _ _]; simp
    · rw [show give own f R k = own k from upd_ne _ _ c]
      have e : (if f < k + 1 then 1 else 0) = if f < k then 1 else 0 := by split <;> split <;> omega
      rw [e, Nat.add_right_comm]
theorem Few.give {own : Nat → Option Role} {f R} (n : own f = none) (h : f < 256) : Few 1 own (give own f R) := by
  unfold Few; rw [used_give n, if_pos h]; exact Nat.le_refl _
theorem Few.refl (k own) : Few k own own := Nat.le_add_right _ _
theorem Few.trans {j k n own own1 own2} (a : Few j own own1) (b : Few k own1 own2) (h : j + k ≤ n) : Few n own own2 := by unfold Few at *; omega
theorem Grew.give {s : Nat} {own : Nat → Option Role} {f R} (n : own f = none) (h : f < 256) (e : R.r = s) : Grew 1 s own (give own f R) :=
  ⟨Few.give n h, fun g Q _ o => by rcases give_inv o with ⟨_, rfl⟩ | ⟨_, o⟩ <;> first | exact .inr e | exact .inl o⟩
theorem Grew.refl (k s own) : Grew k s own own := ⟨Few.refl k own, fun _ _ _ o => .inl o⟩
theorem Grew.trans {j k n s own own1 own2} (a : Grew j s own own1) (b : Grew k s own1 own2) (h : j + k ≤ n) : Grew n s own own2 :=
  ⟨a.1.trans b.1 h, fun g Q hg o => (b.2 g Q hg o).elim (a.2 g Q hg) .inr⟩
/-- no other address space is new -/
theorem Only.space {s own own' r} (O : Only s own own') (S : Space own' r) (n : r ≠ s) : Space own r :=
  let ⟨h, w, o⟩ := S; ⟨h, w, (O r _ h o).resolve_right n⟩
/-- if every frame is in use, that is 256 -/
theorem Full.used {own} (F : Full own) : ∀ k, k ≤ 256 → used own k = k
  | 0, _ => rfl
  | k + 1, h => by
    unfold Paging.used; rw [Full.used F k (by omega)]
    cases e : own k with
    | none => exact absurd e (F k (by omega))
    | some R => rfl
theorem used_none : ∀ k, used (fun _ => none) k = 0
  | 0 => rfl
  | k + 1 => by unfold used; rw [used_none k]; rfl
theorem PI.lt {p own m x h} (K : PI p own m x h) : ∀ k, k < 131072 → m k < 2 ^ 64 := K.elim fun _ k => k.2.2.2.2
theorem PI.good {p own m x h} (K : PI p own m x h) : Good own m := K.elim fun _ k => k.2.2.2.1
theorem clear_ok (p m f w) (hf : f < 256) :
    condAt prog spec ⟨"clear", .clear p m f w⟩ 60 0 (arr p 131072 (fun k => m k) hempty) (argL [.ptr p, .int f]) w := by
  mir_run
  refine ⟨rfl, 0, ⟨rfl, rfl, rfl, trivial⟩, by omega, hf, ?_, rfl⟩
  exact arr_congr fun k _ => by rw [if_neg (by omega)]
set_option maxRecDepth 20000 in
theorem clear_loop (p : Nat) (m : Nat → Nat) (f : Nat) (w) (i : Nat) (s) (hf : f < 256) (hi : i ≤ 512) (k : Has s [(1, .ptr p), (2, .int f), (3, .int i)]) :
    body prog spec ⟨"clear", .clear p m f w⟩ 60 1 (arr p 131072 (fun k => ((if f * 512 ≤ k ∧ k < f * 512 + i then 0 else m k : Nat) : Int)) hempty) s w := by
  mir_loop k
  all_goals try (exfalso; mir_arith; done)
  · refine ⟨arr_congr fun k _ => ?_, rfl⟩
    obtain rfl : i = 512 := by omega
    rfl
  refine ⟨rfl, i + 1, ⟨rfl, rfl, rfl, trivial⟩, by omega, hf, ?_, rfl⟩
  rw [show ((f : Int) * 512 + i).toNat = f * 512 + i by omega, show (0 : Int) = ((0 : Nat) : Int) from rfl]
  refine arr_congr fun k _ => ?_
  unfold upd; split
  · rw [if_pos (by omega)]
  · refine congrArg Int.ofNat ?_; split <;> split <;> first | rfl | omega
theorem mem_split (p b m) : mem p b m = arr (p + 4) 131072 (fun k => m k) (arr p 4 (fun i => b i) hempty) := arr_arr (by omega)
theorem zeroed_lt {m : Nat → Nat} {f} (h : ∀ k, k < 131072 → m k < 2 ^ 64) : ∀ k, k < 131072 → zeroed m f k < 2 ^ 64 := fun k l => by
  unfold zeroed; split
  · decide
  · exact h k l
set_option maxRecDepth 20000 in
theorem newf_ok (p own m w h) (K : PI p own m none h) : condAt prog spec ⟨"new_frame", .newf p own m w⟩ 60 0 h (argL [.ptr p]) w := by
  obtain ⟨b, rfl, hb, hu, G, hm⟩ := K
  have B : Frames.Bitmap p (fun f => own f ≠ none) (arr p 4 (fun i => b i) hempty) :=
    ⟨b, rfl, hb, fun i l => (hu i l).trans (or_iff_left nofun)⟩
  unfold mem
  mir_run
  mir_call (.lib (.alloc p (fun f => own f ≠ none) w)) with ⟨⟨a, rfl, a1, a2⟩, rfl⟩ [spec]
  · obtain ⟨rfl, b', rfl, hb', hu'⟩ := a2.resolve_left fun q => by omega
    refine ⟨rfl, .inl ⟨rfl, fun f l => a1 f l, b', ?_, hb', fun i l => (hu' i l).trans (or_iff_left nofun).symm, G, hm⟩⟩
    rw [hu_arr, hu_empty]; rfl
  · obtain ⟨la, na, b', rfl, hb', hu'⟩ := a2.resolve_right fun q => by omega
    rw [hu_arr, hu_empty, arr_arr (by omega)]
    mir_call (.clear (p + 4) m a w') with ⟨rfl, rfl⟩ [spec]
    refine ⟨rfl, .inr ⟨a, la, rfl, Classical.not_not.1 na, b', ?_, hb', fun i l => (hu' i l).trans (or_congr Iff.rfl ?_), G.clear (Classical.not_not.1 na), zeroed_lt hm⟩⟩
    · exact (mem_split _ _ _).symm
    · exact ⟨fun h => by rw [h], fun h => (Option.some.inj h).symm⟩
/-- a cleared frame gets its role: what is left to say about the memory -/
theorem PI.give {p f : Nat} {own : Nat → Option Role} {R : Role} {b m' : Nat → Nat} (hb : ∀ i, i < 4 → b i < 2 ^ 64) (hu : ∀ g, g < 256 → (Frames.bit b g = true ↔ own g ≠ none ∨ some f = some g))
    (G : Good (give own f R) m') (hm : ∀ k, k < 131072 → m' k < 2 ^ 64) : PI p (give own f R) m' none (mem p b m') :=
  ⟨b, rfl, hb, fun g l => (hu g l).trans (by
    unfold Paging.give
    by_cases e : g = f
    · subst e; rw [upd_same]; exact ⟨fun _ => .inl nofun, fun _ => .inr rfl⟩
    · rw [upd_ne _ _ e]
      exact ⟨fun h => .inl (h.resolve_right fun q => e (Option.some.inj q).symm), fun h => .inl (h.resolve_right nofun)⟩), G, hm⟩
theorem Ext.give {own : Nat → Option Role} {m m' : Nat → Nat} {f : Nat} {R : Role} (n : own f = none) (h : ∀ g Q i, g < 256 → own g = some Q → Q.l = 0 ∨ Q.l = 4 ∧ i = 511 → i < 512 → m' (g * 512 + i) = m (g * 512 + i)) :
    Ext own m (give own f R) m' := ⟨fun g Q _ o => give_ne n o, fun g Q i hg o z => h g Q i hg o (.inl z), fun g Q hg o z => h g Q 511 hg o (.inr ⟨z, rfl⟩) (by decide)⟩
theorem Ext.refl (own m) : Ext own m own m := ⟨fun _ _ _ h => h, fun _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩
theorem Same.refl (own m) : Same own m m := fun _ _ _ _ _ => rfl
theorem zeroed_of {own : Nat → Option Role} {m : Nat → Nat} {f g i : Nat} {R : Role} (n : own f = none) (o : own g = some R) (hi : i < 512) : zeroed m f (g * 512 + i) = m (g * 512 + i) := by
  have : g ≠ f := fun e => by rw [e, n] at o; cases o
  unfold zeroed; rw [if_neg (by omega)]
theorem zeroed_at {m : Nat → Nat} {f i : Nat} (hi : i < 512) : zeroed m f (f * 512 + i) = 0 := if_pos (by omega)
theorem Same.zeroed {own m f} (G : Good own m) (n : own f = none) : Same own m (zeroed m f) := fun X r va ⟨hr, w, o⟩ nk =>
  G.walk_congr (fun t R i ht ho _ hi => zeroed_of n ho hi) X X va 4 r _ hr o rfl fun _ => nk
/-- in an empty table everything faults -/
theorem walk_empty {X m l t va} (h : t < 256) (z : m (t * 512 + ix va l) = 0) : walk (phys X m) (l + 1) (t + 4096) va = none := by
  have e := z
  rcases walk_step (X := X) h (.inl e) with ⟨h, _⟩ | ⟨g, w, h1, h2, _⟩
  · exact h
  · rw [e] at h2; exact absurd h2.symm (ent_facts h1).1
theorem upd_lt {m : Nat → Nat} {j v : Nat} (h : ∀ k, k < 131072 → m k < 2 ^ 64) (hv : v < 2 ^ 64) : ∀ k, k < 131072 → upd m j v k < 2 ^ 64 := fun k l => by
  unfold upd; split
  · exact hv
  · exact h k l
/-- with a new top table every access of a program faults -/
theorem new_none {X m f va a} (lf : f < 256) (z : ∀ k, k < 511 → m (f * 512 + k) = 0) (zk : m (f * 512 + 511) = kent) : user (phys X m) (f + 4096) va a = none := by
  by_cases h : ix va 3 = 511
  · exact high_none lf zk h
  · unfold user; rw [walk_empty lf (z _ (by have := ix_lt va 3; omega))]; split <;> rfl
set_option maxRecDepth 20000 in
theorem space_ok (p own m w h) (K : PI p own m none h) : condAt prog spec ⟨"new_space", .space p own m w⟩ 60 0 h (argL [.ptr p]) w := by
  have G0 := K.good
  mir_run
  mir_call (.newf p own m w) with ⟨rfl, ⟨rfl, F, K⟩ | ⟨f, lf, rfl, n, b, rfl, hb, hu, G, hm⟩⟩ [spec]
  · exact ⟨rfl, .inl ⟨rfl, F, K⟩⟩
  all_goals try (exfalso; mir_arith; done)
  unfold mem
  try mir_simp
  mir_run
  all_goals try (exfalso; mir_arith; done)
  rw [show ((f : Int) * 512 + 511).toNat = f * 512 + 511 by omega, show u64.wrap 16769059 = ((kent : Nat) : Int) by decide, upd_cast]
  have o : ∀ g R i, own g = some R → i < 512 → upd (zeroed m f) (f * 512 + 511) kent (g * 512 + i) = zeroed m f (g * 512 + i) := fun g R i o hi =>
    upd_ne _ _ fun q => by obtain rfl : g = f := by omega
                           rw [n] at o; cases o
  have z : ∀ k, k < 511 → upd (zeroed m f) (f * 512 + 511) kent (f * 512 + k) = 0 := fun k hk => by rw [upd_ne _ _ (by omega)]; exact zeroed_at (by omega)
  have zk := upd_same (zeroed m f) (f * 512 + 511) kent
  refine ⟨rfl, .inr ⟨f, lf, rfl, n, give own f ⟨f, 4, 0, false⟩, _, PI.give hb hu ((G.congr o).root lf n z zk) (upd_lt hm (by decide)),
    ⟨lf, false, upd_same _ _ _⟩, Ext.give n fun g Q i _ oq _ hi => (o g Q i oq hi).trans (zeroed_of n oq hi), ?_, Grew.give n lf rfl, fun X va a => new_none lf z zk⟩⟩
  rintro X r va ⟨hr, wr, or'⟩ nk
  exact G0.walk_congr (fun t R i ht ho _ hi => (o t R i ho hi).trans (zeroed_of n ho hi)) X X va 4 r _ hr or' rfl fun _ => nk
theorem at_nat (t i : Nat) : ((t : Int) * 512 + i).toNat = t * 512 + i := by omega
/-- the entries that the code computes -/
theorem or_ent {f l : Nat} {w : Bool} (h : f < 256) : u64.wrap (((((f : Int) + 4096) * 4096).toNat ||| low l w : Nat) : Int) = ((ent l f w : Nat) : Int) := by
  have lt := (ent_facts (l := l) (w := w) h).2.2.2.2.2.2.2.2.2
  have a : ((f : Int) + 4096) * 4096 = (((f + 4096) * 4096 : Nat) : Int) := by omega
  have b : ∀ c, c < 4096 → (f + 4096) * 4096 ||| c = (f + 4096) * 4096 + c := fun c hc => by
    rw [Nat.mul_comm, show 4096 * (f + 4096) = 2 ^ 12 * (f + 4096) from rfl, ← Nat.two_pow_add_eq_or_of_lt hc]
  have e : (f + 4096) * 4096 ||| low l w = ent l f w := by
    rw [ent_low]
    rcases low_or l w with q | q | q <;> rw [q]
    · exact b _ (by decide)
    · exact b _ (by decide)
    · have q1 : (f + 4096) * 4096 ||| 9223372036854775911 = 2 ^ 63 * 1 ||| ((f + 4096) * 4096 ||| 103) := by
        rw [show 9223372036854775911 = 2 ^ 63 * 1 ||| 103 from rfl, ← Nat.or_assoc, Nat.or_comm _ (2 ^ 63 * 1), Nat.or_assoc]
      rw [q1, b _ (by decide), ← Nat.two_pow_add_eq_or_of_lt (i := 63) (b := (f + 4096) * 4096 + 103) (by omega) 1]
      omega
  rw [a, Int.toNat_natCast, e]; exact wrap_nat lt
theorem miss_zero {m l t va} (ht : t < 256) (e : m (t * 512 + ix va l) = 0) : miss m (l + 1) t va = l + 1 := by
  have i := ix_lt va l
  have rd : phys (fun _ => 0) m ((t + 4096) * 512 + ix va l) = 0 := by rw [show (t + 4096) * 512 + ix va l = 2097152 + (t * 512 + ix va l) by omega, phys_in (by omega), e]
  unfold miss lacking; rw [rd]; rfl
theorem miss_ent {m l t va g w} (ht : t < 256) (hg : g < 256) (e : m (t * 512 + ix va l) = ent l g w) : miss m (l + 1) t va = miss m l g va := by
  have i := ix_lt va l
  have rd : phys (fun _ => 0) m ((t + 4096) * 512 + ix va l) = ent l g w := by rw [show (t + 4096) * 512 + ix va l = 2097152 + (t * 512 + ix va l) by omega, phys_in (by omega), e]
  obtain ⟨_, a0, _, _, _, _, _, _, f, _⟩ := ent_facts (l := l) (w := w) hg
  unfold miss; rw [lacking, rd, a0, f]; rfl
theorem miss_le (m) : ∀ l t va, miss m l t va ≤ l := by
  have : ∀ (M : PMem) l t va, lacking M l t va ≤ l := fun M l => by
    induction l with
    | zero => exact fun _ _ => Nat.le_refl _
    | succ l ih => intro t va; unfold lacking; split; exact Nat.le_refl _; exact Nat.le_succ_of_le (ih _ _)
  exact fun l t va => this _ l _ va
theorem need_le (m s va) : need m s va ≤ 4 := by unfold need; split; exact miss_le _ _ _ _; exact Nat.zero_le _
set_option maxRecDepth 20000 in
theorem next_ok (p own m) (t i l : Nat) (R w h) (K : PI p own m none h) (ht : t < 256) (hi : i < 512) (o : own t = some R) (hl : R.l = l + 2) (nk : l = 2 → i ≠ 511) :
    condAt prog spec ⟨"next_table", .next p own m t i l R w⟩ 60 0 h (argL [.ptr p, .int t, .int i]) w := by
  have K0 := K
  obtain ⟨b, rfl, hb, hu, G, hm⟩ := K
  have ek : ((t : Int) * 512 + i).toNat = t * 512 + i := by omega
  have me := hm (t * 512 + i) (by omega)
  have D := G.down t R (l + 1) i ht o hl hi (fun e => nk (by omega))
  have im : ∀ n : Nat, u64.pat (n : Int) % 2 = n % 2 := fun n => by rw [pat_cast]; omega
  unfold mem at K0 ⊢
  mir_run
  all_goals try (exfalso; mir_arith; done)
  all_goals try (rw [ek] at *)
  · -- there is a table already
    rename_i odd _
    have odd : m (t * 512 + i) % 2 = 1 := by have := im (m (t * 512 + i)); omega
    rcases D with D | ⟨g, w', hg, og, D⟩
    · rw [D] at odd; cases odd
    have v : usize.wrap ((m (t * 512 + i) : Int) / 4096) = ((g + 4096 : Nat) : Int) := by
      rw [D]; show usize.wrap ((((g + 4096) * 4096 + 39) / 4096 : Nat) : Int) = _
      rw [show ((g + 4096) * 4096 + 39) / 4096 = g + 4096 by omega]; exact wrap_nat (by omega)
    rw [v]
    refine ⟨rfl, own, m, K0, Ext.refl _ _, Same.refl _ _, Grew.refl _ _ _, .inr ⟨g, w', hg, congrArg Val.int (by omega), og, D, fun va e => by subst e; rw [miss_ent ht hg D]⟩⟩
  · exfalso
    rename_i odd _
    have odd : m (t * 512 + i) % 2 = 1 := by have := im (m (t * 512 + i)); omega
    rcases D with D | ⟨g, w', hg, og, D⟩
    · rw [D] at odd; cases odd
    have v : usize.wrap ((m (t * 512 + i) : Int) / 4096) = ((g + 4096 : Nat) : Int) := by
      rw [D]; show usize.wrap ((((g + 4096) * 4096 + 39) / 4096 : Nat) : Int) = _
      rw [show ((g + 4096) * 4096 + 39) / 4096 = g + 4096 by omega]; exact wrap_nat (by omega)
    rw [v] at hc; mir_arith
  · have ev : m (t * 512 + i) = 0 := by
      have := im (m (t * 512 + i))
      rcases D with D | ⟨g, w', hg, og, D⟩
      · exact D
      · have := ent_even (l := l + 1) (w := w') hg; rw [← D] at this; omega
    mir_call (.newf p own m w) with ⟨rfl, ⟨rfl, F, b', rfl, hb', hu', G', hm'⟩ | ⟨f, lf, rfl, n, b', rfl, hb', hu', G', hm'⟩⟩ [spec]
    all_goals try unfold mem
    all_goals try mir_simp
    all_goals mir_run
    all_goals try (exfalso; mir_arith; done)
    · exact ⟨rfl, own, m, ⟨b', rfl, hb', hu', G', hm'⟩, Ext.refl _ _, Same.refl _ _, Grew.refl _ _ _, .inl ⟨rfl, F, ⟨ev, F⟩, ev⟩⟩
    · rw [at_nat, show (39 : Nat) = low (l + 1) false from rfl, or_ent (l := l + 1) (w := false) lf, upd_cast]
      have ho : own t = some ⟨R.r, l + 1 + 1, R.π, R.w⟩ := by rw [o]; exact congrArg some (role_eta rfl hl rfl)
      have ez : zeroed m f (t * 512 + i) = 0 := by rw [zeroed_of n o hi]; exact ev
      have z : ∀ k, k < 512 → zeroed m f (f * 512 + k) = 0 := fun k => zeroed_at
      refine ⟨rfl, _, _, PI.give hb' hu' (G'.link (w' := false) ht ho hi ez lf n z) ?_, Ext.give n ?_, ?_, Grew.give n lf rfl,
        .inr ⟨f, false, lf, rfl, upd_same _ _ _, upd_same _ _ _, fun va e => ?_⟩⟩
      rotate_right 1
      · subst e
        have ft : f ≠ t := fun e => by rw [e, o] at n; cases n
        have := ix_lt va l
        rw [used_give n, if_pos lf, miss_zero ht ev, miss_zero lf (by rw [upd_ne _ _ (by omega)]; exact z _ this)]
        omega
      · intro k hk; unfold upd; split
        · exact (ent_facts lf).2.2.2.2.2.2.2.2.2
        · exact hm' k hk
      · intro g Q j hg oq q0 hj
        rw [upd_ne _ _ (fun q => by obtain ⟨rfl, rfl⟩ : g = t ∧ j = i := by omega
                                    rw [o] at oq; cases oq
                                    rcases q0 with q0 | ⟨q0, q1⟩
                                    · omega
                                    · exact nk (by omega) q1)]
        exact zeroed_of n oq hj
      · rintro X r va ⟨hr, wr, or'⟩ hk
        rw [G'.walk_link ht ho hi ez lf n z X va 4 r r 0 wr hr or' (fun _ => hk), if_neg (fun q => by cases q.1)]
        exact Same.zeroed G n X r va ⟨hr, wr, or'⟩ hk
theorem Ext.trans {own m own1 m1 own2 m2} (a : Ext own m own1 m1) (b : Ext own1 m1 own2 m2) : Ext own m own2 m2 :=
  ⟨fun g R hg o => b.keep g R hg (a.keep g R hg o), fun g R i hg o l hi => (b.page g R i hg (a.keep g R hg o) l hi).trans (a.page g R i hg o l hi),
    fun g R hg o l => (b.high g R hg (a.keep g R hg o) l).trans (a.high g R hg o l)⟩
theorem Ext.space {own m own1 m1 r} (a : Ext own m own1 m1) (S : Space own r) : Space own1 r := ⟨S.1, S.2.elim fun w o => ⟨w, a.keep r _ S.1 o⟩⟩
theorem Same.trans {own m own1 m1 m2} (a : Ext own m own1 m1) (s : Same own m m1) (t : Same own1 m1 m2) : Same own m m2 :=
  fun X r va S k => (t X r va (a.space S) k).trans (s X r va S k)
/-- the walk for `va` passes through the table whose role is to be there -/
theorem Good.path {own m} (G : Good own m) (X va) : ∀ k t r l π w, t < 256 → own t = some ⟨r, l, π, w⟩ → l + k = 4 → π = va / 2 ^ (12 + 9 * l) →
    (walk (phys X m) 4 (r + 4096) va = none ↔ walk (phys X m) l (t + 4096) va = none)
  | 0, t, r, l, π, w, ht, o, e, _ => by
    obtain rfl : l = 4 := by omega
    obtain rfl : r = t := ((G.top t _ ht o).2 rfl).1
    exact Iff.rfl
  | k + 1, t, r, l, π, w, ht, o, e, q => by
    obtain ⟨a, wa, ha, oa, ea⟩ := G.up t _ ht o (by dsimp only; omega)
    dsimp only at oa ea
    have p := G.path X va k a r (l + 1) (π / 512) wa ha oa (by omega) (by
      rw [q, Nat.div_div_eq_div_mul, show 12 + 9 * (l + 1) = 12 + 9 * l + 9 by omega, Nat.pow_add 2 (12 + 9 * l) 9])
    have hi := ix_lt va l
    have en : phys X m ((a + 4096) * 512 + ix va l) = ent l t w := by
      rw [show (a + 4096) * 512 + ix va l = 2097152 + (a * 512 + ix va l) by omega, phys_in (by omega), ← ea]
      unfold ix; rw [← q]
    rw [p, walk_ent ht en]; simp
/-- an empty entry: the address is not mapped -/
theorem Good.unmapped {own m} (G : Good own m) (X va) {t r l π w i} (ht : t < 256) (o : own t = some ⟨r, l + 1, π, w⟩) (hl : l ≤ 3)
    (q : π = va / 2 ^ (12 + 9 * (l + 1))) (hi : i = va / 2 ^ (12 + 9 * l) % 512) (e : m (t * 512 + i) = 0) : walk (phys X m) 4 (r + 4096) va = none := by
  refine (G.path X va (3 - l) t r (l + 1) π w ht o (by omega) q).2 ?_
  have en : m (t * 512 + ix va l) = 0 := by unfold ix; rw [← hi]; exact e
  rcases walk_step (X := X) ht (.inl en) with ⟨h, _⟩ | ⟨g, w, h1, h2, _⟩
  · exact h
  · rw [en] at h2; exact absurd h2.symm (ent_facts h1).1
theorem a511 (n : Nat) : n &&& 511 = n % 512 := Nat.and_two_pow_sub_one_eq_mod n 9
/-- the last step of `map`: a cleared frame `f` is entered in the table `c` -/
theorem map_done {own own3 : Nat → Option Role} {m m3 : Nat → Nat} {s va c π i f : Nat} {wr wc : Bool} (S : Space own s) (E : Ext own m own3 m3) (Q : Grew 3 s own own3) (SS : Same own m m3)
    (G : Good own3 m3) (lc : c < 256) (oc : own3 c = some ⟨s, 1, π, wc⟩) (hi : i < 512) (q : π * 512 + i = va / 4096) (hv : va < 2 ^ 47)
    (ev : m3 (c * 512 + i) = 0) (cn : used own3 256 + 1 = used own 256 + need m s va) (lf : f < 256) (n : own3 f = none) (un : ∀ X, walk (phys X m) 4 (s + 4096) va = none) :
    Good (give own3 f ⟨s, 0, π * 512 + i, wr⟩) (upd (zeroed m3 f) (c * 512 + i) (ent 0 f wr)) ∧
    Mapped own m s va wr 0 (give own3 f ⟨s, 0, π * 512 + i, wr⟩) (upd (zeroed m3 f) (c * 512 + i) (ent 0 f wr)) := by
  have G' := G.clear n
  have ez : zeroed m3 f (c * 512 + i) = 0 := by rw [zeroed_of n oc hi]; exact ev
  have z : ∀ k, k < 512 → zeroed m3 f (f * 512 + k) = 0 := fun k => zeroed_at
  have fc : f ≠ c := fun e => by rw [e, oc] at n; cases n
  refine ⟨G'.link lc oc hi ez lf n z, E.trans (Ext.give n fun g Q j hg oq q0 hj => ?_), ⟨Q.trans (Grew.give n lf rfl) (by decide), (used_give n 256).trans (by rw [if_pos lf]; exact cn)⟩, .inr (.inr (.inr ⟨rfl, hv, un, f, lf, ?_, ?_, fun j hj => ?_, fun X s' va' S' nk => ?_⟩))⟩
  · rw [upd_ne _ _ (fun q => by obtain rfl : g = c := by omega
                                rw [oc] at oq; cases oq; rcases q0 with q0 | ⟨q0, _⟩ <;> cases q0)]
    exact zeroed_of n oq hj
  · cases h : own f with
    | none => rfl
    | some Q => rw [E.keep f Q lf h] at n; cases n
  · rw [← q]; exact upd_same _ _ _
  · rw [upd_ne _ _ (by omega)]; exact z j hj
  · obtain ⟨hs', w', o'⟩ := E.space S'
    rw [G'.walk_link lc oc hi ez lf n z X va' 4 s' s' 0 w' hs' o' (fun _ => nk), q]
    have e1 : (0 * 512 ^ 4 + va' / 4096 % 512 ^ 4 = va / 4096) = (va' / 4096 % 2 ^ 36 = va / 4096) := by
      rw [Nat.zero_mul, Nat.zero_add]
    simp only [e1, true_and]
    by_cases k : s' = s ∧ va' / 4096 % 2 ^ 36 = va / 4096
    · rw [if_pos k, if_pos k]; rfl
    · rw [if_neg k, if_neg k, Same.zeroed G n X s' va' ⟨hs', w', o'⟩ nk]; exact SS X s' va' S' nk
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
theorem map_ok (p own m) (s va : Nat) (wr w h) (K : PI p own m none h) (S : Space own s) (hv : usize.In va) :
    condAt prog spec ⟨"map", .map p own m s va wr w⟩ 60 0 h (argL [.ptr p, .int s, .int va, .bool wr]) w := by
  have S0 := S
  obtain ⟨hs, w0, o⟩ := S
  have im : ∀ n : Nat, u64.pat (n : Int) % 2 = n % 2 := fun n => by rw [pat_cast]; omega
  have x3 := a511 (va / 1073741824)
  have x2 := a511 (va / 2097152)
  have x1 := a511 (va / 4096)
  mir_run
  all_goals try (exfalso; mir_arith; done)
  rotate_left
  · exact ⟨rfl, 1, own, m, rfl, K, Ext.refl _ _, ⟨Grew.refl _ _ _, by unfold need; rw [if_neg (by omega)]; rfl⟩, .inl ⟨rfl, by omega, Same.refl _ _⟩⟩
  have nk : ix va 3 ≠ 511 := low_ix (by omega)
  have nd : need m s va = miss m 4 s va := if_pos (by omega)
  have i3 : ix va 3 = va / 549755813888 := by unfold ix; rw [show 2 ^ (12 + 9 * 3) = 549755813888 from rfl]; omega
  have i2 : ix va 2 = va / 1073741824 &&& 511 := x3.symm
  have i1 : ix va 1 = va / 2097152 &&& 511 := x2.symm
  have i0 : ix va 0 = va / 4096 &&& 511 := x1.symm
  mir_call (Aux.next p own m s (va / 549755813888) 2 ⟨s, 4, 0, w0⟩ w) with ⟨rfl, own1, m1, K1, E1, S1, Q1, ⟨rfl, F, ⟨u, F0⟩, u'⟩ | ⟨a, wa, la, rfl, oa, da, C1⟩⟩ [spec]
  · exact ⟨rfl, 3, own1, m1, rfl, K1, E1, ⟨Q1.trans (Grew.refl 3 _ _) (by decide), by
      show 256 < _; rw [nd, F0.used 256 (Nat.le_refl _), miss_zero hs (by rw [i3]; exact u)]; omega⟩, .inr (.inr (.inl ⟨rfl, by omega, F, fun X => K.good.unmapped X va (l := 3) hs o (by omega) (by omega) (by omega) u, S1⟩))⟩
  all_goals try (exfalso; mir_arith; done)
  have C1 := C1 va i3
  mir_call (Aux.next p own1 m1 a (va / 1073741824 &&& 511) 1 ⟨s, 3, 0 * 512 + va / 549755813888, wa⟩ w') with ⟨rfl, own2, m2, K2, E2, S2, Q2, ⟨rfl, F, ⟨u, F0⟩, u'⟩ | ⟨b, wb, lb, rfl, ob, db, C2⟩⟩ [spec]
  · exact ⟨rfl, 3, own2, m2, rfl, K2, E1.trans E2, ⟨(Q1.trans Q2 (Nat.le_refl _)).trans (Grew.refl 2 _ _) (by decide), by
      show 256 < _; rw [nd, ← C1, F0.used 256 (Nat.le_refl _), miss_zero la (by rw [i2]; exact u)]; omega⟩, .inr (.inr (.inl ⟨rfl, by omega, F, fun X => by
      rw [← S1 X s va S0 nk]; exact K1.good.unmapped X va (l := 2) la oa (by omega) (by omega) (by omega) u, S1.trans E1 S2⟩))⟩
  all_goals try (exfalso; mir_arith; done)
  have C2 := (C2 va i2).trans C1
  mir_call (Aux.next p own2 m2 b (va / 2097152 &&& 511) 0 ⟨s, 2, (0 * 512 + va / 549755813888) * 512 + (va / 1073741824 &&& 511), wb⟩ w') with ⟨rfl, own3, m3, K3, E3, S3, Q3, ⟨rfl, F, ⟨u, F0⟩, u'⟩ | ⟨c, wc, lc, rfl, oc, dc, C3⟩⟩ [spec]
  · exact ⟨rfl, 3, own3, m3, rfl, K3, (E1.trans E2).trans E3, ⟨((Q1.trans Q2 (Nat.le_refl _)).trans Q3 (Nat.le_refl _)).trans (Grew.refl 1 _ _) (by decide), by
      show 256 < _; rw [nd, ← C2, F0.used 256 (Nat.le_refl _), miss_zero lb (by rw [i1]; exact u)]; omega⟩, .inr (.inr (.inl ⟨rfl, by omega, F, fun X => by
      rw [← S1.trans E1 S2 X s va S0 nk]; exact K2.good.unmapped X va (l := 1) lb ob (by omega) (by omega) (by omega) u, (S1.trans E1 S2).trans (E1.trans E2) S3⟩))⟩
  all_goals try (exfalso; mir_arith; done)
  have C := (C3 va i1).trans C2
  rw [← nd] at C
  have E := (E1.trans E2).trans E3
  have Q := (Q1.trans Q2 (Nat.le_refl _)).trans Q3 (Nat.le_refl _)
  have SS := (S1.trans E1 S2).trans (E1.trans E2) S3
  clear E1 E2 E3 S1 S2 S3 Q1 Q2 Q3 da db dc K1 K2 C1 C2 C3
  have K0 := K3
  obtain ⟨b3, rfl, hb, hu, G, hm⟩ := K3
  unfold mem at K0 ⊢
  mir_simp
  mir_run
  all_goals try rw [show ((c : Int) * 512 + ((va / 4096 &&& 511 : Nat) : Int)).toNat = c * 512 + (va / 4096 &&& 511) by omega] at hc
  · -- mapped already
    have odd : m3 (c * 512 + (va / 4096 &&& 511)) % 2 = 1 := by have := im (m3 (c * 512 + (va / 4096 &&& 511))); omega
    rcases G.down c _ 0 (va / 4096 &&& 511) lc oc rfl (by omega) (fun h => by cases h) with D | ⟨g, w', hg, og, D⟩
    · rw [D] at odd; cases odd
    rw [← i0] at D
    refine ⟨rfl, 2, own3, m3, rfl, K0, E, ⟨Q.trans (Grew.refl 1 _ _) (by decide), ?_⟩, .inr (.inl ⟨rfl, by omega, fun X => ?_, SS⟩)⟩
    · show used own3 256 = _; rw [← C, miss_ent lc hg D]; exact (Nat.add_zero _).symm
    · rw [← SS X s va S0 nk, Ne, G.path X va 3 c s 1 _ wc lc oc rfl (by omega)]
      have en : phys X m3 ((c + 4096) * 512 + ix va 0) = ent 0 g w' := by
        have := ix_lt va 0
        rw [show (c + 4096) * 512 + ix va 0 = 2097152 + (c * 512 + ix va 0) by omega, phys_in (by omega), ← D]
      rw [walk_ent hg en]; simp [walk]
  · have ev : m3 (c * 512 + (va / 4096 &&& 511)) = 0 := by
      have := im (m3 (c * 512 + (va / 4096 &&& 511)))
      rcases G.down c _ 0 (va / 4096 &&& 511) lc oc rfl (by omega) (fun h => by cases h) with D | ⟨g, w', hg, og, D⟩
      · exact D
      · have := ent_even (l := 0) (w := w') hg; rw [← D] at this; omega
    rw [miss_zero lc (l := 0) (by rw [i0]; exact ev)] at C
    have none3 : ∀ X, walk (phys X m) 4 (s + 4096) va = none := fun X => by
      rw [← SS X s va S0 nk]; exact G.unmapped X va (l := 0) lc oc (by omega) (by omega) (by omega) ev
    mir_call (Aux.newf p own3 m3 w') with ⟨rfl, ⟨rfl, F, b', rfl, hb', hu', G', hm'⟩ | ⟨f, lf, rfl, n, b', rfl, hb', hu', G', hm'⟩⟩ [spec]
    · exact ⟨rfl, 3, own3, m3, rfl, ⟨b', rfl, hb', hu', G', hm'⟩, E, ⟨Q.trans (Grew.refl 1 _ _) (by decide), by
        show 256 < _; rw [← C, F.used 256 (Nat.le_refl _)]; omega⟩, .inr (.inr (.inl ⟨rfl, by omega, F, none3, SS⟩))⟩
    unfold mem
    try mir_simp
    mir_run
    all_goals try (exfalso; mir_arith; done)
    all_goals rw [show ((c : Int) * 512 + ((va / 4096 &&& 511 : Nat) : Int)).toNat = c * 512 + (va / 4096 &&& 511) by omega]
    all_goals
      (have fin := map_done (wr := wr) S0 E Q SS G lc oc (i := va / 4096 &&& 511) (by omega) (by omega) (by omega) ev C lf n none3)
    · rename_i hw
      subst hw
      rw [show (9223372036854775911 : Nat) = low 0 true from rfl, or_ent (l := 0) (w := true) lf]
      unfold mem; mir_simp; mir_run; rw [upd_cast]
      exact ⟨rfl, 0, _, _, rfl, PI.give hb' hu' fin.1 (upd_lt hm' (ent_facts lf).2.2.2.2.2.2.2.2.2), fin.2⟩
    · rename_i hw
      obtain rfl : wr = false := by simpa using hw
      rw [show (101 : Nat) = low 0 false from rfl, or_ent (l := 0) (w := false) lf]
      unfold mem; mir_simp; mir_run; rw [upd_cast]
      exact ⟨rfl, 0, _, _, rfl, PI.give hb' hu' fin.1 (upd_lt hm' (ent_facts lf).2.2.2.2.2.2.2.2.2), fin.2⟩

/-- following more blocks doesn't hurt -/
theorem cond_up {M : MIR.Calls.Module} {S : ASpec} {x : Σ f, S.G f} : ∀ k n l h s w, condAt M S x n l h s w → condAt M S x (n + k) l h s w
  | 0, _, _, _, _, _, H => H
  | k + 1, n, l, h, s, w, H => (cond_mono (n + k) l h s w).1 (cond_up k n l h s w H)
theorem body_up {M : MIR.Calls.Module} {S : ASpec} {x : Σ f, S.G f} : ∀ k n l h s w, body M S x n l h s w → body M S x (n + k) l h s w
  | 0, _, _, _, _, _, H => H
  | k + 1, n, l, h, s, w, H => (cond_mono (n + k) l h s w).2 (body_up k n l h s w H)
theorem lib_cut {f : String} {y : Frames.Aux} {l I h s w} (c : Frames.spec.cut ⟨f, y⟩ l = some I) (H : I h s w) : f = "alloc" := by
  cases y with
  | alloc p F w0 =>
    dsimp only [Frames.spec] at c; split at c
    · cases c; exact H.1
    · cases c
  | _ => cases c
theorem prog_ok : AVC prog spec 60 where
  entry := by
    rintro ⟨f, x⟩ fn vs h w lk len pre
    cases x with
    | lib y =>
      -- the allocator was verified in `Frames.lean`, in another module
      obtain ⟨rfl, pre⟩ := pre
      have := Frames.prog_ok.entry ⟨"alloc", y⟩ _ vs h w rfl (by cases lk; exact len) pre
      rw [(condAt_leaf (M := prog) (M' := Frames.prog) (S := spec) (S' := Frames.spec) (γ := Aux.lib y) (γ' := y) (f := "alloc") rfl rfl rfl rfl rfl rfl 60 0).1]
      exact cond_up 10 50 _ _ _ _ this
    | clear p m f w0 => obtain ⟨rfl, rfl, l, rfl, rfl⟩ := pre; exact clear_ok _ _ _ _ l
    | newf p own m w0 => obtain ⟨rfl, rfl, K, rfl⟩ := pre; exact newf_ok _ _ _ _ _ K
    | space p own m w0 => obtain ⟨rfl, rfl, K, rfl⟩ := pre; exact space_ok _ _ _ _ _ K
    | next p own m t i l R w0 => obtain ⟨rfl, rfl, K, rfl, a, b, c, d, e⟩ := pre; exact next_ok _ _ _ _ _ _ _ _ _ K a b c d e
    | map p own m s va wr w0 => obtain ⟨rfl, rfl, K, rfl, S, hv⟩ := pre; exact map_ok _ _ _ _ _ _ _ _ K S hv
  loops := by
    rintro ⟨f, x⟩ l I h s w c H
    cases x with
    | lib y =>
      have cf : f = "alloc" := lib_cut c H
      subst cf
      rw [(condAt_leaf (M := prog) (M' := Frames.prog) (S := spec) (S' := Frames.spec) (γ := Aux.lib y) (γ' := y) (f := "alloc") rfl rfl rfl rfl rfl rfl 60 l).2]
      exact body_up 10 50 _ _ _ _ (Frames.prog_ok.loops ⟨"alloc", y⟩ l I h s w c H)
    | clear p m f0 w0 =>
      match l, c with
      | 0, c => cases c
      | 1, c => cases c; obtain ⟨rfl, i, k, hi, hf, rfl, rfl⟩ := H; exact clear_loop _ _ _ _ _ _ hf hi k
      | _ + 2, c => cases c
    | _ => cases c

/-! ## Part 7. What this says about executions, and about the processor -/
/-- **The machine's memory** while the kernel's data, at address `p` of the Core MIR memory `h`, are its
    frames 4096 to 4351; everything else contains `X`. -/
def machine (X : PMem) (p : Nat) (h : Heap Val) : PMem := fun k =>
  if 2097152 ≤ k ∧ k < 2097152 + 131072 then match h (.ptr (p + 4 + (k - 2097152))) with | some (.int n) => n.toNat | _ => 0 else X k
theorem PI.machine {p own m x h1 H0 h} (K : PI p own m x h1) (j : Join h1 H0 h) (X : PMem) : machine X p h = phys X m := by
  obtain ⟨b, rfl, _⟩ := K
  funext k; unfold Paging.machine phys; split
  · have e : mem p b m (.ptr (p + 4 + (k - 2097152))) = some (.int (m (k - 2097152))) := by
      rw [mem_split]; exact arr_get (by omega)
    rw [(j.left (by rw [e]; nofun)).2, e]; rfl
  · rfl
/-- memory full of zeros is the kernel's memory before anything is allocated -/
theorem PI.zero (p : Nat) : PI p (fun _ => none) (fun _ => 0) none (arr p 4 (fun _ => 0) (arr (p + 4) 131072 (fun _ => 0) hempty)) :=
  ⟨fun _ => 0, rfl, fun _ _ => (by decide : 0 < 2 ^ 64), fun f _ => by simp [Frames.bit],
    ⟨nofun, nofun, nofun, nofun, nofun⟩, fun _ _ => (by decide : 0 < 2 ^ 64)⟩
/-- **`new_space`** never does anything undefined and never panics.  It returns the frame of a new top
    table, with which every access of a program faults, and the kernel finds itself (`Good.kern`); for the other address
    spaces nothing changes. -/
theorem new_space_correct {p own m h1 H0 h} (K : PI p own m none h1) (j : Join h1 H0 h) {w cfg}
    (H : Runs prog (enter prog "new_space" (some 0) h (argL [.ptr p]) []) w cfg) :
    cfg ≠ .ub ∧ cfg ≠ .panic ∧ ∀ h' s', cfg = .done h' s' → ∃ h1', Join h1' H0 h' ∧
      (s' 0 = .int 256 ∧ Full own ∧ PI p own m none h1' ∨
       ∃ f : Nat, f < 256 ∧ s' 0 = .int f ∧ own f = none ∧ ∃ own' m', PI p own' m' none h1' ∧ Space own' f ∧ Ext own m own' m' ∧ Same own m m' ∧
          ∀ X va a, user (phys X m') (f + 4096) va a = none) := by
  have ⟨u, k, g⟩ := auto_sound prog_ok ⟨"new_space", .space p own m []⟩ rfl rfl ⟨rfl, rfl, K, rfl⟩ j H
  refine ⟨u, k, fun h' s' e => ?_⟩
  obtain ⟨m, j, _, q⟩ := g h' s' e
  exact ⟨m, j, q.imp id fun ⟨f, a, b, c, own', m', d, e, x, y, _, z⟩ => ⟨f, a, b, c, own', m', d, e, x, y, z⟩⟩
/-- **`map`** never does anything undefined and never panics, whatever address it is given.  `Mapped` says
    what it answers and what changes for the processor: at most the page it was asked for. -/
theorem map_correct {p own m s va wr h1 H0 h} (K : PI p own m none h1) (S : Space own s) (j : Join h1 H0 h) (hv : usize.In (va : Nat)) {w cfg}
    (H : Runs prog (enter prog "map" (some 0) h (argL [.ptr p, .int s, .int va, .bool wr]) []) w cfg) :
    cfg ≠ .ub ∧ cfg ≠ .panic ∧ ∀ h' s', cfg = .done h' s' → ∃ h1', Join h1' H0 h' ∧
      ∃ (a : Int) (own' : Nat → Option Role) (m' : Nat → Nat), s' 0 = .int a ∧ PI p own' m' none h1' ∧ Mapped own m s va wr a own' m' := by
  have ⟨u, k, g⟩ := auto_sound prog_ok ⟨"map", .map p own m s va wr []⟩ rfl rfl ⟨rfl, rfl, K, rfl, S, hv⟩ j H
  refine ⟨u, k, fun h' s' e => ?_⟩
  obtain ⟨m, j, _, q⟩ := g h' s' e
  exact ⟨m, j, q⟩
/-! ### What a page costs -/
/-- the count in terms of the processor: what is outside of the kernel's frames plays no role -/
theorem Good.miss_eq {own m} (G : Good own m) (X va) : ∀ l t r π w, t < 256 → own t = some ⟨r, l, π, w⟩ → (l = 4 → ix va 3 ≠ 511) → lacking (phys X m) l (t + 4096) va = miss m l t va
  | 0, _, _, _, _, _, _, _ => rfl
  | l + 1, t, r, π, w, ht, o, nk => by
    have i := ix_lt va l
    have l4 := (G.top t _ ht o).1
    have rd : phys X m ((t + 4096) * 512 + ix va l) = m (t * 512 + ix va l) := by rw [show (t + 4096) * 512 + ix va l = 2097152 + (t * 512 + ix va l) by omega, phys_in (by omega)]
    rcases G.down t _ l _ ht o rfl i (fun e => by subst e; exact nk rfl) with e | ⟨g, w', hg, og, e⟩
    · rw [miss_zero ht e]; unfold lacking; rw [rd, e]; rfl
    · obtain ⟨_, a0, _, _, _, _, _, _, f, _⟩ := ent_facts (l := l) (w := w') hg
      rw [miss_ent ht hg e, ← G.miss_eq X va l g r _ w' hg og (fun h => by dsimp only at l4; omega), lacking, rd, e, a0, f]; rfl
/-- **`need` counts what the processor doesn't find** -/
theorem Good.need_eq {own m s va} (G : Good own m) (S : Space own s) (X) (hv : va < 2 ^ 47) : need m s va = lacking (phys X m) 4 (s + 4096) va := by
  obtain ⟨hs, w, o⟩ := S
  unfold need; rw [if_pos hv]; exact (G.miss_eq X va 4 s s 0 w hs o fun _ => low_ix hv).symm
/-- the walk passes every table that is there: nothing is missing exactly if the address is mapped -/
theorem Good.miss_walk {own m} (G : Good own m) (X va) : ∀ l t r π w, t < 256 → own t = some ⟨r, l, π, w⟩ → (l = 4 → ix va 3 ≠ 511) → (miss m l t va = 0 ↔ walk (phys X m) l (t + 4096) va ≠ none)
  | 0, _, _, _, _, _, _, _ => ⟨fun _ => nofun, fun _ => rfl⟩
  | l + 1, t, r, π, w, ht, o, nk => by
    have i := ix_lt va l
    have l4 := (G.top t _ ht o).1
    rcases G.down t _ l _ ht o rfl i (fun e => by subst e; exact nk rfl) with e | ⟨g, w', hg, og, e⟩
    · rw [miss_zero ht e, walk_empty ht e]; exact ⟨nofun, fun h => absurd rfl h⟩
    · have en : phys X m ((t + 4096) * 512 + ix va l) = ent l g w' := by rw [show (t + 4096) * 512 + ix va l = 2097152 + (t * 512 + ix va l) by omega, phys_in (by omega), e]
      rw [miss_ent ht hg e, G.miss_walk X va l g r _ w' hg og (fun h => by dsimp only at l4; omega), walk_ent hg en]; simp
/-- a page that is there costs nothing, and one that isn't costs something -/
theorem Good.need_zero {own m s va} (G : Good own m) (S : Space own s) (X) (hv : va < 2 ^ 47) : need m s va = 0 ↔ walk (phys X m) 4 (s + 4096) va ≠ none := by
  obtain ⟨hs, w, o⟩ := S
  unfold need; rw [if_pos hv]; exact G.miss_walk X va 4 s s 0 w hs o fun _ => low_ix hv
/-- going down one table, if it is there -/
theorem Good.miss_role {own m t a r l π w wa i va} (G : Good own m) (ht : t < 256) (o : own t = some ⟨r, l + 1, π, w⟩) (ha : a < 256) (oa : own a = some ⟨r, l, π * 512 + i, wa⟩)
    (e : ix va l = i) : miss m (l + 1) t va = miss m l a va := by
  have l4 := (G.top t _ ht o).1
  have := ix_lt va l
  obtain ⟨t', w', ht', o', en⟩ := G.up a _ ha oa (by dsimp only at l4 ⊢; omega)
  dsimp only at o' en
  rw [show (π * 512 + i) / 512 = π by omega] at o'
  rw [show (π * 512 + i) % 512 = i by omega] at en
  obtain rfl := G.inj t' t _ w ht' ht o' o
  exact miss_ent ht ha (e ▸ en)
/-- two addresses with the same tables on the way: if one is mapped, at most a page is missing for the other -/
theorem Good.miss_near {own m} (G : Good own m) (X) {va va'} (n : va / 2097152 = va' / 2097152) : ∀ l t r π w, t < 256 → own t = some ⟨r, l, π, w⟩ → (l = 4 → ix va 3 ≠ 511) →
    walk (phys X m) l (t + 4096) va ≠ none → miss m l t va' ≤ 1
  | 0, _, _, _, _, _, _, _, _ => Nat.zero_le _
  | 1, _, _, _, _, _, _, _, _ => miss_le _ _ _ _
  | l + 2, t, r, π, w, ht, o, nk, h => by
    have i := ix_lt va (l + 1)
    have l4 := (G.top t _ ht o).1
    have ie : ix va (l + 1) = ix va' (l + 1) := by
      unfold ix; rw [show 12 + 9 * (l + 1) = 21 + 9 * l by omega, Nat.pow_add, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, show 2 ^ 21 = 2097152 from rfl, n]
    rcases G.down t _ (l + 1) _ ht o rfl i (fun e => by have := nk (by omega); rwa [show l + 1 = 3 from e]) with e | ⟨g, w', hg, og, e⟩
    · exact absurd (walk_empty ht e) h
    · have en : phys X m ((t + 4096) * 512 + ix va (l + 1)) = ent (l + 1) g w' := by rw [show (t + 4096) * 512 + ix va (l + 1) = 2097152 + (t * 512 + ix va (l + 1)) by omega, phys_in (by omega), e]
      rw [walk_ent hg en] at h
      rw [miss_ent ht hg (ie ▸ e)]
      exact G.miss_near X n (l + 1) g r _ w' hg og (fun h => by dsimp only at l4; omega) (fun e => h (by rw [e]; rfl))
/-- **Pages next to each other cost one frame each**: if there is a page anywhere in the same 2 MB, only the page itself is missing. -/
theorem Good.need_near {own m s va va'} (G : Good own m) (S : Space own s) (X) (hv : va < 2 ^ 47) (n : va / 2097152 = va' / 2097152) (h : walk (phys X m) 4 (s + 4096) va ≠ none) : need m s va' ≤ 1 := by
  obtain ⟨hs, w, o⟩ := S
  unfold need; split
  · exact G.miss_near X n 4 s s 0 w hs o (fun _ => low_ix hv) h
  · exact Nat.zero_le _
/-- `map` can't fail if as many frames are free as it needs -/
theorem Mapped.enough {own m s va wr r own' m'} (Q : Mapped own m s va wr r own' m') (h : used own 256 + need m s va ≤ 256) : r ≠ 3 := by
  rintro rfl
  have : 256 < _ := Q.2.1.2
  omega
/-- **What `map` has taken**: the frames that were missing, if it has done its work, and none if there was nothing to do -/
theorem Mapped.cost {own m s va wr r own' m'} (Q : Mapped own m s va wr r own' m') (G : Good own m) (S : Space own s) (n : r ≠ 3) : used own' 256 = used own 256 + if r = 0 then need m s va else 0 := by
  have t := Q.2.1.2
  unfold Took at t; rw [if_neg n] at t; rw [t]
  rcases Q.2.2 with ⟨q, hv, _⟩ | ⟨q, hv, w, _⟩ | ⟨q, _⟩ | ⟨q, _⟩
  · subst q; unfold need; rw [if_neg (by omega)]; rfl
  · subst q; rw [(G.need_zero S (fun _ => 0) hv).2 (w _)]; rfl
  · exact absurd q n
  · rw [if_pos q]
/-- a program reads back what it wrote -/
theorem Good.read_back {own m r va pa v X} (G : Good own m) (S : Space own r) (h : user (phys X m) (r + 4096) va .write = some pa) :
    uread (uwrite (phys X m) (r + 4096) va v) (r + 4096) va = some v := by
  obtain ⟨g, w, hg, og, rfl, _, _⟩ := G.user_own S h
  have hk : va % 4096 / 8 < 512 := by omega
  have ek : ((g + 4096) * 4096 + va % 4096) / 8 = 2097152 + (g * 512 + va % 4096 / 8) := by omega
  -- the write goes to a page, not to a table, so the walk stays the same
  have e : uwrite (phys X m) (r + 4096) va v = phys X (upd m (g * 512 + va % 4096 / 8) v) := by
    unfold uwrite; rw [h]; simp only [ek]
    funext k; by_cases c : k = 2097152 + (g * 512 + va % 4096 / 8)
    · subst c; rw [if_pos rfl, phys_in (by omega), upd_same]
    · rw [if_neg c]; unfold phys; split
      · rw [upd_ne _ _ (by omega)]
      · rfl
  have rd : user (phys X (upd m (g * 512 + va % 4096 / 8) v)) (r + 4096) va .read = some ((g + 4096) * 4096 + va % 4096) := by
    rw [G.user_congr (G.page hg og hk).2 S X X]
    unfold user at h ⊢
    split at h
    · rename_i c; rw [if_pos c]
      cases q : walk (phys X m) 4 (r + 4096) va with
      | none => rw [q] at h; cases h
      | some t =>
        rw [q] at h; simp only [Option.bind_some] at h ⊢
        split at h
        · rename_i c; rw [if_pos ⟨c.1, nofun, nofun⟩]; exact h
        · cases h
    · cases h
  unfold uread; rw [e, rd]; simp only [Option.map_some, ek]; rw [phys_in (by omega), upd_same]
/-- **A page that was just mapped works**: the program reads zeros there, and if the page is writable,
    it reads back what it writes; if not, writing faults, so nothing changes. -/
theorem Mapped.usable {own m s va wr own' m'} (Q : Mapped own m s va wr 0 own' m') (G : Good own' m') (S : Space own s) (X : PMem) (v : Nat) :
    uread (phys X m') (s + 4096) va = some 0 ∧
    uread (uwrite (phys X m') (s + 4096) va v) (s + 4096) va = some (if wr then v else 0) := by
  obtain ⟨E, _, Q⟩ := Q
  rcases Q with ⟨q, _⟩ | ⟨q, _⟩ | ⟨q, _⟩ | ⟨_, hv, _, g, hg, n, og, z, W⟩
  · cases q
  · cases q
  · cases q
  have c : canon va := .inl (Nat.div_eq_of_lt hv)
  have w := W X s va S (low_ix hv)
  rw [if_pos ⟨rfl, Nat.mod_eq_of_lt (by omega)⟩] at w
  have ek : ((g + 4096) * 4096 + va % 4096) / 8 = 2097152 + (g * 512 + va % 4096 / 8) := by omega
  have us : ∀ a, user (phys X m') (s + 4096) va a = if (a = .write → wr = true) ∧ (a = .exec → wr = false) then some ((g + 4096) * 4096 + va % 4096) else none := fun a => by
    unfold user; rw [if_pos c, w]; simp [page]
  have r0 : uread (phys X m') (s + 4096) va = some 0 := by
    unfold uread; rw [us, if_pos ⟨nofun, nofun⟩]
    simp only [Option.map_some, ek]; rw [phys_in (by omega), z _ (by omega)]
  refine ⟨r0, ?_⟩
  cases wr with
  | false => unfold uwrite; rw [us, if_neg (fun h => by cases h.1 rfl)]; exact r0
  | true => exact G.read_back (E.space S) (by rw [us, if_pos ⟨fun _ => rfl, nofun⟩])
/-- **After any writes of programs in user mode** the memory is still the kernel's memory, with the same
    frames in the same roles, so the kernel can go on; and nothing outside its frames has changed. -/
theorem PI.confined {p own m h X} (K : PI p own m none h) (ws : List UW) (hw : ∀ x, x ∈ ws → Space own x.r ∧ x.v < 2 ^ 64) :
    ∃ m' h', run (phys X m) ws = phys X m' ∧ PI p own m' none h' := by
  obtain ⟨b, _, hb, hu, G, hm⟩ := K
  obtain ⟨m', e, G', l, _⟩ := G.confined (X := X) ws m hw
  exact ⟨m', mem p b m', e, b, rfl, hb, hu, G', l hm⟩
/-- **No page can be written by one program and executed by any program** (W^X, across address spaces). -/
theorem Good.wx {own m r r' va va' pa pa' X} (G : Good own m) (S : Space own r) (S' : Space own r')
    (h : user (phys X m) (r + 4096) va .write = some pa) (h' : user (phys X m) (r' + 4096) va' .exec = some pa') : pa / 4096 ≠ pa' / 4096 := by
  obtain ⟨g, w, hg, og, rfl, a, _⟩ := G.user_own S h
  obtain ⟨g', w', hg', og', rfl, _, b⟩ := G.user_own S' h'
  intro e
  obtain rfl : g = g' := by omega
  have q := Option.some.inj (og.symm.trans og')
  injection q with _ _ _ q
  rw [← q, a rfl] at b; exact absurd (b rfl) nofun
/-- **Two address spaces never share memory**, nor does one map a page twice. -/
theorem Good.disjoint {own m r r' va va' pa pa' a a' X} (G : Good own m) (S : Space own r) (S' : Space own r')
    (h : user (phys X m) (r + 4096) va a = some pa) (h' : user (phys X m) (r' + 4096) va' a' = some pa') (e : pa / 4096 = pa' / 4096) :
    r = r' ∧ va / 4096 % 2 ^ 36 = va' / 4096 % 2 ^ 36 := by
  obtain ⟨g, w, hg, og, rfl, _, _⟩ := G.user_own S h
  obtain ⟨g', w', hg', og', rfl, _, _⟩ := G.user_own S' h'
  obtain rfl : g = g' := by omega
  have q := Option.some.inj (og.symm.trans og')
  injection q with a _ b _; exact ⟨a, b⟩

/-! ## Part 8. The assumptions can be met, and isolation can fail -/
/-- two address spaces, with top tables in frames 0 and 5, that both map the page at 0 -/
def own2 (t : Nat) : Option Role := if t < 10 then some ⟨t / 5 * 5, 4 - t % 5, 0, true⟩ else none
def m2 (k : Nat) : Nat := if k % 512 = 511 ∧ (k / 512 = 0 ∨ k / 512 = 5) then kent else if k % 512 = 0 ∧ k / 512 < 10 ∧ k / 512 % 5 ≠ 4 then ent (3 - k / 512 % 5) (k / 512 + 1) true else 0
theorem good2 : Good own2 m2 where
  down t R l i ht ho hl hi nk := by
    unfold own2 at ho; split at ho <;> cases ho
    dsimp only at hl ⊢
    unfold m2; rw [show (t * 512 + i) % 512 = i by omega, show (t * 512 + i) / 512 = t by omega, if_neg (by omega)]
    by_cases c : i = 0
    · right; refine ⟨t + 1, true, by omega, ?_, ?_⟩
      · unfold own2; rw [if_pos (by omega)]; congr 2 <;> omega
      · rw [if_pos (by omega)]; congr 1; omega
    · left; rw [if_neg (by omega)]
  up g R hg ho hl := by
    unfold own2 at ho; split at ho <;> cases ho
    dsimp only at hl ⊢
    refine ⟨g - 1, true, by omega, ?_, ?_⟩
    · unfold own2; rw [if_pos (by omega)]; congr 2 <;> omega
    · unfold m2; rw [if_neg (by omega), if_pos (by omega)]; congr 1 <;> omega
  kernel t R ht ho hl := by
    unfold own2 at ho; split at ho <;> cases ho
    dsimp only at hl
    unfold m2; rw [if_pos (by omega)]
  top t R ht ho := by
    unfold own2 at ho; split at ho <;> cases ho
    exact ⟨by dsimp only; omega, fun q => ⟨by dsimp only at q ⊢; omega, rfl⟩⟩
  inj a b R w ha hb oa ob := by
    unfold own2 at oa ob; split at oa <;> cases oa
    split at ob
    · have ob := Option.some.inj ob; injection ob with e1 e2; dsimp only at e1 e2; omega
    · cases ob
example : Space own2 0 ∧ Space own2 5 := ⟨⟨by decide, true, rfl⟩, by decide, true, rfl⟩
/-- the two programs use the same address, write, and each reads what it wrote itself -/
example : let M := uwrite (uwrite (phys (fun _ => 0) m2) 4096 8 111) 4101 8 222
    uread M 4096 8 = some 111 ∧ uread M 4101 8 = some 222 ∧ uread M 4096 4096 = none ∧ user M 4096 8 .exec = none := by decide +kernel
/-- **The other way round**: if the second address space points to the same page, then the first
    program does see what the second one writes.  So `isolation` is a statement about the tables. -/
example : let m := upd m2 (8 * 512) (ent 0 4 true)
    uread (uwrite (phys (fun _ => 0) m) 4101 8 222) 4096 8 = some 222 ∧ uread (phys (fun _ => 0) m) 4096 8 = some 0 := by decide +kernel
/-- and if a program could write to a table, it could give itself any memory, such as that at address 0 -/
example : let m := upd m2 (3 * 512) (ent 0 3 true)
    let M := uwrite (phys (fun k => k + 5) m) 4096 0 103
    uread M 4096 8 = some 6 := by decide +kernel

/-- the start-up code's tables, and nothing else in the memory -/
def X2 (k : Nat) : Nat := if k = 4092 * 512 + 511 then kent else if k = 4094 * 512 + 510 then 4093 * 4096 + 35 else if k / 512 = 4093 then kpage (k % 512) else 0
theorem tab2 : KTab X2 := ⟨rfl, rfl, fun i hi => by unfold X2; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]; congr 1; omega, fun i hi n => by unfold X2; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)], fun i hi n => by unfold X2; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]⟩
theorem shut2 : NoLow X2 := rfl
/-- In both address spaces the kernel finds the word at 16 MB, which is the first one of its frames, and the programs don't.  It can't execute anything there, nor write to its code at 1 MB.  Without the entry in
    the top table the kernel doesn't find anything, so `Good.kern` is about that entry. -/
example : let M := phys X2 m2
    kern M 4096 (KV + 16777216) .write = some 16777216 ∧ kern M 4101 (KV + 16777216) .exec = none ∧ kern M 4101 (KV + 1048576) .exec = some 1048576 ∧ kern M 4101 (KV + 1048576) .write = none ∧ kern M 4092 (KV + 16777216) .read = some 16777216 ∧
    user M 4096 (KV + 16777216) .read = none ∧ kern (phys X2 (upd m2 511 0)) 4096 (KV + 16777216) .read = none := by decide +kernel

#print axioms space_only
#print axioms own_only
#print axioms prog_ok
#print axioms Good.kern
#print axioms KTab.kern
#print axioms high_none
#print axioms new_space_correct
#print axioms map_correct
#print axioms Mapped.usable
#print axioms Mapped.enough
#print axioms Mapped.cost
#print axioms Good.need_eq
#print axioms Good.need_near
#print axioms Good.read_back
#print axioms PI.machine
#print axioms PI.zero
#print axioms PI.confined
#print axioms Good.confined
#print axioms Good.isolation
#print axioms Good.disjoint
#print axioms Good.wx
#print axioms good2
end MIR.Calls.Paging
