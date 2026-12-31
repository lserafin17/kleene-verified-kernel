-- SPDX-License-Identifier: Apache-2.0
/-
  Remembered translations.  A processor doesn't walk through the page tables at every access.  It remembers translations (TLB) and parts of walks (paging-structure caches), and it may walk ahead of
  time.  So an access may follow entries that are no longer in memory.  `Entry.lean` and `UserCode.lean` leave that out: there every access uses the tables as they are.

  Here the processor may use, at each of the four levels, **any contents that the entry has had since CR3 was last written**.  That covers every translation and every part of one that it can have
  remembered since then, in any combination.  Assumed: writing CR3 makes it forget (`CR4.PCIDE = 0`, `CR4.PGE = 0`, as in testing/boot/start.s), and there is only one processor.

    Part 1  walks that read each entry at some earlier time
    Part 2  the machine of Entry.lean with such a processor; compiled code may write anything to the kernel's memory on its way
    Part 3  when old entries do no harm: nothing in the tables has changed since CR3 was written, or the tables on the way lie outside of the kernel's frames
    Part 4  the machine of Entry.lean: nothing goes wrong, and it does nothing that the machine there doesn't do
    Part 5  the same for the machine of UserCode.lean, where user mode is a function that the kernel calls
    Part 6  examples: an entry from before the last change of CR3 breaks isolation

  Main theorems: tlb_never_fails, tlb_current (whatever the processor remembers while a program runs, it translates every address for the program as the tables say), tlb_is_go and tlb_reach (so all theorems of Entry.lean
  and Trap.lean apply), tlb_unnoticed, tlb_gives_back (after the system call `release` nobody reaches the page, whatever the processor remembers); and tlb_user_never_fails, tlb_user_current, tlb_hist for UserCode.lean.
  They don't use that nothing is ever unmapped: only that programs can't change tables, and that the kernel writes CR3 on every way in and out.
-/
import UserCode
import Unmap
open FailKAT
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace X86
/-! ## Part 1. Walks that read entries at different times -/
/-- `walk`, but the entry of level `l` is read from the memory `M l` -/
def walkO (M : Nat → PMem) : Nat → Nat → Nat → Option Tr
  | 0, t, va => some ⟨t * 4096 + va % 4096, true, true, true, true⟩
  | l + 1, t, va =>
    let e := M l (t * 512 + ix va l)
    if e.testBit 0 = false then none
    else if l ≠ 0 ∧ e.testBit 7 = true then
      let size := 2 ^ (12 + 9 * l)
      if l = 3 ∨ frame e / 2 % 2 ^ (9 * l - 1) ≠ 0 then none
      else some ⟨frame e * 4096 / size * size + va % size, e.testBit 1, e.testBit 2, !e.testBit 63, e.testBit 5 && e.testBit 6⟩
    else (walkO M l (frame e) va).map fun r =>
      ⟨r.pa, e.testBit 1 && r.w, e.testBit 2 && r.u, !e.testBit 63 && r.x, e.testBit 5 && (l != 0 || e.testBit 6) && r.ad⟩
/-- `user` with such a walk -/
def userO (M : Nat → PMem) (root va : Nat) (a : Acc) : Option Nat :=
  if canon va then (walkO M 4 root va).bind fun r => if r.u ∧ (a = .write → r.w) ∧ (a = .exec → r.x) then some r.pa else none else none
/-- `kern` with such a walk -/
def kernO (M : Nat → PMem) (root va : Nat) (a : Acc) : Option Nat :=
  if canon va then (walkO M 4 root va).bind fun r => if r.u = false ∧ (a = .write → r.w) ∧ (a = .exec → r.x) then some r.pa else none else none
/-- **What a real processor lets the kernel do**, with WP, NXE, SMEP and SMAP, for both values of the flag AC: while it is set, SMAP doesn't count, so that the kernel can read and write the pages of programs.  (Execute them it can't in any case.) -/
def lets (ac : Bool) (M : Nat → PMem) (root va : Nat) (a : Acc) : Option Nat :=
  if canon va then (walkO M 4 root va).bind fun r => if (r.u = false ∨ ac = true ∧ a ≠ .exec) ∧ (a = .write → r.w) ∧ (a = .exec → r.x) then some r.pa else none else none
/-- while AC is 0, and for executing in any case, `kernO` says exactly that ... -/
theorem lets_is {ac : Bool} {M : Nat → PMem} {root va : Nat} {a : Acc} (h : ac = false ∨ a = .exec) : lets ac M root va a = kernO M root va a := by
  unfold lets kernO
  have : (ac = true ∧ a ≠ .exec) = False := eq_false fun ⟨x, y⟩ => by rcases h with h | h; rw [h] at x; cases x; exact y h
  simp only [this, or_false]
/-- ... and what `kernO` allows, the processor allows in any case, and it leads to the same place.  So `kernO` may be used for both values, to show that nothing fails -/
theorem lets_all {M : Nat → PMem} {root va : Nat} {a : Acc} {pa : Nat} (h : kernO M root va a = some pa) (ac : Bool) : lets ac M root va a = some pa := by
  unfold kernO at h; unfold lets
  split at h
  · rename_i c
    rw [if_pos c]
    cases w : walkO M 4 root va with
    | none => rw [w] at h; cases h
    | some r =>
      rw [w] at h
      have h : (if r.u = false ∧ (a = .write → r.w) ∧ (a = .exec → r.x) then some r.pa else none) = some pa := h
      split at h
      · next q => exact (if_pos ⟨.inl q.1, q.2⟩).trans h
      · cases h
  · cases h
theorem walkO_succ (M l t va) : walkO M (l + 1) t va =
    let e := M l (t * 512 + ix va l)
    if e.testBit 0 = false then none
    else if l ≠ 0 ∧ e.testBit 7 = true then
      let size := 2 ^ (12 + 9 * l)
      if l = 3 ∨ frame e / 2 % 2 ^ (9 * l - 1) ≠ 0 then none
      else some ⟨frame e * 4096 / size * size + va % size, e.testBit 1, e.testBit 2, !e.testBit 63, e.testBit 5 && e.testBit 6⟩
    else (walkO M l (frame e) va).map fun r =>
      ⟨r.pa, e.testBit 1 && r.w, e.testBit 2 && r.u, !e.testBit 63 && r.x, e.testBit 5 && (l != 0 || e.testBit 6) && r.ad⟩ := rfl
/-- **The same walk, if the entries on the way are the same.**  `P l t`: the walk may come to frame `t` as a table of level `l`. -/
theorem walkO_eq {M : Nat → PMem} {N : PMem} {va : Nat} {P : Nat → Nat → Prop}
    (h : ∀ l t, P (l + 1) t → M l (t * 512 + ix va l) = N (t * 512 + ix va l) ∧
      ((N (t * 512 + ix va l)).testBit 0 = true → ¬ (l ≠ 0 ∧ (N (t * 512 + ix va l)).testBit 7 = true) → P l (frame (N (t * 512 + ix va l))))) :
    ∀ l t, P l t → walkO M l t va = walk N l t va
  | 0, _, _ => rfl
  | l + 1, t, p => by
    obtain ⟨e, n⟩ := h l t p
    unfold walkO walk
    dsimp only
    rw [e]
    by_cases b0 : (N (t * 512 + ix va l)).testBit 0 = false
    · rw [if_pos b0, if_pos b0]
    · rw [if_neg b0, if_neg b0]
      by_cases b7 : l ≠ 0 ∧ (N (t * 512 + ix va l)).testBit 7 = true
      · rw [if_pos b7, if_pos b7]
      · rw [if_neg b7, if_neg b7, walkO_eq h l _ (n (by simpa using b0) b7)]
/-- if nothing has changed, it is the walk of Paging.lean -/
theorem walkO_const (M : PMem) (l t va) : walkO (fun _ => M) l t va = walk M l t va := walkO_eq (P := fun _ _ => True) (fun _ _ _ => ⟨rfl, fun _ _ => trivial⟩) l t trivial
theorem userO_const (M : PMem) (root va a) : userO (fun _ => M) root va a = user M root va a := by unfold userO user; rw [walkO_const]
theorem kernO_const (M : PMem) (root va a) : kernO (fun _ => M) root va a = kern M root va a := by unfold kernO kern; rw [walkO_const]
/-- the difference is real: with AC set, a page that a program can read isn't closed to the kernel -/
theorem lets_user {M : PMem} {root va : Nat} {a : Acc} {pa : Nat} (n : a ≠ .exec) (h : user M root va a = some pa) : lets true (fun _ => M) root va a = some pa := by
  unfold user at h; unfold lets
  rw [show walkO (fun _ => M) 4 root va = walk M 4 root va from walkO_const M 4 root va]
  split at h
  · rename_i c
    rw [if_pos c]
    cases w : walk M 4 root va with
    | none => rw [w] at h; cases h
    | some r =>
      rw [w] at h
      have h : (if r.u ∧ (a = .write → r.w) ∧ (a = .exec → r.x) then some r.pa else none) = some pa := h
      split at h
      · next q => exact (if_pos ⟨.inr ⟨rfl, n⟩, q.2⟩).trans h
      · cases h
  · cases h
end X86

namespace MIR.Calls.Paging.Process.Trap.Entry.Tlb
open MIR X86

/-! ## Part 2. The machine -/
/-- the physical memory in the state `s` -/
abbrev _root_.MIR.Calls.Paging.Process.Trap.Entry.Cpu.mem (p : Nat) (s : Cpu) : PMem := machine s.X p s.h
/-- the memory at different moments since CR3 was last written -/
abbrev Past := PMem → Prop
/-- a choice that the processor has: each entry as it was at one of these moments -/
def Uses (O : Past) (M : Nat → PMem) : Prop := ∀ l, O (M l)
/-- one more moment -/
def Past.and (O : Past) (N : PMem) : Past := fun M => O M ∨ M = N
/-- compiled code runs: on its way it may write anything to the kernel's structure, which contains the frames with the page tables -/
def Past.any (O : Past) (p : Nat) (X : PMem) : Past := fun M => O M ∨ ∃ h, M = machine X p h
/-- **The processor and the past** -/
structure TCpu where
  s : Cpu
  old : Past
/-- **what an instruction does to the past**: writing CR3 makes the processor forget it -/
def after (p : Nat) (s : Cpu) (O : Past) (s' : Cpu) : Instr → Past
  | .cr3 _ => fun M => M = s'.mem p
  | .call _ => O.any p s.X
  | _ => O.and (s'.mem p)
/-- wherever the kernel looks for itself, old entries lead to the same place as the tables do now -/
def Right (p : Nat) (O : Past) (s : Cpu) : Prop :=
  ∀ M, Uses O M → ∀ a, a < 2 ^ 30 → ∀ acc, kernO M (s.cr3 / 4096) (KV + a) acc = kern (s.mem p) (s.cr3 / 4096) (KV + a) acc
/-- the kernel finds itself, whatever entries the processor uses, and with the same rights as without them -/
def Finds (O : Past) (cr3 : Nat) : Prop := ∀ M, Uses O M → ∀ a, a < 2 ^ 30 → ∀ acc, kernO M (cr3 / 4096) (KV + a) acc = if kmay a acc then some a else none
/-- `v` is written to the physical address `pa`, or nothing happens if there is none -/
def store (p : Nat) (s : Cpu) (pa : Option Nat) (v : Nat) : Cpu := match pa with
  | none => s
  | some pa => if 2097152 ≤ pa / 8 ∧ pa / 8 < 2097152 + 131072 then { s with h := hset s.h (p + 4 + (pa / 8 - 2097152)) (.int v) }
      else { s with X := fun k => if k = pa / 8 then v else s.X k }
/-- **A step of the machine**, for a processor that remembers.  `none` is what must never happen: what Entry.lean says, and besides that an old entry that leads the kernel astray. -/
inductive TGo (y : Lay) (p : Nat) : TCpu → Option TCpu → Prop
  | kern {s O pc i s'} : s.mode = .kern pc → code[pc]? = some i → KStep y p s (some s') → TGo y p ⟨s, O⟩ (some ⟨s', after p s O s' i⟩)
  | fail {s O} : KStep y p s none → TGo y p ⟨s, O⟩ none
  -- in the kernel's own code
  | stale {s O pc} : s.mode = .kern pc → ¬ Right p O s → TGo y p ⟨s, O⟩ none
  -- while compiled code runs
  | astray {s O pc f} : s.mode = .kern pc → code[pc]? = some (.call f) → ¬ Finds (O.any p s.X) s.cr3 → TGo y p ⟨s, O⟩ none
  -- while a program runs, for the processor may have to enter the kernel at any moment
  | lost {s O} : s.mode = .user → ¬ Finds O s.cr3 → TGo y p ⟨s, O⟩ none
  -- a program computes, or it is interrupted
  | user {s O d s'} : UStep y p s d s' → (∀ va v, d ≠ .write va v) → TGo y p ⟨s, O⟩ (some ⟨s', O.and (s'.mem p)⟩)
  -- a program writes, where any old entries lead it
  | write {s O va v M} : s.mode = .user → v < 2 ^ 64 → Uses O M →
      TGo y p ⟨s, O⟩ (some ⟨store p s (userO M (s.cr3 / 4096) va .write) v, O.and ((store p s (userO M (s.cr3 / 4096) va .write) v).mem p)⟩)
/-- **what it can reach**, if the start-up code has written CR3 after its own tables -/
inductive TReach (y : Lay) (p : Nat) (X : PMem) (H0 : Heap Val) : TCpu → Prop
  | start {s O} : Starts y p X H0 s → O (s.mem p) → (∀ M, O M → ∃ h, M = machine X p h) → TReach y p X H0 ⟨s, O⟩
  | go {t t'} : TReach y p X H0 t → TGo y p t (some t') → TReach y p X H0 t'

/-! ## Part 3. When old entries do no harm -/
/-- **The tables on the kernel's way lie outside of the frames**, if the kernel finds itself whatever is in the frames.  So then old entries are the same as new ones. -/
theorem own_finds {X : PMem} {p cr3 : Nat} (V : ∀ h, Sees p X h cr3) {O : Past} (B : ∀ M, O M → ∃ h, M = machine X p h) : Finds O cr3 := fun M U a l acc => by
  have w0 : ∀ h, ∃ r, walk (machine X p h) 4 (cr3 / 4096) (KV + a) = some r := fun h => by
    have := V h a l .read
    unfold kern at this; split at this
    · cases e : walk (machine X p h) 4 (cr3 / 4096) (KV + a) with
      | none => rw [e] at this; cases this
      | some r => exact ⟨r, rfl⟩
    · cases this
  have := walkO_eq (M := M) (N := machine X p fun _ => none) (va := KV + a) (P := fun l t => ∀ h, ∃ r, walk (machine X p h) l t (KV + a) = some r) (fun l t P => by
    have hk : ¬ (2097152 ≤ t * 512 + ix (KV + a) l ∧ t * 512 + ix (KV + a) l < 2097152 + 131072) := fun c => by
      obtain ⟨r, e⟩ := P fun _ => none
      rw [walk_succ, machine_in c, show num (fun _ => none) _ = 0 from rfl] at e
      dsimp only at e
      rw [if_pos (by decide)] at e
      cases e
    obtain ⟨h, e⟩ := B _ (U l)
    refine ⟨by rw [e, machine_out hk, machine_out hk], fun b0 b7 h => ?_⟩
    rw [machine_out hk] at b0 b7 ⊢
    obtain ⟨r, e⟩ := P h
    rw [walk_succ, machine_out hk] at e
    dsimp only at e
    rw [if_neg (by rw [b0]; nofun), if_neg b7] at e
    cases e' : walk (machine X p h) l (frame (X (t * 512 + ix (KV + a) l))) (KV + a) with
    | none => rw [e'] at e; cases e
    | some r => exact ⟨r, rfl⟩) 4 (cr3 / 4096) w0
  have v := V (fun _ => none) a l acc
  unfold kern at v
  unfold kernO; rw [this]; exact v
/-- `m'` has the same tables as `m` -/
def SameTabs (own : Nat → Option Role) (m m' : Nat → Nat) : Prop := ∀ t R i, t < 256 → own t = some R → R.l ≠ 0 → i < 512 → m' (t * 512 + i) = m (t * 512 + i)
section
variable {own : Nat → Option Role} {m : Nat → Nat} {X : PMem} {r : Nat} {M : Nat → PMem}
/-- **If no table has changed**, old entries lead every address below the kernel's part where the tables lead it now, ... -/
theorem same_walk (G : Good own m) (S : Space own r) (U : ∀ l, ∃ m', M l = phys X m' ∧ SameTabs own m m') {va} (nk : ix va 3 ≠ 511) :
    walkO M 4 (r + 4096) va = walk (phys X m) 4 (r + 4096) va := by
  obtain ⟨hr, w, o⟩ := S
  refine walkO_eq (P := fun l f => l = 0 ∨ ∃ t R, f = t + 4096 ∧ t < 256 ∧ own t = some R ∧ R.l = l) (fun l f P => ?_) 4 _ (.inr ⟨r, _, rfl, hr, o, rfl⟩)
  rcases P with P | ⟨t, R, rfl, ht, ho, hl⟩
  · cases P
  have hi := ix_lt va l
  have rd : ∀ m, phys X m ((t + 4096) * 512 + ix va l) = m (t * 512 + ix va l) := fun m => by
    rw [show (t + 4096) * 512 + ix va l = 2097152 + (t * 512 + ix va l) by omega]; exact phys_in (by omega)
  obtain ⟨m', e, s⟩ := U l
  refine ⟨by rw [e, rd, rd, s t R _ ht ho (by omega) hi], fun b0 _ => ?_⟩
  rw [rd] at b0 ⊢
  have l4 := (G.top t _ ht ho).1
  rcases G.down t R l _ ht ho hl hi (fun e => by subst e; exact nk) with d | ⟨g, w', hg, og, d⟩
  · rw [d] at b0; cases b0
  · rw [d, (ent_facts hg).2.2.2.2.2.2.2.2.1]
    exact .inr ⟨g, _, rfl, hg, og, rfl⟩
/-- ... no program gets into the kernel's part, ... -/
theorem same_high (G : Good own m) (S : Space own r) (U : ∀ l, ∃ m', M l = phys X m' ∧ SameTabs own m m') {va a} (k : ix va 3 = 511) : userO M (r + 4096) va a = none := by
  obtain ⟨hr, w, o⟩ := S
  obtain ⟨m', e, s⟩ := U 3
  have rd : M 3 ((r + 4096) * 512 + ix va 3) = kent := by
    rw [e, k, show (r + 4096) * 512 + 511 = 2097152 + (r * 512 + 511) by omega, phys_in (by omega), s r _ 511 hr o (show 4 ≠ 0 by decide) (by decide)]
    exact G.kernel r _ hr o rfl
  unfold userO
  rw [walkO_succ, rd]
  simp only [show kent.testBit 0 = true by decide, show kent.testBit 7 = false by decide, show kent.testBit 2 = false by decide]
  split
  · cases walkO M 3 (frame kent) va <;> simp
  · rfl
/-- ... so every access of a program goes where it should ... -/
theorem same_user (G : Good own m) (S : Space own r) (U : ∀ l, ∃ m', M l = phys X m' ∧ SameTabs own m m') (va a) :
    userO M (r + 4096) va a = user (phys X m) (r + 4096) va a := by
  by_cases k : ix va 3 = 511
  · rw [same_high G S U k]
    obtain ⟨hr, w, o⟩ := S
    exact (high_none hr (G.kernel r _ hr o rfl) k).symm
  · unfold userO user; rw [same_walk G S U k]
/-- ... and the kernel finds itself. -/
theorem same_kern (T : KTab X) (G : Good own m) (S : Space own r) (U : ∀ l, ∃ m', M l = phys X m' ∧ SameTabs own m m') {a} (h : a < 2 ^ 30) (acc) :
    kernO M (r + 4096) (KV + a) acc = if kmay a acc then some a else none := by
  have K := G.kern S T h acc
  obtain ⟨hr, w, o⟩ := S
  have i3 : ix (KV + a) 3 = 511 := by unfold ix KV; rw [show 2 ^ (12 + 9 * 3) = 549755813888 from rfl]; omega
  have i2 : ix (KV + a) 2 = 510 := by unfold ix KV; rw [show 2 ^ (12 + 9 * 2) = 1073741824 from rfl]; omega
  have i1 : ix (KV + a) 1 = a / 2097152 := by unfold ix KV; rw [show 2 ^ (12 + 9 * 1) = 2097152 from rfl]; omega
  have hi : a / 2097152 < 512 := by omega
  have k := walkO_eq (M := M) (N := phys X m) (va := KV + a) (P := fun l f => l = 4 ∧ f = r + 4096 ∨ l = 3 ∧ f = 4094 ∨ l = 2 ∧ f = 4093) (fun l f P => by
    obtain ⟨m', e, s⟩ := U l
    have T1 := T.phys m
    have T2 := T.phys m'
    rcases P with ⟨el, rfl⟩ | ⟨el, rfl⟩ | ⟨el, rfl⟩
    · obtain rfl : l = 3 := by omega
      have c : ∀ m, phys X m ((r + 4096) * 512 + 511) = m (r * 512 + 511) := fun m => by
        rw [show (r + 4096) * 512 + 511 = 2097152 + (r * 512 + 511) by omega]; exact phys_in (by omega)
      have k := G.kernel r _ hr o rfl
      rw [i3, e, c, c, s r _ 511 hr o (show 4 ≠ 0 by decide) (by decide), k]
      exact ⟨rfl, fun _ _ => .inr (.inl ⟨rfl, by decide⟩)⟩
    · obtain rfl : l = 2 := by omega
      rw [i2, e, T1.l3, T2.l3]
      exact ⟨rfl, fun _ _ => .inr (.inr ⟨rfl, by decide⟩)⟩
    · obtain rfl : l = 1 := by omega
      rw [i1, e, T1.l2 _ hi, T2.l2 _ hi]
      refine ⟨rfl, fun _ n => absurd ⟨by decide, ?_⟩ n⟩
      exact kpage_large hi) 4 _ (.inl ⟨rfl, rfl⟩)
  unfold kern at K
  unfold kernO; rw [k]; exact K
end
/-- **Nothing harmful is remembered.**  `base`: the processor's past is one of this machine.  `why`: the tables on the kernel's way lie outside of the frames, and no program runs with them; or
    no table has changed since CR3 was written; or nothing at all has. -/
structure Calm (p : Nat) (X : PMem) (s : Cpu) (O : Past) : Prop where
  eq : s.X = X
  tab : KTab X
  base : ∀ M, O M → ∃ h, M = machine X p h
  why : (∀ h, Sees p X h s.cr3) ∨
    (∃ own m r, s.mem p = phys X m ∧ Good own m ∧ Space own r ∧ s.cr3 / 4096 = r + 4096 ∧ ∀ M, O M → ∃ m', M = phys X m' ∧ SameTabs own m m') ∨
    ∀ M, O M → M = s.mem p
section
variable {y : Lay} {p : Nat} {X : PMem} {H0 : Heap Val} {s s' : Cpu} {O : Past}
theorem Calm.right (C : Calm p X s O) : Right p O s := fun M U a h acc => by
  rcases C.why with V | ⟨own, m, r, e, G, S, c, t⟩ | n
  · rw [own_finds V C.base M U a h acc]
    unfold Cpu.mem; rw [C.eq]; exact (V _ a h acc).symm
  · rw [c, e, same_kern C.tab G S (fun l => t _ (U l)) h acc]; exact (G.kern S C.tab h acc).symm
  · rw [show M = fun _ => s.mem p from funext fun l => n _ (U l), kernO_const]
/-- while compiled code runs -/
theorem Calm.finds (C : Calm p X s O) (V : ∀ h, Sees p s.X h s.cr3) : Finds (O.any p s.X) s.cr3 :=
  own_finds V fun M h => h.elim (fun h => C.eq ▸ C.base M h) id
/-- a step that leaves the memory and CR3 alone -/
theorem Calm.same (C : Calm p X s O) (eX : s'.X = s.X) (em : s'.mem p = s.mem p) (ec : s'.cr3 = s.cr3) : Calm p X s' (O.and (s'.mem p)) := by
  refine ⟨eX.trans C.eq, C.tab, fun M h => h.elim (C.base M) fun e => ⟨s'.h, by rw [e]; unfold Cpu.mem; rw [eX, C.eq]⟩, ?_⟩
  rw [ec, em]
  rcases C.why with V | ⟨own, m, r, e, G, S, c, t⟩ | n
  · exact .inl V
  · exact .inr (.inl ⟨own, m, r, e, G, S, c, fun M h => h.elim (t M) fun q => ⟨m, q.trans e, fun _ _ _ _ _ _ _ => rfl⟩⟩)
  · exact .inr (.inr fun M h => h.elim (n M) id)
/-- CR3 is written -/
theorem Calm.new (C : Calm p X s O) (eX : s'.X = s.X) : Calm p X s' (fun M => M = s'.mem p) :=
  ⟨eX.trans C.eq, C.tab, fun M e => ⟨s'.h, by rw [e]; unfold Cpu.mem; rw [eX, C.eq]⟩, .inr (.inr fun _ e => e)⟩
/-- compiled code has run -/
theorem Calm.ran (C : Calm p X s O) (eX : s'.X = s.X) (V : ∀ h, Sees p s.X h s'.cr3) : Calm p X s' (O.any p s.X) :=
  ⟨eX.trans C.eq, C.tab, fun M h => h.elim (C.base M) fun ⟨h, e⟩ => ⟨h, by rw [e, C.eq]⟩, .inl (C.eq ▸ V)⟩
/-- the page tables of the program that runs, from what `Entry.lean` knows about it -/
theorem _root_.MIR.Calls.Paging.Process.Trap.Entry.Fine.tabs {m : Mach} (F : Fine p X H0 s m) (u : s.mode = .user) :
    ∃ own m r, s.mem p = phys X m ∧ Good own m ∧ Space own r ∧ s.cr3 / 4096 = r + 4096 := by
  have c := F.shows.c
  rw [if_neg (by rw [u]; nofun)] at c
  obtain ⟨S, K, I, _⟩ := F.inv
  have hk : K.cur < 16 := by have := I.ok.cur; have := mt I.halted.2 (F.user.1 u); omega
  have l := I.cur_live hk
  obtain ⟨T, G⟩ := I.sys.good
  refine ⟨S.own, S.m, S.root K.cur - 1, ?_, G, T.space _ l, ?_⟩
  · unfold Cpu.mem; rw [← F.shows.h, F.eX]; exact I.sys.machine X
  · rw [c, Nat.mul_div_cancel _ (by decide), (I.running l).2 rfl]; exact I.sys.cr3 l
/-- **When a program runs, no table has changed since CR3 was written** -/
theorem Calm.tabs {m : Mach} (C : Calm p X s O) (F : Fine p X H0 s m) (u : s.mode = .user) :
    ∃ own m r, s.mem p = phys X m ∧ Good own m ∧ Space own r ∧ s.cr3 / 4096 = r + 4096 ∧ ∀ M, O M → ∃ m', M = phys X m' ∧ SameTabs own m m' := by
  obtain ⟨own, m, r, e, G, S, c⟩ := F.tabs u
  rcases C.why with V | T | n
  · -- a program's top table is one of the frames
    exfalso
    have v := V (fun _ => none) 0 (by decide) .read
    have hr := S.1
    have z : machine X p (fun _ => none) (s.cr3 / 4096 * 512 + 511) = 0 := if_pos (by omega)
    unfold kern at v
    rw [walk_succ, show ix (KV + 0) 3 = 511 by decide, z] at v
    split at v <;> simp [kmay] at v
  · exact T
  · exact ⟨own, m, r, e, G, S, c, fun M h => ⟨m, (n M h).trans e, fun _ _ _ _ _ _ _ => rfl⟩⟩
/-- the program's accesses -/
theorem Calm.current {m : Mach} (C : Calm p X s O) (F : Fine p X H0 s m) (u : s.mode = .user) {M} (U : Uses O M) (va a) :
    userO M (s.cr3 / 4096) va a = user (s.mem p) (s.cr3 / 4096) va a := by
  obtain ⟨own, m, r, e, G, S, c, t⟩ := C.tabs F u
  rw [e, c]; exact same_user G S (fun l => t _ (U l)) va a
theorem Calm.sees {m : Mach} (C : Calm p X s O) (F : Fine p X H0 s m) (u : s.mode = .user) : Finds O s.cr3 := fun M U a h acc => by
  obtain ⟨own, m, r, e, G, S, c, t⟩ := C.tabs F u
  rw [c]; exact same_kern C.tab G S (fun l => t _ (U l)) h acc
theorem store_cpu {va v} : store p s (user (s.mem p) (s.cr3 / 4096) va .write) v = { s with X := (cpuWrite p s.mach va v).X, h := (cpuWrite p s.mach va v).h } := by
  unfold store cpuWrite Cpu.mach Cpu.mem
  dsimp only
  cases user (machine s.X p s.h) (s.cr3 / 4096) va .write with
  | none => rfl
  | some pa => dsimp only; split <;> rfl
theorem store_mem {pa v} : (store p s pa v).mem p = match pa with | some pa => fun k => if k = pa / 8 then v else s.mem p k | none => s.mem p := by
  unfold store Cpu.mem
  cases pa with
  | none => rfl
  | some pa =>
    dsimp only
    generalize pa / 8 = j
    funext k
    by_cases c : 2097152 ≤ j ∧ j < 2097152 + 131072
    · rw [if_pos c]; dsimp only
      by_cases d : k = j
      · subst d; rw [machine_in c, if_pos rfl, num_hset, if_pos rfl]
      · rw [if_neg d]
        by_cases c' : 2097152 ≤ k ∧ k < 2097152 + 131072
        · rw [machine_in c', machine_in c', num_hset, if_neg (by omega)]
        · rw [machine_out c', machine_out c']
    · rw [if_neg c]; dsimp only
      by_cases d : k = j
      · subst d; rw [machine_out c, if_pos rfl, if_pos rfl]
      · rw [if_neg d]
        by_cases c' : 2097152 ≤ k ∧ k < 2097152 + 131072
        · rw [machine_in c', machine_in c']
        · rw [machine_out c', machine_out c', if_neg d]
/-- **A program writes**: no table changes, so nothing harmful is remembered afterwards -/
theorem Calm.write {m : Mach} (C : Calm p X s O) (F : Fine p X H0 s m) (u : s.mode = .user) {v} (hv : v < 2 ^ 64) (va) :
    Calm p X (store p s (user (s.mem p) (s.cr3 / 4096) va .write) v) (O.and ((store p s (user (s.mem p) (s.cr3 / 4096) va .write) v).mem p)) := by
  obtain ⟨own, m, r, e, G, S, c, t⟩ := C.tabs F u
  obtain ⟨m', e', G', _, k⟩ := G.confined (X := X) [⟨r, va, v⟩] m fun x h => by rw [List.mem_singleton.1 h]; exact ⟨S, hv⟩
  have em : (store p s (user (s.mem p) (s.cr3 / 4096) va .write) v).mem p = phys X m' := by
    rw [store_mem, e, c, ← e']; show _ = uwrite (phys X m) (r + 4096) va v; unfold uwrite; rfl
  have ec : (store p s (user (s.mem p) (s.cr3 / 4096) va .write) v).cr3 = s.cr3 := by unfold store; split; rfl; split <;> rfl
  have eX : (store p s (user (s.mem p) (s.cr3 / 4096) va .write) v).X = X := by
    unfold store; split; exact C.eq
    split
    · exact C.eq
    · rename_i pa q n
      rw [e, c] at q
      obtain ⟨g, _, hg, _, rfl, _⟩ := G.user_own S q
      exact absurd (by omega) n
  have tt : SameTabs own m m' := fun t R i ht ho hl hi => k t R i ht ho hi (.inl hl)
  refine ⟨eX, C.tab, fun M h => h.elim (C.base M) fun q => ⟨(store p s (user (s.mem p) (s.cr3 / 4096) va .write) v).h, q.trans (by unfold Cpu.mem; rw [eX])⟩, .inr (.inl ⟨own, m', r, em, G', S, by rw [ec]; exact c, fun M h => ?_⟩)⟩
  rcases h with h | h
  · obtain ⟨m1, e1, t1⟩ := t M h
    exact ⟨m1, e1, fun t R i ht ho hl hi => (t1 t R i ht ho hl hi).trans (tt t R i ht ho hl hi).symm⟩
  · exact ⟨m', h.trans em, fun _ _ _ _ _ _ _ => rfl⟩
end

/-! ## Part 4. The machine of Entry.lean -/
/-- the kernel's code stores registers only in the part of its structure that is behind the frames -/
def tame : Instr → Bool | .st c _ => decide (131141 ≤ c) | _ => true
theorem code_tame : ∀ (pc : Nat) (i : Instr), code[pc]? = some i → tame i = true := fun pc i h =>
  List.all_eq_true.1 (by decide : code.all tame = true) i (List.mem_of_getElem? h)
/-- **What an instruction does to the page tables**: nothing, and only `cr3` changes CR3 -/
theorem exec_mem {y : Lay} {p pc s i s'} (t : tame i = true) (h : exec y p pc s i = some s') : s'.X = s.X ∧ s'.mem p = s.mem p ∧ ((∀ r, i ≠ .cr3 r) → s'.cr3 = s.cr3) := by
  have pv : ∀ {v s'}, pushv y p s v = some s' → s'.X = s.X ∧ s'.h = s.h ∧ s'.cr3 = s.cr3 := fun h => by
    unfold pushv at h; split at h <;> cases h; exact ⟨rfl, rfl, rfl⟩
  have fin : s'.X = s.X ∧ s'.h = s.h ∧ ((∀ r, i ≠ .cr3 r) → s'.cr3 = s.cr3) → s'.X = s.X ∧ s'.mem p = s.mem p ∧ ((∀ r, i ≠ .cr3 r) → s'.cr3 = s.cr3) :=
    fun ⟨a, b, c⟩ => ⟨a, by unfold Cpu.mem; rw [a, b], c⟩
  cases i with
  | push n =>
    obtain ⟨s1, e, rfl⟩ := Option.map_eq_some_iff.1 h
    have := pv e; exact fin ⟨this.1, this.2.1, fun _ => this.2.2⟩
  | pushm c =>
    obtain ⟨s1, e, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨v, _, e⟩ := Option.bind_eq_some_iff.1 e
    have := pv e; exact fin ⟨this.1, this.2.1, fun _ => this.2.2⟩
  | st c r =>
    unfold exec at h; dsimp only at h; split at h <;> cases h
    have c' : 131141 ≤ c := of_decide_eq_true t
    refine ⟨rfl, ?_, fun _ => rfl⟩
    have := machine_fr (X := s.X) (p := p) (h := s.h) (i := c - 131141) (n := s.g r)
    unfold fr at this
    rw [show 131141 + (c - 131141) = c by omega] at this
    exact this
  | ld r c => obtain ⟨v, _, rfl⟩ := Option.map_eq_some_iff.1 h; exact fin ⟨rfl, rfl, fun _ => rfl⟩
  | call => cases h
  | pop => unfold exec at h; dsimp only at h; split at h <;> cases h; exact fin ⟨rfl, rfl, fun _ => rfl⟩
  | iretq => unfold exec at h; dsimp only at h; split at h <;> cases h; exact fin ⟨rfl, rfl, fun _ => rfl⟩
  | cr3 r => unfold exec at h; dsimp only at h; split at h <;> cases h; exact fin ⟨rfl, rfl, fun n => absurd rfl (n r)⟩
  | _ => cases h; exact fin ⟨rfl, rfl, fun _ => rfl⟩
/-- the word of the kernel's structure that an instruction uses -/
def cell : Instr → Option Nat | .pushm c => some c | .st c _ => some c | .ld _ c => some c | _ => none
/-- **`Right` is about all accesses of the kernel's code**: every instruction lies where the kernel can execute, and every word on its stacks and every word of its structure that `code` or `ucode` uses where it can read and write.  `exec` and `uexec` look at
    no other addresses. -/
theorem kernel_range (y : Lay) : (∀ pc b, b < 16 → KV ≤ y.loc pc + b ∧ y.loc pc + b < KV + 2097152) ∧ (∀ a, y.on a = true → KV + 2097152 ≤ a ∧ a < KV + 2 ^ 30) ∧
    ∀ i, i ∈ code ∨ .old i ∈ UserCode.ucode → ∀ c, cell i = some c → KV + 2097152 ≤ y.kv + 8 * c ∧ y.kv + 8 * c < KV + 2 ^ 30 := by
  refine ⟨fun pc b h => ?_, fun a h => Lay.on_in h, fun i h c e => ?_⟩
  · have := y.code pc; omega
  · have k : ∀ i, i ∈ code → (match cell i with | some c => decide (c < 131159) | none => true) = true := by decide
    have k' : ∀ j, j ∈ UserCode.ucode → (match j with | .old i => (match cell i with | some c => decide (c < 131159) | none => true) | _ => true) = true := by decide
    have : (match cell i with | some c => decide (c < 131159) | none => true) = true := h.elim (k i) (k' (.old i))
    rw [e] at this
    have : c < 131159 := of_decide_eq_true this
    have := y.frames; omega
theorem _root_.MIR.Calls.Paging.Process.Trap.Entry.UStep.calm {y : Lay} {p : Nat} {X O s d s'} (C : Calm p X s O) (h : UStep y p s d s') (n : ∀ va v, d ≠ .write va v) : Calm p X s' (O.and (s'.mem p)) := by
  cases h with
  | comp => exact C.same rfl rfl rfl
  | event => exact C.same rfl rfl rfl
  | write => exact absurd rfl (n _ _)
section
variable {y : Lay} {p : Nat} {X : PMem} {H0 : Heap Val}
/-- a write by a program, wherever the processor finds the entries, is one of Entry.lean -/
theorem write_step {s O m va v M} (C : Calm p X s O) (F : Fine p X H0 s m) (u : s.mode = .user) (hv : v < 2 ^ 64) (U : Uses O M) :
    UStep y p s (.write va v) (store p s (userO M (s.cr3 / 4096) va .write) v) ∧ Calm p X (store p s (userO M (s.cr3 / 4096) va .write) v) (O.and ((store p s (userO M (s.cr3 / 4096) va .write) v).mem p)) := by
  rw [C.current F u U]
  exact ⟨by rw [store_cpu]; exact .write u hv, C.write F u hv va⟩
/-- **One step**: it is a step of Entry.lean, and nothing harmful is remembered afterwards -/
theorem step_calm {t t'} (R : Reach y p X H0 t.s) (C : Calm p X t.s t.old) (g : TGo y p t (some t')) : Go y p t.s (some t'.s) ∧ Calm p X t'.s t'.old := by
  generalize e : some t' = o at g
  cases g with
  | @kern s O pc i s' md c k =>
    cases e
    refine ⟨.kern k, ?_⟩
    dsimp only at R C ⊢
    have w : ∀ f, i = .call f → Ready y p s := fun f e => Classical.byContradiction fun n => never_fails R (.kern (.wrong md (e ▸ c) n))
    generalize eo : some s' = o at k
    cases k with
    | one m' c' b =>
      rw [md] at m'; cases m'; rw [c] at c'; cases c'
      have ⟨eX, em, ec⟩ := exec_mem (code_tame _ _ c) eo.symm
      cases i with
      | cr3 r => exact C.new eX
      | call => cases b
      | _ => exact C.same eX em (ec nofun)
    | call m' c' rd =>
      rw [md] at m'; cases m'; rw [c] at c'; cases c'; cases eo
      exact C.ran rfl rd.2.2.2.2.2
    | _ => cases eo
  | user u n => cases e; exact ⟨.user u, u.calm C n⟩
  | @write s O va v M u hv U =>
    cases e
    obtain ⟨m, F⟩ := R.fine fun l e => by rw [u] at e; cases e
    have ⟨a, b⟩ := write_step (y := y) (va := va) C F u hv U
    exact ⟨.user a, b⟩
  | _ => cases e
theorem TReach.both {t} (R : TReach y p X H0 t) : Reach y p X H0 t.s ∧ Calm p X t.s t.old := by
  induction R with
  | start B cur base => exact ⟨.start B, ⟨B.X, B.tab, base, .inl fun h => by rw [B.cr3]; exact own_sees B.tab h⟩⟩
  | go _ g ih => have ⟨a, b⟩ := step_calm ih.1 ih.2 g; exact ⟨.go ih.1 a, b⟩
/-- **Remembered translations change nothing**: what a machine with them reaches, the one of Entry.lean reaches too.  So all that is proved there holds for it. -/
theorem tlb_reach {t} (R : TReach y p X H0 t) : Reach y p X H0 t.s := R.both.1
theorem tlb_is_go {t t'} (R : TReach y p X H0 t) (g : TGo y p t (some t')) : Go y p t.s (some t'.s) := (step_calm R.both.1 R.both.2 g).1
/-- **Nothing goes wrong**: besides all that `never_fails` says, no old entry ever leads the kernel astray, neither its own code nor compiled code, whatever that writes to the page tables on its way. -/
theorem tlb_never_fails {t} (R : TReach y p X H0 t) : ¬ TGo y p t none := fun g => by
  obtain ⟨R, C⟩ := R.both
  generalize e : none = o at g
  cases g with
  | fail k => exact never_fails R (.kern k)
  | stale _ n => exact n C.right
  | astray md c n => exact n (C.finds (Classical.byContradiction (p := Ready y p _) fun n => never_fails R (.kern (.wrong md c n))).2.2.2.2.2)
  | lost u n => obtain ⟨m, F⟩ := R.fine fun l e => by rw [u] at e; cases e
                exact n (C.sees F u)
  | _ => cases e
/-- **While a program runs, whatever the processor remembers is current**: every address, for every kind of access, leads where the page tables say now. -/
theorem tlb_current {t} (R : TReach y p X H0 t) (u : t.s.mode = .user) {M} (U : Uses t.old M) (va a) :
    userO M (t.s.cr3 / 4096) va a = user (t.s.mem p) (t.s.cr3 / 4096) va a := by
  obtain ⟨R, C⟩ := R.both
  obtain ⟨m, F⟩ := R.fine fun l e => by rw [u] at e; cases e
  exact C.current F u U va a
/-- the past is never empty: the processor can always use the entries as they are -/
theorem tlb_now {t} (R : TReach y p X H0 t) : t.old (t.s.mem p) := by
  have K := R
  induction R with
  | start _ c _ => exact c
  | @go t t' R g ih =>
    generalize e : some t' = o at g
    cases g with
    | @kern s O pc i s' md c k =>
      cases e
      cases i with
      | cr3 => rfl
      | call f =>
        generalize eo : some s' = o at k
        cases k with
        | one m' c' b => rw [md] at m'; cases m'; rw [c] at c'; cases c'; cases b
        | call => cases eo; exact .inr ⟨_, rfl⟩
        | _ => cases eo
      | _ => exact .inr rfl
    | user => cases e; exact .inr rfl
    | write => cases e; exact .inr rfl
    | _ => cases e
/-- **what a program finds** at `va`, when the processor uses the entries of `M` -/
def finds (M : Nat → PMem) (now : PMem) (root va : Nat) (a : Acc) : Option Nat := (userO M root va a).map fun pa => now (pa / 8)
/-- `TOthers c t t'`: from `t` to `t'` by any number of steps, in which no program runs whose page tables are at `c` -/
inductive TOthers (y : Lay) (p c : Nat) : TCpu → TCpu → Prop
  | nil {t} : TOthers y p c t t
  | cons {t t1 t'} : TGo y p t (some t1) → (t.s.mode = .user → t.s.cr3 ≠ c) → TOthers y p c t1 t' → TOthers y p c t t'
theorem TOthers.others {c t t'} (O : TOthers y p c t t') (R : TReach y p X H0 t) : Others y p c t.s t'.s ∧ TReach y p X H0 t' := by
  induction O with
  | nil => exact ⟨.nil, R⟩
  | cons g n _ ih => have ⟨a, b⟩ := ih (R.go g); exact ⟨.cons (tlb_is_go R g) n a, b⟩
/-- **A program doesn't notice an interrupt**, as `unnoticed` in Entry.lean, on a processor that remembers: whatever entries it uses before and after, the program finds the same in memory,
    except in the window that it has opened for a message, and the same in its registers. -/
theorem tlb_unnoticed {t v t1 t'} (R : TReach y p X H0 t) (low : t.s.ip < 2 ^ 47) (i : UStep y p t.s (.event (.irq v)) t1.s) (e1 : t1.old = t.old.and (t1.s.mem p)) (O : TOthers y p t.s.cr3 t1 t')
    (u' : t'.s.mode = .user) (c' : t'.s.cr3 = t.s.cr3) : (∀ i, i < 16 → t'.s.g i = t.s.g i) ∧ t'.s.ip = t.s.ip ∧ t'.s.fl = t.s.fl ∧
    ∃ q, live p t.s.h q ∧ ∀ va a, Outside (num t.s.h (p + 131092 + q)) (num t.s.h (p + 131108 + q)) va → ∀ M M', Uses t.old M → Uses t'.old M' →
      finds M' (t'.s.mem p) (t'.s.cr3 / 4096) va a = finds M (t.s.mem p) (t.s.cr3 / 4096) va a := by
  obtain ⟨s1, o1⟩ := t1
  dsimp only at e1 i; subst e1
  have ⟨O, R'⟩ := O.others (R.go (TGo.user i nofun))
  obtain ⟨a, b, c, q, l, W⟩ := unnoticed (tlb_reach R) low i O u' c'
  refine ⟨a, b, c, q, l, fun va a o M M' U U' => ?_⟩
  have := W va a o
  unfold uread at this
  unfold finds
  rw [tlb_current R i.isUser U, tlb_current R' u' U']; exact this
/-- **A page that a program gives back is gone for its processor too**, as `gives_back` in Entry.lean, on a processor that remembers.  A program has 5 in rax and an address in rdi, and executes `int 128`;
    when it runs again for the first time, it finds 0 in rax.  Then every access to the page faults, whatever entries from the past the processor uses.  The kernel never has to forget a single
    translation: it has written CR3. -/
theorem tlb_gives_back {t t1 t'} (R : TReach y p X H0 t) (low : t.s.ip < 2 ^ 47) (nr : t.s.g 0 = 5) (i : UStep y p t.s (.event (.int 128)) t1.s) (e1 : t1.old = t.old.and (t1.s.mem p))
    (O : TOthers y p t.s.cr3 t1 t') (u' : t'.s.mode = .user) (c' : t'.s.cr3 = t.s.cr3) (ok : t'.s.g 0 = 0) :
    (∀ M, Uses t.old M → finds M (t.s.mem p) (t.s.cr3 / 4096) (t.s.g 5) .read ≠ none) ∧
    ∀ va a, va / 4096 = t.s.g 5 / 4096 → ∀ M', Uses t'.old M' → userO M' (t'.s.cr3 / 4096) va a = none := by
  obtain ⟨s1, o1⟩ := t1
  dsimp only at e1 i; subst e1
  have ⟨O, R'⟩ := O.others (R.go (TGo.user i nofun))
  obtain ⟨was, gone, _⟩ := gives_back (tlb_reach R) low nr i O u' c' ok
  refine ⟨fun M U => ?_, fun va a e M' U' => ?_⟩
  · unfold finds; rw [tlb_current R i.isUser U]; exact was
  · rw [tlb_current R' u' U']
    have := gone va a e
    unfold uread at this
    exact Option.map_eq_none_iff.1 this
end

/-! ## Part 5. The machine of UserCode.lean, where user mode is a function that the compiled kernel calls -/
section
open UserCode
/-- what an instruction does to the past -/
def afterU (p : Nat) (s : Cpu) (O : Past) (s' : Cpu) : UInstr → Past
  | .old i => after p s O s' i
  | _ => O.and (s'.mem p)
/-- **A step**, for a processor that remembers, with what is written or read in it.  Between two calls of `user` compiled code runs, and may write anything to the kernel's structure on its way. -/
inductive UGo (u : ULay) (p : Nat) : Phase → Past → List Io → Option (Phase × Past) → Prop
  | one {s0 s O pc i s'} : s.mode = .kern pc → ucode[pc]? = some i → CStep u p (.code s0 s) [] (some (.code s0 s')) → UGo u p (.code s0 s) O [] (some (.code s0 s', afterU p s O s' i))
  | ret {s0 s O pc s'} : s.mode = .kern pc → CStep u p (.code s0 s) [] (some (.back s0 s')) → UGo u p (.code s0 s) O [] (some (.back s0 s', O.and (s'.mem p)))
  | trap {s0 s O o ph'} : CStep u p (.back s0 s) o (some ph') → UGo u p (.back s0 s) O o (some (ph', O.any p s.X))
  | fail {ph O o} : CStep u p ph o none → UGo u p ph O o none
  | stale {s0 s O pc} : s.mode = .kern pc → ¬ Right p O s → UGo u p (.code s0 s) O [] none
  | astray {s0 s O} : ¬ Finds (O.any p s.X) s.cr3 → UGo u p (.back s0 s) O [] none
  | lost {s0 s O} : s.mode = .user → ¬ Finds O s.cr3 → UGo u p (.code s0 s) O [] none
  | user {s0 s O d s'} : UStep u.int p s d s' → (∀ va v, d ≠ .write va v) → UGo u p (.code s0 s) O [] (some (.code s0 s', O.and (s'.mem p)))
  | write {s0 s O va v M} : s.mode = .user → v < 2 ^ 64 → Uses O M →
      UGo u p (.code s0 s) O [] (some (.code s0 (store p s (userO M (s.cr3 / 4096) va .write) v), O.and ((store p s (userO M (s.cr3 / 4096) va .write) v).mem p)))
/-- **what it can reach** -/
inductive THist (u : ULay) (p : Nat) (X : PMem) (H0 : Heap Val) (pc : Nat) (m : Mach) : List Round → List Io → Phase → Past → Prop
  | start {s O} : Begins u p X H0 pc m s → (∀ M, O M → ∃ h, M = machine X p h) → THist u p X H0 pc m [] [] (.code s s) O
  | go {l o ph O o1 ph' O'} : THist u p X H0 pc m l o ph O → UGo u p ph O o1 (some (ph', O')) → THist u p X H0 pc m (l ++ ph.round) (o ++ o1) ph' O'
theorem ucode_tame : ∀ (pc : Nat) (i : Instr), ucode[pc]? = some (.old i) → tame i = true := fun pc i h =>
  List.all_eq_true.1 (by decide : ucode.all (fun | .old i => tame i | _ => true) = true) _ (List.mem_of_getElem? h)
theorem uexec_mem {u : ULay} {p pc s i s'} (t : ∀ j, i = .old j → tame j = true) (h : uexec u p pc s i = some s') :
    s'.X = s.X ∧ s'.mem p = s.mem p ∧ ((∀ r, i ≠ .old (.cr3 r)) → s'.cr3 = s.cr3) := by
  cases i with
  | old j => have ⟨a, b, c⟩ := exec_mem (t j rfl) h; exact ⟨a, b, fun n => c fun r e => n r (e ▸ rfl)⟩
  | pushr r =>
    obtain ⟨s1, e, rfl⟩ := Option.map_eq_some_iff.1 h
    unfold pushv at e; split at e <;> cases e; exact ⟨rfl, rfl, fun _ => rfl⟩
  | mov => cases h; exact ⟨rfl, rfl, fun _ => rfl⟩
  | _ => unfold uexec at h; dsimp only at h; split at h <;> cases h; exact ⟨rfl, rfl, fun _ => rfl⟩
/-- nothing harmful is remembered -/
def Safe (p : Nat) (X : PMem) : Phase → Past → Prop | .code _ s, O => Calm p X s O | .back _ s, O => Calm p X s O | .done _, _ => True
variable {u : ULay} {p : Nat} {X : PMem} {H0 : Heap Val} {pc : Nat} {m0 : Mach} {l : List Round} {o : List Io}
theorem hist_fine {s0 s} (H : Hist u p X H0 pc m0 l o (.code s0 s)) (md : s.mode = .user) : ∃ m, Fine p X H0 s m := by
  cases H.leads with
  | step m' => rw [md] at m'; cases m'
  | here Q => obtain ⟨_, _, _, _, m, _, F, _⟩ := Q; exact ⟨m, F⟩
theorem ustep_calm {ph O o1 ph' O'} (H : Hist u p X H0 pc m0 l o ph) (C : Safe p X ph O) (g : UGo u p ph O o1 (some (ph', O'))) : CStep u p ph o1 (some ph') ∧ Safe p X ph' O' := by
  generalize e : some (ph', O') = q at g
  cases g with
  | @one s0 s O pc i s' md c k =>
    cases e
    refine ⟨k, ?_⟩
    generalize eo : some (Phase.code s0 s') = q at k
    cases k with
    | one m' c' b =>
      rw [md] at m'; cases m'; rw [c] at c'; cases c'
      obtain ⟨s2, e2, e3⟩ := Option.map_eq_some_iff.1 eo.symm
      cases e3
      have ⟨eX, em, ec⟩ := uexec_mem (fun j e => ucode_tame _ _ (e ▸ c)) e2
      have C : Calm p X s O := C
      cases i with
      | old j =>
        cases j with
        | cr3 r => exact C.new eX
        | call => cases e2
        | _ => exact C.same eX em (ec nofun)
      | _ => exact C.same eX em (ec nofun)
    | user us => rw [us.isUser] at md; cases md
    | ret => obtain ⟨_, _, e3⟩ := Option.map_eq_some_iff.1 eo.symm; cases e3
    | _ => cases eo
  | @ret s0 s O pc s' md k =>
    cases e
    refine ⟨k, ?_⟩
    generalize eo : some (Phase.back s0 s') = q at k
    cases k with
    | one => obtain ⟨_, _, e3⟩ := Option.map_eq_some_iff.1 eo.symm; cases e3
    | ret =>
      obtain ⟨s2, e2, e3⟩ := Option.map_eq_some_iff.1 eo.symm
      cases e3
      have ⟨eX, em, ec⟩ := uexec_mem (fun j e => by cases e) e2
      exact Calm.same (show Calm p X s O from C) eX em (ec nofun)
    | _ => cases eo
  | @trap s0 s O _ _ k =>
    cases e
    refine ⟨k, ?_⟩
    have C : Calm p X s O := C
    cases k with
    | next _ _ _ _ _ C' eX => exact C.ran eX fun h => by rw [C'.cr3]; exact own_sees (C.eq ▸ C.tab) h
    | stop => trivial
  | user us n => cases e; exact ⟨.user us, us.calm C n⟩
  | @write s0 s O va v M md hv U =>
    cases e
    obtain ⟨m, F⟩ := hist_fine H md
    have ⟨a, b⟩ := write_step (y := u.int) (va := va) C F md hv U
    exact ⟨.user a, b⟩
  | _ => cases e
theorem THist.both {ph O} (H : THist u p X H0 pc m0 l o ph O) : Hist u p X H0 pc m0 l o ph ∧ Safe p X ph O := by
  induction H with
  | start B base => exact ⟨.start B, B.X, B.tab, base, .inl fun h => by rw [B.called.cr3]; exact own_sees B.tab h⟩
  | go _ g ih => have ⟨a, b⟩ := ustep_calm ih.1 ih.2 g; exact ⟨.go ih.1 a, b⟩
/-- **Remembered translations change nothing here either**: every history is one of UserCode.lean, so all that is proved there holds -/
theorem tlb_hist {ph O} (H : THist u p X H0 pc m0 l o ph O) : Hist u p X H0 pc m0 l o ph := H.both.1
/-- **Nothing goes wrong**: what `user_never_fails` says, and no old entry leads the code of `user`, the compiled kernel or the processor's way into the kernel astray -/
theorem tlb_user_never_fails {ph O o1} (H : THist u p X H0 pc m0 l o ph O) : ¬ UGo u p ph O o1 none := fun g => by
  obtain ⟨H, C⟩ := H.both
  generalize e : none = q at g
  cases g with
  | fail k => exact user_never_fails H k
  | stale _ n => exact n (Calm.right C)
  | astray n => exact n (Calm.finds C (history_back H).1.sees)
  | lost md n => obtain ⟨m, F⟩ := hist_fine H md; exact n (Calm.sees C F md)
  | _ => cases e
/-- **While a program runs, whatever the processor remembers is current** -/
theorem tlb_user_current {s0 s O} (H : THist u p X H0 pc m0 l o (.code s0 s) O) (md : s.mode = .user) {M} (U : Uses O M) (va a) :
    userO M (s.cr3 / 4096) va a = user (s.mem p) (s.cr3 / 4096) va a := by
  obtain ⟨H, C⟩ := H.both
  obtain ⟨m, F⟩ := hist_fine H md
  exact Calm.current C F md U va a
end

/-! ## Part 6. Examples -/
/-- the start is possible: with nothing remembered but the tables as they are -/
example (p : Nat) (img : Nat → Nat) (h : ∀ i, i < 8192 → img i < 2 ^ 64) : ∃ t, TReach lay0 p X2 (image p img) t :=
  have ⟨Im, h0, j⟩ := image_only (p := p) h
  ⟨⟨⟨X2, h0, fun i => if i = 7 then KV + 2162688 else 4194304, 0, 0, false, false, kcr3, fun _ => 0, .kern 68⟩, fun M => M = machine X2 p h0⟩,
    .start ⟨tab2, rfl, j, ⟨img, Im⟩, (by decide : 4194304 + 65536 ≤ 2 ^ 47), rfl, rfl, rfl, rfl⟩ rfl fun _ e => ⟨h0, e⟩⟩
/-- the two address spaces of Paging.lean, after the page at 0 was taken out of the first one, and its frame, number 4, was given to the second one, for the page at 4096 -/
def m3 : Nat → Nat := upd (upd m2 (3 * 512 + 0) 0) (8 * 512 + 1) (ent 0 4 true)
/-- these are tables as `unmap` and `map` leave them -/
theorem good3 : Good (give (Unmap.take own2 4) 4 ⟨5, 0, 0 * 512 + 1, true⟩) m3 := by
  have G := good2.unlink (t := 3) (r := 0) (l := 0) (π := 0) (w := true) (i := 0) (g := 4) (w' := true) (by decide) rfl (by decide) (by decide) rfl rfl (fun h => absurd rfl h)
  refine G.link (t := 8) (r := 5) (l := 0) (π := 0) (w := true) (by decide) rfl (by decide) rfl (by decide) rfl fun k hk => ?_
  unfold upd; rw [if_neg (by omega)]
  unfold m2; rw [if_neg (by omega), if_neg (by omega)]
/-- **Why CR3 has to be written after unmapping.**  By the tables in memory the first program finds nothing at 8.  But a processor that remembers the whole old translation, or only its last entry,
    lets it write there, into the page of the second program.  So `tlb_current` would be false if the past were kept when CR3 is written, as soon as anything is unmapped. -/
example : let old := phys (fun _ => 0) m2; let now := phys (fun _ => 0) m3
    user now 4096 8 .write = none ∧ user now 4101 4104 .write = some 16793608 ∧
    userO (fun _ => old) 4096 8 .write = some 16793608 ∧ userO (fun l => if l = 0 then old else now) 4096 8 .write = some 16793608 := by decide +kernel
/-- the kernel too would be led astray, if CR3 still named the page tables of a program while they are changed: `Finds` fails for the memory that compiled code may write on its way -/
example (p : Nat) (X : PMem) : ¬ Finds (Past.any (fun _ => False) p X) (4096 * 4096) := fun F => by
  have v := F (fun _ => machine X p fun _ => none) (fun _ => .inr ⟨_, rfl⟩) 0 (by decide) .read
  rw [kernO_const] at v
  have z : machine X p (fun _ => none) (4096 * 4096 / 4096 * 512 + 511) = 0 := if_pos (by omega)
  unfold kern at v
  rw [walk_succ, show ix (KV + 0) 3 = 511 by decide, z] at v
  split at v <;> simp [kmay] at v

#print axioms X86.lets_is
#print axioms X86.lets_all
#print axioms X86.lets_user
#print axioms walkO_const
#print axioms kernel_range
#print axioms tlb_reach
#print axioms tlb_never_fails
#print axioms tlb_current
#print axioms tlb_now
#print axioms tlb_unnoticed
#print axioms tlb_gives_back
#print axioms tlb_hist
#print axioms tlb_user_never_fails
#print axioms tlb_user_current
#print axioms good3
end MIR.Calls.Paging.Process.Trap.Entry.Tlb
