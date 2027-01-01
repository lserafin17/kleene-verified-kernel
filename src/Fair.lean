-- SPDX-License-Identifier: Apache-2.0
/-
  Programs that wait for each other get on, on the machine of `Many.lean`.

  `Many.lean` says what each step of a process is, and leaves open whose turn it is.  Whoever waits for another one needs more: that the other one has its turn, and that a message wakes whoever sleeps.  `Fair` says this about a run of that machine, in numbers:
    * a process that is awake has its turn after at most 15 turns of others (`turn`);
    * devices interrupt a process at most `K` times between two of its calls (`slow`);
    * memory: a page next to those that it has, and a new process, are given to whoever asks (`Marks.page`, `Marks.start`), within the share of 12 frames and, for the first process, beyond it;
    * what the kernel does to the two bits that it keeps for sleep (`Marks`): nobody puts another one to sleep; a message that uses the window of a process wakes it, and if it was awake, the kernel notes that, and then its next question for sleep is over at once.
  `asm/Fairness.lean` proves that the runs of the kernel in the finished file are like that, if the devices do their part.

    Part 1  such runs (`Moment`, `Change`, `Fair`)
    Part 2  a rule for proofs (`Turn`, `Fair.does`, `Fair.ranks`): if, as long as the goal hasn't been reached, there is always one process whose next call brings all nearer to it, and nobody else can undo that, then the goal is reached, and it is known after how many turns

  Main theorems: Fair.does, Fair.ranks.
-/
import Many
set_option linter.unusedVariables false
set_option autoImplicit false
namespace Many
open MIR.Calls.Paging.Process.Trap (Io)
open MIR.Calls.Paging.Process.Trap.Entry.Port (onWire)
open Solo (View)

/-! ## Part 1. Fair runs -/
/-- **All processes at one moment**, who is awake, for whom the kernel has noted that something has happened since it slept the last time, and what has gone over the wire -/
structure Moment where
  net : Net
  up : Nat → Prop
  note : Nat → Prop
  /-- how many frames of memory each process has, page tables included -/
  held : Nat → Nat
  wire : List Io
/-- what a process does in a step: nothing, since it isn't the one that runs; an instruction; a device interrupts it; or it calls the kernel -/
inductive Deed | none | op | device | call
  deriving DecidableEq
/-- what a call of the process `q`, which was `T`, does to the two bits and to the numbers of frames, and when it can't be refused -/
structure Marks (q : Nat) (T : Task) (a b : Moment) : Prop where
  /-- those of the others stay, unless they wake -/
  others : ∀ x, x ≠ q → a.net x ≠ Option.none → (a.up x → b.up x) ∧ (a.note x → b.note x)
  /-- a new process is awake -/
  born : ∀ x, a.net x = Option.none → b.net x ≠ Option.none → b.up x
  /-- its own stay, unless it ends or asks to sleep -/
  self : T.v.st.g 0 ≠ 6 → T.v.st.g 0 ≠ 10 → b.up q ∧ (a.note q → b.note q)
  /-- **no wake-up is lost**: it doesn't sleep if something has happened -/
  nap : T.v.st.g 0 = 10 → a.note q → b.up q
  /-- **a message that uses the window of a process wakes it**, or is noted -/
  ring : ∀ x R R', x ≠ q → a.net x = some R → b.net x = some R' → R'.len ≠ R.len → b.up x ∧ (a.up x → b.note x)
  /-- nobody takes frames from another one; a new process has 5 at most; and services 0, 2, 3, 7, 8 and 10 take none from the caller -/
  held_others : ∀ x, x ≠ q → a.net x ≠ Option.none → b.held x = a.held x
  held_born : ∀ x, a.net x = Option.none → b.net x ≠ Option.none → b.held x ≤ 5
  held_self : T.v.st.g 0 = 0 ∨ T.v.st.g 0 = 2 ∨ T.v.st.g 0 = 3 ∨ T.v.st.g 0 = 7 ∨ T.v.st.g 0 = 8 ∨ T.v.st.g 0 = 10 → b.held q ≤ a.held q
  /-- **a page next to others is given**, for one frame at most, where nothing was before: if the process has no more than 12 frames with it; or if it has no more than 76, and no other one has more than 12 -/
  page : T.v.st.g 0 = 1 → arg T.v 5 < 2 ^ 47 → T.v.rd (T.v.st.g 5) = false → (∃ x : Machine.Word, x.toNat < 2 ^ 47 ∧ x.toNat / 2097152 = arg T.v 5 / 2097152 ∧ T.v.rd x = true) →
    (a.held q + 1 ≤ 12 ∨ a.held q + 1 ≤ 76 ∧ ∀ x, x ≠ q → a.net x ≠ Option.none → a.held x ≤ 12) → (∃ T', b.net q = some T' ∧ T'.v.st.g 0 = 0) ∧ b.held q ≤ a.held q + 1
  /-- **a new process can be started** if there is a number for it -/
  start : T.v.st.g 0 = 0 → arg T.v 5 < 2 ^ 47 → arg T.v 4 < 2 ^ 47 → T.v.rd (T.v.st.g 4) = true → (∃ x, x < 16 ∧ a.net x = Option.none) → ∃ T', b.net q = some T' ∧ (T'.v.st.g 0).toNat < 16
/-- **What happens while the process `q` has its turn**, from one moment to the next one: an instruction; an interrupt by a device, which may wake others; or a call of the kernel -/
inductive Change (q : Nat) (a b : Moment) : Deed → Prop
  | op {T} : a.up q → a.net q = some T → ¬ T.v.calls → Step a.net q [] b.net → (∀ x, a.net x ≠ Option.none → a.up x → b.up x) → (∀ x, a.net x ≠ Option.none → (a.note x → b.note x) ∧ b.held x = a.held x) → b.wire = a.wire → Change q a b .op
  | device : a.up q → b.net = a.net → (∀ x, a.net x ≠ Option.none → a.up x → b.up x) → (∀ x, a.net x ≠ Option.none → (a.note x → b.note x) ∧ b.held x = a.held x) → b.wire = a.wire → Change q a b .device
  | call {T e} : a.up q → a.net q = some T → T.v.calls → Step a.net q e b.net → b.wire = a.wire ++ e.filterMap onWire → Marks q T a b → Change q a b .call
/-- somebody is awake after the turn of `q` in `a`, in which it has done `d`: another one, or `q` itself -/
def Goes (q : Nat) (a : Moment) (d : Deed) : Prop := (∃ x, x ≠ q ∧ a.net x ≠ Option.none ∧ a.up x) ∨ d ≠ .call ∨ ∃ T, a.net q = some T ∧ T.v.st.g 0 ≠ 6 ∧ (T.v.st.g 0 = 10 → a.note q)
/-- how often a device has interrupted it -/
def devices (w : Nat → Deed) : Nat → Nat
  | 0 => 0
  | i + 1 => devices w i + if w i = .device then 1 else 0
/-- **A fair run**: `s i` is the state at the moment `i`; `run i q`: the process `q` has its turn then (at some moments nobody has); `w q i`: what it does; `t i`: how many turns there have been.  When that are `L`, nothing is said any more -/
structure Fair (K L : Nat) (s : Nat → Moment) (run : Nat → Nat → Prop) (w : Nat → Nat → Deed) (t : Nat → Nat) : Prop where
  one : ∀ {i x y}, t i < L → run i x → run i y → x = y
  awake : ∀ {i x}, t i < L → run i x → (s i).up x ∧ ∃ T, (s i).net x = some T ∧ (w x i = .device ∨ w x i = .call ∧ T.v.calls ∨ w x i = .op ∧ ¬ T.v.calls)
  mono : ∀ {i j}, i ≤ j → t i ≤ t j
  none : ∀ {i x}, t i < L → ¬ run i x → w x i = .none
  /-- after each turn there is another one, unless nobody is awake -/
  next : ∀ {i q}, run i q → t i + 1 < L → Goes q (s i) (w q i) → ∃ j, i < j ∧ (∃ x, run j x) ∧ (∀ m, i < m → m < j → ∀ x, ¬ run m x) ∧ t j ≤ t i + 1 ∧ (w q i = .op → t j = t i ∧ run j q) ∧ Change q (s i) (s j) (w q i)
  /-- whoever is awake has its turn soon -/
  turn : ∀ {i x q}, run i x → (s i).net q ≠ Option.none → (s i).up q → t i + 15 < L → ∃ j, i ≤ j ∧ run j q ∧ t j ≤ t i + 15
  /-- between two calls of a process devices interrupt it at most `K` times -/
  slow : ∀ q {a b}, a ≤ b → t b < L → (∀ m, a ≤ m → m < b → w q m ≠ .call) → devices (w q) b ≤ devices (w q) a + K

/-! ## Part 2. The rule -/
/-- **By its own instructions the process gets to a call**, whatever the processor leaves open -/
inductive Toward : Task → Prop
  | call {T} : T.v.calls → Toward T
  | op {T} : ¬ T.v.calls → (∀ v, Solo.Step T.v [] v → Toward { T with v := v }) → Toward T
/-- **A process whose window is closed is changed by nobody else** -/
theorem Step.spares {N N' : Net} {x q : Nat} {e : List Io} {T : Task} (g : Step N x e N') (ne : x ≠ q) (t : N q = some T) (z : T.len = 0) : N' q = some T := by
  have p : ∀ {T'}, N.put x T' q = some T := fun {T'} => (put_ne (Ne.symm ne)).trans t
  cases g with
  | sends _ _ _ _ to _ _ pos le =>
    have : q ≠ arg _ 5 := fun e => by rw [← e, t] at to; cases to; omega
    rw [put_ne this]; exact p
  | @starts _ i _ _ _ _ no =>
    have : q ≠ i := fun e => by rw [← e, t] at no; cases no
    rw [put_ne this]; exact p
  | _ => exact p
/-- what an instruction is, in words of `Solo.lean` -/
theorem Step.own_op {N N' : Net} {q : Nat} {e : List Io} {T : Task} (g : Step N q e N') (t : N q = some T) (nc : ¬ T.v.calls) : ∃ v, Solo.Step T.v e v ∧ N' = N.put q (some { T with v := v }) := by
  cases g with
  | own t' s => cases t.symm.trans t'; exact ⟨_, s, rfl⟩
  | more t' s => cases t.symm.trans t'; cases s <;> exact absurd ‹_› nc
  | _ => rename_i t' c; first | (cases t.symm.trans ‹N q = some _›; exact absurd ‹_› nc)
/-- **It is the turn of `q`**: as long as `J` holds, the process `q` is awake, its window is closed, and it gets to a call by itself; nobody else can change that; and when it calls the kernel, `Good` holds afterwards -/
structure Turn (q : Nat) (J Good : Moment → Prop) : Prop where
  there : ∀ {a}, J a → a.up q ∧ ∃ T, a.net q = some T ∧ T.len = 0 ∧ Toward T
  keep : ∀ {a b x d}, J a → Change x a b d → (x = q → d ≠ .call) → J b
  goes : ∀ {a T}, J a → a.net q = some T → T.v.calls → Goes q a .call
  call : ∀ {a b}, J a → Change q a b .call → Good b
section
variable {K L : Nat} {s : Nat → Moment} {run : Nat → Nat → Prop} {w : Nat → Nat → Deed} {t : Nat → Nat} {q : Nat} {J Good : Moment → Prop}
/-- while it doesn't run, no device interrupts it -/
theorem devices_same {g : Nat → Deed} {a b : Nat} (le : a ≤ b) (h : ∀ m, a ≤ m → m < b → g m ≠ .device) : devices g b = devices g a := by
  induction le with
  | refl => rfl
  | @step b le ih =>
    show devices g b + (if g b = .device then 1 else 0) = _
    rw [ite_eq_right (h b le (Nat.lt_succ_self _))]
    exact ih fun m l1 l2 => h m l1 (by omega)
/-- **It gets its turn**, and until then nothing has changed for it -/
theorem Fair.comes (F : Fair K L s run w t) (H : Turn q J Good) {T : Task} {j : Nat} (rj : run j q) (big : t j + 1 < L) : ∀ (d : Nat) {i : Nat}, j - i = d → i ≤ j → J (s i) → (∃ x, run i x) → (s i).net q = some T → T.len = 0 →
    ∃ k, i ≤ k ∧ k ≤ j ∧ run k q ∧ J (s k) ∧ (s k).net q = some T ∧ ∀ m, i ≤ m → m < k → w q m = .none := fun d => by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro i ed le a ⟨x, rx⟩ tq z
    by_cases r : run i q
    · exact ⟨i, Nat.le_refl _, le, r, a, tq, fun m l1 l2 => by omega⟩
    have ne : x ≠ q := fun e => r (e ▸ rx)
    have lt : i < j := Nat.lt_of_le_of_ne le fun e => r (e ▸ rj)
    have ti := F.mono le
    obtain ⟨k, lk, rk, no, _, _, c⟩ := F.next rx (by omega) (.inl ⟨q, Ne.symm ne, by rw [tq]; nofun, (H.there a).1⟩)
    generalize w x i = d' at c
    have kj : k ≤ j := Nat.le_of_not_lt fun h => no j lt h q rj
    have a' := H.keep a c fun e => absurd e ne
    have tq' : (s k).net q = some T := by
      cases c with
      | op _ _ _ g => exact g.spares ne tq z
      | device _ e => rw [e]; exact tq
      | call _ _ _ g => exact g.spares ne tq z
    obtain ⟨m, l1, l2, r', b, tb, wn⟩ := ih (j - k) (by omega) rfl kj a' rk tq' z
    refine ⟨m, by omega, l2, r', b, tb, fun m' l3 l4 => ?_⟩
    have tm : t m' < L := by have := F.mono (show m' ≤ j by omega); omega
    by_cases e : m' = i
    · subst e; exact F.none tm r
    · by_cases e : m' < k
      · exact F.none tm (no m' (by omega) e q)
      · exact wn m' (by omega) l4
/-- it executes its instructions, until a device interrupts it, or it calls the kernel -/
theorem Fair.walks (F : Fair K L s run w t) (H : Turn q J Good) {T : Task} (Tw : Toward T) : ∀ {k : Nat}, T.len = 0 → run k q → J (s k) → (s k).net q = some T → t k + 1 < L →
    ∃ j T', k ≤ j ∧ run j q ∧ J (s j) ∧ (s j).net q = some T' ∧ (w q j = .device ∨ w q j = .call) ∧ t j = t k ∧ ∀ m, k ≤ m → m < j → w q m ≠ .call ∧ w q m ≠ .device := by
  induction Tw with
  | @call T cs =>
    intro k z r a tq big
    obtain ⟨_, T', tq', h⟩ := F.awake (by omega) r
    cases tq.symm.trans tq'
    exact ⟨k, T, Nat.le_refl _, r, a, tq, h.elim .inl fun h => h.elim (fun h => .inr h.1) fun h => absurd cs h.2, rfl, fun m l1 l2 => by omega⟩
  | @op T nc _ ih =>
    intro k z r a tq big
    obtain ⟨_, T', tq', h⟩ := F.awake (by omega) r
    cases tq.symm.trans tq'
    rcases h with h | h | h
    · exact ⟨k, T, Nat.le_refl _, r, a, tq, .inl h, rfl, fun m l1 l2 => by omega⟩
    · exact absurd h.2 nc
    · obtain ⟨j, lj, _, no, _, t0, c⟩ := F.next r big (.inr (.inl (by rw [h.1]; nofun)))
      obtain ⟨t0, rj⟩ := t0 h.1
      rw [h.1] at c
      have a' := H.keep a c fun _ => by nofun
      cases c with
      | @op T1 _ tq1 _ g _ _ _ =>
        cases tq.symm.trans tq1
        obtain ⟨v, st, e⟩ := g.own_op tq nc
        have tj : (s j).net q = some { T with v := v } := by rw [e]; exact put_same
        obtain ⟨j2, T2, l2, r2, a2, tq2, h2, t2, n2⟩ := ih v st z rj a' tj (by omega)
        refine ⟨j2, T2, by omega, r2, a2, tq2, h2, by omega, fun m l3 l4 => ?_⟩
        by_cases e1 : m = k
        · subst e1; rw [h.1]; exact ⟨nofun, nofun⟩
        by_cases e2 : m < j
        · rw [F.none (by have := F.mono (show m ≤ j by omega); omega) (no m (by omega) e2 q)]; exact ⟨nofun, nofun⟩
        · exact n2 m (by omega) l4
/-- **The process whose turn it is gets to its next call**, after at most `16 (K + 1)` turns of anybody, this call included; and then `Good` holds -/
theorem Fair.does (F : Fair K L s run w t) (H : Turn q J Good) {i : Nat} (a : J (s i)) (rx : ∃ x, run i x) (big : t i + 16 * (K + 1) < L) : ∃ j, i < j ∧ (∃ x, run j x) ∧ t j ≤ t i + 16 * (K + 1) ∧ Good (s j) := by
  -- `f` interrupts are still to come; from the moment `m`, at which somebody runs
  have key : ∀ (f : Nat) {m T}, i ≤ m → (∀ m', i ≤ m' → m' < m → w q m' ≠ .call) → devices (w q) i + K = devices (w q) m + f → J (s m) → (∃ x, run m x) → (s m).net q = some T → t m + 15 + 16 * f + 1 < L →
      ∃ j, i < j ∧ (∃ x, run j x) ∧ t j ≤ t m + 15 + 16 * f + 1 ∧ Good (s j) := by
    intro f
    induction f with
    | zero | succ f ih =>
      intro m T le nc ef a rx tq big
      obtain ⟨up, T', tq', z, Tw⟩ := H.there a
      cases tq.symm.trans tq'
      obtain ⟨x, rx'⟩ := rx
      obtain ⟨j, lj, rj, tj⟩ := F.turn rx' (by rw [tq]; nofun) up (by omega)
      obtain ⟨k, l1, l2, rk, ak, tk, wn⟩ := F.comes H rj (by omega) _ rfl lj a ⟨x, rx'⟩ tq z
      have tkj := F.mono l2
      obtain ⟨j, T2, l3, r2, a2, tq2, h2, t2, n2⟩ := F.walks H Tw z rk ak tk (by omega)
      have quiet : ∀ m', m ≤ m' → m' < j → w q m' ≠ .call ∧ w q m' ≠ .device := fun m' b1 b2 => by
        by_cases h : m' < k
        · rw [wn m' b1 h]; exact ⟨nofun, nofun⟩
        · exact n2 m' (by omega) b2
      have dj : devices (w q) j = devices (w q) m := devices_same (by omega) fun m' b1 b2 => (quiet m' b1 b2).2
      have nc2 : ∀ m', i ≤ m' → m' < j → w q m' ≠ .call := fun m' b1 b2 => by
        by_cases h : m' < m
        · exact nc m' b1 h
        · exact (quiet m' (by omega) b2).1
      rcases h2 with h2 | h2
      · -- a device interrupts it
        obtain ⟨j2, l4, rx2, no, t3, _, c⟩ := F.next r2 (by omega) (.inr (.inl (by rw [h2]; nofun)))
        rw [h2] at c
        have d1 : devices (w q) (j + 1) = devices (w q) j + 1 := by show devices (w q) j + (if w q j = .device then 1 else 0) = _; rw [ite_eq_left h2]
        have nc3 : ∀ m', i ≤ m' → m' < j2 → w q m' ≠ .call := fun m' b1 b2 => by
          by_cases h : m' < j
          · exact nc2 m' b1 h
          by_cases e : m' = j
          · subst e; rw [h2]; nofun
          · rw [F.none (by have := F.mono (show m' ≤ j2 by omega); omega) (no m' (by omega) b2 q)]; nofun
        have d2 : devices (w q) j2 = devices (w q) (j + 1) := devices_same l4 fun m' b1 b2 => by
          rw [F.none (by have := F.mono (show m' ≤ j2 by omega); omega) (no m' (by omega) b2 q)]; nofun
        have sl := F.slow q (a := i) (b := j2) (by omega) (by omega) nc3
        have tq3 : (s j2).net q = some T2 := by cases c with | device _ e => rw [e]; exact tq2
        first
          | omega
          | (obtain ⟨j3, b⟩ := ih (m := j2) (T := T2) (by omega) nc3 (by omega) (H.keep a2 c fun _ => by nofun) rx2 tq3 (by omega)
             exact ⟨j3, b.1, b.2.1, by have := b.2.2.1; omega, b.2.2.2⟩)
      · obtain ⟨_, T3, tq3, h3⟩ := F.awake (by omega) r2
        have cs : T3.v.calls := by rcases h3 with h | h | h <;> first | exact h.2 | (rw [h] at h2; cases h2) | (rw [h.1] at h2; cases h2)
        obtain ⟨j2, l4, rx2, _, t3, _, c⟩ := F.next r2 (by omega) (by rw [h2]; exact H.goes a2 tq3 cs)
        rw [h2] at c
        exact ⟨j2, by omega, rx2, by omega, H.call a2 c⟩
  obtain ⟨_, T, tq, _⟩ := H.there a
  obtain ⟨j, b⟩ := key K (Nat.le_refl _) (fun m' a1 a2 => by omega) rfl a rx tq (by omega)
  exact ⟨j, b.1, b.2.1, by have := b.2.2.1; omega, b.2.2.2⟩
/-- **The rule**: `Rank c` says that the goal is at most `c` calls away.  If then there is always a process whose turn it is, and whose next call brings all nearer to the goal, the goal is reached, after at most `16 c (K + 1)` turns -/
theorem Fair.ranks (F : Fair K L s run w t) {Rank : Nat → Moment → Prop} {Goal : Moment → Prop} (zero : ∀ {a}, Rank 0 a → Goal a)
    (step : ∀ {c a}, Rank (c + 1) a → Goal a ∨ ∃ q J, J a ∧ Turn q J fun b => Goal b ∨ Rank c b) : ∀ (c : Nat) {i : Nat}, Rank c (s i) → (∃ x, run i x) → t i + c * (16 * (K + 1)) < L → ∃ j, i ≤ j ∧ (∃ x, run j x) ∧ t j ≤ t i + c * (16 * (K + 1)) ∧ Goal (s j) := fun c => by
  induction c with
  | zero => exact fun {i} a rx _ => ⟨i, Nat.le_refl _, rx, by omega, zero a⟩
  | succ c ih =>
    intro i a rx big
    rw [Nat.succ_mul] at big ⊢
    rcases step a with g | ⟨q, J, a, H⟩
    · exact ⟨i, Nat.le_refl _, rx, by omega, g⟩
    obtain ⟨j, lj, rj, tj, g | g⟩ := F.does H a rx (by omega)
    · exact ⟨j, by omega, rj, by omega, g⟩
    · obtain ⟨k, lk, rk, tk, g⟩ := ih g rj (by omega)
      exact ⟨k, by omega, rk, by omega, g⟩
end
end Many
#print axioms Many.Fair.does
#print axioms Many.Fair.ranks
