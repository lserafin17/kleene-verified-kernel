-- SPDX-License-Identifier: Apache-2.0
/-
  One process that is known, among any others, known or not, on a run on which it isn't forgotten.

  `Fair.lean` is for programs that are all known: it says what each step of each process is, and that whoever is awake has its turn.  Among strangers one can't ask so much: a stranger may compute for ever, or fall into an error.  But for one process `q` little of that matters.
  Here the others may do all that `Act` in `Pact.lean` and `Heed` in `Notes.lean` allow, and of a run is known only what concerns `q`, and what every step of anybody does to the others (`Stirs`): nobody puts another one to sleep, nobody takes its frames, and **whoever gets a new bit in its notes, since somebody has knocked at it, is awake**, or if it was awake before, then its next question for sleep is over at once.  A message may come into the window of `q`, if it is open: what `q` is then, each proof has to say (`Course.other`).

    Part 1  a moment with the notes of who has knocked (`Sight`), and what happens from one moment to the next one (`Stirs`, `Shift`)
    Part 2  such runs (`Watched`)
    Part 3  the rule (`Course`, `Watched.does`, `Watched.ranks`): as long as `q` itself can always make a call that brings it nearer to a goal, it gets there, after at most `16 (K + 1)` turns for each call, whoever the others are, and whether its window is open or not
    Part 4  when `q` has called the kernel, everybody else who is awake has his turn before `q` has one again (`Sharing`), and how many turns somebody has had (`Had`)
    Part 5  on the machine of UserCode.lean: while a program computes, nobody falls asleep (`user_still`); the order of turns (`near_before`, `user_before`)

  `asm/Wards.lean` proves that the runs of the kernel in the finished file are like that, for every image.
  Main theorems: Watched.does, Watched.ranks.
-/
import Notes
import Fair
import Awake
set_option linter.unusedVariables false
set_option autoImplicit false
namespace Many
open MIR.Calls.Paging.Process.Trap (Io)
open MIR.Calls.Paging.Process.Trap.Entry.Port (onWire)

/-! ## Part 1. From one moment to the next one -/
/-- **All processes at one moment**, as in `Fair.lean`, and who has knocked at whom -/
structure Sight extends Moment where
  who : Notes
/-- any number of steps of `NAct`, all of them of the process `q` -/
inductive NBy (q : Nat) (N : Net) (B : Notes) : List Io → Net → Notes → Prop
  | nil : NBy q N B [] N B
  | snoc {l N1 B1 e N2 B2} : NBy q N B l N1 B1 → NAct N1 B1 q e N2 B2 → NBy q N B (l ++ e) N2 B2
/-- **What the others notice** while the process `q` has its turn, or after it, whatever `q` is and does -/
structure Stirs (q : Nat) (a b : Sight) : Prop where
  /-- nobody puts another one to sleep, or takes its frames -/
  others : ∀ x, x ≠ q → a.net x ≠ none → (a.up x → b.up x) ∧ (a.note x → b.note x) ∧ b.held x = a.held x
  /-- **whoever has been knocked at is awake**, or that is noted -/
  bell : ∀ x, x ≠ q → a.net x ≠ none → b.who x ≠ a.who x → b.up x ∧ (a.up x → b.note x)
  /-- a new process is awake, and has at most 5 frames -/
  born : ∀ x, a.net x = none → b.net x ≠ none → b.up x ∧ b.held x ≤ 5
/-- **What happens while the process `q` has its turn**, from one moment to the next one, whatever `q` is.  `d` says what it does if it is known: then this is as in `Fair.lean`, and one step of `NAct`, or none if a device has interrupted it -/
structure Shift (q : Nat) (a b : Sight) (d : Deed) : Prop where
  stirs : Stirs q a b
  acts : ∃ e, NBy q a.net a.who e b.net b.who ∧ b.wire = a.wire ++ e.filterMap onWire
  known : ∀ T, a.net q = some T → T.v.Known → Change q a.toMoment b.toMoment d ∧ (d = .device ∧ b.net = a.net ∧ b.who = a.who ∧ b.wire = a.wire ∨ d ≠ .device ∧ ∃ e, NAct a.net a.who q e b.net b.who ∧ b.wire = a.wire ++ e.filterMap onWire)
  /-- **who names a process that is there, as the only one that may use its window, isn't refused**: the answer of system call 14 is 0 then -/
  names : d = .call → ∀ T, a.net q = some T → T.v.Known → T.v.st.g 0 = 14 → a.net (arg T.v 5) ≠ none → ∃ T', b.net q = some T' ∧ T'.v.st.g 0 = 0
section
variable {N N' : Net} {B B' : Notes} {x q : Nat} {e : List Io} {T : Task}
theorem NBy.acts (h : NBy q N B e N' B') : NActs N B e N' B' := by
  induction h with
  | nil => exact .nil
  | snoc _ g ih => exact ih.snoc g
/-- **a process whose window is closed is changed by nobody else**, known or not -/
theorem NBy.spares (h : NBy x N B e N' B') (ne : x ≠ q) (t : N q = some T) (z : T.len = 0) : N' q = some T := by
  induction h with
  | nil => exact t
  | snoc _ g ih =>
    rcases g.1.others ne ih with h | ⟨h, _⟩
    · exact h
    · omega
/-- a process that is there stays there, whatever another one does -/
theorem NBy.there (h : NBy x N B e N' B') (ne : x ≠ q) (t : N q ≠ none) : N' q ≠ none := by
  induction h with
  | nil => exact t
  | snoc _ g ih =>
    obtain ⟨T, t⟩ := Option.ne_none_iff_exists'.1 ih
    rcases g.1.others ne t with h | ⟨_, _, _, _, _, h⟩ <;> rw [h] <;> nofun
/-- no bit in its notes is taken away by anybody else -/
theorem NBy.keeps (h : NBy x N B e N' B') (ne : x ≠ q) {c : Nat} (b : (B q).testBit c = true) : (B' q).testBit c = true := by
  induction h with
  | nil => exact b
  | snoc _ g ih =>
    rcases g.others (Ne.symm ne) with h | ⟨_, h⟩
    · rw [h]; exact ih
    · rw [h, bit_or, ih]; rfl
end

/-! ## Part 2. Runs on which one process isn't forgotten -/
/-- **A run on which the process `q` isn't forgotten**, whatever the others are and do: `s i` is the state at the moment `i`; `run i x`: the process `x` has its turn then; `w i`: what `q` does, if it is its turn; `t i`: how many turns there have been.  When that are `L`, nothing is said any more.  As `Fair`, but for one process only -/
structure Watched (q K L : Nat) (s : Nat → Sight) (run : Nat → Nat → Prop) (w : Nat → Deed) (t : Nat → Nat) : Prop where
  mono : ∀ {i j}, i ≤ j → t i ≤ t j
  awake : ∀ {i}, t i < L → run i q → (s i).up q ∧ ∃ T, (s i).net q = some T ∧ (T.v.Known → w i = .device ∨ w i = .call ∧ T.v.calls ∨ w i = .op ∧ ¬ T.v.calls)
  none : ∀ {i}, t i < L → ¬ run i q → w i = .none
  /-- after a turn there is another one, if `q` is awake, or if it was its own and it doesn't end or sleep -/
  next : ∀ {i x}, run i x → t i + 1 < L → (x ≠ q → (s i).net q ≠ Option.none ∧ (s i).up q) →
    (x = q → ∃ T, (s i).net q = some T ∧ T.v.Known ∧ (w i = .call → T.v.st.g 0 ≠ 6 ∧ (T.v.st.g 0 = 10 → (s i).note q))) →
    ∃ j d, i < j ∧ (∃ x, run j x) ∧ (∀ m, i < m → m < j → ∀ x, ¬ run m x) ∧ t j ≤ t i + 1 ∧ (x = q → d = w i ∧ (w i = .op → t j = t i ∧ run j q)) ∧ Shift x (s i) (s j) d
  /-- **if `q` is awake, it has its turn soon** -/
  turn : ∀ {i x}, run i x → (s i).net q ≠ Option.none → (s i).up q → t i + 15 < L → ∃ j, i ≤ j ∧ run j q ∧ t j ≤ t i + 15
  /-- between two calls of `q` devices interrupt it at most `K` times -/
  slow : ∀ {a b}, a ≤ b → t b < L → (∀ m, a ≤ m → m < b → w m ≠ .call) → devices w b ≤ devices w a + K

/-! ## Part 3. The rule -/
/-- **`q` is on its way to its next call, and then `Good` holds**: as long as `J` holds, it is awake, and it gets to a call by itself, which is neither for its end nor for sleep, unless something has happened; nothing that others do changes `J`, and nothing that it does before this call -/
structure Course (L : Nat) (s : Nat → Sight) (run : Nat → Nat → Prop) (w : Nat → Deed) (t : Nat → Nat) (q : Nat) (J Good : Nat → Prop) : Prop where
  there : ∀ {i}, J i → (s i).up q ∧ ∃ T, (s i).net q = some T ∧ T.v.Known ∧ Toward T ∧ (T.v.calls → T.v.st.g 0 ≠ 6 ∧ (T.v.st.g 0 = 10 → (s i).note q))
  other : ∀ {i j x d}, J i → run i x → x ≠ q → Next L run t i j → Shift x (s i) (s j) d → J j
  own : ∀ {i j}, J i → run i q → Next L run t i j → w i ≠ .call → Shift q (s i) (s j) (w i) → J j
  call : ∀ {i j}, J i → run i q → Next L run t i j → w i = .call → Shift q (s i) (s j) .call → Good j
section
variable {q K L : Nat} {s : Nat → Sight} {run : Nat → Nat → Prop} {w : Nat → Deed} {t : Nat → Nat} {J Good : Nat → Prop}
/-- **It gets its turn**, and until then `J` holds: nothing has changed for it but what others may do -/
theorem Watched.comes (F : Watched q K L s run w t) (H : Course L s run w t q J Good) {j : Nat} (rj : run j q) (big : t j + 1 < L) : ∀ (d : Nat) {i : Nat}, j - i = d → i ≤ j → J i → (∃ x, run i x) →
    ∃ k, i ≤ k ∧ k ≤ j ∧ run k q ∧ J k ∧ ∀ m, i ≤ m → m < k → w m = .none := fun d => by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro i ed le a ⟨x, rx⟩
    by_cases r : run i q
    · exact ⟨i, Nat.le_refl _, le, r, a, fun m l1 l2 => by omega⟩
    have ne : x ≠ q := fun e => r (e ▸ rx)
    have lt : i < j := Nat.lt_of_le_of_ne le fun e => r (e ▸ rj)
    have ti := F.mono le
    obtain ⟨up, _, tq, _⟩ := H.there a
    obtain ⟨k, d', lk, rk, no, fw, _, c⟩ := F.next rx (by omega) (fun _ => ⟨by rw [tq]; nofun, up⟩) fun e => absurd e ne
    have kj : k ≤ j := Nat.le_of_not_lt fun h => no j lt h q rj
    have a' := H.other a rx ne ⟨lk, rk, no, fw, by omega⟩ c
    obtain ⟨m, l1, l2, r', b, wn⟩ := ih (j - k) (by omega) rfl kj a' rk
    refine ⟨m, by omega, l2, r', b, fun m' l3 l4 => ?_⟩
    have tm : t m' < L := by have := F.mono (show m' ≤ j by omega); omega
    by_cases e : m' = i
    · subst e; exact F.none tm r
    · by_cases e : m' < k
      · exact F.none tm (no m' (by omega) e q)
      · exact wn m' (by omega) l4
/-- it executes its instructions, until a device interrupts it, or it calls the kernel -/
theorem Watched.walks (F : Watched q K L s run w t) (H : Course L s run w t q J Good) {T : Task} (Tw : Toward T) : ∀ {k : Nat}, run k q → J k → (s k).net q = some T → t k + 1 < L →
    ∃ j T', k ≤ j ∧ run j q ∧ J j ∧ (s j).net q = some T' ∧ (w j = .device ∨ w j = .call ∧ T'.v.calls) ∧ t j = t k ∧ ∀ m, k ≤ m → m < j → w m ≠ .call ∧ w m ≠ .device := by
  induction Tw with
  | @call T cs =>
    intro k r a tq big
    obtain ⟨_, T', tq', h⟩ := F.awake (by omega) r
    cases tq.symm.trans tq'
    obtain ⟨_, T1, t1, kn, _⟩ := H.there a
    cases tq.symm.trans t1
    exact ⟨k, T, Nat.le_refl _, r, a, tq, (h kn).elim .inl fun h => h.elim .inr fun h => absurd cs h.2, rfl, fun m l1 l2 => by omega⟩
  | @op T nc _ ih =>
    intro k r a tq big
    obtain ⟨_, T', tq', h⟩ := F.awake (by omega) r
    cases tq.symm.trans tq'
    obtain ⟨_, T1, t1, kn, _⟩ := H.there a
    cases tq.symm.trans t1
    rcases h kn with h | h | h
    · exact ⟨k, T, Nat.le_refl _, r, a, tq, .inl h, rfl, fun m l1 l2 => by omega⟩
    · exact absurd h.2 nc
    · obtain ⟨j, d, lj, rx, no, fw, t0, c⟩ := F.next r big (fun e => absurd rfl e) fun _ => ⟨T, tq, kn, fun e => by rw [h.1] at e; cases e⟩
      obtain ⟨rfl, t1'⟩ := t0 rfl
      obtain ⟨t2', rj⟩ := t1' h.1
      have a' := H.own a r ⟨lj, rx, no, fw, big⟩ (by rw [h.1]; nofun) c
      have c := (c.known T tq kn).1
      rw [h.1] at c
      cases c with
      | @op T1 _ tq1 _ g _ _ _ =>
        cases tq.symm.trans tq1
        obtain ⟨v, st, e⟩ := g.own_op tq nc
        obtain ⟨j2, T2, l2, r2, a2, tq2, h2, t2, n2⟩ := ih v st rj a' (by rw [e]; exact put_same) (by omega)
        refine ⟨j2, T2, by omega, r2, a2, tq2, h2, by omega, fun m l3 l4 => ?_⟩
        by_cases e1 : m = k
        · subst e1; rw [h.1]; exact ⟨nofun, nofun⟩
        by_cases e2 : m < j
        · rw [F.none (by have := F.mono (show m ≤ j by omega); omega) (no m (by omega) e2 q)]; exact ⟨nofun, nofun⟩
        · exact n2 m (by omega) l4
/-- **It gets to its next call**, after at most `16 (K + 1)` turns of anybody, this call included; and then `Good` holds -/
theorem Watched.does (F : Watched q K L s run w t) (H : Course L s run w t q J Good) {i : Nat} (a : J i) (rx : ∃ x, run i x) (big : t i + 16 * (K + 1) < L) : ∃ j, i < j ∧ (∃ x, run j x) ∧ t j ≤ t i + 16 * (K + 1) ∧ Good j := by
  -- `f` interrupts are still to come; from the moment `m`, at which somebody runs
  have key : ∀ (f : Nat) {m}, i ≤ m → (∀ m', i ≤ m' → m' < m → w m' ≠ .call) → devices w i + K = devices w m + f → J m → (∃ x, run m x) → t m + 15 + 16 * f + 1 < L →
      ∃ j, i < j ∧ (∃ x, run j x) ∧ t j ≤ t m + 15 + 16 * f + 1 ∧ Good j := by
    intro f
    induction f with
    | zero | succ f ih =>
      intro m le nc ef a rx big
      obtain ⟨up, _, tq, _⟩ := H.there a
      obtain ⟨x, rx'⟩ := rx
      obtain ⟨j, lj, rj, tj⟩ := F.turn rx' (by rw [tq]; nofun) up (by omega)
      obtain ⟨k, l1, l2, rk, ak, wn⟩ := F.comes H rj (by omega) _ rfl lj a ⟨x, rx'⟩
      obtain ⟨_, T, tk, _, Tw, _⟩ := H.there ak
      have tkj := F.mono l2
      obtain ⟨j, T2, l3, r2, a2, tq2, h2, t2, n2⟩ := F.walks H Tw rk ak tk (by omega)
      obtain ⟨_, T3, tq3, kn, _, cl⟩ := H.there a2
      cases tq2.symm.trans tq3
      have quiet : ∀ m', m ≤ m' → m' < j → w m' ≠ .call ∧ w m' ≠ .device := fun m' b1 b2 => by
        by_cases h : m' < k
        · rw [wn m' b1 h]; exact ⟨nofun, nofun⟩
        · exact n2 m' (by omega) b2
      have dj : devices w j = devices w m := devices_same (by omega) fun m' b1 b2 => (quiet m' b1 b2).2
      have nc2 : ∀ m', i ≤ m' → m' < j → w m' ≠ .call := fun m' b1 b2 => by
        by_cases h : m' < m
        · exact nc m' b1 h
        · exact (quiet m' (by omega) b2).1
      rcases h2 with h2 | ⟨h2, cs⟩
      · -- a device interrupts it
        obtain ⟨j2, d, l4, rx2, no, t3, e, c⟩ := F.next r2 (by omega) (fun e => absurd rfl e) fun _ => ⟨T2, tq2, kn, fun e => by rw [h2] at e; cases e⟩
        obtain ⟨rfl, _⟩ := e rfl
        have d1 : devices w (j + 1) = devices w j + 1 := by show devices w j + (if w j = .device then 1 else 0) = _; rw [ite_eq_left h2]
        have nc3 : ∀ m', i ≤ m' → m' < j2 → w m' ≠ .call := fun m' b1 b2 => by
          by_cases h : m' < j
          · exact nc2 m' b1 h
          by_cases e : m' = j
          · subst e; rw [h2]; nofun
          · rw [F.none (by have := F.mono (show m' ≤ j2 by omega); omega) (no m' (by omega) b2 q)]; nofun
        have d2 : devices w j2 = devices w (j + 1) := devices_same l4 fun m' b1 b2 => by
          rw [F.none (by have := F.mono (show m' ≤ j2 by omega); omega) (no m' (by omega) b2 q)]; nofun
        have sl := F.slow (a := i) (b := j2) (by omega) (by omega) nc3
        have a3 := H.own a2 r2 ⟨l4, rx2, no, t3, by omega⟩ (by rw [h2]; nofun) c
        first
          | omega
          | (obtain ⟨j3, b⟩ := ih (m := j2) (by omega) nc3 (by omega) a3 rx2 (by omega)
             exact ⟨j3, b.1, b.2.1, by have := b.2.2.1; omega, b.2.2.2⟩)
      · obtain ⟨j2, d, l4, rx2, no, t3, e, c⟩ := F.next r2 (by omega) (fun e => absurd rfl e) fun _ => ⟨T2, tq2, kn, fun _ => cl cs⟩
        obtain ⟨rfl, _⟩ := e rfl
        rw [h2] at c
        exact ⟨j2, by omega, rx2, by omega, H.call a2 r2 ⟨l4, rx2, no, t3, by omega⟩ h2 c⟩
  obtain ⟨j, b⟩ := key K (Nat.le_refl _) (fun m' a1 a2 => by omega) rfl a rx (by omega)
  exact ⟨j, b.1, b.2.1, by have := b.2.2.1; omega, b.2.2.2⟩
/-- **The rule**: `Rank c` says that the goal is at most `c` calls of `q` away.  If then `q` is always on its way to a call that brings it nearer, it reaches the goal, after at most `16 c (K + 1)` turns, whoever the others are and whatever they do -/
theorem Watched.ranks (F : Watched q K L s run w t) {Rank : Nat → Nat → Prop} {Goal : Nat → Prop} (zero : ∀ {i}, Rank 0 i → Goal i)
    (step : ∀ c, Course L s run w t q (Rank (c + 1)) fun j => Goal j ∨ Rank c j) : ∀ (c : Nat) {i : Nat}, Rank c i → (∃ x, run i x) → t i + c * (16 * (K + 1)) < L → ∃ j, i ≤ j ∧ (∃ x, run j x) ∧ t j ≤ t i + c * (16 * (K + 1)) ∧ Goal j := fun c => by
  induction c with
  | zero => exact fun {i} a rx _ => ⟨i, Nat.le_refl _, rx, by omega, zero a⟩
  | succ c ih =>
    intro i a rx big
    rw [Nat.succ_mul] at big ⊢
    obtain ⟨j, lj, rj, tj, g | g⟩ := F.does (step c) a rx (by omega)
    · exact ⟨j, by omega, rj, by omega, g⟩
    · obtain ⟨k, lk, rk, tk, g⟩ := ih g rj (by omega)
      exact ⟨k, by omega, rk, by omega, g⟩
end
end Many

/-! ## Part 4. Others have their turns, too -/
namespace Many
/-- **When `q` has called the kernel, everybody else who is awake has his turn before `q` has one again**: `i` is a moment at which `q` makes a call, and `j` the next one at which it runs -/
def Sharing (q L : Nat) (s : Nat → Sight) (run : Nat → Nat → Prop) (w : Nat → Deed) (t : Nat → Nat) : Prop :=
  ∀ {i j c}, i < j → t j < L → run i q → w i = .call → run j q → (∀ m, i < m → m < j → ¬ run m q) → c ≠ q → (s i).net c ≠ none → (s i).up c → ∃ m, i < m ∧ m < j ∧ run m c
/-- **From the moment `a` to the moment `b` the process `c` has had `n` turns**, and after each of them `q` has had one -/
inductive Had (run : Nat → Nat → Prop) (c q a : Nat) : Nat → Nat → Prop
  | zero {b} : a ≤ b → Had run c q a 0 b
  | succ {n m i j b} : Had run c q a n m → m ≤ i → run i c → i < j → run j q → j ≤ b → Had run c q a (n + 1) b
theorem Had.mono {run : Nat → Nat → Prop} {c q a n b b' : Nat} (h : Had run c q a n b) (l : b ≤ b') : Had run c q a n b' := by
  cases h with
  | zero h => exact .zero (Nat.le_trans h l)
  | succ h a b c d e => exact .succ h a b c d (Nat.le_trans e l)
theorem Had.fewer {run : Nat → Nat → Prop} {c q a n b k : Nat} (h : Had run c q a n b) (l : k ≤ n) : Had run c q a k b := by
  induction h with
  | @zero b h => obtain rfl : k = 0 := by omega
                 exact .zero h
  | @succ n m i j b h a b' c d e ih =>
    by_cases e' : k = n + 1
    · subst e'; exact .succ h a b' c d e
    · exact (ih (by omega)).mono (by omega)
end Many

/-! ## Part 5. On the machine of UserCode.lean -/
namespace MIR.Calls.Paging.Process.Trap.Entry.UserCode
open MIR X86 FailKAT Many
section
variable {u : ULay} {X : PMem} {H0 : FailKAT.Heap Val} {pc : Nat} {m0 : Mach} {l : List Round} {o : List Io}
/-- **While only the program itself does something**, nobody falls asleep, what the kernel has noted for a process that wants to sleep stays, the others keep their frames, and no process begins -/
theorem user_still {s0 s m o' s0' s' q} (H : Hist u 0 X H0 pc m0 l o (.code s0 s)) (F : Fine 0 X H0 s m) (md : s.mode = .user) (r : Running 0 m q) (P : Along u 0 (fun _ s' => s'.mode = .user) (.code s0 s) o' (.code s0' s')) (u' : s'.mode = .user) :
    ∃ m', Fine 0 X H0 s' m' ∧ (∀ x, live 0 m.h x → (awake 0 m x → awake 0 m' x) ∧ (noted 0 m.h x → noted 0 m'.h x) ∧ (x ≠ q → frames 0 m'.h x = frames 0 m.h x)) ∧ ∀ x, live 0 m'.h x → live 0 m.h x := by
  obtain ⟨m', F', _, a, b⟩ := P.arrives (T := fun _ m' => Running 0 m' q ∧ (∀ x, live 0 m.h x → live 0 m'.h x ∧ (awake 0 m x → awake 0 m' x) ∧ (noted 0 m.h x → noted 0 m'.h x) ∧ (x ≠ q → frames 0 m'.h x = frames 0 m.h x)) ∧ ∀ x, live 0 m'.h x → live 0 m.h x) H
      (.here ⟨md, m, F, r, fun _ l => ⟨l, id, id, fun _ => rfl⟩, fun _ => id⟩) (fun s2 m2 d s3 w F2 us n ⟨r2, k, k2⟩ => by
    refine ⟨fun m3 a st nt => ?_, fun e ed _ _ _ _ _ => ?_⟩
    · have R2 := F2.reached
      obtain ⟨lv, c3⟩ := ends_itself R2 r2.1 st fun ⟨_, why, e, _⟩ => nt why e
      refine ⟨⟨lv, ?_⟩, fun x l => ?_, fun x l => Classical.byContradiction fun n => ?_⟩
      · rw [c3, ← r2.2]
        cases st with
        | comp => rfl
        | write => unfold cpuWrite; split; rfl; split <;> rfl
        | trap => exact absurd rfl (nt _)
      · obtain ⟨l2, a2, n2, f2⟩ := k x l
        have nq : ¬ Quits 0 x m2 a := fun ⟨_, why, e, _⟩ => nt why e
        have nn : ¬ Naps 0 x m2 a := fun h => nt 0 h.1
        exact ⟨(ends_itself R2 l2 st nq).1, fun h => sleeps_itself R2 l2 (a2 h) st nq nn, fun h => note_keeps R2 l2 st nq nn (n2 h), fun ne => (undisturbed_frames R2 l2 (.cons st (.inl fun r' => ne (runs_one R2 r2 r')) .nil)).1.trans (f2 ne)⟩
      · obtain ⟨_, e, _⟩ := born R2 (fun l2 => n (k2 x l2)) st l
        exact nt 0 e
    · subst ed
      obtain ⟨_, e, _⟩ := OneCpu.before_event (s0 := s2) us
      rw [n] at e; cases e) u'
  exact ⟨m', F', fun x l => (a x l).2, b⟩
variable {p : Nat} {s0 s : Cpu} {e : Event} {s1 : Cpu} {k : Nat} {o' : List Io} {s0' s' : Cpu} {x c k0 : Nat}
/-- **a process `x` that is awake while another one runs**: if that one comes `d` before `x` in the order of turns, `x` has its turn after at most `d - 1` others; `near_other` for all distances -/
theorem near_before (md : s.mode = .user) (lv : live p s.h x) (aw : Fit (num s.h (p + 131125 + x))) (ne : s.cr3 ≠ cr3 p s.h x * 4096) : Near p X H0 s e x (cr3 p s.h x * 4096) (16 - dist (num s.h (p + 131124)) x) := fun m F o1 r' m' Tk st => by
  have eh := F.shows.h
  rw [← eh] at lv aw ne ⊢
  have nr : ¬ Running p m x := fun r => ne (by rw [(F.runs md).1, r.2])
  have R1 := Tk.reached (F.user.1 md) F.reached
  have nr1 : ¬ Running p { m with r := r' } x := nr
  have A : Away p x { m with r := r' } m' := .cons st (.inl nr1) .nil
  have aw' := sleeps_itself R1 (q := x) lv aw st (fun h => nr1 h.1) (fun h => nr1 h.2.1)
  have l : dist (num m'.h (p + 131124)) x < dist (num m.h (p + 131124)) x := closer (m := { m with r := r' }) R1 lv aw' nr1 st
  have : dist (num m.h (p + 131124)) x < 16 := Nat.mod_lt _ (by decide)
  exact ⟨⟨(undisturbed R1 lv A).1, aw', by rw [away_cr3 R1 lv A], by omega⟩, no_rest F.reached (F.user.1 md) lv aw nr Tk⟩
/-- where the order of turns is when a program has got the processor `k` times, and `x` hasn't had its turn -/
theorem user_before (H : Hist u p X H0 pc m0 l o (.code s0 s)) (i : UStep u.int p s (.event e) s1) (N : Near p X H0 s e x c k0) (P : AlongN u p (Not c) (.code s0 s1) k o' (.code s0' s')) (u' : s'.mode = .user) :
    ∃ m', Fine p X H0 s' m' ∧ dist (num m'.h (p + 131124)) x + (k + k0) ≤ 16 := by
  obtain ⟨m, F⟩ := fine_here H i.isUser
  obtain ⟨m', F', _, _, _, ds⟩ := P.arrives (T := fun k _ m => Soon p x c (k + k0) m) H F i (fun _ r' m' Tk st => (N m F _ r' m' Tk st).1) (fun s m d s' k w F us n S => by
    have K := keeps_soon (u := u) (p := p) (X := X) (H0 := H0) (q := x) (c := c) s m d s' (k + k0) w F us n S
    exact ⟨K.1, fun e ed o1 r' m' Tk st => by show Soon p x c (k + 1 + k0) m'; rw [show k + 1 + k0 = k + k0 + 1 by omega]; exact K.2 e ed o1 r' m' Tk st⟩) u'
  exact ⟨m', F', ds⟩
/-- the number in the kernel's structure is that of the process that runs -/
theorem cur_is {m : Mach} {q : Nat} (R : Reached p X H0 m) (r : Running p m q) : num m.h (p + 131124) = q := by
  obtain ⟨S, K, I, _⟩ := R.inv
  exact (I.sys.num ext_cur).trans (I.running_iff.1 r).2
end
end MIR.Calls.Paging.Process.Trap.Entry.UserCode
#print axioms MIR.Calls.Paging.Process.Trap.Entry.UserCode.user_before
#print axioms MIR.Calls.Paging.Process.Trap.Entry.UserCode.user_still
#print axioms Many.Watched.does
#print axioms Many.Watched.ranks
