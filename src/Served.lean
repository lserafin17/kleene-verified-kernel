-- SPDX-License-Identifier: Apache-2.0
/-
  What the system calls for processes, memory and messages do (0 to 4), each with everything that is as it was before, and for any number of steps afterwards.

  Trap.lean has the most important parts: `call_maps`, `call_delivers`, `call_publishes`, `call_starts`.  They say what is new; not for each of them what stays, and what happens when the answer isn't 0.  And they speak about the moment when `trap` returns;
  a program sees the state in which it runs again, or in which the receiver of its message or the process that it has started runs for the first time.  Here is what is needed for that, on the machine of UserCode.lean and on bytes.

    Part 1  each service, with all that stays (`maps_all`, `publishes_all`, `opens_all`, `sends_all`, `sends_works`, `launches_all`); and a window for one process only, whose message arrives at its first try (`heard_at_last`)
    Part 2  what stays of a process that does nothing: its window too (`away_window`)
    Part 3  paths of the machine of UserCode.lean on which some processes don't run, from a call of the kernel on, or from any moment (`user_called`, `user_rests`, `user_waits`)
    Part 4  the page tables of any process, not only of the one that runs, as bytes (`sight_same`, `lacks_same`)
    Part 5  an example: in the running system there are states with all the hypotheses of `sends_works`, and the word arrives (`message_there`), also in a window that only the sender may use (`admitted_there`); then the other one learns who has sent it (`sender_there`); and a knock arrives (`knocker_there`)

  asm/Serves.lean carries all this to the kernel in the finished file.
-/
import Turns
import OneCpu
open FailKAT
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace MIR.Calls.Paging
open MIR X86

/-! ## Part 1. Each service, with all that stays -/
/-- **What a program sees after `map` has given it a page**: at the page zeros, for reading and either for writing or for executing, and everything else as before -/
theorem Mapped.view {own m s va wr own' m'} (M : Mapped own m s va wr 0 own' m') (G : Good own m) (S : Space own s) (X va' a) :
    uread (phys X m') (s + 4096) va' a = if va' / 4096 = va / 4096 then (if a = .write ∧ wr = false ∨ a = .exec ∧ wr = true then none else some 0) else uread (phys X m) (s + 4096) va' a := by
  obtain ⟨E, _, ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hv, un, g, hg, n, og, z, W⟩⟩ := M
  · cases h
  · cases h
  · cases h
  have lo : va' / 4096 = va / 4096 → va' < 2 ^ 47 := fun h => by omega
  by_cases c : va' / 4096 = va / 4096
  · rw [if_pos c]
    have w := W X s va' S (low_ix (lo c))
    rw [if_pos ⟨rfl, by omega⟩] at w
    unfold uread user
    rw [w, if_pos (.inl (Nat.div_eq_of_lt (lo c)))]
    have ek : ((g + 4096) * 4096 + va' % 4096) / 8 = 2097152 + (g * 512 + va' % 4096 / 8) := by omega
    cases a <;> cases wr <;> simp [page, ek, phys_in (show g * 512 + va' % 4096 / 8 < 131072 by omega), z _ (show va' % 4096 / 8 < 512 by omega)]
  · rw [if_neg c]
    by_cases ca : canon va'
    · refine Process.walk_view G E S fun nk => ?_
      rw [W X s va' S nk, if_neg fun h => ?_]
      have h := h.2
      unfold canon at ca; omega
    · unfold uread user; rw [if_neg ca, if_neg ca]; rfl
/-- with any other answer nothing has changed -/
theorem Mapped.view_same {own m s va wr r own' m'} (M : Mapped own m s va wr r own' m') (G : Good own m) (S : Space own s) (n : r ≠ 0) (X va' a) :
    uread (phys X m') (s + 4096) va' a = uread (phys X m) (s + 4096) va' a := by
  obtain ⟨E, _, ⟨_, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨h, _⟩⟩ := M
  · exact Process.walk_view G E S (h X _ _ S)
  · exact Process.walk_view G E S (h X _ _ S)
  · exact Process.walk_view G E S (h X _ _ S)
  · exact absurd h n
namespace Process.Trap
section
variable {p : Nat} {X : PMem} {H0 : Heap Val} {s s' : Mach}
/-- the window of process `q`: where it is, and how many words -/
def buf (p : Nat) (h : Heap Val) (q : Nat) : Nat := num h (p + 131092 + q)
def len (p : Nat) (h : Heap Val) (q : Nat) : Nat := num h (p + 131108 + q)
/-- **Service 1, a page.**  If the answer is 0, the program found nothing at the address, in no way; now there is a page of zeros, which it can read, and also write if it has asked for that (`s.r 4`), and else execute.  Everything else is as it was, and all of it is with any other answer.  No window changes. -/
theorem maps_all (R : Reached p X H0 s) {q} (r : Running p s q) (low : s.r 16 < 2 ^ 47) (H : Step p s (.trap 0) s') (nr : s.r 0 = 1) :
    (reg p s' q 0 = 0 → s.r 5 < 2 ^ 47 ∧ (∀ a, sees p s q (s.r 5) a = none) ∧
      ∀ va a, sees p s' q va a = if va / 4096 = s.r 5 / 4096 then (if a = .write ∧ s.r 4 = 0 ∨ a = .exec ∧ s.r 4 ≠ 0 then none else some 0) else sees p s q va a) ∧
    (reg p s' q 0 ≠ 0 → ∀ va a, sees p s' q va a = sees p s q va a) ∧ ∀ q', q' < 16 → buf p s'.h q' = buf p s.h q' ∧ len p s'.h q' = len p s.h q' := by
  obtain ⟨S, K, I, _⟩ := R.inv
  obtain ⟨S', K1, n, I', eX, l, _, A, _⟩ := I.served r low (by omega) H
  obtain ⟨T, G⟩ := I.sys.good
  rw [nr] at A
  have l' := (A.live l).1
  have rt := (A.live l).2
  have win : S'.buf = S.buf ∧ S'.len = S.len := by
    rcases A with ⟨h, _⟩ | ⟨_, _, _, rfl⟩ | ⟨_, A⟩
    · omega
    · exact ⟨rfl, rfl⟩
    · rcases (show Mmapped S q _ _ _ S' from A) with ⟨_, rfl, _⟩ | ⟨_, _, e2, e3, _⟩
      · exact ⟨rfl, rfl⟩
      · exact ⟨e2, e3⟩
  refine ⟨fun ok => ?_, fun ne va a => ?_, fun q' h => ?_⟩
  · rw [ok] at A
    have A : Mmapped S q _ _ 0 S' := A.served (.inr (by decide))
    rcases A with ⟨e, _⟩ | ⟨_, _, _, _, M⟩
    · cases e
    have hv : s.r 5 < 2 ^ 47 ∧ ∀ X, walk (phys X S.m) 4 (S.root q - 1 + 4096) (s.r 5) = none := by
      rcases M.2.2 with ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨_, h, un, _⟩
      · cases e
      · cases e
      · cases e
      · exact ⟨h, un⟩
    refine ⟨hv.1, fun a => ?_, fun va a => ?_⟩
    · rw [I.sees l]; unfold St.view uread; rw [user_none (hv.2 _)]; rfl
    · rw [I.sees l, I'.sees l', eX]
      unfold St.view; rw [rt, M.view G (T.space q l)]
      by_cases c : s.r 4 = 0 <;> simp [c]
  · rw [I'.sees l', I.sees l, eX]
    unfold St.view; rw [rt]
    rcases A with ⟨h, _⟩ | ⟨_, _, _, rfl⟩ | ⟨_, A⟩
    · omega
    · rfl
    · rcases (show Mmapped S q _ _ _ S' from A) with ⟨_, rfl, _⟩ | ⟨_, _, _, _, M⟩
      · rfl
      · exact M.view_same G (T.space q l) (by omega) _ _ _
  · unfold buf len
    rw [I'.sys.buf h, I.sys.buf h, I'.sys.len h, I.sys.len h, win.1, win.2]; exact ⟨rfl, rfl⟩
/-- **Service 4, a page to execute**: `call_publishes`; and with any other answer everything is as it was.  No window changes. -/
theorem publishes_all (R : Reached p X H0 s) {q} (r : Running p s q) (low : s.r 16 < 2 ^ 47) (H : Step p s (.trap 0) s') (nr : s.r 0 = 4) :
    (reg p s' q 0 = 0 → s.r 5 < 2 ^ 47 ∧ (∀ a, sees p s q (s.r 5) a = none) ∧ ∃ v : Nat → Nat, (∀ a, a / 4096 = s.r 4 / 4096 → sees p s q a = some (v (a % 4096 / 8))) ∧
      ∀ va a, sees p s' q va a = if va / 4096 = s.r 5 / 4096 then (if a = .write then none else some (v (va % 4096 / 8))) else sees p s q va a) ∧
    (reg p s' q 0 ≠ 0 → ∀ va a, sees p s' q va a = sees p s q va a) ∧ ∀ q', q' < 16 → buf p s'.h q' = buf p s.h q' ∧ len p s'.h q' = len p s.h q' := by
  obtain ⟨S, K, I, _⟩ := R.inv
  obtain ⟨S', K1, n, I', eX, l, _, A, _⟩ := I.served r low (by omega) H
  obtain ⟨T, G⟩ := I.sys.good
  rw [nr] at A
  have l' := (A.live l).1
  have rt := (A.live l).2
  have win : S'.buf = S.buf ∧ S'.len = S.len := by
    rcases A with ⟨h, _⟩ | ⟨_, _, _, rfl⟩ | ⟨_, A⟩
    · omega
    · exact ⟨rfl, rfl⟩
    · rcases (show Published S q _ _ _ S' from A) with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, _, e2, e3, _⟩
      · exact ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
      · exact ⟨e2, e3⟩
  refine ⟨fun ok => ?_, fun ne va a => ?_, fun q' h => ?_⟩
  · refine ⟨?_, fun a => ?_, (call_publishes R r low H nr ok).2⟩
    all_goals
      rw [ok] at A
      have A : Published S q _ _ 0 S' := A.served (.inr (by decide))
      rcases A with ⟨e, _⟩ | ⟨e, _⟩ | ⟨_, _, _, _, ⟨e, _⟩ | ⟨_, v, _, L⟩⟩
      · cases e
      · cases e
      · exact absurd rfl e
    · exact L.2.2.1
    · rw [I.sees l]; unfold St.view uread; rw [user_none (L.2.2.2.1 _)]; rfl
  · rw [I'.sees l', I.sees l, eX]
    unfold St.view; rw [rt]
    rcases A with ⟨h, _⟩ | ⟨_, _, _, rfl⟩ | ⟨_, A⟩
    · omega
    · rfl
    · rcases (show Published S q _ _ _ S' from A) with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, _, _, _, ⟨_, M⟩ | ⟨e, _⟩⟩
      · rfl
      · rfl
      · exact M.view_same G (T.space q l) (by omega) _ _ _
      · exact absurd (Int.ofNat.inj e) ne
  · unfold buf len
    rw [I'.sys.buf h, I.sys.buf h, I'.sys.len h, I.sys.len h, win.1, win.2]; exact ⟨rfl, rfl⟩
/-- **Service 2, a window for a message.**  The answer is 0 exactly if the address is good and the window has at most 512 words; then this is the window of the program from now on.  Else its window is as it was.  Its memory is as it was in any case, and nobody else's window changes. -/
theorem opens_all (R : Reached p X H0 s) {q} (r : Running p s q) (low : s.r 16 < 2 ^ 47) (H : Step p s (.trap 0) s') (nr : s.r 0 = 2) :
    (reg p s' q 0 = 0 ↔ s.r 5 < 2 ^ 47 ∧ s.r 5 % 8 = 0 ∧ s.r 4 ≤ 512) ∧ (reg p s' q 0 = 0 → buf p s'.h q = s.r 5 ∧ len p s'.h q = s.r 4) ∧ (reg p s' q 0 ≠ 0 → buf p s'.h q = buf p s.h q ∧ len p s'.h q = len p s.h q) ∧
    (∀ va a, sees p s' q va a = sees p s q va a) ∧ ∀ q', q' < 16 → q' ≠ q → buf p s'.h q' = buf p s.h q' ∧ len p s'.h q' = len p s.h q' := by
  obtain ⟨S, K, I, _⟩ := R.inv
  obtain ⟨S', K1, n, I', eX, l, _, A, _⟩ := I.served r low (by omega) H
  rw [nr] at A
  have l' := (A.live l).1
  have A : Opened S q _ _ _ S' := A.served (.inl (by decide))
  unfold buf len
  have wins : ∀ q', q' < 16 → num s'.h (p + 131092 + q') = S'.buf q' ∧ num s.h (p + 131092 + q') = S.buf q' ∧ num s'.h (p + 131108 + q') = S'.len q' ∧ num s.h (p + 131108 + q') = S.len q' := fun q' h => ⟨I'.sys.buf h, I.sys.buf h, I'.sys.len h, I.sys.len h⟩
  have wq := wins q l.1
  rcases A with ⟨_, _, h⟩ | ⟨e, rfl, _, h⟩ | ⟨e, rfl, _, h⟩ | ⟨e, _, h1, h2, rfl⟩
  · exact absurd l h
  · refine ⟨⟨fun h => by omega, fun h' => ?_⟩, fun h => by omega, fun _ => ⟨wq.1.trans wq.2.1.symm, wq.2.2.1.trans wq.2.2.2.symm⟩, fun va a => ?_, fun q' h _ => ?_⟩
    · unfold BadAddr at h; omega
    · rw [I'.sees l', I.sees l, eX]
    · have w := wins q' h; exact ⟨w.1.trans w.2.1.symm, w.2.2.1.trans w.2.2.2.symm⟩
  · refine ⟨⟨fun h => by omega, fun h' => by omega⟩, fun h => by omega, fun _ => ⟨wq.1.trans wq.2.1.symm, wq.2.2.1.trans wq.2.2.2.symm⟩, fun va a => ?_, fun q' h _ => ?_⟩
    · rw [I'.sees l', I.sees l, eX]
    · have w := wins q' h; exact ⟨w.1.trans w.2.1.symm, w.2.2.1.trans w.2.2.2.symm⟩
  · refine ⟨⟨fun _ => ?_, fun _ => by omega⟩, fun _ => ⟨wq.1.trans (upd_same _ _ _), wq.2.2.1.trans (upd_same _ _ _)⟩, fun h => by omega, fun va a => ?_, fun q' h ne => ?_⟩
    · unfold BadAddr at h1; omega
    · rw [I'.sees l', I.sees l, eX]; rfl
    · have w := wins q' h
      exact ⟨w.1.trans ((upd_ne _ _ ne).trans w.2.1.symm), w.2.2.1.trans ((upd_ne _ _ ne).trans w.2.2.2.symm)⟩
/-- **Service 3, a message.**  The program sends `n = s.r 3` words at `src = s.r 4` to the process `to = s.r 5`, another one.  Whatever the answer is, its own memory is as it was, and no window but the receiver's changes.  If the answer is 0, the receiver is there, `n` isn't 0, its window was large enough, and it is
    closed now; the receiver finds in the first `n` words of it what the sender has in its words; and everything else is as it was for the receiver, its registers too. -/
theorem sends_all (R : Reached p X H0 s) {q} (r : Running p s q) (low : s.r 16 < 2 ^ 47) (H : Step p s (.trap 0) s') (nr : s.r 0 = 3) (ne : s.r 5 ≠ q) :
    (∀ va a, sees p s' q va a = sees p s q va a) ∧ (∀ q', q' < 16 → q' ≠ s.r 5 → buf p s'.h q' = buf p s.h q' ∧ len p s'.h q' = len p s.h q') ∧
    (reg p s' q 0 = 0 → live p s.h (s.r 5) ∧ live p s'.h (s.r 5) ∧ 0 < s.r 3 ∧ s.r 3 ≤ len p s.h (s.r 5) ∧ len p s'.h (s.r 5) = 0 ∧
      (∀ i, i < s.r 3 → sees p s q (s.r 4 + 8 * i) ≠ none ∧ sees p s' (s.r 5) (buf p s.h (s.r 5) + 8 * i) = sees p s q (s.r 4 + 8 * i)) ∧
      (∀ va a, Outside (buf p s.h (s.r 5)) (s.r 3) va → sees p s' (s.r 5) va a = sees p s (s.r 5) va a) ∧ ∀ i, i < 18 → reg p s' (s.r 5) i = reg p s (s.r 5) i) := by
  by_cases b : Refused p s q (s.r 5)
  · -- it is refused, since the receiver takes messages from somebody else only
    obtain ⟨e, _, _, k⟩ := call_refused R r low H nr b
    obtain ⟨S, K, I, _⟩ := R.inv
    obtain ⟨K1, n, I', _⟩ := I.refuses r low H nr b
    unfold buf len
    exact ⟨((k q).2 r.1).2.2.2, fun q' h _ => ⟨(I'.sys.buf h).trans (I.sys.buf h).symm, (I'.sys.len h).trans (I.sys.len h).symm⟩, fun h => by omega⟩
  obtain ⟨S, K, I, _⟩ := R.inv
  obtain ⟨S', K1, n, I', eX, l, _, A, _⟩ := I.served r low (by omega) H fun _ => b
  obtain ⟨T, G⟩ := I.sys.good
  rw [nr] at A
  have l' := (A.live l).1
  have A : Sent S q _ _ _ _ S' := A.served (.inl (by decide))
  have B := A
  have wins : ∀ q', q' < 16 → num s'.h (p + 131092 + q') = S'.buf q' ∧ num s.h (p + 131092 + q') = S.buf q' ∧ num s'.h (p + 131108 + q') = S'.len q' ∧ num s.h (p + 131108 + q') = S.len q' := fun q' h => ⟨I'.sys.buf h, I.sys.buf h, I'.sys.len h, I.sys.len h⟩
  rcases B with ⟨e, rfl, _⟩ | ⟨e, rfl, _⟩ | ⟨e, rfl, _⟩ | ⟨lm, lt, _, n0, hn, m', rfl, j, hj, U, z⟩
  · exact ⟨fun va a => by rw [I'.sees l', I.sees l, eX], fun q' h _ => ⟨(wins q' h).1.trans (wins q' h).2.1.symm, (wins q' h).2.2.1.trans (wins q' h).2.2.2.symm⟩, fun h => by omega⟩
  · exact ⟨fun va a => by rw [I'.sees l', I.sees l, eX], fun q' h _ => ⟨(wins q' h).1.trans (wins q' h).2.1.symm, (wins q' h).2.2.1.trans (wins q' h).2.2.2.symm⟩, fun h => by omega⟩
  · exact ⟨fun va a => by rw [I'.sees l', I.sees l, eX], fun q' h _ => ⟨(wins q' h).1.trans (wins q' h).2.1.symm, (wins q' h).2.2.1.trans (wins q' h).2.2.2.symm⟩, fun h => by omega⟩
  · obtain ⟨m1, em, _, _, Rd, D⟩ := ucopy_effect G (T.space q lm) (T.space _ lt) j _ (U s.X)
    have df : S.root q - 1 ≠ S.root (s.r 5) - 1 := T.other lm lt ne
    refine ⟨fun va a => ?_, fun q' h ne' => ⟨(wins q' h).1.trans (wins q' h).2.1.symm, (wins q' h).2.2.1.trans ((upd_ne _ _ ne').trans (wins q' h).2.2.2.symm)⟩, fun ok => ?_⟩
    · rw [I'.sees l', I.sees l, eX]
      show uread (phys s.X m') _ va a = _
      rw [em]; exact Rd _ (T.space q lm) va a (.inl df)
    · obtain rfl : j = s.r 3 := by rcases z with z | z | z <;> omega
      have lt' : St.live { S with m := m', len := upd S.len (s.r 5) 0 } (s.r 5) := lt
      have w := wins _ lt.1
      refine ⟨I.live.2 lt, I'.live.2 lt', n0, by unfold len; rw [w.2.2.2]; exact hn, by unfold len; rw [w.2.2.1]; exact upd_same _ _ _, fun i hi => ?_, fun va a o => ?_, fun i hi => ?_⟩
      · obtain ⟨v, a, b⟩ := D df i hi
        have a : sees p s q (s.r 4 + 8 * i) = some v := (I.sees l _ _).trans a
        refine ⟨by rw [a]; nofun, ?_⟩
        rw [a]; unfold buf; rw [w.2.1, I'.sees lt', eX]
        show uread (phys s.X m') _ _ _ = _
        rw [em]; exact b
      · unfold buf at o; rw [w.2.1] at o
        rw [I'.sees lt', I.sees lt, eX]
        show uread (phys s.X m') _ va a = _
        rw [em]
        have al := (T.win _ lt.1).2.1
        exact Rd _ (T.space _ lt) va a (.inr fun i hi => by unfold Outside at o; omega)
      · have nr : ¬ Running p s (s.r 5) := fun h => ne ((I.running_iff.1 h).2.symm.trans (I.running_iff.1 r).2)
        exact (undisturbed R (I.live.2 lt) (.cons H (.inl nr) .nil)).2.2.1 i hi
/-- **A message that can be delivered is**: the receiver is there and doesn't take messages from somebody else only (`Refused`), its window is large enough, and it can write there; the sender can read all of the message, which has at least one word and begins at an address divisible by 8.  Then the answer is 0. -/
theorem sends_works (R : Reached p X H0 s) {q} (r : Running p s q) (low : s.r 16 < 2 ^ 47) (H : Step p s (.trap 0) s') (nr : s.r 0 = 3) (ne : s.r 5 ≠ q) (lt : live p s.h (s.r 5)) (n0 : 0 < s.r 3) (n1 : s.r 3 ≤ len p s.h (s.r 5))
    (al : s.r 4 % 8 = 0) (hv : s.r 4 < 2 ^ 47) (rd : ∀ i, i < s.r 3 → sees p s q (s.r 4 + 8 * i) ≠ none) (wr : ∀ i, i < s.r 3 → sees p s (s.r 5) (buf p s.h (s.r 5) + 8 * i) .write ≠ none)
    (ad : ¬ Refused p s q (s.r 5)) : reg p s' q 0 = 0 := by
  obtain ⟨S, K, I, _⟩ := R.inv
  obtain ⟨S', K1, n, I', eX, l, _, A, _⟩ := I.served r low (by omega) H fun _ => ad
  obtain ⟨T, G⟩ := I.sys.good
  rw [nr] at A
  have A : Sent S q _ _ _ _ S' := A.served (.inl (by decide))
  have lt := I.live.1 lt
  unfold len at n1; rw [I.sys.len lt.1] at n1
  unfold buf at wr; rw [I.sys.buf lt.1] at wr
  have can : ∀ {M r va a}, uread M r va a ≠ none → canon va := fun h => Classical.not_not.1 fun c => h (by unfold uread user; rw [if_neg c]; rfl)
  rcases A with ⟨_, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨lm, _, _, _, hn, m', rfl, j, hj, U, z⟩
  · exact absurd ⟨l, lt⟩ h
  · unfold BadAddr at h; omega
  · omega
  · obtain ⟨m1, em, _, us, Rd, _⟩ := ucopy_effect G (T.space q lm) (T.space _ lt) j _ (U s.X)
    have l5 := (T.win _ lt.1).2.2
    have b5 := (T.win _ lt.1).1
    rcases z with z | ⟨_, jn, h⟩ | ⟨_, jn, h⟩
    · omega
    · have h0 := rd j jn
      rw [I.sees l] at h0
      have c := can h0
      refine absurd ((Rd _ (T.space q lm) _ _ (.inl (T.other lm lt ne))).symm.trans ?_) h0
      rw [← em]
      exact h.resolve_left (by unfold canon at c; omega) s.X
    · have h0 := wr j jn
      rw [I.sees lt] at h0
      have c := can h0
      have h := h.resolve_left (by unfold canon at c; omega) s.X
      rw [em, us _ (T.space _ lt)] at h
      refine absurd ?_ h0
      unfold St.view uread; rw [h]; rfl
/-- **Whoever is waited for is heard**, whatever all others do.  Process `q` has said that only process `c` may use its window (from `s0` to `s1`), and has opened it later (from `s2` to `s3`).  Then anything happens: the others may send to `q` as often and as fast as they can; but `q` doesn't end, doesn't open its window anew,
    and says nothing else about who may use it, and `c` hasn't used it (`Expects`).  Now `c` sends a message that isn't longer than the window, and can be read where it is and written where it goes.  The answer is 0: it has arrived, at the first try -/
theorem heard_at_last {s0 s1 s2 s3 : Mach} (R : Reached p X H0 s0) {q c} (ne : q ≠ c) (hc : c < 16) (H1 : Step p s0 (.trap 0) s1) (M : Admits p q c s0 (.trap 0) s1) (W1 : Unadmitted p q s1 s2) (H2 : Step p s2 (.trap 0) s3)
    (O : Opens p q s2 (.trap 0) s3) (W : Expects p q c s3 s) (r : Running p s c) (low : s.r 16 < 2 ^ 47) (H : Step p s (.trap 0) s') (nr : s.r 0 = 3) (to : s.r 5 = q) (n0 : 0 < s.r 3) (n1 : s.r 3 ≤ s2.r 4) (al : s.r 4 % 8 = 0) (hv : s.r 4 < 2 ^ 47)
    (rd : ∀ i, i < s.r 3 → sees p s c (s.r 4 + 8 * i) ≠ none) (wr : ∀ i, i < s.r 3 → sees p s q (s2.r 5 + 8 * i) .write ≠ none) : reg p s' c 0 = 0 := by
  have lq := M.2.1.1
  obtain ⟨R2, l2, k2⟩ := W1.keeps (R.next H1) (ends_itself R lq H1 M.stays).1
  have k2 := k2.trans ((keeper_step R lq H1 M.stays).1 c M)
  have k3 := ((keeper_step R2 l2 H2 O.stays).2 fun c' M' => by have := M'.2.2.1; have := O.2.2.1; omega).trans k2
  obtain ⟨_, b2, _⟩ := opens_all R2 O.2.1 O.2.2.2.1 H2 O.2.2.1
  obtain ⟨b, z⟩ := b2 O.2.2.2.2
  obtain ⟨R3, l, k, b', z'⟩ := stays_open W (R2.next H2) (ends_itself R2 l2 H2 O.stays).1 hc k3
  have b : buf p s.h q = s2.r 5 := b'.trans b
  have z : len p s.h q = s2.r 4 := z'.trans z
  exact sends_works R3 r low H nr (by rw [to]; exact ne) (by rw [to]; exact l) n0 (by rw [to, z]; exact n1) al hv rd (by rw [to, b]; exact wr) fun h => h.2.2 (by rw [to]; exact k)
/-- **Service 0, a new process**: `call_starts` says what it is; its window is closed.  For the caller everything is as it was, whatever the answer is, and no window changes. -/
theorem launches_all (R : Reached p X H0 s) {q} (r : Running p s q) (low : s.r 16 < 2 ^ 47) (H : Step p s (.trap 0) s') (nr : s.r 0 = 0) :
    (∀ va a, sees p s' q va a = sees p s q va a) ∧ (∀ q', q' < 16 → buf p s'.h q' = buf p s.h q' ∧ len p s'.h q' = len p s.h q') ∧ (reg p s' q 0 < 16 → len p s'.h (reg p s' q 0) = 0) := by
  obtain ⟨S, K, I, _⟩ := R.inv
  obtain ⟨S', K1, n, I', eX, l, _, A, _⟩ := I.served r low (by omega) H
  obtain ⟨T, G⟩ := I.sys.good
  rw [nr] at A
  have l' := (A.live l).1
  have rt := (A.live l).2
  have A : Launched S q _ _ _ S' := A.served (.inl (by decide))
  have key : (∀ va a, S'.view s.X q va a = S.view s.X q va a) ∧ S'.buf = S.buf ∧ S'.len = S.len := by
    have B := A
    unfold St.view; rw [rt]
    rcases B with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, _, e2, e3, E, Sm, _⟩ | ⟨_, _, i, f, _, _, _, _, e2, e3, E, Sm, _⟩
    · exact ⟨fun _ _ => rfl, rfl, rfl⟩
    · exact ⟨fun _ _ => rfl, rfl, rfl⟩
    · exact ⟨fun va a => walk_view G E (T.space q l) (Sm _ _ va (T.space q l)), e2, e3⟩
    · exact ⟨fun va a => walk_view G E (T.space q l) (Sm _ _ va (T.space q l)), e2, e3⟩
  refine ⟨fun va a => by rw [I'.sees l', I.sees l, eX]; exact key.1 va a, fun q' h => ?_, fun h => ?_⟩
  · unfold buf len
    rw [I'.sys.buf h, I.sys.buf h, I'.sys.len h, I.sys.len h, key.2.1, key.2.2]; exact ⟨rfl, rfl⟩
  · unfold len
    rw [I'.sys.len h, key.2.2]
    exact T.dead _ h (Classical.not_not.1 fun e => (A.new h).1 ⟨h, e⟩)

/-! ## Part 2. What stays of a process that does nothing -/
/-- its window stays where it is, and stays as it is or is closed -/
theorem away_window (R : Reached p X H0 s) {q : Nat} (l : live p s.h q) (A : Away p q s s') : buf p s'.h q = buf p s.h q ∧ (len p s'.h q = len p s.h q ∨ len p s'.h q = 0) := by
  obtain ⟨S, K, I, -⟩ := R.inv
  clear R
  induction A generalizing S K with
  | nil => exact ⟨rfl, .inl rfl⟩
  | @cons s a s1 s' m n _ ih =>
    have lS := I.live.1 l
    obtain ⟨S1, K1, I1, _, k, _, _⟩ := I.away lS m (n.imp (fun h e => h (I.running_iff.2 ⟨lS, e⟩)) id)
    have k0 := k (2 ^ 60) (.inr (by have := I.sys.good.1.win q lS.1; omega))
    have l1 : S1.live q := ⟨lS.1, by rw [k0.root]; exact lS.2⟩
    obtain ⟨a1, a2⟩ := ih (I1.live.2 l1) S1 K1 I1
    unfold buf len at *
    have e1 : num s1.h (p + 131092 + q) = num s.h (p + 131092 + q) := by rw [I1.sys.buf lS.1, I.sys.buf lS.1, k0.buf]
    have e2 : num s1.h (p + 131108 + q) = num s.h (p + 131108 + q) ∨ num s1.h (p + 131108 + q) = 0 := by rw [I1.sys.len lS.1, I.sys.len lS.1]; exact k0.len
    exact ⟨a1.trans e1, by omega⟩
/-- **Who has closed its window, stays noted** as long as it does nothing: nobody can use a window that is closed -/
theorem away_writer (R : Reached p X H0 s) {q : Nat} (l : live p s.h q) (z : len p s.h q = 0) (A : Away p q s s') : writer p s'.h q = writer p s.h q := by
  induction A with
  | nil => rfl
  | @cons s a s1 s' m n _ ih =>
    have no : Running p s q → a ≠ .trap 0 ∧ ∀ why, a = .trap why → ¬ Ended why s.r := fun r => by
      obtain ⟨b, lo⟩ := n.resolve_left fun h => h r
      exact ⟨fun e => by subst e; exact absurd (beat_iff.1 b) (by decide), fun why e => by subst e; exact tick ⟨beat_iff.1 b, lo⟩⟩
    have nq : ¬ Quits p q s a := fun ⟨r, w, e, E⟩ => (no r).2 w e E
    have nO : ¬ Opens p q s a s1 := fun h => (no h.2.1).1 h.1
    obtain ⟨S, K, I, _⟩ := R.inv
    refine (ih (R.next m) (ends_itself R l m nq).1 (shut_stays R l m nO z)).trans ((writer_step I l m nq).2.2 (fun h => ?_) nO)
    obtain ⟨c, M⟩ := sends_iff.1 h
    exact (mails_shuts R m M).1 z
/-- **Who has knocked stays noted**, whatever the others do, as long as the process doesn't run -/
theorem away_callers (R : Reached p X H0 s) {q c : Nat} (l : live p s.h q) (hc : c < 16) (A : Away p q s s') (b : (callers p s.h q).testBit c = true) : (callers p s'.h q).testBit c = true := by
  induction A with
  | nil => exact b
  | @cons s a s1 s' m n _ ih =>
    have no : Running p s q → a ≠ .trap 0 ∧ ∀ why, a = .trap why → ¬ Ended why s.r := fun r => by
      obtain ⟨b, lo⟩ := n.resolve_left fun h => h r
      exact ⟨fun e => by subst e; exact absurd (beat_iff.1 b) (by decide), fun why e => by subst e; exact tick ⟨beat_iff.1 b, lo⟩⟩
    have nq : ¬ Quits p q s a := fun ⟨r, w, e, E⟩ => (no r).2 w e E
    have nH : ¬ Heeds p q s a := fun h => (no h.2.1).1 h.1
    obtain ⟨S, K, I, _⟩ := R.inv
    obtain ⟨h1, h2⟩ := (callers_step I l m nq).2 c hc
    refine ih (R.next m) (ends_itself R l m nq).1 ?_
    by_cases k : Knocks p c q s a
    · exact h1 k
    · exact (h2 k nH).trans b
/-- a process that does nothing neither ends nor calls the kernel -/
theorem idle_calls {q a} (n : ¬ Running p s q ∨ Beat a ∧ s.r 16 < 2 ^ 47) : ¬ Quits p q s a ∧ (Running p s q → a ≠ .trap 0) := by
  have no : Running p s q → a ≠ .trap 0 ∧ ∀ why, a = .trap why → ¬ Ended why s.r := fun r => by
    obtain ⟨b, lo⟩ := n.resolve_left fun h => h r
    exact ⟨fun e => by subst e; exact absurd (beat_iff.1 b) (by decide), fun why e => by subst e; exact tick ⟨beat_iff.1 b, lo⟩⟩
  exact ⟨fun ⟨r, w, e, E⟩ => (no r).2 w e E, fun r => (no r).1⟩
/-- **Who may use its window, only the process itself changes**: as long as it doesn't run, whatever the others do, it is as it was -/
theorem away_keeper (R : Reached p X H0 s) {q : Nat} (l : live p s.h q) (A : Away p q s s') : keeper p s'.h q = keeper p s.h q := by
  induction A with
  | nil => rfl
  | @cons s a s1 s' m n _ ih =>
    obtain ⟨nq, no⟩ := idle_calls n
    exact (ih (R.next m) (ends_itself R l m nq).1).trans ((keeper_step R l m nq).2 fun _ h => no h.2.1 h.1)
/-- **Everybody may use the window of a new process**, until it says something else -/
theorem born_all (R : Reached p X H0 s) {q a} (n : ¬ live p s.h q) (H : Step p s a s') (l : live p s'.h q) : keeper p s'.h q = 16 := by
  obtain ⟨S, K, I, _⟩ := R.inv
  unfold keeper; rw [show num s'.h (p + 131125 + q) = 1 from mark_born I n H l]; rfl
/-- **Its name, and who has hailed it, nobody else changes** but by ending or by hailing it: as long as the process doesn't run, its name is as it was -/
theorem away_name (R : Reached p X H0 s) {q : Nat} (l : live p s.h q) (A : Away p q s s') : nameAt p s'.h q = nameAt p s.h q := by
  refine (name_stays R (?_ : Stays p q s s') l).2
  induction A with
  | nil => exact .nil
  | cons m n _ ih => exact .cons m (idle_calls n).1 (ih (R.next m) (ends_itself R l m (idle_calls n).1).1)
/-- a closed window excludes no address -/
theorem outside_closed (b va : Nat) : Outside b 0 va := by unfold Outside; omega
/-- **A process whose window is closed finds everything as it was**, however long the others run -/
theorem closed_undisturbed (R : Reached p X H0 s) {q : Nat} (l : live p s.h q) (z : len p s.h q = 0) (A : Away p q s s') : len p s'.h q = 0 ∧ ∀ va a, sees p s' q va a = sees p s q va a := by
  refine ⟨by have := (away_window R l A).2; omega, fun va a => (undisturbed R l A).2.2.2 va a ?_⟩
  unfold len at z; rw [z]; exact outside_closed _ _
end
end Process.Trap
end MIR.Calls.Paging

/-! ## Part 3. Paths on which some processes don't run -/
namespace MIR.Calls.Paging.Process.Trap.Entry.UserCode
open MIR X86
section
variable {u : ULay} {p : Nat} {X : PMem} {H0 : Heap Val} {pc : Nat} {m0 : Mach} {l : List Round} {o : List Io} {Q : Nat → Prop}
/-- none of the processes in `Q` runs.  (A condition on a step from `s`, in which a program runs) -/
def Idles (p : Nat) (Q : Nat → Prop) (s _ : Cpu) : Prop := ∀ q, Q q → ¬ Whose p s q
/-- while they don't run, they do nothing in Trap.lean -/
theorem keeps_idle {m1} : Keeps u p X H0 (Idles p Q) fun _ m => ∀ q, Q q → Away p q m1 m := by
  intro s m d s' w F us n A
  have nr : ∀ q, Q q → ¬ Running p m q := fun q h r => n q h (F.whose us.isUser r)
  exact ⟨fun _ _ st _ q h => away_snoc (A q h) st (.inl (nr q h)), fun _ _ _ _ _ T st q h => away_talks (A q h) (nr q h) (F.user.1 us.isUser) F.reached T st⟩
/-- **From any moment on**: a program runs, and later one runs again.  Every process that hasn't run in between has done nothing in Trap.lean. -/
theorem user_rests {s0 s m o' s0' s'} (H : Hist u p X H0 pc m0 l o (.code s0 s)) (F : Fine p X H0 s m) (md : s.mode = .user) (P : Along u p (Idles p Q) (.code s0 s) o' (.code s0' s')) (u' : s'.mode = .user) :
    ∃ m', Fine p X H0 s' m' ∧ ∀ q, Q q → Away p q m m' :=
  P.arrives (T := fun _ m' => ∀ q, Q q → Away p q m m') H (.here ⟨md, m, F, fun _ _ => .nil⟩) keeps_idle u'
/-- a step in which neither of the two runs -/
theorem waits_snoc {q c a} {m m1 m2 : Mach} (A : Expects p q c m m1) (H : Trap.Step p m1 a m2) (nq : ¬ Running p m1 q) (nc : ¬ Running p m1 c) : Expects p q c m m2 :=
  .step A H (fun h => nq h.1) (fun h => nq h.2.1) (fun _ h => nq h.2.1) fun h => nc h.2.1
/-- **While neither `q` nor `c` runs**, `q` waits for `c` in Trap.lean (`Expects`), whatever the others do -/
theorem user_waits {s0 s m o' s0' s' q c} (H : Hist u p X H0 pc m0 l o (.code s0 s)) (F : Fine p X H0 s m) (md : s.mode = .user) (P : Along u p (Idles p fun x => x = q ∨ x = c) (.code s0 s) o' (.code s0' s')) (u' : s'.mode = .user) :
    ∃ m', Fine p X H0 s' m' ∧ Expects p q c m m' :=
  P.arrives (T := fun _ m' => Expects p q c m m') H (.here ⟨md, m, F, .nil⟩) (fun s2 m2 d s3 w F2 us n A => by
    have nq : ¬ Running p m2 q := fun r => n q (.inl rfl) (F2.whose us.isUser r)
    have nc : ¬ Running p m2 c := fun r => n c (.inr rfl) (F2.whose us.isUser r)
    exact ⟨fun _ _ st _ => waits_snoc A st nq nc, fun _ _ _ _ _ T st => waits_snoc (waits_snoc A (T.step (F2.user.1 us.isUser) F2.reached.regs) nq nc) st nq nc⟩) u'
/-- **Whatever happens** between two moments at which a program runs, is a part of a history of Trap.lean -/
theorem user_goes {s0 s m o' s0' s'} (H : Hist u p X H0 pc m0 l o (.code s0 s)) (F : Fine p X H0 s m) (md : s.mode = .user) (P : Along u p (Idles p fun _ => False) (.code s0 s) o' (.code s0' s')) (u' : s'.mode = .user) :
    ∃ m', Fine p X H0 s' m' ∧ ∃ as, Life p m as m' :=
  P.arrives (T := fun _ m' => ∃ as, Life p m as m') H (.here ⟨md, m, F, _, .nil⟩) (fun s2 m2 d s3 w F2 us n ⟨as, L⟩ =>
    ⟨fun _ _ st _ => ⟨_, L.snoc st⟩, fun _ _ _ _ _ T st => ⟨_, (L.snoc (T.step (F2.user.1 us.isUser) F2.reached.regs)).snoc st⟩⟩) u'
/-- **From a call of the kernel on**: a program executes `int 128`, but not to read a character, and later some program runs.  Then `trap` has run once for the call, and since then every process that hasn't run has done nothing. -/
theorem user_called {s0 s s1 m o' s0' s'} (H : Hist u p X H0 pc m0 l o (.code s0 s)) (F : Fine p X H0 s m) (i : UStep u.int p s (.event (.int 128)) s1) (n8 : s.g 0 ≠ 8) (P : Along u p (Idles p Q) (.code s0 s1) o' (.code s0' s'))
    (u' : s'.mode = .user) : ∃ m1 m', Trap.Step p m (.trap 0) m1 ∧ Fine p X H0 s' m' ∧ ∀ q, Q q → Away p q m1 m' := by
  have md := i.isUser
  have L : Lead u p (Carries p X H0 (fun _ m' => ∃ m1, Trap.Step p m (.trap 0) m1 ∧ ∀ q, Q q → Away p q m1 m') []) (.code s0 s1) := event_carries H F i fun _ r' m1 T st => by
    obtain rfl := T.same fun a => n8 ((F.shows.r md 0 (by decide)).symm.trans a.2.1)
    exact ⟨m1, st, fun _ _ => .nil⟩
  obtain ⟨m', F', m1, H1, A⟩ := P.arrives (H.go (.user i)) L (fun s2 m2 d s3 w F2 us n ⟨m1, st1, A⟩ => by
    have k := keeps_idle (m1 := m1) s2 m2 d s3 w F2 us n A
    exact ⟨fun m' b st h => ⟨m1, st1, k.1 m' b st h⟩, fun e ed o1 r' m' T st => ⟨m1, st1, k.2 e ed o1 r' m' T st⟩⟩) u'
  exact ⟨m1, m', H1, F', A⟩
end
end MIR.Calls.Paging.Process.Trap.Entry.UserCode

/-! ## Part 4. The page tables of any process, as bytes -/
namespace OneCpu
open MIR X86 MIR.Calls.Paging MIR.Calls.Paging.Process MIR.Calls.Paging.Process.Trap MIR.Calls.Paging.Process.Trap.Entry MIR.Calls.Paging.Process.Trap.Entry.UserCode
section
variable {u : ULay} {p : Nat} {X : PMem} {H0 : Heap Val} {b : Proc} {c : Cpu} {m : Mach}
/-- the memory of bytes, as physical memory with the kernel's frames in it -/
theorem phys_same {S' : St} {K : Kt} (S : Same u p b c) (F : Fine p X H0 c m) (I : Inv p H0 m S' K) : tabs b.st.mem = phys (tabs b.st.mem) S'.m := funext fun k => by
  by_cases h : 2097152 ≤ k ∧ k < 2097152 + 131072
  · rw [S.tabs_in h, ← F.shows.h, I.sys.machine]; unfold phys; rw [if_pos h, if_pos h]
  · unfold phys; rw [if_neg h]
/-- **What any process finds at an address, by the page tables that are bytes in memory**, is what Trap.lean says; `user_same` is about the one that runs -/
theorem sight_same (S : Same u p b c) (F : Fine p X H0 c m) {q} (l : live p m.h q) (va a) : uread (tabs b.st.mem) (cr3 p m.h q) va a = sees p m q va a := by
  obtain ⟨S', K, I, _⟩ := F.inv
  have lv := I.live.1 l
  have Sq := I.sys.good.1.space _ lv
  rw [I.sees lv, I.sys.cr3 lv, phys_same S F I]
  unfold St.view uread
  rw [I.sys.good.2.user_congr (fun _ _ _ _ _ _ _ => rfl) Sq (tabs b.st.mem) m.X va a]
  cases e : user (phys (tabs b.st.mem) S'.m) (S'.root q - 1 + 4096) va a with
  | none => rfl
  | some pa =>
    obtain ⟨g, w, hg, _, rfl, _⟩ := I.sys.good.2.user_own Sq e
    refine congrArg some ?_
    unfold phys; dsimp only; rw [if_pos (by omega), if_pos (by omega)]
/-- **... and what a page would cost it** -/
theorem lacks_same (S : Same u p b c) (F : Fine p X H0 c m) {q} (l : live p m.h q) {va} (hv : va < 2 ^ 47) : lacking (tabs b.st.mem) 4 (cr3 p m.h q) va = costs p m q va := by
  obtain ⟨S', K, I, _⟩ := F.inv
  have lv := I.live.1 l
  rw [I.costs lv, I.sys.cr3 lv, phys_same S F I]
  exact (I.sys.good.2.need_eq (I.sys.good.1.space _ lv) _ hv).symm
end
end OneCpu
/-! ## Part 5. An example: a message does arrive -/
namespace MIR.Calls.Paging.Process.Trap
open MIR X86
section
variable {p : Nat} {X : PMem} {H0 : Heap Val} {s s' : Mach}
/-- for every process: it stays, awake if it was, with its memory, its window, who may use it, its count and its costs.  (Not: with its registers) -/
def Frozen (p : Nat) (s s' : Mach) : Prop := ∀ x, live p s.h x → live p s'.h x ∧ (awake p s x → awake p s' x) ∧ (∀ va a, sees p s' x va a = sees p s x va a) ∧ buf p s'.h x = buf p s.h x ∧ len p s'.h x = len p s.h x ∧
  frames p s'.h x = frames p s.h x ∧ (∀ va, costs p s' x va = costs p s x va) ∧ keeper p s'.h x = keeper p s.h x
theorem Frozen.trans {s s1 s2} (a : Frozen p s s1) (b : Frozen p s1 s2) : Frozen p s s2 := fun x l => by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := a x l
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := b x a1
  exact ⟨b1, b2 ∘ a2, fun va c => (b3 va c).trans (a3 va c), b4.trans a4, b5.trans a5, b6.trans a6, fun va => (b7 va).trans (a7 va), b8.trans a8⟩
theorem frozen_comp {r'} (H : Step p s (.comp r') s') : Frozen p s s' := by
  cases H; exact fun x l => ⟨l, id, fun _ _ => rfl, rfl, rfl, rfl, fun _ => rfl, rfl⟩
/-- the timer changes nothing of that -/
theorem frozen_timer (R : Reached p X H0 s) (low : s.r 16 < 2 ^ 47) (H : Step p s (.trap 1) s') : Frozen p s s' := fun x l => by
  have nq : ¬ Quits p x s (.trap 1) := fun ⟨_, w, e, E⟩ => tick (r := s.r) ⟨.inl rfl, low⟩ ((show w = 1 by injection e with e; exact e.symm) ▸ E)
  have aw : awake p s x → awake p s' x := fun w => sleeps_itself R l w H nq (fun h => absurd h.1 (by intro h; injection h with h; cases h))
  have kp := (keeper_step R l H nq).2 fun _ h => by have := h.1; injection this with h; cases h
  obtain ⟨S, K, I, _⟩ := R.inv
  obtain ⟨S', K1, n, I', eX, _, D, _, _⟩ := I.trap H
  have lS := I.live.1 l
  obtain rfl : S' = S := by
    rcases D with ⟨h, _⟩ | ⟨_, _, rfl, _⟩ | ⟨E, _⟩ | ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩
    · cases h.1
    · rfl
    · exact absurd E (tick ⟨.inl rfl, low⟩)
    all_goals rfl
  exact ⟨I'.live.2 lS, aw, fun va a => by rw [I'.sees lS, I.sees lS, eX], by unfold buf; rw [I'.sys.buf lS.1, I.sys.buf lS.1], by unfold len; rw [I'.sys.len lS.1, I.sys.len lS.1], by rw [I'.frames lS.1, I.frames lS.1], fun va => by rw [I'.costs lS, I.costs lS], kp⟩
theorem beats_frozen : ∀ (n : Nat) {s s' : Mach} {bs cs : List Act}, beats n = bs ++ cs → Life p s bs s' → Reached p X H0 s → Reached p X H0 s' ∧ Frozen p s s'
  | 0, s, s', bs, cs, h, L, R => by
    obtain rfl : bs = [] := (List.append_eq_nil_iff.1 h.symm).1
    cases L; exact ⟨R, fun x l => ⟨l, id, fun _ _ => rfl, rfl, rfl, rfl, fun _ => rfl, rfl⟩⟩
  | n + 1, s, s', bs, cs, h, L, R => by
    cases L with
    | nil => exact ⟨R, fun x l => ⟨l, id, fun _ _ => rfl, rfl, rfl, rfl, fun _ => rfl, rfl⟩⟩
    | @cons _ a s1 as _ m L =>
      injection h with e h
      subst e
      have R1 := R.next m
      have F1 := frozen_comp m
      cases L with
      | nil => exact ⟨R1, F1⟩
      | @cons _ a s2 as _ m' L =>
        injection h with e h
        subst e
        have r1 : s1.r = fun _ => 0 := by cases m; rfl
        obtain ⟨R2, F2⟩ := beats_frozen n h L (R1.next m')
        exact ⟨R2, (F1.trans (frozen_timer R1 (by rw [r1]; decide) m')).trans F2⟩
/-- whoever is awake gets its turn, and in the meantime nothing of that changes for anybody -/
theorem gets_turn_ (R : Reached p X H0 s) {x} (l : live p s.h x) (w : awake p s x) : ∃ s' bs cs, beats 15 = bs ++ cs ∧ Life p s bs s' ∧ Reached p X H0 s' ∧ Running p s' x ∧ Frozen p s s' := by
  obtain ⟨_, L⟩ := beats_live 15 R l
  obtain ⟨bs, cs, s2, h, L, r⟩ := turn R l w L (Nat.le_of_eq (beats_traps 15).symm)
  obtain ⟨R2, F⟩ := beats_frozen 15 h L R
  exact ⟨s2, bs, cs, h, L, R2, r, F⟩
theorem gets_turn (R : Reached p X H0 s) {x} (l : live p s.h x) (w : awake p s x) : ∃ s', Reached p X H0 s' ∧ Running p s' x ∧ Frozen p s s' := let ⟨s', _, _, _, _, h⟩ := gets_turn_ R l w; ⟨s', h⟩
/-- the registers for a call: rax, rdi, rsi and rdx, and an address in the lower half -/
def regs4 (a b c d : Nat) : Nat → Nat := fun i => if i = 0 then a else if i = 5 then b else if i = 4 then c else if i = 3 then d else 0
/-- **a program puts numbers into its registers and calls the kernel** -/
theorem calls_with_ (R : Reached p X H0 s) {x} (r : Running p s x) (a b c d : Nat) (h : a < 2 ^ 64 ∧ b < 2 ^ 64 ∧ c < 2 ^ 64 ∧ d < 2 ^ 64) (n6 : a ≠ 6) (n10 : a ≠ 10) :
    ∃ s1 s2, Step p s (.comp (regs4 a b c d)) s1 ∧ Reached p X H0 s1 ∧ Running p s1 x ∧ s1.r = regs4 a b c d ∧ s1.h = s.h ∧ Frozen p s s1 ∧ Step p s1 (.trap 0) s2 ∧ Reached p X H0 s2 ∧ ∀ y, live p s1.h y → live p s2.h y ∧ (awake p s1 y → awake p s2 y) := by
  have z : s.c ≠ 0 := fun z => halts_idle R z r.1 (live_able R r.1)
  have m : Step p s (.comp (regs4 a b c d)) { s with r := regs4 a b c d } := .comp z fun i _ => by
    unfold regs4
    repeat' split
    all_goals omega
  have R1 := R.next m
  obtain ⟨_, s2, H⟩ := trap_ends R1 z (why := 0) (by decide)
  have nq : ∀ y, ¬ Quits p y { s with r := regs4 a b c d } (.trap 0) := fun y ⟨_, w, e, E⟩ => goes_on (r := regs4 a b c d) (show 0 < 2 ^ 47 by decide) (show a ≠ 6 from n6) ((show w = 0 by injection e with e; exact e.symm) ▸ E)
  exact ⟨_, s2, m, R1, r, rfl, rfl, frozen_comp m, H, R1.next H, fun y l => ⟨(ends_itself R1 l H (nq y)).1, fun w => sleeps_itself R1 l w H (nq y) fun h => n10 h.2.2.1⟩⟩
theorem calls_with (R : Reached p X H0 s) {x} (r : Running p s x) (a b c d : Nat) (h : a < 2 ^ 64 ∧ b < 2 ^ 64 ∧ c < 2 ^ 64 ∧ d < 2 ^ 64) (n6 : a ≠ 6) (n10 : a ≠ 10) :
    ∃ s1 s2, Reached p X H0 s1 ∧ Running p s1 x ∧ s1.r = regs4 a b c d ∧ s1.h = s.h ∧ Frozen p s s1 ∧ Step p s1 (.trap 0) s2 ∧ Reached p X H0 s2 ∧ ∀ y, live p s1.h y → live p s2.h y ∧ (awake p s1 y → awake p s2 y) :=
  let ⟨s1, s2, _, k⟩ := calls_with_ R r a b c d h n6 n10; ⟨s1, s2, k⟩
/-- ... by steps in which nobody calls the kernel, and nobody ends; so a relation that such steps don't leave still holds -/
theorem beats_quiet {P : Mach → Mach → Prop} (nil : ∀ s, P s s) (step : ∀ {s s1 s2 a}, P s s1 → Step p s1 a s2 → a ≠ .trap 0 → (∀ q, ¬ Quits p q s1 a) → P s s2) :
    ∀ (n : Nat) {s0 s s' : Mach} {bs cs : List Act}, beats n = bs ++ cs → P s0 s → Life p s bs s' → P s0 s'
  | 0, s0, s, s', bs, cs, h, P0, L => by
    obtain rfl : bs = [] := (List.append_eq_nil_iff.1 h.symm).1
    cases L; exact P0
  | n + 1, s0, s, s', bs, cs, h, P0, L => by
    cases L with
    | nil => exact P0
    | @cons _ a s1 as _ m L =>
      injection h with e h
      subst e
      have r1 : s1.r = fun _ => 0 := by cases m; rfl
      have P1 := step P0 m nofun fun _ ⟨_, _, e, _⟩ => by cases e
      cases L with
      | nil => exact P1
      | @cons _ a s2 as _ m' L =>
        injection h with e h
        subst e
        refine beats_quiet nil step n h (step P1 m' (fun e => by injection e with e; cases e) fun _ ⟨_, w, e, E⟩ => ?_) L
        rw [r1] at E
        exact tick (r := fun _ => 0) ⟨.inl rfl, by decide⟩ ((show w = 1 by injection e with e; exact e.symm) ▸ E)
/-- **A window for one program only, and its message arrives, in the running system**, with all the hypotheses of `heard_at_last` and `sends_works`: the first program `q` starts another one, `c`; that one asks for a page, says that only `q` may use its window (service 14), and opens a window of one word in that page; and the
    first one sends it a word of the image.  The answer is 0, and the other one has the word. -/
theorem admitted_there (p : Nat) (X : PMem) (img : Nat → Nat) (h : ∀ i, i < 8192 → img i < 2 ^ 64) : ∃ s0 s1 s2 s3 s s' q c v, (Reached p X (image p img) s0 ∧ Step p s0 (.trap 0) s1 ∧ Admits p c q s0 (.trap 0) s1 ∧ Unadmitted p c s1 s2 ∧ Step p s2 (.trap 0) s3 ∧ Opens p c s2 (.trap 0) s3 ∧
      s2.r 5 = 4096 ∧ s2.r 4 = 1 ∧ Expects p c q s3 s) ∧ Reached p X (image p img) s ∧ Running p s q ∧ s.r = regs4 3 c 0 1 ∧ c ≠ q ∧ live p s.h c ∧ buf p s.h c = 4096 ∧ len p s.h c = 1 ∧
    Step p s (.trap 0) s' ∧ reg p s' q 0 = 0 ∧ sees p s q 0 = some v ∧ sees p s c 4096 = some 0 ∧ sees p s' c 4096 = some v := by
  obtain ⟨Im, _, j⟩ := image_only (p := p) h
  obtain ⟨_, ⟨s, B⟩, _⟩ := boot_safe (X := X) j Im (pc := 0) (by decide)
  obtain ⟨R, q, r, a, _, V⟩ := boot_runs B (by decide)
  have only : ∀ q', live p s.h q' → q' = q := fun q' l => by
    obtain ⟨S, K, i, _, _, Y, _, _, _, _, ⟨_, _, _, st, _⟩, _⟩ := B.booted (by decide)
    have e : ∀ q, live p s.h q → q = i := fun q l => ((st q).1 (Y.live.1 l)).resolve_left fun l => l.2 rfl
    rw [e q' l, e q r.1]
  have y : sees p s q 0 = some (img 0) := (V img Im 0 .read).trans (if_pos ⟨by decide, by decide, nofun⟩)
  -- the first program starts another one
  obtain ⟨s1, s2, R1, r1, e1, h1, F1, H1, R2, k1⟩ := calls_with R r 0 0 0 0 (by decide) (by decide) (by decide)
  have y1 : sees p s1 q (s1.r 4) ≠ none := by rw [(F1 q r.1).2.2.1, e1, show regs4 0 0 0 0 4 = 0 from rfl, y]; nofun
  have low1 : s1.r 16 < 2 ^ 47 := by rw [e1]; decide
  obtain ⟨l, f⟩ := (launch_works R1 r1 low1 H1 (by rw [e1]; rfl)).2 (by rw [e1]; decide) (by rw [e1]; decide) y1
    ⟨if q = 0 then 1 else 0, by split <;> decide, fun l => by rw [h1] at l; have := only _ l; split at this <;> omega⟩
  obtain ⟨n1, lc, _, _, x, _, W⟩ := call_starts R1 r1 low1 H1 (by rw [e1]; rfl) l
  have ne : reg p s2 q 0 ≠ q := fun e => n1 (by rw [e]; exact r1.1)
  have wc := born_awake R1 n1 H1 lc
  have yq : sees p s2 q 0 ≠ none := by rw [(launches_all R1 r1 low1 H1 (by rw [e1]; rfl)).1, (F1 q r.1).2.2.1, y]; nofun
  obtain ⟨lq, wq⟩ := k1 q r1.1
  have wq := wq (runs_awake R1 r1)
  rw [show s1.r 5 = 0 by rw [e1]; rfl] at W
  generalize reg p s2 q 0 = c at l f lc W ne wc
  have o1 : sees p s2 c 4096 = none := by rw [W, if_neg fun h => absurd h.1 (by decide)]
  have c1 : costs p s2 c 4096 ≤ 1 := costs_near R2 lc (va := 0) (a := .exec) (by decide) (by decide) (by rw [W, if_pos ⟨rfl, nofun⟩]; nofun)
  -- what others do doesn't take a page from it
  have other : ∀ {s s' : Mach}, Reached p X (image p img) s → Running p s c → Step p s (.trap 0) s' → live p s.h q → sees p s q 0 ≠ none → sees p s' q 0 ≠ none := fun R r H l y e =>
    y ((undisturbed_faults R l (.cons H (.inl fun r' => ne (((who_runs R fun z => halts_idle R z r.1 (live_able R r.1)).1 r).trans ((who_runs R fun z => halts_idle R z r.1 (live_able R r.1)).1 r').symm)) .nil) 0 .read).1 e)
  -- the new one asks for a page
  obtain ⟨s3, R3, r3, F3⟩ := gets_turn R2 lc wc
  obtain ⟨s4, s5, R4, r4, e4, h4, F4, H4, R5, k4⟩ := calls_with R3 r3 1 4096 1 0 (by decide) (by decide) (by decide)
  have F4 := F3.trans F4
  have low4 : s4.r 16 < 2 ^ 47 := by rw [e4]; decide
  have e45 : s4.r 5 = 4096 := by rw [e4]; rfl
  obtain ⟨_, _, a3, _, _, a6, a7, _⟩ := F4 c lc
  have g := call_gets R4 r4 low4 H4 (by rw [e4]; rfl) (by rw [e45]; decide) (by rw [e45, a3]; exact o1) (by rw [e45, a6, a7]; omega)
  obtain ⟨_, _, V4⟩ := (maps_all R4 r4 low4 H4 (by rw [e4]; rfl)).1 g
  rw [e45, show s4.r 4 = 1 by rw [e4]; rfl] at V4
  have z5 : sees p s5 c 4096 = some 0 := by rw [V4, if_pos rfl, if_neg (by decide)]
  have w5 : sees p s5 c 4096 .write ≠ none := by rw [V4, if_pos rfl, if_neg (by decide)]; nofun
  have yq := other R4 r4 H4 (F4 q lq).1 (by rw [(F4 q lq).2.2.1]; exact yq)
  obtain ⟨lc, wc⟩ := k4 c r4.1
  have wc := wc (runs_awake R4 r4)
  have wq := (k4 q (F4 q lq).1).2 ((F4 q lq).2.1 wq)
  have lq := (k4 q (F4 q lq).1).1
  -- and opens a window in it
  obtain ⟨t6, T6, q6, G6⟩ := gets_turn R5 lc wc
  obtain ⟨t7, t8, T7, q7, f7, g7, G7, J7, T8, j7⟩ := calls_with T6 q6 14 q 0 0 ⟨by decide, by have := r.1.1; omega, by decide, by decide⟩ (by decide) (by decide)
  have G7 := G6.trans G7
  have lot : t7.r 16 < 2 ^ 47 := by rw [f7]; show 0 < 2 ^ 47; decide
  have t75 : t7.r 5 = q := by rw [f7]; rfl
  obtain ⟨c0, _, _, _, ck⟩ := call_admits T7 q7 lot J7 (by rw [f7]; rfl)
  have c0 := c0 (.inr (by rw [t75]; exact (G7 q lq).1))
  have Ad : Admits p c q t7 (.trap 0) t8 := ⟨rfl, q7, by rw [f7]; rfl, by rw [t75]; exact Nat.min_eq_left (Nat.le_of_lt r.1.1), lot, c0⟩
  have yq := other T7 q7 J7 (G7 q lq).1 (by rw [(G7 q lq).2.2.1]; exact yq)
  have z5 : sees p t8 c 4096 = some 0 := by rw [((ck c).2 (G7 c lc).1).2.2.2, (G7 c lc).2.2.1]; exact z5
  have w5 : sees p t8 c 4096 .write ≠ none := by rw [((ck c).2 (G7 c lc).1).2.2.2, (G7 c lc).2.2.1]; exact w5
  have wc := (j7 c (G7 c lc).1).2 ((G7 c lc).2.1 wc)
  have lc := (j7 c (G7 c lc).1).1
  have wq := (j7 q (G7 q lq).1).2 ((G7 q lq).2.1 wq)
  have lq := (j7 q (G7 q lq).1).1
  obtain ⟨s6, b6, c6, hb6, L6, R6, r6, F6⟩ := gets_turn_ T8 lc wc
  have U6 : Unadmitted p c t8 s6 := beats_quiet (fun _ => .nil) (fun P m n nq => .step P m (nq c) fun _ h => n h.1) 15 hb6 .nil L6
  obtain ⟨s7, s8, m7, R7, r7, e7, h7, F7, H7, R8, k7⟩ := calls_with_ R6 r6 2 4096 1 0 (by decide) (by decide) (by decide)
  have F7 := F6.trans F7
  have U7 := U6.step m7 (fun ⟨_, _, e, _⟩ => nomatch e) fun _ h => nomatch h.1
  have low7 : s7.r 16 < 2 ^ 47 := by rw [e7]; decide
  obtain ⟨b1, b2, _, b4, _⟩ := opens_all R7 r7 low7 H7 (by rw [e7]; rfl)
  rw [show s7.r 5 = 4096 by rw [e7]; rfl, show s7.r 4 = 1 by rw [e7]; rfl] at b1 b2
  obtain ⟨wa, wl⟩ := b2 (b1.2 (by decide))
  have Op : Opens p c s7 (.trap 0) s8 := ⟨rfl, r7, by rw [e7]; rfl, low7, b1.2 (by decide)⟩
  have yq := other R7 r7 H7 (F7 q lq).1 (by rw [(F7 q lq).2.2.1]; exact yq)
  have z8 : sees p s8 c 4096 = some 0 := by rw [b4, (F7 c lc).2.2.1]; exact z5
  have w8 : sees p s8 c 4096 .write ≠ none := by rw [b4, (F7 c lc).2.2.1]; exact w5
  have lc := (k7 c r7.1).1
  have wq := (k7 q (F7 q lq).1).2 ((F7 q lq).2.1 wq)
  have lq := (k7 q (F7 q lq).1).1
  -- the first one sends
  obtain ⟨s9, b9, c9, hb9, L9, R9, r9, F9⟩ := gets_turn_ R8 lq wq
  have E9 : Expects p c q s8 s9 := beats_quiet (fun _ => .nil) (fun P m n nq => .step P m (nq c) (fun h => n h.1) (fun _ h => n h.1) fun h => n h.1) 15 hb9 .nil L9
  obtain ⟨sa, sb, ma, Ra, ra, ea, ha, Fa, Ha, _⟩ := calls_with_ R9 r9 3 c 0 1 ⟨by decide, by omega, by decide, by decide⟩ (by decide) (by decide)
  have Fa := F9.trans Fa
  have Ea := E9.step ma (fun ⟨_, _, e, _⟩ => nomatch e) (fun h => nomatch h.1) (fun _ h => nomatch h.1) fun h => nomatch h.1
  have lowa : sa.r 16 < 2 ^ 47 := by rw [ea]; show 0 < 2 ^ 47; decide
  obtain ⟨la, _, d3, d4, d5, _⟩ := Fa c lc
  have x5 : sa.r 5 = c := by rw [ea]; rfl
  have x4 : sa.r 4 = 0 := by rw [ea]; rfl
  have x3 : sa.r 3 = 1 := by rw [ea]; rfl
  have yq : sees p sa q 0 ≠ none := by rw [(Fa q lq).2.2.1]; exact yq
  have A := sends_all Ra ra lowa Ha (by rw [ea]; rfl) (by rw [x5]; exact ne)
  have B := heard_at_last T7 ne r.1.1 J7 Ad U7 H7 Op Ea ra lowa Ha (by rw [ea]; rfl) x5
  rw [x5, x4, x3, d4, d5, wa, wl] at A
  rw [x4, x3, show s7.r 5 = 4096 by rw [e7]; rfl, show s7.r 4 = 1 by rw [e7]; rfl] at B
  have ok := B (by decide) (by decide) (by decide) (by decide)
    (fun i hi => by obtain rfl : i = 0 := by omega
                    exact yq)
    (fun i hi => by obtain rfl : i = 0 := by omega
                    rw [d3]; exact w8)
  have m := (A.2.2 ok).2.2.2.2.2.1 0 (by decide)
  obtain ⟨v, ev⟩ := Option.ne_none_iff_exists'.1 yq
  exact ⟨t7, t8, s7, s8, sa, sb, q, c, v, ⟨T7, J7, Ad, U7, H7, Op, by rw [e7]; rfl, by rw [e7]; rfl, Ea⟩, Ra, ra, ea, ne, la, d4.trans wa, d5.trans wl, Ha, ok, ev, (d3 _ _).trans z8, m.2.trans ev⟩
/-- **Messages arrive, in the running system**, with all the hypotheses of `sends_works` -/
theorem message_there (p : Nat) (X : PMem) (img : Nat → Nat) (h : ∀ i, i < 8192 → img i < 2 ^ 64) : ∃ s s' q c v, Reached p X (image p img) s ∧ Running p s q ∧ s.r = regs4 3 c 0 1 ∧ c ≠ q ∧ live p s.h c ∧ buf p s.h c = 4096 ∧ len p s.h c = 1 ∧
    Step p s (.trap 0) s' ∧ reg p s' q 0 = 0 ∧ sees p s q 0 = some v ∧ sees p s c 4096 = some 0 ∧ sees p s' c 4096 = some v :=
  let ⟨_, _, _, _, s, s', q, c, v, _, h⟩ := admitted_there p X img h
  ⟨s, s', q, c, v, h⟩
/-- while the programs only compute and the timer ticks, nothing happens to a window -/
theorem beats_untouched {q : Nat} : ∀ (n : Nat) {s s' : Mach} {bs cs : List Act}, beats n = bs ++ cs → Life p s bs s' → Untouched p q s s'
  | 0, s, s', bs, cs, h, L => by
    obtain rfl : bs = [] := (List.append_eq_nil_iff.1 h.symm).1
    cases L; exact .nil
  | n + 1, s, s', bs, cs, h, L => by
    have glue : ∀ {s1 s2 : Mach} {a}, Step p s1 a s2 → ¬ Quits p q s1 a → a ≠ .trap 0 → ∀ {s3}, Untouched p q s2 s3 → Untouched p q s1 s3 := fun m n0 n1 s3 U => by
      induction U with
      | nil => exact .step .nil m n0 (fun h => n1 h.1) fun h => n1 h.1
      | step _ st a b c ih => exact .step ih st a b c
    cases L with
    | nil => exact .nil
    | @cons _ a s1 as _ m L =>
      injection h with e h
      subst e
      have r1 : s1.r = fun _ => 0 := by cases m; rfl
      refine glue m (fun ⟨_, _, e, _⟩ => by cases e) nofun ?_
      cases L with
      | nil => exact .nil
      | @cons _ a s2 as _ m' L =>
        injection h with e h
        subst e
        refine glue m' (fun ⟨_, w, e, E⟩ => ?_) (fun e => by injection e with e; cases e) (beats_untouched n h L)
        rw [r1] at E
        exact tick (r := fun _ => 0) ⟨.inl rfl, by decide⟩ ((show w = 1 by injection e with e; exact e.symm) ▸ E)
/-- **... and the receiver learns who has sent it**: in the running system there are states with all the hypotheses of `tells_sender`.  After the message of `message_there` the other program gets its turn, asks with service 11, and finds the number of the first one -/
theorem sender_there (p : Nat) (X : PMem) (img : Nat → Nat) (h : ∀ i, i < 8192 → img i < 2 ^ 64) : ∃ s0 s1 s s' q c, Reached p X (image p img) s0 ∧ Step p s0 (.trap 0) s1 ∧ Mails p q c s0 (.trap 0) s1 ∧ c ≠ q ∧ Reached p X (image p img) s ∧ Running p s c ∧ s.r = regs4 11 0 0 0 ∧
    Step p s (.trap 0) s' ∧ reg p s' c 0 = q := by
  obtain ⟨s0, s1, q, c, v, R, r, e, ne, lc, _, _, H, ok, _⟩ := message_there p X img h
  have M : Mails p q c s0 (.trap 0) s1 := ⟨rfl, r, by rw [e]; rfl, by rw [e]; rfl, by rw [e]; show 0 < 2 ^ 47; decide, .inl ok⟩
  have l1 := (ends_itself R lc H M.stays).1
  have w := wakes R H (.inr (.inl (sends_iff.2 ⟨q, M⟩))) l1
  have R1 := R.next H
  obtain ⟨_, L⟩ := beats_live 15 R1 l1
  obtain ⟨bs, cs, s2, hb, L, r2⟩ := turn R1 l1 w L (Nat.le_of_eq (beats_traps 15).symm)
  obtain ⟨R2, _, W⟩ := (beats_untouched (q := c) 15 hb L).writer R1 l1
  obtain ⟨s3, s4, R3, r3, e3, h3, _, H3, _⟩ := calls_with R2 r2 11 0 0 0 (by decide) (by decide) (by decide)
  refine ⟨s0, s1, s3, s4, q, c, R, H, M, ne, R3, r3, e3, H3, ?_⟩
  obtain ⟨S, K, I, _⟩ := R.inv
  rw [(call_tells R3 r3 (by rw [e3]; show 0 < 2 ^ 47; decide) H3 (by rw [e3]; rfl)).1, h3, W]
  exact (writer_step I lc H M.stays).1 q M
/-- while the programs only compute and the timer ticks, nobody asks who has knocked -/
theorem beats_unheeded {q : Nat} : ∀ (n : Nat) {s s' : Mach} {bs cs : List Act}, beats n = bs ++ cs → Life p s bs s' → Unheeded p q s s'
  | 0, s, s', bs, cs, h, L => by
    obtain rfl : bs = [] := (List.append_eq_nil_iff.1 h.symm).1
    cases L; exact .nil
  | n + 1, s, s', bs, cs, h, L => by
    have glue : ∀ {s1 s2 : Mach} {a}, Step p s1 a s2 → ¬ Quits p q s1 a → a ≠ .trap 0 → ∀ {s3}, Unheeded p q s2 s3 → Unheeded p q s1 s3 := fun m n0 n1 s3 U => by
      induction U with
      | nil => exact .step .nil m n0 fun h => n1 h.1
      | step _ st a b ih => exact .step ih st a b
    cases L with
    | nil => exact .nil
    | @cons _ a s1 as _ m L =>
      injection h with e h
      subst e
      have r1 : s1.r = fun _ => 0 := by cases m; rfl
      refine glue m (fun ⟨_, _, e, _⟩ => by cases e) nofun ?_
      cases L with
      | nil => exact .nil
      | @cons _ a s2 as _ m' L =>
        injection h with e h
        subst e
        refine glue m' (fun ⟨_, w, e, E⟩ => ?_) (fun e => by injection e with e; cases e) (beats_unheeded n h L)
        rw [r1] at E
        exact tick (r := fun _ => 0) ⟨.inl rfl, by decide⟩ ((show w = 1 by injection e with e; exact e.symm) ▸ E)
/-- **Knocking works in the running system**: there are states with all the hypotheses of `hears_knock`.  The first program `q` starts another one and sleeps (`sleeper_there`), the other one knocks, which wakes the first one; it gets its turn, asks with service 13, and finds just that one, `c` -/
theorem knocker_there (p : Nat) (X : PMem) (img : Nat → Nat) (h : ∀ i, i < 8192 → img i < 2 ^ 64) : ∃ s0 s1 s s' q c, Reached p X (image p img) s0 ∧ c ≠ q ∧ live p s0.h q ∧ ¬ awake p s0 q ∧ Step p s0 (.trap 0) s1 ∧ Knocks p c q s0 (.trap 0) ∧ reg p s1 c 0 = 0 ∧ awake p s1 q ∧
    Unheeded p q s1 s ∧ Reached p X (image p img) s ∧ Running p s q ∧ s.r = regs4 13 0 0 0 ∧ Step p s (.trap 0) s' ∧ (reg p s' q 0).testBit c = true := by
  obtain ⟨sa, sb, q, Rb, Hb, N, a0, lb, nb⟩ := sleeper_there p X img h
  have Rc := Rb.next Hb
  obtain ⟨c, nc, rc⟩ := watched Rc lb nb
  have lq : q < 16 := lb.1
  obtain ⟨s0, s1, R, r, e, hh, _, H, _⟩ := calls_with Rc rc 12 q 0 0 ⟨by decide, by omega, by decide, by decide⟩ (by decide) (by decide)
  have l0 : live p s0.h q := by rw [hh]; exact lb
  have low : s0.r 16 < 2 ^ 47 := by rw [e]; show 0 < 2 ^ 47; decide
  have n0 : ¬ awake p s0 q := by unfold awake; rw [hh]; exact nb
  have M : Knocks p c q s0 (.trap 0) := ⟨rfl, r, by rw [e]; rfl, by rw [e]; rfl, low, l0⟩
  have l1 := (ends_itself R l0 H M.stays).1
  have w := knock_wakes R H M
  have R1 := R.next H
  obtain ⟨_, L⟩ := beats_live 15 R1 l1
  obtain ⟨bs, cs, s2, hb, L, r2⟩ := turn R1 l1 w L (Nat.le_of_eq (beats_traps 15).symm)
  have U := beats_unheeded (q := q) 15 hb L
  have R2 := R1.lives L
  have z : s2.c ≠ 0 := fun z => halts_idle R2 z r2.1 (live_able R2 r2.1)
  have m : Step p s2 (.comp (regs4 13 0 0 0)) { s2 with r := regs4 13 0 0 0 } := .comp z fun i _ => by
    unfold regs4
    repeat' split
    all_goals omega
  have R3 := R2.next m
  have U := U.step m (fun ⟨_, _, e, _⟩ => nomatch e) fun h => nomatch h.1
  obtain ⟨_, s4, H4⟩ := trap_ends R3 z (why := 0) (by decide)
  exact ⟨s0, s1, _, s4, q, c, R, nc, l0, n0, H, M, ((call_knocks R r low H (.inl (by rw [e]; rfl))).1 (by rw [e]; rfl)).1 (by rw [e]; exact l0), w, U, R3, r2, rfl, H4, hears_knock R H M U r2 (show 0 < 2 ^ 47 by decide) H4 rfl⟩
/-- **Names work in the running system**: there are states with all the hypotheses of `hears_hail`.  The first program `q` starts another one and sleeps, the other one, `c`, hails it by its name, which wakes it; it gets its turn, asks with service 15 who `c` is, and finds its name, and that it has been hailed by it -/
theorem hailer_there (p : Nat) (X : PMem) (img : Nat → Nat) (h : ∀ i, i < 8192 → img i < 2 ^ 64) : ∃ s0 s1 s s' q c, Reached p X (image p img) s0 ∧ c ≠ q ∧ live p s0.h q ∧ ¬ awake p s0 q ∧ Step p s0 (.trap 0) s1 ∧ Hails p c q s0 (.trap 0) s1 ∧ awake p s1 q ∧
    Unasked p q c s1 s ∧ Reached p X (image p img) s ∧ Asks_ p q c s (.trap 0) ∧ Step p s (.trap 0) s' ∧ reg p s' q 0 = nameAt p s.h c * 2 + 1 := by
  obtain ⟨sa, sb, q, Rb, Hb, N, a0, lb, nb⟩ := sleeper_there p X img h
  have Rc := Rb.next Hb
  obtain ⟨c, nc, rc⟩ := watched Rc lb nb
  have lq : q < 16 := lb.1
  have sm : nameAt p sb.h q < 2 ^ 64 := by
    obtain ⟨S, K, I, _⟩ := Rc.inv
    have := (I.ok.tag q lq).1
    unfold nameAt; rw [I.badge lq]; omega
  obtain ⟨s0, s1, R, r, e, hh, _, H, _⟩ := calls_with Rc rc 16 (nameAt p sb.h q) 0 0 ⟨by decide, sm, by decide, by decide⟩ (by decide) (by decide)
  have l0 : live p s0.h q := by rw [hh]; exact lb
  have low : s0.r 16 < 2 ^ 47 := by rw [e]; show 0 < 2 ^ 47; decide
  have n0 : ¬ awake p s0 q := by unfold awake; rw [hh]; exact nb
  have r5 : s0.r 5 = nameAt p s0.h q := by rw [e, hh]; rfl
  have m5 : s0.r 5 % 16 = q := by rw [r5]; exact name_mod lq
  have M : Hails p c q s0 (.trap 0) s1 := ⟨rfl, r, by rw [e]; rfl, m5, low, (call_hails R r low H (by rw [e]; rfl)).1 (by rw [m5]; exact ⟨l0, r5.symm⟩)⟩
  have l1 := (ends_itself R l0 H M.stays).1
  have lc := (ends_itself R r.1 H M.stays).1
  have w := hail_wakes R H M
  have R1 := R.next H
  obtain ⟨_, L⟩ := beats_live 15 R1 l1
  obtain ⟨bs, cs, s2, hb, L, r2⟩ := turn R1 l1 w L (Nat.le_of_eq (beats_traps 15).symm)
  have U := beats_quiet (P := Unasked p q c) (fun _ => .nil) (fun U m n0 nq => U.step m (nq q) (nq c) fun h => n0 h.1) 15 hb .nil L
  have V := beats_quiet (P := Stays p c) (fun _ => .nil) (fun U m _ nq => U.snoc m (nq c)) 15 hb .nil L
  have R2 := R1.lives L
  have z : s2.c ≠ 0 := fun z => halts_idle R2 z r2.1 (live_able R2 r2.1)
  have c64 : c < 2 ^ 64 := Nat.lt_trans r.1.1 (by decide)
  have m : Step p s2 (.comp (regs4 15 c 0 0)) { s2 with r := regs4 15 c 0 0 } := .comp z fun i _ => by
    unfold regs4
    repeat' split
    all_goals omega
  have R3 := R2.next m
  have U := U.step m (fun ⟨_, _, e, _⟩ => nomatch e) (fun ⟨_, _, e, _⟩ => nomatch e) fun h => nomatch h.1
  obtain ⟨_, s4, H4⟩ := trap_ends R3 z (why := 0) (by decide)
  have A : Asks_ p q c { s2 with r := regs4 15 c 0 0 } (.trap 0) := ⟨rfl, r2, rfl, rfl, show 0 < 2 ^ 47 by decide, (stays_live R1 V lc).1⟩
  exact ⟨s0, s1, _, s4, q, c, R, nc, l0, n0, H, M, w, U, R3, A, H4, hears_hail R H M U (show 0 < 2 ^ 47 by decide) H4 A⟩
end
end MIR.Calls.Paging.Process.Trap
#print axioms MIR.Calls.Paging.Process.Trap.knocker_there
#print axioms MIR.Calls.Paging.Process.Trap.hailer_there
#print axioms MIR.Calls.Paging.Process.Trap.Entry.UserCode.user_goes
#print axioms MIR.Calls.Paging.Process.Trap.maps_all
#print axioms MIR.Calls.Paging.Process.Trap.publishes_all
#print axioms MIR.Calls.Paging.Process.Trap.opens_all
#print axioms MIR.Calls.Paging.Process.Trap.sends_all
#print axioms MIR.Calls.Paging.Process.Trap.sends_works
#print axioms MIR.Calls.Paging.Process.Trap.heard_at_last
#print axioms MIR.Calls.Paging.Process.Trap.admitted_there
#print axioms MIR.Calls.Paging.Process.Trap.launches_all
#print axioms MIR.Calls.Paging.Process.Trap.away_window
#print axioms MIR.Calls.Paging.Process.Trap.Entry.UserCode.user_rests
#print axioms MIR.Calls.Paging.Process.Trap.Entry.UserCode.user_waits
#print axioms MIR.Calls.Paging.Process.Trap.Entry.UserCode.user_called
#print axioms OneCpu.sight_same
#print axioms OneCpu.lacks_same
#print axioms MIR.Calls.Paging.Process.Trap.message_there
#print axioms MIR.Calls.Paging.Process.Trap.sender_there
