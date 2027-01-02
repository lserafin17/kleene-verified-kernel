-- SPDX-License-Identifier: Apache-2.0
/-
  Whoever is awake gets its turn, and a message wakes: what `Fair.lean` asks of a run of the machine of `Many.lean`, in words of Trap.lean and UserCode.lean.

  `user_turn` in Turns.lean is about a program that has been interrupted itself.  Here is the same for any process that is awake while another one runs: it has to wait one turn less (`user_soon`), and until then the kernel neither comes to its end (`user_soon_awaited`) nor rests (`user_soon_restless`).  And for one that asks to sleep although something has happened since the last time.
  `Once.marks`: what a call of `trap` does to the two bits of each process that the kernel keeps for sleep, awake and noted.

    Part 1  the two bits, in one step of Trap.lean
    Part 2  the turn of whoever is awake, on the machine of UserCode.lean

  asm/Fairness.lean connects this with the kernel in the finished file.
-/
import Crowd
import Many
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option autoImplicit false
set_option linter.deprecated false

/-! ## Part 1. The two bits -/
namespace MIR.Calls.Paging.Process.Trap
open MIR X86
/-- **the kernel has noted for `q` that something has happened** since it slept the last time: then its next question for sleep is over at once -/
def noted (p : Nat) (h : FailKAT.Heap Val) (q : Nat) : Prop := (mark p h q).testBit 33 = true
section
variable {p : Nat} {X : PMem} {H0 : FailKAT.Heap Val} {s s' : Mach} {q : Nat} {a : Act}
/-- the note stays, until the process asks to sleep -/
theorem note_keeps (R : Reached p X H0 s) (l : live p s.h q) (H : Step p s a s') (nq : ¬ Quits p q s a) (nn : ¬ Naps p q s a) (b : noted p s.h q) : noted p s'.h q := by
  obtain ⟨S, K, I, _⟩ := R.inv
  obtain ⟨S', K', I', h1, _, h3⟩ := nap_step I l H nq
  have l2 := (ends_itself R l H nq).1
  unfold noted at b ⊢
  rw [I'.note (I'.live.1 l2).1]
  rw [I.note (I.live.1 l).1] at b
  by_cases c : Rings p q s a s'
  · rw [(h1 c).2, b]; rfl
  · exact (h3 c nn).2.trans b
/-- what happens while a process is awake is noted for it -/
theorem ring_notes (R : Reached p X H0 s) (l : live p s.h q) (w : awake p s q) (H : Step p s a s') (B : Rings p q s a s') (nq : ¬ Quits p q s a) : noted p s'.h q := by
  obtain ⟨S, K, I, _⟩ := R.inv
  obtain ⟨S', K', I', h1, _⟩ := nap_step I l H nq
  have l2 := (ends_itself R l H nq).1
  unfold noted
  rw [I'.note (I'.live.1 l2).1, (h1 B).2, (awake_iff I l).1 w]; simp
/-- with a note it doesn't sleep -/
theorem nap_over (R : Reached p X H0 s) (N : Naps p q s (.trap 0)) (H : Step p s (.trap 0) s') (b : noted p s.h q) : awake p s' q := by
  obtain ⟨S, K, I, _⟩ := R.inv
  have l := N.2.1.1
  obtain ⟨S', K', I', _, h, _⟩ := nap_step I l H N.stays
  unfold noted at b
  rw [I.note (I.live.1 l).1] at b
  rcases h N with ⟨_, e, f⟩ | ⟨c, _⟩ | ⟨c, _⟩
  · refine (awake_iff I' (ends_itself R l H N.stays).1).2 ?_
    rw [f, upd_same, calm_bit (by decide), (awake_iff I l).1 (runs_awake R N.2.1)]; rfl
  · rw [b] at c; cases c
  · rw [b] at c; cases c
/-- the kernel doesn't rest if it has a note for the process that asks to sleep -/
theorem no_rest_noted {r r' : Nat → Nat} {o1 why} (R : Reached p X H0 s) (r0 : Running p s q) (b : noted p s.h q) (Tk : Talks p s.h why r o1 r') : Io.rest ∉ o1 := fun h => by
  cases Tk with
  | rest _ A =>
    obtain ⟨S, K, I, _⟩ := R.inv
    have e : num s.h (p + 131124) = q := (I.sys.num ext_cur).trans (I.running_iff.1 r0).2
    have := A.2.1
    rw [e] at this
    exact absurd (b.symm.trans this) (by decide)
  | quiet => cases h
  | out => cases h with | tail _ h => cases h
  | inp => cases h with | tail _ h => cases h
end
end MIR.Calls.Paging.Process.Trap

/-! ### Pages and new processes -/
namespace MIR.Calls.Paging.Process.Trap
open MIR X86
section
variable {p : Nat} {X : PMem} {H0 : FailKAT.Heap Val} {s s' : Mach} {q : Nat}
/-- **A page that is asked for is given**, at an address in the lower half where nothing is, if with what it costs the process has no more than 12 frames; or if it has no more than 76, and no other process has more than 12.  (`alone_gets` is the second for a process that is alone) -/
theorem few_gets (R : Reached p X H0 s) (r : Running p s q) (low : s.r 16 < 2 ^ 47) (H : Step p s (.trap 0) s') (nr : s.r 0 = 1) (hv : s.r 5 < 2 ^ 47) (new : sees p s q (s.r 5) = none)
    (few : frames p s.h q + costs p s q (s.r 5) ≤ 12 ∨ frames p s.h q + costs p s q (s.r 5) ≤ 76 ∧ ∀ x, x ≠ q → live p s.h x → frames p s.h x ≤ 12) : reg p s' q 0 = 0 := by
  rcases few with few | ⟨few, o⟩
  · exact call_gets R r low H nr hv new few
  have n3 : reg p s' q 0 ≠ 3 := fun h => ((call_refuses R r low H (.inl nr)).1.1 h) <| by
    have le : ∀ x, x < 16 → x ≠ q → frames p s.h x ≤ 12 := fun x hx ne => by
      by_cases l : live p s.h x
      · exact o x ne l
      · rw [dead_frames R hx l]; exact Nat.zero_le _
    have e : others (frames p s.h) q 16 = others (fun _ => 0) q 16 := by
      unfold others
      refine sums_congr 16 fun x hx => ?_
      split
      · rfl
      · rename_i ne; have := le x hx ne; show max _ 12 = max 0 12; omega
    have hq : q < 16 := r.1.1
    have : others (fun _ => 0) q 16 = 180 := (by decide : ∀ q, q < 16 → others (fun _ => 0) q 16 = 180) q hq
    unfold Grants; rw [e, this]; omega
  obtain ⟨S, K, I, _⟩ := R.inv
  obtain ⟨S', K1, n, I', eX, l, _, A, _⟩ := I.served r low (by omega) H
  rw [nr] at A
  have A : Mmapped S q _ _ _ S' := A.served (.inr fun h => n3 (Int.ofNat.inj h))
  rcases A with ⟨_, _, h⟩ | ⟨_, _, _, _, _, _, ⟨_, h, _⟩ | ⟨_, _, h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩⟩
  · exact absurd l h
  · omega
  · refine absurd (I.sys.good.2.walk_none (X := s.X) (I.sys.good.1.space q l) hv ?_) (h _)
    rw [I.sees l] at new
    unfold St.view uread at new
    cases e : user (phys s.X S.m) (S.root q - 1 + 4096) (s.r 5) .read with
    | none => rfl
    | some _ => rw [e] at new; cases new
  · exact absurd (Int.ofNat.inj h) n3
  · exact Int.ofNat.inj h
/-- services 0, 2 and 3 take no frames from the caller's count -/
theorem call_keeps_few (R : Reached p X H0 s) (r : Running p s q) (low : s.r 16 < 2 ^ 47) (H : Step p s (.trap 0) s') (nr : s.r 0 = 0 ∨ s.r 0 = 2 ∨ s.r 0 = 3) : frames p s'.h q ≤ frames p s.h q := by
  obtain ⟨S, K, I, _⟩ := R.inv
  by_cases bd : s.r 0 = 3 ∧ Refused p s q (s.r 5)
  · -- a message that is refused changes nothing
    obtain ⟨K1, n, I', _, l, _⟩ := I.refuses r low H bd.1 bd.2
    rw [I'.frames l.1, I.frames l.1]; exact Nat.le_refl _
  obtain ⟨S', K1, n, I', eX, l, _, A, _⟩ := I.served r low (by omega) H fun h b => bd ⟨h, b⟩
  rw [I'.frames l.1, I.frames l.1]
  have A := A.served (.inl (by omega)) (by omega)
  obtain ⟨_, h2, h3⟩ := A.held I.sys.good.1 I.sys.good.2 l
  rcases nr with nr | nr | nr
  · exact Nat.le_of_eq (h3 nr).1
  · rcases (h2 (by omega)).2.2 with h | h | h <;> omega
  · rcases (h2 (by omega)).2.2 with h | h | h <;> omega
end
end MIR.Calls.Paging.Process.Trap

/-! ## Part 2. The turn of whoever is awake -/
namespace MIR.Calls.Paging.Process.Trap.Entry.UserCode
open MIR X86
section
variable {X : PMem} {H0 : FailKAT.Heap Val} {m m' : Mach} {q : Nat}
/-- **What `trap` does to the two bits**, if it runs once, with what the kernel does before: `q` is the process that runs -/
theorem Once.marks {why : Nat} {w : List Io} (O : Once 0 m why w m') (R : Reached 0 X H0 m) (nz : m.c ≠ 0) (r : Running 0 m q) :
    (∀ x, x ≠ q → live 0 m.h x → (awake 0 m x → awake 0 m' x) ∧ (noted 0 m.h x → noted 0 m'.h x)) ∧
    (∀ x, ¬ live 0 m.h x → live 0 m'.h x → awake 0 m' x) ∧
    (¬ Ended why m.r → ¬ Dozes why m.r → awake 0 m' q ∧ (noted 0 m.h q → noted 0 m'.h q)) ∧
    (Dozes why m.r → noted 0 m.h q → awake 0 m' q) ∧
    (∀ x, x ≠ q → live 0 m.h x → len 0 m'.h x ≠ len 0 m.h x → awake 0 m' x ∧ (awake 0 m x → noted 0 m'.h x)) ∧
    (why = 0 → m.r 0 = 12 → m.r 16 < 2 ^ 47 → live 0 m.h (m.r 5) → awake 0 m' (m.r 5) ∧ noted 0 m'.h (m.r 5) ∨ ¬ awake 0 m (m.r 5) ∧ awake 0 m' (m.r 5)) ∧
    (why = 0 → m.r 0 = 16 → m.r 16 < 2 ^ 47 → reg 0 m' q 0 = 0 → live 0 m.h (m.r 5 % 16) → awake 0 m' (m.r 5 % 16) ∧ noted 0 m'.h (m.r 5 % 16) ∨ ¬ awake 0 m (m.r 5 % 16) ∧ awake 0 m' (m.r 5 % 16)) := by
  obtain ⟨r', T, st⟩ := O
  have R1 := T.reached nz R
  have r1 : Running 0 { m with r := r' } q := r
  have other : ∀ {x}, x ≠ q → ¬ Running 0 { m with r := r' } x := fun ne h => ne (Many.runs_one R r h)
  have dz : Dozes why r' ↔ Dozes why m.r := by unfold Dozes; rw [T.reg (by decide), T.reg (by decide)]
  refine ⟨fun x ne l => ⟨fun w => ?_, fun b => ?_⟩, fun x n l => ?_, fun ne nd => ?_, fun d b => ?_, fun x ne l h => ?_, fun w0 nr low l => ?_, fun w0 nr low z l => ?_⟩
  · exact sleeps_itself (s := { m with r := r' }) R1 l w st (fun h => other ne h.1) fun h => other ne h.2.1
  · exact note_keeps (s := { m with r := r' }) R1 l st (fun h => other ne h.1) (fun h => other ne h.2.1) b
  · exact born_awake (s := { m with r := r' }) R1 n st l
  · have nq : ¬ Quits 0 q { m with r := r' } (.trap why) := fun ⟨_, _, e, E⟩ => by injection e with e; subst e; exact ne (T.ended.1 E)
    have nn : ¬ Naps 0 q { m with r := r' } (.trap why) := fun h => nd (dz.1 ⟨by have := h.1; injection this, h.2.2⟩)
    exact ⟨sleeps_itself (s := { m with r := r' }) R1 r.1 (runs_awake R1 r1) st nq nn, note_keeps (s := { m with r := r' }) R1 r.1 st nq nn⟩
  · have d' := dz.2 d
    obtain rfl := d.1
    exact nap_over (s := { m with r := r' }) R1 ⟨rfl, r1, d'.2⟩ st b
  · have B := window_rings (s := { m with r := r' }) R1 l (other ne) st h
    have nq : ¬ Quits 0 x { m with r := r' } (.trap why) := fun h => other ne h.1
    exact ⟨wakes R1 st B (ends_itself R1 l st nq).1, fun w => ring_notes (s := { m with r := r' }) R1 l w st B nq⟩
  · subst w0
    obtain rfl := T.same fun a => by have := a.2.1; omega
    have M : Knocks 0 q (m.r 5) m (.trap 0) := ⟨rfl, r, nr, rfl, low, l⟩
    have w := knock_wakes R st M
    by_cases w0 : awake 0 m (m.r 5)
    · exact .inl ⟨w, ring_notes R l w0 st (.inr (.inr (.inr (.inl ⟨q, M⟩)))) M.stays⟩
    · exact .inr ⟨w0, w⟩
  · subst w0
    obtain rfl := T.same fun a => by have := a.2.1; omega
    have M : Hails 0 q (m.r 5 % 16) m (.trap 0) m' := ⟨rfl, r, nr, rfl, low, z⟩
    have w := hail_wakes R st M
    by_cases w0 : awake 0 m (m.r 5 % 16)
    · exact .inl ⟨w, ring_notes R l w0 st (.inr (.inr (.inr (.inr ⟨q, M⟩)))) M.stays⟩
    · exact .inr ⟨w0, w⟩
/-- **What `trap` does to the numbers of frames**, if it runs once, and when it gives a page, or starts a process -/
theorem Once.shares {w : List Io} (O : Once 0 m 0 w m') (R : Reached 0 X H0 m) (nz : m.c ≠ 0) (r : Running 0 m q) (low : m.r 16 < 2 ^ 47) :
    (∀ x, ¬ live 0 m.h x → live 0 m'.h x → frames 0 m'.h x ≤ 5) ∧
    (m.r 0 = 0 ∨ m.r 0 = 2 ∨ m.r 0 = 3 ∨ m.r 0 = 7 ∨ m.r 0 = 8 ∨ m.r 0 = 10 ∨ m.r 0 = 11 ∨ m.r 0 = 12 ∨ m.r 0 = 13 ∨ m.r 0 = 14 ∨ m.r 0 = 15 ∨ m.r 0 = 16 → frames 0 m'.h q ≤ frames 0 m.h q) ∧
    (m.r 0 = 1 → m.r 5 < 2 ^ 47 → sees 0 m q (m.r 5) = none → (∃ va a, va < 2 ^ 47 ∧ va / 2097152 = m.r 5 / 2097152 ∧ sees 0 m q va a ≠ none) → (frames 0 m.h q + 1 ≤ 12 ∨ frames 0 m.h q + 1 ≤ 76 ∧ ∀ x, x ≠ q → live 0 m.h x → frames 0 m.h x ≤ 12) →
      reg 0 m' q 0 = 0 ∧ frames 0 m'.h q ≤ frames 0 m.h q + 1) ∧
    (m.r 0 = 0 → m.r 5 < 2 ^ 47 → m.r 4 < 2 ^ 47 → sees 0 m q (m.r 4) ≠ none → (∃ x, x < 16 ∧ ¬ live 0 m.h x) → reg 0 m' q 0 < 16) := by
  obtain ⟨r', T, st⟩ := O
  have R1 := T.reached nz R
  have r1 : Running 0 { m with r := r' } q := r
  have low1 : r' 16 < 2 ^ 47 := by rw [T.reg (by decide)]; exact low
  have same : m.r 0 ≠ 8 → r' = m.r := fun n => T.same fun a => n a.2.1
  refine ⟨fun x n l => ?_, fun nr => ?_, fun nr h5 new nearby few => ?_, fun nr h5 h4 y free => ?_⟩
  · obtain ⟨q1, _, rq, z, lw, e⟩ := born (s := { m with r := r' }) R1 n st l
    have z : m.r 0 = 0 := by rw [← T.reg (by decide)]; exact z
    obtain rfl := same (by omega)
    obtain rfl := Many.runs_one R r rq
    obtain ⟨S, K, I, _⟩ := R.inv
    obtain ⟨S', K1, n', I', _, lq, _, A, _⟩ := I.served r low (by omega) st
    have A := A.served (.inl (by omega)) (by omega)
    rw [I'.frames l.1]
    exact (((A.held I.sys.good.1 I.sys.good.2 lq).2.2 z).2 x l.1 (by rw [e])).2
  · by_cases e : m.r 0 = 7 ∨ m.r 0 = 8 ∨ m.r 0 = 10 ∨ m.r 0 = 11 ∨ m.r 0 = 12 ∨ m.r 0 = 13 ∨ m.r 0 = 14 ∨ m.r 0 = 15 ∨ m.r 0 = 16
    · exact Nat.le_of_eq (call_keeps R r low e T st)
    · obtain rfl := same (by omega)
      exact call_keeps_few R r low st (by omega)
  · obtain rfl := same (by omega)
    obtain ⟨va, a, hv, n, h⟩ := nearby
    have c := costs_near R r.1 hv n h
    have z := few_gets R r low st nr h5 new (few.imp (fun h => by omega) fun h => ⟨by omega, h.2⟩)
    have t := call_takes R r low st (.inl nr)
    rw [if_pos z] at t
    exact ⟨z, by omega⟩
  · obtain rfl := same (by omega)
    exact ((launch_works R r low st nr).2 h5 h4 y free).1
/-- ... and nobody's number changes by what another one does, or a device -/
theorem Once.frames_same {why : Nat} {w : List Io} (O : Once 0 m why w m') (R : Reached 0 X H0 m) (nz : m.c ≠ 0) {x : Nat} (l : live 0 m.h x) (h : ¬ Running 0 m x ∨ (why = 1 ∨ why = 3) ∧ m.r 16 < 2 ^ 47) : frames 0 m'.h x = frames 0 m.h x := by
  obtain ⟨r', T, st⟩ := O
  exact (undisturbed_frames (s := { m with r := r' }) (T.reached nz R) l (.cons st (h.imp id fun h => ⟨beat_iff.2 h.1, by show r' 16 < _; rw [T.reg (by decide)]; exact h.2⟩) .nil)).1
end
section
variable {u : ULay} {p : Nat} {X : PMem} {H0 : FailKAT.Heap Val} {pc : Nat} {m0 : Mach} {l : List Round} {o : List Io}
/-- after the interrupt `e` of the program that runs in `s` the process `q`, whose page tables are at `c`, is awake, and has its turn after `16 - k0` others at the latest; and the kernel hasn't rested -/
def Near (p : Nat) (X : PMem) (H0 : FailKAT.Heap Val) (s : Cpu) (e : Event) (q c k0 : Nat) : Prop := ∀ m, Fine p X H0 s m → ∀ o1 r' m', Talks p m.h e.why m.r o1 r' → Trap.Step p { m with r := r' } (.trap e.why) m' → Soon p q c (1 + k0) m' ∧ Io.rest ∉ o1
/-- **a process that is awake while another one runs** -/
theorem near_other {s e q} (md : s.mode = .user) (lv : live p s.h q) (aw : Fit (num s.h (p + 131125 + q))) (ne : s.cr3 ≠ cr3 p s.h q * 4096) : Near p X H0 s e q (cr3 p s.h q * 4096) 1 := fun m F o1 r' m' Tk st => by
  have eh := F.shows.h
  rw [← eh] at lv aw ne ⊢
  have nr : ¬ Running p m q := fun r => ne (by rw [(F.runs md).1, r.2])
  have R1 := Tk.reached (F.user.1 md) F.reached
  have nr1 : ¬ Running p { m with r := r' } q := nr
  have A : Away p q { m with r := r' } m' := .cons st (.inl nr1) .nil
  have aw' := sleeps_itself R1 (q := q) lv aw st (fun h => nr1 h.1) (fun h => nr1 h.2.1)
  have : dist (num m'.h (p + 131124)) q < dist (num m.h (p + 131124)) q := closer (m := { m with r := r' }) R1 lv aw' nr1 st
  have : dist (num m.h (p + 131124)) q < 16 := Nat.mod_lt _ (by decide)
  exact ⟨⟨(undisturbed R1 lv A).1, aw', by rw [away_cr3 R1 lv A], by omega⟩, no_rest F.reached (F.user.1 md) lv aw nr Tk⟩
/-- **the program itself asks to sleep, and something has happened** -/
theorem near_noted {s e q} (md : s.mode = .user) (w : e.why = 0) (g : s.g 0 = 10) (low : s.ip < 2 ^ 47) (lv : live p s.h q) (ce : s.cr3 = cr3 p s.h q * 4096) (b : noted p s.h q) : Near p X H0 s e q s.cr3 0 := fun m F o1 r' m' Tk st => by
  have eh := F.shows.h
  rw [← eh] at lv b ce
  have r : Running p m q := ⟨lv, by have := (F.runs md).1; omega⟩
  have R1 := Tk.reached (F.user.1 md) F.reached
  have g0 : r' 0 = 10 := by rw [Tk.reg (by decide), F.shows.r md 0 (by decide)]; exact g
  have g16 : r' 16 < 2 ^ 47 := by rw [Tk.reg (by decide), F.shows.r md 16 (by decide)]; exact low
  have N : Naps p q { m with r := r' } (.trap 0) := ⟨rfl, r, g0, g16⟩
  rw [w] at st Tk
  have ⟨a, c⟩ := ends_itself (s := { m with r := r' }) R1 (q := q) lv st N.stays
  refine ⟨⟨a, nap_over R1 N st b, by rw [c, ce], ?_⟩, no_rest_noted F.reached r b Tk⟩
  have : dist (num m'.h (p + 131124)) q < 16 := Nat.mod_lt _ (by decide)
  omega
variable {s0 s : Cpu} {e : Event} {s1 : Cpu} {k : Nat} {o' : List Io} {s0' s' : Cpu} {q c k0 : Nat}
theorem fine_here (H : Hist u p X H0 pc m0 l o (.code s0 s)) (md : s.mode = .user) : ∃ m, Fine p X H0 s m := by
  cases H.leads with
  | step m' => rw [md] at m'; cases m'
  | here Q => obtain ⟨_, _, _, _, m, _, F, _⟩ := Q; exact ⟨m, F⟩
/-- **It runs when programs have got the processor `16 - k0` times, at the latest** -/
theorem user_soon (H : Hist u p X H0 pc m0 l o (.code s0 s)) (i : UStep u.int p s (.event e) s1) (N : Near p X H0 s e q c k0) (P : AlongN u p (Not c) (.code s0 s1) k o' (.code s0' s')) (u' : s'.mode = .user) : k + k0 ≤ 16 ∧ (k + k0 = 16 → s'.cr3 = c) := by
  obtain ⟨m, F⟩ := fine_here H i.isUser
  obtain ⟨m', F', a, b, d, ds⟩ := P.arrives (T := fun k _ m => Soon p q c (k + k0) m) H F i (fun _ r' m' Tk st => (N m F _ r' m' Tk st).1) (fun s m d s' k w F us n S => by
    have K := keeps_soon (u := u) (p := p) (X := X) (H0 := H0) (q := q) (c := c) s m d s' (k + k0) w F us n S
    exact ⟨K.1, fun e ed o1 r' m' Tk st => by show Soon p q c (k + 1 + k0) m'; rw [show k + 1 + k0 = k + k0 + 1 by omega]; exact K.2 e ed o1 r' m' Tk st⟩) u'
  refine ⟨by omega, fun e => ?_⟩
  have z : dist (num m'.h (p + 131124)) q = 0 := by omega
  rw [(F'.runs u').1, runs_cur F'.reached (F'.user.1 u') a z]; exact d
theorem Near.first (N : Near p X H0 s e q c k0) {m} (F : Fine p X H0 s m) {o1 r' m'} (Tk : Talks p m.h e.why m.r o1 r') (st : Trap.Step p { m with r := r' } (.trap e.why) m') : Soon p q c 1 m' := by
  obtain ⟨⟨a, b, d, ds⟩, _⟩ := N m F o1 r' m' Tk st
  exact ⟨a, b, d, by omega⟩
/-- ... and the kernel doesn't come to its end before that -/
theorem user_soon_awaited {o1 h} (H : Hist u p X H0 pc m0 l o (.code s0 s)) (i : UStep u.int p s (.event e) s1) (N : Near p X H0 s e q c k0) (P : AlongN u p (Not c) (.code s0 s1) k o' (.back s0' s')) : ¬ CStep u p (.back s0' s') o1 (some (.done h)) := by
  intro g
  obtain ⟨m, F⟩ := fine_here H i.isUser
  cases (P.lead (T := fun k _ m => Soon p q c k m) H F i (fun _ r' m' Tk st => N.first F Tk st) keeps_soon).2 with
  | here Q =>
    obtain ⟨_, s2, m2, F2, u2, eh, hw, t⟩ := Q
    generalize eo : some (Phase.done h) = q at g
    cases g with
    | stop _ Tk R e' =>
      obtain ⟨r', T', m', st, R', h1, h2⟩ := trap_ready F2 u2 eh (by omega : s'.g 0 < 2 ^ 64) Tk R (a := 0) e'
      exact (halts_empty R'.reached h2).1 _ (t _ r' m' T' st).1
    | _ => cases eo
/-- ... nor does it rest -/
theorem user_soon_restless {ob ph} (H : Hist u p X H0 pc m0 l o (.code s0 s)) (i : UStep u.int p s (.event e) s1) (N : Near p X H0 s e q c k0) (P : AlongN u p (Not c) (.code s0 s1) k o' (.back s0' s')) (g : CStep u p (.back s0' s') ob (some ph)) : Io.rest ∉ o' ++ ob := by
  obtain ⟨m, F⟩ := fine_here H i.isUser
  exact restless_ H F i P (fun o1 r' m' Tk st => ⟨N.first F Tk st, (N m F o1 r' m' Tk st).2⟩) g
end
end MIR.Calls.Paging.Process.Trap.Entry.UserCode
#print axioms MIR.Calls.Paging.Process.Trap.Entry.UserCode.Once.marks
#print axioms MIR.Calls.Paging.Process.Trap.Entry.UserCode.near_other
#print axioms MIR.Calls.Paging.Process.Trap.Entry.UserCode.near_noted
#print axioms MIR.Calls.Paging.Process.Trap.Entry.UserCode.user_soon
#print axioms MIR.Calls.Paging.Process.Trap.Entry.UserCode.user_soon_awaited
#print axioms MIR.Calls.Paging.Process.Trap.Entry.UserCode.user_soon_restless
