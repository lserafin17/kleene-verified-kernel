-- SPDX-License-Identifier: Apache-2.0
/-
  What the kernel is for all programs together: a machine with processes.

  `Solo.lean` has a machine for one program, with four of the kernel's services.  Here is one for all processes, with all of the services: each process has its registers, its memory with rights, and a window for a message (`Task`), and a state has a process, or none, for each number (`Net`).
  In one step (`Step`) one process executes an instruction or calls the kernel.  It may start another process, send it a message, or be over; everything else concerns only itself.  There are no page tables here, no frames, no interrupts, no scheduler and no kernel, and nothing is said about whose turn it is.

  `asm/ManyRuns.lean` proves, for the kernel in the finished file, that programs which run on it find exactly this machine, from the first one on.

    Part 0  what `trap` does to the processes that don't run (`bystander`), and what a message does, exactly (`sends_exactly`)
    Part 1  the machine (`Step`, `Steps`, `Known`, `Safe`)
    Part 2  all processes in a state of Trap.lean (`net`), and that each call of the kernel is one step (`call_net`)
    Part 3  on the machine of UserCode.lean: from an interrupt to the next program (`user_once`), or to the kernel's end (`user_stops`); while a program runs (`user_alone`)
    Part 4  programs that are known: what a step is (`Step.op`, `Step.call0` to `Step.call11`)

  Main theorems: call_net, device_net.
  To be trusted, for programs that are run: nothing here but what `asm/ManyRuns.lean` says about it.  `Step` is a specification; it is proved that the kernel meets it.
-/
import Solo
import Paths
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option autoImplicit false
set_option linter.deprecated false

/-! ## Part 0. What `trap` does to the others -/
namespace MIR.Calls.Paging.Process
open MIR X86
/-- whatever has been copied could be written before -/
theorem ucopy_can {own m a b src dst X} (G : Good own m) (Sa : Space own a) (Sb : Space own b) : ∀ (j : Nat) (M : PMem),
    ucopy (phys X m) (a + 4096) (b + 4096) src dst j = some M → ∀ i, i < j → user (phys X m) (b + 4096) (dst + 8 * i) .write ≠ none
  | 0, M, h, i, l => absurd l (Nat.not_lt_zero i)
  | j + 1, M, h, i, l => by
    unfold ucopy at h
    obtain ⟨M0, q, h⟩ := Option.bind_eq_some_iff.1 h
    rcases Nat.lt_succ_iff_lt_or_eq.1 l with l | rfl
    · exact ucopy_can G Sa Sb j M0 q i l
    · obtain ⟨m0, rfl, _, u0, _⟩ := ucopy_effect G Sa Sb i M0 q
      obtain ⟨v, _, h⟩ := Option.bind_eq_some_iff.1 h
      intro e
      rw [← u0 b Sb] at e
      rw [e] at h; cases h
/-- a process finds the same word at all eight addresses of a word -/
theorem St.view_word {S : St} {X : PMem} {q va va' : Nat} (T : Tab S) (G : Good S.own S.m) (l : S.live q) (h : va / 8 = va' / 8) (a : Acc) : S.view X q va a = S.view X q va' a := by
  have pg : va / 4096 = va' / 4096 := by omega
  unfold St.view uread
  cases e : user (phys X S.m) (S.root q - 1 + 4096) va a with
  | none => rw [Solo.user_page pg a e]
  | some pa =>
    cases e' : user (phys X S.m) (S.root q - 1 + 4096) va' a with
    | none => rw [Solo.user_page pg.symm a e'] at e; cases e
    | some pa' =>
      obtain ⟨g, w, hg, og, rfl, _⟩ := G.user_own (T.space q l) e
      obtain ⟨g', w', hg', og', rfl, _⟩ := G.user_own (T.space q l) e'
      rw [← pg] at og'
      obtain rfl := G.inj _ _ _ _ hg hg' og og'
      exact congrArg (fun k => some (phys X S.m k)) (by omega)
/-- `Served.kept'` for a call that may have been refused -/
theorem Answered.kept' {S S' : St} {f} {me nr x y z : Nat} {a : Int} {q va} (A : Answered S f me nr x y z a S') (T : Tab S) (G : Good S.own S.m)
    (l : S.live q) (n : me ≠ q) (o : nr = 3 → Outside (S.buf q) (S.len q) va) : Kept S S' q va := by
  rcases A with ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, A⟩
  · exact .refl _ _ _
  · exact .refl _ _ _
  · exact A.kept' T G l n o
namespace Trap
section
variable {p : Nat} {X : PMem} {H0 : FailKAT.Heap Val} {s s' : Mach} {q : Nat}
theorem sees_word (R : Reached p X H0 s) (l : live p s.h q) {va va' : Nat} (h : va / 8 = va' / 8) (a : Acc) : sees p s q va a = sees p s q va' a := by
  obtain ⟨S, K, I, _⟩ := R.inv
  obtain ⟨T, G⟩ := I.sys.good
  have l := I.live.1 l
  rw [I.sees l, I.sees l]; exact St.view_word T G l h a
/-- **the whole process `x` is the same in `s` and `s'`**: its registers, its memory, all of its window -/
structure Twin (p : Nat) (s s' : Mach) (x : Nat) : Prop where
  live : live p s'.h x
  reg : ∀ i, i < 18 → reg p s' x i = reg p s x i
  sees : ∀ va a, sees p s' x va a = sees p s x va a
  buf : buf p s'.h x = buf p s.h x
  len : len p s'.h x = len p s.h x
  who : writer p s'.h x = writer p s.h x
  only : keeper p s'.h x = keeper p s.h x
theorem Twin.refl {x} (l : Process.live p s.h x) : Twin p s s x := ⟨l, fun _ _ => rfl, fun _ _ => rfl, rfl, rfl, rfl, rfl⟩
theorem Twin.trans {s2 x} (a : Twin p s s' x) (b : Twin p s' s2 x) : Twin p s s2 x :=
  ⟨b.live, fun i h => (b.reg i h).trans (a.reg i h), fun v c => (b.sees v c).trans (a.sees v c), b.buf.trans a.buf, b.len.trans a.len, b.who.trans a.who, b.only.trans a.only⟩
/-- **`trap` does nothing to a process that doesn't run**, unless a message is sent to it, from the lower half of the addresses -/
theorem bystander_low (R : Reached p X H0 s) {why x} (H : Step p s (.trap why) s') (l : live p s.h x) (n : ¬ Running p s x) (m3 : why = 0 → s.r 0 = 3 → s.r 16 < 2 ^ 47 → s.r 5 ≠ x) : Twin p s s' x := by
  obtain ⟨S, K, I, _⟩ := R.inv
  obtain ⟨S', K1, n', I', eX, hc, D, _, G⟩ := I.trap H
  obtain ⟨T, Go⟩ := I.sys.good
  have lS := I.live.1 l
  have ne : K.cur ≠ x := fun e => n (I.running_iff.2 ⟨lS, e⟩)
  have l' := D.live lS (.inl ne)
  have k : (∀ va, Kept S S' x va) ∧ S'.len x = S.len x := by
    rcases D with ⟨h0, lo, a, _, A, _⟩ | ⟨_, _, rfl, _⟩ | ⟨_, Q, _⟩ | ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩
    · have m3 : s.r 0 = 3 → s.r 5 ≠ x := fun h => m3 h0.1 h lo
      refine ⟨fun va => ?_, ?_⟩
      · by_cases c : s.r 0 = 3
        · -- a message to somebody else
          have A := A
          rcases A with ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, A⟩
          · exact .refl _ _ _
          · exact .refl _ _ _
          · rcases (show Sent S _ _ _ _ _ S' from (congrArg (fun n => Served S K.cur n _ _ _ a S') c).mp A) with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨lm, lt, _, _, hn, m', rfl, j, hj, U, _⟩
            · exact .refl _ _ _
            · exact .refl _ _ _
            · exact .refl _ _ _
            · refine ⟨rfl, rfl, .inl (upd_ne _ _ (Ne.symm (m3 c))), fun X a => ?_⟩
              obtain ⟨m1, e, _, _, Rd, _⟩ := ucopy_effect Go (T.space _ lm) (T.space _ lt) j _ (U X)
              show uread (phys X m') _ va a = _
              rw [e]
              exact Rd _ (T.space _ lS) va a (.inl (T.other lS lt (m3 c)))
        · exact A.kept' T Go lS ne fun h => absurd h c
      · refine Decidable.byContradiction fun h => ?_
        rcases A with ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, A⟩
        · exact h rfl
        · exact h rfl
        · obtain ⟨⟨a, _⟩, b⟩ := A.shuts ne h
          exact m3 a b
    · exact ⟨fun _ => .refl _ _ _, rfl⟩
    · refine ⟨fun va => Q.kept T lS ne va, ?_⟩
      rcases Q with ⟨rfl, _⟩ | ⟨_, _, _, e, _⟩
      · rfl
      · rw [e]; exact upd_ne _ _ (Ne.symm ne)
    · exact ⟨fun _ => .refl _ _ _, rfl⟩
    · exact ⟨fun _ => .refl _ _ _, rfl⟩
    · exact ⟨fun _ => .refl _ _ _, rfl⟩
    · exact ⟨fun _ => .refl _ _ _, rfl⟩
    · exact ⟨fun _ => .refl _ _ _, rfl⟩
    · exact ⟨fun _ => .refl _ _ _, rfl⟩
  refine ⟨I'.live.2 l', fun i hi => ?_, fun va a => ?_, ?_, ?_, ?_, (keeper_step R l H fun h => n h.1).2 fun _ h => n h.2.1⟩
  · rw [G x l' i hi, I.regq lS hi]
    exact D.regs lS hi (.inl ne)
  · rw [I.sees lS, I'.sees l', (k.1 va).view, eX]
  · unfold Trap.buf; rw [I'.sys.buf lS.1, I.sys.buf lS.1, (k.1 0).buf]
  · unfold Trap.len; rw [I'.sys.len lS.1, I.sys.len lS.1, k.2]
  · refine (writer_step I l H fun h => n h.1).2.2 (fun h => ?_) fun h => n h.2.1
    obtain ⟨e, c, r, h3, h5, low, _⟩ := h
    injection e with e
    exact m3 e h3 low h5
/-- ... wherever that is sent from -/
theorem bystander (R : Reached p X H0 s) {why x} (H : Step p s (.trap why) s') (l : live p s.h x) (n : ¬ Running p s x) (m3 : why = 0 → s.r 0 = 3 → s.r 5 ≠ x) : Twin p s s' x := bystander_low R H l n fun a b _ => m3 a b
/-- **An interrupt by a device changes no process at all** -/
theorem device_twin (R : Reached p X H0 s) {why x} (H : Step p s (.trap why) s') (l : live p s.h x) (d : why = 1 ∨ why = 3) (low : s.r 16 < 2 ^ 47) : Twin p s s' x := by
  obtain ⟨S, K, I, _⟩ := R.inv
  obtain ⟨S', K1, n', I', eX, hc, D, _, G⟩ := I.trap H
  have lS := I.live.1 l
  have nE : ¬ Ended why s.r := tick ⟨d, low⟩
  obtain rfl : S' = S := by
    rcases D with ⟨h, _⟩ | ⟨_, _, h, _⟩ | ⟨h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩
    · have := h.1; omega
    · exact h
    · exact absurd h nE
    all_goals exact h
  refine ⟨I'.live.2 lS, fun i hi => ?_, fun va a => ?_, ?_, ?_, ?_, (keeper_step R l H fun ⟨_, w, e, E⟩ => nE ((Act.trap.inj e).symm ▸ E)).2 fun _ h => absurd h.1 fun e => by injection e; omega⟩
  · rw [G x lS i hi, I.regq lS hi]
    exact D.regs lS hi (.inr (.inl (by omega)))
  · rw [I.sees lS, I'.sees lS, eX]
  · unfold Trap.buf; rw [I'.sys.buf lS.1, I.sys.buf lS.1]
  · unfold Trap.len; rw [I'.sys.len lS.1, I.sys.len lS.1]
  · have no : Act.trap why ≠ .trap 0 := fun e => by injection e; omega
    exact (writer_step I l H fun ⟨_, w, e, E⟩ => nE ((Act.trap.inj e).symm ▸ E)).2.2 (fun h => no h.1) fun h => no h.1
/-- **What the program that runs does to the others**, without the kernel: nothing -/
theorem user_twin (R : Reached p X H0 s) {a x} (H : Step p s a s') (n : ∀ why, a ≠ .trap why) (l : live p s.h x) (nr : ¬ Running p s x) : Twin p s s' x := by
  obtain ⟨S, K, I, _⟩ := R.inv
  have lS := I.live.1 l
  have ne : K.cur ≠ x := fun e => nr (I.running_iff.2 ⟨lS, e⟩)
  obtain ⟨S', I', eX, k, _, L⟩ := I.user H n
  have k := fun va => k x va lS ne
  have l' := (L x lS).1
  refine ⟨I'.live.2 l', fun i hi => by rw [I.regq lS hi, I'.regq l' hi, if_neg ne, if_neg ne], fun va a => by rw [I.sees lS, I'.sees l', (k va).view, eX], ?_, ?_, (writer_step I l H fun ⟨_, w, e, _⟩ => n w e).2.2 (fun h => n 0 h.1) fun h => n 0 h.1,
    (keeper_step R l H fun ⟨_, w, e, _⟩ => n w e).2 fun _ h => n 0 h.1⟩
  · unfold Trap.buf; rw [I'.sys.buf lS.1, I.sys.buf lS.1, (k 0).buf]
  · cases H with
    | comp => rfl
    | write => 
      unfold Trap.len cpuWrite
      split
      · rfl
      · split
        · exact (num_hset _ _ _ _).trans (if_neg (by have := lS.1; omega))
        · rfl
    | trap => exact absurd rfl (n _)
/-- a process that doesn't run, and whose window hasn't changed, hasn't got a message -/
theorem writer_twin (R : Reached p X H0 s) {a x} (H : Step p s a s') (l : live p s.h x) (n : ¬ Running p s x) (e : len p s'.h x = len p s.h x) : writer p s'.h x = writer p s.h x := by
  obtain ⟨S, K, I, _⟩ := R.inv
  refine (writer_step I l H fun h => n h.1).2.2 (fun h => ?_) fun h => n h.2.1
  obtain ⟨c, M⟩ := sends_iff.1 h
  have k := mails_shuts R H M
  exact k.1 (e.symm.trans k.2)
/-- a message that has closed the window was sent in the sense of `Mails` -/
theorem mails_of (R : Reached p X H0 s) (r : Running p s q) (low : s.r 16 < 2 ^ 47) (H : Step p s (.trap 0) s') (nr : s.r 0 = 3) (lt : live p s.h (s.r 5)) (a : num s.h (p + 131108 + s.r 5) ≠ 0) (b : num s'.h (p + 131108 + s.r 5) = 0) : Mails p q (s.r 5) s (.trap 0) s' := by
  refine ⟨rfl, r, nr, rfl, low, ?_⟩
  by_cases bd : Refused p s q (s.r 5)
  · -- a message that is refused closes no window
    have := (((call_refused R r low H nr bd).2.2.2 _).2 lt).2.2.1
    omega
  obtain ⟨S, K, I, _⟩ := R.inv
  obtain ⟨S', K1, n, I', eX, l, _, A, _⟩ := I.served r low (by omega) H fun _ => bd
  rw [nr] at A
  have A : Sent S q _ _ _ _ S' := A.served (.inl (by decide))
  rcases A with ⟨e, _, no⟩ | ⟨_, rfl, _, lt, _⟩ | ⟨_, rfl, _, lt, _⟩ | ⟨_, _, _, _, _, m', _, j, _, _, h | h | h⟩
  · exact absurd ⟨l, I.live.1 lt⟩ no
  · rw [I.sys.len lt.1] at a; rw [I'.sys.len lt.1] at b; exact absurd b a
  · rw [I.sys.len lt.1] at a; rw [I'.sys.len lt.1] at b; exact absurd b a
  · omega
  · omega
  · omega
/-- **Service 3, a message, exactly.**  The program asks the kernel to send `n = s.r 3` words at `src = s.r 4` to the process `to = s.r 5`.  Either that is refused, for one of five reasons, and nobody's memory or window has changed.  Or the window of `to` is closed, and the first `j` words have been copied, in order:
    all of them, and the answer is 0; or as many as could be, until the sender couldn't read the next one, or the receiver couldn't write it -/
theorem sends_exactly (R : Reached p X H0 s) (r : Running p s q) (low : s.r 16 < 2 ^ 47) (H : Step p s (.trap 0) s') (nr : s.r 0 = 3) :
    (reg p s' q 0 ≠ 0 ∧ (¬ live p s.h (s.r 5) ∨ 2 ^ 47 ≤ s.r 4 ∨ s.r 4 % 8 ≠ 0 ∨ s.r 3 = 0 ∨ len p s.h (s.r 5) < s.r 3 ∨ Refused p s q (s.r 5)) ∧
      ∀ x, live p s.h x → (∀ va a, sees p s' x va a = sees p s x va a) ∧ buf p s'.h x = buf p s.h x ∧ len p s'.h x = len p s.h x) ∨
    (live p s.h (s.r 5) ∧ ¬ Refused p s q (s.r 5) ∧ s.r 4 < 2 ^ 47 ∧ s.r 4 % 8 = 0 ∧ 0 < s.r 3 ∧ s.r 3 ≤ len p s.h (s.r 5) ∧ live p s'.h (s.r 5) ∧ len p s'.h (s.r 5) = 0 ∧
      (∀ x, live p s.h x → x ≠ s.r 5 → (∀ va a, sees p s' x va a = sees p s x va a) ∧ buf p s'.h x = buf p s.h x ∧ len p s'.h x = len p s.h x) ∧
      (∀ va a, sees p s' (s.r 5) va a = none ↔ sees p s (s.r 5) va a = none) ∧
      ∃ j, (reg p s' q 0 = 0 ∧ j = s.r 3 ∨ reg p s' q 0 ≠ 0 ∧ j < s.r 3 ∧ (sees p s q (s.r 4 + 8 * j) = none ∨ sees p s (s.r 5) (buf p s.h (s.r 5) + 8 * j) .write = none)) ∧
        (∀ va a, Outside (buf p s.h (s.r 5)) j va → sees p s' (s.r 5) va a = sees p s (s.r 5) va a) ∧
        ∀ i, i < j → sees p s (s.r 5) (buf p s.h (s.r 5) + 8 * i) .write ≠ none ∧ (s.r 5 ≠ q → sees p s q (s.r 4 + 8 * i) ≠ none ∧ sees p s' (s.r 5) (buf p s.h (s.r 5) + 8 * i) = sees p s q (s.r 4 + 8 * i))) := by
  by_cases bd : Refused p s q (s.r 5)
  · obtain ⟨e, _, _, k⟩ := call_refused R r low H nr bd
    exact .inl ⟨by omega, .inr (.inr (.inr (.inr (.inr bd)))), fun x lx => let h := (k x).2 lx; ⟨h.2.2.2, h.2.1, h.2.2.1⟩⟩
  obtain ⟨S, K, I, _⟩ := R.inv
  obtain ⟨S', K1, n, I', eX, l, _, A, _⟩ := I.served r low (by omega) H fun _ => bd
  obtain ⟨T, G⟩ := I.sys.good
  rw [nr] at A
  have l' := (A.live l).1
  have A : Sent S q _ _ _ _ S' := A.served (.inl (by decide))
  have same : S' = S → ∀ x, live p s.h x → (∀ va a, sees p s' x va a = sees p s x va a) ∧ buf p s'.h x = buf p s.h x ∧ len p s'.h x = len p s.h x := fun e x lx => by
    subst e
    have lx := I.live.1 lx
    exact ⟨fun va a => by rw [I'.sees lx, I.sees lx, eX], by unfold Trap.buf; rw [I'.sys.buf lx.1, I.sys.buf lx.1], by unfold Trap.len; rw [I'.sys.len lx.1, I.sys.len lx.1]⟩
  rcases A with ⟨e, h, no⟩ | ⟨e, h, _, lt, no⟩ | ⟨e, h, _, lt, no⟩ | ⟨lm, lt, bad, n0, hn, m', rfl, j, hj, U, z⟩
  · exact .inl ⟨by omega, .inl fun h => no ⟨l, I.live.1 h⟩, same h⟩
  · exact .inl ⟨by omega, by unfold BadAddr at no; omega, same h⟩
  · exact .inl ⟨by omega, by unfold Trap.len; rw [I.sys.len lt.1]; omega, same h⟩
  right
  have lt' : St.live { S with m := m', len := upd S.len (s.r 5) 0 } (s.r 5) := lt
  obtain ⟨m1, em, _, us, Rd, D⟩ := ucopy_effect G (T.space q lm) (T.space _ lt) j _ (U s.X)
  have can := ucopy_can G (T.space q lm) (T.space _ lt) j _ (U s.X)
  have eb : buf p s.h (s.r 5) = S.buf (s.r 5) := I.sys.buf lt.1
  have el : len p s.h (s.r 5) = S.len (s.r 5) := I.sys.len lt.1
  have al := (T.win _ lt.1).2.1
  have view' : ∀ va a, sees p s' (s.r 5) va a = uread (phys s.X m1) (S.root (s.r 5) - 1 + 4096) va a := fun va a => by
    rw [I'.sees lt', eX]; show uread (phys s.X m') _ va a = _; rw [em]
  rw [eb, el]
  refine ⟨I.live.2 lt, bd, by unfold BadAddr at bad; omega, by unfold BadAddr at bad; omega, n0, hn, I'.live.2 lt', (I'.sys.len lt.1).trans (upd_same _ _ _), fun x lx ne => ?_, fun va a => ?_, j, ?_, fun va a o => ?_, fun i hi => ⟨?_, fun ne => ?_⟩⟩
  · have lx := I.live.1 lx
    have lx' : St.live { S with m := m', len := upd S.len (s.r 5) 0 } x := lx
    refine ⟨fun va a => ?_, (I'.sys.buf lx.1).trans (I.sys.buf lx.1).symm, (I'.sys.len lx.1).trans ((upd_ne _ _ ne).trans (I.sys.len lx.1).symm)⟩
    rw [I'.sees lx', I.sees lx, eX]
    show uread (phys s.X m') _ va a = _
    rw [em]; exact Rd _ (T.space x lx) va a (.inl (T.other lx lt (Ne.symm ne)))
  · rw [view', I.sees lt]; unfold St.view uread; rw [us _ (T.space _ lt)]
    cases user (phys s.X S.m) (S.root (s.r 5) - 1 + 4096) va a <;> simp
  · rcases z with z | ⟨z, jn, h⟩ | ⟨z, jn, h⟩
    · exact .inl ⟨by omega, z.2⟩
    · refine .inr ⟨by omega, jn, .inl ?_⟩
      rw [I.sees lm]
      have := (T.win _ lt.1).2.2
      rcases h with h | h
      · unfold St.view uread user; rw [if_neg]; rfl
        unfold BadAddr at bad; unfold canon; omega
      · have h := h s.X
        rw [em] at h
        unfold uread at h; rw [us _ (T.space _ lm), Option.map_eq_none_iff] at h
        unfold St.view uread; rw [h]; rfl
    · refine .inr ⟨by omega, jn, .inr ?_⟩
      rw [I.sees lt]
      have := (T.win _ lt.1).2.2; have := (T.win _ lt.1).1
      rcases h with h | h
      · unfold St.view uread user; rw [if_neg]; rfl
        unfold canon; omega
      · have h := h s.X
        rw [em, us _ (T.space _ lt)] at h
        unfold St.view uread; rw [h]; rfl
  · rw [view', I.sees lt]
    exact Rd _ (T.space _ lt) va a (.inr fun i hi => by unfold Outside at o; omega)
  · rw [I.sees lt]; unfold St.view uread
    exact fun h => can i hi (Option.map_eq_none_iff.1 h)
  · obtain ⟨v, a, b⟩ := D (T.other lm lt ne) i hi
    have a : sees p s q (s.r 4 + 8 * i) = some v := (I.sees l _ _).trans a
    exact ⟨by rw [a]; nofun, by rw [a, view']; exact b⟩
end
end Trap
end MIR.Calls.Paging.Process

/-! ## Part 1. The machine -/
namespace Many
open Machine (Word Reg Flags St)
open MIR.Calls.Paging.Process.Trap (Io)
open Solo (View viewOf viewOf_congr byteOf flagsOf view_put view_page user_canon)
open OneCpu (W)
/-- **A process**: what its program has (`Solo.View`), and its window for a message: where it is, and how many words of 64 bits it has (`len`).  If it is closed, `len` is 0, and `at_` says who has closed it: `c + 1` if the process `c` has sent a message, and 0 if the process itself has, or has never opened one.  `only`: the number of the only process that may use the window, or 16: everybody may -/
structure Task where
  v : View
  at_ : Nat
  len : Nat
  only : Nat
/-- a process with a window of `n` words at `a`, for everybody -/
def Task.window (v : View) (a n : Nat) : Task := ⟨v, if n = 0 then 0 else a, n, 16⟩
/-- the process `T`, with the program `v`, has opened a window of `n` words at `a`, for those who may use its window -/
def Task.opened (T : Task) (v : View) (a n : Nat) : Task := ⟨v, if n = 0 then 0 else a, n, T.only⟩
theorem Task.opened_all {T : Task} (h : T.only = 16) (v : View) (a n : Nat) : T.opened v a n = .window v a n := by unfold Task.opened Task.window; rw [h]
/-- **the process `q` may not use the window of `T`**: that is open for somebody else only -/
def Task.bars (T : Task) (q : Nat) : Prop := T.only ≠ 16 ∧ T.only ≠ q
theorem Task.bars_all {T : Task} (h : T.only = 16) (q : Nat) : ¬ T.bars q := fun b => b.1 h
/-- **who has used the window since it was opened**: the number of a process, or 16: nobody -/
def Task.sender (T : Task) : Nat := if T.len = 0 ∧ T.at_ ≠ 0 then T.at_ - 1 else 16
/-- **All processes**, by their numbers -/
abbrev Net := Nat → Option Task
/-- the process `q` is `T` now; the others are as they were -/
def Net.put (N : Net) (q : Nat) (T : Option Task) : Net := fun x => if x = q then T else N x
/-- the number in a register: rax is register 0, and the arguments are in rdi, rsi and rdx: 5, 4 and 3 -/
def arg (s : View) (i : Reg) : Nat := (s.st.g i).toNat
/-- the first `j` words at `src` in the memory of `s` have been copied to `a` in the memory of `r` -/
def got (r s : View) (src a j : Nat) : View := { r with st := { r.st with mem := fun x => if a ≤ x.toNat ∧ x.toNat < a + 8 * j then s.st.mem (W (src + (x.toNat - a))) else r.st.mem x } }
/-- the page with the number `p` is a copy of the page with the number `y`, to read and to execute -/
def copied (s : View) (p y : Nat) : View where
  st := { s.st with mem := fun a => if a.toNat / 4096 = p then s.st.mem (W (y * 4096 + a.toNat % 4096)) else s.st.mem a }
  ip := s.ip
  rd := fun a => if a.toNat / 4096 = p then true else s.rd a
  wr := fun a => if a.toNat / 4096 = p then false else s.wr a
  ex := fun a => if a.toNat / 4096 = p then true else s.ex a
/-- the page with the number `p` is gone -/
def gone (s : View) (p : Nat) : View where
  st := { s.st with mem := fun a => if a.toNat / 4096 = p then 0 else s.st.mem a }
  ip := s.ip
  rd := fun a => if a.toNat / 4096 = p then false else s.rd a
  wr := fun a => if a.toNat / 4096 = p then false else s.wr a
  ex := fun a => if a.toNat / 4096 = p then false else s.ex a
/-- **a new program**: 0 in all registers, the address `pc`, and one page there, a copy of the page with the number `y` in the memory of `s`, to read and to execute; nothing else -/
def newborn (s : View) (pc y : Nat) : View where
  st := ⟨fun _ => 0, flagsOf (W 514), fun a => if a.toNat / 4096 = pc / 4096 then s.st.mem (W (y * 4096 + a.toNat % 4096)) else 0⟩
  ip := W pc
  rd := fun a => decide (a.toNat / 4096 = pc / 4096)
  wr := fun _ => false
  ex := fun a => decide (a.toNat / 4096 = pc / 4096)
/-- **The services that `Solo.Step` doesn't have, and that concern the caller only**.  `Solo.Step` has 1 (a page), 7 and 8 (characters) and 10 (sleep) -/
inductive More (s : View) : View → Prop
  /-- 4: at the address in rdi, where nothing was before, a copy of the caller's page at the address in rsi, to execute -/
  | publish : s.calls → s.st.g 0 = 4 → arg s 5 < 2 ^ 47 → (∀ a : Word, a.toNat / 4096 = arg s 5 / 4096 → s.rd a = false) → (∀ a : Word, a.toNat / 4096 = arg s 4 / 4096 → s.rd a = true) → More s (copied (s.back 0) (arg s 5 / 4096) (arg s 4 / 4096))
  | publish_not {a : Word} : s.calls → s.st.g 0 = 4 → a ≠ 0 → a.toNat < 100 → More s (s.back a)
  /-- 5: the page at the address in rdi goes back to the kernel, if the program can write there -/
  | release : s.calls → s.st.g 0 = 5 → arg s 5 < 2 ^ 47 → s.wr (s.st.g 5) = true → More s (gone (s.back 0) (arg s 5 / 4096))
  | release_not {a : Word} : s.calls → s.st.g 0 = 5 → 2 ^ 47 ≤ arg s 5 ∨ s.wr (s.st.g 5) = false → a ≠ 0 → a.toNat < 100 → More s (s.back a)
  /-- 9: which of the processes that it has started is over; 16: none.  (No more is said here; see `learns` and `told_true` in Trap.lean) -/
  | news {a : Word} : s.calls → s.st.g 0 = 9 → a.toNat ≤ 16 → More s (s.back a)
  /-- 12: it knocks at the process with the number in rdi; 4: nobody is there.  13: who has knocked at it since it asked the last time, one bit for each process.  (Who that is, and that a knock wakes, isn't said here; see `hears_knock`, `knock_true` and `knock_wakes` in Trap.lean) -/
  | knock {a : Word} : s.calls → s.st.g 0 = 12 → a = 0 ∨ a = 4 → More s (s.back a)
  | knocks {a : Word} : s.calls → s.st.g 0 = 13 → a.toNat < 2 ^ 16 → More s (s.back a)
  /-- 15: who the process with the number in rdi is; 16: it hails the process with the name in rdi; 4: nobody has this name.  (Who that is, and what that does, isn't said here; see `call_who`, `same_name`, `hears_hail` and `hail_true` in Trap.lean) -/
  | who {a : Word} : s.calls → s.st.g 0 = 15 → a.toNat < 2 ^ 54 → More s (s.back a)
  | hail {a : Word} : s.calls → s.st.g 0 = 16 → a = 0 ∨ a = 4 → More s (s.back a)
  /-- there is no such service -/
  | unknown : s.calls → 16 < arg s 0 → More s (s.back 99)
/-- **One step of all processes together**: the process `q` does something, and it is said what is written and read in it.  Nothing is said about whose turn it is -/
inductive Step (N : Net) (q : Nat) : List Io → Net → Prop
  /-- the process `q` executes an instruction, or calls the kernel for itself -/
  | own {T e v} : N q = some T → Solo.Step T.v e v → Step N q e (N.put q (some { T with v := v }))
  | more {T v} : N q = some T → More T.v v → Step N q [] (N.put q (some { T with v := v }))
  /-- 2: it opens a window for a message: the address is in rdi, the number of words in rsi.  With 0 words it closes it.  Who may use it is as before -/
  | opens {T} : N q = some T → T.v.calls → T.v.st.g 0 = 2 → arg T.v 5 < 2 ^ 47 → arg T.v 5 % 8 = 0 → arg T.v 4 ≤ 512 → Step N q [] (N.put q (some (T.opened (T.v.back 0) (arg T.v 5) (arg T.v 4))))
  | opens_not {T} {a : Word} : N q = some T → T.v.calls → T.v.st.g 0 = 2 → 2 ^ 47 ≤ arg T.v 5 ∨ arg T.v 5 % 8 ≠ 0 ∨ 512 < arg T.v 4 → a ≠ 0 → a.toNat < 100 → Step N q [] (N.put q (some { T with v := T.v.back a }))
  /-- 3: it sends a message to the process with the number in rdi: as many words as rdx says, from the address in rsi on.  The window of that one is closed by `q`, and the first `j` words are there: all, if the answer is 0; else those before the first one that couldn't be read or written -/
  | sends {T R j} {a : Word} : N q = some T → T.v.calls → T.v.st.g 0 = 3 → arg T.v 5 ≠ q → N (arg T.v 5) = some R → arg T.v 4 < 2 ^ 47 → arg T.v 4 % 8 = 0 → 0 < arg T.v 3 → arg T.v 3 ≤ R.len → ¬ R.bars q → a.toNat < 100 →
      (a = 0 ∧ j = arg T.v 3 ∨ a ≠ 0 ∧ j < arg T.v 3 ∧ (T.v.rd (W (arg T.v 4 + 8 * j)) = false ∨ R.v.wr (W (R.at_ + 8 * j)) = false)) → (∀ i, i < 8 * j → T.v.rd (W (arg T.v 4 + i)) = true ∧ R.v.wr (W (R.at_ + i)) = true) →
      Step N q [] ((N.put q (some { T with v := T.v.back a })).put (arg T.v 5) (some ⟨got R.v T.v (arg T.v 4) R.at_ j, q + 1, 0, R.only⟩))
  /-- ... or nothing happens, since there is no such process, or its window is closed or too small, or is open for somebody else only, or the message has no words or a bad address -/
  | sends_not {T} {a : Word} : N q = some T → T.v.calls → T.v.st.g 0 = 3 → (∀ R, N (arg T.v 5) = some R → 2 ^ 47 ≤ arg T.v 4 ∨ arg T.v 4 % 8 ≠ 0 ∨ arg T.v 3 = 0 ∨ R.len < arg T.v 3 ∨ R.bars q) → a ≠ 0 → a.toNat < 100 → Step N q [] (N.put q (some { T with v := T.v.back a }))
  /-- a message to itself: its window is closed, and nothing is said about what is there now -/
  | itself {T f} {a : Word} : N q = some T → T.v.calls → T.v.st.g 0 = 3 → arg T.v 5 = q → 0 < arg T.v 3 → arg T.v 3 ≤ T.len → ¬ T.bars q → a.toNat < 100 → (∀ x : Word, x.toNat < T.at_ ∨ T.at_ + 8 * arg T.v 3 ≤ x.toNat → f x = T.v.st.mem x) →
      Step N q [] (N.put q (some ⟨{ T.v.back a with st := { (T.v.back a).st with mem := f } }, q + 1, 0, T.only⟩))
  /-- 0: it starts a process, which gets the number `i`; the address is in rdi, and in rsi that of the page to copy -/
  | starts {T i} : N q = some T → T.v.calls → T.v.st.g 0 = 0 → i < 16 → N i = none → arg T.v 5 < 2 ^ 47 → (∀ a : Word, a.toNat / 4096 = arg T.v 4 / 4096 → T.v.rd a = true) →
      Step N q [] ((N.put q (some { T with v := T.v.back (W i) })).put i (some ⟨newborn T.v (arg T.v 5) (arg T.v 4 / 4096), 0, 0, 16⟩))
  | starts_not {T} {a : Word} : N q = some T → T.v.calls → T.v.st.g 0 = 0 → 16 ≤ a.toNat → a.toNat < 100 → Step N q [] (N.put q (some { T with v := T.v.back a }))
  /-- 11: it asks who has sent the message that has closed its window; 16: nobody has sent one since it has opened it -/
  | asks {T} : N q = some T → T.v.calls → T.v.st.g 0 = 11 → Step N q [] (N.put q (some { T with v := T.v.back (W T.sender) }))
  /-- 14: it says who may use its window from now on: only the process with the number in rdi, or everybody, if that is 16 or more.  4: there is no such process, and nothing changes.  (Here it isn't said when that is the answer; see `call_admits` in Trap.lean) -/
  | admits {T} : N q = some T → T.v.calls → T.v.st.g 0 = 14 → Step N q [] (N.put q (some { T with v := T.v.back 0, only := min (arg T.v 5) 16 }))
  | admits_not {T} : N q = some T → T.v.calls → T.v.st.g 0 = 14 → arg T.v 5 < 16 → Step N q [] (N.put q (some { T with v := T.v.back 4 }))
  /-- 6: it is over -/
  | quits {T} : N q = some T → T.v.calls → T.v.st.g 0 = 6 → Step N q [] (N.put q none)
/-- any number of steps -/
inductive Steps (N : Net) : List Io → Net → Prop
  | nil : Steps N [] N
  | snoc {l N1 q e N2} : Steps N l N1 → Step N1 q e N2 → Steps N (l ++ e) N2
theorem Steps.trans {a b c : Net} {l l' : List Io} (h : Steps a l b) (g : Steps b l' c) : Steps a (l ++ l') c := by
  induction g with
  | nil => rw [List.append_nil]; exact h
  | snoc _ s ih => rw [← List.append_assoc]; exact .snoc ih s
/-- **A program can go on, and it is known how**: it is in the lower half of the addresses, and its next instruction is known and may be executed, with its accesses to memory, or is `int 128`, **whatever is in the registers** -/
def _root_.Solo.View.Known (s : View) : Prop := s.ip.toNat < 2 ^ 47 ∧ ((∃ o n, s.next = some (o, n) ∧ ∀ any, (Machine.exec ⟨s.rd, s.wr, any⟩ n o s.st).isSome) ∨ s.calls ∧ (s.ip + 2).toNat < 2 ^ 47)
/-- all of them can -/
def Net.Known (N : Net) : Prop := ∀ q T, N q = some T → T.v.Known
/-- they always can -/
def Safe (N : Net) : Prop := ∀ l N', Steps N l N' → N'.Known
/-- `Step.own` for a process that is given with its window -/
theorem Step.own_window {N : Net} {q a n : Nat} {v v' : View} {e : List Io} (h : N q = some (.window v a n)) (g : Solo.Step v e v') : Step N q e (N.put q (some (.window v' a n))) := .own h g
/-- **An invariant** of all processes, and of what has been written and read so far -/
theorem always {N0 : Net} {I : List Io → Net → Prop} (i : I [] N0) (k : ∀ l N q e N', I l N → Step N q e N' → I (l ++ e) N') : ∀ {l N}, Steps N0 l N → I l N := fun h => by
  induction h with
  | nil => exact i
  | snoc _ g ih => exact k _ _ _ _ _ ih g
/-- one event at most in a step -/
theorem Step.one {N N' : Net} {q : Nat} {e : List Io} (h : Step N q e N') : e = [] ∨ ∃ x, e = [x] := by
  cases h with
  | own _ h => exact h.one
  | _ => exact .inl rfl
/-- **Whatever has been written and read at an earlier moment** is also written and read on some steps; `f`: what one sees of an event -/
theorem Steps.cut {f : Io → Option Io} {s s' : Net} {es : List Io} (h : Steps s es s') : ∀ {v : List Io}, v <+: es.filterMap f → ∃ es' s1, Steps s es' s1 ∧ es'.filterMap f = v := by
  induction h with
  | nil => intro v p; exact ⟨[], s, .nil, (List.prefix_nil.1 p).symm⟩
  | @snoc l s1 q e s2 P g ih =>
    intro v p
    have whole : ∀ {v}, v = (l ++ e).filterMap f → ∃ es' s1, Steps s es' s1 ∧ es'.filterMap f = v := fun h => ⟨_, _, P.snoc g, h.symm⟩
    rcases g.one with rfl | ⟨x, rfl⟩
    · rw [List.append_nil] at p; exact ih p
    · cases c : f x with
      | none => rw [List.filterMap_append, List.filterMap_cons_none c, List.filterMap_nil, List.append_nil] at p; exact ih p
      | some b =>
        have e : (l ++ [x]).filterMap f = l.filterMap f ++ [b] := by rw [List.filterMap_append, List.filterMap_cons_some c]; rfl
        rw [e] at p
        rcases List.prefix_concat_iff.1 p with h | h
        · exact whole (h.trans e.symm)
        · exact ih h
/-- the process `q`, alone, with the program `v` -/
def alone (q : Nat) (v : View) : Net := fun x => if x = q then some ⟨v, 0, 0, 16⟩ else none
section
variable {N M : Net} {q x : Nat} {T T' : Option Task}
theorem put_same : N.put q T q = T := if_pos rfl
theorem put_ne (h : x ≠ q) : N.put q T x = N x := if_neg h
theorem put_eq (h : ∀ x, x ≠ q → M x = N x) (e : M q = T) : M = N.put q T := funext fun x => by
  by_cases c : x = q
  · subst c; rw [put_same, e]
  · rw [put_ne c, h x c]
theorem put_put : (N.put q T).put q T' = N.put q T' := funext fun x => by unfold Net.put; split <;> rfl
theorem put_self (h : N q = T) : N.put q T = N := funext fun x => by unfold Net.put; split; (rename_i e; rw [e, h]); rfl
end

/-! ## Part 2. All processes, in a state of Trap.lean -/
open MIR X86 MIR.Calls MIR.Calls.Paging MIR.Calls.Paging.Process MIR.Calls.Paging.Process.Trap
open MIR.Calls.Paging.Process.Trap.Entry.Port (onWire)
/-- what the process `q` finds -/
abbrev mem (m : Mach) (q : Nat) : Nat → Acc → Option Nat := fun va a => sees 0 m q va a
/-- where the window of `q` is; or, if it is closed, who has closed it -/
def spot (m : Mach) (q : Nat) : Nat := if len 0 m.h q = 0 then (writer 0 m.h q + 1) % 17 else buf 0 m.h q
/-- the process `q` with the program `v`, and the window that it has in the state `m` -/
def slot (m : Mach) (q : Nat) (v : View) : Task := ⟨v, spot m q, len 0 m.h q, keeper 0 m.h q⟩
/-- one process -/
def task (m : Mach) (q : Nat) : Task := slot m q (viewOf (reg 0 m q) (mem m q))
open Classical in
/-- **All processes that the kernel has in the state `m`** -/
noncomputable def net (m : Mach) : Net := fun q => if live 0 m.h q then some (task m q) else none
section
variable {X : PMem} {H0 : FailKAT.Heap Val} {m m1 : Mach} {q x : Nat}
theorem net_live (l : live 0 m.h q) : net m q = some (task m q) := if_pos l
theorem net_dead (l : ¬ live 0 m.h q) : net m q = none := if_neg l
theorem net_some {T} (h : net m q = some T) : live 0 m.h q ∧ T = task m q := by
  unfold net at h; split at h
  · rename_i l; cases h; exact ⟨l, rfl⟩
  · cases h
theorem net_none (h : net m q = none) : ¬ live 0 m.h q := fun l => by rw [net_live l] at h; cases h
theorem task_twin (T : Twin 0 m m1 x) : task m1 x = task m x := by
  unfold task slot spot; rw [viewOf_congr T.reg T.sees, T.buf, T.len, T.who, T.only]
theorem net_twin (l : live 0 m.h x) (T : Twin 0 m m1 x) : net m1 x = net m x := by rw [net_live l, net_live T.live, task_twin T]
/-- only the registers of the program that runs have changed -/
theorem net_regs {r1} (h : ¬ Running 0 m x) : net { m with r := r1 } x = net m x := by
  by_cases l : live 0 m.h x
  · refine net_twin l ⟨l, fun i hi => ?_, fun _ _ => rfl, rfl, rfl, rfl, rfl⟩
    have n : ¬ m.c = cr3 0 m.h x := fun e => h ⟨l, e⟩
    exact (if_neg n).trans (if_neg n).symm
  · rw [net_dead l]; exact net_dead l
theorem runs_one (R : Reached 0 X H0 m) (r : Running 0 m q) (r' : Running 0 m x) : x = q := by
  have nz : m.c ≠ 0 := fun z => halts_idle R z r.1 (live_able R r.1)
  exact ((who_runs R nz).1 r').trans ((who_runs R nz).1 r).symm
/-- **A call by `q` changes no other process**, but the one that gets a message and the one that is new -/
theorem others (R : Reached 0 X H0 m) (r : Running 0 m q) (H : Trap.Step 0 m (.trap 0) m1) (ne : x ≠ q) (h3 : m.r 0 = 3 → m.r 5 ≠ x) (h0 : m.r 0 = 0 → reg 0 m1 q 0 ≠ x) : net m1 x = net m x := by
  by_cases l : live 0 m.h x
  · exact net_twin l (bystander R H l (fun r' => ne (runs_one R r r')) fun _ => h3)
  · rw [net_dead l]
    refine net_dead fun l' => ?_
    obtain ⟨q1, _, r1, a, _, b⟩ := born R l H l'
    obtain rfl := runs_one R r r1
    exact h0 a b
/-- **... and an interrupt by a device changes none** -/
theorem device_net (R : Reached 0 X H0 m) {why} (H : Trap.Step 0 m (.trap why) m1) (d : why = 1 ∨ why = 3) (low : m.r 16 < 2 ^ 47) : net m1 = net m := funext fun x => by
  by_cases l : live 0 m.h x
  · exact net_twin l (device_twin R H l d low)
  · rw [net_dead l]
    refine net_dead fun l' => ?_
    obtain ⟨q1, e, _⟩ := born R l H l'
    injection e; omega
/-- **What a program does without the kernel changes no other process** -/
theorem user_net (R : Reached 0 X H0 m) {a} (H : Trap.Step 0 m a m1) (n : ∀ why, a ≠ .trap why) (nr : ¬ Running 0 m x) : net m1 x = net m x := by
  by_cases l : live 0 m.h x
  · exact net_twin l (user_twin R H n l nr)
  · rw [net_dead l]
    refine net_dead fun l' => ?_
    obtain ⟨q1, e, _⟩ := born R l H l'
    exact n _ e
end
/-! ### Calls -/
section
variable {X : PMem} {H0 : FailKAT.Heap Val} {m m1 : Mach} {q x : Nat}
/-- a window lies in the lower half, at an address divisible by 8 -/
theorem window_ok (R : Reached 0 X H0 m) (l : live 0 m.h x) : buf 0 m.h x < 2 ^ 47 ∧ buf 0 m.h x % 8 = 0 ∧ len 0 m.h x ≤ 512 := by
  obtain ⟨S, K, I, _⟩ := R.inv
  have l := I.live.1 l
  unfold buf len; rw [I.sys.buf l.1, I.sys.len l.1]; exact I.sys.good.1.win x l.1
/-- service 5 works only at an address where the program can write -/
theorem release_where (R : Reached 0 X H0 m) (r : Running 0 m q) (low : m.r 16 < 2 ^ 47) (H : Trap.Step 0 m (.trap 0) m1) (nr : m.r 0 = 5) :
    (reg 0 m1 q 0 = 0 → m.r 5 < 2 ^ 47 ∧ mem m q (m.r 5) .write ≠ none) ∧ (reg 0 m1 q 0 ≠ 0 → (2 ^ 47 ≤ m.r 5 ∨ mem m q (m.r 5) .write = none) ∧ ∀ va a, mem m1 q va a = mem m q va a) := by
  obtain ⟨S, K, I, _⟩ := R.inv
  obtain ⟨S', K1, n, I', eX, l, _, A, _⟩ := I.served r low (by omega) H
  rw [nr] at A
  have A : Released S q _ _ S' := A.served (.inl (by decide))
  rcases A with ⟨_, _, h⟩ | ⟨e, rfl, _, h⟩ | ⟨e, _, _, _, _, nn, _, U⟩
  · exact absurd l h
  · refine ⟨fun h => by omega, fun _ => ⟨h.imp id fun h => ?_, fun va a => by unfold mem; rw [I.sees l, I'.sees l, eX]⟩⟩
    unfold mem; rw [I.sees l]; unfold St.view uread; rw [h m.X]; rfl
  · refine ⟨fun _ => ⟨?_, ?_⟩, fun h => by omega⟩
    · rcases U with ⟨e, _⟩ | ⟨e, _⟩ | ⟨_, h, _⟩
      · cases e
      · cases e
      · exact h
    · unfold mem; rw [I.sees l]; unfold St.view uread
      exact fun h => nn m.X (Option.map_eq_none_iff.1 h)
/-- there are sixteen services; any other number gets the answer 99 -/
theorem unknown_service (R : Reached 0 X H0 m) (r : Running 0 m q) (low : m.r 16 < 2 ^ 47) (H : Trap.Step 0 m (.trap 0) m1) (nr : 16 < m.r 0) :
    reg 0 m1 q 0 = 99 ∧ (∀ va a, mem m1 q va a = mem m q va a) ∧ buf 0 m1.h q = buf 0 m.h q ∧ len 0 m1.h q = len 0 m.h q := by
  obtain ⟨S, K, I, _⟩ := R.inv
  obtain ⟨S', K1, n, I', eX, l, _, A, _⟩ := I.served r low (by omega) H
  have A := A.served (.inl (by omega)) (by omega)
  unfold Served at A
  split at A <;> first | omega | skip
  obtain ⟨e, rfl⟩ := A
  exact ⟨by omega, fun va a => by unfold mem; rw [I.sees l, I'.sees l, eX], by unfold buf; rw [I.sys.buf l.1, I'.sys.buf l.1], by unfold len; rw [I.sys.len l.1, I'.sys.len l.1]⟩
/-- the same register file, but for the answer -/
theorem viewOf_ans {r r' : Nat → Nat} {S S' : Nat → Acc → Option Nat} (g : ∀ i, 1 ≤ i → i < 18 → r' i = r i) (v : ∀ va a, S' va a = S va a) : viewOf r' S' = viewOf (upd r 0 (r' 0)) S := viewOf_congr (fun i hi => by
  unfold upd; split
  · rename_i h; subst h; rfl
  · rename_i h; exact g i (by omega) hi) v
theorem view_eq {st st' : Machine.St} {ip ip' : Word} {rd rd' wr wr' ex ex' : Word → Bool} (a : st = st') (b : ip = ip') (c : rd = rd') (d : wr = wr') (e : ex = ex') : View.mk st ip rd wr ex = View.mk st' ip' rd' wr' ex' := by subst a b c d e; rfl
theorem st_eq {g g' : Reg → Word} {fl fl' : Flags} {k k' : Word → BitVec 8} (a : g = g') (b : fl = fl') (c : k = k') : Machine.St.mk g fl k = Machine.St.mk g' fl' k' := by subst a b c; rfl
theorem some_iff {o o' : Option Nat} (h : o = none ↔ o' = none) : o.isSome = o'.isSome := by cases o <;> cases o' <;> simp_all
/-- a word in a page, seen from another page -/
theorem byte_shift {f : Nat → Nat} {y : Nat} {va : Word} (h : y < 2 ^ 52) : byteOf (some (f ((y * 4096 + va.toNat % 4096) % 4096 / 8))) (W (y * 4096 + va.toNat % 4096)) = byteOf (some (f (va.toNat % 4096 / 8))) va := by
  unfold byteOf
  rw [OneCpu.W_nat (by omega)]
  dsimp only
  rw [show (y * 4096 + va.toNat % 4096) % 4096 = va.toNat % 4096 by omega, show (y * 4096 + va.toNat % 4096) % 8 = va.toNat % 8 by omega]
/-- a copy of a page, in both ways to speak about memory -/
theorem view_copied {r : Nat → Nat} {S S' : Nat → Acc → Option Nat} {g y : Nat} {v : Nat → Nat} (hy : y < 2 ^ 52) (h0 : ∀ a, a / 4096 = y → S a .read = some (v (a % 4096 / 8)))
    (h : ∀ va a, S' va a = if va / 4096 = g then (if a = .write then none else some (v (va % 4096 / 8))) else S va a) : copied (viewOf r S) g y = viewOf r S' := by
  refine view_eq (st_eq rfl rfl (funext fun a => ?_)) rfl (funext fun a => ?_) (funext fun a => ?_) (funext fun a => ?_) <;> try dsimp only [viewOf] <;> rw [h] <;> split
  · rw [if_neg nofun, OneCpu.W_nat (by omega), h0 _ (by omega)]; exact byte_shift hy
  · rfl
  · simp
  · rfl
  · simp
  · rfl
  · simp
  · rfl
/-- a page less -/
theorem view_gone {r : Nat → Nat} {S S' : Nat → Acc → Option Nat} {g : Nat} (h : ∀ va a, S' va a = if va / 4096 = g then none else S va a) : gone (viewOf r S) g = viewOf r S' := by
  refine view_eq (st_eq rfl rfl (funext fun a => ?_)) rfl (funext fun a => ?_) (funext fun a => ?_) (funext fun a => ?_) <;> try dsimp only [viewOf] <;> rw [h] <;> split <;> rfl
/-- a new process -/
theorem view_newborn {r r' : Nat → Nat} {S S' : Nat → Acc → Option Nat} {pc y : Nat} {v : Nat → Nat} (hy : y < 2 ^ 52) (h0 : ∀ a, a / 4096 = y → S a .read = some (v (a % 4096 / 8))) (hr : ∀ i, i < 18 → r' i = fresh pc i)
    (h : ∀ va a, S' va a = if va / 4096 = pc / 4096 ∧ a ≠ .write then some (v (va % 4096 / 8)) else none) : newborn (viewOf r S) pc y = viewOf r' S' := by
  refine view_eq (st_eq (funext fun i => ?_) ?_ (funext fun a => ?_)) ?_ (funext fun a => ?_) (funext fun a => ?_) (funext fun a => ?_) <;> try dsimp only [viewOf]
  · rw [hr _ (by omega)]; unfold fresh; rw [if_neg (by omega), if_neg (by omega)]; rfl
  · rw [hr 17 (by decide)]; rfl
  · rw [h]
    by_cases c : a.toNat / 4096 = pc / 4096
    · rw [if_pos c, if_pos ⟨c, nofun⟩, OneCpu.W_nat (by omega), h0 _ (by omega)]; exact byte_shift hy
    · rw [if_neg c, if_neg fun x => c x.1]; rfl
  · rw [hr 16 (by decide)]; rfl
  · rw [h]; by_cases c : a.toNat / 4096 = pc / 4096 <;> simp [c]
  · rw [h]; simp
  · rw [h]; by_cases c : a.toNat / 4096 = pc / 4096 <;> simp [c]
end
section
variable {X : PMem} {H0 : FailKAT.Heap Val} {m m1 : Mach} {q : Nat}
/-- **Every call of the kernel is one step of the machine above**, with all processes in it.  In `m` the program of `q` has executed `int 128`, and `s` is what it had before; then the kernel has written or read what it asked for, and `trap` has run once -/
theorem call_net (R : Reached 0 X H0 m) (r : Running 0 m q) (low : m.r 16 < 2 ^ 47) {o1 r1} (T : Talks 0 m.h 0 m.r o1 r1) (st : Trap.Step 0 { m with r := r1 } (.trap 0) m1) {s : View} (cs : s.calls)
    (e : viewOf m.r (mem m q) = { s with ip := s.ip + 2 }) : ∃ es, Step ((net m).put q (some (slot m q s))) q es (net m1) ∧ es.filterMap onWire = o1.filterMap onWire := by
  have bd := R.regs
  have rl : ∀ i, reg 0 m q i = m.r i := fun i => if_pos r.2
  have start : ∀ a : Nat, s.back (W a) = viewOf (upd m.r 0 a) (mem m q) := fun a => by
    have := view_put (r := m.r) (S := mem m q) (i := 0) (x := a)
    rw [e] at this; exact this
  have eg : ∀ i : Reg, s.st.g i = W (m.r i.val) := fun i => (congrArg (fun s : View => s.st.g i) e).symm
  have ag : ∀ i : Reg, arg s i = m.r i.val := fun i => by unfold arg; rw [eg]; exact OneCpu.W_nat (bd _ (by omega))
  have A5 : arg s 5 = m.r 5 := ag 5
  have A4 : arg s 4 = m.r 4 := ag 4
  have A3 : arg s 3 = m.r 3 := ag 3
  have A0 : arg s 0 = m.r 0 := ag 0
  have g0 : ∀ {k : Nat}, m.r 0 = k → s.st.g 0 = W k := fun h => by rw [← h]; exact eg 0
  have rd_ : ∀ a, s.rd a = (mem m q a.toNat .read).isSome := fun a => (congrArg (fun s : View => s.rd a) e).symm
  have wr_ : ∀ a, s.wr a = (mem m q a.toNat .write).isSome := fun a => (congrArg (fun s : View => s.wr a) e).symm
  have mm_ : ∀ a, s.st.mem a = byteOf (mem m q a.toNat .read) a := fun a => (congrArg (fun s : View => s.st.mem a) e).symm
  have wq := window_ok R r.1
  have quiet : ∀ {r1 : Nat → Nat} {o1 : List Io}, Talks 0 m.h 0 m.r o1 r1 → m.r 0 ≠ 7 ∧ m.r 0 ≠ 8 → ([] : List Io).filterMap onWire = o1.filterMap onWire := fun {r1 o1} T n => by
    have a : asked 0 m.r = 256 := by
      unfold asked
      rw [if_neg fun h => n.1 h.2.1, if_neg fun h : Asks 0 m.r => n.2 h.2.1]
    cases T with
    | quiet => rfl
    | out h => omega
    | inp h => exact absurd h.2.1 n.2
    | rest => rfl
  have nl : ∀ {a : Nat}, a < 100 → (W a).toNat = a := fun h => OneCpu.W_nat (by omega)
  have nz : ∀ {a : Nat}, a < 100 → a ≠ 0 → W a ≠ 0 := fun h n e => n (by have := congrArg BitVec.toNat e; rwa [nl h] at this)
  -- what the caller has in the end
  -- who has used its window is as before, unless it opens it or sends a message to itself
  have still : ∀ {m0 : Mach}, Trap.Reached 0 X H0 m0 → m0.h = m.h → m0.c = m.c → m0.r 0 = m.r 0 → (m.r 0 = 3 → m0.r 5 = m.r 5) → m0.r 16 < 2 ^ 47 → m.r 0 ≠ 6 → Trap.Step 0 m0 (.trap 0) m1 → (m.r 0 = 3 → m.r 5 = q → len 0 m1.h q = len 0 m.h q) → (m.r 0 = 2 → reg 0 m1 q 0 ≠ 0) →
      writer 0 m1.h q = writer 0 m.h q := fun {m0} R0 eh ec e0 e5 low6 n6 st h3 h2 => by
    have r0 : Running 0 m0 q := ⟨by rw [eh]; exact r.1, by rw [ec, eh]; exact r.2⟩
    rw [← eh]
    obtain ⟨S, K, I, _⟩ := R0.inv
    refine (writer_step I r0.1 st (fun ⟨_, w, e, E⟩ => goes_on low6 (by omega) ((Trap.Act.trap.inj e).symm ▸ E))).2.2 (fun h => ?_) fun h => h2 (e0 ▸ h.2.2.1) h.2.2.2.2
    obtain ⟨c, M⟩ := sends_iff.1 h
    have k := mails_shuts R0 st M
    have w := h3 (e0 ▸ M.2.2.1) (e5 (e0 ▸ M.2.2.1) ▸ M.2.2.2.1)
    rw [← eh] at w
    exact k.1 (w.symm.trans k.2)
  -- who may use it is as before, unless it says so
  have kept : ∀ {m0 : Mach}, Trap.Reached 0 X H0 m0 → m0.h = m.h → m0.c = m.c → m0.r 0 = m.r 0 → m0.r 16 < 2 ^ 47 → m.r 0 ≠ 6 → Trap.Step 0 m0 (.trap 0) m1 → m.r 0 ≠ 14 → keeper 0 m1.h q = keeper 0 m.h q := fun {m0} R0 eh ec e0 low6 n6 st n14 => by
    rw [← eh]
    exact (keeper_step R0 (by rw [eh]; exact r.1) st (fun ⟨_, w, e, E⟩ => goes_on low6 (by omega) ((Trap.Act.trap.inj e).symm ▸ E))).2 fun _ h => n14 (e0 ▸ h.2.2.1)
  have mine : ∀ {S' : Nat → Acc → Option Nat}, live 0 m1.h q → (∀ i, 1 ≤ i → i < 18 → reg 0 m1 q i = m.r i) → (∀ va a, mem m1 q va a = S' va a) → buf 0 m1.h q = buf 0 m.h q → len 0 m1.h q = len 0 m.h q → writer 0 m1.h q = writer 0 m.h q → keeper 0 m1.h q = keeper 0 m.h q →
      net m1 q = some (slot m q (viewOf (upd m.r 0 (reg 0 m1 q 0)) S')) := fun l g v b n w k => by
    rw [net_live l]; unfold task slot spot; rw [viewOf_ans g v, b, n, w, k]
  have all : ∀ {v : View}, (∀ x, x ≠ q → net m1 x = net m x) → net m1 q = some (slot m q v) →
      net m1 = ((net m).put q (some (slot m q s))).put q (some { slot m q s with v := v }) := fun h h' => by rw [put_put]; exact put_eq h h'
  have over : ∀ {T'}, (∀ x, x ≠ q → net m1 x = net m x) → net m1 q = T' → net m1 = ((net m).put q (some (slot m q s))).put q T' := fun h h' => by rw [put_put]; exact put_eq h h'
  have over2 : ∀ {i M B}, i ≠ q → (∀ x, x ≠ q → x ≠ i → net m1 x = net m x) → net m1 q = M → net m1 i = B → net m1 = (((net m).put q (some (slot m q s))).put q M).put i B := fun {i M B} ne h h' h2 => by
    rw [put_put]
    refine put_eq (fun x nx => ?_) h2
    by_cases xq : x = q
    · subst xq; rw [put_same]; exact h'
    · rw [put_ne xq]; exact h x xq nx
  have eo : m.r 0 = 7 → o1 = [.out (m.r 5 % 256)] := fun nr => by
    have ao : asked 0 m.r = m.r 5 % 256 := if_pos ⟨rfl, nr, low⟩
    have := Nat.mod_lt (m.r 5) (show 256 > 0 by decide)
    cases T with
    | quiet h => omega
    | out => rw [ao]
    | inp h => have := h.2.1; omega
    | rest h => have := h.2.1; omega
  by_cases n8 : m.r 0 = 8
  · -- 8, a character to read
    obtain ⟨x, rfl, _, a0, a5, g, _, k⟩ := call_reads R r low n8 T st
    obtain ⟨l1, b, n, v⟩ := k q r.1
    have lx : x < 2 ^ 64 := by cases T; assumption
    have ot : ∀ y, y ≠ q → net m1 y = net m y := fun y ne => by
      have R1 := T.reached (by cases st; assumption) R
      have z : r1 0 = m.r 0 := T.reg (by decide)
      exact (others R1 (q := q) r st ne (fun h => by have h : r1 0 = 3 := h; omega) (fun h => by have h : r1 0 = 0 := h; omega)).trans (net_regs fun r' => ne (runs_one R r r'))
    have this := Solo.Step.inp (W x) cs (g0 n8)
    rw [show s.back 0 = _ from start 0, view_put, OneCpu.W_nat lx] at this
    refine ⟨[.inp x], ?_, rfl⟩
    rw [all (v := viewOf (upd (upd m.r 0 0) 5 x) (mem m q)) ot ?_]
    · exact .own put_same this
    · rw [net_live l1]; unfold task
      have w := still (T.reached (by cases st; assumption) R) rfl rfl (T.reg (by decide)) (by omega) (by show r1 16 < _; rw [T.reg (by decide)]; exact low) (by omega) st (by omega) (by omega)
      have k' := kept (T.reached (by cases st; assumption) R) rfl rfl (T.reg (by decide)) (by show r1 16 < _; rw [T.reg (by decide)]; exact low) (by omega) st (by omega)
      unfold slot spot
      rw [show buf 0 m1.h q = _ from b, show len 0 m1.h q = _ from n, w, k', viewOf_congr (r' := upd (upd m.r 0 0) 5 x) (S' := mem m q) (fun i hi => ?_) v]
      · rfl
      unfold upd; split
      · rename_i h; subst h; exact a5
      · split
        · rename_i h; subst h; exact a0
        · rename_i h5 h0; exact g i (by omega) hi h5
  obtain rfl := T.same fun a => n8 a.2.1
  have st : Trap.Step 0 m (.trap 0) m1 := st
  by_cases n6 : m.r 0 = 6
  · -- 6, the end
    refine ⟨[], ?_, quiet T (by omega)⟩
    have d := (Trap.quits R r (.inr (.inr ⟨rfl, n6⟩)) st).1
    rw [over (fun x ne => others R r st ne (by omega) (by omega)) (net_dead d)]
    exact .quits (T := slot m q s) put_same cs (g0 n6)
  obtain ⟨l1, _, lt0, g⟩ := call_returns R r low n6 st
  have ot : ∀ y, y ≠ q → m.r 0 ≠ 0 → m.r 0 ≠ 3 → net m1 y = net m y := fun y ne a b => others R r st ne (fun h => absurd h b) (fun h => absurd h a)
  -- nothing but an answer
  have keep : m.r 0 ≠ 14 → keeper 0 m1.h q = keeper 0 m.h q := kept R rfl rfl rfl low n6 st
  have plain : m.r 0 ≠ 0 → m.r 0 ≠ 3 → m.r 0 ≠ 14 → (m.r 0 = 2 → reg 0 m1 q 0 ≠ 0) → (∀ va a, mem m1 q va a = mem m q va a) → buf 0 m1.h q = buf 0 m.h q → len 0 m1.h q = len 0 m.h q →
      net m1 = ((net m).put q (some (slot m q s))).put q (some { slot m q s with v := s.back (W (reg 0 m1 q 0)) }) := fun a b d c v bb n => by
    rw [start]; exact all (fun x ne => ot x ne a b) (mine l1 g v bb n (still R rfl rfl rfl (fun _ => rfl) low n6 st (fun h => absurd h b) c) (keep d))
  by_cases n13 : m.r 0 = 13
  · -- 13, who has knocked
    refine ⟨[], ?_, quiet T (by omega)⟩
    obtain ⟨_, _, _, _, k⟩ := call_knocks R r low st (.inr n13)
    obtain ⟨_, b, n, v⟩ := (k q).2 r.1
    have l16 : reg 0 m1 q 0 < 2 ^ 16 := by omega
    rw [plain (by omega) (by omega) (by omega) (by omega) v b n]
    exact .more put_same (.knocks cs (g0 n13) (by rw [OneCpu.W_nat (by omega)]; exact l16))
  by_cases n15 : m.r 0 = 15
  · -- 15, who somebody is
    refine ⟨[], ?_, quiet T (by omega)⟩
    obtain ⟨_, _, k⟩ := call_naming R r low st (.inl n15)
    obtain ⟨_, b, n, v⟩ := (k q).2 r.1
    have l16 : reg 0 m1 q 0 < 2 ^ 54 := by omega
    rw [plain (by omega) (by omega) (by omega) (by omega) v b n]
    exact .more put_same (.who cs (g0 n15) (by rw [OneCpu.W_nat (by omega)]; exact l16))
  have lt : reg 0 m1 q 0 < 100 := by omega
  by_cases n16 : m.r 0 = 16
  · -- 16, it hails somebody
    refine ⟨[], ?_, quiet T (by omega)⟩
    obtain ⟨_, _, k⟩ := call_naming R r low st (.inr n16)
    obtain ⟨_, b, n, v⟩ := (k q).2 r.1
    have a := call_hails R r low st n16
    rw [plain (by omega) (by omega) (by omega) (by omega) v b n]
    refine .more put_same (.hail cs (g0 n16) ?_)
    by_cases l : live 0 m.h (m.r 5 % 16) ∧ nameAt 0 m.h (m.r 5 % 16) = m.r 5
    · exact .inl (by rw [a.1 l]; rfl)
    · exact .inr (by rw [a.2 l]; rfl)
  by_cases n12 : m.r 0 = 12
  · -- 12, a knock
    refine ⟨[], ?_, quiet T (by omega)⟩
    obtain ⟨a, _, _, _, k⟩ := call_knocks R r low st (.inl n12)
    obtain ⟨_, b, n, v⟩ := (k q).2 r.1
    rw [plain (by omega) (by omega) (by omega) (by omega) v b n]
    refine .more put_same (.knock cs (g0 n12) ?_)
    by_cases l : live 0 m.h (m.r 5)
    · exact .inl (by rw [(a n12).1 l]; rfl)
    · exact .inr (by rw [(a n12).2 l]; rfl)
  by_cases n14 : m.r 0 = 14
  · -- 14, who may use its window
    refine ⟨[], ?_, quiet T (by omega)⟩
    obtain ⟨a1, a2, _, _, k⟩ := call_admits R r low st n14
    obtain ⟨_, b, n, v⟩ := (k q).2 r.1
    have w := still R rfl rfl rfl (fun _ => rfl) low n6 st (by omega) (by omega)
    have a5 : arg (slot m q s).v 5 = m.r 5 := A5
    by_cases c : 16 ≤ m.r 5 ∨ live 0 m.h (m.r 5)
    · have ok := a1 c
      have kp := (keeper_step R r.1 st fun ⟨_, w, e, E⟩ => goes_on low n6 ((Trap.Act.trap.inj e).symm ▸ E)).1 _ ⟨rfl, r, n14, rfl, low, ok⟩
      have M : net m1 q = some { slot m q s with v := s.back 0, only := min (arg s 5) 16 } := by
        rw [net_live l1]; unfold task slot spot; rw [viewOf_ans g v, show buf 0 m1.h q = _ from b, show len 0 m1.h q = _ from n, w, ok, show s.back 0 = _ from start 0, A5, kp]; rfl
      rw [over (fun x ne => ot x ne (by omega) (by omega)) M]
      exact .admits (T := slot m q s) put_same cs (g0 n14)
    · have no := a2 c
      have M := mine l1 g v b n w (((keeper_step R r.1 st fun ⟨_, w, e, E⟩ => goes_on low n6 ((Trap.Act.trap.inj e).symm ▸ E)).2 fun _ h => by have := h.2.2.2.2.2; omega))
      rw [no, ← show s.back 4 = _ from start 4] at M
      rw [all (fun x ne => ot x ne (by omega) (by omega)) M]
      exact .admits_not put_same cs (g0 n14) (by rw [a5]; omega)
  rcases (by omega : m.r 0 = 0 ∨ m.r 0 = 1 ∨ m.r 0 = 2 ∨ m.r 0 = 3 ∨ m.r 0 = 4 ∨ m.r 0 = 5 ∨ m.r 0 = 7 ∨ m.r 0 = 9 ∨ m.r 0 = 10 ∨ m.r 0 = 11 ∨ 16 < m.r 0) with nr | nr | nr | nr | nr | nr | nr | nr | nr | nr | nr
  · -- 0, a new process
    refine ⟨[], ?_, quiet T (by omega)⟩
    obtain ⟨v, w, z⟩ := launches_all R r low st nr
    have M := mine l1 g v (w q r.1.1).1 (w q r.1.1).2 (still R rfl rfl rfl (fun _ => rfl) low n6 st (by omega) (by omega)) (keep (by omega))
    by_cases c : reg 0 m1 q 0 < 16
    · obtain ⟨n1, li, _, f, u, V, W'⟩ := call_starts R r low st nr c
      have h5 : m.r 5 < 2 ^ 47 := by 
        obtain ⟨S, K, I, _⟩ := R.inv
        obtain ⟨S', K1, n, I', _, _, _, A, _⟩ := I.served r low (by omega) st
        rw [nr] at A; exact (A.new c).2.2
      have ne : reg 0 m1 q 0 ≠ q := fun e => n1 (by rw [e]; exact r.1)
      have hy : m.r 4 / 4096 < 2 ^ 52 := by have := bd 4 (by decide); omega
      generalize ei : reg 0 m1 q 0 = i at *
      have B : net m1 i = some ⟨newborn s (m.r 5) (m.r 4 / 4096), 0, 0, 16⟩ := by
        have k' : keeper 0 m1.h i = 16 := by
          obtain ⟨S, K, I, _⟩ := R.inv
          show warden (mark 0 m1.h i) = 16
          rw [mark_born I n1 st li]; rfl
        have w : writer 0 m1.h i = 16 := by
          obtain ⟨S, K, I, _⟩ := R.inv
          unfold writer; rw [mark_born I n1 st li]; rfl
        rw [net_live li]; unfold task slot spot
        rw [z c, if_pos rfl, w, k']
        have : newborn s (m.r 5) (m.r 4 / 4096) = newborn (viewOf m.r (mem m q)) (m.r 5) (m.r 4 / 4096) := by rw [e]; rfl
        rw [this, view_newborn hy V f W']
      rw [over2 ne (fun x xq nx => others R r st xq (by omega) fun _ => by rw [ei]; exact Ne.symm nx) M B]
      have := Step.starts (N := (net m).put q (some (slot m q s))) (q := q) (i := i) put_same cs (g0 nr) c ((put_ne ne).trans (net_dead n1)) (A5 ▸ h5) (fun a h => by have h : a.toNat / 4096 = arg s 4 / 4096 := h; rw [A4] at h; show s.rd a = true; rw [rd_]; unfold mem; rw [V _ h]; rfl)
      rw [show arg (slot m q s).v 5 = _ from A5, show arg (slot m q s).v 4 = _ from A4, show (slot m q s).v.back _ = _ from start _] at this; exact this
    · have := Step.starts_not (N := (net m).put q (some (slot m q s))) (a := W (reg 0 m1 q 0)) put_same cs (g0 nr) (by rw [nl lt]; omega) (by rw [nl lt]; exact lt)
      rw [show (slot m q s).v.back _ = _ from start _] at this
      have ot0 : ∀ x, x ≠ q → net m1 x = net m x := fun x ne => by
        by_cases l : x < 16
        · exact others R r st ne (by omega) fun _ h => c (h ▸ l)
        · rw [net_dead fun h => l h.1, net_dead fun h => l h.1]
      rw [all ot0 M]; exact this
  · -- 1, a page
    refine ⟨[], ?_, quiet T (by omega)⟩
    obtain ⟨a1, a2, a3⟩ := maps_all R r low st nr
    by_cases ok : reg 0 m1 q 0 = 0
    · obtain ⟨b1, b2, b3⟩ := a1 ok
      have M := mine l1 g b3 (a3 q r.1.1).1 (a3 q r.1.1).2 (still R rfl rfl rfl (fun _ => rfl) low n6 st (by omega) (by omega)) (keep (by omega))
      rw [ok] at M
      have pg : (s.back 0).page (arg s 5 / 4096) (s.st.g 4 != 0) = viewOf (upd m.r 0 0) (fun va a => if va / 4096 = m.r 5 / 4096 then (if a = .write ∧ m.r 4 = 0 ∨ a = .exec ∧ m.r 4 ≠ 0 then none else some 0) else sees 0 m q va a) := by
        rw [show s.back 0 = _ from start 0, A5]
        refine view_page fun va a => ?_
        have k : (s.st.g 4 != 0) = decide (m.r 4 ≠ 0) := by
          rw [show m.r 4 = arg s 4 from A4.symm, Bool.eq_iff_iff]
          simp only [bne_iff_ne, decide_eq_true_eq]
          exact not_congr ⟨fun h => by unfold arg; rw [h]; rfl, fun h => BitVec.eq_of_toNat_eq h⟩
        rw [k]; simp only [decide_eq_false_iff_not, decide_eq_true_eq, Classical.not_not]
      rw [all (fun x ne => ot x ne (by omega) (by omega)) M, ← pg]
      refine .own put_same (.page cs (g0 nr) (by show arg s 5 < _; rw [A5]; exact b1) fun a ha => ?_)
      have ha : a.toNat / 4096 = arg s 5 / 4096 := ha
      first | rw [A5] at ha | rw [A4] at ha
      show s.rd a = _
      rw [rd_, show mem m q a.toNat .read = none from Solo.sees_page ha.symm .read (b2 .read)]; rfl
    · rw [plain (by omega) (by omega) (by omega) (by omega) (a2 ok) (a3 q r.1.1).1 (a3 q r.1.1).2]
      exact .own put_same (.full cs (g0 nr) (nz lt ok) (by rw [nl lt]; exact lt))
  · -- 2, a window
    refine ⟨[], ?_, quiet T (by omega)⟩
    obtain ⟨a1, a2, a3, a4, _⟩ := opens_all R r low st nr
    by_cases ok : reg 0 m1 q 0 = 0
    · obtain ⟨b1, b2⟩ := a2 ok
      obtain ⟨c1, c2, c3⟩ := a1.1 ok
      have M : net m1 q = some ((slot m q s).opened (s.back 0) (arg s 5) (arg s 4)) := by
        have w : writer 0 m1.h q = 16 := by
          obtain ⟨S, K, I, _⟩ := R.inv
          exact (writer_step I r.1 st fun ⟨_, w, e, E⟩ => goes_on low n6 ((Trap.Act.trap.inj e).symm ▸ E)).2.1 ⟨rfl, r, nr, low, ok⟩
        rw [net_live l1]; unfold task slot spot; rw [viewOf_ans g a4, b1, b2, ok, show s.back 0 = _ from start 0, A5, A4, w, keep (by omega)]; rfl
      rw [over (fun x ne => ot x ne (by omega) (by omega)) M]
      exact .opens (T := slot m q s) put_same cs (g0 nr) (by rw [show arg (slot m q s).v 5 = _ from A5]; exact c1) (by rw [show arg (slot m q s).v 5 = _ from A5]; exact c2) (by rw [show arg (slot m q s).v 4 = _ from A4]; exact c3)
    · rw [plain (by omega) (by omega) (by omega) (by omega) a4 (a3 ok).1 (a3 ok).2]
      have no := mt a1.2 ok
      exact .opens_not put_same cs (g0 nr) (by rw [show arg (slot m q s).v 5 = _ from A5, show arg (slot m q s).v 4 = _ from A4]; omega) (nz lt ok) (by rw [nl lt]; exact lt)
  · -- 3, a message
    refine ⟨[], ?_, quiet T (by omega)⟩
    have rest : ∀ x, x ≠ q → live 0 m.h x → live 0 m1.h x ∧ ∀ i, i < 18 → reg 0 m1 x i = reg 0 m x i := fun x ne l => by
      obtain ⟨a, _, b, _⟩ := undisturbed R l (.cons st (.inl fun r' => ne (runs_one R r r')) .nil)
      exact ⟨a, b⟩
    have keeps_ : ∀ x, x ≠ q → live 0 m.h x → keeper 0 m1.h x = keeper 0 m.h x := fun x ne l => (keeper_step R l st fun h => ne (runs_one R r h.1)).2 fun _ h => ne (runs_one R r h.2.1)
    have none_ : ∀ x, ¬ live 0 m.h x → net m1 x = net m x := fun x l => by
      rw [net_dead l]
      refine net_dead fun l' => ?_
      obtain ⟨_, _, _, a, _⟩ := born R l st l'
      omega
    rcases sends_exactly R r low st nr with ⟨n0, why, same⟩ | ⟨lt', ad, s1, s2, n0, n1, lt1, z, same, flt, j, ans, out, into⟩
    · have M := same q r.1
      have ot3 : ∀ x, x ≠ q → net m1 x = net m x := fun x ne => by
        by_cases l : live 0 m.h x
        · obtain ⟨a, b⟩ := rest x ne l
          obtain ⟨c, d, f⟩ := same x l
          exact net_twin l ⟨a, b, c, d, f, writer_twin R st l (fun r' => ne (runs_one R r r')) f, keeps_ x ne l⟩
        · exact none_ x l
      rw [all ot3 (mine l1 g M.1 M.2.1 M.2.2 (still R rfl rfl rfl (fun _ => rfl) low n6 st (fun _ _ => M.2.2) (by omega)) (keep (by omega))), ← start]
      refine .sends_not put_same cs (g0 nr) (fun T' h => ?_) (nz lt n0) (by rw [nl lt]; exact lt)
      rw [show arg (slot m q s).v 5 = _ from A5] at h
      rw [show arg (slot m q s).v 4 = _ from A4, show arg (slot m q s).v 3 = _ from A3]
      have key : live 0 m.h (m.r 5) ∧ T'.len = len 0 m.h (m.r 5) ∧ T'.only = keeper 0 m.h (m.r 5) := by
        by_cases c : m.r 5 = q
        · rw [c, put_same] at h; cases h; rw [c]; exact ⟨r.1, rfl, rfl⟩
        · rw [put_ne c] at h; obtain ⟨a, b⟩ := net_some h; exact ⟨a, by rw [b]; rfl, by rw [b]; rfl⟩
      rw [key.2.1]; unfold Task.bars; rw [key.2.2]
      rcases why with h | h | h | h | h | h
      · exact absurd key.1 h
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr (.inl h)))
      · exact .inr (.inr (.inr (.inr ⟨h.2.1, h.2.2⟩)))
    · have wt := window_ok R lt'
      have at_ : ∀ v : View, slot m (m.r 5) v = ⟨v, buf 0 m.h (m.r 5), len 0 m.h (m.r 5), keeper 0 m.h (m.r 5)⟩ := fun v => by unfold slot spot; rw [if_neg (by omega)]
      have w : writer 0 m1.h (m.r 5) = q := by
        obtain ⟨S, K, I, _⟩ := R.inv
        exact (writer_step I lt' st fun ⟨_, w, e, E⟩ => goes_on low n6 ((Trap.Act.trap.inj e).symm ▸ E)).1 q (mails_of R r low st nr lt' (by unfold Trap.len at n1; omega) z)
      have nb : ∀ v : View, ¬ (slot m (m.r 5) v).bars q := fun v h => ad ⟨lt'.1, h⟩
      have w17 : (writer 0 m1.h (m.r 5) + 1) % 17 = q + 1 := by rw [w]; have := r.1.1; omega
      by_cases c : m.r 5 = q
      · -- to itself
        have ot3 : ∀ x, x ≠ q → net m1 x = net m x := fun x ne => by
          by_cases l : live 0 m.h x
          · obtain ⟨a, b⟩ := rest x ne l
            obtain ⟨c, d, f⟩ := same x l (by rw [c]; exact ne)
            exact net_twin l ⟨a, b, c, d, f, writer_twin R st l (fun r' => ne (runs_one R r r')) f, keeps_ x ne l⟩
          · exact none_ x l
        rw [c] at at_ z flt out n1 w17 nb
        have M : net m1 q = some ⟨{ s.back (W (reg 0 m1 q 0)) with st := { (s.back (W (reg 0 m1 q 0))).st with mem := fun x => byteOf (mem m1 q x.toNat .read) x } }, q + 1, 0, keeper 0 m.h q⟩ := by
          rw [net_live l1]; unfold task slot spot; rw [z, if_pos rfl, w17, start, keep (by omega)]
          refine congrArg (fun v => some (Task.mk v (q + 1) 0 (keeper 0 m.h q))) (view_eq (st_eq (funext fun i => ?_) ?_ rfl) ?_ (funext fun a => ?_) (funext fun a => ?_) (funext fun a => ?_))
          · show W (reg 0 m1 q i.val) = W (upd m.r 0 _ i.val)
            unfold upd; split
            · rename_i h; rw [h]
            · rename_i h; rw [g _ (by omega) (by omega)]
          · show flagsOf (W (reg 0 m1 q 17)) = _; rw [g 17 (by decide) (by decide)]; rfl
          · show W (reg 0 m1 q 16) = _; rw [g 16 (by decide) (by decide)]; rfl
          all_goals exact some_iff (flt _ _)
        rw [over ot3 M]
        have nb := nb s
        rw [at_] at nb ⊢
        refine .itself put_same cs (g0 nr) ((ag 5).trans c) (by show 0 < arg s 3; rw [A3]; exact n0) (by show arg s 3 ≤ _; rw [A3]; exact n1) nb (by rw [nl lt]; exact lt) fun x h => ?_
        have h : x.toNat < buf 0 m.h q ∨ buf 0 m.h q + 8 * arg s 3 ≤ x.toNat := h
        rw [A3] at h
        show byteOf _ x = s.st.mem x
        rw [mm_]; unfold mem
        rw [c] at wt
        rw [out _ _ (by unfold Outside; rcases ans with a | a <;> omega)]
      · -- to another one
        obtain ⟨nt, rt⟩ := rest _ c lt'
        have R1 := R.next st
        have B : net m1 (m.r 5) = some ⟨got (viewOf (reg 0 m (m.r 5)) (mem m (m.r 5))) s (m.r 4) (buf 0 m.h (m.r 5)) j, q + 1, 0, keeper 0 m.h (m.r 5)⟩ := by
          rw [net_live lt1]; unfold task slot spot; rw [z, if_pos rfl, w17, keeps_ _ c lt']
          refine congrArg (fun v => some (Task.mk v (q + 1) 0 (keeper 0 m.h (m.r 5)))) (view_eq (st_eq (funext fun i => ?_) ?_ (funext fun a => ?_)) ?_ (funext fun a => ?_) (funext fun a => ?_) (funext fun a => ?_))
          · exact congrArg W (rt _ (by omega))
          · exact congrArg (fun x => flagsOf (W x)) (rt 17 (by decide))
          · by_cases h : buf 0 m.h (m.r 5) ≤ a.toNat ∧ a.toNat < buf 0 m.h (m.r 5) + 8 * j
            · rw [if_pos h]
              generalize eb : buf 0 m.h (m.r 5) = b at *
              have jn : j ≤ m.r 3 := by rcases ans with a | a <;> omega
              obtain ⟨_, x⟩ := into ((a.toNat - b) / 8) (by omega)
              obtain ⟨_, x⟩ := x c
              have k1 := sees_word R1 lt1 (va := a.toNat) (va' := b + 8 * ((a.toNat - b) / 8)) (by omega) .read
              have k2 := sees_word R r.1 (va := m.r 4 + (a.toNat - b)) (va' := m.r 4 + 8 * ((a.toNat - b) / 8)) (by omega) .read
              rw [mm_, OneCpu.W_nat (by omega)]
              unfold mem
              rw [k1, k2, x]
              unfold byteOf
              rw [OneCpu.W_nat (by omega), show (m.r 4 + (a.toNat - b)) % 8 = a.toNat % 8 by omega]
            · rw [if_neg h]
              show byteOf (mem m1 (m.r 5) a.toNat .read) a = byteOf (mem m (m.r 5) a.toNat .read) a
              unfold mem; rw [out _ _ (by unfold Outside; omega)]
          · exact congrArg W (rt 16 (by decide))
          all_goals exact some_iff (flt _ _)
        have M := same q r.1 (Ne.symm c)
        have M := mine l1 g M.1 M.2.1 M.2.2 (still R rfl rfl rfl (fun _ => rfl) low n6 st (fun _ h => absurd h c) (by omega)) (keep (by omega))
        rw [over2 c (fun x xq nx => others R r st xq (fun _ => Ne.symm nx) (by omega)) M B]
        have w4 : ∀ i, i ≤ 8 * m.r 3 → (W (m.r 4 + i)).toNat = m.r 4 + i := fun i h => OneCpu.W_nat (by omega)
        have wb : ∀ i, i ≤ 8 * m.r 3 → (W (buf 0 m.h (m.r 5) + i)).toNat = buf 0 m.h (m.r 5) + i := fun i h => OneCpu.W_nat (by omega)
        have := Step.sends (N := (net m).put q (some (slot m q s))) (q := q) (R := slot m (m.r 5) (viewOf (reg 0 m (m.r 5)) (mem m (m.r 5)))) (j := j) (a := W (reg 0 m1 q 0)) put_same cs (g0 nr)
          (by show arg s 5 ≠ q; rw [A5]; exact c) (by show Net.put _ _ _ (arg s 5) = _; rw [A5, put_ne c, net_live lt']; rfl) (by show arg s 4 < _; rw [A4]; exact s1) (by show arg s 4 % 8 = 0; rw [A4]; exact s2) (by show 0 < arg s 3; rw [A3]; exact n0) (by show arg s 3 ≤ _; rw [A3]; exact n1) (nb _) (by rw [nl lt]; exact lt)
          (by
            rw [at_]
            show _ ∧ j = arg s 3 ∨ _ ∧ j < arg s 3 ∧ (s.rd (W (arg s 4 + 8 * j)) = false ∨ (mem m (m.r 5) (W (buf 0 m.h (m.r 5) + 8 * j)).toNat .write).isSome = false)
            rw [A3, A4]
            rcases ans with ⟨a, b⟩ | ⟨a, b, h⟩
            · exact .inl ⟨by rw [a]; rfl, b⟩
            · refine .inr ⟨nz lt a, b, ?_⟩
              rw [rd_, w4 _ (by omega), wb _ (by omega)]
              exact h.imp (fun h => by unfold mem; rw [h]; rfl) fun h => by unfold mem; rw [h]; rfl)
          (fun i hi => by
            rw [at_]
            show s.rd (W (arg s 4 + i)) = true ∧ (mem m (m.r 5) (W (buf 0 m.h (m.r 5) + i)).toNat .write).isSome = true
            have jn : j ≤ m.r 3 := by rcases ans with a | a <;> omega
            obtain ⟨x1, x2⟩ := into (i / 8) (by omega)
            rw [A4, rd_, w4 _ (by omega), wb _ (by omega)]
            refine ⟨Option.isSome_iff_ne_none.2 ?_, Option.isSome_iff_ne_none.2 ?_⟩
            · unfold mem; rw [sees_word R r.1 (va' := m.r 4 + 8 * (i / 8)) (by omega)]; exact (x2 c).1
            · unfold mem; rw [sees_word R lt' (va' := buf 0 m.h (m.r 5) + 8 * (i / 8)) (by omega)]; exact x1)
        rw [at_, show arg (slot m q s).v 5 = m.r 5 from ag 5, show arg (slot m q s).v 4 = m.r 4 from ag 4, show (slot m q s).v.back _ = _ from start _] at this
        exact this
  · -- 4, a page to execute
    refine ⟨[], ?_, quiet T (by omega)⟩
    obtain ⟨a1, a2, a3⟩ := publishes_all R r low st nr
    by_cases ok : reg 0 m1 q 0 = 0
    · obtain ⟨b1, b2, v, V, b3⟩ := a1 ok
      have M := mine l1 g b3 (a3 q r.1.1).1 (a3 q r.1.1).2 (still R rfl rfl rfl (fun _ => rfl) low n6 st (by omega) (by omega)) (keep (by omega))
      rw [ok] at M
      have hy : m.r 4 / 4096 < 2 ^ 52 := by have := bd 4 (by decide); omega
      have pg : copied (s.back 0) (arg s 5 / 4096) (arg s 4 / 4096) = viewOf (upd m.r 0 0) (fun va a => if va / 4096 = m.r 5 / 4096 then (if a = .write then none else some (v (va % 4096 / 8))) else sees 0 m q va a) := by
        rw [show s.back 0 = _ from start 0, A5, A4]
        exact view_copied hy V fun va a => rfl
      rw [all (fun x ne => ot x ne (by omega) (by omega)) M, ← pg]
      refine .more put_same (.publish cs (g0 nr) (by rw [show arg (slot m q s).v 5 = _ from A5]; exact b1) (fun a ha => ?_) fun a ha => ?_)
      · have ha : a.toNat / 4096 = arg s 5 / 4096 := ha
        first | rw [A5] at ha | rw [A4] at ha
        show s.rd a = _
        rw [rd_, show mem m q a.toNat .read = none from Solo.sees_page ha.symm .read (b2 .read)]; rfl
      · have ha : a.toNat / 4096 = arg s 4 / 4096 := ha
        first | rw [A5] at ha | rw [A4] at ha
        show s.rd a = _
        rw [rd_, show mem m q a.toNat .read = _ from V _ ha]; rfl
    · rw [plain (by omega) (by omega) (by omega) (by omega) (a2 ok) (a3 q r.1.1).1 (a3 q r.1.1).2]
      exact .more put_same (.publish_not cs (g0 nr) (nz lt ok) (by rw [nl lt]; exact lt))
  · -- 5, a page goes back
    refine ⟨[], ?_, quiet T (by omega)⟩
    obtain ⟨w1, w2⟩ := release_window R r low st nr
    obtain ⟨c1, c2⟩ := release_where R r low st nr
    have wr5 : s.wr (s.st.g 5) = (mem m q (m.r 5) .write).isSome := by rw [wr_, show (s.st.g 5).toNat = m.r 5 from ag 5]
    by_cases ok : reg 0 m1 q 0 = 0
    · obtain ⟨_, _, b3⟩ := call_releases R r low st nr ok
      have M := mine l1 g b3 w1 w2 (still R rfl rfl rfl (fun _ => rfl) low n6 st (by omega) (by omega)) (keep (by omega))
      rw [ok] at M
      have pg : gone (s.back 0) (arg s 5 / 4096) = viewOf (upd m.r 0 0) (fun va a => if va / 4096 = m.r 5 / 4096 then none else sees 0 m q va a) := by
        rw [show s.back 0 = _ from start 0, A5]
        exact view_gone fun va a => rfl
      rw [all (fun x ne => ot x ne (by omega) (by omega)) M, ← pg]
      exact .more put_same (.release cs (g0 nr) (by rw [show arg (slot m q s).v 5 = _ from A5]; exact (c1 ok).1) (wr5.trans (Option.isSome_iff_ne_none.2 (c1 ok).2)))
    · rw [plain (by omega) (by omega) (by omega) (by omega) (c2 ok).2 w1 w2]
      refine .more put_same (.release_not cs (g0 nr) ?_ (nz lt ok) (by rw [nl lt]; exact lt))
      rw [show arg (slot m q s).v 5 = _ from A5]
      exact (c2 ok).1.imp id fun h => wr5.trans (by rw [h]; rfl)
  · -- 7, a character to write
    obtain ⟨_, a0, _, k⟩ := call_writes R r low st nr
    obtain ⟨_, b, n, v⟩ := k q r.1
    refine ⟨[.out (m.r 5 % 256)], ?_, by rw [eo nr]⟩
    rw [plain (by omega) (by omega) (by omega) (by omega) v b n, a0]
    have := Solo.Step.out cs (g0 nr)
    rw [show (s.st.g 5).toNat = m.r 5 from A5] at this
    exact .own put_same this
  · -- 9, news
    refine ⟨[], ?_, quiet T (by omega)⟩
    obtain ⟨_, le, _, _, k⟩ := call_asks R r low st nr
    obtain ⟨_, b, n, v⟩ := (k q).2 r.1
    rw [plain (by omega) (by omega) (by omega) (by omega) v b n]
    exact .more put_same (.news cs (g0 nr) (by rw [nl lt]; exact le))
  · -- 10, sleep
    refine ⟨[], ?_, quiet T (by omega)⟩
    obtain ⟨le, _, _, _, k⟩ := call_naps R r low st nr
    obtain ⟨_, b, n, v⟩ := (k q).2 r.1
    rw [plain (by omega) (by omega) (by omega) (by omega) v b n]
    exact .own put_same (.sleep cs (g0 nr) (by rw [nl lt]; exact le))
  · -- 11, who has sent the message
    refine ⟨[], ?_, quiet T (by omega)⟩
    obtain ⟨a, _, _, k⟩ := call_tells R r low st nr
    obtain ⟨_, b, n, v⟩ := (k q).2 r.1
    have le := writer_le R r.1
    have e : writer 0 m.h q = (slot m q s).sender := by
      unfold Task.sender slot spot; dsimp only
      by_cases z : len 0 m.h q = 0
      · rw [if_pos z]
        by_cases c : writer 0 m.h q = 16
        · rw [c, if_neg (by omega)]
        · rw [if_pos (by omega)]; omega
      · rw [if_neg fun h => z h.1]; exact open_nobody R r.1 z
    rw [plain (by omega) (by omega) (by omega) (by omega) v b n, a, e]
    exact .asks put_same cs (g0 nr)
  · refine ⟨[], ?_, quiet T (by omega)⟩
    obtain ⟨a, v, b, n⟩ := unknown_service R r low st nr
    rw [plain (by omega) (by omega) (by omega) (by omega) v b n, a]
    exact .more put_same (.unknown cs (by rw [show arg (slot m q s).v 0 = _ from A0]; exact nr))
end
end Many

/-! ## Part 3. On the machine of UserCode.lean -/
namespace MIR.Calls.Paging.Process.Trap.Entry.UserCode
open MIR X86 Many
section
variable {u : ULay} {X : PMem} {H0 : FailKAT.Heap Val} {pc : Nat} {m0 : Mach} {l : List Round} {o : List Io}
/-- what is carried from an interrupt on, if no program does anything: `trap` has run once, and `w` has been written and read for it -/
def Once (p : Nat) (m : Mach) (why : Nat) (w : List Io) (m' : Mach) : Prop := ∃ r', Talks p m.h why m.r w r' ∧ Trap.Step p { m with r := r' } (.trap why) m'
/-- `user_quiet`, with what has been written and read -/
theorem user_once {s0 s m e s1 k o' s0' s'} (H : Hist u 0 X H0 pc m0 l o (.code s0 s)) (F : Fine 0 X H0 s m) (i : UStep u.int 0 s (.event e) s1) (P : AlongN u 0 (fun _ _ => False) (.code s0 s1) k o' (.code s0' s')) (u' : s'.mode = .user) :
    ∃ m', Once 0 m e.why o' m' ∧ Fine 0 X H0 s' m' ∧ m'.r 16 < 2 ^ 47 := by
  obtain ⟨m', F', r', T, st⟩ := P.along.arrives (T := Once 0 m e.why) (H.go (.user i)) (event_carries (w := []) H F i fun o1 r' m' T st => ⟨r', T, st⟩) (fun _ _ _ _ _ _ _ n _ => n.elim) u'
  exact ⟨m', ⟨r', T, st⟩, F', trap_low (F.heard i.isUser T) i.isUser st (F'.user.1 u')⟩
/-- **The same if the kernel comes to its end**: then no process is left -/
theorem user_stops {s0 s m e s1 k o' s0' s' o1 h} (H : Hist u 0 X H0 pc m0 l o (.code s0 s)) (F : Fine 0 X H0 s m) (i : UStep u.int 0 s (.event e) s1) (P : AlongN u 0 (fun _ _ => False) (.code s0 s1) k o' (.back s0' s')) (g : CStep u 0 (.back s0' s') o1 (some (.done h))) :
    ∃ m', Once 0 m e.why (o' ++ o1) m' ∧ Trap.Reached 0 X H0 m' ∧ m'.c = 0 := by
  cases (P.along.track (T := Once 0 m e.why) (fun _ _ _ _ _ _ _ n _ => n.elim) (H.go (.user i)) (event_carries (w := []) H F i fun o1 r' m' T st => ⟨r', T, st⟩)).2 with
  | here Q =>
    obtain ⟨_, s2, m2, F2, u2, eh, hw, t⟩ := Q
    generalize eo : some (Phase.done h) = q at g
    cases g with
    | stop _ Tk R e' =>
      obtain ⟨r', T', m', st, R', h1, h2⟩ := trap_ready F2 u2 eh (by omega : s'.g 0 < 2 ^ 64) Tk R (a := 0) e'
      exact ⟨m', t _ r' m' T' st, R'.reached, h2⟩
    | _ => cases eo
/-- **While only the program itself does something**, no other process changes -/
theorem user_alone {s0 s m o' s0' s' q} (H : Hist u 0 X H0 pc m0 l o (.code s0 s)) (F : Fine 0 X H0 s m) (md : s.mode = .user) (r : Running 0 m q) (P : Along u 0 (fun _ s' => s'.mode = .user) (.code s0 s) o' (.code s0' s')) (u' : s'.mode = .user) :
    ∃ m', Fine 0 X H0 s' m' ∧ Running 0 m' q ∧ ∀ x, x ≠ q → net m' x = net m x := by
  obtain ⟨m', F', a, b⟩ := P.arrives (T := fun _ m' => Running 0 m' q ∧ ∀ x, x ≠ q → net m' x = net m x) H (.here ⟨md, m, F, r, fun _ _ => rfl⟩) (fun s2 m2 d s3 w F2 us n ⟨r2, k⟩ => by
    refine ⟨fun m3 a st nt => ?_, fun e ed _ _ _ _ _ => ?_⟩
    · obtain ⟨lv, c3⟩ := ends_itself F2.reached r2.1 st fun ⟨_, why, e, _⟩ => nt why e
      refine ⟨⟨lv, ?_⟩, fun x ne => (user_net F2.reached st nt fun r' => ne (runs_one F2.reached r2 r')).trans (k x ne)⟩
      rw [c3, ← r2.2]
      cases st with
      | comp => rfl
      | write => unfold cpuWrite; split; rfl; split <;> rfl
      | trap => exact absurd rfl (nt _)
    · subst ed
      obtain ⟨_, e, _⟩ := OneCpu.before_event (s0 := s2) us
      rw [n] at e; cases e) u'
  exact ⟨m', F', a, b⟩
end
end MIR.Calls.Paging.Process.Trap.Entry.UserCode
namespace Many

/-! ## Part 4. Programs that are known: what a step is, if the next instruction is -/
open Machine (Word Reg)
open MIR.Calls.Paging.Process.Trap (Io)
open Solo (View)
open OneCpu (W)
section
variable {N N' : Net} {q : Nat} {T : Task} {e : List Io}
theorem Step.there (g : Step N q e N') : ∃ T, N q = some T := by cases g <;> exact ⟨_, ‹_›⟩
/-- an instruction -/
theorem Step.op (g : Step N q e N') (t : N q = some T) {o : Machine.Op} {n : Word} (h : T.v.next = some (o, n)) :
    e = [] ∧ ∃ any st ip, Machine.exec ⟨T.v.rd, T.v.wr, any⟩ n o T.v.st = some (st, ip) ∧ N' = N.put q (some { T with v := { T.v with st := st, ip := ip } }) := by
  have nc : ¬ T.v.calls := fun c => by rw [View.calls_next c] at h; cases h
  cases g with
  | own t' s =>
    cases t.symm.trans t'
    obtain ⟨a, any, st, ip, b, c⟩ := s.known h
    exact ⟨a, any, st, ip, b, by rw [c]⟩
  | more t' s => cases t.symm.trans t'; cases s <;> exact absurd ‹_› nc
  | opens t' c => cases t.symm.trans t'; exact absurd c nc
  | opens_not t' c => cases t.symm.trans t'; exact absurd c nc
  | sends t' c => cases t.symm.trans t'; exact absurd c nc
  | sends_not t' c => cases t.symm.trans t'; exact absurd c nc
  | itself t' c => cases t.symm.trans t'; exact absurd c nc
  | starts t' c => cases t.symm.trans t'; exact absurd c nc
  | starts_not t' c => cases t.symm.trans t'; exact absurd c nc
  | asks t' c => cases t.symm.trans t'; exact absurd c nc
  | admits t' c => cases t.symm.trans t'; exact absurd c nc
  | admits_not t' c => cases t.symm.trans t'; exact absurd c nc
  | quits t' c => cases t.symm.trans t'; exact absurd c nc
/-- closes the cases in which rax has another number -/
local macro "other_ " t:ident c:ident r:ident : tactic => `(tactic| (first
  | (cases Option.some.inj ($t |>.symm.trans ‹N q = some _›); first
      | exact absurd (($r).symm.trans ‹_›) (by decide)
      | (exfalso; have h := ‹16 < arg _ 0›; unfold arg at h; rw [$r:ident] at h; revert h; decide)
      | (rename_i h _; exact absurd (View.calls_next $c) (by rw [h]; nofun))
      | (rename_i h; exact absurd (View.calls_next $c) (by rw [h]; nofun)))))
/-- 0, a new process -/
theorem Step.call0 (g : Step N q e N') (t : N q = some T) (c : T.v.calls) (r : T.v.st.g 0 = 0) :
    e = [] ∧ ((∃ i, i < 16 ∧ N i = none ∧ (∀ a : Word, a.toNat / 4096 = arg T.v 4 / 4096 → T.v.rd a = true) ∧ N' = (N.put q (some { T with v := T.v.back (W i) })).put i (some ⟨newborn T.v (arg T.v 5) (arg T.v 4 / 4096), 0, 0, 16⟩)) ∨
      ∃ a : Word, 16 ≤ a.toNat ∧ a.toNat < 100 ∧ N' = N.put q (some { T with v := T.v.back a })) := by
  cases g with
  | own t' s => cases s <;> other_ t c r
  | more t' s => cases s <;> other_ t c r
  | starts t' _ _ a b _ d => cases t.symm.trans t'; exact ⟨rfl, .inl ⟨_, a, b, d, rfl⟩⟩
  | starts_not t' _ _ a b => cases t.symm.trans t'; exact ⟨rfl, .inr ⟨_, a, b, rfl⟩⟩
  | _ => other_ t c r
/-- 1, a page -/
theorem Step.call1 (g : Step N q e N') (t : N q = some T) (c : T.v.calls) (r : T.v.st.g 0 = 1) :
    e = [] ∧ ((∀ a : Word, a.toNat / 4096 = arg T.v 5 / 4096 → T.v.rd a = false) ∧ N' = N.put q (some { T with v := (T.v.back 0).page (arg T.v 5 / 4096) (T.v.st.g 4 != 0) }) ∨ ∃ a : Word, a ≠ 0 ∧ N' = N.put q (some { T with v := T.v.back a })) := by
  cases g with
  | own t' s =>
    cases s with
    | page _ _ _ a => cases t.symm.trans t'; exact ⟨rfl, .inl ⟨a, rfl⟩⟩
    | full _ _ a => cases t.symm.trans t'; exact ⟨rfl, .inr ⟨_, a, rfl⟩⟩
    | _ => other_ t c r
  | more t' s => cases s <;> other_ t c r
  | _ => other_ t c r
/-- 2, a window at a good address -/
theorem Step.call2 (g : Step N q e N') (t : N q = some T) (c : T.v.calls) (r : T.v.st.g 0 = 2) (h1 : arg T.v 5 < 2 ^ 47) (h2 : arg T.v 5 % 8 = 0) (h3 : arg T.v 4 ≤ 512) :
    e = [] ∧ N' = N.put q (some (T.opened (T.v.back 0) (arg T.v 5) (arg T.v 4))) := by
  cases g with
  | own t' s => cases s <;> other_ t c r
  | more t' s => cases s <;> other_ t c r
  | opens t' => cases t.symm.trans t'; exact ⟨rfl, rfl⟩
  | opens_not t' _ _ h => cases t.symm.trans t'; omega
  | _ => other_ t c r
/-- 3, a message to another process -/
theorem Step.call3 (g : Step N q e N') (t : N q = some T) (c : T.v.calls) (r : T.v.st.g 0 = 3) {R : Task} (ne : arg T.v 5 ≠ q) (to : N (arg T.v 5) = some R) :
    e = [] ∧ ((∃ j, ∃ a : Word, arg T.v 3 ≤ R.len ∧ (a = 0 ∧ j = arg T.v 3 ∨ a ≠ 0 ∧ j < arg T.v 3 ∧ (T.v.rd (W (arg T.v 4 + 8 * j)) = false ∨ R.v.wr (W (R.at_ + 8 * j)) = false)) ∧
        N' = (N.put q (some { T with v := T.v.back a })).put (arg T.v 5) (some ⟨got R.v T.v (arg T.v 4) R.at_ j, q + 1, 0, R.only⟩)) ∨
      ∃ a : Word, a ≠ 0 ∧ N' = N.put q (some { T with v := T.v.back a })) := by
  cases g with
  | own t' s => cases s <;> other_ t c r
  | more t' s => cases s <;> other_ t c r
  | sends t' _ _ _ to' _ _ _ b _ _ d => cases t.symm.trans t'; cases to.symm.trans to'; exact ⟨rfl, .inl ⟨_, _, b, d, rfl⟩⟩
  | sends_not t' _ _ _ a => cases t.symm.trans t'; exact ⟨rfl, .inr ⟨_, a, rfl⟩⟩
  | itself t' _ _ h => cases t.symm.trans t'; exact absurd h ne
  | _ => other_ t c r
/-- 11, who has sent the message -/
theorem Step.call11 (g : Step N q e N') (t : N q = some T) (c : T.v.calls) (r : T.v.st.g 0 = 11) : e = [] ∧ N' = N.put q (some { T with v := T.v.back (W T.sender) }) := by
  cases g with
  | own t' s => cases s <;> other_ t c r
  | more t' s => cases s <;> other_ t c r
  | asks t' => cases t.symm.trans t'; exact ⟨rfl, rfl⟩
  | _ => other_ t c r
/-- 7, 8 and 10: a character out, a character in, sleep -/
theorem Step.call7 (g : Step N q e N') (t : N q = some T) (c : T.v.calls) (r : T.v.st.g 0 = 7) : e = [.out ((T.v.st.g 5).toNat % 256)] ∧ N' = N.put q (some { T with v := T.v.back 0 }) := by
  cases g with
  | own t' s =>
    cases s with
    | out => cases t.symm.trans t'; exact ⟨rfl, rfl⟩
    | _ => other_ t c r
  | more t' s => cases s <;> other_ t c r
  | _ => other_ t c r
theorem Step.call8 (g : Step N q e N') (t : N q = some T) (c : T.v.calls) (r : T.v.st.g 0 = 8) : ∃ x : Word, e = [.inp x.toNat] ∧ N' = N.put q (some { T with v := { T.v.back 0 with st := (T.v.back 0).st.put 5 x } }) := by
  cases g with
  | own t' s =>
    cases s with
    | inp x => cases t.symm.trans t'; exact ⟨x, rfl, rfl⟩
    | _ => other_ t c r
  | more t' s => cases s <;> other_ t c r
  | _ => other_ t c r
theorem Step.call10 (g : Step N q e N') (t : N q = some T) (c : T.v.calls) (r : T.v.st.g 0 = 10) : e = [] ∧ ∃ a : Word, a.toNat ≤ 1 ∧ N' = N.put q (some { T with v := T.v.back a }) := by
  cases g with
  | own t' s =>
    cases s with
    | sleep _ _ a => cases t.symm.trans t'; exact ⟨rfl, _, a, rfl⟩
    | _ => other_ t c r
  | more t' s => cases s <;> other_ t c r
  | _ => other_ t c r
end
end Many
#print axioms Many.call_net
#print axioms Many.device_net
#print axioms MIR.Calls.Paging.Process.Trap.sends_exactly
#print axioms MIR.Calls.Paging.Process.Trap.Entry.UserCode.user_stops
