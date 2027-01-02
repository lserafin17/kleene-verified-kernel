-- SPDX-License-Identifier: Apache-2.0
/-
  A process among others that wants to go on: what is needed for "it gets on, on every run", in words of Trap.lean and UserCode.lean.

  `user_turn` in Turns.lean says that a program that has been interrupted runs again at the 16th time that a program gets the processor, at the latest, and `user_awaited` that the kernel doesn't come to its end before.  There is one more thing that could keep it waiting:
  the kernel rests when all programs sleep, until something is typed.  Here is that it doesn't, as long as somebody who is awake waits (`user_restless`, and `typed_restless` for everybody who is there when the serial port interrupts).
  And system calls 7, 8 and 10 take no frames, whoever else is there (`call_keeps`; `alone_keeps` in Answers.lean says it for a process that is alone).

  asm/Among.lean connects this with the kernel in the finished file.
-/
import Turns
import Answers
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option autoImplicit false
set_option linter.deprecated false

namespace MIR.Calls.Paging.Process.Trap
open MIR X86
section
variable {p : Nat} {X : PMem} {H0 : FailKAT.Heap Val} {s s' : Mach} {q : Nat}
/-- two sums that are equal, and all terms but one: then this one is, too -/
theorem sums_but {f g : Nat → Nat} {q : Nat} : ∀ {n}, (∀ x, x < n → x ≠ q → f x = g x) → sums f n + (if q < n then g q else 0) = sums g n + (if q < n then f q else 0)
  | 0, _ => rfl
  | n + 1, h => by
    have ih := sums_but (f := f) (g := g) (q := q) (n := n) fun x l => h x (by omega)
    unfold sums
    by_cases e : n = q
    · subst e
      rw [if_neg (Nat.lt_irrefl _), if_neg (Nat.lt_irrefl _)] at ih
      rw [if_pos (Nat.lt_succ_self _), if_pos (Nat.lt_succ_self _)]; omega
    · have := h n (Nat.lt_succ_self _) e
      by_cases c : q < n
      · rw [if_pos c, if_pos c] at ih; rw [if_pos (by omega), if_pos (by omega)]; omega
      · rw [if_neg c, if_neg c] at ih; rw [if_neg (by omega), if_neg (by omega)]; omega
/-- **System calls 7, 8 and 10 to 16 take no frames**, and give none back, whoever else is there -/
theorem call_keeps {s1 : Mach} {r' : Nat → Nat} {o1} (R : Reached p X H0 s) (r : Running p s q) (low : s.r 16 < 2 ^ 47) (nr : s.r 0 = 7 ∨ s.r 0 = 8 ∨ s.r 0 = 10 ∨ s.r 0 = 11 ∨ s.r 0 = 12 ∨ s.r 0 = 13 ∨ s.r 0 = 14 ∨ s.r 0 = 15 ∨ s.r 0 = 16) (T : Talks p s.h 0 s.r o1 r') (H : Step p { s with r := r' } (.trap 0) s1) : frames p s1.h q = frames p s.h q := by
  have nz : s.c ≠ 0 := by cases H; assumption
  have R1 := T.reached nz R
  have r0 : r' 0 = s.r 0 := T.reg (by decide)
  have e : nfree p s1.h = nfree p s.h := by
    rcases nr with nr | nr | nr | nr | nr
    · obtain rfl := T.same fun a => by have := a.2.1; omega
      exact (call_writes R r low H nr).2.2.1
    · obtain ⟨_, _, _, _, _, _, e, _⟩ := call_reads R r low nr T H; exact e
    · obtain rfl := T.same fun a => by have := a.2.1; omega
      exact (call_naps R r low H nr).2.2.2.1
    · obtain rfl := T.same fun a => by have := a.2.1; omega
      exact (call_tells R r low H nr).2.2.1
    · obtain rfl := T.same fun a => by have := a.2.1; omega
      rcases (by omega : (s.r 0 = 12 ∨ s.r 0 = 13 ∨ s.r 0 = 14) ∨ s.r 0 = 15 ∨ s.r 0 = 16) with nr | nr
      · exact (call_aside R r low H (nr.imp id fun h => h.imp id .inl)).2.1
      · exact (call_naming R r low H nr).2.1
  -- the others have what they had
  have o : ∀ x, x < 16 → x ≠ q → frames p s1.h x = frames p s.h x := fun x hx ne => by
    by_cases l : live p s.h x
    · refine (undisturbed_frames (s := { s with r := r' }) R1 l (.cons H (.inl fun h => ne ?_) .nil)).1
      obtain ⟨S, K, I, _⟩ := R.inv
      exact (I.running_iff.1 ⟨l, h.2⟩).2.symm.trans (I.running_iff.1 r).2
    · have l' : ¬ live p s1.h x := fun h => by
        obtain ⟨_, _, _, z, _⟩ := born R1 l H h
        have : r' 0 = 0 := z
        omega
      rw [dead_frames R hx l, dead_frames (R1.next H) hx l']
  have a := frames_sum R
  have b := frames_sum (R1.next H)
  have c := sums_but o
  rw [if_pos r.1.1, if_pos r.1.1] at c
  omega
end
end MIR.Calls.Paging.Process.Trap

namespace MIR.Calls.Paging.Process.Trap.Entry.UserCode
open MIR X86
section
variable {u : ULay} {p : Nat} {X : PMem} {H0 : FailKAT.Heap Val} {pc : Nat} {m0 : Mach} {l : List Round} {o : List Io}
/-- the kernel doesn't rest while a process that doesn't run is awake -/
theorem no_rest {m q why} {r r' : Nat → Nat} {o1} (R : Reached p X H0 m) (nz : m.c ≠ 0) (l : live p m.h q) (a : awake p m q) (nr : ¬ Running p m q) (Tk : Talks p m.h why r o1 r') : Io.rest ∉ o1 := fun h => by
  cases Tk with
  | rest _ A =>
    refine A.2.2 q l.1 (fun e => nr ⟨l, runs_cur R nz l ?_⟩) a
    have := l.1
    unfold dist; rw [← e]; omega
  | quiet => cases h
  | out => cases h with | tail _ h => cases h
  | inp => cases h with | tail _ h => cases h
/-- `keeps_soon`, with this in addition -/
theorem keeps_restless {q c} : KeepsN u p X H0 (Not c) fun k w m => Soon p q c k m ∧ Io.rest ∉ w := fun s m d s' k w F us n ⟨S, nr⟩ => by
  have K := keeps_soon (u := u) (p := p) (X := X) (H0 := H0) (q := q) (c := c) s m d s' k w F us n S
  refine ⟨fun m' b st nt => ⟨K.1 m' b st nt, nr⟩, fun e ed o1 r' m' Tk st => ⟨K.2 e ed o1 r' m' Tk st, fun h => ?_⟩⟩
  rcases List.mem_append.1 h with h | h
  · exact nr h
  · have md := us.isUser
    exact no_rest F.reached (F.user.1 md) S.1 S.2.1 (fun r => n (by rw [(F.runs md).1, r.2]; exact S.2.2.1)) Tk h
/-- what is known after the event is known when the kernel goes on: so it hasn't rested -/
theorem restless_ {s0 s m e s1 k o' s0' s' ob ph q c} (H : Hist u p X H0 pc m0 l o (.code s0 s)) (F : Fine p X H0 s m) (i : UStep u.int p s (.event e) s1) (P : AlongN u p (Not c) (.code s0 s1) k o' (.back s0' s'))
    (t : ∀ o1 r' m', Talks p m.h e.why m.r o1 r' → Trap.Step p { m with r := r' } (.trap e.why) m' → Soon p q c 1 m' ∧ Io.rest ∉ o1) (g : CStep u p (.back s0' s') ob (some ph)) : Io.rest ∉ o' ++ ob := by
  cases (P.lead (T := fun k w m => Soon p q c k m ∧ Io.rest ∉ w) H F i t keeps_restless).2 with
  | here Q =>
    obtain ⟨_, s2, m2, F2, u2, eh, hw, t⟩ := Q
    have fin : ∀ {r' w h' l'} {a : Nat}, Hears p s' ob r' → Runs prog (again p s' r') w (.done h' l') → l' 0 = .int a → Io.rest ∉ o' ++ ob := fun {r' w h' l' a} Tk R e' => by
      obtain ⟨r2, T', m', st, _⟩ := trap_ready F2 u2 eh (by omega : s'.g 0 < 2 ^ 64) Tk R e'
      exact (t _ r2 m' T' st).2
    generalize eq : some ph = oph at g
    cases g with
    | next _ Tk R e' => exact fin Tk R e'
    | stop _ Tk R e' => exact fin (a := 0) Tk R e'
    | _ => cases eq
/-- **While a program that has been interrupted waits for its turn, the kernel doesn't rest**, unless it has ended or has asked to sleep -/
theorem user_restless {s0 s e s1 k o' s0' s' ob ph} (H : Hist u p X H0 pc m0 l o (.code s0 s)) (i : UStep u.int p s (.event e) s1) (nE : ¬ Ended e.why s.reg) (nN : e.why = 0 → s.g 0 ≠ 10) (P : AlongN u p (Not s.cr3) (.code s0 s1) k o' (.back s0' s'))
    (g : CStep u p (.back s0' s') ob (some ph)) : Io.rest ∉ o' ++ ob := by
  have md := i.isUser
  obtain ⟨m, F⟩ : ∃ m, Fine p X H0 s m := by
    cases H.leads with
    | step m' => rw [md] at m'; cases m'
    | here Q => obtain ⟨_, _, _, _, m, _, F, _⟩ := Q; exact ⟨m, F⟩
  obtain ⟨hc, q, r⟩ := F.runs md
  refine restless_ (q := q) H F i P (fun o1 r' m' Tk st => ⟨soon_after F md r nE nN Tk st, fun h => ?_⟩) g
  cases Tk with
  | rest D _ => exact nN D.1 (by rw [← D.2.1, F.shows.r md 0 (by decide)]; rfl)
  | quiet => cases h
  | out => cases h with | tail _ h => cases h
  | inp => cases h with | tail _ h => cases h
/-- **... nor while a process waits that was there when the serial port interrupted**, awake or asleep -/
theorem typed_restless {s0 s s1 q k o' s0' s' ob ph} (H : Hist u p X H0 pc m0 l o (.code s0 s)) (i : UStep u.int p s (.event (.irq 36)) s1) (lq : live p s.h q) (low : s.ip < 2 ^ 47 ∨ s.cr3 ≠ cr3 p s.h q * 4096)
    (P : AlongN u p (Not (cr3 p s.h q * 4096)) (.code s0 s1) k o' (.back s0' s')) (g : CStep u p (.back s0' s') ob (some ph)) : Io.rest ∉ o' ++ ob := by
  have md := i.isUser
  obtain ⟨m, F⟩ : ∃ m, Fine p X H0 s m := by
    cases H.leads with
    | step m' => rw [md] at m'; cases m'
    | here Q => obtain ⟨_, _, _, _, m, _, F, _⟩ := Q; exact ⟨m, F⟩
  refine restless_ (q := q) H F i P (fun o1 r' m' Tk st => ⟨typed_after F md lq low Tk st, fun h => ?_⟩) g
  cases Tk with
  | rest D _ => exact absurd D.1 (Trap.Entry.irq_ne 36)
  | quiet => cases h
  | out => cases h with | tail _ h => cases h
  | inp => cases h with | tail _ h => cases h
end
end MIR.Calls.Paging.Process.Trap.Entry.UserCode
#print axioms MIR.Calls.Paging.Process.Trap.call_keeps
#print axioms MIR.Calls.Paging.Process.Trap.Entry.UserCode.user_restless
#print axioms MIR.Calls.Paging.Process.Trap.Entry.UserCode.typed_restless
