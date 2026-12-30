-- SPDX-License-Identifier: Apache-2.0
/-
  How long a program waits, on the machine of UserCode.lean.

  `turn` in Trap.lean says that a process that is awake gets its turn before 16 interrupts have passed.  `user_unnoticed` in UserView.lean says what a program finds when it runs again, if it does.  Here is what lies between: a program that has been interrupted runs again, unless it has ended or sleeps,
  when programs have got the processor 16 times, at the latest, whatever the others do.

    Part 1  steps of the machine, and how often a program has got the processor on the way (`AlongN`); a property of the state of Trap.lean that may depend on this number (`AlongN.track`)
    Part 2  the bound (`user_turn`, `user_awaited`), and the same for every process, asleep or not, after the serial port has interrupted (`user_typed`, `user_typed_awaited`)

  Main theorems: user_turn, user_awaited, user_typed, user_typed_awaited.  asm/KernelNotices.lean carries them to the kernel in the finished file.
-/
import UserView
open FailKAT
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace MIR.Calls.Paging.Process.Trap.Entry.UserCode
open MIR X86

/-! ## Part 1. Steps, and how often a program has got the processor -/
/-- a program gets the processor in this step: that is the `iretq` in the code of `user` -/
def starts : Phase → Phase → Nat
  | .code _ s, .code _ s' => if s.mode ≠ .user ∧ s'.mode = .user then 1 else 0
  | _, _ => 0
/-- **`Along`, with the number of times that a program has got the processor** on the way -/
inductive AlongN (u : ULay) (p : Nat) (A : Cpu → Cpu → Prop) (ph : Phase) : Nat → List Io → Phase → Prop
  | nil : AlongN u p A ph 0 [] ph
  | snoc {k w ph1 o1 ph'} : AlongN u p A ph k w ph1 → CStep u p ph1 o1 (some ph') → (∀ s0 s s1, ph1 = .code s0 s → ph' = .code s0 s1 → s.mode = .user → A s s1) → AlongN u p A ph (k + starts ph1 ph') (w ++ o1) ph'
section
variable {u : ULay} {p : Nat} {X : PMem} {H0 : Heap Val} {pc : Nat} {m0 : Mach} {l : List Round} {o : List Io} {T : Nat → List Io → Mach → Prop} {A : Cpu → Cpu → Prop}
theorem AlongN.along {ph k w ph'} (P : AlongN u p A ph k w ph') : Along u p A ph w ph' := by
  induction P with
  | nil => exact .nil
  | snoc _ g a ih => have := ih.trans (.cons g a .nil); rwa [List.append_nil] at this
/-- `Keeps` in UserView.lean, for a property that may depend on this number; it is one more for the next program -/
def KeepsN (u : ULay) (p : Nat) (X : PMem) (H0 : Heap Val) (A : Cpu → Cpu → Prop) (T : Nat → List Io → Mach → Prop) : Prop := ∀ s m d s' k w, Fine p X H0 s m → UStep u.int p s d s' → A s s' → T k w m →
  (∀ m' b, Trap.Step p m b m' → (∀ why, b ≠ .trap why) → T k w m') ∧ ∀ e, d = .event e → ∀ o1 r' m', Talks p m.h e.why m.r o1 r' → Trap.Step p { m with r := r' } (.trap e.why) m' → T (k + 1) (w ++ o1) m'
/-- the number for which the property will hold next: this one if a program runs, else one more -/
def Phase.upto (k : Nat) : Phase → Nat
  | .code _ s => if s.mode = .user then k else k + 1
  | _ => k + 1
/-- in the kernel's own code it stays, also when a program gets the processor -/
theorem upto_kern {s0 s i k o1 ph1} (md : s.mode = .kern i) (g : CStep u p (.code s0 s) o1 (some ph1)) : o1 = [] ∧ ph1.upto (k + starts (.code s0 s) ph1) = (Phase.code s0 s).upto k := by
  have nu : s.mode ≠ .user := by rw [md]; nofun
  have e0 : (Phase.code s0 s).upto k = k + 1 := if_neg nu
  refine ⟨by generalize some ph1 = q at g; cases g <;> rfl, ?_⟩
  rw [e0]
  cases ph1 with
  | code s1 s' =>
    unfold starts Phase.upto
    by_cases h : s'.mode = .user
    · dsimp only; rw [if_pos h, if_pos ⟨nu, h⟩]
    · dsimp only; rw [if_neg h, if_neg fun x => h x.2]
  | _ => rfl
/-- **A property that every step of Trap.lean keeps is carried along**, whatever the kernel's code and compiled code do in between -/
theorem AlongN.track {ph k' o' ph'} (P : AlongN u p A ph k' o' ph') (keeps : KeepsN u p X H0 A T) {k w} (H : Hist u p X H0 pc m0 l o ph) (L : Lead u p (Carries p X H0 (T (ph.upto k)) w) ph) :
    (∃ l', Hist u p X H0 pc m0 l' (o ++ o') ph') ∧ Lead u p (Carries p X H0 (T (ph'.upto (k + k'))) (w ++ o')) ph' := by
  induction P with
  | nil => rw [List.append_nil, List.append_nil]; exact ⟨⟨_, H⟩, L⟩
  | @snoc k1 w1 ph o1 ph1 _ g a ih =>
    obtain ⟨⟨l1, H⟩, L⟩ := ih
    refine ⟨⟨_, by rw [← List.append_assoc]; exact H.go g⟩, ?_⟩
    rw [← List.append_assoc, ← Nat.add_assoc]
    generalize k + k1 = k at L
    generalize w ++ w1 = w at L
    cases L with
    | step md _ _ nx =>
      obtain ⟨z1, z2⟩ := upto_kern (k := k) md g
      subst z1
      rw [z2, List.append_nil]; exact nx _ g
    | here Q =>
      generalize e : some ph1 = q at g
      cases ph with
      | done => cases g
      | code s0 s =>
        obtain ⟨md, m, F, t⟩ := Q
        have e0 : (Phase.code s0 s).upto k = k := if_pos md
        rw [e0] at t
        cases g with
        | one m' => rw [md] at m'; cases m'
        | ret m' => rw [md] at m'; cases m'
        | @user _ _ d s' us =>
          cases e
          have z : starts (.code s0 s) (.code s0 s') = 0 := if_neg fun x => x.1 md
          rw [List.append_nil, z, Nat.add_zero]
          have as := a s0 s s' rfl rfl md
          have q := F.quiet us
          have K := keeps s m d s' k w F us as t
          cases us with
          | @event e _ _ _ _ ok => exact event_carries H F (.event md ok) (K.2 e rfl)
          | _ =>
            obtain ⟨m', b, F', st, n⟩ := q nofun
            have md' : _ = Mode.user := F'.user.2 (by have := F.user.1 md; cases st <;> first | exact this | (unfold cpuWrite; split; exact this; split <;> exact this) | exact absurd rfl (n _))
            have e1 : ∀ s', s'.mode = Mode.user → (Phase.code s0 s').upto k = k := fun _ h => if_pos h
            rw [e1 _ md']
            exact .here ⟨md', m', F', K.1 m' b st n⟩
        | _ => cases e
      | back s0 s =>
        obtain ⟨eX, s1, m, F, u1, eh, hw, t⟩ := Q
        cases g with
        | @next _ _ _ _ _ sn _ _ _ _ Tk R e' z C' e1 e2 e3 =>
          cases e
          have e0 : (Phase.code sn sn).upto (k + 0) = k + 1 := if_neg (by rw [C'.mode]; nofun)
          show Lead u p (Carries p X H0 (T ((Phase.code sn sn).upto (k + 0))) (w ++ o1)) _
          rw [e0]
          obtain ⟨r', T', m', st, R', h1, h2⟩ := trap_ready F u1 eh (by omega : s.g 0 < 2 ^ 64) Tk R e'
          exact (call_fine F.tab C' (e1.trans eX) R' (e2.trans h1.symm) (e3.trans h2.symm) (h2 ▸ z)).imp fun _ ⟨s', e, md, F'⟩ => by subst e; exact ⟨md, m', F', t _ r' m' T' st⟩
        | stop => cases e; exact .here trivial
        | _ => cases e
/-- after an interrupt -/
theorem AlongN.lead {s0 s m e s1 ph k' o'} (P : AlongN u p A (.code s0 s1) k' o' ph) (H : Hist u p X H0 pc m0 l o (.code s0 s)) (F : Fine p X H0 s m) (i : UStep u.int p s (.event e) s1)
    (t : ∀ o1 r' m', Talks p m.h e.why m.r o1 r' → Trap.Step p { m with r := r' } (.trap e.why) m' → T 1 o1 m') (keeps : KeepsN u p X H0 A T) : (∃ l' o', Hist u p X H0 pc m0 l' o' ph) ∧ Lead u p (Carries p X H0 (T (ph.upto k')) o') ph := by
  have nu : s1.mode ≠ .user := by cases i; unfold deliver; dsimp only; nofun
  have e0 : (Phase.code s0 s1).upto 0 = 1 := if_neg nu
  obtain ⟨⟨l', h⟩, L⟩ := P.track (k := 0) (w := []) keeps (H.go (.user i)) (by rw [e0]; exact event_carries H F i t)
  rw [Nat.zero_add] at L
  exact ⟨⟨l', _, h⟩, L⟩
/-- ... at the end of the path, if a program runs there -/
theorem AlongN.arrives {s0 s m e s1 s0' s' k' o'} (P : AlongN u p A (.code s0 s1) k' o' (.code s0' s')) (H : Hist u p X H0 pc m0 l o (.code s0 s)) (F : Fine p X H0 s m) (i : UStep u.int p s (.event e) s1)
    (t : ∀ o1 r' m', Talks p m.h e.why m.r o1 r' → Trap.Step p { m with r := r' } (.trap e.why) m' → T 1 o1 m') (keeps : KeepsN u p X H0 A T) (u' : s'.mode = .user) : ∃ m', Fine p X H0 s' m' ∧ T k' o' m' := by
  have L := (P.lead H F i t keeps).2
  have e1 : (Phase.code s0' s').upto k' = k' := if_pos u'
  rw [e1] at L
  cases L with
  | step k => rw [u'] at k; cases k
  | here Q => exact Q.2

/-! ## Part 2. The bound -/
/-- the process `q` is there, is awake, and has its page tables at `c`; and it is its turn after `16 - k` interrupts, at the latest -/
def Soon (p q c k : Nat) (m : Mach) : Prop := live p m.h q ∧ awake p m q ∧ cr3 p m.h q * 4096 = c ∧ dist (num m.h (p + 131124)) q + k ≤ 16
/-- which process runs is changed by `trap` only -/
theorem cur_user {m m' b} (R : Reached p X H0 m) (st : Trap.Step p m b m') (n : ∀ why, b ≠ .trap why) : num m'.h (p + 131124) = num m.h (p + 131124) := by
  obtain ⟨S, K, I, _⟩ := R.inv
  obtain ⟨S', I', _⟩ := I.user st n
  rw [show num m.h (p + 131124) = K.cur from I.sys.num ext_cur, show num m'.h (p + 131124) = K.cur from I'.sys.num ext_cur]
/-- the process whose turn it is runs -/
theorem runs_cur {m q} (R : Reached p X H0 m) (nz : m.c ≠ 0) (l : live p m.h q) (z : dist (num m.h (p + 131124)) q = 0) : m.c = cr3 p m.h q := by
  obtain ⟨S, K, I, _⟩ := R.inv
  have hc : K.cur < 16 := by have := I.ok.cur; have := mt I.halted.2 nz; omega
  rw [show num m.h (p + 131124) = K.cur from I.sys.num ext_cur] at z
  have lq := l.1
  exact (I.running_iff.2 ⟨I.live.1 l, by unfold dist at z; omega⟩).2
theorem keeps_soon {q c} : KeepsN u p X H0 (Not c) fun k _ m => Soon p q c k m := by
  intro s m d s' k w F us n ⟨lv, ab, hc, ds⟩
  have md := us.isUser
  have nr : ¬ Running p m q := fun r => n (by rw [(F.runs md).1, r.2]; exact hc)
  refine ⟨fun m' b st nt => ?_, fun e _ o1 r' m' Tk st => ?_⟩
  · have A : Away p q m m' := .cons st (.inl nr) .nil
    refine ⟨(undisturbed F.reached lv A).1, sleeps_itself F.reached lv ab st (fun h => nr h.1) (fun h => nr h.2.1), by rw [away_cr3 F.reached lv A]; exact hc, ?_⟩
    rw [cur_user F.reached st nt]; exact ds
  · have R1 := Tk.reached (F.user.1 md) F.reached
    have nr1 : ¬ Running p { m with r := r' } q := nr
    have A : Away p q { m with r := r' } m' := .cons st (.inl nr1) .nil
    have aw := sleeps_itself R1 (q := q) lv ab st (fun h => nr1 h.1) (fun h => nr1 h.2.1)
    refine ⟨(undisturbed R1 lv A).1, aw, by rw [away_cr3 R1 lv A]; exact hc, ?_⟩
    have ds : dist (num m.h (p + 131124)) q + k ≤ 16 := ds
    have : dist (num m'.h (p + 131124)) q < dist (num m.h (p + 131124)) q := closer (m := { m with r := r' }) R1 lv aw nr1 st
    omega
/-- after the interrupt of a program that hasn't ended and doesn't want to sleep -/
theorem soon_after {s m e q} (F : Fine p X H0 s m) (md : s.mode = .user) (r : Running p m q) (nE : ¬ Ended e.why s.reg) (nN : e.why = 0 → s.g 0 ≠ 10) {o1 r' m'} (Tk : Talks p m.h (Event.why e) m.r o1 r') (st : Trap.Step p { m with r := r' } (.trap e.why) m') : Soon p q s.cr3 1 m' := by
  have nE' : ¬ Ended e.why m.r := by
    unfold Ended at nE ⊢; rw [F.shows.r md 16 (by decide), F.shows.r md 0 (by decide)]; exact nE
  have R1 := Tk.reached (F.user.1 md) F.reached
  have r1 : Running p { m with r := r' } q := r
  have ne : ¬ Ended e.why r' := mt Tk.ended.1 nE'
  have ⟨a, c⟩ := trap_keeps R1 (q := q) r.1 (.inr ne) st
  refine ⟨a, sleeps_itself R1 (q := q) r.1 (runs_awake R1 r1) st (fun ⟨_, w, e1, E⟩ => ?_) (fun h => ?_), ?_, ?_⟩
  · injection e1 with e1; exact ne (e1 ▸ E)
  · have e0 : e.why = 0 := by have := h.1; injection this
    have : r' 0 = 10 := h.2.2.1
    rw [Tk.reg (by decide), F.shows.r md 0 (by decide)] at this
    exact nN e0 this
  · rw [c, (F.runs md).1, ← r.2]
  · have : dist (num m'.h (p + 131124)) q < 16 := Nat.mod_lt _ (by decide)
    omega
/-- **A program that is interrupted runs again at the 16th time that a program gets the processor, at the latest**, whatever the others do, unless it has ended or has asked to sleep: on a path on which it doesn't run again, that has happened at most 16 times, and at the 16th time it is the one that runs -/
theorem user_turn {s0 s e s1 k o' s0' s'} (H : Hist u p X H0 pc m0 l o (.code s0 s)) (i : UStep u.int p s (.event e) s1) (nE : ¬ Ended e.why s.reg) (nN : e.why = 0 → s.g 0 ≠ 10) (P : AlongN u p (Not s.cr3) (.code s0 s1) k o' (.code s0' s')) (u' : s'.mode = .user) :
    k ≤ 16 ∧ (k = 16 → s'.cr3 = s.cr3) := by
  have md := i.isUser
  obtain ⟨m, F⟩ : ∃ m, Fine p X H0 s m := by
    cases H.leads with
    | step m' => rw [md] at m'; cases m'
    | here Q => obtain ⟨_, _, _, _, m, _, F, _⟩ := Q; exact ⟨m, F⟩
  obtain ⟨hc, q, r⟩ := F.runs md
  obtain ⟨m', F', a, b, c, d⟩ := P.arrives (T := fun k _ m => Soon p q s.cr3 k m) H F i (fun _ r' m' Tk st => soon_after F md r nE nN Tk st) keeps_soon u'
  refine ⟨by omega, fun e => ?_⟩
  have z : dist (num m'.h (p + 131124)) q = 0 := by omega
  rw [(F'.runs u').1, runs_cur F'.reached (F'.user.1 u') a z]; exact c
/-- **... and the kernel doesn't come to its end before that** -/
theorem user_awaited {s0 s e s1 k o' s0' s' o1 h} (H : Hist u p X H0 pc m0 l o (.code s0 s)) (i : UStep u.int p s (.event e) s1) (nE : ¬ Ended e.why s.reg) (nN : e.why = 0 → s.g 0 ≠ 10) (P : AlongN u p (Not s.cr3) (.code s0 s1) k o' (.back s0' s')) : ¬ CStep u p (.back s0' s') o1 (some (.done h)) := by
  intro g
  have md := i.isUser
  obtain ⟨m, F⟩ : ∃ m, Fine p X H0 s m := by
    cases H.leads with
    | step m' => rw [md] at m'; cases m'
    | here Q => obtain ⟨_, _, _, _, m, _, F, _⟩ := Q; exact ⟨m, F⟩
  obtain ⟨hc, q, r⟩ := F.runs md
  cases (P.lead (T := fun k _ m => Soon p q s.cr3 k m) H F i (fun _ r' m' Tk st => soon_after F md r nE nN Tk st) keeps_soon).2 with
  | here Q =>
    obtain ⟨_, s2, m2, F2, u2, eh, hw, t⟩ := Q
    generalize eo : some (Phase.done h) = q at g
    cases g with
    | stop _ Tk R e' =>
      obtain ⟨r', T', m', st, R', h1, h2⟩ := trap_ready F2 u2 eh (by omega : s'.g 0 < 2 ^ 64) Tk R (a := 0) e'
      exact (halts_empty R'.reached h2).1 _ (t _ r' m' T' st).1
    | _ => cases eo
/-- where the page tables of a process are is a small number -/
theorem root_small {s0 s q} (H : Hist u p X H0 pc m0 l o (.code s0 s)) (md : s.mode = .user) (l : live p s.h q) : cr3 p s.h q * 4096 < 2 ^ 64 := by
  obtain ⟨m, F⟩ : ∃ m, Fine p X H0 s m := by
    cases H.leads with
    | step m' => rw [md] at m'; cases m'
    | here Q => obtain ⟨_, _, _, _, m, _, F, _⟩ := Q; exact ⟨m, F⟩
  obtain ⟨S, K, I, _⟩ := F.reached.inv
  rw [← F.shows.h] at l ⊢
  have l := I.live.1 l
  have := root_le I.sys.good.1 l
  rw [I.sys.cr3 l]; omega
/-- after an interrupt by the serial port, whoever ran: every process that is there then is awake, and gets its turn -/
theorem typed_after {s m q} (F : Fine p X H0 s m) (md : s.mode = .user) (l : live p s.h q) (low : s.ip < 2 ^ 47 ∨ s.cr3 ≠ cr3 p s.h q * 4096) {o1 r' m'} (Tk : Talks p m.h (Event.why (.irq 36)) m.r o1 r') (st : Trap.Step p { m with r := r' } (.trap (Event.why (.irq 36))) m') :
    Soon p q (cr3 p s.h q * 4096) 1 m' := by
  have l : live p m.h q := by rw [F.shows.h]; exact l
  have R1 := Tk.reached (F.user.1 md) F.reached
  have ⟨a, c⟩ := trap_keeps R1 (q := q) l (by
    rcases low with low | n
    · exact .inr (mt Tk.ended.1 (irq_goes_on 36 (by rw [F.shows.r md 16 (by decide)]; exact low)))
    · refine .inl fun r => n ?_
      rw [(F.runs md).1, ← F.shows.h]; exact congrArg (· * 4096) r.2) st
  refine ⟨a, typed_wakes R1 st a, by rw [c, ← F.shows.h], ?_⟩
  have : dist (num m'.h (p + 131124)) q < 16 := Nat.mod_lt _ (by decide)
  omega
/-- **When something is typed, everybody gets a turn soon, also whoever sleeps**: the serial port interrupts the program that runs, and `q` is any process that is there.  Then `q` runs at the 16th time that a program gets the processor, at the latest, whatever the others do.  (The program that is interrupted must be at an address in the lower half, or it ends.) -/
theorem user_typed {s0 s s1 q k o' s0' s'} (H : Hist u p X H0 pc m0 l o (.code s0 s)) (i : UStep u.int p s (.event (.irq 36)) s1) (lq : live p s.h q) (low : s.ip < 2 ^ 47 ∨ s.cr3 ≠ cr3 p s.h q * 4096)
    (P : AlongN u p (Not (cr3 p s.h q * 4096)) (.code s0 s1) k o' (.code s0' s')) (u' : s'.mode = .user) : k ≤ 16 ∧ (k = 16 → s'.cr3 = cr3 p s.h q * 4096) := by
  have md := i.isUser
  obtain ⟨m, F⟩ : ∃ m, Fine p X H0 s m := by
    cases H.leads with
    | step m' => rw [md] at m'; cases m'
    | here Q => obtain ⟨_, _, _, _, m, _, F, _⟩ := Q; exact ⟨m, F⟩
  obtain ⟨m', F', a, b, c, d⟩ := P.arrives (T := fun k _ m => Soon p q (cr3 p s.h q * 4096) k m) H F i (fun _ r' m' Tk st => typed_after F md lq low Tk st) keeps_soon u'
  refine ⟨by omega, fun e => ?_⟩
  have z : dist (num m'.h (p + 131124)) q = 0 := by omega
  rw [(F'.runs u').1, runs_cur F'.reached (F'.user.1 u') a z]; exact c
/-- ... and the kernel doesn't come to its end before that -/
theorem user_typed_awaited {s0 s s1 q k o' s0' s' o1 h} (H : Hist u p X H0 pc m0 l o (.code s0 s)) (i : UStep u.int p s (.event (.irq 36)) s1) (lq : live p s.h q) (low : s.ip < 2 ^ 47 ∨ s.cr3 ≠ cr3 p s.h q * 4096)
    (P : AlongN u p (Not (cr3 p s.h q * 4096)) (.code s0 s1) k o' (.back s0' s')) : ¬ CStep u p (.back s0' s') o1 (some (.done h)) := by
  intro g
  have md := i.isUser
  obtain ⟨m, F⟩ : ∃ m, Fine p X H0 s m := by
    cases H.leads with
    | step m' => rw [md] at m'; cases m'
    | here Q => obtain ⟨_, _, _, _, m, _, F, _⟩ := Q; exact ⟨m, F⟩
  cases (P.lead (T := fun k _ m => Soon p q (cr3 p s.h q * 4096) k m) H F i (fun _ r' m' Tk st => typed_after F md lq low Tk st) keeps_soon).2 with
  | here Q =>
    obtain ⟨_, s2, m2, F2, u2, eh, hw, t⟩ := Q
    generalize eo : some (Phase.done h) = q at g
    cases g with
    | stop _ Tk R e' =>
      obtain ⟨r', T', m', st, R', h1, h2⟩ := trap_ready F2 u2 eh (by omega : s'.g 0 < 2 ^ 64) Tk R (a := 0) e'
      exact (halts_empty R'.reached h2).1 _ (t _ r' m' T' st).1
    | _ => cases eo
end
end MIR.Calls.Paging.Process.Trap.Entry.UserCode
#print axioms MIR.Calls.Paging.Process.Trap.Entry.UserCode.user_turn
#print axioms MIR.Calls.Paging.Process.Trap.Entry.UserCode.user_awaited
#print axioms MIR.Calls.Paging.Process.Trap.Entry.UserCode.user_typed
#print axioms MIR.Calls.Paging.Process.Trap.Entry.UserCode.user_typed_awaited
