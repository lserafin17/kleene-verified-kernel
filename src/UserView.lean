-- SPDX-License-Identifier: Apache-2.0
/-
  What a program notices, on the machine of UserCode.lean, where user mode is a function that the compiled kernel calls.  Entry.lean has these theorems for its own arrangement, in which machine code calls `trap`:
  a program doesn't notice an interrupt, a page that it gives back is gone, and programs don't change.  UserCode.lean only says that each state is one of Trap.lean, and that the calls are a history of it;
  that is about one state, or about calls, not about what one program finds before and after others have run.

    Part 1  steps of the machine, one after the other, with a condition on what programs do (`Along`), and a property of the state of Trap.lean that is carried along (`Along.track`)
    Part 2  the same for three such properties
    Part 3  the theorems about programs: from two states in which a program runs, and what happened in Trap.lean in between
    Part 4  a program that a device interrupts can always run again, so these theorems speak about something

  Main theorems: user_unnoticed, user_gives_back, user_writes, user_reads, user_asks, user_sleeps, user_same_program, user_comes_back.  asm/WholeTlb.lean carries them to the assembly of the compiled kernel.
-/
import UserCode
open FailKAT
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace MIR.Calls.Paging.Process.Trap.Entry.UserCode
open MIR X86

/-! ## Part 1. Steps, and what is carried along -/
/-- **From `ph` to `ph'` by any number of steps**, in which `o` is written and read, and where each step from `s` to `s1` while a program runs is as `A s s1` says: the program computes or writes, or it is interrupted.  About all other steps nothing is said. -/
inductive Along (u : ULay) (p : Nat) (A : Cpu → Cpu → Prop) : Phase → List Io → Phase → Prop
  | nil {ph} : Along u p A ph [] ph
  | cons {ph o1 ph1 o ph'} : CStep u p ph o1 (some ph1) → (∀ s0 s s1, ph = .code s0 s → ph1 = .code s0 s1 → s.mode = .user → A s s1) → Along u p A ph1 o ph' → Along u p A ph (o1 ++ o) ph'
/-- no program runs whose page tables are at `c` -/
def Not (c : Nat) (s _ : Cpu) : Prop := s.cr3 ≠ c
/-- the program whose page tables are at `c` doesn't end: it doesn't ask for that, does nothing wrong, and doesn't get to the upper half -/
def Lives (u : ULay) (c : Nat) (s s1 : Cpu) : Prop := s.cr3 = c → ∀ e cs ss err, e.ok → s1 = deliver u.int s e cs ss err → ¬ Ended e.why s.reg
/-- an interrupt by a device doesn't end a program, at an address in the lower half.  (That needs `e.ok` in `Lives`: the same state would come out for an "exception" with the number 32, which there isn't) -/
theorem lives_irq {u : ULay} {c : Nat} {s : Cpu} {v cs ss err : Nat} (ok : (Event.irq v).ok) (low : s.ip < 2 ^ 47) : Lives u c s (deliver u.int s (.irq v) cs ss err) := by
  intro _ e cs' ss' err' ok' q
  have md : Mode.kern (idt v).1 = Mode.kern (idt e.vec.1).1 := congrArg Cpu.mode q
  injection md with md
  obtain ⟨h1, _, h2⟩ := ok
  have lv : (idt v).1 = 3 ∨ (idt v).1 = 6 := by
    by_cases c : v = 36
    · subst c; exact .inr rfl
    · unfold idt; rw [if_neg h2, if_neg c, if_pos h1]; exact .inl rfl
  have three : ∀ n, n < 32 → (idt n).1 ≠ 3 ∧ (idt n).1 ≠ 6 := by decide
  cases e with
  | irq w => exact irq_goes_on w low
  | exc w => have t := three w ok'; have md : (idt v).1 = (idt w).1 := md; omega
  | int n =>
    by_cases h : n = 128
    · subst h; have md : (idt v).1 = 0 := md; omega
    · have t := three 13 (by decide)
      rw [show (Event.int n).vec = (13, true) by
        show (if (idt n).2 then (n, false) else (13, true)) = _
        rw [if_neg]; unfold idt; rw [if_neg h]; split
        · nofun
        · split
          · nofun
          · split <;> nofun] at md
      have md : (idt v).1 = (idt 13).1 := md
      omega
section
variable {u : ULay} {p : Nat} {X : PMem} {H0 : Heap Val} {pc : Nat} {m0 : Mach} {l : List Round} {o : List Io} {T : List Io → Mach → Prop} {A : Cpu → Cpu → Prop}
theorem Along.trans {a b c o'} (P : Along u p A a o b) (Q : Along u p A b o' c) : Along u p A a (o ++ o') c := by
  induction P with
  | nil => exact Q
  | cons g h _ ih => rw [List.append_assoc]; exact .cons g h (ih Q)
/-- what is carried along: while a program runs, and `w` has been written and read on the way, the state of Trap.lean has the property `T w`; and when `user` has returned, it has it after the next character, if the program asks for one, and `trap` -/
def Carries (p : Nat) (X : PMem) (H0 : Heap Val) (T : List Io → Mach → Prop) (w : List Io) : Phase → Prop
  | .code _ s => s.mode = .user ∧ ∃ m, Fine p X H0 s m ∧ T w m
  | .back _ s => s.X = X ∧ ∃ s1 m, Fine p X H0 s1 m ∧ s1.mode = .user ∧ s.h = storeRegs p m.r m.h ∧ s.g 0 < 4 ∧ ∀ o1 r' m', Talks p m.h (s.g 0) m.r o1 r' → Trap.Step p { m with r := r' } (.trap (s.g 0)) m' → T (w ++ o1) m'
  | .done _ => True
/-- **A call of `user`** gets to the program that `c` names, and nothing has happened in Trap.lean (`call_leads` says only that no more has happened than a program can do) -/
theorem call_fine {s m} (KT : KTab X) (C : Called u s) (eX : s.X = X) (R : Ready' p X H0 m) (eh : s.h = m.h) (ec : s.g 4 = m.c) (z : m.c ≠ 0) :
    Lead u p (fun ph => ∃ s', ph = .code s s' ∧ s'.mode = .user ∧ Fine p X H0 s' m) (.code s s) := by
  obtain ⟨S, K, I, F⟩ := R.inv
  have H : Has18 p s.h K.frame := eh ▸ has18 I.sys
  have rr : ∀ i, i < 18 → m.r i = K.frame i := fun i hi => by rw [R.r, ← eh]; exact has_num H hi
  have hc : m.c < 2 ^ 40 := by
    rw [I.top]; unfold St.cr3; split
    · decide
    · have := root_le I.sys.good.1 (I.cur_live (by have := I.ok.cur; omega)); omega
  refine leave_run C (eX ▸ KT) (ec ▸ z) (fun a l acc => ?_) H (ec ▸ hc) (rr 16 (by decide) ▸ R.low z) (rr 17 (by decide) ▸ R.leg z) fun s' e1 e2 md ec' er' sv => ?_
  · rw [Nat.mul_div_cancel _ (by decide), eh, eX, ec, ← R.mem]; exact I.mapped (R.mem ▸ KT) z l acc
  · exact ⟨s', rfl, md, KT, ⟨R.mem.trans (eX.symm.trans e1.symm), eh.symm.trans e2.symm, fun _ i hi => (rr i hi).trans (er' i hi).symm, by rw [if_neg (by rw [md]; nofun), ec', ec]⟩, R.reached,
      ⟨S, K, I, F⟩, fun _ => (congrArg _ ((er' 17 (by decide)).trans (rr 17 (by decide)).symm)).trans (R.leg z), ⟨by rw [md]; nofun, fun h => absurd h z⟩, by rw [md]; nofun⟩
/-- an interrupt gets back to the caller of `user`, and a character, if the program asks for one, and `trap` are what happens next -/
theorem event_carries {s0 s m e s1 w} (H : Hist u p X H0 pc m0 l o (.code s0 s)) (F : Fine p X H0 s m) (i : UStep u.int p s (.event e) s1)
    (t : ∀ o1 r' m', Talks p m.h e.why m.r o1 r' → Trap.Step p { m with r := r' } (.trap e.why) m' → T (w ++ o1) m') :
    Lead u p (Carries p X H0 T w) (.code s0 s1) :=
  (user_returns H i).imp fun ph ⟨s', e1, g0, eh, eX, _⟩ => by
    subst e1
    have md := i.isUser
    refine ⟨eX.trans F.eX, s, m, F, md, ?_, ?_, fun o1 r' m' T st => t o1 r' m' (g0 ▸ T) (g0 ▸ st)⟩
    · rw [eh, F.shows.h]; exact store_congr fun i hi => (F.shows.r md i hi).symm
    · rw [g0]; exact why_lt4 e
/-- `T` is kept by whatever happens in Trap.lean: when a program does something, from `s` to `s'` as `A` says, in Trap.lean by the step `b` from `m` to `m'`; and when it is interrupted, by the next character, if it asks for one, and `trap` -/
def Keeps (u : ULay) (p : Nat) (X : PMem) (H0 : Heap Val) (A : Cpu → Cpu → Prop) (T : List Io → Mach → Prop) : Prop := ∀ s m d s' w, Fine p X H0 s m → UStep u.int p s d s' → A s s' → T w m →
  (∀ m' b, Trap.Step p m b m' → (∀ why, b ≠ .trap why) → T w m') ∧ ∀ e, d = .event e → ∀ o1 r' m', Talks p m.h e.why m.r o1 r' → Trap.Step p { m with r := r' } (.trap e.why) m' → T (w ++ o1) m'
/-- **A property that every step of Trap.lean keeps is carried along**, whatever the kernel's code and compiled code do in between -/
theorem Along.track {ph ph' o'} (P : Along u p A ph o' ph') (keeps : Keeps u p X H0 A T) :
    ∀ {l o w}, Hist u p X H0 pc m0 l o ph → Lead u p (Carries p X H0 T w) ph → (∃ l', Hist u p X H0 pc m0 l' (o ++ o') ph') ∧ Lead u p (Carries p X H0 T (w ++ o')) ph' := by
  induction P with
  | nil => intro l o w H L; rw [List.append_nil, List.append_nil]; exact ⟨⟨_, H⟩, L⟩
  | @cons ph o1 ph1 o' ph' g a _ ih =>
    intro l o w H L
    rw [← List.append_assoc, ← List.append_assoc]
    refine ih (H.go g) ?_
    cases L with
    | step _ _ _ k =>
      have z : o1 = [] := by
        generalize eo : some ph1 = q at g
        cases g with
        | _ => rfl
      subst z; rw [List.append_nil]; exact k _ g
    | here Q =>
      generalize e : some ph1 = q at g
      cases ph with
      | done => cases g
      | code s0 s =>
        obtain ⟨md, m, F, t⟩ := Q
        cases g with
        | one m' => rw [md] at m'; cases m'
        | ret m' => rw [md] at m'; cases m'
        | @user _ _ d s' us =>
          cases e
          rw [List.append_nil]
          have as := a s0 s s' rfl rfl md
          have q := F.quiet us
          have K := keeps s m d s' w F us as t
          cases us with
          | @event e _ _ _ _ ok => exact event_carries H F (.event md ok) (K.2 e rfl)
          | _ => obtain ⟨m', b, F', st, n⟩ := q nofun; exact .here ⟨F'.user.2 (by have := F.user.1 md; cases st <;> first | exact this | (unfold cpuWrite; split; exact this; split <;> exact this) | exact absurd rfl (n _)), m', F', K.1 m' b st n⟩
        | _ => cases e
      | back s0 s =>
        obtain ⟨eX, s1, m, F, u1, eh, hw, t⟩ := Q
        cases g with
        | next _ Tk R e' z C' e1 e2 e3 =>
          cases e
          obtain ⟨r', T', m', st, R', h1, h2⟩ := trap_ready F u1 eh (by omega : s.g 0 < 2 ^ 64) Tk R e'
          exact (call_fine F.tab C' (e1.trans eX) R' (e2.trans h1.symm) (e3.trans h2.symm) (h2 ▸ z)).imp fun _ ⟨s', e, md, F'⟩ => by subst e; exact ⟨md, m', F', t _ r' m' T' st⟩
        | stop => cases e; exact .here trivial
        | _ => cases e
/-- at the end of the path, if a program runs there -/
theorem Along.arrives {s0 s s0' s' o'} (P : Along u p A (.code s0 s) o' (.code s0' s')) (H : Hist u p X H0 pc m0 l o (.code s0 s)) (L : Lead u p (Carries p X H0 T []) (.code s0 s)) (keeps : Keeps u p X H0 A T)
    (u' : s'.mode = .user) : ∃ m', Fine p X H0 s' m' ∧ T o' m' := by
  cases (P.track keeps H L).2 with
  | step k => rw [u'] at k; cases k
  | here Q => exact Q.2

/-! ## Part 2. Three properties -/
/-- which process runs: if its number is `q`, CR3 is what it was before -/
theorem not_running {q m1 m s} {c : Nat} (R : Reached p X H0 m1) (l : live p m1.h q) (hc : cr3 p m1.h q * 4096 = c) (A : Away p q m1 m) (F : Fine p X H0 s m) (md : s.mode = .user) (n : s.cr3 ≠ c) : ¬ Running p m q := fun r =>
  n (by rw [(F.runs md).1, r.2, away_cr3 R l A]; exact hc)
/-- the answer that a program gets, and `trap`, are two steps in which another process does nothing -/
theorem away_talks {q m1 m m'} {why : Nat} {o1 r'} (A : Away p q m1 m) (n : ¬ Running p m q) (nz : m.c ≠ 0) (R : Reached p X H0 m) (T : Talks p m.h why m.r o1 r') (st : Trap.Step p { m with r := r' } (.trap why) m') : Away p q m1 m' :=
  away_snoc (away_snoc A (T.step nz R.regs) (.inl n)) st (.inl n)
/-- while no program runs whose page tables are at `c`, the process that owns them does nothing.  `B` is something that is known about what has been written and read, however much follows -/
theorem keeps_away {q m1} {c : Nat} {B : List Io → Prop} (R : Reached p X H0 m1) (l : live p m1.h q) (hc : cr3 p m1.h q * 4096 = c) (b : ∀ w w', B w → B (w ++ w')) : Keeps u p X H0 (Not c) fun w m => B w ∧ Away p q m1 m :=
  fun _ _ _ _ _ F us n A => ⟨fun _ _ st _ => ⟨A.1, away_snoc A.2 st (.inl (not_running R l hc A.2 F us.isUser n))⟩,
    fun _ _ _ _ _ T st => ⟨b _ _ A.1, away_talks A.2 (not_running R l hc A.2 F us.isUser n) (F.user.1 us.isUser) F.reached T st⟩⟩
/-- as long as it doesn't end, it stays -/
theorem keeps_stays {q} (R : Reached p X H0 m0) (r : Running p m0 q) : Keeps u p X H0 (Lives u (m0.c * 4096)) fun _ => Stays p q m0 := by
  intro s m d s' w F us n A
  refine ⟨fun m' b st h => A.snoc st fun ⟨_, why, e, _⟩ => h why e, fun e ed o1 r' m' T st => ?_⟩
  subst ed
  have md := us.isUser
  refine Stays.snoc (Stays.snoc A (T.step (F.user.1 md) F.reached.regs) fun ⟨_, why, e, _⟩ => by cases e) st fun ⟨rr, why, e1, e2⟩ => ?_
  injection e1 with e1
  subst e1
  have rr : Running p m q := rr
  have e2 := T.ended.1 e2
  cases us with
  | event _ ok =>
    refine n ?_ e _ _ _ ok rfl ?_
    · rw [(F.runs md).1, rr.2, (stays_live R A r.1).2, ← r.2]
    · unfold Ended at e2 ⊢
      rw [F.shows.r md 16 (by decide), F.shows.r md 0 (by decide)] at e2; exact e2

/-! ## Part 3. What a program finds -/
/-- what the page tables that are in use lead to -/
theorem Fine.view {s m q} (F : Fine p X H0 s m) (md : s.mode = .user) (r : Running p m q) (va a) : uread (machine s.X p s.h) (s.cr3 / 4096) va a = sees p m q va a := by
  unfold sees Process.view; rw [← r.2, (F.runs md).1, Nat.mul_div_cancel _ (by decide), F.shows.X, F.shows.h]
/-- **the process `q` is the one that runs**: it is there, and CR3 names its page tables -/
def Whose (p : Nat) (s : Cpu) (q : Nat) : Prop := live p s.h q ∧ s.cr3 = cr3 p s.h q * 4096
theorem _root_.MIR.Calls.Paging.Process.Trap.Entry.Fine.whose {s m q} (F : Fine p X H0 s m) (md : s.mode = .user) (r : Running p m q) : Whose p s q := by
  refine ⟨F.shows.h ▸ r.1, ?_⟩
  rw [(F.runs md).1, r.2, F.shows.h]
/-- **A process that did nothing, or was only interrupted by a device, finds everything as it was**: the end of the proof of `unnoticed` in Entry.lean, for any machine -/
theorem fine_unnoticed {s m s' m' q} (F : Fine p X H0 s m) (md : s.mode = .user) (r : Running p m q) (A : Away p q m m') (F' : Fine p X H0 s' m') (u' : s'.mode = .user) (c' : s'.cr3 = s.cr3) :
    (∀ i, i < 16 → s'.g i = s.g i) ∧ s'.ip = s.ip ∧ s'.fl = s.fl ∧ Whose p s q ∧ ∀ va a, Outside (num s.h (p + 131092 + q)) (num s.h (p + 131108 + q)) va →
      uread (machine s'.X p s'.h) (s'.cr3 / 4096) va a = uread (machine s.X p s.h) (s.cr3 / 4096) va a := by
  have hc := (F.runs md).1
  have hc' := (F'.runs u').1
  have ec : m'.c = m.c := by omega
  obtain ⟨l', _, dr, dm⟩ := undisturbed F.reached r.1 A
  have r' : Running p m' q := ⟨l', by rw [ec, away_cr3 F.reached r.1 A]; exact r.2⟩
  have rg : ∀ i, i < 18 → s'.reg i = s.reg i := fun i hi => by
    have := dr i hi
    unfold Trap.reg at this
    rw [if_pos r'.2, if_pos r.2] at this
    rw [← F'.shows.r u' i hi, ← F.shows.r md i hi]; exact this
  refine ⟨fun i hi => ?_, rg 16 (by decide), rg 17 (by decide), F.whose md r, fun va a o => ?_⟩
  · have := rg i (by omega); unfold Cpu.reg at this; rwa [if_pos hi, if_pos hi] at this
  · rw [Fine.view F' u' r', Fine.view F md r]; exact dm va a (F.shows.h ▸ o)
/-- **A process has asked for service 5**, and then did nothing: the end of the proof of `gives_back` -/
theorem fine_gives_back {s m m1 s' m' q} (F : Fine p X H0 s m) (md : s.mode = .user) (low : s.ip < 2 ^ 47) (nr : s.g 0 = 5) (r : Running p m q) (H : Trap.Step p m (.trap 0) m1) (A : Away p q m1 m')
    (F' : Fine p X H0 s' m') (u' : s'.mode = .user) (c' : s'.cr3 = s.cr3) (ok : s'.g 0 = 0) : uread (machine s.X p s.h) (s.cr3 / 4096) (s.g 5) .read ≠ none ∧
    (∀ va a, va / 4096 = s.g 5 / 4096 → uread (machine s'.X p s'.h) (s'.cr3 / 4096) va a = none) ∧ (∀ i, 1 ≤ i → i < 16 → s'.g i = s.g i) ∧ s'.ip = s.ip ∧ s'.fl = s.fl ∧
    Whose p s q ∧ ∀ va a, va / 4096 ≠ s.g 5 / 4096 → Outside (num s.h (p + 131092 + q)) (num s.h (p + 131108 + q)) va →
      uread (machine s'.X p s'.h) (s'.cr3 / 4096) va a = uread (machine s.X p s.h) (s.cr3 / 4096) va a := by
  have rm : ∀ i, i < 18 → m.r i = s.reg i := F.shows.r md
  have l16 : m.r 16 < 2 ^ 47 := by rw [rm 16 (by decide)]; exact low
  have r0 : m.r 0 = 5 := (rm 0 (by decide)).trans nr
  have r5 : m.r 5 = s.g 5 := rm 5 (by decide)
  have R1 := Reached.snoc F.reached H
  have ⟨l1, c1⟩ := trap_keeps F.reached r.1 (.inr (goes_on l16 (by omega))) H
  have hc := (F.runs md).1
  have hc' := (F'.runs u').1
  have ec : m'.c = m.c := by omega
  obtain ⟨l', _, dr, dm⟩ := undisturbed R1 l1 A
  have r' : Running p m' q := ⟨l', by rw [ec, away_cr3 R1 l1 A, c1]; exact r.2⟩
  have rg : ∀ i, i < 18 → s'.reg i = Trap.reg p m1 q i := fun i hi => by
    rw [← dr i hi]; unfold Trap.reg; rw [if_pos r'.2]; exact (F'.shows.r u' i hi).symm
  have ⟨_, _, _, kept⟩ := call_returns F.reached r l16 (by omega) H
  have ok1 : Trap.reg p m1 q 0 = 0 := (rg 0 (by decide)).symm.trans ok
  obtain ⟨was, _, V⟩ := call_releases F.reached r l16 H r0 ok1
  obtain ⟨w1, w2⟩ := release_window F.reached r l16 H r0
  rw [r5] at was V
  have rk : ∀ i, 1 ≤ i → i < 18 → s'.reg i = s.reg i := fun i h1 h2 => (rg i h2).trans ((kept i h1 h2).trans (rm i h2))
  refine ⟨by rw [Fine.view F md r]; exact was, fun va a e => ?_, fun i h1 h2 => ?_, rk 16 (by decide) (by decide), rk 17 (by decide) (by decide), F.whose md r, fun va a n o => ?_⟩
  · rw [Fine.view F' u' r', undisturbed_faults R1 l1 A, V va a, if_pos e]
  · have := rk i h1 (by omega); unfold Cpu.reg at this; rwa [if_pos h2, if_pos h2] at this
  · rw [← F.shows.h, ← w1, ← w2] at o
    rw [Fine.view F' u' r', Fine.view F md r, dm va a o, V va a, if_neg n]
/-- **A process has asked for service 7 or 8**, and then did nothing -/
theorem fine_talks {s m m1 s' m' q} (F : Fine p X H0 s m) (md : s.mode = .user) (low : s.ip < 2 ^ 47) (nr : s.g 0 = 7 ∨ s.g 0 = 8) (r : Running p m q) (H : Trap.Step p m (.trap 0) m1) (A : Away p q m1 m')
    (F' : Fine p X H0 s' m') (u' : s'.mode = .user) (c' : s'.cr3 = s.cr3) : s'.g 0 = 0 ∧ (∀ i, 1 ≤ i → i < 16 → s'.g i = s.g i) ∧ s'.ip = s.ip ∧ s'.fl = s.fl ∧
    Whose p s q ∧ ∀ va a, Outside (num s.h (p + 131092 + q)) (num s.h (p + 131108 + q)) va →
      uread (machine s'.X p s'.h) (s'.cr3 / 4096) va a = uread (machine s.X p s.h) (s.cr3 / 4096) va a := by
  have rm : ∀ i, i < 18 → m.r i = s.reg i := F.shows.r md
  have l16 : m.r 16 < 2 ^ 47 := by rw [rm 16 (by decide)]; exact low
  have r0 : m.r 0 = 7 ∨ m.r 0 = 8 := by rw [rm 0 (by decide)]; exact nr
  have R1 := Reached.snoc F.reached H
  have ⟨l1, c1⟩ := trap_keeps F.reached r.1 (.inr (goes_on l16 (by omega))) H
  have hc := (F.runs md).1
  have hc' := (F'.runs u').1
  have ec : m'.c = m.c := by omega
  obtain ⟨l', _, dr, dm⟩ := undisturbed R1 l1 A
  have r' : Running p m' q := ⟨l', by rw [ec, away_cr3 R1 l1 A, c1]; exact r.2⟩
  have rg : ∀ i, i < 18 → s'.reg i = Trap.reg p m1 q i := fun i hi => by
    rw [← dr i hi]; unfold Trap.reg; rw [if_pos r'.2]; exact (F'.shows.r u' i hi).symm
  have ⟨_, _, _, kept⟩ := call_returns F.reached r l16 (by omega) H
  obtain ⟨z, _, V⟩ := call_talks F.reached r l16 H r0
  obtain ⟨_, w1, w2, V⟩ := V q r.1
  have rk : ∀ i, 1 ≤ i → i < 18 → s'.reg i = s.reg i := fun i h1 h2 => (rg i h2).trans ((kept i h1 h2).trans (rm i h2))
  refine ⟨(rg 0 (by decide)).trans z, fun i h1 h2 => ?_, rk 16 (by decide) (by decide), rk 17 (by decide) (by decide), F.whose md r, fun va a o => ?_⟩
  · have := rk i h1 (by omega); unfold Cpu.reg at this; rwa [if_pos h2, if_pos h2] at this
  · rw [← F.shows.h, ← w1, ← w2] at o
    rw [Fine.view F' u' r', Fine.view F md r, dm va a o, V va a]
/-- **A process has asked with service 9 which of those that it has started are over**, and then did nothing -/
theorem fine_asks {s m m1 s' m' q} (F : Fine p X H0 s m) (md : s.mode = .user) (low : s.ip < 2 ^ 47) (nr : s.g 0 = 9) (r : Running p m q) (H : Trap.Step p m (.trap 0) m1) (A : Away p q m1 m')
    (F' : Fine p X H0 s' m') (u' : s'.mode = .user) (c' : s'.cr3 = s.cr3) : s'.g 0 = Trap.reg p m1 q 0 ∧ s'.g 0 ≤ 16 ∧ (∀ i, 1 ≤ i → i < 16 → s'.g i = s.g i) ∧ s'.ip = s.ip ∧ s'.fl = s.fl ∧
    Whose p s q ∧ ∀ va a, Outside (num s.h (p + 131092 + q)) (num s.h (p + 131108 + q)) va →
      uread (machine s'.X p s'.h) (s'.cr3 / 4096) va a = uread (machine s.X p s.h) (s.cr3 / 4096) va a := by
  have rm : ∀ i, i < 18 → m.r i = s.reg i := F.shows.r md
  have l16 : m.r 16 < 2 ^ 47 := by rw [rm 16 (by decide)]; exact low
  have r0 : m.r 0 = 9 := by rw [rm 0 (by decide)]; exact nr
  have R1 := Reached.snoc F.reached H
  have ⟨l1, c1⟩ := trap_keeps F.reached r.1 (.inr (goes_on l16 (by omega))) H
  have hc := (F.runs md).1
  have hc' := (F'.runs u').1
  have ec : m'.c = m.c := by omega
  obtain ⟨l', _, dr, dm⟩ := undisturbed R1 l1 A
  have r' : Running p m' q := ⟨l', by rw [ec, away_cr3 R1 l1 A, c1]; exact r.2⟩
  have rg : ∀ i, i < 18 → s'.reg i = Trap.reg p m1 q i := fun i hi => by
    rw [← dr i hi]; unfold Trap.reg; rw [if_pos r'.2]; exact (F'.shows.r u' i hi).symm
  have ⟨_, _, _, kept⟩ := call_returns F.reached r l16 (by omega) H
  obtain ⟨_, z, _, _, V⟩ := call_asks F.reached r l16 H r0
  obtain ⟨_, w1, w2, V⟩ := (V q).2 r.1
  have rk : ∀ i, 1 ≤ i → i < 18 → s'.reg i = s.reg i := fun i h1 h2 => (rg i h2).trans ((kept i h1 h2).trans (rm i h2))
  refine ⟨rg 0 (by decide), Nat.le_trans (Nat.le_of_eq (rg 0 (by decide))) z, fun i h1 h2 => ?_, rk 16 (by decide) (by decide), rk 17 (by decide) (by decide), F.whose md r, fun va a o => ?_⟩
  · have := rk i h1 (by omega); unfold Cpu.reg at this; rwa [if_pos h2, if_pos h2] at this
  · rw [← F.shows.h, ← w1, ← w2] at o
    rw [Fine.view F' u' r', Fine.view F md r, dm va a o, V va a]
/-- ... after system call 10 -/
theorem fine_naps {s m m1 s' m' q} (F : Fine p X H0 s m) (md : s.mode = .user) (low : s.ip < 2 ^ 47) (nr : s.g 0 = 10) (r : Running p m q) (H : Trap.Step p m (.trap 0) m1) (A : Away p q m1 m')
    (F' : Fine p X H0 s' m') (u' : s'.mode = .user) (c' : s'.cr3 = s.cr3) : s'.g 0 = Trap.reg p m1 q 0 ∧ s'.g 0 ≤ 1 ∧ (∀ i, 1 ≤ i → i < 16 → s'.g i = s.g i) ∧ s'.ip = s.ip ∧ s'.fl = s.fl ∧
    Whose p s q ∧ ∀ va a, Outside (num s.h (p + 131092 + q)) (num s.h (p + 131108 + q)) va →
      uread (machine s'.X p s'.h) (s'.cr3 / 4096) va a = uread (machine s.X p s.h) (s.cr3 / 4096) va a := by
  have rm : ∀ i, i < 18 → m.r i = s.reg i := F.shows.r md
  have l16 : m.r 16 < 2 ^ 47 := by rw [rm 16 (by decide)]; exact low
  have r0 : m.r 0 = 10 := by rw [rm 0 (by decide)]; exact nr
  have R1 := Reached.snoc F.reached H
  have ⟨l1, c1⟩ := trap_keeps F.reached r.1 (.inr (goes_on l16 (by omega))) H
  have hc := (F.runs md).1
  have hc' := (F'.runs u').1
  have ec : m'.c = m.c := by omega
  obtain ⟨l', _, dr, dm⟩ := undisturbed R1 l1 A
  have r' : Running p m' q := ⟨l', by rw [ec, away_cr3 R1 l1 A, c1]; exact r.2⟩
  have rg : ∀ i, i < 18 → s'.reg i = Trap.reg p m1 q i := fun i hi => by
    rw [← dr i hi]; unfold Trap.reg; rw [if_pos r'.2]; exact (F'.shows.r u' i hi).symm
  have ⟨_, _, _, kept⟩ := call_returns F.reached r l16 (by omega) H
  obtain ⟨z, _, _, _, V⟩ := call_naps F.reached r l16 H r0
  obtain ⟨_, w1, w2, V⟩ := (V q).2 r.1
  have rk : ∀ i, 1 ≤ i → i < 18 → s'.reg i = s.reg i := fun i h1 h2 => (rg i h2).trans ((kept i h1 h2).trans (rm i h2))
  refine ⟨rg 0 (by decide), Nat.le_trans (Nat.le_of_eq (rg 0 (by decide))) z, fun i h1 h2 => ?_, rk 16 (by decide) (by decide), rk 17 (by decide) (by decide), F.whose md r, fun va a o => ?_⟩
  · have := rk i h1 (by omega); unfold Cpu.reg at this; rwa [if_pos h2, if_pos h2] at this
  · rw [← F.shows.h, ← w1, ← w2] at o
    rw [Fine.view F' u' r', Fine.view F md r, dm va a o, V va a]
/-- **A process that hasn't ended finds the same instructions**: the end of the proof of `same_program` -/
theorem fine_same {s m s' m' q} (F : Fine p X H0 s m) (md : s.mode = .user) (r : Running p m q) (A : Stays p q m m') (F' : Fine p X H0 s' m') (u' : s'.mode = .user) (c' : s'.cr3 = s.cr3) {va v}
    (h : uread (machine s.X p s.h) (s.cr3 / 4096) va .exec = some v) : uread (machine s'.X p s'.h) (s'.cr3 / 4096) va .exec = some v := by
  have hc := (F.runs md).1
  have hc' := (F'.runs u').1
  have ec : m'.c = m.c := by omega
  obtain ⟨l', e⟩ := stays_live F.reached A r.1
  rw [Fine.view F md r] at h
  rw [Fine.view F' u' ⟨l', by rw [ec, e]; exact r.2⟩]
  exact (text_stays F.reached A r.1 h).2.2

/-- **A program doesn't notice that a device interrupts it.**  `user` returns, compiled code runs, `user` is called again, other programs run, any number of times; when the program runs again for the first time, its registers are as they were, and
    so is every word that it finds in memory, except in the window that it has opened for a message.  `q` is its number. -/
theorem user_unnoticed {s0 s v s1 o' s0' s'} (H : Hist u p X H0 pc m0 l o (.code s0 s)) (low : s.ip < 2 ^ 47) (i : UStep u.int p s (.event (.irq v)) s1) (P : Along u p (Not s.cr3) (.code s0 s1) o' (.code s0' s'))
    (u' : s'.mode = .user) (c' : s'.cr3 = s.cr3) : (∀ i, i < 16 → s'.g i = s.g i) ∧ s'.ip = s.ip ∧ s'.fl = s.fl ∧ ∃ q, Whose p s q ∧ ∀ va a, Outside (num s.h (p + 131092 + q)) (num s.h (p + 131108 + q)) va →
      uread (machine s'.X p s'.h) (s'.cr3 / 4096) va a = uread (machine s.X p s.h) (s.cr3 / 4096) va a := by
  have md := i.isUser
  obtain ⟨m, F⟩ : ∃ m, Fine p X H0 s m := by
    cases H.leads with
    | step m' => rw [md] at m'; cases m'
    | here Q => obtain ⟨_, _, _, _, m, _, F, _⟩ := Q; exact ⟨m, F⟩
  obtain ⟨hc, q, r⟩ := F.runs md
  have l16 : m.r 16 < 2 ^ 47 := by rw [F.shows.r md 16 (by decide)]; exact low
  obtain ⟨m', F', _, A⟩ := P.arrives (T := fun w m' => True ∧ Away p q m m') (H.go (.user i)) (event_carries H F i fun _ r' _ T st => by
    obtain rfl := T.same fun a => irq_ne v a.1
    exact ⟨trivial, .cons st (.inr ⟨beat_irq v, l16⟩) .nil⟩) (keeps_away (B := fun _ => True) F.reached r.1 (by rw [hc, ← r.2]) fun _ _ h => h) u'
  obtain ⟨a, b, c, d, e⟩ := fine_unnoticed F md r A F' u' c'
  exact ⟨a, b, c, q, d, e⟩
/-- **A page that a program gives back is gone**: it has 5 in rax and an address in rdi, and executes `int 128`.  When it runs again for the first time and finds 0 in rax, there was a page at the address, and now every access there
    faults; its other registers are as they were, and so is the rest of its memory, except in its window. -/
theorem user_gives_back {s0 s s1 o' s0' s'} (H : Hist u p X H0 pc m0 l o (.code s0 s)) (low : s.ip < 2 ^ 47) (nr : s.g 0 = 5) (i : UStep u.int p s (.event (.int 128)) s1) (P : Along u p (Not s.cr3) (.code s0 s1) o' (.code s0' s'))
    (u' : s'.mode = .user) (c' : s'.cr3 = s.cr3) (ok : s'.g 0 = 0) : uread (machine s.X p s.h) (s.cr3 / 4096) (s.g 5) .read ≠ none ∧
    (∀ va a, va / 4096 = s.g 5 / 4096 → uread (machine s'.X p s'.h) (s'.cr3 / 4096) va a = none) ∧ (∀ i, 1 ≤ i → i < 16 → s'.g i = s.g i) ∧ s'.ip = s.ip ∧ s'.fl = s.fl ∧
    ∃ q, Whose p s q ∧ ∀ va a, va / 4096 ≠ s.g 5 / 4096 → Outside (num s.h (p + 131092 + q)) (num s.h (p + 131108 + q)) va →
      uread (machine s'.X p s'.h) (s'.cr3 / 4096) va a = uread (machine s.X p s.h) (s.cr3 / 4096) va a := by
  have md := i.isUser
  obtain ⟨m, F⟩ : ∃ m, Fine p X H0 s m := by
    cases H.leads with
    | step m' => rw [md] at m'; cases m'
    | here Q => obtain ⟨_, _, _, _, m, _, F, _⟩ := Q; exact ⟨m, F⟩
  obtain ⟨hc, q, r⟩ := F.runs md
  have l16 : m.r 16 < 2 ^ 47 := by rw [F.shows.r md 16 (by decide)]; exact low
  have r0 : m.r 0 = 5 := (F.shows.r md 0 (by decide)).trans nr
  -- the call itself is the only step that the program takes part in
  have L : Lead u p (Carries p X H0 (fun _ m' => ∃ m1, Trap.Step p m (.trap 0) m1 ∧ Away p q m1 m') []) (.code s0 s1) := event_carries H F i fun _ r' m1 T st => by
    obtain rfl := T.same fun a => by have := a.2.1; omega
    exact ⟨m1, st, .nil⟩
  obtain ⟨m', F', m1, H1, A⟩ := P.arrives (H.go (.user i)) L (fun s2 m2 d s3 w F2 us n ⟨m1, st1, A⟩ => by
    have ⟨l1, c1⟩ := trap_keeps F.reached r.1 (.inr (goes_on l16 (by omega))) st1
    have k := keeps_away (B := fun _ => True) (Reached.snoc F.reached st1) l1 (by rw [c1, hc, ← r.2]) (fun _ _ h => h) s2 m2 d s3 w F2 us n ⟨trivial, A⟩
    exact ⟨fun m' b st h => ⟨m1, st1, (k.1 m' b st h).2⟩, fun e ed o1 r' m' T st => ⟨m1, st1, (k.2 e ed o1 r' m' T st).2⟩⟩) u'
  obtain ⟨a, b, c, d, e, f, g⟩ := fine_gives_back F md low nr r H1 A F' u' c' ok
  exact ⟨a, b, c, d, e, q, f, g⟩
/-- **What a program finds after it has asked for a character to be written** (7 in rax and `int 128`), when it runs again for the first time: 0 in rax, and all the rest as it was, except in its window.  And the character was the first thing that was written or read since then -/
theorem user_writes {s0 s s1 o' s0' s'} (H : Hist u p X H0 pc m0 l o (.code s0 s)) (low : s.ip < 2 ^ 47) (nr : s.g 0 = 7) (i : UStep u.int p s (.event (.int 128)) s1) (P : Along u p (Not s.cr3) (.code s0 s1) o' (.code s0' s'))
    (u' : s'.mode = .user) (c' : s'.cr3 = s.cr3) : (∃ w, o' = .out (s.g 5 % 256) :: w) ∧ s'.g 0 = 0 ∧ (∀ i, 1 ≤ i → i < 16 → s'.g i = s.g i) ∧ s'.ip = s.ip ∧ s'.fl = s.fl ∧
    ∃ q, Whose p s q ∧ ∀ va a, Outside (num s.h (p + 131092 + q)) (num s.h (p + 131108 + q)) va →
      uread (machine s'.X p s'.h) (s'.cr3 / 4096) va a = uread (machine s.X p s.h) (s.cr3 / 4096) va a := by
  have md := i.isUser
  obtain ⟨m, F⟩ : ∃ m, Fine p X H0 s m := by
    cases H.leads with
    | step m' => rw [md] at m'; cases m'
    | here Q => obtain ⟨_, _, _, _, m, _, F, _⟩ := Q; exact ⟨m, F⟩
  obtain ⟨hc, q, r⟩ := F.runs md
  have l16 : m.r 16 < 2 ^ 47 := by rw [F.shows.r md 16 (by decide)]; exact low
  have r0 : m.r 0 = 7 := (F.shows.r md 0 (by decide)).trans nr
  -- the call itself is the only step that the program takes part in; `r1` are its registers when `trap` runs
  have L : Lead u p (Carries p X H0 (fun w m' => ∃ w' m1 r1, w = [.out (s.g 5 % 256)] ++ w' ∧ Talks p m.h 0 m.r [.out (s.g 5 % 256)] r1 ∧ Trap.Step p { m with r := r1 } (.trap 0) m1 ∧ Away p q m1 m') []) (.code s0 s1) := event_carries H F i fun o1 r' m1 T st => by
    have a : asked (Event.int 128).why m.r = s.g 5 % 256 := (if_pos ⟨rfl, r0, l16⟩).trans (by rw [F.shows.r md 5 (by decide)]; rfl)
    cases T with
    | quiet h => rw [a] at h; omega
    | out h => rw [a] at h ⊢; exact ⟨[], m1, _, rfl, a ▸ .out (a.symm ▸ h), st, .nil⟩
    | inp h => have := h.2.1; omega
    | rest h => have := h.2.1; omega
  obtain ⟨m', F', w', m1, r1, e, T1, H1, A⟩ := P.arrives (H.go (.user i)) L (fun s2 m2 d s3 w F2 us n ⟨w', m1, r1, e, T1, st1, A⟩ => by
    have R1 := T1.reached (F.user.1 md) F.reached
    have ⟨l1, c1⟩ := trap_keeps R1 (q := q) r.1 (.inr (mt T1.ended.1 (goes_on l16 (by omega)))) st1
    have k := keeps_away (B := fun _ => True) (Reached.snoc R1 st1) l1 (by rw [c1, hc, ← r.2]) (fun _ _ h => h) s2 m2 d s3 w F2 us n ⟨trivial, A⟩
    exact ⟨fun m' b st h => ⟨w', m1, r1, e, T1, st1, (k.1 m' b st h).2⟩, fun ev ed o1 r' m' T st => ⟨w' ++ o1, m1, r1, by rw [e, List.append_assoc], T1, st1, (k.2 ev ed o1 r' m' T st).2⟩⟩) u'
  obtain rfl := T1.same fun a => by have := a.2.1; omega
  obtain ⟨a, b, c, d, f, g⟩ := fine_talks F md low (.inl nr) r H1 A F' u' c'
  exact ⟨⟨w', e⟩, a, b, c, d, q, f, g⟩
/-- **What a program finds after it has asked for a character that it can read** (8 in rax and `int 128`), when it runs again for the first time: the first thing that was written or read since then is an answer from outside, and that is what it finds in rdi; 0 in rax; and
    all the rest as it was, except in its window -/
theorem user_reads {s0 s s1 o' s0' s'} (H : Hist u p X H0 pc m0 l o (.code s0 s)) (low : s.ip < 2 ^ 47) (nr : s.g 0 = 8) (i : UStep u.int p s (.event (.int 128)) s1) (P : Along u p (Not s.cr3) (.code s0 s1) o' (.code s0' s'))
    (u' : s'.mode = .user) (c' : s'.cr3 = s.cr3) : (∃ w, o' = .inp (s'.g 5) :: w) ∧ s'.g 0 = 0 ∧ (∀ i, 1 ≤ i → i < 16 → i ≠ 5 → s'.g i = s.g i) ∧ s'.ip = s.ip ∧ s'.fl = s.fl ∧
    ∃ q, Whose p s q ∧ ∀ va a, Outside (num s.h (p + 131092 + q)) (num s.h (p + 131108 + q)) va →
      uread (machine s'.X p s'.h) (s'.cr3 / 4096) va a = uread (machine s.X p s.h) (s.cr3 / 4096) va a := by
  have md := i.isUser
  obtain ⟨m, F⟩ : ∃ m, Fine p X H0 s m := by
    cases H.leads with
    | step m' => rw [md] at m'; cases m'
    | here Q => obtain ⟨_, _, _, _, m, _, F, _⟩ := Q; exact ⟨m, F⟩
  obtain ⟨hc, q, r⟩ := F.runs md
  have l16 : m.r 16 < 2 ^ 47 := by rw [F.shows.r md 16 (by decide)]; exact low
  have r0 : m.r 0 = 8 := (F.shows.r md 0 (by decide)).trans nr
  have A8 : Asks 0 m.r := ⟨rfl, r0, l16⟩
  -- the call itself is the only step that the program takes part in; `r1` are its registers when `trap` runs
  have L : Lead u p (Carries p X H0 (fun w m' => ∃ w' m1 r1, w = [.inp (r1 5)] ++ w' ∧ Talks p m.h 0 m.r [.inp (r1 5)] r1 ∧ Trap.Step p { m with r := r1 } (.trap 0) m1 ∧ Away p q m1 m') []) (.code s0 s1) := event_carries H F i fun o1 r' m1 T st => by
    have a := asked_asks.2 A8
    have T : Talks p m.h 0 m.r o1 r' := T
    cases T with
    | quiet h => rw [a] at h; cases h
    | out h => rw [a] at h; omega
    | @inp x h hx =>
      have e : upd m.r 5 x 5 = x := upd_same _ _ _
      exact ⟨[], m1, _, by rw [e]; rfl, by rw [e]; exact .inp h hx, st, .nil⟩
    | rest h => have := h.2.1; omega
  obtain ⟨m', F', w', m1, r1, e, T1, H1, A⟩ := P.arrives (H.go (.user i)) L (fun s2 m2 d s3 w F2 us n ⟨w', m1, r1, e, T1, st1, A⟩ => by
    have R1 := T1.reached (F.user.1 md) F.reached
    have ⟨l1, c1⟩ := trap_keeps R1 (q := q) r.1 (.inr (mt T1.ended.1 (goes_on l16 (by omega)))) st1
    have k := keeps_away (B := fun _ => True) (Reached.snoc R1 st1) l1 (by rw [c1, hc, ← r.2]) (fun _ _ h => h) s2 m2 d s3 w F2 us n ⟨trivial, A⟩
    exact ⟨fun m' b st h => ⟨w', m1, r1, e, T1, st1, (k.1 m' b st h).2⟩, fun ev ed o1 r' m' T st => ⟨w' ++ o1, m1, r1, by rw [e, List.append_assoc], T1, st1, (k.2 ev ed o1 r' m' T st).2⟩⟩) u'
  have F1 := F.heard md T1
  obtain ⟨a, b, c, d, f, g⟩ := fine_talks F1 md low (.inr ((T1.reg (by decide)).trans r0)) (q := q) r H1 A F' u' c'
  have b5 : s'.g 5 = r1 5 := b 5 (by decide) (by decide)
  refine ⟨⟨w', by rw [b5]; exact e⟩, a, fun i h1 h2 n => ?_, c, d, q, f, g⟩
  refine (b i h1 h2).trans ((T1.reg n).trans ((F.shows.r md i (by omega)).trans ?_))
  exact if_pos h2
/-- **What a program finds after it has asked which of the processes that it has started are over** (9 in rax and `int 128`), when it runs again for the first time: in rax the answer, 16 or less, and all the rest as it was, except in its window.  The answer is the one that
    `trap` has given in a state `m` of the running system, in which this program was running with the registers that it has now: so `learns`, `none_over`, `told_true` and `told_once` say what it means. -/
theorem user_asks {s0 s s1 o' s0' s'} (H : Hist u p X H0 pc m0 l o (.code s0 s)) (low : s.ip < 2 ^ 47) (nr : s.g 0 = 9) (i : UStep u.int p s (.event (.int 128)) s1) (P : Along u p (Not s.cr3) (.code s0 s1) o' (.code s0' s'))
    (u' : s'.mode = .user) (c' : s'.cr3 = s.cr3) : ∃ m m1 q, Shows s m ∧ Reached p X H0 m ∧ Running p m q ∧ Trap.Step p m (.trap 0) m1 ∧ s'.g 0 = Trap.reg p m1 q 0 ∧ s'.g 0 ≤ 16 ∧
    (∀ i, 1 ≤ i → i < 16 → s'.g i = s.g i) ∧ s'.ip = s.ip ∧ s'.fl = s.fl ∧ Whose p s q ∧ ∀ va a, Outside (num s.h (p + 131092 + q)) (num s.h (p + 131108 + q)) va →
      uread (machine s'.X p s'.h) (s'.cr3 / 4096) va a = uread (machine s.X p s.h) (s.cr3 / 4096) va a := by
  have md := i.isUser
  obtain ⟨m, F⟩ : ∃ m, Fine p X H0 s m := by
    cases H.leads with
    | step m' => rw [md] at m'; cases m'
    | here Q => obtain ⟨_, _, _, _, m, _, F, _⟩ := Q; exact ⟨m, F⟩
  obtain ⟨hc, q, r⟩ := F.runs md
  have l16 : m.r 16 < 2 ^ 47 := by rw [F.shows.r md 16 (by decide)]; exact low
  have r0 : m.r 0 = 9 := (F.shows.r md 0 (by decide)).trans nr
  -- the call itself is the only step that the program takes part in
  have L : Lead u p (Carries p X H0 (fun _ m' => ∃ m1, Trap.Step p m (.trap 0) m1 ∧ Away p q m1 m') []) (.code s0 s1) := event_carries H F i fun _ r' m1 T st => by
    obtain rfl := T.same fun a => by have := a.2.1; omega
    exact ⟨m1, st, .nil⟩
  obtain ⟨m', F', m1, H1, A⟩ := P.arrives (H.go (.user i)) L (fun s2 m2 d s3 w F2 us n ⟨m1, st1, A⟩ => by
    have ⟨l1, c1⟩ := trap_keeps F.reached r.1 (.inr (goes_on l16 (by omega))) st1
    have k := keeps_away (B := fun _ => True) (Reached.snoc F.reached st1) l1 (by rw [c1, hc, ← r.2]) (fun _ _ h => h) s2 m2 d s3 w F2 us n ⟨trivial, A⟩
    exact ⟨fun m' b st h => ⟨m1, st1, (k.1 m' b st h).2⟩, fun e ed o1 r' m' T st => ⟨m1, st1, (k.2 e ed o1 r' m' T st).2⟩⟩) u'
  exact ⟨m, m1, q, F.shows, F.reached, r, H1, fine_asks F md low nr r H1 A F' u' c'⟩
/-- **What a program finds after it has asked to sleep** (10 in rax and `int 128`), when it runs again for the first time: 0 or 1 in rax, and all the rest as it was, except in its window.  If it finds 0, something has happened that it may be waiting for (`Rings`: a message has used its window,
    or a process is over): before this call, but after its last one of this kind (`Busy`), or since then, while others ran.  If it finds 1, no other process was awake (`call_naps`), and the first thing that the kernel did was to rest until something had come in. -/
theorem user_sleeps {s0 s s1 o' s0' s'} (H : Hist u p X H0 pc m0 l o (.code s0 s)) (low : s.ip < 2 ^ 47) (nr : s.g 0 = 10) (i : UStep u.int p s (.event (.int 128)) s1) (P : Along u p (Not s.cr3) (.code s0 s1) o' (.code s0' s'))
    (u' : s'.mode = .user) (c' : s'.cr3 = s.cr3) : ∃ m m1 m' q, Shows s m ∧ Reached p X H0 m ∧ Running p m q ∧ Trap.Step p m (.trap 0) m1 ∧ Shows s' m' ∧ Away p q m1 m' ∧ s'.g 0 = Trap.reg p m1 q 0 ∧ s'.g 0 ≤ 1 ∧ (s'.g 0 = 1 → ∃ w, o' = .rest :: w) ∧
    (s'.g 0 = 0 → ∃ sa a sb, Reached p X H0 sa ∧ Trap.Step p sa a sb ∧ Rings p q sa a sb ∧ (Busy p q sb m ∨ Away p q m1 sa ∧ Away p q sb m')) ∧
    (∀ i, 1 ≤ i → i < 16 → s'.g i = s.g i) ∧ s'.ip = s.ip ∧ s'.fl = s.fl ∧ Whose p s q ∧ ∀ va a, Outside (num s.h (p + 131092 + q)) (num s.h (p + 131108 + q)) va →
      uread (machine s'.X p s'.h) (s'.cr3 / 4096) va a = uread (machine s.X p s.h) (s.cr3 / 4096) va a := by
  have md := i.isUser
  obtain ⟨m, F⟩ : ∃ m, Fine p X H0 s m := by
    cases H.leads with
    | step m' => rw [md] at m'; cases m'
    | here Q => obtain ⟨_, _, _, _, m, _, F, _⟩ := Q; exact ⟨m, F⟩
  obtain ⟨hc, q, r⟩ := F.runs md
  have l16 : m.r 16 < 2 ^ 47 := by rw [F.shows.r md 16 (by decide)]; exact low
  have r0 : m.r 0 = 10 := (F.shows.r md 0 (by decide)).trans nr
  -- the call itself is the only step that the program takes part in
  have L : Lead u p (Carries p X H0 (fun w m' => ∃ m1, Trap.Step p m (.trap 0) m1 ∧ (Trap.reg p m1 q 0 = 1 → ∃ w', w = .rest :: w') ∧ Away p q m1 m') []) (.code s0 s1) := event_carries H F i fun o1 r' m1 T st => by
    obtain rfl := T.same fun a => by have := a.2.1; omega
    refine ⟨m1, st, fun e => ?_, .nil⟩
    rcases (call_rests F.reached r l16 r0 T st).2 with ⟨h, _⟩ | ⟨_, h⟩
    · exact ⟨[], h⟩
    · omega
  obtain ⟨m', F', m1, H1, rs, A⟩ := P.arrives (H.go (.user i)) L (fun s2 m2 d s3 w F2 us n ⟨m1, st1, rs, A⟩ => by
    have ⟨l1, c1⟩ := trap_keeps F.reached r.1 (.inr (goes_on l16 (by omega))) st1
    have k := keeps_away (B := fun _ => True) (Reached.snoc F.reached st1) l1 (by rw [c1, hc, ← r.2]) (fun _ _ h => h) s2 m2 d s3 w F2 us n ⟨trivial, A⟩
    exact ⟨fun m' b st h => ⟨m1, st1, rs, (k.1 m' b st h).2⟩, fun e ed o1 r' m' T st => ⟨m1, st1, fun e => by obtain ⟨w', e⟩ := rs e; exact ⟨w' ++ o1, by rw [e]; rfl⟩, (k.2 e ed o1 r' m' T st).2⟩⟩) u'
  obtain ⟨a, b, c⟩ := fine_naps F md low nr r H1 A F' u' c'
  have ⟨l1, c1⟩ := trap_keeps F.reached r.1 (.inr (goes_on l16 (by omega))) H1
  have R1 := Reached.snoc F.reached H1
  have r' : Running p m' q := ⟨(undisturbed R1 l1 A).1, by
    have hc' := (F'.runs u').1
    have ec : m'.c = m.c := by omega
    rw [ec, away_cr3 R1 l1 A, c1]; exact r.2⟩
  exact ⟨m, m1, m', q, F.shows, F.reached, r, H1, F'.shows, A, a, b, fun e => rs (a.symm.trans e), fun z => wait_true F.reached ⟨rfl, r, r0, l16⟩ H1 (a.symm.trans z) A r', c⟩
/-- **Programs don't change while they last**: whatever happens in between, unless the program itself ends, every instruction that the processor could fetch for it is still there -/
theorem user_same_program {s0 s o' s0' s'} (H : Hist u p X H0 pc m0 l o (.code s0 s)) (md : s.mode = .user) (P : Along u p (Lives u s.cr3) (.code s0 s) o' (.code s0' s'))
    (u' : s'.mode = .user) (c' : s'.cr3 = s.cr3) {va v} (h : uread (machine s.X p s.h) (s.cr3 / 4096) va .exec = some v) : uread (machine s'.X p s'.h) (s'.cr3 / 4096) va .exec = some v := by
  obtain ⟨m, F⟩ : ∃ m, Fine p X H0 s m := by
    cases H.leads with
    | step m' => rw [md] at m'; cases m'
    | here Q => obtain ⟨_, _, _, _, m, _, F, _⟩ := Q; exact ⟨m, F⟩
  obtain ⟨hc, q, r⟩ := F.runs md
  rw [hc] at P
  obtain ⟨m', F', A⟩ := P.arrives (T := fun _ => Stays p q m) H (.here ⟨md, m, F, .nil⟩) (keeps_stays F.reached r) u'
  exact fine_same F md r A F' u' c' h
/-! ## Part 4. The program does come back -/
theorem Along.hist {ph ph' o'} (P : Along u p A ph o' ph') : ∀ {l o}, Hist u p X H0 pc m0 l o ph → ∃ l', Hist u p X H0 pc m0 l' (o ++ o') ph' := by
  induction P with
  | nil => intro l o H; rw [List.append_nil]; exact ⟨_, H⟩
  | cons g _ _ ih => intro l o H; rw [← List.append_assoc]; exact ih (H.go g)
/-- the code of `user` on its way is such a path, whatever is asked of programs -/
theorem Lead.path {Q : Phase → Prop} {ph} (L : Lead u p Q ph) : ∃ ph', Along u p A ph [] ph' ∧ Q ph' := by
  induction L with
  | here q => exact ⟨_, .nil, q⟩
  | step md e _ _ ih =>
    obtain ⟨ph1, g⟩ := e
    obtain ⟨ph', P, q⟩ := ih ph1 g
    exact ⟨ph', .cons (o1 := []) g (fun _ _ _ e _ md' => by cases e; rw [md] at md'; cases md') P, q⟩
/-- **From an interrupt to the next program**, if there is one: such a path exists, whatever the answer is if the program asks for a character, and on it nothing else happens in Trap.lean -/
theorem event_path {s0 s m e s1 o1 r1} (H : Hist u p X H0 pc m0 l o (.code s0 s)) (F : Fine p X H0 s m) (i : UStep u.int p s (.event e) s1) (T : Talks p m.h e.why m.r o1 r1)
    (nz : ∀ m', Trap.Step p { m with r := r1 } (.trap e.why) m' → m'.c ≠ 0) :
    ∃ s2 s' m', Along u p A (.code s0 s1) o1 (.code s2 s') ∧ s'.mode = .user ∧ Fine p X H0 s' m' ∧ Trap.Step p { m with r := r1 } (.trap e.why) m' := by
  have md := i.isUser
  have Cd : Called u s0 := by
    cases H.leads with
    | step m' => rw [md] at m'; cases m'
    | here Q => exact Q.1
  obtain ⟨_, P, s2, rfl, g0, eh, eX, k⟩ := (user_returns H i).path (A := A)
  have F1 := F.heard md T
  obtain ⟨_, m', st⟩ := trap_ends F1.reached (F1.user.1 md) (why_lt e)
  have z := nz m' st
  cases st with
  | @trap _ w h' l' a _ _ R e' =>
    have eh : s2.h = storeRegs p m.r m.h := by rw [eh, F.shows.h]; exact store_congr fun i hi => (F.shows.r md i hi).symm
    obtain ⟨r2, T2, er⟩ := Talks.congr (r1 := loadRegs p s2.h) (h1 := s2.h) (by rw [eh]; exact alone_store.symm) (fun i hi => by rw [eh]; exact (load_stored p m.r m.h i hi).symm) T
    obtain ⟨m1, st1, R1, h1, h2⟩ := trap_ready0 F1 md (why_lt e) R e'
    -- the kernel calls `user` from the same place on its stack as before
    have C1 : Called u { s0 with X := s2.X, h := h', g := upd s0.g 4 a } := ⟨Cd.mode, Cd.al, Cd.lo, Cd.hi, Cd.cr3⟩
    have g : CStep u p (.back s0 s2) o1 (some (.code { s0 with X := s2.X, h := h', g := upd s0.g 4 a } { s0 with X := s2.X, h := h', g := upd s0.g 4 a })) :=
      .next k (g0 ▸ T2) (by unfold again; rw [eh, g0, store_twice, ← store_congr er]; exact R) e' z C1 rfl rfl (show upd s0.g 4 a 4 = a from upd_same _ _ _)
    obtain ⟨_, P', s', rfl, u', F'⟩ := (call_fine F.tab C1 (eX.trans F.eX) R1 h1.symm ((show upd s0.g 4 a 4 = a from upd_same _ _ _).trans h2.symm) (h2 ▸ z)).path (A := A)
    have Q := P.trans (.cons g (fun _ _ _ e _ _ => by cases e) P')
    rw [List.nil_append, List.append_nil] at Q
    exact ⟨_, s', m1, Q, u', F', st1⟩
/-- after an interrupt by a device nothing is written or read -/
theorem quiet_irq (p h) (v : Nat) (r : Nat → Nat) : Talks p h (Event.irq v).why r [] r := .quiet ((if_neg fun h => irq_ne v h.1).trans (if_neg fun h => irq_ne v h.1)) fun d => irq_ne v d.1.1
/-- the number of the process that runs is a step closer to `q` after an interrupt -/
theorem closer {m m' q why} (R : Reached p X H0 m) (l : live p m.h q) (a : awake p m' q) (nr : ¬ Running p m q) (st : Trap.Step p m (.trap why) m') :
    dist (num m'.h (p + 131124)) q < dist (num m.h (p + 131124)) q := by
  obtain ⟨S, K, I, _⟩ := R.inv
  have lS := I.live.1 l
  have hc : K.cur < 16 := by
    have := I.ok.cur
    have : K.cur ≠ 16 := fun e => halts_idle R (I.halted.2 e) l (live_able R l)
    omega
  have ne : K.cur ≠ q := fun e => nr (I.running_iff.2 ⟨lS, e⟩)
  obtain ⟨S', K1, n, I', _, _, D, Q, _⟩ := I.trap st
  have z' : Fit (K1.ready q) := by have := (I'.awake l.1).1 a; rwa [resumed_ready] at this
  have h := (Q.closer hc l.1 z' ne).2
  rw [show num m.h (p + 131124) = K.cur from I.sys.num ext_cur, show num m'.h (p + 131124) = _ from I'.sys.num ext_cur, resumed_cur]
  exact h
/-- **Every process that can run gets there**, if it is awake and the timer interrupts the others: there is a path to a state in which it runs, and it doesn't run before -/
theorem turn_path {q c} : ∀ (n : Nat) {l o s0 s m}, Hist u p X H0 pc m0 l o (.code s0 s) → Fine p X H0 s m → s.mode = .user → live p m.h q → awake p m q → cr3 p m.h q * 4096 = c → dist (num m.h (p + 131124)) q < n →
    ∃ s0' s', Along u p (Not c) (.code s0 s) [] (.code s0' s') ∧ s'.mode = .user ∧ s'.cr3 = c
  | 0, _, _, _, _, _, _, _, _, _, _, _, d => absurd d (Nat.not_lt_zero _)
  | n + 1, l, o, s0, s, m, H, F, md, lv, ab, hc, d => by
    by_cases r : Running p m q
    · exact ⟨s0, s, .nil, md, by rw [(F.runs md).1, r.2]; exact hc⟩
    have i : UStep u.int p s (.event (.irq 32)) (deliver u.int s (.irq 32) 0 0 0) := .event md ⟨by decide, by decide, by decide⟩
    have after : ∀ {m'}, Trap.Step p m (.trap 1) m' → live p m'.h q ∧ awake p m' q ∧ cr3 p m'.h q = cr3 p m.h q := fun st =>
      have a := (undisturbed F.reached lv (.cons st (.inl r) .nil)).1
      ⟨a, sleeps_itself F.reached lv ab st (fun h => r h.1) (fun h => r h.2.1), (trap_keeps F.reached lv (.inl r) st).2⟩
    obtain ⟨s2, s3, m3, P, u3, F3, st⟩ := event_path (A := Not c) H F i (quiet_irq _ _ 32 _) fun m' st z =>
      have ⟨a, b, _⟩ := after st
      halts_idle (Reached.snoc F.reached st) z a (live_able (Reached.snoc F.reached st) a)
    obtain ⟨a3, b3, c3⟩ := after st
    obtain ⟨l3, H3⟩ := P.hist (H.go (.user i))
    obtain ⟨s0', s', P', e⟩ := turn_path n H3 F3 u3 a3 b3 (c := c) ((congrArg (· * 4096) c3).trans hc) (by have := closer F.reached lv b3 r st; omega)
    refine ⟨s0', s', (Along.cons (o1 := []) (.user i) (fun _ _ _ e _ _ => ?_) P).trans P', e⟩
    cases e
    exact fun e => r ⟨lv, by have := (F.runs md).1; omega⟩
/-- **A program that a device interrupts can always run again**: from every state in which a program runs at an address in the lower half, and whichever device interrupts it, the machine gets to a state in which it runs again for the first time.  So
    the hypotheses of `user_unnoticed` can be met, whatever has happened before. -/
theorem user_comes_back {s0 s v s1} (H : Hist u p X H0 pc m0 l o (.code s0 s)) (low : s.ip < 2 ^ 47) (i : UStep u.int p s (.event (.irq v)) s1) :
    ∃ s0' s', Along u p (Not s.cr3) (.code s0 s1) [] (.code s0' s') ∧ s'.mode = .user ∧ s'.cr3 = s.cr3 := by
  have md := i.isUser
  obtain ⟨m, F⟩ : ∃ m, Fine p X H0 s m := by
    cases H.leads with
    | step m' => rw [md] at m'; cases m'
    | here Q => obtain ⟨_, _, _, _, m, _, F, _⟩ := Q; exact ⟨m, F⟩
  obtain ⟨hc, q, r⟩ := F.runs md
  have l16 : m.r 16 < 2 ^ 47 := by rw [F.shows.r md 16 (by decide)]; exact low
  have after : ∀ {m'}, Trap.Step p m (.trap (Event.irq v).why) m' → live p m'.h q ∧ awake p m' q ∧ cr3 p m'.h q = cr3 p m.h q := fun st =>
    have A : Away p q m _ := .cons st (.inr ⟨beat_irq v, l16⟩) .nil
    have a := (undisturbed F.reached r.1 A).1
    ⟨a, sleeps_itself F.reached r.1 (runs_awake F.reached r) st (fun ⟨_, w, e, E⟩ => irq_goes_on v l16 ((show w = _ by injection e with e; exact e.symm) ▸ E)) (fun h => absurd h.1 (by intro h; injection h with h; exact irq_ne v h)), away_cr3 F.reached r.1 A⟩
  obtain ⟨s2, s3, m3, P, u3, F3, st⟩ := event_path (A := Not s.cr3) H F i (quiet_irq _ _ v _) fun m' st z =>
    have ⟨a, b, _⟩ := after st
    halts_idle (Reached.snoc F.reached st) z a (live_able (Reached.snoc F.reached st) a)
  obtain ⟨a3, b3, c3⟩ := after st
  obtain ⟨l3, H3⟩ := P.hist (H.go (.user i))
  obtain ⟨s0', s', P', e⟩ := turn_path (c := s.cr3) _ H3 F3 u3 a3 b3 (by rw [c3, hc, ← r.2]) (Nat.lt_succ_self _)
  exact ⟨s0', s', P.trans P', e⟩
end
#print axioms user_unnoticed
#print axioms user_gives_back
#print axioms user_writes
#print axioms user_reads
#print axioms user_asks
#print axioms user_sleeps
#print axioms user_same_program
#print axioms user_comes_back
end MIR.Calls.Paging.Process.Trap.Entry.UserCode
