-- SPDX-License-Identifier: Apache-2.0
/-
  Paths of the machine: what it can get to, if the devices are kind.

  Theorems about what a program finds when it runs again, or a process when its turn comes, have a path as a hypothesis, from one moment to a later one.  Here is what is needed to show that there are such paths, on the memory of bytes and with a bound for the number of times that `user` is entered on the way.
  On every path the kernel gets on to a next program, but for one thing: it may wait for the serial port.  The port does what it likes, so it may also be ready at that moment, and then the kernel goes on.  `Can` says that: before each step one may choose what the port does; for all the rest it is said what happens on every path.

    Part 1  `Can`                                                          Part 3  `putc`, `getc` and `rest`, with a port that is ready (`io_can`)
    Part 2  `user` begins at one instruction, which runs once in each      Part 4  a process that hasn't ended is still there when others have run (`user_there`), and as long as
            call (`entry_only`, `io_only`, `before_step`, `after_step`)            it waits, asleep or not, the kernel doesn't come to its end (`user_open`)

    Part 5  if no program does anything after an interrupt until the next one runs, `trap` has run once, and nothing else has happened (`user_quiet`)

  asm/Comes.lean goes on from here, for the kernel in the finished file.
-/
import OneCpu
import Turns
open FailKAT
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace OneCpu
open MIR X86 MIR.Calls MIR.Calls.Paging MIR.Calls.Paging.Process
open MIR.Calls.Paging.Process.Trap (Reached Io Mach)
open MIR.Calls.Paging.Process.Trap.Entry (Cpu Instr Lay Mode Event Sees kcr3 idt UStep deliver)
open MIR.Calls.Paging.Process.Trap.Entry.UserCode (ULay UInstr ucode uexec entry Round Phase CStep Lead)
open MIR.Calls.Paging.Process.Trap.Entry.Port (Uart Own PLay PInstr pcode Call PStep Ends)

/-! ## Part 1. What the machine can get to -/
open Classical in
/-- how often `user` is entered in the next step: once, if the kernel is at its first instruction -/
noncomputable abbrev entries (u : ULay) (b : Proc) : Nat := if b.prog = none ∧ b.ip = W (u.int.loc entry) then 1 else 0
/-- **The kernel runs in `b`, and can get to a state with `Q`, if the port is kind**: before each step the port may do something that helps (`d`); after that it is said what happens on every path.  Nothing fails, `J` holds on the way, no program runs before `Q` holds, and `user` is entered at most `e` times -/
inductive Can (J : Proc → Prop) (u : ULay) (code : XCode) (Q : Proc → Prop) : Nat → Proc → Prop
  | here {e b} : Q b → Can J u code Q e b
  | step {e e' b d} : Own b.port d → b.prog = none → J { b with port := d } → ¬ Go u code { b with port := d } none → (∃ b', Go u code { b with port := d } (some b')) →
      (∀ b', Go u code { b with port := d } (some b') → Can J u code Q e' b') → entries u b + e' ≤ e → Can J u code Q e b
section
variable {J Q Q' : Proc → Prop} {u : ULay} {code : XCode} {e e' : Nat} {b : Proc}
theorem Can.more (h : Can J u code Q e b) (l : e ≤ e') : Can J u code Q e' b := by
  cases h with
  | here q => exact .here q
  | step o p j n x k a => exact .step o p j n x k (Nat.le_trans a l)
theorem Can.bind (h : Can J u code Q e b) (i : ∀ b, Q b → Can J u code Q' e' b) : Can J u code Q' (e + e') b := by
  induction h with
  | here q => exact (i _ q).more (Nat.le_add_left _ _)
  | step o p j n x _ a ih => exact .step o p j n x ih (by omega)
theorem Can.imp (h : Can J u code Q e b) (i : ∀ b, Q b → Q' b) : Can J u code Q' e b := h.bind (e' := 0) fun b q => .here (i b q)
/-- so there is such a state -/
theorem Can.exists (h : Can J u code Q e b) : ∃ b', Q b' := by
  induction h with
  | here q => exact ⟨_, q⟩
  | step _ _ _ _ x _ _ ih => obtain ⟨b', g⟩ := x; exact ih b' g
end

/-! ## Part 2. The first instruction of `user` -/
section
variable {u : ULay} {y : PLay} {code : XCode} {p : Nat}
/-- `push rbx` occurs only there -/
theorem tr_first {q : Nat} {i : UInstr} (h : ucode[q]? = some i) (t : tr u i = some (.op (.push (R 1)))) : q = entry := by
  have l : q < 79 := by rw [← ucode_len]; exact (List.getElem?_eq_some_iff.1 h).1
  have k := List.all_eq_true.1 (by decide : (List.range 79).all (fun q => match ucode[q]? with | some (.pushr r) => r % 16 != 1 || q == 48 | _ => true) = true) q (List.mem_range.2 l)
  rw [h] at k
  cases i with
  | old j => cases j <;> cases t
  | pushr r =>
    have t : R r = R 1 := by injection t with t; injection t with t; injection t
    have t : r % 16 = 1 := congrArg Fin.val t
    simpa [t] using k
  | _ => cases t
/-- **No other instruction of `user` is at the address where it begins** -/
theorem entry_only (P : Placed u code) {q : Nat} (h : q < 79) (e : W (u.int.loc q) = W (u.int.loc entry)) : q = entry := by
  obtain ⟨o, t, c⟩ := P q _ (List.getElem?_eq_getElem (by rw [ucode_len]; exact h))
  obtain ⟨o', t', c'⟩ := P entry (.pushr 1) (by decide)
  rw [e] at c
  have : o = o' := congrArg Prod.fst (Option.some.inj (c.symm.trans c'))
  subst this
  exact tr_first (List.getElem?_eq_getElem (by rw [ucode_len]; exact h)) (t.trans t'.symm |>.trans rfl)
/-- ... and none of `putc`, `getc` and `rest` -/
theorem io_only (P : Placed u code) (P' : PlacedIo u y code) {q : Nat} (h : q < 32) : W (y.loc q) ≠ W (u.int.loc entry) := fun e => by
  have c := P'.1 q _ (List.getElem?_eq_getElem (show q < pcode.length from h))
  obtain ⟨o', t', c'⟩ := P entry (.pushr 1) (by decide)
  rw [e] at c
  have e : trp u y _ = o' := congrArg Prod.fst (Option.some.inj (c.symm.trans c'))
  cases t'
  generalize pcode[q] = i at e
  cases i <;> cases e
/-- where an instruction of `user` leads -/
theorem uexec_mode {pc : Nat} {s s' : Cpu} {i : UInstr} (h : uexec u p pc s i = some s') (n : i ≠ .ret) :
    s'.mode = .kern (pc + 1) ∨ (∃ l, (i = .old (.jmp l) ∨ i = .old (.jz l)) ∧ (s'.mode = .kern l ∨ s'.mode = .kern (pc + 1))) ∨ (i = .old .iretq ∧ s'.mode = .user) ∨ i = .old .hlt := by
  cases i with
  | ret => exact absurd rfl n
  | pushr r => obtain ⟨_, _, e⟩ := Option.map_eq_some_iff.1 h; subst e; exact .inl rfl
  | mov d r => cases h; exact .inl rfl
  | stsp => have h : (if _ then _ else _) = some s' := h; split at h <;> cases h; exact .inl rfl
  | ldsp => have h : (if _ then _ else _) = some s' := h; split at h <;> cases h; exact .inl rfl
  | old j =>
    cases j with
    | push n => obtain ⟨_, _, e⟩ := Option.map_eq_some_iff.1 h; subst e; exact .inl rfl
    | pushm n => obtain ⟨_, _, e⟩ := Option.map_eq_some_iff.1 h; subst e; exact .inl rfl
    | pop r => have h : (if _ then _ else _) = some s' := h; split at h <;> cases h; exact .inl rfl
    | st c r => have h : (if _ then _ else _) = some s' := h; split at h <;> cases h; exact .inl rfl
    | ld r c => obtain ⟨_, _, e⟩ := Option.map_eq_some_iff.1 h; subst e; exact .inl rfl
    | lea r c => cases h; exact .inl rfl
    | cld => cases h; exact .inl rfl
    | call f => cases h
    | test r => cases h; exact .inl rfl
    | jz l => cases h; refine .inr (.inl ⟨l, .inr rfl, ?_⟩); show Mode.kern (if _ then _ else _) = _ ∨ Mode.kern (if _ then _ else _) = _; split; exact .inl rfl; exact .inr rfl
    | jmp l => cases h; exact .inr (.inl ⟨l, .inl rfl, .inl rfl⟩)
    | imm r n => cases h; exact .inl rfl
    | shl r n => cases h; exact .inl rfl
    | cr3 r => have h : (if _ then _ else _) = some s' := h; split at h <;> cases h; exact .inl rfl
    | iretq => have h : (if _ then _ else _) = some s' := h; split at h <;> cases h; exact .inr (.inr (.inl ⟨rfl, rfl⟩))
    | hlt => exact .inr (.inr (.inr rfl))
/-- what is computed about the list: the way in (0 to 47) ends with `ret`, and jumps there stay there; the way out has no jumps -/
theorem ucode_ways : (List.range 79).all (fun q => match ucode[q]? with | some (.old (.jmp l)) => decide (q < 48 ∧ l < 48) | some (.old (.jz _)) => false | some (.old .hlt) => false | some (.old .iretq) => q == 78 | some .ret => q == 47 | _ => q != 47) = true := by decide
/-- **On the way in** `user` stays before its first instruction, until it returns -/
theorem before_step {s0 s s' : Cpu} {q : Nat} (m : s.mode = .kern q) (l : q < 48) (g : CStep u p (.code s0 s) [] (some (.code s0 s'))) : ∃ q', s'.mode = .kern q' ∧ q' < 48 := by
  have k := List.all_eq_true.1 ucode_ways q (List.mem_range.2 (by omega))
  generalize eo : some (Phase.code s0 s') = o at g
  cases g with
  | @one _ _ pc i m' hi ne =>
    cases m.symm.trans m'
    rw [hi] at k
    obtain ⟨s1, e, e1⟩ := Option.map_eq_some_iff.1 eo.symm
    cases e1
    rcases uexec_mode e ne with h | ⟨l', rfl | rfl, h⟩ | ⟨rfl, _⟩ | rfl
    · refine ⟨_, h, ?_⟩
      have : q ≠ 47 := fun e => by
        subst e
        have : i = .ret := by have : some UInstr.ret = some i := by rw [← hi]; decide
                              exact (Option.some.inj this).symm
        exact ne this
      omega
    · have k := of_decide_eq_true k
      rcases h with h | h
      · exact ⟨_, h, k.2⟩
      · exact ⟨_, h, by have : q ≠ 47 := fun e => by { subst e; have : some UInstr.ret = _ := hi.symm ▸ (by decide : some UInstr.ret = ucode[47]?); cases this }; omega⟩
    · cases k
    · have := beq_iff_eq.1 k; omega
    · cases k
  | ret m' hi =>
    obtain ⟨_, _, e⟩ := Option.map_eq_some_iff.1 eo.symm
    cases e
  | user h => have := h.isUser; rw [m] at this; cases this
  | _ => cases eo
/-- **From its first instruction on** `user` doesn't get there again, and doesn't return, before a program runs -/
theorem after_step {s0 s : Cpu} {ph : Phase} {q : Nat} (m : s.mode = .kern q) (l : 48 ≤ q) (g : CStep u p (.code s0 s) [] (some ph)) : ∃ s', ph = .code s0 s' ∧ (s'.mode = .user ∨ ∃ q', s'.mode = .kern q' ∧ 48 < q') := by
  generalize eo : some ph = o at g
  cases g with
  | @one _ _ pc i m' hi ne =>
    cases m.symm.trans m'
    have lt : q < 79 := by rw [← ucode_len]; exact (List.getElem?_eq_some_iff.1 hi).1
    have k := List.all_eq_true.1 ucode_ways q (List.mem_range.2 lt)
    rw [hi] at k
    obtain ⟨s1, e, e1⟩ := Option.map_eq_some_iff.1 eo.symm
    cases e1
    rcases uexec_mode e ne with h | ⟨l', rfl | rfl, _⟩ | ⟨_, h⟩ | rfl
    · exact ⟨s1, rfl, .inr ⟨_, h, by omega⟩⟩
    · have k := of_decide_eq_true k; omega
    · cases k
    · exact ⟨s1, rfl, .inl h⟩
    · cases k
  | ret m' hi =>
    cases m.symm.trans m'
    have lt : q < 79 := by rw [← ucode_len]; exact (List.getElem?_eq_some_iff.1 hi).1
    have k := List.all_eq_true.1 ucode_ways q (List.mem_range.2 lt)
    rw [hi] at k
    have := beq_iff_eq.1 k; omega
  | user h => have := h.isUser; rw [m] at this; cases this
  | _ => cases eo
/-- after an interrupt it is on the way in -/
theorem before_event {s0 s s' : Cpu} {e : Event} (g : UStep u.int p s (.event e) s') : ∃ q, s'.mode = .kern q ∧ q < 48 := by
  cases g with
  | event _ ok =>
    have key : ∀ v, (idt v).1 < 48 := fun v => by
      unfold idt
      by_cases a : v = 128; rw [if_pos a]; decide
      by_cases b : v = 36; rw [if_neg a, if_pos b]; decide
      by_cases c : 32 ≤ v; rw [if_neg a, if_neg b, if_pos c]; decide
      by_cases d : Trap.Entry.hasErr v = true
      · rw [if_neg a, if_neg b, if_neg c, if_pos d]; decide
      · rw [if_neg a, if_neg b, if_neg c, if_neg d]; decide
    exact ⟨_, rfl, key _⟩
end

/-! ## Part 3. `putc`, `getc` and `rest` with a port that is ready -/
/-- a port that has sent everything, and to which something has come in -/
def kind (d : Uart) : Uart := { d with free := true, got := some (d.got.getD 0) }
theorem kind_own (d : Uart) : Own d (kind d) := ⟨rfl, fun _ => rfl, fun _ => rfl⟩
theorem kind_ready (k : Call) (d : Uart) : k.ready (kind d) := by cases k <;> first | rfl | trivial
section
variable {y : PLay} {u : ULay} {p : Nat} {s0 c : Cpu} {w : List Io} {k : Call} {b : Proc} {mem0 : Machine.Word → BitVec 8} {code : XCode} {J : Proc → Prop}
/-- **They return, if the port is kind**, wherever they are -/
theorem io_can (Pu : Placed u code) (P : PlacedIo u y code) (T : KTab s0.X) (cr : s0.cr3 = kcr3) (on_ : Trap.Entry.Port.Roomy u (s0.g 7)) (j : ∀ b c, Doing y u p s0 w k mem0 b c → J b) (I : Doing y u p s0 w k mem0 b c) :
    Can J u code (fun b' => ∃ c', Did u p s0 w k mem0 b' c') 0 b := by
  have key : ∀ {n c d}, Ends y u p n c d → ∀ {b}, Own b.port d → Doing y u p s0 w k mem0 { b with port := d } c → Can J u code (fun b' => ∃ c', Did u p s0 w k mem0 b' c') 0 b := by
    intro n c d E
    induction E with
    | mk _ _ _ ih =>
      intro b o D
      refine .step (e' := 0) o D.prog (j _ _ D) (D.safe P T cr on_).1 (D.safe P T cr on_).2 (fun b' g => ?_) ?_
      · obtain ⟨d', o', h⟩ := D.go P T cr on_ g
        rcases h with ⟨c', g, D'⟩ | ⟨c', _, B⟩
        · exact ih _ _ _ o' g (Trap.Entry.Port.Own.refl _) D'
        · exact .here ⟨c', B⟩
      · obtain ⟨q, md, Pq⟩ := D.busy.pos
        have lt : q < 32 := by unfold Trap.Entry.Port.Pos at Pq; split at Pq <;> first | decide | contradiction
        unfold entries
        rw [if_neg fun h => io_only Pu P lt ((D.ip q md).symm.trans h.2)]
        exact Nat.le_refl _
  have D := I.port (kind_own b.port)
  exact key (Trap.Entry.Port.io_ends (p := p) (y := y) (by rw [cr]; exact Trap.Entry.own_sees T _) on_ D.busy (kind_ready _ _)) (kind_own _) D
end
end OneCpu

/-! ## Part 4. Whoever waits is still there -/
namespace MIR.Calls.Paging.Process.Trap.Entry.UserCode
open MIR X86
section
variable {u : ULay} {p : Nat} {X : PMem} {H0 : Heap Val} {pc : Nat} {m0 : Mach} {l : List Round} {o : List Io}
/-- the process `q` is there, and has its page tables at `c` -/
def StillThere (p q c : Nat) (m : Mach) : Prop := live p m.h q ∧ cr3 p m.h q * 4096 = c
theorem keeps_there {q c} : KeepsN u p X H0 (Not c) fun _ _ m => StillThere p q c m := by
  intro s m d s' k w F us n ⟨lv, hc⟩
  have md := us.isUser
  have nr : ¬ Running p m q := fun r => n (by rw [(F.runs md).1, r.2]; exact hc)
  refine ⟨fun m' b st nt => ?_, fun e _ o1 r' m' Tk st => ?_⟩
  · have A : Away p q m m' := .cons st (.inl nr) .nil
    exact ⟨(undisturbed F.reached lv A).1, by rw [away_cr3 F.reached lv A]; exact hc⟩
  · have R1 := Tk.reached (F.user.1 md) F.reached
    have nr1 : ¬ Running p { m with r := r' } q := nr
    have A : Away p q { m with r := r' } m' := .cons st (.inl nr1) .nil
    exact ⟨(undisturbed R1 lv A).1, by rw [away_cr3 R1 lv A]; exact hc⟩
/-- after an interrupt, for a process `q` that is there, if it isn't the one that has ended by it -/
theorem there_after {s m e q} (F : Fine p X H0 s m) (md : s.mode = .user) (lv : live p s.h q) (g : ¬ Ended e.why s.reg ∨ s.cr3 ≠ cr3 p s.h q * 4096) {o1 r' m'} (Tk : Talks p m.h (Event.why e) m.r o1 r') (st : Trap.Step p { m with r := r' } (.trap e.why) m') :
    StillThere p q (cr3 p s.h q * 4096) m' := by
  have lv : live p m.h q := by rw [F.shows.h]; exact lv
  have R1 := Tk.reached (F.user.1 md) F.reached
  have ⟨a, c⟩ := trap_keeps R1 (q := q) lv (by
    rcases g with g | g
    · refine .inr (mt Tk.ended.1 ?_)
      unfold Ended at g ⊢; rw [F.shows.r md 16 (by decide), F.shows.r md 0 (by decide)]; exact g
    · refine .inl fun r => g ?_
      rw [(F.runs md).1, ← F.shows.h]; exact congrArg (· * 4096) r.2) st
  exact ⟨a, by rw [c, ← F.shows.h]⟩
/-- **A process that doesn't end by an interrupt is there as long as only others run**, asleep or not, with its page tables where they were: it has a state to come back to -/
theorem user_there {s0 s e s1 q k o' s0' s'} (H : Hist u p X H0 pc m0 l o (.code s0 s)) (i : UStep u.int p s (.event e) s1) (lv : live p s.h q) (g : ¬ Ended e.why s.reg ∨ s.cr3 ≠ cr3 p s.h q * 4096)
    (P : AlongN u p (Not (cr3 p s.h q * 4096)) (.code s0 s1) k o' (.code s0' s')) (u' : s'.mode = .user) : live p s'.h q ∧ cr3 p s'.h q * 4096 = cr3 p s.h q * 4096 := by
  have md := i.isUser
  obtain ⟨m, F⟩ : ∃ m, Fine p X H0 s m := by
    cases H.leads with
    | step m' => rw [md] at m'; cases m'
    | here Q => obtain ⟨_, _, _, _, m, _, F, _⟩ := Q; exact ⟨m, F⟩
  obtain ⟨m', F', a, b⟩ := P.arrives (T := fun _ _ m => StillThere p q (cr3 p s.h q * 4096) m) H F i (fun _ r' m' Tk st => there_after F md lv g Tk st) keeps_there u'
  rw [← F'.shows.h]; exact ⟨a, b⟩
/-- **... and the kernel doesn't come to its end before it has run**.  (`user_awaited` says that of programs that are awake) -/
theorem user_open {s0 s e s1 q k o' s0' s' o1 h} (H : Hist u p X H0 pc m0 l o (.code s0 s)) (i : UStep u.int p s (.event e) s1) (lv : live p s.h q) (g : ¬ Ended e.why s.reg ∨ s.cr3 ≠ cr3 p s.h q * 4096)
    (P : AlongN u p (Not (cr3 p s.h q * 4096)) (.code s0 s1) k o' (.back s0' s')) : ¬ CStep u p (.back s0' s') o1 (some (.done h)) := by
  intro st
  have md := i.isUser
  obtain ⟨m, F⟩ : ∃ m, Fine p X H0 s m := by
    cases H.leads with
    | step m' => rw [md] at m'; cases m'
    | here Q => obtain ⟨_, _, _, _, m, _, F, _⟩ := Q; exact ⟨m, F⟩
  cases (P.lead (T := fun _ _ m => StillThere p q (cr3 p s.h q * 4096) m) H F i (fun _ r' m' Tk st => there_after F md lv g Tk st) keeps_there).2 with
  | here Q =>
    obtain ⟨_, s2, m2, F2, u2, eh, hw, t⟩ := Q
    generalize eo : some (Phase.done h) = q at st
    cases st with
    | stop _ Tk R e' =>
      obtain ⟨r', T', m', st, R', h1, h2⟩ := trap_ready F2 u2 eh (by omega : s'.g 0 < 2 ^ 64) Tk R (a := 0) e'
      exact (halts_empty R'.reached h2).1 _ (t _ r' m' T' st).1
    | _ => cases eo
end

/-! ## Part 5. From an interrupt to the next program -/
section
variable {u : ULay} {p : Nat} {X : PMem} {H0 : Heap Val} {pc : Nat} {m0 : Mach} {l : List Round} {o : List Io}
/-- a program that the kernel lets run begins at an address in the lower half -/
theorem trap_low {s m m' why} (F : Fine p X H0 s m) (md : s.mode = .user) (st : Trap.Step p m (.trap why) m') (nz : m'.c ≠ 0) : m'.r 16 < 2 ^ 47 := by
  cases st with
  | trap _ hw R e =>
    obtain ⟨m2, _, R2, e1, e2⟩ := trap_ready0 F md hw R e
    have := R2.low (by rw [e2]; exact nz)
    rw [R2.r, e1] at this; exact this
/-- **After an interrupt, if no program does anything until one runs again**: `trap` has run once, with what it has heard from the port, and what the next program finds is what it has left -/
theorem user_quiet {s0 s m e s1 k o' s0' s'} (H : Hist u p X H0 pc m0 l o (.code s0 s)) (F : Fine p X H0 s m) (i : UStep u.int p s (.event e) s1) (P : AlongN u p (fun _ _ => False) (.code s0 s1) k o' (.code s0' s')) (u' : s'.mode = .user) :
    ∃ o1 r' m', Talks p m.h e.why m.r o1 r' ∧ Trap.Step p { m with r := r' } (.trap e.why) m' ∧ Fine p X H0 s' m' ∧ m'.r 16 < 2 ^ 47 := by
  have md := i.isUser
  obtain ⟨m', F', o1, r', T, st⟩ := P.along.arrives (T := fun _ m' => ∃ o1 r', Talks p m.h e.why m.r o1 r' ∧ Trap.Step p { m with r := r' } (.trap e.why) m') (H.go (.user i))
    (event_carries (w := []) H F i fun o1 r' m' T st => ⟨o1, r', T, st⟩) (fun _ _ _ _ _ _ _ n _ => n.elim) u'
  exact ⟨o1, r', m', T, st, F', trap_low (F.heard md T) md st (F'.user.1 u')⟩
/-- while only the program itself runs, no process is born, and its instructions stay -/
theorem alone_keeps {m m' as q va v} (R : Reached p X H0 m) (L : Life p m as m') (U : ByUser as) (lv : live p m.h q) (h : sees p m q va .exec = some v) :
    (∀ c, ¬ live p m.h c → ¬ live p m'.h c) ∧ live p m'.h q ∧ cr3 p m'.h q = cr3 p m.h q ∧ sees p m' q va .exec = some v := by
  induction L with
  | nil => exact ⟨fun _ => id, lv, rfl, h⟩
  | @cons s a s1 as s2 st _ ih =>
    have nt : ∀ why, a ≠ .trap why := U _ (List.mem_cons_self ..)
    have nq : ¬ Quits p q s a := fun ⟨_, why, e, _⟩ => nt why e
    obtain ⟨a1, a2, a3⟩ := text_stays R (.cons st nq .nil) lv h
    obtain ⟨b1, b2, b3, b4⟩ := ih (R.next st) (fun a h => U a (List.mem_cons_of_mem _ h)) a1 a3
    exact ⟨fun c n => b1 c fun l => let ⟨_, e, _⟩ := born R n st l; nt 0 e, b2, b3.trans a2, b4⟩
end
end MIR.Calls.Paging.Process.Trap.Entry.UserCode
/-- what can be executed can be read -/
theorem X86.exec_read {M : X86.PMem} {root va v : Nat} (h : X86.uread M root va .exec = some v) : X86.uread M root va .read = some v := by
  unfold X86.uread X86.user at h ⊢
  by_cases c : X86.canon va
  · rw [if_pos c] at h ⊢
    cases e : X86.walk M 4 root va with
    | none => rw [e] at h; cases h
    | some r =>
      rw [e] at h
      by_cases k : r.u = true ∧ (X86.Acc.exec = .write → r.w = true) ∧ (X86.Acc.exec = .exec → r.x = true)
      · rw [Option.bind_some, if_pos k] at h
        rw [Option.bind_some, if_pos ⟨k.1, nofun, nofun⟩]; exact h
      · rw [Option.bind_some, if_neg k] at h; cases h
  · rw [if_neg c] at h; cases h
#print axioms OneCpu.io_can
#print axioms OneCpu.before_step
#print axioms OneCpu.after_step
#print axioms MIR.Calls.Paging.Process.Trap.Entry.UserCode.user_there
#print axioms MIR.Calls.Paging.Process.Trap.Entry.UserCode.user_open
#print axioms MIR.Calls.Paging.Process.Trap.Entry.UserCode.user_quiet
