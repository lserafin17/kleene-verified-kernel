-- SPDX-License-Identifier: LicenseRef-INRIA-CompCert
/-
  A program on the kernel gets on, on every run, in a bounded number of turns.

  Until here, what is proved about programs on the finished kernel is that they do nothing wrong (`Begun.solo`), and that they can always get on (`Begun.obeys_on`, `Begun.gets`): there is a run on which they do.  A kernel that never let the program execute an instruction would meet all of that.
  Here is what happens on every run, for a program that is alone, if the devices do their part; only this is assumed:
    * the timer and the serial port interrupt the program at most `D` times in a row before it has executed its next instruction (`Steady`), for any number `D`.  (An interrupt that comes while the kernel is at work is there as soon as the program gets the processor, so `D` is 1 or 2 in practice, not 0);
    * when the kernel waits because the port hasn't sent the last character yet, some time it has (`Kindly`).
  Then a program that is where one wants it after at most `M` steps on the machine of `Solo.lean` (`Solo.Soon`) is there, on the kernel, before `user` has been entered more than `M (D + 1) + 1` times (`Begun.in_time`); or before that it has gone to sleep, nothing has come in, and the kernel halts (`Sleeps`).  Then it goes on as soon as something is typed; nobody is assumed to type.

    Part 1  from everywhere in the kernel, on every path, to the next program (`Must`, `Reach`)        Part 3  one interrupt, one call (`Begun.round`)
    Part 2  endless runs (`Move`, `Run`), and what is assumed of the devices                             Part 4  any number of steps (`Begun.in_time`); a slower timer: a bound without the number of instructions (`Begun.in_calls`)
    Endless.lean  there are such runs (`Begun.runs_on`)

  This file depends on code under INRIA's non-commercial license (see ../README.md).
-/
import Chosen
import Soon
open Evaluate MIR.Cl MIR.Cl.KernelMain MIR.Calls.Paging MIR.Calls.Paging.Process
open CompCert4Lean CompCert4Lean.Common CompCert4Lean.Common.AST CompCert4Lean.Common.Events CompCert4Lean.Common.Memory CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Lib.Integers
open Machine Lower PlainCalls PlainWorld OutsideNums
open Trap.Entry (Cpu Event legal)
open Trap.Entry.UserCode (ULay Round Hist Called CStep Phase Along AlongN Idles entry)
open Trap.Entry.Port (PLay Call onWire Uart)
open Trap.Entry.Tlb (Uses)
open OneCpu (Proc XCode Go Act entries)
open TlbBytes (TFull TStep TLeads Held Current past now root)
open Decode (fetch)
open MIR.Calls (upd)
open Solo (Map Leads look tables Did Within Fit Safe wire_grows Given Soon Due Asking)
set_option maxRecDepth 100000
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace KernelRuns

/-! ## Part 1. The kernel gets on, on every path -/
/-- **The kernel runs in `b`, and gets to a state with `Q`**, on every path, after finitely many steps; no program runs before, and `user` is entered at most `e` times -/
inductive Must (u : ULay) (code : XCode) (Q : Proc → Prop) : Nat → Proc → Prop
  | here {e b} : Q b → Must u code Q e b
  | step {e e' b} : b.prog = none → (∃ b', Go u code b (some b')) → (∀ b', Go u code b (some b') → Must u code Q e' b') → entries u b + e' ≤ e → Must u code Q e b
/-- how often `user` is entered in the first `i` steps -/
noncomputable def ent (u : ULay) (b : Nat → Proc) : Nat → Nat
  | 0 => 0
  | i + 1 => ent u b i + entries u (b i)
/-- **The run `b` gets from its state `i` to one with `Q`**: no program runs before, and `user` is entered at most `e` times on the way.  `Ok`: what is known of the run at each moment -/
def Reach (u : ULay) (b : Nat → Proc) (Ok : Nat → Prop) (Q : Proc → Prop) (e i : Nat) : Prop := ∃ j, i ≤ j ∧ Q (b j) ∧ Ok j ∧ ent u b j ≤ ent u b i + e ∧ ∀ m, i ≤ m → m < j → (b m).prog = none
/-- **The run makes steps of the machine** whose code is a list, while the kernel runs and `user` hasn't been entered more than `L` times -/
def Makes (u : ULay) (code : XCode) (b : Nat → Proc) (Ok : Nat → Prop) (L : Nat) : Prop := ∀ m, Ok m → (b m).prog = none → ent u b m + entries u (b m) ≤ L → (∃ b', Go u code (b m) (some b')) → Go u code (b m) (some (b (m + 1))) ∧ Ok (m + 1)
section
variable {u : ULay} {code : XCode} {Q Q' : Proc → Prop} {e e' i L : Nat} {c : Proc} {b : Nat → Proc} {Ok : Nat → Prop}
theorem ent_mono {i j : Nat} (h : i ≤ j) : ent u b i ≤ ent u b j := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (Nat.le_add_right _ _)
theorem Must.more (h : Must u code Q e c) (l : e ≤ e') : Must u code Q e' c := by
  cases h with
  | here q => exact .here q
  | step a x k o => exact .step a x k (Nat.le_trans o l)
theorem Must.imp (h : Must u code Q e c) (i : ∀ b, Q b → Q' b) : Must u code Q' e c := by
  induction h with
  | here q => exact .here (i _ q)
  | step a x _ o ih => exact .step a x ih o
theorem Reach.bind (h : Reach u b Ok Q e i) (k : ∀ j, i ≤ j → Q (b j) → Ok j → ent u b j ≤ ent u b i + e → Reach u b Ok Q' e' j) : Reach u b Ok Q' (e + e') i := by
  obtain ⟨j, l, q, o, n, p⟩ := h
  obtain ⟨j', l', q', o', n', p'⟩ := k j l q o n
  exact ⟨j', Nat.le_trans l l', q', o', by omega, fun m a c => (Nat.lt_or_ge m j).elim (p m a) fun g => p' m g c⟩
theorem Reach.imp (h : Reach u b Ok Q e i) (k : ∀ b, Q b → Q' b) : Reach u b Ok Q' e i := by
  obtain ⟨j, l, q, r⟩ := h; exact ⟨j, l, k _ q, r⟩
theorem Reach.more (h : Reach u b Ok Q e i) (l : e ≤ e') : Reach u b Ok Q e' i := by
  obtain ⟨j, a, q, o, n, p⟩ := h; exact ⟨j, a, q, o, by omega, p⟩
theorem Must.exists (h : Must u code Q e c) : ∃ b', Q b' := by
  induction h with
  | here q => exact ⟨_, q⟩
  | step _ x _ _ ih => obtain ⟨b', g⟩ := x; exact ih b' g
theorem Must.reach (h : Must u code Q e c) (M : Makes u code b Ok L) : ∀ {i}, b i = c → Ok i → ent u b i + e ≤ L → Reach u b Ok Q e i := by
  induction h with
  | here q => exact fun {i} a o _ => ⟨i, Nat.le_refl _, a ▸ q, o, Nat.le_add_right _ _, fun m a c => absurd c (Nat.not_lt.2 a)⟩
  | @step e e' c pn x k le ih =>
    intro i a o l
    subst a
    obtain ⟨g, o'⟩ := M i o pn (by omega) x
    obtain ⟨j, l', q, oj, n, p⟩ := ih _ g rfl o' (by show ent u b i + entries u (b i) + e' ≤ L; omega)
    have : ent u b (i + 1) = ent u b i + entries u (b i) := rfl
    refine ⟨j, by omega, q, oj, by omega, fun m a c => ?_⟩
    by_cases e : m = i
    · subst e; exact pn
    · exact p m (by omega) c
/-- what holds on every path in the words of `OneCpu.lean`, if on the way `J` holds, and `user` doesn't begin where `J` holds -/
theorem leads_must {J : Proc → Prop} (h : OneCpu.Leads u code Q c) (j : J c) (jn : ∀ b, J b → b.prog = none ∧ b.ip ≠ W (u.int.loc entry)) (st : ∀ b b', J b → Go u code b (some b') → J b' ∨ Q b') : Must u code Q 0 c := by
  induction h with
  | here q => exact .here q
  | @step c _ x _ ih =>
    obtain ⟨a, n⟩ := jn _ j
    refine .step (e' := 0) a x (fun b' g => ?_) (by unfold entries; rw [if_neg fun h => n h.2]; exact Nat.le_refl _)
    rcases st _ _ j g with j' | q
    · exact ih b' g j'
    · exact .here q
end
/-- `putc` waits, because the port hasn't sent the last character yet -/
def Full (y : PLay) (b : Proc) : Prop := b.prog = none ∧ b.port.free = false ∧ ∃ q, q < 8 ∧ b.ip = W (y.loc q)
/-- all programs sleep, nothing has come in, and the processor is about to halt until an interrupt comes (`sti; hlt`) -/
def Halted (y : PLay) (b : Proc) : Prop := b.prog = none ∧ b.port.got = none ∧ b.ip = W (y.loc 28)
/-- these are the two cases in which the kernel waits -/
theorem waits_iff {y : PLay} {b : Proc} : Waits y b ↔ Full y b ∨ Halted y b :=
  ⟨fun ⟨a, h⟩ => h.imp (fun ⟨f, e⟩ => ⟨a, f, e⟩) fun ⟨g, e⟩ => ⟨a, g, e⟩, fun h => h.elim (fun ⟨a, f, e⟩ => ⟨a, .inl ⟨f, e⟩⟩) fun ⟨a, g, e⟩ => ⟨a, .inr ⟨g, e⟩⟩⟩
/-- **The port does its part**: when `putc` waits for it to send a character, some time it has -/
def Kindly (y : PLay) (b : Nat → Proc) : Prop := ∀ i, Full y (b i) → ∃ j, i ≤ j ∧ (b j).port.free = true
section
variable {img : Nat → Nat} {X : X86.PMem} {cf : Config.CompilerConfig} {N : Nat} {p : X86.Asm.program} {u : ULay} {y : PLay} {code : XCode} {top : Nat} {rd wr : Word → Bool} {sb : Values.block} {sym ent_ : AST.ident → Word} {C : Values.block → ptrofs → Word} {cc : Machine.Code}
  {gate : Word → Option AST.external_function} {m0 : mem} {adr0 : Values.block → Word} {b0 c : Proc} {n : Nat} {l : List Round} {o : List Trap.Io} {t : List event}
/-- `inside_can`, on every path -/
theorem inside_must {m1 s0 d mem1} (P : OneCpu.Placed u code) {T : Nat → Prop} (nT : ¬ T 48) {Q : Phase → Prop} (I : OneCpu.Inside u 0 X (Trap.image 0 img) pc m1 l o s0 mem1 c d) (L : Trap.Entry.UserCode.Lead u 0 Q (.code s0 d)) (tc : ∀ q, d.mode = .kern q → T q)
    (st : ∀ {q s s'}, s.mode = .kern q → T q → CStep u 0 (.code s0 s) [] (some (.code s0 s')) → ∀ q', s'.mode = .kern q' → T q') :
    Must u code (fun b' => b'.port.wire = c.port.wire ∧ ((∃ c', Q (.code s0 c') ∧ OneCpu.Inside u 0 X (Trap.image 0 img) pc m1 l o s0 mem1 b' c') ∨
      ∃ q s c', T q ∧ s.mode = .kern q ∧ CStep u 0 (.code s0 s) [] (some (.back s0 c')) ∧ OneCpu.Back u 0 X (Trap.image 0 img) pc m1 l o s0 mem1 b' c')) 0 c := by
  generalize e : Phase.code s0 d = ph at L
  induction L generalizing c d with
  | here q => subst e; exact .here ⟨rfl, .inl ⟨d, q, I⟩⟩
  | @step _ _ q md _ _ k ih =>
    cases e
    have Th := I.there; have Ps := I.pos
    unfold OneCpu.There at Th; rw [md] at Th Ps
    obtain ⟨pn, ip, _⟩ := Th
    refine .step (e' := 0) pn (I.safe P).2 (fun b' g => ?_) ?_
    · have w := inside_wire P I g
      rcases I.go P g with ⟨c', g, I'⟩ | ⟨c', g, B⟩
      · exact (ih _ g I' (st md (tc _ md) g) rfl).imp fun _ h => ⟨h.1.trans w, h.2⟩
      · exact .here ⟨w, .inr ⟨q, _, c', tc _ md, md, g, B⟩⟩
    · unfold entries
      rw [if_neg fun h => nT (by have := OneCpu.entry_only P Ps.lt (ip.symm.trans h.2); subst this; exact tc _ md)]
      exact Nat.le_refl _
/-- `entry_can`, on every path: **`user` gets from its first instruction to a program**, and it is there only once -/
theorem entry_must {m1 s0 d mem1} (P : OneCpu.Placed u code) {q : Nat} (md : d.mode = .kern q) (h : 48 ≤ q) (I : OneCpu.Inside u 0 X (Trap.image 0 img) pc m1 l o s0 mem1 c d) : Must u code (fun b' => b'.prog.isSome) 1 c := by
  have go : ∀ {b c}, OneCpu.Inside u 0 X (Trap.image 0 img) pc m1 l o s0 mem1 b c → (∀ q, c.mode = .kern q → 48 < q) → Must u code (fun b' => b'.prog.isSome) 0 b := fun {b c} I tc => by
    refine (inside_must (T := fun q => 48 < q) P (by decide) I (Trap.Entry.UserCode.user_ends I.hist) tc (fun {q s s'} m lt g q' e => ?_)).imp fun b' h => ?_
    · obtain ⟨_, e1, h⟩ := OneCpu.after_step m (by omega) g
      cases e1
      rcases h with h | ⟨_, h, l⟩
      · rw [h] at e; cases e
      · rw [h] at e; cases e; exact l
    · obtain ⟨_, ⟨c', q, I'⟩ | ⟨_, _, _, lt, m, g, _⟩⟩ := h
      · rcases q with ⟨s', e, md⟩ | ⟨s', e⟩
        · cases e; exact inside_runs I' md
        · cases e
      · obtain ⟨_, e, _⟩ := OneCpu.after_step m (by omega) g
        cases e
  have Th := I.there
  unfold OneCpu.There at Th; rw [md] at Th
  refine .step (e' := 0) Th.1 (I.safe P).2 (fun b' g => ?_) (by unfold entries; split <;> omega)
  rcases I.go P g with ⟨c', g, I'⟩ | ⟨c', g, _⟩
  · refine go I' fun q' e => ?_
    obtain ⟨_, e1, h⟩ := OneCpu.after_step md h g
    cases e1
    rcases h with h | ⟨_, h, l⟩
    · rw [h] at e; cases e
    · rw [h] at e; cases e; exact l
  · obtain ⟨_, e, _⟩ := OneCpu.after_step md h g
    cases e
variable [End] (Ck : Checks cf N img p) (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (A : BootedAt X u y code p N top rd wr sb sym ent_ C cc gate m0 adr0 b0)
include Ck hi A
/-- `Kern.can_call`, on every path: compiled code gets to the next call or to the end -/
theorem Kern.must_call {Q : Proc → Prop} {e : Nat} (big : n ≤ 2 ^ 64) (i : ∀ b, Kern X img u N top rd wr sb C cc gate b0 n l o t b → (b.ip = stop ∨ gate b.ip = some userF ∨ gate b.ip = some putF ∨ gate b.ip = some getF ∨ gate b.ip = some restF) → Must u code Q e b)
    {P : Machine.St × Word → Prop} {z} (L : Lower.Leads rd wr cc P z) : (∀ z, P z → ¬ ∃ z', Machine.Step rd wr cc z z') → ∀ {b}, (b.st, b.ip) = z → Kern X img u N top rd wr sb C cc gate b0 n l o t b → Must u code Q e b := by
  have ge := gate_entry Ck hi A
  intro no
  induction L with
  | here q =>
    intro b e K
    subst e
    rcases K.next Ck hi A big with h | h
    · exact i b K h
    · exact absurd h (no _ q)
  | step h _ ih =>
    intro b e K
    subst e
    obtain ⟨a, _, k⟩ := K.ran A h
    refine .step K.calm.prog a (fun b' g => ih _ (k b' g).2 rfl (k b' g).1) ?_
    have e0 : entries u b = 0 := if_neg fun x => by
      obtain ⟨_, h⟩ := h
      cases h with
      | go c _ =>
        have c : cc b.ip = _ := c
        rw [x.2, A.ready.gates.no_code _ _ ge] at c; cases c
    rw [e0, Nat.zero_add]; exact Nat.le_refl _
omit Ck hi in
/-- while `putc`, `getc` or `rest` runs, the kernel isn't where `user` begins -/
theorem doing_not {s0 : Cpu} {w : List Trap.Io} {k : Call} {mem0 : Word → BitVec 8} {b : Proc} {d : Cpu} (D : OneCpu.Doing y u 0 s0 w k mem0 b d) : b.prog = none ∧ b.ip ≠ W (u.int.loc entry) := by
  obtain ⟨q, md, Pq⟩ := D.busy.pos
  have lt : q < 32 := by unfold Trap.Entry.Port.Pos at Pq; split at Pq <;> first | decide | contradiction
  exact ⟨D.prog, fun h => OneCpu.io_only A.user_ A.io lt ((D.ip q md).symm.trans h)⟩
/-- **Compiled code always gets to the next step of the machine of `UserCode.lean`**, if the port is kind; whatever it has written and read since `user` has returned (`ob`), that step has in its record -/
theorem Kern.spoke {m1 : Trap.Mach} {oa : List Trap.Io} {s0 s : Cpu} (H : Hist u 0 X (Trap.image 0 img) pc m1 l oa (.back s0 s)) (big : n ≤ 2 ^ 64) : ∀ (d : Nat) {ob t b}, talkIn (l ++ [⟨s0.h, s0.g 4, s.h, s.g 0⟩]) ≤ (oa ++ ob).length + d →
    Kern X img u N top rd wr sb C cc gate b0 n (l ++ [⟨s0.h, s0.g 4, s.h, s.g 0⟩]) (oa ++ ob) t b → ∃ o2 ph, CStep u 0 (.back s0 s) (ob ++ o2) (some ph) := by
  intro d
  induction d with
  | zero | succ d ih =>
    intro ob t b le K
    obtain ⟨U, _, _, _, S⟩ := K.world Ck hi A big
    obtain ⟨b, K, h⟩ := (Kern.must_call Ck hi A (Q := fun b => Kern X img u N top rd wr sb C cc gate b0 n _ (oa ++ ob) t b ∧ (b.ip = stop ∨ gate b.ip = some userF ∨ gate b.ip = some putF ∨ gate b.ip = some getF ∨ gate b.ip = some restF)) (e := 0) big (fun b K h => .here ⟨K, h⟩) S (gate_ends A) rfl K).exists
    have io : ∀ {k : Call}, (gate b.ip = some putF ∧ (∃ c, k = .put c) ∨ gate b.ip = some getF ∧ k = .get ∨ gate b.ip = some restF ∧ k = .rest) →
        OneCpu.Doing y u 0 (OneCpu.shown b X (heap img u b) (.kern k.start)) b.port.wire k b.st.mem b (OneCpu.shown b X (heap img u b) (.kern k.start)) → Trap.Entry.Port.Roomy u (b.st.g 7).toNat → ∃ o2 ph, CStep u 0 (.back s0 s) (ob ++ o2) (some ph) := fun {k} h D on_ => by
      obtain ⟨b', c', D'⟩ := (kern_io A K big on_ D).exists
      obtain ⟨e, x, _, K'⟩ := K.answered Ck hi A big on_ D' h
      have := K'.due Ck hi A big
      rw [List.length_append (bs := [x]), List.length_singleton] at this
      rw [List.append_assoc oa ob [x]] at K'
      first
        | (obtain ⟨o2, ph, g⟩ := ih (by rw [← List.append_assoc, List.length_append (bs := [x]), List.length_singleton]; omega) K'
           exact ⟨x :: o2, ph, by rw [List.append_assoc] at g; exact g⟩)
        | omega
    rcases h with h | h | h | h | h
    · obtain ⟨h', g⟩ := K.stops Ck hi A big h H
      exact ⟨[], _, by rw [List.append_nil]; exact g⟩
    · exact ⟨[], _, by rw [List.append_nil]; exact (K.enters Ck hi A big h H).1⟩
    · obtain ⟨D, on_⟩ := K.enter_io Ck hi A big (k := .put 0) (.inl ⟨h, rfl⟩)
      exact io (.inl ⟨h, _, rfl⟩) D on_
    · obtain ⟨D, on_⟩ := K.enter_io Ck hi A big (k := .get) (.inr (.inl ⟨h, rfl⟩))
      exact io (.inr (.inl ⟨h, rfl⟩)) D on_
    · obtain ⟨D, on_⟩ := K.enter_io Ck hi A big (k := .rest) (.inr (.inr ⟨h, rfl⟩))
      exact io (.inr (.inr ⟨h, rfl⟩)) D on_
variable {b : Nat → Proc} {Ok : Nat → Prop} {L : Nat}
omit Ck hi in
/-- **`putc` and `getc` return**, if the port does its part, and `rest` too, or the processor halts with nothing typed -/
theorem io_reach (M : Makes u code b Ok L) (Ki : Kindly y b) {b1 md} {k : Call} (K : Kern X img u N top rd wr sb C cc gate b0 n l o t b1) (on_ : Trap.Entry.Port.Roomy u (b1.st.g 7).toNat) {i : Nat} {d : Cpu}
    (D : OneCpu.Doing y u 0 (OneCpu.shown b1 X (heap img u b1) md) b1.port.wire k b1.st.mem (b i) d) (ok : Ok i) (le : ent u b i ≤ L) : Reach u b Ok (fun b' => (∃ c', OneCpu.Did u 0 (OneCpu.shown b1 X (heap img u b1) md) b1.port.wire k b1.st.mem b' c') ∨ Halted y b') 0 i := by
  have T := A.tab; have cr := K.calm.cr3
  have st : ∀ b b', (∃ d, OneCpu.Doing y u 0 (OneCpu.shown b1 X (heap img u b1) md) b1.port.wire k b1.st.mem b d) → Go u code b (some b') → (∃ d, OneCpu.Doing y u 0 (OneCpu.shown b1 X (heap img u b1) md) b1.port.wire k b1.st.mem b' d) ∨ ∃ c', OneCpu.Did u 0 (OneCpu.shown b1 X (heap img u b1) md) b1.port.wire k b1.st.mem b' c' := fun b b' ⟨_, D⟩ g => by
    obtain ⟨_, _, ⟨c', _, D'⟩ | ⟨c', _, D'⟩⟩ := D.go A.io T cr on_ g
    · exact .inl ⟨c', D'⟩
    · exact .inr ⟨c', D'⟩
  -- the port is ready
  have go : ∀ {i d}, OneCpu.Doing y u 0 (OneCpu.shown b1 X (heap img u b1) md) b1.port.wire k b1.st.mem (b i) d → Ok i → ent u b i ≤ L → k.ready (b i).port → Reach u b Ok (fun b' => ∃ c', OneCpu.Did u 0 (OneCpu.shown b1 X (heap img u b1) md) b1.port.wire k b1.st.mem b' c') 0 i := fun {i d} D ok le f =>
    (leads_must (OneCpu.io_returns A.io T cr on_ D f) ⟨d, D⟩ (fun _ ⟨_, D⟩ => doing_not A D) st).reach M rfl ok le
  -- ... or it is some time later
  have later : ∀ (x : Nat) {i d}, OneCpu.Doing y u 0 (OneCpu.shown b1 X (heap img u b1) md) b1.port.wire k b1.st.mem (b i) d → Ok i → ent u b i ≤ L → k.ready (b (i + x)).port → Reach u b Ok (fun b' => ∃ c', OneCpu.Did u 0 (OneCpu.shown b1 X (heap img u b1) md) b1.port.wire k b1.st.mem b' c') 0 i := fun x => by
    induction x with
    | zero => exact fun D ok le f => go D ok le f
    | succ x ih =>
      intro i d D ok le f
      obtain ⟨pn, ne⟩ := doing_not A D
      have e0 : entries u (b i) = 0 := if_neg fun h => ne h.2
      obtain ⟨g, ok'⟩ := M i ok pn (by omega) (D.safe A.io T cr on_).2
      have e1 : ent u b (i + 1) = ent u b i := by show ent u b i + entries u (b i) = _; omega
      have on : Reach u b Ok (fun b' => ∃ c', OneCpu.Did u 0 (OneCpu.shown b1 X (heap img u b1) md) b1.port.wire k b1.st.mem b' c') 0 (i + 1) := by
        rcases st _ _ ⟨d, D⟩ g with ⟨d', D'⟩ | q
        · exact ih D' ok' (by omega) (by rw [show i + 1 + x = i + (x + 1) by omega]; exact f)
        · exact ⟨i + 1, Nat.le_refl _, q, ok', Nat.le_refl _, fun m a c => absurd c (Nat.not_lt.2 a)⟩
      obtain ⟨j, l1, q, o1, n1, p1⟩ := on
      refine ⟨j, by omega, q, o1, by omega, fun m a c => ?_⟩
      by_cases e : m = i
      · subst e; exact pn
      · exact p1 m (by omega) c
  cases k with
  | get => exact (go D ok le trivial).imp fun _ => .inl
  | put ch =>
    cases fr : (b i).port.free with
    | true => exact (go D ok le fr).imp fun _ => .inl
    | false =>
      obtain ⟨q, md', Pq⟩ := D.busy.pos
      have lt : q < 8 := by unfold Trap.Entry.Port.Pos at Pq; split at Pq <;> first | decide | contradiction
      obtain ⟨j, l1, f⟩ := Ki i ⟨D.prog, fr, q, lt, D.ip q md'⟩
      exact (later (j - i) D ok le (by rw [show i + (j - i) = j by omega]; exact f)).imp fun _ => .inl
  | rest =>
    refine ((leads_must (J := fun b => ∃ d, OneCpu.Doing y u 0 (OneCpu.shown b1 X (heap img u b1) md) b1.port.wire .rest b1.st.mem b d) (OneCpu.io_halts A.io T cr on_ D) ⟨d, D⟩ (fun _ ⟨_, D⟩ => doing_not A D) fun b b' J g => (st b b' J g).imp id .inr).reach M rfl ok le).bind (e' := 0) fun j lj h ok le' => ?_
    rcases h with ⟨d', D', md'⟩ | h
    · cases fr : (b j).port.got with
      | some _ => exact (go D' ok (by omega) (show (b j).port.got.isSome = true by rw [fr]; rfl)).imp fun _ => .inl
      | none => exact ⟨j, Nat.le_refl _, .inr ⟨D'.prog, fr, D'.ip 28 md'⟩, ok, Nat.le_refl _, fun m a c => absurd c (Nat.not_lt.2 a)⟩
    · exact ⟨j, Nat.le_refl _, .inl h, ok, Nat.le_refl _, fun m a c => absurd c (Nat.not_lt.2 a)⟩
/-- **Compiled code gets to a program, or to its end, or halts with nothing typed**, on every run on which the port does its part; and `user` is entered once at most -/
theorem Kern.reach (M : Makes u code b Ok L) (Ki : Kindly y b) : ∀ (d : Nat) {l o t i}, talkIn l ≤ o.length + d → Kern X img u N top rd wr sb C cc gate b0 n l o t (b i) → n ≤ 2 ^ 64 → Ok i → ent u b i + 1 ≤ L → Reach u b Ok (fun b' => b'.prog.isSome ∨ Ended b' ∨ Halted y b') 1 i := by
  have here_ : ∀ {i}, ((b i).prog.isSome ∨ Ended (b i) ∨ Halted y (b i)) → Ok i → Reach u b Ok (fun b' => b'.prog.isSome ∨ Ended b' ∨ Halted y b') 1 i := fun {i} h ok => ⟨i, Nat.le_refl _, h, ok, Nat.le_add_right _ _, fun m a c => absurd c (Nat.not_lt.2 a)⟩
  intro d
  induction d with
  | zero | succ d ih =>
    intro l o t i le K big ok lL
    obtain ⟨U, _, _, _, S⟩ := K.world Ck hi A big
    have call := (Kern.must_call Ck hi A (Q := fun b => Kern X img u N top rd wr sb C cc gate b0 n l o t b ∧ (b.ip = stop ∨ gate b.ip = some userF ∨ gate b.ip = some putF ∨ gate b.ip = some getF ∨ gate b.ip = some restF)) (e := 0) big (fun b K h => .here ⟨K, h⟩) S (gate_ends A) rfl K).reach M rfl ok (by omega)
    refine (call.bind (e' := 1) fun i li ⟨K, h⟩ ok le1 => ?_).more (Nat.le_refl _)
    have io : ∀ {k : Call}, (gate (b i).ip = some putF ∧ (∃ c, k = .put c) ∨ gate (b i).ip = some getF ∧ k = .get ∨ gate (b i).ip = some restF ∧ k = .rest) →
        OneCpu.Doing y u 0 (OneCpu.shown (b i) X (heap img u (b i)) (.kern k.start)) (b i).port.wire k (b i).st.mem (b i) (OneCpu.shown (b i) X (heap img u (b i)) (.kern k.start)) → Trap.Entry.Port.Roomy u ((b i).st.g 7).toNat → Reach u b Ok (fun b' => b'.prog.isSome ∨ Ended b' ∨ Halted y b') 1 i := fun {k} h D on_ => by
      refine ((io_reach A M Ki K on_ D ok (by omega)).bind (e' := 1) fun j lj q ok' le2 => ?_).more (Nat.le_refl _)
      rcases q.symm with z | ⟨c', D'⟩
      · exact here_ (.inr (.inr z)) ok'
      obtain ⟨e, x, _, K'⟩ := K.answered Ck hi A big on_ D' h
      have := K'.due Ck hi A big
      rw [List.length_append, List.length_singleton] at this
      first
        | exact ih (by rw [List.length_append, List.length_singleton]; omega) K' big ok' (by omega)
        | omega
    rcases h with h | h | h | h | h
    · exact here_ (.inr (.inl ⟨K.calm.prog, h⟩)) ok
    · obtain ⟨m1, I, _⟩ := K.enter Ck hi A big h
      exact ((entry_must A.user_ (q := 48) rfl (Nat.le_refl _) I).reach M rfl ok (by omega)).imp fun _ q => .inl q
    · obtain ⟨D, on_⟩ := K.enter_io Ck hi A big (k := .put 0) (.inl ⟨h, rfl⟩)
      exact io (.inl ⟨h, _, rfl⟩) D on_
    · obtain ⟨D, on_⟩ := K.enter_io Ck hi A big (k := .get) (.inr (.inl ⟨h, rfl⟩))
      exact io (.inr (.inl ⟨h, rfl⟩)) D on_
    · obtain ⟨D, on_⟩ := K.enter_io Ck hi A big (k := .rest) (.inr (.inr ⟨h, rfl⟩))
      exact io (.inr (.inr ⟨h, rfl⟩)) D on_
/-- **From everywhere** -/
theorem Stage.reach (M : Makes u code b Ok L) (Ki : Kindly y b) {i : Nat} (S : Stage X img u y N top rd wr sb C cc gate b0 n (b i)) (big : n ≤ 2 ^ 64) (ok : Ok i) (lL : ent u b i + 1 ≤ L) : Reach u b Ok (fun b' => b'.prog.isSome ∨ Ended b' ∨ Halted y b') 1 i := by
  have now_ : ∀ {i}, Ok i → (b i).prog.isSome → Reach u b Ok (fun b' => b'.prog.isSome ∨ Ended b' ∨ Halted y b') 1 i := fun {i} ok h => ⟨i, Nat.le_refl _, .inl h, ok, Nat.le_add_right _ _, fun m a c => absurd c (Nat.not_lt.2 a)⟩
  cases S with
  | @kern l _ _ K => exact K.reach Ck hi A M Ki (talkIn l) (Nat.le_add_left _ _) big ok lL
  | @io l o t b1 md c k K h on_ D =>
    refine ((io_reach A M Ki K on_ D ok (by omega)).bind (e' := 1) fun j _ q ok' le => ?_).more (Nat.le_refl _)
    rcases q.symm with z | ⟨c', D'⟩
    · exact ⟨j, Nat.le_refl _, .inr (.inr z), ok', Nat.le_add_right _ _, fun m a c => absurd c (Nat.not_lt.2 a)⟩
    obtain ⟨e, x, _, K'⟩ := K.answered Ck hi A big on_ D' h
    exact K'.reach Ck hi A M Ki _ (Nat.le_add_left _ _) big ok' (by omega)
  | @user l o t b1 n1 m1 s0 c K a h S I w =>
    cases md : c.mode with
    | user => exact now_ ok (inside_runs I md)
    | halted => have Th := I.there; unfold OneCpu.There at Th; rw [md] at Th; cases Th
    | kern q =>
      by_cases lt : 48 ≤ q
      · exact ((entry_must A.user_ md lt I).reach M rfl ok lL).imp fun _ q => .inl q
      · refine (((inside_must (T := fun q => q < 48) A.user_ (by decide) I (Trap.Entry.UserCode.user_ends I.hist) (fun q' e => ?_) (fun {q s s'} m lt g q' e => ?_)).reach M rfl ok (by omega)).bind (e' := 1) fun j _ h' ok' le => ?_).more (Nat.le_refl _)
        · rw [md] at e; cases e; omega
        · obtain ⟨_, h, l⟩ := OneCpu.before_step m lt g
          rw [h] at e; cases e; exact l
        · obtain ⟨w', ⟨c', q, I'⟩ | ⟨_, _, c', _, _, _, B'⟩⟩ := h'
          · rcases q with ⟨s', e, md⟩ | ⟨s', e⟩
            · cases e; exact now_ ok' (inside_runs I' md)
            · cases e
          · have K' := (K.returned Ck hi A (by omega) h B' S (w'.trans w)).more a
            exact K'.reach Ck hi A M Ki _ (Nat.le_add_left _ _) big ok' (by omega)
end

/-! ## Part 2. Endless runs, and what is assumed of the devices -/
/-- what a step is: one of the kernel or of another program; an interrupt by a device, while the program runs; an instruction of the program; a call of the kernel; or something about which nothing is known -/
inductive What | other | device | op | call | wild
  deriving DecidableEq
/-- **One step of a run on which `q` does what its instructions say**, and what it is.  The cases are those of `Obeys`, word for word (`moves_iff`) -/
inductive Move [End] (u : ULay) (q : Nat) (y z : TFull) : What → Prop
  | other : ¬ Ended y.x.p → TStep y (some z) → (y.x.p.prog.isSome → ¬ Who u y.x.p q) → Move u q y z .other
  | device {v} : Who u y.x.p q → Interrupted u y (.irq v) z → Move u q y z .device
  | op {T any o nx st ip} : y.x.p.prog.isSome → Who u y.x.p q → Leads y T → (look T y.x.p).next = some (o, nx) → exec ⟨(look T y.x.p).rd, (look T y.x.p).wr, any⟩ nx o (look T y.x.p).st = some (st, ip) →
      Within y z → Did T y.x.p st ip z.x.p → Move u q y z .op
  | call {y1 T d} : y.x.p.prog.isSome → Who u y.x.p q → Leads y T → (look T y.x.p).calls → TStep y (some y1) → Trap.Entry.Port.Own y.x.p.port d → y1.x.p = { y.x.p with ip := y.x.p.ip + 2, port := d } → Interrupted u y1 (.int 128) z → Move u q y z .call
  | wild {T} : y.x.p.prog.isSome → Who u y.x.p q → Leads y T → (∀ any o nx, (look T y.x.p).next = some (o, nx) → exec ⟨(look T y.x.p).rd, (look T y.x.p).wr, any⟩ nx o (look T y.x.p).st = none) → ¬ (look T y.x.p).calls → TStep y (some z) → Move u q y z .wild
/-- any number of them -/
inductive Moves [End] (u : ULay) (q : Nat) (t : TFull) : Nat → TFull → Prop
  | nil : Moves u q t 0 t
  | snoc {n y z w} : Moves u q t n y → Move u q y z w → Moves u q t (n + entries u y.x.p) z
section
variable [End] {u : ULay} {q n : Nat} {t y z : TFull} {w : What}
theorem Move.prog (h : Move u q y z w) (n : w ≠ .other) : y.x.p.prog.isSome := by
  cases h with
  | other => exact absurd rfl n
  | device _ I => exact I.prog
  | op h => exact h
  | call h => exact h
  | wild h => exact h
omit [End] in
theorem entries_none {b : Proc} (h : b.prog.isSome) : entries u b = 0 := if_neg fun x => by have := x.1; rw [this] at h; cases h
theorem Obeys.move (O : Obeys u q t n y) (h : Move u q y z w) : Obeys u q t (n + entries u y.x.p) z := by
  by_cases e : w = .other
  · subst e
    cases h with
    | other a b c => exact O.other a b c
  · rw [entries_none (h.prog e), Nat.add_zero]
    cases h with
    | other => exact absurd rfl e
    | device a b => exact O.device a b
    | op a b c d f g h => exact O.op a b c d f g h
    | call a b c d f g h i => exact O.call a b c d f g h i
    | wild a b c d f g => exact O.wild a b c d f g
/-- **A run as in `Obeys` is a sequence of such steps** -/
theorem moves_iff : Obeys u q t n z ↔ Moves u q t n z := by
  constructor
  · intro O
    have go : ∀ {n y z w}, Moves u q t n y → Move u q y z w → y.x.p.prog.isSome → Moves u q t n z := fun M h p => by
      have := M.snoc h; rwa [entries_none p] at this
    induction O with
    | nil => exact .nil
    | other _ a b c ih => exact ih.snoc (.other a b c)
    | device _ a b ih => exact go ih (.device a b) b.prog
    | op _ a b c d f g h ih => exact go ih (.op a b c d f g h) a
    | call _ a b c d f g h i ih => exact go ih (.call a b c d f g h i) a
    | wild _ a b c d f g ih => exact go ih (.wild a b c d f g) a
  · intro M
    induction M with
    | nil => exact .nil
    | snoc _ h ih => exact ih.move h
end
/-- the processor and the port, at each moment -/
abbrev procs (r : Nat → TFull) : Nat → Proc := fun i => (r i).x.p
/-- **An endless run** on which `q` does what its instructions say; `w i`: what the step from `r i` to `r (i + 1)` is.  `n`: how often `user` had been entered before.  When that has happened 2^64 times, which takes centuries, nothing is said any more -/
def Run [End] (u : ULay) (q n : Nat) (r : Nat → TFull) (w : Nat → What) : Prop := ∀ i, n + ent u (procs r) i < 2 ^ 64 → Move u q (r i) (r (i + 1)) (w i)
/-- how often a device interrupts the program in the `x` steps from `r a` on -/
def devs (w : Nat → What) (a : Nat) : Nat → Nat
  | 0 => 0
  | x + 1 => devs w a x + if w (a + x) = .device then 1 else 0
/-- between two steps of the kind `A` devices interrupt the program at most `K` times -/
def AtMost (A : What → Prop) (K : Nat) (w : Nat → What) : Prop := ∀ a x, (∀ m, a ≤ m → m < a + x → ¬ A (w m)) → devs w a x ≤ K
/-- **The devices leave the program some time**: they interrupt it at most `D` times in a row before it has executed its next instruction, or called the kernel -/
def Steady (D : Nat) (w : Nat → What) : Prop := AtMost (fun k => k = .op ∨ k = .call) D w
/-- **The timer is slow**: the program gets from one call of the kernel to the next one with at most `K` interrupts by devices -/
def Slow (K : Nat) (w : Nat → What) : Prop := AtMost (· = .call) K w
/-- then it is also steady -/
theorem Slow.steady {K : Nat} {w : Nat → What} (h : Slow K w) : Steady K w := fun a x n => h a x fun m l1 l2 e => n m l1 l2 (.inr e)
/-- the view of the program that runs -/
noncomputable abbrev view (t : TFull) : Solo.View := look (tables t.x.p) t.x.p
/-- the process `q` runs -/
def Here (u : ULay) (q : Nat) (t : TFull) : Prop := t.x.p.prog.isSome ∧ Who u t.x.p q
/-- **The process `q` is the first program, runs its image, and is alone**, in `t`, after `n` entries of `user`; and it is safe on the machine of `Solo.lean`, and modest -/
structure Lone [End] (img : Nat → Nat) (u : ULay) (t0 : TFull) (q n : Nat) (t : TFull) : Prop where
  run : RunsT u t0 n t
  here : Here u q t
  shut : winLen u t.x.p q = 0
  only : Only u t.x.p q
  first : view t = Solo.first img
  frugal : Frugal img u q t.x.p
  safe : Safe (Solo.first img)
  modest : Solo.Modest (Solo.first img)

/-! ## Part 3. One interrupt, one call -/
section
variable {cf : Config.CompilerConfig} {N : Nat} {img : Nat → Nat} {p : X86.Asm.program} {X : X86.PMem} {u : ULay} {y : PLay} {t0 t t1 t' y1 : TFull} {n n1 n' k' q i : Nat} {e : Event} {r : Nat → TFull} {w : Nat → What}
variable [End]
/-- the run until then, in one piece -/
theorem Run.obeys (Rn : Run u q (n + n1) r w) (O : Obeys u q t n1 (r 0)) : ∀ {i}, n + n1 + ent u (procs r) i < 2 ^ 64 → Obeys u q t (n1 + ent u (procs r) i) (r i)
  | 0, _ => O
  | i + 1, big => by
    have big : n + n1 + (ent u (procs r) i + entries u (r i).x.p) < 2 ^ 64 := big
    have := (Run.obeys Rn O (i := i) (by omega)).move (Rn i (by omega))
    rwa [Nat.add_assoc] at this
/-- a step of the kernel is one of the machine -/
theorem Run.kernel (Rn : Run u q n r w) (big : n + ent u (procs r) i < 2 ^ 64) (h : (r i).x.p.prog = none) : w i = .other ∧ ¬ Ended (r i).x.p ∧ TStep (r i) (some (r (i + 1))) := by
  have M := Rn i big
  have e : w i = .other := Classical.byContradiction fun e => by have := M.prog e; rw [h] at this; cases this
  rw [e] at M
  cases M with
  | other a b _ => exact ⟨e, a, b⟩
/-- the way on which only the kernel runs -/
theorem Run.quiet (Rn : Run u q n r w) (i : Nat) : ∀ (x : Nat), n + ent u (procs r) (i + x) < 2 ^ 64 → (∀ m, i ≤ m → m < i + x → (r m).x.p.prog = none) → ∃ d k, ent u (procs r) (i + x) = ent u (procs r) i + d ∧ Passes u Quiet (r i) d k (r (i + x))
  | 0, _, _ => ⟨0, 0, rfl, .nil⟩
  | x + 1, big, h => by
    have ee : ent u (procs r) (i + (x + 1)) = ent u (procs r) (i + x) + entries u (r (i + x)).x.p := rfl
    obtain ⟨d, k, e, P⟩ := Run.quiet Rn i x (by omega) fun m a c => h m a (by omega)
    have hn := h (i + x) (by omega) (by omega)
    obtain ⟨_, ne, g⟩ := Rn.kernel (by omega) hn
    exact ⟨_, _, by rw [ee, e, Nat.add_assoc], P.snoc ne g fun s => by rw [hn] at s; cases s⟩
/-- **From every moment of such a run at which the kernel runs, it gets to a program, or to its end, or it halts with nothing typed**, if the port does its part; and `user` is entered once at most on the way -/
theorem Begun.reach (Bg : Begun cf N img p X u y t0) (Rn : Run u q n r w) (Ki : Kindly y (procs r)) (R : RunsT u t0 (n + ent u (procs r) i) (r i)) (big : n + ent u (procs r) i + 1 < 2 ^ 64) :
    ∃ j d k, i ≤ j ∧ ((r j).x.p.prog.isSome ∨ Ended (r j).x.p ∨ Halted y (r j).x.p) ∧ ent u (procs r) j = ent u (procs r) i + d ∧ d ≤ 1 ∧ Passes u Quiet (r i) d k (r j) ∧ ∀ m, i ≤ m → m < j → (r m).x.p.prog = none := by
  obtain ⟨Ck, hi, B, Rm, F, Fi, s, H, n0⟩ := Bg
  obtain ⟨j, l, q', _, le, pn⟩ := Stage.reach (Ok := fun m => RunsT u t0 (n + ent u (procs r) m) (r m)) (L := ent u (procs r) i + 1) Ck hi B (fun m ok hn le x => by
    have le : ent u (procs r) m + entries u (r m).x.p ≤ ent u (procs r) i + 1 := le
    have big' : n + ent u (procs r) m < 2 ^ 64 := by omega
    obtain ⟨_, ne, g⟩ := Rn.kernel big' hn
    obtain ⟨R', s'⟩ := tlb_runs Ck hi B Rm F Fi s H n0 ok (by omega)
    have b2 : n + ent u (procs r) m + entries u (r m).x.p ≤ 2 ^ 64 := by omega
    rcases (R'.inv Ck hi B (by omega)).all Ck hi B b2 with E | ⟨nn, _, _⟩
    · exact absurd E ne
    · refine ⟨((tlb_go Ck hi B Rm F Fi R' (by omega) s' nn).2 _ g).1, ?_⟩
      have := ok.snoc ne g
      rwa [Nat.add_assoc] at this) Ki ((tlb_runs Ck hi B Rm F Fi s H n0 R (by omega)).1.inv Ck hi B (by omega)) (by omega) R (Nat.le_refl _)
  obtain ⟨d, k, ed, P⟩ := Rn.quiet i (j - i) (by rw [show i + (j - i) = j by omega]; omega) fun m a c => pn m a (by omega)
  rw [show i + (j - i) = j by omega] at ed P
  exact ⟨j, d, k, l, q', ed, by omega, P, pn⟩
/-- **When the kernel halts, the program has asked it to sleep**: it is alone, `e` interrupts it, and it doesn't run until the kernel halts with nothing typed.  Then `e` was system call 10, and nothing has gone over the wire since -/
theorem Begun.halts_ (Bg : Begun cf N img p X u y t0) (R : RunsT u t0 n t) (I : Interrupted u t e t1) (o : Only u t.x.p q) (us : Usual t e) (Q : Passes u (Idle u (· = q)) t1 n' k' t') (big : n + n' < 2 ^ 64) (h : Halted y t'.x.p) :
    e = .int 128 ∧ t.x.p.st.g rax = 10 ∧ t'.x.p.port.wire = t.x.p.port.wire := by
  obtain ⟨f, ef⟩ := Option.isSome_iff_exists.1 I.prog
  have R1 := runsT_prog R I.prog I.1
  obtain @⟨code, top, rd, wr, sb, sym, ent0, C, cc, gate, mm, adr0, K0, A, mb, Ck, hi, B, Rm, F, Fi, s, H, n0⟩ := Bg
  obtain ⟨m1, l, o', s0, c, c1, Hs, i, M, we, F1⟩ := follow_event Ck hi B means_idle (tlb_runs Ck hi B Rm F Fi s H n0 R (by omega)).1 ef I.2 (Q.paths Ck hi B Rm F Fi s H n0 R1 (by omega)) (by omega)
  have wa := B.io.1 28 .wait rfl
  rw [← show t'.x.p.ip = OneCpu.W (y.loc 28) from h.2.2] at wa
  cases F1 with
  | user K a g S I' _ _ _ =>
    exfalso
    have Th := I'.there
    unfold OneCpu.There at Th
    split at Th <;> rename_i md
    · rename_i pc1
      obtain ⟨_, ip, _⟩ := Th
      have lt := I'.pos
      rw [md] at lt
      obtain ⟨iu, hiu⟩ : ∃ iu, Trap.Entry.UserCode.ucode[pc1]? = some iu := ⟨_, List.getElem?_eq_getElem (by rw [OneCpu.ucode_len]; exact lt.lt)⟩
      obtain ⟨ox, tx, cx⟩ := B.user_ _ _ hiu
      rw [← show _ = OneCpu.W (u.int.loc pc1) from ip, wa] at cx
      obtain rfl : OneCpu.XOp.wait = ox := congrArg Prod.fst (Option.some.inj cx)
      cases iu with
      | old j => cases j <;> cases tx
      | _ => cases tx
    · obtain ⟨_, e, _⟩ := Th; rw [h.1] at e; cases e
    · exact Th
  | kern K _ _ _ =>
    exfalso
    have no : ∀ {ox n}, code t'.x.p.ip = some (ox, n) → ox = .wait := fun e => (congrArg Prod.fst (Option.some.inj (wa.symm.trans e))).symm
    rcases K.next Ck hi B (by omega) with (e | e | e | e | e) | ⟨_, e⟩
    · rw [show t'.x.p.ip = End.stop from e, B.stop] at wa; cases wa
    · obtain ⟨_, t, c⟩ := B.user_ entry (.pushr 1) (by decide)
      rw [← show t'.x.p.ip = OneCpu.W (u.int.loc entry) from (B.gates _ _ e).1 rfl] at c
      obtain rfl := no c; cases t
    · have := B.io.1 0 _ rfl
      rw [← show t'.x.p.ip = OneCpu.W (y.loc 0) from (B.gates _ _ e).2.1 rfl] at this
      cases no this
    · have := B.io.1 8 _ rfl
      rw [← show t'.x.p.ip = OneCpu.W (y.loc 8) from (B.gates _ _ e).2.2.1 rfl] at this
      cases no this
    · have := B.io.1 17 _ rfl
      rw [← show t'.x.p.ip = OneCpu.W (y.loc 17) from (B.gates _ _ e).2.2.2 rfl] at this
      cases no this
    · cases e with
      | go c _ => cases no (B.carries _ _ _ c)
  | @io l1 ob w tr b1 md d s1 s2 j K g on_ D H' Al _ =>
    -- it is `rest` that runs
    obtain ⟨pq, mq, Pq⟩ := D.busy.pos
    have lt : pq < 32 := by unfold Trap.Entry.Port.Pos at Pq; split at Pq <;> first | decide | contradiction
    obtain ⟨iq, hq⟩ := Trap.Entry.Port.pcode_lt lt
    have cq := B.io.1 pq iq hq
    rw [← D.ip pq mq, wa] at cq
    have eq : OneCpu.trp u y iq = .wait := (congrArg Prod.fst (Option.some.inj cq)).symm
    obtain rfl : iq = .wait := by cases iq <;> first | rfl | cases eq
    obtain rfl : pq = 28 := by
      have := List.all_eq_true.1 (by decide : (List.range 32).all (fun q => Trap.Entry.Port.pcode[q]? != some .wait || q == 28) = true) pq (List.mem_range.2 lt)
      rw [hq] at this; simpa using this
    obtain rfl : j = .rest := by
      cases j with
      | rest => rfl
      | _ => exact Pq.elim
    -- it could return, and then the kernel's record says so
    obtain ⟨b2, c2, D2⟩ := (kern_io B K (by omega) on_ D).exists
    obtain ⟨_, x, ex, K2⟩ := K.answered Ck hi B (by omega) on_ D2 g
    obtain rfl := ex.2 rfl
    rw [List.append_assoc] at K2
    obtain ⟨o2, ph, st⟩ := K2.spoke Ck hi B H' (by omega) _ (Nat.le_add_left _ _)
    obtain ⟨_, m, Fn, _⟩ := OneCpu.user_known Hs M.user
    have Sh := M.shown Fn ef
    have nz : e.why = 0 → m.r 0 ≠ 0 := fun h0 => by
      have m0 : m.r 0 = (t.x.p.st.g rax).toNat := (Sh.reg rax).symm
      rcases us with ⟨v, rfl⟩ | ⟨_, nr⟩
      · exact absurd h0 (Trap.Entry.irq_ne v)
      · rw [m0]; rcases nr with e | e | e | e <;> rw [e] <;> decide
    obtain ⟨Do, er⟩ := Trap.Entry.UserCode.user_dozes Hs Fn i Al.along (fun x l => o x ((Sh.there x).2 l)) nz st (List.mem_append.2 (.inl (List.mem_append.2 (.inr (List.mem_singleton.2 rfl)))))
    have none_ : w ++ ob = [] := by
      have e2 : (w ++ ob) ++ (.rest :: o2) = [] ++ [.rest] := by rw [List.append_assoc]; simpa using er
      cases q : w ++ ob with
      | nil => rfl
      | cons a l => rw [q] at e2; have := congrArg List.length e2; simp at this
    have w28 : t'.x.p.port.wire = b1.port.wire := Pq
    refine ⟨?_, ?_, ?_⟩
    · rcases us with ⟨v, rfl⟩ | ⟨a, _⟩
      · exact absurd Do.1 (Trap.Entry.irq_ne v)
      · exact a
    · exact BitVec.eq_of_toNat_eq ((Sh.reg rax).trans Do.2.1)
    · rw [w28, K.wire, we, List.append_assoc, none_, List.append_nil]
/-- **After an interrupt the program runs again**, if it is alone; or it has asked to sleep, nothing has come in, and the kernel halts -/
theorem Begun.returns_ (Bg : Begun cf N img p X u y t0) (Rn : Run u q n r w) (Ki : Kindly y (procs r)) (R1 : RunsT u t0 (n + ent u (procs r) i) y1) (I : Interrupted u y1 e (r (i + 1))) (e1 : ent u (procs r) (i + 1) = ent u (procs r) i) (w1 : Who u y1.x.p q) (o1 : Only u y1.x.p q)
    (low : y1.x.p.ip.toNat < 2 ^ 47) (us : Usual y1 e) (big : n + ent u (procs r) i + 1 < 2 ^ 64) :
    ∃ j d k, i < j ∧ ent u (procs r) j = ent u (procs r) i + d ∧ d ≤ 1 ∧ Passes u (Idle u (· = q)) (r (i + 1)) d k (r j) ∧ (∀ m, i < m → m < j → w m = .other) ∧
      (Here u q (r j) ∧ (∃ j', j = j' + 1 ∧ w j' = .other) ∨ Halted y (r j).x.p ∧ e = .int 128 ∧ y1.x.p.st.g rax = 10 ∧ (r j).x.p.port.wire = y1.x.p.port.wire) := by
  have R2 : RunsT u t0 (n + ent u (procs r) (i + 1)) (r (i + 1)) := by rw [e1]; exact runsT_prog R1 I.prog I.1
  obtain ⟨j, d, k, l, h, ed, ld, P, pn⟩ := Bg.reach Rn Ki R2 (by omega)
  have sp : Spares u y1.x.p e q := .inr ⟨low, us.imp id fun ⟨a, b⟩ => ⟨a, by rcases b with b | b | b | b <;> rw [b] <;> decide⟩⟩
  have ne := Bg.open_ R1 I ⟨w1.1, w1.2.1⟩ sp (P.imp fun _ _ h => h.elim) (by omega)
  have P := P.imp (P' := Idle u (· = q)) fun _ _ h => h.elim
  have ot : ∀ m, i < m → m < j → w m = .other := fun m a c => (Rn.kernel (by have := ent_mono (u := u) (b := procs r) (Nat.le_of_lt c); omega) (pn m a c)).1
  refine ⟨j, d, k, l, by omega, ld, P, ot, ?_⟩
  rcases h with h | h | h
  · have ne : j ≠ i + 1 := fun x => by subst x; have := I.none; rw [this] at h; cases h
    exact .inl ⟨⟨h, (Bg.only_after R1 I us o1 P (by omega) h).2⟩, j - 1, by omega, ot (j - 1) (by omega) (by omega)⟩
  · exact absurd h ne
  · obtain ⟨a, b, c⟩ := Bg.halts_ R1 I o1 us P (by omega) h
    exact .inr ⟨h, a, b, c⟩
/-- **A page that it asks for, where it has none, it gets**, if it has no more than 76 frames with it: on every path.  (In `Begun.serviced` this is said of one path) -/
theorem Begun.page_given (Bg : Begun cf N img p X u y t0) (R1 : RunsT u t0 n t) (I : Interrupted u t (.int 128) t1) (w1 : Who u t.x.p q) (o1 : Only u t.x.p q) (low1 : t.x.p.ip.toNat < 2 ^ 47) (P : Passes u (Idle u (· = q)) t1 n' k' t') (big : n + n' < 2 ^ 64) (h' : t'.x.p.prog.isSome)
    (w2 : Who u t'.x.p q) (e1 : t.x.p.st.g 0 = 1) (lt5 : (t.x.p.st.g 5).toNat < 2 ^ 47) (rd0 : (view t).rd (t.x.p.st.g 5) = false) (few : count u t.x.p q + 4 ≤ 76) : t'.x.p.st.g 0 = 0 := by
  obtain ⟨m, oo, r1, m1, m', wr, Sh, Rc, nz, T, tr, Sh', Aw, _, so⟩ := Bg.after R1 I P big h'
  have r := (Sh.runs q).1 w1
  have r' := (Sh'.runs q).1 w2
  have lm : m.r 16 < 2 ^ 47 := by rw [← Sh.cpu (by decide)]; exact low1
  have So : Trap.Sole 0 m q := fun x l => o1 x ((Sh.there x).2 l)
  have R2 : Trap.Reached 0 X (Trap.image 0 img) m1 := (T.reached nz Rc).next tr
  have tr : Trap.Step 0 { m with r := r1 } (.trap 0) m1 := tr
  have T : Trap.Talks 0 m.h 0 m.r oo r1 := T
  have m0 : m.r 0 = (t.x.p.st.g 0).toNat := (Sh.reg rax).symm
  have e0 : m.r 0 = 1 := by rw [m0, e1]; rfl
  have l2 : live 0 m1.h q := (Trap.call_returns (s := { m with r := r1 }) (T.reached nz Rc) r (by show r1 16 < _; rw [T.reg (by decide)]; exact lm) (by show r1 0 ≠ 6; rw [T.reg (by decide), e0]; decide) tr).1
  have cn0 : count u t.x.p q = Trap.frames 0 m.h q := Sh.num_ w1.1
  have r5 : m.r 5 = (t.x.p.st.g 5).toNat := (Sh.reg 5).symm
  obtain rfl := T.same fun a => by have := a.2.1; omega
  have new : Trap.sees 0 m q (m.r 5) = none := by
    have F1 := (Bg.fit R1 (by omega) I.prog).1
    have := congrFun (congrArg Solo.View.rd (Sh.look F1 r)) (t.x.p.st.g 5)
    rw [show (look (tables t.x.p) t.x.p).rd (t.x.p.st.g 5) = false from rd0] at this
    rw [r5]; exact Option.not_isSome_iff_eq_none.1 (by rw [show (Trap.sees 0 m q (t.x.p.st.g 5).toNat .read).isSome = false from this.symm]; decide)
  have cm := Trap.costs_most Rc r.1 (m.r 5)
  have g0 := Trap.alone_gets Rc So r lm tr e0 (by rw [r5]; exact lt5) new (by omega)
  have x := (Trap.undisturbed R2 l2 Aw).2.2.1 0 (by decide)
  rw [g0] at x
  unfold Trap.reg at x; rw [if_pos r'.2] at x
  exact BitVec.eq_of_toNat_eq ((Sh'.reg rax).trans x)
/-- what is known at each moment at which the program runs -/
theorem Begun.known (Bg : Begun cf N img p X u y t0) (Lo : Lone img u t0 q n t) (O : Obeys u q t n1 t1) (big : n + n1 < 2 ^ 64) (h : Here u q t1) :
    RunsT u t0 (n + n1) t1 ∧ winLen u t1.x.p q = 0 ∧ Only u t1.x.p q ∧ Frugal img u q t1.x.p ∧ (∀ T, Leads t1 T → T = tables t1.x.p) ∧ ∃ es, Solo.Steps (Solo.first img) es (view t1) ∧ t1.x.p.port.wire = t.x.p.port.wire ++ es.filterMap onWire := by
  have S' : Safe (look (tables t.x.p) t.x.p) := by rw [show look (tables t.x.p) t.x.p = _ from Lo.first]; exact Lo.safe
  have R := O.runs Bg Lo.run big
  obtain ⟨es, v, z, St, wv, _, so⟩ := (Bg.state Lo.run Lo.here.1 Lo.here.2 Lo.shut S' O big).settle Bg big h.1 h.2
  have l := (Bg.slim Lo.run Lo.here.1 Lo.here.2 Lo.shut Lo.only S' Lo.frugal O big).settle Bg big h.1 h.2
  rw [show look (tables t.x.p) t.x.p = _ from Lo.first] at St
  exact ⟨R, z, (so Lo.only).2, l, (Bg.fit R big h.1).2.1, es, St, by rw [wv, (so Lo.only).1]⟩
/-- **The program sleeps, nothing has come in, and the kernel halts**, in `t`: `s` is the view that the program had when it asked to sleep, after the events `es`, and exactly these have gone over the wire, on which there was `w0` in the beginning -/
def Sleeps (img : Nat → Nat) (y : PLay) (w0 : List Trap.Io) (t : TFull) : Prop := Halted y t.x.p ∧ ∃ es s, Solo.Steps (Solo.first img) es s ∧ Solo.Dozing s ∧ t.x.p.port.wire = w0 ++ es.filterMap onWire
omit [End] in
theorem Sleeps.not_here {w0} (h : Sleeps img y w0 t) : ¬ Here u q t := fun a => by have := a.1; rw [h.1.1] at this; cases this
/-- **One step of the run, at a moment at which the program runs**: an instruction; or a device interrupts it, and later it runs again, with the same view; or it calls the kernel, and when it runs again, one step of `Solo.lean` has taken place, in which the kernel hasn't refused a page; or it has asked to sleep, and the kernel halts.
    But for the first case `user` is entered once at most -/
theorem Begun.round (Bg : Begun cf N img p X u y t0) (Lo : Lone img u t0 q n t) (O : Obeys u q t n1 (r 0)) (Rn : Run u q (n + n1) r w) (Ki : Kindly y (procs r)) (big : n + n1 + ent u (procs r) i + 1 < 2 ^ 64) (h : Here u q (r i)) :
    w i = .op ∧ Here u q (r (i + 1)) ∧ ent u (procs r) (i + 1) = ent u (procs r) i ∧ ¬ (view (r i)).calls ∧ (∃ es, Solo.Step (view (r i)) es (view (r (i + 1)))) ∨
    ∃ j, i < j ∧ ent u (procs r) j ≤ ent u (procs r) i + 1 ∧ (∀ m, i < m → m < j → w m = .other) ∧
      (Here u q (r j) ∧ (∃ j', j = j' + 1 ∧ w j' = .other) ∧ (w i = .device ∧ view (r j) = view (r i) ∨ w i = .call ∧ (view (r i)).calls ∧ Given (view (r i)) (view (r j)) ∧ ∃ es, Solo.Step (view (r i)) es (view (r j))) ∨
       w i = .call ∧ Sleeps img y t.x.p.port.wire (r j)) := by
  have big0 : n + n1 + ent u (procs r) i < 2 ^ 64 := by omega
  obtain ⟨R, z, o, l, on_, es, St, wv⟩ := Bg.known Lo (Rn.obeys O big0) (by omega) h
  rw [← Nat.add_assoc] at R
  have fine := Lo.safe _ _ St
  have e1 : ent u (procs r) (i + 1) = ent u (procs r) i := by show _ + entries u (r i).x.p = _; rw [entries_none h.1]; rfl
  have M := Rn i big0
  generalize ew : w i = wi at M
  cases M with
  | other _ _ co => exact absurd h.2 (co h.1)
  | @device v w1 I =>
    have us : Usual (r i) (.irq v) := .inl ⟨v, rfl⟩
    obtain ⟨j, d, k, lj, ed, ld, P, ot, ⟨hj, j'⟩ | ⟨_, a, _⟩⟩ := Bg.returns_ Rn Ki R I e1 w1 o fine.1 us (by omega)
    · obtain ⟨_, a, _⟩ := Bg.resumed R I w1 z fine.1 us P (by omega) hj.1 hj.2
      exact .inr ⟨j, lj, by omega, ot, .inl ⟨hj, j', .inl ⟨rfl, a ⟨v, rfl⟩⟩⟩⟩
    · cases a
  | @op T any oo nx st ip pr w1 L e ex W D =>
    obtain rfl := on_ T L
    obtain ⟨w2, _, lk, _⟩ := Bg.executed R (by omega) pr w1 ex W D
    exact .inl ⟨rfl, ⟨W.prog, w2⟩, e1, fun c => (by rw [Solo.View.calls_next c] at e; cases e), [], by show Solo.Step _ _ (look _ _); rw [lk]; exact .op e ex⟩
  | @call y1 T d pr w1 L cs g ow ey I =>
    obtain rfl := on_ T L
    obtain ⟨low, nr⟩ : ((r i).x.p.ip + 2).toNat < 2 ^ 47 ∧ ((r i).x.p.st.g rax = 1 ∨ (r i).x.p.st.g rax = 7 ∨ (r i).x.p.st.g rax = 8 ∨ (r i).x.p.st.g rax = 10) := by
      rcases fine.2 with ⟨_, _, e, _⟩ | h
      · rw [Solo.View.calls_next cs] at e; cases e
      · exact h.2
    have R1 := runsT_prog R pr g
    have w1' : Who u y1.x.p q := by rw [ey]; exact w1
    have o1 : Only u y1.x.p q := by rw [ey]; exact o
    have low1 : y1.x.p.ip.toNat < 2 ^ 47 := by rw [ey]; exact low
    have us : Usual y1 (.int 128) := .inr ⟨rfl, by rw [ey]; exact nr⟩
    have lk : look (tables y1.x.p) y1.x.p = { view (r i) with ip := (view (r i)).ip + 2 } := by rw [ey]; rfl
    obtain ⟨j, d, k, lj, ed, ld, P, ot, ⟨hj, j'⟩ | ⟨hh, _, g0, wj⟩⟩ := Bg.returns_ Rn Ki R1 I e1 w1' o1 low1 us (by omega)
    · obtain ⟨_, _, a, _⟩ := Bg.resumed R1 I w1' (by rw [ey]; exact z) low1 us P (by omega) hj.1 hj.2
      obtain ⟨es', _, st, _⟩ := a rfl _ cs lk
      refine .inr ⟨j, lj, by omega, ot, .inl ⟨hj, j', .inr ⟨rfl, cs, fun _ g0 => ?_, es', st⟩⟩⟩
      obtain ⟨lt5, rd0, rd1⟩ := Lo.modest _ _ St cs g0
      have cn : count u y1.x.p q = count u (r i).x.p q := by rw [ey]; rfl
      have few := l.2 rd1
      exact Bg.page_given R1 I w1' o1 low1 P (by omega) hj.1 hj.2 (by rw [ey]; exact g0) (by rw [ey]; exact lt5) (by show (look (tables y1.x.p) y1.x.p).rd _ = false; rw [lk, ey]; exact rd0) (by omega)
    · refine .inr ⟨j, lj, by omega, ot, .inr ⟨rfl, hh, es, _, St, ⟨cs, by rw [ey] at g0; exact g0⟩, ?_⟩⟩
      rw [wj, ey, ← wv]; exact ow.wire
  | @wild T pr w1 L no nc _ =>
    obtain rfl := on_ T L
    rcases fine.2 with ⟨oo, nx, e, ex⟩ | h
    · have := ex ⟨false, false, false, false⟩
      rw [no _ oo nx e] at this; cases this
    · exact absurd h.1 nc
/-- **From every moment on the program runs again**, and `user` is entered once at most before; or it sleeps, and the kernel halts -/
theorem Begun.resumes (Bg : Begun cf N img p X u y t0) (Lo : Lone img u t0 q n t) (O : Obeys u q t n1 (r 0)) (Rn : Run u q (n + n1) r w) (Ki : Kindly y (procs r)) (big : n + n1 + ent u (procs r) i + 1 < 2 ^ 64) :
    ∃ j, i ≤ j ∧ ent u (procs r) j ≤ ent u (procs r) i + 1 ∧ (Here u q (r j) ∨ Sleeps img y t.x.p.port.wire (r j)) := by
  have O' := Rn.obeys O (i := i) (by omega)
  have S' : Safe (look (tables t.x.p) t.x.p) := by rw [show look (tables t.x.p) t.x.p = _ from Lo.first]; exact Lo.safe
  cases Bg.state Lo.run Lo.here.1 Lo.here.2 Lo.shut S' O' (by omega) with
  | runs a b => exact ⟨i, Nat.le_refl _, Nat.le_succ _, .inl ⟨a, b⟩⟩
  | @waits es v1 y1 z1 e n1' n2 k s R1 I w1 cl low us Q en St h' c d so =>
    have R := O'.runs Bg Lo.run (by omega)
    rw [← Nat.add_assoc] at R
    have sp : Spares u y1.x.p e q := .inr ⟨low, us.imp id fun ⟨a, b⟩ => ⟨a, by rcases b with b | b | b | b <;> rw [b] <;> decide⟩⟩
    obtain ⟨j, d, k, l, h, ed, ld, P, _⟩ := Bg.reach Rn Ki R (by omega)
    have Q2 := Q.trans (P.imp (P' := Idle u (· = q)) fun _ _ h => h.elim)
    refine ⟨j, l, by omega, ?_⟩
    rcases h with h | h | h
    · exact .inl ⟨h, (Bg.only_after R1 I us (so Lo.only).2 Q2 (by omega) h).2⟩
    · exact absurd h (Bg.open_ R1 I ⟨w1.1, w1.2.1⟩ sp (Bg.elsewhere_ R1 I ⟨w1.1, w1.2.1⟩ sp Q2 (by omega)) (by omega))
    · obtain ⟨rfl, g0, wj⟩ := Bg.halts_ R1 I (so Lo.only).2 us Q2 (by omega) h
      rcases h' with ⟨⟨v, e⟩, _⟩ | ⟨_, cs, lk⟩
      · cases e
      · rw [show look (tables t.x.p) t.x.p = _ from Lo.first] at St
        exact .inr ⟨h, es, s, St, ⟨cs, by rw [← g0]; exact (congrArg (fun s : Solo.View => s.st.g 0) lk).symm⟩, by rw [wj, c, (so Lo.only).1]⟩
/-! ## Part 4. Any number of steps, and of calls -/
omit [End] in
theorem devs_add {w : Nat → What} {a : Nat} (x : Nat) : ∀ y, (∀ m, a + x ≤ m → m < a + (x + y) → w m ≠ .device) → devs w a (x + y) = devs w a x
  | 0, _ => rfl
  | y + 1, h => by
    show devs w a (x + y) + (if w (a + (x + y)) = .device then 1 else 0) = _
    rw [if_neg (h _ (by omega) (by omega)), Nat.add_zero]
    exact devs_add x y fun m a b => h m a (by omega)
/-- the interrupts that are still to come before the next step of the kind `A` -/
theorem Begun.skips (Bg : Begun cf N img p X u y t0) (Lo : Lone img u t0 q n t) (O : Obeys u q t n1 (r 0)) (Rn : Run u q (n + n1) r w) (Ki : Kindly y (procs r)) {A : What → Prop} (A1 : ¬ A .device) (A2 : ¬ A .other) {K : Nat} (Sl : AtMost A K w) (a : Nat) : ∀ (f : Nat) {x : Nat}, (∀ m, a ≤ m → m < a + x → ¬ A (w m)) → K - devs w a x ≤ f → Here u q (r (a + x)) →
    n + n1 + ent u (procs r) (a + x) + f + 1 < 2 ^ 64 → ∃ x', x ≤ x' ∧ (∀ m, a ≤ m → m < a + x' → ¬ A (w m)) ∧ Here u q (r (a + x')) ∧ view (r (a + x')) = view (r (a + x)) ∧ w (a + x') ≠ .device ∧ ent u (procs r) (a + x') + (K - devs w a x') ≤ ent u (procs r) (a + x) + (K - devs w a x) := by
  intro f
  induction f with
  | zero | succ f ih =>
    intro x nc le h big
    by_cases wi : w (a + x) = .device
    · have d1 : devs w a (x + 1) = devs w a x + 1 := by show _ + (if _ then 1 else 0) = _; rw [if_pos wi]
      have dK := Sl a (x + 1) fun m l1 l2 => by
        by_cases e : m = a + x
        · subst e; rw [wi]; exact A1
        · exact nc m l1 (by omega)
      rcases Bg.round Lo O Rn Ki (by omega) h with ⟨z, _⟩ | ⟨j, lj, ej, ot, ⟨hj, _, ⟨_, ev⟩ | ⟨z, _⟩⟩ | ⟨z, _⟩⟩
      · rw [wi] at z; cases z
      · obtain ⟨x2, rfl⟩ : ∃ x2, j = a + (x + 1 + x2) := ⟨j - a - x - 1, by omega⟩
        have d2 : devs w a (x + 1 + x2) = devs w a x + 1 := (devs_add (x + 1) x2 fun m l1 l2 => by rw [ot m (by omega) l2]; nofun).trans d1
        first
          | omega
          | (obtain ⟨x', b1, b2, b3, b4, b5, b6⟩ := ih (x := x + 1 + x2) (fun m l1 l2 => by
                by_cases e : m = a + x
                · subst e; rw [wi]; exact A1
                · by_cases e2 : m < a + x
                  · exact nc m l1 e2
                  · rw [ot m (by omega) l2]; exact A2) (by omega) hj (by omega)
             exact ⟨x', by omega, b2, b3, b4.trans ev, b5, by omega⟩)
      · rw [wi] at z; cases z
      · rw [wi] at z; cases z
    · exact ⟨x, Nat.le_refl _, nc, h, rfl, wi, Nat.le_refl _⟩
/-- **A program gets on, on every run**, if devices interrupt it at most `D` times in a row before its next instruction, and the port does its part: if it takes at most `M` steps on the machine of `Solo.lean` until `P` holds, whatever happens, then on the kernel there is such a moment, before `user` has been entered more than `M (D + 1)` times; or before that it has gone to sleep, and the kernel halts -/
theorem Begun.in_time_ (Bg : Begun cf N img p X u y t0) (Lo : Lone img u t0 q n t) (O : Obeys u q t n1 (r 0)) (Rn : Run u q (n + n1) r w) (Ki : Kindly y (procs r)) {D : Nat} (Sd : Steady D w) {P : Solo.View → Prop} {M : Nat} {s : Solo.View} (So : Soon P M s) :
    ∀ {i}, Here u q (r i) → view (r i) = s → n + n1 + ent u (procs r) i + M * (D + 1) + 2 < 2 ^ 64 → ∃ j, i ≤ j ∧ ent u (procs r) j ≤ ent u (procs r) i + M * (D + 1) ∧ (Here u q (r j) ∧ P (view (r j)) ∨ Sleeps img y t.x.p.port.wire (r j)) := by
  induction So with
  | here p => intro i h e _; subst e; exact ⟨i, Nat.le_refl _, by omega, .inl ⟨h, p⟩⟩
  | @step M s _ ih =>
    intro i h e big
    subst e
    have cD : (M + 1) * (D + 1) = M * (D + 1) + (D + 1) := Nat.succ_mul _ _
    have d0 : devs w i 0 = 0 := rfl
    obtain ⟨x', _, _, h', ev, nd, le⟩ := Bg.skips Lo O Rn Ki (A := fun k => k = .op ∨ k = .call) (by simp) (by simp) Sd i D (x := 0) (fun m l1 l2 => absurd l2 (by omega)) (Nat.sub_le _ _) h (show n + n1 + ent u (procs r) i + D + 1 < _ by omega)
    rw [d0, Nat.add_zero] at le
    rw [Nat.add_zero] at ev
    rcases Bg.round Lo O Rn Ki (by omega) h' with ⟨_, h1, e1, nc, es, st⟩ | ⟨j, lj, ej, _, ⟨hj, _, ⟨d, _⟩ | ⟨_, _, gv, es, st⟩⟩ | ⟨_, z⟩⟩
    · rw [ev] at st nc
      obtain ⟨j, a, d, b⟩ := ih es _ st (fun c => absurd c nc) h1 rfl (by omega)
      exact ⟨j, by omega, by omega, b⟩
    · exact absurd d nd
    · rw [ev] at st gv
      obtain ⟨j2, a, d, b⟩ := ih es _ st gv hj rfl (by omega)
      exact ⟨j2, by omega, by omega, b⟩
    · exact ⟨j, by omega, by omega, .inr z⟩
/-- **... from any moment on**, also from one at which the kernel is at work, if it is known from every view how many steps it takes at most -/
theorem Begun.in_time (Bg : Begun cf N img p X u y t0) (Lo : Lone img u t0 q n t) (O : Obeys u q t n1 (r 0)) (Rn : Run u q (n + n1) r w) (Ki : Kindly y (procs r)) {D : Nat} (Sd : Steady D w) {P : Solo.View → Prop} {M : Nat} (So : ∀ {es s}, Solo.Steps (Solo.first img) es s → Soon P M s) (big : n + n1 + M * (D + 1) + 3 < 2 ^ 64) :
    ∃ j, ent u (procs r) j ≤ M * (D + 1) + 1 ∧ (Here u q (r j) ∧ P (view (r j)) ∨ Sleeps img y t.x.p.port.wire (r j)) := by
  have z0 : ent u (procs r) 0 = 0 := rfl
  obtain ⟨j, _, le, h | h⟩ := Bg.resumes Lo O Rn Ki (i := 0) (by omega)
  · obtain ⟨_, _, _, _, _, es, St, _⟩ := Bg.known Lo (Rn.obeys O (i := j) (by omega)) (by omega) h
    obtain ⟨j2, _, d, b⟩ := Bg.in_time_ Lo O Rn Ki Sd (So St) h rfl (by omega)
    exact ⟨j2, by omega, b⟩
  · exact ⟨j, by omega, .inr h⟩
/-- **With a slow timer the number of instructions doesn't matter**, only that of the calls: if the program makes at most `c` calls until `P` holds, whatever happens, and devices interrupt it at most `K` times between two calls, then `user` is entered at most `K + c (K + 1)` times before, or before it has gone to sleep and the kernel halts.  (It isn't assumed that it gets on in each turn) -/
theorem Begun.in_calls_ (Bg : Begun cf N img p X u y t0) (Lo : Lone img u t0 q n t) (O : Obeys u q t n1 (r 0)) (Rn : Run u q (n + n1) r w) (Ki : Kindly y (procs r)) {K : Nat} (Sl : Slow K w) {P : Solo.View → Prop} {c : Nat} {s : Solo.View} (Du : Due P c s) :
    ∀ {a x}, (∀ m, a ≤ m → m < a + x → w m ≠ .call) → Here u q (r (a + x)) → view (r (a + x)) = s → n + n1 + ent u (procs r) (a + x) + (K - devs w a x) + c * (K + 1) + K + 2 < 2 ^ 64 →
      ∃ j, a + x ≤ j ∧ ent u (procs r) j ≤ ent u (procs r) (a + x) + (K - devs w a x) + c * (K + 1) ∧ (Here u q (r j) ∧ P (view (r j)) ∨ Sleeps img y t.x.p.port.wire (r j)) := by
  induction Du with
  | here p => intro a x _ h e _; subst e; exact ⟨_, Nat.le_refl _, by omega, .inl ⟨h, p⟩⟩
  | @op c s nc _ ih =>
    intro a x nn h e big
    subst e
    obtain ⟨x', l, n', h', ev, nd, le⟩ := Bg.skips Lo O Rn Ki (A := (· = .call)) (by simp) (by simp) Sl a K nn (Nat.sub_le _ _) h (by omega)
    have nc : ¬ (view (r (a + x'))).calls := by rw [ev]; exact nc
    rcases Bg.round Lo O Rn Ki (by omega) h' with ⟨wo, h1, e1, _, es, st⟩ | ⟨j, lj, ej, _, ⟨_, _, ⟨d, _⟩ | ⟨_, cs, _⟩⟩ | ⟨_, z⟩⟩
    · have d1 : devs w a (x' + 1) = devs w a x' := devs_add x' 1 fun m l1 l2 => by
        obtain rfl : m = a + x' := by omega
        exact nd
      rw [ev] at st
      obtain ⟨j, b1, b4, b2⟩ := ih es _ st (a := a) (x := x' + 1) (fun m l1 l2 => by
        by_cases e : m = a + x'
        · subst e; rw [wo]; nofun
        · exact n' m l1 (by omega)) h1 rfl (by rw [show a + (x' + 1) = a + x' + 1 from rfl, e1, d1]; omega)
      rw [show a + (x' + 1) = a + x' + 1 from rfl, e1, d1] at b4
      exact ⟨j, by omega, by omega, b2⟩
    · exact absurd d nd
    · exact absurd cs nc
    · -- it can't have slept without a call
      have := Rn (a + x') (by omega)
      rename_i wc
      rw [wc] at this
      cases this with
      | call pr w1 L cs =>
        obtain ⟨_, _, _, _, on_, _⟩ := Bg.known Lo (Rn.obeys O (i := a + x') (by omega)) (by omega) h'
        obtain rfl := on_ _ L
        exact absurd cs nc
  | @call c s cs _ ih =>
    intro a x nn h e big
    subst e
    have cK : (c + 1) * (K + 1) = c * (K + 1) + (K + 1) := Nat.succ_mul _ _
    obtain ⟨x', l, n', h', ev, nd, le⟩ := Bg.skips Lo O Rn Ki (A := (· = .call)) (by simp) (by simp) Sl a K nn (Nat.sub_le _ _) h (by omega)
    have cs : (view (r (a + x'))).calls := by rw [ev]; exact cs
    rcases Bg.round Lo O Rn Ki (by omega) h' with ⟨_, _, _, nc, _⟩ | ⟨j, lj, ej, ot, ⟨hj, _, ⟨d, _⟩ | ⟨_, _, gv, es, st⟩⟩ | ⟨_, z⟩⟩
    · exact absurd cs nc
    · exact absurd d nd
    · obtain ⟨x2, rfl⟩ : ∃ x2, j = a + x' + 1 + x2 := ⟨j - (a + x' + 1), by omega⟩
      have d0 : devs w (a + x' + 1) x2 = 0 := by
        have := devs_add (w := w) (a := a + x' + 1) 0 x2 fun m l1 l2 => by rw [ot m (by omega) (by omega)]; nofun
        rwa [Nat.zero_add] at this
      rw [ev] at st gv
      obtain ⟨j, b1, b4, b2⟩ := ih es _ st gv (a := a + x' + 1) (x := x2) (fun m l1 l2 => by rw [ot m (by omega) l2]; nofun) hj rfl (by omega)
      exact ⟨j, by omega, by omega, b2⟩
    · exact ⟨j, by omega, by omega, .inr z⟩
/-- ... from any moment at which it runs -/
theorem Begun.in_calls (Bg : Begun cf N img p X u y t0) (Lo : Lone img u t0 q n t) (O : Obeys u q t n1 (r 0)) (Rn : Run u q (n + n1) r w) (Ki : Kindly y (procs r)) {K : Nat} (Sl : Slow K w) {P : Solo.View → Prop} {c : Nat} (h : Here u q (r 0)) (Du : Due P c (view (r 0))) (big : n + n1 + c * (K + 1) + 2 * K + 2 < 2 ^ 64) :
    ∃ j, ent u (procs r) j ≤ K + c * (K + 1) ∧ (Here u q (r j) ∧ P (view (r j)) ∨ Sleeps img y t.x.p.port.wire (r j)) := by
  have z0 : ent u (procs r) (0 + 0) = 0 := rfl
  have d0 : devs w 0 0 = 0 := rfl
  obtain ⟨j, _, c, a⟩ := Bg.in_calls_ Lo O Rn Ki Sl Du (a := 0) (x := 0) (fun m l1 l2 => absurd l2 (by omega)) h rfl (by omega)
  exact ⟨j, by omega, a⟩
end
end KernelRuns
