-- SPDX-License-Identifier: LicenseRef-INRIA-CompCert
/-
  A message does arrive, on the machine that executes the bytes in its memory, with a processor that remembers translations.

  An example for `Notices`, `Serves` and `Comes` (Notices.lean, Serves.lean, Comes.lean): all their hypotheses are met on one run of the kernel, from the first instruction of compiled code on.
  The first program starts another one.  That one asks for a page of memory, and opens a window for one word in it.  The first one sends it the first word of its image.  The other one runs, and the processor finds the word there.  Programs may put anything into their registers, so there is a run on which they do just that.
  `message_there` in Served.lean is the same example in Trap.lean; here each of its steps is a path of the machine on bytes.

    Part 1  what the bytes show of a state of Trap.lean, and what a program does alone     Part 2  the timer, until it is a given process's turn; a system call
    Part 3  the first program     Part 4  the example (`Begun.message_`, `Begun.word_arrives`)

  Main theorem: `Begun.word_arrives`, for compiled kernels.  For the running kernel in the finished file see `KernelComes.lean` (`kernel_word`).
  This file depends on code under INRIA's non-commercial license (see ../README.md).
-/
import Comes
open Evaluate MIR.Cl MIR.Cl.KernelMain MIR.Calls.Paging MIR.Calls.Paging.Process
open CompCert4Lean CompCert4Lean.Common CompCert4Lean.Common.AST CompCert4Lean.Common.Events CompCert4Lean.Common.Memory CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Lib.Integers
open Machine Lower PlainCalls PlainWorld OutsideNums
open Trap.Entry (Cpu Event)
open Trap.Entry.UserCode (ULay Round Hist Called CStep Phase AlongN Idles entry)
open Trap.Entry.Port (PLay Call onWire Uart)
open Trap.Entry.Tlb (Uses finds)
open OneCpu (Proc XCode Go Act)
open TlbBytes (TFull TStep TLeads Held Current now root)
set_option maxRecDepth 100000
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace KernelRuns

/-! ## Part 1. What the bytes show -/
/-- the process `q` is awake -/
def Up (u : ULay) (b : Proc) (q : Nat) : Prop := Trap.Fit (kword u b (131125 + q))
/-- `Shown`, and all words of the kernel's structure -/
structure Seen (X : X86.PMem) (img : Nat → Nat) (u : ULay) (b : Proc) (m : Trap.Mach) : Prop where
  shown : Shown u b m
  words : ∀ i, i < 131479 → kword u b i = num m.h (0 + i)
  reached : Trap.Reached 0 X (Trap.image 0 img) m
  runs : m.c ≠ 0
/-- **For every process**: it stays, awake if it was, with its memory, its window, who may use it, its count and what pages cost it.  (Not: with its registers) -/
def Same (u : ULay) (b b' : Proc) : Prop := ∀ x, Present u b x → Present u b' x ∧ (Up u b x → Up u b' x) ∧ (∀ va a, sight u b' x va a = sight u b x va a) ∧ winAt u b' x = winAt u b x ∧ winLen u b' x = winLen u b x ∧
  count u b' x = count u b x ∧ (∀ va, va < 2 ^ 47 → lacks u b' x va = lacks u b x va) ∧ allowed u b' x = allowed u b x
theorem Same.trans {u : ULay} {b b1 b2 : Proc} (a : Same u b b1) (c : Same u b1 b2) : Same u b b2 := fun x l => by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := a x l
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := c x a1
  exact ⟨b1, b2 ∘ a2, fun va c => (b3 va c).trans (a3 va c), b4.trans a4, b5.trans a5, b6.trans a6, fun va h => (b7 va h).trans (a7 va h), b8.trans a8⟩
section
variable {cf : Config.CompilerConfig} {N : Nat} {img : Nat → Nat} {p : X86.Asm.program} {X : X86.PMem} {u : ULay} {y : PLay} {t0 t t1 t' : TFull} {n n' k' : Nat} {e : Event} {b b' : Proc} {m m' : Trap.Mach}
theorem Seen.up (S : Seen X img u b m) {q : Nat} (h : q < 16) : Up u b q ↔ Trap.awake 0 m q := by
  unfold Up Trap.awake; rw [S.words _ (by omega), show 0 + (131125 + q) = 0 + 131125 + q by omega]
theorem Seen.same (S : Seen X img u b m) (S' : Seen X img u b' m') (F : Trap.Frozen 0 m m') : Same u b b' := fun x pr => by
  have l := (S.shown.there x).1 pr
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := F x l
  have h := l.1
  exact ⟨(S'.shown.there x).2 a1, fun w => (S'.up h).2 (a2 ((S.up h).1 w)), fun va a => (S'.shown.sees_ a1 va a).trans ((a3 va a).trans (S.shown.sees_ l va a).symm), (S'.shown.at_ h).trans (a4.trans (S.shown.at_ h).symm),
    (S'.shown.len h).trans (a5.trans (S.shown.len h).symm), (S'.shown.num_ h).trans (a6.trans (S.shown.num_ h).symm), fun va hv => (S'.shown.cost_ a1 hv).trans ((a7 va).trans (S.shown.cost_ l hv).symm), (S'.shown.may_ h).trans (a8.trans (S.shown.may_ h).symm)⟩
theorem Mirror.seen {f : Word} {c : Cpu} (M : Mirror X u b f c) (F : Trap.Entry.Fine 0 X (Trap.image 0 img) c m) (h : b.prog = some f) : Seen X img u b m :=
  ⟨M.shown F h, fun i hi => (M.word hi).trans (by rw [F.shows.h]), F.reached, F.user.1 M.user⟩
theorem means_quiet : Means u Quiet (fun _ _ => False) := fun _ _ _ _ h => h
variable [End]
theorem Begun.seen (Bg : Begun cf N img p X u y t0) (R : RunsT u t0 n t) (big : n < 2 ^ 64) (h : t.x.p.prog.isSome) : ∃ m, Seen X img u t.x.p m := by
  obtain ⟨f, ef⟩ := Option.isSome_iff_exists.1 h
  obtain ⟨⟨m1, l, o, s0, c, w, s0', c', Hs, P, M, M', _⟩, _, _⟩ := Bg.later means_quiet R .nil big ef ef
  obtain ⟨_, m, F, _⟩ := OneCpu.user_known Hs M.user
  exact ⟨m, M.seen F ef⟩
/-- **An interrupt, and the next program**, if none does anything in between: `trap` has run once -/
theorem Begun.quiet_ (Bg : Begun cf N img p X u y t0) (R : RunsT u t0 n t) (I : Interrupted u t e t1) (Q : Passes u Quiet t1 n' k' t') (big : n + n' < 2 ^ 64) (h' : t'.x.p.prog.isSome) :
    ∃ m o1 r' m', Seen X img u t.x.p m ∧ Trap.Talks 0 m.h e.why m.r o1 r' ∧ Trap.Step 0 { m with r := r' } (.trap e.why) m' ∧ Seen X img u t'.x.p m' ∧ t'.x.p.ip.toNat < 2 ^ 47 := by
  obtain ⟨f, ef⟩ := Option.isSome_iff_exists.1 I.prog
  obtain ⟨f', ef'⟩ := Option.isSome_iff_exists.1 h'
  obtain ⟨⟨m1, l, o, s0, c, c1, w, s0', c', Hs, i, P, M, M', _⟩, _, _⟩ := Bg.between means_quiet R I Q big ef ef'
  obtain ⟨_, m, F, _⟩ := OneCpu.user_known Hs M.user
  obtain ⟨o1, r', m', T, st, F', low⟩ := Trap.Entry.UserCode.user_quiet Hs F i P M'.user
  have S' := M'.seen F' ef'
  exact ⟨m, o1, r', m', M.seen F ef, T, st, S', by rw [← S'.shown.cpu (i := 16) (by decide)] at low; exact low⟩
omit [End] in
/-- **A program puts numbers into its registers**: that is a step -/
theorem computes (h : t.x.p.prog.isSome) (g : Reg → Word) (ip : Word) : ∃ t1, TStep t (some t1) ∧ t1.x.p = { t.x.p with st := { t.x.p.st with g := g }, ip := ip, prog := some 514 } := by
  obtain ⟨f, ef⟩ := Option.isSome_iff_exists.1 h
  exact ⟨_, .step (.mk (d := t.x.p.port) (Trap.Entry.Port.Own.refl _) (.comp (x := t.x.uart t.x.p.port) (g := g) (ip := ip) (f' := 514) ef (by decide))), rfl⟩

/-! ## Part 2. Until it is a given process's turn; and a system call -/
/-- **One interrupt by the timer**: the next program runs, nothing changes for anybody, and whoever is awake and didn't run is nearer to its turn -/
theorem Begun.beat (Bg : Begun cf N img p X u y t0) (R : RunsT u t0 n t) (h : t.x.p.prog.isSome) (low : t.x.p.ip.toNat < 2 ^ 47) (big : n + 1 < 2 ^ 64) :
    ∃ n' t', RunsT u t0 (n + n') t' ∧ n' ≤ 1 ∧ t'.x.p.prog.isSome ∧ t'.x.p.ip.toNat < 2 ^ 47 ∧ Same u t.x.p t'.x.p ∧ ∀ x, Present u t.x.p x → Up u t.x.p x → ¬ Who u t.x.p x → Trap.dist (kword u t'.x.p 131124) x < Trap.dist (kword u t.x.p 131124) x := by
  obtain ⟨m, S⟩ := Bg.seen R (by omega) h
  obtain ⟨q, r⟩ := Trap.some_runs S.reached S.runs
  have w := (S.shown.runs q).2 r
  obtain ⟨t1, I⟩ := Bg.device R (by omega) h (.inl rfl)
  obtain ⟨n', k', t', Q, le, h'⟩ := Bg.answered_ R I (q := q) ⟨w.1, w.2.1⟩ (.inr ⟨low, .inl ⟨32, rfl⟩⟩) big
  obtain ⟨m, o1, r', m', S, T, st, S', low'⟩ := Bg.quiet_ R I Q (by omega) h'
  obtain rfl := T.same fun a => absurd a.1 (by decide)
  have st : Trap.Step 0 m (.trap 1) m' := st
  have lm : m.r 16 < 2 ^ 47 := by rw [← S.shown.cpu (by decide)]; exact low
  have F := Trap.frozen_timer S.reached lm st
  refine ⟨n', t', Q.runs (runsT_prog R I.prog I.1), le, h', low', S.same S' F, fun x pr up nw => ?_⟩
  have l := (S.shown.there x).1 pr
  have := Trap.Entry.UserCode.closer S.reached l ((F x l).2.1 ((S.up l.1).1 up)) (fun r => nw ((S.shown.runs x).2 r)) st
  rw [S.words _ (by decide), S'.words _ (by decide)]; exact this
/-- **Whoever is awake gets its turn**, on a path on which the timer interrupts all others at once, and nothing changes for anybody -/
theorem Begun.gets_turn (Bg : Begun cf N img p X u y t0) {x : Nat} : ∀ (d : Nat) {n t}, RunsT u t0 n t → t.x.p.prog.isSome → t.x.p.ip.toNat < 2 ^ 47 → n + d < 2 ^ 64 → Present u t.x.p x → Up u t.x.p x → Trap.dist (kword u t.x.p 131124) x ≤ d →
    ∃ n' t', RunsT u t0 (n + n') t' ∧ n' ≤ d ∧ t'.x.p.prog.isSome ∧ Who u t'.x.p x ∧ Same u t.x.p t'.x.p := by
  intro d
  induction d with
  | zero =>
    intro n t R h low big pr up le
    by_cases w : Who u t.x.p x
    · exact ⟨0, t, R, Nat.le_refl _, h, w, fun x pr => ⟨pr, id, fun _ _ => rfl, rfl, rfl, rfl, fun _ _ => rfl, rfl⟩⟩
    · -- it is its turn, so it runs
      obtain ⟨m, S⟩ := Bg.seen R (by omega) h
      have l := (S.shown.there x).1 pr
      rw [S.words _ (by decide)] at le
      exact absurd ((S.shown.runs x).2 ⟨l, Trap.Entry.UserCode.runs_cur S.reached S.runs l (Nat.le_zero.1 le)⟩) w
  | succ d ih =>
    intro n t R h low big pr up le
    by_cases w : Who u t.x.p x
    · exact ⟨0, t, R, Nat.zero_le _, h, w, fun x pr => ⟨pr, id, fun _ _ => rfl, rfl, rfl, rfl, fun _ _ => rfl, rfl⟩⟩
    · obtain ⟨n1, t1, R1, l1, h1, low1, F1, c⟩ := Bg.beat R h low (by omega)
      have := c x pr up w
      obtain ⟨n2, t2, R2, l2, h2, w2, F2⟩ := ih R1 h1 low1 (by omega) (F1 x pr).1 ((F1 x pr).2.1 up) (by omega)
      exact ⟨n1 + n2, t2, by rw [← Nat.add_assoc]; exact R2, by omega, h2, w2, F1.trans F2⟩
/-- the registers for a call: rax, rdi, rsi and rdx -/
def regs (a b c d : Nat) : Reg → Word := fun r => W (Trap.regs4 a b c d r.val)
omit [End] in
theorem cpu_regs {a b c d : Nat} (h : a < 2 ^ 64 ∧ b < 2 ^ 64 ∧ c < 2 ^ 64 ∧ d < 2 ^ 64) {b1 b2 : Proc} (e : b2 = { b1 with st := { b1.st with g := regs a b c d }, ip := 0, prog := some 514 }) {i : Nat} (hi : i < 16) : cpuReg b2 i = Trap.regs4 a b c d i := by
  subst e
  unfold cpuReg; rw [dif_pos hi]
  refine OneCpu.W_nat ?_
  show Trap.regs4 a b c d i < _
  unfold Trap.regs4
  repeat' split
  all_goals omega
/-- **The program `x` puts numbers into its registers and calls the kernel**, but not for its end, or to read a character: `trap` runs once, in the state `m`, with these registers, and the next program finds what it leaves, `m'` -/
theorem Begun.calls_with (Bg : Begun cf N img p X u y t0) (R : RunsT u t0 n t) (h : t.x.p.prog.isSome) {x : Nat} (w : Who u t.x.p x) (a b c d : Nat) (hr : a < 2 ^ 64 ∧ b < 2 ^ 64 ∧ c < 2 ^ 64 ∧ d < 2 ^ 64) (n6 : a ≠ 6) (n8 : a ≠ 8) (big : n + 1 < 2 ^ 64) :
    ∃ n' t' m m', RunsT u t0 (n + n') t' ∧ n' ≤ 1 ∧ t'.x.p.prog.isSome ∧ t'.x.p.ip.toNat < 2 ^ 47 ∧ Seen X img u { t.x.p with st := { t.x.p.st with g := regs a b c d }, ip := 0, prog := some 514 } m ∧ Trap.Running 0 m x ∧ m.r 16 < 2 ^ 47 ∧ (∀ i, i < 16 → m.r i = Trap.regs4 a b c d i) ∧
      Trap.Step 0 m (.trap 0) m' ∧ Seen X img u t'.x.p m' ∧ (∀ y, live 0 m.h y → live 0 m'.h y ∧ (a ≠ 10 → Trap.awake 0 m y → Trap.awake 0 m' y) ∧ (∀ va v, Trap.sees 0 m y va .exec = some v → Trap.sees 0 m' y va .exec = some v) ∧ (a ≠ 14 → Trap.keeper 0 m'.h y = Trap.keeper 0 m.h y)) := by
  obtain ⟨t1, g, e1⟩ := computes h (regs a b c d) 0
  have R1 := runsT_prog R h g
  have h1 : t1.x.p.prog.isSome := by rw [e1]; rfl
  have w1 : Who u t1.x.p x := by rw [e1]; exact w
  have low : t1.x.p.ip.toNat < 2 ^ 47 := by rw [e1]; show (0 : Word).toNat < _; decide
  have g0 : (t1.x.p.st.g rax).toNat = a := cpu_regs hr e1 (i := 0) (by decide)
  obtain ⟨t2, I⟩ := Bg.interrupts (e := .int 128) R1 (by omega) h1 (show 128 < 256 by decide) nofun
  obtain ⟨n', k', t', Q, le, h'⟩ := Bg.answered_ R1 I (q := x) ⟨w1.1, w1.2.1⟩ (.inr ⟨low, .inr ⟨rfl, fun e => n6 (by rw [e] at g0; exact g0.symm)⟩⟩) big
  obtain ⟨m, o1, r', m', S, T, st, S', low'⟩ := Bg.quiet_ R1 I Q (by omega) h'
  have rg : ∀ i, i < 16 → m.r i = Trap.regs4 a b c d i := fun i hi => (S.shown.cpu (by omega)).symm.trans (cpu_regs hr e1 hi)
  obtain rfl := T.same fun k => n8 ((rg 0 (by decide)).symm.trans k.2.1)
  have st : Trap.Step 0 m (.trap 0) m' := st
  have lm : m.r 16 < 2 ^ 47 := by rw [← S.shown.cpu (by decide)]; exact low
  have nq : ∀ y, ¬ Trap.Quits 0 y m (.trap 0) := fun y ⟨_, w, e, E⟩ => Trap.goes_on lm (show m.r 0 ≠ 6 by rw [rg 0 (by decide)]; exact n6) ((show w = 0 by injection e with e; exact e.symm) ▸ E)
  rw [e1] at S
  refine ⟨n', t', m, m', Q.runs (runsT_prog R1 I.prog I.1), le, h', low', S, (S.shown.runs x).1 (e1 ▸ w1), lm, rg, st, S', fun y l => ⟨(Trap.ends_itself S.reached l st (nq y)).1, fun n10 w => ?_, fun va v s => (Trap.text_stays S.reached (.cons st (nq y) .nil) l s).2.2, fun n14 => (Trap.keeper_step S.reached l st (nq y)).2 fun _ h => n14 ((rg 0 (by decide)).symm.trans h.2.2.1)⟩⟩
  exact Trap.sleeps_itself S.reached l w st (nq y) fun h => n10 ((rg 0 (by decide)).symm.trans h.2.2.1)
omit [End] in
/-- putting numbers into registers changes nothing else -/
theorem same_regs {g : Reg → Word} {ip : Word} {f : Option Word} : Same u b { b with st := { b.st with g := g }, ip := ip, prog := f } := fun x pr => ⟨pr, id, fun _ _ => rfl, rfl, rfl, rfl, fun _ _ => rfl, rfl⟩
omit [End] in
theorem Same.regs {b1 : Proc} (F : Same u b b1) (g : Reg → Word) (ip : Word) (f : Option Word) : Same u b { b1 with st := { b1.st with g := g }, ip := ip, prog := f } := F.trans same_regs

/-! ## Part 3. The first program -/
/-- **The first program runs**: it is awake, it finds the first word of its image, and there is a number for another process -/
theorem Begun.first_ (Bg : Begun cf N img p X u y t0) : ∃ n t q, RunsT u t0 n t ∧ n ≤ 1 ∧ t.x.p.prog.isSome ∧ Who u t.x.p q ∧ Up u t.x.p q ∧ sight u t.x.p q 4194304 .exec = some (img 0) ∧ ∀ q', Present u t.x.p q' → q' = q := by
  obtain ⟨n', k', t, P, le, h⟩ := Bg.starts_
  have R : RunsT u t0 n' t := by have := P.runs .nil; rwa [Nat.zero_add] at this
  obtain ⟨f, ef⟩ := Option.isSome_iff_exists.1 h
  obtain ⟨Ck, hi, B, Rm, F, Fi, s, H, n0⟩ := Bg
  obtain ⟨m1, l, o, tr, b1, n1, s0, c, K, a, g, S, I, we⟩ := running_inside Ck hi B (tlb_runs Ck hi B Rm F Fi s H n0 R (by omega)).1 (by omega) h
  have M := Inside.mirror I ef
  have lz : l = [] := List.length_eq_zero_iff.1 (by have := K.count; omega)
  subst lz
  obtain ⟨hp, Bo⟩ := hist_begins I.hist
  cases I.hist.leads with
  | step m' => rw [M.user] at m'; cases m'
  | here Q =>
    obtain ⟨_, _, _, O, m, acts, F1, L, U⟩ := Q
    generalize Trap.Entry.UserCode.handed 0 X s0.h (s0.g 4) = m2 at O L
    generalize el : ([] : List Round) = lr at O
    cases O with
    | snoc => exact absurd (congrArg List.length el) (by rw [List.length_append]; exact nofun)
    | nil =>
      obtain ⟨R1, q, r, _, _, V⟩ := Trap.boot_runs Bo hp
      have only : ∀ q', live 0 m1.h q' → q' = q := fun q' l => by
        obtain ⟨S, K, i, _, _, Y, _, _, _, _, ⟨_, _, _, st, _⟩, _⟩ := Bo.booted hp
        have e : ∀ q, live 0 m1.h q → q = i := fun q l => ((st q).1 (Y.live.1 l)).resolve_left fun l => l.2 rfl
        rw [e q' l, e q r.1]
      have y : Trap.sees 0 m1 q 4194304 .exec = some (img 0) := (V img (Trap.image_only hi).1 4194304 .exec).trans (if_pos ⟨by decide, by decide, nofun⟩)
      obtain ⟨k1, k2, k3, k4⟩ := Trap.Entry.UserCode.alone_keeps R1 L U r.1 y
      have Se := M.seen F1 ef
      have r' : Trap.Running 0 m q := ⟨k2, (Trap.Entry.UserCode.life_c L U).trans (r.2.trans k3.symm)⟩
      refine ⟨n', t, q, R, le, h, (Se.shown.runs q).2 r', (Se.up k2.1).2 (Trap.runs_awake Se.reached r'), (Se.shown.sees_ k2 _ _).trans k4, fun q' pr => ?_⟩
      exact Classical.byContradiction fun ne => k1 q' (fun l => ne (only q' l)) ((Se.shown.there q').1 pr)

/-! ## Part 4. The example -/
omit [End] in
theorem dist_lt (c x : Nat) : Trap.dist c x ≤ 15 := by unfold Trap.dist; omega
/-- **A state with all the hypotheses of `Serves.mail_comes`**: the program `q` runs and is about to send one word, the first one of the image, to the process `c`, which has opened a window for it -/
theorem Begun.message_ (Bg : Begun cf N img p X u y t0) : ∃ n t q c, RunsT u t0 n t ∧ n ≤ 60 ∧ t.x.p.prog.isSome ∧ Who u t.x.p q ∧ t.x.p.ip.toNat < 2 ^ 47 ∧ (t.x.p.st.g rax).toNat = 3 ∧ (t.x.p.st.g rdi).toNat = c ∧ (t.x.p.st.g rsi).toNat = 4194304 ∧ (t.x.p.st.g rdx).toNat = 1 ∧
    c ≠ q ∧ Present u t.x.p c ∧ allowed u t.x.p c = 16 ∧ winAt u t.x.p c = 4096 ∧ winLen u t.x.p c = 1 ∧ sight u t.x.p q 4194304 = some (img 0) ∧ sight u t.x.p c 4096 = some 0 ∧ sight u t.x.p c 4096 .write ≠ none := by
  obtain ⟨n0, ta, q, R0, l0, h0, w0, up0, y0, only⟩ := Bg.first_
  -- the first program starts another one, with the page of its image
  obtain ⟨n1, tb, m1, m2, R1, l1, h1, low1, S1, r1, lw1, g1, st1, S2, k1⟩ := Bg.calls_with R0 h0 w0 0 0 4194304 0 (by decide) (by decide) (by decide) (by omega)
  have a0 : m1.r 0 = 0 := g1 0 (by decide)
  have a5 : m1.r 5 = 0 := g1 5 (by decide)
  have a4 : m1.r 4 = 4194304 := g1 4 (by decide)
  have y1 : Trap.sees 0 m1 q 4194304 .exec = some (img 0) := (S1.shown.sees_ r1.1 _ _).symm.trans y0
  obtain ⟨lt, few⟩ := (Trap.launch_works S1.reached r1 lw1 st1 a0).2 (by rw [a5]; decide) (by rw [a4]; decide) (by rw [a4]; exact fun e => by have := X86.exec_read y1; exact absurd (this.symm.trans e) nofun)
    ⟨if q = 0 then 1 else 0, by split <;> decide, fun l => by have := only _ ((S1.shown.there _).2 l); split at this <;> omega⟩
  obtain ⟨nl, lc, _, _, v, _, vw⟩ := Trap.call_starts S1.reached r1 lw1 st1 a0 lt
  have ne : Trap.reg 0 m2 q 0 ≠ q := fun e => nl (by rw [e]; exact r1.1)
  have wc := Trap.born_awake S1.reached nl st1 lc
  have kc := Trap.born_all S1.reached nl st1 lc
  obtain ⟨lq, uq, tq, _⟩ := k1 q r1.1
  have uq := uq (by decide) ((S1.up r1.1.1).1 up0)
  have tq := tq _ _ y1
  rw [a5] at vw
  generalize Trap.reg 0 m2 q 0 = c at lt few nl lc vw ne wc kc
  have o2 : Trap.sees 0 m2 c 4096 = none := by rw [vw, if_neg fun h => absurd h.1 (by decide)]
  have c2 : Trap.costs 0 m2 c 4096 ≤ 1 := Trap.costs_near S2.reached lc (va := 0) (a := .exec) (by decide) (by decide) (by rw [vw, if_pos ⟨rfl, nofun⟩]; nofun)
  -- the other one gets its turn, and asks for a page
  obtain ⟨n2, tc, R2, l2, h2, w2, F2⟩ := Bg.gets_turn 15 R1 h1 low1 (by omega) ((S2.shown.there c).2 lc) ((S2.up lt).2 wc) (dist_lt _ _)
  obtain ⟨n3, td, m3, m4, R3, l3, h3, low3, S3, r3, lw3, g3, st3, S4, k3⟩ := Bg.calls_with R2 h2 w2 1 4096 1 0 (by decide) (by decide) (by decide) (by omega)
  have F3 := F2.regs (regs 1 4096 1 0) 0 (some 514)
  obtain ⟨_, _, b3, _, _, b6, b7, b8⟩ := F3 c ((S2.shown.there c).2 lc)
  rw [S3.shown.may_ lt, S2.shown.may_ lt, kc] at b8
  obtain ⟨q1, q2, q3, _⟩ := F3 q ((S2.shown.there q).2 lq)
  have o3 : Trap.sees 0 m3 c 4096 = none := by rw [← S3.shown.sees_ r3.1, b3, S2.shown.sees_ lc, o2]
  have f3 : Trap.frames 0 m3.h c + Trap.costs 0 m3 c 4096 ≤ 12 := by
    have e1 := b6; have e2 := b7 4096 (by decide)
    rw [S3.shown.num_ lt, S2.shown.num_ lt] at e1
    rw [S3.shown.cost_ r3.1 (by decide), S2.shown.cost_ lc (by decide)] at e2
    omega
  have a0 : m3.r 0 = 1 := g3 0 (by decide)
  have a5 : m3.r 5 = 4096 := g3 5 (by decide)
  have a4 : m3.r 4 = 1 := g3 4 (by decide)
  have got := Trap.call_gets S3.reached r3 lw3 st3 a0 (by rw [a5]; decide) (by rw [a5]; exact o3) (by rw [a5]; exact f3)
  obtain ⟨_, _, V4⟩ := (Trap.maps_all S3.reached r3 lw3 st3 a0).1 got
  rw [a5, a4] at V4
  have z4 : Trap.sees 0 m4 c 4096 = some 0 := by rw [V4, if_pos rfl, if_neg (by decide)]
  have w4 : Trap.sees 0 m4 c 4096 .write ≠ none := by rw [V4, if_pos rfl, if_neg (by decide)]; nofun
  obtain ⟨lc, uc, _, kc⟩ := k3 c r3.1
  have kc := (kc (by decide)).trans b8
  have uc := uc (by decide) (Trap.runs_awake S3.reached r3)
  have hq := lq.1
  have lq3 := (S3.shown.there q).1 q1
  obtain ⟨lq, uq', tq', _⟩ := k3 q lq3
  have uq := uq' (by decide) ((S3.up hq).1 (q2 ((S2.up hq).2 uq)))
  have tq := tq' 4194304 (img 0) (by rw [← S3.shown.sees_ lq3, q3, S2.shown.sees_ (by assumption)]; exact tq)
  -- it gets its turn again, and opens a window in this page
  obtain ⟨n4, te, R4, l4, h4, w4', F4⟩ := Bg.gets_turn 15 R3 h3 low3 (by omega) ((S4.shown.there c).2 lc) ((S4.up lt).2 uc) (dist_lt _ _)
  obtain ⟨n5, tf, m5, m6, R5, l5, h5, low5, S5, r5, lw5, g5, st5, S6, k5⟩ := Bg.calls_with R4 h4 w4' 2 4096 1 0 (by decide) (by decide) (by decide) (by omega)
  have F5 := F4.regs (regs 2 4096 1 0) 0 (some 514)
  obtain ⟨_, _, b3, _, _, _, _, b8⟩ := F5 c ((S4.shown.there c).2 lc)
  rw [S5.shown.may_ lt, S4.shown.may_ lt, kc] at b8
  obtain ⟨q1, q2, q3, _⟩ := F5 q ((S4.shown.there q).2 lq)
  have a0 : m5.r 0 = 2 := g5 0 (by decide)
  have a5 : m5.r 5 = 4096 := g5 5 (by decide)
  have a4 : m5.r 4 = 1 := g5 4 (by decide)
  obtain ⟨c1, c2, _, c4, _⟩ := Trap.opens_all S5.reached r5 lw5 st5 a0
  rw [a5, a4] at c1 c2
  obtain ⟨wa, wl⟩ := c2 (c1.2 (by decide))
  have z6 : Trap.sees 0 m6 c 4096 = some 0 := by rw [c4, ← S5.shown.sees_ r5.1, b3, S4.shown.sees_ lc, z4]
  have w6 : Trap.sees 0 m6 c 4096 .write ≠ none := by rw [c4, ← S5.shown.sees_ r5.1, b3, S4.shown.sees_ lc]; exact w4
  have lc6 := (k5 c r5.1).1
  have kc := ((k5 c r5.1).2.2.2 (by decide)).trans b8
  have lq5 := (S5.shown.there q).1 q1
  obtain ⟨lq6, uq', tq', _⟩ := k5 q lq5
  have uq6 := uq' (by decide) ((S5.up hq).1 (q2 ((S4.up hq).2 uq)))
  have tq6 := tq' 4194304 (img 0) (by rw [← S5.shown.sees_ lq5, q3, S4.shown.sees_ lq]; exact tq)
  -- the first one gets its turn, and is about to send
  obtain ⟨n6, tg, R6, l6, h6, w6', F6⟩ := Bg.gets_turn 15 R5 h5 low5 (by omega) ((S6.shown.there q).2 lq6) ((S6.up hq).2 uq6) (dist_lt _ _)
  have hr : 3 < 2 ^ 64 ∧ c < 2 ^ 64 ∧ 4194304 < 2 ^ 64 ∧ 1 < 2 ^ 64 := ⟨by decide, by omega, by decide, by decide⟩
  obtain ⟨th, g, eh⟩ := computes h6 (regs 3 c 4194304 1) 0
  have F7 : Same u tf.x.p th.x.p := by rw [eh]; exact F6.regs _ _ _
  obtain ⟨d1, _, d3, d4, d5, _, _, d8⟩ := F7 c ((S6.shown.there c).2 lc6)
  obtain ⟨_, _, e3, _⟩ := F7 q ((S6.shown.there q).2 lq6)
  refine ⟨_, th, q, c, runsT_prog R6 h6 g, by omega, by rw [eh]; rfl, by rw [eh]; exact w6', by rw [eh]; show (0 : Word).toNat < _; decide, cpu_regs hr eh (i := 0) (by decide), cpu_regs hr eh (i := 5) (by decide), cpu_regs hr eh (i := 4) (by decide), cpu_regs hr eh (i := 3) (by decide),
    ne, d1, d8.trans ((S6.shown.may_ lt).trans kc), d4.trans ((S6.shown.at_ lt).trans wa), d5.trans ((S6.shown.len lt).trans wl), ?_, ?_, ?_⟩
  · rw [e3, S6.shown.sees_ lq6]; exact X86.exec_read tq6
  · rw [d3, S6.shown.sees_ lc6, z6]
  · rw [d3, S6.shown.sees_ lc6]; exact w6
/-- **A message can arrive**, from the state `t0` on: there is a run to a state `t` in which a program `q` runs and has the registers for service 3, to send the first word of its image to another process, `c`, which finds 0 at the address 4096; and a path from there to a state in which `c` runs, for the first time since, and the processor finds at this address, wherever it has the translation from, this word of the image.
    On the way from `t0` `user` is entered at most 77 times -/
def Arrives (img : Nat → Nat) (u : ULay) (t0 : TFull) : Prop := ∃ n t q c n' k' t', RunsT u t0 n t ∧ t.x.p.prog.isSome ∧ Who u t.x.p q ∧ (t.x.p.st.g rax).toNat = 3 ∧ (t.x.p.st.g rdi).toNat = c ∧ (t.x.p.st.g rsi).toNat = 4194304 ∧ (t.x.p.st.g rdx).toNat = 1 ∧
    c ≠ q ∧ Present u t.x.p c ∧ sight u t.x.p c 4096 = some 0 ∧ Passes u (Idle u (· = c)) t n' k' t' ∧ n + n' ≤ 77 ∧ t'.x.p.prog.isSome ∧ Who u t'.x.p c ∧
    ∀ M, Uses t'.old M → finds M (now t'.x.p) (root t'.x.p) 4096 .read = some (img 0)
/-- **It does**: from the first instruction of compiled code on there is such a run -/
theorem Begun.word_arrives (Bg : Begun cf N img p X u y t0) : Arrives img u t0 := by
  obtain ⟨n, t, q, c, R, le, h, w, low, r0, r5, r4, r3, ne, pr, ad, wa, wl, y, z, wr⟩ := Bg.message_
  have one : ∀ i, i < (t.x.p.st.g rdx).toNat → i = 0 := fun i hi => by omega
  obtain ⟨n', k', t', P, le', h', w', f⟩ := Bg.serves.mail_comes Bg.comes R h w low r0 r5 ne pr (.inl ad) (by omega) (by omega) (by omega) (by omega)
    (fun i hi => by rw [one i hi, r4, y]; nofun) (fun i hi => by rw [one i hi, wa]; exact wr) (by omega)
  refine ⟨n, t, q, c, n', k', t', R, h, w, r0, r5, r4, r3, ne, pr, z, P, by omega, h', w', fun M U => ?_⟩
  have := f 0 (by omega) M U
  rw [wa, r4, y] at this; exact this
end
end KernelRuns
#print axioms KernelRuns.Begun.message_
#print axioms KernelRuns.Begun.word_arrives
