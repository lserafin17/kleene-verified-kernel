-- SPDX-License-Identifier: LicenseRef-INRIA-CompCert
/-
  No program can keep another one from getting on.

  `InTime.lean` says of a program that is alone that it gets on, on every run, in a bounded number of turns.  Here is the same for any process among any others: nothing is known about them, they may compute for ever, ask for memory, start processes, send messages, write, read, sleep, and end.
  Assumed is, of the devices only:
    * no program keeps the processor for ever: when a program other than this one runs, some time the kernel runs (`Ticks`).  That is what the timer is for;
    * when the kernel waits because the port hasn't sent the last character yet, some time it has (`Kindly`);
    * devices interrupt this program at most `D` times in a row before it has executed its next instruction (`Steady`), or at most `K` times between two calls (`Slow`).

    Part 1  the kernel doesn't halt while the process waits (`Begun.unhalted_`, `Begun.unhalted_typed`)             Part 4  one step of the run (`Begun.round_`)
    Part 2  on every run: it runs again after at most 16 entries of `user` (`Begun.back`, `Begun.back_typed`)        Part 5  any number of steps, and of calls (`Rounds.in_time`, `Rounds.in_calls`)
    Part 3  a program that is known (`Member`), and its pages
    Crowded.lean  there are such runs

  This file depends on code under INRIA's non-commercial license (see ../README.md).
-/
import InTime
import Crowd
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
open Solo (Map Leads look tables Did Within Fit Safe wire_grows Given Soon Due Asking Dozing)
set_option maxRecDepth 100000
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace KernelRuns

/-! ## Part 1. The kernel doesn't halt while the process waits -/
section
variable {cf : Config.CompilerConfig} {N : Nat} {img : Nat → Nat} {p : X86.Asm.program} {X : X86.PMem} {u : ULay} {y : PLay} {t0 t t1 t' : TFull} {n n' k' q : Nat} {P : Proc → Proc → Prop} {e : Event}
variable [End]
/-- **When the kernel halts, its record says that it rests**: after an interrupt, on any path, in words of the machine of UserCode.lean; and what has gone over the wire since is what the record says before that -/
theorem Begun.halts_record {Co : Cpu → Cpu → Prop} (Bg : Begun cf N img p X u y t0) (M : Means u P Co) (R : RunsT u t0 n t) (I : Interrupted u t e t1) (Q : Passes u P t1 n' k' t') (big : n + n' < 2 ^ 64) (h : Halted y t'.x.p) :
    ∃ m1 l o s0 c c1 f o' s0' s' ob ph, Hist u 0 X (Trap.image 0 img) pc m1 l o (.code s0 c) ∧ Trap.Entry.UStep u.int 0 c (.event e) c1 ∧ Mirror X u t.x.p f c ∧ AlongN u 0 Co (.code s0 c1) k' o' (.back s0' s') ∧ CStep u 0 (.back s0' s') ob (some ph) ∧ t.x.p.prog = some f ∧ ∃ ob1 o2, ob = ob1 ++ [.rest] ++ o2 ∧ t'.x.p.port.wire = t.x.p.port.wire ++ (o' ++ ob1).filterMap onWire := by
  obtain ⟨f, ef⟩ := Option.isSome_iff_exists.1 I.prog
  have R1 := runsT_prog R I.prog I.1
  obtain @⟨code, top, rd, wr, sb, sym, ent0, C, cc, gate, mm, adr0, K0, A, mb, Ck, hi, B, Rm, F, Fi, s, H, n0⟩ := Bg
  obtain ⟨m1, l, o', s0, c, c1, Hs, i, Mi, we, F1⟩ := follow_event Ck hi B M (tlb_runs Ck hi B Rm F Fi s H n0 R (by omega)).1 ef I.2 (Q.paths Ck hi B Rm F Fi s H n0 R1 (by omega)) (by omega)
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
    have w28 : t'.x.p.port.wire = b1.port.wire := Pq
    exact ⟨m1, l, o', s0, c, c1, f, w, s1, s2, _, ph, Hs, i, Mi, Al, st, ef, ob, o2, rfl, by rw [w28, K.wire, we, List.append_assoc o', List.filterMap_append, ← List.append_assoc]⟩
/-- ... without the wire -/
theorem Begun.halts_says {Co : Cpu → Cpu → Prop} (Bg : Begun cf N img p X u y t0) (M : Means u P Co) (R : RunsT u t0 n t) (I : Interrupted u t e t1) (Q : Passes u P t1 n' k' t') (big : n + n' < 2 ^ 64) (h : Halted y t'.x.p) :
    ∃ m1 l o s0 c c1 f o' s0' s' ob ph, Hist u 0 X (Trap.image 0 img) pc m1 l o (.code s0 c) ∧ Trap.Entry.UStep u.int 0 c (.event e) c1 ∧ Mirror X u t.x.p f c ∧ AlongN u 0 Co (.code s0 c1) k' o' (.back s0' s') ∧ CStep u 0 (.back s0' s') ob (some ph) ∧ Trap.Io.rest ∈ ob := by
  obtain ⟨m1, l, o, s0, c, c1, f, o', s0', s', ob, ph, a, b, c2, d, g, _, ob1, o2, rfl, _⟩ := Bg.halts_record M R I Q big h
  exact ⟨m1, l, o, s0, c, c1, f, o', s0', s', _, ph, a, b, c2, d, g, List.mem_append.2 (.inl (List.mem_append.2 (.inr (List.mem_singleton.2 rfl))))⟩
/-- the program goes on: a device has interrupted it, or it has called the kernel, but not for its end or for sleep -/
def GoesOn (t : TFull) (e : Event) : Prop := (∃ v, e = .irq v) ∨ e = .int 128 ∧ t.x.p.st.g rax ≠ 6 ∧ t.x.p.st.g rax ≠ 10
/-- **The kernel doesn't halt while a program that goes on waits for its turn**, whatever the others do -/
theorem Begun.unhalted_ (Bg : Begun cf N img p X u y t0) (R : RunsT u t0 n t) (I : Interrupted u t e t1) (Q : Passes u (Elsewhere t.x.p.cr3) t1 n' k' t') (low : t.x.p.ip.toNat < 2 ^ 47) (ev : GoesOn t e) (big : n + n' < 2 ^ 64) : ¬ Halted y t'.x.p := fun h => by
  obtain ⟨m1, l, o, s0, c, c1, f, o', s0', s', ob, ph, Hs, i, M, Al, g, r⟩ := Bg.halts_says means_elsewhere R I Q big h
  rw [M.same.cr3] at Al
  obtain ⟨a, b⟩ := goes_on_ M low ev
  exact Trap.Entry.UserCode.user_restless Hs i a b Al g (List.mem_append.2 (.inr r))
/-- **... nor while a process waits that was there when the serial port interrupted some program**, awake or asleep -/
theorem Begun.unhalted_typed (Bg : Begun cf N img p X u y t0) (R : RunsT u t0 n t) (I : Interrupted u t (.irq 36) t1) (hq : q < 16) (there : kword u t.x.p (131076 + q) ≠ 0) (low : t.x.p.ip.toNat < 2 ^ 47 ∨ t.x.p.cr3 ≠ topOf u t.x.p q)
    (Q : Passes u (Elsewhere (topOf u t.x.p q)) t1 n' k' t') (big : n + n' < 2 ^ 64) : ¬ Halted y t'.x.p := fun h => by
  obtain ⟨m1, l, o, s0, c, c1, f, o', s0', s', ob, ph, Hs, i, M, Al, g, r⟩ := Bg.halts_says means_elsewhere R I Q big h
  obtain ⟨lv, et⟩ := M.there hq there
  have small := Trap.Entry.UserCode.root_small Hs M.user lv
  rw [et, OneCpu.W_nat small] at Al
  refine Trap.Entry.UserCode.typed_restless Hs i lv (low.imp (fun h => M.ip ▸ h) fun h e => h ?_) Al g (List.mem_append.2 (.inr r))
  rw [et]; exact BitVec.eq_of_toNat_eq (by rw [M.same.cr3, e, OneCpu.W_nat small])

/-! ## Part 2. It runs again, on every run -/
/-- **The process `q` waits, and it won't be long**, in `t1`: on every path from there on which it doesn't run, the kernel neither comes to its end nor halts, and programs get the processor at most `B` times; the last time it is `q`.  (`B` is 16 in this file, and 15 in Fairness.lean.) -/
structure Awaited (u : ULay) (y : PLay) (n q B : Nat) (t1 : TFull) : Prop where
  open_ : ∀ {n' k' t'}, Passes u (Idle u (· = q)) t1 n' k' t' → n + n' < 2 ^ 64 → ¬ Ended t'.x.p ∧ ¬ Halted y t'.x.p
  turn : ∀ {n' k' t'}, Passes u (Idle u (· = q)) t1 n' k' t' → n + n' < 2 ^ 64 → k' ≤ B ∧ (k' = B → t'.x.p.prog.isSome → Who u t'.x.p q)
omit [End] in
theorem who_top {b : Proc} (w : Who u b q) : topOf u b q = b.cr3 := by unfold topOf; rw [← w.2.2]; exact OneCpu.W_to _
/-- after an interrupt by a device, or a call that is neither for the end nor for sleep -/
theorem Begun.awaits_ (Bg : Begun cf N img p X u y t0) (R : RunsT u t0 n t) (I : Interrupted u t e t1) (w : Who u t.x.p q) (low : t.x.p.ip.toNat < 2 ^ 47) (ev : GoesOn t e) : Awaited u y n q 16 t1 := by
  have sp : Spares u t.x.p e q := .inr ⟨low, ev.imp id fun h => ⟨h.1, h.2.1⟩⟩
  have pr : Present u t.x.p q := ⟨w.1, w.2.1⟩
  have el : ∀ {n' k' t'}, Passes u (Idle u (· = q)) t1 n' k' t' → n + n' < 2 ^ 64 → Passes u (Elsewhere t.x.p.cr3) t1 n' k' t' := fun Q big => by
    have := Bg.elsewhere_ R I pr sp Q big
    rwa [who_top w] at this
  refine ⟨fun Q big => ⟨Bg.awaited_ R I (el Q big) low ev big, Bg.unhalted_ R I (el Q big) low ev big⟩, fun {n' k' t'} Q big => ?_⟩
  obtain ⟨a, b⟩ := Bg.turn_ R I (el Q big) low ev big
  refine ⟨a, fun e h => ?_⟩
  obtain ⟨p1, e1⟩ := Bg.stays_ R I pr sp (Bg.elsewhere_ R I pr sp Q big) big h
  exact Bg.who_ (Q.runs (runsT_prog R I.prog I.1)) big h p1 ((b e h).trans ((who_top w).symm.trans e1.symm))
/-- after an interrupt by the serial port, for everybody who is there -/
theorem Begun.awaits_typed (Bg : Begun cf N img p X u y t0) (R : RunsT u t0 n t) (I : Interrupted u t (.irq 36) t1) (pr : Present u t.x.p q) (low : t.x.p.ip.toNat < 2 ^ 47 ∨ t.x.p.cr3 ≠ topOf u t.x.p q) : Awaited u y n q 16 t1 := by
  have sp : Spares u t.x.p (.irq 36) q := low.symm.imp id fun h => ⟨h, .inl ⟨_, rfl⟩⟩
  have el := fun {n' k' t'} (Q : Passes u (Idle u (· = q)) t1 n' k' t') (big : n + n' < 2 ^ 64) => Bg.elsewhere_ R I pr sp Q big
  refine ⟨fun Q big => ⟨Bg.typed_awaited_ R I pr.1 pr.2 low (el Q big) big, Bg.unhalted_typed R I pr.1 pr.2 low (el Q big) big⟩, fun {n' k' t'} Q big => ?_⟩
  obtain ⟨a, b⟩ := Bg.typed_ R I pr.1 pr.2 low (el Q big) big
  refine ⟨a, fun e h => ?_⟩
  obtain ⟨p1, e1⟩ := Bg.stays_ R I pr sp (el Q big) big h
  exact Bg.who_ (Q.runs (runsT_prog R I.prog I.1)) big h p1 ((b e h).trans e1.symm)
/-- on a path on which only the kernel runs, a program gets the processor once, at the end, if one runs there -/
theorem Passes.once (Q : Passes u Quiet t n' k' t') (pn : t.x.p.prog = none) : k' = if t'.x.p.prog.isSome then 1 else 0 := by
  induction Q with
  | nil => rw [pn]; rfl
  | @snoc n1 k1 y1 z _ _ _ co ih =>
    cases ey : y1.x.p.prog with
    | some _ => exact (co (by rw [ey]; rfl)).elim
    | none =>
      rw [ey] at ih
      rw [ih]
      unfold begins
      cases z.x.p.prog with
      | none => simp
      | some _ => simp [ey]
/-- **The run `r` makes steps of the machine as long as the process `q` doesn't run**: the kernel, the devices and all other programs do what they can do, whatever that is.  When the kernel has come to its end, or `user` has been entered 2^64 times, nothing is said any more.  `n`: how often it had been entered before -/
def Others (u : ULay) (q n : Nat) (r : Nat → TFull) : Prop := ∀ i, n + ent u (procs r) i < 2 ^ 64 → ¬ Ended (r i).x.p → ((r i).x.p.prog.isSome → ¬ Who u (r i).x.p q) → TStep (r i) (some (r (i + 1)))
omit [End] in
/-- **No other program keeps the processor for ever**: when one runs, some time the kernel does.  The timer sees to that -/
def Ticks (u : ULay) (q : Nat) (r : Nat → TFull) : Prop := ∀ i, (r i).x.p.prog.isSome → ¬ Who u (r i).x.p q → ∃ j, i ≤ j ∧ (r j).x.p.prog = none
omit [End] in
/-- ... as long as `user` has been entered fewer than 2^64 times -/
def TicksTo (u : ULay) (q n : Nat) (r : Nat → TFull) : Prop := ∀ i, n + ent u (procs r) i < 2 ^ 64 → (r i).x.p.prog.isSome → ¬ Who u (r i).x.p q → ∃ j, i ≤ j ∧ (r j).x.p.prog = none
variable {r : Nat → TFull} {w : Nat → What} {i n1 : Nat}
/-- a run on which `q` does what its instructions say is one of these -/
theorem Run.others (Rn : Run u q n r w) : Others u q n r := fun i big ne nq => by
  have M := Rn i big
  generalize w i = wi at M
  cases M with
  | other _ g _ => exact g
  | device w I => exact absurd w (nq I.prog)
  | op h w => exact absurd w (nq h)
  | call h w => exact absurd w (nq h)
  | wild h w => exact absurd w (nq h)
/-- **`Others`, perhaps several steps at a time**: while the kernel runs, one; while another program runs, as many as its instruction takes, and on the way `q` doesn't run -/
def Spans (u : ULay) (q n : Nat) (r : Nat → TFull) : Prop := ∀ i, n + ent u (procs r) i < 2 ^ 64 → ¬ Ended (r i).x.p → ((r i).x.p.prog.isSome → ¬ Who u (r i).x.p q) →
  ((r i).x.p.prog = none → TStep (r i) (some (r (i + 1)))) ∧ ((r i).x.p.prog.isSome → Passes u (Idle u (· = q)) (r i) 0 0 (r (i + 1)))
theorem Others.spans (Os : Others u q n r) : Spans u q n r := fun i big ne nq => ⟨fun _ => Os i big ne nq, fun h => by
  have pn : ¬ (r i).x.p.prog = none := fun e => by rw [e] at h; cases h
  have := (Passes.nil (u := u) (P := Idle u (· = q)) (t1 := r i)).snoc ne (Os i big ne nq) fun _ => fun q' e w => nq h (e ▸ w)
  rwa [if_neg (fun x => pn x.1), show begins (r i).x.p (r (i + 1)).x.p = 0 from if_neg (fun x => pn x.1)] at this⟩
/-- `Begun.reach`, for such a run: **from every moment at which the kernel runs, it gets to a program, or to its end, or it halts with nothing typed** -/
theorem Begun.reach_ (Bg : Begun cf N img p X u y t0) (Os : Spans u q n r) (Ki : Kindly y (procs r)) (R : RunsT u t0 (n + ent u (procs r) i) (r i)) (big : n + ent u (procs r) i + 1 < 2 ^ 64) :
    ∃ j d k, i ≤ j ∧ ((r j).x.p.prog.isSome ∨ Ended (r j).x.p ∨ Halted y (r j).x.p) ∧ ent u (procs r) j = ent u (procs r) i + d ∧ d ≤ 1 ∧ Passes u Quiet (r i) d k (r j) ∧ ∀ m, i ≤ m → m < j → (r m).x.p.prog = none := by
  obtain ⟨Ck, hi, B, Rm, F, Fi, s, H, n0⟩ := Bg
  obtain ⟨j, l, q', ⟨d, k, ed, P⟩, le, pn⟩ := Stage.reach (Ok := fun m => ∃ d k, ent u (procs r) m = ent u (procs r) i + d ∧ Passes u Quiet (r i) d k (r m)) (L := ent u (procs r) i + 1) Ck hi B (fun m ok hn le x => by
    obtain ⟨d, k, ed, P⟩ := ok
    have le : ent u (procs r) m + entries u (r m).x.p ≤ ent u (procs r) i + 1 := le
    have hn : (r m).x.p.prog = none := hn
    have ne : ¬ Ended (r m).x.p := fun E => ended_stops B.stop E x.choose_spec
    have g := (Os m (by omega) ne fun h => by rw [hn] at h; cases h).1 hn
    have R1 := P.runs R
    obtain ⟨R', s'⟩ := tlb_runs Ck hi B Rm F Fi s H n0 R1 (by omega)
    have b2 : n + ent u (procs r) i + d + entries u (r m).x.p ≤ 2 ^ 64 := by omega
    rcases (R'.inv Ck hi B (by omega)).all Ck hi B b2 with E | ⟨nn, _, _⟩
    · exact absurd E ne
    · exact ⟨((tlb_go Ck hi B Rm F Fi R' (by omega) s' nn).2 _ g).1, _, _, by show ent u (procs r) m + entries u (r m).x.p = _; rw [ed, Nat.add_assoc], P.snoc ne g fun h => by rw [hn] at h; cases h⟩) Ki ((tlb_runs Ck hi B Rm F Fi s H n0 R (by omega)).1.inv Ck hi B (by omega)) (by omega) ⟨0, 0, rfl, .nil⟩ (Nat.le_refl _)
  exact ⟨j, d, k, l, q', ed, by omega, P, pn⟩
omit [End] in
theorem not_here {m : Nat} (h : (r m).x.p.prog = none) : ¬ Here u q (r m) := fun a => by have := a.1; rw [h] at this; cases this
/-- **Another program runs, and leaves the processor**, some time -/
theorem Spans.walk (Os : Spans u q n r) : ∀ (x : Nat) {i}, n + ent u (procs r) i < 2 ^ 64 → (r (i + x)).x.p.prog = none →
    ∃ j, i ≤ j ∧ ent u (procs r) j = ent u (procs r) i ∧ Passes u (Idle u (· = q)) (r i) 0 0 (r j) ∧ ((r j).x.p.prog = none ∨ Here u q (r j)) ∧ ∀ m, i ≤ m → m < j → ¬ Here u q (r m) := fun x => by
  induction x with
  | zero => exact fun {i} _ h => ⟨i, Nat.le_refl _, rfl, .nil, .inl h, fun m a b => absurd b (Nat.not_lt.2 a)⟩
  | succ x ih =>
    intro i big h
    cases ep : (r i).x.p.prog with
    | none => exact ⟨i, Nat.le_refl _, rfl, .nil, .inl ep, fun m a b => absurd b (Nat.not_lt.2 a)⟩
    | some f =>
      have pr : (r i).x.p.prog.isSome := by rw [ep]; rfl
      by_cases wh : Who u (r i).x.p q
      · exact ⟨i, Nat.le_refl _, rfl, .nil, .inr ⟨pr, wh⟩, fun m a b => absurd b (Nat.not_lt.2 a)⟩
      · have ne : ¬ Ended (r i).x.p := fun E => by have := E.1; rw [ep] at this; cases this
        have e1 : ent u (procs r) (i + 1) = ent u (procs r) i := by show _ + entries u (r i).x.p = _; rw [entries_none pr]; rfl
        obtain ⟨j, l, ej, P, h', no⟩ := ih (i := i + 1) (by omega) (by rw [show i + 1 + x = i + (x + 1) by omega]; exact h)
        have P1 : Passes u (Idle u (· = q)) (r i) 0 0 (r (i + 1)) := (Os i big ne fun _ => wh).2 pr
        refine ⟨j, by omega, ej.trans e1, P1.trans P, h', fun m a b => ?_⟩
        by_cases e : m = i
        · subst e; exact fun x => wh x.2
        · exact no m (by omega) b
/-- **On every run the process that waits runs**, after at most `f` entries of `user`, if programs have already got the processor `B - f` times since it was interrupted -/
theorem Awaited.back (Bg : Begun cf N img p X u y t0) {B : Nat} (Aw : Awaited u y n1 q B t1) (R1 : RunsT u t0 n1 t1) (Os : Spans u q n r) (Ki : Kindly y (procs r)) (Tk : TicksTo u q n r) : ∀ (f : Nat) {i d k}, Passes u (Idle u (· = q)) t1 d k (r i) → n1 + d = n + ent u (procs r) i → B ≤ k + f →
    n + ent u (procs r) i + f + 1 < 2 ^ 64 → ∃ j d' k', i ≤ j ∧ ent u (procs r) j = ent u (procs r) i + d' ∧ d' ≤ f ∧ Passes u (Idle u (· = q)) (r i) d' k' (r j) ∧ Here u q (r j) ∧ ∀ m, i ≤ m → m < j → ¬ Here u q (r m) := fun f => by
  -- the kernel runs: it gets to some program
  have kern : ∀ {i d k}, (r i).x.p.prog = none → Passes u (Idle u (· = q)) t1 d k (r i) → n1 + d = n + ent u (procs r) i → n + ent u (procs r) i + 1 < 2 ^ 64 →
      ∃ j d', i ≤ j ∧ ent u (procs r) j = ent u (procs r) i + d' ∧ d' ≤ 1 ∧ Passes u (Idle u (· = q)) (r i) d' 1 (r j) ∧ (r j).x.p.prog.isSome ∧ ∀ m, i ≤ m → m < j → ¬ Here u q (r m) := fun {i d k} pn P e big => by
    obtain ⟨j, d', k', l, h, ej, ld, Q, no⟩ := Bg.reach_ Os Ki (i := i) (by rw [← e]; exact P.runs R1) big
    have Q' := Q.imp (P' := Idle u (· = q)) fun _ _ h => h.elim
    obtain ⟨a, b⟩ := Aw.open_ (P.trans Q') (by omega)
    have h := (h.resolve_right fun x => x.elim a b)
    have o := Q.once pn
    rw [if_pos h] at o
    subst o
    exact ⟨j, d', l, ej, ld, Q', h, fun m a b => not_here (no m a b)⟩
  let Claim : Nat → Prop := fun f => ∀ i d k, Passes u (Idle u (· = q)) t1 d k (r i) → n1 + d = n + ent u (procs r) i → B ≤ k + f → n + ent u (procs r) i + f + 1 < 2 ^ 64 →
    ∃ j d' k', i ≤ j ∧ ent u (procs r) j = ent u (procs r) i + d' ∧ d' ≤ f ∧ Passes u (Idle u (· = q)) (r i) d' k' (r j) ∧ Here u q (r j) ∧ ∀ m, i ≤ m → m < j → ¬ Here u q (r m)
  -- one more program, from a moment at which the kernel runs
  have go : ∀ {f}, (∀ g, f = g + 1 → Claim g) → ∀ i d k, (r i).x.p.prog = none → Passes u (Idle u (· = q)) t1 d k (r i) → n1 + d = n + ent u (procs r) i → B ≤ k + f → n + ent u (procs r) i + f + 1 < 2 ^ 64 →
      ∃ j d' k', i ≤ j ∧ ent u (procs r) j = ent u (procs r) i + d' ∧ d' ≤ f ∧ Passes u (Idle u (· = q)) (r i) d' k' (r j) ∧ Here u q (r j) ∧ ∀ m, i ≤ m → m < j → ¬ Here u q (r m) := fun {f} ih i d k pn P e le big => by
    obtain ⟨j, d1, l, ej, ld, Q, h, no⟩ := kern pn P e (by omega)
    obtain ⟨a1, _⟩ := Aw.turn (P.trans Q) (by omega)
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    by_cases wh : Who u (r j).x.p q
    · exact ⟨j, d1, 1, l, ej, by omega, Q, ⟨h, wh⟩, no⟩
    · -- if there is no turn left, it is `q`
      have lg : B ≤ k + 1 + g := by omega
      obtain ⟨j2, d2, k2, l2, ej2, ld2, Q2, h2, no2⟩ := ih g rfl j _ _ (P.trans Q) (by omega) lg (by omega)
      exact ⟨j2, d1 + d2, 1 + k2, by omega, by omega, by omega, Q.trans Q2, h2, fun m a b => (Nat.lt_or_ge m j).elim (no m a) fun c => no2 m c b⟩
  have all : ∀ f, (∀ g, f = g + 1 → Claim g) → Claim f := fun f ih i d k P e le big => by
    cases ep : (r i).x.p.prog with
    | none => exact go ih i d k ep P e le big
    | some fl =>
      have pr : (r i).x.p.prog.isSome := by rw [ep]; rfl
      by_cases wh : Who u (r i).x.p q
      · exact ⟨i, 0, 0, Nat.le_refl _, rfl, Nat.zero_le _, .nil, ⟨pr, wh⟩, fun m a b => absurd b (Nat.not_lt.2 a)⟩
      · obtain ⟨jn, ln, hn⟩ := Tk i (by omega) pr wh
        obtain ⟨j, l, ej, Q, h, no⟩ := Os.walk (jn - i) (i := i) (by omega) (by rw [show i + (jn - i) = jn by omega]; exact hn)
        rcases h with h | h
        · obtain ⟨j2, d2, k2, l2, ej2, ld2, Q2, h2, no2⟩ := go ih j _ _ h (P.trans Q) (by omega) (by omega) (by omega)
          exact ⟨j2, 0 + d2, 0 + k2, by omega, by omega, by omega, Q.trans Q2, h2, fun m a b => (Nat.lt_or_ge m j).elim (no m a) fun c => no2 m c b⟩
        · exact ⟨j, 0, 0, l, by omega, Nat.zero_le _, Q, h, no⟩
  have : ∀ f, Claim f := fun f => by
    induction f with
    | zero => exact all 0 fun _ h => by cases h
    | succ f ih => exact all _ fun g h => by cases h; exact ih
  exact fun {i d k} => this f i d k
/-- **A program that is interrupted runs again, on every run**, whatever the others do, and whatever it is itself: a device has interrupted it, or it has called the kernel, but not for its end or for sleep.  `user` is entered at most 16 times before -/
theorem Begun.back (Bg : Begun cf N img p X u y t0) (R : RunsT u t0 n t) (I : Interrupted u t e (r i)) (wh : Who u t.x.p q) (low : t.x.p.ip.toNat < 2 ^ 47) (ev : GoesOn t e) (en : n = n1 + ent u (procs r) i) (Os : Others u q n1 r) (Ki : Kindly y (procs r)) (Tk : Ticks u q r) (big : n + 17 < 2 ^ 64) :
    ∃ j d k, i ≤ j ∧ ent u (procs r) j = ent u (procs r) i + d ∧ d ≤ 16 ∧ Passes u (Idle u (· = q)) (r i) d k (r j) ∧ Here u q (r j) ∧ ∀ m, i ≤ m → m < j → ¬ Here u q (r m) :=
  (Bg.awaits_ R I wh low ev).back Bg (runsT_prog R I.prog I.1) Os.spans Ki (fun i _ => Tk i) 16 .nil en (by omega) (by omega)
/-- **When the serial port interrupts a program, everybody who is there runs soon, on every run**, also whoever sleeps -/
theorem Begun.back_typed (Bg : Begun cf N img p X u y t0) (R : RunsT u t0 n t) (I : Interrupted u t (.irq 36) (r i)) (pr : Present u t.x.p q) (low : t.x.p.ip.toNat < 2 ^ 47 ∨ t.x.p.cr3 ≠ topOf u t.x.p q) (en : n = n1 + ent u (procs r) i) (Os : Others u q n1 r) (Ki : Kindly y (procs r)) (Tk : Ticks u q r) (big : n + 17 < 2 ^ 64) :
    ∃ j d k, i ≤ j ∧ ent u (procs r) j = ent u (procs r) i + d ∧ d ≤ 16 ∧ Passes u (Idle u (· = q)) (r i) d k (r j) ∧ Here u q (r j) ∧ ∀ m, i ≤ m → m < j → ¬ Here u q (r m) :=
  (Bg.awaits_typed R I pr low).back Bg (runsT_prog R I.prog I.1) Os.spans Ki (fun i _ => Tk i) 16 .nil en (by omega) (by omega)
end

/-! ## Part 3. A program that is known, and its pages -/
section
variable {cf : Config.CompilerConfig} {N : Nat} {img : Nat → Nat} {p : X86.Asm.program} {X : X86.PMem} {u : ULay} {y : PLay} {t0 t t1 t' y1 : TFull} {n n1 n' k' q i : Nat} {e : Event} {r : Nat → TFull} {w : Nat → What}
variable [End]
/-- **What a system call of `Solo.lean` changes in the number of frames** of the program: nothing, unless it gets a page, and then four at most.  `Begun.counted` says it for a program that is alone -/
theorem Begun.counted_ (Bg : Begun cf N img p X u y t0) (R : RunsT u t0 n t) (I : Interrupted u t e t1) (w : Who u t.x.p q) (low : t.x.p.ip.toNat < 2 ^ 47) (us : Usual t e) (P : Passes u (Idle u (· = q)) t1 n' k' t') (big : n + n' < 2 ^ 64) (h' : t'.x.p.prog.isSome) (w2 : Who u t'.x.p q) :
    ((e = .int 128 → t.x.p.st.g 0 = 1 → t'.x.p.st.g 0 ≠ 0) → count u t'.x.p q = count u t.x.p q) ∧ count u t'.x.p q ≤ count u t.x.p q + 4 := by
  obtain ⟨m, oo, r1, m1, m', wr, Sh, Rc, nz, T, tr, Sh', Aw, _, so⟩ := Bg.after R I P big h'
  have r := (Sh.runs q).1 w
  have r' := (Sh'.runs q).1 w2
  have lm : m.r 16 < 2 ^ 47 := by rw [← Sh.cpu (by decide)]; exact low
  rw [Sh'.num_ w.1, Sh.num_ w.1]
  rcases us with ⟨v, rfl⟩ | ⟨rfl, nr⟩
  · obtain rfl := T.same fun a => Trap.Entry.irq_ne v a.1
    have := (Trap.undisturbed_frames Rc r.1 (.cons tr (.inr ⟨Trap.Entry.beat_irq v, lm⟩) Aw)).1
    exact ⟨fun _ => this, by omega⟩
  · have R2 : Trap.Reached 0 X (Trap.image 0 img) m1 := (T.reached nz Rc).next tr
    have tr : Trap.Step 0 { m with r := r1 } (.trap 0) m1 := tr
    have T : Trap.Talks 0 m.h 0 m.r oo r1 := T
    have m0 : m.r 0 = (t.x.p.st.g 0).toNat := (Sh.reg rax).symm
    have l2 : live 0 m1.h q := by
      refine (Trap.call_returns (s := { m with r := r1 }) (T.reached nz Rc) r (by show r1 16 < _; rw [T.reg (by decide)]; exact lm) (by show r1 0 ≠ 6; rw [T.reg (by decide), m0]; rcases nr with e | e | e | e <;> rw [show t.x.p.st.g 0 = _ from e] <;> decide) tr).1
    rw [(Trap.undisturbed_frames R2 l2 Aw).1]
    have keep : m.r 0 = 7 ∨ m.r 0 = 8 ∨ m.r 0 = 10 → Trap.frames 0 m1.h q = Trap.frames 0 m.h q := fun nr => Trap.call_keeps Rc r lm (by omega) T tr
    rcases nr with e | e | e | e
    · have e0 : m.r 0 = 1 := by rw [m0, show t.x.p.st.g 0 = _ from e]; rfl
      obtain rfl := T.same fun a => by have := a.2.1; omega
      have cm := Trap.costs_most Rc r.1 (m.r 5)
      have tk := Trap.call_takes Rc r lm tr (.inl e0)
      refine ⟨fun h => ?_, by split at tk <;> omega⟩
      rwa [if_neg fun g0 => h rfl e ?_] at tk
      have x := (Trap.undisturbed R2 l2 Aw).2.2.1 0 (by decide)
      rw [g0] at x
      unfold Trap.reg at x; rw [if_pos r'.2] at x
      exact BitVec.eq_of_toNat_eq ((Sh'.reg rax).trans x)
    all_goals
      have := keep (by rw [m0, show t.x.p.st.g 0 = _ from e]; decide)
      exact ⟨fun _ => this, by omega⟩
/-- what is known about the program at every moment, besides its view: it can still read what it could read in the beginning; and as long as it can read nothing else, it has at most 8 frames -/
def Thrifty (v0 : Solo.View) (u : ULay) (q : Nat) (b : Proc) : Prop := (∀ a, v0.rd a = true → (look (tables b) b).rd a = true) ∧ ((look (tables b) b).rd = v0.rd → count u b q ≤ 8)
/-- ... while it runs, or since it was interrupted -/
inductive Thin (v0 : Solo.View) (u : ULay) (t0 : TFull) (q n : Nat) (z : TFull) : Prop
  | runs : z.x.p.prog.isSome → Who u z.x.p q → Thrifty v0 u q z.x.p → Thin v0 u t0 q n z
  | waits {y1 z1 e n1 n2 k} : RunsT u t0 n1 y1 → Interrupted u y1 e z1 → Who u y1.x.p q → winLen u y1.x.p q = 0 → y1.x.p.ip.toNat < 2 ^ 47 → Usual y1 e → (e = .int 128 → ∃ s : Solo.View, s.calls ∧ look (tables y1.x.p) y1.x.p = { s with ip := s.ip + 2 }) →
      Thrifty v0 u q y1.x.p → Passes u (Idle u (· = q)) z1 n2 k z → n1 + n2 = n → Thin v0 u t0 q n z
/-- when it runs again, it is still so -/
theorem Thin.settle (Bg : Begun cf N img p X u y t0) {v0 : Solo.View} {z : TFull} (S : Thin v0 u t0 q n z) (big : n < 2 ^ 64) (h : z.x.p.prog.isSome) (w : Who u z.x.p q) : Thrifty v0 u q z.x.p := by
  cases S with
  | runs _ _ l => exact l
  | @waits y1 z1 e n1 n2 k R I w1 cl low us cs l P en =>
    obtain ⟨c1, _⟩ := Bg.counted_ R I w1 low us P (by omega) h w
    obtain ⟨_, b1, b2, _⟩ := Bg.resumed R I w1 cl low us P (by omega) h w
    rcases us with ⟨v, rfl⟩ | ⟨rfl, _⟩
    · have c1 := c1 nofun
      have e := b1 ⟨v, rfl⟩
      unfold Thrifty; rw [e, c1]; exact l
    · obtain ⟨s, cs, lk⟩ := cs rfl
      obtain ⟨es, _, st, _⟩ := b2 rfl s cs lk
      have rd1 : (look (tables y1.x.p) y1.x.p).rd = s.rd := by rw [lk]
      have g1 : y1.x.p.st.g = s.st.g := congrArg (fun s : Solo.View => s.st.g) lk
      obtain ⟨a, b⟩ := st.rights
      refine ⟨fun x hx => a x (by rw [← rd1]; exact l.1 x hx), fun e => ?_⟩
      rcases b with ⟨same, n0⟩ | ⟨x, x0, x1⟩
      · rw [c1 fun _ e1 => n0 cs (by rw [← g1]; exact e1)]
        exact l.2 (by rw [rd1, ← same, e])
      · -- it has got a page: then it can read something new
        rw [e] at x1
        have := l.1 x x1
        rw [rd1, x0] at this; cases this
/-- **On every run of the program**, if it is safe on the small machine -/
theorem Begun.thin (Bg : Begun cf N img p X u y t0) (R : RunsT u t0 n t) (h : t.x.p.prog.isSome) (w : Who u t.x.p q) (z : winLen u t.x.p q = 0) {v0 : Solo.View} (S : Safe (look (tables t.x.p) t.x.p)) (l : Thrifty v0 u q t.x.p) (O : Obeys u q t n' t') : n + n' < 2 ^ 64 → Thin v0 u t0 q (n + n') t' := by
  induction O with
  | nil => exact fun _ => .runs h w l
  | @other n1 y1 z1 O ne g co ih =>
    intro big
    cases ih (by omega) with
    | runs pr w1 => exact absurd w1 (co pr)
    | waits R I w1 cl low us cs l P en => exact .waits R I w1 cl low us cs l (P.snoc ne g fun pr q' e w' => co pr (e ▸ w')) (by omega)
  | @device n1 y1 z1 v O w1 I ih =>
    intro big
    obtain ⟨es, _, a, b, _, _, so⟩ := (Bg.state R h w z S O big).settle Bg big I.prog w1
    exact .waits (O.runs Bg R big) I w1 a (S _ _ b).1 (.inl ⟨_, rfl⟩) nofun ((ih big).settle Bg big I.prog w1) .nil rfl
  | @op n1 y1 z1 T any oo nx st ip O pr w1 L e1 e2 W D ih =>
    intro big
    have R1 := O.runs Bg R big
    obtain rfl := (Bg.fit R1 big pr).2.1 T L
    have l1 := (ih big).settle Bg big pr w1
    obtain ⟨w2, _, lk, _⟩ := Bg.executed R1 big pr w1 e2 W D
    have cn : count u z1.x.p q = count u y1.x.p q := Bg.kwords R1 big pr D (131447 + q) (by have := w.1; omega) (.inr (by omega))
    refine .runs W.prog w2 ?_
    unfold Thrifty; rw [lk, cn]; exact l1
  | @call n1 y1 y2 z1 T d O pr w1 L cs g ow e1 I ih =>
    intro big
    have R1 := O.runs Bg R big
    obtain rfl := (Bg.fit R1 big pr).2.1 T L
    obtain ⟨es, _, a, b, _, _, so⟩ := (Bg.state R h w z S O big).settle Bg big pr w1
    have l1 := (ih big).settle Bg big pr w1
    obtain ⟨low, nr⟩ : (y1.x.p.ip + 2).toNat < 2 ^ 47 ∧ (y1.x.p.st.g rax = 1 ∨ y1.x.p.st.g rax = 7 ∨ y1.x.p.st.g rax = 8 ∨ y1.x.p.st.g rax = 10) := by
      rcases (S _ _ b).2 with ⟨_, _, e, _⟩ | h
      · rw [Solo.View.calls_next cs] at e; cases e
      · exact h.2
    exact .waits (runsT_prog R1 pr g) I (by rw [e1]; exact w1) (by rw [e1]; exact a) (by rw [e1]; exact low) (.inr ⟨rfl, by rw [e1]; exact nr⟩) (fun _ => ⟨_, cs, by rw [e1]; rfl⟩) (by rw [e1]; exact l1) .nil rfl
  | @wild n1 y1 z1 T O pr w1 L no nc g ih =>
    intro big
    have R1 := O.runs Bg R big
    obtain rfl := (Bg.fit R1 big pr).2.1 T L
    obtain ⟨es, _, _, b, _⟩ := (Bg.state R h w z S O big).settle Bg big pr w1
    rcases (S _ _ b).2 with ⟨oo, nx, e, ex⟩ | h
    · have := ex ⟨false, false, false, false⟩
      rw [no _ oo nx e] at this; cases this
    · exact absurd h.1 nc
/-- **A page that it asks for, where it has none, it gets**, whoever else is there and whatever they have, if it has no more than 12 frames with it -/
theorem Begun.page_given_ (Bg : Begun cf N img p X u y t0) (R1 : RunsT u t0 n t) (I : Interrupted u t (.int 128) t1) (w1 : Who u t.x.p q) (low1 : t.x.p.ip.toNat < 2 ^ 47) (P : Passes u (Idle u (· = q)) t1 n' k' t') (big : n + n' < 2 ^ 64) (h' : t'.x.p.prog.isSome)
    (w2 : Who u t'.x.p q) (e1 : t.x.p.st.g 0 = 1) (lt5 : (t.x.p.st.g 5).toNat < 2 ^ 47) (rd0 : (view t).rd (t.x.p.st.g 5) = false) (few : count u t.x.p q + 4 ≤ 12) : t'.x.p.st.g 0 = 0 := by
  obtain ⟨m, oo, r1, m1, m', wr, Sh, Rc, nz, T, tr, Sh', Aw, _, so⟩ := Bg.after R1 I P big h'
  have r := (Sh.runs q).1 w1
  have r' := (Sh'.runs q).1 w2
  have lm : m.r 16 < 2 ^ 47 := by rw [← Sh.cpu (by decide)]; exact low1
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
  have g0 := Trap.call_gets Rc r lm tr e0 (by rw [r5]; exact lt5) new (by omega)
  have x := (Trap.undisturbed R2 l2 Aw).2.2.1 0 (by decide)
  rw [g0] at x
  unfold Trap.reg at x; rw [if_pos r'.2] at x
  exact BitVec.eq_of_toNat_eq ((Sh'.reg rax).trans x)
/-- **The process `q` is a program that is known**, in `t`, where it runs, after `n` entries of `user`: no window of it is open; from its view on it is safe on the machine of `Solo.lean`; and it asks for a page only as long as it has got none, and has 8 frames at most until then, so that it is sure to get it (12 are guaranteed).
    Nothing is said about other processes -/
structure Member (u : ULay) (t0 : TFull) (q n : Nat) (t : TFull) : Prop where
  run : RunsT u t0 n t
  here : Here u q t
  shut : winLen u t.x.p q = 0
  safe : Safe (view t)
  modest : Solo.Modest (view t)
  few : count u t.x.p q ≤ 8
/-- what is known at each moment at which the program runs -/
theorem Begun.known_ (Bg : Begun cf N img p X u y t0) (Me : Member u t0 q n t) (O : Obeys u q t n1 t1) (big : n + n1 < 2 ^ 64) (h : Here u q t1) :
    RunsT u t0 (n + n1) t1 ∧ winLen u t1.x.p q = 0 ∧ Thrifty (view t) u q t1.x.p ∧ (∀ T, Leads t1 T → T = tables t1.x.p) ∧ ∃ es v, Solo.Steps (view t) es (view t1) ∧ t1.x.p.port.wire = t.x.p.port.wire ++ v ∧ (es.filterMap onWire).Sublist v := by
  have R := O.runs Bg Me.run big
  obtain ⟨es, v, z, St, wv, sb, _⟩ := (Bg.state Me.run Me.here.1 Me.here.2 Me.shut Me.safe O big).settle Bg big h.1 h.2
  have l := (Bg.thin Me.run Me.here.1 Me.here.2 Me.shut Me.safe ⟨fun _ => id, fun _ => Me.few⟩ O big).settle Bg big h.1 h.2
  exact ⟨R, z, l, (Bg.fit R big h.1).2.1, es, v, St, wv, sb⟩

/-! ## Part 4. One step of the run -/
/-- **One step of the run, at a moment at which the program runs**: an instruction; or a device interrupts it, and later it runs again, with the same view; or it calls the kernel, and when it runs again, one step of `Solo.lean` has taken place, in which the kernel hasn't refused a page; or it asks to sleep.
    But for the first case `user` is entered 16 times at most until it runs again -/
theorem Begun.round_ (Bg : Begun cf N img p X u y t0) (Me : Member u t0 q n t) (O : Obeys u q t n1 (r 0)) (Rn : Run u q (n + n1) r w) (Ki : Kindly y (procs r)) (Tk : Ticks u q r) (big : n + n1 + ent u (procs r) i + 17 < 2 ^ 64) (h : Here u q (r i)) :
    w i = .op ∧ Here u q (r (i + 1)) ∧ ent u (procs r) (i + 1) = ent u (procs r) i ∧ ¬ (view (r i)).calls ∧ (∃ es, Solo.Step (view (r i)) es (view (r (i + 1)))) ∨
    (∃ j, i < j ∧ ent u (procs r) j ≤ ent u (procs r) i + 16 ∧ (∀ m, i < m → m < j → w m = .other) ∧ Here u q (r j) ∧
      (w i = .device ∧ view (r j) = view (r i) ∨ w i = .call ∧ (view (r i)).calls ∧ Given (view (r i)) (view (r j)) ∧ ∃ es, Solo.Step (view (r i)) es (view (r j)))) ∨
    w i = .call ∧ Dozing (view (r i)) := by
  have big0 : n + n1 + ent u (procs r) i < 2 ^ 64 := by omega
  obtain ⟨R, z, l, on_, es, _, St, _⟩ := Bg.known_ Me (Rn.obeys O big0) (by omega) h
  rw [← Nat.add_assoc] at R
  have fine := Me.safe _ _ St
  have e1 : ent u (procs r) (i + 1) = ent u (procs r) i := by show _ + entries u (r i).x.p = _; rw [entries_none h.1]; rfl
  -- while it doesn't run, each step is one of the others
  have ot : ∀ {j}, ent u (procs r) j ≤ ent u (procs r) i + 16 → (∀ m, i + 1 ≤ m → m < j → ¬ Here u q (r m)) → ∀ m, i < m → m < j → w m = .other := fun {j} le no m a c => by
    have M := Rn m (by have := ent_mono (u := u) (b := procs r) (Nat.le_of_lt c); omega)
    have nh := no m a c
    generalize w m = wm at M
    cases M with
    | other => rfl
    | device wh I => exact absurd ⟨I.prog, wh⟩ nh
    | op h wh => exact absurd ⟨h, wh⟩ nh
    | call h wh => exact absurd ⟨h, wh⟩ nh
    | wild h wh => exact absurd ⟨h, wh⟩ nh
  have M := Rn i big0
  generalize ew : w i = wi at M
  cases M with
  | other _ _ co => exact absurd h.2 (co h.1)
  | @device v w1 I =>
    have us : Usual (r i) (.irq v) := .inl ⟨v, rfl⟩
    obtain ⟨j, d, k, lj, ed, ld, P, hj, no⟩ := Bg.back R I w1 fine.1 (.inl ⟨v, rfl⟩) (n1 := n + n1) (by rw [e1]) Rn.others Ki Tk (by omega)
    obtain ⟨_, a, _⟩ := Bg.resumed R I w1 z fine.1 us P (by omega) hj.1 hj.2
    exact .inr (.inl ⟨j, lj, by omega, ot (by omega) no, hj, .inl ⟨rfl, a ⟨v, rfl⟩⟩⟩)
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
    by_cases ten : (r i).x.p.st.g rax = 10
    · exact .inr (.inr ⟨rfl, cs, ten⟩)
    have R1 := runsT_prog R pr g
    have w1' : Who u y1.x.p q := by rw [ey]; exact w1
    have low1 : y1.x.p.ip.toNat < 2 ^ 47 := by rw [ey]; exact low
    have us : Usual y1 (.int 128) := .inr ⟨rfl, by rw [ey]; exact nr⟩
    have go : GoesOn y1 (.int 128) := .inr ⟨rfl, by rw [ey]; rcases nr with e | e | e | e <;> rw [show ({ (r i).x.p with ip := (r i).x.p.ip + 2, port := d } : Proc).st.g rax = _ from e] <;> decide, by rw [ey]; exact ten⟩
    have lk : look (tables y1.x.p) y1.x.p = { view (r i) with ip := (view (r i)).ip + 2 } := by rw [ey]; rfl
    obtain ⟨j, d, k, lj, ed, ld, P, hj, no⟩ := Bg.back R1 I w1' low1 go (n1 := n + n1) (by rw [e1]) Rn.others Ki Tk (by omega)
    obtain ⟨_, _, a, _⟩ := Bg.resumed R1 I w1' (by rw [ey]; exact z) low1 us P (by omega) hj.1 hj.2
    obtain ⟨es', _, st, _⟩ := a rfl _ cs lk
    refine .inr (.inl ⟨j, lj, by omega, ot (by omega) no, hj, .inr ⟨rfl, cs, fun _ g0 => ?_, es', st⟩⟩)
    obtain ⟨lt5, rd0, rd1⟩ := Me.modest _ _ St cs g0
    have cn : count u y1.x.p q = count u (r i).x.p q := by rw [ey]; rfl
    have few := l.2 rd1
    exact Bg.page_given_ R1 I w1' low1 P (by omega) hj.1 hj.2 (by rw [ey]; exact g0) (by rw [ey]; exact lt5) (by show (look (tables y1.x.p) y1.x.p).rd _ = false; rw [lk, ey]; exact rd0) (by omega)
  | @wild T pr w1 L no nc _ =>
    obtain rfl := on_ T L
    rcases fine.2 with ⟨oo, nx, e, ex⟩ | h
    · have := ex ⟨false, false, false, false⟩
      rw [no _ oo nx e] at this; cases this
    · exact absurd h.1 nc

/-! ## Part 5. Any number of steps, and of calls -/
omit [End] in
/-- **What `Begun.round_` says, for a run on which `user` has been entered fewer than `L` times**, with a number `G` of entries for each round.  Everything below follows from this alone -/
def Rounds (u : ULay) (q G L : Nat) (r : Nat → TFull) (w : Nat → What) : Prop := ∀ i, ent u (procs r) i + G < L → Here u q (r i) →
  w i = .op ∧ Here u q (r (i + 1)) ∧ ent u (procs r) (i + 1) = ent u (procs r) i ∧ ¬ (view (r i)).calls ∧ (∃ es, Solo.Step (view (r i)) es (view (r (i + 1)))) ∨
  (∃ j, i < j ∧ ent u (procs r) j ≤ ent u (procs r) i + G ∧ (∀ m, i < m → m < j → w m = .other) ∧ Here u q (r j) ∧
    (w i = .device ∧ view (r j) = view (r i) ∨ w i = .call ∧ (view (r i)).calls ∧ Given (view (r i)) (view (r j)) ∧ ∃ es, Solo.Step (view (r i)) es (view (r j)))) ∨
  w i = .call ∧ Dozing (view (r i))
theorem Begun.rounds (Bg : Begun cf N img p X u y t0) (Me : Member u t0 q n t) (O : Obeys u q t n1 (r 0)) (Rn : Run u q (n + n1) r w) (Ki : Kindly y (procs r)) (Tk : Ticks u q r) : Rounds u q 16 (2 ^ 64 - 1 - (n + n1)) r w :=
  fun i big h => Bg.round_ Me O Rn Ki Tk (by omega) h
section
variable {G L : Nat} (Rd : Rounds u q G L r w)
include Rd
omit [End]
/-- the interrupts that are still to come before the next step of the kind `A` -/
theorem Rounds.skips {A : What → Prop} (A1 : ¬ A .device) (A2 : ¬ A .other) {K : Nat} (Sl : AtMost A K w) (a : Nat) : ∀ (f : Nat) {x : Nat}, (∀ m, a ≤ m → m < a + x → ¬ A (w m)) → K - devs w a x = f → Here u q (r (a + x)) → ent u (procs r) (a + x) + f * G + G < L →
    ∃ x' g, x ≤ x' ∧ (∀ m, a ≤ m → m < a + x' → ¬ A (w m)) ∧ Here u q (r (a + x')) ∧ view (r (a + x')) = view (r (a + x)) ∧ w (a + x') ≠ .device ∧ K - devs w a x' = g ∧ ent u (procs r) (a + x') + g * G ≤ ent u (procs r) (a + x) + f * G := by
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
      rcases Rd _ (by omega) h with ⟨z, _⟩ | ⟨j, lj, ej, ot, hj, ⟨_, ev⟩ | ⟨z, _⟩⟩ | ⟨z, _⟩
      · rw [wi] at z; cases z
      · obtain ⟨x2, rfl⟩ : ∃ x2, j = a + (x + 1 + x2) := ⟨j - a - x - 1, by omega⟩
        have d2 : devs w a (x + 1 + x2) = devs w a x + 1 := (devs_add (x + 1) x2 fun m l1 l2 => by rw [ot m (by omega) l2]; nofun).trans d1
        first
          | omega
          | (have eG : (f + 1) * G = f * G + G := Nat.succ_mul _ _
             obtain ⟨x', g, b1, b2, b3, b4, b5, b6, b7⟩ := ih (x := x + 1 + x2) (fun m l1 l2 => by
                by_cases e : m = a + x
                · subst e; rw [wi]; exact A1
                · by_cases e2 : m < a + x
                  · exact nc m l1 e2
                  · rw [ot m (by omega) l2]; exact A2) (by omega) hj (by omega)
             exact ⟨x', g, by omega, b2, b3, b4.trans ev, b5, b6, by omega⟩)
      · rw [wi] at z; cases z
      · rw [wi] at z; cases z
    · exact ⟨x, _, Nat.le_refl _, nc, h, rfl, wi, le, Nat.le_refl _⟩
/-- **A program gets on, on every run**: if it takes at most `M` steps on the machine of `Solo.lean` until `P` holds, whatever happens, then on the kernel there is such a moment, before `user` has been entered more than `M (D + 1) G` times; or before that the program asks to sleep -/
theorem Rounds.in_time {D : Nat} (Sd : Steady D w) {P : Solo.View → Prop} {M : Nat} {s : Solo.View} (So : Soon P M s) :
    ∀ {i}, Here u q (r i) → view (r i) = s → ent u (procs r) i + M * ((D + 1) * G) + G < L → ∃ j, i ≤ j ∧ ent u (procs r) j ≤ ent u (procs r) i + M * ((D + 1) * G) ∧ Here u q (r j) ∧ (P (view (r j)) ∨ Dozing (view (r j))) := by
  induction So with
  | here p => intro i h e _; subst e; exact ⟨i, Nat.le_refl _, by omega, h, .inl p⟩
  | @step M s _ ih =>
    intro i h e big
    subst e
    have cD : (M + 1) * ((D + 1) * G) = M * ((D + 1) * G) + (D * G + G) := by rw [Nat.succ_mul, Nat.succ_mul]
    have d0 : devs w i 0 = 0 := rfl
    obtain ⟨x', g, _, _, h', ev, nd, _, le⟩ := Rd.skips (A := fun k => k = .op ∨ k = .call) (by simp) (by simp) Sd i D (x := 0) (fun m l1 l2 => absurd l2 (by omega)) (by rw [d0]; rfl) h (by rw [Nat.add_zero]; omega)
    rw [Nat.add_zero] at ev le
    have pos : 0 ≤ g * G := Nat.zero_le _
    rcases Rd _ (by omega) h' with ⟨_, h1, e1, nc, es, st⟩ | ⟨j, lj, ej, _, hj, ⟨d, _⟩ | ⟨_, _, gv, es, st⟩⟩ | ⟨_, dz⟩
    · rw [ev] at st nc
      obtain ⟨j, a, d, b⟩ := ih es _ st (fun c => absurd c nc) h1 rfl (by omega)
      exact ⟨j, by omega, by omega, b⟩
    · exact absurd d nd
    · rw [ev] at st gv
      obtain ⟨j2, a, d, b⟩ := ih es _ st gv hj rfl (by omega)
      exact ⟨j2, by omega, by omega, b⟩
    · exact ⟨i + x', by omega, by omega, h', .inr dz⟩
/-- **With a slow timer the number of instructions doesn't matter**, only that of the calls -/
theorem Rounds.in_calls_ {K : Nat} (Sl : Slow K w) {P : Solo.View → Prop} {c : Nat} {s : Solo.View} (Du : Due P c s) :
    ∀ {a x f}, (∀ m, a ≤ m → m < a + x → w m ≠ .call) → Here u q (r (a + x)) → view (r (a + x)) = s → K - devs w a x = f → ent u (procs r) (a + x) + f * G + c * ((K + 1) * G) + G < L →
      ∃ j, a + x ≤ j ∧ ent u (procs r) j ≤ ent u (procs r) (a + x) + f * G + c * ((K + 1) * G) ∧ Here u q (r j) ∧ (P (view (r j)) ∨ Dozing (view (r j))) := by
  induction Du with
  | here p => intro a x f _ h e _ _; subst e; exact ⟨_, Nat.le_refl _, by omega, h, .inl p⟩
  | @op c s nc _ ih =>
    intro a x f nn h e ef big
    subst e
    obtain ⟨x', g, l, n', h', ev, nd, eg, le⟩ := Rd.skips (A := (· = .call)) (by simp) (by simp) Sl a f nn ef h (by omega)
    have nc : ¬ (view (r (a + x'))).calls := by rw [ev]; exact nc
    rcases Rd _ (by omega) h' with ⟨wo, h1, e1, _, es, st⟩ | ⟨j, lj, ej, _, _, ⟨d, _⟩ | ⟨_, cs, _⟩⟩ | ⟨_, dz⟩
    · have d1 : devs w a (x' + 1) = devs w a x' := devs_add x' 1 fun m l1 l2 => by
        obtain rfl : m = a + x' := by omega
        exact nd
      rw [ev] at st
      obtain ⟨j, b1, b4, b2⟩ := ih es _ st (a := a) (x := x' + 1) (f := g) (fun m l1 l2 => by
        by_cases e : m = a + x'
        · subst e; rw [wo]; nofun
        · exact n' m l1 (by omega)) h1 rfl (by rw [d1]; exact eg) (by rw [show a + (x' + 1) = a + x' + 1 from rfl, e1]; omega)
      rw [show a + (x' + 1) = a + x' + 1 from rfl, e1] at b4
      exact ⟨j, by omega, by omega, b2⟩
    · exact absurd d nd
    · exact absurd cs nc
    · exact absurd dz.1 nc
  | @call c s cs _ ih =>
    intro a x f nn h e ef big
    subst e
    have cK : (c + 1) * ((K + 1) * G) = c * ((K + 1) * G) + (K * G + G) := by rw [Nat.succ_mul, Nat.succ_mul K]
    obtain ⟨x', g, l, n', h', ev, nd, eg, le⟩ := Rd.skips (A := (· = .call)) (by simp) (by simp) Sl a f nn ef h (by omega)
    have cs : (view (r (a + x'))).calls := by rw [ev]; exact cs
    rcases Rd _ (by omega) h' with ⟨_, _, _, nc, _⟩ | ⟨j, lj, ej, ot, hj, ⟨d, _⟩ | ⟨_, _, gv, es, st⟩⟩ | ⟨_, dz⟩
    · exact absurd cs nc
    · exact absurd d nd
    · obtain ⟨x2, rfl⟩ : ∃ x2, j = a + x' + 1 + x2 := ⟨j - (a + x' + 1), by omega⟩
      have d0 : devs w (a + x' + 1) x2 = 0 := by
        have := devs_add (w := w) (a := a + x' + 1) 0 x2 fun m l1 l2 => by rw [ot m (by omega) (by omega)]; nofun
        rwa [Nat.zero_add] at this
      rw [ev] at st gv
      obtain ⟨j, b1, b4, b2⟩ := ih es _ st gv (a := a + x' + 1) (x := x2) (f := K) (fun m l1 l2 => by rw [ot m (by omega) l2]; nofun) hj rfl (by rw [d0]; rfl) (by omega)
      exact ⟨j, by omega, by omega, b2⟩
    · exact ⟨a + x', by omega, by omega, h', .inr dz⟩
/-- ... from any moment at which it runs -/
theorem Rounds.in_calls {K : Nat} (Sl : Slow K w) {P : Solo.View → Prop} {c : Nat} (h : Here u q (r i)) (Du : Due P c (view (r i))) (big : ent u (procs r) i + K * G + c * ((K + 1) * G) + G < L) :
    ∃ j, i ≤ j ∧ ent u (procs r) j ≤ ent u (procs r) i + K * G + c * ((K + 1) * G) ∧ Here u q (r j) ∧ (P (view (r j)) ∨ Dozing (view (r j))) :=
  Rd.in_calls_ Sl Du (a := i) (x := 0) (f := K) (fun m l1 l2 => absurd l2 (by omega)) h rfl rfl big
end
end
end KernelRuns
