-- SPDX-License-Identifier: LicenseRef-INRIA-CompCert
/-
  The runs of the kernel in the finished file are fair, in the sense of `Fair.lean`, if the devices do their part.

  `ManyRuns.lean` says that programs which are known find the machine of `Many.lean`, whoever's turn it is.  `Among.lean` says of one process, whose window for messages is closed, that it gets on among any others.  Here are all processes together, with messages and sleep, on an endless run on which each of them does what its instructions say (`Everybody`).
  Assumed is, as in `Among.lean`, of the devices only: the timer ends the turn of every program some time (`Ticks`), the serial port sends what it is given (`Kindly`), and devices interrupt a program at most `K` times between two of its calls (`Slow`).

    Part 1  who is awake, in bytes (`Up` of Arrives.lean, `Noted`), and one moment (`momentAt`)
    Part 2  what happens from one moment to the next one (`Begun.device_change`, `Begun.call_change`, `Begun.op_change`)
    Part 3  whoever is awake has its turn after at most 15 others (`Begun.awaits_up`)
    Part 4  what every change keeps is always true (`Begun.holds`)
    Part 5  the theorem (`Everybody`, `Devices`, `Begun.fair`)
    Part 6  there are such runs (`Begun.lives_all`)

  Main theorems: Begun.fair, Begun.lives_all.
  This file depends on code under INRIA's non-commercial license (see ../README.md).
-/
import Crowded
import ManyRuns
import Arrives
import Fair
import Awake
open Evaluate MIR.Cl MIR.Cl.KernelMain MIR.Calls.Paging MIR.Calls.Paging.Process
open CompCert4Lean CompCert4Lean.Common CompCert4Lean.Common.AST CompCert4Lean.Common.Events CompCert4Lean.Common.Memory CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Lib.Integers
open Machine Lower PlainCalls PlainWorld OutsideNums
open Trap.Entry (Cpu Event legal)
open Trap.Entry.UserCode (ULay Round Hist CStep Phase AlongN entry Once Near near_other near_noted user_soon user_soon_awaited user_soon_restless user_once)
open Trap.Entry.Port (PLay onWire Uart)
open OneCpu (Proc entries W)
open TlbBytes (TFull TStep now root)
open Solo (Leads look tables Did Within)
open Many (Net Task Moment Change Marks Goes Deed Fair devices)
set_option maxRecDepth 100000
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace KernelRuns

/-! ## Part 1. Who is awake -/
/-- **the kernel has noted that something has happened** since it slept the last time: bit 33 -/
def Noted (u : ULay) (b : Proc) (q : Nat) : Prop := (kword u b (131125 + q)).testBit 33 = true
/-- **All processes, who is awake, and the wire**, read from the processor, the port and the bytes of the memory -/
noncomputable def momentAt (u : ULay) (b : Proc) : Moment := ⟨netAt u b, Up u b, Noted u b, count u b, b.port.wire⟩
section
variable {X : X86.PMem} {u : ULay} {b : Proc} {f : Word} {c : Cpu} {m : Trap.Mach} {H0 : FailKAT.Heap MIR.Val} {q : Nat}
theorem Mirror.bits (M : Mirror X u b f c) (hq : q < 16) : kword u b (131125 + q) = num c.h (0 + 131125 + q) := by
  have e := M.word (i := 131125 + q) (by omega)
  rwa [show 0 + (131125 + q) = 0 + 131125 + q by omega] at e
theorem Mirror.up (M : Mirror X u b f c) (F : Trap.Entry.Fine 0 X H0 c m) (hq : q < 16) : (Up u b q ↔ Trap.awake 0 m q) ∧ (Noted u b q ↔ Trap.noted 0 m.h q) := by
  unfold Up Noted Trap.awake Trap.noted Trap.mark
  rw [M.bits hq, F.shows.h]; exact ⟨Iff.rfl, Iff.rfl⟩
end

/-! ## Part 2. From one moment to the next one -/
section
variable {cf : Config.CompilerConfig} {N : Nat} {img : Nat → Nat} {p : X86.Asm.program} {X : X86.PMem} {u : ULay} {y : PLay} {t0 t t1 t' z : TFull} {n n' k' q x : Nat} {e : Event}
theorem there_of {b : Proc} (h : netAt u b x ≠ none) : Present u b x := Classical.byContradiction fun c => h (netAt_none c)
variable [End]
/-- **After an interrupt, when some program runs again**, and none has done anything in between: `trap` has run once.  What that means for who is awake -/
theorem Begun.once_ (Bg : Begun cf N img p X u y t0) (R : RunsT u t0 n t) (I : Interrupted u t e t1) (Q : Passes u Quiet t1 n' k' t') (big : n + n' < 2 ^ 64) (h' : t'.x.p.prog.isSome) :
    ∃ m m' o, Shown u t.x.p m ∧ Shown u t'.x.p m' ∧ Trap.Reached 0 X (Trap.image 0 img) m ∧ m.c ≠ 0 ∧ Once 0 m e.why o m' ∧ t'.x.p.port.wire = t.x.p.port.wire ++ o.filterMap onWire ∧
      (∀ q, q < 16 → (Up u t.x.p q ↔ Trap.awake 0 m q) ∧ (Noted u t.x.p q ↔ Trap.noted 0 m.h q)) ∧ ∀ q, q < 16 → (Up u t'.x.p q ↔ Trap.awake 0 m' q) ∧ (Noted u t'.x.p q ↔ Trap.noted 0 m'.h q) := by
  obtain ⟨f, ef⟩ := Option.isSome_iff_exists.1 I.prog
  obtain ⟨f', ef'⟩ := Option.isSome_iff_exists.1 h'
  obtain ⟨⟨m1, l, o, s0, c, c1, w, s0', c', Hs, i, P, M, M', wi, _⟩, _, _⟩ := Bg.between means_quiet R I Q big ef ef'
  obtain ⟨_, m, F, _⟩ := OneCpu.user_known Hs M.user
  obtain ⟨m', O, F', _⟩ := user_once Hs F i P M'.user
  exact ⟨m, m', w, M.shown F ef, M'.shown F' ef', F.reached, F.user.1 M.user, O, wi, fun q hq => M.up F hq, fun q hq => M'.up F' hq⟩
/-- a device has interrupted the process `q` -/
theorem Begun.device_change (Bg : Begun cf N img p X u y t0) (R : RunsT u t0 n t) {v : Nat} (I : Interrupted u t (.irq v) t1) (w : Who u t.x.p q) (low : t.x.p.ip.toNat < 2 ^ 47) (Q : Passes u Quiet t1 n' k' t') (big : n + n' < 2 ^ 64) (h' : t'.x.p.prog.isSome) :
    Change q (momentAt u t.x.p) (momentAt u t'.x.p) .device := by
  obtain ⟨m, m', o, Sh, Sh', Rc, nz, O, wi, U, U'⟩ := Bg.once_ R I Q big h'
  have r := (Sh.runs q).1 w
  have low' : m.r 16 < 2 ^ 47 := by rw [← Sh.cpu (by decide)]; exact low
  obtain ⟨es, mv, we⟩ := once_net Rc nz low' O (q := q) (M := Many.net m) (.inl ⟨⟨v, rfl⟩, rfl⟩)
  rcases mv with ⟨_, e1, rfl⟩ | ⟨e1, _⟩
  rotate_left
  · cases e1
  obtain ⟨a1, _, a3, _, _, _, _⟩ := O.marks Rc nz r
  have nE : ¬ Trap.Ended (Event.irq v).why m.r := Trap.Entry.irq_goes_on v low'
  have nD : ¬ Trap.Dozes (Event.irq v).why m.r := fun h => Trap.Entry.irq_ne v h.1
  have a3 := a3 nE nD
  have up := (U q w.1).1.2 (Trap.runs_awake Rc r)
  refine .device up (by show netAt u t'.x.p = netAt u t.x.p; rw [Sh.net, Sh'.net]; exact e1) (fun x hx ux => ?_) (fun x hx => ?_) (by show t'.x.p.port.wire = _; rw [wi, ← we]; exact List.append_nil _)
  · have pr := there_of hx
    have l := (Sh.there x).1 pr
    by_cases c : x = q
    · subst c; exact (U' _ pr.1).1.2 a3.1
    · exact (U' _ pr.1).1.2 ((a1 x c l).1 ((U _ pr.1).1.1 ux))
  · have pr := there_of hx
    have l := (Sh.there x).1 pr
    refine ⟨fun ux => ?_, ?_⟩
    · by_cases c : x = q
      · subst c; exact (U' _ pr.1).2.2 (a3.2 ((U _ pr.1).2.1 ux))
      · exact (U' _ pr.1).2.2 ((a1 x c l).2 ((U _ pr.1).2.1 ux))
    · show count u t'.x.p x = count u t.x.p x
      rw [Sh'.num_ pr.1, Sh.num_ pr.1]
      exact O.frames_same Rc nz l (.inr ⟨Trap.beat_iff.1 (Trap.Entry.beat_irq v), low'⟩)
/-- **a call of the kernel**: in `t` the process `q` is about to execute `int 128`, and in `y1` it has done that -/
theorem Begun.call_change (Bg : Begun cf N img p X u y t0) (R : RunsT u t0 n t) (h : t.x.p.prog.isSome) (w : Who u t.x.p q) (cs : (look (tables t.x.p) t.x.p).calls) (low : (t.x.p.ip + 2).toNat < 2 ^ 47) {y1 : TFull} {d : Uart} (g : TStep t (some y1)) (ow : Trap.Entry.Port.Own t.x.p.port d)
    (e1 : y1.x.p = { t.x.p with ip := t.x.p.ip + 2, port := d }) (I : Interrupted u y1 (.int 128) t1) (Q : Passes u Quiet t1 n' k' t') (big : n + n' < 2 ^ 64) (h' : t'.x.p.prog.isSome) : Change q (momentAt u t.x.p) (momentAt u t'.x.p) .call := by
  have R1 := runsT_prog R h g
  have Du := Bg.called_due R (by omega) h w cs low e1
  obtain ⟨m, m', o, Sh, Sh', Rc, nz, O, wi, U, U'⟩ := Bg.once_ R1 I Q big h'
  obtain ⟨es, mv, we⟩ := Bg.due R1 (by omega) I.prog Sh Rc nz Du O
  obtain ⟨_, st⟩ := mv.resolve_left fun h => by obtain ⟨⟨_, e⟩, _⟩ := h; cases e
  have w1 : Who u y1.x.p q := by rw [e1]; exact w
  have r := (Sh.runs q).1 w1
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := O.marks Rc nz r
  -- the words of the kernel are the same in `t` and `y1`
  have kw : ∀ i, kword u y1.x.p i = kword u t.x.p i := fun i => by rw [e1]
  have U0 : ∀ q, q < 16 → (Up u t.x.p q ↔ Trap.awake 0 m q) ∧ (Noted u t.x.p q ↔ Trap.noted 0 m.h q) := fun q hq => by
    have := U q hq; unfold Up Noted at this; rw [kw] at this; exact this
  have pr1 : ∀ {x}, Present u t.x.p x → live 0 m.h x := fun {x} pr => (Sh.there x).1 (by unfold Present at pr ⊢; rw [kw]; exact pr)
  obtain ⟨q', w', one, nq⟩ := Bg.runner R (by omega) h
  obtain rfl := one q w
  have wr : t'.x.p.port.wire = t.x.p.port.wire ++ es.filterMap onWire := by rw [wi, we, e1]; exact congrArg (· ++ _) ow.wire
  have r0 : m.r 0 = (t.x.p.st.g 0).toNat := by have := Sh.reg rax; rw [e1] at this; exact this.symm
  have r16 : m.r 16 = (t.x.p.ip + 2).toNat := by have := Sh.cpu (i := 16) (by decide); rw [← this, e1]; rfl
  have r5 : m.r 5 = (t.x.p.st.g 5).toNat := by have := Sh.reg 5; rw [e1] at this; exact this.symm
  have r4 : m.r 4 = (t.x.p.st.g 4).toNat := by have := Sh.reg 4; rw [e1] at this; exact this.symm
  have cn : ∀ {x}, x < 16 → count u t.x.p x = Trap.frames 0 m.h x := fun {x} hx => by rw [← Sh.num_ hx]; unfold count; rw [kw]
  have rds : ∀ a : Word, (look (tables t.x.p) t.x.p).rd a = (Trap.sees 0 m q a.toNat .read).isSome := fun a => by
    have := congrFun (congrArg Solo.View.rd (Sh.look (Bg.fit R1 (by omega) I.prog).1 r)) a
    rw [show (look (tables y1.x.p) y1.x.p).rd = (look (tables t.x.p) t.x.p).rd by rw [e1]; rfl] at this
    exact this
  obtain ⟨b1, b2, b3, b4⟩ := O.shares Rc nz r (by rw [r16]; exact low)
  have g0 : (look (tables t.x.p) t.x.p).st.g 0 = t.x.p.st.g 0 := rfl
  refine .call ((U0 q w.1).1.2 (Trap.runs_awake Rc r)) nq cs (by show Many.Step (netAt u t.x.p) q es (netAt u t'.x.p); rw [Sh'.net]; exact st) wr ⟨fun x ne hx => ?_, fun x hx hx' => ?_, fun n6 n10 => ?_, fun g10 nt => ?_, fun x Ra Rb ne ha hb l => ?_, fun g12 x ne to hx => ?_, fun g16 z' x ne to hx => ?_, fun x ne hx => ?_, fun x hx hx' => ?_, fun nr => ?_, fun g1 h5 new near few => ?_, fun g00 h5 h4 rd free => ?_⟩
  · have pr := there_of hx
    have := a1 x ne (pr1 pr)
    exact ⟨fun h => (U' x pr.1).1.2 (this.1 ((U0 x pr.1).1.1 h)), fun h => (U' x pr.1).2.2 (this.2 ((U0 x pr.1).2.1 h))⟩
  · have pr' := there_of hx'
    refine (U' x pr'.1).1.2 (a2 x (fun l => ?_) ((Sh'.there x).1 pr'))
    have := (Sh.there x).2 l
    have : Present u t.x.p x := by unfold Present at this ⊢; rw [kw] at this; exact this
    exact absurd (show netAt u t.x.p x = none from hx) (by rw [netAt_some this]; nofun)
  · have n6 : t.x.p.st.g 0 ≠ 6 := n6
    have n10 : t.x.p.st.g 0 ≠ 10 := n10
    have a := a3 (fun E => by
      have n6 : m.r 0 ≠ 6 := fun e => n6 (BitVec.eq_of_toNat_eq (by rw [← r0, e]; rfl))
      have E : (2 ≤ 0 ∧ 0 ≠ 3) ∨ 2 ^ 47 ≤ m.r 16 ∨ 0 = 0 ∧ m.r 0 = 6 := E
      omega) fun D => n10 (BitVec.eq_of_toNat_eq (by rw [← r0, D.2.1]; rfl))
    exact ⟨(U' q w.1).1.2 a.1, fun h => (U' q w.1).2.2 (a.2 ((U0 q w.1).2.1 h))⟩
  · have g10 : t.x.p.st.g 0 = 10 := g10
    exact (U' q w.1).1.2 (a4 ⟨rfl, by rw [r0, g10]; rfl, by rw [r16]; exact low⟩ ((U0 q w.1).2.1 nt))
  · have pa := there_of (show netAt u t.x.p x ≠ none by rw [show netAt u t.x.p x = _ from ha]; nofun)
    have pb := there_of (show netAt u t'.x.p x ≠ none by rw [show netAt u t'.x.p x = _ from hb]; nofun)
    have la : Ra.len = Trap.len 0 m.h x := by
      have : netAt u t.x.p x = some Ra := ha
      rw [netAt_some pa] at this
      cases this
      rw [← Sh.len pa.1]; show winLen u t.x.p x = _; unfold winLen; rw [kw]
    have lb : Rb.len = Trap.len 0 m'.h x := by
      have : netAt u t'.x.p x = some Rb := hb
      rw [netAt_some pb] at this
      cases this
      exact Sh'.len pb.1
    have a := a5 x ne (pr1 pa) (by rw [← la, ← lb]; exact l)
    exact ⟨(U' x pa.1).1.2 a.1, fun h => (U' x pa.1).2.2 (a.2 ((U0 x pa.1).1.1 h))⟩
  · have g12 : t.x.p.st.g 0 = 12 := g12
    have pr := there_of hx
    have to : m.r 5 = x := r5.trans to
    have a := a6 rfl (by rw [r0, g12]; rfl) (by rw [r16]; exact low) (by rw [to]; exact pr1 pr)
    rw [to] at a
    exact ⟨(U' x pr.1).1.2 (a.elim And.left And.right), fun h => (U' x pr.1).2.2 (a.elim And.right fun n => absurd ((U0 x pr.1).1.1 h) n.1)⟩
  · have g16 : t.x.p.st.g 0 = 16 := g16
    have pr := there_of hx
    have to : m.r 5 % 16 = x := (congrArg (· % 16) r5).trans to
    obtain ⟨T', hT', z'⟩ := z'
    have pq := there_of (show netAt u t'.x.p q ≠ none by rw [show netAt u t'.x.p q = _ from hT']; nofun)
    have z : Trap.reg 0 m' q 0 = 0 := by
      have : netAt u t'.x.p q = some T' := hT'
      rw [netAt_some pq] at this
      cases this
      have z' : OneCpu.W (regOf u t'.x.p q 0) = 0 := z'
      have := congrArg BitVec.toNat z'
      rw [OneCpu.W_nat (regOf_lt ..)] at this
      rw [← Sh'.regs ((Sh'.there q).1 pq) (by decide)]; exact this
    have a := a7 rfl (by rw [r0, g16]; rfl) (by rw [r16]; exact low) z (by rw [to]; exact pr1 pr)
    rw [to] at a
    exact ⟨(U' x pr.1).1.2 (a.elim And.left And.right), fun h => (U' x pr.1).2.2 (a.elim And.right fun n => absurd ((U0 x pr.1).1.1 h) n.1)⟩
  · have pr := there_of hx
    show count u t'.x.p x = count u t.x.p x
    rw [Sh'.num_ pr.1, cn pr.1]
    exact O.frames_same Rc nz (pr1 pr) (.inl fun h => ne (Many.runs_one Rc r h))
  · have pr' := there_of hx'
    show count u t'.x.p x ≤ 5
    rw [Sh'.num_ pr'.1]
    refine b1 x (fun l => ?_) ((Sh'.there x).1 pr')
    have := (Sh.there x).2 l
    have : Present u t.x.p x := by unfold Present at this ⊢; rw [kw] at this; exact this
    exact absurd (show netAt u t.x.p x = none from hx) (by rw [netAt_some this]; nofun)
  · show count u t'.x.p q ≤ count u t.x.p q
    rw [Sh'.num_ w.1, cn w.1]
    have nr : t.x.p.st.g 0 = 0 ∨ t.x.p.st.g 0 = 2 ∨ t.x.p.st.g 0 = 3 ∨ t.x.p.st.g 0 = 7 ∨ t.x.p.st.g 0 = 8 ∨ t.x.p.st.g 0 = 10 ∨ t.x.p.st.g 0 = 11 ∨ t.x.p.st.g 0 = 12 ∨ t.x.p.st.g 0 = 13 ∨ t.x.p.st.g 0 = 14 ∨ t.x.p.st.g 0 = 15 ∨ t.x.p.st.g 0 = 16 := nr
    exact b2 (by rw [r0]; rcases nr with h | h | h | h | h | h | h | h | h | h | h | h <;> rw [h] <;> decide)
  · have g1 : t.x.p.st.g 0 = 1 := g1
    have m0 : m.r 0 = 1 := by rw [r0, g1]; rfl
    obtain ⟨xa, x1, x2, x3⟩ := near
    obtain ⟨z, le⟩ := b3 m0 (by rw [r5]; exact h5) (by rw [r5]; exact Option.not_isSome_iff_eq_none.1 (by rw [show (Trap.sees 0 m q (t.x.p.st.g 5).toNat .read).isSome = _ from (rds _).symm]; rw [show (look (tables t.x.p) t.x.p).rd (t.x.p.st.g 5) = false from new]; decide))
      ⟨xa.toNat, .read, x1, by rw [r5]; exact x2, fun h => by have := (rds xa).symm.trans x3; rw [h] at this; cases this⟩
      (few.imp (fun h => by have h : count u t.x.p q + 1 ≤ 12 := h; rw [cn w.1] at h; exact h) fun ⟨h, h'⟩ => ⟨by have h : count u t.x.p q + 1 ≤ 76 := h; rw [cn w.1] at h; exact h, fun x ne l => by
        have pr : Present u t.x.p x := by have := (Sh.there x).2 l; unfold Present at this ⊢; rw [kw] at this; exact this
        have h : count u t.x.p x ≤ 12 := h' x ne (by show netAt u t.x.p x ≠ none; rw [netAt_some pr]; nofun)
        rw [cn pr.1] at h; exact h⟩)
    refine ⟨?_, by show count u t'.x.p q ≤ count u t.x.p q + 1; rw [Sh'.num_ w.1, cn w.1]; exact le⟩
    obtain ⟨_, h⟩ := st.call1 nq cs g1
    have pr' : Present u t'.x.p q := there_of (by rw [Sh'.net]; rcases h with ⟨_, h⟩ | ⟨_, _, h⟩ <;> rw [h, Many.put_same] <;> nofun)
    exact ⟨_, netAt_some pr', by show OneCpu.W (regOf u t'.x.p q 0) = 0; rw [Sh'.regs ((Sh'.there q).1 pr') (by decide), z]; rfl⟩
  · have g00 : t.x.p.st.g 0 = 0 := g00
    have m0 : m.r 0 = 0 := by rw [r0, g00]; rfl
    have y4 : Trap.sees 0 m q (m.r 4) ≠ none := fun h => by
      rw [r4] at h
      have := (rds (t.x.p.st.g 4)).symm.trans rd
      rw [h] at this; cases this
    obtain ⟨i, i16, no⟩ := free
    have lt := b4 m0 (by rw [r5]; exact h5) (by rw [r4]; exact h4) y4 ⟨i, i16, fun l => by
      have := (Sh.there i).2 l
      have : Present u t.x.p i := by unfold Present at this ⊢; rw [kw] at this; exact this
      exact absurd (show netAt u t.x.p i = none from no) (by rw [netAt_some this]; nofun)⟩
    obtain ⟨_, h⟩ := st.call0 nq cs g00
    have pr' : Present u t'.x.p q := there_of (by
      rw [Sh'.net]
      rcases h with ⟨i, _, no, _, h⟩ | ⟨_, _, _, h⟩
      · have ne : q ≠ i := fun e => by rw [← e, nq] at no; cases no
        rw [h, Many.put_ne ne, Many.put_same]; nofun
      · rw [h, Many.put_same]; nofun)
    refine ⟨_, netAt_some pr', ?_⟩
    show (OneCpu.W (regOf u t'.x.p q 0)).toNat < 16
    rw [Sh'.regs ((Sh'.there q).1 pr') (by decide), OneCpu.W_nat (by omega)]; exact lt
/-- **an instruction of a program** -/
theorem Begun.op_change (Bg : Begun cf N img p X u y t0) (R : RunsT u t0 n t) (big : n < 2 ^ 64) (h : t.x.p.prog.isSome) (w : Who u t.x.p q) {any o nx st ip} (e1 : (look (tables t.x.p) t.x.p).next = some (o, nx))
    (e : exec ⟨(look (tables t.x.p) t.x.p).rd, (look (tables t.x.p) t.x.p).wr, any⟩ nx o (look (tables t.x.p) t.x.p).st = some (st, ip)) (Wi : Within t t') (D : Did (tables t.x.p) t.x.p st ip t'.x.p) : Change q (momentAt u t.x.p) (momentAt u t'.x.p) .op := by
  obtain ⟨⟨q1, w1, s⟩, we⟩ := Bg.op_net R big h e1 e Wi D
  obtain ⟨q', w', one, nq⟩ := Bg.runner R big h
  obtain rfl := one q w
  obtain rfl := one q1 w1
  have kw := Bg.kwords R big h D
  obtain ⟨f, ef⟩ := Option.isSome_iff_exists.1 h
  have up : Up u t.x.p q1 := by
    obtain ⟨⟨m1, l, o, s0, c, _, _, _, Hs, _, M, _, _⟩, _, _⟩ := Bg.later means_quiet R .nil (by omega) ef ef
    obtain ⟨_, m, F, _⟩ := OneCpu.user_known Hs M.user
    exact (M.up F w.1).1.2 (Trap.runs_awake F.reached (((M.shown F ef).runs _).1 w))
  have k : ∀ {x}, netAt u t.x.p x ≠ none → kword u t'.x.p (131125 + x) = kword u t.x.p (131125 + x) := fun {x} hx => kw _ (by have := (there_of hx).1; omega) (.inr (by omega))
  refine .op up nq (fun c => by rw [show (look (tables t.x.p) t.x.p).next = none from Solo.View.calls_next c] at e1; cases e1) s (fun x hx h => ?_) (fun x hx => ⟨fun h => ?_, ?_⟩) we
  · show Trap.Fit _; rw [k hx]; exact h
  · show _ = _; rw [k hx]; exact h
  · exact kw (131447 + x) (by have := (there_of hx).1; omega) (.inr (by omega))

/-! ## Part 3. Whoever is awake has its turn -/
omit [End] in
theorem bits_near {m1 : Trap.Mach} {l : List Round} {o : List Trap.Io} {s0 c : Cpu} {f : Word} (M : Mirror X u t.x.p f c) (Hs : Hist u 0 X (Trap.image 0 img) pc m1 l o (.code s0 c)) (pr : Present u t.x.p q) (up : Up u t.x.p q) (ne : t.x.p.cr3 ≠ topOf u t.x.p q) :
    topOf u t.x.p q = OneCpu.W (cr3 0 c.h q * 4096) ∧ cr3 0 c.h q * 4096 < 2 ^ 64 ∧ Near 0 X (Trap.image 0 img) c e q (cr3 0 c.h q * 4096) 1 := by
  obtain ⟨lv, et⟩ := M.there pr.1 pr.2
  have small := Trap.Entry.UserCode.root_small Hs M.user lv
  refine ⟨et, small, near_other M.user lv ?_ fun e => ne ?_⟩
  · have := up; unfold Up at this; rw [M.bits pr.1] at this; exact this
  · rw [et]; exact BitVec.eq_of_toNat_eq (by rw [M.same.cr3, e, OneCpu.W_nat small])
/-- **A process that is awake while another one runs has its turn after at most 15 others**, whatever interrupts that one, and whatever the others are and do; and the kernel neither comes to its end nor halts before -/
theorem Begun.awaits_up (Bg : Begun cf N img p X u y t0) (R : RunsT u t0 n t) (I : Interrupted u t e t1) (pr : Present u t.x.p q) (up : Up u t.x.p q) (ne : t.x.p.cr3 ≠ topOf u t.x.p q) : Awaited u y n q 15 t1 := by
  have sp : Spares u t.x.p e q := .inl ne
  have el := fun {n' k' t'} (Q : Passes u (Idle u (· = q)) t1 n' k' t') (big : n + n' < 2 ^ 64) => Bg.elsewhere_ R I pr sp Q big
  obtain ⟨f, ef⟩ := Option.isSome_iff_exists.1 I.prog
  refine ⟨fun {n' k' t'} Q big => ⟨fun E => ?_, fun h => ?_⟩, fun {n' k' t'} Q big => ?_⟩
  · -- it doesn't come to its end
    have Q := el Q big
    have R1 := runsT_prog R I.prog I.1
    obtain ⟨Ck, hi, B, Rm, F, Fi, s, H, n0⟩ := Bg
    obtain ⟨m1, l, o, s0, c, c1, Hs, i, M, _, F1⟩ := follow_event Ck hi B means_elsewhere (tlb_runs Ck hi B Rm F Fi s H n0 R (by omega)).1 ef I.2 (Q.paths Ck hi B Rm F Fi s H n0 R1 (by omega)) (by omega)
    cases F1 with
    | user K _ _ _ I' _ _ => exact absurd (I'.safe B.user_).2.choose_spec (ended_stops B.stop E)
    | io K _ on_ D _ _ => exact absurd (D.safe B.io B.tab K.calm.cr3 on_).2.choose_spec (ended_stops B.stop E)
    | kern K H' Al =>
      obtain ⟨h, g⟩ := K.stops Ck hi B (by omega) E.2 H'
      obtain ⟨et, small, Ne⟩ := bits_near (e := e) M Hs pr up ne
      rw [et, OneCpu.W_nat small] at Al
      exact user_soon_awaited Hs i Ne Al g
  · obtain ⟨m1, l, o, s0, c, c1, f', o', s0', s', ob, ph, Hs, i, M, Al, g, r⟩ := Bg.halts_says means_elsewhere R I (el Q big) big h
    obtain ⟨et, small, Ne⟩ := bits_near (e := e) M Hs pr up ne
    rw [et, OneCpu.W_nat small] at Al
    exact user_soon_restless Hs i Ne Al g (List.mem_append.2 (.inr r))
  · have run : ∀ {n' k' t'}, Passes u (Idle u (· = q)) t1 n' k' t' → n + n' < 2 ^ 64 → t'.x.p.prog.isSome → k' ≤ 15 ∧ (k' = 15 → Who u t'.x.p q) := fun {n' k' t'} Q big h => by
      obtain ⟨f', ef'⟩ := Option.isSome_iff_exists.1 h
      obtain ⟨⟨m1, l, o, s0, c, c1, w, s0', c', Hs, i, P, M, M', _⟩, _, _⟩ := Bg.between means_elsewhere R I (el Q big) big ef ef'
      obtain ⟨et, small, Ne⟩ := bits_near (e := e) M Hs pr up ne
      rw [et, OneCpu.W_nat small] at P
      obtain ⟨a, b⟩ := user_soon Hs i Ne P M'.user
      refine ⟨by omega, fun h15 => ?_⟩
      obtain ⟨p1, e1⟩ := Bg.stays_ R I pr sp (el Q big) big h
      refine Bg.who_ (Q.runs (runsT_prog R I.prog I.1)) big h p1 ?_
      rw [e1, et]; exact BitVec.eq_of_toNat_eq (by rw [M'.same.cr3, b (by omega), OneCpu.W_nat small])
    induction Q with
    | nil => exact ⟨Nat.zero_le _, fun h => by cases h⟩
    | @snoc n1 k1 y1 z Q ne g co ih =>
      cases ez : z.x.p.prog with
      | some fz => obtain ⟨a, b⟩ := run (Q.snoc ne g co) big (by rw [ez]; rfl); exact ⟨a, fun h _ => b h⟩
      | none =>
        rw [begins_none ez]
        exact ⟨(ih (by omega)).1, fun _ h => by cases h⟩
/-- **... and a program that asks to sleep although something has happened** goes on: until it runs again, the kernel neither comes to its end nor halts -/
theorem Begun.noted_open (Bg : Begun cf N img p X u y t0) (R : RunsT u t0 n t) (I : Interrupted u t (.int 128) t1) (w : Who u t.x.p q) (low : t.x.p.ip.toNat < 2 ^ 47) (g10 : t.x.p.st.g rax = 10) (nt : Noted u t.x.p q) (Q : Passes u Quiet t1 n' k' t') (big : n + n' < 2 ^ 64) : ¬ Ended t'.x.p ∧ ¬ Halted y t'.x.p := by
  obtain ⟨f, ef⟩ := Option.isSome_iff_exists.1 I.prog
  have near : ∀ {m1 l o s0 c} {f : Word}, Mirror X u t.x.p f c → Hist u 0 X (Trap.image 0 img) pc m1 l o (.code s0 c) → Near 0 X (Trap.image 0 img) c (.int 128) q c.cr3 0 := fun {m1 l o s0 c f} M Hs => by
    obtain ⟨lv, et⟩ := M.there w.1 w.2.1
    have small := Trap.Entry.UserCode.root_small Hs M.user lv
    refine near_noted M.user rfl (by have := M.same.regs rax; rw [g10] at this; exact this.symm) (M.ip ▸ low) lv ?_ ?_
    · rw [← M.same.cr3, show t.x.p.cr3 = topOf u t.x.p q from (who_top w).symm, et, OneCpu.W_nat small]
    · have := nt; unfold Noted at this; rw [M.bits w.1] at this; exact this
  have Q := Q.imp (P' := Elsewhere t.x.p.cr3) fun _ _ h => h.elim
  refine ⟨fun E => ?_, fun h => ?_⟩
  · have R1 := runsT_prog R I.prog I.1
    obtain ⟨Ck, hi, B, Rm, F, Fi, s, H, n0⟩ := Bg
    obtain ⟨m1, l, o, s0, c, c1, Hs, i, M, _, F1⟩ := follow_event Ck hi B means_elsewhere (tlb_runs Ck hi B Rm F Fi s H n0 R (by omega)).1 ef I.2 (Q.paths Ck hi B Rm F Fi s H n0 R1 (by omega)) (by omega)
    cases F1 with
    | user K _ _ _ I' _ _ => exact absurd (I'.safe B.user_).2.choose_spec (ended_stops B.stop E)
    | io K _ on_ D _ _ => exact absurd (D.safe B.io B.tab K.calm.cr3 on_).2.choose_spec (ended_stops B.stop E)
    | kern K H' Al =>
      obtain ⟨h, g⟩ := K.stops Ck hi B (by omega) E.2 H'
      rw [M.same.cr3] at Al
      exact user_soon_awaited Hs i (near M Hs) Al g
  · obtain ⟨m1, l, o, s0, c, c1, f', o', s0', s', ob, ph, Hs, i, M, Al, g, r⟩ := Bg.halts_says means_elsewhere R I Q big h
    rw [M.same.cr3] at Al
    exact user_soon_restless Hs i (near M Hs) Al g (List.mem_append.2 (.inr r))
end
/-! ## Part 4. What is always true -/
section
variable {cf : Config.CompilerConfig} {N : Nat} {img : Nat → Nat} {p : X86.Asm.program} {X : X86.PMem} {u : ULay} {y : PLay} {t0 t t1 t' z : TFull} {n n' n1 k' q x K : Nat} {e : Event} {r : Nat → TFull} {k : Nat → What} {i : Nat}
variable [End]
/-- while a program runs, there are no steps of the kernel alone -/
theorem quiet_same (P : Passes u Quiet z n' k' t') (h : z.x.p.prog.isSome) : t' = z := by
  induction P with
  | nil => rfl
  | snoc _ _ _ co ih => subst ih; exact (co h).elim
/-- the program that runs does what is known -/
theorem Begun.known_all (Bg : Begun cf N img p X u y t0) (R : RunsT u t0 n t) (h : t.x.p.prog.isSome) (S : Many.Safe (netAt u t.x.p)) (O : Obey u t n' t') (big : n + n' < 2 ^ 64) (h' : t'.x.p.prog.isSome) : RunsT u t0 (n + n') t' ∧ (look (tables t'.x.p) t'.x.p).Known := by
  have R1 := O.runs Bg R big
  obtain ⟨es, a, _⟩ := (Bg.where_ R h S O big).settle Bg big h'
  obtain ⟨q, _, _, nq⟩ := Bg.runner R1 big h'
  exact ⟨R1, S _ _ a q _ nq⟩
omit [End] in
/-- a call of a program that is known leaves it in the lower half -/
theorem call_low {s : Solo.View} (K : s.Known) (cs : s.calls) : (s.ip + 2).toNat < 2 ^ 47 := by
  rcases K.2 with ⟨o, nx, e, _⟩ | ⟨_, h⟩
  · rw [Solo.View.calls_next cs] at e; cases e
  · exact h
omit [End] in
theorem not_wild {s : Solo.View} (K : s.Known) (no : ∀ any o nx, s.next = some (o, nx) → exec ⟨s.rd, s.wr, any⟩ nx o s.st = none) (nc : ¬ s.calls) : False := by
  rcases K.2 with ⟨o, nx, e, ex⟩ | h
  · have := ex ⟨false, false, false, false⟩
    rw [no _ o nx e] at this; cases this
  · exact nc h.1
/-- **Whatever every change keeps is always true**, whenever a program runs, on every run on which all programs do what their instructions say -/
theorem Begun.holds (Bg : Begun cf N img p X u y t0) (R : RunsT u t0 n t) (h : t.x.p.prog.isSome) (S : Many.Safe (netAt u t.x.p)) {I : Moment → Prop} (i0 : I (momentAt u t.x.p)) (keep : ∀ {a b q d}, I a → Change q a b d → I b) (O : Obey u t n' t') :
    n + n' < 2 ^ 64 → ∀ {n2 k2 t2}, Passes u Quiet t' n2 k2 t2 → n + n' + n2 < 2 ^ 64 → t2.x.p.prog.isSome → I (momentAt u t2.x.p) := by
  induction O with
  | nil => intro _ n2 k2 t2 P _ h2; rw [quiet_same P h]; exact i0
  | @kernel n1 y1 z1 O ne pn g ih =>
    intro big n2 k2 t2 P big2 h2
    have P1 := (Passes.nil (u := u) (P := Quiet) (t1 := y1)).snoc ne g fun a => by rw [pn] at a; cases a
    exact ih (by omega) (P1.trans P) (by omega) h2
  | @device n1 y1 z1 v O I ih =>
    intro big n2 k2 t2 P big2 h2
    obtain ⟨R1, Kn⟩ := Bg.known_all R h S O big I.prog
    obtain ⟨q, wq, _, _⟩ := Bg.runner R1 big I.prog
    exact keep (ih big .nil big I.prog) (Bg.device_change R1 I wq Kn.1 P big2 h2)
  | @op n1 y1 z1 T any o nx st ip O pr L e1 e2 W D ih =>
    intro big n2 k2 t2 P big2 h2
    rw [quiet_same P W.prog]
    obtain ⟨R1, _⟩ := Bg.known_all R h S O big pr
    obtain rfl := (Bg.fit R1 big pr).2.1 T L
    obtain ⟨q, wq, _, _⟩ := Bg.runner R1 big pr
    exact keep (ih big .nil big pr) (Bg.op_change R1 big pr wq e1 e2 W D)
  | @call n1 y1 y2 z1 T d O pr L cs g ow e1 I ih =>
    intro big n2 k2 t2 P big2 h2
    obtain ⟨R1, Kn⟩ := Bg.known_all R h S O big pr
    obtain rfl := (Bg.fit R1 big pr).2.1 T L
    obtain ⟨q, wq, _, _⟩ := Bg.runner R1 big pr
    exact keep (ih big .nil big pr) (Bg.call_change R1 pr wq cs (call_low Kn cs) g ow e1 I P big2 h2)
  | @wild n1 y1 z1 T O pr L no nc g ih =>
    intro big
    obtain ⟨R1, Kn⟩ := Bg.known_all R h S O big pr
    obtain rfl := (Bg.fit R1 big pr).2.1 T L
    exact (not_wild Kn no nc).elim

/-! ## Part 5. The theorem -/
/-- **One step of a run on which every program does what its instructions say**, and what it is: the kernel's, or one of the program that runs, as in InTime.lean (`Move`) -/
inductive DoesAll (u : ULay) (a z : TFull) : What → Prop
  | kernel : ¬ Ended a.x.p → a.x.p.prog = none → TStep a (some z) → DoesAll u a z .other
  | prog {q : Nat} {k : What} : Who u a.x.p q → k ≠ .other → Move u q a z k → DoesAll u a z k
/-- **An endless run on which every program does what its instructions say**; `k i`: what the step from `r i` to `r (i + 1)` is.  `n`: how often `user` had been entered before; when that has happened 2^64 times, nothing is said any more -/
def Everybody (u : ULay) (n : Nat) (r : Nat → TFull) (k : Nat → What) : Prop := ∀ i, n + ent u (procs r) i < 2 ^ 64 → DoesAll u (r i) (r (i + 1)) (k i)
omit [End] in
open Classical in
/-- what the step is for the process `q`: `other` if it doesn't run -/
noncomputable def mine (u : ULay) (r : Nat → TFull) (k : Nat → What) (q i : Nat) : What := if Here u q (r i) then k i else .other
omit [End] in
/-- **The devices do their part, for everybody**: the port sends what it is given; the timer ends each turn some time; and devices interrupt each program at most `K` times between two of its calls.  `n`: as in `Everybody` -/
structure Devices (u : ULay) (y : PLay) (K n : Nat) (r : Nat → TFull) (k : Nat → What) : Prop where
  kindly : Kindly y (procs r)
  ticks : ∀ q, TicksTo u q n r
  slow : ∀ q, Slow K (mine u r k q)
/-- such a run, up to some moment, is one as in `ManyRuns.lean` -/
theorem Everybody.obey (O : Obey u t n1 (r 0)) (E : Everybody u (n + n1) r k) : ∀ i, n + n1 + ent u (procs r) i < 2 ^ 64 → Obey u t (n1 + ent u (procs r) i) (r i) := fun i => by
  induction i with
  | zero => exact fun _ => O
  | succ i ih =>
    intro big
    have e1 : ent u (procs r) (i + 1) = ent u (procs r) i + entries u (r i).x.p := rfl
    have O1 := ih (by omega)
    have M := E i (by omega)
    generalize k i = ki at M
    cases M with
    | kernel ne pn g => rw [e1, ← Nat.add_assoc]; exact O1.kernel ne pn g
    | prog wq no M =>
      rw [e1, entries_none (M.prog no), Nat.add_zero]
      cases M with
      | other _ _ _ => exact absurd rfl no
      | device _ I => exact O1.device I
      | op a _ b c d e g => exact O1.op a b c d e g
      | call a _ b c d e g I => exact O1.call a b c d e g I
      | wild a _ b c d e => exact O1.wild a b c d e
/-- while a program executes an instruction, it is the one that runs -/
theorem Begun.within_who (Bg : Begun cf N img p X u y t0) (R : RunsT u t0 n t) (big : n < 2 ^ 64) (h : t.x.p.prog.isSome) (wh : Who u t.x.p x) (W : Within t t') : Who u t'.x.p x := by
  obtain ⟨f, ef⟩ := Option.isSome_iff_exists.1 h
  obtain ⟨f', ef'⟩ := Option.isSome_iff_exists.1 W.prog
  obtain ⟨⟨m1, l, o', s0, c, wx, s0', c', Hs, P, M, M', _⟩, _, _⟩ := Bg.later means_goes R W.passes (by omega) ef ef'
  obtain ⟨_, m, F, _⟩ := OneCpu.user_known Hs M.user
  obtain ⟨m', F', r', _⟩ := Trap.Entry.UserCode.user_alone Hs F M.user (((M.shown F ef).runs x).1 wh) P.along M'.user
  exact ((M'.shown F' ef').runs x).2 r'
theorem one_idle (pr : t.x.p.prog.isSome) (nw : ¬ Who u t.x.p q) (g : TStep t (some z)) : Passes u (Idle u (· = q)) t 0 0 z := by
  have pn : ¬ t.x.p.prog = none := fun e => by rw [e] at pr; cases pr
  have := (Passes.nil (u := u) (P := Idle u (· = q)) (t1 := t)).snoc (fun E => pn E.1) g fun _ => fun q' e w => nw (e ▸ w)
  rwa [if_neg (fun x => pn x.1), show begins t.x.p z.x.p = 0 from if_neg (fun x => pn x.1)] at this
theorem Begun.within_idle (Bg : Begun cf N img p X u y t0) (R : RunsT u t0 n t) (big : n < 2 ^ 64) (h : t.x.p.prog.isSome) (wh : Who u t.x.p x) (ne : q ≠ x) (W : Within t t') : Passes u (Idle u (· = q)) t 0 0 t' := by
  induction W with
  | nil => exact .nil
  | @snoc y1 z P g pr c ih =>
    refine ih.trans (one_idle P.prog (fun w => ne ?_) g)
    obtain ⟨x', _, one, _⟩ := Bg.runner (Bg.within R big P).1 big P.prog
    exact (one q w).trans (one x (Bg.within_who R big h wh P)).symm
/-- for each process the others do what the machine allows -/
theorem Everybody.spans (Bg : Begun cf N img p X u y t0) (Rs : ∀ {i}, n + ent u (procs r) i < 2 ^ 64 → RunsT u t0 (n + ent u (procs r) i) (r i)) (E : Everybody u n r k) : Spans u q n r := fun i big ne nq => by
  have M := E i big
  generalize k i = ki at M
  cases M with
  | kernel _ pn g => exact ⟨fun _ => g, fun h => by rw [pn] at h; cases h⟩
  | @prog x _ wq no M =>
    have pr := M.prog no
    refine ⟨fun h => (by rw [h] at pr; cases pr), fun _ => ?_⟩
    have nq := nq pr
    cases M with
    | other => exact absurd rfl no
    | device _ I => exact one_idle pr nq I.1
    | op _ _ _ _ _ W _ => exact Bg.within_idle (Rs big) big pr wq (fun e => nq (e ▸ wq)) W
    | @call y1 _ _ _ _ _ _ g _ e I =>
      have := (one_idle pr nq g).trans (one_idle (q := q) I.prog (fun w => nq (by rw [e] at w; exact w)) I.1)
      exact this
    | wild _ _ _ _ _ g => exact one_idle pr nq g
/-- what a step is, in words of `Fair.lean` -/
def deed : What → Deed
  | .other => .none
  | .device => .device
  | .op => .op
  | .call => .call
  | .wild => .op
omit [End] in
theorem devices_devs {g : Nat → What} {a : Nat} : ∀ x, devices (fun i => deed (g i)) (a + x) = devices (fun i => deed (g i)) a + devs g a x
  | 0 => rfl
  | x + 1 => by
    show devices (fun i => deed (g i)) (a + x) + (if deed (g (a + x)) = .device then 1 else 0) = _ + (devs g a x + if g (a + x) = .device then 1 else 0)
    rw [devices_devs x, Nat.add_assoc]
    congr 2
    cases g (a + x) <;> rfl
/-- **The runs of the kernel are fair**: from a moment at which a program runs, on an endless run on which every program does what its instructions say, and the devices do their part, the processes are as `Fair.lean` has them.  A turn is an entry of `user` -/
theorem Begun.fair (Bg : Begun cf N img p X u y t0) (R : RunsT u t0 n t) (h : t.x.p.prog.isSome) (S : Many.Safe (netAt u t.x.p)) (O : Obey u t n1 (r 0)) (E : Everybody u (n + n1) r k) (D : Devices u y K (n + n1) r k) :
    Fair K (2 ^ 64 - 1 - (n + n1)) (fun i => momentAt u (r i).x.p) (fun i q => Here u q (r i)) (fun q i => deed (mine u r k q i)) (ent u (procs r)) := by
  have known : ∀ {i}, n + n1 + ent u (procs r) i < 2 ^ 64 → (r i).x.p.prog.isSome → RunsT u t0 (n + n1 + ent u (procs r) i) (r i) ∧ (look (tables (r i).x.p) (r i).x.p).Known := fun {i} big pr => by
    have := Bg.known_all R h S (E.obey O i big) (by omega) pr
    rwa [← Nat.add_assoc] at this
  have spans : ∀ {q}, Spans u q (n + n1) r := fun {q} => E.spans Bg fun {i} big => by
    have := (E.obey O i big).runs Bg R (by omega)
    rwa [← Nat.add_assoc] at this
  -- each step of a program is for this program what it is
  have mv : ∀ {i q}, n + n1 + ent u (procs r) i < 2 ^ 64 → Here u q (r i) → Move u q (r i) (r (i + 1)) (mine u r k q i) := fun {i q} big hq => by
    unfold mine; rw [if_pos hq]
    have M := E i big
    generalize k i = ki at M
    cases M with
    | kernel _ pn => have := hq.1; rw [pn] at this; cases this
    | @prog x _ wx _ M =>
      obtain ⟨_, _, one, _⟩ := Bg.runner (known big hq.1).1 big hq.1
      obtain rfl := (one q hq.2).trans (one x wx).symm
      exact M
  have step : ∀ {i q}, n + n1 + ent u (procs r) i < 2 ^ 64 → Here u q (r i) → (mine u r k q i = .device ∨ mine u r k q i = .call ∧ (look (tables (r i).x.p) (r i).x.p).calls ∨ mine u r k q i = .op ∧ ¬ (look (tables (r i).x.p) (r i).x.p).calls) := fun {i q} big hq => by
    obtain ⟨R1, Kn⟩ := known big hq.1
    have only := (Bg.fit R1 big hq.1).2.1
    have M := mv big hq
    generalize mine u r k q i = wi at M
    cases M with
    | other _ _ co => exact absurd hq.2 (co hq.1)
    | device => exact .inl rfl
    | op _ _ L e => obtain rfl := only _ L; exact .inr (.inr ⟨rfl, fun c => by rw [Solo.View.calls_next c] at e; cases e⟩)
    | call _ _ L cs => obtain rfl := only _ L; exact .inr (.inl ⟨rfl, cs⟩)
    | wild _ _ L no nc => obtain rfl := only _ L; exact (not_wild Kn no nc).elim
  have nothere : ∀ {i q}, ¬ Here u q (r i) → mine u r k q i = .other := fun {i q} nq => if_neg nq
  have upp : ∀ {i q}, n + n1 + ent u (procs r) i < 2 ^ 64 → Here u q (r i) → Up u (r i).x.p q := fun {i q} big hq => by
    obtain ⟨R1, _⟩ := known big hq.1
    obtain ⟨f, ef⟩ := Option.isSome_iff_exists.1 hq.1
    obtain ⟨⟨m1, l, o, s0, c, _, _, _, Hs, _, M, _, _⟩, _, _⟩ := Bg.later means_quiet R1 .nil (by omega) ef ef
    obtain ⟨_, m, F, _⟩ := OneCpu.user_known Hs M.user
    exact (M.up F hq.2.1).1.2 (Trap.runs_awake F.reached (((M.shown F ef).runs _).1 hq.2))
  have e1 : ∀ {i}, (r i).x.p.prog.isSome → ent u (procs r) (i + 1) = ent u (procs r) i := fun {i} h => by show _ + entries u (r i).x.p = _; rw [entries_none h]; rfl
  refine ⟨fun {i x y} big a b => ?_, fun {i x} big a => ?_, fun le => ent_mono le, fun {i x} big a => ?_, fun {i q} hq big G => ?_, ?_, fun q {a b} le big no => ?_⟩
  · obtain ⟨q, _, one, _⟩ := Bg.runner (known (by omega) a.1).1 (by omega) a.1
    exact (one x a.2).trans (one y b.2).symm
  · obtain ⟨q, wq, one, nq⟩ := Bg.runner (known (by omega) a.1).1 (by omega) a.1
    obtain rfl := one x a.2
    refine ⟨upp (by omega) a, _, nq, ?_⟩
    rcases step (by omega) a with h | h | h
    · exact .inl (by show deed _ = _; rw [h]; rfl)
    · exact .inr (.inl ⟨by show deed _ = _; rw [h.1]; rfl, h.2⟩)
    · exact .inr (.inr ⟨by show deed _ = _; rw [h.1]; rfl, h.2⟩)
  · show deed _ = _; rw [nothere a]; rfl
  · -- the next moment at which a program runs
    have b0 : n + n1 + ent u (procs r) i < 2 ^ 64 := by omega
    obtain ⟨R1, Kn⟩ := known b0 hq.1
    obtain ⟨q', wq, one, nq⟩ := Bg.runner R1 b0 hq.1
    obtain rfl := one q hq.2
    have only := (Bg.fit R1 b0 hq.1).2.1
    have M := mv b0 hq
    -- an interrupt, and what follows
    have after : ∀ {d : Deed}, RunsT u t0 (n + n1 + ent u (procs r) i) (r (i + 1)) → (r (i + 1)).x.p.prog = none → (∀ {d k t'}, Passes u Quiet (r (i + 1)) d k t' → n + n1 + ent u (procs r) i + d < 2 ^ 64 → ¬ Ended t'.x.p ∧ ¬ Halted y t'.x.p) → d ≠ .op →
        (∀ {d' k t'}, Passes u Quiet (r (i + 1)) d' k t' → n + n1 + ent u (procs r) i + d' < 2 ^ 64 → t'.x.p.prog.isSome → Change q (momentAt u (r i).x.p) (momentAt u t'.x.p) d) →
        ∃ j, i < j ∧ (∃ x, Here u x (r j)) ∧ (∀ m, i < m → m < j → ∀ x, ¬ Here u x (r m)) ∧ ent u (procs r) j ≤ ent u (procs r) i + 1 ∧ (d = .op → ent u (procs r) j = ent u (procs r) i ∧ Here u q (r j)) ∧ Change q (momentAt u (r i).x.p) (momentAt u (r j).x.p) d := fun {d} R2 pn opn nop ch => by
      obtain ⟨j, d1, k, lj, hj, ej, ld, P, no⟩ := Bg.reach_ (q := q) spans D.kindly (i := i + 1) (by rw [e1 hq.1]; exact R2) (by rw [e1 hq.1]; omega)
      rw [e1 hq.1] at ej
      obtain ⟨a, b⟩ := opn P (by omega)
      have hj := hj.resolve_right fun x => x.elim a b
      obtain ⟨x, wx, _, _⟩ := Bg.runner (P.runs R2) (by omega) hj
      exact ⟨j, lj, ⟨x, hj, wx⟩, fun m a b x h => not_here (no m a b) h, by omega, fun h => absurd h nop, ch P (by omega) hj⟩
    -- somebody else is awake
    have other : ∀ {t1 t2 : TFull} {e : Event}, RunsT u t0 (n + n1 + ent u (procs r) i) t1 → Interrupted u t1 e t2 → t1.x.p.st.mem = (r i).x.p.st.mem → t1.x.p.cr3 = (r i).x.p.cr3 → (∃ x, x ≠ q ∧ (momentAt u (r i).x.p).net x ≠ none ∧ (momentAt u (r i).x.p).up x) →
        ∀ {d k t'}, Passes u Quiet t2 d k t' → n + n1 + ent u (procs r) i + d < 2 ^ 64 → ¬ Ended t'.x.p ∧ ¬ Halted y t'.x.p := fun {t1 t2 e} Ra I em ec ⟨x, ne, hx, ux⟩ {d k t'} P b => by
      have pr := there_of hx
      have kw : ∀ i', kword u t1.x.p i' = kword u (r i).x.p i' := fun i' => by show OneCpu.wd _ _ = OneCpu.wd _ _; rw [em]
      have to : topOf u t1.x.p x = topOf u (r i).x.p x := by unfold topOf; rw [kw]
      refine (Bg.awaits_up (q := x) Ra I (by unfold Present at pr ⊢; rw [kw]; exact pr) (by unfold Up; rw [kw]; exact ux) fun ec' => ne ?_).open_ (P.imp fun _ _ h => h.elim) b
      exact one x (Bg.who_ R1 b0 hq.1 pr (by rw [← to, ← ec', ec]))
    generalize mine u r k q i = wi at M G
    cases M with
    | other _ _ co => exact absurd hq.2 (co hq.1)
    | @device v _ I =>
      exact after (runsT_prog R1 I.prog I.1) I.none (fun P b => (Bg.awaits_ R1 I hq.2 Kn.1 (.inl ⟨v, rfl⟩)).open_ (P.imp fun _ _ h => h.elim) b) nofun fun P b h' => Bg.device_change R1 I hq.2 Kn.1 P b h'
    | @op T any o nx st ip pr _ L ex e2 W Dd =>
      obtain rfl := only T L
      obtain ⟨w2, _⟩ := Bg.executed R1 b0 pr hq.2 e2 W Dd
      exact ⟨i + 1, Nat.lt_succ_self _, ⟨q, W.prog, w2⟩, fun m a b => by omega, by rw [e1 hq.1]; omega, fun _ => ⟨e1 hq.1, W.prog, w2⟩, Bg.op_change R1 b0 pr hq.2 ex e2 W Dd⟩
    | @call y1 T d pr _ L cs g ow ey I =>
      obtain rfl := only T L
      have low := call_low Kn cs
      have R2 := runsT_prog R1 pr g
      have low1 : y1.x.p.ip.toNat < 2 ^ 47 := by rw [ey]; exact low
      have w1 : Who u y1.x.p q := by rw [ey]; exact hq.2
      refine after (runsT_prog R2 I.prog I.1) I.none (fun {d k t'} P b => ?_) nofun fun P b h' => Bg.call_change R1 pr hq.2 cs low g ow ey I P b h'
      rcases G with G | G | ⟨T, tq, n6, n10⟩
      · exact other R2 I (by rw [ey]) (by rw [ey]) G P b
      · exact absurd rfl G
      · cases (show netAt u (r i).x.p q = some T from tq).symm.trans nq
        have n6 : (r i).x.p.st.g rax ≠ 6 := n6
        by_cases ten : (r i).x.p.st.g rax = 10
        · have nt : Noted u (r i).x.p q := n10 ten
          exact Bg.noted_open R2 I w1 low1 (by rw [ey]; exact ten) (by rw [ey]; exact nt) P b
        · exact (Bg.awaits_ R2 I w1 low1 (.inr ⟨rfl, by rw [ey]; exact n6, by rw [ey]; exact ten⟩)).open_ (P.imp fun _ _ h => h.elim) b
    | @wild T pr _ L no nc _ =>
      obtain rfl := only T L
      exact (not_wild Kn no nc).elim
  · -- whoever is awake has its turn
    have go : ∀ (d : Nat) {i x q}, Here u x (r i) → (momentAt u (r i).x.p).net q ≠ none → (momentAt u (r i).x.p).up q → ent u (procs r) i + 15 < 2 ^ 64 - 1 - (n + n1) → (r (i + d)).x.p.prog = none → ∃ j, i ≤ j ∧ Here u q (r j) ∧ ent u (procs r) j ≤ ent u (procs r) i + 15 := fun d => by
      induction d with
      | zero => intro i x q hx _ _ _ pn; have := hx.1; rw [Nat.add_zero] at pn; rw [pn] at this; cases this
      | succ d ih =>
        intro i x q hx hq uq big pn
        by_cases c : x = q
        · subst c; exact ⟨i, Nat.le_refl _, hx, Nat.le_add_right _ _⟩
        have b0 : n + n1 + ent u (procs r) i < 2 ^ 64 := by omega
        obtain ⟨R1, Kn⟩ := known b0 hx.1
        obtain ⟨x', wx, one, nx⟩ := Bg.runner R1 b0 hx.1
        obtain rfl := one x hx.2
        have pr := there_of hq
        have ne : ∀ {cr}, cr = (r i).x.p.cr3 → cr ≠ topOf u (r i).x.p q := fun e h => c (one q (Bg.who_ R1 b0 hx.1 pr (e ▸ h))).symm
        have only := (Bg.fit R1 b0 hx.1).2.1
        -- the program is interrupted: then it won't be long
        have back : ∀ {e : Event} {t1 : TFull}, RunsT u t0 (n + n1 + ent u (procs r) i) t1 → Interrupted u t1 e (r (i + 1)) → t1.x.p.st.mem = (r i).x.p.st.mem → t1.x.p.cr3 = (r i).x.p.cr3 → ∃ j, i ≤ j ∧ Here u q (r j) ∧ ent u (procs r) j ≤ ent u (procs r) i + 15 := fun {e t1} Ra I em ec => by
          have kw : ∀ i', kword u t1.x.p i' = kword u (r i).x.p i' := fun i' => by show OneCpu.wd _ _ = OneCpu.wd _ _; rw [em]
          have to : topOf u t1.x.p q = topOf u (r i).x.p q := by unfold topOf; rw [kw]
          have Aw := Bg.awaits_up (q := q) Ra I (by unfold Present at pr ⊢; rw [kw]; exact pr) (by have := uq; unfold Up; rw [kw]; exact this) (by rw [to]; exact ne ec)
          obtain ⟨j, d', k', l1, ej, ld, _, hj, _⟩ := Aw.back Bg (runsT_prog Ra I.prog I.1) spans D.kindly (D.ticks q) 15 (i := i + 1) .nil (by rw [e1 hx.1]; rfl) (by omega) (by rw [e1 hx.1]; omega)
          exact ⟨j, by omega, hj, by rw [ej, e1 hx.1]; omega⟩
        have M := mv b0 hx
        generalize mine u r k x i = wi at M
        cases M with
        | other _ _ co => exact absurd hx.2 (co hx.1)
        | device _ I => exact back R1 I rfl rfl
        | @op T any o nx' st ip pr' _ L ex e2 W Dd =>
          obtain rfl := only T L
          obtain ⟨w2, _⟩ := Bg.executed R1 b0 pr' hx.2 e2 W Dd
          have kw := Bg.kwords R1 b0 pr' Dd
          have l16 := pr.1
          have pr2 : Present u (r (i + 1)).x.p q := by unfold Present at pr ⊢; rw [kw _ (by omega) (.inr (by omega))]; exact pr
          obtain ⟨j, l1, hj, ej⟩ := ih (i := i + 1) ⟨W.prog, w2⟩ (by show netAt u _ q ≠ none; rw [netAt_some pr2]; nofun) (by have := uq; show Trap.Fit _; rw [kw _ (by omega) (.inr (by omega))]; exact this) (by rw [e1 hx.1]; exact big) (by rw [show i + 1 + d = i + (d + 1) by omega]; exact pn)
          exact ⟨j, by omega, hj, by rw [e1 hx.1] at ej; exact ej⟩
        | @call y1 T d' pr' _ L cs g ow ey I => exact back (runsT_prog R1 pr' g) I (by rw [ey]) (by rw [ey])
        | @wild T pr' _ L no nc _ =>
          obtain rfl := only T L
          exact (not_wild Kn no nc).elim
    intro i x q hx hq uq big
    by_cases c : x = q
    · subst c; exact ⟨i, Nat.le_refl _, hx, Nat.le_add_right _ _⟩
    obtain ⟨R1, _⟩ := known (by omega) hx.1
    obtain ⟨x', wx, one, _⟩ := Bg.runner R1 (by omega) hx.1
    obtain ⟨jn, l1, pn⟩ := D.ticks q i (by omega) hx.1 fun h => c ((one x hx.2).trans (one q h).symm)
    exact go (jn - i) hx hq uq big (by rw [show i + (jn - i) = jn by omega]; exact pn)
  · have := devices_devs (g := mine u r k q) (a := a) (b - a)
    rw [show a + (b - a) = b by omega] at this
    rw [this]
    refine Nat.add_le_add_left (D.slow q a (b - a) fun m l1 l2 e => no m l1 (by omega) ?_) _
    show deed _ = _; rw [e]; rfl

/-! ## Part 6. There are such runs -/
/-- **From every moment there is a step on which the port does what one wants**, and no device interrupts anybody: the kernel's, or an instruction or a call of the program that runs -/
theorem Begun.beats_all (Bg : Begun cf N img p X u y t0) (R : RunsT u t0 n t) (h : t.x.p.prog.isSome) (S : Many.Safe (netAt u t.x.p)) (al : ∀ es M, Many.Steps (netAt u t.x.p) es M → M ≠ nobody) (O : Obey u t n1 t1) (big : n + n1 < 2 ^ 64) {d : Uart} (ow : Trap.Entry.Port.Own t1.x.p.port d) :
    ∃ z k, Beats y (fun _ _ => True) (DoesAll u) t1 d z k := by
  have R0 := O.runs Bg R big
  cases pn : t1.x.p.prog with
  | none =>
    have ne : ¬ Ended t1.x.p := fun E => by
      obtain ⟨es, a, _⟩ := (Bg.where_ R h S O big).ends Bg big E
      exact al _ _ a rfl
    obtain ⟨z, g, l⟩ := Bg.port_steps R0 big pn ne ow
    exact ⟨z, .other, .kernel ne pn g, nofun, l, trivial⟩
  | some f0 =>
    have pr : t1.x.p.prog.isSome := by rw [pn]; rfl
    obtain ⟨_, Kn⟩ := Bg.known_all R h S O big pr
    obtain ⟨q, wq, _, _⟩ := Bg.runner R0 big pr
    obtain ⟨F, _⟩ := Bg.fit R0 big pr
    have C := (Bg.works _ t1 R0 big).2.2.2.2
    have L : Leads t1 (tables t1.x.p) := fun va a => ⟨fun _ => now t1.x.p, fun _ => C.now_, (X86.userO_const _ _ _ _).symm⟩
    rcases Kn.2 with ⟨oo, nx, e, ex⟩ | ⟨cs, low⟩
    · obtain ⟨⟨st, ip⟩, ex⟩ := Option.isSome_iff_exists.1 (ex ⟨false, false, false, false⟩)
      obtain ⟨t', W, D, pe⟩ := Solo.does_ F pr (fun t1 W => (Bg.within R0 big W).2) ex
      obtain ⟨f, m, d', ed, lf, ff, _⟩ := D.rest
      have ef : t'.x.p.prog = some f := by rw [ed]
      obtain ⟨t2, g, e2⟩ := steps_with ef lf t'.x.p.ip (d := d) (by rw [pe]; exact ow)
      have W2 : Within t1 t2 := W.snoc g (by rw [e2]; exact W.prog) (by rw [e2])
      have D2 : Did (tables t1.x.p) t1.x.p st ip t2.x.p := by
        refine ⟨⟨f, m, d, by rw [e2, ed], lf, ff, ow⟩, fun va pa a => ?_, fun x a => ?_⟩
        · rw [e2]; exact D.own va pa a
        · rw [e2]; exact D.other x a
      exact ⟨t2, .op, .prog wq nofun (.op pr wq L e ex W2 D2), nofun, .inl (by rw [e2]), trivial⟩
    · obtain ⟨f, ef⟩ := Option.isSome_iff_exists.1 pr
      have leg : legal f.toNat = true := by
        obtain ⟨⟨m1, l, o, s0, c, _, _, _, Hs, _, M, _, _⟩, _, _⟩ := Bg.later means_quiet R0 .nil (by omega) ef ef
        obtain ⟨_, m, Fn, _⟩ := OneCpu.user_known Hs M.user
        rw [M.fl]; exact Fn.leg M.user
      obtain ⟨y1, g, e1⟩ := steps_with ef leg (t1.x.p.ip + 2) ow
      have R1 := runsT_prog R0 pr g
      have h1 : y1.x.p.prog.isSome := by rw [e1]; exact pr
      obtain ⟨z1, I, pe⟩ := Bg.interrupts_ (e := .int 128) R1 big h1 (show 128 < 256 by decide) (show 128 < 256 by decide)
      exact ⟨z1, .call, .prog wq nofun (.call pr wq L cs g ow e1 I), nofun, .inl (by rw [pe, e1]), trivial⟩
/-- **Each program leaves the processor some time**, also without the timer, if each of them calls the kernel now and then, as it does on the machine of `Many.lean` (`to`) -/
theorem Begun.leaves_all (Bg : Begun cf N img p X u y t0) (R : RunsT u t0 n t) (h : t.x.p.prog.isSome) (S : Many.Safe (netAt u t.x.p)) (to : ∀ es M, Many.Steps (netAt u t.x.p) es M → ∀ q T, M q = some T → Many.Toward T) (O : Obey u t n1 (r 0)) (E : Everybody u (n + n1) r k) : ∀ q, TicksTo u q (n + n1) r := by
  -- the program that runs gets to a call
  intro q i big pr _
  have net : ∀ {i}, n + n1 + ent u (procs r) i < 2 ^ 64 → (r i).x.p.prog.isSome → RunsT u t0 (n + n1 + ent u (procs r) i) (r i) ∧ (look (tables (r i).x.p) (r i).x.p).Known ∧ ∃ es, Many.Steps (netAt u t.x.p) es (netAt u (r i).x.p) := fun {i} big pr => by
    have O1 := E.obey O i big
    have := Bg.known_all R h S O1 (by omega) pr
    obtain ⟨es, a, _⟩ := (Bg.where_ R h S O1 (by omega)).settle Bg (by omega) pr
    rw [← Nat.add_assoc] at this
    exact ⟨this.1, this.2, es, a⟩
  have go : ∀ {T : Task}, Many.Toward T → ∀ {i q}, n + n1 + ent u (procs r) i < 2 ^ 64 → Here u q (r i) → netAt u (r i).x.p q = some T → ∃ j, i ≤ j ∧ (r j).x.p.prog = none := fun {T} Tw => by
    induction Tw with
    | @call T cs | @op T nc _ ih =>
      intro i q big hq tq
      obtain ⟨R1, Kn, es, St⟩ := net big hq.1
      obtain ⟨q', wq, one, nq⟩ := Bg.runner R1 big hq.1
      obtain rfl := one q hq.2
      cases tq.symm.trans nq
      have only := (Bg.fit R1 big hq.1).2.1
      have M := E i big
      generalize k i = ki at M
      cases M with
      | kernel _ pn => exact ⟨i, Nat.le_refl _, pn⟩
      | @prog x _ wx no M =>
        obtain rfl := one x wx
        cases M with
        | other => exact absurd rfl no
        | device _ I => exact ⟨i + 1, Nat.le_succ _, I.none⟩
        | call _ _ _ _ _ _ _ I => exact ⟨i + 1, Nat.le_succ _, I.none⟩
        | wild _ _ L no nc' => obtain rfl := only _ L; exact (not_wild Kn no nc').elim
        | @op T0 any o nx st ip pr _ L ex e2 W Dd =>
          obtain rfl := only T0 L
          first
            | exact absurd cs (fun c => by rw [show (look (tables (r i).x.p) (r i).x.p).next = none from Solo.View.calls_next c] at ex; cases ex)
            | (obtain ⟨⟨x', wx', s⟩, _⟩ := Bg.op_net R1 big pr ex e2 W Dd
               obtain rfl := one x' wx'
               obtain ⟨v, sv, en⟩ := s.own_op tq nc
               obtain ⟨w2, _⟩ := Bg.executed R1 big pr hq.2 e2 W Dd
               obtain ⟨j, lj, pj⟩ := ih v sv (i := i + 1) (q := x') (by show n + n1 + (ent u (procs r) i + entries u (r i).x.p) < _; rw [entries_none pr]; exact big) ⟨W.prog, w2⟩ (by rw [en]; exact Many.put_same)
               exact ⟨j, by omega, pj⟩)
  obtain ⟨R1, _, es, St⟩ := net big pr
  obtain ⟨x', wx, _, nx⟩ := Bg.runner R1 big pr
  exact go (to _ _ St x' _ nx) big ⟨pr, wx⟩ nx
/-- **From every moment on there is an endless run on which every program does what its instructions say**, no device interrupts anybody, and the port has always sent the last character; and any text is typed meanwhile, each character as soon as there is room for it.
    For that each program has to call the kernel now and then, as it does on the machine of `Many.lean` (`to`), and one is always there (`al`) -/
theorem Begun.lives_all (Bg : Begun cf N img p X u y t0) (R : RunsT u t0 n t) (h : t.x.p.prog.isSome) (S : Many.Safe (netAt u t.x.p)) (al : ∀ es M, Many.Steps (netAt u t.x.p) es M → M ≠ nobody) (to : ∀ es M, Many.Steps (netAt u t.x.p) es M → ∀ q T, M q = some T → Many.Toward T)
    (O : Obey u t n1 t1) (x : List (Fin 256)) : ∃ r k, r 0 = t1 ∧ Everybody u (n + n1) r k ∧ Devices u y 0 (n + n1) r k ∧ Unhurried (procs r) ∧ Types (x.map Fin.val) (procs r) := by
  obtain ⟨r, k, e0, mv, nd, Ki, _, Un, Ty⟩ := chosen_run (u := u) (y := y) (Ex := fun _ _ => True) (Mv := DoesAll u) (fun _ _ => trivial) (fun m a => ∃ n1, m = n + n1 ∧ Obey u t n1 a) (fun ⟨n1, e, O⟩ big ow => by subst e; exact Bg.beats_all R h S al O big ow)
    (fun {m a z k} ⟨n1, e, O⟩ _ M => by
      subst e
      refine ⟨n1 + entries u a.x.p, Nat.add_assoc _ _ _, ?_⟩
      cases M with
      | kernel ne pn g => exact O.kernel ne pn g
      | prog wq no M =>
        rw [entries_none (M.prog no), Nat.add_zero]
        cases M with
        | other _ _ _ => exact absurd rfl no
        | device _ I => exact O.device I
        | op a _ b c d e g => exact O.op a b c d e g
        | call a _ b c d e g I => exact O.call a b c d e g I
        | wild a _ b c d e => exact O.wild a b c d e) ⟨n1, rfl, O⟩ x
  have E : Everybody u (n + n1) r k := mv
  refine ⟨r, k, e0, E, ⟨Ki, Bg.leaves_all R h S to (e0 ▸ O) E, fun q a x _ => ?_⟩, Un, Ty⟩
  · have : ∀ x, devs (mine u r k q) a x = 0 := fun x => by
      induction x with
      | zero => rfl
      | succ x ih =>
        show devs (mine u r k q) a x + (if mine u r k q (a + x) = .device then 1 else 0) = 0
        rw [ih, if_neg]
        unfold mine; split
        · exact nd _
        · nofun
    rw [this]; exact Nat.le_refl _
/-- what has gone over the wire stays -/
theorem Obey.grows (O : Obey u t n t1) : ∃ v, t1.x.p.port.wire = t.x.p.port.wire ++ v := by
  have one : ∀ {a b c : TFull}, (∃ v, b.x.p.port.wire = a.x.p.port.wire ++ v) → (∃ v, c.x.p.port.wire = b.x.p.port.wire ++ v) → ∃ v, c.x.p.port.wire = a.x.p.port.wire ++ v := fun ⟨v, e⟩ ⟨v', e'⟩ => ⟨v ++ v', by rw [e', e, List.append_assoc]⟩
  have st : ∀ {a b : TFull}, TStep a (some b) → ∃ v, b.x.p.port.wire = a.x.p.port.wire ++ v := fun g => Solo.wire_grows g
  have wi : ∀ {a b : TFull}, Within a b → ∃ v, b.x.p.port.wire = a.x.p.port.wire ++ v := fun W => by
    induction W with
    | nil => exact ⟨[], (List.append_nil _).symm⟩
    | snoc _ g _ _ ih => exact one ih (st g)
  induction O with
  | nil => exact ⟨[], (List.append_nil _).symm⟩
  | kernel _ _ _ g ih => exact one ih (st g)
  | device _ I ih => exact one ih (st I.1)
  | op _ _ _ _ _ W _ ih => exact one ih (wi W)
  | call _ _ _ _ g _ _ I ih => exact one (one ih (st g)) (st I.1)
  | wild _ _ _ _ _ g ih => exact one ih (st g)
end
end KernelRuns
#print axioms KernelRuns.Begun.holds
#print axioms KernelRuns.Begun.fair
#print axioms KernelRuns.Begun.lives_all
