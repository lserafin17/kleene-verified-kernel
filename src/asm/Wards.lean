-- SPDX-License-Identifier: LicenseRef-INRIA-CompCert
/-
  On the kernel in the finished file no process is forgotten, **whatever the other programs are**: its runs are like that, in the sense of `Ward.lean`, if the devices do their part for this process.

  `Fairness.lean` says this of all processes together, and needs programs that are all known.  Here nothing is asked of the programs, as in `OpenRuns.lean`.  A program about which nothing is known may do anything that the machine allows, in each of its steps (`wild` in `Obey`), and what that means for the others is a `Shift`: they stay awake, keep their frames, and whoever is knocked at is awake, or that is noted.
  Assumed is, for a process `q`, of the devices only (`Cared`): the serial port sends what it is given, the timer ends the turn of every *other* program some time, and devices interrupt `q` itself at most `K` times between two of its calls.

    Part 1  one moment in bytes (`sightAt`), and what an interrupt (`Begun.stirs`) or a step of a program by itself (`Begun.stirs_goes`) does to the others
    Part 2  every step of every program is a `Shift` (`Begun.shift`), and what each of them keeps is always true (`Begun.holds_any`)
    Part 3  the theorem (`Cared`, `Begun.watched`); and when a process has called the kernel, everybody else who is awake has his turn before it has one again (`Begun.sharing`)
    Part 4  there are such runs (`Begun.lives_ward`)

  Main theorems: Begun.shift, Begun.watched, Begun.sharing, Begun.lives_ward.
  This file depends on code under INRIA's non-commercial license (see ../README.md).
-/
import Fairness
import OpenRuns
import Ward
open Evaluate MIR.Cl MIR.Cl.KernelMain MIR.Calls.Paging MIR.Calls.Paging.Process
open CompCert4Lean CompCert4Lean.Common CompCert4Lean.Common.AST CompCert4Lean.Common.Events CompCert4Lean.Common.Memory CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Lib.Integers
open Machine Lower PlainCalls PlainWorld OutsideNums
open Trap.Entry (Cpu Event legal)
open Trap.Entry.UserCode (ULay Once user_alone user_still)
open Trap.Entry.Port (PLay onWire Uart)
open OneCpu (Proc entries W)
open TlbBytes (TFull TStep now root)
open Solo (Leads look tables Did Within viewOf_congr)
open Many (Net Task Moment Change Marks Deed devices Sight Stirs Shift NBy Watched NAct Notes)
set_option maxRecDepth 100000
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace KernelRuns

/-! ## Part 1. What the others notice -/
/-- **All processes, who is awake, the wire, and who has knocked at whom**, read from the processor, the port and the bytes of the memory -/
noncomputable def sightAt (u : ULay) (b : Proc) : Sight := { momentAt u b with who := notesAt u b }
section
variable {cf : Config.CompilerConfig} {N : Nat} {img : Nat → Nat} {p : X86.Asm.program} {X : X86.PMem} {u : ULay} {y : PLay} {t0 t t1 t' z : TFull} {n n' k' q x : Nat} {e : Event}
/-- a program that calls the kernel has gone on behind its `int 128`: for the others nothing has changed -/
theorem stirs_before {y1 t : TFull} {ip : Word} {d : Uart} {s : Sight} (e1 : y1.x.p = { t.x.p with ip := ip, port := d }) (S : Stirs q (sightAt u y1.x.p) s) : Stirs q (sightAt u t.x.p) s := by
  have kw : ∀ i, kword u y1.x.p i = kword u t.x.p i := fun i => by rw [e1]
  have pr : ∀ x, Present u y1.x.p x ↔ Present u t.x.p x := fun x => by unfold Present; rw [kw]
  have nn : ∀ x, (sightAt u t.x.p).net x ≠ none → (sightAt u y1.x.p).net x ≠ none := fun x h => by
    show netAt u y1.x.p x ≠ none
    rw [netAt_some ((pr x).2 (there_of h))]; nofun
  have no : ∀ x, (sightAt u t.x.p).net x = none → (sightAt u y1.x.p).net x = none := fun x h => netAt_none fun c => by
    have h : netAt u t.x.p x = none := h
    rw [netAt_some ((pr x).1 c)] at h; cases h
  have eu : (sightAt u y1.x.p).up = (sightAt u t.x.p).up := by rw [e1]; rfl
  have en : (sightAt u y1.x.p).note = (sightAt u t.x.p).note := by rw [e1]; rfl
  have eh : (sightAt u y1.x.p).held = (sightAt u t.x.p).held := by rw [e1]; rfl
  have ew : (sightAt u y1.x.p).who = (sightAt u t.x.p).who := by rw [e1]; rfl
  refine ⟨fun x ne h => ?_, fun x ne h w => ?_, fun x h h' => S.born x (no x h) h'⟩
  · have := S.others x ne (nn x h); rwa [eu, en, eh] at this
  · have := S.bell x ne (nn x h) (by rw [ew]; exact w); rwa [eu] at this
variable [End]
/-- **After an interrupt of the program `q`, whatever it is**, when some program runs again: nobody else has been put to sleep or has lost a frame; whoever has been knocked at is awake, or that is noted; and a new process is awake -/
theorem Begun.stirs (Bg : Begun cf N img p X u y t0) (R : RunsT u t0 n t) (I : Interrupted u t e t1) (w : Who u t.x.p q) (Q : Passes u Quiet t1 n' k' t') (big : n + n' < 2 ^ 64) (h' : t'.x.p.prog.isSome) : Stirs q (sightAt u t.x.p) (sightAt u t'.x.p) := by
  obtain ⟨m, m', o, Sh, Sh', Rc, nz, O, wi, U, U'⟩ := Bg.once_ R I Q big h'
  have r := (Sh.runs q).1 w
  obtain ⟨a1, a2, _, _, _, a6, _⟩ := O.marks Rc nz r
  refine ⟨fun x ne hx => ?_, fun x ne hx hd => ?_, fun x hx hx' => ?_⟩
  · have pr := there_of hx
    have l := (Sh.there x).1 pr
    have := a1 x ne l
    refine ⟨fun h => (U' x pr.1).1.2 (this.1 ((U x pr.1).1.1 h)), fun h => (U' x pr.1).2.2 (this.2 ((U x pr.1).2.1 h)), ?_⟩
    show count u t'.x.p x = count u t.x.p x
    rw [Sh'.num_ pr.1, Sh.num_ pr.1]
    exact O.frames_same Rc nz l (.inl fun h => ne (Many.runs_one Rc r h))
  · have pr := there_of hx
    have l := (Sh.there x).1 pr
    obtain ⟨r1, T, st⟩ := O
    have R1 : Trap.Reached 0 X (Trap.image 0 img) { m with r := r1 } := T.reached nz Rc
    have hd : notesAt u t'.x.p x ≠ notesAt u t.x.p x := hd
    rw [Sh.notes, Sh'.notes] at hd
    have nr : ¬ Trap.Running 0 { m with r := r1 } x := fun h => ne (Many.runs_one Rc r h)
    obtain ⟨c, K⟩ : ∃ c, Trap.Knocks 0 c x { m with r := r1 } (.trap e.why) := Classical.byContradiction fun n => hd ((Many.note_next R1 st x).2.2 (fun h => nr h.1) (fun h => nr h.2.1) fun c h => n ⟨c, h⟩)
    obtain ⟨e0, _, g12, to, low, _⟩ := K
    have e0 : e.why = 0 := by injection e0
    have m0 : m.r 0 = 12 := by rw [← T.reg (by decide)]; exact g12
    obtain rfl := T.same fun a => by have := a.2.1; omega
    have to : m.r 5 = x := to
    have a := a6 e0 m0 low (by rw [to]; exact l)
    rw [to] at a
    exact ⟨(U' x pr.1).1.2 (a.elim And.left And.right), fun h => (U' x pr.1).2.2 (a.elim And.right fun n => absurd ((U x pr.1).1.1 h) n.1)⟩
  · have pr' := there_of hx'
    have l' := (Sh'.there x).1 pr'
    have n0 : ¬ live 0 m.h x := fun l => absurd (show netAt u t.x.p x = none from hx) (by rw [netAt_some ((Sh.there x).2 l)]; nofun)
    refine ⟨(U' x pr'.1).1.2 (a2 x n0 l'), ?_⟩
    have O' := O
    obtain ⟨r1, T, st⟩ := O'
    obtain ⟨_, e0, _, _, low, _⟩ := Trap.born (s := { m with r := r1 }) (T.reached nz Rc) n0 st l'
    have e0 : e.why = 0 := by injection e0
    have low : m.r 16 < 2 ^ 47 := by rw [← T.reg (by decide)]; exact low
    rw [e0] at O
    show count u t'.x.p x ≤ 5
    rw [Sh'.num_ pr'.1]
    exact (O.shares Rc nz r low).1 x n0 l'
/-- **While a program does something by itself**, nobody else notices anything -/
theorem Begun.stirs_goes (Bg : Begun cf N img p X u y t0) (R : RunsT u t0 n t) (h : t.x.p.prog.isSome) (w : Who u t.x.p q) (P : Passes u Goes t n' k' t') (big : n + n' < 2 ^ 64) (h' : t'.x.p.prog.isSome) : Stirs q (sightAt u t.x.p) (sightAt u t'.x.p) := by
  have en := Bg.goes_notes R h P big h'
  obtain ⟨f, ef⟩ := Option.isSome_iff_exists.1 h
  obtain ⟨f', ef'⟩ := Option.isSome_iff_exists.1 h'
  obtain ⟨⟨m1, l, o', s0, c, wx, s0', c', Hs, P, M, M', _⟩, _, _⟩ := Bg.later means_goes R P big ef ef'
  obtain ⟨_, m, F, _⟩ := OneCpu.user_known Hs M.user
  have Sh := M.shown F ef
  obtain ⟨m', F', a, b⟩ := user_still Hs F M.user ((Sh.runs q).1 w) P.along M'.user
  have Sh' := M'.shown F' ef'
  refine ⟨fun x ne hx => ?_, fun x ne hx hd => absurd (congrFun en x) hd, fun x hx hx' => ?_⟩
  · have pr := there_of hx
    obtain ⟨a1, a2, a3⟩ := a x ((Sh.there x).1 pr)
    refine ⟨fun h => (M'.up F' pr.1).1.2 (a1 ((M.up F pr.1).1.1 h)), fun h => (M'.up F' pr.1).2.2 (a2 ((M.up F pr.1).2.1 h)), ?_⟩
    show count u t'.x.p x = count u t.x.p x
    rw [Sh'.num_ pr.1, Sh.num_ pr.1]; exact a3 ne
  · have l := b x ((Sh'.there x).1 (there_of hx'))
    exact absurd (show netAt u t.x.p x = none from hx) (by rw [netAt_some ((Sh.there x).2 l)]; nofun)
/-- one step of a program in which it stays in the processor -/
theorem goes_one (h : t.x.p.prog.isSome) (g : TStep t (some t1)) (h1 : t1.x.p.prog.isSome) : Passes u Goes t 0 0 t1 := by
  have pn : ¬ t.x.p.prog = none := fun e => by rw [e] at h; cases h
  have := (Passes.nil (u := u) (P := Goes) (t1 := t)).snoc (fun E => pn E.1) g fun _ => h1
  rwa [if_neg fun x => pn x.1, show begins t.x.p t1.x.p = 0 from if_neg fun x => pn x.1] at this

/-! ## Part 2. Every step of every program -/
/-- the program that runs, with its view -/
theorem Begun.runs_as (Bg : Begun cf N img p X u y t0) (R : RunsT u t0 n t) (big : n < 2 ^ 64) (h : t.x.p.prog.isSome) (w : Who u t.x.p q) : (∀ x, Who u t.x.p x → x = q) ∧ netAt u t.x.p q = some (slotAt u t.x.p q (look (tables t.x.p) t.x.p)) := by
  obtain ⟨q', _, one, nq⟩ := Bg.runner R big h
  obtain rfl := one q w
  exact ⟨one, nq⟩
/-- a stranger has been interrupted, or has called the kernel, or has made a mistake -/
theorem Begun.stranger_by (Bg : Begun cf N img p X u y t0) (R : RunsT u t0 n t) (I : Interrupted u t e t1) (w : Who u t.x.p q) (nk : ¬ (look (tables t.x.p) t.x.p).Known) (Q : Passes u Quiet t1 n' k' t') (big : n + n' < 2 ^ 64) (h' : t'.x.p.prog.isSome) :
    ∃ es, NAct (netAt u t.x.p) (notesAt u t.x.p) q es (netAt u t'.x.p) (notesAt u t'.x.p) ∧ t'.x.p.port.wire = t.x.p.port.wire ++ es.filterMap onWire := by
  obtain ⟨m, m', o, Sh, Sh', Rc, nz, ⟨r1, T, st⟩, wi, _⟩ := Bg.once_ R I Q big h'
  obtain ⟨_, nq⟩ := Bg.runs_as R (by omega) I.prog w
  have r := (Sh.runs q).1 w
  rw [Sh.net] at nq
  have tk : (Many.task m q).v = look (tables t.x.p) t.x.p := congrArg Task.v (Option.some.inj ((Many.net_live r.1).symm.trans nq))
  obtain ⟨es, a, b⟩ := Many.stranger_noted Rc r (by rw [tk]; exact nk) T st
  exact ⟨es, by rw [Sh.net, Sh.notes, Sh'.net, Sh'.notes]; exact a, by rw [wi, b]⟩
/-- a program that is known has called the kernel -/
theorem Begun.call_by (Bg : Begun cf N img p X u y t0) (R : RunsT u t0 n t) (I : Interrupted u t (.int 128) t1) {N1 : Net} (D : Due u t (.int 128) q N1) (Q : Passes u Quiet t1 n' k' t') (big : n + n' < 2 ^ 64) (h' : t'.x.p.prog.isSome) :
    ∃ es, NAct N1 (notesAt u t.x.p) q es (netAt u t'.x.p) (notesAt u t'.x.p) ∧ t'.x.p.port.wire = t.x.p.port.wire ++ es.filterMap onWire := by
  obtain ⟨m, m', o, Sh, Sh', Rc, nz, ⟨r1, T, st⟩, wi, _⟩ := Bg.once_ R I Q big h'
  obtain ⟨low, ⟨⟨v, e⟩, _⟩ | ⟨_, s, w, cs, es, rfl⟩⟩ := D
  · cases e
  have r := (Sh.runs q).1 w
  obtain ⟨es, a, b⟩ := Many.call_noted Rc r (by rw [← Sh.cpu (by decide)]; exact low) T st cs (by rw [← es, Sh.look (Bg.fit R (by omega) I.prog).1 r])
  exact ⟨es, by rw [Sh.slot w.1, Sh.net, Sh.notes, Sh'.net, Sh'.notes]; exact a, by rw [wi, b]⟩
/-- **a step of a stranger by itself** changes no other process: `Begun.wild_net`, and it is this stranger that has done it -/
theorem Begun.wild_by (Bg : Begun cf N img p X u y t0) (R : RunsT u t0 n t) (big : n < 2 ^ 64) (h : t.x.p.prog.isSome) (w : Who u t.x.p q) (nk : ¬ (look (tables t.x.p) t.x.p).Known) (g : TStep t (some t1)) (h1 : t1.x.p.prog.isSome) : NAct (netAt u t.x.p) (notesAt u t.x.p) q [] (netAt u t1.x.p) (notesAt u t1.x.p) := by
  obtain ⟨_, nq⟩ := Bg.runs_as R big h w
  have P := goes_one (u := u) h g h1
  have en := Bg.goes_notes R h P (by omega) h1
  have ft := Bg.fit_notes (runsT_prog R h g) big h1
  rw [en] at ft ⊢
  obtain ⟨f, ef⟩ := Option.isSome_iff_exists.1 h
  obtain ⟨f', ef'⟩ := Option.isSome_iff_exists.1 h1
  obtain ⟨⟨m1, l, o', s0, c, wx, s0', c', Hs, P, M, M', _⟩, _, _⟩ := Bg.later means_goes R P (by omega) ef ef'
  obtain ⟨_, m, F, _⟩ := OneCpu.user_known Hs M.user
  have Sh := M.shown F ef
  obtain ⟨m', F', r', k⟩ := user_alone Hs F M.user ((Sh.runs q).1 w) P.along M'.user
  have Sh' := M'.shown F' ef'
  have E : netAt u t1.x.p = (netAt u t.x.p).put q (netAt u t1.x.p q) := Many.put_eq (fun x nx => by rw [Sh'.net, Sh.net]; exact k x nx) rfl
  rw [E]; rw [E] at ft
  exact ⟨.alone nq nk, quiet_heed nq (.inl nk) ft⟩
/-- a program that calls the kernel from the end of its half of the addresses: `Begun.edge_net`, in the same way -/
theorem Begun.edge_by (Bg : Begun cf N img p X u y t0) (R : RunsT u t0 n t) (big : n < 2 ^ 64) (h : t.x.p.prog.isSome) (w : Who u t.x.p q) (nk : ¬ (look (tables t.x.p) t.x.p).Known) {d} (e1 : t1.x.p = { t.x.p with ip := t.x.p.ip + 2, port := d }) (R1 : RunsT u t0 n t1) (h1 : t1.x.p.prog.isSome) :
    NAct (netAt u t.x.p) (notesAt u t.x.p) q [] (netAt u t1.x.p) (notesAt u t1.x.p) := by
  have en : notesAt u t1.x.p = notesAt u t.x.p := by rw [e1]; rfl
  have ft := Bg.fit_notes R1 big h1
  rw [en] at ft ⊢
  obtain ⟨one, nq⟩ := Bg.runs_as R big h w
  have E : netAt u t1.x.p = (netAt u t.x.p).put q (netAt u t1.x.p q) := Many.put_eq (fun x nx => by
    by_cases pr : Present u t.x.p x
    · have pr' : Present u t1.x.p x := by rw [e1]; exact pr
      rw [netAt_some pr, netAt_some pr']
      have nc : ¬ t.x.p.cr3 = topOf u t.x.p x := fun e => nx (one x (Bg.who_ R big h pr e))
      have rg : regOf u t1.x.p x = regOf u t.x.p x := funext fun i => by
        rw [e1]; unfold regOf
        rw [if_neg nc]; exact (if_neg nc)
      unfold taskAt; rw [rg, e1]; rfl
    · have pr' : ¬ Present u t1.x.p x := by rw [e1]; exact pr
      rw [netAt_none pr, netAt_none pr']) rfl
  rw [E]; rw [E] at ft
  exact ⟨.alone nq nk, quiet_heed nq (.inl nk) ft⟩
/-- a device changes no notes, if the program that it interrupts is in the lower half -/
theorem Begun.device_who (Bg : Begun cf N img p X u y t0) (R : RunsT u t0 n t) {v : Nat} (I : Interrupted u t (.irq v) t1) (low : t.x.p.ip.toNat < 2 ^ 47) (Q : Passes u Quiet t1 n' k' t') (big : n + n' < 2 ^ 64) (h' : t'.x.p.prog.isSome) : notesAt u t'.x.p = notesAt u t.x.p := by
  obtain ⟨m, m', o, Sh, Sh', Rc, nz, ⟨r1, T, st⟩, _⟩ := Bg.once_ R I Q big h'
  have nw := Trap.Entry.irq_ne v
  have w := Trap.beat_iff.1 (Trap.Entry.beat_irq v)
  generalize (Event.irq v).why = why at T st nw w
  obtain rfl := T.same fun a => nw a.1
  rw [Sh.notes, Sh'.notes]
  exact Many.device_notes Rc st w (by rw [← Sh.cpu (by decide)]; exact low)
/-- what is known of a stranger is nothing -/
theorem Begun.unknown (Bg : Begun cf N img p X u y t0) (R : RunsT u t0 n t) (big : n < 2 ^ 64) (h : t.x.p.prog.isSome) (w : Who u t.x.p q) (nk : ¬ (look (tables t.x.p) t.x.p).Known) {P : Prop} : ∀ T, (sightAt u t.x.p).net q = some T → T.v.Known → P := fun T e k => by
  have e : netAt u t.x.p q = some T := e
  rw [(Bg.runs_as R big h w).2] at e; cases e; exact absurd k nk
/-- **who names a process that is there** isn't refused: the answer of system call 14 is 0 -/
theorem Begun.names_there (Bg : Begun cf N img p X u y t0) (R : RunsT u t0 n t) (I : Interrupted u t (.int 128) t1) (w : Who u t.x.p q) (low : t.x.p.ip.toNat < 2 ^ 47) (Q : Passes u Quiet t1 n' k' t') (big : n + n' < 2 ^ 64) (h' : t'.x.p.prog.isSome)
    (g : t.x.p.st.g 0 = 14) (to : Present u t.x.p (t.x.p.st.g 5).toNat) : ∃ T', netAt u t'.x.p q = some T' ∧ T'.v.st.g 0 = 0 := by
  obtain ⟨m, m', o, Sh, Sh', Rc, nz, ⟨r1, T, st⟩, _⟩ := Bg.once_ R I Q big h'
  have r := (Sh.runs q).1 w
  have r0 : m.r 0 = 14 := by rw [← show (t.x.p.st.g 0).toNat = m.r 0 from Sh.reg rax, g]; rfl
  have r5 : (t.x.p.st.g 5).toNat = m.r 5 := Sh.reg 5
  have r16 : m.r 16 < 2 ^ 47 := by rw [← Sh.cpu (by decide)]; exact low
  have st : Trap.Step 0 { m with r := r1 } (.trap 0) m' := st
  have T : Trap.Talks 0 m.h 0 m.r o r1 := T
  obtain rfl := T.same fun a => by have := a.2.1; omega
  have l := (Sh.there _).1 to
  have a := (Trap.call_admits Rc r r16 st r0).1 (.inr (by rw [← r5]; exact l))
  have l' := (Trap.trap_keeps Rc r.1 (.inr (Trap.goes_on r16 (by omega))) st).1
  have pr' := (Sh'.there q).2 l'
  exact ⟨_, netAt_some pr', by show OneCpu.W (regOf u t'.x.p q 0) = 0; rw [Sh'.regs l' (by decide), a]; rfl⟩
/-- **Every step of every program**, known or not, and what the kernel does about it, until a program runs again, is what `Shift` in `Ward.lean` says -/
theorem Begun.shift (Bg : Begun cf N img p X u y t0) (R : RunsT u t0 n t) (w : Who u t.x.p q) {k : What} (no : k ≠ .other) (M : Move u q t z k) (Q : Passes u Quiet z n' k' t') (big : n + n' < 2 ^ 64) (h' : t'.x.p.prog.isSome) :
    Shift q (sightAt u t.x.p) (sightAt u t'.x.p) (deed k) := by
  have b0 : n < 2 ^ 64 := by omega
  have pr := M.prog no
  have only := (Bg.fit R b0 pr).2.1
  -- a stranger is interrupted
  have wild : ∀ {e : Event} {d : Deed}, ¬ (look (tables t.x.p) t.x.p).Known → Interrupted u t e z → Shift q (sightAt u t.x.p) (sightAt u t'.x.p) d := fun {e d} nk I => by
    obtain ⟨es, a, b⟩ := Bg.stranger_by R I w nk Q big h'
    exact ⟨Bg.stirs R I w Q big h', ⟨_, NBy.nil.snoc a, b⟩, Bg.unknown R b0 pr w nk, fun _ T e K => Bg.unknown R b0 pr w nk T e K⟩
  cases M with
  | other => exact absurd rfl no
  | @device v _ I =>
    by_cases K : (look (tables t.x.p) t.x.p).Known
    rotate_left
    · exact wild K I
    have c := Bg.device_change R I w K.1 Q big h'
    have ew := Bg.device_who R I K.1 Q big h'
    have c0 := c
    cases c0 with
    | device _ en _ _ ewi =>
      have en : netAt u t'.x.p = netAt u t.x.p := en
      have ewi : t'.x.p.port.wire = t.x.p.port.wire := ewi
      refine ⟨Bg.stirs R I w Q big h', ⟨[], ?_, by show t'.x.p.port.wire = t.x.p.port.wire ++ []; rw [ewi, List.append_nil]⟩, fun _ _ _ => ⟨c, .inl ⟨rfl, en, ew, ewi⟩⟩, fun h => by cases h⟩
      show NBy q (netAt u t.x.p) (notesAt u t.x.p) [] (netAt u t'.x.p) (notesAt u t'.x.p)
      rw [en, ew]; exact .nil
  | @op T any o nx st ip _ _ L e1 e2 W D =>
    obtain rfl := only T L
    obtain rfl := quiet_same Q W.prog
    have c := Bg.op_change R b0 pr w e1 e2 W D
    obtain ⟨⟨q1, w1, s⟩, we⟩ := Bg.op_net R b0 pr e1 e2 W D
    obtain ⟨one, nq⟩ := Bg.runs_as R b0 pr w
    obtain rfl := one q1 w1
    have en := Bg.goes_notes R pr W.passes (by omega) W.prog
    have ft := Bg.fit_notes (Bg.within R b0 W).1 b0 W.prog
    rw [en] at ft
    have a : NAct (netAt u t.x.p) (notesAt u t.x.p) q1 [] (netAt u t'.x.p) (notesAt u t'.x.p) := by
      rw [en]
      exact ⟨.step s, quiet_heed nq (.inr fun c => by have c : (look (tables t.x.p) t.x.p).next = none := Solo.View.calls_next c; rw [c] at e1; cases e1) ft⟩
    have we : t'.x.p.port.wire = t.x.p.port.wire ++ List.filterMap onWire [] := by rw [we]; exact (List.append_nil _).symm
    exact ⟨Bg.stirs_goes R pr w W.passes (by omega) W.prog, ⟨_, NBy.nil.snoc a, we⟩, fun _ _ _ => ⟨c, .inr ⟨by show Deed.op ≠ .device; nofun, [], a, we⟩⟩, fun h => by cases h⟩
  | @call y1 T d _ _ L cs g ow e1 I =>
    obtain rfl := only T L
    have R1 := runsT_prog R pr g
    have w1 : Who u y1.x.p q := by rw [e1]; exact w
    have S := stirs_before e1 (Bg.stirs R1 I w1 Q big h')
    have en : notesAt u y1.x.p = notesAt u t.x.p := by rw [e1]; rfl
    have ew : y1.x.p.port.wire = t.x.p.port.wire := by rw [e1]; exact ow.wire
    by_cases low : (t.x.p.ip + 2).toNat < 2 ^ 47
    · obtain ⟨es, a, b⟩ := Bg.call_by R1 I (Bg.called_due R b0 pr w cs low e1) Q big h'
      rw [en] at a; rw [ew] at b
      refine ⟨S, ⟨_, NBy.nil.snoc a, b⟩, fun _ _ _ => ⟨Bg.call_change R pr w cs low g ow e1 I Q big h', .inr ⟨by show Deed.call ≠ .device; nofun, es, a, b⟩⟩, fun _ T e K g14 to => ?_⟩
      have e : netAt u t.x.p q = some T := e
      rw [(Bg.runs_as R b0 pr w).2] at e; cases e
      have to := there_of to
      exact Bg.names_there R1 I w1 (by rw [e1]; exact low) Q big h' (by rw [e1]; exact g14) (by rw [e1]; exact to)
    · have nk1 : ¬ (look (tables t.x.p) t.x.p).Known := fun K => by
        rcases K.2 with ⟨o, nx, e, _⟩ | ⟨_, h⟩
        · rw [Solo.View.calls_next cs] at e; cases e
        · exact low h
      have nk2 : ¬ (look (tables y1.x.p) y1.x.p).Known := fun K => low (by have := K.1; rw [e1] at this; exact this)
      have a1 := Bg.edge_by R b0 pr w nk1 e1 R1 I.prog
      obtain ⟨es, a, b⟩ := Bg.stranger_by R1 I w1 nk2 Q big h'
      rw [ew] at b
      exact ⟨S, ⟨_, (NBy.nil.snoc a1).snoc a, b⟩, Bg.unknown R b0 pr w nk1, fun _ T e K => Bg.unknown R b0 pr w nk1 T e K⟩
  | @wild T _ _ L nx nc g =>
    obtain rfl := only T L
    have nk : ¬ (look (tables t.x.p) t.x.p).Known := fun K => not_wild K nx nc
    cases pz : z.x.p.prog with
    | none =>
      obtain ⟨e, I⟩ := Bg.left R b0 pr g pz
      exact wild nk I
    | some _ =>
      have pz : z.x.p.prog.isSome := by rw [pz]; rfl
      obtain rfl := quiet_same Q pz
      have we : t'.x.p.port.wire = t.x.p.port.wire ++ List.filterMap onWire [] := by rw [Bg.mute R b0 pr g pz]; exact (List.append_nil _).symm
      exact ⟨Bg.stirs_goes R pr w (goes_one pr g pz) (by omega) pz, ⟨_, NBy.nil.snoc (Bg.wild_by R b0 pr w nk g pz), we⟩, Bg.unknown R b0 pr w nk, fun _ T e K => Bg.unknown R b0 pr w nk T e K⟩
/-- **Whatever every such step keeps is always true**, whenever a program runs, on every run, and nothing is asked of the programs -/
theorem Begun.holds_any (Bg : Begun cf N img p X u y t0) (R : RunsT u t0 n t) (h : t.x.p.prog.isSome) {I : Sight → Prop} (i0 : I (sightAt u t.x.p)) (keep : ∀ {a b q d}, I a → Shift q a b d → I b) (O : Obey u t n' t') :
    n + n' < 2 ^ 64 → ∀ {n2 k2 t2}, Passes u Quiet t' n2 k2 t2 → n + n' + n2 < 2 ^ 64 → t2.x.p.prog.isSome → I (sightAt u t2.x.p) := by
  induction O with
  | nil => intro _ n2 k2 t2 P _ h2; rw [quiet_same P h]; exact i0
  | @kernel n1 y1 z1 O ne pn g ih =>
    intro big n2 k2 t2 P big2 h2
    have P1 := (Passes.nil (u := u) (P := Quiet) (t1 := y1)).snoc ne g fun a => by rw [pn] at a; cases a
    exact ih (by omega) (P1.trans P) (by omega) h2
  | @device n1 y1 z1 v O I ih =>
    intro big n2 k2 t2 P big2 h2
    have R1 := O.runs Bg R big
    obtain ⟨q, wq, _⟩ := Bg.runner R1 big I.prog
    exact keep (ih big .nil big I.prog) (Bg.shift R1 wq (k := .device) nofun (.device wq I) P big2 h2)
  | @op n1 y1 z1 T any o nx st ip O pr L e1 e2 W D ih =>
    intro big n2 k2 t2 P big2 h2
    have R1 := O.runs Bg R big
    obtain ⟨q, wq, _⟩ := Bg.runner R1 big pr
    exact keep (ih big .nil big pr) (Bg.shift R1 wq (k := .op) nofun (.op pr wq L e1 e2 W D) P big2 h2)
  | @call n1 y1 y2 z1 T d O pr L cs g ow e1 I ih =>
    intro big n2 k2 t2 P big2 h2
    have R1 := O.runs Bg R big
    obtain ⟨q, wq, _⟩ := Bg.runner R1 big pr
    exact keep (ih big .nil big pr) (Bg.shift R1 wq (k := .call) nofun (.call pr wq L cs g ow e1 I) P big2 h2)
  | @wild n1 y1 z1 T O pr L no nc g ih =>
    intro big n2 k2 t2 P big2 h2
    have R1 := O.runs Bg R big
    obtain ⟨q, wq, _⟩ := Bg.runner R1 big pr
    exact keep (ih big .nil big pr) (Bg.shift R1 wq (k := .wild) nofun (.wild pr wq L no nc g) P big2 h2)
end

/-! ## Part 3. The theorem -/
section
variable {cf : Config.CompilerConfig} {N : Nat} {img : Nat → Nat} {p : X86.Asm.program} {X : X86.PMem} {u : ULay} {y : PLay} {t0 t t1 t' z : TFull} {n n' n1 k' q x K : Nat} {e : Event} {r : Nat → TFull} {k : Nat → What} {i : Nat}
variable [End]
omit [End] in
/-- **The devices do their part for the process `q`**: the port sends what it is given; the timer ends each turn of another program some time; and devices interrupt `q` at most `K` times between two of its calls.  Nothing is said about how often they interrupt others.  `n`: how often `user` had been entered before -/
structure Cared (u : ULay) (y : PLay) (q K n : Nat) (r : Nat → TFull) (k : Nat → What) : Prop where
  kindly : Kindly y (procs r)
  ticks : TicksTo u q n r
  slow : Slow K (mine u r k q)
/-- a program that runs is awake -/
theorem Begun.up_here (Bg : Begun cf N img p X u y t0) (R : RunsT u t0 n t) (big : n < 2 ^ 64) (h : Here u q t) : Up u t.x.p q := by
  obtain ⟨f, ef⟩ := Option.isSome_iff_exists.1 h.1
  obtain ⟨⟨m1, l, o, s0, c, _, _, _, Hs, _, M, _, _⟩, _, _⟩ := Bg.later means_quiet R .nil (by omega) ef ef
  obtain ⟨_, m, F, _⟩ := OneCpu.user_known Hs M.user
  exact (M.up F h.2.1).1.2 (Trap.runs_awake F.reached (((M.shown F ef).runs _).1 h.2))
/-- **No process is forgotten, whatever the others are**: on an endless run from a moment `r 0` on, on which each program does what its instructions say as long as that is known, and anything if not, and the devices do their part for `q`, the process `q` is as `Ward.lean` has it -/
theorem Begun.watched (Bg : Begun cf N img p X u y t0) (R : RunsT u t0 n (r 0)) (E : Everybody u n r k) (D : Cared u y q K n r k) :
    Watched q K (2 ^ 64 - 1 - n) (fun i => sightAt u (r i).x.p) (fun i x => Here u x (r i)) (fun i => deed (mine u r k q i)) (ent u (procs r)) := by
  have Rs : ∀ {i}, n + ent u (procs r) i < 2 ^ 64 → RunsT u t0 (n + ent u (procs r) i) (r i) := fun {i} big => by
    have := (Everybody.obey (n := n) (n1 := 0) .nil E i big).runs Bg R (by omega)
    rwa [Nat.zero_add] at this
  have spans : ∀ {x}, Spans u x n r := fun {x} => E.spans Bg Rs
  have e1 : ∀ {i}, (r i).x.p.prog.isSome → ent u (procs r) (i + 1) = ent u (procs r) i := fun {i} h => by show _ + entries u (r i).x.p = _; rw [entries_none h]; rfl
  -- the step of the program that runs
  have mv : ∀ {i x}, n + ent u (procs r) i < 2 ^ 64 → Here u x (r i) → k i ≠ .other ∧ Move u x (r i) (r (i + 1)) (k i) := fun {i x} big hx => by
    have M := E i big
    generalize k i = ki at M
    cases M with
    | kernel _ pn => have := hx.1; rw [pn] at this; cases this
    | @prog x' _ wx no M =>
      obtain rfl := ((Bg.runs_as (Rs big) big hx.1 hx.2).1 x' wx)
      exact ⟨no, M⟩
  have nothere : ∀ {i}, ¬ Here u q (r i) → mine u r k q i = .other := fun {i} nq => if_neg nq
  have here_ : ∀ {i}, Here u q (r i) → mine u r k q i = k i := fun {i} nq => if_pos nq
  -- another program runs, and `q` is awake: if the kernel takes over, it neither comes to its end nor halts, and `q` won't wait long
  have waits : ∀ {i x t1 e}, n + ent u (procs r) i < 2 ^ 64 → Here u x (r i) → x ≠ q → (sightAt u (r i).x.p).net q ≠ none → (sightAt u (r i).x.p).up q → RunsT u t0 (n + ent u (procs r) i) t1 → Interrupted u t1 e (r (i + 1)) →
      t1.x.p.st.mem = (r i).x.p.st.mem → t1.x.p.cr3 = (r i).x.p.cr3 → Awaited u y (n + ent u (procs r) i) q 15 (r (i + 1)) := fun {i x t1 e} big hx ne hq uq Ra I em ec => by
    have pr := there_of hq
    have kw : ∀ i', kword u t1.x.p i' = kword u (r i).x.p i' := fun i' => by show OneCpu.wd _ _ = OneCpu.wd _ _; rw [em]
    have to : topOf u t1.x.p q = topOf u (r i).x.p q := by unfold topOf; rw [kw]
    refine Bg.awaits_up Ra I (by unfold Present at pr ⊢; rw [kw]; exact pr) (by have : Up u (r i).x.p q := uq; unfold Up at this ⊢; rw [kw]; exact this) fun h => ne ?_
    exact ((Bg.runs_as (Rs big) big hx.1 hx.2).1 q (Bg.who_ (Rs big) big hx.1 pr (by rw [← to, ← h, ec]))).symm
  -- when a program leaves the processor, it has been interrupted
  have left_ : ∀ {i x}, n + ent u (procs r) i < 2 ^ 64 → Here u x (r i) → (r (i + 1)).x.p.prog = none → ∃ t1 e, RunsT u t0 (n + ent u (procs r) i) t1 ∧ Interrupted u t1 e (r (i + 1)) ∧ t1.x.p.st.mem = (r i).x.p.st.mem ∧ t1.x.p.cr3 = (r i).x.p.cr3 := fun {i x} big hx pn => by
    obtain ⟨no, M⟩ := mv big hx
    have R1 := Rs big
    generalize k i = ki at M no
    cases M with
    | other => exact absurd rfl no
    | device _ I => exact ⟨_, _, R1, I, rfl, rfl⟩
    | op _ _ _ _ _ W _ => have := W.prog; rw [pn] at this; cases this
    | @call y1 _ _ pr _ _ _ g _ ey I => exact ⟨y1, _, runsT_prog R1 pr g, I, by rw [ey], by rw [ey]⟩
    | wild pr _ _ _ _ g => obtain ⟨e, I⟩ := Bg.left R1 big pr g pn; exact ⟨_, e, R1, I, rfl, rfl⟩
  refine ⟨fun le => ent_mono le, fun {i} big a => ?_, fun {i} big a => ?_, fun {i x} hx big other self => ?_, ?_, fun {a b} le big no => ?_⟩
  · have b0 : n + ent u (procs r) i < 2 ^ 64 := by omega
    have R1 := Rs b0
    obtain ⟨_, nq⟩ := Bg.runs_as R1 b0 a.1 a.2
    refine ⟨Bg.up_here R1 b0 a, _, nq, fun Kn => ?_⟩
    have Kn : (look (tables (r i).x.p) (r i).x.p).Known := Kn
    have only := (Bg.fit R1 b0 a.1).2.1
    obtain ⟨no, M⟩ := mv b0 a
    show deed (mine u r k q i) = _ ∨ deed (mine u r k q i) = _ ∧ _ ∨ deed (mine u r k q i) = _ ∧ _
    rw [here_ a]
    generalize k i = ki at M no
    cases M with
    | other => exact absurd rfl no
    | device => exact .inl rfl
    | op _ _ L e => obtain rfl := only _ L; exact .inr (.inr ⟨rfl, fun c => by rw [show (look (tables (r i).x.p) (r i).x.p).next = none from Solo.View.calls_next c] at e; cases e⟩)
    | call _ _ L cs => obtain rfl := only _ L; exact .inr (.inl ⟨rfl, cs⟩)
    | wild _ _ L nx nc => obtain rfl := only _ L; exact (not_wild Kn nx nc).elim
  · show deed _ = _; rw [nothere a]; rfl
  · -- the next moment at which a program runs
    have b0 : n + ent u (procs r) i < 2 ^ 64 := by omega
    have R1 := Rs b0
    obtain ⟨one, nx⟩ := Bg.runs_as R1 b0 hx.1 hx.2
    obtain ⟨no, M⟩ := mv b0 hx
    have only := (Bg.fit R1 b0 hx.1).2.1
    have dk : x = q → deed (k i) = deed (mine u r k q i) := fun e => by subst e; rw [here_ hx]
    cases pn : (r (i + 1)).x.p.prog with
    | some f =>
      have p1 : (r (i + 1)).x.p.prog.isSome := by rw [pn]; rfl
      have b1 : n + ent u (procs r) (i + 1) < 2 ^ 64 := by rw [e1 hx.1]; exact b0
      obtain ⟨x', wx', _⟩ := Bg.runner (Rs b1) b1 p1
      refine ⟨i + 1, _, Nat.lt_succ_self _, ⟨x', p1, wx'⟩, fun m a b => by omega, by rw [e1 hx.1]; omega, fun e => ⟨dk e, fun w => ⟨e1 hx.1, p1, ?_⟩⟩, Bg.shift R1 hx.2 no M .nil b0 p1⟩
      subst e
      obtain ⟨T, tq, Kn, _⟩ := self rfl
      cases (show netAt u (r i).x.p x = some T from tq).symm.trans nx
      have Kn : (look (tables (r i).x.p) (r i).x.p).Known := Kn
      generalize k i = ki at M no
      cases M with
      | other => exact absurd rfl no
      | device _ I => have := I.none; rw [pn] at this; cases this
      | op pr _ L ex e2 W Dd => obtain rfl := only _ L; exact (Bg.executed R1 b0 pr hx.2 e2 W Dd).1
      | call _ _ _ _ _ _ _ I => have := I.none; rw [pn] at this; cases this
      | wild _ _ L nx nc => obtain rfl := only _ L; exact (not_wild Kn nx nc).elim
    | none =>
      -- the kernel goes on until a program runs again
      have R2 : RunsT u t0 (n + ent u (procs r) i) (r (i + 1)) := by
        obtain ⟨t1, e, Ra, I, _⟩ := left_ b0 hx pn
        exact runsT_prog Ra I.prog I.1
      have opn : ∀ {d k t'}, Passes u Quiet (r (i + 1)) d k t' → n + ent u (procs r) i + d < 2 ^ 64 → ¬ Ended t'.x.p ∧ ¬ Halted y t'.x.p := fun {d k' t'} P b => by
        by_cases c : x = q
        rotate_left
        · obtain ⟨hq, uq⟩ := other c
          obtain ⟨t1, e, Ra, I, em, ec⟩ := left_ b0 hx pn
          exact (waits b0 hx c hq uq Ra I em ec).open_ (P.imp fun _ _ h => h.elim) b
        subst c
        obtain ⟨T, tq, Kn, cl⟩ := self rfl
        cases (show netAt u (r i).x.p x = some T from tq).symm.trans nx
        have Kn : (look (tables (r i).x.p) (r i).x.p).Known := Kn
        have cl : deed (mine u r k x i) = .call → (r i).x.p.st.g rax ≠ 6 ∧ ((r i).x.p.st.g rax = 10 → Noted u (r i).x.p x) := cl
        rw [here_ hx] at cl
        generalize k i = ki at M no cl
        cases M with
        | other => exact absurd rfl no
        | @device v _ I => exact (Bg.awaits_ R1 I hx.2 Kn.1 (.inl ⟨v, rfl⟩)).open_ (P.imp fun _ _ h => h.elim) b
        | op _ _ _ _ _ W _ => have := W.prog; rw [pn] at this; cases this
        | @call y1 T d' pr _ L cs g ow ey I =>
          obtain rfl := only T L
          obtain ⟨n6, n10⟩ := cl rfl
          have low1 : y1.x.p.ip.toNat < 2 ^ 47 := by rw [ey]; exact call_low Kn cs
          have w1 : Who u y1.x.p x := by rw [ey]; exact hx.2
          have R3 := runsT_prog R1 pr g
          by_cases ten : (r i).x.p.st.g rax = 10
          · have nt := n10 ten
            exact Bg.noted_open R3 I w1 low1 (by rw [ey]; exact ten) (by rw [ey]; exact nt) P b
          · exact (Bg.awaits_ R3 I w1 low1 (.inr ⟨rfl, by rw [ey]; exact n6, by rw [ey]; exact ten⟩)).open_ (P.imp fun _ _ h => h.elim) b
        | wild _ _ L nx nc => obtain rfl := only _ L; exact (not_wild Kn nx nc).elim
      obtain ⟨j, d1, k1, lj, hj, ej, ld, P, nj⟩ := Bg.reach_ (q := q) spans D.kindly (i := i + 1) (by rw [e1 hx.1]; exact R2) (by rw [e1 hx.1]; omega)
      rw [e1 hx.1] at ej
      obtain ⟨a, b⟩ := opn P (by omega)
      have hj := hj.resolve_right fun x => x.elim a b
      obtain ⟨x', wx', _⟩ := Bg.runner (P.runs R2) (by omega) hj
      refine ⟨j, _, lj, ⟨x', hj, wx'⟩, fun m a b x h => not_here (nj m a b) h, by omega, fun e => ⟨dk e, fun w => ?_⟩, Bg.shift R1 hx.2 no M P (by omega) hj⟩
      -- an instruction doesn't lead to the kernel
      exfalso
      subst e
      obtain ⟨T, tq, Kn, _⟩ := self rfl
      cases (show netAt u (r i).x.p x = some T from tq).symm.trans nx
      have Kn : (look (tables (r i).x.p) (r i).x.p).Known := Kn
      have w : deed (mine u r k x i) = .op := w
      rw [here_ hx] at w
      generalize k i = ki at M no w
      cases M with
      | other => exact absurd rfl no
      | device => cases w
      | op _ _ _ _ _ W _ => have := W.prog; rw [pn] at this; cases this
      | call => cases w
      | wild _ _ L nx nc => obtain rfl := only _ L; exact not_wild Kn nx nc
  · -- it has its turn
    have go : ∀ (d : Nat) {i x}, Here u x (r i) → (sightAt u (r i).x.p).net q ≠ none → (sightAt u (r i).x.p).up q → ent u (procs r) i + 15 < 2 ^ 64 - 1 - n → (r (i + d)).x.p.prog = none → ∃ j, i ≤ j ∧ Here u q (r j) ∧ ent u (procs r) j ≤ ent u (procs r) i + 15 := fun d => by
      induction d with
      | zero => intro i x hx _ _ _ pn; have := hx.1; rw [Nat.add_zero] at pn; rw [pn] at this; cases this
      | succ d ih =>
        intro i x hx hq uq big pn
        by_cases c : x = q
        · subst c; exact ⟨i, Nat.le_refl _, hx, Nat.le_add_right _ _⟩
        have b0 : n + ent u (procs r) i < 2 ^ 64 := by omega
        cases p1 : (r (i + 1)).x.p.prog with
        | none =>
          obtain ⟨t1, e, Ra, I, em, ec⟩ := left_ b0 hx p1
          obtain ⟨j, d', k', l1, ej, ld, _, hj, _⟩ := (waits b0 hx c hq uq Ra I em ec).back Bg (runsT_prog Ra I.prog I.1) spans D.kindly D.ticks 15 (i := i + 1) .nil (by rw [e1 hx.1]; rfl) (by omega) (by rw [e1 hx.1]; omega)
          exact ⟨j, by omega, hj, by rw [ej, e1 hx.1]; omega⟩
        | some f =>
          have p1 : (r (i + 1)).x.p.prog.isSome := by rw [p1]; rfl
          have b1 : n + ent u (procs r) (i + 1) < 2 ^ 64 := by rw [e1 hx.1]; exact b0
          obtain ⟨x', wx', _⟩ := Bg.runner (Rs b1) b1 p1
          obtain ⟨no, M⟩ := mv b0 hx
          have S := Bg.shift (Rs b0) hx.2 no M .nil b0 p1
          obtain ⟨_, s, _⟩ := S.acts
          obtain ⟨j, l1, hj, ej⟩ := ih (i := i + 1) ⟨p1, wx'⟩ (s.there c hq) ((S.stirs.others q (Ne.symm c) hq).1 uq) (by rw [e1 hx.1]; exact big) (by rw [show i + 1 + d = i + (d + 1) by omega]; exact pn)
          exact ⟨j, by omega, hj, by rw [e1 hx.1] at ej; exact ej⟩
    intro i x hx hq uq big
    by_cases c : x = q
    · subst c; exact ⟨i, Nat.le_refl _, hx, Nat.le_add_right _ _⟩
    have b0 : n + ent u (procs r) i < 2 ^ 64 := by omega
    obtain ⟨jn, l1, pn⟩ := D.ticks i b0 hx.1 fun h => c (((Bg.runs_as (Rs b0) b0 hx.1 hx.2).1 q h).symm)
    exact go (jn - i) hx hq uq big (by rw [show i + (jn - i) = jn by omega]; exact pn)
  · have := devices_devs (g := mine u r k q) (a := a) (b - a)
    rw [show a + (b - a) = b by omega] at this
    rw [this]
    refine Nat.add_le_add_left (D.slow a (b - a) fun m l1 l2 e => no m l1 (by omega) ?_) _
    show deed _ = _; rw [e]; rfl

/-! ### The order of turns -/
theorem Passes.entered {P : Proc → Proc → Prop} (Q : Passes u P t1 n' k' t') (pn : t1.x.p.prog = none) (h : t'.x.p.prog.isSome) : 1 ≤ k' := by
  induction Q with
  | nil => rw [pn] at h; cases h
  | @snoc n1 k1 y1 z _ _ _ _ ih =>
    cases ey : y1.x.p.prog with
    | some _ => have := ih (by rw [ey]; rfl); omega
    | none => rw [show begins y1.x.p z.x.p = 1 from if_pos ⟨ey, h⟩]; omega
/-- **The process `x` is awake when `q` is interrupted, or calls the kernel**: as long as `x` hasn't had its turn, `q` has none either -/
theorem Begun.before (Bg : Begun cf N img p X u y t0) (R : RunsT u t0 n t) (I : Interrupted u t e t1) (w : Who u t.x.p q) (pr : Present u t.x.p x) (up : Up u t.x.p x) (ne : x ≠ q) (Q : Passes u (Idle u (· = x)) t1 n' k' t') (big : n + n' < 2 ^ 64) (h' : t'.x.p.prog.isSome) : ¬ Who u t'.x.p q := by
  intro w'
  have nc : t.x.p.cr3 ≠ topOf u t.x.p x := fun c => ne ((Bg.runs_as R (by omega) I.prog w).1 x (Bg.who_ R (by omega) I.prog pr c))
  have el := Bg.elsewhere_ R I pr (.inl nc) Q big
  have k1 := Q.entered I.none h'
  obtain ⟨f, ef⟩ := Option.isSome_iff_exists.1 I.prog
  obtain ⟨f', ef'⟩ := Option.isSome_iff_exists.1 h'
  obtain ⟨⟨m1, l, o, s0, c, c1, w0, s0', c', Hs, i, P, M, M', _⟩, _, _⟩ := Bg.between means_elsewhere R I el big ef ef'
  obtain ⟨lv, et⟩ := M.there pr.1 pr.2
  have small := Trap.Entry.UserCode.root_small Hs M.user lv
  have Ne := Trap.Entry.UserCode.near_before (X := X) (H0 := Trap.image 0 img) (e := e) M.user lv (by have := up; unfold Up at this; rw [M.bits pr.1] at this; exact this) fun c0 => nc (by rw [et]; exact BitVec.eq_of_toNat_eq (by rw [M.same.cr3, c0, OneCpu.W_nat small]))
  rw [et, OneCpu.W_nat small] at P
  obtain ⟨m', F', ds⟩ := Trap.Entry.UserCode.user_before Hs i Ne P M'.user
  obtain ⟨_, m, F, _⟩ := OneCpu.user_known Hs M.user
  have a := Trap.Entry.UserCode.cur_is F.reached (((M.shown F ef).runs q).1 w)
  have b := Trap.Entry.UserCode.cur_is F'.reached (((M'.shown F' ef').runs q).1 w')
  rw [F.shows.h] at a
  rw [a, b] at ds
  have : Trap.dist q x < 16 := Nat.mod_lt _ (by decide)
  omega
/-- as long as a process doesn't run, the run is one on which it doesn't -/
theorem Begun.without (Bg : Begun cf N img p X u y t0) (Rs : ∀ {i}, n + ent u (procs r) i < 2 ^ 64 → RunsT u t0 (n + ent u (procs r) i) (r i)) (E : Everybody u n r k) {a : Nat} : ∀ (d : Nat), (∀ m, a ≤ m → m < a + d → ¬ Here u x (r m)) → n + ent u (procs r) (a + d) < 2 ^ 64 →
    ∃ n' k', Passes u (Idle u (· = x)) (r a) n' k' (r (a + d)) ∧ ent u (procs r) (a + d) = ent u (procs r) a + n' := fun d => by
  induction d with
  | zero => exact fun _ _ => ⟨0, 0, .nil, rfl⟩
  | succ d ih =>
    intro no big
    have le : ent u (procs r) (a + d) ≤ ent u (procs r) (a + (d + 1)) := ent_mono (by omega)
    obtain ⟨n', k', P, e⟩ := ih (fun m l1 l2 => no m l1 (by omega)) (by omega)
    have es : ent u (procs r) (a + (d + 1)) = ent u (procs r) (a + d) + entries u (r (a + d)).x.p := rfl
    have nh := no (a + d) (by omega) (by omega)
    have sp := (E.spans Bg Rs : Spans u x n r) (a + d) (by omega)
    cases pn : (r (a + d)).x.p.prog with
    | none =>
      have M := E (a + d) (by omega)
      generalize k (a + d) = ki at M
      cases M with
      | kernel ne _ g => exact ⟨_, _, P.snoc ne g fun h => (by rw [pn] at h; cases h), by rw [es, e, Nat.add_assoc]⟩
      | prog _ nk M => have := M.prog nk; rw [pn] at this; cases this
    | some f =>
      have pr : (r (a + d)).x.p.prog.isSome := by rw [pn]; rfl
      have ne : ¬ Ended (r (a + d)).x.p := fun E => by have := E.1; rw [pn] at this; cases this
      exact ⟨_, _, P.trans ((sp ne fun h w => nh ⟨h, w⟩).2 pr), by rw [es, entries_none pr]; exact e⟩
/-- **When the process `q` has called the kernel, everybody else who is awake then has his turn before `q` has one again**, whoever the programs are, and whatever they and the devices do -/
theorem Begun.sharing (Bg : Begun cf N img p X u y t0) (R : RunsT u t0 n (r 0)) (E : Everybody u n r k) :
    Many.Sharing q (2 ^ 64 - 1 - n) (fun i => sightAt u (r i).x.p) (fun i x => Here u x (r i)) (fun i => deed (mine u r k q i)) (ent u (procs r)) := by
  intro i j c ij big hi wc hj no cq hc up
  have Rs : ∀ {i}, n + ent u (procs r) i < 2 ^ 64 → RunsT u t0 (n + ent u (procs r) i) (r i) := fun {i} big => by
    have := (Everybody.obey (n := n) (n1 := 0) .nil E i big).runs Bg R (by omega)
    rwa [Nat.zero_add] at this
  have mo : ent u (procs r) (i + 1) ≤ ent u (procs r) j := ent_mono ij
  have mo1 : ent u (procs r) i ≤ ent u (procs r) (i + 1) := Nat.le_add_right _ _
  have b0 : n + ent u (procs r) i < 2 ^ 64 := by omega
  have pr : Present u (r i).x.p c := there_of hc
  have up : Up u (r i).x.p c := up
  refine Classical.byContradiction fun nc => ?_
  have nh : ∀ m, i + 1 ≤ m → m < i + 1 + (j - (i + 1)) → ¬ Here u c (r m) := fun m l1 l2 h => nc ⟨m, by omega, by omega, h⟩
  obtain ⟨n', k', P, e⟩ := Bg.without Rs E (x := c) (a := i + 1) (j - (i + 1)) nh (by rw [show i + 1 + (j - (i + 1)) = j by omega]; omega)
  rw [show i + 1 + (j - (i + 1)) = j by omega] at P e
  -- the call
  have M := E i b0
  have wc : deed (mine u r k q i) = .call := wc
  rw [show mine u r k q i = k i from if_pos hi] at wc
  generalize k i = ki at M wc
  cases M with
  | kernel _ pn => have := hi.1; rw [pn] at this; cases this
  | @prog x' _ wx nk M =>
    cases M with
    | @call y1 T d pr1 _ L cs g ow ey I =>
      have w1 : Who u y1.x.p q := by rw [ey]; exact hi.2
      have R1 := runsT_prog (Rs b0) pr1 g
      have e0 : ent u (procs r) (i + 1) = ent u (procs r) i := by show _ + entries u (r i).x.p = _; rw [entries_none pr1]; rfl
      exact Bg.before R1 I w1 (by rw [ey]; exact pr) (by rw [ey]; exact up) cq P (by omega) hj.1 hj.2
    | _ => cases wc

/-! ## Part 4. There are such runs -/
omit [End] in
theorem Obey.does [End] {k : What} (O : Obey u t n t1) (M : DoesAll u t1 z k) : Obey u t (n + entries u t1.x.p) z := by
  cases M with
  | kernel ne pn g => exact O.kernel ne pn g
  | prog wq no M =>
    rw [entries_none (M.prog no), Nat.add_zero]
    cases M with
    | other _ _ _ => exact absurd rfl no
    | device _ I => exact O.device I
    | op a _ b c d e g => exact O.op a b c d e g
    | call a _ b c d e g I => exact O.call a b c d e g I
    | wild a _ b c d e => exact O.wild a b c d e
/-- **From every moment there is a step on which the port does what one wants**: the kernel's; or what the program `q` does, if it runs, and it isn't interrupted; or the timer interrupts another program -/
theorem Begun.beats_ward (Bg : Begun cf N img p X u y t0) (R0 : RunsT u t0 n t1) (big : n < 2 ^ 64) (ne : ¬ Ended t1.x.p) (Kn : Here u q t1 → (look (tables t1.x.p) t1.x.p).Known) {d : Uart} (ow : Trap.Entry.Port.Own t1.x.p.port d) :
    ∃ z k, Beats y (Cuts u q) (fun a z _ => ∃ k, DoesAll u a z k ∧ (k = .device → ¬ Here u q a)) t1 d z k := by
  cases pn : t1.x.p.prog with
  | none =>
    obtain ⟨z, g, l⟩ := Bg.port_steps R0 big pn ne ow
    exact ⟨z, .other, ⟨.other, .kernel ne pn g, nofun⟩, nofun, l, fun h => by rw [pn] at h; cases h⟩
  | some f0 =>
    have pr : t1.x.p.prog.isSome := by rw [pn]; rfl
    by_cases wh : Who u t1.x.p q
    rotate_left
    · obtain ⟨x, wx, _⟩ := Bg.runner R0 big pr
      obtain ⟨z, I, e⟩ := Bg.timer_ R0 big pr ow
      exact ⟨z, .other, ⟨.device, .prog wx nofun (.device wx I), fun _ h => wh h.2⟩, nofun, .inl e, fun _ _ => I.none⟩
    have Kn := Kn ⟨pr, wh⟩
    have cut : ∀ {z}, Cuts u q t1 z := fun _ n => absurd wh n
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
      exact ⟨t2, .op, ⟨.op, .prog wh nofun (.op pr wh L e ex W2 D2), nofun⟩, nofun, .inl (by rw [e2]), cut⟩
    · obtain ⟨f, ef⟩ := Option.isSome_iff_exists.1 pr
      have leg : legal f.toNat = true := by
        obtain ⟨⟨m1, l, o, s0, c, _, _, _, Hs, _, M, _, _⟩, _, _⟩ := Bg.later means_quiet R0 .nil (by omega) ef ef
        obtain ⟨_, m, Fn, _⟩ := OneCpu.user_known Hs M.user
        rw [M.fl]; exact Fn.leg M.user
      obtain ⟨y1, g, e1⟩ := steps_with ef leg (t1.x.p.ip + 2) ow
      have R1 := runsT_prog R0 pr g
      have h1 : y1.x.p.prog.isSome := by rw [e1]; exact pr
      obtain ⟨z1, I, pe⟩ := Bg.interrupts_ (e := .int 128) R1 big h1 (show 128 < 256 by decide) (show 128 < 256 by decide)
      exact ⟨z1, .call, ⟨.call, .prog wh nofun (.call pr wh L cs g ow e1 I), nofun⟩, nofun, .inl (by rw [pe, e1]), cut⟩
/-- **From every moment on there is an endless run on which the devices do their part for `q`**, whatever the others are: no device interrupts `q`, each other program is interrupted at once, and the port has always sent the last character; and any text is typed meanwhile.
    For that the kernel may not come to its end (`al`), and `q` has to be a program that is known (`Kn`) -/
theorem Begun.lives_ward (Bg : Begun cf N img p X u y t0) (R : RunsT u t0 n t) (al : ∀ {n' t'}, Obey u t n' t' → n + n' < 2 ^ 64 → ¬ Ended t'.x.p) (Kn : ∀ {n' t'}, Obey u t n' t' → n + n' < 2 ^ 64 → Here u q t' → (look (tables t'.x.p) t'.x.p).Known) (x : List (Fin 256)) :
    ∃ r k, r 0 = t ∧ Everybody u n r k ∧ Cared u y q 0 n r k ∧ Unhurried (procs r) ∧ Types (x.map Fin.val) (procs r) := by
  obtain ⟨r, _, e0, mv, _, Ki, cu, Un, Ty⟩ := chosen_run (u := u) (y := y) (Ex := Cuts u q) (Mv := fun a z _ => ∃ k, DoesAll u a z k ∧ (k = .device → ¬ Here u q a)) (fun _ _ _ _ => rfl) (fun m a => ∃ n1, m = n + n1 ∧ Obey u t n1 a)
    (fun ⟨n1, e, O⟩ big ow => by subst e; exact Bg.beats_ward (O.runs Bg R big) big (al O big) (Kn O big) ow) (fun {m a z k} ⟨n1, e, O⟩ _ ⟨_, M, _⟩ => by subst e; exact ⟨_, Nat.add_assoc _ _ _, O.does M⟩) ⟨0, rfl, .nil⟩ x
  have ch : ∀ i, ∃ k, (n + ent u (procs r) i < 2 ^ 64 → DoesAll u (r i) (r (i + 1)) k) ∧ (k = .device → ¬ Here u q (r i)) := fun i => by
    by_cases b : n + ent u (procs r) i < 2 ^ 64
    · obtain ⟨k, a, c⟩ := mv i b; exact ⟨k, fun _ => a, c⟩
    · exact ⟨.other, fun h => absurd h b, nofun⟩
  refine ⟨r, fun i => (ch i).choose, e0, fun i b => (ch i).choose_spec.1 b, ⟨Ki, fun i _ => cuts_tick cu i, fun a x _ => ?_⟩, Un, Ty⟩
  have : ∀ x, devs (mine u r (fun i => (ch i).choose) q) a x = 0 := fun x => by
    induction x with
    | zero => rfl
    | succ x ih =>
      show devs _ a x + (if mine u r (fun i => (ch i).choose) q (a + x) = .device then 1 else 0) = 0
      rw [ih, if_neg]
      unfold mine; split
      · rename_i h; exact fun e => (ch (a + x)).choose_spec.2 e h
      · nofun
  rw [this]; exact Nat.le_refl _
end
end KernelRuns
#print axioms KernelRuns.Begun.shift
#print axioms KernelRuns.Begun.watched
#print axioms KernelRuns.Begun.sharing
#print axioms KernelRuns.Begun.lives_ward
