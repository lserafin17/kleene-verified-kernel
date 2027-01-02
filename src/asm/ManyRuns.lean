-- SPDX-License-Identifier: LicenseRef-INRIA-CompCert
/-
  All programs do what their instructions say, on the kernel in the finished file: what they find, together, is the machine of `Many.lean`.

  `Obeys.lean` follows one process, whose window for messages is closed, while the others do what they like.  Here every program that runs is one whose instructions the processor executes (`Obey`), and they may send each other messages, start others, and end.
  `netAt` reads all processes from the processor and the bytes of its memory: registers, page tables, windows.  `Everyone` says that this is always a state of the machine in `Many.lean`, and that what is written and read there is what has gone over the wire of the serial port.
  So whatever is proved about a number of programs on that small machine holds on the real one, with a scheduler, interrupts at any time, page tables, and a processor that remembers translations.

    Part 1  all processes, in bytes (`netAt`)                                       Part 4  an instruction of a program (`Begun.op_net`)
    Part 2  runs on which all programs do what their instructions say (`Obey`)      Part 5  where the machine is (`Where`), and the wire at every moment (`Begun.wire_all`)
    Part 3  an interrupt, and what follows (`Begun.due_runs`, `Begun.due_ends`)     Part 6  there are such runs, and any process can be the next one (`Begun.one_step`, `Begun.turn_of`); the theorem (`Everyone`)

  Main theorem: `Begun.everyone`, for compiled kernels.  For the running kernel in the finished file see `KernelMany.lean`.
  Trusted here: `Obey`, as `Obeys` in Obeys.lean: that a processor executes the instruction that `Solo.View.next` finds, as `Machine.lean` says.
  This file depends on code under INRIA's non-commercial license (see ../README.md).
-/
import Obeys
import Many
open Evaluate MIR.Cl MIR.Cl.KernelMain MIR.Calls.Paging MIR.Calls.Paging.Process
open CompCert4Lean CompCert4Lean.Common CompCert4Lean.Common.AST CompCert4Lean.Common.Events CompCert4Lean.Common.Memory CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Lib.Integers
open Machine Lower PlainCalls PlainWorld OutsideNums
open Trap.Entry (Cpu Event legal)
open Trap.Entry.UserCode (ULay Round Hist Called CStep Phase Along AlongN Idles entry Once user_once user_stops user_alone)
open Trap.Entry.Port (PLay Call onWire Uart)
open Trap.Entry.Tlb (Uses)
open OneCpu (Proc XCode Go Act)
open TlbBytes (TFull TStep TLeads Held Current past now root)
open X86 (userO)
open Solo (Leads look tables Did Within Fit viewOf viewOf_congr first wire_grows)
open Many (Net Task Steps alone net)
set_option maxRecDepth 100000
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace KernelRuns

/-! ## Part 1. All processes, in bytes -/
/-- where the window of `q` is; or, if it is closed, who has closed it, as `Many.lean` writes it: `c + 1` for a message of the process `c`, and else 0 -/
def spotAt (u : ULay) (b : Proc) (q : Nat) : Nat := if winLen u b q = 0 then (signer u b q + 1) % 17 else winAt u b q
/-- the process `q` with the program `v`, its window, and who may use it -/
def slotAt (u : ULay) (b : Proc) (q : Nat) (v : Solo.View) : Task := ⟨v, spotAt u b q, winLen u b q, allowed u b q⟩
/-- **The process `q`**, whether it runs or not: its registers, what its page tables lead to, and its window -/
def taskAt (u : ULay) (b : Proc) (q : Nat) : Task := slotAt u b q (viewOf (regOf u b q) fun va a => sight u b q va a)
open Classical in
/-- **All processes that the kernel has**, as the machine of `Many.lean` has them, read from the processor and the bytes of the memory -/
noncomputable def netAt (u : ULay) (b : Proc) : Net := fun q => if Present u b q then some (taskAt u b q) else none
/-- when no process is there -/
def nobody : Net := fun _ => none
section
variable {u : ULay} {b : Proc} {q : Nat}
theorem netAt_some (p : Present u b q) : netAt u b q = some (taskAt u b q) := if_pos p
theorem netAt_none (p : ¬ Present u b q) : netAt u b q = none := if_neg p
theorem Shown.slot {m : Trap.Mach} (Sh : Shown u b m) (l : q < 16) (v : Solo.View) : slotAt u b q v = Many.slot m q v := by
  unfold slotAt spotAt Many.slot Many.spot; rw [Sh.at_ l, Sh.len l, Sh.who_ l, Sh.may_ l]
/-- it is what `Many.lean` says about the state of Trap.lean that the machine shows -/
theorem Shown.net {m : Trap.Mach} (Sh : Shown u b m) : netAt u b = net m := funext fun q => by
  by_cases l : live 0 m.h q
  · rw [netAt_some ((Sh.there q).2 l), Many.net_live l]
    unfold taskAt Many.task
    rw [viewOf_congr (fun i hi => Sh.regs l hi) (Sh.sees_ l), Sh.slot l.1]
  · rw [netAt_none fun p => l ((Sh.there q).1 p), Many.net_dead l]
end

/-! ## Part 2. Runs on which all programs do what their instructions say -/
section
variable {cf : Config.CompilerConfig} {N : Nat} {img : Nat → Nat} {p : X86.Asm.program} {X : X86.PMem} {u : ULay} {y : PLay} {t0 t t1 t' : TFull} {n n' k' : Nat} {e : Event} {q : Nat}
variable [End]
open Classical in
/-- **A run on which every program does what its instructions say**, from `t` on; the number says how often `user` has been entered.  It is `Obeys` in Obeys.lean, for all programs at once: the kernel does what its code says (`kernel`); a program that runs, whichever it is, may be interrupted by a device (`device`);
    if the processor finds a known instruction, whose accesses are allowed, that is what happens (`op`); if it finds `int 128`, the kernel is called (`call`); and in all other cases anything can happen that the machine allows (`wild`) -/
inductive Obey (u : ULay) (t : TFull) : Nat → TFull → Prop
  | nil : Obey u t 0 t
  | kernel {n y z} : Obey u t n y → ¬ Ended y.x.p → y.x.p.prog = none → TStep y (some z) → Obey u t (n + if y.x.p.prog = none ∧ y.x.p.ip = W (u.int.loc entry) then 1 else 0) z
  | device {n y z v} : Obey u t n y → Interrupted u y (.irq v) z → Obey u t n z
  | op {n y z T any o nx st ip} : Obey u t n y → y.x.p.prog.isSome → Leads y T → (look T y.x.p).next = some (o, nx) → exec ⟨(look T y.x.p).rd, (look T y.x.p).wr, any⟩ nx o (look T y.x.p).st = some (st, ip) →
      Within y z → Did T y.x.p st ip z.x.p → Obey u t n z
  | call {n y y1 z T d} : Obey u t n y → y.x.p.prog.isSome → Leads y T → (look T y.x.p).calls → TStep y (some y1) → Trap.Entry.Port.Own y.x.p.port d → y1.x.p = { y.x.p with ip := y.x.p.ip + 2, port := d } → Interrupted u y1 (.int 128) z → Obey u t n z
  | wild {n y z T} : Obey u t n y → y.x.p.prog.isSome → Leads y T → (∀ any o nx, (look T y.x.p).next = some (o, nx) → exec ⟨(look T y.x.p).rd, (look T y.x.p).wr, any⟩ nx o (look T y.x.p).st = none) → ¬ (look T y.x.p).calls → TStep y (some z) → Obey u t n z
/-- it is a run of the machine -/
theorem Obey.runs (Bg : Begun cf N img p X u y t0) (R : RunsT u t0 n t) (O : Obey u t n' t') : n + n' < 2 ^ 64 → RunsT u t0 (n + n') t' := by
  induction O with
  | nil => exact fun _ => R
  | kernel _ ne _ g ih => intro big; rw [← Nat.add_assoc]; exact (ih (by omega)).snoc ne g
  | device _ I ih => exact fun big => runsT_prog (ih big) I.prog I.1
  | op _ _ _ _ _ W _ ih => exact fun big => (Bg.within (ih big) big W).1
  | call _ h _ _ g _ _ I ih => exact fun big => runsT_prog (runsT_prog (ih big) h g) I.prog I.1
  | wild _ h _ _ _ g ih => exact fun big => runsT_prog (ih big) h g
theorem Obey.trans {t2 : TFull} (O : Obey u t n t1) (O2 : Obey u t1 n' t2) : Obey u t (n + n') t2 := by
  induction O2 with
  | nil => exact O
  | kernel _ a b c ih => rw [← Nat.add_assoc]; exact ih.kernel a b c
  | device _ a ih => exact ih.device a
  | op _ a b c d e f ih => exact ih.op a b c d e f
  | call _ a b c d e f g ih => exact ih.call a b c d e f g
  | wild _ a b c d e ih => exact ih.wild a b c d e
/-- while the kernel is at work, it goes on -/
theorem Obey.passes (O : Obey u t n t1) (P : Passes u Quiet t1 n' k' t') : Obey u t (n + n') t' := by
  induction P with
  | nil => exact O
  | @snoc _ _ y z _ ne g co ih =>
    rw [← Nat.add_assoc]
    refine ih.kernel ne ?_ g
    cases h : y.x.p.prog with
    | none => rfl
    | some _ => exact (co (by rw [h]; rfl)).elim

/-! ## Part 3. What an interrupt does to all processes -/
omit [End] in
/-- **What an interrupt does**, in words of `Many.lean`: nothing, if it was a device; and one step of the process `q`, if that has called the kernel -/
def Moved (e : Event) (q : Nat) (M : Net) (es : List Trap.Io) (M' : Net) : Prop := (∃ v, e = .irq v) ∧ M' = M ∧ es = [] ∨ e = .int 128 ∧ Many.Step M q es M'
omit [End] in
theorem Moved.steps {M M' : Net} {es : List Trap.Io} (h : Moved e q M es M') : Steps M es M' := by
  rcases h with ⟨_, rfl, rfl⟩ | ⟨_, h⟩
  · exact .nil
  · exact .snoc .nil h
omit [End] in
/-- `trap` runs once -/
theorem once_net {m m1 : Trap.Mach} {o1 : List Trap.Io} {H0 : FailKAT.Heap MIR.Val} (Rc : Trap.Reached 0 X H0 m) (nz : m.c ≠ 0) (low : m.r 16 < 2 ^ 47) (O : Once 0 m e.why o1 m1) {M : Net}
    (ev : (∃ v, e = .irq v) ∧ M = net m ∨ e = .int 128 ∧ ∃ s, Trap.Running 0 m q ∧ s.calls ∧ viewOf m.r (Many.mem m q) = { s with ip := s.ip + 2 } ∧ M = (net m).put q (some (Many.slot m q s))) :
    ∃ es, Moved e q M es (net m1) ∧ es.filterMap onWire = o1.filterMap onWire := by
  obtain ⟨r1, T, st⟩ := O
  rcases ev with ⟨⟨v, rfl⟩, rfl⟩ | ⟨rfl, s, r, cs, es, rfl⟩
  · have nw := Trap.Entry.irq_ne v
    have w := Trap.beat_iff.1 (Trap.Entry.beat_irq v)
    generalize e1 : (Event.irq v).why = why at T st nw w
    have a : Trap.asked why m.r = 256 := by
      unfold Trap.asked; rw [if_neg fun h => nw h.1, if_neg fun h : Trap.Asks why m.r => nw h.1]
    have w0 : ([] : List Trap.Io).filterMap onWire = o1.filterMap onWire := by
      cases T with
      | quiet => rfl
      | out h => omega
      | rest h => exact absurd h.1 nw
      | inp h => exact absurd h.1 nw
    obtain rfl := T.same fun a => nw a.1
    exact ⟨[], .inl ⟨⟨v, rfl⟩, Many.device_net Rc st w low, rfl⟩, w0⟩
  · obtain ⟨es', a, b⟩ := Many.call_net Rc r low T st cs es
    exact ⟨es', .inr ⟨rfl, a⟩, b⟩
/-- the machine in `t`, in words of Trap.lean -/
theorem Begun.shows' (Bg : Begun cf N img p X u y t0) (R : RunsT u t0 n t) (big : n < 2 ^ 64) (h : t.x.p.prog.isSome) : ∃ m, Shown u t.x.p m ∧ Trap.Reached 0 X (Trap.image 0 img) m ∧ m.c ≠ 0 := let ⟨m, a, b, c, _⟩ := Bg.shows R big h; ⟨m, a, b, c⟩
/-- the program that runs, with its view -/
theorem Begun.runner (Bg : Begun cf N img p X u y t0) (R : RunsT u t0 n t) (big : n < 2 ^ 64) (h : t.x.p.prog.isSome) : ∃ q, Who u t.x.p q ∧ (∀ x, Who u t.x.p x → x = q) ∧ netAt u t.x.p q = some (slotAt u t.x.p q (look (tables t.x.p) t.x.p)) := by
  obtain ⟨m, Sh, Rc, nz, q, r⟩ := Bg.shows R big h
  have F := (Bg.fit R big h).1
  refine ⟨q, (Sh.runs q).2 r, fun x w => Many.runs_one Rc r ((Sh.runs x).1 w), ?_⟩
  rw [netAt_some ((Sh.there q).2 r.1), Sh.look F r]
  unfold taskAt
  rw [viewOf_congr (r' := m.r) (S' := found m q) (fun i hi => (Sh.regs r.1 hi).trans (if_pos r.2)) (Sh.sees_ r.1)]
/-- **What is still to be done for the program that has been interrupted**: nothing, if it was a device; or `N1` has the process `q` in front of its `int 128` -/
def Due (u : ULay) (t : TFull) (e : Event) (q : Nat) (N1 : Net) : Prop := t.x.p.ip.toNat < 2 ^ 47 ∧ ((∃ v, e = .irq v) ∧ N1 = netAt u t.x.p ∨
  e = .int 128 ∧ ∃ s, Who u t.x.p q ∧ s.calls ∧ look (tables t.x.p) t.x.p = { s with ip := s.ip + 2 } ∧ N1 = (netAt u t.x.p).put q (some (slotAt u t.x.p q s)))
theorem Begun.due (Bg : Begun cf N img p X u y t0) (R : RunsT u t0 n t) (big : n < 2 ^ 64) (h : t.x.p.prog.isSome) {m m1 : Trap.Mach} {o1 : List Trap.Io} {N1 : Net} (Sh : Shown u t.x.p m) (Rc : Trap.Reached 0 X (Trap.image 0 img) m) (nz : m.c ≠ 0) (D : Due u t e q N1) (O : Once 0 m e.why o1 m1) :
    ∃ es, Moved e q N1 es (net m1) ∧ es.filterMap onWire = o1.filterMap onWire := by
  obtain ⟨low, ev⟩ := D
  refine once_net Rc nz (by rw [← Sh.cpu (by decide)]; exact low) O (ev.imp (fun ⟨a, b⟩ => ⟨a, b.trans Sh.net⟩) fun ⟨a, s, w, cs, es, b⟩ => ⟨a, s, (Sh.runs q).1 w, cs, ?_, ?_⟩)
  · rw [← es, Sh.look (Bg.fit R big h).1 ((Sh.runs q).1 w)]
  · rw [b, Sh.net, Sh.slot w.1]
/-- **After an interrupt, when some program runs again**, if none has done anything in between -/
theorem Begun.due_runs (Bg : Begun cf N img p X u y t0) (R : RunsT u t0 n t) (I : Interrupted u t e t1) {N1 : Net} (D : Due u t e q N1) (Q : Passes u Quiet t1 n' k' t') (big : n + n' < 2 ^ 64) (h' : t'.x.p.prog.isSome) :
    ∃ es, Moved e q N1 es (netAt u t'.x.p) ∧ t'.x.p.port.wire = t.x.p.port.wire ++ es.filterMap onWire := by
  obtain ⟨f, ef⟩ := Option.isSome_iff_exists.1 I.prog
  obtain ⟨f', ef'⟩ := Option.isSome_iff_exists.1 h'
  obtain ⟨⟨m1, l, o, s0, c, c1, w, s0', c', Hs, i, P, M, M', wi, _⟩, _, _⟩ := Bg.between means_quiet R I Q big ef ef'
  obtain ⟨_, m, F, _⟩ := OneCpu.user_known Hs M.user
  obtain ⟨m', O, F', _⟩ := user_once Hs F i P M'.user
  obtain ⟨es, a, b⟩ := Bg.due R (by omega) I.prog (M.shown F ef) F.reached (F.user.1 M.user) D O
  exact ⟨es, by rw [(M'.shown F' ef').net]; exact a, by rw [wi, b]⟩
/-- **... or when the kernel comes to its end**: then nobody is left -/
theorem Begun.due_ends (Bg : Begun cf N img p X u y t0) (R : RunsT u t0 n t) (I : Interrupted u t e t1) {N1 : Net} (D : Due u t e q N1) (Q : Passes u Quiet t1 n' k' t') (big : n + n' < 2 ^ 64) (E : Ended t'.x.p) :
    ∃ es, Moved e q N1 es nobody ∧ t'.x.p.port.wire = t.x.p.port.wire ++ es.filterMap onWire := by
  obtain ⟨f, ef⟩ := Option.isSome_iff_exists.1 I.prog
  have R1 := runsT_prog R I.prog I.1
  have Bg' := Bg
  obtain ⟨Ck, hi, B, Rm, F, Fi, s, H, n0⟩ := Bg
  obtain ⟨m1, l, o, s0, c, c1, Hs, i, M, we, F1⟩ := follow_event Ck hi B means_quiet (tlb_runs Ck hi B Rm F Fi s H n0 R (by omega)).1 ef I.2 (Q.paths Ck hi B Rm F Fi s H n0 R1 (by omega)) (by omega)
  cases F1 with
  | user K _ _ _ I' _ _ => exact absurd (I'.safe B.user_).2.choose_spec (ended_stops B.stop E)
  | io K _ on_ D _ _ => exact absurd (D.safe B.io B.tab K.calm.cr3 on_).2.choose_spec (ended_stops B.stop E)
  | kern K H' Al =>
    obtain ⟨h, g⟩ := K.stops Ck hi B (by omega) E.2 H'
    obtain ⟨_, m, Fn, _⟩ := OneCpu.user_known Hs M.user
    obtain ⟨m', O, R', z⟩ := user_stops Hs Fn i Al g
    obtain ⟨es, a, b⟩ := Bg'.due R (by omega) I.prog (M.shown Fn ef) Fn.reached (Fn.user.1 M.user) D O
    have nb : net m' = nobody := funext fun q => Many.net_dead ((Trap.halts_empty R' z).1 q)
    refine ⟨es, nb ▸ a, ?_⟩
    rw [K.wire, we, b]; simp only [List.filterMap_append, List.append_assoc]

/-! ## Part 4. What a program does by itself -/
omit [End] in
/-- a program goes on running -/
def Goes (_ b' : Proc) : Prop := b'.prog.isSome
omit [End] in
theorem means_goes : Means u Goes (fun _ c' => c'.mode = .user) := fun _ _ _ T' h => (runs_iff T').1 h
theorem _root_.Solo.Within.passes (W : Within t t') : Passes u Goes t 0 0 t' := by
  induction W with
  | nil => exact .nil
  | @snoc y1 z P g pr c ih =>
    have := ih.snoc (fun E => by have := P.prog; rw [E.1] at this; cases this) g fun _ => pr
    rwa [steps_none P.prog, show begins y1.x.p z.x.p = 0 from if_neg fun h => by have := P.prog; rw [h.1] at this; cases this] at this
/-- **An instruction of a program changes this program**, as `Machine.lean` says, and no other process -/
theorem Begun.op_net (Bg : Begun cf N img p X u y t0) (R : RunsT u t0 n t) (big : n < 2 ^ 64) (h : t.x.p.prog.isSome) {any o nx st ip} (e1 : (look (tables t.x.p) t.x.p).next = some (o, nx))
    (e : exec ⟨(look (tables t.x.p) t.x.p).rd, (look (tables t.x.p) t.x.p).wr, any⟩ nx o (look (tables t.x.p) t.x.p).st = some (st, ip)) (W : Within t t') (D : Did (tables t.x.p) t.x.p st ip t'.x.p) :
    (∃ q, Who u t.x.p q ∧ Many.Step (netAt u t.x.p) q [] (netAt u t'.x.p)) ∧ t'.x.p.port.wire = t.x.p.port.wire := by
  obtain ⟨q, w, one, nq⟩ := Bg.runner R big h
  obtain ⟨w2, a2, lk, we, _⟩ := Bg.executed R big h w e W D
  obtain ⟨q', w', one', nq'⟩ := Bg.runner (Bg.within R big W).1 big W.prog
  obtain rfl := one' q w2
  have kw := Bg.kwords R big h D
  obtain ⟨f, ef⟩ := Option.isSome_iff_exists.1 h
  obtain ⟨f', ef'⟩ := Option.isSome_iff_exists.1 W.prog
  obtain ⟨⟨m1, l, o', s0, c, wx, s0', c', Hs, P, M, M', _⟩, _, _⟩ := Bg.later means_goes R W.passes (by omega) ef ef'
  obtain ⟨_, m, F, _⟩ := OneCpu.user_known Hs M.user
  have Sh := M.shown F ef
  obtain ⟨m', F', r', k⟩ := user_alone Hs F M.user ((Sh.runs q).1 w) P.along M'.user
  have Sh' := M'.shown F' ef'
  have l := w.1
  have w1 : winAt u t'.x.p q = winAt u t.x.p q := kw _ (by omega) (by omega)
  have w2 : winLen u t'.x.p q = winLen u t.x.p q := kw _ (by omega) (by omega)
  have w3 : signer u t'.x.p q = signer u t.x.p q := by
    have e : kword u t'.x.p (131125 + q) = kword u t.x.p (131125 + q) := kw _ (by omega) (by omega)
    unfold signer; rw [e]
  have w4 : allowed u t'.x.p q = allowed u t.x.p q := by
    have e : kword u t'.x.p (131125 + q) = kword u t.x.p (131125 + q) := kw _ (by omega) (by omega)
    unfold allowed; rw [e]
  have wa : ∀ v, slotAt u t'.x.p q v = slotAt u t.x.p q v := fun v => by
    unfold slotAt spotAt; rw [w1, w2, w3, w4]
  have E : netAt u t'.x.p = (netAt u t.x.p).put q (netAt u t'.x.p q) := Many.put_eq (fun x nx => by rw [Sh'.net, Sh.net]; exact k x nx) rfl
  refine ⟨⟨q, w, ?_⟩, we⟩
  rw [E, nq', lk, wa]
  unfold slotAt at nq ⊢
  generalize look (tables t.x.p) t.x.p = s at nq e1 e ⊢
  generalize spotAt u t.x.p q = a at nq ⊢
  generalize winLen u t.x.p q = n at nq ⊢
  generalize allowed u t.x.p q = o at nq ⊢
  exact Many.Step.own nq (.op e1 e)

/-! ## Part 5. Where the machine is; the wire -/
/-- **Where the machine is**, in the state `z`: a program runs, and `Many.lean` leads from `N0` to all processes as they are, `es` has been written and read there, and is on the wire; or a program has been interrupted, in `y1`, nobody else has run since, and what it has asked for is still due.  `w0`: the wire at the beginning -/
inductive Where (u : ULay) (t0 : TFull) (N0 : Net) (w0 : List Trap.Io) (n : Nat) (z : TFull) : Prop
  | runs {es} : z.x.p.prog.isSome → Steps N0 es (netAt u z.x.p) → z.x.p.port.wire = w0 ++ es.filterMap onWire → Where u t0 N0 w0 n z
  | waits {es y1 z1 e q n1 n2 k N1} : RunsT u t0 n1 y1 → Interrupted u y1 e z1 → Passes u Quiet z1 n2 k z → n1 + n2 = n → Steps N0 es N1 → Due u y1 e q N1 → y1.x.p.port.wire = w0 ++ es.filterMap onWire → Where u t0 N0 w0 n z
theorem Where.settle (Bg : Begun cf N img p X u y t0) {N0 : Net} {w0 : List Trap.Io} {z : TFull} (S : Where u t0 N0 w0 n z) (big : n < 2 ^ 64) (h : z.x.p.prog.isSome) : ∃ es, Steps N0 es (netAt u z.x.p) ∧ z.x.p.port.wire = w0 ++ es.filterMap onWire := by
  cases S with
  | runs _ a b => exact ⟨_, a, b⟩
  | waits R I Q en St D c =>
    obtain ⟨es, a, b⟩ := Bg.due_runs R I D Q (by omega) h
    exact ⟨_, St.trans a.steps, by rw [b, c, List.filterMap_append, List.append_assoc]⟩
theorem Where.ends (Bg : Begun cf N img p X u y t0) {N0 : Net} {w0 : List Trap.Io} {z : TFull} (S : Where u t0 N0 w0 n z) (big : n < 2 ^ 64) (E : Ended z.x.p) : ∃ es, Steps N0 es nobody ∧ z.x.p.port.wire = w0 ++ es.filterMap onWire := by
  cases S with
  | runs h => rw [E.1] at h; cases h
  | waits R I Q en St D c =>
    obtain ⟨es, a, b⟩ := Bg.due_ends R I D Q (by omega) E
    exact ⟨_, St.trans a.steps, by rw [b, c, List.filterMap_append, List.append_assoc]⟩
/-- calling the kernel, seen from the state in which `int 128` has been executed -/
theorem Begun.called_due (Bg : Begun cf N img p X u y t0) (R : RunsT u t0 n t) (big : n < 2 ^ 64) (h : t.x.p.prog.isSome) (w : Who u t.x.p q) (cs : (look (tables t.x.p) t.x.p).calls) (low : (t.x.p.ip + 2).toNat < 2 ^ 47) {d} (e1 : t1.x.p = { t.x.p with ip := t.x.p.ip + 2, port := d }) : Due u t1 (.int 128) q (netAt u t.x.p) := by
  obtain ⟨q', _, one, nq⟩ := Bg.runner R big h
  obtain rfl := one q w
  refine ⟨by rw [e1]; exact low, .inr ⟨rfl, look (tables t.x.p) t.x.p, by rw [e1]; exact w, cs, by rw [e1]; rfl, ?_⟩⟩
  refine Many.put_eq (fun x nx => ?_) (by rw [e1]; exact nq)
  -- the others don't notice that the address is another one
  by_cases pr : Present u t.x.p x
  · have pr' : Present u t1.x.p x := by rw [e1]; exact pr
    rw [netAt_some pr, netAt_some pr']
    have nc : ¬ t.x.p.cr3 = topOf u t.x.p x := fun e => nx (one x (Bg.who_ R big h pr e))
    have rg : regOf u t.x.p x = regOf u t1.x.p x := funext fun i => by
      rw [e1]; unfold regOf
      rw [if_neg nc]; exact (if_neg nc).symm
    unfold taskAt; rw [rg, e1]; rfl
  · have pr' : ¬ Present u t1.x.p x := by rw [e1]; exact pr
    rw [netAt_none pr, netAt_none pr']
theorem Begun.where_ (Bg : Begun cf N img p X u y t0) (R : RunsT u t0 n t) (h : t.x.p.prog.isSome) (S : Many.Safe (netAt u t.x.p)) (O : Obey u t n' t') : n + n' < 2 ^ 64 → Where u t0 (netAt u t.x.p) t.x.p.port.wire (n + n') t' := by
  -- while a program runs, it is known how it goes on
  have known : ∀ {n1 y1 es}, RunsT u t0 n1 y1 → n1 < 2 ^ 64 → y1.x.p.prog.isSome → Steps (netAt u t.x.p) es (netAt u y1.x.p) → (look (tables y1.x.p) y1.x.p).Known := fun {n1 y1 es} R1 b h1 St => by
    obtain ⟨q, _, _, nq⟩ := Bg.runner R1 b h1
    exact S _ _ St q _ nq
  induction O with
  | nil => exact fun _ => .runs h .nil (List.append_nil _).symm
  | @kernel n1 y1 z1 O ne pn g ih =>
    intro big
    cases ih (by omega) with
    | runs a => rw [pn] at a; cases a
    | waits R1 I Q en St D c => exact .waits R1 I (Q.snoc ne g fun a => by rw [pn] at a; cases a) (by omega) St D c
  | @device n1 y1 z1 v O I ih =>
    intro big
    have R1 := O.runs Bg R big
    obtain ⟨es, a, b⟩ := (ih big).settle Bg big I.prog
    exact .waits (q := 0) R1 I .nil rfl a ⟨(known R1 big I.prog a).1, .inl ⟨⟨v, rfl⟩, rfl⟩⟩ b
  | @op n1 y1 z1 T any o nx st ip O pr L e1 e2 W D ih =>
    intro big
    have R1 := O.runs Bg R big
    obtain ⟨es, a, b⟩ := (ih big).settle Bg big pr
    obtain rfl := (Bg.fit R1 big pr).2.1 T L
    obtain ⟨⟨_, _, s⟩, we⟩ := Bg.op_net R1 big pr e1 e2 W D
    have := a.snoc s
    rw [List.append_nil] at this
    exact .runs W.prog this (we.trans b)
  | @call n1 y1 y2 z1 T d O pr L cs g ow e1 I ih =>
    intro big
    have R1 := O.runs Bg R big
    obtain ⟨es, a, b⟩ := (ih big).settle Bg big pr
    obtain rfl := (Bg.fit R1 big pr).2.1 T L
    have low : (y1.x.p.ip + 2).toNat < 2 ^ 47 := by
      rcases (known R1 big pr a).2 with ⟨o, nx, e, _⟩ | ⟨_, h⟩
      · rw [Solo.View.calls_next cs] at e; cases e
      · exact h
    obtain ⟨q, w, _, _⟩ := Bg.runner R1 big pr
    exact .waits (runsT_prog R1 pr g) I .nil rfl a (Bg.called_due R1 big pr w cs low e1) (by rw [e1]; exact ow.wire.trans b)
  | @wild n1 y1 z1 T O pr L no nc g ih =>
    intro big
    have R1 := O.runs Bg R big
    obtain ⟨es, a, b⟩ := (ih big).settle Bg big pr
    obtain rfl := (Bg.fit R1 big pr).2.1 T L
    rcases (known R1 big pr a).2 with ⟨o, nx, e, ex⟩ | h
    · have := ex ⟨false, false, false, false⟩
      rw [no _ o nx e] at this; cases this
    · exact absurd h.1 nc
/-- **The wire, at every moment**, also while the kernel is at work: what has gone over it since is exactly what is written and read on some steps of `Many.lean` -/
theorem Begun.wire_all (Bg : Begun cf N img p X u y t0) (R : RunsT u t0 n t) (h : t.x.p.prog.isSome) (S : Many.Safe (netAt u t.x.p)) (O : Obey u t n' t') (big : n + n' + 1 < 2 ^ 64) :
    ∃ es M, Steps (netAt u t.x.p) es M ∧ t'.x.p.port.wire = t.x.p.port.wire ++ es.filterMap onWire := by
  have W := Bg.where_ R h S O (by omega)
  obtain ⟨n3, k3, t2, P, l3, x, _⟩ := Bg.next_ (O.runs Bg R (by omega)) (by omega)
  have W2 := Bg.where_ R h S (O.passes P) (by omega)
  have fin : ∃ es M, Steps (netAt u t.x.p) es M ∧ t2.x.p.port.wire = t.x.p.port.wire ++ es.filterMap onWire := by
    rcases x with x | x
    · obtain ⟨es, a, b⟩ := W2.settle Bg (by omega) x; exact ⟨es, _, a, b⟩
    · obtain ⟨es, a, b⟩ := W2.ends Bg (by omega) x; exact ⟨es, _, a, b⟩
  obtain ⟨es, M, a, b⟩ := fin
  -- until now a part of that has gone over the wire
  obtain ⟨w3, e3⟩ := P.wire
  have front : ∃ w4, t'.x.p.port.wire = t.x.p.port.wire ++ w4 := by
    cases W with
    | runs _ _ c => exact ⟨_, c⟩
    | waits _ I Q _ _ _ c =>
      obtain ⟨w5, e5⟩ := wire_grows I.1
      obtain ⟨w6, e6⟩ := Q.wire
      exact ⟨_, by rw [e6, e5, c, List.append_assoc, List.append_assoc]⟩
  obtain ⟨w4, e4⟩ := front
  rw [e4, List.append_assoc, b] at e3
  obtain ⟨es', M', a', b'⟩ := a.cut (f := onWire) (v := w4) ⟨w3, (List.append_cancel_left e3).symm⟩
  exact ⟨es', M', a', by rw [e4, b']⟩

/-! ## Part 6. There are such runs, and any process can be the next one; the theorem -/
/-- **Whoever runs can make one step**: from a state in which a program runs, and it is known how it goes on, there is a run to a state after one step of `Many.lean`, by this process; and then a program runs, or the kernel has come to its end, since this was the last process, and it was over -/
theorem Begun.one_step (Bg : Begun cf N img p X u y t0) (R : RunsT u t0 n t) (h : t.x.p.prog.isSome) (w : Who u t.x.p q) (K : (netAt u t.x.p).Known) (big : n + 1 < 2 ^ 64) :
    ∃ n2 t2 es M, Obey u t n2 t2 ∧ n2 ≤ 1 ∧ Many.Step (netAt u t.x.p) q es M ∧ t2.x.p.port.wire = t.x.p.port.wire ++ es.filterMap onWire ∧ (t2.x.p.prog.isSome ∧ M = netAt u t2.x.p ∨ Ended t2.x.p ∧ M = nobody) := by
  obtain ⟨q', w', one, nq⟩ := Bg.runner R (by omega) h
  obtain rfl := one q w
  obtain ⟨F, _⟩ := Bg.fit R (by omega) h
  have C := (Bg.works n t R (by omega)).2.2.2.2
  have L : Leads t (tables t.x.p) := fun va a => ⟨fun _ => now t.x.p, fun _ => C.now_, (X86.userO_const _ _ _ _).symm⟩
  rcases (K q _ nq).2 with ⟨o, nx, e, ex⟩ | ⟨cs, low⟩
  · obtain ⟨⟨st, ip⟩, ex⟩ := Option.isSome_iff_exists.1 (ex ⟨false, false, false, false⟩)
    obtain ⟨t', W, D⟩ := Solo.does F h (fun t1 W => (Bg.within R (by omega) W).2) ex
    obtain ⟨⟨q1, w1, s⟩, we⟩ := Bg.op_net R (by omega) h e ex W D
    obtain rfl := one q1 w1
    exact ⟨0, t', [], _, .op .nil h L e ex W D, by decide, s, by rw [we]; exact (List.append_nil _).symm, .inl ⟨W.prog, rfl⟩⟩
  · obtain ⟨f, ef⟩ := Option.isSome_iff_exists.1 h
    have leg : legal f.toNat = true := by
      obtain ⟨⟨m1, l, o, s0, c, _, _, _, Hs, _, M, _, _⟩, _, _⟩ := Bg.later means_quiet R .nil (by omega) ef ef
      obtain ⟨_, m, Fn, _⟩ := OneCpu.user_known Hs M.user
      rw [M.fl]; exact Fn.leg M.user
    obtain ⟨t1, g, e1⟩ := steps_over ef leg (t.x.p.ip + 2)
    have R1 := runsT_prog R h g
    have h1 : t1.x.p.prog.isSome := by rw [e1]; exact h
    obtain ⟨t2, I⟩ := Bg.interrupts (e := .int 128) R1 (by omega) h1 (show 128 < 256 by decide) nofun
    obtain ⟨n3, k3, t3, P, l3, x, _⟩ := Bg.next_ (runsT_prog R1 I.prog I.1) (by omega)
    have O : Obey u t (0 + n3) t3 := (Obey.call .nil h L cs g (Trap.Entry.Port.Own.refl _) e1 I).passes P
    have D := Bg.called_due R (by omega) h w cs low e1
    have we : t1.x.p.port.wire = t.x.p.port.wire := by rw [e1]
    -- it is a step of this process
    have mine : ∀ {es M}, Moved (.int 128) q (netAt u t.x.p) es M → Many.Step (netAt u t.x.p) q es M := fun {es M} h => by
      rcases h with ⟨⟨_, e⟩, _⟩ | ⟨_, h⟩
      · cases e
      · exact h
    rw [Nat.zero_add] at O
    rcases x with x | x
    · obtain ⟨es, a, b⟩ := Bg.due_runs R1 I D P (by omega) x
      exact ⟨n3, t3, es, _, O, l3, mine a, by rw [b, we], .inl ⟨x, rfl⟩⟩
    · obtain ⟨es, a, b⟩ := Bg.due_ends R1 I D P (by omega) x
      exact ⟨n3, t3, es, _, O, l3, mine a, by rw [b, we], .inr ⟨x, rfl⟩⟩
/-- **Any process can be the next one**, awake or asleep: there is a run to a state in which it runs, all processes are as they were, and nothing has gone over the wire.  On the way the others are interrupted before they do anything -/
theorem Begun.turn_of (Bg : Begun cf N img p X u y t0) (R : RunsT u t0 n t) (h : t.x.p.prog.isSome) (pr : Present u t.x.p q) (K : (netAt u t.x.p).Known) (big : n + 16 < 2 ^ 64) :
    ∃ n2 t2, Obey u t n2 t2 ∧ n2 ≤ 16 ∧ t2.x.p.prog.isSome ∧ Who u t2.x.p q ∧ netAt u t2.x.p = netAt u t.x.p ∧ t2.x.p.port.wire = t.x.p.port.wire := by
  by_cases c : t.x.p.cr3 = topOf u t.x.p q
  · exact ⟨0, t, .nil, Nat.zero_le _, h, Bg.who_ R (by omega) h pr c, rfl, rfl⟩
  -- an interrupt by a device, and what follows, until some program runs
  have beat : ∀ {n1 a b c n2 k2 v}, RunsT u t0 n1 a → Interrupted u a (.irq v) b → Passes u Quiet b n2 k2 c → n1 + n2 < 2 ^ 64 → c.x.p.prog.isSome → netAt u a.x.p = netAt u t.x.p → netAt u c.x.p = netAt u t.x.p ∧ c.x.p.port.wire = a.x.p.port.wire := fun {n1 a b c n2 k2 v} Ra I P big hc e => by
    obtain ⟨x, _, _, nx⟩ := Bg.runner Ra (by omega) I.prog
    have low := (K x _ (e ▸ nx)).1
    obtain ⟨es, m, we⟩ := Bg.due_runs (q := 0) Ra I ⟨low, .inl ⟨⟨v, rfl⟩, rfl⟩⟩ P big hc
    rcases m with ⟨_, m, rfl⟩ | ⟨e, _⟩
    · exact ⟨m.trans e, by rw [we]; exact List.append_nil _⟩
    · cases e
  have q1 : ∀ {a b : Proc}, Quiet a b → Elsewhere (topOf u t.x.p q) a b := fun h => h.elim
  obtain ⟨t1, I⟩ := Bg.device R (by omega) h (.inr rfl)
  have R1 := runsT_prog R I.prog I.1
  have go : ∀ (j n' k' : Nat) (t' : TFull), k' + j = 16 → n' ≤ k' → Passes u (Elsewhere (topOf u t.x.p q)) t1 n' k' t' → Obey u t n' t' → t'.x.p.prog.isSome → netAt u t'.x.p = netAt u t.x.p → t'.x.p.port.wire = t.x.p.port.wire →
      ∃ n' k' t', Passes u (Elsewhere (topOf u t.x.p q)) t1 n' k' t' ∧ Obey u t n' t' ∧ n' ≤ 16 ∧ t'.x.p.prog.isSome ∧ t'.x.p.cr3 = topOf u t.x.p q ∧ netAt u t'.x.p = netAt u t.x.p ∧ t'.x.p.port.wire = t.x.p.port.wire := by
    intro j
    induction j with
    | zero => exact fun n' k' t' e le Q O h a b => ⟨n', k', t', Q, O, by omega, h, (Bg.typed_ R I pr.1 pr.2 (.inr c) Q (by omega)).2 (by omega) h, a, b⟩
    | succ j ih =>
      intro n' k' t' e le Q O h a b
      by_cases c1 : t'.x.p.cr3 = topOf u t.x.p q
      · exact ⟨n', k', t', Q, O, by omega, h, c1, a, b⟩
      · obtain ⟨t2, I2⟩ := Bg.device (Q.runs R1) (by omega) h (.inl rfl)
        have Q2 := Q.interrupted I2 c1
        obtain ⟨n3, k3, t3, P3, l3, x3, b3⟩ := Bg.next_ (Q2.runs R1) (by omega)
        have Q3 := Q2.trans (P3.imp fun _ _ => q1)
        have x3 : t3.x.p.prog.isSome := x3.resolve_right (Bg.typed_awaited_ R I pr.1 pr.2 (.inr c) Q3 (by omega))
        have b3 : k3 = 1 := by rw [b3 I2.none, if_pos x3]
        obtain ⟨a', b'⟩ := beat (Q.runs R1) I2 P3 (by omega) x3 a
        exact ih (n' + n3) (k' + k3) t3 (by omega) (by omega) Q3 ((O.device I2).passes P3) x3 a' (b'.trans b)
  obtain ⟨n3, k3, t3, P3, l3, x3, b3⟩ := Bg.next_ R1 (by omega)
  have Q3 := P3.imp (P' := Elsewhere (topOf u t.x.p q)) fun _ _ => q1
  have x3 : t3.x.p.prog.isSome := x3.resolve_right (Bg.typed_awaited_ R I pr.1 pr.2 (.inr c) Q3 (by omega))
  have b3 : k3 = 1 := by rw [b3 I.none, if_pos x3]
  obtain ⟨a0, b0⟩ := beat R I P3 (by omega) x3 rfl
  have O3 := (Obey.nil.device I).passes P3
  rw [Nat.zero_add] at O3
  obtain ⟨n4, k4, t4, Q4, O4, l4, h4, e4, a4, b4⟩ := go 15 n3 k3 t3 (by omega) (by omega) Q3 O3 x3 a0 b0
  obtain ⟨a, b⟩ := Bg.stays_ R I pr (.inl c) Q4 (by omega) h4
  exact ⟨n4, t4, O4, l4, h4, Bg.who_ (Q4.runs R1) (by omega) h4 a (e4.trans b.symm), a4, b4⟩
/-- at the beginning nobody has used the window of the first program, and everybody may -/
theorem Begun.first_signer (Bg : Begun cf N img p X u y t0) (Q : Passes u Quiet t0 n' k' t) (big : n' < 2 ^ 64) (h : t.x.p.prog.isSome) (w : Who u t.x.p q) : signer u t.x.p q = 16 ∧ allowed u t.x.p q = 16 := by
  obtain ⟨f, ef⟩ := Option.isSome_iff_exists.1 h
  obtain ⟨Ck, hi, B, Rm, Rd, Fi, s, H, n0⟩ := Bg
  cases Paths.dawn Ck hi B (Q.paths Ck hi B Rm Rd Fi s H n0 .nil (by omega)) with
  | kern K => rw [K.calm.prog] at h; cases h
  | @user _ b1 m1 s0 c K Bo I L we =>
    have M := Inside.mirror I ef
    cases L with
    | step m' => rw [M.user] at m'; cases m'
    | here Q =>
      obtain ⟨_, e, _, Fn⟩ := Q
      cases e
      have Sh := M.shown Fn ef
      have e := Bo.mark (by decide) ((Sh.runs q).1 w).1
      rw [Sh.who_ w.1, Sh.may_ w.1]
      exact ⟨by unfold Trap.writer; rw [e]; rfl, (congrArg Trap.warden e).trans rfl⟩
/-- **All programs together, from the state `t0` on, for ever.**  `t` is the first moment at which a program runs, on any path.  Then there is one process, `q`, with what its image gives.  If on the machine of `Many.lean` all processes that come from it always do something that is known, then on every run on which all programs do what their instructions say, to any later moment `t'`:
    * `wire`: there are steps of that machine in which exactly that is written and read which has gone over the wire since `t0`; also while the kernel is at work;
    * `runs`: if a program runs in `t'`, there are such steps that lead to all processes as they are then, in bytes; and the one that runs has what the processor has and finds;
    * `ends`: if the kernel has come to its end, there are such steps to a state without processes;
    * `goes`: and from a state in which a program runs, every process that is there can be the next one to make a step, and the run goes on after it -/
structure Everyone (img : Nat → Nat) (u : ULay) (t0 t : TFull) (n q : Nat) : Prop where
  number : q < 16
  start : netAt u t.x.p = alone q (first img)
  wire : Many.Safe (alone q (first img)) → ∀ {n' t'}, Obey u t n' t' → n + n' + 1 < 2 ^ 64 → ∃ es M, Steps (alone q (first img)) es M ∧ t'.x.p.port.wire = t0.x.p.port.wire ++ es.filterMap onWire
  runs : Many.Safe (alone q (first img)) → ∀ {n' t'}, Obey u t n' t' → n + n' + 1 < 2 ^ 64 → t'.x.p.prog.isSome →
    (∃ es, Steps (alone q (first img)) es (netAt u t'.x.p) ∧ t'.x.p.port.wire = t0.x.p.port.wire ++ es.filterMap onWire) ∧
    ∃ x T, Who u t'.x.p x ∧ netAt u t'.x.p x = some T ∧ T.v = look (tables t'.x.p) t'.x.p
  ends : Many.Safe (alone q (first img)) → ∀ {n' t'}, Obey u t n' t' → n + n' + 1 < 2 ^ 64 → Ended t'.x.p → ∃ es, Steps (alone q (first img)) es nobody ∧ t'.x.p.port.wire = t0.x.p.port.wire ++ es.filterMap onWire
  goes : Many.Safe (alone q (first img)) → ∀ {n' t'}, Obey u t n' t' → n + n' + 17 < 2 ^ 64 → t'.x.p.prog.isSome → ∀ x, netAt u t'.x.p x ≠ none →
    ∃ n2 t2 es M, Obey u t (n' + n2) t2 ∧ n2 ≤ 17 ∧ Many.Step (netAt u t'.x.p) x es M ∧ t2.x.p.port.wire = t'.x.p.port.wire ++ es.filterMap onWire ∧ (t2.x.p.prog.isSome ∧ M = netAt u t2.x.p ∨ Ended t2.x.p ∧ M = nobody)
/-- **Main theorem, for compiled kernels** -/
theorem Begun.everyone (Bg : Begun cf N img p X u y t0) {k : Nat} (Q : Passes u Quiet t0 n k t) (big : n < 2 ^ 64) (h : t.x.p.prog.isSome) : ∃ q, Everyone img u t0 t n q := by
  obtain ⟨q, w, z, v, o, e⟩ := Bg.first_view Q big h
  have R : RunsT u t0 n t := by have := Q.runs .nil; rwa [Nat.zero_add] at this
  obtain ⟨q', w', one, nq⟩ := Bg.runner R big h
  obtain rfl := one q w
  have fst : netAt u t.x.p = alone q (first img) := funext fun x => by
    unfold alone
    split
    · rename_i c; subst c
      rw [nq, v]; unfold slotAt spotAt; rw [z, (Bg.first_signer Q big h w).1, (Bg.first_signer Q big h w).2]; rfl
    · rename_i c; exact netAt_none fun p => c (o x p)
  have known : Many.Safe (alone q (first img)) → ∀ {n' t'}, Obey u t n' t' → n + n' + 1 < 2 ^ 64 → t'.x.p.prog.isSome → (netAt u t'.x.p).Known := fun S n' t' O big' h' => by
    obtain ⟨es, a, _⟩ := (Bg.where_ R h (fst ▸ S) O (by omega)).settle Bg (by omega) h'
    exact S _ _ (fst ▸ a)
  refine ⟨q, w.1, fst, fun S n' t' O big' => ?_, fun S n' t' O big' h' => ⟨?_, ?_⟩, fun S n' t' O big' E => ?_, fun S n' t' O big' h' x px => ?_⟩
  · obtain ⟨es, M, a, b⟩ := Bg.wire_all R h (fst ▸ S) O big'
    exact ⟨es, M, fst ▸ a, by rw [b, e]⟩
  · obtain ⟨es, a, b⟩ := (Bg.where_ R h (fst ▸ S) O (by omega)).settle Bg (by omega) h'
    exact ⟨es, fst ▸ a, by rw [b, e]⟩
  · obtain ⟨x, wx, _, nx⟩ := Bg.runner (O.runs Bg R (by omega)) (by omega) h'
    exact ⟨x, _, wx, nx, rfl⟩
  · obtain ⟨es, a, b⟩ := (Bg.where_ R h (fst ▸ S) O (by omega)).ends Bg (by omega) E
    exact ⟨es, fst ▸ a, by rw [b, e]⟩
  · have K := known S O (by omega) h'
    have R' := O.runs Bg R (by omega)
    have pr : Present u t'.x.p x := Classical.byContradiction fun c => px (netAt_none c)
    obtain ⟨n2, t2, O2, l2, h2, w2, e2, we2⟩ := Bg.turn_of R' h' pr K (by omega)
    obtain ⟨n3, t3, es, M, O3, l3, s3, we3, x3⟩ := Bg.one_step (O2.runs Bg R' (by omega)) h2 w2 (e2 ▸ K) (by omega)
    exact ⟨n2 + n3, t3, es, M, by rw [← Nat.add_assoc]; exact (O.trans O2).trans O3, by omega, e2 ▸ s3, by rw [we3, we2], x3⟩
end
end KernelRuns
#print axioms KernelRuns.Begun.everyone
