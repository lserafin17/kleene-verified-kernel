-- SPDX-License-Identifier: LicenseRef-INRIA-CompCert
/-
  **All programs whatsoever**, on the kernel in the finished file: what they are to each other is the machine of `Act` in `Pact.lean`.

  `ManyRuns.lean` is for programs that are known: if on the machine of `Many.lean` nobody ever does anything forbidden or unknown (`Safe`), then the processes in the bytes of the memory are always those of that machine.  Here nothing is asked of the programs.
  As long as it is known how a process goes on, it does that; if it isn't, the process is a stranger from then on, and may do anything.  That was in `Obey` from the beginning (`wild`), but `Safe` excluded it.
  So a theorem about one program that holds on the machine of `Act`, whoever the others are, holds on the real one for every image.

  The same with the kernel's notes about who has knocked (`notesAt`), on the machine of `NAct` in `Notes.lean`.

    Part 1  what is still due after an interrupt (`Owes`), for programs that are known and for strangers      Part 3  where the machine is (`Place`), and the wire at every moment
    Part 2  a step of a stranger by itself (`Begun.wild_net`)                                                  Part 4  the theorems (`Anyone`, `Begun.anyone`; `AnyNoted`, `Begun.noted`)

  Main theorems: `Begun.anyone`, `Begun.noted`, for compiled kernels.  For the running kernel in the finished file see `KernelOpen.lean` and `KernelNoted.lean`.
  Trusted here: nothing that isn't trusted in ManyRuns.lean; `Act` and `Acts` say what strangers may do.
  This file depends on code under INRIA's non-commercial license (see ../README.md).
-/
import ManyRuns
import Notes
open Evaluate MIR.Cl MIR.Cl.KernelMain MIR.Calls.Paging MIR.Calls.Paging.Process
open CompCert4Lean CompCert4Lean.Common CompCert4Lean.Common.AST CompCert4Lean.Common.Events CompCert4Lean.Common.Memory CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Lib.Integers
open Machine Lower PlainCalls PlainWorld OutsideNums
open Trap.Entry (Cpu Event legal)
open Trap.Entry.UserCode (ULay Round Hist Called CStep Phase Along AlongN Idles entry Once user_once user_stops user_alone)
open Trap.Entry.Port (PLay Call onWire Uart)
open Trap.Entry.Tlb (Uses)
open OneCpu (Proc XCode Go)
open TlbBytes (TFull TStep TLeads Held Current past now root)
open X86 (userO)
open Solo (Leads look tables Did Within Fit viewOf viewOf_congr first wire_grows)
open Many (Net Task Steps alone net Act Acts Notes notes Heed NAct NActs)
set_option maxRecDepth 100000
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace KernelRuns
section
variable {cf : Config.CompilerConfig} {N : Nat} {img : Nat → Nat} {p : X86.Asm.program} {X : X86.PMem} {u : ULay} {y : PLay} {t0 t t1 t' : TFull} {n n' k' : Nat} {e : Event} {q : Nat}
variable [End]

/-! ## Part 1. What is still due after an interrupt -/
omit [End] in
open Classical in
/-- **The kernel's notes about who has knocked at whom**, in the bytes of its memory: bit `c` for the process `c`; 0 for a process that isn't there -/
noncomputable def notesAt (u : ULay) (b : Proc) : Notes := fun q => if Present u b q then knockers u b q else 0
omit [End] in
theorem Shown.notes {b : Proc} {m : Trap.Mach} (Sh : Shown u b m) : notesAt u b = notes m := funext fun q => by
  by_cases l : live 0 m.h q
  · rw [Many.notes_live l]; exact (if_pos ((Sh.there q).2 l)).trans (Sh.calls_ l.1)
  · rw [Many.notes_dead l]; exact if_neg fun p => l ((Sh.there q).1 p)
omit [End] in
/-- **What is still to be done after the interrupt `e`**: whatever `trap` does now, once, it leads from `N1`, with the notes `B1`, to all processes and notes as they are then, by steps of `NAct` -/
def Owes (X : X86.PMem) (img : Nat → Nat) (u : ULay) (t : TFull) (e : Event) (N1 : Net) (B1 : Notes) : Prop := ∀ {m m1 : Trap.Mach} {o1 : List Trap.Io}, Shown u t.x.p m → Trap.Reached 0 X (Trap.image 0 img) m → m.c ≠ 0 → Once 0 m e.why o1 m1 →
  ∃ es, NActs N1 B1 es (net m1) (notes m1) ∧ es.filterMap onWire = o1.filterMap onWire
/-- a device has interrupted a program in the lower half of the addresses: nothing is due -/
theorem Begun.device_owes (Bg : Begun cf N img p X u y t0) (R : RunsT u t0 n t) (big : n < 2 ^ 64) (h : t.x.p.prog.isSome) {v} (low : t.x.p.ip.toNat < 2 ^ 47) : Owes X img u t (.irq v) (netAt u t.x.p) (notesAt u t.x.p) := fun {m m1 o1} Sh Rc nz O => by
  have lo : m.r 16 < 2 ^ 47 := by rw [← Sh.cpu (by decide)]; exact low
  obtain ⟨es, a, b⟩ := once_net (q := 0) Rc nz lo O (.inl ⟨⟨v, rfl⟩, rfl⟩)
  rcases a with ⟨_, e1, rfl⟩ | ⟨e, _⟩
  · obtain ⟨r1, T, st⟩ := O
    have nw := Trap.Entry.irq_ne v
    have w := Trap.beat_iff.1 (Trap.Entry.beat_irq v)
    generalize e2 : (Event.irq v).why = why at T st nw w
    obtain rfl := T.same fun a => nw a.1
    rw [Sh.net, Sh.notes, ← e1, ← Many.device_notes Rc st w lo]
    exact ⟨[], .nil, b⟩
  · cases e
/-- **a program that is known has called the kernel**; `N1` has it in front of its `int 128` -/
theorem Begun.call_owes (Bg : Begun cf N img p X u y t0) (R : RunsT u t0 n t) (big : n < 2 ^ 64) (h : t.x.p.prog.isSome) {N1 : Net} (D : Due u t (.int 128) q N1) : Owes X img u t (.int 128) N1 (notesAt u t.x.p) := fun {m m1 o1} Sh Rc nz O => by
  obtain ⟨low, ⟨⟨v, e⟩, _⟩ | ⟨_, s, w, cs, es, rfl⟩⟩ := D
  · cases e
  obtain ⟨r1, T, st⟩ := O
  have r := (Sh.runs q).1 w
  rw [Sh.slot w.1]
  rw [Sh.net, Sh.notes]
  obtain ⟨es, a, b⟩ := Many.call_noted Rc r (by rw [← Sh.cpu (by decide)]; exact low) T st cs (by rw [← es, Sh.look (Bg.fit R big h).1 r])
  exact ⟨es, NActs.snoc .nil a, b⟩
/-- **for a stranger**: whatever it is that has interrupted it -/
theorem Begun.stranger_owes (Bg : Begun cf N img p X u y t0) (R : RunsT u t0 n t) (big : n < 2 ^ 64) (h : t.x.p.prog.isSome) (nk : ¬ (look (tables t.x.p) t.x.p).Known) : Owes X img u t e (netAt u t.x.p) (notesAt u t.x.p) := fun {m m1 o1} Sh Rc nz O => by
  obtain ⟨r1, T, st⟩ := O
  obtain ⟨q, w, _, nq⟩ := Bg.runner R big h
  have r := (Sh.runs q).1 w
  rw [Sh.net] at nq ⊢
  rw [Sh.notes]
  have tk : (Many.task m q).v = look (tables t.x.p) t.x.p := congrArg Task.v (Option.some.inj ((Many.net_live r.1).symm.trans nq))
  obtain ⟨es, a, b⟩ := Many.stranger_noted Rc r (by rw [tk]; exact nk) T st
  exact ⟨es, NActs.snoc .nil a, b⟩
/-- after an interrupt, when some program runs again, if none has done anything in between -/
theorem Begun.owes_runs (Bg : Begun cf N img p X u y t0) (R : RunsT u t0 n t) (I : Interrupted u t e t1) {N1 : Net} {B1 : Notes} (D : Owes X img u t e N1 B1) (Q : Passes u Quiet t1 n' k' t') (big : n + n' < 2 ^ 64) (h' : t'.x.p.prog.isSome) :
    ∃ es, NActs N1 B1 es (netAt u t'.x.p) (notesAt u t'.x.p) ∧ t'.x.p.port.wire = t.x.p.port.wire ++ es.filterMap onWire := by
  obtain ⟨f, ef⟩ := Option.isSome_iff_exists.1 I.prog
  obtain ⟨f', ef'⟩ := Option.isSome_iff_exists.1 h'
  obtain ⟨⟨m1, l, o, s0, c, c1, w, s0', c', Hs, i, P, M, M', wi, _⟩, _, _⟩ := Bg.between means_quiet R I Q big ef ef'
  obtain ⟨_, m, F, _⟩ := OneCpu.user_known Hs M.user
  obtain ⟨m', O, F', _⟩ := user_once Hs F i P M'.user
  obtain ⟨es, a, b⟩ := D (M.shown F ef) F.reached (F.user.1 M.user) O
  exact ⟨es, by rw [(M'.shown F' ef').net, (M'.shown F' ef').notes]; exact a, by rw [wi, b]⟩
/-- ... or when the kernel comes to its end -/
theorem Begun.owes_ends (Bg : Begun cf N img p X u y t0) (R : RunsT u t0 n t) (I : Interrupted u t e t1) {N1 : Net} {B1 : Notes} (D : Owes X img u t e N1 B1) (Q : Passes u Quiet t1 n' k' t') (big : n + n' < 2 ^ 64) (E : Ended t'.x.p) :
    ∃ es, NActs N1 B1 es nobody (fun _ => 0) ∧ t'.x.p.port.wire = t.x.p.port.wire ++ es.filterMap onWire := by
  obtain ⟨f, ef⟩ := Option.isSome_iff_exists.1 I.prog
  have R1 := runsT_prog R I.prog I.1
  obtain ⟨Ck, hi, B, Rm, F, Fi, s, H, n0⟩ := Bg
  obtain ⟨m1, l, o, s0, c, c1, Hs, i, M, we, F1⟩ := follow_event Ck hi B means_quiet (tlb_runs Ck hi B Rm F Fi s H n0 R (by omega)).1 ef I.2 (Q.paths Ck hi B Rm F Fi s H n0 R1 (by omega)) (by omega)
  cases F1 with
  | user K _ _ _ I' _ _ => exact absurd (I'.safe B.user_).2.choose_spec (ended_stops B.stop E)
  | io K _ on_ D _ _ => exact absurd (D.safe B.io B.tab K.calm.cr3 on_).2.choose_spec (ended_stops B.stop E)
  | kern K H' Al =>
    obtain ⟨h, g⟩ := K.stops Ck hi B (by omega) E.2 H'
    obtain ⟨_, m, Fn, _⟩ := OneCpu.user_known Hs M.user
    obtain ⟨m', O, R', z⟩ := user_stops Hs Fn i Al g
    obtain ⟨es, a, b⟩ := D (M.shown Fn ef) Fn.reached (Fn.user.1 M.user) O
    have nb : net m' = nobody := funext fun q => Many.net_dead ((Trap.halts_empty R' z).1 q)
    have nn : notes m' = fun _ => 0 := funext fun q => Many.notes_dead ((Trap.halts_empty R' z).1 q)
    refine ⟨es, nn ▸ nb ▸ a, ?_⟩
    rw [K.wire, we, b]; simp only [List.filterMap_append, List.append_assoc]

/-! ## Part 2. A step of a stranger by itself -/
/-- what a program does by itself doesn't go over the wire -/
theorem Begun.mute (Bg : Begun cf N img p X u y t0) (R : RunsT u t0 n t) (big : n < 2 ^ 64) (h : t.x.p.prog.isSome) (g : TStep t (some t1)) (h1 : t1.x.p.prog.isSome) : t1.x.p.port.wire = t.x.p.port.wire := by
  obtain ⟨Ck, hi, B, Rm, F, Fi, s, H, n0⟩ := Bg
  obtain ⟨R', s⟩ := tlb_runs Ck hi B Rm F Fi s H n0 R (by omega)
  rcases (R'.inv Ck hi B (by omega)).all Ck hi B (by split <;> omega) with E | ⟨nn, _, _⟩
  · rw [E.1] at h; cases h
  · obtain ⟨⟨ow, a⟩, _⟩ := (tlb_go Ck hi B Rm F Fi R' (by omega) s nn).2 t1 g
    rename_i d
    obtain ⟨f, ef⟩ := Option.isSome_iff_exists.1 h
    have ef' : ({ t.x.p with port := d } : Proc).prog = some f := ef
    generalize eo : some t1.x.p = o at a
    cases a with
    | plain _ q => cases q.symm.trans ef'
    | status q => cases q.symm.trans ef'
    | fetch q => cases q.symm.trans ef'
    | send q => cases q.symm.trans ef'
    | arm q => cases q.symm.trans ef'
    | wait _ _ _ q => cases q.symm.trans ef'
    | comp q => rw [Option.some.inj eo]; exact ow.wire
    | write q => rw [Option.some.inj eo]; exact ow.wire
    | event q => rw [Option.some.inj eo] at h1; cases h1
    | _ => cases eo
/-- **While only programs run, the kernel's notes stay** -/
theorem Begun.goes_notes (Bg : Begun cf N img p X u y t0) (R : RunsT u t0 n t) (h : t.x.p.prog.isSome) (P : Passes u Goes t n' k' t') (big : n + n' < 2 ^ 64) (h' : t'.x.p.prog.isSome) : notesAt u t'.x.p = notesAt u t.x.p := by
  obtain ⟨q, w, _, nq⟩ := Bg.runner R (by omega) h
  obtain ⟨f, ef⟩ := Option.isSome_iff_exists.1 h
  obtain ⟨f', ef'⟩ := Option.isSome_iff_exists.1 h'
  obtain ⟨⟨m1, l, o', s0, c, wx, s0', c', Hs, P, M, M', _⟩, _, _⟩ := Bg.later means_goes R P big ef ef'
  obtain ⟨_, m, F, _⟩ := OneCpu.user_known Hs M.user
  have Sh := M.shown F ef
  obtain ⟨m', F', _, _, k⟩ := Trap.Entry.UserCode.user_notes Hs F M.user ((Sh.runs q).1 w) P.along M'.user
  rw [(M'.shown F' ef').notes, Sh.notes, k]
/-- the notes in the bytes fit the processes in the bytes -/
theorem Begun.fit_notes (Bg : Begun cf N img p X u y t0) (R : RunsT u t0 n t) (big : n < 2 ^ 64) (h : t.x.p.prog.isSome) : (notesAt u t.x.p).Fit (netAt u t.x.p) := by
  obtain ⟨m, Sh, Rc, _⟩ := Bg.shows R big h
  rw [Sh.net, Sh.notes]; exact Many.notes_fit Rc
omit [End] in
/-- a step without a call does nothing to the notes -/
theorem quiet_heed {N N' : Net} {B : Notes} {q : Nat} {T : Task} (t : N q = some T) (n : ¬ T.v.Known ∨ ¬ T.v.calls) (F : B.Fit N') : Heed N q N' B B := by
  by_cases k : T.v.Known
  · exact .other t k fun c => absurd c (n.resolve_left fun h => h k)
  · exact .strange t k (fun _ _ => .inl rfl) (F q).1 (F q).2
/-- **... and changes no other process**, whatever it is -/
theorem Begun.wild_net (Bg : Begun cf N img p X u y t0) (R : RunsT u t0 n t) (big : n < 2 ^ 64) (h : t.x.p.prog.isSome) (nk : ¬ (look (tables t.x.p) t.x.p).Known) (g : TStep t (some t1)) (h1 : t1.x.p.prog.isSome) :
    ∃ q, NAct (netAt u t.x.p) (notesAt u t.x.p) q [] (netAt u t1.x.p) (notesAt u t1.x.p) := by
  obtain ⟨q, w, _, nq⟩ := Bg.runner R big h
  have pn : ¬ t.x.p.prog = none := fun e => by rw [e] at h; cases h
  have P : Passes u Goes t 0 0 t1 := by
    have := (Passes.nil (u := u) (P := Goes) (t1 := t)).snoc (fun E => pn E.1) g fun _ => h1
    rwa [if_neg fun x => pn x.1, show begins t.x.p t1.x.p = 0 from if_neg fun x => pn x.1] at this
  have en := Bg.goes_notes R h P (by omega) h1
  have R1 := runsT_prog R h g
  have ft := Bg.fit_notes R1 big h1
  rw [en] at ft ⊢
  obtain ⟨f, ef⟩ := Option.isSome_iff_exists.1 h
  obtain ⟨f', ef'⟩ := Option.isSome_iff_exists.1 h1
  obtain ⟨⟨m1, l, o', s0, c, wx, s0', c', Hs, P, M, M', _⟩, _, _⟩ := Bg.later means_goes R P (by omega) ef ef'
  obtain ⟨_, m, F, _⟩ := OneCpu.user_known Hs M.user
  have Sh := M.shown F ef
  obtain ⟨m', F', r', k⟩ := user_alone Hs F M.user ((Sh.runs q).1 w) P.along M'.user
  have Sh' := M'.shown F' ef'
  have E : netAt u t1.x.p = (netAt u t.x.p).put q (netAt u t1.x.p q) := Many.put_eq (fun x nx => by rw [Sh'.net, Sh.net]; exact k x nx) rfl
  exact ⟨q, by rw [E]; exact .alone nq nk, quiet_heed nq (.inl nk) ft⟩
/-- a program that calls the kernel from the end of its half of the addresses: the others are as they were -/
theorem Begun.edge_net (Bg : Begun cf N img p X u y t0) (R : RunsT u t0 n t) (big : n < 2 ^ 64) (h : t.x.p.prog.isSome) (nk : ¬ (look (tables t.x.p) t.x.p).Known) {d} (e1 : t1.x.p = { t.x.p with ip := t.x.p.ip + 2, port := d }) (R1 : RunsT u t0 n t1) (h1 : t1.x.p.prog.isSome) :
    ∃ q, NAct (netAt u t.x.p) (notesAt u t.x.p) q [] (netAt u t1.x.p) (notesAt u t1.x.p) := by
  have en : notesAt u t1.x.p = notesAt u t.x.p := by rw [e1]; rfl
  have ft := Bg.fit_notes R1 big h1
  rw [en] at ft ⊢
  obtain ⟨q, w, one, nq⟩ := Bg.runner R big h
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
  exact ⟨q, by rw [E]; exact .alone nq nk, quiet_heed nq (.inl nk) ft⟩

/-! ## Part 3. Where the machine is; the wire -/
/-- **Where the machine is**, in the state `z`, as `Where` in ManyRuns.lean: a program runs, and steps of `NAct` lead from `N0`, with the notes `B0`, to all processes and notes as they are; or a program has been interrupted, in `y1`, and what `trap` does about it is still due -/
inductive Place (X : X86.PMem) (img : Nat → Nat) (u : ULay) (t0 : TFull) (N0 : Net) (B0 : Notes) (w0 : List Trap.Io) (n : Nat) (z : TFull) : Prop
  | runs {es} : z.x.p.prog.isSome → NActs N0 B0 es (netAt u z.x.p) (notesAt u z.x.p) → z.x.p.port.wire = w0 ++ es.filterMap onWire → Place X img u t0 N0 B0 w0 n z
  | waits {es y1 z1 e n1 n2 k N1 B1} : RunsT u t0 n1 y1 → Interrupted u y1 e z1 → Passes u Quiet z1 n2 k z → n1 + n2 = n → NActs N0 B0 es N1 B1 → Owes X img u y1 e N1 B1 → y1.x.p.port.wire = w0 ++ es.filterMap onWire → Place X img u t0 N0 B0 w0 n z
theorem Place.settle (Bg : Begun cf N img p X u y t0) {N0 : Net} {B0 : Notes} {w0 : List Trap.Io} {z : TFull} (S : Place X img u t0 N0 B0 w0 n z) (big : n < 2 ^ 64) (h : z.x.p.prog.isSome) : ∃ es, NActs N0 B0 es (netAt u z.x.p) (notesAt u z.x.p) ∧ z.x.p.port.wire = w0 ++ es.filterMap onWire := by
  cases S with
  | runs _ a b => exact ⟨_, a, b⟩
  | waits R I Q en St D c =>
    obtain ⟨es, a, b⟩ := Bg.owes_runs R I D Q (by omega) h
    exact ⟨_, St.trans a, by rw [b, c, List.filterMap_append, List.append_assoc]⟩
theorem Place.ends (Bg : Begun cf N img p X u y t0) {N0 : Net} {B0 : Notes} {w0 : List Trap.Io} {z : TFull} (S : Place X img u t0 N0 B0 w0 n z) (big : n < 2 ^ 64) (E : Ended z.x.p) : ∃ es, NActs N0 B0 es nobody (fun _ => 0) ∧ z.x.p.port.wire = w0 ++ es.filterMap onWire := by
  cases S with
  | runs h => rw [E.1] at h; cases h
  | waits R I Q en St D c =>
    obtain ⟨es, a, b⟩ := Bg.owes_ends R I D Q (by omega) E
    exact ⟨_, St.trans a, by rw [b, c, List.filterMap_append, List.append_assoc]⟩
/-- **Nothing is asked of the programs here**: from every moment at which a program runs, on every run -/
theorem Begun.place (Bg : Begun cf N img p X u y t0) (R : RunsT u t0 n t) (h : t.x.p.prog.isSome) (O : Obey u t n' t') : n + n' < 2 ^ 64 → Place X img u t0 (netAt u t.x.p) (notesAt u t.x.p) t.x.p.port.wire (n + n') t' := by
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
    by_cases K : (look (tables y1.x.p) y1.x.p).Known
    · exact .waits R1 I .nil rfl a (Bg.device_owes R1 big I.prog K.1) b
    · exact .waits R1 I .nil rfl a (Bg.stranger_owes R1 big I.prog K) b
  | @op n1 y1 z1 T any o nx st ip O pr L e1 e2 W D ih =>
    intro big
    have R1 := O.runs Bg R big
    obtain ⟨es, a, b⟩ := (ih big).settle Bg big pr
    obtain rfl := (Bg.fit R1 big pr).2.1 T L
    have we := (Bg.op_net R1 big pr e1 e2 W D).2
    have en := Bg.goes_notes R1 pr W.passes (by omega) W.prog
    have ft := Bg.fit_notes (Bg.within R1 big W).1 big W.prog
    obtain ⟨q, _, _, nq⟩ := Bg.runner R1 big pr
    obtain ⟨q1, w1, s⟩ := (Bg.op_net R1 big pr e1 e2 W D).1
    obtain ⟨_, _, one, nq⟩ := Bg.runner R1 big pr
    obtain rfl := one q1 w1
    rw [en] at ft
    have := a.snoc ⟨.step s, quiet_heed nq (.inr fun c => by have c : (look (tables y1.x.p) y1.x.p).next = none := Solo.View.calls_next c; rw [c] at e1; cases e1) ft⟩
    rw [List.append_nil, ← en] at this
    exact .runs W.prog this (we.trans b)
  | @call n1 y1 y2 z1 T d O pr L cs g ow e1 I ih =>
    intro big
    have R1 := O.runs Bg R big
    have R2 := runsT_prog R1 pr g
    obtain ⟨es, a, b⟩ := (ih big).settle Bg big pr
    obtain rfl := (Bg.fit R1 big pr).2.1 T L
    have b2 : y2.x.p.port.wire = t.x.p.port.wire ++ es.filterMap onWire := by rw [e1]; exact ow.wire.trans b
    have en : notesAt u y2.x.p = notesAt u y1.x.p := by rw [e1]; rfl
    by_cases low : (y1.x.p.ip + 2).toNat < 2 ^ 47
    · obtain ⟨q, w, _, _⟩ := Bg.runner R1 big pr
      exact .waits R2 I .nil rfl a (en ▸ Bg.call_owes R2 big I.prog (Bg.called_due R1 big pr w cs low e1)) b2
    · -- it would go on in the upper half
      have nk1 : ¬ (look (tables y1.x.p) y1.x.p).Known := fun K => by
        rcases K.2 with ⟨o, nx, e, _⟩ | ⟨_, h⟩
        · rw [Solo.View.calls_next cs] at e; cases e
        · exact low h
      have nk2 : ¬ (look (tables y2.x.p) y2.x.p).Known := fun K => low (by have := K.1; rw [e1] at this; exact this)
      obtain ⟨_, s⟩ := Bg.edge_net R1 big pr nk1 e1 R2 I.prog
      have := a.snoc s
      rw [List.append_nil] at this
      exact .waits R2 I .nil rfl this (Bg.stranger_owes R2 big I.prog nk2) b2
  | @wild n1 y1 z1 T O pr L no nc g ih =>
    intro big
    have R1 := O.runs Bg R big
    obtain ⟨es, a, b⟩ := (ih big).settle Bg big pr
    obtain rfl := (Bg.fit R1 big pr).2.1 T L
    have nk : ¬ (look (tables y1.x.p) y1.x.p).Known := fun K => by
      rcases K.2 with ⟨o, nx, e, ex⟩ | h
      · have := ex ⟨false, false, false, false⟩
        rw [no _ o nx e] at this; cases this
      · exact nc h.1
    cases pz : z1.x.p.prog with
    | none =>
      obtain ⟨e, I⟩ := Bg.left R1 big pr g pz
      exact .waits R1 I .nil rfl a (Bg.stranger_owes R1 big pr nk) b
    | some _ =>
      have pz : z1.x.p.prog.isSome := by rw [pz]; rfl
      obtain ⟨_, s⟩ := Bg.wild_net R1 big pr nk g pz
      have := a.snoc s
      rw [List.append_nil] at this
      exact .runs pz this ((Bg.mute R1 big pr g pz).trans b)
omit [End] in
/-- what has gone over the wire at an earlier moment is written and read on some steps, too -/
theorem _root_.Many.Acts.cut {f : Trap.Io → Option Trap.Io} {s s' : Net} {es : List Trap.Io} (h : Acts s es s') : ∀ {v : List Trap.Io}, v <+: es.filterMap f → ∃ es' s1, Acts s es' s1 ∧ es'.filterMap f = v := by
  induction h with
  | nil => intro v p; exact ⟨[], s, .nil, (List.prefix_nil.1 p).symm⟩
  | @snoc l s1 q e s2 P g ih =>
    intro v p
    have whole : ∀ {v}, v = (l ++ e).filterMap f → ∃ es' s1, Acts s es' s1 ∧ es'.filterMap f = v := fun h => ⟨_, _, P.snoc g, h.symm⟩
    have one : e = [] ∨ ∃ x, e = [x] := by
      cases g with
      | step g => exact g.one
      | speaks x => exact .inr ⟨x, rfl⟩
      | _ => exact .inl rfl
    rcases one with rfl | ⟨x, rfl⟩
    · rw [List.append_nil] at p; exact ih p
    · cases c : f x with
      | none => rw [List.filterMap_append, List.filterMap_cons_none c, List.filterMap_nil, List.append_nil] at p; exact ih p
      | some b =>
        have e : (l ++ [x]).filterMap f = l.filterMap f ++ [b] := by rw [List.filterMap_append, List.filterMap_cons_some c]; rfl
        rw [e] at p
        rcases List.prefix_concat_iff.1 p with h | h
        · exact whole (h.trans e.symm)
        · exact ih h
/-- **The wire, at every moment**, also while the kernel is at work -/
theorem Begun.wire_open (Bg : Begun cf N img p X u y t0) (R : RunsT u t0 n t) (h : t.x.p.prog.isSome) (O : Obey u t n' t') (big : n + n' + 1 < 2 ^ 64) :
    ∃ es M, Acts (netAt u t.x.p) es M ∧ t'.x.p.port.wire = t.x.p.port.wire ++ es.filterMap onWire := by
  have W := Bg.place R h O (by omega)
  obtain ⟨n3, k3, t2, P, l3, x, _⟩ := Bg.next_ (O.runs Bg R (by omega)) (by omega)
  have W2 := Bg.place R h (O.passes P) (by omega)
  have fin : ∃ es M, Acts (netAt u t.x.p) es M ∧ t2.x.p.port.wire = t.x.p.port.wire ++ es.filterMap onWire := by
    rcases x with x | x
    · obtain ⟨es, a, b⟩ := W2.settle Bg (by omega) x; exact ⟨es, _, a.acts, b⟩
    · obtain ⟨es, a, b⟩ := W2.ends Bg (by omega) x; exact ⟨es, _, a.acts, b⟩
  obtain ⟨es, M, a, b⟩ := fin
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

/-! ## Part 4. The theorems -/
/-- **All programs whatsoever, from the state `t0` on, for ever.**  `t` is any moment at which a program runs, after `n` entries of `user`.  Nothing is asked of the programs.  On every run from `t` on, to any later moment `t'`:
    * `few`: the processes have numbers below 16;
    * `wire`: there are steps of `Act` in which exactly that is written and read which has gone over the wire since `t`; also while the kernel is at work;
    * `runs`: if a program runs in `t'`, there are such steps from all processes as they are in `t` to all processes as they are in `t'`, in the bytes of the memory;
    * `ends`: if the kernel has come to its end, there are such steps to a state without processes -/
structure Anyone (u : ULay) (t : TFull) (n : Nat) : Prop where
  few : (netAt u t.x.p).Few 16
  wire : ∀ {n' t'}, Obey u t n' t' → n + n' + 1 < 2 ^ 64 → ∃ es M, Acts (netAt u t.x.p) es M ∧ t'.x.p.port.wire = t.x.p.port.wire ++ es.filterMap onWire
  runs : ∀ {n' t'}, Obey u t n' t' → n + n' < 2 ^ 64 → t'.x.p.prog.isSome → ∃ es, Acts (netAt u t.x.p) es (netAt u t'.x.p) ∧ t'.x.p.port.wire = t.x.p.port.wire ++ es.filterMap onWire
  ends : ∀ {n' t'}, Obey u t n' t' → n + n' < 2 ^ 64 → Ended t'.x.p → ∃ es, Acts (netAt u t.x.p) es nobody ∧ t'.x.p.port.wire = t.x.p.port.wire ++ es.filterMap onWire
/-- **Main theorem, for compiled kernels** -/
theorem Begun.anyone (Bg : Begun cf N img p X u y t0) (R : RunsT u t0 n t) (h : t.x.p.prog.isSome) : Anyone u t n where
  few := fun q l => netAt_none fun pr => by have := pr.1; omega
  wire := fun O big => Bg.wire_open R h O big
  runs := fun O big h' => let ⟨es, a, b⟩ := (Bg.place R h O big).settle Bg big h'; ⟨es, a.acts, b⟩
  ends := fun O big E => let ⟨es, a, b⟩ := (Bg.place R h O big).ends Bg big E; ⟨es, a.acts, b⟩
/-- **The same with the kernel's notes about who has knocked**, from the moment `t` on:
    * `few`: the processes have numbers below 16; `fit`: the notes have 16 bits for each of them, and there are none for a process that isn't there;
    * `runs`: if a program runs in `t'`, there are steps of `NAct` from all processes and notes as they are in `t` to all processes and notes as they are in `t'`, in the bytes of the memory;
    * `ends`: if the kernel has come to its end, there are such steps to a state without processes and notes -/
structure AnyNoted (u : ULay) (t : TFull) (n : Nat) : Prop where
  few : (netAt u t.x.p).Few 16
  fit : (notesAt u t.x.p).Fit (netAt u t.x.p)
  runs : ∀ {n' t'}, Obey u t n' t' → n + n' < 2 ^ 64 → t'.x.p.prog.isSome → ∃ es, NActs (netAt u t.x.p) (notesAt u t.x.p) es (netAt u t'.x.p) (notesAt u t'.x.p) ∧ t'.x.p.port.wire = t.x.p.port.wire ++ es.filterMap onWire
  ends : ∀ {n' t'}, Obey u t n' t' → n + n' < 2 ^ 64 → Ended t'.x.p → ∃ es, NActs (netAt u t.x.p) (notesAt u t.x.p) es nobody (fun _ => 0) ∧ t'.x.p.port.wire = t.x.p.port.wire ++ es.filterMap onWire
/-- **Main theorem with notes** -/
theorem Begun.noted (Bg : Begun cf N img p X u y t0) (R : RunsT u t0 n t) (h : t.x.p.prog.isSome) (big : n < 2 ^ 64) : AnyNoted u t n where
  few := (Bg.anyone R h).few
  fit := Bg.fit_notes R big h
  runs := fun O big h' => (Bg.place R h O big).settle Bg big h'
  ends := fun O big E => (Bg.place R h O big).ends Bg big E
/-- **What one program is sure of, whoever the others are**: if `I` holds for the process `c` at some moment, and no step of `Act`, of anybody, can break it, then it holds at every later moment at which a program runs, on every run -/
theorem Anyone.keeps (A : Anyone u t n) {I : Net → Prop} (i : I (netAt u t.x.p)) (k : ∀ {N es N'}, N.Few 16 → I N → Acts N es N' → I N') (O : Obey u t n' t') (big : n + n' < 2 ^ 64) (h' : t'.x.p.prog.isSome) : I (netAt u t'.x.p) := by
  obtain ⟨es, a, _⟩ := A.runs O big h'
  exact k A.few i a
end
end KernelRuns
#print axioms KernelRuns.Begun.anyone
#print axioms KernelRuns.Begun.noted
