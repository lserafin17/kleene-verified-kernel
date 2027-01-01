-- SPDX-License-Identifier: LicenseRef-INRIA-CompCert
/-
  What the serial port has to do with the runs of the kernel in the finished file, when several programs are there, all of them known.

  `Fairness.lean` says that such runs are fair in the sense of `Fair.lean`, in which nothing is typed.  Here is what `Bell.lean` asks of the port (`Listens`): a character that is in the port when a program asks is the answer; the interrupt of the port wakes everybody, or is noted; and what has been typed stays typed, if nobody types over a character that hasn't been fetched (`Unhurried`).
  One thing more is assumed of the devices: **the port tells of each character that comes in** (`Announces`), by an interrupt of the program that runs then, or runs next, unless it has been fetched before.  So far that was only said in words, as what one trusts.

    Part 1  the port on a run on which all programs do what their instructions say
    Part 2  the interrupt of the port, and when the kernel halts (`Begun.rung`, `Begun.halts_all`)
    Part 3  the theorem (`Begun.listens`)
    Part 4  there are such runs (`Begun.lives_told`)

  Main theorems: Begun.listens, Begun.lives_told.
  This file depends on code under INRIA's non-commercial license (see ../README.md).
-/
import Fairness
import Bell
open Evaluate MIR.Cl MIR.Cl.KernelMain MIR.Calls.Paging MIR.Calls.Paging.Process
open CompCert4Lean CompCert4Lean.Common CompCert4Lean.Common.AST CompCert4Lean.Common.Events CompCert4Lean.Common.Memory CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Lib.Integers
open Machine Lower PlainCalls PlainWorld OutsideNums
open Trap.Entry (Cpu Event legal)
open Trap.Entry.UserCode (ULay Round Hist CStep Phase AlongN entry Once)
open Trap.Entry.Port (PLay onWire Uart)
open OneCpu (Proc entries W Turns typed fill left)
open TlbBytes (TFull TStep now root)
open Solo (Leads look tables Did Within)
open Solo.Parrot (read written read_app written_app)
open Many (Net Task Moment Change Marks Goes Deed Fair devices Listens)
set_option maxRecDepth 100000
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace KernelRuns

/-! ## Part 1. The port on a run -/
section
variable {cf : Config.CompilerConfig} {N : Nat} {img : Nat → Nat} {p : X86.Asm.program} {X : X86.PMem} {u : ULay} {y : PLay} {t0 t t1 t' z : TFull} {n n' n1 k' q x K i j : Nat} {e : Event} {r : Nat → TFull} {k : Nat → What}
variable [End]
/-- what a step does to the port, whoever makes it -/
theorem Begun.port_all (Bg : Begun cf N img p X u y t0) (R : RunsT u t0 n t) (O : Obey u t n1 (r 0)) (E : Everybody u (n + n1) r k) (big : n + n1 + ent u (procs r) i < 2 ^ 64) : ∃ d : Uart, Trap.Entry.Port.Own (procs r i).port d ∧ Turns d (procs r (i + 1)).port := by
  have R := (E.obey O i big).runs Bg R (by omega)
  have big : n + (n1 + ent u (procs r) i) < 2 ^ 64 := by omega
  have M := E i (by omega)
  generalize k i = ki at M
  cases M with
  | kernel ne _ g => exact Bg.turns R big ne g
  | prog _ no M =>
    cases M with
    | other => exact absurd rfl no
    | device _ I => exact Bg.turns R big (prog_open I.prog) I.1
    | op _ _ _ _ _ W D => obtain ⟨_, _, d, e, _, _, ow⟩ := D.rest; exact ⟨d, ow, .inl (by show (r (i + 1)).x.p.port = _; rw [e])⟩
    | call pr _ _ _ g ow ey I =>
      obtain ⟨d', o', t'⟩ := Bg.turns (runsT_prog R pr g) big (prog_open I.prog) I.1
      rw [ey] at o'
      exact ⟨d', ow.trans o', t'⟩
    | wild pr _ _ _ _ g => exact Bg.turns R big (prog_open pr) g
/-- the wire only grows -/
theorem Begun.grows_all (Bg : Begun cf N img p X u y t0) (R : RunsT u t0 n t) (O : Obey u t n1 (r 0)) (E : Everybody u (n + n1) r k) (le : i ≤ j) : n + n1 + ent u (procs r) j < 2 ^ 64 → ∃ s, (r j).x.p.port.wire = (r i).x.p.port.wire ++ s := by
  induction le with
  | refl => exact fun _ => ⟨[], (List.append_nil _).symm⟩
  | @step m l ih =>
    intro big
    have := ent_mono (u := u) (b := procs r) (Nat.le_succ m)
    obtain ⟨d, ow, tu⟩ := Bg.port_all R O E (i := m) (by omega)
    obtain ⟨s, e⟩ := ih (by omega)
    obtain ⟨s', e'⟩ := tu.wire
    exact ⟨s ++ s', by rw [show (r (m + 1)).x.p.port.wire = _ from e', ow.wire, ← List.append_assoc]; exact congrArg (· ++ s') e⟩
/-- **What has been typed stays typed** -/
theorem Begun.typed_all (Bg : Begun cf N img p X u y t0) (R : RunsT u t0 n t) (O : Obey u t n1 (r 0)) (E : Everybody u (n + n1) r k) (Un : Unhurried (procs r)) (le : i ≤ j) : n + n1 + ent u (procs r) j < 2 ^ 64 → typed (procs r i).port <+: typed (procs r j).port := by
  induction le with
  | refl => exact fun _ => List.prefix_rfl
  | @step m l ih =>
    intro big
    have := ent_mono (u := u) (b := procs r) (Nat.le_succ m)
    obtain ⟨d, ow, tu⟩ := Bg.port_all R O E (i := m) (by omega)
    exact (ih (by omega)).trans (OneCpu.typed_step ow tu (Un m))
/-- while no program runs, the kernel makes the steps -/
theorem Everybody.quiet (E : Everybody u n r k) (i : Nat) : ∀ (x : Nat), n + ent u (procs r) (i + x) < 2 ^ 64 → (∀ m, i ≤ m → m < i + x → (r m).x.p.prog = none) → ∃ d k, ent u (procs r) (i + x) = ent u (procs r) i + d ∧ Passes u Quiet (r i) d k (r (i + x))
  | 0, _, _ => ⟨0, 0, rfl, .nil⟩
  | x + 1, big, h => by
    have ee : ent u (procs r) (i + (x + 1)) = ent u (procs r) (i + x) + entries u (r (i + x)).x.p := rfl
    obtain ⟨d, k', e, P⟩ := Everybody.quiet E i x (by omega) fun m a c => h m a (by omega)
    have hn := h (i + x) (by omega) (by omega)
    have M := E (i + x) (by omega)
    generalize k (i + x) = ki at M
    cases M with
    | kernel ne _ g => exact ⟨_, _, by rw [ee, e, Nat.add_assoc], P.snoc ne g fun s => by rw [hn] at s; cases s⟩
    | prog _ no M => have := M.prog no; rw [hn] at this; cases this

/-! ## Part 2. The interrupt of the port, and when the kernel halts -/
/-- **The port interrupts a program**: when the next one runs, everybody is awake, and for whoever was awake before it has been noted -/
theorem Begun.rung (Bg : Begun cf N img p X u y t0) (R : RunsT u t0 n t) (I : Interrupted u t (.irq 36) t1) (Q : Passes u Quiet t1 n' k' t') (big : n + n' < 2 ^ 64) (h' : t'.x.p.prog.isSome) (hx : netAt u t.x.p x ≠ none) (hx' : netAt u t'.x.p x ≠ none) : Up u t'.x.p x ∧ (Up u t.x.p x → Noted u t'.x.p x) := by
  obtain ⟨m, m', o, Sh, Sh', Rc, nz, O, wi, U, U'⟩ := Bg.once_ R I Q big h'
  have pr := there_of hx; have pr' := there_of hx'
  have h := Once.rung (show Once 0 m 3 o m' from O) Rc nz ((Sh.there x).1 pr) ((Sh'.there x).1 pr')
  exact ⟨(U' x pr'.1).1.2 h.1, fun w => (U' x pr'.1).2.2 (h.2 ((U x pr.1).1.1 w))⟩
/-- **When the kernel halts**, and no program has run since the interrupt `e` of the process `q`: it has asked to sleep, there is no note for it, all others sleep, and nothing has gone over the wire -/
theorem Begun.halts_all (Bg : Begun cf N img p X u y t0) (R : RunsT u t0 n t) (I : Interrupted u t e t1) (w : Who u t.x.p q) (Q : Passes u Quiet t1 n' k' t') (big : n + n' < 2 ^ 64) (h : Halted y t'.x.p) :
    e.why = 0 ∧ t.x.p.st.g rax = 10 ∧ ¬ Noted u t.x.p q ∧ (∀ x, x ≠ q → netAt u t.x.p x ≠ none → ¬ Up u t.x.p x) ∧ t'.x.p.port.wire = t.x.p.port.wire := by
  obtain ⟨m1, l, o, s0, c, c1, f, o', s0', s', ob, ph, Hs, i, M, Al, g, ef, ob1, o2, eb, wi⟩ := Bg.halts_record means_quiet R I Q big h
  obtain ⟨_, m, F, _⟩ := OneCpu.user_known Hs M.user
  have Sh := M.shown F ef
  have r0 := (Sh.runs q).1 w
  obtain ⟨D, a, er⟩ := Trap.Entry.UserCode.user_dozed Hs F i Al g (by rw [eb]; exact List.mem_append.2 (.inl (List.mem_append.2 (.inr (List.mem_singleton.2 rfl)))))
  obtain ⟨a1, a2⟩ := a q r0
  have none_ : o' ++ ob1 = [] := by
    have e2 : (o' ++ ob1) ++ (.rest :: o2) = [] ++ [.rest] := by rw [eb] at er; rw [List.append_assoc]; simpa using er
    cases q : o' ++ ob1 with
    | nil => rfl
    | cons a l => rw [q] at e2; have := congrArg List.length e2; simp at this
  refine ⟨D.1, BitVec.eq_of_toNat_eq ((Sh.reg rax).trans D.2.1), fun h => a1 ((M.up F w.1).2.1 h), fun x ne hx h => a2 x (there_of hx).1 ne ((M.up F (there_of hx).1).1.1 h), ?_⟩
  rw [wi, none_]; exact List.append_nil _

/-! ## Part 3. What `Bell.lean` asks of the port -/
omit [End] in
/-- **The serial port interrupts the program that runs** at the moment `i` -/
def PortRings (u : ULay) (r : Nat → TFull) (k : Nat → What) (i : Nat) : Prop := k i = .device ∧ Interrupted u (r i) (.irq 36) (r (i + 1))
/-- **The port tells of each character**: when one has come in (in the step before the moment `i`, or it is there at the beginning), then the port interrupts a program, before `user` has been entered more than `A` times, unless this character has been fetched before -/
def Announces (u : ULay) (A n : Nat) (r : Nat → TFull) (k : Nat → What) : Prop := ∀ i, n + ent u (procs r) i + A < 2 ^ 64 → (r i).x.p.port.got.isSome = true → (i = 0 ∨ ∃ i', i = i' + 1 ∧ (typed (r i').x.p.port).length < (typed (r i).x.p.port).length) →
  ∃ j, i ≤ j ∧ ent u (procs r) j ≤ ent u (procs r) i + A ∧ (PortRings u r k j ∨ typed (r i).x.p.port <+: read (r j).x.p.port.wire)
/-- between two turns no program runs -/
theorem Begun.gap (Bg : Begun cf N img p X u y t0) (Rs : ∀ {i}, n + ent u (procs r) i < 2 ^ 64 → (r i).x.p.prog.isSome → RunsT u t0 (n + ent u (procs r) i) (r i)) {L : Nat} (lL : n + L < 2 ^ 64) (Nx : Many.Next L (fun i q => Here u q (r i)) (ent u (procs r)) i j) : ∀ m, i + 1 ≤ m → m < i + 1 + (j - i - 1) → (r m).x.p.prog = none := fun m a b => by
  cases e : (r m).x.p.prog with
  | none => rfl
  | some f =>
    exfalso
    have pr : (r m).x.p.prog.isSome := by rw [e]; rfl
    have := ent_mono (u := u) (b := procs r) (show m ≤ j by omega)
    have := Nx.few; have := Nx.big; have := Nx.lt
    obtain ⟨x, wx, _⟩ := Bg.runner (Rs (by omega) pr) (by omega) pr
    exact Nx.none m (by omega) (by omega) x ⟨pr, wx⟩
/-- **The runs of the kernel as `Bell.lean` wants them** -/
theorem Begun.listens (Bg : Begun cf N img p X u y t0) (R : RunsT u t0 n t) (h : t.x.p.prog.isSome) (S : Many.Safe (netAt u t.x.p)) (O : Obey u t n1 (r 0)) (E : Everybody u (n + n1) r k) (Un : Unhurried (procs r)) :
    Listens (2 ^ 64 - 1 - (n + n1)) (fun i => momentAt u (r i).x.p) (fun i q => Here u q (r i)) (fun q i => deed (mine u r k q i)) (ent u (procs r)) (fun i => typed (r i).x.p.port) (PortRings u r k) := by
  have known : ∀ {i}, n + n1 + ent u (procs r) i < 2 ^ 64 → (r i).x.p.prog.isSome → RunsT u t0 (n + n1 + ent u (procs r) i) (r i) ∧ (look (tables (r i).x.p) (r i).x.p).Known := fun {i} big pr => by
    have := Bg.known_all R h S (E.obey O i big) (by omega) pr
    rwa [← Nat.add_assoc] at this
  have e1 : ∀ {i}, (r i).x.p.prog.isSome → ent u (procs r) (i + 1) = ent u (procs r) i := fun {i} h => by show _ + entries u (r i).x.p = _; rw [entries_none h]; rfl
  have quiet : ∀ {i j}, (r i).x.p.prog.isSome → Many.Next (2 ^ 64 - 1 - (n + n1)) (fun i q => Here u q (r i)) (ent u (procs r)) i j → ∃ d k', d ≤ 1 ∧ Passes u Quiet (r (i + 1)) d k' (r j) := fun {i j} pr Nx => by
    have := Nx.few; have := Nx.big; have := Nx.lt
    obtain ⟨d, k', ed, P⟩ := E.quiet (i + 1) (j - i - 1) (by rw [show i + 1 + (j - i - 1) = j by omega]; omega) (Bg.gap (n := n + n1) (fun b p => (known b p).1) (by omega) Nx)
    rw [show i + 1 + (j - i - 1) = j by omega] at ed P
    rw [e1 pr] at ed
    exact ⟨d, k', by omega, P⟩
  refine ⟨fun le big => Bg.typed_all R O E Un le (by omega), fun le big => Bg.grows_all R O E le (by omega), fun {i} big => ⟨OneCpu.read_typed, ?_⟩, fun {i j q T} hq Nx dc tq g8 lt => ?_, fun {i} g big => ?_, fun {i j} g Nx x hx hx' => ?_⟩
  · show (typed _).length ≤ (read (r i).x.p.port.wire).length + 1
    cases e : (r i).x.p.port.got with
    | none => rw [OneCpu.typed_none e]; exact Nat.le_succ _
    | some c => rw [OneCpu.typed_some e, List.length_append]; exact Nat.le_refl _
  · -- it asks, and the character is there
    have b0 : n + n1 + ent u (procs r) i < 2 ^ 64 := by have := Nx.big; omega
    obtain ⟨R1, Kn⟩ := known b0 hq.1
    obtain ⟨q', wq, one, nq⟩ := Bg.runner R1 b0 hq.1
    obtain rfl := one q hq.2
    cases (show netAt u (r i).x.p q = some T from tq).symm.trans nq
    have e8 : (r i).x.p.st.g rax = 8 := g8
    have hg : (r i).x.p.port.got.isSome = true := by
      cases e : (r i).x.p.port.got with
      | some c => rfl
      | none => have lt : (read (r i).x.p.port.wire).length < (typed (r i).x.p.port).length := lt; rw [OneCpu.typed_none e] at lt; omega
    have kc : k i = .call := by
      have dc : deed (mine u r k q i) = .call := dc
      unfold mine at dc
      rw [if_pos hq] at dc
      cases e : k i <;> rw [e] at dc <;> first | rfl | cases dc
    have M := E i b0
    rw [kc] at M
    cases M with
    | prog _ _ M =>
      cases M with
      | @call y1 T' d pr _ L cs g ow ey I =>
        obtain rfl := (Bg.fit R1 b0 hq.1).2.1 _ L
        have low := call_low Kn cs
        obtain ⟨d', k', ld, P⟩ := quiet hq.1 Nx
        obtain ⟨_, hj, _⟩ := Nx.runs
        obtain ⟨c, wc⟩ := Bg.heard (runsT_prog R1 pr g) I (by rw [ey]; exact e8) (by rw [ey]; exact low) (by rw [ey]; exact ow.got hg) P (by have := Nx.big; omega) hj
        show (read (r i).x.p.port.wire).length < (read (r j).x.p.port.wire).length
        rw [wc, OneCpu.read_inp, List.length_append, ey, show (read d.wire) = _ from congrArg read ow.wire]
        exact Nat.lt_succ_self _
  · obtain ⟨kd, I⟩ := g
    obtain ⟨q, wq, _, _⟩ := Bg.runner (known (by omega) I.prog).1 (by omega) I.prog
    exact ⟨q, ⟨I.prog, wq⟩, by show deed (mine u r k q i) = _; unfold mine; rw [if_pos ⟨I.prog, wq⟩, kd]; rfl⟩
  · obtain ⟨_, I⟩ := g
    obtain ⟨d', k', ld, P⟩ := quiet I.prog Nx
    obtain ⟨_, hj, _⟩ := Nx.runs
    have := Nx.big
    exact Bg.rung (known (by omega) I.prog).1 I P (by omega) hj hx hx'
end

/-! ## Part 4. There are such runs -/
section
variable {cf : Config.CompilerConfig} {N : Nat} {img : Nat → Nat} {p : X86.Asm.program} {X : X86.PMem} {u : ULay} {y : PLay} {t0 t t1 t' z : TFull} {n n' n1 k' q x K i j : Nat} {e : Event} {r : Nat → TFull} {k : Nat → What}
/-- where such a run is: the state, what is still to be typed, and whether the port still has to tell of a character -/
abbrev Desk := TFull × List (Fin 256) × Bool
variable [End]
/-- what is asked of one step: it is one of a run on which all programs do what their instructions say; the port is `d` just before; and if a program runs, and the port has to tell of a character, it interrupts it, and else no device does -/
def Strokes (u : ULay) (y : PLay) (a : TFull) (b : Bool) (d : Uart) (z : TFull) (w : What) : Prop := DoesAll u a z w ∧ Leaves y d a.x.p z.x.p ∧ (a.x.p.prog.isSome ∧ b = true → w = .device ∧ Interrupted u a (.irq 36) z) ∧ (w = .device → a.x.p.prog.isSome ∧ b = true)
open Classical in
/-- one step of the run -/
noncomputable def toll (u : ULay) (y : PLay) (s : Desk) : What × Desk :=
  let d := fill s.2.1 s.1.x.p.port
  let z : TFull × What := if h : ∃ z : TFull × What, Strokes u y s.1 s.2.2 d z.1 z.2 then h.choose else (stopped s.1 d, .other)
  (z.2, z.1, left s.2.1 s.1.x.p.port, !decide (z.2 = .device) && z.1.x.p.port.got.isSome && (s.2.2 || (!s.1.x.p.port.got.isSome && d.got.isSome)))
theorem toll_ok (s : Desk) : Leaves y (fill s.2.1 s.1.x.p.port) s.1.x.p (toll u y s).2.1.x.p ∧ ((toll u y s).1 = .device → s.2.2 = true) := by
  unfold toll; dsimp only; split
  · rename_i h; exact ⟨h.choose_spec.2.1, fun e => (h.choose_spec.2.2.2 e).2⟩
  · exact ⟨.inl rfl, nofun⟩
theorem toll_move {s : Desk} (h : ∃ z w, Strokes u y s.1 s.2.2 (fill s.2.1 s.1.x.p.port) z w) : Strokes u y s.1 s.2.2 (fill s.2.1 s.1.x.p.port) (toll u y s).2.1 (toll u y s).1 := by
  obtain ⟨z, w, h⟩ := h
  have h : ∃ z : TFull × What, Strokes u y s.1 s.2.2 (fill s.2.1 s.1.x.p.port) z.1 z.2 := ⟨(z, w), h⟩
  unfold toll; dsimp only; rw [dif_pos h]; exact h.choose_spec
noncomputable def tolls (u : ULay) (y : PLay) (s : Desk) : Nat → Desk
  | 0 => s
  | i + 1 => (toll u y (tolls u y s i)).2
/-- how many devices have interrupted programs, if each of them has told of a character -/
theorem count_tolls (s : Desk) : ∀ i, devs (fun i => (toll u y (tolls u y s i)).1) 0 i + (if (tolls u y s i).2.2 = true then 1 else 0) + (tolls u y s i).2.1.length ≤ s.2.1.length + 1
  | 0 => by show 0 + (if s.2.2 = true then 1 else 0) + s.2.1.length ≤ _; split <;> omega
  | i + 1 => by
    have ih := count_tolls s i
    generalize hs : tolls u y s i = a at ih
    have e1 : tolls u y s (i + 1) = (toll u y a).2 := by show (toll u y (tolls u y s i)).2 = _; rw [hs]
    have e2 : devs (fun i => (toll u y (tolls u y s i)).1) 0 (i + 1) = devs (fun i => (toll u y (tolls u y s i)).1) 0 i + if (toll u y a).1 = .device then 1 else 0 := by
      show _ + (if (toll u y (tolls u y s (0 + i))).1 = .device then 1 else 0) = _; rw [Nat.zero_add, hs]
    rw [e1, e2]
    have h1 : (toll u y a).2.2.1 = left a.2.1 a.1.x.p.port := rfl
    have h2 : (toll u y a).2.2.2 = (!decide ((toll u y a).1 = .device) && (toll u y a).2.1.x.p.port.got.isSome && (a.2.2 || (!a.1.x.p.port.got.isSome && (fill a.2.1 a.1.x.p.port).got.isSome))) := rfl
    have h3 := (toll_ok (u := u) (y := y) a).2
    have h4 : (left a.2.1 a.1.x.p.port).length + (if (!a.1.x.p.port.got.isSome && (fill a.2.1 a.1.x.p.port).got.isSome) = true then 1 else 0) ≤ a.2.1.length := by
      unfold left fill; dsimp only
      cases a.1.x.p.port.got with
      | some c => simp
      | none => cases a.2.1 <;> simp
    rw [h1, h2]
    by_cases dv : (toll u y a).1 = .device
    · rw [if_pos dv, if_pos (h3 dv)] at *
      simp only [dv, decide_true, Bool.not_true, Bool.false_and]
      simp
      omega
    · rw [if_neg dv]
      cases hb : a.2.2 with
      | true => rw [hb, if_pos rfl] at ih; split <;> omega
      | false =>
        rw [hb] at ih
        simp only [Bool.false_or]
        have : (if (!decide ((toll u y a).1 = .device) && (toll u y a).2.1.x.p.port.got.isSome && (!a.1.x.p.port.got.isSome && (fill a.2.1 a.1.x.p.port).got.isSome)) = true then 1 else 0) ≤ (if (!a.1.x.p.port.got.isSome && (fill a.2.1 a.1.x.p.port).got.isSome) = true then 1 else 0) := by
          split
          · rename_i h; rw [Bool.and_eq_true] at h; rw [if_pos h.2]; exact Nat.le_refl _
          · exact Nat.zero_le _
        have i0 : (if (false : Bool) = true then 1 else 0) = 0 := rfl
        rw [i0] at ih
        omega
omit [End] in
theorem devs_le {g g' : Nat → What} (h : ∀ i, g i = .device → g' i = .device) (a : Nat) : ∀ x, devs g a x ≤ devs g' a x
  | 0 => Nat.le_refl _
  | x + 1 => by
    have := devs_le h a x
    show devs g a x + (if g (a + x) = .device then 1 else 0) ≤ devs g' a x + (if g' (a + x) = .device then 1 else 0)
    by_cases c : g (a + x) = .device
    · rw [if_pos c, if_pos (h _ c)]; omega
    · rw [if_neg c]; split <;> omega
omit [End] in
theorem devs_zero {g : Nat → What} (a : Nat) : ∀ x, devs g a x ≤ devs g 0 (a + x)
  | 0 => Nat.zero_le _
  | x + 1 => by
    have := devs_zero (g := g) a x
    show devs g a x + (if g (a + x) = .device then 1 else 0) ≤ devs g 0 (a + x) + (if g (0 + (a + x)) = .device then 1 else 0)
    rw [Nat.zero_add]; omega
/-- **From every moment on, and for every text, there is an endless run on which all that is asked of the devices holds**: every program does what its instructions say; the text is typed, each character as soon as there is room for it; the port tells of each character before `user` has been entered twice, and no other device interrupts anybody, so that there are at most as many interrupts as characters, and one; and the port has always sent the last character -/
theorem Begun.lives_told (Bg : Begun cf N img p X u y t0) (R : RunsT u t0 n t) (h : t.x.p.prog.isSome) (S : Many.Safe (netAt u t.x.p)) (al : ∀ es M, Many.Steps (netAt u t.x.p) es M → M ≠ nobody) (to : ∀ es M, Many.Steps (netAt u t.x.p) es M → ∀ q T, M q = some T → Many.Toward T)
    (O : Obey u t n1 t1) (x : List (Fin 256)) : ∃ r k, r 0 = t1 ∧ Everybody u (n + n1) r k ∧ Devices u y (x.length + 1) (n + n1) r k ∧ Unhurried (procs r) ∧ Announces u 1 (n + n1) r k ∧ Types (x.map Fin.val) (procs r) := by
  let g := tolls u y (t1, x, t1.x.p.port.got.isSome)
  let r : Nat → TFull := fun i => (g i).1
  let w : Nat → What := fun i => (toll u y (g i)).1
  have L : ∀ i, Leaves y (fill (g i).2.1 (procs r i).port) (procs r i) (procs r (i + 1)) := fun i => (toll_ok (g i)).1
  obtain ⟨Ki, Un, Ty⟩ := tape (r := r) (l := fun i => (g i).2.1) L (fun _ => rfl)
  -- there is always a step
  have st : ∀ {n1 a} (b : Bool) {d : Uart}, Obey u t n1 a → n + n1 < 2 ^ 64 → Trap.Entry.Port.Own a.x.p.port d → ∃ z w, Strokes u y a b d z w := fun {n1 a} b {d} O big ow => by
    have R0 := O.runs Bg R big
    by_cases c : a.x.p.prog.isSome ∧ b = true
    · obtain ⟨z, I, e⟩ := Bg.strikes_ (.inr rfl) R0 big c.1 ow
      obtain ⟨q, wq, _, _⟩ := Bg.runner R0 big c.1
      exact ⟨z, .device, .prog wq nofun (.device wq I), .inl e, fun _ => ⟨rfl, I⟩, fun _ => c⟩
    · obtain ⟨z, w, a1, a2, a3, _⟩ := Bg.beats_all R h S al O big ow
      exact ⟨z, w, a1, a3, fun c' => absurd c' c, fun e => absurd e a2⟩
  have mv : ∀ i, n + n1 + ent u (procs r) i < 2 ^ 64 → Obey u t (n1 + ent u (procs r) i) (r i) → Strokes u y (r i) (g i).2.2 (fill (g i).2.1 (r i).x.p.port) (r (i + 1)) (w i) := fun i big O => toll_move (s := g i) (st _ O (by omega) OneCpu.fill_own)
  have go : ∀ i, n + n1 + ent u (procs r) i < 2 ^ 64 → Obey u t (n1 + ent u (procs r) i) (r i) := by
    intro i
    induction i with
    | zero => exact fun _ => O
    | succ i ih =>
      intro big
      have e : ent u (procs r) (i + 1) = ent u (procs r) i + entries u (r i).x.p := rfl
      have O1 := ih (by omega)
      have M := (mv i (by omega) O1).1
      rw [e, ← Nat.add_assoc]
      generalize w i = wi at M
      cases M with
      | kernel ne pn g => exact O1.kernel ne pn g
      | prog wq no M =>
        rw [entries_none (M.prog no), Nat.add_zero]
        cases M with
        | other _ _ _ => exact absurd rfl no
        | device _ I => exact O1.device I
        | op a _ b c d e g => exact O1.op a b c d e g
        | call a _ b c d e g I => exact O1.call a b c d e g I
        | wild a _ b c d e => exact O1.wild a b c d e
  have E : Everybody u (n + n1) r w := fun i big => (mv i big (go i big)).1
  refine ⟨r, w, rfl, E, ⟨Ki, Bg.leaves_all R h S to O E, fun q a z _ => ?_⟩, Un, fun i big hg co => ?_, Ty⟩
  · -- the interrupts are counted
    have l1 := devs_le (g := mine u r w q) (g' := w) (fun i e => by unfold mine at e; split at e; exact e; cases e) a z
    have l2 := devs_zero (g := w) a z
    have l3 : devs w 0 (a + z) ≤ x.length + 1 := Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) (count_tolls (u := u) (y := y) (t1, x, t1.x.p.port.got.isSome) (a + z))
    exact Nat.le_trans l1 (Nat.le_trans l2 l3)
  · -- the port has to tell of it
    have nx : ∀ m, (g (m + 1)).2.2 = (!decide (w m = .device) && (r (m + 1)).x.p.port.got.isSome && ((g m).2.2 || (!(r m).x.p.port.got.isSome && (fill (g m).2.1 (r m).x.p.port).got.isSome))) := fun m => rfl
    have b0 : (g i).2.2 = true := by
      rcases co with rfl | ⟨i', rfl, lt⟩
      · exact hg
      · have tf : typed (r (i' + 1)).x.p.port = typed (fill (g i').2.1 (r i').x.p.port) := (L i').turns.typed
        have gn : (r i').x.p.port.got = none := by
          cases e : (r i').x.p.port.got with
          | none => rfl
          | some c =>
            exfalso
            rw [tf] at lt
            have e2 := OneCpu.fill_got (x := (g i').2.1) e
            rw [OneCpu.typed_some e, OneCpu.typed_some e2] at lt
            exact Nat.lt_irrefl _ lt
        have gf : (fill (g i').2.1 (r i').x.p.port).got.isSome = true := by
          cases e : (fill (g i').2.1 (r i').x.p.port).got with
          | some c => rfl
          | none => exfalso; rw [tf, OneCpu.typed_none gn, OneCpu.typed_none e] at lt; exact Nat.lt_irrefl _ lt
        have nd : w i' ≠ .device := fun e => by
          -- it told of a character that is still there
          have bt : (g i').2.2 = true := (toll_ok (g i')).2 e
          cases i' with
          | zero => have : t1.x.p.port.got.isSome = true := bt; rw [show t1.x.p.port.got = none from gn] at this; cases this
          | succ m => rw [nx, gn] at bt; simp at bt
        rw [nx, hg, gn, gf]; simp [nd]
    -- until a program runs
    have R0 := (go i (by omega)).runs Bg R (by omega)
    have spans : Spans u 16 (n + n1) r := E.spans Bg fun {i} big => by have := (go i big).runs Bg R (by omega); rwa [← Nat.add_assoc] at this
    obtain ⟨j, d, k', l, hj, ej, ld, P, no⟩ := Bg.reach_ (q := 16) spans Ki (i := i) (by rw [← Nat.add_assoc] at R0; exact R0) big
    have tl : ∀ m, i ≤ m → m ≤ j → (g m).2.2 = true ∨ typed (r i).x.p.port <+: read (r m).x.p.port.wire := fun m a b => by
      induction a with
      | refl => exact .inl b0
      | @step m a ih =>
        have im : i ≤ m := a
        have em := ent_mono (u := u) (b := procs r) (show m + 1 ≤ j by omega)
        have em' := ent_mono (u := u) (b := procs r) (show m ≤ m + 1 by omega)
        rcases ih (by omega) with h | h
        · have nd : w m ≠ .device := fun e => by
            have pn := no m im (by omega)
            have := (mv m (by omega) (go m (by omega))).2.2.2 e
            rw [pn] at this; cases this.1
          cases e : (r (m + 1)).x.p.port.got with
          | some c => left; rw [nx, h, e]; simp [nd]
          | none =>
            right
            have := Bg.typed_all R O E Un (i := i) (j := m + 1) (by omega) (by omega)
            rw [show typed (procs r (m + 1)).port = _ from OneCpu.typed_none e] at this
            exact this
        · right
          obtain ⟨s, es⟩ := Bg.grows_all R O E (i := m) (j := m + 1) (by omega) (by omega)
          rw [es, read_app]; exact h.trans (List.prefix_append _ _)
    refine ⟨j, l, by omega, (tl j l (Nat.le_refl _)).elim (fun b => ?_) .inr⟩
    rcases hj with h' | h' | h'
    · exact .inl ((mv j (by omega) (go j (by omega))).2.2.1 ⟨h', b⟩)
    · exfalso
      obtain ⟨es, a, _⟩ := (Bg.where_ R h S (go j (by omega)) (by omega)).ends Bg (by omega) h'
      exact al _ _ a rfl
    · right
      have := Bg.typed_all R O E Un (i := i) (j := j) l (by omega)
      rw [show typed (procs r j).port = _ from OneCpu.typed_none h'.2.1] at this
      exact this
end
end KernelRuns
#print axioms KernelRuns.Begun.halts_all
#print axioms KernelRuns.Begun.listens
#print axioms KernelRuns.Begun.lives_told
