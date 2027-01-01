-- SPDX-License-Identifier: LicenseRef-INRIA-CompCert
/-
  Programs that wait for each other get on, on the kernel in the finished file; and two verified Rust programs in a pipe.

  `kernel_all_fair`: from the first instruction that the loader starts, on every path, with old translations, compiled without or with optimizations, and for every image whose programs never do anything forbidden or unknown on the machine of `Many.lean`: every endless run on which each of them does what its instructions say, and on which the devices do their part (`Devices`), is fair in the sense of `Fair.lean`.
  So whatever is proved there about fair runs, such as the rule `Fair.ranks`, holds on the real machine, with its scheduler, interrupts, page tables, messages and sleep.  If the programs call the kernel now and then, there are such runs, whatever is typed meanwhile (`FairRuns`).
  `kernel_flows`: the line editor and the filter of `GuestPipe.lean`, in their pipe: **at every moment, whatever the first program has read until then comes out of the second one**, edited and in capitals, after a known number of entries of `user`: `16 (K + 1) (4 n + 6)`, where `n` is the number of characters that are still to be written, and `K` how often devices interrupt a program between two of its calls at most.
  `Opt...`: the same with CompCert's optimizations.

  This file depends on code under INRIA's non-commercial license (see ../README.md).
-/
import KernelPipe
import Fairness
import Flow
open Evaluate MIR.Cl MIR.Cl.KernelMain MIR.Calls.Paging MIR.Calls.Paging.Process
open CompCert4Lean CompCert4Lean.Common
open Machine PlainCalls
open StartUp (Full)
open TlbBytes (TFull TLeads now)
open Trap.Entry.UserCode (ULay)
open Trap.Entry.Port (onWire PLay)
open Solo (first)
open Solo.Hosted (gots puts Ask)
open Solo.Parrot (read written base)
open MIR.Tty (cook key)
open OneCpu (W)
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option autoImplicit false
set_option linter.deprecated false

/-! ## Part 1. The two programs, in words of `Flow.lean` -/
namespace Guest.Pipe
open Guest.Tty (ints ints_app cook_bytes)
open Many.Piped (Says Room In)
/-- a function on characters as numbers of the specification, as one on bytes -/
def onBytes (f : List Int → List Int) (l : List Nat) : List Nat := (f (ints l)).map Int.toNat
theorem ints_back (l : List Nat) : (ints l).map Int.toNat = l := by
  unfold Guest.Tty.ints; rw [List.map_map]; exact (List.map_congr_left fun _ _ => rfl).trans (List.map_id l)
theorem ints_onBytes {f : List Int → List Int} (b : ∀ l, ∀ c ∈ f l, 0 ≤ c ∧ c < 256) (l : List Nat) : ints (onBytes f l) = f (ints l) := by
  unfold onBytes Guest.Tty.ints; rw [List.map_map]
  exact (List.map_congr_left fun c m => by have := (b _ c m).1; exact Int.toNat_of_nonneg this).trans (List.map_id _)
theorem ints_len (l : List Nat) : (ints l).length = l.length := List.length_map _
theorem ints_mono {a b : List Nat} (h : a <+: b) : ints a <+: ints b := h.map _
/-- a compiled program that does what `f` says -/
theorem Meant.says {f : List Int → List Int} {l : List Nat} {rd wr : Word → Bool} {B : List Ask → Machine.St × Word → Prop} (M : Meant f l rd wr B) (mono : ∀ {a b}, a <+: b → f a <+: f b) : Says (onBytes f) B :=
  ⟨fun b => by have := (M.part b).map Int.toNat; rwa [ints_back] at this, fun b => by have := congrArg (List.map Int.toNat) (M.whole b); rwa [ints_back] at this, fun h => (mono (ints_mono h)).map _⟩
/-- the line editor never takes back what it has written -/
theorem cook_mono {a b : List Int} (h : a <+: b) : (cook a).2 <+: (cook b).2 := by
  obtain ⟨t, rfl⟩ := h
  have one : ∀ (st : List Int × List Int) (n : Int), st.2 <+: (key st n).2 := fun st n => by
    unfold key; dsimp only
    split
    · rw [List.append_assoc]; exact List.prefix_append _ _
    · split
      · exact List.prefix_rfl
      · split <;> exact List.prefix_rfl
  have : ∀ (t : List Int) (st : List Int × List Int), st.2 <+: (t.foldl key st).2 := fun t => by
    induction t with
    | nil => exact fun _ => List.prefix_rfl
    | cons n t ih => exact fun st => (one st n).trans (ih _)
  show (a.foldl key ([], [])).2 <+: ((a ++ t).foldl key ([], [])).2
  rw [List.foldl_append]; exact this t _
/-- the first process can read its image, and has nothing where the programs ask for pages -/
theorem first_room (img : Nat → Nat) : Room (first img) := by
  have yes : ∀ {a : Word}, a.toNat / 4096 = 1024 ∨ a.toNat / 4096 = 1025 → (first img).rd a = true := fun {a} h => by
    show (Solo.imageAt img a.toNat .read).isSome = true
    unfold Solo.imageAt; rw [if_pos ⟨by omega, by omega, nofun⟩]; rfl
  have no : ∀ {a : Word}, 1040 ≤ a.toNat / 4096 → (first img).rd a = false := fun {a} h => by
    show (Solo.imageAt img a.toNat .read).isSome = false
    unfold Solo.imageAt; rw [if_neg (by omega)]; rfl
  obtain ⟨a, b, c, d⟩ := Many.Piped.wheres
  exact ⟨yes (.inl (by rw [c])), yes (.inr (by rw [d])), no (by rw [a]; decide), no (by rw [b]; decide)⟩
end Guest.Pipe

/-! ## Part 2. Every run is fair -/
namespace KernelRuns
open Guest.Tty (ints)
open Guest.Pipe (PipeIn shout)
/-- **The runs of the kernel are fair**, for the image `img`, from the state `t0` on: `t` is the first moment at which a program runs, on any path; there is one process, `q`, with what its image gives.  If on the machine of `Many.lean` all processes that come from it always do something that is known, then
    * every endless run from any later moment on, on which every program does what its instructions say (`Everybody`) and the devices do their part (`Devices`), is as `Fair` says.  The turns are the entries of `user`;
    * if each of them always gets to a call of the kernel by its own instructions, and one is always there, then from every moment on there is such a run, on which no device interrupts a program and any text is typed -/
def FairRuns [End] (img : Nat → Nat) (u : ULay) (y : PLay) (t0 : TFull) : Prop := ∀ {n k t}, Passes u Quiet t0 n k t → n < 2 ^ 64 → t.x.p.prog.isSome → ∃ q, netAt u t.x.p = Many.alone q (first img) ∧ (Many.Safe (Many.alone q (first img)) →
  (∀ {n1 K} {r : Nat → TFull} {w : Nat → What}, Obey u t n1 (r 0) → Everybody u (n + n1) r w → Devices u y K (n + n1) r w →
    Many.Fair K (2 ^ 64 - 1 - (n + n1)) (fun i => momentAt u (r i).x.p) (fun i q => Here u q (r i)) (fun q i => deed (mine u r w q i)) (ent u (procs r))) ∧
  ((∀ es M, Many.Steps (Many.alone q (first img)) es M → M ≠ nobody ∧ ∀ q T, M q = some T → Many.Toward T) → ∀ {n1 t1}, Obey u t n1 t1 → ∀ x : List (Fin 256), ∃ r w, r 0 = t1 ∧ Everybody u (n + n1) r w ∧ Devices u y 0 (n + n1) r w ∧ Unhurried (procs r) ∧ Types (x.map Fin.val) (procs r)))
/-- **The pipe gets on**, from the state `t0` on: `t` is the first moment at which a program runs, on any path, and `t1` any later moment at which one runs, on a run on which all programs do what their instructions say; `v` is what has gone over the wire since `t0`.  `n`: the number of characters that are still to be written for what has been read until `t1`.
    Then on every endless run from there on, on which the programs go on like that, the serial port sends what it is given, the timer ends each turn some time, and devices interrupt each program at most `K` times between two of its calls, there is a moment, before `user` has been entered more than `16 (K + 1) (4 n + 6)` times,
    at which **all that the specification says about what had been read until `t1` has been written**; and nothing else than what it says about all that has been read.  (The bound has to be below 2^64.)
    There are such runs, with `K` = 0, and with any text that is typed meanwhile -/
def FlowsOn [End] (img : Nat → Nat) (u : ULay) (y : PLay) (t0 : TFull) : Prop := ∀ {n k t}, Passes u Quiet t0 n k t → n < 2 ^ 64 → t.x.p.prog.isSome → ∃ q, netAt u t.x.p = Many.alone q (first img) ∧
  ∀ {n1 t1}, Obey u t n1 t1 → n + n1 + 1 < 2 ^ 64 → t1.x.p.prog.isSome → ∃ v, t1.x.p.port.wire = t0.x.p.port.wire ++ v ∧
    (∀ K c, c = 4 * ((shout (ints (read v))).length - (written v).length) + 6 → n + n1 + c * (16 * (K + 1)) + 1 < 2 ^ 64 → ∀ r w, r 0 = t1 → Everybody u (n + n1) r w → Devices u y K (n + n1) r w →
      ∃ j v', ent u (procs r) j ≤ c * (16 * (K + 1)) ∧ (r j).x.p.prog.isSome ∧ (r j).x.p.port.wire = t0.x.p.port.wire ++ v' ∧ v <+: v' ∧ shout (ints (read v)) <+: ints (written v') ∧ ints (written v') <+: shout (ints (read v'))) ∧
    ∀ x : List (Fin 256), ∃ r w, r 0 = t1 ∧ Everybody u (n + n1) r w ∧ Devices u y 0 (n + n1) r w ∧ Unhurried (procs r) ∧ Types (x.map Fin.val) (procs r)
section
variable {cf : Config.CompilerConfig} {N : Nat} {img : Nat → Nat} {p : X86.Asm.program} {X : X86.PMem} {u : ULay} {y : PLay} {t0 : TFull}
theorem Begun.fair_runs [End] (Bg : Begun cf N img p X u y t0) : FairRuns img u y t0 := fun {n k t} Q big h => by
  obtain ⟨q, E⟩ := Bg.everyone Q big h
  have R : RunsT u t0 n t := by have := Q.runs .nil; rwa [Nat.zero_add] at this
  refine ⟨q, E.start, fun S => ⟨fun O Ev D => Bg.fair R h (by rw [E.start]; exact S) O Ev D, fun go {n1 t1} O x => ?_⟩⟩
  exact Bg.lives_all R h (by rw [E.start]; exact S) (fun es M g => (go es M (by rw [← E.start]; exact g)).1) (fun es M g => (go es M (by rw [← E.start]; exact g)).2) O x
theorem Begun.flows_on [End] (Bg : Begun cf N img p X u y t0) (h : PipeIn img) : FlowsOn img u y t0 := fun {n k t} Q big pr => by
  obtain ⟨q, st, sh⟩ := Together.shouts (img := img) (u := u) (fun Q big h => Bg.everyone Q big h) h Q big pr
  have R : RunsT u t0 n t := by have := Q.runs .nil; rwa [Nat.zero_add] at this
  have S := Guest.Pipe.pipe_safe h (q := q)
  obtain ⟨o1, o2, hi⟩ := h
  obtain ⟨_, _, _, M1⟩ := Guest.Pipe.lines_meant o1
  obtain ⟨_, _, _, M2⟩ := Guest.Pipe.filt_meant o2
  have X := M1.pipe M2
  have St := Many.Piped.first_starts X.a.len X.b.len hi
  have Ro := Guest.Pipe.first_room img
  have Y1 := M1.says Guest.Pipe.cook_mono
  have Y2 := M2.says Guest.Pipe.map_mono
  -- the beginning
  obtain ⟨q', w, _, _, _, e0⟩ := Bg.first_view Q big pr
  obtain rfl : q' = q := Classical.byContradiction fun c => by
    have := netAt_some (show Present u t.x.p q' from ⟨w.1, w.2.1⟩)
    rw [st] at this; unfold Many.alone at this; rw [if_neg c] at this; cases this
  have up : Up u t.x.p q' := by
    obtain ⟨f, ef⟩ := Option.isSome_iff_exists.1 pr
    obtain ⟨⟨m1, l, o, s0, c, _, _, _, Hs, _, M, _, _⟩, _, _⟩ := Bg.later means_quiet R .nil (by omega) ef ef
    obtain ⟨_, m, F, _⟩ := OneCpu.user_known Hs M.user
    exact (M.up F w.1).1.2 (Trap.runs_awake F.reached (((M.shown F ef).runs _).1 w))
  have i0 := Many.Piped.Pipe.tells X (a := momentAt u t.x.p) St st up (Bg.first_count Q big pr w)
  refine ⟨q', st, fun {n1 t1} O big1 pr1 => ?_⟩
  have T1 := Bg.holds R pr (by rw [st]; exact S) i0 (fun h c => Many.Piped.Tells.step X St Ro h c) O (by omega) .nil (by omega) pr1
  obtain ⟨v, ev, _, _⟩ := sh O big1
  have rw0 : read (momentAt u t.x.p).wire = read t0.x.p.port.wire := by show read t.x.p.port.wire = _; rw [e0]
  have ww0 : written (momentAt u t.x.p).wire = written t0.x.p.port.wire := by show written t.x.p.port.wire = _; rw [e0]
  obtain ⟨i, o, pp, ri, wo, ppre, opre, Fa⟩ := T1.far Y1 Y2
  obtain rfl : read v = i := by
    have ri : read t1.x.p.port.wire = _ := ri
    rw [ev, Solo.Parrot.read_app, rw0] at ri; exact List.append_cancel_left ri
  obtain rfl : written v = o := by
    have wo : written t1.x.p.port.wire = _ := wo
    rw [ev, Solo.Parrot.written_app, ww0] at wo; exact List.append_cancel_left wo
  -- the specification of the pipe is the composition
  have spec : ∀ l, ints (Guest.Pipe.onBytes (List.map MIR.Echo.conv) (Guest.Pipe.onBytes (fun l => (cook l).2) l)) = shout (ints l) := fun l => by
    rw [Guest.Pipe.ints_onBytes Guest.Pipe.conv_bytes, Guest.Pipe.ints_onBytes fun l => (Guest.Tty.cook_bytes l).2, Guest.Pipe.shout_is]
  have len2 : ∀ l, (Guest.Pipe.onBytes (List.map MIR.Echo.conv) l).length = l.length := fun l => by unfold Guest.Pipe.onBytes; rw [List.length_map, List.length_map, Guest.Pipe.ints_len]
  refine ⟨v, ev, fun K c ec big2 r w e1 Ev D => ?_, fun x => ?_⟩
  · subst e1
    have F := Bg.fair R pr (by rw [st]; exact S) O Ev D
    have bound : 3 * ((Guest.Pipe.onBytes (fun l => (cook l).2) (read v)).length - pp.length) + 6 + ((Guest.Pipe.onBytes (List.map MIR.Echo.conv) (Guest.Pipe.onBytes (fun l => (cook l).2) (read v))).length - (written v).length) ≤ c := by
      have a := opre.length_le
      have b := ppre.length_le
      have d := congrArg List.length (spec (read v))
      rw [Guest.Pipe.ints_len] at d
      rw [len2] at a d
      rw [len2, ec, ← d]
      omega
    obtain ⟨q1, w1, _, _⟩ := Bg.runner (O.runs Bg R (by omega)) (by omega) pr1
    obtain ⟨j, _, ⟨x, hx⟩, tj, w', ew, pre⟩ := Many.Piped.Pipe.flows X St Ro Y1 Y2 F (i := 0) (Fa.more bound) ⟨q1, pr1, w1⟩ (by show 0 + _ < _; omega)
    have tj : ent u (procs r) j ≤ 0 + c * (16 * (K + 1)) := tj
    have O2 := Ev.obey O j (by omega)
    obtain ⟨v', ev', pr', _⟩ := sh O2 (by omega)
    have O3 := Everybody.obey (t := r 0) (n := n + n1) (n1 := 0) .nil (by rw [Nat.add_zero]; exact Ev) j (by omega)
    obtain ⟨z, ez⟩ := O3.grows
    refine ⟨j, v', by omega, hx.1, ev', ⟨z, ?_⟩, ?_, pr'⟩
    · rw [ev, ev', List.append_assoc] at ez; exact (List.append_cancel_left ez).symm
    · have ew : written (r j).x.p.port.wire = _ := ew
      rw [ev', Solo.Parrot.written_app, ww0] at ew
      obtain rfl := List.append_cancel_left ew
      rw [← spec]; exact Guest.Pipe.ints_mono pre
  · have go : ∀ es M, Many.Steps (Many.alone q' (first img)) es M → M q' ≠ none ∧ ∀ y T, M y = some T → Many.Toward T := fun es M g => Many.Piped.Pipe.toward X St g
    exact Bg.lives_all R pr (by rw [st]; exact S) (fun es M g e => (go es M (by rw [← st]; exact g)).1 (by rw [e]; rfl)) (fun es M g => (go es M (by rw [← st]; exact g)).2) O x
variable {s : Early.State}
/-- **The runs of the kernel in the finished file are fair**, for every image, from the first instruction that the loader starts, on a processor that remembers translations -/
theorem kernel_all_fair (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (H : AtEntry spots front book frontBytes bootBytes text img s) : ∃ s', Early.run 15 s = some s' ∧ s'.long ∧
    TLeads (fun t0 => @FairRuns spots.stop img (spots.u spots_fine) (spots.y spots_fine) t0) ⟨s'.x, since s 15⟩ := by
  obtain ⟨s', r, l, _, I, p, m⟩ := H.front_ front_fine book_fine front_is
  exact ⟨s', r, l, (begun hi I ⟨15, s', Nat.le_refl _, r, rfl⟩ (since_tab H.tab)).imp fun _ q => @Begun.fair_runs _ _ _ _ _ _ _ _ spots.stop q.1⟩
/-- ... and compiled with CompCert's optimizations -/
theorem Opt.kernel_all_fair (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (H : AtEntry Opt.spots Opt.front Opt.book Opt.frontBytes Opt.bootBytes Opt.text img s) : ∃ s', Early.run 15 s = some s' ∧ s'.long ∧
    TLeads (fun t0 => @FairRuns Opt.spots.stop img (Opt.spots.u Opt.spots_fine) (Opt.spots.y Opt.spots_fine) t0) ⟨s'.x, since s 15⟩ := by
  obtain ⟨s', r, l, _, I, p, m⟩ := H.front_ Opt.front_fine Opt.book_fine Opt.front_is
  exact ⟨s', r, l, (Opt.begun hi I ⟨15, s', Nat.le_refl _, r, rfl⟩ (since_tab H.tab)).imp fun _ q => @Begun.fair_runs _ _ _ _ _ _ _ _ Opt.spots.stop q.1⟩
/-- **Two programs in Rust that wait for each other, connected by a pipe, get on**, on every run, on the kernel in the finished file, from the first instruction that the loader starts, on a processor that remembers translations, down to the characters on the wire of the serial port -/
theorem kernel_flows (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (P : PipeIn img) (H : AtEntry spots front book frontBytes bootBytes text img s) : ∃ s', Early.run 15 s = some s' ∧ s'.long ∧
    TLeads (fun t0 => @FlowsOn spots.stop img (spots.u spots_fine) (spots.y spots_fine) t0) ⟨s'.x, since s 15⟩ := by
  obtain ⟨s', r, l, _, I, p, m⟩ := H.front_ front_fine book_fine front_is
  exact ⟨s', r, l, (begun hi I ⟨15, s', Nat.le_refl _, r, rfl⟩ (since_tab H.tab)).imp fun _ q => @Begun.flows_on _ _ _ _ _ _ _ _ spots.stop q.1 P⟩
/-- ... with a kernel that was compiled with CompCert's optimizations -/
theorem Opt.kernel_flows (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (P : PipeIn img) (H : AtEntry Opt.spots Opt.front Opt.book Opt.frontBytes Opt.bootBytes Opt.text img s) : ∃ s', Early.run 15 s = some s' ∧ s'.long ∧
    TLeads (fun t0 => @FlowsOn Opt.spots.stop img (Opt.spots.u Opt.spots_fine) (Opt.spots.y Opt.spots_fine) t0) ⟨s'.x, since s 15⟩ := by
  obtain ⟨s', r, l, _, I, p, m⟩ := H.front_ Opt.front_fine Opt.book_fine Opt.front_is
  exact ⟨s', r, l, (Opt.begun hi I ⟨15, s', Nat.le_refl _, r, rfl⟩ (since_tab H.tab)).imp fun _ q => @Begun.flows_on _ _ _ _ _ _ _ _ Opt.spots.stop q.1 P⟩
end
end KernelRuns
#print axioms KernelRuns.kernel_all_fair
#print axioms KernelRuns.Opt.kernel_all_fair
#print axioms KernelRuns.kernel_flows
#print axioms KernelRuns.Opt.kernel_flows
