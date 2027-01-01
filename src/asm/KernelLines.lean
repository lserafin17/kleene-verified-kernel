-- SPDX-License-Identifier: LicenseRef-INRIA-CompCert
/-
  The lock server and its clients get on, on the kernel in the finished file, down to the characters on the wire of the serial port.

  `KernelLocks.lean` says that only whole lines go out.  Here is that they do go out:
  `kernel_lines`: from the first instruction that the loader starts, on every path, with old translations, if the image has the three programs of `GuestLocks.lean`, each compiled without or with optimizations: from every moment on at which a program runs, on every endless run on which all programs do what their instructions say and the devices do their part,
    * **line after line is finished**: `m` more, before `user` has been entered `16 * 91 m (K + 1)` times;
    * **each client whose question has reached the lock server gets its turn**: its line is there before `user` has been entered `16 * 14 * 91 (K + 1)` times, and at most 13 lines are finished before it begins.
  `K`: how often devices interrupt a program between two of its calls at most.
  `Opt.kernel_lines`: the same with a kernel that was compiled with CompCert's optimizations.

  Nothing is said about a client that asks and isn't heard: see MutexFlow.lean.
  This file depends on code under INRIA's non-commercial license (see ../README.md).
-/
import KernelLocks
import Fairness
import MutexFlow
open Evaluate MIR.Cl MIR.Cl.KernelMain MIR.Calls.Paging MIR.Calls.Paging.Process
open CompCert4Lean CompCert4Lean.Common
open Machine PlainCalls
open StartUp (Full)
open TlbBytes (TFull TLeads now)
open Trap.Entry.UserCode (ULay)
open Trap.Entry.Port (onWire PLay)
open Solo (first)
open Solo.Parrot (read written)
open GuestLocks (LocksIn)
open Many.Library (Crew CSteps Matches one)
open Many.Mutex (Whole line Allowed History)
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option autoImplicit false
set_option linter.deprecated false
namespace KernelRuns
/-- **The lock server and its clients get on**, from the state `t0` on: `t` is the first moment at which a program runs, on any path, and `t1` any later moment at which one runs, on a run on which all programs do what their instructions say; `v` is what has gone over the wire since `t0`.
    Then there is a history `C`, the calls that each process has made: it is one of a run of the machine of calls (`CSteps`) in which each of the three programs follows its protocol and exactly that is written, and the processes are, in the bytes of the memory, where these calls have brought them (`Matches`).
    And on every endless run from `t1` on, on which the programs go on like that, the serial port sends what it is given, the timer ends each turn some time, and devices interrupt each program at most `K` times between two of its calls:
    * for every `m` there is a moment, before `user` has been entered more than `16 * 91 m (K + 1)` times, at which **`m` more lines are finished** (10 is the end of a line), and only whole lines have been written;
    * **for each client `c` that has asked for the lock**, by its last call in `C`, there is a moment, before `user` has been entered more than `16 * 14 * 91 (K + 1)` times, at which **its line has been written**, all of it after `t1`, and at most 13 lines have been finished between `t1` and its beginning.
    (The bounds have to be below 2^64.)  There are such runs, with `K` = 0 -/
def LinesOn [End] (img : Nat → Nat) (u : ULay) (y : PLay) (t0 : TFull) : Prop := ∀ {n k t}, Passes u Quiet t0 n k t → n < 2 ^ 64 → t.x.p.prog.isSome → ∃ q, netAt u t.x.p = Many.alone q (first img) ∧
  ∀ {n1 t1}, Obey u t n1 t1 → n + n1 + 1 < 2 ^ 64 → t1.x.p.prog.isSome → ∃ v C, t1.x.p.port.wire = t0.x.p.port.wire ++ v ∧ CSteps 3 Allowed (one q) [] (written v) C ∧ (∃ o0 o1 o2, Matches 3 (GuestLocks.prog o0 o1 o2) (first img) (netAt u t1.x.p) C) ∧
    (∀ K r w, r 0 = t1 → Everybody u (n + n1) r w → Devices u y K (n + n1) r w →
      (∀ m, n + n1 + m * 91 * (16 * (K + 1)) + 1 < 2 ^ 64 → ∃ j v', ent u (procs r) j ≤ m * 91 * (16 * (K + 1)) ∧ (r j).x.p.prog.isSome ∧ (r j).x.p.port.wire = t0.x.p.port.wire ++ v' ∧ v <+: v' ∧ Whole (written v') ∧ (written v).count 10 + m ≤ (written v').count 10) ∧
      ∀ c, Many.Mutex.Asked C c → n + n1 + 14 * 91 * (16 * (K + 1)) + 1 < 2 ^ 64 → ∃ j v' B e, ent u (procs r) j ≤ 14 * 91 * (16 * (K + 1)) ∧ (r j).x.p.prog.isSome ∧ (r j).x.p.port.wire = t0.x.p.port.wire ++ v' ∧ v <+: v' ∧
        written v' = B ++ line c ++ e ∧ written v <+: B ∧ B.count 10 ≤ (written v).count 10 + 13) ∧
    ∀ x : List (Fin 256), ∃ r w, r 0 = t1 ∧ Everybody u (n + n1) r w ∧ Devices u y 0 (n + n1) r w ∧ Unhurried (procs r) ∧ Types (x.map Fin.val) (procs r)
section
variable {cf : Config.CompilerConfig} {N : Nat} {img : Nat → Nat} {p : X86.Asm.program} {X : X86.PMem} {u : ULay} {y : PLay} {t0 : TFull}
theorem Begun.lines_on [End] (Bg : Begun cf N img p X u y t0) (h : LocksIn img) : LinesOn img u y t0 := fun {n k t} Q big pr => by
  obtain ⟨q, st, sh⟩ := Together.lines (img := img) (u := u) (fun Q big h => Bg.everyone Q big h) h Q big pr
  have R : RunsT u t0 n t := by have := Q.runs .nil; rwa [Nat.zero_add] at this
  have S := GuestLocks.locks_safe h (q := q)
  obtain ⟨o0, o1, o2, hi⟩ := h
  have Y := GuestLocks.ready (o0 := o0) (o1 := o1) (o2 := o2)
  have al : ∀ {k A}, Many.Library.Poss (GuestLocks.prog o0 o1 o2) k A → Allowed k A := GuestLocks.allowed
  have B := Many.Library.first_starts Y hi
  have Ro := Many.Library.first_roomy img
  -- the beginning
  obtain ⟨q', w, _, _, _, e0⟩ := Bg.first_view Q big pr
  obtain rfl : q' = q := Classical.byContradiction fun c => by
    have := netAt_some (show Present u t.x.p q' from ⟨w.1, w.2.1⟩)
    rw [st] at this; unfold Many.alone at this; rw [if_neg c] at this; cases this
  have q16 : q' < 16 := w.1
  have up : Up u t.x.p q' := by
    obtain ⟨f, ef⟩ := Option.isSome_iff_exists.1 pr
    obtain ⟨⟨m1, l, o, s0, c, _, _, _, Hs, _, M, _, _⟩, _, _⟩ := Bg.later means_quiet R .nil (by omega) ef ef
    obtain ⟨_, m, F, _⟩ := OneCpu.user_known Hs M.user
    exact (M.up F w.1).1.2 (Trap.runs_awake F.reached (((M.shown F ef).runs _).1 w))
  have i0 := History.start Y (a := momentAt u t.x.p) B st up (Bg.first_count Q big pr w)
  refine ⟨q', st, fun {n1 t1} O big1 pr1 => ?_⟩
  obtain ⟨s, H⟩ := Bg.holds (I := fun a => ∃ s, History (GuestLocks.prog o0 o1 o2) (first img) q' (written (momentAt u t.x.p).wire) a s) R pr (by rw [st]; exact S) ⟨_, i0⟩ (fun ⟨_, h⟩ c => h.step Y Ro al q16 c) O (by omega) .nil (by omega) pr1
  have ww0 : written (momentAt u t.x.p).wire = written t0.x.p.port.wire := by show written t.x.p.port.wire = _; rw [e0]
  have out : ∀ {z : TFull} {v s}, z.x.p.port.wire = t0.x.p.port.wire ++ v → Many.Library.Seen 3 (GuestLocks.prog o0 o1 o2) (first img) q' (written (momentAt u t.x.p).wire) (momentAt u z.x.p) s → written v = s.O := fun {z v s} e h => by
    have h : written z.x.p.port.wire = _ := h.2
    rw [e, Solo.Parrot.written_app, ww0] at h
    exact List.append_cancel_left h
  obtain ⟨v, ev, _⟩ := sh O big1
  have es := out ev H.seen
  refine ⟨v, s.C, ev, by rw [es]; exact H.run, ⟨o0, o1, o2, H.seen.1.matches_⟩, fun K r w e1 Ev D => ?_, fun x => ?_⟩
  · subst e1
    have F := Bg.fair R pr (by rw [st]; exact S) O Ev D
    obtain ⟨q1, w1, _, _⟩ := Bg.runner (O.runs Bg R (by omega)) (by omega) pr1
    have rx : ∃ x, Here u x (r 0) := ⟨q1, pr1, w1⟩
    -- what there is at a later moment
    have later : ∀ {j : Nat} {c : Nat}, n + n1 + c + 1 < 2 ^ 64 → ent u (procs r) j ≤ c → ∃ v', (r j).x.p.port.wire = t0.x.p.port.wire ++ v' ∧ v <+: v' ∧ Whole (written v') := fun {j c} big2 tj => by
      have O2 := Ev.obey O j (by omega)
      obtain ⟨v', ev', wh⟩ := sh O2 (by omega)
      have O3 := Everybody.obey (t := r 0) (n := n + n1) (n1 := 0) .nil (by rw [Nat.add_zero]; exact Ev) j (by omega)
      obtain ⟨z, ez⟩ := O3.grows
      rw [ev, ev', List.append_assoc] at ez
      exact ⟨v', ev', ⟨z, (List.append_cancel_left ez).symm⟩, wh⟩
    refine ⟨fun m big2 => ?_, fun c ac big2 => ?_⟩
    · obtain ⟨j, s', _, ⟨x, hx⟩, tj, H', _, cn⟩ := Many.Mutex.lines_go_on Y Ro al q16 F H rx m (by show 0 + _ < _; omega)
      have tj : ent u (procs r) j ≤ 0 + m * 91 * (16 * (K + 1)) := tj
      obtain ⟨v', ev', pre, wh⟩ := later big2 (by rwa [Nat.zero_add] at tj)
      exact ⟨j, v', by omega, hx.1, ev', pre, wh, by rw [es, out ev' H']; exact cn⟩
    · obtain ⟨j, s', B', e, _, ⟨x, hx⟩, tj, H', e1, e2, e3⟩ := Many.Mutex.all_served Y Ro al q16 F H rx ac (by show 0 + _ < _; omega)
      have tj : ent u (procs r) j ≤ 0 + 14 * 91 * (16 * (K + 1)) := tj
      obtain ⟨v', ev', pre, _⟩ := later big2 (by rwa [Nat.zero_add] at tj)
      exact ⟨j, v', B', e, by omega, hx.1, ev', pre, by rw [out ev' H']; exact e1, by rw [es]; exact e2, by rw [es]; exact e3⟩
  · have go : ∀ es M, Many.Steps (Many.alone q' (first img)) es M → M q' ≠ none ∧ ∀ y T, M y = some T → Many.Toward T := fun es M g => Many.Mutex.three_go Y Ro al B g
    exact Bg.lives_all R pr (by rw [st]; exact S) (fun es M g e => (go es M (by rw [← st]; exact g)).1 (by rw [e]; rfl)) (fun es M g => (go es M (by rw [← st]; exact g)).2) O x
variable {s : Early.State}
/-- **A verified lock server in Rust and its verified clients get on, each in its turn**, on every run, on the verified kernel in the finished file, from the first instruction that the loader starts, on a processor that remembers translations, down to the characters on the wire of the serial port -/
theorem kernel_lines (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (P : LocksIn img) (H : AtEntry spots front book frontBytes bootBytes text img s) : ∃ s', Early.run 15 s = some s' ∧ s'.long ∧
    TLeads (fun t0 => @LinesOn spots.stop img (spots.u spots_fine) (spots.y spots_fine) t0) ⟨s'.x, since s 15⟩ := by
  obtain ⟨s', r, l, _, I, p, m⟩ := H.front_ front_fine book_fine front_is
  exact ⟨s', r, l, (begun hi I ⟨15, s', Nat.le_refl _, r, rfl⟩ (since_tab H.tab)).imp fun _ q => @Begun.lines_on _ _ _ _ _ _ _ _ spots.stop q.1 P⟩
/-- ... with a kernel that was compiled with CompCert's optimizations -/
theorem Opt.kernel_lines (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (P : LocksIn img) (H : AtEntry Opt.spots Opt.front Opt.book Opt.frontBytes Opt.bootBytes Opt.text img s) : ∃ s', Early.run 15 s = some s' ∧ s'.long ∧
    TLeads (fun t0 => @LinesOn Opt.spots.stop img (Opt.spots.u Opt.spots_fine) (Opt.spots.y Opt.spots_fine) t0) ⟨s'.x, since s 15⟩ := by
  obtain ⟨s', r, l, _, I, p, m⟩ := H.front_ Opt.front_fine Opt.book_fine Opt.front_is
  exact ⟨s', r, l, (Opt.begun hi I ⟨15, s', Nat.le_refl _, r, rfl⟩ (since_tab H.tab)).imp fun _ q => @Begun.lines_on _ _ _ _ _ _ _ _ Opt.spots.stop q.1 P⟩
end
end KernelRuns
#print axioms KernelRuns.kernel_lines
#print axioms KernelRuns.Opt.kernel_lines
