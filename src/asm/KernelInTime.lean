-- SPDX-License-Identifier: LicenseRef-INRIA-CompCert
/-
  Programs on the kernel in the finished file get on: what is typed is answered, on every run, after a bounded number of turns.

  `kernel_parrot` and `kernel_tty` say that nothing wrong goes out, on every run, and `kernel_echoes` and `kernel_answers` that there is a run on which everything is answered.  Here is what happens on every run on which the devices do their part (`Steady` or `Slow`, and `Kindly`, in InTime.lean).
  `kernel_in_time`: for every image whose first program is safe on the machine of `Solo.lean` and asks for one page at most: if something takes at most `M` steps there, it takes at most `M (D + 1)` entries of `user` here (`InTime`).
  `kernel_parrot_in_time`: for the 34 bytes of `Parrot.lean`: from every moment on, if devices interrupt it at most `D` times in a row before its next instruction, `user` is entered at most `6 D + 7` times before the program waits for input and has written back all that has come in.
  `kernel_tty_in_time`: for the line editor: from every moment on at which it runs, it gets to a moment at which it waits for input and has written all that the specification says, after `M (D + 1)` entries at most, where `M` is a number of steps that is enough on the small machine, and there is one; and with a slow timer the number of entries is known.
  `Opt...`: the same with CompCert's optimizations.

  This file depends on code under INRIA's non-commercial license (see ../README.md).
-/
import Endless
import KernelTty
open Evaluate MIR.Cl MIR.Cl.KernelMain MIR.Calls.Paging MIR.Calls.Paging.Process
open CompCert4Lean CompCert4Lean.Common
open Machine PlainCalls
open StartUp (Full)
open TlbBytes (TFull TLeads now)
open Trap.Entry.UserCode (ULay)
open Trap.Entry.Port (onWire PLay)
open Solo (Safe Steps look tables first Soon Due Asking Dozing Modest)
open Solo.Parrot (read written)
open MIR.Tty (cook)
open Guest.Tty (ints TtyIn)
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option autoImplicit false
set_option linter.deprecated false

/-! ## Part 1. The line editor on the machine of `Solo.lean` -/
namespace Guest.Tty
open Solo.Hosted (In Hosts Ask gots puts)
open CompCert4Lean.Common.Behaviors (program_behaves)
open OneCpu (W)
open MIR.Cl.Tty
/-- where the program will have its page there is nothing in the beginning -/
theorem page_free (img : Nat → Nat) : ∀ a : Word, a.toNat / 4096 = Solo.Hosted.dat / 4096 → (first img).rd a = false := fun a e => by
  show (Solo.imageAt img a.toNat .read).isSome = false
  unfold Solo.imageAt; rw [if_neg (by rw [e]; exact fun h => absurd h.2.1 (by decide))]; rfl
/-- **After at most as many calls as it still has characters to write, and two, it asks for a character**, on every run -/
theorem text_due {img : Nat → Nat} (h : TtyIn img) {es s} (g : Steps (first img) es s) : Due Asking ((cook (ints (read es))).2.length - (written es).length + 2) s := by
  rcases h with h | h
  · exact ttyHosts.due (Solo.Hosted.first_placed ttyHosts.len h) (page_free img) (most := fun r => (cook (ints r)).2.length) (fun {A z} b => by
      obtain ⟨t, w, to, ev, S⟩ := been ttyFits (edits_any checked) b
      have := (spec to ev S).1.length_le
      rwa [ints, List.length_map] at this) g
  · exact Opt.ttyHosts.due (Solo.Hosted.first_placed Opt.ttyHosts.len h) (page_free img) (most := fun r => (cook (ints r)).2.length) (fun {A z} b => by
      obtain ⟨t, w, to, ev, S⟩ := been Opt.ttyFits (edits_any Opt.checked) b
      have := (spec to ev S).1.length_le
      rwa [ints, List.length_map] at this) g
section
variable {cf : Config.CompilerConfig} {T : List Linked.Place} {l : List Nat} {hi N : Nat} {p : X86.Asm.program} (F : Fits cf T l hi N p) (E : ∀ {sh}, AnyReturn.Fine sh → ∀ {beh}, program_behaves (AnyReturn.Any.semantics cf io need sh N p) beh → Edits beh)
include F E
/-- where `con_get` can be called, everything has been written: it might get a character now -/
theorem all_out {A z} (b : Been T hi N p A (z, W Solo.Hosted.getA)) : ints (puts A) = (cook (ints (gots A))).2 := by
  obtain ⟨z', K⟩ := returns z (W 0)
  obtain ⟨t, w, to, ev, S⟩ := been F E ((F.hosts (no_end F E)).got b (c := 0) (by decide) K)
  generalize eA : A ++ [Ask.got 0] = A' at to
  cases to with
  | nil => simp at eA
  | put x to => exact absurd (List.append_inj' eA rfl).2 (by simp)
  | got to lt =>
    obtain ⟨rfl, e⟩ := List.append_inj' eA rfl
    obtain ⟨w1, w2, rfl, a, b⟩ := split ev
    obtain rfl := get_ev lt b
    have S1 : MIR.Tty.Safe w1 := fun u h => S u (h.trans (List.prefix_append _ _))
    rw [(spec to a S1).2, ← (told to a).1]
    exact (S _ List.prefix_rfl).2 w1 _ rfl
end
/-- **When it goes to sleep, everything has been written**; `text_edits` says it for the moments at which it asks -/
theorem text_dozes {img : Nat → Nat} (h : TtyIn img) {es s} (g : Steps (first img) es s) (d : Dozing s) : ints (written es) = (cook (ints (read es))).2 := by
  rcases h with h | h
  · obtain ⟨A, z, r, w, b⟩ := ttyHosts.dozes (Solo.Hosted.first_placed ttyHosts.len h) g d
    rw [r, w]; exact all_out ttyFits (edits_any checked) b
  · obtain ⟨A, z, r, w, b⟩ := Opt.ttyHosts.dozes (Solo.Hosted.first_placed Opt.ttyHosts.len h) g d
    rw [r, w]; exact all_out Opt.ttyFits (edits_any Opt.checked) b
/-- it asks for one page -/
theorem text_modest {img : Nat → Nat} (h : TtyIn img) : Modest (first img) := by
  rcases h with h | h
  · exact ttyHosts.modest (Solo.Hosted.first_placed ttyHosts.len h) (page_free img)
  · exact Opt.ttyHosts.modest (Solo.Hosted.first_placed Opt.ttyHosts.len h) (page_free img)
end Guest.Tty

/-! ## Part 2. For every program -/
namespace KernelRuns
/-- **In `t'` the program has got to a view with `P`, or it sleeps**, nothing has come in, and the kernel halts: `s` is its view then, or the one with which it has asked to sleep; and exactly what it has written and read until then, `es`, has gone over the wire since `t0` -/
def Met (img : Nat → Nat) (u : ULay) (y : PLay) (t0 : TFull) (q : Nat) (P : Solo.View → Prop) (t' : TFull) : Prop := ∃ es s, Steps (first img) es s ∧ t'.x.p.port.wire = t0.x.p.port.wire ++ es.filterMap onWire ∧ (Here u q t' ∧ view t' = s ∧ P s ∨ Halted y t'.x.p ∧ Dozing s)
/-- **What a program needs on the machine of `Solo.lean`, it needs on the kernel**, for the first program, from the state `t0` on: `t` is the first moment at which it runs, on any path.  If its image is safe there, and it asks for a page only while it has none (`Modest`), then from every later moment `t1` on every run on which it does what its instructions say:
    * `runs`: there is an endless run on which the devices do their part;
    * `turns`: on every endless run on which the port does, the program runs again before `user` has been entered twice, or it sleeps and the kernel halts;
    * `always`: on every endless run on which devices interrupt it at most `D` times in a row before its next instruction (`Steady`), it gets to a state with `P`, before `user` has been entered more than `M (D + 1) + 1` times, if on the small machine it does so in at most `M` steps from everywhere; or before that it goes to sleep;
    * `within`: the same if `M` is only known for its view in `t1`, where it runs;
    * `calls`: if devices interrupt it at most `K` times between two calls (`Slow`), then only the number `c` of these calls matters -/
structure Timed [End] (img : Nat → Nat) (u : ULay) (y : PLay) (t0 : TFull) (q n : Nat) (t : TFull) : Prop where
  runs : ∀ {n1 t1}, Obeys u q t n1 t1 → n + n1 < 2 ^ 64 → ∃ r w, r 0 = t1 ∧ Run u q (n + n1) r w ∧ Slow 0 w ∧ Kindly y (procs r)
  turns : ∀ {n1 t1}, Obeys u q t n1 t1 → n + n1 + 1 < 2 ^ 64 → ∀ {r w}, r 0 = t1 → Run u q (n + n1) r w → Kindly y (procs r) → ∃ j, ent u (procs r) j ≤ 1 ∧ Met img u y t0 q (fun _ => True) (r j)
  always : ∀ {n1 t1} {P : Solo.View → Prop} {M D : Nat}, Obeys u q t n1 t1 → (∀ {es s}, Steps (first img) es s → Soon P M s) → n + n1 + M * (D + 1) + 3 < 2 ^ 64 → ∀ {r w}, r 0 = t1 → Run u q (n + n1) r w → Steady D w → Kindly y (procs r) → ∃ j, ent u (procs r) j ≤ M * (D + 1) + 1 ∧ Met img u y t0 q P (r j)
  within : ∀ {n1 t1} {P : Solo.View → Prop} {M D : Nat}, Obeys u q t n1 t1 → Here u q t1 → Soon P M (view t1) → n + n1 + M * (D + 1) + 2 < 2 ^ 64 → ∀ {r w}, r 0 = t1 → Run u q (n + n1) r w → Steady D w → Kindly y (procs r) → ∃ j, ent u (procs r) j ≤ M * (D + 1) ∧ Met img u y t0 q P (r j)
  calls : ∀ {n1 t1} {P : Solo.View → Prop} {K c : Nat}, Obeys u q t n1 t1 → Here u q t1 → Due P c (view t1) → n + n1 + c * (K + 1) + 2 * K + 2 < 2 ^ 64 → ∀ {r w}, r 0 = t1 → Run u q (n + n1) r w → Slow K w → Kindly y (procs r) → ∃ j, ent u (procs r) j ≤ K + c * (K + 1) ∧ Met img u y t0 q P (r j)
  /-- whenever it runs, its view is one of the small machine -/
  known : ∀ {n1 t1}, Obeys u q t n1 t1 → n + n1 < 2 ^ 64 → Here u q t1 → ∃ es, Steps (first img) es (view t1) ∧ t1.x.p.port.wire = t0.x.p.port.wire ++ es.filterMap onWire
/-- ... for the first program, whichever number it has -/
def InTime [End] (img : Nat → Nat) (u : ULay) (y : PLay) (t0 : TFull) : Prop := ∀ {n k t}, Passes u Quiet t0 n k t → n < 2 ^ 64 → t.x.p.prog.isSome → ∃ q, Who u t.x.p q ∧ (Safe (first img) → Modest (first img) → Timed img u y t0 q n t)
section
variable {cf : Config.CompilerConfig} {N : Nat} {img : Nat → Nat} {p : X86.Asm.program} {X : X86.PMem} {u : ULay} {y : PLay} {t0 : TFull}
theorem Begun.timed [End] (Bg : Begun cf N img p X u y t0) : InTime img u y t0 := fun {n k t} P big h => by
  obtain ⟨q, w, z, lk, o, wi⟩ := Bg.first_view P big h
  have R : RunsT u t0 n t := by have := P.runs .nil; rwa [Nat.zero_add] at this
  refine ⟨q, w, fun S Mo => ?_⟩
  have Lo : Lone img u t0 q n t := ⟨R, ⟨h, w⟩, z, o, lk, ⟨by rw [lk]; exact fun _ => id, fun _ => Bg.first_count P big h w⟩, S, Mo⟩
  have met : ∀ {n1 r w j} {P : Solo.View → Prop}, Obeys u q t n1 (r 0) → Run u q (n + n1) r w → n + n1 + ent u (procs r) j < 2 ^ 64 → Here u q (r j) ∧ P (view (r j)) ∨ Sleeps img y t.x.p.port.wire (r j) → Met img u y t0 q P (r j) := fun {n1 r w j P} O Rn lt h => by
    rcases h with ⟨H, p⟩ | ⟨z, es, s, St, d, e⟩
    · obtain ⟨_, _, _, _, _, es, St, e⟩ := Bg.known Lo (Rn.obeys O lt) (by omega) H
      exact ⟨es, _, St, by rw [e, wi], .inl ⟨H, rfl, p⟩⟩
    · exact ⟨es, s, St, by rw [e, wi], .inr ⟨z, d⟩⟩
  have z0 : ∀ {r}, ent u (procs r) 0 = 0 := rfl
  refine ⟨fun {n1 t1} O lt => ?_, fun {n1 t1} O lt {r w} e Rn Ki => ?_, fun {n1 t1 P M D} O So lt {r w} e Rn It Ki => ?_, fun {n1 t1 P M D} O H So lt {r w} e Rn It Ki => ?_, fun {n1 t1 P K c} O H Du lt {r w} e Rn Sl Ki => ?_, fun {n1 t1} O lt H => ?_⟩
  · obtain ⟨r, w, e, Rn, nd, rd⟩ := Bg.runs_on Lo O lt
    refine ⟨r, w, e, Rn, fun a x _ => ?_, fun i _ => ?_⟩
    · have := devs_add (w := w) (a := a) 0 x fun m _ _ => nd m
      rw [Nat.zero_add] at this
      exact Nat.le_of_eq this
    · obtain ⟨j, l, a, _⟩ := rd i; exact ⟨j, l, a⟩
  · subst e
    obtain ⟨j, _, le, h⟩ := Bg.resumes Lo O Rn Ki (i := 0) (by rw [z0]; omega)
    have le : ent u (procs r) j ≤ 1 := by rw [z0] at le; omega
    exact ⟨j, le, met O Rn (by omega) (h.imp (⟨·, trivial⟩) id)⟩
  · subst e
    obtain ⟨j, le, h⟩ := Bg.in_time Lo O Rn Ki It So lt
    exact ⟨j, le, met O Rn (by omega) h⟩
  · subst e
    obtain ⟨j, _, le, h⟩ := Bg.in_time_ Lo O Rn Ki It So H rfl (by rw [z0]; omega)
    have le : ent u (procs r) j ≤ M * (D + 1) := by rw [z0] at le; omega
    exact ⟨j, le, met O Rn (by omega) h⟩
  · subst e
    obtain ⟨j, le, h⟩ := Bg.in_calls Lo O Rn Ki Sl H Du lt
    exact ⟨j, le, met O Rn (by omega) h⟩
  · obtain ⟨_, _, _, _, _, es, St, e⟩ := Bg.known Lo O lt H
    exact ⟨es, St, by rw [e, wi]⟩
end

/-! ## Part 3. The two programs -/
/-- **The program waits for input**: it runs, and is about to ask for a character; or it sleeps, nothing has come in, and the kernel halts -/
def Awaits (u : ULay) (y : PLay) (q : Nat) (t : TFull) : Prop := Here u q t ∧ Asking (view t) ∨ Halted y t.x.p
/-- **What is typed comes back in time**: from every moment `t1` on every run on which the program does what its instructions say, there are endless runs on which the devices do their part; and if on such a run devices interrupt it at most `D` times in a row before its next instruction,
    there is a moment, before `user` has been entered more than `6 D + 7` times, at which the program waits for input, and exactly what has come in until then has gone out -/
def EchoesInTime [End] (u : ULay) (y : PLay) (t0 : TFull) : Prop := ∀ {n k t}, Passes u Quiet t0 n k t → n < 2 ^ 64 → t.x.p.prog.isSome → ∃ q, Who u t.x.p q ∧ ∀ {n1 t1}, Obeys u q t n1 t1 → n + n1 < 2 ^ 64 →
  (∃ r w, r 0 = t1 ∧ Run u q (n + n1) r w ∧ Steady 0 w ∧ Kindly y (procs r)) ∧
  ∀ D, n + n1 + 6 * D + 9 < 2 ^ 64 → ∀ r w, r 0 = t1 → Run u q (n + n1) r w → Steady D w → Kindly y (procs r) → ∃ j v, ent u (procs r) j ≤ 6 * D + 7 ∧ Awaits u y q (r j) ∧ (r j).x.p.port.wire = t0.x.p.port.wire ++ v ∧ written v = read v
/-- the program waits for input, and what has gone out since `t0` is exactly what the specification says about what has come in -/
def Answered (u : ULay) (y : PLay) (q : Nat) (t0 t : TFull) : Prop := Awaits u y q t ∧ ∃ v, t.x.p.port.wire = t0.x.p.port.wire ++ v ∧ ints (written v) = (cook (ints (read v))).2
/-- **Lines are edited in time**: from every moment `t1` on every run on which the program does what its instructions say, there are endless runs on which the devices do their part; on every endless run on which the port does, the program runs again before `user` has been entered twice, or everything is answered;
    and if it runs in `t1`:
    * there is a number `M` of steps after which it has asked for a character on the machine of `Solo.lean`, whatever happens there; and for each such number, on every endless run on which the port does its part and devices interrupt the program at most `D` times in a row before its next instruction, there is a moment, before `user` has been entered more than `M (D + 1)` times, at which everything is answered;
    * and if devices interrupt it at most `K` times between two calls of the kernel, the number is known: `v` is what has gone over the wire until `t1`, and `c` the number of characters that are still to be written, and two -/
def EditsInTime [End] (u : ULay) (y : PLay) (t0 : TFull) : Prop := ∀ {n k t}, Passes u Quiet t0 n k t → n < 2 ^ 64 → t.x.p.prog.isSome → ∃ q, Who u t.x.p q ∧ ∀ {n1 t1}, Obeys u q t n1 t1 → n + n1 + 1 < 2 ^ 64 →
  (∃ r w, r 0 = t1 ∧ Run u q (n + n1) r w ∧ Slow 0 w ∧ Kindly y (procs r)) ∧
  (∀ r w, r 0 = t1 → Run u q (n + n1) r w → Kindly y (procs r) → ∃ j, ent u (procs r) j ≤ 1 ∧ (Here u q (r j) ∨ Answered u y q t0 (r j))) ∧
  (Here u q t1 → (∃ M, Soon Asking M (view t1)) ∧
    (∀ M D, Soon Asking M (view t1) → n + n1 + M * (D + 1) + 2 < 2 ^ 64 → ∀ r w, r 0 = t1 → Run u q (n + n1) r w → Steady D w → Kindly y (procs r) → ∃ j, ent u (procs r) j ≤ M * (D + 1) ∧ Answered u y q t0 (r j)) ∧
    ∀ v c K, t1.x.p.port.wire = t0.x.p.port.wire ++ v → c = (cook (ints (read v))).2.length - (written v).length + 2 → n + n1 + c * (K + 1) + 2 * K + 2 < 2 ^ 64 →
      ∀ r w, r 0 = t1 → Run u q (n + n1) r w → Slow K w → Kindly y (procs r) → ∃ j, ent u (procs r) j ≤ K + c * (K + 1) ∧ Answered u y q t0 (r j))
section
variable {img : Nat → Nat} {u : ULay} {y : PLay} {t0 : TFull}
theorem InTime.echoes [End] (A : InTime img u y t0) (h : Solo.Parrot.In img) : EchoesInTime u y t0 := fun {n k t} Q big pr => by
  obtain ⟨C, ip⟩ := Solo.Parrot.first_code h
  obtain ⟨q, w, g⟩ := A Q big pr
  have T := g (Solo.Parrot.safe C ip) (Solo.Parrot.modest C ip)
  refine ⟨q, w, fun {n1 t1} O lt => ⟨?_, fun D lt' r w e Rn It Ki => ?_⟩⟩
  · obtain ⟨r, w, a, b, c, d⟩ := T.runs O lt; exact ⟨r, w, a, b, c.steady, d⟩
  · obtain ⟨j, le, es, s, St, e, h⟩ := T.always O (P := Asking) (M := 6) (fun g => Solo.Parrot.soon C ip g) (by omega) e Rn It Ki
    refine ⟨j, _, by omega, h.imp (fun ⟨H, ev, a⟩ => ⟨H, ev ▸ a⟩) And.left, e, (Solo.Parrot.asked C ip St (h.imp (fun h => h.2.2) And.right)).symm⟩
theorem InTime.edits [End] (A : InTime img u y t0) (hT : TtyIn img) : EditsInTime u y t0 := fun {n k t} Q big pr => by
  obtain ⟨q, w, g⟩ := A Q big pr
  have T := g (Guest.Tty.text_safe hT) (Guest.Tty.text_modest hT)
  refine ⟨q, w, fun {n1 t1} O lt => ?_⟩
  have an : ∀ {t' : TFull} {P : Solo.View → Prop}, Met img u y t0 q P t' → (∀ s, P s → Asking s) → Answered u y q t0 t' := fun {t' P} ⟨es, s, Sy, e, h⟩ i =>
    ⟨h.imp (fun ⟨H, ev, a⟩ => ⟨H, ev ▸ i _ a⟩) And.left, _, e, by
      rw [same_wire hT Sy, Solo.Hosted.read_wire]
      rcases h with ⟨_, _, a⟩ | ⟨_, d⟩
      · exact (Guest.Tty.text_edits hT Sy).2 (i _ a).1 (i _ a).2
      · exact Guest.Tty.text_dozes hT Sy d⟩
  refine ⟨T.runs O (by omega), fun r w e Rn Ki => ?_, fun H => ?_⟩
  · obtain ⟨j, le, es, s, Sy, e', h⟩ := T.turns O lt e Rn Ki
    refine ⟨j, le, ?_⟩
    rcases h with ⟨H, _⟩ | h
    · exact .inl H
    · exact .inr (an (P := Asking) ⟨es, s, Sy, e', .inr h⟩ fun _ => id)
  obtain ⟨es, Sx, e0⟩ := T.known O (by omega) H
  refine ⟨(Guest.Tty.text_due hT Sx).soon, fun M D So lt' r w e Rn It Ki => ?_, fun v c K ev ec lt' r w e Rn Sl Ki => ?_⟩
  · obtain ⟨j, le, m⟩ := T.within O H So lt' e Rn It Ki
    exact ⟨j, le, an m fun _ => id⟩
  · obtain rfl : v = es.filterMap onWire := List.append_cancel_left (ev.symm.trans e0)
    have Du := Guest.Tty.text_due hT Sx
    rw [← Solo.Hosted.read_wire, show (written es).length = (written (es.filterMap onWire)).length by rw [same_wire hT Sx], ← ec] at Du
    obtain ⟨j, le, m⟩ := T.calls O H Du lt' e Rn Sl Ki
    exact ⟨j, le, an m fun _ => id⟩
variable {s : Early.State}
/-- **A program gets on, on the kernel in the finished file**, from the first instruction that the loader starts, on a processor that remembers translations, on every run on which the devices do their part -/
theorem kernel_in_time (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (H : AtEntry spots front book frontBytes bootBytes text img s) : ∃ s', Early.run 15 s = some s' ∧ s'.long ∧
    TLeads (fun t0 => @InTime spots.stop img (spots.u spots_fine) (spots.y spots_fine) t0 ∧ t0.x.p.port.wire = s.x.p.port.wire) ⟨s'.x, since s 15⟩ := by
  obtain ⟨s', r, l, _, I, p, m⟩ := H.front_ front_fine book_fine front_is
  refine ⟨s', r, l, ?_⟩
  rw [← p]
  exact (begun hi I ⟨15, s', Nat.le_refl _, r, rfl⟩ (since_tab H.tab)).imp fun _ q => ⟨@Begun.timed _ _ _ _ _ _ _ _ spots.stop q.1, q.2⟩
/-- ... and compiled with CompCert's optimizations -/
theorem Opt.kernel_in_time (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (H : AtEntry Opt.spots Opt.front Opt.book Opt.frontBytes Opt.bootBytes Opt.text img s) : ∃ s', Early.run 15 s = some s' ∧ s'.long ∧
    TLeads (fun t0 => @InTime Opt.spots.stop img (Opt.spots.u Opt.spots_fine) (Opt.spots.y Opt.spots_fine) t0 ∧ t0.x.p.port.wire = s.x.p.port.wire) ⟨s'.x, since s 15⟩ := by
  obtain ⟨s', r, l, _, I, p, m⟩ := H.front_ Opt.front_fine Opt.book_fine Opt.front_is
  refine ⟨s', r, l, ?_⟩
  rw [← p]
  exact (Opt.begun hi I ⟨15, s', Nat.le_refl _, r, rfl⟩ (since_tab H.tab)).imp fun _ q => ⟨@Begun.timed _ _ _ _ _ _ _ _ Opt.spots.stop q.1, q.2⟩
/-- **What is typed comes back**, with the 34 bytes of `Parrot.lean` in the image -/
theorem kernel_parrot_in_time (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (P : Solo.Parrot.In img) (H : AtEntry spots front book frontBytes bootBytes text img s) : ∃ s', Early.run 15 s = some s' ∧ s'.long ∧
    TLeads (fun t0 => @EchoesInTime spots.stop (spots.u spots_fine) (spots.y spots_fine) t0 ∧ t0.x.p.port.wire = s.x.p.port.wire) ⟨s'.x, since s 15⟩ := by
  obtain ⟨s', r, l, h⟩ := kernel_in_time hi H
  exact ⟨s', r, l, h.imp fun _ q => ⟨@InTime.echoes _ _ _ _ spots.stop q.1 P, q.2⟩⟩
theorem Opt.kernel_parrot_in_time (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (P : Solo.Parrot.In img) (H : AtEntry Opt.spots Opt.front Opt.book Opt.frontBytes Opt.bootBytes Opt.text img s) : ∃ s', Early.run 15 s = some s' ∧ s'.long ∧
    TLeads (fun t0 => @EchoesInTime Opt.spots.stop (Opt.spots.u Opt.spots_fine) (Opt.spots.y Opt.spots_fine) t0 ∧ t0.x.p.port.wire = s.x.p.port.wire) ⟨s'.x, since s 15⟩ := by
  obtain ⟨s', r, l, h⟩ := Opt.kernel_in_time hi H
  exact ⟨s', r, l, h.imp fun _ q => ⟨@InTime.echoes _ _ _ _ Opt.spots.stop q.1 P, q.2⟩⟩
/-- **The line editor in Rust answers in time**, on the kernel in the finished file, from the first instruction that the loader starts, on every run on which the devices do their part, down to the characters on the wire of the serial port -/
theorem kernel_tty_in_time (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (P : TtyIn img) (H : AtEntry spots front book frontBytes bootBytes text img s) : ∃ s', Early.run 15 s = some s' ∧ s'.long ∧
    TLeads (fun t0 => @EditsInTime spots.stop (spots.u spots_fine) (spots.y spots_fine) t0 ∧ t0.x.p.port.wire = s.x.p.port.wire) ⟨s'.x, since s 15⟩ := by
  obtain ⟨s', r, l, h⟩ := kernel_in_time hi H
  exact ⟨s', r, l, h.imp fun _ q => ⟨@InTime.edits _ _ _ _ spots.stop q.1 P, q.2⟩⟩
theorem Opt.kernel_tty_in_time (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (P : TtyIn img) (H : AtEntry Opt.spots Opt.front Opt.book Opt.frontBytes Opt.bootBytes Opt.text img s) : ∃ s', Early.run 15 s = some s' ∧ s'.long ∧
    TLeads (fun t0 => @EditsInTime Opt.spots.stop (Opt.spots.u Opt.spots_fine) (Opt.spots.y Opt.spots_fine) t0 ∧ t0.x.p.port.wire = s.x.p.port.wire) ⟨s'.x, since s 15⟩ := by
  obtain ⟨s', r, l, h⟩ := Opt.kernel_in_time hi H
  exact ⟨s', r, l, h.imp fun _ q => ⟨@InTime.edits _ _ _ _ Opt.spots.stop q.1 P, q.2⟩⟩
end
end KernelRuns
#print axioms KernelRuns.kernel_in_time
#print axioms KernelRuns.Opt.kernel_in_time
#print axioms KernelRuns.kernel_parrot_in_time
#print axioms KernelRuns.Opt.kernel_parrot_in_time
#print axioms KernelRuns.kernel_tty_in_time
#print axioms KernelRuns.Opt.kernel_tty_in_time
