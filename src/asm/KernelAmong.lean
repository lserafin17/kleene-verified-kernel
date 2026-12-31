-- SPDX-License-Identifier: LicenseRef-INRIA-CompCert
/-
  No program can keep another one from getting on, on the kernel in the finished file.

  `kernel_unstarved`: from the first instruction that the loader starts, on every path, with old translations, compiled without or with optimizations, on every endless run on which the timer ends every other program's turn some time and the serial port sends what it is given (`Unstarved`):
    * every program that is interrupted, or calls the kernel but not for its end or for sleep, runs again after at most 16 entries of `user`, whatever it is and whatever the others are and do; and when something is typed while a program runs, so does everybody, awake or asleep;
    * a program that is known, among others that aren't, does what it would do alone: `M` of its steps on the machine of `Solo.lean` take at most `16 M (D + 1)` entries, and `c` of its calls `16 (K + c (K + 1))`, if it doesn't ask to sleep before.
  `kernel_tty_among`: the same for the line editor in Rust, started by any program as a new process: from its first moment on, whoever else is there, it gets to its next question, and has then written exactly what its specification says about what it has read.
  `Opt...`: the same with CompCert's optimizations.

  This file depends on code under INRIA's non-commercial license (see ../README.md).
-/
import Crowded
import KernelInTime
import Many
open Evaluate MIR.Cl MIR.Cl.KernelMain MIR.Calls.Paging MIR.Calls.Paging.Process
open CompCert4Lean CompCert4Lean.Common
open Machine PlainCalls
open StartUp (Full)
open TlbBytes (TFull TLeads now)
open Trap.Entry (Event)
open Trap.Entry.UserCode (ULay)
open Trap.Entry.Port (onWire PLay)
open Solo (Safe Steps look tables Soon Due Asking Dozing Modest)
open Solo.Parrot (read written)
open MIR.Tty (cook)
open Guest.Tty (ints TtyIn)
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option autoImplicit false
set_option linter.deprecated false

/-! ## Part 1. The line editor, wherever it begins -/
namespace Guest.Tty
open Solo.Hosted (Placed Hosts dat)
/-- **A program begins with the line editor**, compiled without or with CompCert's optimizations: its bytes are at 0x400000, where the program is, it can write nowhere, and it has nothing at 0x410000, where it will ask for a page -/
def TtyAt (s0 : Solo.View) : Prop := (Placed text s0 ∨ Placed Opt.text s0) ∧ ∀ a : Word, a.toNat / 4096 = dat / 4096 → s0.rd a = false
section
variable {s0 s : Solo.View} {es : List Trap.Io}
theorem at_safe (h : TtyAt s0) : Safe s0 := h.1.elim ttyHosts.safe Opt.ttyHosts.safe
theorem at_modest (h : TtyAt s0) : Modest s0 := h.1.elim (fun P => ttyHosts.modest P h.2) fun P => Opt.ttyHosts.modest P h.2
theorem at_edits (h : TtyAt s0) (g : Steps s0 es s) : ints (written es) <+: (cook (ints (read es))).2 ∧ (s.calls → s.st.g 0 = 8 → ints (written es) = (cook (ints (read es))).2) :=
  h.1.elim (fun P => edits_of ttyFits (edits_any checked) P g) fun P => edits_of Opt.ttyFits (edits_any Opt.checked) P g
theorem at_dozes (h : TtyAt s0) (g : Steps s0 es s) (d : Dozing s) : ints (written es) = (cook (ints (read es))).2 := by
  rcases h.1 with P | P
  · obtain ⟨A, z, r, w, b⟩ := ttyHosts.dozes P g d
    rw [r, w]; exact all_out ttyFits (edits_any checked) b
  · obtain ⟨A, z, r, w, b⟩ := Opt.ttyHosts.dozes P g d
    rw [r, w]; exact all_out Opt.ttyFits (edits_any Opt.checked) b
theorem at_due (h : TtyAt s0) (g : Steps s0 es s) : Due Asking ((cook (ints (read es))).2.length - (written es).length + 2) s := by
  rcases h.1 with P | P
  · exact ttyHosts.due P h.2 (most := fun r => (cook (ints r)).2.length) (fun {A z} b => by
      obtain ⟨t, w, to, ev, S⟩ := been ttyFits (edits_any checked) b
      have := (spec to ev S).1.length_le
      rwa [ints, List.length_map] at this) g
  · exact Opt.ttyHosts.due P h.2 (most := fun r => (cook (ints r)).2.length) (fun {A z} b => by
      obtain ⟨t, w, to, ev, S⟩ := been Opt.ttyFits (edits_any Opt.checked) b
      have := (spec to ev S).1.length_le
      rwa [ints, List.length_map] at this) g
/-- **A new process begins with it** if its parent has the bytes at the beginning of the page that it gives, and lets it begin at 0x400000 -/
theorem at_newborn {l : List Nat} {pg : Nat} (e : l = text ∨ l = Opt.text) (h : ∀ j x, l[j]? = some x → (s.st.mem (OneCpu.W (pg * 4096 + j))).toNat = x) : TtyAt (Many.newborn s 4194304 pg) := by
  have len : l.length ≤ 4096 := by rcases e with rfl | rfl <;> decide +kernel
  have P : Placed l (Many.newborn s 4194304 pg) := ⟨fun j x hj => by
    have lt := (List.getElem?_eq_some_iff.1 hj).1
    have e1 : (OneCpu.W (Solo.Parrot.base + j)).toNat = 4194304 + j := OneCpu.W_nat (show 4194304 + j < 2 ^ 64 by omega)
    have pg1 : (OneCpu.W (Solo.Parrot.base + j)).toNat / 4096 = 4194304 / 4096 := by rw [e1]; omega
    refine ⟨decide_eq_true pg1, ?_⟩
    show (if (OneCpu.W (Solo.Parrot.base + j)).toNat / 4096 = 4194304 / 4096 then s.st.mem (OneCpu.W (pg * 4096 + (OneCpu.W (Solo.Parrot.base + j)).toNat % 4096)) else 0).toNat = x
    rw [if_pos pg1, e1, show (4194304 + j) % 4096 = j by omega]; exact h j x hj, rfl, fun _ => rfl⟩
  exact ⟨(by rcases e with rfl | rfl <;> first | exact .inl P | exact .inr P), fun a ha => decide_eq_false (by rw [ha]; decide)⟩
end
end Guest.Tty

/-! ## Part 2. For all programs -/
namespace KernelRuns
/-- **On every endless run everybody gets on**, from the state `t0` on.  `r` is the run, `r 0` its first state, `n` or `n + n1` the number of entries of `user` until then; `Kindly` and `Ticks` are assumed of the devices, and nothing of any other program -/
structure Unstarved [End] (u : ULay) (y : PLay) (t0 : TFull) : Prop where
  /-- **A program that is interrupted runs again**, whatever it is: a device has interrupted it, or it has called the kernel, but not for its end or for sleep -/
  back : ∀ {n t e q} {r : Nat → TFull}, RunsT u t0 n t → Interrupted u t e (r 0) → Who u t.x.p q → t.x.p.ip.toNat < 2 ^ 47 → GoesOn t e → n + 17 < 2 ^ 64 → Others u q n r → Kindly y (procs r) → Ticks u q r →
    ∃ j, ent u (procs r) j ≤ 16 ∧ Here u q (r j) ∧ ∀ m, m < j → ¬ Here u q (r m)
  /-- **When the serial port interrupts a program, everybody runs soon**, also whoever sleeps -/
  typed : ∀ {n t q} {r : Nat → TFull}, RunsT u t0 n t → Interrupted u t (.irq 36) (r 0) → Present u t.x.p q → t.x.p.ip.toNat < 2 ^ 47 ∨ t.x.p.cr3 ≠ topOf u t.x.p q → n + 17 < 2 ^ 64 → Others u q n r → Kindly y (procs r) → Ticks u q r →
    ∃ j, ent u (procs r) j ≤ 16 ∧ Here u q (r j) ∧ ∀ m, m < j → ¬ Here u q (r m)
  /-- **A known program among others gets on**, in a bounded number of turns: `M` steps of `Solo.lean`, if devices interrupt it at most `D` times in a row before its next instruction -/
  steps : ∀ {n t q n1} {r : Nat → TFull} {w : Nat → What} {P : Solo.View → Prop} {M D : Nat}, Member u t0 q n t → Obeys u q t n1 (r 0) → Here u q (r 0) → Soon P M (view (r 0)) → n + n1 + M * ((D + 1) * 16) + 17 < 2 ^ 64 → Run u q (n + n1) r w → Steady D w → Kindly y (procs r) → Ticks u q r →
    ∃ j, ent u (procs r) j ≤ M * ((D + 1) * 16) ∧ Here u q (r j) ∧ (P (view (r j)) ∨ Dozing (view (r j)))
  /-- ... `c` calls of the kernel, if devices interrupt it at most `K` times between two calls -/
  calls : ∀ {n t q n1} {r : Nat → TFull} {w : Nat → What} {P : Solo.View → Prop} {c K : Nat}, Member u t0 q n t → Obeys u q t n1 (r 0) → Here u q (r 0) → Due P c (view (r 0)) → n + n1 + K * 16 + c * ((K + 1) * 16) + 17 < 2 ^ 64 → Run u q (n + n1) r w → Slow K w → Kindly y (procs r) → Ticks u q r →
    ∃ j, ent u (procs r) j ≤ K * 16 + c * ((K + 1) * 16) ∧ Here u q (r j) ∧ (P (view (r j)) ∨ Dozing (view (r j)))
  /-- **There are such runs**, from every moment on, whoever is there and whatever is typed -/
  runs : ∀ {n t q n1 t1}, Member u t0 q n t → Obeys u q t n1 t1 → ∀ x : List (Fin 256), ∃ r w, r 0 = t1 ∧ Run u q (n + n1) r w ∧ Slow 0 w ∧ Kindly y (procs r) ∧ Ticks u q r ∧ Types (x.map Fin.val) (procs r)
  /-- ... whatever the programs are, `q` too -/
  runs_any : ∀ {n t1 q}, RunsT u t0 n t1 → ∀ x : List (Fin 256), ∃ r, r 0 = t1 ∧ Others u q n r ∧ Kindly y (procs r) ∧ Ticks u q r ∧ Types (x.map Fin.val) (procs r)
  /-- whenever it runs, its view is one of the small machine, and what it has written and read there has gone over the wire, in this order, among what others have written and read -/
  known : ∀ {n t q n1 t1}, Member u t0 q n t → Obeys u q t n1 t1 → n + n1 < 2 ^ 64 → Here u q t1 → ∃ es v, Steps (view t) es (view t1) ∧ t1.x.p.port.wire = t.x.p.port.wire ++ v ∧ (es.filterMap onWire).Sublist v
  /-- **What a new process begins with**: some program has started it, with service 0 in `t`, in `ta` a program runs, neither the parent nor the child has run before that, and the answer is its number; and in `t'` it runs for the first time.  No window of it is open, it has at most 5 frames, and its view is what `Many.lean` says -/
  born : ∀ {t ta q q' n n' k' t'}, Asked u t0 t ta q 0 (fun x => x = q ∨ x = q') → regOf u ta.x.p q 0 = q' → q' < 16 → (t.x.p.st.g 4).toNat < 2 ^ 47 → RunsT u t0 n ta → Passes u (Idle u (· = q')) ta n' k' t' → n + n' < 2 ^ 64 → Here u q' t' →
    RunsT u t0 (n + n') t' ∧ winLen u t'.x.p q' = 0 ∧ count u t'.x.p q' ≤ 5 ∧ view t' = Many.newborn (view t) (t.x.p.st.g 5).toNat ((t.x.p.st.g 4).toNat / 4096)
section
variable {cf : Config.CompilerConfig} {N : Nat} {img : Nat → Nat} {p : X86.Asm.program} {X : X86.PMem} {u : ULay} {y : PLay} {t0 t ta t' : TFull} {n n' k' q q' : Nat}
theorem Begun.born_ [End] (Bg : Begun cf N img p X u y t0) (A : Asked u t0 t ta q 0 (fun x => x = q ∨ x = q')) (ans : regOf u ta.x.p q 0 = q') (hq : q' < 16) (h4 : (t.x.p.st.g 4).toNat < 2 ^ 47) (R : RunsT u t0 n ta) (P : Passes u (Idle u (· = q')) ta n' k' t') (big : n + n' < 2 ^ 64) (h : Here u q' t') :
    RunsT u t0 (n + n') t' ∧ winLen u t'.x.p q' = 0 ∧ count u t'.x.p q' ≤ 5 ∧ view t' = Many.newborn (view t) (t.x.p.st.g 5).toNat ((t.x.p.st.g 4).toNat / 4096) := by
  have S := Bg.serves
  obtain ⟨_, b, g, z, v, rd, d⟩ := S.begins A ans hq
  obtain ⟨m, m1, m', Sh, Rc, r, low, nr, st, Sh', Aw⟩ := Bg.asked A (by decide)
  obtain ⟨n1, _, _, _, R1, I1, _, _, ha, _⟩ := A
  have l1 := (Trap.trap_keeps Rc r.1 (.inr (Trap.goes_on low (by omega))) st).1
  rw [(Sh'.stays (Rc.next st) l1 (Aw q (.inl rfl))).2.1 0 (by decide)] at ans
  subst ans
  obtain ⟨nl, l', _, _, _, rd', _⟩ := Trap.call_starts Rc r low st nr hq
  have r5 : m.r 5 = (t.x.p.st.g 5).toNat := (Sh.reg 5).symm
  have r4 : m.r 4 = (t.x.p.st.g 4).toNat := (Sh.reg 4).symm
  have few := (Trap.launch_works Rc r low st nr).2 (by
      obtain ⟨S, K, I, _⟩ := Rc.inv
      obtain ⟨S', K1, n, I', _, _, _, A, _⟩ := I.served r low (by omega) st
      rw [nr] at A; exact (A.new hq).2.2) (by rw [r4]; exact h4) (by rw [rd' _ rfl]; nofun) ⟨_, hq, nl⟩
  have ca := (Sh'.stays (Rc.next st) l' (Aw _ (.inr rfl))).2.2.2.2.1
  obtain ⟨_, c1, _, c3, c4, _, c6⟩ := S.rests R P big ha h.1 b
  have R2 := P.runs R
  obtain ⟨x, _, un, rg, _⟩ := S.own R2 big h.1
  obtain rfl := un _ h.2
  refine ⟨R2, ?_, by rw [c4, ca]; exact few.2, ?_⟩
  · rcases c3 with c3 | c3
    · rw [c3]; exact z
    · exact c3
  obtain ⟨m2, Sh2, Rc2, _, _⟩ := Bg.shows R2 big h.1
  have rn := (Sh2.runs _).1 h.2
  rw [show view t' = _ from Sh2.look (Bg.fit R2 big h.1).1 rn, show view t = _ from Sh.look (Bg.fit R1 (by omega) I1.prog).1 r]
  symm
  refine Many.view_newborn (v := v) (by omega) (fun a ha => (Sh.sees_ r.1 _ _).symm.trans (rd a ha)) (fun i hi => ?_) fun va a => ?_
  · rw [← Sh2.cpu hi, ← rg i hi, c1 i hi]; exact g i hi
  · rw [show found m2 _ va a = _ from (Sh2.sees_ rn.1 va a).symm, c6 va a (by unfold Beside; rw [show kword u ta.x.p (131108 + _) = 0 from z]; exact Trap.outside_closed _ _)]
    exact d va a
theorem Begun.unstarved [End] (Bg : Begun cf N img p X u y t0) : Unstarved u y t0 := by
  have z0 : ∀ {r}, ent u (procs r) 0 = 0 := rfl
  refine ⟨fun R I w low ev big Os Ki Tk => ?_, fun R I pr low big Os Ki Tk => ?_, fun Me O H So big Rn Sd Ki Tk => ?_, fun Me O H Du big Rn Sl Ki Tk => ?_, fun Me O x => ?_, fun R x => ?_, fun Me O big H => ?_, fun A ans hq h4 R P big h => Bg.born_ A ans hq h4 R P big h⟩
  · obtain ⟨j, d, _, _, e, l, _, h, no⟩ := Bg.back R I w low ev (by rw [z0]; rfl) Os Ki Tk big
    exact ⟨j, by rw [z0] at e; omega, h, fun m lt => no m (Nat.zero_le _) lt⟩
  · obtain ⟨j, d, _, _, e, l, _, h, no⟩ := Bg.back_typed R I pr low (by rw [z0]; rfl) Os Ki Tk big
    exact ⟨j, by rw [z0] at e; omega, h, fun m lt => no m (Nat.zero_le _) lt⟩
  · obtain ⟨j, _, l, h⟩ := (Bg.rounds Me O Rn Ki Tk).in_time Sd So H rfl (by rw [z0]; omega)
    exact ⟨j, by rw [z0] at l; omega, h⟩
  · obtain ⟨j, _, l, h⟩ := (Bg.rounds Me O Rn Ki Tk).in_calls Sl H Du (by rw [z0]; omega)
    exact ⟨j, by rw [z0] at l; omega, h⟩
  · obtain ⟨r, w, e, Rn, nd, Ki, Tk, _, Ty⟩ := Bg.lives_on Me O x
    refine ⟨r, w, e, Rn, fun a x _ => ?_, Ki, Tk, Ty⟩
    have := devs_add (w := w) (a := a) 0 x fun m _ _ => nd m
    rw [Nat.zero_add] at this
    exact Nat.le_of_eq this
  · obtain ⟨r, a, b, c, d, _, e⟩ := Bg.lives_any R x; exact ⟨r, a, b, c, d, e⟩
  · obtain ⟨_, _, _, _, es, v, St, we, sb⟩ := Bg.known_ Me O big H
    exact ⟨es, v, St, we, sb⟩

/-! ## Part 3. The line editor as a new process -/
/-- **The line editor gets on among any others**: it runs in `t`, where it begins (`TtyAt`), with no window open and 8 frames at most, and in `t1`, later on a run on which it does what its instructions say.  Until then it has read and written `es`, which has gone over the wire among what others have written and read, and has written the beginning of what its specification says.
    And on every endless run from there on which the devices do their part, and interrupt it at most `K` times between two calls, there is a moment, before `user` has been entered more than `16 (K + c (K + 1))` times, at which it asks for a character or asks to sleep, since there was none,
    and has written **exactly what the specification says about what it has read**.  `c` is the number of characters that it still has to write in `t1`, and two.  There are such runs -/
def TtyAmong [End] (u : ULay) (y : PLay) (n q : Nat) (t : TFull) : Prop := ∀ {n1 t1}, Obeys u q t n1 t1 → n + n1 < 2 ^ 64 → Here u q t1 → ∃ es v, Steps (view t) es (view t1) ∧ t1.x.p.port.wire = t.x.p.port.wire ++ v ∧ (es.filterMap onWire).Sublist v ∧ ints (written es) <+: (cook (ints (read es))).2 ∧
  (∀ c K, c = (cook (ints (read es))).2.length - (written es).length + 2 → n + n1 + K * 16 + c * ((K + 1) * 16) + 17 < 2 ^ 64 → ∀ r w, r 0 = t1 → Run u q (n + n1) r w → Slow K w → Kindly y (procs r) → Ticks u q r →
    ∃ j es' v', ent u (procs r) j ≤ K * 16 + c * ((K + 1) * 16) ∧ Here u q (r j) ∧ (Asking (view (r j)) ∨ Dozing (view (r j))) ∧ Steps (view t) es' (view (r j)) ∧ (r j).x.p.port.wire = t.x.p.port.wire ++ v' ∧ (es'.filterMap onWire).Sublist v' ∧ ints (written es') = (cook (ints (read es'))).2) ∧
  ∀ x : List (Fin 256), ∃ r w, r 0 = t1 ∧ Run u q (n + n1) r w ∧ Slow 0 w ∧ Kindly y (procs r) ∧ Ticks u q r ∧ Types (x.map Fin.val) (procs r)
/-- ... wherever it begins, and in particular when any program starts it: the parent asks for a new process at 0x400000 (service 0), with a copy of a page that begins with the bytes of the line editor, and gets its number; then the child is at its beginning when it runs for the first time -/
def TtyBorn [End] (u : ULay) (y : PLay) (t0 : TFull) : Prop :=
  (∀ {n t q}, RunsT u t0 n t → Here u q t → winLen u t.x.p q = 0 → count u t.x.p q ≤ 8 → Guest.Tty.TtyAt (view t) → TtyAmong u y n q t) ∧
  ∀ {t ta q q' n n' k' t'} {l : List Nat}, Asked u t0 t ta q 0 (fun x => x = q ∨ x = q') → regOf u ta.x.p q 0 = q' → q' < 16 → (t.x.p.st.g 5).toNat = 4194304 → (t.x.p.st.g 4).toNat < 2 ^ 47 → l = Guest.Tty.text ∨ l = Guest.Tty.Opt.text →
    (∀ j x, l[j]? = some x → ((view t).st.mem (OneCpu.W ((t.x.p.st.g 4).toNat / 4096 * 4096 + j))).toNat = x) → RunsT u t0 n ta → Passes u (Idle u (· = q')) ta n' k' t' → n + n' < 2 ^ 64 → Here u q' t' →
    Guest.Tty.TtyAt (view t') ∧ TtyAmong u y (n + n') q' t'
theorem Unstarved.tty [End] (A : Unstarved u y t0) : TtyBorn u y t0 := by
  have key : ∀ {n t q}, RunsT u t0 n t → Here u q t → winLen u t.x.p q = 0 → count u t.x.p q ≤ 8 → Guest.Tty.TtyAt (view t) → TtyAmong u y n q t := fun {n t q} R H z few T n1 t1 O big H1 => by
    have Me : Member u t0 q n t := ⟨R, H, z, Guest.Tty.at_safe T, Guest.Tty.at_modest T, few⟩
    obtain ⟨es, v, St, we, sb⟩ := A.known Me O big H1
    refine ⟨es, v, St, we, sb, (Guest.Tty.at_edits T St).1, fun c K ec big' r w e Rn Sl Ki Tk => ?_, A.runs Me O⟩
    subst e
    have Du := Guest.Tty.at_due T St
    rw [← ec] at Du
    obtain ⟨j, le, Hj, h⟩ := A.calls Me O H1 Du big' Rn Sl Ki Tk
    obtain ⟨es', v', St', we', sb'⟩ := A.known Me (Rn.obeys O (i := j) (by omega)) (by omega) Hj
    exact ⟨j, es', v', le, Hj, h, St', we', sb', h.elim (fun a => (Guest.Tty.at_edits T St').2 a.1 a.2) fun d => Guest.Tty.at_dozes T St' d⟩
  refine ⟨key, fun {t ta q q' n n' k' t' l} As ans hq h5 h4 el hl R P big H => ?_⟩
  obtain ⟨R', z, few, vw⟩ := A.born As ans hq h4 R P big H
  have T : Guest.Tty.TtyAt (view t') := by rw [vw, h5]; exact Guest.Tty.at_newborn el hl
  exact ⟨T, key R' H z (by omega) T⟩
variable {s : Early.State}
/-- **No program can keep another one from getting on**, on the kernel in the finished file, from the first instruction that the loader starts, on a processor that remembers translations -/
theorem kernel_unstarved (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (H : AtEntry spots front book frontBytes bootBytes text img s) : ∃ s', Early.run 15 s = some s' ∧ s'.long ∧
    TLeads (fun t0 => @Unstarved spots.stop (spots.u spots_fine) (spots.y spots_fine) t0) ⟨s'.x, since s 15⟩ := by
  obtain ⟨s', r, l, _, I, p, m⟩ := H.front_ front_fine book_fine front_is
  exact ⟨s', r, l, (begun hi I ⟨15, s', Nat.le_refl _, r, rfl⟩ (since_tab H.tab)).imp fun _ q => @Begun.unstarved _ _ _ _ _ _ _ _ spots.stop q.1⟩
/-- ... and compiled with CompCert's optimizations -/
theorem Opt.kernel_unstarved (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (H : AtEntry Opt.spots Opt.front Opt.book Opt.frontBytes Opt.bootBytes Opt.text img s) : ∃ s', Early.run 15 s = some s' ∧ s'.long ∧
    TLeads (fun t0 => @Unstarved Opt.spots.stop (Opt.spots.u Opt.spots_fine) (Opt.spots.y Opt.spots_fine) t0) ⟨s'.x, since s 15⟩ := by
  obtain ⟨s', r, l, _, I, p, m⟩ := H.front_ Opt.front_fine Opt.book_fine Opt.front_is
  exact ⟨s', r, l, (Opt.begun hi I ⟨15, s', Nat.le_refl _, r, rfl⟩ (since_tab H.tab)).imp fun _ q => @Begun.unstarved _ _ _ _ _ _ _ _ Opt.spots.stop q.1⟩
/-- **The line editor in Rust, started by any program, among any others, gets on**, on the kernel in the finished file -/
theorem kernel_tty_among (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (H : AtEntry spots front book frontBytes bootBytes text img s) : ∃ s', Early.run 15 s = some s' ∧ s'.long ∧
    TLeads (fun t0 => @TtyBorn spots.stop (spots.u spots_fine) (spots.y spots_fine) t0) ⟨s'.x, since s 15⟩ := by
  obtain ⟨s', r, l, h⟩ := kernel_unstarved hi H
  exact ⟨s', r, l, h.imp fun _ q => @Unstarved.tty _ _ _ spots.stop q⟩
theorem Opt.kernel_tty_among (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (H : AtEntry Opt.spots Opt.front Opt.book Opt.frontBytes Opt.bootBytes Opt.text img s) : ∃ s', Early.run 15 s = some s' ∧ s'.long ∧
    TLeads (fun t0 => @TtyBorn Opt.spots.stop (Opt.spots.u Opt.spots_fine) (Opt.spots.y Opt.spots_fine) t0) ⟨s'.x, since s 15⟩ := by
  obtain ⟨s', r, l, h⟩ := Opt.kernel_unstarved hi H
  exact ⟨s', r, l, h.imp fun _ q => @Unstarved.tty _ _ _ Opt.spots.stop q⟩
end
end KernelRuns
#print axioms KernelRuns.kernel_unstarved
#print axioms KernelRuns.Opt.kernel_unstarved
#print axioms KernelRuns.kernel_tty_among
#print axioms KernelRuns.Opt.kernel_tty_among
