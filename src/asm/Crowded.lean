-- SPDX-License-Identifier: LicenseRef-INRIA-CompCert
/-
  There are endless runs on which a process among others has all that `Among.lean` asks of the devices, and somebody types any text meanwhile.

  Each step is chosen, as in `Typist.lean`: when the kernel runs, it makes its next step, whatever the port does on its own before; when the process `q` runs, it does what its instructions say; and each other program is interrupted by the timer before it does anything, whatever it is.

  This file depends on code under INRIA's non-commercial license (see ../README.md).
-/
import Among
import Typist
open Evaluate MIR.Cl MIR.Cl.KernelMain MIR.Calls.Paging MIR.Calls.Paging.Process
open CompCert4Lean CompCert4Lean.Common
open Machine PlainCalls
open Trap.Entry (Event legal)
open Trap.Entry.UserCode (ULay entry)
open Trap.Entry.Port (PLay onWire Uart Own)
open OneCpu (Proc entries W Turns typed fill left)
open TlbBytes (TFull TStep now root)
open Solo (Leads look tables Did Within Safe)
set_option maxRecDepth 100000
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace KernelRuns
section
variable {cf : Config.CompilerConfig} {N : Nat} {img : Nat → Nat} {p : X86.Asm.program} {X : X86.PMem} {u : ULay} {y : PLay} {t0 t t1 t2 z : TFull} {n n1 n2 k q : Nat}
variable [End]
/-- **The timer and the serial port can interrupt a program at any moment** (`v`: 32 or 36), and the port does what one wants just before -/
theorem Begun.strikes_ {v : Nat} (hv : v = 32 ∨ v = 36) (Bg : Begun cf N img p X u y t0) (R : RunsT u t0 n t) (big : n < 2 ^ 64) (h : t.x.p.prog.isSome) {d : Uart} (o : Trap.Entry.Port.Own t.x.p.port d) : ∃ t1, Interrupted u t (.irq v) t1 ∧ t1.x.p.port = d := by
  obtain ⟨Ck, hi, B, Rm, F, Fi, s, H, n0⟩ := Bg
  obtain ⟨R', s⟩ := tlb_runs Ck hi B Rm F Fi s H n0 R (by omega)
  have Mi := (R'.inv Ck hi B (by omega)).mid (by omega)
  have V := Mi.free B.tab
  have s1 : Kept _ _ _ (other t d).x := ⟨s.1.same, ⟨s.1.regs.gdt, s.1.regs.tss, s.1.regs.pic1, s.1.regs.pic2⟩⟩
  have V1 : OneCpu.Free (other t d).x.p := V
  have S := Fi.set s1 V1
  have I := Mi.usual h
  obtain ⟨f, ef⟩ := Option.isSome_iff_exists.1 h
  have c : (other t d).x.comes (.irq v) := ⟨by omega, .inr (.inr (.inl (by
    rw [s1.regs.pic1]
    rcases hv with rfl | rfl
    · exact ⟨0, by decide, rfl, .inl (by decide)⟩
    · exact ⟨4, by decide, rfl, .inl (by decide)⟩)))⟩
  have ok : (Event.irq v).ok := ⟨by omega, by omega, by omega⟩
  have g : StartUp.Step t.x _ := .mk (d := d) o (.event (x := t.x.uart d) (f := f) (e := .irq v) (cs := 0) (ss := 0) (err := 0) ef c)
  have q : (t.x.uart d).enter f (.irq v) 0 0 0 = some (OneCpu.Proc.deliver u { t.x.p with port := d } f (.irq v) 0 0 0) := StartUp.enter_is S I V1 ok
  rw [q] at g
  exact ⟨_, ⟨.step g, f, d, 0, 0, 0, ef, o, ok, rfl⟩, rfl⟩
/-- the timer -/
theorem Begun.timer_ (Bg : Begun cf N img p X u y t0) (R : RunsT u t0 n t) (big : n < 2 ^ 64) (h : t.x.p.prog.isSome) {d : Uart} (o : Trap.Entry.Port.Own t.x.p.port d) : ∃ t1, Interrupted u t (.irq 32) t1 ∧ t1.x.p.port = d := Bg.strikes_ (.inl rfl) R big h o
/-- **From every moment there is a step of the run on which the port does what one wants**; no device interrupts `q`, and another program that runs is interrupted at once -/
theorem Begun.beats (Bg : Begun cf N img p X u y t0) (Me : Member u t0 q n t) (O : Obeys u q t n1 t1) (big : n + n1 < 2 ^ 64) {d : Uart} (ow : Trap.Entry.Port.Own t1.x.p.port d) :
    ∃ z k, Move u q t1 z k ∧ k ≠ .device ∧ Leaves y d t1.x.p z.x.p ∧ (t1.x.p.prog.isSome → ¬ Who u t1.x.p q → z.x.p.prog = none) := by
  have R0 := O.runs Bg Me.run big
  -- the kernel isn't at its end, since `q` is there
  have ne : ¬ Ended t1.x.p := by
    cases Bg.state Me.run Me.here.1 Me.here.2 Me.shut Me.safe O big with
    | runs a b => exact prog_open a
    | @waits _ v1 y1 z1 e n1' n2 k s R1 I w1 cl low us Q en St h' c d so =>
      have sp : Spares u y1.x.p e q := .inr ⟨low, us.imp id fun ⟨a, b⟩ => ⟨a, by rcases b with b | b | b | b <;> rw [b] <;> decide⟩⟩
      exact Bg.open_ R1 I ⟨w1.1, w1.2.1⟩ sp (Bg.elsewhere_ R1 I ⟨w1.1, w1.2.1⟩ sp Q (by omega)) (by omega)
  cases pn : t1.x.p.prog with
  | none =>
    obtain ⟨z, g, l⟩ := Bg.port_steps R0 big pn ne ow
    exact ⟨z, .other, .other ne g (fun h => by rw [pn] at h; cases h), nofun, l, nofun⟩
  | some f0 =>
    have pr : t1.x.p.prog.isSome := by rw [pn]; rfl
    by_cases wh : Who u t1.x.p q
    rotate_left
    · obtain ⟨z, I, e⟩ := Bg.timer_ R0 big pr ow
      exact ⟨z, .other, .other ne I.1 fun _ => wh, nofun, .inl e, fun _ _ => I.none⟩
    have h : Here u q t1 := ⟨pr, wh⟩
    obtain ⟨R, z, l, on_, es, _, St, _⟩ := Bg.known_ Me O big h
    have S := Me.safe _ _ St
    obtain ⟨F, _⟩ := Bg.fit R big h.1
    have C := (Bg.works _ t1 R big).2.2.2.2
    have L : Leads t1 (tables t1.x.p) := fun va a => ⟨fun _ => now t1.x.p, fun _ => C.now_, (X86.userO_const _ _ _ _).symm⟩
    rcases S.2 with ⟨oo, nx, e, ex⟩ | ⟨cs, low, nr⟩
    · obtain ⟨⟨st, ip⟩, ex⟩ := Option.isSome_iff_exists.1 (ex ⟨false, false, false, false⟩)
      obtain ⟨t', W, D, pe⟩ := Solo.does_ F h.1 (fun t1 W => (Bg.within R big W).2) ex
      obtain ⟨f, m, d', ed, lf, ff, _⟩ := D.rest
      have ef : t'.x.p.prog = some f := by rw [ed]
      obtain ⟨t2, g, e2⟩ := steps_with ef lf t'.x.p.ip (d := d) (by rw [pe]; exact ow)
      have W2 : Within t1 t2 := W.snoc g (by rw [e2]; exact W.prog) (by rw [e2])
      have D2 : Did (tables t1.x.p) t1.x.p st ip t2.x.p := by
        refine ⟨⟨f, m, d, by rw [e2, ed], lf, ff, ow⟩, fun va pa a => ?_, fun x a => ?_⟩
        · rw [e2]; exact D.own va pa a
        · rw [e2]; exact D.other x a
      exact ⟨t2, .op, .op h.1 h.2 L e ex W2 D2, nofun, .inl (by rw [e2]), fun _ n => absurd wh n⟩
    · obtain ⟨f, ef⟩ := Option.isSome_iff_exists.1 h.1
      have leg : legal f.toNat = true := by
        obtain ⟨⟨m1, l, o, s0, c, _, _, _, Hs, _, M, _, _⟩, _, _⟩ := Bg.later means_quiet R .nil (by omega) ef ef
        obtain ⟨_, m, Fn, _⟩ := OneCpu.user_known Hs M.user
        rw [M.fl]; exact Fn.leg M.user
      obtain ⟨y1, g, e1⟩ := steps_with ef leg (t1.x.p.ip + 2) ow
      have R1 := runsT_prog R h.1 g
      have h1 : y1.x.p.prog.isSome := by rw [e1]; exact h.1
      obtain ⟨z1, I, pe⟩ := Bg.interrupts_ (e := .int 128) R1 big h1 (show 128 < 256 by decide) (show 128 < 256 by decide)
      exact ⟨z1, .call, .call h.1 h.2 L cs g ow e1 I, nofun, .inl (by rw [pe, e1]), fun _ n => absurd wh n⟩
end
section
variable {cf : Config.CompilerConfig} {N : Nat} {img : Nat → Nat} {p : X86.Asm.program} {X : X86.PMem} {u : ULay} {y : PLay} {t0 t t1 t2 z : TFull} {n n1 n2 k q : Nat}
/-- the same state, but the kernel runs, and the port is another one: that is where a run stops that has lasted too long -/
def stopped (t : TFull) (d : Uart) : TFull := ⟨{ t.x with p := { t.x.p with port := d, prog := none } }, t.old⟩
/-- another program than `q` is interrupted at once, if it runs -/
def Cuts (u : ULay) (q : Nat) (a z : TFull) : Prop := a.x.p.prog.isSome → ¬ Who u a.x.p q → z.x.p.prog = none
/-- what is asked of one step: it is as `Mv` says, the port is `d` just before, no device interrupts a program that does what its instructions say, and `Ex` holds, which is `Cuts` in this file -/
def Beats (y : PLay) (Ex : TFull → TFull → Prop) (Mv : TFull → TFull → What → Prop) (a : TFull) (d : Uart) (z : TFull) (k : What) : Prop := Mv a z k ∧ k ≠ .device ∧ Leaves y d a.x.p z.x.p ∧ Ex a z
open Classical in
/-- one step of the run: the state, and what is still to be typed -/
noncomputable def beat (y : PLay) (Ex : TFull → TFull → Prop) (Mv : TFull → TFull → What → Prop) (s : TFull × List (Fin 256)) : What × TFull × List (Fin 256) :=
  let d := fill s.2 s.1.x.p.port
  let z : TFull × What := if h : ∃ z : TFull × What, Beats y Ex Mv s.1 d z.1 z.2 then h.choose else (stopped s.1 d, .other)
  (z.2, z.1, left s.2 s.1.x.p.port)
variable {Ex : TFull → TFull → Prop} {Mv : TFull → TFull → What → Prop}
theorem beat_ok (Es : ∀ a d, Ex a (stopped a d)) (s : TFull × List (Fin 256)) : (beat y Ex Mv s).1 ≠ .device ∧ Leaves y (fill s.2 s.1.x.p.port) s.1.x.p (beat y Ex Mv s).2.1.x.p ∧ Ex s.1 (beat y Ex Mv s).2.1 := by
  unfold beat; dsimp only; split
  · rename_i h; exact h.choose_spec.2
  · exact ⟨nofun, .inl rfl, Es _ _⟩
theorem beat_move {s : TFull × List (Fin 256)} (h : ∃ z k, Beats y Ex Mv s.1 (fill s.2 s.1.x.p.port) z k) : Mv s.1 (beat y Ex Mv s).2.1 (beat y Ex Mv s).1 := by
  obtain ⟨z, k, h⟩ := h
  have h : ∃ z : TFull × What, Beats y Ex Mv s.1 (fill s.2 s.1.x.p.port) z.1 z.2 := ⟨(z, k), h⟩
  unfold beat; dsimp only; rw [dif_pos h]; exact h.choose_spec.1
noncomputable def beating (y : PLay) (Ex : TFull → TFull → Prop) (Mv : TFull → TFull → What → Prop) (s : TFull × List (Fin 256)) : Nat → TFull × List (Fin 256)
  | 0 => s
  | i + 1 => (beat y Ex Mv (beating y Ex Mv s i)).2
/-- **What a typist does on a run**: `l i` is what is still to be typed at the moment `i`; in each step the next character comes in if there is room for it, and the last one that was to be sent has gone out.  Then the port sends what it is given, nobody types over a character, and exactly `l 0` is typed -/
theorem tape {r : Nat → TFull} {l : Nat → List (Fin 256)} (L : ∀ i, Leaves y (fill (l i) (procs r i).port) (procs r i) (procs r (i + 1))) (ls : ∀ i, l (i + 1) = left (l i) (procs r i).port) : Kindly y (procs r) ∧ Unhurried (procs r) ∧ Types ((l 0).map Fin.val) (procs r) := by
  have tl : ∀ i, typed (r i).x.p.port ++ (l i).map Fin.val = typed (r 0).x.p.port ++ (l 0).map Fin.val := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [show typed (r (i + 1)).x.p.port = _ from (L i).turns.typed, ls, ← ih]
      exact OneCpu.typed_fill
  refine ⟨fun i ⟨_, fr, q', lq, ip⟩ => ?_, fun i c h => ?_, fun i => ?_, fun i h => ?_⟩
  · -- the last character has gone out before the next step but one
    have ready : ∀ {j}, (procs r (j + 1)).port.free = true ∨ (procs r j).ip ≠ W (y.loc 7) ∧ ∀ q, q < 8 → (procs r j).ip = W (y.loc q) → (procs r (j + 1)).ip = W (y.loc 7) := fun {j} => by
      rcases L j with h | ⟨_, _, h⟩ | ⟨h, _⟩
      · exact .inl (by rw [h]; rfl)
      · exact .inl (by rw [h]; rfl)
      · exact .inr h
    rcases ready (j := i) with h | ⟨_, h⟩
    · exact ⟨i + 1, Nat.le_succ _, h⟩
    · rcases ready (j := i + 1) with h' | ⟨h', _⟩
      · exact ⟨i + 2, by omega, h'⟩
      · exact absurd (h q' lq ip) h'
  · have fg := OneCpu.fill_got (x := l i) h
    rcases L i with e | ⟨c', e', e⟩ | ⟨_, _, e⟩
    · exact .inl (by rw [e]; exact fg)
    · rw [fg] at e'; cases e'; exact .inr (by rw [e]; rfl)
    · exact .inl (by rw [e]; exact fg)
  · exact ⟨_, tl i⟩
  · cases e : (l i) with
    | nil => have := tl i; rw [e] at this; exact .inl ((List.append_nil _).symm.trans this)
    | cons c xs =>
      right
      have a : typed (procs r (i + 1)).port = typed (fill (l i) (procs r i).port) := (L i).turns.typed
      have b := congrArg List.length (OneCpu.typed_fill (x := l i) (d := (procs r i).port))
      have f : OneCpu.left (l i) (procs r i).port = xs := by unfold OneCpu.left; rw [h, e]; rfl
      rw [a]
      rw [f, e] at b
      simp only [List.length_append, List.length_map, List.length_cons] at b
      rw [e]; omega
/-- **Steps that can always be chosen give a run**: `Ok n a` is known of the state `a` after `n` entries of `user`, and from every such state there is a step with all that `Beats` asks -/
theorem chosen_run (Es : ∀ a d, Ex a (stopped a d)) (Ok : Nat → TFull → Prop) (st : ∀ {n a} {d : Uart}, Ok n a → n < 2 ^ 64 → Trap.Entry.Port.Own a.x.p.port d → ∃ z k, Beats y Ex Mv a d z k) (kp : ∀ {n a z k}, Ok n a → n < 2 ^ 64 → Mv a z k → Ok (n + entries u a.x.p) z) {t1 : TFull} (O : Ok n t1) (x : List (Fin 256)) :
    ∃ (r : Nat → TFull) (w : Nat → What), r 0 = t1 ∧ (∀ i, n + ent u (procs r) i < 2 ^ 64 → Mv (r i) (r (i + 1)) (w i)) ∧ (∀ i, w i ≠ .device) ∧ Kindly y (procs r) ∧ (∀ i, Ex (r i) (r (i + 1))) ∧ Unhurried (procs r) ∧ Types (x.map Fin.val) (procs r) := by
  let g := beating y Ex Mv (t1, x)
  let r : Nat → TFull := fun i => (g i).1
  let w : Nat → What := fun i => (beat y Ex Mv (g i)).1
  have L : ∀ i, Leaves y (fill (g i).2 (procs r i).port) (procs r i) (procs r (i + 1)) := fun i => (beat_ok Es (g i)).2.1
  have mv : ∀ i, n + ent u (procs r) i < 2 ^ 64 → Ok (n + ent u (procs r) i) (r i) → Mv (r i) (r (i + 1)) (w i) := fun i big O => beat_move (s := g i) (st O big OneCpu.fill_own)
  have go : ∀ i, n + ent u (procs r) i < 2 ^ 64 → Ok (n + ent u (procs r) i) (r i) := by
    intro i
    induction i with
    | zero => exact fun _ => O
    | succ i ih =>
      intro big
      have e : ent u (procs r) (i + 1) = ent u (procs r) i + entries u (r i).x.p := rfl
      have := kp (ih (by omega)) (by omega) (mv i (by omega) (ih (by omega)))
      rwa [Nat.add_assoc] at this
  obtain ⟨a, b, c⟩ := tape (r := r) (l := fun i => (g i).2) L (fun _ => rfl)
  exact ⟨r, w, rfl, fun i big => mv i big (go i big), fun i => (beat_ok Es (g i)).1, a, fun i => (beat_ok Es (g i)).2.2, b, c⟩
/-- then no program but `q` keeps the processor -/
theorem cuts_tick {r : Nat → TFull} (h : ∀ i, Cuts u q (r i) (r (i + 1))) : Ticks u q r := fun i a b => ⟨i + 1, Nat.le_succ _, h i a b⟩
variable [End]
/-- **From every moment on there is an endless run on which the devices do all that is asked**: `q` does what its instructions say, no device interrupts it, each other program is interrupted at once, the port has always sent the last character; and any text is typed meanwhile, each character as soon as there is room for it -/
theorem Begun.lives_on (Bg : Begun cf N img p X u y t0) (Me : Member u t0 q n t) (O : Obeys u q t n1 t1) (x : List (Fin 256)) :
    ∃ r w, r 0 = t1 ∧ Run u q (n + n1) r w ∧ (∀ i, w i ≠ .device) ∧ Kindly y (procs r) ∧ Ticks u q r ∧ Unhurried (procs r) ∧ Types (x.map Fin.val) (procs r) := by
  obtain ⟨r, w, a, b, c, d, e, f⟩ := chosen_run (Ex := Cuts u q) (Mv := Move u q) (fun _ _ _ _ => rfl) (fun m a => ∃ n1, m = n + n1 ∧ Obeys u q t n1 a) (fun ⟨n1, e, O⟩ big ow => by subst e; exact Bg.beats Me O big ow) (fun ⟨n1, e, O⟩ _ M => ⟨n1 + entries u _, by subst e; exact Nat.add_assoc _ _ _, O.move M⟩) ⟨n1, rfl, O⟩ x
  exact ⟨r, w, a, b, c, d, cuts_tick e, f⟩
/-- **... whatever the programs are**: there is such a run from every state that the machine gets to, `q` being any number -/
theorem Begun.lives_any (Bg : Begun cf N img p X u y t0) (R : RunsT u t0 n t1) (x : List (Fin 256)) : ∃ r, r 0 = t1 ∧ Others u q n r ∧ Kindly y (procs r) ∧ Ticks u q r ∧ Unhurried (procs r) ∧ Types (x.map Fin.val) (procs r) := by
  obtain ⟨r, w, a, b, _, c, d, f⟩ := chosen_run (u := u) (y := y) (Ex := Cuts u q) (Mv := fun a z _ => ¬ Ended a.x.p ∧ TStep a (some z) ∨ Ended a.x.p ∧ Ended z.x.p) (fun _ _ _ _ => rfl) (fun m a => RunsT u t0 m a ∨ Ended a.x.p) (fun {m a d} O big ow => by
      by_cases E : Ended a.x.p
      · exact ⟨stopped a d, .other, .inr ⟨E, rfl, E.2⟩, nofun, .inl rfl, fun _ _ => rfl⟩
      have R := O.resolve_right E
      cases pn : a.x.p.prog with
      | none =>
        obtain ⟨z, g, l⟩ := Bg.port_steps R big pn E ow
        exact ⟨z, .other, .inl ⟨E, g⟩, nofun, l, fun h => by rw [pn] at h; cases h⟩
      | some f =>
        obtain ⟨z, I, e⟩ := Bg.timer_ R big (by rw [pn]; rfl) ow
        exact ⟨z, .other, .inl ⟨E, I.1⟩, nofun, .inl e, fun _ _ => I.none⟩)
    (fun O _ M => M.elim (fun ⟨E, g⟩ => .inl ((O.resolve_right E).snoc E g)) fun h => .inr h.2) (.inl R) x
  exact ⟨r, a, fun i big E _ => ((b i big).resolve_right fun h => E h.1).2, c, cuts_tick d, f⟩
end
end KernelRuns
#print axioms KernelRuns.Begun.lives_on
#print axioms KernelRuns.Begun.lives_any
