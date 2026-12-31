-- SPDX-License-Identifier: LicenseRef-INRIA-CompCert
/-
  For every text there is an endless run on which somebody types it.

  The theorems of `Heard.lean` are about runs on which the devices do their part, and nobody types over a character that hasn't been fetched.  Here such a run is made, from every moment on every run on which the program does what its instructions say, and for every text (`Begun.types_on`): each character comes in as soon as there is room for it in the port, nothing else comes in, the port has always sent the last character, and no device interrupts the program.
  Where `Endless.lean` puts paths together that are known to exist, here each step is chosen: whatever the port does on its own before it, there is a step (`Begun.port_steps`).

  This file depends on code under INRIA's non-commercial license (see ../README.md).
-/
import Endless
import Heard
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
/-- **What a step does to the port**, if it was `d` just before; and it writes a character only with the instruction 6 of `putc`, behind which is the return -/
def Leaves (y : PLay) (d : Uart) (b b' : Proc) : Prop := b'.port = d ∨ (∃ c, d.got = some c ∧ b'.port = { d with got := none, wire := d.wire ++ [.inp c] }) ∨
  (b.ip ≠ W (y.loc 7) ∧ ∀ q, q < 8 → b.ip = W (y.loc q) → b'.ip = W (y.loc 7)) ∧ ∃ c, b'.port = { d with free := false, wire := d.wire ++ [.out c] }
theorem Leaves.turns {y : PLay} {d : Uart} {b b' : Proc} (h : Leaves y d b b') : Turns d b'.port := h.imp id fun h => h.imp id And.right
/-- the program that runs goes on at another address, and meanwhile the port does what one wants -/
theorem steps_with {t : TFull} {f : Word} {d : Uart} (ef : t.x.p.prog = some f) (leg : legal f.toNat = true) (ip : Word) (o : Trap.Entry.Port.Own t.x.p.port d) : ∃ t1, TStep t (some t1) ∧ t1.x.p = { t.x.p with ip := ip, port := d } := by
  obtain ⟨⟨⟨st, df, cr3, ip0, prog, port, idtr⟩, gdt, tss, pic1, pic2⟩, old⟩ := t
  cases ef
  exact ⟨_, .step (.mk (d := d) o (.comp (x := ⟨⟨st, df, cr3, ip0, some f, d, idtr⟩, gdt, tss, pic1, pic2⟩) (g := st.g) (ip := ip) (f' := f) rfl leg)), rfl⟩
section
variable {cf : Config.CompilerConfig} {N : Nat} {img : Nat → Nat} {p : X86.Asm.program} {X : X86.PMem} {u : ULay} {y : PLay} {t0 t t1 t2 z : TFull} {n n1 n2 k q : Nat}
variable [End]
/-- **Whatever the port does on its own, the kernel has a next step** -/
theorem Begun.port_steps (Bg : Begun cf N img p X u y t0) (R : RunsT u t0 n t) (big : n < 2 ^ 64) (pn : t.x.p.prog = none) (ne : ¬ Ended t.x.p) {d : Uart} (o : Trap.Entry.Port.Own t.x.p.port d) : ∃ z, TStep t (some z) ∧ Leaves y d t.x.p z.x.p := by
  obtain @⟨code, top, rd, wr, sb, sym, ent0, C, cc, gate, mm, adr0, K0, A, mb, Ck, hi, B, Rm, F, Fi, s, H, n0⟩ := Bg
  obtain ⟨R', s⟩ := tlb_runs Ck hi B Rm F Fi s H n0 R (by omega)
  have V := ((R'.inv Ck hi B (by omega)).mid (by omega)).free B.tab
  rcases (R'.inv Ck hi B (by omega)).all Ck hi B (by split <;> omega) with E | ⟨nn, ⟨b, @⟨d2, _, ow, a⟩⟩, _⟩
  · exact absurd E ne
  have nf : ¬ OneCpu.Act u code { t.x.p with port := d } none := fun a => nn (.mk o a)
  obtain ⟨b1, a1⟩ := OneCpu.act_port (s := { t.x.p with port := d }) (d := d2) pn a nf
  have s1 : Kept A K0 mb (other t d).x := ⟨s.1.same, ⟨s.1.regs.gdt, s.1.regs.tss, s.1.regs.pic1, s.1.regs.pic2⟩⟩
  have V1 : OneCpu.Free (other t d).x.p := V
  have eq : code (other t d).x.p.ip = Decode.fetch (other t d).x.p (other t d).x.p.ip := by
    cases c : code t.x.p.ip with
    | none => exact absurd (.lost pn c) nf
    | some r => exact c.trans (F _ V1 s1.same _ r c).symm
  obtain ⟨b', St, a'⟩ := StartUp.step_port (x := (other t d).x) (Fi.set s1 V1) pn eq nf a1
  refine ⟨_, tstep_other (t := t) o (.step St), ?_⟩
  rcases OneCpu.act_turns a' with h | h | ⟨⟨n, co, ei⟩, h⟩
  · exact .inl h
  · exact .inr (.inl h)
  · refine .inr (.inr ⟨⟨fun e => ?_, fun q lq e => ?_⟩, h⟩)
    · have c7 := B.io.1 7 .ret rfl
      rw [← e] at c7
      cases c7.symm.trans co
    · have co : code t.x.p.ip = some (.outb, n) := co
      rw [e] at co
      have ei : b'.ip = n := ei
      show b'.ip = _
      rw [ei]
      match q, lq with
      | 0, _ => cases (B.io.1 0 _ rfl).symm.trans co
      | 1, _ => cases (B.io.1 1 _ rfl).symm.trans co
      | 2, _ => cases (B.io.1 2 _ rfl).symm.trans co
      | 3, _ => cases (B.io.1 3 _ rfl).symm.trans co
      | 4, _ => cases (B.io.1 4 _ rfl).symm.trans co
      | 5, _ => cases (B.io.1 5 _ rfl).symm.trans co
      | 6, _ => exact (congrArg Prod.snd (Option.some.inj ((B.io.1 6 _ rfl).symm.trans co))).symm
      | 7, _ => cases (B.io.1 7 _ rfl).symm.trans co
/-- **From every moment there is a step of the run on which the typist does what one wants**, and no device interrupts the program -/
theorem Begun.strikes (Bg : Begun cf N img p X u y t0) (Lo : Lone img u t0 q n t) (O : Obeys u q t n1 t1) (big : n + n1 < 2 ^ 64) {d : Uart} (ow : Trap.Entry.Port.Own t1.x.p.port d) : ∃ z k, Move u q t1 z k ∧ k ≠ .device ∧ Leaves y d t1.x.p z.x.p := by
  have S' : Safe (look (tables t.x.p) t.x.p) := by rw [show look (tables t.x.p) t.x.p = _ from Lo.first]; exact Lo.safe
  have R0 := O.runs Bg Lo.run big
  -- if a program runs, it is this one; and the kernel isn't at its end
  have wh : (t1.x.p.prog.isSome → Here u q t1) ∧ ¬ Ended t1.x.p := by
    cases Bg.state Lo.run Lo.here.1 Lo.here.2 Lo.shut S' O big with
    | runs a b => exact ⟨fun _ => ⟨a, b⟩, prog_open a⟩
    | @waits _ v1 y1 z1 e n1' n2 k s R1 I w1 cl low us Q en St h' c d so =>
      have sp : Spares u y1.x.p e q := .inr ⟨low, us.imp id fun ⟨a, b⟩ => ⟨a, by rcases b with b | b | b | b <;> rw [b] <;> decide⟩⟩
      exact ⟨fun h => ⟨h, (Bg.only_after R1 I us (so Lo.only).2 Q (by omega) h).2⟩, Bg.open_ R1 I ⟨w1.1, w1.2.1⟩ sp (Bg.elsewhere_ R1 I ⟨w1.1, w1.2.1⟩ sp Q (by omega)) (by omega)⟩
  cases pn : t1.x.p.prog with
  | none =>
    obtain ⟨z, g, l⟩ := Bg.port_steps R0 big pn wh.2 ow
    exact ⟨z, .other, .other wh.2 g (fun h => by rw [pn] at h; cases h), nofun, l⟩
  | some f0 =>
    have h := wh.1 (by rw [pn]; rfl)
    obtain ⟨R, z, o, l, on_, es, St, _⟩ := Bg.known Lo O big h
    have S := Lo.safe _ _ St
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
      exact ⟨t2, .op, .op h.1 h.2 L e ex W2 D2, nofun, .inl (by rw [e2])⟩
    · obtain ⟨f, ef⟩ := Option.isSome_iff_exists.1 h.1
      have leg : legal f.toNat = true := by
        obtain ⟨⟨m1, l, o, s0, c, _, _, _, Hs, _, M, _, _⟩, _, _⟩ := Bg.later means_quiet R .nil (by omega) ef ef
        obtain ⟨_, m, Fn, _⟩ := OneCpu.user_known Hs M.user
        rw [M.fl]; exact Fn.leg M.user
      obtain ⟨y1, g, e1⟩ := steps_with ef leg (t1.x.p.ip + 2) ow
      have R1 := runsT_prog R h.1 g
      have h1 : y1.x.p.prog.isSome := by rw [e1]; exact h.1
      obtain ⟨z1, I, pe⟩ := Bg.interrupts_ (e := .int 128) R1 big h1 (show 128 < 256 by decide) (show 128 < 256 by decide)
      exact ⟨z1, .call, .call h.1 h.2 L cs g ow e1 I, nofun, .inl (by rw [pe, e1])⟩
open Classical in
/-- one step of the typist's run: the state, and what is still to be typed -/
noncomputable def strike (u : ULay) (y : PLay) (q : Nat) (s : TFull × List (Fin 256)) : What × TFull × List (Fin 256) :=
  let d := fill s.2 s.1.x.p.port
  let z : TFull × What := if h : ∃ z : TFull × What, Move u q s.1 z.1 z.2 ∧ z.2 ≠ .device ∧ Leaves y d s.1.x.p z.1.x.p then h.choose else (other s.1 d, .other)
  (z.2, z.1, left s.2 s.1.x.p.port)
theorem strike_ok (s : TFull × List (Fin 256)) : (strike u y q s).1 ≠ .device ∧ Leaves y (fill s.2 s.1.x.p.port) s.1.x.p (strike u y q s).2.1.x.p := by
  unfold strike; dsimp only; split
  · rename_i h; exact h.choose_spec.2
  · exact ⟨nofun, .inl rfl⟩
theorem strike_move {s : TFull × List (Fin 256)} (h : ∃ z k, Move u q s.1 z k ∧ k ≠ .device ∧ Leaves y (fill s.2 s.1.x.p.port) s.1.x.p z.x.p) : Move u q s.1 (strike u y q s).2.1 (strike u y q s).1 := by
  obtain ⟨z, k, h⟩ := h
  have h : ∃ z : TFull × What, Move u q s.1 z.1 z.2 ∧ z.2 ≠ .device ∧ Leaves y (fill s.2 s.1.x.p.port) s.1.x.p z.1.x.p := ⟨(z, k), h⟩
  unfold strike; dsimp only; rw [dif_pos h]; exact h.choose_spec.1
noncomputable def strokes (u : ULay) (y : PLay) (q : Nat) (s : TFull × List (Fin 256)) : Nat → TFull × List (Fin 256)
  | 0 => s
  | i + 1 => (strike u y q (strokes u y q s i)).2
/-- **From every moment on, and for every text, there is an endless run on which exactly this text is typed**, each character as soon as there is room for it; on it no device interrupts the program, and the port does its part -/
theorem Begun.types_on (Bg : Begun cf N img p X u y t0) (Lo : Lone img u t0 q n t) (O : Obeys u q t n1 t1) (x : List (Fin 256)) :
    ∃ r w, r 0 = t1 ∧ Run u q (n + n1) r w ∧ (∀ i, w i ≠ .device) ∧ Kindly y (procs r) ∧ Unhurried (procs r) ∧ Types (x.map Fin.val) (procs r) := by
  let g := strokes u y q (t1, x)
  let r : Nat → TFull := fun i => (g i).1
  let w : Nat → What := fun i => (strike u y q (g i)).1
  have L : ∀ i, Leaves y (fill (g i).2 (procs r i).port) (procs r i) (procs r (i + 1)) := fun i => (strike_ok (g i)).2
  have go : ∀ i, n + n1 + ent u (procs r) i < 2 ^ 64 → Obeys u q t (n1 + ent u (procs r) i) (r i) ∧ Move u q (r i) (r (i + 1)) (w i) := by
    intro i
    have mv : n + n1 + ent u (procs r) i < 2 ^ 64 → Obeys u q t (n1 + ent u (procs r) i) (r i) → Move u q (r i) (r (i + 1)) (w i) := fun big O => strike_move (s := g i) (Bg.strikes Lo O (by omega) OneCpu.fill_own)
    induction i with
    | zero => exact fun big => ⟨O, mv big O⟩
    | succ i ih =>
      intro big
      have e : ent u (procs r) (i + 1) = ent u (procs r) i + entries u (r i).x.p := rfl
      obtain ⟨O', M⟩ := ih (fun big O => strike_move (s := g i) (Bg.strikes Lo O (by omega) OneCpu.fill_own)) (by omega)
      have := O'.move M
      rw [Nat.add_assoc] at this
      exact ⟨this, mv big this⟩
  have tl : ∀ i, typed (r i).x.p.port ++ (g i).2.map Fin.val = typed (r 0).x.p.port ++ x.map Fin.val := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [show typed (r (i + 1)).x.p.port = _ from (L i).turns.typed, ← ih]
      exact OneCpu.typed_fill
  refine ⟨r, w, rfl, fun i big => (go i big).2, fun i => (strike_ok (g i)).1, fun i ⟨_, fr, q', lq, ip⟩ => ?_, fun i c h => ?_, fun i => ?_, fun i h => ?_⟩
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
  · have fg := OneCpu.fill_got (x := (g i).2) h
    rcases L i with e | ⟨c', e', e⟩ | ⟨_, _, e⟩
    · exact .inl (by rw [e]; exact fg)
    · rw [fg] at e'; cases e'; exact .inr (by rw [e]; rfl)
    · exact .inl (by rw [e]; exact fg)
  · exact ⟨_, tl i⟩
  · cases e : (g i).2 with
    | nil => have := tl i; rw [e] at this; exact .inl ((List.append_nil _).symm.trans this)
    | cons c xs =>
      right
      have a : typed (procs r (i + 1)).port = typed (fill (g i).2 (procs r i).port) := (L i).turns.typed
      have b := congrArg List.length (OneCpu.typed_fill (x := (g i).2) (d := (procs r i).port))
      have f : OneCpu.left (g i).2 (procs r i).port = xs := by unfold OneCpu.left; rw [h, e]; rfl
      rw [a]
      rw [f, e] at b
      simp only [List.length_append, List.length_map, List.length_cons] at b
      rw [e]; omega
end
end KernelRuns
#print axioms KernelRuns.Begun.types_on
