-- SPDX-License-Identifier: LicenseRef-INRIA-CompCert
/-
  There are endless runs on which the devices do what `InTime.lean` asks of them.

  The theorems there are about every run on which the devices do their part.  If there were none, they would say nothing.  Here such a run is made, from every moment on every run on which the program does what its instructions say (`Begun.runs_on`): on it no device interrupts the program, and the port is ready, and something has come in, again and again.
  It is put together from pieces, each from one moment at which the program runs to the next one (`Begun.piece`).  When `user` has been entered 2^64 times, `Run` asks for nothing more, and the run stops at some state.

  This file depends on code under INRIA's non-commercial license (see ../README.md).
-/
import InTime
open Evaluate MIR.Cl MIR.Cl.KernelMain MIR.Calls.Paging MIR.Calls.Paging.Process
open CompCert4Lean CompCert4Lean.Common
open Machine PlainCalls
open Trap.Entry (Event legal)
open Trap.Entry.UserCode (ULay entry)
open Trap.Entry.Port (PLay onWire Uart)
open OneCpu (Proc entries)
open TlbBytes (TFull TStep now root)
open Solo (Leads look tables Did Within Safe)
set_option maxRecDepth 100000
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace KernelRuns
/-- the port is ready, and something has come in -/
def Ready (t : TFull) : Prop := t.x.p.port.free = true ∧ t.x.p.port.got.isSome = true
theorem ready_kind {t : TFull} {d : Uart} (h : t.x.p.port = OneCpu.kind d) : Ready t := by unfold Ready; rw [h]; exact ⟨rfl, rfl⟩
/-- the program that runs goes on at another address, and meanwhile the port gets ready -/
theorem kinder {t : TFull} {f : Word} (ef : t.x.p.prog = some f) (leg : legal f.toNat = true) (ip : Word) : ∃ t1, TStep t (some t1) ∧ t1.x.p = { t.x.p with ip := ip, port := OneCpu.kind t.x.p.port } := by
  obtain ⟨⟨⟨st, df, cr3, ip0, prog, port, idtr⟩, gdt, tss, pic1, pic2⟩, old⟩ := t
  cases ef
  exact ⟨_, .step (.mk (d := OneCpu.kind port) (OneCpu.kind_own _) (.comp (x := ⟨⟨st, df, cr3, ip0, some f, OneCpu.kind port, idtr⟩, gdt, tss, pic1, pic2⟩) (g := st.g) (ip := ip) (f' := f) rfl leg)), rfl⟩
/-- a way of the kernel, state by state, and how often `user` is entered on it -/
inductive Chain [End] (u : ULay) (q : Nat) : TFull → List TFull → TFull → Nat → Prop
  | nil {y} : Chain u q y [] y 0
  | cons {y z l t n} : Move u q y z .other → Chain u q z l t n → Chain u q y (z :: l) t (entries u y.x.p + n)
section
variable {cf : Config.CompilerConfig} {N : Nat} {img : Nat → Nat} {p : X86.Asm.program} {X : X86.PMem} {u : ULay} {y : PLay} {t0 t t1 t2 z : TFull} {n n1 n2 k q : Nat}
variable [End]
theorem Chain.snoc {l : List TFull} {a b c : TFull} (h : Chain u q a l b n) (g : Move u q b c .other) : ∃ l', Chain u q a l' c (n + entries u b.x.p) := by
  induction h with
  | nil => exact ⟨_, by rw [Nat.zero_add]; exact .cons g .nil⟩
  | cons m _ ih => obtain ⟨l', h⟩ := ih g; exact ⟨_, by rw [Nat.add_assoc]; exact .cons m h⟩
theorem Passes.chain (P : Passes u (Idle u (· = q)) t1 n k t2) : ∃ l, Chain u q t1 l t2 n := by
  induction P with
  | nil => exact ⟨[], .nil⟩
  | snoc _ ne g co ih => obtain ⟨l, h⟩ := ih; exact h.snoc (.other ne g fun h => co h q rfl)
/-- what comes next, after `c` entries of `user`: a step of the program, after which the port is ready; and a way of the kernel to a moment at which the program runs again, or there have been too many entries -/
def Piece (u : ULay) (q c : Nat) (a : TFull) (x : TFull × What × List TFull) : Prop := (x.2.1 = .op ∨ x.2.1 = .call) ∧ Move u q a x.1 x.2.1 ∧ Ready x.1 ∧ ∃ b m, Chain u q x.1 x.2.2 b m ∧ (c + m < 2 ^ 64 → Here u q b)
/-- **From every moment at which the program runs there is such a piece** -/
theorem Begun.piece (Bg : Begun cf N img p X u y t0) (Lo : Lone img u t0 q n t) (O : Obeys u q t n1 t1) (big : n + n1 < 2 ^ 64) (h : Here u q t1) : ∃ x, Piece u q (n + n1) t1 x := by
  obtain ⟨R, z, o, l, on_, es, St, _⟩ := Bg.known Lo O big h
  have S := Lo.safe _ _ St
  obtain ⟨F, _⟩ := Bg.fit R big h.1
  have C := (Bg.works _ t1 R big).2.2.2.2
  have L : Leads t1 (tables t1.x.p) := fun va a => ⟨fun _ => now t1.x.p, fun _ => C.now_, (X86.userO_const _ _ _ _).symm⟩
  rcases S.2 with ⟨oo, nx, e, ex⟩ | ⟨cs, low, nr⟩
  · obtain ⟨⟨st, ip⟩, ex⟩ := Option.isSome_iff_exists.1 (ex ⟨false, false, false, false⟩)
    obtain ⟨t', W, D⟩ := Solo.does F h.1 (fun t1 W => (Bg.within R big W).2) ex
    obtain ⟨f, m, d, ed, lf, ff, ow⟩ := D.rest
    have ef : t'.x.p.prog = some f := by rw [ed]
    obtain ⟨t2, g, e2⟩ := kinder ef lf t'.x.p.ip
    have W2 : Within t1 t2 := W.snoc g (by rw [e2]; exact W.prog) (by rw [e2])
    have D2 : Did (tables t1.x.p) t1.x.p st ip t2.x.p := by
      refine ⟨⟨f, m, OneCpu.kind d, by rw [e2, ed], lf, ff, ow.trans (OneCpu.kind_own _)⟩, fun va pa a => ?_, fun x a => ?_⟩
      · rw [e2]; exact D.own va pa a
      · rw [e2]; exact D.other x a
    obtain ⟨w2, _⟩ := Bg.executed R big h.1 h.2 ex W2 D2
    exact ⟨(t2, .op, []), .inl rfl, .op h.1 h.2 L e ex W2 D2, ready_kind (by rw [e2]), t2, 0, .nil, fun _ => ⟨W2.prog, w2⟩⟩
  · obtain ⟨f, ef⟩ := Option.isSome_iff_exists.1 h.1
    have leg : legal f.toNat = true := by
      obtain ⟨⟨m1, l, o, s0, c, _, _, _, Hs, _, M, _, _⟩, _, _⟩ := Bg.later means_quiet R .nil (by omega) ef ef
      obtain ⟨_, m, Fn, _⟩ := OneCpu.user_known Hs M.user
      rw [M.fl]; exact Fn.leg M.user
    obtain ⟨y1, g, e1⟩ := kinder ef leg (t1.x.p.ip + 2)
    have R1 := runsT_prog R h.1 g
    have h1 : y1.x.p.prog.isSome := by rw [e1]; exact h.1
    have w1 : Who u y1.x.p q := by rw [e1]; exact h.2
    have o1 : Only u y1.x.p q := by rw [e1]; exact o
    have low1 : y1.x.p.ip.toNat < 2 ^ 47 := by rw [e1]; exact low
    have ra : y1.x.p.st.g rax = t1.x.p.st.g rax := by rw [e1]
    have nr : t1.x.p.st.g rax = 1 ∨ t1.x.p.st.g rax = 7 ∨ t1.x.p.st.g rax = 8 ∨ t1.x.p.st.g rax = 10 := nr
    obtain ⟨z1, I⟩ := Bg.interrupts (e := .int 128) R1 big h1 (show 128 < 256 by decide) nofun
    have us : Usual y1 (.int 128) := .inr ⟨rfl, by rw [ra]; exact nr⟩
    have sp : Spares u y1.x.p (.int 128) q := .inr ⟨low1, .inr ⟨rfl, fun e => by rw [ra] at e; rw [e] at nr; revert nr; decide⟩⟩
    obtain ⟨n', k', t2, P, le, h2, _⟩ := Bg.next_ (runsT_prog R1 I.prog I.1) (Nat.le_of_lt big)
    have P' := P.imp (P' := Idle u (· = q)) fun _ _ h => h.elim
    obtain ⟨l2, Ch⟩ := P'.chain
    have rd : Ready z1 := by
      obtain ⟨_, _, d, _, _, _, _, ow, _, ez⟩ := I
      rw [e1] at ow
      unfold Ready; rw [ez]; exact ⟨ow.free rfl, ow.got rfl⟩
    refine ⟨(z1, .call, l2), .inr rfl, .call h.1 h.2 L cs g (OneCpu.kind_own _) e1 I, rd, t2, n', Ch, fun lt => ?_⟩
    have h2 := h2.resolve_right (Bg.open_ R1 I ⟨w1.1, w1.2.1⟩ sp (P.imp fun _ _ h => h.elim) lt)
    exact ⟨h2, (Bg.only_after R1 I us o1 P' lt h2).2⟩
/-- ... and from every other moment a way of the kernel to one at which it runs -/
theorem Begun.wayto (Bg : Begun cf N img p X u y t0) (Lo : Lone img u t0 q n t) (O : Obeys u q t n1 t1) (big : n + n1 < 2 ^ 64) : ∃ l t2 n2, Chain u q t1 l t2 n2 ∧ (n + n1 + n2 < 2 ^ 64 → Here u q t2) := by
  have S' : Safe (look (tables t.x.p) t.x.p) := by rw [show look (tables t.x.p) t.x.p = _ from Lo.first]; exact Lo.safe
  cases Bg.state Lo.run Lo.here.1 Lo.here.2 Lo.shut S' O big with
  | runs a b => exact ⟨[], t1, 0, .nil, fun _ => ⟨a, b⟩⟩
  | @waits _ v1 y1 z1 e n1' n2 k s R1 I w1 cl low us Q en St h' c d so =>
    have sp : Spares u y1.x.p e q := .inr ⟨low, us.imp id fun ⟨a, b⟩ => ⟨a, by rcases b with b | b | b | b <;> rw [b] <;> decide⟩⟩
    obtain ⟨n3, k3, t2, P, l3, x, _⟩ := Bg.next_ (O.runs Bg Lo.run big) (Nat.le_of_lt big)
    have P' : Passes u (Idle u (· = q)) t1 n3 k3 t2 := P.imp fun _ _ h => h.elim
    obtain ⟨l, Ch⟩ := P'.chain
    refine ⟨l, t2, n3, Ch, fun lt => ?_⟩
    have Q2 := Q.trans P'
    have h2 := x.resolve_right (Bg.open_ R1 I ⟨w1.1, w1.2.1⟩ sp (Bg.elsewhere_ R1 I ⟨w1.1, w1.2.1⟩ sp Q2 (by omega)) (by omega))
    exact ⟨h2, (Bg.only_after R1 I us (so Lo.only).2 Q2 (by omega) h2).2⟩

/-! ## Putting the pieces together -/
open Classical in
/-- the next piece, if there is one -/
noncomputable def pick (u : ULay) (q c : Nat) (a : TFull) : TFull × What × List TFull := if h : ∃ x, Piece u q c a x then h.choose else (a, .other, [])
theorem pick_piece {c : Nat} {a : TFull} (h : ∃ x, Piece u q c a x) : Piece u q c a (pick u q c a) := by unfold pick; rw [dif_pos h]; exact h.choose_spec
theorem pick_what {c : Nat} {a : TFull} : (pick u q c a).2.1 ≠ .device := by
  unfold pick; split
  · rename_i h; rcases h.choose_spec.1 with e | e <;> rw [e] <;> nofun
  · nofun
/-- one step: the state, the number of entries until then, and what is still to come of the piece; `s`: where the run stops -/
noncomputable def forth (u : ULay) (q : Nat) (s : TFull) (x : TFull × Nat × List TFull) : What × TFull × Nat × List TFull :=
  if 2 ^ 64 ≤ x.2.1 then (.other, s, x.2.1, []) else match x.2.2 with
    | z :: l => (.other, z, x.2.1 + entries u x.1.x.p, l)
    | [] => ((pick u q x.2.1 x.1).2.1, (pick u q x.2.1 x.1).1, x.2.1 + entries u x.1.x.p, (pick u q x.2.1 x.1).2.2)
noncomputable def far (u : ULay) (q : Nat) (s : TFull) (x : TFull × Nat × List TFull) : Nat → TFull × Nat × List TFull
  | 0 => x
  | i + 1 => (forth u q s (far u q s x i)).2
/-- **From every moment on every run on which the program does what its instructions say there is an endless run**, on which no device interrupts it, and again and again the port is ready and something has come in -/
theorem Begun.runs_on (Bg : Begun cf N img p X u y t0) (Lo : Lone img u t0 q n t) (O : Obeys u q t n1 t1) (big : n + n1 < 2 ^ 64) :
    ∃ r w, r 0 = t1 ∧ Run u q (n + n1) r w ∧ (∀ i, w i ≠ .device) ∧ ∀ i, ∃ j, i ≤ j ∧ Ready (r j) := by
  obtain ⟨l0, b0, m0, C0, H0⟩ := Bg.wayto Lo O big
  let s : TFull := other t1 (OneCpu.kind t1.x.p.port)
  have rs : Ready s := ready_kind (d := t1.x.p.port) rfl
  let g := far u q s (t1, n + n1, l0)
  let r : Nat → TFull := fun i => (g i).1
  let w : Nat → What := fun i => (forth u q s (g i)).1
  have gs : ∀ i, g (i + 1) = (forth u q s (g i)).2 := fun _ => rfl
  have es : ∀ i, ent u (procs r) (i + 1) = ent u (procs r) i + entries u (r i).x.p := fun _ => rfl
  -- what is true at each moment
  have inv : ∀ i, 2 ^ 64 ≤ (g i).2.1 ∧ 2 ^ 64 ≤ n + n1 + ent u (procs r) i ∨
      (g i).2.1 = n + n1 + ent u (procs r) i ∧ Obeys u q t (n1 + ent u (procs r) i) (r i) ∧ ∃ b m, Chain u q (r i) (g i).2.2 b m ∧ ((g i).2.1 + m < 2 ^ 64 → Here u q b) := by
    intro i
    induction i with
    | zero => exact .inr ⟨rfl, O, b0, m0, C0, H0⟩
    | succ i ih =>
      have o := es i
      by_cases lim : 2 ^ 64 ≤ (g i).2.1
      · have e : g (i + 1) = (s, (g i).2.1, []) := by rw [gs]; unfold forth; rw [if_pos lim]
        refine .inl ⟨by rw [e]; exact lim, ?_⟩
        rcases ih with ⟨_, h⟩ | ⟨h, _⟩ <;> omega
      · rcases ih with ⟨h, _⟩ | ⟨h, O', b, m, C, H⟩
        · exact absurd h lim
        · refine .inr ?_
          cases ep : (g i).2.2 with
          | cons z l =>
            have e : g (i + 1) = (z, (g i).2.1 + entries u (r i).x.p, l) := by rw [gs]; unfold forth; rw [if_neg lim, ep]
            have er : r (i + 1) = z := by show (g (i + 1)).1 = z; rw [e]
            rw [ep] at C
            cases C with
            | @cons _ _ _ _ m' M C' =>
              refine ⟨by rw [e, o, h, Nat.add_assoc (n + n1)], by rw [er, o, ← Nat.add_assoc]; exact O'.move M, b, m', by rw [er, e]; exact C', fun lt => H ?_⟩
              rw [e] at lt; dsimp only at lt; omega
          | nil =>
            have e : g (i + 1) = ((pick u q (g i).2.1 (r i)).1, (g i).2.1 + entries u (r i).x.p, (pick u q (g i).2.1 (r i)).2.2) := by rw [gs]; unfold forth; rw [if_neg lim, ep]
            have er : r (i + 1) = (pick u q (g i).2.1 (r i)).1 := by show (g (i + 1)).1 = _; rw [e]
            rw [ep] at C
            cases C with
            | nil =>
              have hr := H (by omega)
              have Pi := Bg.piece Lo O' (by omega) hr
              rw [← Nat.add_assoc, ← h] at Pi
              obtain ⟨_, M, _, b', m', C', H'⟩ := pick_piece Pi
              have e0 : entries u (r i).x.p = 0 := entries_none hr.1
              refine ⟨by rw [e, o, h, Nat.add_assoc (n + n1)], by rw [er, o, ← Nat.add_assoc]; exact O'.move M, b', m', by rw [er, e]; exact C', fun lt => H' ?_⟩
              rw [e, e0] at lt; exact lt
  refine ⟨r, w, rfl, fun i lt => ?_, fun i => ?_, fun i => ?_⟩
  · -- each step
    rcases inv i with ⟨_, h⟩ | ⟨h, O', b, m, C, H⟩
    · omega
    have lim : ¬ 2 ^ 64 ≤ (g i).2.1 := by omega
    show Move u q (r i) (forth u q s (g i)).2.1 (forth u q s (g i)).1
    unfold forth; rw [if_neg lim]
    cases ep : (g i).2.2 with
    | cons z l =>
      rw [ep] at C
      cases C with
      | cons M _ => exact M
    | nil =>
      rw [ep] at C
      cases C with
      | nil =>
        have hr := H (by omega)
        have Pi := Bg.piece Lo O' (by omega) hr
        rw [← Nat.add_assoc, ← h] at Pi
        exact (pick_piece Pi).2.1
  · show (forth u q s (g i)).1 ≠ .device
    unfold forth; split
    · nofun
    · split
      · nofun
      · exact pick_what
  · -- when the piece is at its end, there is a next one
    have key : ∀ (k : Nat) {i}, (g i).2.2.length ≤ k → ∃ j, i ≤ j ∧ Ready (r j) := fun k => by
      induction k with
      | zero | succ k ih =>
        intro i le
        by_cases lim : 2 ^ 64 ≤ (g i).2.1
        · exact ⟨i + 1, Nat.le_succ _, by show Ready (forth u q s (g i)).2.1; unfold forth; rw [if_pos lim]; exact rs⟩
        · rcases inv i with ⟨h, _⟩ | ⟨h, O', b, m, C, H⟩
          · exact absurd h lim
          cases ep : (g i).2.2 with
          | nil =>
            rw [ep] at C
            cases C with
            | nil =>
              have hr := H (by omega)
              have Pi := Bg.piece Lo O' (by omega) hr
              rw [← Nat.add_assoc, ← h] at Pi
              exact ⟨i + 1, Nat.le_succ _, by show Ready (forth u q s (g i)).2.1; unfold forth; rw [if_neg lim, ep]; exact (pick_piece Pi).2.2.1⟩
          | cons z l =>
            rw [ep, List.length_cons] at le
            first
              | omega
              | (obtain ⟨j, a, b⟩ := ih (i := i + 1) (by rw [gs]; unfold forth; rw [if_neg lim, ep]; exact Nat.le_of_succ_le_succ le)
                 exact ⟨j, by omega, b⟩)
    exact key _ (Nat.le_refl _)
end
end KernelRuns
#print axioms KernelRuns.Begun.runs_on
