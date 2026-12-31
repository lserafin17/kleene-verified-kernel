-- SPDX-License-Identifier: LicenseRef-INRIA-CompCert
/-
  Programs that are known, on the kernel in the finished file.

  `kernel_solo`: from the first instruction on that the loader starts, on every path, the machine gets to a state from which, for ever, the first program finds the machine of `Solo.lean`: it begins with the view `Solo.first`, which is known from its image; and whatever the kernel, the devices and other programs do, if the processor executes its instructions
  (`Obeys` in Obeys.lean), its view is always one to which the steps of `Solo.lean` lead, and what it writes and reads there goes over the wire in this order.  That holds for every image whose program is safe on that small machine.
  `kernel_parrot`: for an image that begins with the 34 bytes of `Parrot.lean`: the program writes back what is typed.
  `Opt.kernel_solo`, `Opt.kernel_parrot`: the same with CompCert's optimizations.

  What stays outside: see KernelTlb.lean; and that a processor executes the instructions of a program as `Machine.lean` says.
  This file depends on code under INRIA's non-commercial license (see ../README.md).
-/
import KernelComes
import Obeys
import Parrot
open Evaluate MIR.Cl MIR.Cl.KernelMain MIR.Calls.Paging MIR.Calls.Paging.Process
open CompCert4Lean CompCert4Lean.Common
open Machine PlainCalls
open StartUp (Full)
open TlbBytes (TFull TLeads now)
open Trap.Entry.UserCode (ULay)
open Trap.Entry.Port (onWire)
open Solo (Safe Steps look tables first)
open Solo.Parrot (read written)
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option autoImplicit false
set_option linter.deprecated false
namespace KernelRuns
/-- **The first program, from the state `t0` on, for ever**: `t` is the first moment at which it runs, on any path; its view is the one that its image gives; and if it is safe with that, then on every run on which it does what its instructions say, to any later moment `t'`, whoever's turn it is then:
    * there are steps of `Solo.lean` in which exactly that has been written and read which has gone over the wire since `t0`;
    * and if the program runs in `t'`, there are such steps that lead to its view; and from there the run can go on, to a moment at which it has made one more of these steps.
    (It doesn't start other programs: that isn't among the services in `Solo.lean`.  So nobody else writes or reads) -/
def Alone [End] (img : Nat → Nat) (u : ULay) (t0 : TFull) : Prop := ∀ {n k t}, Passes u Quiet t0 n k t → n < 2 ^ 64 → t.x.p.prog.isSome → ∃ q, Who u t.x.p q ∧ look (tables t.x.p) t.x.p = first img ∧
  (Safe (first img) → ∀ {n' t'}, Obeys u q t n' t' → n + n' + 1 < 2 ^ 64 →
    (∃ es s, Steps (first img) es s ∧ t'.x.p.port.wire = t0.x.p.port.wire ++ es.filterMap onWire) ∧
    (t'.x.p.prog.isSome → Who u t'.x.p q → (∃ es, Steps (first img) es (look (tables t'.x.p) t'.x.p) ∧ t'.x.p.port.wire = t0.x.p.port.wire ++ es.filterMap onWire) ∧
      (n + n' + 17 < 2 ^ 64 → ∃ n2 t2 es, Obeys u q t (n' + n2) t2 ∧ n2 ≤ 17 ∧ t2.x.p.prog.isSome ∧ Who u t2.x.p q ∧ Solo.Step (look (tables t'.x.p) t'.x.p) es (look (tables t2.x.p) t2.x.p))))
/-- **The first program writes back what is typed**: at every moment, what has come in over the wire since `t0` is what has gone out, in the same order, and at most one character more -/
def Echoes [End] (u : ULay) (t0 : TFull) : Prop := ∀ {n k t}, Passes u Quiet t0 n k t → n < 2 ^ 64 → t.x.p.prog.isSome → ∃ q, Who u t.x.p q ∧
  ∀ {n' t'}, Obeys u q t n' t' → n + n' + 1 < 2 ^ 64 → ∃ v l, t'.x.p.port.wire = t0.x.p.port.wire ++ v ∧ read v = written v ++ l ∧ l.length ≤ 1
section
variable {cf : Config.CompilerConfig} {N : Nat} {img : Nat → Nat} {p : X86.Asm.program} {X : X86.PMem} {u : ULay} {y : Trap.Entry.Port.PLay} {t0 : TFull}
theorem Begun.alone [End] (Bg : Begun cf N img p X u y t0) : Alone img u t0 := fun {n k t} Q big h => by
  obtain ⟨q, w, z, v, o, e⟩ := Bg.first_view Q big h
  have R : RunsT u t0 n t := by have := Q.runs .nil; rwa [Nat.zero_add] at this
  refine ⟨q, w, v, fun S n' t' O big' => ⟨?_, fun h' w' => ?_⟩⟩
  · obtain ⟨es, s, a, b⟩ := Bg.wire_ R h w z (by rw [v]; exact S) o O big'
    exact ⟨es, s, v ▸ a, by rw [b, e]⟩
  · obtain ⟨es, s, w1, a, b, c, _⟩ := Bg.solo R h w z (by rw [v]; exact S) O (by omega)
    obtain ⟨es', b'⟩ := b h' w'
    subst es'
    refine ⟨⟨es, v ▸ a, by rw [c, e, b' o]⟩, fun big2 => ?_⟩
    obtain ⟨_, _, cl, _⟩ := (Bg.state R h w z (by rw [v]; exact S) O (by omega)).settle Bg (by omega) h' w'
    obtain ⟨n2, t2, es2, O2, le, h2, w2, _, g⟩ := Bg.obeys_on (O.runs Bg R (by omega)) h' w' cl (S _ _ (v ▸ a)) (by omega)
    exact ⟨n2, t2, es2, O.trans O2, le, h2, w2, g⟩
theorem Alone.echoes [End] (A : Alone img u t0) (h : Solo.Parrot.In img) : Echoes u t0 := fun {n k t} Q big pr => by
  obtain ⟨C, ip⟩ := Solo.Parrot.first_code h
  obtain ⟨q, w, _, g⟩ := A Q big pr
  refine ⟨q, w, fun {n' t'} O big' => ?_⟩
  obtain ⟨es, s, St, e⟩ := (g (Solo.Parrot.safe C ip) O big').1
  obtain ⟨l, a, b⟩ := Solo.Parrot.on_wire C ip St
  exact ⟨_, l, e, a, b⟩
variable {s : Early.State}
/-- **What the first program finds, on the kernel in the finished file**, from the first instruction that the loader starts, on a processor that remembers translations; and it does begin (`Comes.starts`), and can always go on (`Begun.obeys_on`) -/
theorem kernel_solo (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (H : AtEntry spots front book frontBytes bootBytes text img s) : ∃ s', Early.run 15 s = some s' ∧ s'.long ∧
    TLeads (fun t0 => @WorksT spots.stop (OneCpu.tabs (StartUp.after book s.x.p.st.mem)) img (spots.u spots_fine) (spots.y spots_fine) t0 ∧ @Comes spots.stop (spots.u spots_fine) t0 ∧ @Alone spots.stop img (spots.u spots_fine) t0 ∧ t0.x.p.port.wire = s.x.p.port.wire) ⟨s'.x, since s 15⟩ := by
  obtain ⟨s', r, l, _, I, p, m⟩ := H.front_ front_fine book_fine front_is
  refine ⟨s', r, l, ?_⟩
  rw [← p, ← m]
  exact (begun hi I ⟨15, s', Nat.le_refl _, r, rfl⟩ (since_tab H.tab)).imp fun _ q => ⟨@Begun.works spots.stop _ _ _ _ _ _ _ _ q.1, @Begun.comes _ _ _ _ _ _ _ _ spots.stop q.1, @Begun.alone _ _ _ _ _ _ _ _ spots.stop q.1, q.2⟩
/-- ... and compiled with CompCert's optimizations -/
theorem Opt.kernel_solo (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (H : AtEntry Opt.spots Opt.front Opt.book Opt.frontBytes Opt.bootBytes Opt.text img s) : ∃ s', Early.run 15 s = some s' ∧ s'.long ∧
    TLeads (fun t0 => @WorksT Opt.spots.stop (OneCpu.tabs (StartUp.after Opt.book s.x.p.st.mem)) img (Opt.spots.u Opt.spots_fine) (Opt.spots.y Opt.spots_fine) t0 ∧ @Comes Opt.spots.stop (Opt.spots.u Opt.spots_fine) t0 ∧ @Alone Opt.spots.stop img (Opt.spots.u Opt.spots_fine) t0 ∧ t0.x.p.port.wire = s.x.p.port.wire) ⟨s'.x, since s 15⟩ := by
  obtain ⟨s', r, l, _, I, p, m⟩ := H.front_ Opt.front_fine Opt.book_fine Opt.front_is
  refine ⟨s', r, l, ?_⟩
  rw [← p, ← m]
  exact (Opt.begun hi I ⟨15, s', Nat.le_refl _, r, rfl⟩ (since_tab H.tab)).imp fun _ q => ⟨@Begun.works Opt.spots.stop _ _ _ _ _ _ _ _ q.1, @Begun.comes _ _ _ _ _ _ _ _ Opt.spots.stop q.1, @Begun.alone _ _ _ _ _ _ _ _ Opt.spots.stop q.1, q.2⟩
/-- **A program in the image that writes back what is typed**: the 34 bytes of `Parrot.lean`, on the kernel in the finished file, from the first instruction that the loader starts, on a processor that remembers translations, down to the characters on the wire of the serial port -/
theorem kernel_parrot (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (P : Solo.Parrot.In img) (H : AtEntry spots front book frontBytes bootBytes text img s) : ∃ s', Early.run 15 s = some s' ∧ s'.long ∧
    TLeads (fun t0 => @Echoes spots.stop (spots.u spots_fine) t0 ∧ t0.x.p.port.wire = s.x.p.port.wire) ⟨s'.x, since s 15⟩ := by
  obtain ⟨s', r, l, h⟩ := kernel_solo hi H
  exact ⟨s', r, l, h.imp fun _ q => ⟨@Alone.echoes _ _ _ spots.stop q.2.2.1 P, q.2.2.2⟩⟩
/-- ... and compiled with CompCert's optimizations -/
theorem Opt.kernel_parrot (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (P : Solo.Parrot.In img) (H : AtEntry Opt.spots Opt.front Opt.book Opt.frontBytes Opt.bootBytes Opt.text img s) : ∃ s', Early.run 15 s = some s' ∧ s'.long ∧
    TLeads (fun t0 => @Echoes Opt.spots.stop (Opt.spots.u Opt.spots_fine) t0 ∧ t0.x.p.port.wire = s.x.p.port.wire) ⟨s'.x, since s 15⟩ := by
  obtain ⟨s', r, l, h⟩ := Opt.kernel_solo hi H
  exact ⟨s', r, l, h.imp fun _ q => ⟨@Alone.echoes _ _ _ Opt.spots.stop q.2.2.1 P, q.2.2.2⟩⟩
end
end KernelRuns
#print axioms KernelRuns.kernel_solo
#print axioms KernelRuns.Opt.kernel_solo
#print axioms KernelRuns.kernel_parrot
#print axioms KernelRuns.Opt.kernel_parrot
