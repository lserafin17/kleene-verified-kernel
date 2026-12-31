-- SPDX-License-Identifier: LicenseRef-INRIA-CompCert
/-
  The kernel in the finished file, for all programs whose instructions are known: **it is the machine with processes of `Many.lean`**, from the first instruction that the loader starts; and an example with two programs that work together, `Relay.lean`.

  `kernel_many`: on every path the machine gets to a state from which, for ever, `Together` holds: when the first program begins, there is one process, with its image.  If on the small machine all processes that come from it always do something that is known, then on every run on which all programs do what their instructions say, the processes in the memory of the machine are always those of the small one, and what has gone over the wire is what is written and read there.
  `kernel_relays`: for every image with the two programs of `Relay.lean`: what has gone out over the serial line is what has come in, in the same order, but for the last two characters at most; though the one that writes it isn't the one that has read it.
  Both hold for the kernel compiled without and with CompCert's optimizations.
  This file depends on code under INRIA's non-commercial license (see ../README.md).
-/
import KernelSolo
import ManyRuns
import Relay
open Evaluate MIR.Cl MIR.Cl.KernelMain MIR.Calls.Paging MIR.Calls.Paging.Process
open CompCert4Lean CompCert4Lean.Common
open Machine PlainCalls
open StartUp (Full)
open TlbBytes (TFull TLeads now)
open Trap.Entry.UserCode (ULay)
open Trap.Entry.Port (onWire)
open Solo (first)
open Solo.Parrot (read written)
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option autoImplicit false
set_option linter.deprecated false
namespace KernelRuns
/-- **All programs together, from the state `t0` on, for ever**: `t` is the first moment at which a program runs, on any path; from there `Everyone` holds, with the number of the first process -/
def Together [End] (img : Nat → Nat) (u : ULay) (t0 : TFull) : Prop := ∀ {n k t}, Passes u Quiet t0 n k t → n < 2 ^ 64 → t.x.p.prog.isSome → ∃ q, Everyone img u t0 t n q
/-- **What the first program reads, the second one writes**: at every moment, what has come in over the wire since `t0` is what has gone out, in the same order, and at most two characters more -/
def Relays [End] (u : ULay) (t0 : TFull) : Prop := ∀ {n k t}, Passes u Quiet t0 n k t → n < 2 ^ 64 → t.x.p.prog.isSome →
  ∀ {n' t'}, Obey u t n' t' → n + n' + 1 < 2 ^ 64 → ∃ v l, t'.x.p.port.wire = t0.x.p.port.wire ++ v ∧ read v = written v ++ l ∧ l.length ≤ 2
section
variable {img : Nat → Nat} {u : ULay} {t0 : TFull}
theorem Together.relays [End] (A : Together img u t0) (h : Many.Relay.In img) : Relays u t0 := fun {n k t} Q big pr n' t' O big' => by
  obtain ⟨C, I, ip⟩ := Many.Relay.first_code h
  obtain ⟨q, E⟩ := A Q big pr
  obtain ⟨es, M, St, e⟩ := E.wire (Many.Relay.safe C I ip) O big'
  obtain ⟨l, a, b⟩ := Many.Relay.relays C I ip St
  exact ⟨_, l, e, Many.Relay.on_wire a, b⟩
variable {s : Early.State}
/-- **The kernel in the finished file is the machine with processes of `Many.lean`**, from the first instruction that the loader starts, on a processor that remembers translations; and a first program does begin (`Comes.starts`) -/
theorem kernel_many (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (H : AtEntry spots front book frontBytes bootBytes text img s) : ∃ s', Early.run 15 s = some s' ∧ s'.long ∧
    TLeads (fun t0 => @WorksT spots.stop (OneCpu.tabs (StartUp.after book s.x.p.st.mem)) img (spots.u spots_fine) (spots.y spots_fine) t0 ∧ @Comes spots.stop (spots.u spots_fine) t0 ∧ @Together spots.stop img (spots.u spots_fine) t0 ∧ t0.x.p.port.wire = s.x.p.port.wire) ⟨s'.x, since s 15⟩ := by
  obtain ⟨s', r, l, _, I, p, m⟩ := H.front_ front_fine book_fine front_is
  refine ⟨s', r, l, ?_⟩
  rw [← p, ← m]
  exact (begun hi I ⟨15, s', Nat.le_refl _, r, rfl⟩ (since_tab H.tab)).imp fun _ q => ⟨@Begun.works spots.stop _ _ _ _ _ _ _ _ q.1, @Begun.comes _ _ _ _ _ _ _ _ spots.stop q.1, fun {n k t} Q big h => @Begun.everyone _ _ _ _ _ _ _ _ _ _ spots.stop q.1 _ Q big h, q.2⟩
/-- ... and compiled with CompCert's optimizations -/
theorem Opt.kernel_many (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (H : AtEntry Opt.spots Opt.front Opt.book Opt.frontBytes Opt.bootBytes Opt.text img s) : ∃ s', Early.run 15 s = some s' ∧ s'.long ∧
    TLeads (fun t0 => @WorksT Opt.spots.stop (OneCpu.tabs (StartUp.after Opt.book s.x.p.st.mem)) img (Opt.spots.u Opt.spots_fine) (Opt.spots.y Opt.spots_fine) t0 ∧ @Comes Opt.spots.stop (Opt.spots.u Opt.spots_fine) t0 ∧ @Together Opt.spots.stop img (Opt.spots.u Opt.spots_fine) t0 ∧ t0.x.p.port.wire = s.x.p.port.wire) ⟨s'.x, since s 15⟩ := by
  obtain ⟨s', r, l, _, I, p, m⟩ := H.front_ Opt.front_fine Opt.book_fine Opt.front_is
  refine ⟨s', r, l, ?_⟩
  rw [← p, ← m]
  exact (Opt.begun hi I ⟨15, s', Nat.le_refl _, r, rfl⟩ (since_tab H.tab)).imp fun _ q => ⟨@Begun.works Opt.spots.stop _ _ _ _ _ _ _ _ q.1, @Begun.comes _ _ _ _ _ _ _ _ Opt.spots.stop q.1, fun {n k t} Q big h => @Begun.everyone _ _ _ _ _ _ _ _ _ _ Opt.spots.stop q.1 _ Q big h, q.2⟩
/-- **Two programs that work together**: the 103 and the 78 bytes of `Relay.lean` in the image, on the kernel in the finished file, from the first instruction that the loader starts, on a processor that remembers translations, down to the characters on the wire of the serial port -/
theorem kernel_relays (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (P : Many.Relay.In img) (H : AtEntry spots front book frontBytes bootBytes text img s) : ∃ s', Early.run 15 s = some s' ∧ s'.long ∧
    TLeads (fun t0 => @Relays spots.stop (spots.u spots_fine) t0 ∧ t0.x.p.port.wire = s.x.p.port.wire) ⟨s'.x, since s 15⟩ := by
  obtain ⟨s', r, l, h⟩ := kernel_many hi H
  exact ⟨s', r, l, h.imp fun _ q => ⟨@Together.relays _ _ _ spots.stop q.2.2.1 P, q.2.2.2⟩⟩
/-- ... and compiled with CompCert's optimizations -/
theorem Opt.kernel_relays (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (P : Many.Relay.In img) (H : AtEntry Opt.spots Opt.front Opt.book Opt.frontBytes Opt.bootBytes Opt.text img s) : ∃ s', Early.run 15 s = some s' ∧ s'.long ∧
    TLeads (fun t0 => @Relays Opt.spots.stop (Opt.spots.u Opt.spots_fine) t0 ∧ t0.x.p.port.wire = s.x.p.port.wire) ⟨s'.x, since s 15⟩ := by
  obtain ⟨s', r, l, h⟩ := Opt.kernel_many hi H
  exact ⟨s', r, l, h.imp fun _ q => ⟨@Together.relays _ _ _ Opt.spots.stop q.2.2.1 P, q.2.2.2⟩⟩
end
end KernelRuns
#print axioms KernelRuns.kernel_many
#print axioms KernelRuns.Opt.kernel_many
#print axioms KernelRuns.kernel_relays
#print axioms KernelRuns.Opt.kernel_relays
