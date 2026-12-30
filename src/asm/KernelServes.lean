-- SPDX-License-Identifier: LicenseRef-INRIA-CompCert
/-
  What the system calls for processes, memory and messages do, for the kernel in the finished file.

  `kernel_serves`: from the first instruction on that the loader starts, on every path, the machine gets to a state from which, for ever, all holds that `kernel_notices` in KernelNotices.lean says, and besides `Serves` (in Serves.lean):
    whoever asks for a page gets one of zeros, and always if it has no more than 12 frames with it; a message arrives word for word, whoever runs before the receiver does; a new process has the program that its parent gave it, and nothing else;
    and whoever doesn't run stays as it is.  With `Notices` that is every system call but 6, the end of a program (`quits` in Trap.lean).  `Serves.mail` and `Serves.birth`: what the receiver of a message and a new program find when they run for the first time.
  `Opt.kernel_serves`: the same with CompCert's optimizations.

  What stays outside: see KernelTlb.lean.
  This file depends on code under INRIA's non-commercial license (see ../README.md).
-/
import KernelNotices
import Serves
open Evaluate MIR.Cl MIR.Cl.KernelMain MIR.Calls.Paging MIR.Calls.Paging.Process
open CompCert4Lean CompCert4Lean.Common
open Machine PlainCalls
open StartUp (Full)
open TlbBytes (TLeads now)
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option autoImplicit false
set_option linter.deprecated false
namespace KernelRuns
section
variable {img : Nat → Nat} {s : Early.State}
/-- **What the system calls do, for the kernel in the finished file**, from the first instruction that the loader starts, for ever, on a processor that remembers translations -/
theorem kernel_serves (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (H : AtEntry spots front book frontBytes bootBytes text img s) : ∃ s', Early.run 15 s = some s' ∧ s'.long ∧
    TLeads (fun t0 => @WorksT spots.stop (OneCpu.tabs (StartUp.after book s.x.p.st.mem)) img (spots.u spots_fine) (spots.y spots_fine) t0 ∧ @Notices spots.stop (OneCpu.tabs (StartUp.after book s.x.p.st.mem)) img (spots.u spots_fine) t0 ∧
      @Serves spots.stop (spots.u spots_fine) t0 ∧ t0.x.p.port.wire = s.x.p.port.wire) ⟨s'.x, since s 15⟩ := by
  obtain ⟨s', r, l, _, I, p, m⟩ := H.front_ front_fine book_fine front_is
  refine ⟨s', r, l, ?_⟩
  rw [← p, ← m]
  exact (begun hi I ⟨15, s', Nat.le_refl _, r, rfl⟩ (since_tab H.tab)).imp fun _ q => ⟨@Begun.works spots.stop _ _ _ _ _ _ _ _ q.1, @Begun.notices _ _ _ _ _ _ _ _ spots.stop q.1, @Begun.serves _ _ _ _ _ _ _ _ spots.stop q.1, q.2⟩
/-- ... and compiled with CompCert's optimizations -/
theorem Opt.kernel_serves (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (H : AtEntry Opt.spots Opt.front Opt.book Opt.frontBytes Opt.bootBytes Opt.text img s) : ∃ s', Early.run 15 s = some s' ∧ s'.long ∧
    TLeads (fun t0 => @WorksT Opt.spots.stop (OneCpu.tabs (StartUp.after Opt.book s.x.p.st.mem)) img (Opt.spots.u Opt.spots_fine) (Opt.spots.y Opt.spots_fine) t0 ∧ @Notices Opt.spots.stop (OneCpu.tabs (StartUp.after Opt.book s.x.p.st.mem)) img (Opt.spots.u Opt.spots_fine) t0 ∧
      @Serves Opt.spots.stop (Opt.spots.u Opt.spots_fine) t0 ∧ t0.x.p.port.wire = s.x.p.port.wire) ⟨s'.x, since s 15⟩ := by
  obtain ⟨s', r, l, _, I, p, m⟩ := H.front_ Opt.front_fine Opt.book_fine Opt.front_is
  refine ⟨s', r, l, ?_⟩
  rw [← p, ← m]
  exact (Opt.begun hi I ⟨15, s', Nat.le_refl _, r, rfl⟩ (since_tab H.tab)).imp fun _ q => ⟨@Begun.works Opt.spots.stop _ _ _ _ _ _ _ _ q.1, @Begun.notices _ _ _ _ _ _ _ _ Opt.spots.stop q.1, @Begun.serves _ _ _ _ _ _ _ _ Opt.spots.stop q.1, q.2⟩
end
end KernelRuns
#print axioms KernelRuns.kernel_serves
#print axioms KernelRuns.Opt.kernel_serves
