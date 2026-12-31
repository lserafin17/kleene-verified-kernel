-- SPDX-License-Identifier: LicenseRef-INRIA-CompCert
/-
  Programs do run again: the paths that `KernelNotices.lean` and `KernelServes.lean` speak about exist, for the kernel in the finished file.

  `kernel_comes`: from the first instruction on that the loader starts, on every path, the machine gets to a state from which, for ever, all holds that `kernel_serves` in KernelServes.lean says, and besides `Comes` (in Comes.lean):
    a first program runs; from every state that the machine gets to later there is a path to a program, or to the kernel's end; and after every interrupt and every system call there is a path to every process that isn't ended by it, awake or asleep, with a bound for the number of times that `user` is entered on the way.
  `Opt.kernel_comes`: the same with CompCert's optimizations.  `Notices.comes`, `Serves.mail_comes`, `Serves.birth_comes`: what this gives together with the others.

  `kernel_word`, `Opt.kernel_word`: an example, on which all these theorems are about something: on every path the machine gets to a state from which there is a run on which one program sends another one a word, and that one finds it (`Arrives` in Arrives.lean).

  What stays outside: see KernelTlb.lean.
  This file depends on code under INRIA's non-commercial license (see ../README.md).
-/
import KernelServes
import Arrives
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
/-- **Programs do run again, on the kernel in the finished file**, from the first instruction that the loader starts, for ever, on a processor that remembers translations -/
theorem kernel_comes (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (H : AtEntry spots front book frontBytes bootBytes text img s) : ∃ s', Early.run 15 s = some s' ∧ s'.long ∧
    TLeads (fun t0 => @WorksT spots.stop (OneCpu.tabs (StartUp.after book s.x.p.st.mem)) img (spots.u spots_fine) (spots.y spots_fine) t0 ∧ @Notices spots.stop (OneCpu.tabs (StartUp.after book s.x.p.st.mem)) img (spots.u spots_fine) t0 ∧
      @Serves spots.stop (spots.u spots_fine) t0 ∧ @Comes spots.stop (spots.u spots_fine) t0 ∧ t0.x.p.port.wire = s.x.p.port.wire) ⟨s'.x, since s 15⟩ := by
  obtain ⟨s', r, l, _, I, p, m⟩ := H.front_ front_fine book_fine front_is
  refine ⟨s', r, l, ?_⟩
  rw [← p, ← m]
  exact (begun hi I ⟨15, s', Nat.le_refl _, r, rfl⟩ (since_tab H.tab)).imp fun _ q => ⟨@Begun.works spots.stop _ _ _ _ _ _ _ _ q.1, @Begun.notices _ _ _ _ _ _ _ _ spots.stop q.1, @Begun.serves _ _ _ _ _ _ _ _ spots.stop q.1, @Begun.comes _ _ _ _ _ _ _ _ spots.stop q.1, q.2⟩
/-- ... and compiled with CompCert's optimizations -/
theorem Opt.kernel_comes (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (H : AtEntry Opt.spots Opt.front Opt.book Opt.frontBytes Opt.bootBytes Opt.text img s) : ∃ s', Early.run 15 s = some s' ∧ s'.long ∧
    TLeads (fun t0 => @WorksT Opt.spots.stop (OneCpu.tabs (StartUp.after Opt.book s.x.p.st.mem)) img (Opt.spots.u Opt.spots_fine) (Opt.spots.y Opt.spots_fine) t0 ∧ @Notices Opt.spots.stop (OneCpu.tabs (StartUp.after Opt.book s.x.p.st.mem)) img (Opt.spots.u Opt.spots_fine) t0 ∧
      @Serves Opt.spots.stop (Opt.spots.u Opt.spots_fine) t0 ∧ @Comes Opt.spots.stop (Opt.spots.u Opt.spots_fine) t0 ∧ t0.x.p.port.wire = s.x.p.port.wire) ⟨s'.x, since s 15⟩ := by
  obtain ⟨s', r, l, _, I, p, m⟩ := H.front_ Opt.front_fine Opt.book_fine Opt.front_is
  refine ⟨s', r, l, ?_⟩
  rw [← p, ← m]
  exact (Opt.begun hi I ⟨15, s', Nat.le_refl _, r, rfl⟩ (since_tab H.tab)).imp fun _ q => ⟨@Begun.works Opt.spots.stop _ _ _ _ _ _ _ _ q.1, @Begun.notices _ _ _ _ _ _ _ _ Opt.spots.stop q.1, @Begun.serves _ _ _ _ _ _ _ _ Opt.spots.stop q.1, @Begun.comes _ _ _ _ _ _ _ _ Opt.spots.stop q.1, q.2⟩
/-- **A message can arrive, on the kernel in the finished file**: from the first instruction that the loader starts, on every path, the machine gets to a state from which there is a run on which one program starts another one and sends it the first word of its image, and that one runs and finds it, on a processor that remembers translations -/
theorem kernel_word (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (H : AtEntry spots front book frontBytes bootBytes text img s) : ∃ s', Early.run 15 s = some s' ∧ s'.long ∧ TLeads (fun t0 => @Arrives spots.stop img (spots.u spots_fine) t0) ⟨s'.x, since s 15⟩ := by
  obtain ⟨s', r, l, _, I, _, _⟩ := H.front_ front_fine book_fine front_is
  exact ⟨s', r, l, (begun hi I ⟨15, s', Nat.le_refl _, r, rfl⟩ (since_tab H.tab)).imp fun _ q => @Begun.word_arrives _ _ _ _ _ _ _ _ spots.stop q.1⟩
/-- ... and compiled with CompCert's optimizations -/
theorem Opt.kernel_word (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (H : AtEntry Opt.spots Opt.front Opt.book Opt.frontBytes Opt.bootBytes Opt.text img s) : ∃ s', Early.run 15 s = some s' ∧ s'.long ∧ TLeads (fun t0 => @Arrives Opt.spots.stop img (Opt.spots.u Opt.spots_fine) t0) ⟨s'.x, since s 15⟩ := by
  obtain ⟨s', r, l, _, I, _, _⟩ := H.front_ Opt.front_fine Opt.book_fine Opt.front_is
  exact ⟨s', r, l, (Opt.begun hi I ⟨15, s', Nat.le_refl _, r, rfl⟩ (since_tab H.tab)).imp fun _ q => @Begun.word_arrives _ _ _ _ _ _ _ _ Opt.spots.stop q.1⟩
end
end KernelRuns
#print axioms KernelRuns.kernel_comes
#print axioms KernelRuns.Opt.kernel_comes
#print axioms KernelRuns.kernel_word
#print axioms KernelRuns.Opt.kernel_word
