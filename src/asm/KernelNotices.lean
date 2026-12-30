-- SPDX-License-Identifier: LicenseRef-INRIA-CompCert
/-
  What a program notices when it runs on the kernel in the finished file.

  `kernel_notices`: from the first instruction on that the loader starts, on every path, the machine gets to a state from which, for ever, all holds that `kernel_remembers` in KernelTlb.lean says; and besides, for every program that runs at some moment and again at a later one, `Notices` (in Notices.lean):
    a device that interrupts it isn't noticed, but for time; it runs again at the 16th time that a program gets the processor, at the latest; a page that it gives back is gone; what it writes goes over the wire, and what it reads has come from there; what the kernel tells it about its children and its sleep is true;
    and its instructions don't change.  All of that is about bytes and registers of one machine, which decodes the kernel's instructions, walks through the page tables in its memory, and may use old entries of them.
  `Opt.kernel_notices`: the same with CompCert's optimizations.  `begun`, `Opt.begun`: the start-up code gets to the first instruction of compiled code.  There are such states, for every image: `loaded_there` in KernelStarts.lean.

  What stays outside: see KernelTlb.lean.
  This file depends on code under INRIA's non-commercial license (see ../README.md).
-/
import KernelTlb
import Notices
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
variable {img : Nat → Nat} {x : Full} {O : Trap.Entry.Tlb.Past}
/-- from `start64` to the first instruction of compiled code -/
theorem begun (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (H : InFile spots book bootBytes text img x) (nO : O (now x.p)) (tO : ∀ M, O M → KTab M) :
    TLeads (fun t0 => @Begun spots.stop Prototype.cfg 496 img (kernelAsm img) (OneCpu.tabs (StartUp.after book x.p.st.mem)) (spots.u spots_fine) (spots.y spots_fine) t0 ∧ t0.x.p.port.wire = x.p.port.wire) ⟨x, O⟩ :=
  linked_begun (cs := consts) spots_fine (@kernel_fair spots.stop img) (kernel_checks img) (okR_ok (loadableR img) (asm_is img)) (okR_ok (fitsR img) (asm_is img)) (by rw [heart_is]; exact okR_ok (gatesR img) (asm_is img)) (kernel_vars img) hi rom_low (text_is img) text_tidy book_fine boot_is joins H nO tO
/-- ... and compiled with CompCert's optimizations -/
theorem Opt.begun (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (H : InFile Opt.spots Opt.book Opt.bootBytes Opt.text img x) (nO : O (now x.p)) (tO : ∀ M, O M → KTab M) :
    TLeads (fun t0 => @Begun Opt.spots.stop Prototype.optimizedCfg 464 img (Opt.kernelAsm img) (OneCpu.tabs (StartUp.after Opt.book x.p.st.mem)) (Opt.spots.u Opt.spots_fine) (Opt.spots.y Opt.spots_fine) t0 ∧ t0.x.p.port.wire = x.p.port.wire) ⟨x, O⟩ :=
  linked_begun (cs := Opt.consts) Opt.spots_fine (@Opt.kernel_fair Opt.spots.stop img) (Opt.kernel_checks img) (okR_ok (Opt.loadableR img) (Opt.asm_is img)) (okR_ok (Opt.fitsR img) (Opt.asm_is img)) (by rw [heart_is]; exact okR_ok (Opt.gatesR img) (Opt.asm_is img)) (Opt.kernel_vars img) hi Opt.rom_low (Opt.text_is img) Opt.text_tidy Opt.book_fine Opt.boot_is Opt.joins H nO tO
end
section
variable {img : Nat → Nat} {s : Early.State}
/-- **What a program notices on the kernel in the finished file**, from the first instruction that the loader starts, for ever, on a processor that remembers translations: all of `WorksT`, and `Notices` -/
theorem kernel_notices (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (H : AtEntry spots front book frontBytes bootBytes text img s) : ∃ s', Early.run 15 s = some s' ∧ s'.long ∧
    TLeads (fun t0 => @WorksT spots.stop (OneCpu.tabs (StartUp.after book s.x.p.st.mem)) img (spots.u spots_fine) (spots.y spots_fine) t0 ∧ @Notices spots.stop (OneCpu.tabs (StartUp.after book s.x.p.st.mem)) img (spots.u spots_fine) t0 ∧
      t0.x.p.port.wire = s.x.p.port.wire) ⟨s'.x, since s 15⟩ := by
  obtain ⟨s', r, l, _, I, p, m⟩ := H.front_ front_fine book_fine front_is
  refine ⟨s', r, l, ?_⟩
  rw [← p, ← m]
  exact (begun hi I ⟨15, s', Nat.le_refl _, r, rfl⟩ (since_tab H.tab)).imp fun _ q => ⟨@Begun.works spots.stop _ _ _ _ _ _ _ _ q.1, @Begun.notices _ _ _ _ _ _ _ _ spots.stop q.1, q.2⟩
/-- ... and compiled with CompCert's optimizations -/
theorem Opt.kernel_notices (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (H : AtEntry Opt.spots Opt.front Opt.book Opt.frontBytes Opt.bootBytes Opt.text img s) : ∃ s', Early.run 15 s = some s' ∧ s'.long ∧
    TLeads (fun t0 => @WorksT Opt.spots.stop (OneCpu.tabs (StartUp.after Opt.book s.x.p.st.mem)) img (Opt.spots.u Opt.spots_fine) (Opt.spots.y Opt.spots_fine) t0 ∧ @Notices Opt.spots.stop (OneCpu.tabs (StartUp.after Opt.book s.x.p.st.mem)) img (Opt.spots.u Opt.spots_fine) t0 ∧
      t0.x.p.port.wire = s.x.p.port.wire) ⟨s'.x, since s 15⟩ := by
  obtain ⟨s', r, l, _, I, p, m⟩ := H.front_ Opt.front_fine Opt.book_fine Opt.front_is
  refine ⟨s', r, l, ?_⟩
  rw [← p, ← m]
  exact (Opt.begun hi I ⟨15, s', Nat.le_refl _, r, rfl⟩ (since_tab H.tab)).imp fun _ q => ⟨@Begun.works Opt.spots.stop _ _ _ _ _ _ _ _ q.1, @Begun.notices _ _ _ _ _ _ _ _ Opt.spots.stop q.1, q.2⟩
end
end KernelRuns
#print axioms KernelRuns.kernel_notices
#print axioms KernelRuns.Opt.kernel_notices
