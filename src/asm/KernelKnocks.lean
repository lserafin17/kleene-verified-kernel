-- SPDX-License-Identifier: LicenseRef-INRIA-CompCert
/-
  Knocking, for the kernel in the finished file, and for **every image**: `kernel_knocks`, from the first instruction that the loader starts.

  A message goes only into an open window, and the one that is faster gets it: whoever sends may be refused again and again, as often as others like.  A knock (system call 12) is never refused if the receiver is there, and the kernel keeps one bit for each pair of processes.  So nobody can keep a knock of
  somebody else from arriving, nor knock in his name.  Nothing is asked of the programs here, neither of those that knock nor of the others.
    * `Serves` (in Serves.lean) has the calls themselves, in the bytes of the memory: `knocks` (the answer is 0 if the other one is there), `knocked` (then the kernel's note about it, `knockers`, has the bit of the one that knocks), `waits` (the bit stays as long as the other one doesn't run), `heeds` (with system call 13 a program gets this note);
    * `Callers`: **what the program is told is exactly who has knocked** since it has asked the last time, or since it began, in terms of what has happened in `Trap.lean`: the answer has the bit of `c` if and only if the process `c` itself has knocked, and since then the program hasn't asked.
  That a knock wakes the receiver is `knock_wakes` in Trap.lean; `turn` in Turns.lean and Notices.lean says that it runs soon then.
  This file depends on code under INRIA's non-commercial license (see ../README.md).
-/
import KernelOpen
import KernelServes
open Evaluate MIR.Cl MIR.Cl.KernelMain MIR.Calls.Paging MIR.Calls.Paging.Process
open CompCert4Lean CompCert4Lean.Common
open Machine PlainCalls
open StartUp (Full)
open TlbBytes (TFull TLeads now)
open Trap.Entry.UserCode (ULay)
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option autoImplicit false
set_option linter.deprecated false
namespace KernelRuns
/-- **What a program is told about who has knocked is exactly what has happened.**  In `t` the program `q` asks with 13 in rax, and `t'` is a later moment at which it hasn't run again, and some program runs; `regOf u t'.x.p q 0` is the answer that it will find, 16 bits.  `m` is the state of Trap.lean that the machine shows in `t` -/
def Callers [End] (X : X86.PMem) (img : Nat → Nat) (u : ULay) (t0 : TFull) : Prop := ∀ {t t' : TFull} {q : Nat}, Asked u t0 t t' q 13 (· = q) → regOf u t'.x.p q 0 < 2 ^ 16 ∧ ∃ m, Shown u t.x.p m ∧ Trap.Reached 0 X (Trap.image 0 img) m ∧
  ∀ c, (regOf u t'.x.p q 0).testBit c = true ↔ ∃ sa sb, Trap.Reached 0 X (Trap.image 0 img) sa ∧ Trap.Step 0 sa (.trap 0) sb ∧ Trap.Knocks 0 c q sa (.trap 0) ∧ Trap.Unheeded 0 q sb m
section
variable {img : Nat → Nat} {u : ULay} {t0 : TFull}
theorem Begun.callers [End] {cf : Config.CompilerConfig} {N : Nat} {p : X86.Asm.program} {X : X86.PMem} {y : Trap.Entry.Port.PLay} (Bg : Begun cf N img p X u y t0) : Callers X img u t0 := fun {t t' q} A => by
  obtain ⟨m, m1, m', Sh, Rc, r, low, nr, st, Sh', Aw⟩ := Bg.asked A (by decide)
  have l1 := (Trap.trap_keeps Rc r.1 (.inr (Trap.goes_on low (by omega))) st).1
  rw [(Sh'.stays (Rc.next st) l1 (Aw q rfl)).2.1 0 (by decide)]
  obtain ⟨a, b⟩ := Trap.knock_true Rc r low st nr
  exact ⟨a, m, Sh, Rc, fun c => ⟨b c, fun ⟨sa, sb, h1, h2, h3, h4⟩ => Trap.hears_knock h1 h2 h3 h4 r low st nr⟩⟩
variable {s : Early.State}
/-- **Knocking, for the kernel in the finished file and every image**, from the first instruction that the loader starts, for ever, on a processor that remembers translations -/
theorem kernel_knocks (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (H : AtEntry spots front book frontBytes bootBytes text img s) : ∃ s', Early.run 15 s = some s' ∧ s'.long ∧
    TLeads (fun t0 => @WorksT spots.stop (OneCpu.tabs (StartUp.after book s.x.p.st.mem)) img (spots.u spots_fine) (spots.y spots_fine) t0 ∧ @Serves spots.stop (spots.u spots_fine) t0 ∧
      @Callers spots.stop (OneCpu.tabs (StartUp.after book s.x.p.st.mem)) img (spots.u spots_fine) t0 ∧ t0.x.p.port.wire = s.x.p.port.wire) ⟨s'.x, since s 15⟩ := by
  obtain ⟨s', r, l, _, I, p, m⟩ := H.front_ front_fine book_fine front_is
  refine ⟨s', r, l, ?_⟩
  rw [← p, ← m]
  exact (begun hi I ⟨15, s', Nat.le_refl _, r, rfl⟩ (since_tab H.tab)).imp fun _ q => ⟨@Begun.works spots.stop _ _ _ _ _ _ _ _ q.1, @Begun.serves _ _ _ _ _ _ _ _ spots.stop q.1, @Begun.callers _ _ _ spots.stop _ _ _ _ _ q.1, q.2⟩
/-- ... and compiled with CompCert's optimizations -/
theorem Opt.kernel_knocks (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (H : AtEntry Opt.spots Opt.front Opt.book Opt.frontBytes Opt.bootBytes Opt.text img s) : ∃ s', Early.run 15 s = some s' ∧ s'.long ∧
    TLeads (fun t0 => @WorksT Opt.spots.stop (OneCpu.tabs (StartUp.after Opt.book s.x.p.st.mem)) img (Opt.spots.u Opt.spots_fine) (Opt.spots.y Opt.spots_fine) t0 ∧ @Serves Opt.spots.stop (Opt.spots.u Opt.spots_fine) t0 ∧
      @Callers Opt.spots.stop (OneCpu.tabs (StartUp.after Opt.book s.x.p.st.mem)) img (Opt.spots.u Opt.spots_fine) t0 ∧ t0.x.p.port.wire = s.x.p.port.wire) ⟨s'.x, since s 15⟩ := by
  obtain ⟨s', r, l, _, I, p, m⟩ := H.front_ Opt.front_fine Opt.book_fine Opt.front_is
  refine ⟨s', r, l, ?_⟩
  rw [← p, ← m]
  exact (Opt.begun hi I ⟨15, s', Nat.le_refl _, r, rfl⟩ (since_tab H.tab)).imp fun _ q => ⟨@Begun.works Opt.spots.stop _ _ _ _ _ _ _ _ q.1, @Begun.serves _ _ _ _ _ _ _ _ Opt.spots.stop q.1, @Begun.callers _ _ _ Opt.spots.stop _ _ _ _ _ q.1, q.2⟩
end
end KernelRuns
#print axioms KernelRuns.kernel_knocks
#print axioms KernelRuns.Opt.kernel_knocks
