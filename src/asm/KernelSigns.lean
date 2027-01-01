-- SPDX-License-Identifier: LicenseRef-INRIA-CompCert
/-
  Who has sent a message, for the kernel in the finished file, and for **every image**: `kernel_signs`, from the first instruction that the loader starts.

  A message is words, and whoever sends it writes into them what it likes.  With system call 11 a program asks the kernel who has used its window since it has opened it.  Nothing is asked of the programs here, neither of the one that sends nor of the others.
    * `Serves` (in Serves.lean) has the call itself: `tells` (the answer is the kernel's note about the window, `signer`), `signs` (after a message of `q` this note is `q`), `signed` (it stays as long as the receiver doesn't run), `unsigned` (while the window is open it is 16);
    * `Truthful`: what the program is told is true, in terms of what has happened in `Trap.lean`: if the answer is a number, then this process has used the window, and nothing has happened to the window since; if it is 16, then nobody has used it since it was opened, or since the program began;
    * `Honest`: the same on the machine with processes and strangers of `Pact.lean`: if the answer would now be `q`, then it would have been so at an earlier moment `t`, or `q` itself has sent a message into the open window in between, or the receiver was itself a stranger at some moment.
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
open Many (Act Acts Strange)
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option autoImplicit false
set_option linter.deprecated false
namespace KernelRuns
/-- **What a program is told about the sender of a message is true.**  In `t` the program `q` asks with 11 in rax, and `t'` is a later moment at which it hasn't run again, and some program runs; `regOf u t'.x.p q 0` is the answer that it will find.  `m` is the state of Trap.lean that the machine shows in `t` -/
def Truthful [End] (X : X86.PMem) (img : Nat → Nat) (u : ULay) (t0 : TFull) : Prop := ∀ {t t' : TFull} {q : Nat}, Asked u t0 t t' q 11 (· = q) → regOf u t'.x.p q 0 ≤ 16 ∧ ∃ m, Shown u t.x.p m ∧ Trap.Reached 0 X (Trap.image 0 img) m ∧
  (regOf u t'.x.p q 0 < 16 → ∃ sa sb, Trap.Reached 0 X (Trap.image 0 img) sa ∧ Trap.Step 0 sa (.trap 0) sb ∧ Trap.Mails 0 (regOf u t'.x.p q 0) q sa (.trap 0) sb ∧ Trap.Untouched 0 q sb m) ∧
  (regOf u t'.x.p q 0 = 16 → ∃ sb, ((∃ sa, Trap.Reached 0 X (Trap.image 0 img) sa ∧ Trap.Step 0 sa (.trap 0) sb ∧ Trap.Opens 0 q sa (.trap 0) sb) ∨ Trap.Newborn 0 X (Trap.image 0 img) sb q) ∧ Trap.Untouched 0 q sb m)
/-- **Nobody can pretend to be somebody else**, whoever the programs are.  In `t` a program runs, and in `t'`, later on any run.  There the process `c` would be told that `q` has used its window.  Then it would have been told that in `t`; or there are steps of `Act` from `t` to `t'` in one of which `q` itself sends a message into the open window of `c`, or before one of which it isn't
    known how `c` itself goes on -/
def Honest [End] (u : ULay) (t0 : TFull) : Prop := ∀ {n t}, RunsT u t0 n t → t.x.p.prog.isSome → ∀ {n' t'}, Obey u t n' t' → n + n' < 2 ^ 64 → t'.x.p.prog.isSome → ∀ {c q T'}, netAt u t'.x.p c = some T' → T'.sender = q → q < 16 →
  (∃ T, netAt u t.x.p c = some T ∧ T.sender = q) ∨ ∃ l1 N1 x e N2 l2, Acts (netAt u t.x.p) l1 N1 ∧ Act N1 x e N2 ∧ Acts N2 l2 (netAt u t'.x.p) ∧ (x = q ∧ Many.Comes N1 q N2 c ∨ x = c ∧ Strange N1 c)
section
variable {img : Nat → Nat} {u : ULay} {t0 : TFull}
theorem Begun.truthful [End] {cf : Config.CompilerConfig} {N : Nat} {p : X86.Asm.program} {X : X86.PMem} {y : Trap.Entry.Port.PLay} (Bg : Begun cf N img p X u y t0) : Truthful X img u t0 := fun {t t' q} A => by
  obtain ⟨m, m1, m', Sh, Rc, r, low, nr, st, Sh', Aw⟩ := Bg.asked A (by decide)
  have l1 := (Trap.trap_keeps Rc r.1 (.inr (Trap.goes_on low (by omega))) st).1
  rw [(Sh'.stays (Rc.next st) l1 (Aw q rfl)).2.1 0 (by decide)]
  obtain ⟨a, b, c⟩ := Trap.sender_true Rc r low st nr
  exact ⟨a, m, Sh, Rc, b, c⟩
theorem Anybody.honest [End] (A : Anybody img u t0) : Honest u t0 := fun {n t} R h {n' t'} O big h' {c q T'} e s lt => by
  obtain ⟨es, a, _⟩ := (A.later R h).runs O big h'
  exact a.signs lt e s
variable {s : Early.State}
/-- **Who has sent a message, for the kernel in the finished file and every image**, from the first instruction that the loader starts, for ever, on a processor that remembers translations -/
theorem kernel_signs (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (H : AtEntry spots front book frontBytes bootBytes text img s) : ∃ s', Early.run 15 s = some s' ∧ s'.long ∧
    TLeads (fun t0 => @WorksT spots.stop (OneCpu.tabs (StartUp.after book s.x.p.st.mem)) img (spots.u spots_fine) (spots.y spots_fine) t0 ∧ @Serves spots.stop (spots.u spots_fine) t0 ∧ @Anybody spots.stop img (spots.u spots_fine) t0 ∧
      @Truthful spots.stop (OneCpu.tabs (StartUp.after book s.x.p.st.mem)) img (spots.u spots_fine) t0 ∧ @Honest spots.stop (spots.u spots_fine) t0 ∧ t0.x.p.port.wire = s.x.p.port.wire) ⟨s'.x, since s 15⟩ := by
  obtain ⟨s', r, l, _, I, p, m⟩ := H.front_ front_fine book_fine front_is
  refine ⟨s', r, l, ?_⟩
  rw [← p, ← m]
  exact (begun hi I ⟨15, s', Nat.le_refl _, r, rfl⟩ (since_tab H.tab)).imp fun _ q => ⟨@Begun.works spots.stop _ _ _ _ _ _ _ _ q.1, @Begun.serves _ _ _ _ _ _ _ _ spots.stop q.1, @Begun.anybody _ _ _ spots.stop _ _ _ _ _ q.1,
    @Begun.truthful _ _ _ spots.stop _ _ _ _ _ q.1, @Anybody.honest _ _ _ spots.stop (@Begun.anybody _ _ _ spots.stop _ _ _ _ _ q.1), q.2⟩
/-- ... and compiled with CompCert's optimizations -/
theorem Opt.kernel_signs (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (H : AtEntry Opt.spots Opt.front Opt.book Opt.frontBytes Opt.bootBytes Opt.text img s) : ∃ s', Early.run 15 s = some s' ∧ s'.long ∧
    TLeads (fun t0 => @WorksT Opt.spots.stop (OneCpu.tabs (StartUp.after Opt.book s.x.p.st.mem)) img (Opt.spots.u Opt.spots_fine) (Opt.spots.y Opt.spots_fine) t0 ∧ @Serves Opt.spots.stop (Opt.spots.u Opt.spots_fine) t0 ∧ @Anybody Opt.spots.stop img (Opt.spots.u Opt.spots_fine) t0 ∧
      @Truthful Opt.spots.stop (OneCpu.tabs (StartUp.after Opt.book s.x.p.st.mem)) img (Opt.spots.u Opt.spots_fine) t0 ∧ @Honest Opt.spots.stop (Opt.spots.u Opt.spots_fine) t0 ∧ t0.x.p.port.wire = s.x.p.port.wire) ⟨s'.x, since s 15⟩ := by
  obtain ⟨s', r, l, _, I, p, m⟩ := H.front_ Opt.front_fine Opt.book_fine Opt.front_is
  refine ⟨s', r, l, ?_⟩
  rw [← p, ← m]
  exact (Opt.begun hi I ⟨15, s', Nat.le_refl _, r, rfl⟩ (since_tab H.tab)).imp fun _ q => ⟨@Begun.works Opt.spots.stop _ _ _ _ _ _ _ _ q.1, @Begun.serves _ _ _ _ _ _ _ _ Opt.spots.stop q.1, @Begun.anybody _ _ _ Opt.spots.stop _ _ _ _ _ q.1,
    @Begun.truthful _ _ _ Opt.spots.stop _ _ _ _ _ q.1, @Anybody.honest _ _ _ Opt.spots.stop (@Begun.anybody _ _ _ Opt.spots.stop _ _ _ _ _ q.1), q.2⟩
end
end KernelRuns
#print axioms KernelRuns.kernel_signs
#print axioms KernelRuns.Opt.kernel_signs
