-- SPDX-License-Identifier: LicenseRef-INRIA-CompCert
/-
  A window that only one program can use, for the kernel in the finished file, and for **every image**: `kernel_admits`, from the first instruction that the loader starts.

  A window takes one message and is closed then; so if everybody may use it, the one that is faster gets it, and a program that is waited for may be refused again and again.  With system call 14 a program says who may use its window from now on, and the kernel refuses all others.
    * `Serves` (in Serves.lean) has the calls themselves, in the bytes of the memory: `admits` (what the kernel's note about it, `allowed`, is after the call), `admitted` (no other program can change that), `refuses` (a message from somebody else is refused: 5), `kept` (as long as neither the process nor the one that it has named runs, its window is as it was, whatever the others do);
      and `arrives` (a message from the one that may use the window arrives, if the window is open and the addresses are good);
    * `HeardFirst`: **the one that is waited for is heard at its first try**, in terms of what has happened in Trap.lean: the process has said that only `c` may use its window, then it has opened it; since then anything has happened, but the process hasn't changed that, and `c` hasn't used the window yet.  Now `c` sends, and the answer is 0.
  Nothing is asked of the other programs, and nothing but that of these two.  That all of this can happen is `admitted_there` in Served.lean.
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
/-- **Whoever is waited for is heard at the first try.**  In `t` the program `c` sends a message (3 in rax) to the process `q`, and `t'` is a later moment at which `c` hasn't run again, and some program runs; `m` is the state of Trap.lean that the machine shows in `t`.
    Somewhere before, `q` has said that only `c` may use its window (from `s0` to `s1`) and has left it at that; then it has opened its window (from `s2` to `s3`); and since then `q` has waited for `c` (`Expects`: nothing is asked of the others, and `q` may also compute and sleep).  The message isn't longer than the window, and can be read and written.  Then the answer is 0: it has arrived -/
def HeardFirst [End] (X : X86.PMem) (img : Nat → Nat) (u : ULay) (t0 : TFull) : Prop := ∀ {t t' : TFull} {q c : Nat}, Asked u t0 t t' c 3 (· = c) → (t.x.p.st.g rdi).toNat = q → q ≠ c → c < 16 → ∃ m, Shown u t.x.p m ∧ Trap.Reached 0 X (Trap.image 0 img) m ∧
  ∀ {s0 s1 s2 s3}, Trap.Reached 0 X (Trap.image 0 img) s0 → Trap.Step 0 s0 (.trap 0) s1 → Trap.Admits 0 q c s0 (.trap 0) s1 → Trap.Unadmitted 0 q s1 s2 → Trap.Step 0 s2 (.trap 0) s3 → Trap.Opens 0 q s2 (.trap 0) s3 → Trap.Expects 0 q c s3 m →
    0 < (t.x.p.st.g rdx).toNat → (t.x.p.st.g rdx).toNat ≤ s2.r 4 → (t.x.p.st.g rsi).toNat % 8 = 0 → (t.x.p.st.g rsi).toNat < 2 ^ 47 → (∀ i, i < (t.x.p.st.g rdx).toNat → sight u t.x.p c ((t.x.p.st.g rsi).toNat + 8 * i) ≠ none) →
    (∀ i, i < (t.x.p.st.g rdx).toNat → sight u t.x.p q (s2.r 5 + 8 * i) .write ≠ none) → regOf u t'.x.p c 0 = 0
section
variable {img : Nat → Nat} {u : ULay} {t0 : TFull}
theorem Begun.heard_first [End] {cf : Config.CompilerConfig} {N : Nat} {p : X86.Asm.program} {X : X86.PMem} {y : Trap.Entry.Port.PLay} (Bg : Begun cf N img p X u y t0) : HeardFirst X img u t0 := fun {t t' q c} A to ne hc => by
  obtain ⟨m, m1, m', Sh, Rc, r, low, nr, st, Sh', Aw⟩ := Bg.asked A (by decide)
  have l1 := (Trap.trap_keeps Rc r.1 (.inr (Trap.goes_on low (by omega))) st).1
  refine ⟨m, Sh, Rc, fun {s0 s1 s2 s3} R0 H1 M W1 H2 O W n0 n1 al hv rd wr => ?_⟩
  rw [(Sh'.stays (Rc.next st) l1 (Aw c rfl)).2.1 0 (by decide)]
  rw [Sh.reg rdx] at n0 n1 rd wr
  rw [Sh.reg rsi] at al hv rd
  have to : m.r 5 = q := (Sh.reg rdi).symm.trans to
  have lq : live 0 m.h q := by
    obtain ⟨R2, l2, _⟩ := W1.keeps (R0.next H1) (Trap.ends_itself R0 M.2.1.1 H1 M.stays).1
    have l3 := (Trap.ends_itself R2 l2 H2 O.stays).1
    exact (Trap.stays_open W (R2.next H2) l3 hc (((Trap.keeper_step R2 l2 H2 O.stays).2 fun c' M' => by have := M'.2.2.1; have := O.2.2.1; omega).trans (((Trap.Unadmitted.keeps W1 (R0.next H1) (Trap.ends_itself R0 M.2.1.1 H1 M.stays).1).2.2).trans ((Trap.keeper_step R0 M.2.1.1 H1 M.stays).1 c M)))).2.1
  exact Trap.heard_at_last R0 ne hc H1 M W1 H2 O W r low st nr to n0 n1 al hv (fun i hi => Sh.sees_ r.1 _ _ ▸ rd i hi) fun i hi => Sh.sees_ lq _ _ ▸ wr i hi
variable {s : Early.State}
/-- **A window that only one program can use, for the kernel in the finished file and every image**, from the first instruction that the loader starts, for ever, on a processor that remembers translations -/
theorem kernel_admits (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (H : AtEntry spots front book frontBytes bootBytes text img s) : ∃ s', Early.run 15 s = some s' ∧ s'.long ∧
    TLeads (fun t0 => @WorksT spots.stop (OneCpu.tabs (StartUp.after book s.x.p.st.mem)) img (spots.u spots_fine) (spots.y spots_fine) t0 ∧ @Serves spots.stop (spots.u spots_fine) t0 ∧
      @HeardFirst spots.stop (OneCpu.tabs (StartUp.after book s.x.p.st.mem)) img (spots.u spots_fine) t0 ∧ t0.x.p.port.wire = s.x.p.port.wire) ⟨s'.x, since s 15⟩ := by
  obtain ⟨s', r, l, _, I, p, m⟩ := H.front_ front_fine book_fine front_is
  refine ⟨s', r, l, ?_⟩
  rw [← p, ← m]
  exact (begun hi I ⟨15, s', Nat.le_refl _, r, rfl⟩ (since_tab H.tab)).imp fun _ q => ⟨@Begun.works spots.stop _ _ _ _ _ _ _ _ q.1, @Begun.serves _ _ _ _ _ _ _ _ spots.stop q.1, @Begun.heard_first _ _ _ spots.stop _ _ _ _ _ q.1, q.2⟩
/-- ... and compiled with CompCert's optimizations -/
theorem Opt.kernel_admits (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (H : AtEntry Opt.spots Opt.front Opt.book Opt.frontBytes Opt.bootBytes Opt.text img s) : ∃ s', Early.run 15 s = some s' ∧ s'.long ∧
    TLeads (fun t0 => @WorksT Opt.spots.stop (OneCpu.tabs (StartUp.after Opt.book s.x.p.st.mem)) img (Opt.spots.u Opt.spots_fine) (Opt.spots.y Opt.spots_fine) t0 ∧ @Serves Opt.spots.stop (Opt.spots.u Opt.spots_fine) t0 ∧
      @HeardFirst Opt.spots.stop (OneCpu.tabs (StartUp.after Opt.book s.x.p.st.mem)) img (Opt.spots.u Opt.spots_fine) t0 ∧ t0.x.p.port.wire = s.x.p.port.wire) ⟨s'.x, since s 15⟩ := by
  obtain ⟨s', r, l, _, I, p, m⟩ := H.front_ Opt.front_fine Opt.book_fine Opt.front_is
  refine ⟨s', r, l, ?_⟩
  rw [← p, ← m]
  exact (Opt.begun hi I ⟨15, s', Nat.le_refl _, r, rfl⟩ (since_tab H.tab)).imp fun _ q => ⟨@Begun.works Opt.spots.stop _ _ _ _ _ _ _ _ q.1, @Begun.serves _ _ _ _ _ _ _ _ Opt.spots.stop q.1, @Begun.heard_first _ _ _ Opt.spots.stop _ _ _ _ _ q.1, q.2⟩
end
end KernelRuns
#print axioms KernelRuns.kernel_admits
#print axioms KernelRuns.Opt.kernel_admits
