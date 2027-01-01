-- SPDX-License-Identifier: LicenseRef-INRIA-CompCert
/-
  The kernel in the finished file, for all programs whatsoever, **with its notes about who has knocked**: `kernel_noted`, from the first instruction that the loader starts, for every image.

  `KernelKnocks.lean` has what the kernel does in each call, and that an answer is true, in terms of Trap.lean.  Here the notes are a part of the machine with processes, next to registers, memory and windows, so that one can reason about programs that knock:
    * `Noting`: from every moment on at which a program runs, on every run, steps of `NAct` (Notes.lean) lead from all processes and notes as they are in the bytes of the memory to all processes and notes as they are later;
    * `Heard`: **no knock is lost.**  If the process `c` is noted at `q` in one moment, then it is in every later one; or on the way `q` has asked and was told, with the bit of `c` in the answer; or `q` was over, or a stranger.
    * `Sincere`: **nobody knocks in the name of somebody else.**  If `c` is noted at `q` in a later moment and wasn't in the first one, then `c` itself has knocked at `q` on the way; or `q` was a stranger.
  Nothing is asked of the programs, neither of `c` nor of the others.
  This file depends on code under INRIA's non-commercial license (see ../README.md).
-/
import KernelOpen
open Evaluate MIR.Cl MIR.Cl.KernelMain MIR.Calls.Paging MIR.Calls.Paging.Process
open CompCert4Lean CompCert4Lean.Common
open Machine PlainCalls
open StartUp (Full)
open TlbBytes (TFull TLeads now)
open Trap.Entry.UserCode (ULay)
open Many (NAct NActs Notes Told Knocking Strange)
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option autoImplicit false
set_option linter.deprecated false
namespace KernelRuns
/-- from every moment on at which a program runs: `AnyNoted` in OpenRuns.lean -/
def Noting [End] (u : ULay) (t0 : TFull) : Prop := ∀ {n t}, RunsT u t0 n t → t.x.p.prog.isSome → n < 2 ^ 64 → AnyNoted u t n
/-- **No knock is lost**: in `t` the bit of `c` is in the notes of `q`, in the bytes of the memory; `t'` is any later moment at which a program runs -/
def Heard [End] (u : ULay) (t0 : TFull) : Prop := ∀ {n t n' t' q c}, RunsT u t0 n t → t.x.p.prog.isSome → Obey u t n' t' → n + n' < 2 ^ 64 → t'.x.p.prog.isSome → (notesAt u t.x.p q).testBit c = true →
  (notesAt u t'.x.p q).testBit c = true ∨ ∃ l1 N1 B1 e N2 B2 l2, NActs (netAt u t.x.p) (notesAt u t.x.p) l1 N1 B1 ∧ NAct N1 B1 q e N2 B2 ∧ NActs N2 B2 l2 (netAt u t'.x.p) (notesAt u t'.x.p) ∧ (B1 q).testBit c = true ∧ Told N1 B1 q N2
/-- **Nobody knocks in the name of somebody else** -/
def Sincere [End] (u : ULay) (t0 : TFull) : Prop := ∀ {n t n' t' q c}, RunsT u t0 n t → t.x.p.prog.isSome → Obey u t n' t' → n + n' < 2 ^ 64 → t'.x.p.prog.isSome → (notesAt u t'.x.p q).testBit c = true →
  (notesAt u t.x.p q).testBit c = true ∨ ∃ l1 N1 B1 x e N2 B2 l2, NActs (netAt u t.x.p) (notesAt u t.x.p) l1 N1 B1 ∧ NAct N1 B1 x e N2 B2 ∧ NActs N2 B2 l2 (netAt u t'.x.p) (notesAt u t'.x.p) ∧ (x = c ∧ Knocking N1 c q ∨ x = q ∧ Strange N1 q)
section
variable {img : Nat → Nat} {u : ULay} {t0 : TFull}
theorem Noting.heard [End] (A : Noting u t0) : Heard u t0 := fun R h O big h' b => by
  obtain ⟨es, a, _⟩ := (A R h (by omega)).runs O big h'
  exact a.heard b
theorem Noting.sincere [End] (A : Noting u t0) : Sincere u t0 := fun R h O big h' b => by
  obtain ⟨es, a, _⟩ := (A R h (by omega)).runs O big h'
  exact a.honest b
variable {s : Early.State}
/-- **The kernel in the finished file with its notes, for every image**, from the first instruction that the loader starts, on a processor that remembers translations -/
theorem kernel_noted (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (H : AtEntry spots front book frontBytes bootBytes text img s) : ∃ s', Early.run 15 s = some s' ∧ s'.long ∧
    TLeads (fun t0 => @WorksT spots.stop (OneCpu.tabs (StartUp.after book s.x.p.st.mem)) img (spots.u spots_fine) (spots.y spots_fine) t0 ∧ @Noting spots.stop (spots.u spots_fine) t0 ∧ @Heard spots.stop (spots.u spots_fine) t0 ∧ @Sincere spots.stop (spots.u spots_fine) t0 ∧ t0.x.p.port.wire = s.x.p.port.wire) ⟨s'.x, since s 15⟩ := by
  obtain ⟨s', r, l, _, I, p, m⟩ := H.front_ front_fine book_fine front_is
  refine ⟨s', r, l, ?_⟩
  rw [← p, ← m]
  refine (begun hi I ⟨15, s', Nat.le_refl _, r, rfl⟩ (since_tab H.tab)).imp fun _ q => ?_
  have A : @Noting spots.stop (spots.u spots_fine) _ := fun {n t} R h big => @Begun.noted _ _ _ _ _ _ _ _ _ _ spots.stop q.1 R h big
  exact ⟨@Begun.works spots.stop _ _ _ _ _ _ _ _ q.1, A, @Noting.heard _ _ spots.stop A, @Noting.sincere _ _ spots.stop A, q.2⟩
/-- ... and compiled with CompCert's optimizations -/
theorem Opt.kernel_noted (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (H : AtEntry Opt.spots Opt.front Opt.book Opt.frontBytes Opt.bootBytes Opt.text img s) : ∃ s', Early.run 15 s = some s' ∧ s'.long ∧
    TLeads (fun t0 => @WorksT Opt.spots.stop (OneCpu.tabs (StartUp.after Opt.book s.x.p.st.mem)) img (Opt.spots.u Opt.spots_fine) (Opt.spots.y Opt.spots_fine) t0 ∧ @Noting Opt.spots.stop (Opt.spots.u Opt.spots_fine) t0 ∧ @Heard Opt.spots.stop (Opt.spots.u Opt.spots_fine) t0 ∧ @Sincere Opt.spots.stop (Opt.spots.u Opt.spots_fine) t0 ∧ t0.x.p.port.wire = s.x.p.port.wire) ⟨s'.x, since s 15⟩ := by
  obtain ⟨s', r, l, _, I, p, m⟩ := H.front_ Opt.front_fine Opt.book_fine Opt.front_is
  refine ⟨s', r, l, ?_⟩
  rw [← p, ← m]
  refine (Opt.begun hi I ⟨15, s', Nat.le_refl _, r, rfl⟩ (since_tab H.tab)).imp fun _ q => ?_
  have A : @Noting Opt.spots.stop (Opt.spots.u Opt.spots_fine) _ := fun {n t} R h big => @Begun.noted _ _ _ _ _ _ _ _ _ _ Opt.spots.stop q.1 R h big
  exact ⟨@Begun.works Opt.spots.stop _ _ _ _ _ _ _ _ q.1, A, @Noting.heard _ _ Opt.spots.stop A, @Noting.sincere _ _ Opt.spots.stop A, q.2⟩
end
end KernelRuns
#print axioms KernelRuns.kernel_noted
#print axioms KernelRuns.Opt.kernel_noted
