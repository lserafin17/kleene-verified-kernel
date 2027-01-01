-- SPDX-License-Identifier: LicenseRef-INRIA-CompCert
/-
  The kernel in the finished file, for **all programs whatsoever**: `kernel_open`, from the first instruction that the loader starts, for every image.

  `KernelMany.lean` has the kernel as a machine with processes, if all programs are known.  Here nothing is asked of the programs in the image: as long as it is known how a process goes on, it does that; otherwise it is a stranger, which may do anything to itself, and to others only what `Act` in `Pact.lean` says.
    * `Anybody`: when the first program begins, there is one process, with its image; and from every moment on at which a program runs, on every run, steps of `Act` lead to all processes as they are in the bytes of the memory, and what is written and read there is what has gone over the wire (`Anyone` in OpenRuns.lean);
    * `Unharmed`: an example of what follows from a proof about one program: wherever a process is the second program of `Relay.lean`, it stays that for ever, with its code, at one of its instructions, whatever the other programs are and do, and whatever they send to it.
  Both hold for the kernel compiled without and with CompCert's optimizations.
  This file depends on code under INRIA's non-commercial license (see ../README.md).
-/
import KernelMany
import OpenRuns
open Evaluate MIR.Cl MIR.Cl.KernelMain MIR.Calls.Paging MIR.Calls.Paging.Process
open CompCert4Lean CompCert4Lean.Common
open Machine PlainCalls
open StartUp (Full)
open TlbBytes (TFull TLeads now)
open Trap.Entry.UserCode (ULay)
open Solo (first)
open Many (alone)
open Many.Relay (Serving)
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option autoImplicit false
set_option linter.deprecated false
namespace KernelRuns
/-- **All programs whatsoever, from the state `t0` on, for ever**: when the first program begins, there is one process, `q`, with what its image gives, and nothing has gone over the wire; and `Anyone` holds from every moment on at which a program runs -/
structure Anybody [End] (img : Nat → Nat) (u : ULay) (t0 : TFull) : Prop where
  first_ : ∀ {n k t}, Passes u Quiet t0 n k t → n < 2 ^ 64 → t.x.p.prog.isSome → ∃ q, q < 16 ∧ netAt u t.x.p = alone q (first img) ∧ t.x.p.port.wire = t0.x.p.port.wire
  later : ∀ {n t}, RunsT u t0 n t → t.x.p.prog.isSome → Anyone u t n
/-- **Nobody can harm the second program of Relay.lean**: if the process `c` is at one of its instructions at some moment, then it is there at every later one at which a program runs, on every run, with its code, and it is known how it goes on -/
def Unharmed [End] (u : ULay) (t0 : TFull) : Prop := ∀ {n t}, RunsT u t0 n t → t.x.p.prog.isSome → ∀ {c T}, netAt u t.x.p c = some T → Serving T →
  ∀ {n' t'}, Obey u t n' t' → n + n' < 2 ^ 64 → t'.x.p.prog.isSome → ∃ T', netAt u t'.x.p c = some T' ∧ Serving T' ∧ T'.v.Known
section
variable {img : Nat → Nat} {u : ULay} {t0 : TFull}
theorem Anybody.unharmed [End] (A : Anybody img u t0) : Unharmed u t0 := fun {n t} R h {c T} e S {n' t'} O big h' =>
  (A.later R h).keeps (I := fun N => ∃ T', N c = some T' ∧ Serving T' ∧ T'.v.Known) ⟨T, e, S, S.known⟩
    (fun F ⟨_, e, S, _⟩ a => Many.Relay.serves_on (Nat.le_refl _) F e S a) O big h'
theorem Begun.anybody [End] {cf : Config.CompilerConfig} {N : Nat} {p : X86.Asm.program} {X : X86.PMem} {y : Trap.Entry.Port.PLay} (Bg : Begun cf N img p X u y t0) : Anybody img u t0 where
  first_ := fun Q big h => by
    obtain ⟨q, E⟩ := Bg.everyone Q big h
    obtain ⟨_, _, _, _, _, e⟩ := Bg.first_view Q big h
    exact ⟨q, E.number, E.start, e⟩
  later := fun R h => Bg.anyone R h
variable {s : Early.State}
/-- **The kernel in the finished file, for every image**, whatever the programs in it are, from the first instruction that the loader starts, on a processor that remembers translations -/
theorem kernel_open (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (H : AtEntry spots front book frontBytes bootBytes text img s) : ∃ s', Early.run 15 s = some s' ∧ s'.long ∧
    TLeads (fun t0 => @WorksT spots.stop (OneCpu.tabs (StartUp.after book s.x.p.st.mem)) img (spots.u spots_fine) (spots.y spots_fine) t0 ∧ @Anybody spots.stop img (spots.u spots_fine) t0 ∧ @Unharmed spots.stop (spots.u spots_fine) t0 ∧ t0.x.p.port.wire = s.x.p.port.wire) ⟨s'.x, since s 15⟩ := by
  obtain ⟨s', r, l, _, I, p, m⟩ := H.front_ front_fine book_fine front_is
  refine ⟨s', r, l, ?_⟩
  rw [← p, ← m]
  exact (begun hi I ⟨15, s', Nat.le_refl _, r, rfl⟩ (since_tab H.tab)).imp fun _ q => ⟨@Begun.works spots.stop _ _ _ _ _ _ _ _ q.1, @Begun.anybody _ _ _ spots.stop _ _ _ _ _ q.1, @Anybody.unharmed _ _ _ spots.stop (@Begun.anybody _ _ _ spots.stop _ _ _ _ _ q.1), q.2⟩
/-- ... and compiled with CompCert's optimizations -/
theorem Opt.kernel_open (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (H : AtEntry Opt.spots Opt.front Opt.book Opt.frontBytes Opt.bootBytes Opt.text img s) : ∃ s', Early.run 15 s = some s' ∧ s'.long ∧
    TLeads (fun t0 => @WorksT Opt.spots.stop (OneCpu.tabs (StartUp.after Opt.book s.x.p.st.mem)) img (Opt.spots.u Opt.spots_fine) (Opt.spots.y Opt.spots_fine) t0 ∧ @Anybody Opt.spots.stop img (Opt.spots.u Opt.spots_fine) t0 ∧ @Unharmed Opt.spots.stop (Opt.spots.u Opt.spots_fine) t0 ∧ t0.x.p.port.wire = s.x.p.port.wire) ⟨s'.x, since s 15⟩ := by
  obtain ⟨s', r, l, _, I, p, m⟩ := H.front_ Opt.front_fine Opt.book_fine Opt.front_is
  refine ⟨s', r, l, ?_⟩
  rw [← p, ← m]
  exact (Opt.begun hi I ⟨15, s', Nat.le_refl _, r, rfl⟩ (since_tab H.tab)).imp fun _ q => ⟨@Begun.works Opt.spots.stop _ _ _ _ _ _ _ _ q.1, @Begun.anybody _ _ _ Opt.spots.stop _ _ _ _ _ q.1, @Anybody.unharmed _ _ _ Opt.spots.stop (@Begun.anybody _ _ _ Opt.spots.stop _ _ _ _ _ q.1), q.2⟩
end
end KernelRuns
#print axioms KernelRuns.kernel_open
#print axioms KernelRuns.Opt.kernel_open
