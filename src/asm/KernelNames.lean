-- SPDX-License-Identifier: LicenseRef-INRIA-CompCert
/-
  Names of processes, which are never used again, for the kernel in the finished file, and for **every image**: `kernel_names`, from the first instruction that the loader starts.

  The number of a process is given to another one when it is over.  So a program that remembers a number may talk to somebody else later, or take him for the one that it knows; and nobody tells it.  With system call 15 a program asks who the process with a number is, and learns its name;
  with system call 16 it hails the process with a name, which wakes up, and learns with system call 15 that it has been hailed, and by whom.
    * `Serves` (in Serves.lean) has the calls themselves, in the bytes of the memory: `who` (the answer is the name, and whether that one has hailed the program), `hails` (it is refused if nobody has this name), `titled` (the name stays as long as the process doesn't run);
    * `Names`, first part: **no name is used again**: if there is a process with the same number and the same name at two moments, and it isn't the last name of this number, then it has been there all the time in between, whatever anybody does;
    * `Names`, second part: **who is told that it has been hailed has been, by the one that has the name in the answer**, in terms of what has happened in `Trap.lean`: the answer is odd if and only if that process has hailed the program, and since then neither of the two has ended, nor has the program asked about it.
  Each number has 2^48 - 1 names (`Trap.Last`: the last one is given again and again).  If a million processes with the same number were started in each second, they would last for nine years.
  That all of this can happen is `hailer_there` in Served.lean; that the one that is hailed wakes is `hail_wakes` in Trap.lean.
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
/-- **Names are names.**  From the state `t0` on, for ever -/
structure Names [End] (X : X86.PMem) (img : Nat → Nat) (u : ULay) (t0 : TFull) : Prop where
  /-- **No name is used again.**  In `t`, and later in `t2`, a program runs, and there is a process with the number `x`, with the same name, which isn't the last one.  Then at every moment `t1` in between at which a program runs this process is there, and has this name -/
  once : ∀ {n t n1 k1 t1 n2 k2 t2 x}, RunsT u t0 n t → Passes u (Idle u fun _ => False) t n1 k1 t1 → Passes u (Idle u fun _ => False) t1 n2 k2 t2 → n + n1 + n2 < 2 ^ 64 → t.x.p.prog.isSome → t1.x.p.prog.isSome → t2.x.p.prog.isSome →
    Present u t.x.p x → Present u t2.x.p x → title u t2.x.p x = title u t.x.p x → ¬ Trap.Last (title u t.x.p x) → Present u t1.x.p x ∧ title u t1.x.p x = title u t.x.p x
  /-- **Nobody is taken for somebody else, and no hail is lost.**  In `t` the program `q` asks who the process `c` is (15 in rax, `c` in rdi), which is there, and `t'` is a later moment at which `q` hasn't run again, and some program runs; `regOf u t'.x.p q 0` is the answer that it will find.  `m` is the state of Trap.lean that the machine shows in `t` -/
  hailed : ∀ {t t' q c}, Asked u t0 t t' q 15 (· = q) → (t.x.p.st.g rdi).toNat = c → Present u t.x.p c → ∃ m, Shown u t.x.p m ∧ Trap.Reached 0 X (Trap.image 0 img) m ∧
    (regOf u t'.x.p q 0 % 2 = 1 ↔ ∃ sa sb, Trap.Reached 0 X (Trap.image 0 img) sa ∧ Trap.Step 0 sa (.trap 0) sb ∧ Trap.Hails 0 c q sa (.trap 0) sb ∧ Trap.Unasked 0 q c sb m)
/-- processes with different numbers have different names anyway -/
theorem title_number {u : ULay} {b b' : OneCpu.Proc} {q q' : Nat} (h : q < 16) (h' : q' < 16) (e : title u b q = title u b' q') : q = q' := by unfold title at e; omega
section
variable {img : Nat → Nat} {u : ULay} {t0 : TFull}
theorem Begun.names [End] {cf : Config.CompilerConfig} {N : Nat} {p : X86.Asm.program} {X : X86.PMem} {y : Trap.Entry.Port.PLay} (Bg : Begun cf N img p X u y t0) : Names X img u t0 where
  once := fun {n t n1 k1 t1 n2 k2 t2 x} R P1 P2 big h h1 h2 pr pr2 e nl => by
    obtain ⟨m, ma, Sh, Rc, Sha, acts, L⟩ := Bg.goes_ R P1 (by omega) h h1
    obtain ⟨mb, mc, Shb, Rb, Shc, acts2, L'⟩ := Bg.goes_ (P1.runs R) P2 (by omega) h1 h2
    have hx := pr.1
    have a := Trap.age_grows (x := x) L Rc hx
    have b := Trap.age_grows (x := x) L' Rb hx
    have ea : Trap.age 0 ma.h x = Trap.age 0 mb.h x := by unfold Trap.age; rw [← Sha.badge_ hx, ← Shb.badge_ hx]
    have t_ : title u t.x.p x = Trap.age 0 m.h x * 16 + x := by unfold title Trap.age; rw [Sh.badge_ hx]
    have t2_ : title u t2.x.p x = Trap.age 0 mc.h x * 16 + x := by unfold title Trap.age; rw [Shc.badge_ hx]
    have t1_ : title u t1.x.p x = Trap.age 0 mb.h x * 16 + x := by unfold title Trap.age; rw [Shb.badge_ hx]
    unfold Trap.Last at nl
    rw [t_] at nl e ⊢
    rw [t2_] at e
    rw [t1_]
    refine ⟨Classical.byContradiction fun c => ?_, by have := a.1; have := b.1; omega⟩
    have := b.2 (fun l => c ((Shb.there _).2 l)) ((Shc.there _).1 pr2) (by have := a.1; have := b.1; omega)
    have := a.1; omega
  hailed := fun {t t' q c} A to pr => by
    obtain ⟨m, m1, m', Sh, Rc, r, low, nr, st, Sh', Aw⟩ := Bg.asked A (by decide)
    have l1 := (Trap.trap_keeps Rc r.1 (.inr (Trap.goes_on low (by omega))) st).1
    rw [(Sh'.stays (Rc.next st) l1 (Aw q rfl)).2.1 0 (by decide)]
    have As : Trap.Asks_ 0 q c m (.trap 0) := ⟨rfl, r, nr, (Sh.reg rdi).symm.trans to, low, (Sh.there _).1 pr⟩
    refine ⟨m, Sh, Rc, fun o => Trap.hail_true Rc As st o, fun ⟨sa, sb, h1, h2, h3, h4⟩ => ?_⟩
    rw [Trap.hears_hail h1 h2 h3 h4 low st As]; omega
variable {s : Early.State}
/-- **Names of processes, and hailing, for the kernel in the finished file and every image**, from the first instruction that the loader starts, for ever, on a processor that remembers translations -/
theorem kernel_names (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (H : AtEntry spots front book frontBytes bootBytes text img s) : ∃ s', Early.run 15 s = some s' ∧ s'.long ∧
    TLeads (fun t0 => @WorksT spots.stop (OneCpu.tabs (StartUp.after book s.x.p.st.mem)) img (spots.u spots_fine) (spots.y spots_fine) t0 ∧ @Serves spots.stop (spots.u spots_fine) t0 ∧
      @Names spots.stop (OneCpu.tabs (StartUp.after book s.x.p.st.mem)) img (spots.u spots_fine) t0 ∧ t0.x.p.port.wire = s.x.p.port.wire) ⟨s'.x, since s 15⟩ := by
  obtain ⟨s', r, l, _, I, p, m⟩ := H.front_ front_fine book_fine front_is
  refine ⟨s', r, l, ?_⟩
  rw [← p, ← m]
  exact (begun hi I ⟨15, s', Nat.le_refl _, r, rfl⟩ (since_tab H.tab)).imp fun _ q => ⟨@Begun.works spots.stop _ _ _ _ _ _ _ _ q.1, @Begun.serves _ _ _ _ _ _ _ _ spots.stop q.1, @Begun.names _ _ _ spots.stop _ _ _ _ _ q.1, q.2⟩
/-- ... and compiled with CompCert's optimizations -/
theorem Opt.kernel_names (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (H : AtEntry Opt.spots Opt.front Opt.book Opt.frontBytes Opt.bootBytes Opt.text img s) : ∃ s', Early.run 15 s = some s' ∧ s'.long ∧
    TLeads (fun t0 => @WorksT Opt.spots.stop (OneCpu.tabs (StartUp.after Opt.book s.x.p.st.mem)) img (Opt.spots.u Opt.spots_fine) (Opt.spots.y Opt.spots_fine) t0 ∧ @Serves Opt.spots.stop (Opt.spots.u Opt.spots_fine) t0 ∧
      @Names Opt.spots.stop (OneCpu.tabs (StartUp.after Opt.book s.x.p.st.mem)) img (Opt.spots.u Opt.spots_fine) t0 ∧ t0.x.p.port.wire = s.x.p.port.wire) ⟨s'.x, since s 15⟩ := by
  obtain ⟨s', r, l, _, I, p, m⟩ := H.front_ Opt.front_fine Opt.book_fine Opt.front_is
  refine ⟨s', r, l, ?_⟩
  rw [← p, ← m]
  exact (Opt.begun hi I ⟨15, s', Nat.le_refl _, r, rfl⟩ (since_tab H.tab)).imp fun _ q => ⟨@Begun.works Opt.spots.stop _ _ _ _ _ _ _ _ q.1, @Begun.serves _ _ _ _ _ _ _ _ Opt.spots.stop q.1, @Begun.names _ _ _ Opt.spots.stop _ _ _ _ _ q.1, q.2⟩
end
end KernelRuns
#print axioms KernelRuns.kernel_names
#print axioms KernelRuns.Opt.kernel_names
