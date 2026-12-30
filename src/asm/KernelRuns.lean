-- SPDX-License-Identifier: LicenseRef-INRIA-CompCert
/-
  The running kernel as one given assembly program: the theorems of `KernelAsm.lean`, `WholeAsm.lean`
  and `WholeTlb.lean` without "if compilation succeeds".
  This file depends on code under INRIA's non-commercial license (see ../README.md).

  `kernelAsm img` is the program, for the image `img` of the first program, which starts at 0x400000
  (`KernelCompiled.lean`).  Every theorem of those three files that has the hypothesis `CompiledKernel …`
  applies to it, with `kernel_compiled img`; the most important ones are written out here.

  `Opt.kernelAsm img` is the same with CompCert's optimizations (`KernelCompiledOpt.lean`).

  Main theorems: `kernel_runs`, `kernel_runs_exit`, `machine_starts`, `machine_never_fails`, `machine_history`,
  and the same in the namespace `Opt`.
-/
import KernelCompiledOpt
import WholeTlb
open FailKAT
namespace KernelRuns
open Evaluate MIR.Cl MIR.Cl.KernelMain MIR MIR.Calls MIR.Calls.Paging MIR.Calls.Paging.Process
open MIR.Calls.Paging.Process.Trap.Entry (Cpu)
open MIR.Calls.Paging.Process.Trap.Entry.UserCode (ULay Phase Round Called)
open MIR.Calls.Paging.Process.Trap.Entry.Tlb (Past)
open CompCert4Lean CompCert4Lean.Common
open CompCert4Lean.Common.Events
open CompCert4Lean.Common.Behaviors (program_behaves)
open Prototype (cfg optimizedCfg)
variable {img : Nat → Nat} {X : X86.PMem} {U : World} {u : ULay}

/-- **The verified kernel in assembly, with no assumption about the compiler left.**  Let the programs in
    user mode do whatever the processor allows (`Lawful`).  Then the assembly program `kernelAsm img` has
    a behaviour, it starts as `Boots` says, and its every behaviour is a history of the running system: a
    finite one, at the end of which no program can run any more, and then exit code 0, or an infinite one. -/
theorem kernel_runs (law : Lawful X img U) (hi : ∀ i, i < 8192 → img i < 2 ^ 64) :
    (∃ beh, program_behaves (X86.Asm.semantics cfg (outer U) (kernelAsm img)) beh) ∧
    ∀ beh, program_behaves (X86.Asm.semantics cfg (outer U) (kernelAsm img)) beh → ∃ s0, Trap.Boots 0 X (Trap.image 0 img) pc s0 ∧
      ((∃ t s, beh = .Terminates t (I 0) ∧ Told X img U s0 t s ∧ s.c = 0) ∨ ∃ T, beh = .Reacts T ∧ ∀ n, Sofar X img U s0 ((List.range n).map T)) :=
  ⟨Behaviors.program_behaves_exists _, fun _ h => kernel_asm (kernel_compiled img) law hi (by decide) h⟩
/-- It ends only when every process has ended, and then all 256 frames are free. -/
theorem kernel_runs_exit (law : Lawful X img U) (hi : ∀ i, i < 8192 → img i < 2 ^ 64) {t r}
    (h : program_behaves (X86.Asm.semantics cfg (outer U) (kernelAsm img)) (.Terminates t r)) :
    r = I 0 ∧ ∃ s0 s, Trap.Boots 0 X (Trap.image 0 img) pc s0 ∧ Told X img U s0 t s ∧ (∀ q, ¬ live 0 s.h q) ∧ nfree 0 s.h = 256 :=
  kernel_asm_exit (kernel_compiled img) law hi (by decide) h
/-- The program can be started: it has an initial state. -/
theorem kernel_initial (hi : ∀ i, i < 8192 → img i < 2 ^ 64) : ∃ st, X86.Asm.initial_state (kernelAsm img) st := by
  have law := worldOf_lawful (fun _ => 0) img hi (fun _ _ => ([], 0))
  obtain ⟨⟨beh, h⟩, all⟩ := kernel_runs law hi
  obtain ⟨_, _, H⟩ := all beh h
  cases h with
  | program_runs s _ i _ => exact ⟨s, i⟩
  | program_goes_initially_wrong _ => rcases H with ⟨_, _, e, _⟩ | ⟨_, e, _⟩ <;> cases e

/-! ## The whole machine: this program, the machine code of `user`, and programs, on a processor that remembers translations -/
/-- **The machine gets going**: from the start of `kernelAsm img`, with the start-up code's page tables, and
    from any state `s0` in which `user` can be called, a state is reached in which a program runs. -/
theorem machine_starts (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (T : KTab X) {s0 : Cpu} (Cd : Called u s0) :
    ∃ b ofs m k s1 s' O, TWHist cfg (kernelAsm img) u img X [] (.call b ofs m k s1 s') O ∧ s'.mode = .user := by
  obtain ⟨st, i0⟩ := kernel_initial hi
  exact whole_starts (O := fun M => M = machine X 0 hempty) (kernel_compiled img) hi (by decide) T i0 (fun M e => ⟨_, e⟩) Cd
/-- **Nothing goes wrong**, neither in the compiled kernel nor in the machine code around it, whatever
    programs do, and whatever old translations the processor uses, for up to 2^64 calls of `user`. -/
theorem machine_never_fails (hi : ∀ i, i < 8192 → img i < 2 ^ 64) {l ws O r c}
    (H : TWHist cfg (kernelAsm img) u img X l ws O) (n : l.length ≤ 2 ^ 64) :
    ¬ TWStep cfg (Globalenvs.Genv.globalenv (kernelAsm img)) u img ws O r c none :=
  tlb_whole_never_fails (kernel_compiled img) hi (by decide) H n
/-- What it does is a history of the machine of `WholeAsm.lean`, so that everything proved there applies. -/
theorem machine_history (hi : ∀ i, i < 8192 → img i < 2 ^ 64) {l ws O}
    (H : TWHist cfg (kernelAsm img) u img X l ws O) (n : l.length ≤ 2 ^ 64) : WHist cfg (kernelAsm img) u img X l ws :=
  tlb_whole (kernel_compiled img) hi (by decide) H n

/-! ## The same with CompCert's optimizations -/
namespace Opt
theorem kernel_runs (law : Lawful X img U) (hi : ∀ i, i < 8192 → img i < 2 ^ 64) :
    (∃ beh, program_behaves (X86.Asm.semantics optimizedCfg (outer U) (kernelAsm img)) beh) ∧
    ∀ beh, program_behaves (X86.Asm.semantics optimizedCfg (outer U) (kernelAsm img)) beh → ∃ s0, Trap.Boots 0 X (Trap.image 0 img) pc s0 ∧
      ((∃ t s, beh = .Terminates t (I 0) ∧ Told X img U s0 t s ∧ s.c = 0) ∨ ∃ T, beh = .Reacts T ∧ ∀ n, Sofar X img U s0 ((List.range n).map T)) :=
  ⟨Behaviors.program_behaves_exists _, fun _ h => kernel_asm (kernel_opt_compiled img) law hi (by decide) h⟩
theorem kernel_runs_exit (law : Lawful X img U) (hi : ∀ i, i < 8192 → img i < 2 ^ 64) {t r}
    (h : program_behaves (X86.Asm.semantics optimizedCfg (outer U) (kernelAsm img)) (.Terminates t r)) :
    r = I 0 ∧ ∃ s0 s, Trap.Boots 0 X (Trap.image 0 img) pc s0 ∧ Told X img U s0 t s ∧ (∀ q, ¬ live 0 s.h q) ∧ nfree 0 s.h = 256 :=
  kernel_asm_exit (kernel_opt_compiled img) law hi (by decide) h
theorem kernel_initial (hi : ∀ i, i < 8192 → img i < 2 ^ 64) : ∃ st, X86.Asm.initial_state (kernelAsm img) st := by
  have law := worldOf_lawful (fun _ => 0) img hi (fun _ _ => ([], 0))
  obtain ⟨⟨beh, h⟩, all⟩ := kernel_runs law hi
  obtain ⟨_, _, H⟩ := all beh h
  cases h with
  | program_runs s _ i _ => exact ⟨s, i⟩
  | program_goes_initially_wrong _ => rcases H with ⟨_, _, e, _⟩ | ⟨_, e, _⟩ <;> cases e

theorem machine_starts (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (T : KTab X) {s0 : Cpu} (Cd : Called u s0) :
    ∃ b ofs m k s1 s' O, TWHist optimizedCfg (kernelAsm img) u img X [] (.call b ofs m k s1 s') O ∧ s'.mode = .user := by
  obtain ⟨st, i0⟩ := kernel_initial hi
  exact whole_starts (O := fun M => M = machine X 0 hempty) (kernel_opt_compiled img) hi (by decide) T i0 (fun M e => ⟨_, e⟩) Cd
theorem machine_never_fails (hi : ∀ i, i < 8192 → img i < 2 ^ 64) {l ws O r c}
    (H : TWHist optimizedCfg (kernelAsm img) u img X l ws O) (n : l.length ≤ 2 ^ 64) :
    ¬ TWStep optimizedCfg (Globalenvs.Genv.globalenv (kernelAsm img)) u img ws O r c none :=
  tlb_whole_never_fails (kernel_opt_compiled img) hi (by decide) H n
theorem machine_history (hi : ∀ i, i < 8192 → img i < 2 ^ 64) {l ws O}
    (H : TWHist optimizedCfg (kernelAsm img) u img X l ws O) (n : l.length ≤ 2 ^ 64) : WHist optimizedCfg (kernelAsm img) u img X l ws :=
  tlb_whole (kernel_opt_compiled img) hi (by decide) H n
end Opt
#print axioms kernel_runs
#print axioms kernel_runs_exit
#print axioms kernel_initial
#print axioms machine_starts
#print axioms machine_never_fails
#print axioms machine_history
#print axioms Opt.kernel_runs
#print axioms Opt.kernel_runs_exit
#print axioms Opt.kernel_initial
#print axioms Opt.machine_starts
#print axioms Opt.machine_never_fails
#print axioms Opt.machine_history
end KernelRuns
