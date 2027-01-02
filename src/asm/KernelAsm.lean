-- SPDX-License-Identifier: LicenseRef-INRIA-CompCert
/-
  The kernel with processes, system calls, interrupts and a scheduler, down to x86-64 assembly.
  This file depends on code under INRIA's non-commercial license (see ../README.md).

  Main theorems: `kernel_asm`, `kernel_asm_always`, `kernel_asm_exit`, `kernel_asm_room`, `kernel_asm_prints`, `kernel_asm_talks`: what `KernelMain.lean` proves about every behaviour of the Clight program
  holds of every behaviour of the assembly program that the verified compiler makes of it.
-/
import AsmLink
import KernelMain
open FailKAT
namespace MIR.Cl.KernelMain
open MIR MIR.Calls MIR.Calls.Paging MIR.Calls.Paging.Process MIR.Cl.TrapC
open CompCert4Lean CompCert4Lean.Common
open CompCert4Lean.Common.Events
open CompCert4Lean.Common.Behaviors (program_behaves)
set_option linter.unusedVariables false

section
variable {complete : Bool} {cfg : Config.CompilerConfig} {sel : Backend.Selection.SelectionOracle}
  {inl : Backend.Inlining.InliningConfig} {ra : Backend.Allocation.RegallocOracle} {en : Backend.Linearize.EnumerationService}
  {tp : X86.Asm.program} {img : Nat → Nat} {pc : Nat} {X : X86.PMem} {U : World}
/-- `tp` is what the compiler makes of the whole kernel, with the image `img` as its first program -/
def CompiledKernel (complete : Bool) (cfg : Config.CompilerConfig) (sel : Backend.Selection.SelectionOracle)
    (inl : Backend.Inlining.InliningConfig) (ra : Backend.Allocation.RegallocOracle) (en : Backend.Linearize.EnumerationService)
    (img : Nat → Nat) (pc : Nat) (tp : X86.Asm.program) : Prop :=
  ∃ fs, compile halt progT = some fs ∧ Driver.Compiler.transf_clight2_program complete cfg sel inl ra en (progK fs img pc) = .OK tp
/-- the assembly program does nothing that the Clight program can't do -/
theorem same_behaviour (C : CompiledKernel complete cfg sel inl ra en img pc tp) (law : Lawful X img U) (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (hp : pc + 65536 ≤ 2 ^ 47)
    {beh} (h : program_behaves (X86.Asm.semantics cfg (outer U) tp) beh) : ∃ fs, compile halt progT = some fs ∧ program_behaves (Cfrontend.Clight.semantics2 (outer U) (progK fs img pc)) beh := by
  obtain ⟨fs, c, t⟩ := C
  obtain ⟨b, hb, im⟩ := asm_prog t h
  refine ⟨fs, c, ?_⟩
  rcases im with rfl | ⟨t, rfl, _⟩
  · exact hb
  · obtain ⟨_, _, ⟨_, _, e, _⟩ | ⟨_, e, _⟩⟩ := kernel_behaves c law hi hp hb <;> cases e
/-- **The verified kernel in assembly.**  Let the programs in user mode do whatever the processor allows (`Lawful`).  Then the assembly program starts as `Boots` says, and every behaviour
    is one of two: it shows a finite history of the running system, in which programs do what the world `U` says and their characters are written and read, and at the end of which no program can run any more, and returns 0; or it shows an infinite one:
    after any number of events, what can be seen is such a history, perhaps with one character still due, to be written or read (`Sofar`). -/
theorem kernel_asm (C : CompiledKernel complete cfg sel inl ra en img pc tp) (law : Lawful X img U) (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (hp : pc + 65536 ≤ 2 ^ 47)
    {beh} (h : program_behaves (X86.Asm.semantics cfg (outer U) tp) beh) : ∃ s0, Trap.Boots 0 X (Trap.image 0 img) pc s0 ∧
      ((∃ t s, beh = .Terminates t (I 0) ∧ Told X img U s0 t s ∧ s.c = 0) ∨ ∃ T, beh = .Reacts T ∧ ∀ n, Sofar X img U s0 ((List.range n).map T)) :=
  let ⟨_, c, hb⟩ := same_behaviour C law hi hp h; kernel_behaves c law hi hp hb
/-- **At any time**: each event of the assembly program writes a character or reads one, or it is a hand-over to user mode, and shows a state of the running system of `Trap.lean`, so that all theorems there apply to it.  For
    example: as long as the first process `q` hasn't ended (`Stays`), it still finds the image where it was put, and can execute it. -/
theorem kernel_asm_always (C : CompiledKernel complete cfg sel inl ra en img pc tp) (law : Lawful X img U) (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (hp : pc + 65536 ≤ 2 ^ 47)
    {beh} (h : program_behaves (X86.Asm.semantics cfg (outer U) tp) beh) : ∃ s0 q, Trap.Boots 0 X (Trap.image 0 img) pc s0 ∧ Trap.Running 0 s0 q ∧
      ∀ e, Shows beh e → (∃ k r, e = putE k r ∧ k < 256) ∨ (∃ r, e = getE r) ∨ (∃ r, e = restE r) ∨ ∃ w c r as, e = handover userName 131479 w c r ∧ u64n c ≠ 0 ∧
      Trap.Life 0 s0 as (machOf X img w c) ∧ Trap.Reached 0 X (Trap.image 0 img) (machOf X img w c) ∧
      (Trap.Stays 0 q s0 (machOf X img w c) → ∀ va, pc / 4096 ≤ va / 4096 → va / 4096 < pc / 4096 + 16 → Trap.sees 0 (machOf X img w c) q va .exec = some (img ((va / 4096 - pc / 4096) * 512 + va % 4096 / 8))) :=
  let ⟨_, c, hb⟩ := same_behaviour C law hi hp h; kernel_always c law hi hp hb
/-- **At any time there is room for everybody**: what each process, present or future, lacks to 12 frames is free -/
theorem kernel_asm_room (C : CompiledKernel complete cfg sel inl ra en img pc tp) (law : Lawful X img U) (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (hp : pc + 65536 ≤ 2 ^ 47)
    {beh} (h : program_behaves (X86.Asm.semantics cfg (outer U) tp) beh) {e} (he : Shows beh e) : (∃ k r, e = putE k r ∧ k < 256) ∨ (∃ r, e = getE r) ∨ (∃ r, e = restE r) ∨ ∃ w c r, e = handover userName 131479 w c r ∧
      sums (fun q => 12 - Trap.frames 0 (machOf X img w c).h q) 16 ≤ nfree 0 (machOf X img w c).h :=
  let ⟨_, c, hb⟩ := same_behaviour C law hi hp h; kernel_room c law hi hp hb he
/-- **The console of the compiled kernel.**  At every moment, the characters that the assembly program has written are those that programs have asked for with system call 7, each once and in the same order;
    only the last one may still be due, if the last event was a call of `user`. -/
theorem kernel_asm_prints (C : CompiledKernel complete cfg sel inl ra en img pc tp) (law : Lawful X img U) (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (hp : pc + 65536 ≤ 2 ^ 47)
    {beh} (h : program_behaves (X86.Asm.semantics cfg (outer U) tp) beh) : ∃ s0, Trap.Boots 0 X (Trap.image 0 img) pc s0 ∧ ∀ t, Seen beh t → ∃ s as o, Trap.Prints 0 s0 as s o ∧
      (o.map Prod.snd = chars t ∨ ∃ t' w c r k, t = t' ++ [handover userName 131479 w c r] ∧ o.map Prod.snd = chars t ++ [k]) :=
  let ⟨_, c, hb⟩ := same_behaviour C law hi hp h; kernel_prints c law hi hp hb
/-- **Input and output of the compiled kernel.**  At every moment, what the assembly program has written and what `getc` has answered so far is, in one order, what programs have asked for (`Trap.Talk`): each answer has gone to the program that asked for it with
    system call 8, and to nobody else (`Trap.talk_asked`, `Trap.call_reads`); only the last one may still be due, if the last event was a call of `user`. -/
theorem kernel_asm_talks (C : CompiledKernel complete cfg sel inl ra en img pc tp) (law : Lawful X img U) (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (hp : pc + 65536 ≤ 2 ^ 47)
    {beh} (h : program_behaves (X86.Asm.semantics cfg (outer U) tp) beh) : ∃ s0, Trap.Boots 0 X (Trap.image 0 img) pc s0 ∧ ∀ t, Seen beh t → ∃ s l, Trap.Talk 0 s0 s l ∧
      (l.map Prod.snd = ios t ∨ ∃ t' w c r e, t = t' ++ [handover userName 131479 w c r] ∧ l.map Prod.snd = ios t ++ [e]) :=
  let ⟨_, c, hb⟩ := same_behaviour C law hi hp h; kernel_talks c law hi hp hb
/-- **The assembly program ends only when every process has ended**, and then all 256 frames are free -/
theorem kernel_asm_exit (C : CompiledKernel complete cfg sel inl ra en img pc tp) (law : Lawful X img U) (hi : ∀ i, i < 8192 → img i < 2 ^ 64) (hp : pc + 65536 ≤ 2 ^ 47)
    {t r} (h : program_behaves (X86.Asm.semantics cfg (outer U) tp) (.Terminates t r)) : r = I 0 ∧ ∃ s0 s, Trap.Boots 0 X (Trap.image 0 img) pc s0 ∧ Told X img U s0 t s ∧
      (∀ q, ¬ live 0 s.h q) ∧ nfree 0 s.h = 256 :=
  let ⟨_, c, hb⟩ := same_behaviour C law hi hp h; kernel_exit c law hi hp hb
end
#print axioms kernel_asm
#print axioms kernel_asm_always
#print axioms kernel_asm_exit
#print axioms kernel_asm_room
#print axioms kernel_asm_prints
#print axioms kernel_asm_talks
end MIR.Cl.KernelMain
