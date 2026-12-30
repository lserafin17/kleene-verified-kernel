-- SPDX-License-Identifier: LicenseRef-INRIA-CompCert
/- Prints the assembly programs of KernelStack.lean, the very terms that the theorems are about, one file each, and their bounds.  Used by run_stack.sh -/
import AsmPrint
import KernelStack
open MIR.Cl CompCert4Lean
def out (name : String) (tp : X86.Asm.program) (N : Int) : IO Unit := do
  let s ← IO.ofExcept (AsmPrint.program tp)
  IO.FS.writeFile (name ++ ".s") (s ++ s!"\t.text\n\t.globl begin\nbegin:\tjmp {AsmPrint.sym tp.prog_main}\n")
  IO.println s!"{name} {N}"
def main : IO Unit := do
  -- the image doesn't matter: whatever the registers contain comes from kernel_stub.c
  out "kernel" (KernelRuns.kernelAsm fun _ => 0) KernelRuns.stack; out "kernel_opt" (KernelRuns.Opt.kernelAsm fun _ => 0) KernelRuns.Opt.stack
