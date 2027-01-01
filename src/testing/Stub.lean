-- SPDX-License-Identifier: Apache-2.0
/- Prints the machine code of Entry.lean, and the table of interrupts, for the GNU assembler. -/
import Entry
open MIR.Calls.Paging.Process.Trap.Entry
def rn (r : Nat) : String := "%" ++ (["rax","rbx","rcx","rdx","rsi","rdi","rbp","rsp","r8","r9","r10","r11","r12","r13","r14","r15"][r]!)
def w (c : Nat) : String := s!"KERNEL+{8 * c}(%rip)"
def show1 : Instr → String
  | .push n => s!"pushq ${n}" | .pushm c => s!"pushq {w c}" | .pop r => s!"popq {rn r}"
  | .st c r => s!"movq {rn r}, {w c}" | .ld r c => s!"movq {w c}, {rn r}" | .lea r c => s!"leaq {w c}, {rn r}"
  | .cld => "cld\nclac" | .call f => s!"call k{f}" | .test r => s!"testq {rn r}, {rn r}" | .jz l => s!"jz stub_{l}" | .jmp l => s!"jmp stub_{l}"
  | .imm r n => s!"movq ${n}, {rn r}" | .shl r n => s!"shlq ${n}, {rn r}" | .cr3 r => s!"movq {rn r}, %cr3" | .iretq => "iretq" | .hlt => "hlt"
def main : IO Unit := do
  IO.println ".text"
  let mut i := 0
  for x in code do
    IO.println s!".globl stub_{i}\nstub_{i}: {show1 x}"
    i := i + 1
  IO.println ".globl stub_end\nstub_end: ud2\n.section .rodata\n.globl idt_table\nidt_table:"
  for v in [0:256] do IO.println s!".quad stub_{(idt v).1}, {if (idt v).2 then 3 else 0}"
