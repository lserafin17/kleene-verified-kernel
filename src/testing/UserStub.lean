-- SPDX-License-Identifier: Apache-2.0
/- Prints the machine code of UserCode.lean, the external function `user` of the kernel as one program (clight/KernelMain.lean), and the table of interrupts, for the GNU assembler.
   lake env lean --run testing/UserStub.lean K     (`K`: the assembler's name for the kernel's structure)   The label of the function is `user`, that of instruction i `ustub_i`. -/
import UserCode
open MIR.Calls.Paging.Process.Trap.Entry MIR.Calls.Paging.Process.Trap.Entry.UserCode
def rn (r : Nat) : String := "%" ++ (["rax","rbx","rcx","rdx","rsi","rdi","rbp","rsp","r8","r9","r10","r11","r12","r13","r14","r15"][r]!)
def w (c : Nat) : String := s!"KERNEL+{8 * c}(%rip)"
def show1 : Instr → String
  | .push n => s!"pushq ${n}" | .pushm c => s!"pushq {w c}" | .pop r => s!"popq {rn r}"
  | .st c r => s!"movq {rn r}, {w c}" | .ld r c => s!"movq {w c}, {rn r}" | .lea r c => s!"leaq {w c}, {rn r}"
  | .cld => "cld\nclac" | .call f => s!"call k{f}" | .test r => s!"testq {rn r}, {rn r}" | .jz l => s!"jz ustub_{l}" | .jmp l => s!"jmp ustub_{l}"
  | .imm r n => s!"movq ${n}, {rn r}" | .shl r n => s!"shlq ${n}, {rn r}" | .cr3 r => s!"movq {rn r}, %cr3" | .iretq => "iretq" | .hlt => "hlt"
def show2 : UInstr → String
  | .old i => show1 i | .pushr r => s!"pushq {rn r}" | .mov d r => s!"movq {rn r}, {rn d}"
  | .stsp => "movq %rsp, KSP(%rip)" | .ldsp => "movq KSP(%rip), %rsp" | .ret => "ret"
def main (as : List String) : IO Unit := do
  IO.println s!".set KERNEL, {as.headD "KERNEL"}\n.text\n.globl user\n.set user, ustub_{entry}"
  let mut i := 0
  for x in ucode do
    IO.println s!".globl ustub_{i}\nustub_{i}: {show2 x}"
    i := i + 1
  IO.println ".globl ustub_end\nustub_end: ud2\n.bss\n.balign 8\n.globl KSP\nKSP: .skip 8\n.section .rodata\n.globl idt_table\nidt_table:"
  for v in [0:256] do IO.println s!".quad ustub_{(idt v).1}, {if (idt v).2 then 3 else 0}"
