-- SPDX-License-Identifier: Apache-2.0
/- Prints the machine code of Port.lean, the external functions `putc`, `getc` and `rest` of the kernel (clight/KernelMain.lean), for the GNU assembler.
   lake env lean --run testing/PortStub.lean PUTC GETC REST     (the assembler's names for the three)   The label of instruction i is `port_i`. -/
import Port
open MIR.Calls.Paging.Process.Trap.Entry.Port
def rn (r : Nat) : String := "%" ++ (["rax","rbx","rcx","rdx","rsi","rdi","rbp","rsp","r8","r9","r10","r11","r12","r13","r14","r15"][r]!)
def showP : PInstr → String
  | .movi r n => s!"movq ${n}, {rn r}" | .mov d r => s!"movq {rn r}, {rn d}" | .inb => "inb %dx, %al" | .outb => "outb %al, %dx"
  | .testb b => s!"testb ${2 ^ b}, %al" | .jz l => s!"jz port_{l}" | .ret => "ret"
  -- the tables are data, which link.ld makes
  | .table idle => s!"lidt {if idle then "idle_t" else "main_t"}(%rip)" | .wait => "sti\nhlt" | .unwind => "movq 24(%rsp), %rsp" | .jmp l => s!"jmp port_{l}"
def main (as : List String) : IO Unit := do
  IO.println s!".text\n.globl {as[0]!}\n.set {as[0]!}, port_{(Call.put 0).start}\n.globl {as[1]!}\n.set {as[1]!}, port_{Call.get.start}\n.globl {as[2]!}\n.set {as[2]!}, port_{Call.rest.start}"
  let mut i := 0
  for x in pcode do
    IO.println s!".globl port_{i}\nport_{i}: {showP x}"
    i := i + 1
  IO.println ".globl port_end\nport_end: ud2"
