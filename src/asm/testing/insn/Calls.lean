-- SPDX-License-Identifier: LicenseRef-INRIA-CompCert
import LowerFrames
/-! Prints the example of LowerFrames.lean (`main` calls `g`, which returns 7) as assembly, with the instructions of `frame` and the table for returns; calls.sh runs it on this computer's processor -/
open Machine Lower Lower.Calls
def r64 (r : Reg) : String := "%" ++ ["rax", "rbx", "rcx", "rdx", "rsi", "rdi", "rbp", "rsp", "r8", "r9", "r10", "r11", "r12", "r13", "r14", "r15"][r.val]!
def adr (a : Addr) : String := match a.base, a.index with
  | some b, none => s!"{a.disp.toInt}({r64 b})"
  | none, some (x, k) => s!"tab(,{r64 x},{k.toNat})"
  | _, _ => "?"
def target (t : Word) : String := s!"L{t.toNat}"
def pr : Op → String
  | .lea .q d a => s!"leaq {adr a}, {r64 d}"
  | .imm .q d n => s!"movq ${n.toInt}, {r64 d}"
  | .imm .l 0 n => s!"movl ${n.toNat % 2 ^ 32}, %eax"
  | .pushm a => s!"pushq {adr a}" | .popm a => s!"popq {adr a}"
  | .push r => s!"pushq {r64 r}" | .pop r => s!"popq {r64 r}" | .pushi n => s!"pushq ${n.toInt}"
  | .load .q false d a => s!"movq {adr a}, {r64 d}" | .store .q a r => s!"movq {r64 r}, {adr a}"
  | .jmp t => s!"jmp {target t}" | .ret => "ret"
  | _ => "?"
def main : IO Unit := do
  IO.println "\t.text"
  for (b, base) in [(b1, 0x1000), (b2, 0x1400)] do
    for k in List.range 4 do
      IO.println s!"L{base + 64 * k}:"
      for o in opsAt b k do IO.println s!"\t{pr o}"
  -- run(stack): the token 0, then main; what is in eax at the end, and whether rsp is back
  IO.println "\t.globl run\nrun:\tpushq %rbx\n\tpushq %rbp\n\tmovq %rsp, %rbp\n\tmovq %rdi, %rbx\n\tmovq %rdi, %rsp\n\tpushq $0\n\tjmp L4096\nL12288:\tcmpq %rbx, %rsp\n\tmovq %rbp, %rsp\n\tpopq %rbp\n\tpopq %rbx\n\tje 1f\n\tmovl $-1, %eax\n1:\tret"
  IO.println "\t.section .rodata\n\t.align 8\ntab:"
  for k in List.range 36 do
    IO.println (if k = 0 ∨ (16 ≤ k ∧ k < 20) ∨ 32 ≤ k then s!"\t.quad L{entry k}" else "\t.quad 0")
  IO.println "\t.section .note.GNU-stack,\"\",@progbits"
