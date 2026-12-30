# SPDX-License-Identifier: LicenseRef-INRIA-CompCert
	.text
	.globl run_one, enter, leave
run_one:
	pushq %rbx
	pushq %rbp
	pushq %r12
	pushq %r13
	pushq %r14
	pushq %r15
	movq %rsp, host
	pushq in_flags
	popfq
	movq in_regs+8, %rbx
	movq in_regs+16, %rcx
	movq in_regs+24, %rdx
	movq in_regs+32, %rsi
	movq in_regs+40, %rdi
	movq in_regs+48, %rbp
	movq in_regs+64, %r8
	movq in_regs+72, %r9
	movq in_regs+80, %r10
	movq in_regs+88, %r11
	movq in_regs+96, %r12
	movq in_regs+104, %r13
	movq in_regs+112, %r14
	movq in_regs+120, %r15
	movq in_regs, %rax
	movq in_regs+56, %rsp
	jmp *body
enter:	ud2
leave:
	movq %rax, out_regs
	movq %rbx, out_regs+8
	movq %rcx, out_regs+16
	movq %rdx, out_regs+24
	movq %rsi, out_regs+32
	movq %rdi, out_regs+40
	movq %rbp, out_regs+48
	movq %rsp, out_regs+56
	movq %r8, out_regs+64
	movq %r9, out_regs+72
	movq %r10, out_regs+80
	movq %r11, out_regs+88
	movq %r12, out_regs+96
	movq %r13, out_regs+104
	movq %r14, out_regs+112
	movq %r15, out_regs+120
	movq host, %rsp
	pushfq
	popq out_flags
	popq %r15
	popq %r14
	popq %r13
	popq %r12
	popq %rbp
	popq %rbx
	ret
	.bss
host:	.quad 0
	.section .note.GNU-stack,"",@progbits
