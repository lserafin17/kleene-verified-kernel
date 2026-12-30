# SPDX-License-Identifier: Apache-2.0
# Start-up code: from the state in which QEMU starts a PVH kernel (32 bits, no paging) to 64 bits with the kernel mapped at
# -2 GB, segments, interrupt table, task state segment and timer.  Only for tests; not verified.
.set V, 0xffffffff80000000
.section .note.Xen,"a",@note
.long 4, 8, 18
.asciz "Xen"
.quad start32 - V
.section .boot,"ax"
.code32
.globl start32
start32:
    cli
    mov $(boot_pml4 - V), %eax
    mov %eax, %cr3
    mov $0x20, %eax            # PAE
    mov %eax, %cr4
    mov $0xc0000080, %ecx      # EFER: long mode, no-execute; no syscall instruction
    mov $0x900, %eax
    xor %edx, %edx
    wrmsr
    mov $0x80010005, %eax      # paging, write protection, protected mode; EM: no floating-point or vector instructions
    mov %eax, %cr0
    lgdt (gdtr32 - V)
    ljmp $8, $(start64l - V)
.code64
start64l:
    movabs $start64, %rax
    jmp *%rax
.text
start64:
    lgdt gdtr(%rip)
    xor %eax, %eax
    mov %eax, %ds
    mov %eax, %es
    mov %eax, %fs
    mov %eax, %gs
    mov %eax, %ss
    # from here on only the entry for the kernel, as in every address space
    movq $0, boot_pml4(%rip)
    mov %cr3, %rax
    mov %rax, %cr3
    lea stack_top(%rip), %rsp
    call setup
    # descriptor of the task state segment
    mov $40, %eax
    ltr %ax
    lidt idtr(%rip)
    lea stack_top(%rip), %rsp
    mov $0x400000, %esi
    jmp stub_65
.section .rodata
gdtr32: .word 8*7-1
    .long gdt - V
.balign 8
gdtr: .word 8*7-1
    .quad gdt
idtr: .word 256*16-1
    .quad IDT
.data
.balign 16
.globl gdt
gdt: .quad 0, 0x00af9b000000ffff, 0x00cf93000000ffff, 0x00cff3000000ffff, 0x00affb000000ffff, 0, 0
# for the first instructions, which run at their physical address
.balign 4096
low_pdpt: .quad kpd - V + 0x23
    .fill 511, 8, 0
# the kernel's own page tables, which the linker puts into frames 4092 to 4094: `KTab` in Paging.lean says what is in them
.section .ptab,"aw"
.balign 4096
.globl boot_pml4
boot_pml4: .quad low_pdpt - V + 0x23
    .fill 510, 8, 0
    .quad kpdpt - V + 0x23
kpd:
.set i, 0
.rept 512
    .quad i * 0x200000 + 0xe3
.set i, i + 1
.endr
kpdpt: .fill 510, 8, 0
    .quad kpd - V + 0x23, 0
.bss
.balign 16
.globl stack_low
stack_low: .skip 65536
.globl stack_top
stack_top:
