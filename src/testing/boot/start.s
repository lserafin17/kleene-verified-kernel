# SPDX-License-Identifier: Apache-2.0
# Start-up code: from the state in which QEMU starts a PVH kernel (32 bits, no paging) to 64 bits with the kernel mapped at
# -2 GB, segments, interrupt table, task state segment, interrupt controllers, timer and serial port.  The tables are data, which link.ld makes.
# Verified, as bytes: `start32` and `start64l` are `front` in Early.lean, what follows is `boot` in StartUp.lean (asm/KernelStarts.lean).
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
    mov $0x300020, %eax        # PAE, SMEP, SMAP
    mov %eax, %cr4
    mov $0xc0000080, %ecx      # EFER: long mode, no-execute; no syscall instruction
    mov $0x900, %eax
    mov $0, %edx
    wrmsr
    mov $0x80010005, %eax      # paging, write protection, protected mode; EM: no floating-point or vector instructions
    mov %eax, %cr0
    lgdt (gdtr32 - V)
    ljmp $8, $(start64l - V)
.code64
.globl start64l
start64l:
    movabs $start64, %rax
    jmp *%rax
.text
.globl start64
start64:
    cld
    clac
    lgdt gdtr(%rip)
    mov $0, %eax
    mov %eax, %ds
    mov %eax, %es
    mov %eax, %fs
    mov %eax, %gs
    mov %eax, %ss
    # from here on only the entry for the kernel, as in every address space
    mov %rax, boot_pml4(%rip)
    mov $0xffc000, %eax
    mov %rax, %cr3
    mov $40, %eax
    ltr %ax
    lidt idtr(%rip)
    # interrupt controllers: vectors 32 to 47, no acknowledgement needed (AEOI), only the timer and the first serial port
.macro tell v, p
    mov $\v, %eax
    out %al, $\p
.endm
    tell 0x11, 0x20
    tell 0x11, 0xa0
    tell 32, 0x21
    tell 40, 0xa1
    tell 4, 0x21
    tell 2, 0xa1
    tell 3, 0x21
    tell 3, 0xa1
    tell 0xee, 0x21
    tell 0xff, 0xa1
    tell 0x34, 0x43
    mov divisor(%rip), %eax
    out %al, $0x40
    shr $8, %eax
    out %al, $0x40
    # the serial port interrupts when a character has come in: its register for that, and the output that lets its interrupts out
.macro arm v, p
    mov $\p, %edx
    mov $\v, %eax
    out %al, (%dx)
.endm
    arm 1, 0x3f9
    arm 11, 0x3fc
    # asm/testing/build_cc.sh puts something else in place of the next three lines
    lea stack_top(%rip), %rsp
    mov $0x400000, %esi
    jmp stub_68
.section .rodata
.globl gdtr32
gdtr32: .word 8*7-1
    .long gdt - V
.data
# for the first instructions, which run at their physical address
.balign 4096
.globl low_pdpt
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
    .quad 0xe1                               # the first two megabytes, with the code: readable and executable
.set i, 1
.rept 511
    .quad i * 0x200000 + 0xe3 + (1 << 63)    # all else: readable and writable, not executable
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
