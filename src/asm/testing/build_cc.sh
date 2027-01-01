#!/bin/sh
# SPDX-License-Identifier: LicenseRef-INRIA-CompCert
# builds the kernel for QEMU as `kernel.elf` like testing/boot/build.sh, but from the assembly that the verified compiler makes of the whole kernel (asm/KernelAsm.lean);
# `user` is the machine code of UserCode.lean, printed by testing/UserStub.lean, `putc`, `getc` and `rest` are that of Port.lean, printed by testing/PortStub.lean; rustc compiles only the start-up code.  Run from testing/boot, as `sh ../../asm/testing/build_cc.sh`, after programs.py; needs `lake build KernelAsm AsmPrint` in asm/.   OPT=false: without CompCert's optimizations.
# PLAIN=1: the kernel calls `user` itself, not the lines of the tests around it (`count.s`), so all its code is the one that the theorems are about; places.py reads the addresses of this one
set -e
# the start function, the kernel's structure, `user`, `putc`, `getc` and `rest` have the last six numbers
START=f66; K=f67; USER=f68; PUTC=f69; GETC=f70; REST=f71
[ -n "$KEEP" ] && [ -f user.s ] || (cd ../.. && lake env lean --run testing/UserStub.lean $K) > user.s
[ -n "$KEEP" ] && [ -f port.s ] || (cd ../.. && lake env lean --run testing/PortStub.lean $PUTC $GETC $REST) > port.s
cat > Kernel.lean <<'L'
import AsmPrint
import KernelAsm
open MIR.Cl
def main (as : List String) : IO Unit := do
  let b ← IO.FS.readBinFile "../testing/boot/image.bin"
  let img (i : Nat) : Nat := (List.range 8).foldr (fun j n => n * 256 + (b.get! (8 * i + j)).toNat) 0
  AsmPrint.runMain (as == ["true"]) TrapC.progT (fun fs => KernelMain.progK fs img 0x400000)
L
if [ -n "$KEEP" ] && [ -f code.s ]; then
  # the image is only data: the code is that of the first run (checked in run_cc.py)
  python3 -c "
import struct
s = open('code.s').read(); a = s.index('.quad'); b = s.rindex('\t.quad', 0, s.index('.section', a)); e = s.index('\n', b) + 1
print(s[:a] + '\n\t'.join('.quad %d' % x for x in struct.unpack('<8192Q', open('image.bin', 'rb').read())) + '\n' + s[e:], end='')" > code2.s
else
  (cd ../../asm && lake env lean --run ../testing/boot/Kernel.lean ${OPT:-true}) > code.s; cp code.s code2.s
fi
grep -q "globl $START\$" code2.s; grep -q "globl $K\$" code2.s; ! grep -q "globl $USER\$" code2.s; grep -q "call $USER\$" code2.s; ! grep -q "globl $PUTC\$" code2.s; grep -q "call $PUTC\$" code2.s; ! grep -q "globl $GETC\$" code2.s; grep -q "call $GETC\$" code2.s; ! grep -q "globl $REST\$" code2.s; grep -q "call $REST\$" code2.s
# only for the tests: what the kernel calls is a few lines around `user`, which count the reasons, call it with other numbers in the registers rbx, rbp and r12 to r15 each time, and look whether these, rsp,
# a word on the stack (the pointer to the kernel's structure), the direction flag and CR3 are as they must be afterwards
cat > count.s <<L
.text
.globl $USER
$USER:
pushq %rbx
pushq %rbp
pushq %r12
pushq %r13
pushq %r14
pushq %r15
pushq %rdi
incq SEED(%rip)
movq SEED(%rip), %rax
leaq 1(%rax,%rax,4), %rbx
movq %rbx, SEEN+0(%rip)
leaq 2(%rax,%rax,2), %rbp
movq %rbp, SEEN+8(%rip)
leaq 3(%rax,%rax,4), %r12
movq %r12, SEEN+16(%rip)
leaq 4(%rax,%rax,2), %r13
movq %r13, SEEN+24(%rip)
leaq 5(%rax,%rax,4), %r14
movq %r14, SEEN+32(%rip)
leaq 6(%rax,%rax,2), %r15
movq %r15, SEEN+40(%rip)
movq %rsp, SEEN+48(%rip)
call user
cmpq %rbx, SEEN+0(%rip)
jne 1f
cmpq %rbp, SEEN+8(%rip)
jne 1f
cmpq %r12, SEEN+16(%rip)
jne 1f
cmpq %r13, SEEN+24(%rip)
jne 1f
cmpq %r14, SEEN+32(%rip)
jne 1f
cmpq %r15, SEEN+40(%rip)
jne 1f
cmpq %rsp, SEEN+48(%rip)
jne 1f
pushfq
popq %rcx
testl \$0x400, %ecx
jnz 1f
movq %cr3, %rcx
cmpq \$0xffc000, %rcx
jne 1f
cmpq \$3, %rax
ja 1f
leaq COUNT(%rip), %rcx
incq (%rcx,%rax,8)
pushq %rax
subq \$8, %rsp
movq 16(%rsp), %rdi
movq %rax, %rsi
call note
addq \$8, %rsp
popq %rax
popq %rdi
leaq KERNEL(%rip), %rcx
cmpq %rcx, %rdi
jne 1f
popq %r15
popq %r14
popq %r13
popq %r12
popq %rbp
popq %rbx
ret
1: movb \$1, PANICKED(%rip)
2: cli
hlt
jmp 2b
.bss
.balign 8
SEEN: .skip 56
SEED: .skip 8
L
[ -z "$PLAIN" ] || printf '.text\n.globl %s\n.set %s, user\n' $USER $USER > count.s
python3 - <<P
s = open('kernel.rs').read()
def cut(a, b):
    global s
    i = s.index(a); j = s.index(b, i); s = s[:i] + s[j:]
cut('include!("verified.rs");', 'use core::arch'); cut('const fn image()', '/// how often `trap`'); cut('/// waits until a character has arrived', '/// what a program leaves'); cut('/// what compiled code relies on', '#[no_mangle]\nstatic mut PANICKED')
s = s.replace('include_str!("start.s")', 'include_str!("start_cc.s")').replace('include_str!("stub.s")', 'concat!(include_str!("user.s"), "\\n", include_str!("port.s"), "\\n", include_str!("count.s"), "\\n", include_str!("code2.s"))')
assert 'static mut PANICKED: u64 = 0;' in s
s = s.replace('static mut PANICKED: u64 = 0;', 'static mut PANICKED: u64 = 2;')      # see below
open('kernel_cc.rs', 'w').write(s)
s = open('start.s').read()
a = '''    lea stack_top(%rip), %rsp
    mov \$0x400000, %esi
    jmp stub_68
'''
assert a in s
# the processor uses \`stack_top\` when it enters the kernel; the program has a stack of its own
# only for the tests: the byte PANICKED is 2 until the kernel has returned to the instruction behind the \`call\`, with 0 in eax and rsp as before
b = '''    lea own_top(%rip), %rsp
    call $START
    test %eax, %eax
    jne 1f
    lea own_top(%rip), %rcx
    cmp %rcx, %rsp
    jne 1f
    andb \$0xfd, PANICKED(%rip)
1:  cli
    hlt
    jmp 1b
'''
open('start_cc.s', 'w').write(s.replace(a, b) + '.balign 16\n    .globl own_low\nown_low: .skip 65536\n.globl own_top\nown_top:\n')
P
sh idt.sh user.s
rustc --edition 2021 --crate-type=staticlib -C panic=abort -C opt-level=2 -C overflow-checks=on -C debug-assertions=off -C relocation-model=static -C code-model=kernel \
  -C no-redzone=yes -C target-feature=-sse,-sse2 -A warnings -o kernel_cc.a kernel_cc.rs
ld -n -z max-page-size=4096 --no-warn-rwx-segments --gc-sections -u start32 -u divisor -u PANICKED -T link.ld -o kernel.elf kernel_cc.a
