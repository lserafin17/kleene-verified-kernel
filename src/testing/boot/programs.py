#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Programs for the kernel in kernel.rs, as image.bin: 16 pages, which `boot` gives to the first process.  python3 programs.py SCENARIO PIT_DIVISOR SEED
Page 0 is `init`.  It starts the others with system call 0, each with page 1, `loader`, as its program, and sends them their code in messages of half a page.
The loader makes each page executable with system call 4, asks for a page of data at 0x600000 and a stack page below 0x800000, and jumps to 0x400000.
So nothing but verified code puts programs into memory.  Program i is process i + 1.  At the end each program stores what it found into its data page and
asks for its end with system call 6, or executes `ud2` if something was wrong; then `note` in kernel.rs looks at that page, before the kernel frees it."""
import random, struct, subprocess, sys, os
R = "rax rbx rcx rdx rsi rdi rbp rsp r8 r9 r10 r11 r12 r13 r14 r15".split()
D = 0x600000
FREE = 0x254DD5 & ~0x10100     # the flags a program can change, without TF (it would be stopped) and RF

def done(name):
    """if the program went on after its end, that would be in its data page"""
    s = f"movabs ${name}, %rax; movabs %rax, {D}; " + ("" if name == "0xbad" else f"movq $6, %rax; int $0x80; movabs $0xbad, %rax; movabs %rax, {D}; ")
    return s + "ud2\n"
def spin(rng, n):
    """all sixteen registers and the flags are full of random numbers; checks again and again that nothing changes"""
    v = [rng.getrandbits(64) for _ in range(16)]
    f = (rng.getrandbits(22) & FREE) | 0x202
    s = ""
    # the counter lives in memory, and the check uses only flags that are saved before
    s += f"movabs ${n}, %rax; movabs %rax, {D+8}\n"
    s += "1:\n" + "".join(f"movabs ${v[i]}, %{R[i]}\n" for i in range(16) if i != 7)
    s += f"movabs $0x800000, %rsp; pushq ${f}; popfq\n"
    s += f"movabs ${v[7]}, %rsp\n"
    s += "nop\n" * 300                                   # most of the time is spent here
    # now compare: first everything goes to memory
    s += f"xchg %rsp, ({D+16})\n"
    s += f"movq $0x800000, %rsp; pushfq; popq ({D+24}); cld\n"
    s += "".join(f"movq %{R[i]}, ({D+32+8*i})\n" for i in range(16) if i != 7)
    for i in range(16):
        s += f"movabs ${v[i]}, %rbx; cmpq %rbx, ({D+16 if i == 7 else D+32+8*i}); jne 9f\n"
    s += f"movq ${f}, %rbx; cmpq %rbx, ({D+24}); jne 9f\n"
    s += f"decq ({D+8}); jnz 1b\n" + done("0x600d")
    s += "9:\n" + done("0xbad")
    return s
def sysc(nr, a=0, b=0, c=0, std=False):
    return ("std\n" if std else "") + f"movq ${nr}, %rax; movabs ${a}, %rdi; movabs ${b}, %rsi; movabs ${c}, %rdx; int $0x80; cld\n"
def check(v): return f"cmpq ${v}, %rax; jne 9f\n"
def memory(rng, std):
    """asks for pages, also while the direction flag is set, and uses them; every register but rax must be kept"""
    s = ""
    for i in range(6):
        va = 0x700000000 + rng.getrandbits(3) * 0x40000000 + i * 0x1000
        v = [rng.getrandbits(64) for _ in range(16)]
        s += "".join(f"movabs ${v[j]}, %{R[j]}\n" for j in range(16) if j not in (0, 3, 4, 5, 7))
        s += sysc(1, va, 1, 7, std) + check(0)
        for j in range(16):
            if j not in (0, 3, 4, 5, 7): s += f"movabs ${v[j]}, %rax; cmpq %rax, %{R[j]}; jne 9f\n"
        s += f"cmpq ${va}, %rdi; jne 9f\n" if va < 2**31 else f"movabs ${va}, %rax; cmpq %rax, %rdi; jne 9f\n"
        s += "cmpq $1, %rsi; jne 9f; cmpq $7, %rdx; jne 9f\n"
        s += f"movabs ${va}, %rbx; movl $512, %ecx\n2: cmpq $0, (%rbx); jne 9f; movq %rcx, (%rbx); addq $8, %rbx; decl %ecx; jnz 2b\n"
        s += sysc(1, va, 1, 7, std) + check(2)
        if i % 2:        # the page is given back, once; a new one is full of zeros again
            s += sysc(5, va + rng.randrange(4096), std=std) + check(0) + sysc(5, va) + check(6) + sysc(1, va, 1, 7, std) + check(0)
            s += f"movabs ${va}, %rbx; movl $512, %ecx\n2: cmpq $0, (%rbx); jne 9f; movq %rcx, (%rbx); addq $8, %rbx; decl %ecx; jnz 2b\n"
    # more pages than there are frames, one after the other; and the program itself can't be given back
    s += "movl $300, %r12d\n7:\n" + sysc(1, 0x7ffff000, 1) + check(0) + "movl $0x7ffff000, %ebx; cmpq $0, (%rbx); jne 9f; movq %r12, (%rbx)\n" + sysc(5, 0x7ffff000) + check(0) + "decl %r12d; jnz 7b\n"
    s += sysc(5, 0x400000) + check(6) + sysc(5, 1 << 47) + check(6)
    s += f".skip {rng.randrange(3000, 9000)}, 0x90\n"        # more than one page of code
    return s + sysc(77) + check(99) + done("0x600d") + "9:\n" + done("0xbad")
def receiver(k):
    """accepts k messages of 8 words and adds them up"""
    s = f"xorl %r8d, %r8d; movq ${k}, %r15\n1:\n"
    s += f"movq $0, ({D+0x800+56})\n" + sysc(2, D + 0x800, 8) + check(0)
    s += f"2: cmpq $0, ({D+0x800+56}); je 2b\n"           # the last word of a message is never 0
    for i in range(8): s += f"addq ({D+0x800+8*i}), %r8\n"
    s += f"decq %r15; jnz 1b\nmovq %r8, ({D+8})\n" + done("0x600d") + "9:\n" + done("0xbad")
    return s
def sender(rng, to, k):
    s, t = "", 0
    for m in range(k):
        v = [rng.getrandbits(64) | 1 for _ in range(8)]
        t += sum(v)
        for i, x in enumerate(v): s += f"movabs ${x}, %rax; movq %rax, ({D+0x400+8*i})\n"
        s += f"3{m}:\n" + sysc(3, to, D + 0x400, 8) + f"cmpq $5, %rax; je 3{m}b\n" + check(0)
    return s + done("0x600d") + "9:\n" + done("0xbad"), t % 2**64
# things that must stop a program, each in one instruction or a few; afterwards `ran on` would be in memory
EVIL = {
  "int 32": "int $32", "int 14": "int $14", "int 13": "int $13", "int 8": "int $8", "int 39": "int $39", "int 255": "int $255", "int3": "int3",
  "cli": "cli", "hlt": "hlt", "mov cr3": "mov %rax, %cr3", "read cr0": "mov %cr0, %rax", "iretq": "pushq $16; pushq $0; pushq $0x202; pushq $8; pushq $0x400000; iretq",
  "read the kernel": "movabs $0xffffffff81000000, %rbx; movq (%rbx), %rax", "write the kernel": "movabs $0xffffffff81000000, %rbx; movq %rax, (%rbx)",
  "jump to the kernel": "movabs $0xffffffff80100000, %rbx; jmp *%rbx",
  "not canonical": "movabs $0x8000000000000000, %rbx; jmp *%rbx", "write code": "movq %rax, (0x400000)", "write a new page of code": f"movq $4, %rax; movq $0x9000, %rdi; movq ${D}, %rsi; int $0x80; movq %rax, (0x9000)", "execute data": f"movq ${D}, %rbx; jmp *%rbx",
  "divide": "xorl %ecx, %ecx; divl %ecx", "sse": "pxor %xmm0, %xmm0", "x87": "fld1", "syscall": "syscall", "sysenter": "sysenter", "out": "outb %al, $0x20",
  "wrmsr": "wrmsr", "single step": "pushfq; orq $0x100, (%rsp); popfq; nop; nop", "lgdt": "lgdt (0x600000)", "bad stack": "movabs $0x8000000000000000, %rsp; pushq %rax",
  "null": "movq (0), %rax", "read a page given back": "movq $1, %rax; movq $0x9000, %rdi; movq $1, %rsi; int $0x80; movq (0x9000), %rbx; movq $5, %rax; int $0x80; movq (0x9000), %rbx",
  "write a page given back": "movq $1, %rax; movq $0x9000, %rdi; movq $1, %rsi; int $0x80; movq %rax, (0x9000); movq $5, %rax; int $0x80; movq %rax, (0x9000)", "segment": "movl $8, %eax; movl %eax, %ss", "far call": "rex.W ljmp *(0x600000)", "swapgs": "swapgs",
}
def jit(rng):
    """writes a function, has it published, calls it, and changes what it has written: the published copy stays"""
    v, w = rng.getrandbits(31), rng.getrandbits(31)
    f = int.from_bytes(b"\xb8" + v.to_bytes(4, "little") + b"\xc3", "little")     # movl $v, %eax; ret
    s = f"movq $0x800000, %rsp; movabs ${f}, %rax; movq %rax, ({D+0xa00})\n"
    s += sysc(4, 0x123456000 + rng.randrange(4096), D + rng.randrange(4096)) + check(0)
    s += sysc(4, 0x123456000 + rng.randrange(4096), D) + check(2) + sysc(4, 0x5000, 0x7000) + check(6) + sysc(4, 1 << 47, D) + check(1)
    s += f"movabs $0x123456a00, %rbx; call *%rbx; {check(v)}"
    s += f"movabs ${f + (w << 8)}, %rcx; movq %rcx, ({D+0xa00}); call *%rbx; {check(v)}"
    s += f"cmpq %rcx, (%rbx); je 9f; cmpq $0, (0x{D+0xa08:x}); jne 9f; addq $8, %rbx; cmpq $0, (%rbx); jne 9f\n"
    return s + done("0x600d") + "9:\n" + done("0xbad")
def family(rng):
    """starts a process from its own page; the child starts in the middle of it, with zeros in its registers, and answers with a message"""
    off = rng.randrange(0x100000, 0x7ffffff) << 12
    s = sysc(2, D + 0x800, 1) + check(0) + f"movq $0, ({D+0x800})\n"
    s += f"movq $0, %rax; movabs ${off}, %rdi; addq $child, %rdi; subq $0x400000, %rdi; movabs $0x400123, %rsi; int $0x80\n"
    s += f"cmpq $16, %rax; jae 9f; movq %rax, ({D+8}); movq %rax, %r14\n"
    s += sysc(0, 1 << 47, 0x400000) + check(18) + sysc(0, 0, 0x5000) + check(18)
    # the child learns the number of its parent from it
    s += f"movq $MYSELF, ({D+0x400})\n4: movq $3, %rax; movq %r14, %rdi; movq ${D+0x400}, %rsi; movq $1, %rdx; int $0x80; cmpq $5, %rax; je 4b\n" + check(0)
    s += f"2: cmpq $0, ({D+0x800}); je 2b; movq ({D+0x800}), %rax\n" + check(0x1234567) + done("0x600d") + "9:\n" + done("0xbad")
    s += "child: orq %rcx, %rax; orq %rbx, %rax; orq %rdx, %rax; orq %r15, %rax; orq %rsp, %rax; jne 9b\n" + sysc(1, D, 1) + check(0) + sysc(2, D + 0x900, 1) + check(0)
    s += f"5: cmpq $0, ({D+0x900}); je 5b; movq ({D+0x900}), %r14; movq $0x1234567, ({D+0x400})\n"
    s += f"6: movq $3, %rax; movq %r14, %rdi; movq ${D+0x400}, %rsi; movq $1, %rdx; int $0x80; cmpq $5, %rax; je 6b\n" + check(0) + done("0xc41d") + "9:\n" + done("0xbad")
    return s
def generations(rng, n):
    """starts n processes from its own page, one after the other; each asks for pages far apart and ends, every other one by an error.  More memory than there is, and more processes than 16"""
    s = f"movabs ${n}, %r12\n1:\n"
    for c in ("child", "child2"):
        off = rng.randrange(0x100000, 0x7ffffff) << 12
        s += f"3: movq $0, %rax; movabs ${off}, %rdi; addq ${c}, %rdi; subq $0x400000, %rdi; movabs $0x400123, %rsi; int $0x80\n"
        s += "cmpq $16, %rax; je 3b; ja 9f\n"
    s += "decq %r12; jnz 1b\n" + done("0x600d") + "9:\n" + done("0xbad")
    for c in ("child", "child2"):
        s += c + ": orq %rcx, %rax; orq %rbx, %rax; orq %rdx, %rax; orq %r15, %rax; orq %rsp, %rax; jne 9f\n"
        for a in (D, rng.randrange(1 << 35) << 12, rng.randrange(1 << 35) << 12):
            s += f"2: movq $1, %rax; movabs ${a}, %rdi; movq $1, %rsi; int $0x80; cmpq $3, %rax; je 2b\n" + check(0)
            s += f"movabs ${a}, %rbx; cmpq $0, (%rbx); jne 9f; cmpq $0, 4088(%rbx); jne 9f; movq $-1, (%rbx); movq $-1, 4088(%rbx)\n"
        s += done("0xc41d") if c == "child" else f"movabs $0xc41d, %rax; movabs %rax, {D}; ud2\n"
        s += "9:\n" + done("0xbad")
    return s
def greedy():
    """waits for a message, takes all the memory that it can get, and goes on asking for more until the next message"""
    wait = f"cmpq $0, ({D+0x800})"
    s = f"movq $0, ({D+0x800})\n" + sysc(2, D + 0x800, 1) + check(0) + f"2: {wait}; je 2b\nmovq $0, ({D+0x800})\n" + sysc(2, D + 0x800, 1) + check(0)
    s += "movabs $0x700000000, %r12\n1: movq $1, %rax; movq %r12, %rdi; movq $1, %rsi; int $0x80; cmpq $3, %rax; je 4f\n" + check(0)
    s += "cmpq $0, (%r12); jne 9f; movq $-1, (%r12); addq $4096, %r12\n4: " + wait + "; je 1b\n"
    s += f"movabs $0x700000000, %rax; subq %rax, %r12; jz 9f; shrq $12, %r12; movq %r12, ({D+8})\n"      # how many pages it had
    return s + done("0x600d") + "9:\n" + done("0xbad")
def modest(rng, others, n):
    """tells the greedy programs to begin, and takes what is left too.  Then starts processes from its own page, which must always work, and each of them must get seven pages next to it at once: with 5 frames for the beginning that is its share of 12"""
    tell = "".join(f"4: movq $3, %rax; movq ${q}, %rdi; movq ${D+0x400}, %rsi; movq $1, %rdx; int $0x80; cmpq $5, %rax; je 4b\n" + check(0) for q in others)
    s = f"movq $1, ({D+0x400})\n" + tell + "movabs $0x700000000, %r12\n1: movq $1, %rax; movq %r12, %rdi; movq $1, %rsi; int $0x80; addq $4096, %r12; cmpq $0, %rax; je 1b\n" + check(3)
    off = rng.randrange(0x100, 0x3ffff) * 0x200000 + rng.randrange(500) * 4096
    s += f"movl ${n}, %r12d\n3: movq $0, %rax; movabs ${off}, %rdi; addq $child, %rdi; subq $0x400000, %rdi; movabs $0x400123, %rsi; int $0x80; cmpq $16, %rax; je 3b; ja 9f; decl %r12d; jnz 3b\n"
    s += tell + done("0x600d") + "9:\n" + done("0xbad") + "child:\n"
    for i in range(1, 8): s += f"movq $1, %rax; movabs ${off + 4096 * i}, %rdi; movq $1, %rsi; int $0x80\n" + check(0) + f"movabs ${off + 4096 * i}, %rbx; cmpq $0, (%rbx); jne 9f; movq $-1, (%rbx)\n"
    return s + "movq $6, %rax; int $0x80\n9: jmp 9b\n"          # if something was wrong, it goes on for ever, and that is noticed
def writer(rng, i, n):
    """writes `n` random characters whose upper two bits are `i`, one by one, with system call 7, and garbage in the rest of rdi; every register but rax must be kept"""
    text = bytes(i << 6 | rng.getrandbits(6) for _ in range(n))
    s = f"movq $text, %rbx; movl ${n}, %r12d\n1: movabs ${rng.getrandbits(56) << 8}, %rdi; movb (%rbx), %dil; movq %rdi, %r13; movq $7, %rax; int $0x80\n" + check(0)
    s += f"cmpq %rdi, %r13; jne 9f; incq %rbx; decl %r12d; jnz 1b\n" + sysc(9) + check(16) + sysc(17) + check(99) + done("0x600d") + "9:\n" + done("0xbad")
    return s + "text: .byte " + ",".join(map(str, text)) + "\n", text
def parent(rng, n):
    """starts `n` processes from its own page, several at a time, which end in different ways, some after a while, and one kind starts another process before; asks again and again which are over, and must be told about each of its own once, and about no
    others.  Bit c of r12 is set while process c is there as far as it knows."""
    kinds, asks = ["child", "child2", "child3", "child4"], sysc(9) + "cmpq $16, %rax; je {0}f; ja 9f; btrq %rax, %r12; jnc 9f\n"
    s = "xorl %r12d, %r12d\n" + sysc(9) + check(16) + f"movl ${n}, %r13d\n1:\n"
    for c in kinds:
        off = rng.randrange(0x100000, 0x7ffffff) << 12
        s += f"cmpl $0, %r13d; je 5f; movq $0, %rax; movabs ${off}, %rdi; addq ${c}, %rdi; subq $0x400000, %rdi; movabs $0x400123, %rsi; int $0x80\n"
        # a number that it has had before: then that process is over, though it hasn't been told
        s += "cmpq $16, %rax; je 5f; ja 9f; btsq %rax, %r12; decl %r13d\n5:\n" + asks.format(5)
        s += "5:\n"
    s += "cmpl $0, %r13d; jne 1b\n2:\n" + asks.format(3) + "jmp 2b\n3: cmpq $0, %r12; jne 2b\n" + sysc(9) + check(16) + done("0x600d") + "9:\n" + done("0xbad")
    wait = lambda k: f"movl ${k}, %ecx; 1: decl %ecx; jnz 1b\n"
    s += "child: " + "movq $6, %rax; int $0x80; jmp 9f\n"
    s += "child2: " + sysc(9) + check(16) + wait(rng.randrange(1, 3000)) + "ud2\n"
    s += "child3: " + wait(rng.randrange(1, 300)) + "movabs $0x800000000000, %rax; jmp *%rax\n"
    off = rng.randrange(0x100000, 0x7ffffff) << 12
    s += f"child4: leaq child(%rip), %rsi; movq $0, %rax; movabs ${off}, %rdi; addq $child, %rdi; subq $0x400000, %rdi; int $0x80; cmpq $16, %rax; ja 9f\n" + wait(rng.randrange(1, 3000)) + "movq $6, %rax; int $0x80; jmp 9f\n"
    return s + "9: jmp 9b\n"          # if something is wrong in one of them, it goes on for ever, and that is noticed
def reader(i):
    """reads characters with system call 8 and writes each one back, with `i` in its upper two bits, until it gets 63; while there is none it gets 256 and asks again.  Every register but rax and rdi must be kept"""
    s = f"movabs $0x123456789abcdef, %r12; movq %r12, %rbx; movq %r12, %r11; movq %r12, %rsi\n1: movq $8, %rax; movabs $0x5555555555555555, %rdi; int $0x80\n" + check(0)
    s += "cmpq %r12, %rbx; jne 9f; cmpq %r12, %r11; jne 9f; cmpq %r12, %rsi; jne 9f; cmpq $256, %rdi; je 1b; ja 9f\n"
    return s + f"movq %rdi, %r13; orq ${i << 6}, %rdi; movq $7, %rax; int $0x80\n" + check(0) + "cmpq $63, %r13; jne 1b\n" + done("0x600d") + "9:\n" + done("0xbad")
# programs that sleep.  Each counts in r14 how often it has asked to sleep.  Every answer 0 needs a message or the end of a process, so that isn't more often than there are messages for it and processes that end (`ends`)
NAP = "incq %r14; movq $10, %rax; int $0x80; "
def sleepy(k, ends, one=False, slow=0):
    """accepts k messages of 8 words, like `receiver`, but sleeps until they come.  Somebody else is always awake until the last one is there, or it has a note, so the answer is always 0; with `one` it may be 1 too.  `slow`: it waits a while before it asks, so that it is the last one that is awake"""
    s = f"xorl %r8d, %r8d; xorl %r14d, %r14d; movq ${k}, %r15\n1:\n"
    s += f"movq $0, ({D+0x800+56})\n" + sysc(2, D + 0x800, 8) + check(0)
    s += f"2: cmpq $0, ({D+0x800+56}); jne 3f\n" + (f"movl ${slow}, %ecx; 5: decl %ecx; jnz 5b\n" if slow else "") + NAP + ("cmpq $1, %rax; ja 9f\n" if one else check(0)) + "jmp 2b\n3:\n"
    for i in range(8): s += f"addq ({D+0x800+8*i}), %r8\n"
    s += f"decq %r15; jnz 1b\ncmpq ${k + ends + 1}, %r14; ja 9f\nmovq %r8, ({D+8})\n" + done("0x600d") + "9:\n" + done("0xbad")
    return s
def pair(first, to, n, ends):
    """two programs that send each other n messages in turn, and sleep until the other one has answered.  If a wake-up were lost, both would sleep, and the kernel would answer 1 or stop"""
    send = f"4: movq $3, %rax; movq ${to}, %rdi; movq ${D+0x400}, %rsi; movq $1, %rdx; int $0x80; cmpq $5, %rax; je 4b\n" + check(0)
    ready = f"movq $0, ({D+0x800})\n" + sysc(2, D + 0x800, 1) + check(0)
    wait = f"2: cmpq $0, ({D+0x800}); jne 3f\n" + NAP + check(0) + "jmp 2b\n3:\n"
    s = f"xorl %r14d, %r14d; movl $1, %r13d\n" + ("" if first else ready) + "1:\n"
    if first: s += ready + f"movq %r13, ({D+0x400})\n" + send + wait + f"leaq 1000(%r13), %rax; cmpq %rax, ({D+0x800}); jne 9f\n"
    else: s += wait + f"cmpq %r13, ({D+0x800}); jne 9f\n" + ready + f"leaq 1000(%r13), %rax; movq %rax, ({D+0x400})\n" + send
    s += f"incq %r13; cmpq ${n}, %r13; jbe 1b\ncmpq ${n + ends + 1}, %r14; ja 9f\n"
    return s + done("0x600d") + "9:\n" + done("0xbad")
def patient(rng, n, ends):
    """like `parent`, but sleeps when it isn't told that one of its processes is over although there are some; they don't sleep, so the answer is always 0"""
    s = "xorl %r12d, %r12d; xorl %r14d, %r14d\n" + sysc(9) + check(16) + f"movl ${n}, %r13d\n1:\n"
    for c in ("child", "child2", "child3"):
        off = rng.randrange(0x100000, 0x7ffffff) << 12
        s += f"cmpl $0, %r13d; je 5f; movq $0, %rax; movabs ${off}, %rdi; addq ${c}, %rdi; subq $0x400000, %rdi; movabs $0x400123, %rsi; int $0x80\n"
        s += "cmpq $16, %rax; je 5f; ja 9f; btsq %rax, %r12; decl %r13d\n5:\n"
    # until there are none, or for half of the turns until one is over
    s += "2:\n" + sysc(9) + "cmpq $16, %rax; ja 9f; je 6f; btrq %rax, %r12; jnc 9f; testl $1, %r13d; jz 2b; jmp 7f\n6: cmpq $0, %r12; je 7f\n" + NAP + check(0) + "jmp 2b\n7: cmpl $0, %r13d; jne 1b; cmpq $0, %r12; jne 2b\n"
    s += sysc(9) + check(16) + f"cmpq ${ends + 1}, %r14; ja 9f\n" + done("0x600d") + "9:\n" + done("0xbad")
    wait = lambda k: f"movl ${k}, %ecx; 1: decl %ecx; jnz 1b\n"
    s += "child: " + "movq $6, %rax; int $0x80; jmp 9f\n"
    s += "child2: " + wait(rng.randrange(1, 6000)) + "ud2\n"
    s += "child3: " + wait(rng.randrange(1, 2000000)) + "movq $6, %rax; int $0x80; jmp 9f\n"
    return s + "9: jmp 9b\n"
def last(ends):
    """sleeps again and again until the answer is 1: then nobody else is awake.  A character has been typed that nobody reads, so the kernel doesn't wait"""
    return "xorl %r14d, %r14d\n1:\n" + NAP + "cmpq $1, %rax; je 2f; ja 9f; jmp 1b\n" + f"2: cmpq ${ends + 2}, %r14; ja 9f\n" + done("0x600d") + "9:\n" + done("0xbad")
def dozer(i, to, words, most):
    """like `reader`, but sleeps when there is no character.  Somebody else, `receiver`, is awake until it has a message from all of these, so the answer is always 0.  Each answer 0 needs a character, a message or the end of a process, so there are not more than `most`.  If a
    character woke nobody, it would sleep for ever, and `receiver` would wait for ever"""
    s = f"xorl %r14d, %r14d\n1: movq $8, %rax; int $0x80\n" + check(0) + "cmpq $256, %rdi; ja 9f; jne 2f\n" + NAP + check(0) + "jmp 1b\n"
    s += f"2: movq %rdi, %r13; orq ${i << 6}, %rdi; movq $7, %rax; int $0x80\n" + check(0) + f"cmpq $63, %r13; jne 1b\ncmpq ${most}, %r14; ja 9f\n"
    for j, x in enumerate(words): s += f"movabs ${x}, %rax; movq %rax, ({D+0x400+8*j})\n"
    s += "3:\n" + sysc(3, to, D + 0x400, 8) + "cmpq $5, %rax; je 3b\n" + check(0)
    return s + done("0x600d") + "9:\n" + done("0xbad")
def rester(i, to, words, most):
    """like `dozer`, but nobody stays awake for it: if all sleep, the kernel waits until something is typed, and then the answer is 1"""
    s = f"xorl %r14d, %r14d\n1: movq $8, %rax; int $0x80\n" + check(0) + "cmpq $256, %rdi; ja 9f; jne 2f\n" + NAP + "cmpq $1, %rax; ja 9f; jmp 1b\n"
    s += f"2: movq %rdi, %r13; orq ${i << 6}, %rdi; movq $7, %rax; int $0x80\n" + check(0) + f"cmpq $63, %r13; jne 1b\ncmpq ${2 * most}, %r14; ja 9f\n"
    for j, x in enumerate(words): s += f"movabs ${x}, %rax; movq %rax, ({D+0x400+8*j})\n"
    s += "3:\n" + sysc(3, to, D + 0x400, 8) + "cmpq $5, %rax; je 3b\n" + check(0)
    return s + done("0x600d") + "9:\n" + done("0xbad")
def server(toks, total):
    """accepts `total` messages of two words: a number, with which the sender always lies about who it is, and the token of the sender, which the server knows.  Asks the kernel who has sent each of them (11), before it comes, when it is there, and once more; then closes its window itself, and sends itself a message"""
    s = f"movq ${total}, %r15\n" + sysc(11) + check(0) + "1:\n" + f"movq $0, ({D+0x800}); movq $0, ({D+0x808})\n" + sysc(2, D + 0x800, 2) + check(0) + f"movq ({D+0x808}), %rbx\n" + sysc(11)
    s += f"cmpq $16, %rax; ja 9f; je 2f; cmpq $0, ({D+0x808}); je 9f; jmp 3f\n2: cmpq $0, %rbx; jne 9f\n"     # 16: nothing had come before; else something is there
    s += f"3: cmpq $0, ({D+0x808}); jne 4f; movq $10, %rax; int $0x80; cmpq $1, %rax; ja 9f; jmp 3b\n4:\n" + sysc(11) + "cmpq $16, %rax; jae 9f; movq %rax, %r12; movabs $tok, %rbx; movq (%rbx,%rax,8), %rcx\n"
    s += f"cmpq $0, %rcx; je 9f; cmpq %rcx, ({D+0x808}); jne 9f; cmpq %rax, ({D+0x800}); je 9f\n" + sysc(11) + "cmpq %rax, %r12; jne 9f\ndecq %r15; jnz 1b\n"
    s += sysc(2, D + 0x800, 0) + check(0) + sysc(11) + check(16) + sysc(2, D + 0x800, 1) + check(0) + sysc(11) + check(16) + sysc(3, 1, D + 0x400, 1) + check(0) + sysc(11) + check(1) + done("0x600d") + "9:\n" + done("0xbad")
    return s + "tok: .quad " + ",".join(str(toks.get(i, 0)) for i in range(16)) + "\n"
def liar(rng, me, n, tok):
    """sends n messages to the process 1, and says each time that it is somebody else.  The last one that has used its own window was the first process, when it was loaded"""
    s = sysc(11) + check(0) + f"movabs ${tok}, %rax; movq %rax, ({D+0x408})\n"
    for _ in range(n):
        s += f"movq ${rng.choice([x for x in range(17) if x != me])}, %rax; movq %rax, ({D+0x400})\nmovl ${rng.choice([1, 1, 500, 20000])}, %ecx; 1: decl %ecx; jnz 1b\n"
        s += "3:\n" + sysc(3, 1, D + 0x400, 2) + "cmpq $5, %rax; je 3b\n" + check(0)
    return s + sysc(11) + check(0) + done("0x600d") + "9:\n" + done("0xbad")
def porter(clients, others, total):
    """answers `total` knocks of the processes in `clients`, each by a knock at the one that has knocked, and sleeps when nobody has.  Only these and the processes in `others`, whose knocks it doesn't answer, may ever have knocked"""
    a, b = sum(1 << c for c in clients), sum(1 << c for c in others)
    s = f"movq ${total}, %r15\n1:\n" + sysc(13) + "movq %rax, %r12; cmpq $0, %rax; jne 3f; movq $10, %rax; int $0x80; cmpq $1, %rax; ja 9f; jmp 1b\n"
    s += f"3: andq $~{a | b}, %rax; jne 9f; andq ${a}, %r12\n4: bsfq %r12, %rbx; jz 1b; btrq %rbx, %r12; movq $12, %rax; movq %rbx, %rdi; int $0x80\n" + check(0)
    return s + "decq %r15; jnz 4b; cmpq $0, %r12; jne 9f\n" + done("0x600d") + "9:\n" + done("0xbad")
def caller(rng, n, others):
    """knocks n times at the process 1, and waits each time until that one has knocked back"""
    s, b = "", sum(1 << c for c in others)
    for _ in range(n):
        s += f"movl ${rng.choice([1, 1, 500, 20000])}, %ecx; 1: decl %ecx; jnz 1b\n" + sysc(12, 1) + check(0)
        s += "2:\n" + sysc(13) + f"movq %rax, %rbx; andq $~{2 | b}, %rax; jne 9f; testq $2, %rbx; jne 3f; movq $10, %rax; int $0x80; cmpq $1, %rax; ja 9f; jmp 2b\n3:\n"
    return s + done("0x600d") + "9:\n" + done("0xbad")
def rowdy(rng, me, n):
    """knocks n times at anybody, also at processes that aren't there and at itself"""
    s = sysc(13) + f"andq $~{1 << me}, %rax\n" + check(0)
    for _ in range(n):
        x = rng.choice([1, 1, 1, me, 16, 17, 2**47, 2**64 - 1] + list(range(16)))
        s += sysc(12, x) + (check(4) if x > 15 else check(0) + sysc(13) + f"btq ${me}, %rax; jnc 9f\n" if x == me else "testq $~4, %rax; jne 9f\n")
    return s + done("0x600d") + "9:\n" + done("0xbad")
def host(clients, guests, total):
    """takes `total` messages of two words: each client knocks, and then the window is open for that client only, and it is told so by a knock; whoever else tries must be refused, so the word is that of the client, whom the kernel names as the sender.
    At last everybody may use the window again, and `guests` messages of others come in"""
    a = sum(1 << c for c in clients)
    opens = f"movq $0, ({D+0x808})\n" + sysc(2, D + 0x800, 2) + check(0)
    wait = "{0}: " + sysc(11) + "cmpq $16, %rax; jne {1}f; movq $10, %rax; int $0x80; cmpq $1, %rax; ja 9f; jmp {0}b\n{1}:\n"
    s = sysc(14, 15) + check(4) + sysc(14, 2**64 - 1) + check(0) + sysc(14, 16) + check(0) + f"movq ${total}, %r15\n1:\n" + sysc(13) + f"andq ${a}, %rax; movq %rax, %r12; jne 4f; movq $10, %rax; int $0x80; cmpq $1, %rax; ja 9f; jmp 1b\n"
    s += "4: bsfq %r12, %rbx; jz 1b; btrq %rbx, %r12; movq $14, %rax; movq %rbx, %rdi; int $0x80\n" + check(0) + opens + "movq $12, %rax; movq %rbx, %rdi; int $0x80\n" + check(0) + wait.format(5, 6)
    s += f"cmpq %rbx, %rax; jne 9f; cmpq %rbx, ({D+0x800}); jne 9f; cmpq $0, ({D+0x808}); je 9f\ndecq %r15; jnz 4b\n"
    s += "xorl %r13d, %r13d\n" + sysc(14, 2**47) + check(0)
    for _ in range(guests): s += opens + wait.format(5, 6) + f"cmpq %rax, ({D+0x800}); jne 9f; btq %rax, %r13; jc 9f; btsq %rax, %r13; movq ${a}, %rcx; btq %rax, %rcx; jc 9f\n"
    return s + done("0x600d") + "9:\n" + done("0xbad")
def guest(rng, me, n):
    """knocks at the process 1, and when that one has knocked back, sends it one message, once: it must arrive at the first try, n times"""
    s = f"movq ${me}, ({D+0x400}); movq ${rng.getrandbits(31) | 1}, ({D+0x408})\n"
    for _ in range(n):
        s += f"movl ${rng.choice([1, 1, 500, 20000])}, %ecx; 1: decl %ecx; jnz 1b\n" + sysc(12, 1) + check(0)
        s += "2:\n" + sysc(13) + "testq $2, %rax; jne 3f; movq $10, %rax; int $0x80; cmpq $1, %rax; ja 9f; jmp 2b\n3:\n" + f"movl ${rng.choice([1, 1, 500, 20000])}, %ecx; 1: decl %ecx; jnz 1b\n" + sysc(3, 1, D + 0x400, 2) + check(0)
    return s + done("0x600d") + "9:\n" + done("0xbad")
def pushy(rng, me):
    """sends messages to the process 1 as fast as it can, until one arrives; before, each must be refused with 5"""
    s = f"movq ${me}, ({D+0x400}); movq ${rng.getrandbits(31) | 1}, ({D+0x408})\n"
    return s + f"1:\n" + sysc(3, 1, D + 0x400, rng.choice([1, 2])) + "cmpq $5, %rax; je 1b\n" + check(0) + done("0x600d") + "9:\n" + done("0xbad")
def lender(rng, n):
    """starts 2n processes from its own page, one after the other.  Asks the kernel for the name of each: it must end in the number, and be higher than that of the last one that had this number, whose name nobody has any more.
    Sleeps until that process has hailed it, which it must be told once; hails it, which ends then; and from then on nobody has that name.  `child2` hails it once more before it ends, and nobody else may be taken for it"""
    who, hail = "movq $15, %rax; movq %r12, %rdi; int $0x80\n", "movq $16, %rax; movq %rbx, %rdi; int $0x80\n"
    s = f"movl ${n}, %r13d\n1:\n"
    for c in ("child", "child2"):
        off = rng.randrange(0x100000, 0x7ffffff) << 12
        s += f"5: movq $0, %rax; movabs ${off}, %rdi; addq ${c}, %rdi; subq $0x400000, %rdi; movabs $0x400123, %rsi; int $0x80; cmpq $16, %rax; je 5b; ja 9f; movq %rax, %r12\n"
        s += who + "movq %rax, %r15; movq %rax, %rbx; shrq $1, %rbx; movq %rbx, %rcx; andq $15, %rcx; cmpq %rcx, %r12; jne 9f\n"
        s += f"movq {D+0x100}(,%r12,8), %rdi; cmpq %rdi, %rbx; jbe 9f; movq %rbx, {D+0x100}(,%r12,8)\ncmpq $0, %rdi; je 2f; movq $16, %rax; int $0x80\n" + check(4)
        s += "2: testq $1, %r15; jne 3f; movq $10, %rax; int $0x80; cmpq $1, %rax; ja 9f\n" + who + "movq %rax, %r15; shrq $1, %rax; cmpq %rax, %rbx; jne 9f; jmp 2b\n3:\n"
        s += who + "leaq (%rbx,%rbx), %rcx; cmpq %rcx, %rax; jne 9f\n" + hail + check(0) + "6:\n" + hail + "cmpq $4, %rax; je 7f; cmpq $0, %rax; jne 9f; jmp 6b\n7:\n" + who + "shrq $1, %rax; cmpq %rax, %rbx; je 9f\n"
    s += "decl %r13d; jnz 1b\n" + done("0x600d") + "9:\n" + done("0xbad")
    # a new process: nobody has hailed it, whoever had its number before.  If something is wrong, it never ends
    who = "movq $15, %rax; movq $MYSELF, %rdi; int $0x80\n"
    for c in ("child", "child2"):
        s += c + ": " + who + "testq $1, %rax; jne 9f; movq %rax, %rbx; shrq $1, %rbx; movq %rbx, %rcx; andq $15, %rcx; cmpq $MYSELF, %rcx; jne 9f\n" + hail + check(0)
        s += "1:\n" + who + "testq $1, %rax; jne 2f; movq $10, %rax; int $0x80; cmpq $1, %rax; ja 9f; jmp 1b\n2: shrq $1, %rax; cmpq %rax, %rbx; jne 9f\n"
        s += f"movl ${rng.randrange(1, 3000)}, %ecx; 1: decl %ecx; jnz 1b\nmovq $6, %rax; int $0x80\n" if c == "child" else hail + check(0) + "ud2\n"
        s += "9: jmp 9b\n"
    return s
def hasty(rng, me, n):
    """hails n names, of processes that are there, or were, or will be, or never; and now and then itself, which it is told once"""
    s = ""
    for x in (16, 17, 2**47, 2**64 - 1): s += sysc(15, x) + check(0)
    for _ in range(n):
        x = rng.choice([0, 15, 2**52 + me, 2**64 - 16 + me] + [None] * 4 + [rng.randrange(1, 40) * 16 + rng.randrange(16) for _ in range(12)])
        if x is None: s += sysc(15, me) + "testq $1, %rax; jne 9f; movq %rax, %rbx; shrq $1, %rax; movq %rax, %rdi; movq $16, %rax; int $0x80\n" + check(0) + sysc(15, me) + "incq %rbx; cmpq %rax, %rbx; jne 9f\n" + sysc(15, me) + "decq %rbx; cmpq %rax, %rbx; jne 9f\n"
        else: s += sysc(16, x) + (check(4) if x < 16 or x >= 2**52 else f"testq $~4, %rax; jne 9f\n" + (sysc(15, me) + f"testq $1, %rax; jne 9f\n" if x % 16 != me else sysc(15, me)))
    return s + done("0x600d") + "9:\n" + done("0xbad")
def evil(code): return "movq $0x800000, %rsp\n" + code + "\n" + done("0xbad")
def privileged(rng):
    """flags that a program can't change stay as they are, also through the kernel"""
    return f"movq $0x800000, %rsp; pushq $0x3f7ed7; popfq; pushfq; popq %rbx; movq ${0x254DD5 & 0x3f7ed7 & ~0x10100 | 0x202}, %rcx; andq $~0x100, %rbx; cmpq %rcx, %rbx; jne 9f\n" + \
        "int $0x80; pushfq; popq %rbx; andq $0x3000, %rbx; jne 9f\n" + done("0x600d") + "9:\n" + done("0xbad")

def scenario(name, seed):
    rng = random.Random(seed)
    if name == "spin": return [(spin(rng, 1000), 0x600d, None) for _ in range(rng.randrange(1, 7))]
    if name == "memory": return [(memory(rng, i % 2 == 0), 0x600d, None) for i in range(2)] + [(spin(rng, 500), 0x600d, None)]     # two, because three may want more than their shares
    if name == "message":
        a, t = sender(rng, 1, 6); b, u = sender(rng, 1, 6)
        return [(receiver(12), 0x600d, (t + u) % 2**64), (a, 0x600d, None), (spin(rng, 500), 0x600d, None), (b, 0x600d, None)]
    if name == "family": return [(family(rng), 0x600d, "child"), (jit(rng), 0x600d, None), (spin(rng, 500), 0x600d, None), (jit(rng), 0x600d, None), (family(rng), 0x600d, "child")]
    if name == "generations": return [(generations(rng, 80), 0x600d, None), (spin(rng, 500), 0x600d, None), (generations(rng, 70), 0x600d, None)]
    if name == "greedy": return [(greedy(), 0x600d, None), (spin(rng, 300), 0x600d, None), (greedy(), 0x600d, None), (modest(rng, (1, 3), 40), 0x600d, None)]
    if name == "console":
        ws = [writer(rng, i, rng.choice([1, 40, 300, 900])) for i in range(rng.randrange(1, 5))]
        return [(a, 0x600d, t) for a, t in ws] + [(spin(rng, 300), 0x600d, None)]
    if name == "input":        # several programs read at once: each character goes to one of them
        n = rng.randrange(1, 5)
        return [(reader(i), 0x600d, ("reads", n, seed)) for i in range(n)] + [(spin(rng, 300), 0x600d, None)]
    if name == "parent": return [(parent(rng, 60), 0x600d, None), (spin(rng, 300), 0x600d, None), (parent(rng, 40), 0x600d, None)][:rng.choice([2, 3, 3])]
    if name == "sleep":        # senders that don't sleep; two that sleep in turn; one that waits for processes; one that waits until nobody else is awake
        a, t = sender(rng, 1, 6); b, u = sender(rng, 1, 6); n = rng.choice([1, 20, 60]); m = rng.choice([5, 30]); ends = m + 9     # with one for the character that is typed
        return [(sleepy(12, ends), 0x600d, (t + u) % 2**64), (a, 0x600d, None), (pair(True, 4, n, ends), 0x600d, None), (pair(False, 3, n, ends), 0x600d, None), (b, 0x600d, None), (patient(rng, m, ends), 0x600d, None), (last(ends), 0x600d, None)]
    if name == "typed":        # several programs sleep until something is typed; one is awake until all of them have ended their work.  It is the first, so that their messages can't get into the window of its loader
        n = rng.randrange(1, 5); ws = [[rng.getrandbits(64) | 1 for _ in range(8)] for _ in range(n)]; most = len(incoming(n, seed)) + n + 5
        return [(receiver(n), 0x600d, sum(map(sum, ws)) % 2**64)] + [(dozer(i, 1, ws[i], most), 0x600d, ("reads", n, seed)) for i in range(n)] + [(spin(rng, 300), 0x600d, None)]
    if name in ("rest", "announce"):         # the same, but nobody stays awake: when all sleep, the kernel waits until something is typed.  In `announce` the last one that is awake never reads: the others have to be woken by the port
        n = rng.randrange(1, 5); ws = [[rng.getrandbits(64) | 1 for _ in range(8)] for _ in range(n)]; most = len(incoming(n, seed)) + n + 5
        return [(sleepy(n, 2 * most, True, 50000 if name == "announce" else 0), 0x600d, sum(map(sum, ws)) % 2**64)] + [(rester(i, 1, ws[i], most), 0x600d, ("reads", n, seed)) for i in range(n)]
    if name == "who":          # a server that asks who has sent each message, and up to five programs that lie about it
        n = rng.randrange(1, 6); k = [rng.choice([1, 5, 12]) for _ in range(n)]; toks = {i + 2: rng.getrandbits(63) | 1 for i in range(n)}
        return [(server(toks, sum(k)), 0x600d, None)] + [(liar(rng, i + 2, k[i], toks[i + 2]), 0x600d, None) for i in range(n)]
    if name == "knock":        # a server that answers knocks, up to five programs that wait for the answer each time, and one that knocks at everybody all the time
        n = rng.randrange(1, 6); k = [rng.choice([1, 5, 30]) for _ in range(n)]; me = n + 2
        return [(porter(range(2, me), [me], sum(k)), 0x600d, None)] + [(caller(rng, x, [me]), 0x600d, None) for x in k] + [(rowdy(rng, me, 100), 0x600d, None)]
    if name == "only":         # a server whose window only one client at a time may use, up to five clients that knock and then send once, and up to three programs that send all the time
        n = rng.randrange(1, 6); k = [rng.choice([1, 5, 30]) for _ in range(n)]; g = rng.randrange(1, 4)
        return [(host(range(2, n + 2), g, sum(k)), 0x600d, None)] + [(guest(rng, i + 2, x), 0x600d, None) for i, x in enumerate(k)] + [(pushy(rng, n + 2 + i), 0x600d, None) for i in range(g)]
    if name == "names":        # up to three programs that start processes, whose numbers come again and again, and talk to each by its name; and one that hails names at random
        k = rng.randrange(1, 4)
        return [(lender(rng, rng.choice([1, 10, 25])), 0x600d, None) for _ in range(k)] + [(hasty(rng, k + 1, 30), 0x600d, None)] + [(spin(rng, 200), 0x600d, None)] * rng.randrange(2)
    if name == "stop": return [(evil(rng.choice(list(EVIL.values()))), 0, None) for _ in range(2)]     # everything is over soon
    if name.startswith("evil"):
        ks = list(EVIL)[int(name[4:]) * 6:][:6]
        return [(evil(EVIL[k]), 0, None) for k in ks] + [(spin(rng, 500), 0x600d, None), (privileged(rng), 0x600d, None)]
    raise SystemExit("unknown scenario")
def typed(ps):
    """what comes in at the serial port: random characters below 63, and a 63 for each program that reads"""
    n = max([t[1] for _, _, t in ps if isinstance(t, tuple)], default=0)
    return incoming(n, next(t[2] for _, _, t in ps if isinstance(t, tuple))) if n else b""
def incoming(n, seed):
    rng = random.Random(1000 + seed)
    return bytes(rng.randrange(63) for _ in range(rng.choice([0, 5, 100, 700]))) + b"\x3f" * n
def assemble(src, at=0x400000):
    open("prog.s", "w").write(".text\n.code64\n" + src)
    subprocess.run(["as", "-o", "prog.o", "prog.s"], check=True)
    subprocess.run(["ld", f"-Ttext={at:#x}", "--oformat=binary", "-e", hex(at), "-o", "prog.out", "prog.o"], check=True, stderr=subprocess.DEVNULL)
    b = open("prog.out", "rb").read()
    return b.ljust(-(-len(b) // 4096) * 4096, b"\0")
BUF = 0x20000
def loader():
    """waits for half pages, each followed by a word: 1 if more pages come, 2 after the last page"""
    s = sysc(1, BUF, 1) + check(0) + sysc(1, BUF + 4096, 1) + check(0) + "movq $0x400000, %r12\n1:\n"
    for h in (0, 0x800):
        s += f"movq $0, ({BUF+0x800+h})\n" + sysc(2, BUF + h, 257) + check(0) + f"2: cmpq $0, ({BUF+0x800+h}); je 2b\n"
    s += f"movq ({BUF+0x1000}), %r13; movq $4, %rax; movq %r12, %rdi; movq ${BUF}, %rsi; int $0x80\n" + check(0) + "addq $4096, %r12; cmpq $1, %r13; je 1b\n"
    return s + sysc(1, D, 1) + check(0) + sysc(1, 0x7ff000, 1) + check(0) + "movq $0x400000, %rax; jmp *%rax\n9: ud2\n"
def init(sizes):
    """`sizes`: how many pages each program has"""
    s, page = sysc(1, D, 1) + check(0), 2
    # first all processes, so that program i is process i + 1 even if programs start others
    for i, n in enumerate(sizes): s += sysc(0, 0x10000, 0x401000) + check(i + 1)
    for i, n in enumerate(sizes):
        for k in range(n):
            for h in (0, 0x800):
                s += f"movq ${0x400000 + (page + k) * 4096 + h}, %rsi; movq ${1 + (k == n - 1)}, %rdx; movq ${i + 1}, %rdi; call send\n"
        page += n
    # no stack is needed: a call would need one, so it has one in its page of data
    s = s.replace("%rax; jne 9f\n", "%rax; jne 9f\nmovq $0x601000, %rsp\n", 1) + done("0x600d")
    return s + f"""send: movq $256, %rcx; movq %rdi, %r8; movq ${D+0x400}, %rdi; cld; rep movsq; movq %rdx, (%rdi)
3: movq $3, %rax; movq %r8, %rdi; movq ${D+0x400}, %rsi; movq $257, %rdx; int $0x80; cmpq $5, %rax; je 3b
cmpq $0, %rax; jne 9f; ret
9:
""" + done("0xbad")
def write(name, div, seed, out="image.bin"):
    ps = scenario(name, seed)
    bs = [assemble(p[0].replace("MYSELF", str(i + 1))) for i, p in enumerate(ps)]
    b = assemble(init([len(b) // 4096 for b in bs])) + assemble(loader(), 0x10000) + b"".join(bs)
    assert len(b) <= 65536 and len(assemble(loader(), 0x10000)) == 4096 and len(assemble(init([len(b) // 4096 for b in bs]))) == 4096, len(b)
    open(out, "wb").write(b.ljust(65536, b"\0"))
    open("serial.in", "wb").write(typed(ps) or (b"!" if name == "sleep" else b""))
    open("divisor.bin", "wb").write(struct.pack("<H", div))
    return ps
if __name__ == "__main__": write(sys.argv[1], int(sys.argv[2]), int(sys.argv[3]))
