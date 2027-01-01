#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Does the processor use SMEP and SMAP?  The kernel of build.sh, altered: once, right behind `cld` and `clac`, after an interrupt of a program that had AC set, it reads, writes or executes a page of this program.
Each with and without SMEP and SMAP in CR4, and with and without `clac`.  python3 guard.py   (from testing/boot, after build.sh; `lets` in Tlb.lean says what should come out: with both bits, no executing in any case, and no reading and writing if there is `clac`)"""
import os, re, subprocess
import programs, run
stub, start = open("stub.s").read(), open("start.s").read()
F = lambda i: f"KERNEL+{8 * (131141 + i)}(%rip)"
ACC = {"none": "", "read": f"movq {F(16)}, %rax; movb (%rax), %al", "write": "orq $0, 0x600000", "execute": f"movq {F(16)}, %rax; jmp *%rax"}
os.environ["KEEP"] = "1"
programs.write("spin", 40, 8)           # with this number some programs set AC
try:
    for acc, ins in ACC.items():
        for cr4 in ("0x300020", "0x20"):
            for clac in (True, False):
                assert stub.count("stub_36: cld\nclac\n") == 1
                t = f"testl $0x40000, {F(17)}; jz 8f; cmpb $0, ONCE(%rip); jne 8f; movb $1, ONCE(%rip); {ins}\n8:\n" if ins else ""
                open("stub.s", "w").write(stub.replace("stub_36: cld\nclac\n", "stub_36: cld\n" + ("clac\n" if clac else "") + t) + "\n.bss\nONCE: .skip 8\n")
                open("start.s", "w").write(start.replace("$0x300020", "$" + cr4))
                subprocess.run(["sh", "build.sh"], check=True)
                old = run.Q.__init__
                run.Q.__init__ = lambda s, extra=(): old(s, (*extra, "-d", "int", "-D", "int.log"))
                try: e, c = run.judge(programs.write("spin", 40, 8))
                except Exception as x: e = repr(x)
                run.Q.__init__ = old
                log = open("int.log", errors="replace").read()
                f = [(m[1], m[2], m[3]) for m in re.finditer(r"\n\s*\d+: v=(\w+) e=(\w+) i=0 cpl=0 IP=\w+:(\w+)", log) if m[1] in ("0e", "0d", "06")]
                print(f"{acc:8} CR4 {cr4:8} clac {clac!s:5}: faults in the kernel: {len(f)}, first: {f[0] if f else '-'}; programs: {(e or 'ok')[:70]}", flush=True)
finally:
    open("stub.s", "w").write(stub); open("start.s", "w").write(start)
