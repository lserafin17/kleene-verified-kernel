#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""As run.py, with the kernel that the verified compiler has made (asm/testing/build_cc.sh).   python3 run_cc.py [SEEDS] [false]   (`false`: without CompCert's optimizations)"""
import os, subprocess, sys
import programs, run
n, tot, fails = 0, [0] * 5, 0
os.environ["OPT"] = sys.argv[2] if len(sys.argv) > 2 else "true"
os.environ.pop("KEEP", None)
def code(f): s = open(f).read(); return s[:s.index("\t.quad")] + s[s.index(".section", s.index("\t.quad")):]
first = None
for seed in range(int(sys.argv[1]) if len(sys.argv) > 1 else 3):
    for name in run.SCEN:
        # without optimizations, the kernel's own work takes about 7 units of the timer (6 microseconds): with an interval of 7 programs get hardly one instruction per turn, and some runs don't end within a minute
        ps = programs.write(name, [40, 7 if os.environ["OPT"] == "true" else 10, 100, 15, 23][seed % 5], seed)
        subprocess.run(["sh", "../../asm/testing/build_cc.sh"], check=True)
        os.environ["KEEP"] = "1"
        e, c = run.judge(ps)
        n += 1; fails += bool(e)
        if c: tot = [a + b for a, b in zip(tot, c)]
        print(name, seed, "calls, timer, faults, port, ends:", c, e or "ok", flush=True)
# compile once more, with the last image: the code must be the same as with the first
a = open("code2.s").read()
del os.environ["KEEP"]
subprocess.run(["sh", "../../asm/testing/build_cc.sh"], check=True)
print("the compiler makes the same of the last image:", a == open("code2.s").read())
print(f"{n} runs, {fails} wrong; {tot[0]} system calls, {tot[1]} timer interrupts, {tot[2]} faults, {tot[3]} interrupts by the serial port, {tot[4]} processes have ended, {run.written} characters written, {run.read} read")
