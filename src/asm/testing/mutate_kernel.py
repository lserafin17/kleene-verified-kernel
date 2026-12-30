#!/usr/bin/env python3
# SPDX-License-Identifier: LicenseRef-INRIA-CompCert
"""Does the comparison in compare_kernel.sh notice a wrong compiler?  Changes one instruction of the kernel's assembly at a time.
python3 mutate_kernel.py [N] [SEED]   (after compare_kernel.sh)"""
import random, re, subprocess, sys
n = int(sys.argv[1]) if len(sys.argv) > 1 else 60
rng = random.Random(int(sys.argv[2]) if len(sys.argv) > 2 else 1)
L = open("s10true.s").read().split("\n")
SWAP = {"addq": "subq", "subq": "addq", "andq": "orq", "orq": "andq", "shlq": "shrq", "shrq": "shlq", "salq": "shrq", "leaq": "movq", "imulq": "addq", "xorq": "orq",
        "je": "jne", "jne": "je", "jb": "jbe", "jbe": "jb", "ja": "jae", "jae": "ja", "sete": "setne", "setne": "sete", "setb": "setbe", "setae": "seta", "seta": "setae", "setbe": "setb"}
def change(l):
    """all changes of one line"""
    m = re.match(r"\t(\S+) (.*)$", l)
    if not m or m[1].startswith(".") or "%rsp" in l: return []
    op, a = m[1], m[2]; r = []
    if op in SWAP and not (op == "leaq" and "f" in a): r.append(f"\t{SWAP[op]} {a}")
    k = re.search(r"\$(-?\d+)", a)
    if k: r.append(l.replace(k[0], f"${int(k[1]) + 1}", 1))
    k = re.match(r"(-?\d+)\(", a) or re.search(r", (-?\d+)\(", a)
    if k: r.append(l[:l.index(a) + k.start(1)] + str(int(k[1]) + 8) + l[l.index(a) + k.end(1):])
    return r
All = [(i, c) for i, l in enumerate(L) for c in change(l)]
F = "-C debug-assertions=off -C overflow-checks=on -O -A warnings".split()
good, seen, missed = open("rust10.out").read(), 0, []
for i, c in rng.sample(All, min(n, len(All))):
    open("mu.s", "w").write("\n".join(L[:i] + [c] + L[i + 1:]))
    if subprocess.run(["gcc", "-c", "mu.s"], stderr=subprocess.DEVNULL).returncode: continue
    subprocess.run(["ar", "rcs", "libmu.a", "mu.o", "shima.o"], check=True)
    subprocess.run(["rustc", *F, "-o", "xmu", "h10.rs", "-L", ".", "-l", "static=mu"], check=True, stderr=subprocess.DEVNULL)
    try: ok = subprocess.run(["./xmu"], stdin=open("inputs10.txt"), capture_output=True, text=True, timeout=20).stdout == good
    except (subprocess.TimeoutExpired, UnicodeDecodeError): ok = False
    seen += 1
    if ok: missed.append((i, L[i].strip(), c.strip()))
print(f"{len(All)} possible changes, {seen} tried, {seen - len(missed)} noticed")
for m in missed: print("not noticed, line %d: %s -> %s" % m)
