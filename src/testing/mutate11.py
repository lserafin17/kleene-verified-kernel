#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Changes one thing in the machine code or the interrupt table of Entry.lean at a time.  Do the unchanged proofs reject it, and do the runs
in QEMU notice it?  python3 testing/mutate11.py [N | from K [HOW MANY] | only PATTERN]   (in src/, after `lake build`; needs QEMU for the second question)"""
import os, random, re, shutil, subprocess, sys, tempfile
sys.path.insert(0, "testing/boot")
S = open("Entry.lean").read()
a = S.index("def code : List Instr := ["); b = S.index("/-! ## Part 2.")
head, body, rest = S[:a], S[a:b], S[b:]
ins = [(m.start(), m.end()) for m in re.finditer(r'\.(?:push|pushm|pop|st|ld|lea|call|test|jz|jmp|imm|shl|cr3)(?: (?:\([^)]*\)|"[a-z]*"|\w+))+|\.cld|\.iretq|\.hlt', body)]
assert len(ins) == 71, len(ins)
def rep(i, t): return head + body[:ins[i][0]] + t + body[ins[i][1]:] + rest
M = []
for i, (u, v) in enumerate(ins):
    t = body[u:v]
    if i == 67: continue                                            # never executed
    M.append((f"{i}: {t} left out", rep(i, f".jmp {i + 1}")))
    if m := re.match(r"\.st \(fr (\d+)\) (\d+)", t):
        M.append((f"{i}: {t} stores the next register", rep(i, f".st (fr {m[1]}) {(int(m[2]) + 1) % 16}")))
        M.append((f"{i}: {t} stores to the next place", rep(i, f".st (fr {(int(m[1]) + 1) % 18}) {m[2]}")))
    if m := re.match(r"\.ld (\d+) \(fr (\d+)\)", t): M.append((f"{i}: {t} loads the next word", rep(i, f".ld {m[1]} (fr {int(m[2]) + 1})")))
    if m := re.match(r"\.pushm \(fr (\d+)\)", t): M.append((f"{i}: {t} takes the word before", rep(i, f".pushm (fr {int(m[1]) - 1})")))
for i, t in [(1, ".push 1"), (1, ".push 2"), (4, ".push 0"), (4, ".push 2"), (4, ".push 3"), (7, ".push 0"), (7, ".push 1"), (7, ".push 2"), (8, ".jmp 12"), (10, ".push 0"), (10, ".push 1"), (0, ".push 5"), (2, ".jmp 12"), (5, ".jmp 12"), (42, ".jz 41"), (43, ".shl 0 11"), (45, ".push 16"), (48, ".push 8"), (48, ".push uss"), (70, ".jmp 43"), (70, ".jmp 40"), (37, '.call "boot"'),
             (37, ".imm 0 16764928"), (37, ".imm 0 16769024"), (37, ".imm 0 16777216"), (37, ".imm 0 16760833"), (37, ".imm 1 kcr3")]:
    M.append((f"{i}: {body[ins[i][0]:ins[i][1]]} becomes {t}", rep(i, t)))
def sub(x, y): assert rest.index(x) < rest.index("/-! ## Part 3."), x; M.append((f"{x} becomes {y}".replace("\n", ""), head + body + rest.replace(x, y, 1)))
sub("then (3, false) else if hasErr v", "then (3, true) else if hasErr v")
sub("if v = 128 then (0, true)", "if v = 128 then (0, false)")
sub("if hasErr v then (10, false) else", "if hasErr v then (9, false) else")
sub("else (9, false)\n", "else (10, false)\n")
sub("else (9, false)\n", "else (9, true)\n")
sub("if v = 36 then (6, false)", "if v = 36 then (3, false)")
sub("if v = 36 then (6, false)", "if v = 36 then (6, true)")
sub("if v = 36 then (6, false)", "if v = 37 then (6, false)")
sub("else if 32 ≤ v then (3, false)", "else if 33 ≤ v then (3, false)")
def proofs(src):
    with tempfile.TemporaryDirectory() as d:
        open(d + "/Entry.lean", "w").write(src)
        return subprocess.run(["lake", "env", "lean", d + "/Entry.lean"], capture_output=True, text=True).returncode == 0
def runs(src):
    """the first thing that goes wrong in QEMU"""
    import programs, run
    here = os.getcwd()
    with tempfile.TemporaryDirectory() as d:
        # only the definitions, which is all that Stub.lean needs
        open(d + "/Entry.lean", "w").write(src[:src.index("/-! ## Part 3.")] + "end MIR.Calls.Paging.Process.Trap.Entry\n")
        subprocess.run(["lake", "env", "lean", "--root=" + d, "-o", d + "/Entry.olean", d + "/Entry.lean"], check=True, capture_output=True)
        lp = subprocess.run(["lake", "env", "printenv", "LEAN_PATH"], capture_output=True, text=True).stdout.strip()
        out = subprocess.run(["lean", "--run", "testing/Stub.lean"], env={**os.environ, "LEAN_PATH": d + ":" + lp}, capture_output=True, text=True)
        assert out.returncode == 0, out.stderr + out.stdout
    os.chdir("testing/boot")
    try:
        open("stub.s", "w").write(out.stdout)
        os.environ["KEEP"] = "1"
        for seed in (1, 0):
            for name in run.SCEN:
                ps = programs.write(name, [40, 7][seed], seed)
                if subprocess.run(["sh", "build.sh"], capture_output=True).returncode: return "the kernel can't be linked"
                try: e = run.judge(ps, 6)[0]
                except Exception as x: e = repr(x)
                if e: return f"{name} {seed}: {e[:90]}"
    finally: os.chdir(here)
if __name__ == "__main__":
    if sys.argv[1:2] == ["only"]: M = [m for m in M if re.match(sys.argv[2], m[0])]
    elif sys.argv[1:2] == ["from"]: M = M[int(sys.argv[2]):][:int((sys.argv[3:] or [999])[0])]
    elif len(sys.argv) > 1: random.seed(1); M = random.sample(M, min(int(sys.argv[1]), len(M)))
    assert proofs(S) and not runs(S)
    n = [0, 0, 0, 0]
    for name, src in M:
        p, r = proofs(src), runs(src)
        n[0] += 1; n[1] += not p; n[2] += bool(r); n[3] += p and not r
        print(name, "| proofs:", "ACCEPT" if p else "reject", "| QEMU:", r or "NOTHING", flush=True)
    os.remove("testing/boot/stub.s")
    print(f"{n[0]} changes: {n[1]} rejected by the proofs, {n[2]} noticed in QEMU, {n[3]} by neither")
