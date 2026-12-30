#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Alters the machine code of UserCode.lean, one or two instructions at a time, and checks whether the proofs still accept it.   python3 testing/mutate12.py [NUMBER] [SEED]   (from src/, after `lake build UserCode`)
Instructions 0 to 35 are those of Entry.lean, which mutate11.py alters; here most changes are to the others."""
import os, random, re, subprocess, sys, tempfile
n = int(sys.argv[1]) if len(sys.argv) > 1 else 60
rng = random.Random(int(sys.argv[2]) if len(sys.argv) > 2 else 1)
with open("Show12.lean", "w") as f:
    f.write("import UserCode\nopen MIR.Calls.Paging.Process.Trap.Entry.UserCode\ndef main : IO Unit := ucode.forM fun i => IO.println (reprStr i)\n")
out = subprocess.run(["lake", "env", "lean", "--run", "Show12.lean"], capture_output=True, text=True, check=True).stdout
os.remove("Show12.lean")
short = lambda t: re.sub(r"MIR\.Calls\.Paging\.Process\.Trap\.Entry\.(UserCode\.)?U?Instr\.", ".", t).strip()
code = [short(l) for l in out.strip().split("\n")]
assert len(code) == 76, len(code)
muts = []
for i, x in enumerate(code):
    weight = 1 if i < 36 else 3
    alts = [[(i, ".mov 0 0")]] if x != ".mov 0 0" else []             # leave it out (a copy of rax to itself)
    if i + 1 < 76 and code[i + 1] != x: alts.append([(i, code[i + 1]), (i + 1, x)])       # exchange it with the next one
    for m in re.finditer(r"\d+", x):                                 # another number: register, word, place or constant
        a = int(m.group())
        for b in {a + 1, a - 1, a ^ 4} if a < 200 else {a + 1, a - 1, a + 4096}:
            if b >= 0 and not (a < 16 and b > 15): alts.append([(i, x[:m.start()] + str(b) + x[m.end():])])
    muts += [(a, weight) for a in alts]
pool = [a for a, w in muts for _ in range(w)]
rng.shuffle(pool)
seen, todo = set(), []
for a in pool:
    if str(a) not in seen: seen.add(str(a)); todo.append(a)
src = open("UserCode.lean").read()
b, e = src.index("def ucode : List UInstr :="), src.index("/-- where `user` begins -/")
# the list is written out, with `fr i` for the words of `frame`, as in the original
word = lambda x: re.sub(r"\b(\d{6})\b", lambda m: f"(fr {int(m.group()) - 131141})" if 131141 <= int(m.group()) < 131159 else m.group(), x)
def text(a):
    c = list(code)
    for i, x in a: c[i] = x
    return src[:b] + "def ucode : List UInstr := [" + ", ".join(map(word, c)) + "]\n" + src[e:]
def accepted(a):
    open("Mut12.lean", "w").write(text(a))
    r = subprocess.run(["lake", "env", "lean", "Mut12.lean"], capture_output=True, text=True)
    # a run that ends without a verdict, for lack of memory say, doesn't count
    assert (r.returncode == 0 or "error" in r.stdout) and "unknown module" not in r.stdout, "no verdict"
    return r.returncode == 0 and "error" not in r.stdout
assert accepted([]), "the original written out isn't accepted"
kept = []
for k, a in enumerate(todo[:n]):
    ok = accepted(a)
    if ok: kept.append(a)
    print(k, "; ".join(f"{i}: {code[i]} -> {x}" for i, x in a), "ACCEPTED" if ok else "rejected", flush=True)
os.remove("Mut12.lean")
print(f"{min(n, len(todo))} altered versions, {len(kept)} accepted")
