#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Runs the kernel in QEMU with real programs, and looks at the memory when the processor has halted.
python3 run.py [SEEDS]   (after `lake build` in src/; needs qemu-system-x86_64)"""
import json, os, socket, struct, subprocess, sys, time
import programs
FRAMES = 0x1000000
def sym(name):
    for l in subprocess.run(["nm", "kernel.elf"], capture_output=True, text=True).stdout.splitlines():
        a, _, n = l.split()
        if n == name: return int(a, 16) - 0xffffffff80000000
class Q:
    """QEMU with its monitor"""
    def __init__(self, extra=()):
        if os.path.exists("q.sock"): os.remove("q.sock")
        self.p = subprocess.Popen(["qemu-system-x86_64", "-M", "pc", "-cpu", "qemu64,+nx,+fsgsbase,+smep,+smap", "-accel", "tcg", "-icount", "shift=0,sleep=off", "-m", "64", "-kernel", "kernel.elf", "-display", "none",
                                   "-no-reboot", "-net", "none", "-chardev", "file,id=line,path=serial.out,input-path=serial.in", "-serial", "chardev:line", "-monitor", "none", "-qmp", "unix:q.sock,server,nowait", *extra], stderr=subprocess.PIPE)
        for _ in range(200):
            try: self.s = socket.socket(socket.AF_UNIX); self.s.connect("q.sock"); break
            except OSError: time.sleep(0.05)
        self.f = self.s.makefile("rw"); self.f.readline(); self.cmd("qmp_capabilities")
    def cmd(self, c, **a):
        self.f.write(json.dumps({"execute": c, "arguments": a}) + "\n"); self.f.flush()
        while True:
            l = self.f.readline()
            if not l: raise EOFError("QEMU ended")
            r = json.loads(l)
            if "return" in r: return r["return"]
            if "error" in r: raise RuntimeError(r["error"])
    def hmp(self, c): return self.cmd("human-monitor-command", **{"command-line": c})
    def mem(self, a, n):
        self.cmd("pmemsave", val=a, size=n, filename=os.path.abspath("dump")); return open("dump", "rb").read()
    def close(self):
        self.p.kill(); self.p.wait(); self.s.close()
def ended(r):
    """the processor has halted for good, with interrupts off; while all programs sleep it halts with interrupts on"""
    return "HLT=1" in r and int(r[r.index("FL=") + 3:].split()[0], 16) >> 9 & 1 == 0
def run(timeout=60):
    """until the processor halts with interrupts off: how often `trap` ran for each reason, the kernel's structure as words, and what `note` has seen"""
    q = Q()
    try:
        t = time.time()
        while True:
            r = q.hmp("info registers")
            if ended(r): break
            if time.time() - t > timeout: return "didn't halt: " + r.split("\n")[4], None, None, None
            time.sleep(0.05)
        k = struct.unpack("<131479Q", q.mem(FRAMES - 32, 131479 * 8))
        if q.mem(sym("PANICKED"), 1) != b"\0": return "panic", None, None, None
        n = struct.unpack("<Q", q.mem(sym("LOG"), 8))[0]
        l = struct.unpack(f"<{3 * n}Q", q.mem(sym("LOG") + 8, 24 * n))
        return None, struct.unpack("<4Q", q.mem(sym("COUNT"), 32)), k, [l[3 * i:3 * i + 3] for i in range(n)]
    except (EOFError, OSError): return "QEMU ended (triple fault)", None, None, None
    finally: q.close()
written = read = 0     # characters in all runs
def judge(ps, timeout=60):
    """what went wrong.  `log`: the number of each process that has ended, in this order, and the first two words of its data page then"""
    err, count, k, log = run(timeout)
    if err: return err, None
    bad, first = [], {}
    for q, a, b in log: first.setdefault(q, (a, b))        # programs begin before any number is used again
    if first[0][0] != 0x600d: bad.append(f"init: {first[0][0]:x}")
    for q, (_, want, total) in enumerate(ps, 1):
        a, b = first.get(q, (-1, 0))
        if a != want: bad.append(f"program {q}: {a:x} instead of {want:x}")
        if isinstance(total, (bytes, tuple)): pass            # what it has written or read: see below
        elif total == "child":
            if not any(x == b and y == 0xc41d for x, y, _ in log): bad.append(f"program {q}: its child {b}")
        elif total is not None and b != total: bad.append(f"program {q}: wrong messages")
    # the console: the two upper bits of a character say which program has written it.  Each has written exactly its text, in order, and nobody else anything
    texts, out = [t for _, _, t in ps if isinstance(t, bytes)], open("serial.out", "rb").read()
    global written; written += len(out)
    into = open("serial.in", "rb").read() if any(isinstance(t, tuple) for _, _, t in ps) else b""
    global read; read += len(into)
    if into:
        # readers write what they have read: each character has gone to exactly one of them, and each has got its characters in the order in which they came in
        parts = [bytes(c & 63 for c in out if c >> 6 == i) for i in range(4)]
        ways = {(0, 0, 0, 0)}
        for c in into: ways = {w[:i] + (w[i] + 1,) + w[i + 1:] for w in ways for i in range(4) if w[i] < len(parts[i]) and parts[i][w[i]] == c}
        if ways != {tuple(map(len, parts))}: bad.append("characters were lost, changed or exchanged on their way in")
        if any(p.count(63) != (i < into.count(63)) or p and p[-1] != 63 for i, p in enumerate(parts)): bad.append("a reader has gone on after its end")
    for i in range(4 if not into else 0):
        if bytes(c for c in out if c >> 6 == i) != (texts[i] if i < len(texts) else b""): bad.append(f"wrong text of writer {i}")
    if any(a == 0xbad for _, a, _ in log): bad.append("something was wrong in a process, or it went on after its end")
    if any(k[131076:131092]) or any(k[131125:131141]): bad.append("somebody is still there")
    if any(k[131447:131463]): bad.append("frames are counted for a process that isn't there")
    if any(x & 65535 for x in k[131463:131479]): bad.append("somebody who is over has hailed somebody")
    if any(k[:4]): bad.append(f"frames are lost: {sum(bin(x).count('1') for x in k[:4])}")
    return "; ".join(bad), count + (len(log),)
SCEN = ["spin", "memory", "message", "family", "generations", "greedy", "stop", "console", "input", "parent", "sleep", "typed", "rest", "announce", "who", "knock", "only", "names"] + [f"evil{i}" for i in range((len(programs.EVIL) + 5) // 6)]
if __name__ == "__main__":
    n, tot, fails = 0, [0] * 5, 0
    os.environ.pop("KEEP", None)
    for seed in range(int(sys.argv[1]) if len(sys.argv) > 1 else 3):
        for name in SCEN:
            div = [40, 7, 100, 15, 23][seed % 5]
            ps = programs.write(name, div, seed)
            subprocess.run(["sh", "build.sh"], check=True); os.environ["KEEP"] = "1"
            e, c = judge(ps)
            n += 1; fails += bool(e)
            if c: tot = [a + b for a, b in zip(tot, c)]
            print(name, seed, "calls, timer, faults, port, ends:", c, e or "ok", flush=True)
    print(f"{n} runs, {fails} wrong; {tot[0]} system calls, {tot[1]} timer interrupts, {tot[2]} faults, {tot[3]} interrupts by the serial port, {tot[4]} processes have ended, {written} characters written, {read} read")
