#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""The scenario `rest`, in which all programs sleep, with somebody who types slowly: after each character it is quiet for up to 30 milliseconds, and then the processor must be in the code of `rest`, every time that one looks, and mostly halted (HLT=1, with interrupts on).
python3 typist.py [SEEDS] [cc | cc-false]   (`cc`: the verified compiler's kernel, see run_cc.py; else rustc's)"""
import os, random, re, socket, subprocess, sys, time
import programs, run
class Q(run.Q):
    """QEMU as in run.py, but the serial port is a socket"""
    def __init__(self):
        for f in ("q.sock", "line.sock"):
            if os.path.exists(f): os.remove(f)
        self.p = subprocess.Popen(["qemu-system-x86_64", "-M", "pc", "-cpu", "qemu64,+nx,+fsgsbase,+smep,+smap", "-accel", "tcg", "-icount", "shift=0,sleep=on", "-m", "64", "-kernel", "kernel.elf", "-display", "none",
                                   "-no-reboot", "-net", "none", "-chardev", "socket,id=line,path=line.sock,server=on,wait=on", "-serial", "chardev:line", "-monitor", "none", "-qmp", "unix:q.sock,server,nowait"], stderr=subprocess.PIPE)
        def connect(f):
            for _ in range(200):
                try: s = socket.socket(socket.AF_UNIX); s.connect(f); return s
                except OSError: time.sleep(0.02)
        self.line = connect("line.sock"); self.line.setblocking(False)
        self.s = connect("q.sock"); self.f = self.s.makefile("rw"); self.f.readline(); self.cmd("qmp_capabilities")
        self.out = b""
    def listen(self):
        try: self.out += self.line.recv(65536)
        except BlockingIOError: pass
cc = len(sys.argv) > 2 and sys.argv[2].startswith("cc")
if cc: os.environ["OPT"] = "false" if sys.argv[2] == "cc-false" else "true"
os.environ.pop("KEEP", None)
n = fails = looks = halts = typed = 0
for seed in range(int(sys.argv[1]) if len(sys.argv) > 1 else 3):
    rng = random.Random(seed); bad = []
    div = [2000, 40, 11932, 100, 6000][seed % 5]; look0, halt0 = looks, halts
    ps = programs.write("rest", div, 1000 + 4 * seed + 1)      # few characters
    text = programs.typed(ps)[-40:]; typed += len(text)
    subprocess.run(["sh", "../../asm/testing/build_cc.sh" if cc else "build.sh"], check=True); os.environ["KEEP"] = "1"
    V = 0xffffffff80000000
    if cc: lo, hi = run.sym("port_17") + V, run.sym("port_end") + V
    else:
        l = [x.split() for x in subprocess.run(["nm", "-S", "kernel.elf"], capture_output=True, text=True).stdout.splitlines()]
        lo, size = next((int(x[0], 16), int(x[1], 16)) for x in l if x[-1] == "rest"); hi = lo + size
    q = Q()
    try:
        for i, c in enumerate(text):
            # until the last one has come back and all sleep, and then for a while
            t = time.time(); inside = 0
            while inside < 3 and time.time() - t < 20:
                rip = int(re.search(r"[RE]IP=(\w+)", q.hmp("info registers"))[1], 16); q.listen(); inside = inside + 1 if lo <= rip < hi and len(q.out) == i else 0
            if inside < 3: bad.append(f"character {i}: the kernel doesn't rest, or the last one was lost"); break
            time.sleep(rng.random() * 0.03)
            for _ in range(3):
                r = q.hmp("info registers"); rip = int(re.search(r"[RE]IP=(\w+)", r)[1], 16); looks += 1; halts += "HLT=1" in r and not run.ended(r)
                if not lo <= rip < hi: bad.append(f"character {i}: somebody runs while all sleep: {rip:x}")
            q.line.send(bytes([c])); q.listen()
        t = time.time()
        while not bad and not run.ended(q.hmp("info registers")):
            if time.time() - t > 20: bad.append("didn't halt")
            time.sleep(0.02)
        q.listen()
        if q.mem(run.sym("PANICKED"), 1) != b"\0": bad.append("panic")
        if sorted(x & 63 for x in q.out) != sorted(text): bad.append("characters were lost or changed")
        if not bad and div >= 2000 and 2 * (halts - halt0) < looks - look0: bad.append("the processor is seldom halted")
    finally: q.line.close(); q.close()
    n += 1; fails += bool(bad)
    print("rest", seed, len(text), "characters, timer", div, f"halted {halts - halt0} of {looks - look0}:", "; ".join(bad) or "ok", flush=True)
print(f"{n} runs, {fails} wrong; {typed} characters, {looks} looks, {halts} times halted")
