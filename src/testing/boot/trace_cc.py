#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""As trace.py, for the machine code of `user` (UserCode.lean) in the kernel that the verified compiler has made (asm/testing/build_cc.sh): writes trace_cc.txt, for ../UserTrace.lean.   python3 trace_cc.py [SEEDS] [LIMIT]"""
import os, random, socket, subprocess, sys
import programs, run
from trace import Gdb, V
N, ENTRY, RET, IRETQ = 79, 48, 47, 78
def trace(out, limit, rng):
    if os.path.exists("g.sock"): os.remove("g.sock")
    q = run.Q(["-S", "-gdb", "unix:g.sock,server=on,wait=off"])
    trips = 0
    try:
        g = Gdb()
        S = {run.sym("ustub_%d" % i) + V: i for i in range(N)}
        A = {i: a for a, i in S.items()}
        top, K, ksp, lo, hi = [run.sym(n) + V for n in ("stack_top", "f68", "KSP", "own_low", "own_top")]
        sp = 0                                          # rsp at the call
        def kstate():
            r = g.regs(); f = r[17]; c = g.cr3()
            # place, registers, two flags, CR3 (20); 12 words of the processor's stack, 13 of the caller's, KSP (26); `frame` (18); the entry for the kernel in the top table that CR3 names
            return [S[r[16]]] + r[:16] + [f >> 10 & 1 | f >> 18 & 1, f >> 6 & 1, c] + g.mem(top - 96, 12) + g.mem(sp - 88, 13) + g.mem(ksp, 1) + g.mem(K + 8 * 131141, 18) + g.mem(V + c + 511 * 8, 1)
        def put(t, v): out.write(t + " " + " ".join(map(str, v)) + "\n")
        def go(a): g.cmd("Z1,%x,1" % a); g.cmd("c"); g.cmd("z1,%x,1" % a)
        first = True
        while trips < limit:
            # to the next call of `user`; the breakpoint isn't reached if the kernel comes to its end
            try: go(A[ENTRY]); r = g.regs()
            except socket.timeout: break                # it has: the processor has halted
            if r[16] != A[ENTRY]: break
            sp = r[7]
            if first:
                put("B", [K, top, ksp, lo, hi] + g.mem(V + (4092 * 512 + 511) * 8, 1) + g.mem(V + (4094 * 512 + 510) * 8, 1) + [w for i in range(0, 512, 64) for w in g.mem(V + 4093 * 4096 + 8 * i, 64)] + [A[i] for i in range(N)])
                first = False
            put("C", [sp])
            while True:
                s = kstate(); put("S", s); g.step()
                if s[0] == IRETQ: break
            u = g.regs(); cr3 = g.cr3(); put("U", u[:18] + [cr3])
            while True:                                 # the program
                m = g.cmd("m%x,2" % u[16])
                irq = rng.random() < 0.02
                # in single steps the timer is always waiting, and it comes before the serial port; so half of the times it is switched off
                if irq: q.hmp("o /b 0x21 " + rng.choice(["0xef", "0xee"]))
                g.step(irq); r = g.regs()
                if r[16] in S: break
                u = r
            i = S[r[16]]; trips += 1
            dev = {3: (2, 32), 6: (2, 36)}.get(i)
            kind = dev if dev and g.mem(r[7], 1)[0] == u[16] else (0, 128 if m[:2] == "cd" and m[2:] == "80" else int(m[2:], 16)) if m[:2] == "cd" else (0, 3) if m[:2] == "cc" else dev or (1, 0 if i == 9 else 13)
            put("D", u[:18] + [u[18], u[19], cr3, *kind, g.mem(r[7], 1)[0] if i == 10 else 0])
            while True:
                s = kstate(); put("S", s); g.step()
                if s[0] == 36: g.step()                 # `cld` and `clac`
                if s[0] == RET: break
            r = g.regs(); put("R", r[:17] + [r[17] >> 10 & 1 | r[17] >> 18 & 1, g.cr3()] + g.mem(sp, 2))
    except (EOFError, socket.timeout) as e: out.write("X\n"); print("lost QEMU:", repr(e))
    finally: q.close()
    return trips
if __name__ == "__main__":
    os.environ.pop("KEEP", None); os.environ.setdefault("OPT", "true")
    lim = int(sys.argv[2]) if len(sys.argv) > 2 else 200
    with open("trace_cc.txt", "w") as out:
        t = 0
        for seed in range(int(sys.argv[1]) if len(sys.argv) > 1 else 1):
            for name in run.SCEN:
                programs.write(name, [40, 30, 60, 50][seed % 4], 200 + seed)
                subprocess.run(["sh", "../../asm/testing/build_cc.sh"], check=True); os.environ["KEEP"] = "1"
                n = trace(out, 40 if name == "spin" else lim, random.Random(seed)); t += n
                print(name, seed, n, flush=True)
    print(t, "calls of user")
