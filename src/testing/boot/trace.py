#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Single-steps the kernel in QEMU and writes the state of the processor after every instruction of the entry code to trace.txt,
for ../Trace.lean.  python3 trace.py [SEEDS]   The programs run in single steps too, and the timer interrupts them now and then."""
import os, random, socket, struct, subprocess, sys, time
import programs, run
V = 0xffffffff80000000
class Gdb:
    def __init__(self):
        for _ in range(200):
            try: self.s = socket.socket(socket.AF_UNIX); self.s.connect("g.sock"); break
            except OSError: time.sleep(0.05)
        self.b = b""; self.s.settimeout(30)
        self.cmd("qSupported"); self.irq = False
    def cmd(self, c):
        self.s.sendall(b"$" + c.encode() + b"#%02x" % (sum(c.encode()) % 256))
        return self.reply()
    def reply(self):
        while True:
            i = self.b.find(b"$"); j = self.b.find(b"#", i) if i >= 0 else -1
            if j >= 0 and len(self.b) >= j + 3:
                r = self.b[i + 1:j].decode(); self.b = self.b[j + 3:]; self.s.sendall(b"+"); return r
            d = self.s.recv(65536)
            if not d: raise EOFError
            self.b += d
    def regs(self):
        b = bytes.fromhex(self.cmd("g").replace("x", "0"))
        return list(struct.unpack_from("<17Q3I", b))
    def cr3(self): return struct.unpack("<Q", bytes.fromhex(self.cmd("p%x" % CR3)))[0]
    def mem(self, a, n):
        r = self.cmd("m%x,%x" % (a, 8 * n))
        return None if r.startswith("E") else list(struct.unpack("<%dQ" % n, bytes.fromhex(r)))
    def step(self, irq=False):
        """one instruction; or, if `irq` is true and an interrupt by the timer is waiting, that"""
        if irq != self.irq: self.cmd("Qqemu.sstep=%d" % (1 if irq else 7)); self.irq = irq
        return self.cmd("s")
CR3 = 29                                               # the number of this register in the debugger's protocol
def trace(out, limit, rng):
    if os.path.exists("g.sock"): os.remove("g.sock")
    q = run.Q(["-S", "-gdb", "unix:g.sock,server=on,wait=off"])
    trips = 0
    try:
        g = Gdb()
        S = {run.sym("stub_%d" % i) + V: i for i in range(71)}
        A = {i: a for a, i in S.items()}
        top, K = run.sym("stack_top") + V, run.sym("KERNEL") + V
        def kstate():
            r = g.regs()
            f = r[17]
            c = g.cr3()
            # the last word: the entry for the kernel in the top table that CR3 names
            return [S[r[16]]] + r[:16] + [f >> 10 & 1 | f >> 18 & 1, f >> 6 & 1, c] + g.mem(top - 64, 8) + g.mem(K + 8 * 131141, 18) + g.mem(V + c + 511 * 8, 1)
        def put(t, v): out.write(t + " " + " ".join(map(str, v)) + "\n")
        def kernel():
            """from the first instruction of the entry code until a program runs again"""
            while True:
                s = kstate(); put("S", s)
                if s[0] in (40, 69):
                    g.cmd("Z1,%x,1" % A[s[0] + 1]); g.cmd("c"); g.cmd("z1,%x,1" % A[s[0] + 1])
                elif s[0] == 66: put("H", []); return False
                else:
                    g.step()
                    if s[0] == 36: g.step()             # `cld` and `clac`
                    if s[0] == 65:
                        r = g.regs(); put("U", r[:18] + [g.cr3()]); return r
        g.cmd("Z1,%x,1" % A[68]); g.cmd("c"); g.cmd("z1,%x,1" % A[68])
        # the kernel's own page tables, as they are in the memory, and where the instructions are
        put("B", [K, top] + g.mem(V + (4092 * 512 + 511) * 8, 1) + g.mem(V + (4094 * 512 + 510) * 8, 1) + [w for i in range(0, 512, 64) for w in g.mem(V + 4093 * 4096 + 8 * i, 64)] + [A[i] for i in range(71)])
        r = kernel(); cr3, fresh = 0, True
        while r and trips < limit:
            u, cr3 = r, g.cr3() if fresh else cr3
            fresh = False
            # what is the next instruction?
            m = g.cmd("m%x,2" % u[16])
            irq = rng.random() < 0.01
            # in single steps the timer is always waiting, and it comes before the serial port; so half of the times it is switched off
            if irq: q.hmp("o /b 0x21 " + rng.choice(["0xef", "0xee"]))
            g.step(irq); r = g.regs()
            if r[16] in S:
                i = S[r[16]]; trips += 1
                # a device can come first, before an instruction `int` is executed; then the stored address is that of this instruction, not of the next
                dev = {3: (2, 32), 6: (2, 36)}.get(i)
                first = dev and g.mem(r[7], 1)[0] == u[16]
                kind = dev if first else (0, 128 if m[:2] == "cd" and m[2:] == "80" else int(m[2:], 16)) if m[:2] == "cd" else (0, 3) if m[:2] == "cc" else dev or (1, 0 if i == 9 else 13)
                st = g.mem(r[7], 1)[0] if i == 10 else 0
                put("D", u[:18] + [u[18], u[19], cr3, *kind, st])
                r = kernel(); fresh = True
    except (EOFError, socket.timeout) as e: out.write("X\n"); print("lost QEMU:", repr(e))
    finally: q.close()
    return trips
if __name__ == "__main__":
    os.environ.pop("KEEP", None)
    with open("trace.txt", "w") as out:
        t = 0
        for seed in range(int(sys.argv[1]) if len(sys.argv) > 1 else 2):
            for name in run.SCEN:
                programs.write(name, [40, 30, 60, 50][seed % 4], 100 + seed)
                subprocess.run(["sh", "build.sh"], check=True); os.environ["KEEP"] = "1"
                n = trace(out, 80 if name == "spin" else 600, random.Random(seed)); t += n
                print(name, seed, n, flush=True)
    print(t, "trips through the kernel")
