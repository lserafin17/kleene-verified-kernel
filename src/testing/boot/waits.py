#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""How the processor waits in `rest` (Port.lean, 27 to 31), compared with the rules of OneCpu.lean (`Proc.nest`, `lidt`): the plain kernel in the scenarios `rest` and `announce` (with only the first five characters, so that it waits for ever then) stops in front of `sti; hlt` and at the first instruction of the interrupt's way, again and again.
There every register but rsp must be as before, rsp and the five words below it as the rule says, interrupts off, and the interrupt table the one for waiting; at 30 the usual one is loaded again, and at 31 rsp is what it was.
python3 waits.py [TIMES]      (from testing/boot, after `places.py make`, which is in asm/testing/, and `lake build` of what build_cc.sh needs)"""
import os, re, struct, subprocess, sys
sys.path.append("../../asm/testing")      # places.py
import programs, run, places
from look import Gdb
KV = places.KV
def regs(q):
    t = q.hmp("info registers").replace("\r", ""); f = lambda n: int(t[t.index(n + "=") + len(n) + 1:].split()[0], 16)
    g = [int(re.search(r"\b" + n + r" *=(\w+)", t)[1], 16) for n in ("RAX", "RBX", "RCX", "RDX", "RSI", "RDI", "RBP", "R8", "R9", "R10", "R11", "R12", "R13", "R14", "R15")]
    return g, f("RSP"), f("RIP"), f("RFL"), f("CR3"), [int(x, 16) for x in t[t.index("IDT=") + 4:].split()[:2]]
def main():
    n = bad = 0; kinds = {}
    for opt in ("false", "true"):
        env = {**os.environ, "PLAIN": "1", "OPT": opt, "KEEP": ""}
        for name, seed in (("rest", 2), ("announce", 3)):
            ps = programs.write(name, [40, 100][seed % 2], seed); open("serial.in", "wb").write(programs.typed(ps)[:5]); subprocess.run(["sh", "../../asm/testing/build_cc.sh"], check=True, env=env); env["KEEP"] = "1"
            y = places.Elf("kernel.elf").sym
            if os.path.exists("g.sock"): os.remove("g.sock")
            q = run.Q(("-gdb", "unix:g.sock,server=on,wait=off", "-S")); g = Gdb(); g.s.settimeout(3); g.cmd("?")      # it is over when it doesn't stop any more
            main_, idle, p = [y["IDT"], 4095], [y["IDLE"], 639], [y[f"port_{i}"] for i in range(32)]
            def to(i):
                assert g.cmd(f"Z1,{p[i]:x},1") == "OK"; g.cmd("c", False); g.get(); g.cmd(f"z1,{p[i]:x},1"); return regs(q)
            for _ in range(int(sys.argv[1]) if len(sys.argv) > 1 else 100):
                try: a = to(28); b = to(29); w = struct.unpack("<5Q", q.mem((a[1] // 16 * 16 - 40) - KV, 40)); c = to(30); d = to(31)
                except (EOFError, OSError): break
                ok = a[0] == b[0] == c[0] == d[0] and b[1] == c[1] == a[1] // 16 * 16 - 40 and d[1] == a[1] and w[0] == p[28] + 2 and w[1] == 8 and w[3] == a[1] and w[4] == 0 and w[2] >> 9 & 1 == 1 and (w[2] ^ a[3]) & ~0x10200 == 0 \
                    and b[3] >> 9 & 1 == 0 and (b[3] ^ a[3]) & 0xcd5 == 0 and a[5] == b[5] == idle and c[5] == d[5] == main_ and a[4] == b[4] == 4092 * 4096
                n += 1; bad += not ok; kinds[a[1] % 16] = kinds.get(a[1] % 16, 0) + 1
                if not ok and bad < 5: print(a, b, w, c, d)
            q.close()
    print(f"{n} times halted and woken, {bad} differences; rsp modulo 16: {kinds}"); sys.exit(bad > 0)
if __name__ == "__main__": main()
