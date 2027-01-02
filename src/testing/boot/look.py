#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""The plain kernel in QEMU, stopped at its first instruction: is the state as `AtEntry` in asm/KernelStarts.lean asks for it?  Then the start-up code in single steps: each instruction is where the theorems have it; at `start64` paging is as Early.lean says; and at the `lea` the state is as `Start` in KernelLinked.lean and `Regs` in StartUp.lean say.  Then `lea` and `call`; then the run goes on to its end.
python3 look.py [SEEDS]      (from testing/boot, after `places.py make`, which is in asm/testing/)"""
import os, re, shutil, socket, struct, subprocess, sys, time
sys.path.append("../../asm/testing")      # places.py
import programs, run, places
KV = places.KV
class Gdb:
    def __init__(s):
        for _ in range(200):
            try: s.s = socket.socket(socket.AF_UNIX); s.s.connect("g.sock"); break
            except OSError: time.sleep(0.05)
        s.b = b""
    def cmd(s, c, wait=True):
        s.s.sendall(b"$" + c.encode() + b"#%02x" % (sum(c.encode()) % 256))
        return s.get() if wait else None
    def get(s):
        while True:
            i = s.b.find(b"$"); j = s.b.find(b"#", i)
            if i >= 0 and j >= 0 and len(s.b) >= j + 3:
                r = s.b[i + 1:j]; s.b = s.b[j + 3:]; s.s.sendall(b"+"); return r.decode()
            d = s.s.recv(65536)
            if not d: raise EOFError
            s.b += d
def regs(q):
    t = q.hmp("info registers").replace("\r", "")
    f = lambda n: int(t[t.index(n + "=") + len(n) + 1:].split()[0], 16)
    return f("RIP"), f("RSP"), f("RFL"), f("CR3"), "CPL=0" in t, f("RAX")
def entry(g, q, e, y, img):
    """the state in which the loader starts the kernel, and the start-up code up to the `lea`"""
    bad = []; s = e.sym; V = places.V
    assert g.cmd(f"Z1,{s['start32'] - V:x},1") == "OK"; g.cmd("c", False); g.get(); g.cmd(f"z1,{s['start32'] - V:x},1")
    t = q.hmp("info registers"); f = lambda n: int(t[t.index(n + "=") + len(n) + 1:].split()[0], 16)
    if f("EIP" if "EIP=" in t else "RIP") != s["start32"] - V: return ["not at start32"]
    if f("CR0") >> 31 or "CS32" not in t or f("EFL" if "EFL=" in t else "RFL") >> 9 & 1: bad.append("paging, mode or interrupts at the entry")
    lo, hi = s["start32"], s["IDLE"] + 640
    pieces = [(v, min(v + n, hi) - v) for v, _, n, _ in e.seg if lo <= v < hi]       # the code, and the data behind the first two megabytes
    if len(pieces) != 2 or any(q.mem(v - V, n) != e.bytes(v, n) for v, n in pieces): bad.append("the file isn't in memory")
    if q.mem(4092 * 4096, 12288) != e.bytes(s["boot_pml4"], 12288): bad.append("the page tables aren't those of the file")
    if q.mem(16777184, 1117368) != bytes(1051832) + img: bad.append("the structure at the entry")
    for i, a in enumerate(y["boot"][1:]):
        g.cmd("s")
        if y["boot"][i] == s["start64"]: g.cmd("s")       # `cld` and `clac` are one in the theorems
        t = q.hmp("info registers")
        if f("EIP" if "EIP=" in t else "RIP") != a: bad.append(f"instruction {i} of the start-up code leads elsewhere"); break
        if i == 14 and (f("CR0") | 16, f("CR4"), f("EFER"), f("CR3"), "CS64" in t) != (0x80010015, 0x300020, 0xd00, 4092 * 4096, True): bad.append("not as Early.lean says at start64")
    t9 = q.hmp("i /b 0x3f9") + q.hmp("i /b 0x3fc")
    if [int(x.split("=")[1], 16) for x in t9.replace("\r", "").splitlines() if "=" in x] != [1, 11]: bad.append("the serial port doesn't interrupt")
    row = lambda n: [int(x, 16) for x in t[t.index(n + "=") + len(n) + 1:].split()[:2]]
    if row("GDT") != [s["gdt"], 55] or row("IDT") != [s["IDT"], 4095] or [int(x, 16) for x in t[t.index("TR =") + 4:].split()[:3]] != [40, s["tss"], 103]: bad.append("GDTR, IDTR or TR")
    p = {m[0]: m for m in re.findall(r"pic(\d): .*?imr=(\w+).*?irq_base=(\w+)", q.hmp("info pic"))}
    if [int(x, 16) for x in p["0"][1:] + p["1"][1:]] != [0xee, 32, 0xff, 40]: bad.append("the interrupt controllers")
    return bad
def look(opt, ps, e, y):
    bad = []; img = open("image.bin", "rb").read()
    if os.path.exists("g.sock"): os.remove("g.sock")
    q = run.Q(("-gdb", "unix:g.sock,server=on,wait=off", "-S"))
    try:
        g = Gdb(); at = y["at"]
        g.cmd("?"); bad += entry(g, q, e, y, img)
        rip, rsp, rfl, cr3, k, _ = regs(q)
        if rip != at or not k: bad.append(f"not at the lea: {rip:x}")
        if rfl >> 10 & 1 or rfl >> 18 & 1: bad.append("direction flag or AC")
        if cr3 != 4092 * 4096: bad.append("CR3")
        t = struct.unpack("<1536Q", q.mem(4092 * 4096, 3 * 4096))
        if t[511] != 4094 * 4096 + 35 or t[1024 + 510] != 4093 * 4096 + 35 or any(t[512 + i] != places.kpage(i) for i in range(512)): bad.append("page tables")
        if any(t[:511]) or any(t[1024:1024 + 510]) or t[1024 + 511]: bad.append("other entries of the page tables")
        # parameters of the theorems (`idt`, `int`): the interrupt table leads to the instructions that UserStub.lean names, on the stack for interrupts
        t = q.hmp("info registers"); idt, tr = (int(t[t.index(n) + len(n):].split()[i], 16) for n, i in (("IDT=", 0), ("TR =", 1)))
        w = struct.unpack("<512Q", q.mem(idt - KV, 4096)); v = y["idt"]
        if any((w[2 * i] & 0xffff | w[2 * i] >> 48 << 16 | w[2 * i + 1] << 32) != v[2 * i] or w[2 * i] >> 32 & 0xffff != 0x8e00 | v[2 * i + 1] << 13 for i in range(256)): bad.append("interrupt table")
        w = struct.unpack("<80Q", q.mem(e.sym["IDLE"] - KV, 640))
        if any(w[:64]) or any((w[i] & 0xffff | w[i] >> 48 << 16 | w[i + 1] << 32) != e.sym["port_29"] or w[i] >> 16 & 0xffffffff != 0x8e000008 for i in range(64, 80, 2)): bad.append("interrupt table for waiting")
        if struct.unpack("<Q", q.mem(tr + 4 - KV, 8))[0] != e.sym["stack_top"]: bad.append("stack for interrupts")
        s = q.mem(16777184, 1117368)
        if s[:1051832] != bytes(1051832) or s[1051832:] != img: bad.append("the structure")
        lo, hi = min(e.sym["ustub_0"], at), e.sym["code_end"]
        if q.mem(lo - KV, hi - lo) != e.bytes(lo, hi - lo): bad.append("the code in memory isn't that of the file")
        g.cmd("s")
        r1 = regs(q); g.cmd("s"); r2 = regs(q)
        if r1[:2] != (y["call"], e.sym["own_top"]): bad.append("after lea")
        if r2[:2] != (e.sym["f69"], e.sym["own_top"] - 8) or struct.unpack("<Q", q.mem(e.sym["own_top"] - 8 - KV, 8))[0] != y["stop"]: bad.append("after call")
        g.cmd("c", False); t0 = time.time()
        while not run.ended(q.hmp("info registers")):
            if time.time() - t0 > 60: bad.append("didn't halt"); break
            time.sleep(0.05)
        if q.mem(e.sym["PANICKED"] - KV, 1) != b"\0": bad.append("panic, or not back behind the call with 0 in eax")
        w = struct.unpack("<131479Q", q.mem(16777184, 131479 * 8))
        if any(w[:4]) or any(w[131076:131092]): bad.append("frames or processes are left")
        texts, out = [t for _, _, t in ps if isinstance(t, bytes)], open("serial.out", "rb").read()
        if not open("serial.in", "rb").read() and any(bytes(c for c in out if c >> 6 == i) != (texts[i] if i < len(texts) else b"") for i in range(4)): bad.append("wrong text")
        return bad, len(out)
    except (EOFError, OSError): return bad + ["QEMU ended"], 0
    finally: q.close()
if __name__ == "__main__":
    n = fails = chars = 0
    for opt in ("false", "true"):
        e = places.Elf(f"plain_{opt}.elf"); env = {**os.environ, "PLAIN": "1", "OPT": opt, "KEEP": ""}
        call = [a for a in e.addr if e.ins[a].startswith("call") and e.ins[a].endswith("<f69>")][0]
        y = {"call": call, "at": max(a for a in e.addr if a < call), "stop": e.next[call], "boot": [int(l.split()[0]) for l in places.listing("boot", opt)]}
        y["boot"].append(y["at"])
        y["idt"] = [e.sym[t] if t in e.sym else int(t) for l in open("user.s").read().split("idt_table:")[1].splitlines() if l.startswith(".quad") for t in l[6:].split(", ")]
        for seed in range(int(sys.argv[1]) if len(sys.argv) > 1 else 1):
            for name in run.SCEN:
                ps = programs.write(name, [40, 7 if opt == "true" else 10, 100, 15, 23][seed % 5], seed)
                subprocess.run(["sh", "../../asm/testing/build_cc.sh"], check=True, env=env); env["KEEP"] = "1"
                f = places.Elf("kernel.elf"); f.sym["code_end"] = max(f.sym[s] for s in f.sym if s[0] == "f" and s[1:].isdigit() and s != "f70")
                if any(f.sym[s] != a for s, a in e.sym.items()): print("the image has moved something"); fails += 1
                bad, c = look(opt, ps, f, y); n += 1; fails += bool(bad); chars += c
                print(opt, name, seed, "; ".join(bad) or "ok", flush=True)
    print(f"{n} runs, {fails} wrong, {chars} characters written"); sys.exit(fails > 0)
