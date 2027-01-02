#!/usr/bin/env python3
# SPDX-License-Identifier: LicenseRef-INRIA-CompCert
"""The addresses of the kernel in kernel.elf, for the theorems, and a comparison of the file with them.   Run from testing/boot, after `lake build KernelBoots` in asm/ and programs.py.
python3 ../../asm/testing/places.py make      builds the plain kernel twice (`PLAIN=1` in build_cc.sh, without and with CompCert's optimizations) and writes asm/KernelSpots.lean; the files stay as plain_false.elf and plain_true.elf
python3 ../../asm/testing/places.py compare   after `lake build KernelStarts` in asm/: the bytes of the theorems (`fileOf` in KernelStarts.lean) are those in the file, and so are the page tables; every instruction that Spots.whole, `boot` and `front` list is the one that `objdump` shows at this address, it ends where the next one is said to be, and the structure in the file is zeros and image.bin
python3 ../../asm/testing/places.py bytes 50000 7   compares the decoder (Decode.lean) with `objdump` on so many random strings of 15 bytes; where it has an answer, instruction and length have to be the same (7: another number gives other strings)
"""
import os, random, re, struct, subprocess, sys
V = 0xffffffff80000000
KV = 0xffffffff80000000
def kpage(i): return i * 2097152 + 227 + 2 ** 63 if i else 225      # as in Paging.lean
def sh(*a, **k): return subprocess.run(a, check=True, capture_output=True, text=True, **k).stdout
class Elf:
    def __init__(s, f):
        s.f, s.d = f, open(f, "rb").read()
        s.sym = {n: int(a, 16) for a, _, n in (l.split() for l in sh("nm", f).splitlines() if len(l.split()) == 3)}
        s.seg = []
        off, n = struct.unpack_from("<Q", s.d, 32)[0], struct.unpack_from("<H", s.d, 56)[0]
        for i in range(n):
            t, _, o, v, _, fs, ms, _ = struct.unpack_from("<IIQQQQQQ", s.d, off + 56 * i)
            if t == 1: s.seg.append((v, o, fs, ms)); s.low = getattr(s, "low", True) and struct.unpack_from("<Q", s.d, off + 56 * i + 24)[0] == v - V
        s.ins = {}
        for l in sh("objdump", "-d", "-w", "-M", "suffix", "--no-show-raw-insn", f).splitlines():
            m = re.match(r"\s*([0-9a-f]{16}):\s+(.*)", l) or re.match(r"\s*([0-9a-f]+):\s+(.*)", l)
            if m: s.ins[int(m[1], 16)] = m[2].strip()
        for a in [a for a in s.ins if (s.ins[a], s.ins.get(a + 1)) in (("sti", "hlt"), ("cld", "clac"))]: s.ins[a] += " " + s.ins.pop(a + 1)       # one instruction in OneCpu.lean
        s.addr = sorted(s.ins); s.next = dict(zip(s.addr, s.addr[1:]))
        for l in sh("objdump", "-h", f).splitlines():       # the last instruction of a section ends where the section does
            w = l.split()
            if w[1:2] and w[1] in (".boot", ".text"): b = int(w[3], 16); z = b + int(w[2], 16); s.next[max(a for a in s.addr if b <= a < z)] = z
    def bytes(s, a, n):
        for v, o, fs, ms in s.seg:
            if v <= a and a + n <= v + ms:
                b = s.d[o + a - v:o + min(a - v + n, fs)] if a - v < fs else b""
                return b + bytes(n - len(b))
        raise ValueError(hex(a))
    def lengths(s, a, n):
        l = []
        for _ in range(n): l.append(s.next[a] - a); a = s.next[a]
        return l
def names(opt):
    """the program's definitions in order: number, kind, how many of the processor's instructions"""
    t = """import Loads
import KernelCompiledOpt
open CompCert4Lean CompCert4Lean.Common KernelRuns
open CompCert4Lean.Foundation.Numbers.Rocq.Coq (posToNat)
def show_ (r : Errors.res X86.Asm.program) : IO Unit := match r with
  | .OK p => for (i, d) in p.prog_defs do match d with
      | .Gfun (.Internal f) => IO.println s!"{posToNat i} f {(f.fn_code.map (Loads.len (decide (posToNat i = posToNat p.prog_main)))).sum}"
      | .Gfun (.External _) => IO.println s!"{posToNat i} x 0"
      | .Gvar _ => IO.println s!"{posToNat i} v 0"
  | _ => throw (IO.userError "not compiled")
def main (args : List String) : IO Unit := show_ (X86.Asmgen.transf_program (if args == ["true"] then Opt.L9 fun _ => 0 else L9 fun _ => 0))
"""
    open("Names.lean", "w").write(t)
    return [(int(a), b, int(c)) for a, b, c in (l.split() for l in sh("lake", "env", "lean", "--run", os.path.abspath("Names.lean"), opt, cwd="../../asm").splitlines())]
def place(a, l): return f"(0x{a:x}, digits {len(l)} 0x{sum(x << 4 * i for i, x in enumerate(l)):x})"
def spots(e, opt):
    y = e.sym; T = []
    for n, k, c in names(opt):
        a = y[f"f{n}"]
        T.append(f"(0x{a:x}, [1117240])" if k == "v" else f"(0x{a:x}, [])" if k == "x" else place(a, e.lengths(a, c)))
    assert all(max(e.lengths(y[f], n)) < 16 for f, n in (("ustub_0", 79), ("port_0", 32)))
    # the start-up code: `lea own_top(%rip), %rsp` in front of the `call` of the kernel
    call = [a for a in e.addr if e.ins[a].startswith("call") and e.ins[a].endswith("<f68>")]; assert len(call) == 1
    lea = max(a for a in e.addr if a < call[0]); assert norm(e, e.ins[lea], [0, 0]) == f"leaq [;;;{y['own_top']}] %rsp", e.ins[lea]
    lo, hi, it, ks = y["own_low"], y["own_top"], y["stack_top"], y["KSP"]
    top = (max(hi, it, ks + 8) + 15) // 16 * 16; low = min(lo, it - 96, ks)
    # the constants that instructions read from memory, and the stretch of addresses with all instructions and these constants
    cs = [0, 0]
    code = [a + sum(l[:i]) for a, l in [(y[f"f{n}"], e.lengths(y[f"f{n}"], c)) for n, k, c in names(opt) if k == "f"] for i in range(len(l))]
    for i, l in enumerate(e.lengths(y["port_0"], 32)): code.append(y["port_0"] + sum(e.lengths(y["port_0"], i)))
    for a in code: norm(e, e.ins[a], cs)
    cs = sorted(set(cs[2:])); pre = "Opt." if opt == "true" else ""
    # the start-up code from `start64` up to the `lea`, and its data; nobody writes to what is between `rom[0]` and `rom[1]`, where the processor's tables are too
    s64 = [a for a in e.addr if y["start64"] <= a < lea]; assert len(s64) == 46; at = lambda n: f"{n} := 0x{y[n]:x}"
    book = f"def {pre}book : StartUp.Book := {{ code := 0x{y['start64']:x}, len := {place(0, e.lengths(y['start64'], len(s64)))[6:-1]}, {at('gdtr')}, {at('idtr')}, {at('gdt')}, idt := 0x{y['IDT']:x}, {at('tss')}, div := 0x{y['divisor']:x}, top := 0x{it:x}, idle := 0x{y['IDLE']:x}, wake := 0x{y['port_29']:x} }}\n" + \
        f"def {pre}bootBytes : List (List Nat) := [" + ", ".join("[" + ", ".join(map(str, e.bytes(a, e.next[a] - a))) + "]" for a in s64) + "]\n"
    # ... and what comes before `start64`, of which objdump can't read the part with 32 bits
    fl = [1, 5, 3, 5, 3, 5, 5, 5, 2, 5, 3, 7, 7, 10, 2]; assert y["start64l"] == y["start32"] + sum(fl[:13])
    book += f"def {pre}front : Early.Front := {{ code := 0x{y['start32']:x}, len := {fl}, gdtr := 0x{y['gdtr32']:x}, low := 0x{y['low_pdpt']:x} }}\n" + \
        f"def {pre}frontBytes : List (List Nat) := [" + ", ".join("[" + ", ".join(map(str, e.bytes(y["start32"] + sum(fl[:i]), n))) + "]" for i, n in enumerate(fl)) + "]\n"
    rom = (y["start64"], max([y["IDLE"] + 640] + [e.next[a] for a in code] + [a + 8 for a, _ in cs]))
    return "{\n  T := [" + ",\n    ".join(T) + f"],\n  us := {place(y['ustub_0'], e.lengths(y['ustub_0'], 79))},\n  ps := {place(y['port_0'], e.lengths(y['port_0'], 32))},\n  ss := {place(lea, e.lengths(lea, 2))},\n" + \
        f"  int := 0x{it:x}, ksp := 0x{ks:x}, lo := 0x{lo:x}, hi := 0x{hi:x}, atop := 0x{top:x}, aroom := 0x{top - low:x}, main := 0x{y['IDT']:x}, idle := 0x{y['IDLE']:x} }}\n" + \
        f"def {pre}consts : List (Nat × Nat) := [" + ", ".join(f"(0x{a:x}, {v})" for a, v in cs) + f"]\ndef {pre}rom : Nat × Nat := (0x{rom[0]:x}, 0x{rom[1]:x})\n" + book
def make():
    out = """-- SPDX-License-Identifier: LicenseRef-INRIA-CompCert
/-
  Written by asm/testing/places.py: where the assembler and the linker script have put the kernel (`Spots` in KernelLinked.lean), read off kernel.elf.
  For each function its address and the lengths of its instructions, a hexadecimal digit each, the first one last; `consts`: the constants of 64 bits that instructions read from memory; `rom`: all code, constants and tables lie between these addresses; `book`, `bootBytes`: the start-up code from `start64` on, with its data and its bytes (StartUp.lean); `front`, `frontBytes`: what comes before it (Early.lean).  Don't edit: after a change of the kernel, of the start-up code or of rustc run the script again.
  That these numbers are right about the file isn't proved, but compared (`places.py compare`); that they meet all that is asked is proved in KernelImage.lean.
-/
import KernelLinked
import Early
open Linked (digits)
namespace KernelRuns
"""
    for opt in ("false", "true"):
        subprocess.run(["sh", "../../asm/testing/build_cc.sh"], check=True, env={**os.environ, "PLAIN": "1", "OPT": opt, "KEEP": ""})
        os.replace("kernel.elf", f"plain_{opt}.elf")
        out += f"def {'Opt.' if opt == 'true' else ''}spots : Spots := " + spots(Elf(f"plain_{opt}.elf"), opt) + "\n"
    open("../../asm/KernelSpots.lean", "w").write(out + "end KernelRuns\n")

# comparison
def split(s):
    r, d, c = [], 0, ""
    for ch in s:
        d += (ch == "(") - (ch == ")")
        if ch == "," and d == 0: r.append(c); c = ""
        else: c += ch
    return r + [c] if c else r
BITS = {"b": 8, "w": 16, "l": 32, "q": 64}
def norm(e, text, seen):
    """an instruction of objdump in the notation of Listing.lean"""
    text = text.replace("notrack ", "")
    if text in ("sti hlt", "cld clac"): return text
    m = re.search(r"\s*#\s*([0-9a-f]+)\b.*$", text); rip = int(m[1], 16) if m else None
    if m: text = text[:m.start()]
    mn, _, rest = text.partition(" "); rest = re.sub(r"<.*>", "", rest).strip()
    if mn in ("jmp", "jmpq", "call", "callq") or re.match(r"j\w+$", mn): return ("jmp" if mn.startswith("jmp") else "call" if mn.startswith("call") else mn) + f" {int(rest, 16)}"
    if mn in ("lidt", "lidtq") and rip and e.ins:       # the ten bytes, and six in front of them, as two words
        v, b = struct.unpack("<QQ", e.bytes(rip - 6, 16)); seen += [(rip - 6, v), (rip + 2, b)]; return f"lidt ${b} ${v >> 48}"
    ops = split(rest)
    w = 64 if mn == "movabsq" else BITS.get(mn[-1], 64)
    out = []
    for o in ops:
        o = o.strip()
        if o.startswith("$"): out.append(f"${int(o[1:], 16) % 2 ** w}"); continue
        if o.startswith("%"): out.append(o); continue
        if "(%rip)" in o:
            if mn[:-1] in ("imul", "and", "or", "xor", "add", "cmp", "test") and mn[-1] == "q" and e.ins:      # a constant of 64 bits that the printer has put into memory
                v = struct.unpack('<Q', e.bytes(rip, 8))[0]; seen[0] += 1; seen.append((rip, v)); out.append(f"${v}"); continue
            out.append(f"[;;;{rip}]"); continue
        if o == "(%dx)": out.append(o); continue
        m = re.match(r"(-?0x[0-9a-f]+)?(?:\((%\w+)?(?:,(%\w+),(\d))?\))?$", o); assert m, (text, o)
        out.append(f"[{m[2] or ''};{m[3] or ''};{m[4] or ''};{int(m[1] or '0', 16) % 2 ** 64}]")
    if mn == "movabsq": mn = "movq"
    if mn in ("lgdtq", "lidtq", "ltrl", "ltrw"): mn = mn[:-1]
    if mn == "retq": mn = "ret"
    if mn[:-1] in ("shl", "shr", "sar", "ror") and len(out) == 1: out = ["$1"] + out
    if mn[:-1] == "imul" and len(out) == 3 and out[1] == out[2]: out = out[:2]
    if mn == "testb" and out[1] == "%al": mn, out = "testl", [out[0], "%eax"]; seen[1] += 1           # as said in claude/port.md
    return " ".join([mn] + out)
def listing(*a, **k): return sh("lake", "env", "lean", "--run", "testing/Listing.lean", *a, cwd="../../asm", **k).splitlines()
def compare():
    bad = 0
    for opt in ("false", "true"):
        e = Elf(f"plain_{opt}.elf"); n = m = 0
        for l in listing("bytes", opt):
            a, h = l.split(); h = bytes.fromhex(h); n += 1; m += len(h)
            if e.bytes(int(a), len(h)) != h: bad += 1; print(f"{int(a):x}: {h.hex()} | {e.bytes(int(a), len(h)).hex()}") if bad < 20 else None
        print(f"optimized: {opt}; {m} bytes in {n} pieces compared")
    for opt in ("false", "true"):
        e = Elf(f"plain_{opt}.elf"); seen = [0, 0]; n = 0; got = set()
        for l in listing(opt):
            a, b, t = l.split(" ", 2); a, b = int(a), int(b); n += 1; got.add(a)
            x = norm(e, e.ins[a], seen) if a in e.ins else "nothing"
            if x != t or e.next.get(a) != b: bad += 1; print(f"{a:x}: {t} | {x}; next {b:x} | {e.next.get(a, 0):x}") if bad < 20 else None
        # the start-up code; its first part in objdump's mode for 32 bits
        y = e.sym; p0, p1 = y["start32"] - V, y["start64l"] - V; b = 0
        open("front.bin", "wb").write(e.bytes(y["start32"], p1 - p0))
        o = [(int(q[1], 16), q[2].strip()) for q in (re.match(r"\s*([0-9a-f]+):\s+(.*)", l) for l in sh("objdump", "-D", "-w", "-b", "binary", "-m", "i386", "-M", "suffix", f"--adjust-vma={p0}", "--no-show-raw-insn", "front.bin").splitlines()) if q]
        o = {a: (t, x) for (a, t), x in zip(o, [a for a, _ in o[1:]] + [p1])}
        for l in listing("boot", opt):
            a, x, t = l.split(" ", 2); a, x = int(a), int(x); b += 1
            u, z = o[a] if a in o else (e.ins[a + V], e.next[a + V] - V) if a < p1 + 64 else (e.ins[a], e.next[a])
            if u.startswith("ljmp"): u = " ".join(f"${int(q, 16)}" for q in re.findall(r"0x[0-9a-f]+", u)); u = "ljmp " + u
            elif u.startswith("lgdtl"): u = f"lgdtl [;;;{int(u.split()[1], 16)}]"
            elif re.match(r"jmpq?\s+\*", u): u = "jmp " + u.split()[1]
            else: u = norm(e, u, seen)
            if u != t or z != x: bad += 1; print(f"{a:x}: {t} | {u}; next {x:x} | {z:x}")
        # where the loader puts the file, where it starts it, and the kernel's own page tables
        t = struct.unpack("<1536Q", e.bytes(y["boot_pml4"], 12288)); n4 = e.d.index(struct.pack("<III4s", 4, 8, 18, b"Xen\0"))
        ok = e.low and struct.unpack_from("<Q", e.d, n4 + 16)[0] == p0 and y["boot_pml4"] == V + 0xffc000 and t[511] == 4094 * 4096 + 35 and t[1024 + 510] == 4093 * 4096 + 35 and all(t[512 + i] == kpage(i) for i in range(512)) and not any(t[1:511]) and not any(t[1024:1024 + 510]) and t[1024 + 511] == 0
        bad += not ok; print(f"optimized: {opt}; {b} instructions of the start-up code compared; addresses for the loader, and page tables: {ok}")
        # what is in the file between the first function of compiled code and the last one, and not in the list
        fs = [y for f, y in e.sym.items() if re.match(r"f\d+$", f) and y in got and f not in ("f70", "f71", "f72", "f73")]
        rest = [a for a in e.addr if min(fs) <= a < max(fs) and a not in got]
        k = e.sym["f69"]; img = open("image.bin", "rb").read()
        same = e.bytes(k, 1051704) == bytes(1051704) and e.bytes(k + 1051704, 65536) == img
        bad += len(rest) + (not same) + (k != KV + 16777184)
        print(f"optimized: {opt}; {n} instructions compared, {seen[0]} constants read from memory in the file, {seen[1]} times testb for testl; {len(rest)} instructions in between that the list doesn't have; the structure is zeros and the image: {same}")
    print("no difference" if not bad else f"{bad} differences"); sys.exit(bad > 0)
def fuzz():
    n, R = int(sys.argv[2]), random.Random(int(sys.argv[3])); any_ = lambda: R.randrange(256)
    K = [0x8e, 0xe6, 0x63, 0x69, 0x6b, 0x81, 0x83, 0x85, 0x88, 0x89, 0x8b, 0x8d, 0x8f, 0xc1, 0xc7, 0xd1, 0xd3, 0xf7, 0xff, 0x68, 0x6a, 0x90, 0x99, 0xa8, 0xa9, 0xc3, 0xcf, 0xe8, 0xe9, 0xeb, 0xec, 0xee, 0xfb, 0xfc]
    def one():
        b = [0x66] if R.random() < .12 else []
        if R.random() < .03: b.append(R.choice([0xf2, 0xf3, 0x67, 0x66, 0x2e, 0xf0]))
        if R.random() < .6: b.append(0x40 + R.randrange(16))
        x = R.random()
        b += [0x0f, R.choice([0x00, 0x01, 0xaf, 0xb6, 0xb7, 0xbe, 0xbf, 0x22, 0x40 + R.randrange(16), 0x80 + R.randrange(16), 0x90 + R.randrange(16), any_()])] if x < .3 else [R.choice(K) if x < .6 else any_()]
        if b[-1] == 0xfb: b.append(R.choice([0xf4, 0xf4, any_()]))
        if b[-1] == 0xfc: b += R.choice([[0x0f, 0x01, 0xca], [0x0f, 0x01, 0xca], [0x0f, 0x01, 0xcb], [any_()]])
        return bytes(b + [any_()] + [R.choice([0, 0xff, 0x80, 0x7f, any_(), any_(), any_()]) for _ in range(14 - len(b))])
    A = V + 0x100000; cs = [one() for _ in range(n)]
    open("random.bin", "wb").write(b"".join(c + b"\x90" * 17 for c in cs))      # the `nop`s behind bring objdump back into step
    at = [(int(m[1], 16), m[2].strip()) for m in (re.match(r"\s*([0-9a-f]+):\s+(.*)", l) for l in sh("objdump", "-D", "-w", "-b", "binary", "-m", "i386:x86-64", "-M", "suffix", f"--adjust-vma={A}", "--no-show-raw-insn", "random.bin").splitlines()) if m]
    for p, q in (("sti", "hlt"), ("cld", "clac")):
        at = [(a, t + " " + q if re.search(rf"^(rex\S* +)?{p}$", t) and u == q else t) for (a, t), (_, u) in zip(at, at[1:] + [(0, "")])]; at = [x for x, y in zip(at, [(0, "")] + at) if not y[1].endswith(f"{p} {q}")]
    at = [(a if a >= 2 ** 32 else a + 0xffffffff00000000, t) for a, t in at]; nx = {a: (t, b - a) for (a, t), (b, _) in zip(at, at[1:])}
    e = Elf.__new__(Elf); e.ins = None; bad = same = 0; kinds = set()
    for i, o in enumerate(listing("decode", input="".join(f"{A + 32 * i} {c.hex()}\n" for i, c in enumerate(cs)))):
        if o == "-": continue
        t, l = nx[A + 32 * i]
        # `rex...`: a prefix without a meaning; `.s`: the other of two forms; `riz`: no index
        t = re.sub(r"# 0x", "# ", re.sub(r"^(\w+)\.s\b", r"\1", re.sub(r"^rex(\.\w+)? +", "", t))); x = re.sub(r";%riz;\d;", ";;;", norm(e, t, [0, 0]))
        if o != f"{l} {x}": bad += 1; print(f"{cs[i].hex()}: {o} | {l} {x}") if bad < 20 else None
        else: same += 1; kinds.add(x.split()[0])
    print(f"{n} random strings: {same} decoded as objdump does, {len(kinds)} kinds; {bad} differences; the others have no answer"); sys.exit(bad > 0)
if __name__ == "__main__": {"make": make, "compare": compare, "bytes": fuzz}[sys.argv[1]]()
