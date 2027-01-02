#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""One program alone on the verified compiler's kernel, as Solo.lean describes it, and two that work together, as in Many.lean.  From testing/boot, after `lake build Solo Parrot` in src/ and `lake build KernelBoots AsmPrint` in asm/.
python3 solo.py parrot [RUNS]   the 34 bytes of Parrot.lean, with random bytes behind them in the image: types random characters, one at a time and in bursts; exactly these must come back, in the same order
python3 solo.py relay [RUNS]    the same with the two programs of Relay.lean (`lake build Relay`): what the first one reads, it sends to the second one, which it has started, and that one writes it
python3 solo.py trace [PROGRAMS]   random programs, each of which gets two pages, computes, uses memory and a stack, jumps, calls, writes, reads and sleeps, in single steps, with interrupts in between: writes solo_trace_i.txt and image_i.bin, and compares them with ../SoloTrace.lean
python3 solo.py tty [RUNS]      the line editor of asm/GuestTty.lean, a compiled Rust program (first `lake env lean --run testing/GuestMain.lean` in asm/), with random bytes behind it: types random lines, with corrections and too long ones, one character at a time and in bursts; what comes back must be what the specification says (`cook` here, written again after Tty.lean)
python3 solo.py pipe [RUNS]     two compiled Rust programs in a pipe, as in Piped.lean and asm/GuestPipe.lean: the line editor in the first page, the filter in the second one (the same `lake env lean --run testing/GuestMain.lean` first): types lines as with `tty`; what comes back must be what `cook` says, in capitals
python3 solo.py ttytrace [RUNS]   the same program in single steps, as with `trace`
python3 solo.py turns [RUNS]    the program of Parrot.lean and the line editor: counts each entry of `user`, each interrupt and each call of the program, in QEMU's log: what `EchoesInTime` and `EditsInTime` in asm/KernelInTime.lean say about the number of entries must be true, wherever the devices do what these theorems ask of them
python3 solo.py heard [RUNS]    the same two programs: what is typed must be fetched, as asm/KernelHeard.lean says.  QEMU's log shows each time that the kernel looks at the port or takes a character: one that is there when the program asks must be the answer, one that is there stays until it is taken, and between two characters `user` is entered at most as often as `EchoesTyped` and `EditsTyped` allow
python3 solo.py crowd [RUNS]    the same two programs, each started by another one, as one of up to 16 processes, among programs that compute for ever and programs that call random services with random arguments: what `Unstarved` and `TtyAmong` in asm/KernelAmong.lean say about the number of entries must be true.  QEMU's log shows who runs, by CR3
python3 solo.py flow [RUNS]     the two programs of `pipe`: whatever the first one has read at some moment must come out of the second one, as often as `user` is entered at most as `FlowsOn` in asm/KernelFlow.lean says; counted in QEMU's log, as with `turns`
python3 solo.py keys [RUNS]     the same two programs: whatever has been typed at some moment must come out, as often as `user` is entered at most as `PoursOn` in asm/KernelKeys.lean says; and the port must tell of each character by an interrupt (`Announces` in asm/Ringing.lean): the log shows when the line of its interrupt goes up
python3 solo.py locks [RUNS]    a lock server and its clients, compiled Rust programs with the library of Library.lean, as in asm/GuestLocks.lean (the same `lake env lean --run testing/GuestMain.lean` first): only whole lines may come out, each of one process, as asm/KernelLocks.lean says; and it has to go on, with every client in turn
python3 solo.py served [RUNS]   the same programs, in QEMU's log: lines must be finished, and each client whose question has reached the lock server must be served in turn, as often as `user` is entered at most as `LinesOn` in asm/KernelLines.lean says; and it counts how long clients ask in vain, of which nothing is proved
python3 solo.py guard [RUNS]    the lock server and the client of asm/GuestAmong.lean (the same `lake env lean --run testing/GuestMain.lean` first) among programs that attack them with messages: as `Guarded` in asm/KernelGuard.lean says, the lock holds, so only whole lines may come out, as long as the others don't write and don't pretend to be the lock server.  That the clients get on isn't proved: who sends often enough can keep a client from being heard, and it says how often that happened
python3 solo.py porter [RUNS]   the porter of asm/GuestPorter.lean (the same `lake env lean --run testing/GuestMain.lean` first), up to six callers, each of which knocks, waits until the porter has knocked back, and knocks again, and programs that attack with messages and knocks: as `Unsilenced` in asm/KernelPorter.lean says, nobody is forgotten, so every caller's letter has to come again and again, and nobody gets a letter who doesn't knock
python3 solo.py desk [RUNS]   the desk of asm/GuestDesk.lean (the same `lake env lean --run testing/GuestMain.lean` first), up to five callers, each of which knocks, waits until it is called in, and says its next word, and programs that send words to the desk all the time, called in or not: as `Attended` in asm/KernelDesk.lean says, behind each letter there is what this process has said; here every word of a caller, in order, and none of anybody else
python3 solo.py prompt [RUNS]   the same programs, in QEMU's log: from each knock at the porter until it knocks back, `user` may be entered at most as often, and the porter may call the kernel at most as often, as `Prompt` in asm/KernelPrompt.lean says
python3 solo.py believing [RUNS]   the same attacks on the lock server and the clients of `locks`, which believe what a message says: most of these runs must go wrong
python3 solo.py stored [RUNS]   the store and its user of asm/GuestStoreAmong.lean (the same `lake env lean --run testing/GuestMain.lean` first) among programs that attack both: as `Stored` in asm/KernelStore.lean says, what each client writes must be the beginning of its text, though it gets every letter from the store.  QEMU's log shows who writes.  That they get on isn't proved, and it says how many texts are finished
python3 solo.py strangers [RUNS]   the second program of Relay.lean among programs that do what they like (random bytes, forbidden instructions and accesses, calls with odd arguments): as `Unharmed` in asm/KernelOpen.lean says, nobody can harm it, and what its friend sends to it comes out, and nothing else
python3 solo.py called [RUNS]   the same programs, in QEMU's log: from each knock at the desk until its window is open for who has knocked, `user` may be entered at most as often, and the desk may call the kernel at most as often, as `Summons` in asm/KernelCalls.lean says; and who is called in must have the turns that it says.  In some of the runs the callers pause, so that the desk sleeps, or that they are given up, or ten others knock all the time and say nothing
"""
import os, random, re, socket, struct, subprocess, sys, time
import programs, run
from trace import Gdb, V
class Q(run.Q):
    """QEMU as in typist.py: the serial port is a socket"""
    def __init__(self, extra=()):
        for f in ("q.sock", "line.sock"):
            if os.path.exists(f): os.remove(f)
        self.p = subprocess.Popen(["qemu-system-x86_64", "-M", "pc", "-cpu", "qemu64,+nx,+fsgsbase,+smep,+smap", "-accel", "tcg", "-icount", "shift=0,sleep=on", "-m", "64", "-kernel", "kernel.elf", "-display", "none",
                                   "-no-reboot", "-net", "none", "-chardev", "socket,id=line,path=line.sock,server=on,wait=on", "-serial", "chardev:line", "-monitor", "none", "-qmp", "unix:q.sock,server,nowait", *extra], stderr=subprocess.DEVNULL)
        def connect(f):
            for _ in range(200):
                try: s = socket.socket(socket.AF_UNIX); s.connect(f); return s
                except OSError: time.sleep(0.02)
        self.line = connect("line.sock"); self.s = connect("q.sock"); self.f = self.s.makefile("rw"); self.f.readline(); self.cmd("qmp_capabilities"); self.out = b""
SRC = """start: mov $8, %eax
int $128
cmpq $255, %rdi
.byte 0x77, 9
mov $7, %eax
int $128
jmp start
wait: mov $10, %eax
int $128
jmp start
"""
def build(image, div, opt):
    open("image.bin", "wb").write(image.ljust(65536, b"\0")); open("divisor.bin", "wb").write(struct.pack("<H", div)); open("serial.in", "wb").write(b"")
    keep = "1" if build.opt == opt else ""; build.opt = opt
    subprocess.run(["sh", "../../asm/testing/build_cc.sh"], check=True, env={**os.environ, "PLAIN": "1", "OPT": opt, "KEEP": keep})
build.opt = None
FIRST = """start: mov $0x500000, %edi
mov $0x401000, %esi
mov $0, %eax
int $128
cmp $15, %rax
ja start
mov %rax, %rbx
page: mov $1, %eax
mov $0x600000, %edi
mov $1, %esi
int $128
test %rax, %rax
jne page
next: mov $8, %eax
int $128
cmpq $255, %rdi
ja wait
mov $0x600000, %esi
mov %rdi, (%rsi)
send: mov %rbx, %rdi
mov $1, %edx
mov $3, %eax
int $128
test %rax, %rax
je next
jmp send
wait: mov $10, %eax
int $128
jmp next
"""
SECOND = """start: mov $1, %eax
mov $0x600000, %edi
mov $1, %esi
int $128
test %rax, %rax
jne start
mov %rdi, %rbx
mov $256, %ecx
loop: mov %rcx, (%rbx)
mov $2, %eax
mov %rbx, %rdi
mov $1, %esi
int $128
look: mov (%rbx), %rdi
cmpq $255, %rdi
ja nap
mov $7, %eax
int $128
jmp loop
nap: mov $10, %eax
int $128
jmp look
"""
BEFORE = """jmp start
.org 31
get: mov $8,%eax
int $128
cmpq $255, %rdi
ja wait
mov %rdi,%rax
ret
wait: mov $10,%eax
int $128
jmp get
.org 60
jmp put
.org 72
main:
.org 3584
start: mov $1,%eax
mov $0x420000,%edi
mov $1,%esi
int $128
test %rax,%rax
jne start
child: mov $0x400000,%edi
mov $0x401000,%esi
mov $0,%eax
int $128
cmp $15,%rax
ja child
mov $0x420008,%edi
mov %rax,(%rdi)
data: mov $1,%eax
mov $0x410000,%edi
mov $1,%esi
int $128
test %rax,%rax
jne data
mov $0x410ff8,%esp
jmp main
put: movzbl %dil,%edi
mov $0x420000,%esi
mov %rdi,(%rsi)
send: mov $0x420008,%edi
mov (%rdi),%rdi
mov $1,%edx
mov $3,%eax
int $128
test %rax,%rax
jne send
ret
"""
AFTER = """jmp start
.org 31
jmp get
.org 60
mov $7,%eax
int $128
ret
.org 72
main:
.org 3584
start: mov $1,%eax
mov $0x420000,%edi
mov $1,%esi
int $128
test %rax,%rax
jne start
data: mov $1,%eax
mov $0x410000,%edi
mov $1,%esi
int $128
test %rax,%rax
jne data
mov $0x410ff8,%esp
jmp main
get: mov $0x420000,%edi
mov $256,%eax
mov %rax,(%rdi)
mov $1,%esi
mov $2,%eax
int $128
look: mov (%rdi),%rax
cmpq $255, %rax
ja nap
ret
nap: mov $10,%eax
int $128
jmp look
"""
LIBRARY = """jmp start
.org 72
main:
.org 3584
start: mov $1,%eax
mov $0x420000,%edi
mov $1,%esi
int $128
test %rax,%rax
jne start
data: mov $1,%eax
mov $0x410000,%edi
mov $1,%esi
int $128
test %rax,%rax
jne data
mov $0x410ff8,%esp
jmp main
get: mov $8,%eax
int $128
cmp $255,%rdi
ja wait
mov %rdi,%rax
ret
wait: mov $10,%eax
int $128
jmp get
put: mov $7,%eax
int $128
ret
recv: mov $0x420000,%edi
mov $-1,%rax
mov %rax,(%rdi)
mov $1,%esi
mov $2,%eax
int $128
look: mov (%rdi),%rax
cmp $-1,%rax
je nap
ret
nap: mov $10,%eax
int $128
jmp look
send: mov %esi,%eax
mov $0x420000,%esi
mov %rax,(%rsi)
mov %edi,%edi
mov $1,%edx
mov $3,%eax
int $128
ret
begin: mov %edi,%esi
shl $12,%rsi
add $0x400000,%rsi
mov $0x400000,%edi
mov $0,%eax
int $128
ret
exit: mov $6,%eax
int $128
take: mov $0x420000,%edi
mov $-1,%rax
mov %rax,(%rdi)
open: mov $1,%esi
mov $2,%eax
int $128
rest: mov $10,%eax
int $128
mov $11,%eax
int $128
cmp $16,%rax
je rest
mov (%rdi),%rax
cmp $-1,%rax
je open
ret
from: mov $11,%eax
int $128
ret
knock: mov %edi,%edi
mov $12,%eax
int $128
ret
hear: mov $13,%eax
int $128
test %rax,%rax
je doze
ret
doze: mov $10,%eax
int $128
jmp hear
only: mov %edi,%edi
mov $14,%eax
int $128
ret
wait_: mov %edi,%edx
mov $0x420000,%edi
mov $-1,%rax
mov %rax,(%rdi)
mov $1,%esi
mov $2,%eax
int $128
more: test %rdx,%rdx
je stop
sub $1,%rdx
mov $11,%eax
int $128
mov (%rdi),%rax
cmp $-1,%rax
je more
stop: mov $0,%esi
mov $2,%eax
int $128
mov (%rdi),%rax
ret
"""
def known(name, file, src):
    """a list of bytes in a Lean file, compared with what the assembler makes of the source"""
    code = bytes(int(x, 0) for x in re.search(r"def " + name + r" : List Nat := \[(.*?)\]", open("../../" + file).read(), re.S)[1].replace(" ", "").replace("\n", "").split(","))
    asm = programs.assemble(src)[:len(code)]
    assert code == asm, (code.hex(), asm.hex())
    return code
def parrot(n):
    code = known("bytes", "Parrot.lean", SRC); assert len(code) == 34
    return echoes(n, "parrot", lambda rng: code + rng.randbytes(65536 - 34))
def relay(n):
    a, b = known("pb", "Relay.lean", FIRST), known("cb", "Relay.lean", SECOND); assert (len(a), len(b)) == (103, 78)
    return echoes(n, "relay", lambda rng: a + rng.randbytes(4096 - 103) + b + rng.randbytes(65536 - 4096 - 78))
def echoes(n, name, image):
    """types random characters, one at a time and in bursts: exactly these must come back, in the same order"""
    bad = total = 0
    for opt in ("true", "false"):
        for i in range(n):
            rng = random.Random(100 * i + len(opt)); div = [40, 2000, 100, 11932, 15][i % 5]
            build(image(rng), div, opt)
            text = rng.randbytes(rng.choice([1, 50, 256, 700])); q = Q(); sent = 0; t = time.time(); slow = rng.random() < 0.5; early = False
            try:
                q.line.setblocking(True); q.line.settimeout(0.05)
                while len(q.out) < len(text) and time.time() - t < 60:
                    if sent < len(text) and (not slow or len(q.out) == sent):
                        k = 1 if slow else rng.randrange(1, 40); q.line.send(text[sent:sent + k]); sent = min(sent + k, len(text))
                        if slow: time.sleep(rng.random() * 0.004)
                    try: q.out += q.line.recv(65536)
                    except (BlockingIOError, TimeoutError, socket.timeout): pass
                    early |= not text.startswith(q.out)
                time.sleep(0.05)
                try: q.out += q.line.recv(65536)
                except (BlockingIOError, TimeoutError, socket.timeout): pass
                r = q.hmp("info registers")
            finally: q.line.close(); q.close()
            ok = q.out == text and not early and not run.ended(r); bad += not ok; total += len(text)
            print(name, opt, "timer", div, len(text), "characters", "one at a time" if slow else "in bursts", "ok" if ok else f"WRONG: {len(q.out)} came back", flush=True)
    print(f"{2 * n} runs, {bad} wrong, {total} characters"); return bad
def typed(text, want, rng):
    """types `text`; `want`: what has to have come back after so many characters.  Returns what came back, whether there was too much at any time, and the registers at the end"""
    q = Q(); sent = 0; t = time.time(); slow = rng.random() < 0.5; early = False; end = want(len(text))
    try:
        q.line.setblocking(True); q.line.settimeout(0.05)
        while (sent < len(text) or len(q.out) < len(end)) and time.time() - t < 60:
            if sent < len(text) and (not slow or len(q.out) == len(want(sent))):
                try: sent += q.line.send(text[sent:sent + (1 if slow else rng.randrange(1, 40))])
                except (BlockingIOError, TimeoutError, socket.timeout): pass        # nobody has fetched the last ones yet
                if slow: time.sleep(rng.random() * 0.004)
            if slow and sent < len(text) and len(q.out) == len(want(sent)): continue
            try: q.out += q.line.recv(65536)
            except (BlockingIOError, TimeoutError, socket.timeout): pass
            early |= not want(sent).startswith(q.out)
        time.sleep(0.05)
        try: q.out += q.line.recv(65536)
        except (BlockingIOError, TimeoutError, socket.timeout): pass
        r = q.hmp("info registers")
    finally: q.line.close(); q.close()
    return q.out, early, r, slow
def cook(text):
    """`cook` of Tty.lean: what has been written after each character"""
    line = out = b""; all_ = [b""]
    for c in text:
        if c == 10: out += line + b"\n"; line = b""
        elif c == 8: line = line[:-1]
        elif len(line) < 80: line += bytes([c])
        all_.append(out)
    return all_
def lines(rng, n):
    text = b""
    while len(text) < n:
        k = rng.choice([0, 1, 5, 20, 79, 80, 81, 130]); fix = rng.choice([0, 0.02, 0.15])     # how often there are corrections
        for _ in range(k): text += bytes([8]) * rng.randrange(1, 6) if rng.random() < fix else bytes([rng.choice([rng.randrange(256), rng.randrange(32, 127)])])
        text += b"\n"
    return text
def tty(n):
    bad = total = 0
    for i in range(4 * n):
        prog, opt = [("false", "false"), ("true", "false"), ("false", "true"), ("true", "true")][i * 4 // (4 * n)]
        rng = random.Random(i); div = [40, 2000, 100, 11932, 15][i % 5]; code = open(f"tty_{prog}.bin", "rb").read()
        build(code + rng.randbytes(65536 - len(code)), div, opt)
        text = lines(rng, rng.choice([1, 60, 300, 700])) + rng.randbytes(3); c = cook(text)
        out, early, r, slow = typed(text, lambda k: c[k], rng)
        ok = out == c[-1] and not early and not run.ended(r); bad += not ok; total += len(text)
        print("tty, program optimized:", prog, "kernel optimized:", opt, "timer", div, len(text), "characters", "one at a time" if slow else "in bursts", len(out), "came back", "ok" if ok else "WRONG", flush=True)
    print(f"{4 * n} runs, {bad} wrong, {total} characters"); return bad
def pipe(n):
    # the bytes around the compiled programs are what the assembler makes of the source in Piped.lean
    for h, t, src in (("headA", "tailA", BEFORE), ("headB", "tailB", AFTER)):
        bs = [bytes(int(x) for x in re.search(r"def " + x + r" : List Nat := \[(.*?)\]", open("../../Piped.lean").read(), re.S)[1].replace("\n", "").split(",")) for x in (h, t)]
        whole = bs[0].ljust(3584, b"\0") + bs[1]; assert programs.assemble(src)[:len(whole)] == whole, h
    bad = total = 0
    up = lambda b: bytes(c - 32 if 97 <= c <= 122 else c for c in b)
    for i in range(8 * n):
        first, second, opt = [("false", "true")[i >> k & 1] for k in range(3)]
        rng = random.Random(1000 + i); div = [40, 2000, 100, 11932, 15][i % 5]; a, b = open(f"pipe_first_{first}.bin", "rb").read(), open(f"pipe_second_{second}.bin", "rb").read()
        build(a + rng.randbytes(4096 - len(a)) + b + rng.randbytes(65536 - 4096 - len(b)), div, opt)
        text = lines(rng, rng.choice([1, 60, 300, 700])) + rng.randbytes(3); c = [up(x) for x in cook(text)]
        out, early, r, slow = typed(text, lambda k: c[k], rng)
        ok = out == c[-1] and not early and not run.ended(r); bad += not ok; total += len(text)
        print("pipe, programs optimized:", first, second, "kernel optimized:", opt, "timer", div, len(text), "characters", "one at a time" if slow else "in bursts", len(out), "came back", "ok" if ok else "WRONG", flush=True)
    print(f"{8 * n} runs, {bad} wrong, {total} characters"); return bad
def locks(n, change=None):
    """what comes out are whole lines; `change`: something to do to the three programs first"""
    bs = [bytes(int(x) for x in re.search(r"def " + x + r" : List Nat := \[(.*?)\]", open("../../Library.lean").read(), re.S)[1].replace("\n", "").split(",")) for x in ("head", "tail")]
    whole = bs[0].ljust(3584, b"\0") + bs[1]; assert programs.assemble(LIBRARY)[:len(whole)] == whole
    bad = total = ended = 0
    for i in range(8 * n):
        optimized = [("false", "true")[i >> k & 1] for k in range(3)]; opt = ("false", "true")[(i >> 1 ^ i >> 3) & 1]
        rng = random.Random(7000 + i); div = [40, 2000, 100, 11932, 15, 60][i % 6]
        ps = [bytearray(open(f"locks_{k}_{o}.bin", "rb").read()) for k, o in enumerate(optimized)]
        if change: change(ps)
        build(b"".join(bytes(p) + rng.randbytes(4096 - len(p)) for p in ps) + rng.randbytes(65536 - 3 * 4096), div, opt)
        q = Q(); t = time.time(); want = 21 * rng.choice([60, 300, 1000])
        try:
            q.line.setblocking(True); q.line.settimeout(0.05)
            while len(q.out) < want and time.time() - t < 20:
                try: q.out += q.line.recv(65536)
                except (BlockingIOError, TimeoutError, socket.timeout): pass
            r = q.hmp("info registers")
        finally: q.line.close(); q.close()
        *ls, last = q.out.split(b"\n"); ls = [l + b"\n" for l in ls]
        line = lambda c: bytes([c]) * 20 + b"\n"
        ok = all(l == line(l[0]) and 97 <= l[0] < 113 for l in ls) and (not last or line(last[0]).startswith(last)) and not run.ended(r)
        who = {l[0] for l in ls}; stuck = len(q.out) < want; bad += not ok or stuck; total += len(q.out)
        print("locks, programs optimized:", *optimized, "kernel optimized:", opt, "timer", div, len(ls), "lines by", len(who), "processes", "ok" if ok and not stuck else "STUCK" if ok else "WRONG", flush=True)
    print(f"{8 * n} runs, {bad} wrong, {total} characters"); return bad
# the first program in `guard`: starts the lock server, then up to %d others, from the pages 3 to 15 in turn, and clients, for ever, and tells each one where the lock server is; `%s`: what it tells, made of the client's number in rax and that of the lock server in rbx
HOST = """first: mov $0x400000, %%%%edi
mov $0x401000, %%%%esi
mov $0, %%%%eax
int $128
cmp $15, %%%%rax
ja first
mov %%%%rax, %%%%rbx
page: mov $1, %%%%eax
mov $0x600000, %%%%edi
mov $1, %%%%esi
int $128
test %%%%rax, %%%%rax
jne page
mov $%d, %%%%r12d
mov $3, %%%%r14d
next: test %%%%r12, %%%%r12
je client
mov $0x500000, %%%%edi
mov %%%%r14, %%%%rsi
shl $12, %%%%rsi
add $0x400000, %%%%rsi
mov $0, %%%%eax
int $128
inc %%%%r14
dec %%%%r12
client: mov $0x400000, %%%%edi
mov $0x402000, %%%%esi
mov $0, %%%%eax
int $128
cmp $15, %%%%rax
ja next
mov %%%%rax, %%%%r13
%s
mov $0x600000, %%%%esi
mov %%%%rax, (%%%%rsi)
mov $2000, %%%%r15d
send: mov %%%%r13, %%%%rdi
mov $1, %%%%edx
mov $3, %%%%eax
int $128
test %%%%rax, %%%%rax
je next
dec %%%%r15
jne send
jmp next
""".replace("%%%%", "%%")
TELLS = {"guard": "shl $4, %rax\nadd %rbx, %rax\nadd $256, %rax", "locks": "mov %rbx, %rcx\nshl $4, %rcx\nadd %rcx, %rax"}
# a word to everybody, again and again.  The process itself is at 0x500000, and has a page for the word at 0x600000
TOLD = "1: mov $1, %%eax\nmov $0x600000, %%edi\nmov $1, %%esi\nint $128\ntest %%rax, %%rax\njne 1b\nmovabs $%d, %%rax\nmov %%rax, (0x600000)\nmov $%d, %%ebx\n2: mov %%rbx, %%rdi\nmov $%s, %%esi\nmov $1, %%edx\nmov $3, %%eax\nint $128\ninc %%rbx\nand $15, %%rbx\n%sjmp 2b"
# it asks the process 1 for the lock, like a client; then waits for an answer, keeps the lock for a while, and gives it back; `%d`: what it sends
TAKES = "1: mov $1, %%eax\nmov $0x600000, %%edi\nmov $1, %%esi\nint $128\ntest %%rax, %%rax\njne 1b\n2: movq $1, (0x600000)\n3: mov $1, %%edi\nmov $0x600000, %%esi\nmov $1, %%edx\nmov $3, %%eax\nint $128\ntest %%rax, %%rax\njne 3b\nmovq $99, (0x600008)\nmov $0x600008, %%edi\nmov $1, %%esi\nmov $2, %%eax\nint $128\n4: mov $10, %%eax\nint $128\ncmpq $1, (0x600008)\njne 4b\nmov $%d, %%ecx\n5: dec %%rcx\njne 5b\nmovq $%d, (0x600000)\n6: mov $1, %%edi\nmov $0x600000, %%esi\nmov $1, %%edx\nmov $3, %%eax\nint $128\ntest %%rax, %%rax\njne 6b\njmp 2b"
def attacks(rng, old):
    """what the others do: none of them writes, and none sends a word from 16 on to a client of `guard`, which would be the number of another lock server"""
    pause = "mov $%d, %%ecx\n9: dec %%rcx\njne 9b\n" % rng.choice([10, 1000, 100000]); word = lambda w, at="0x600000": TOLD % (w, rng.randrange(16), at, pause)
    back = 16 if old else 0                                                    # what gives the lock back
    return [word(back), word(back), word(1), word(0), word(rng.randrange(16)), word(2 ** 64 - 1), word(2 ** 32), word(2 ** 40 + 1), word(1, "0x700000"), TAKES % (rng.choice([1, 10 ** 5]), back), TAKES % (1, 1)] + [x for x in STRANGERS if "self:" in x or "jmp ." in x or "$12, %eax" in x or "$14, %eax" in x or x in ("ud2", "hlt", "iretq")]
def guard(n, old=False, change=None):
    """a lock server among programs that attack it; `old`: the one that believes what messages say; `change`: something to do to the two programs first"""
    bs = [bytes(int(x) for x in re.search(r"def " + x + r" : List Nat := \[(.*?)\]", open("../../Library.lean").read(), re.S)[1].replace("\n", "").split(",")) for x in ("head", "tail")]
    whole = bs[0].ljust(3584, b"\0") + bs[1]; assert programs.assemble(LIBRARY)[:len(whole)] == whole
    bad = total = slow = 0; page = lambda src: programs.assemble(src + "\n").ljust(4096, b"\0")[:4096]
    for i in range(8 * n):
        optimized = [("false", "true")[i >> k & 1] for k in range(2)]; opt = ("false", "true")[(i >> 1 ^ i >> 3) & 1]; rng = random.Random(9000 + i); div = [40, 2000, 100, 11932, 60][i % 5]
        ps = [bytearray(open(f"locks_{k + 1}_{o}.bin" if old else f"guard_{k + 1}_{o}.bin", "rb").read()) for k, o in enumerate(optimized)]
        if change: change(ps)
        many = rng.choice([1, 3, 6, 9]); kinds = attacks(rng, old); chosen = [rng.randrange(len(kinds)) if k else 0 for k in range(13)]
        build(page(HOST % (many, TELLS["locks" if old else "guard"])) + b"".join(bytes(p).ljust(4096, b"\0") for p in ps) + b"".join(page(kinds[c]) for c in chosen), div, opt)
        q = Q(); t = time.time(); want = 21 * rng.choice([30, 100, 300])
        try:
            q.line.setblocking(True); q.line.settimeout(0.05)
            while len(q.out) < want and time.time() - t < 40:
                try: q.out += q.line.recv(65536)
                except (BlockingIOError, TimeoutError, socket.timeout): pass
            r = q.hmp("info registers")
        finally: q.line.close(); q.close()
        *ls, last = q.out.split(b"\n"); ls = [l + b"\n" for l in ls]; line = lambda c: bytes([c]) * 20 + b"\n"
        wrong = sum(l != line(l[0]) for l in ls); ok = not wrong and (not last or line(last[0]).startswith(last)) and not run.ended(r)
        stuck = len(q.out) < want; bad += not ok; slow += stuck; total += len(ls)
        print("believing," if old else "guard,", "programs optimized:", *optimized, "kernel optimized:", opt, "timer", div, "strangers:", *chosen[:many], ";", len(ls), "lines by", len({l[0] for l in ls}), "processes,", wrong, "broken", ("ok" if not stuck else "ok, but some wait for ever") if ok else "WRONG", flush=True)
    print(f"{8 * n} runs, {bad} wrong, {total} lines; in {slow} runs the clients didn't get on, which the theorems don't say"); return bad
# a message for the store, the process 1, again and again, each time another one: `%d`: the first one, what is added each time, and which bits are kept
FLOOD = "1: mov $1, %%eax\nmov $0x600000, %%edi\nmov $1, %%esi\nint $128\ntest %%rax, %%rax\njne 1b\nmov $%d, %%ebx\n2: mov %%rbx, (0x600000)\nmov $1, %%edi\nmov $0x600000, %%esi\nmov $1, %%edx\nmov $3, %%eax\nint $128\nadd $%d, %%rbx\nand $%d, %%rbx\n%sjmp 2b"
def stored(n, change=None):
    """the store and its clients among programs that send to the store whatever they like, and to everybody what looks like an answer; `change`: something to do to the two programs first.  Nobody else writes, and nobody sends a client a word from 16 on, which would be the number of another store"""
    bad = total = done = slow = 0; page = lambda src: programs.assemble(src + "\n").ljust(4096, b"\0")[:4096]; f = lambda x, l: int(re.search(r"\b" + x + r" *=(\w+)", l)[1], 16)
    for i in range(8 * n):
        optimized = [("false", "true")[i >> k & 1] for k in range(2)]; opt = ("false", "true")[(i >> 1 ^ i >> 3) & 1]; rng = random.Random(9500 + i); div = [40, 300, 100, 11932, 60][i % 5]
        ps = [bytearray(open(f"store_{k + 1}_{o}.bin", "rb").read()) for k, o in enumerate(optimized)]
        if change: change(ps)
        # most strangers wait between two messages: one that never does can keep the window of the store closed for all others (every fifth run or so)
        pause = "mov $%d, %%ecx\n9: dec %%rcx\njne 9b\n" % (rng.choice([3000, 30000]) if i % 5 != 2 else 10); word = lambda w: TOLD % (w, rng.randrange(16), "0x600000", pause)
        kinds = [FLOOD % (88, 65536, 2 ** 24 - 1, pause), FLOOD % (rng.randrange(65536), 65537, 2 ** 24 - 1, pause), FLOOD % (2 ** 24, 65536, 2 ** 25 - 1, pause), FLOOD % (2 ** 25, 65536, 2 ** 26 - 1, pause), FLOOD % (rng.randrange(2 ** 31), 1103515245, 2 ** 31 - 1, pause), FLOOD % (2 ** 24 + rng.randrange(2 ** 24), 65537, 2 ** 25 - 1, pause),
                 word(0), word(1), word(rng.randrange(16)), word(2 ** 64 - 1), word(2 ** 32), word(2 ** 40 + 1)] + [x for x in STRANGERS if "self:" in x or "jmp ." in x or "mov $15," in x or x in ("ud2", "hlt", "iretq")]
        many = rng.choice([1, 3, 6, 9]) if i % 8 else 0; chosen = [rng.randrange(len(kinds)) if k > 1 else rng.randrange(12) for k in range(13)]
        build(page(HOST % (many, TELLS["guard"])) + b"".join(bytes(p).ljust(4096, b"\0") for p in ps) + b"".join(page(kinds[c]) for c in chosen), div, opt)
        q = run.Q(["-d", "int", "-D", "turns.log"]); t = time.time(); want = 33 * 15
        while time.time() - t < 20 and os.path.getsize("serial.out") < want: time.sleep(0.05)
        r = q.hmp("info registers"); q.close(); out = open("serial.out", "rb").read(); texts = {}; wrong = full = part = 0; seen = b""
        for b in re.split(r"(?m)^(?=\s*\d+: v=)", open("turns.log", errors="replace").read()):
            m = re.match(r"\s*\d+: v=80 e=\w+ i=1 cpl=3", b)
            if not m or not re.search(r"CR3=\w+ CR4=\w+", b): continue
            a, who = f("RAX", b), f("CR3", b)
            if a == 7: seen += bytes([f("RDI", b) & 255]); texts[who] = texts.get(who, b"") + seen[-1:]
            if a == 6 and who in texts: l = texts.pop(who); full += l == story(l[0] - 65); wrong += l != story(l[0] - 65)
        for l in texts.values(): part += 1; wrong += not story(l[0] - 65).startswith(l)
        ok = not wrong and seen.startswith(out) and not run.ended(r); stuck = len(out) < want; bad += not ok; slow += stuck; total += len(seen); done += full
        print("stored, programs optimized:", *optimized, "kernel optimized:", opt, "timer", div, "strangers:", *chosen[:many], ";", len(seen), "letters,", full, "whole texts,", part, "begun,", wrong, "wrong", ("ok" if not stuck else "ok, but not as many as expected in 20 seconds") if ok else "WRONG", flush=True)
    print(f"{8 * n} runs, {bad} wrong, {total} letters, {done} whole texts; in {slow} runs the clients were too slow or not heard at all, of which the theorems say nothing"); return bad
def story(me):
    """the text of a client, as `text` in StoreAmong.lean says"""
    return b"".join(bytes(65 + 16 * n + me + i & 255 for i in range(10)) + b"\n" for n in range(3))
# the first program in `porter`: starts the porter, then %d callers, from page 2, then %d others, from the pages 3 on, and sleeps
HALL = """mov $0x400000, %%%%edi
mov $0x401000, %%%%esi
mov $0, %%%%eax
int $128
mov $%d, %%%%r12d
1: mov $0x500000, %%%%edi
mov $0x402000, %%%%esi
mov $0, %%%%eax
int $128
dec %%%%r12
jne 1b
mov $%d, %%%%r12d
mov $0x403000, %%%%r14d
2: mov $0x500000, %%%%edi
mov %%%%r14, %%%%rsi
mov $0, %%%%eax
int $128
add $4096, %%%%r14
dec %%%%r12
jne 2b
3: mov $10, %%%%eax
int $128
jmp 3b
""".replace("%%%%", "%%")
CALLER = "1: mov $1, %edi\nmov $12, %eax\nint $128\n2: mov $13, %eax\nint $128\ntest $2, %rax\njne 1b\nmov $10, %eax\nint $128\njmp 2b"
# the same, with a pause before each knock, each time another one, so that the server sleeps now and then: `%d` says how long they can be
PAUSING = "3: add $0x5bd1e995, %%r14d\nmov %%r14, %%rcx\nand $%d, %%ecx\n4: dec %%rcx\njg 4b\n" + CALLER.replace("%", "%%").replace("jne 1b", "jne 3b")
def hall(i, change=None, caller=CALLER):
    """the porter in page 1, callers, and programs that attack it, and a kernel with them.  Gives the two flags for optimizations, the divisor of the timer, a random generator, the number of callers, which attackers there are, and whether one of them knocks"""
    bs = [bytes(int(x) for x in re.search(r"def " + x + r" : List Nat := \[(.*?)\]", open("../../Library.lean").read(), re.S)[1].replace("\n", "").split(",")) for x in ("head", "tail")]
    whole = bs[0].ljust(3584, b"\0") + bs[1]; assert programs.assemble(LIBRARY)[:len(whole)] == whole
    page = lambda src: programs.assemble(src + "\n").ljust(4096, b"\0")[:4096]
    o, opt = ("false", "true")[i & 1], ("false", "true")[i >> 1 & 1]; rng = random.Random(11000 + i); div = [40, 2000, 100, 11932, 60][i % 5]
    p = bytearray(open(f"porter_{o}.bin", "rb").read())
    if change: change(p)
    callers, many = rng.randrange(1, 7), rng.choice([1, 3, 6]); kinds = attacks(rng, False); noisy = [k for k, x in enumerate(kinds) if "$12, %eax" in x]
    chosen = [noisy[0] if k == 0 and i % 3 == 0 else rng.randrange(len(kinds)) for k in range(13)]
    build(page(HALL % (callers, many)) + bytes(p).ljust(4096, b"\0") + page(caller) + b"".join(page(kinds[c]) for c in chosen), div, opt)
    return o, opt, div, rng, callers, chosen[:many], any(c in noisy for c in chosen[:many])
def porter(n, change=None):
    """a server that takes its questions as knocks, among programs that attack it"""
    bad = total = given = 0
    for i in range(4 * n):
        o, opt, div, rng, callers, chosen, loud = hall(i, change)
        q = Q(); t = time.time(); want = 17 * rng.choice([100, 300])                  # it gives up when nothing has come for 20 seconds
        try:
            q.line.setblocking(True); q.line.settimeout(0.05)
            while len(q.out) < want and time.time() - t < 20:
                try: q.out += q.line.recv(65536); t = time.time()
                except (BlockingIOError, TimeoutError, socket.timeout): pass
            r = q.hmp("info registers")
        finally: q.line.close(); q.close()
        none, *ls = q.out.split(b"\n"); last = ls.pop() if ls else b""
        mine = set(range(2, 2 + callers))
        good = lambda l: all(c in (46, 97 + k) for k, c in enumerate(l)); who = lambda ls: {k for l in ls for k, c in enumerate(l) if c != 46}
        ok = none == b"" and all(len(l) == 16 and good(l) and who([l]) for l in ls) and good(last) and (loud or who(ls) <= mine) and not run.ended(r)
        heard = all(mine <= who(ls[j:j + 40]) for j in range(0, len(ls) - 39, 20)) and len(q.out) >= want      # every caller in every 40 lines
        bad += not (ok and heard); total += len(ls); given += sum(c != 46 for l in ls for c in l)
        print("porter, optimized:", o, "kernel optimized:", opt, "timer", div, callers, "callers, others:", *chosen, ";", len(ls), "lines, letters of", len(who(ls)), "processes", "ok" if ok and heard else "SOMEBODY WAITS" if ok else "WRONG", flush=True)
    print(f"{4 * n} runs, {bad} wrong, {total} lines, {given} answers"); return bad
# the first program in `desk`: starts the desk, then one process from each of %d pages, and sleeps
LOBBY = """mov $0x400000, %%%%edi
mov $0x401000, %%%%esi
mov $0, %%%%eax
int $128
mov $%d, %%%%r12d
mov $0x402000, %%%%r14d
2: mov $0x500000, %%%%edi
mov %%%%r14, %%%%rsi
mov $0, %%%%eax
int $128
add $4096, %%%%r14
dec %%%%r12
jne 2b
3: mov $10, %%%%eax
int $128
jmp 3b
""".replace("%%%%", "%%")
# knocks at the desk, the process 1, waits until that one has knocked back, and says its next word: %d and the lowest five bits of a counter.  If it is refused %d times, it leaves one out, so that it shows
VISITOR = "0: mov $1, %%eax\nmov $0x600000, %%edi\nmov $1, %%esi\nint $128\ntest %%rax, %%rax\njne 0b\nxor %%ebx, %%ebx\n1: mov $1, %%edi\nmov $12, %%eax\nint $128\n2: mov $13, %%eax\nint $128\ntest $2, %%rax\njne 3f\nmov $10, %%eax\nint $128\njmp 2b\n3: mov $%d, %%ecx\nmov %%rbx, %%rax\nand $31, %%rax\nadd %%rcx, %%rax\nmov %%rax, (0x600000)\nmov $%d, %%r12d\n4: mov $1, %%edi\nmov $0x600000, %%esi\nmov $1, %%edx\nmov $3, %%eax\nint $128\ntest %%rax, %%rax\nje 5f\ndec %%r12\njne 4b\ninc %%rbx\n5: inc %%rbx\njmp 1b"
# a stranger that knocks at the desk and sends it words all the time, called in or not
PUSHES = "1: mov $1, %%eax\nmov $0x600000, %%edi\nmov $1, %%esi\nint $128\ntest %%rax, %%rax\njne 1b\nmovabs $%d, %%rax\nmov %%rax, (0x600000)\n2: mov $1, %%edi\nmov $12, %%eax\nint $128\nmov $%d, %%r12d\n3: mov $1, %%edi\nmov $0x600000, %%esi\nmov $1, %%edx\nmov $3, %%eax\nint $128\ndec %%r12\njne 3b\njmp 2b"
def entries(l):
    """what the desk has written, as it says: for each line who has said what; or None, if it isn't of that form.  The last line may end anywhere"""
    ls = []; k = 1
    if l[:1] != b"\n": return None if l else []
    while k < len(l):
        ls.append([])
        for c in range(16):
            if k >= len(l): return ls
            if l[k] == 46: k += 1
            elif l[k] == 97 + c: ls[-1] += [(c, l[k + 1])] if k + 1 < len(l) else []; k += 2
            else: return None
        if k < len(l) and l[k] != 10: return None
        k += 1
    return ls
def office(i, change=None, caller=None, other=None):
    """the desk in page 1, callers, and programs that send to it all the time, and a kernel with them; `change`: something to do to the desk's page first.  Gives the two flags for optimizations, the divisor of the timer, a random generator, the number of callers, which others there are, and how many of these may be called in, too.  `caller`, `other`: what the callers are, and what all others are, if not as in `desk`"""
    bs = [bytes(int(x) for x in re.search(r"def " + x + r" : List Nat := \[(.*?)\]", open("../../Library.lean").read(), re.S)[1].replace("\n", "").split(",")) for x in ("head", "tail")]
    whole = bs[0].ljust(3584, b"\0") + bs[1]; assert programs.assemble(LIBRARY)[:len(whole)] == whole
    page = lambda src: programs.assemble(src + "\n").ljust(4096, b"\0")[:4096]
    o, opt = ("false", "true")[i & 1], ("false", "true")[i >> 1 & 1]; rng = random.Random(12000 + i); div = [40, 2000, 100, 11932, 60][i % 5]
    p = bytearray(open(f"desk_{o}.bin", "rb").read())
    if change: change(p)
    callers, many = rng.randrange(1, 6), rng.choice([0, 1, 3, 6, 8]) if i % 8 else 3
    kinds = attacks(rng, False) + [PUSHES % (rng.choice([7, 2 ** 32 + 65, 2 ** 64 - 1]), rng.choice([1, 30])) for _ in range(4)] + [FLOOD % (rng.randrange(256), 1, 255, "") for _ in range(4)]
    chosen = [rng.choice([0, 2, len(kinds) - 1, len(kinds) - 5]) if k == 0 else rng.randrange(len(kinds)) for k in range(many)]
    if other: kinds = [other]; many = 9; chosen = [0] * many
    noisy = sum("$12, %eax" in kinds[c] for c in chosen)            # so many others may be called in, too.  (Which numbers they have isn't known: some of the others are over at once, and their numbers are used again)
    build(page(LOBBY % (callers + many)) + bytes(p).ljust(4096, b"\0") + b"".join(page((caller or VISITOR) % (64 + 32 * k, 200)) for k in range(callers)) + b"".join(page(kinds[c]) for c in chosen) + bytes(4096 * (14 - callers - many)), div, opt)
    return o, opt, div, rng, callers, chosen, noisy
def desk(n, change=None):
    """a server that listens to one at a time, among programs that send to it all the time; `change`: something to do to its page first"""
    bad = total = slow = 0
    for i in range(4 * n):
        o, opt, div, rng, callers, chosen, noisy = office(i, change)
        q = Q(); t = start = time.time(); want = rng.choice([1000, 4000])                  # it gives up when nothing has come for 20 seconds, or after a minute
        try:
            q.line.setblocking(True); q.line.settimeout(0.05)
            while len(q.out) < want and time.time() - t < 20 and time.time() - start < 60:
                try: q.out += q.line.recv(65536); t = time.time()
                except (BlockingIOError, TimeoutError, socket.timeout): pass
            r = q.hmp("info registers")
        finally: q.line.close(); q.close()
        ls = entries(q.out); mine = range(2, 2 + callers); ok = ls is not None and not run.ended(r); words = 0
        if ok:
            said = {c: [x for l in ls for d, x in l if d == c] for c in range(16)}; words = sum(map(len, said.values()))
            ok = all(said[c] == [64 + 32 * (c - 2) + j % 32 for j in range(len(said[c]))] for c in mine) and len([c for c in said if said[c] and c not in mine]) <= noisy and not said[0] and not said[1]
        heard = ok and len(q.out) >= want and all(len(said[c]) * 20 >= len(ls) - 20 for c in mine)          # every caller, in one of 20 lines at least
        bad += not ok; slow += ok and not heard; total += words
        print("desk, optimized:", o, "kernel optimized:", opt, "timer", div, callers, "callers, others:", *chosen, ";", len(ls or []), "lines,", words, "words of", len([c for c in said if said[c]]) if ok else "?", "processes", "ok" if heard else "ok, but slow" if ok else "WRONG", flush=True)
    print(f"{4 * n} runs, {bad} wrong, {total} words; in {slow} runs not as many as expected, or somebody was heard too seldom, of which the theorems say nothing"); return bad
def prompt(n, change=None):
    """the porter answers in time.  In QEMU's log: each entry of `user`, and each interrupt and call of a program, with its CR3; the kernel's table of processes says at the end which process that is.
    From each knock at the porter until it knocks back, `user` is entered at most 1040 (K + 1) times, and the porter calls the kernel at most 65 times, if devices interrupt it at most K times between two calls: `Prompt` in asm/KernelPrompt.lean"""
    bad = total = 0; f = lambda x, l: int(re.search(r"\b" + x + r" *=(\w+)", l)[1], 16)
    for i in range(4 * n):
        o, opt, div, rng, callers, chosen, loud = hall(i, change, CALLER if i % 4 == 0 else PAUSING % [0xffff, 0x3fffff, 0xffffff][i % 4 - 1])
        want = 17 * 60; t = time.time(); q = run.Q(["-d", "int,exec,cpu,nochain", "-D", "turns.log", "-dfilter", "0x%x+1" % (run.sym("ustub_48") + V)])
        while time.time() - t < 40 and os.path.getsize("serial.out") < want and os.path.getsize("turns.log") < 3 * 10 ** 8: time.sleep(0.02)
        q.cmd("stop"); roots = struct.unpack("<16Q", q.mem(run.FRAMES - 32 + 8 * 131076, 128)); q.close()
        who = {(w + 4095) * 4096: c for c, w in enumerate(roots) if w}
        entries = calls = k = most = gap = long = 0; got = False; since = {}          # since: who waits for an answer, with the entries and the calls of the porter when it knocked
        answers = knocks = odd = naps = near = 0                              # near: it asks for sleep although somebody waits, who has knocked after it has looked
        for b in re.split(r"(?m)^(?=Trace |\s*\d+: v=)", open("turns.log", errors="replace").read())[:-1]:
            m = re.match(r"\s*\d+: v=(\w+) e=\w+ i=(\d) cpl=(\d)", b)
            if not re.search(r"CR3=\w+ CR4=\w+", b): continue
            if b.startswith("Trace"):
                if not got: entries += 1
                got = True; continue                                          # QEMU sometimes begins the same block twice
            if not m or m[3] == "0": continue
            got = False; c = who.get(f("CR3", b))                             # (one that isn't there at the end any more is an attacker)
            if m[2] == "1" and int(m[1], 16) == 128:
                a, to = f("RAX", b), f("RDI", b)
                if c == 1:
                    calls += 1; k = 0; naps += a == 10; near += a == 10 and len(since) > 0
                    if a == 12:
                        answers += 1
                        if to in since: e0, c0 = since.pop(to); gap = max(gap, entries - e0); long = max(long, calls - c0)
                        else: odd += to in range(2, 2 + callers)          # an answer without a question
                elif a == 12 and to == 1 and c is not None: knocks += 1; since.setdefault(c, (entries, calls))
            elif c == 1: k += 1; most = max(most, k)
        for e0, c0 in since.values(): gap = max(gap, entries - e0); long = max(long, calls - c0)          # those that still wait at the end
        bound = 1040 * (most + 1) + 1; late = gap > bound or long > 65; few = os.path.getsize("serial.out") < want and not answers
        ok = who.get((roots[1] + 4095) * 4096) == 1 and not late and not odd and not few; bad += not ok; total += answers
        print("prompt, porter optimized:", o, "kernel optimized:", opt, "timer", div, callers, "callers, others:", *chosen, ";", knocks, "knocks,", answers, "answers,", entries, "entries; at most", most, "interrupts between two calls of the porter,", gap, "entries until an answer (%.3f of the bound)," % (gap / bound), long, "of 65 calls; it asked to sleep", naps, "times,", near, "of them when somebody waited:",
              "ok" if ok else "TOO LATE" if late else "NO ANSWERS" if few else "WRONG", flush=True)
    print(f"{4 * n} runs, {bad} wrong, {total} answers"); return bad
# as VISITOR, with a pause before each knock, each time another one, so that the desk sleeps now and then
LATER = VISITOR.replace("1: mov $1, %%edi", "1: add $0x5bd1e995, %%r14d\nmov %%r14, %%rcx\nand $0xffffff, %%ecx\n6: dec %%rcx\njg 6b\nmov $1, %%edi")
# ... and with a pause after it has been called in: sometimes it is given up
SLOW = VISITOR.replace("3: mov", "3: add $0x5bd1e995, %%r14d\nmov %%r14, %%rcx\nand $0x7fffff, %%ecx\n6: dec %%rcx\njg 6b\nmov")
SILENT = "1: mov $1, %edi\nmov $12, %eax\nint $128\njmp 1b"                 # knocks all the time, and never says anything
def called(n, change=None):
    """the desk calls in everybody in time.  In QEMU's log, as in `prompt`: from each knock of a caller at the desk until the desk has said that only he may use its window, has knocked back, and opens the window, `user` is entered at most 34800 (K + 1) times,
    and the desk calls the kernel at most 2175 times, if devices interrupt it at most K times between two calls: `Summons` in asm/KernelCalls.lean.  A knock that comes after the desk has asked who has knocked counts from then on for the next time.
    And who is called in has time (`HasTime`): the desk closes the window only when a message has come, whose sender's letter it writes next, or the caller has had 64 turns"""
    bad = total = gone = 0; f = lambda x, l: int(re.search(r"\b" + x + r" *=(\w+)", l)[1], 16)
    for i in range(4 * n):
        o, opt, div, rng, callers, chosen, noisy = office(i, change, (VISITOR, LATER, VISITOR, SLOW)[(i + i // 4) % 4], SILENT if (i + i // 4) % 4 == 2 else None)          # all four with all flags
        t = time.time(); q = run.Q(["-d", "int,exec,cpu,nochain", "-D", "turns.log", "-dfilter", "0x%x+1" % (run.sym("ustub_48") + V)])
        while time.time() - t < 40 and os.path.getsize("serial.out") < 1000 and os.path.getsize("turns.log") < 3 * 10 ** 8: time.sleep(0.02)
        q.cmd("stop"); roots = struct.unpack("<16Q", q.mem(run.FRAMES - 32 + 8 * 131076, 128)); q.close()
        who = {(w + 4095) * 4096: c for c, w in enumerate(roots) if w}; mine = range(2, 2 + callers)
        entries = calls = k = most = gap = long = 0; got = False; told = {}; new = {}          # who waits, with the entries and the calls of the desk when it knocked: those of whom the desk has been told, and the others
        named = back = win = check = None; opened = knocks = odd = naps = near = given = early = deaf = 0; fewest = 10 ** 9          # win: for whom the window is open, his turns since, and whether he has sent something
        for b in re.split(r"(?m)^(?=Trace |\s*\d+: v=)", open("turns.log", errors="replace").read())[:-1]:
            m = re.match(r"\s*\d+: v=(\w+) e=\w+ i=(\d) cpl=(\d)", b)
            if not re.search(r"CR3=\w+ CR4=\w+", b): continue
            if b.startswith("Trace"):
                if not got: entries += 1
                got = True; continue
            if not m or m[3] == "0": continue
            got = False; c = who.get(f("CR3", b)); call = m[2] == "1" and int(m[1], 16) == 128
            if win and c == win[0]: win[1] += 1; win[2] |= call and f("RAX", b) == 3 and f("RDI", b) == 1
            if call:
                a, to = f("RAX", b), f("RDI", b)
                if c == 1:
                    calls += 1; k = 0; naps += a == 10; near += a == 10 and bool(told or new)
                    if a == 7 and check is not None: deaf += (to & 255) != 97 + check; check = None          # he has sent something in time, and wasn't heard
                    if a == 2 and f("RSI", b) == 0 and win:
                        if win[0] in mine and win[2]: check = win[0]
                        if win[0] in mine and not win[2]: given += 1; fewest = min(fewest, win[1]); early += win[1] < 64
                        win = None
                    if a == 13:
                        for x, e in new.items(): told.setdefault(x, e)
                        new = {}
                    if a == 14: named, back = to, None
                    if a == 12: back = to
                    if a == 2 and f("RSI", b) == 1:
                        odd += named is None or back != named             # the window is open, and not for somebody who has been called in
                        if named in told: e0, c0 = told.pop(named); gap = max(gap, entries - e0); long = max(long, calls - c0); opened += 1
                        else: odd += named in mine                        # called in, and hasn't knocked
                        win = [named, 0, False]
                elif a == 12 and to == 1 and c in mine: knocks += 1; new.setdefault(c, (entries, calls))
            elif c == 1: k += 1; most = max(most, k)
        for e0, c0 in [*told.values(), *new.values()]: gap = max(gap, entries - e0); long = max(long, calls - c0)          # those that still wait at the end
        ls = globals()["entries"](open("serial.out", "rb").read()); words = sum(len([1 for d, _ in l if d in mine]) for l in ls or [])
        bound = 34800 * (most + 1) + 1; late = gap > bound or long > 2175; few = not opened; odd += early + deaf; gone += given
        ok = who.get((roots[1] + 4095) * 4096) == 1 and ls is not None and not late and not odd and not few; bad += not ok; total += opened
        print("called, desk optimized:", o, "kernel optimized:", opt, "timer", div, callers, "callers, others:", *chosen, ";", knocks, "knocks,", opened, "times the window was open for a caller,", words, "words of them,", entries, "entries; at most", most, "interrupts between two calls of the desk,", gap, "entries until the window is open (%.3f of the bound)," % (gap / bound), long, "of 2175 calls; it asked to sleep", naps, "times,", near, "of them when somebody waited;", given, "callers given up", f"after {fewest} turns or more" if given else "", early, "too early,", deaf, "not heard:",
              "ok" if ok else "TOO LATE" if late else "NOBODY" if few else "WRONG", flush=True)
    print(f"{4 * n} runs, {bad} wrong, {total} times called in, {gone} given up"); return bad
def served(n, change=None):
    """the lock server and its clients get on.  In QEMU's log: each entry of `user`, each interrupt and call of a program, with its CR3, and the answer to each message"""
    bad = total = 0; f = lambda x, l: int(re.search(r"\b" + x + r" *=(\w+)", l)[1], 16); sent = 0x400000 + 3745
    for i in range(8 * n):
        optimized = [("false", "true")[i >> k & 1] for k in range(3)]; opt = ("false", "true")[(i >> 1 ^ i >> 3) & 1]
        rng = random.Random(8000 + i); div = [40, 2000, 100, 11932, 15, 60][i % 6]
        ps = [bytearray(open(f"locks_{k}_{o}.bin", "rb").read()) for k, o in enumerate(optimized)]
        if change: change(ps)
        build(b"".join(bytes(p) + rng.randbytes(4096 - len(p)) for p in ps) + rng.randbytes(65536 - 3 * 4096), div, opt)
        want = 21 * 120; t = time.time()
        q = run.Q(["-d", "int,exec,cpu,nochain", "-D", "turns.log", "-dfilter", "0x%x+1,0x%x+1" % (run.sym("ustub_48") + V, sent)])
        while time.time() - t < 60 and os.path.getsize("serial.out") < want: time.sleep(0.02)
        q.close(); out = open("serial.out", "rb").read()
        ev = []; recv = {}                                                    # entries of `user` and calls: what, who, and the character or the answer
        k = {}; most = 0
        for b in re.split(r"(?m)^(?=Trace |\s*\d+: v=)", open("turns.log", errors="replace").read()):
            m = re.match(r"\s*\d+: v=(\w+) e=\w+ i=(\d) cpl=(\d) IP=\w+:(\w+)", b)
            if not re.search(r"CR3=\w+ CR4=\w+", b): continue
            who = f("CR3", b)
            if m:
                v, soft, cpl = int(m[1], 16), m[2] == "1", m[3]
                if cpl == "0": continue
                if soft:
                    a = f("RAX", b); assert v == 128 and a in (0, 1, 2, 3, 6, 7, 10), (v, a)
                    k[who] = 0; recv[who] = recv.get(who, 0) + (a == 2); ev.append(({0: "start", 1: "page", 2: "recv", 3: "send", 6: "exit", 7: "put", 10: "sleep"}[a], who, f("RDI", b)))
                else: k[who] = k.get(who, 0) + 1; most = max(most, k[who]); ev.append(("device", who, 0))
            elif b.startswith("Trace"):
                if "%016x" % sent in b.split("\n")[0]: ev.append(("answer", who, f("RAX", b)))
                elif not ev or ev[-1][0] != "user": ev.append(("user", None, 0))         # QEMU sometimes begins the same block twice
        first = next(e[1] for e in ev if e[0] == "start"); server = max((c for c in recv if c != first), key=lambda c: recv[c])
        ok_ = {}; sent_ = {}                                                  # which messages have arrived: the sender sees the answer later, perhaps after others have sent theirs
        for j, (what, who, x) in enumerate(ev):
            if what == "send": sent_[who] = j
            elif what == "answer" and who in sent_: ok_[sent_.pop(who)] = x == 0      # (QEMU may show the place twice)
        entries = lines_ = wrong = 0; last = 0; gap = long = between = vain = hopeless = tries = 0; open_ = []; st = {}; asked = {}     # open_: who has asked, in order, with the entries and lines then; st: what each client does next
        for j, (what, who, x) in enumerate(ev):
            if what == "user": entries += 1
            if who in (None, first, server): continue
            s = st.setdefault(who, ["ask", 0])
            if what == "send" and s[0] == "ask": tries += 1; asked.setdefault(who, lines_)
            if what == "exit": del st[who]; asked.pop(who, None)
            elif what == "send" and ok_.get(j):
                if s[0] == "ask": open_.append((who, entries, lines_)); s[0] = "write"; s[1] = 0; hopeless = max(hopeless, lines_ - asked.pop(who, lines_))
                elif s[0] == "free": s[0] = "ask"
                else: wrong += 1
            elif what == "send": vain += s[0] == "ask" and j in ok_
            elif what == "put":
                if not open_ or open_[0][0] != who: wrong += 1; break             # it isn't its turn
                if s[1] == 0: between = max(between, lines_ - open_[0][2])
                s[1] += 1
                if x & 255 == 10:
                    lines_ += 1; gap = max(gap, entries - last); last = entries; _, e0, _ = open_.pop(0); long = max(long, entries - e0); s[0] = "free"; wrong += s[1] != 21
        gap = max(gap, entries - last); long = max([long] + [entries - e0 for _, e0, _ in open_])        # those that still wait at the end
        b1 = 91 * 16 * (most + 1); b2 = 14 * b1; stuck = len(out) < want
        ok = not wrong and not stuck and gap <= b1 and long <= b2 and between <= 13; bad += not ok; total += lines_
        print("served, programs optimized:", *optimized, "kernel optimized:", opt, "timer", div, lines_, "lines,", entries, "entries; at most", most, "interrupts between two calls,", gap, "entries for a line (%.3f of the bound)," % (gap / b1), long, "from the question to the end of the line (%.3f)," % (long / b2), between, "lines in between;",
              tries, "questions,", vain, "in vain, and at most", hopeless, "lines of others until one was heard", "ok" if ok else "STUCK" if stuck and not wrong else f"WRONG: {wrong}", flush=True)
    print(f"{8 * n} runs, {bad} wrong, {total} lines"); return bad
R = "rax rbx rcx rdx rsi rdi rbp rsp r8 r9 r10 r11 r12 r13 r14 r15".split()
R32 = "eax ebx ecx edx esi edi ebp esp r8d r9d r10d r11d r12d r13d r14d r15d".split()
R16 = "ax bx cx dx si di bp sp r8w r9w r10w r11w r12w r13w r14w r15w".split()
R8 = "al bl cl dl sil dil bpl spl r8b r9b r10b r11b r12b r13b r14b r15b".split()
D = 0x600000
def program(rng, n):
    """rbx is the address of the page, rsp the stack; all others are used for anything"""
    free = [i for i in range(16) if i not in (1, 7)]; reg = lambda: rng.choice(free); s = ""
    call = lambda nr, a, b=0: f"mov ${nr}, %eax; movabs ${a}, %rdi; movabs ${b}, %rsi; int $128\n"
    s += call(1, D + rng.randrange(4096), 1) + call(1, 0x7ff000, 1) + f"mov $0x800000, %esp; mov ${D}, %ebx\n" + call(1, D, 1) + call(1, 1 << 47, 1) + call(1, 0x700000, 0)
    s += "".join(f"movabs ${rng.getrandbits(64)}, %{R[i]}\n" for i in free)
    mem = lambda i: f"{rng.randrange(0, 2000)}(%rbx)" if i is None else f"{rng.randrange(0, 100)}(%rbx,%{R[i]},{rng.choice([1, 2, 4, 8])})"
    for k in range(n):
        a, b, x = reg(), reg(), rng.random(); w = rng.choice("lq"); N = R if w == "q" else R32; im = rng.choice([rng.randrange(-128, 128), rng.randrange(-2**31, 2**31)])
        op = rng.choice(["add", "sub", "and", "or", "xor", "cmp", "test"])
        if x < .2: s += f"{op}{w} %{N[a]}, %{N[b]}\n"
        elif x < .3: s += f"{op}{w} ${im}, %{N[b]}\n"
        elif x < .35: s += f"imul{w} %{N[a]}, %{N[b]}\n"
        elif x < .4: s += f"{rng.choice(['shl', 'shr', 'sar', 'ror'])}{w} ${rng.randrange(1, 32)}, %{N[b]}\n"
        elif x < .43: s += f"{rng.choice(['neg', 'not'])}{w} %{N[b]}\n"
        elif x < .46: s += f"mov{w} %{N[a]}, %{N[b]}\n"
        elif x < .48: s += f"lea{w} {mem(a)}, %{N[b]}\n"
        elif x < .58:           # a store and a load, perhaps with an index, perhaps across a word
            i = rng.choice([None, reg()])
            if i is not None: s += f"and $127, %{R32[i]}\n"
            m = mem(i); z = rng.randrange(4); s += f"mov{'bwlq'[z]} %{[R8, R16, R32, R][z][a]}, {m}\n"
            if i == b: s += "nop\n"
            else: s += rng.choice([f"movq {m}, %{R[b]}\n", f"movl {m}, %{R32[b]}\n", f"movzbl {m}, %{R32[b]}\n", f"movswl {m}, %{R32[b]}\n", f"movsbl {m}, %{R32[b]}\n", f"movzwl {m}, %{R32[b]}\n"])
        elif x < .62: s += f"cmpq %{R[a]}, %{R[b]}; {rng.choice(['jb', 'jae', 'je', 'jne', 'jbe', 'ja', 'jl', 'jge', 'jle', 'jg'])} 1f; notq %{R[a]}\n1:\n"
        elif x < .66: s += f"testl %{R32[a]}, %{R32[b]}; set{rng.choice(['e', 'ne', 'l', 'ge', 'g'])} %{R8[reg()]}\n"
        elif x < .69: s += f"cmpl %{R32[a]}, %{R32[b]}; cmov{rng.choice(['b', 'ae', 'e', 'ne', 'l', 'g'])}q %{R[a]}, %{R[b]}\n"
        elif x < .74: s += f"pushq %{R[a]}; popq %{R[b]}\n"
        elif x < .78: s += f"call f{rng.randrange(2)}\n"
        elif x < .81: s += f"movslq %{R32[a]}, %{R[b]}; movzbl %{R8[a]}, %{R32[b]}\n"
        elif x < .84: s += f"xorl %edx, %edx; orl $1, %{R32[rng.choice([4, 5, 9])]}; movl %esi, %r8d; orl $1, %r8d; divl %r8d\n"
        elif x < .9: s += f"mov $7, %eax; movabs ${rng.getrandbits(64)}, %rdi; int $128\n"
        elif x < .96: s += "mov $8, %eax; int $128\n"
        elif x < .98: s += "mov $10, %eax; int $128\n"
        else: s += call(1, rng.choice([D, 0x700000 + rng.randrange(8) * 4096, rng.getrandbits(64)]), rng.randrange(2))
    s += "2: jmp 2b\nf0: pushq %r12; addq %r13, %r12; movq %r12, 3000(%rbx); popq %r12; ret\nf1: subq $24, %rsp; movq %rax, 8(%rsp); xorl %eax, %eax; movq 8(%rsp), %rcx; addq $24, %rsp; ret\n"
    return programs.assemble(s)
def trace(n, image_of=lambda rng, i: program(rng, 250), text=lambda rng: rng.randbytes(400)):
    bad = 0
    for i in range(n):
        rng = random.Random(i); opt = ["true", "false"][i % 2]
        image = image_of(rng, i); build(image, [40, 100, 60][i % 3], opt); open(f"image_{i}.bin", "wb").write(image.ljust(65536, b"\0"))
        open("serial.in", "wb").write(text(rng))
        if os.path.exists("g.sock"): os.remove("g.sock")
        q = run.Q(["-S", "-gdb", "unix:g.sock,server=on,wait=off"]); out = []
        try:
            g = Gdb()
            def go(a): g.cmd("Z1,%x,1" % a); g.cmd("c"); g.cmd("z1,%x,1" % a)
            go(0x400000); r = g.regs(); out.append("S " + " ".join(map(str, [r[16], r[17]] + r[:16]))); steps = 0
            while steps < 3000:
                u = r; irq = rng.random() < 0.05
                sys_ = g.cmd("m%x,2" % u[16]) == "cd80"
                g.step(irq); r = g.regs()
                if r[16] >= V:           # the kernel runs: a system call, or an interrupt
                    back = g.mem(r[7], 1)[0]; mine = sys_ and back == u[16] + 2
                    assert mine or back == u[16], hex(back)
                    go(back); r = g.regs(); assert r[16] == back
                    out.append(("S " if mine else "T ") + " ".join(map(str, [r[16], r[17]] + r[:16]))); steps += mine; continue
                steps += 1; out.append("S " + " ".join(map(str, [r[16], r[17]] + r[:16])))
                if r[16] == u[16]: break
        except (EOFError, socket.timeout) as e: print("lost QEMU:", repr(e)); bad += 1
        finally: q.close()
        open(f"solo_trace_{i}.txt", "w").write("\n".join(out) + "\n")
        p = subprocess.run(["lake", "env", "lean", "--run", "testing/SoloTrace.lean", f"testing/boot/image_{i}.bin"], cwd="../..", stdin=open(f"solo_trace_{i}.txt"), capture_output=True, text=True)
        bad += p.returncode != 0; print("trace", i, opt, p.stdout.strip(), p.stderr.strip()[-300:], flush=True)
    print(f"{n} programs, {bad} wrong"); return bad
def turns(n):
    """how often `user` is entered until the program waits for input again, with everything answered.  QEMU's own log is used, since a debugger that stops it disturbs the timer"""
    bad = 0; code = known("bytes", "Parrot.lean", SRC); f = lambda x, l: int(re.search(r"\b" + x + r" *=(\w+)", l)[1], 16)
    for i in range(4 * n):
        rng = random.Random(i); echo = i % 2 == 0; opt = ["true", "false"][i // 2 % 2]; prog = ["true", "false"][i // 4 % 2]; div = [40, 2000, 100, 11932, 15, 60][(i // 4 + i) % 6]
        image = code + rng.randbytes(65536 - 34) if echo else (lambda b: b + rng.randbytes(65536 - len(b)))(open(f"tty_{prog}.bin", "rb").read())
        got = 0x400000 + (7 if echo else 38); want = (lambda x: x) if echo else (lambda x: cook(x)[-1])
        build(image, div, opt); text = rng.randbytes(400) if echo else lines(rng, 600)[:600]; open("serial.in", "wb").write(text)
        q = run.Q(["-d", "int,exec,cpu,nochain", "-D", "turns.log", "-dfilter", "0x%x+1,0x%x+1" % (run.sym("ustub_48") + V, got)]); t = time.time()
        while time.time() - t < 30 and os.path.getsize("serial.out") < len(want(text)): time.sleep(0.05)
        time.sleep(0.2); q.close()
        ev = []; come = gone = b""; at = pend = None       # events: what, and what has come in and gone out until then
        for b in re.split(r"(?m)^(?=Trace |\s*\d+: v=)", open("turns.log", errors="replace").read()):
            m = re.match(r"\s*\d+: v=(\w+) e=\w+ i=(\d) cpl=(\d) IP=\w+:(\w+)", b)
            if m:
                v, soft, cpl, ip = int(m[1], 16), m[2] == "1", m[3], int(m[4], 16)
                if cpl == "0": ev.append(("H", come, gone)); continue       # only while it halts can the kernel be interrupted
                if pend and ip == at: come += bytes([f("RDI", b)]) if f("RDI", b) < 256 else b""; pend = False      # interrupted before it has looked at the answer
                if soft:
                    a = f("RAX", b); assert v == 128 and a in (1, 7, 8, 10), (v, a)
                    ev.append(("A" if a == 8 else "C", come, gone)); pend = a == 8; gone += bytes([f("RDI", b) & 255]) if a == 7 else b""
                else: ev.append(("I" if ip != at else "N", come, gone))      # N: before the program has executed an instruction
                at = ip + 2 * soft                                            # where it goes on
            elif b.startswith("Trace"):
                if "%016x" % got in b.split("\n")[0]:
                    if pend: come += bytes([f("RDI", b)]) if f("RDI", b) < 256 else b""; pend = False
                else: ev.append(("U", come, gone))
        k = most = d = row = wrong = checked = longest = 0
        for e in ev:                                                          # interrupts between two calls, and in a row, without an instruction of the program in between
            if e[0] in "IN": k += 1; most = max(most, k); d = d + 1 if e[0] == "N" else 1; row = max(row, d)
            elif e[0] in "AC": k = d = 0
        for j, e in enumerate(ev):
            m = c = 0
            while j + m < len(ev) and ev[j + m][0] not in "AH": c += ev[j + m][0] == "U"; m += 1
            if j + m >= len(ev): break
            if m == 0: wrong += e[2] != want(e[1])
            elif echo: checked += 1; longest = max(longest, c); wrong += c > 6 * row + 7
            elif e[0] in "INC": checked += 1; longest = max(longest, c); wrong += c > most + (len(want(e[1])) - len(e[2]) + 2) * (most + 1)      # the program runs
        kinds = {k: sum(e[0] == k for e in ev) for k in "UINACH"}; bad += wrong > 0 or not checked or come != text
        print("turns", "parrot" if echo else "tty " + prog, "kernel optimized:", opt, "timer", div, kinds, len(come), "characters; at most", most, "interrupts between two calls,", row, "in a row;", checked, "moments, at most", longest, "entries until it waits again", "ok" if not wrong and come == text else f"WRONG: {wrong}", flush=True)
    print(f"{4 * n} runs, {bad} wrong"); return bad
def heard(n):
    """what is typed is fetched: the kernel's looks at the port, in QEMU's log.  Half of the runs have the whole text in a file, so that the next character comes as soon as there is room; in the others somebody types, with pauses"""
    bad = total = 0; code = known("bytes", "Parrot.lean", SRC); f = lambda x, l: int(re.search(r"\b" + x + r" *=(\w+)", l)[1], 16)
    for i in range(4 * n):
        rng = random.Random(1000 + i); echo = i % 2 == 0; opt = ["true", "false"][i // 2 % 2]; prog = ["true", "false"][i // 4 % 2]; div = [40, 2000, 100, 11932, 15, 60][(i // 4 + i) % 6]; slow = i // 2 % 4 in (1, 2)
        image = code + rng.randbytes(65536 - 34) if echo else (lambda b: b + rng.randbytes(65536 - len(b)))(open(f"tty_{prog}.bin", "rb").read())
        got = 0x400000 + (7 if echo else 38); want = (lambda x: x) if echo else (lambda x: cook(x)[-1])
        build(image, div, opt); m = 60 if slow else 400; text = rng.randbytes(m) if echo else lines(rng, m)[:m - 1] + b"\n"; open("serial.in", "wb").write(text)
        extra = ["-d", "int,exec,cpu,nochain", "-D", "turns.log", "-dfilter", "0x%x+1,0x%x+1" % (run.sym("ustub_48") + V, got), "-trace", "serial_read"]
        if slow:
            q = Q(extra); q.line.settimeout(0.02); t = time.time()
            for k in range(len(text)):
                q.line.send(text[k:k + 1]); time.sleep(rng.choice([0, 0, 0.001, 0.01, 0.03]))
            while time.time() - t < 30 and len(q.out) < len(want(text)):
                try: q.out += q.line.recv(65536)
                except (TimeoutError, socket.timeout): pass
            time.sleep(0.2); out = q.out; q.line.close(); q.close()
        else:
            q = run.Q(extra); t = time.time()
            while time.time() - t < 30 and os.path.getsize("serial.out") < len(want(text)): time.sleep(0.05)
            time.sleep(0.2); q.close(); out = open("serial.out", "rb").read()
        come = b""; at = pend = None; there = False; ask = None; k = d = row = most = looks = asks = given = lost = over = wrong = 0; ent = since = longest = wait = 0; seen = False
        for b in re.split(r"(?m)^(?=Trace |\s*\d+: v=|\S*serial_read )", open("turns.log", errors="replace").read()):
            m = re.match(r"\s*\d+: v=(\w+) e=\w+ i=(\d) cpl=(\d) IP=\w+:(\w+)", b); s = re.match(r"\S*serial_read .*?addr (0x\w+) val (0x\w+)", b)
            answered = lambda x: (x < 256) == bool(ask) and (x > 255 or x == come[-1])
            if m:
                v, soft, cpl, ip = int(m[1], 16), m[2] == "1", m[3], int(m[4], 16)
                if cpl == "0": continue
                seen = True
                if pend and ip == at: wrong += not answered(f("RDI", b)); wait = max(wait, ent); pend = False
                if soft:
                    k = d = 0; pend = f("RAX", b) == 8; ask = None; ent = 0; asks += pend
                else: k += 1; most = max(most, k); d = d + 1 if ip == at else 1; row = max(row, d)
                at = ip + 2 * soft
            elif s:
                a, x = int(s[1], 16), int(s[2], 16)
                if a == 5:                                                    # a look: bit 0, a character is there; bit 1, one has come in over another one
                    looks += 1; lost += there and not x & 1; over += x >> 1 & 1; there = bool(x & 1)
                    if pend and ask is None: ask = x & 1; given += ask        # `getc` looks once
                elif a == 0 and seen: wrong += not there; come += bytes([x]); there = False; longest = max(longest, since); since = 0
            elif b.startswith("Trace"):
                if "%016x" % got in b.split("\n")[0]:
                    if pend: wrong += not answered(f("RDI", b)); wait = max(wait, ent); pend = False
                elif seen: ent += 1; since += 1
        c = cook(text); bound = 13 * row + 14 if echo else 2 * most + (max([len(b) - len(a) for a, b in zip(c, c[2:])] + [0]) + 5) * (most + 1)
        ok = not (wrong or lost or over) and come == text and out == want(text) and given == len(text) and wait <= row + 1 and longest <= bound; bad += not ok; total += len(come)
        print("heard", "parrot" if echo else "tty " + prog, "kernel optimized:", opt, "timer", div, "typed with pauses" if slow else "from a file", len(come), "of", len(text), "characters;", looks, "looks,", asks, "questions,", given, "with a character there; at most", wait, "entries until the answer, for", row + 1, "and", longest, "between two characters, for", bound,
              "ok" if ok else f"WRONG: {wrong} answers, {lost} lost, {over} typed over, {len(out)} of {len(want(text))} came back", flush=True)
    print(f"{4 * n} runs, {bad} wrong, {total} characters"); return bad
PARENT = """mov $0x400000, %%edi
mov $0x401000, %%esi
mov $0, %%eax
int $128
mov $%d, %%ebp
more: mov $0x402000, %%esi
mov $0, %%eax
int $128
dec %%rbp
jne more
mov $%d, %%ebp
test %%rbp, %%rbp
je done
hogs: mov $0x403000, %%esi
mov $0, %%eax
int $128
dec %%rbp
jne hogs
done: mov $%d, %%eax
int $128
self: jmp self
"""
# services 0 to 5 and 9 to 15 with random arguments: most are refused, but it takes all the memory and all the numbers of processes that it can get, sends messages to everybody, and sleeps now and then.  Not 6, so that no number is used again, and not 7 and 8, so that all characters are for the program that is looked at
HOG = """mov $0x9e3779b9, %ebx
next: imul $1103515245, %rbx, %rbx
add $12345, %rbx
mov %rbx, %rax
shr $20, %rax
and $15, %eax
lea -6(%rax), %rcx
cmp $3, %rcx
jb next
mov %rbx, %rdi
shr $24, %rdi
and $15, %edi
cmp $3, %rax
je call
shl $12, %rdi
add $0x400000, %rdi
call: mov %rbx, %rsi
shr $28, %rsi
and $15, %esi
shl $12, %rsi
add $0x400000, %rsi
mov %rbx, %rdx
shr $32, %rdx
and $3, %edx
int $128
jmp next
"""
def crowd(n):
    """no program can keep another one from getting on.  In QEMU's log: each entry of `user`, and each interrupt, call and exception of a program, with its CR3"""
    bad = total = 0; code = known("bytes", "Parrot.lean", SRC); f = lambda x, l: int(re.search(r"\b" + x + r" *=(\w+)", l)[1], 16)
    page = lambda src: programs.assemble(src + "\n").ljust(4096, b"\0")
    for i in range(4 * n):
        rng = random.Random(2000 + i); echo = i % 2 == 0; opt = ["true", "false"][i // 2 % 2]; prog = ["true", "false"][i // 4 % 2]; div = [40, 2000, 100, 15, 60][(i // 4 + i) % 5]
        spin, hogs, end = [(14, 0, 6), (1, 13, 6), (7, 7, 99), (1, 1, 99), (5, 1, 10)][i // 2 % 5]
        prog_ = code.ljust(4096, b"\0") if echo else open(f"tty_{prog}.bin", "rb").read().ljust(4096, b"\0")
        image = page(PARENT % (spin, hogs, end)) + prog_ + page("self: jmp self") + page(HOG)
        got = 0x400000 + (7 if echo else 38); want = (lambda x: x) if echo else (lambda x: cook(x)[-1])
        slow = i % 4 in (1, 2); build(image, div, opt); m = 40 if slow else 60 if div == 2000 else 200; text = rng.randbytes(m) if echo else lines(rng, m)[:m - 1] + b"\n"; open("serial.in", "wb").write(text)
        extra = ["-d", "int,exec,cpu,nochain", "-D", "turns.log", "-dfilter", "0x%x+1,0x%x+1" % (run.sym("ustub_48") + V, got)]; t = time.time()
        if slow:                                                              # typed with pauses, so that the program sleeps and is woken
            q = Q(extra); q.line.settimeout(0.02); out = b""
            for k in range(len(text)):
                q.line.send(text[k:k + 1]); time.sleep(rng.choice([0.005, 0.02, 0.05]))
            while time.time() - t < 60 and len(out) < len(want(text)):
                try: out += q.line.recv(65536)
                except (TimeoutError, socket.timeout): pass
            time.sleep(0.2); q.line.close(); q.close()
        else:
            q = run.Q(extra)
            while time.time() - t < 60 and os.path.getsize("serial.out") < len(want(text)): time.sleep(0.05)
            time.sleep(0.2); q.close(); out = open("serial.out", "rb").read()
        blocks = [(re.match(r"\s*\d+: v=(\w+) e=\w+ i=(\d) cpl=(\d) IP=\w+:(\w+)", b), b) for b in re.split(r"(?m)^(?=Trace |\s*\d+: v=)", open("turns.log", errors="replace").read()) if re.search(r"CR3=\w+ CR4=\w+", b)]
        me = next(f("CR3", b) for m, b in blocks if m and m[1] == "80" and m[2] == "1" and f("RAX", b) == 8); who = set()
        ev = []; come = gone = b""; at = pend = None        # events: what, who, and what has come in for the program and what it has written until then
        for m, b in blocks:
            if m:
                v, soft, cpl, ip = int(m[1], 16), m[2] == "1", m[3], int(m[4], 16)
                if cpl == "0": ev.append(("H", None, come, gone)); continue
                c = f("CR3", b); who.add(c); kind = "P" if v == 36 and not soft else "I"
                if c != me: ev.append((kind if not soft and v > 31 else "O", c, come, gone)); continue
                if pend and ip == at: come += bytes([f("RDI", b)]) if f("RDI", b) < 256 else b""; pend = False
                if soft:
                    a = f("RAX", b); assert v == 128 and a in (1, 7, 8, 10), (v, a)
                    ev.append(({8: "A", 10: "S"}.get(a, "C"), c, come, gone)); pend = a == 8; gone += bytes([f("RDI", b) & 255]) if a == 7 else b""
                else: ev.append(("N" if ip == at else kind, c, come, gone))      # N: before it has executed an instruction
                at = ip + 2 * soft
            elif b.startswith("Trace"):
                if "%016x" % got in b.split("\n")[0]:
                    if f("CR3", b) == me and pend: come += bytes([f("RDI", b)]) if f("RDI", b) < 256 else b""; pend = False
                elif not ev or ev[-1][0] != "U": ev.append(("U", None, come, gone))      # QEMU sometimes begins the same block twice; between two entries there is always an interrupt or a call
        k = most = d = row = wrong = checked = longest = turns = gap = 0; typed_ = 0
        for e in ev:                                                          # interrupts between two calls, and in a row
            if e[1] != me: continue
            if e[0] in "INP": k += 1; most = max(most, k); d = d + 1 if e[0] == "N" else 1; row = max(row, d)
            else: k = d = 0
        due = None                                                            # entries since it has been interrupted, or has called, or since something was typed while it slept
        runs = [None] * len(ev); nxt = None                                   # what the program does next, if this entry leads to it
        for j in range(len(ev) - 1, -1, -1):
            if ev[j][0] == "U": runs[j] = nxt
            else: nxt = ev[j] if ev[j][1] == me else None
        why = []; open_ = []                                                  # moments at which it runs, not yet at its next question
        for j, e in enumerate(ev):
            if e[0] == "U":
                if due is not None: due += 1
                open_ = [(x, a + 1) for x, a in open_]
                if runs[j]:
                    if due is not None: gap = max(gap, due); wrong += due > 16; turns += 1; why += [(j, "gap", due)] * (due > 16)
                    due = None; open_.append((most * 16 + (len(want(runs[j][2])) - len(runs[j][3]) + 2) * (most + 1) * 16 if not echo else 6 * (row + 1) * 16, 0))
            elif e[0] == "H": wrong += due is not None                        # nobody halts while it waits
            elif e[1] == me:
                if e[0] in "AS":
                    wrong += e[3] != want(e[2]); why += [(j, "text")] * (e[3] != want(e[2]))
                    for x, a in open_: checked += 1; longest = max(longest, a); wrong += a > x; why += [(j, "bound", a, x)] * (a > x)
                    open_ = []
                due = None if e[0] == "S" else 0
            elif e[0] == "P" and due is None: due = 0; typed_ += 1            # it sleeps, and the port interrupts another program
        ok = not wrong and come == text and out == want(text) and checked > 0 and len(who) >= 3; bad += not ok; total += len(come)
        print("crowd", "parrot" if echo else "tty " + prog, "kernel optimized:", opt, "timer", div, f"{spin} compute, {hogs} call;", "typed with pauses;" if slow else "from a file;", len(who), "programs seen;", len(come), "characters;", turns, "turns, at most", gap, "entries until the next one;", typed_, "times woken; at most", most, "interrupts between two calls,", row, "in a row;", checked, "moments, at most", longest, "entries until it asks",
              "ok" if ok else f"WRONG: {wrong} {why[:4]}, {len(out)} of {len(want(text))} came back", flush=True)
    print(f"{4 * n} runs, {bad} wrong, {total} characters"); return bad
up = lambda b: bytes(c - 32 if 97 <= c <= 122 else c for c in b)
def logged(i, seed, trace=()):
    """run number `i` of the two programs of `pipe`, with each entry of `user`, each interrupt and each call in turns.log; `trace`: what else of QEMU is to be there.  Every second time, more or less, somebody types with pauses"""
    first, second, opt = [("false", "true")[i >> k & 1] for k in range(3)]; slow = i // 8 % 2 == 1 or i % 3 == 1
    rng = random.Random(seed + i); div = [40, 2000, 100, 11932, 15, 60][i % 6]; a, b = open(f"pipe_first_{first}.bin", "rb").read(), open(f"pipe_second_{second}.bin", "rb").read()
    build(a + rng.randbytes(4096 - len(a)) + b + rng.randbytes(65536 - 4096 - len(b)), div, opt)
    m = 60 if slow else 400; text = lines(rng, m)[:m - 1] + b"\n"; want = lambda x: up(cook(x)[-1]); open("serial.in", "wb").write(text); got = 0x400000 + 38
    extra = ["-d", "int,exec,cpu,nochain", "-D", "turns.log", "-dfilter", "0x%x+1,0x%x+1" % (run.sym("ustub_48") + V, got), *trace]; t = time.time()
    if slow:                                                              # typed with pauses, so that both programs sleep now and then
        q = Q(extra); q.line.settimeout(0.02); out = b""
        for k in range(len(text)):
            q.line.send(text[k:k + 1]); time.sleep(rng.choice([0, 0.001, 0.01, 0.03]))
        while time.time() - t < 60 and len(out) < len(want(text)):
            try: out += q.line.recv(65536)
            except (TimeoutError, socket.timeout): pass
        time.sleep(0.2); q.line.close(); q.close()
    else:
        q = run.Q(extra)
        while time.time() - t < 60 and os.path.getsize("serial.out") < len(want(text)): time.sleep(0.05)
        time.sleep(0.2); q.close(); out = open("serial.out", "rb").read()
    return first, second, opt, div, slow, text, want, got, out
def flow(n):
    """two programs that wait for each other get on.  In QEMU's log: each entry of `user`, and each interrupt and call of a program, with its CR3; the first program is the one that asks for characters"""
    bad = total = 0; f = lambda x, l: int(re.search(r"\b" + x + r" *=(\w+)", l)[1], 16)
    for i in range(8 * n):
        first, second, opt, div, slow, text, want, got, out = logged(i, 3000)
        come = gone = b""; ev = []; at = pend = None; k = {}; most = late = sends = naps = 0       # events: entries of `user`, and what has come in and gone out until then
        for b in re.split(r"(?m)^(?=Trace |\s*\d+: v=)", open("turns.log", errors="replace").read()):
            m = re.match(r"\s*\d+: v=(\w+) e=\w+ i=(\d) cpl=(\d) IP=\w+:(\w+)", b)
            if not re.search(r"CR3=\w+ CR4=\w+", b): continue
            if m:
                v, soft, cpl, ip, who = int(m[1], 16), m[2] == "1", m[3], int(m[4], 16), f("CR3", b)
                if cpl == "0": continue
                if pend == who and ip == at: come += bytes([f("RDI", b)]) if f("RDI", b) < 256 else b""; pend = None     # interrupted before it has looked at the answer
                if soft:
                    a = f("RAX", b); assert v == 128 and a in (0, 1, 2, 3, 7, 8, 10), (v, a)
                    k[who] = 0; sends += a == 3; naps += a == 10; gone += bytes([f("RDI", b) & 255]) if a == 7 else b""
                    if a == 8: pend = who; at = ip + 2
                else: k[who] = k.get(who, 0) + 1; most = max(most, k[who])
                ev.append((0, come, gone))
            elif b.startswith("Trace"):
                if "%016x" % got in b.split("\n")[0]:
                    if f("CR3", b) == pend: come += bytes([f("RDI", b)]) if f("RDI", b) < 256 else b""; pend = None; ev.append((0, come, gone))
                elif not ev or not ev[-1][0]: ev.append((1, come, gone))      # QEMU sometimes begins the same block twice; between two entries there is always an interrupt or a call
        entries = [0]; wrong = checked = longest = 0; tight = 0.0; done = {}; j2 = 0
        for e in ev: entries.append(entries[-1] + e[0])
        for j, e in enumerate(ev):                                            # from each moment until all is out
            w = done.setdefault(len(e[1]), want(e[1])); left = len(w) - len(e[2]); wrong += not w.startswith(e[2]); j2 = max(j2, j)
            while j2 < len(ev) and len(ev[j2][2]) < len(w): j2 += 1
            if j2 == len(ev): wrong += 1; break
            bound = (4 * left + 6) * 16 * (most + 1); d = entries[j2] - entries[j]; checked += 1; longest = max(longest, d); tight = max(tight, d / bound); wrong += d > bound
        ok = not wrong and come == text and out == want(text) and checked > 0; bad += not ok; total += len(come)
        print("flow, programs optimized:", first, second, "kernel optimized:", opt, "timer", div, "typed with pauses;" if slow else "from a file;", len(come), "of", len(text), "characters;", sends, "messages tried,", naps, "times asked to sleep,", entries[-1], "entries; at most", most, "interrupts between two calls;", checked, "moments, at most", longest, "entries until all was out, %.3f of the bound" % tight,
              "ok" if ok else f"WRONG: {wrong}, {len(out)} of {len(want(text))} came back", flush=True)
    print(f"{8 * n} runs, {bad} wrong, {total} characters"); return bad
def keys(n):
    """what is typed comes out of the pipe.  In QEMU's log, besides what `flow` looks at: each time that the line of the serial port's interrupt goes up, which it does when a character has come in, and each time that the kernel takes a character"""
    bad = total = 0; f = lambda x, l: int(re.search(r"\b" + x + r" *=(\w+)", l)[1], 16)
    for i in range(8 * n):
        first, second, opt, div, slow, text, want, got, out = logged(i, 5000, ("-trace", "serial_read", "-trace", "pic_set_irq"))
        gone = b""; ev = []; k = {}; most = come = wrong = told = woken = again = tell = naps = entries = 0; level = there = seen = False; wait = None; asleep = set()
        for b in re.split(r"(?m)^(?=Trace |\s*\d+: v=|\S*serial_read |\S*pic_set_irq )", open("turns.log", errors="replace").read()):
            m = re.match(r"\s*\d+: v=(\w+) e=\w+ i=(\d) cpl=(\d) IP=\w+:(\w+)", b); s = re.match(r"\S*serial_read .*?addr (0x\w+) val (0x\w+)", b); p = re.match(r"\S*pic_set_irq .*?master (\d+) irq (\d+) level (\d+)", b)
            if p:
                if (p[1], p[2]) != ("1", "4"): continue
                up_ = p[3] != "0"
                if up_ and not level:
                    if there: again += 1                                      # `rest` lets the port tell of it once more
                    else: there = True; wait = 0
                level = up_
            elif s:
                if int(s[1], 16) or not seen: continue
                wrong += not there; come += 1; there = False; wait = None
            elif m and re.search(r"CR3=\w+ CR4=\w+", b):
                v, soft, cpl, who = int(m[1], 16), m[2] == "1", m[3], f("CR3", b)
                if cpl == "0": continue
                seen = True
                if soft:
                    a = f("RAX", b); k[who] = 0; gone += bytes([f("RDI", b) & 255]) if a == 7 else b""; naps += a == 10
                    asleep |= {who} if a == 10 else set()
                else:
                    k[who] = k.get(who, 0) + 1; most = max(most, k[who])
                    if v == 36:
                        told += 1; woken += bool(asleep - {who}); asleep = set()
                        if wait is not None: tell = max(tell, wait); wait = None
            elif b.startswith("Trace") and "%016x" % got not in b.split("\n")[0]:
                if ev and ev[-1][0]: continue                                 # QEMU sometimes begins the same block twice
                entries += 1; who = re.search(r"CR3=(\w+)", b); asleep.discard(who and int(who[1], 16)); wait = None if wait is None else wait + 1; ev.append((True, entries, come + there, gone)); continue
            else: continue
            ev.append((False, entries, come + there, gone))
        checked = longest = j2 = 0; tight = 0.0; done = {}
        for j, e in enumerate(ev):                                            # from each moment until all that has been typed by then is out
            w = done.setdefault(e[2], want(text[:e[2]])); o = len(w) - len(e[3]); j2 = max(j2, j)
            while j2 < len(ev) and len(ev[j2][3]) < len(w): j2 += 1
            if j2 == len(ev): wrong += 1; break
            bound = tell + 2 + (8 * max(o, 0) + 17) * 16 * (most + 1); d = ev[j2][1] - e[1]; checked += 1; longest = max(longest, d); tight = max(tight, d / bound); wrong += d > bound
        ok = not wrong and come == len(text) and out == want(text) and wait is None and checked > 0; bad += not ok; total += come
        print("keys, programs optimized:", first, second, "kernel optimized:", opt, "timer", div, "typed with pauses;" if slow else "from a file;", come, "of", len(text), "characters;", naps, "times asked to sleep;", told, "interrupts of the port,", woken, "while another program slept,", again, "times told again; told after at most", tell,
              "entries; at most", most, "interrupts between two calls;", checked, "moments, at most", longest, "entries until all was out, %.3f of the bound" % tight, "ok" if ok else f"WRONG: {wrong}, {len(out)} of {len(want(text))} came back" + ("" if wait is None else ", the last character wasn't told"), flush=True)
    print(f"{8 * n} runs, {bad} wrong, {total} characters"); return bad
# the first program in `strangers`: starts the second program of Relay.lean, then sends it some characters, a to z again and again, and before each one starts another stranger, from the pages 2 to 15 in turn; at the end it sleeps
FRIEND = """first: mov $0x500000, %%edi
mov $0x401000, %%esi
mov $0, %%eax
int $128
cmp $15, %%rax
ja first
mov %%rax, %%rbx
page: mov $1, %%eax
mov $0x600000, %%edi
mov $1, %%esi
int $128
test %%rax, %%rax
jne page
mov $%d, %%r12d
mov $0, %%r13d
mov $2, %%r14d
next: mov $0x500000, %%edi
mov %%r14, %%rsi
shl $12, %%rsi
add $0x400000, %%rsi
mov $0, %%eax
int $128
inc %%r14
cmp $16, %%r14
jne 1f
mov $2, %%r14d
1: lea 97(%%r13), %%rdi
mov $0x600000, %%esi
mov %%rdi, (%%rsi)
send: mov %%rbx, %%rdi
mov $1, %%edx
mov $3, %%eax
int $128
test %%rax, %%rax
jne send
inc %%r13
cmp $26, %%r13
jne 2f
mov $0, %%r13d
2: dec %%r12
jne next
end: mov $10, %%eax
int $128
jmp end
"""
# what strangers do: each in a page of its own, at 0x500000.  None of them calls 7 or 8, and none sends a message to the process 1, which is the second program
STRANGERS = ["jmp .", "ud2", "hlt", "cli\njmp .", "int3", "int $32", "int $36", "int $14", "int $8", "xor %ecx, %ecx\ndiv %ecx", "mov %eax, (0x500000)", "mov %rax, %cr3", "mov %cr3, %rax", "mov $0x3f8, %edx\nmov $88, %eax\nout %al, %dx", "in $0x60, %al", "push %rax", "ret", "iretq", "sysretq", "syscall", "swapgs",
    "lidt (0x500000)", "invlpg (0x500000)", "wrmsr", "rdmsr", "movabs $0xffffffff80100000, %rax\nmov (%rax), %rbx", "movabs $0xffffffff80100000, %rax\njmp *%rax", "movabs $0xffffffff81000000, %rax\nmov %rbx, (%rax)", "movabs $0x800000000000, %rax\njmp *%rax", "movabs $0x7fffffffffff, %rax\njmp *%rax",
    "xor %eax, %eax\nmov (%rax), %rbx", "fninit\nfld1\njmp .", "xorps %xmm0, %xmm0\njmp .", "std\nstac\njmp .", "mov $6, %eax\nint $128", "mov $9, %eax\nint $128\njmp .", "self: mov $10, %eax\nint $128\njmp self",
    # an `int 128` in the last two bytes of the lower half: its answer would be in the upper one
    "movabs $0x7ffffffff000, %rdi\nmov $0x500000, %esi\nmov $4, %eax\nint $128\nmov $99, %eax\nmovabs $0x7ffffffffffe, %rcx\njmp *%rcx\n.org 4094\nint $128",
    "movabs $0x7ffffffff000, %rdi\nmov $0x500000, %esi\nmov $4, %eax\nint $128\nmov $2, %edi\nmov $0x500000, %esi\nmov $1, %edx\nmov $3, %eax\nmovabs $0x7ffffffffffe, %rcx\njmp *%rcx\n.org 4094\nint $128",
    # knocks at everybody, again and again
    "1: mov %rbx, %rdi\nmov $12, %eax\nint $128\nmov $13, %eax\nint $128\ninc %rbx\nand $31, %rbx\njmp 1b",
    # asks who everybody is and hails each by its name, and hails all names one after the other
    "1: mov %ebx, %edi\nand $15, %edi\nmov $15, %eax\nint $128\nshr $1, %rax\nmov %rax, %rdi\nmov $16, %eax\nint $128\nmov %rbx, %rdi\nmov $16, %eax\nint $128\ninc %rbx\njmp 1b",
    # says that only one process may use its window, each time another one, or everybody, and opens it
    "1: mov %rbx, %rdi\nmov $14, %eax\nint $128\nmov $0x500000, %edi\nmov $8, %esi\nmov $2, %eax\nint $128\ninc %rbx\nand $31, %rbx\njmp 1b",
    # all memory; all numbers; messages to everybody else, of any length, from anywhere; windows anywhere
    "mov $0x600000, %ebx\n1: mov %rbx, %rdi\nmov $1, %esi\nmov $1, %eax\nint $128\nadd $4096, %rbx\njmp 1b", "1: mov $0x500000, %edi\nmov $0x500000, %esi\nmov $0, %eax\nint $128\njmp 1b",
    "mov $2, %ebx\n1: mov %rbx, %rdi\nmov %rbx, %rsi\nshl $20, %rsi\nmov %rbx, %rdx\nmov $3, %eax\nint $128\ninc %rbx\nand $1023, %rbx\nor $2, %rbx\njmp 1b", "mov $1, %ebx\n1: mov %rbx, %rdi\nmov $512, %esi\nmov $2, %eax\nint $128\nimul $1103515245, %rbx, %rbx\nadd $8, %rbx\njmp 1b"]
def strangers(n):
    """the second program of Relay.lean among programs that do what they like: `Unharmed` in asm/KernelOpen.lean.  What its friend sends to it must come out, and nothing else; and after one message that isn't a character, nothing more, though it is still there"""
    cb = known("cb", "Relay.lean", SECOND); bad = 0; page = lambda src: programs.assemble(src + "\n").ljust(4096, b"\0")[:4096]; seen = set()
    for opt in ("true", "false"):
        for i in range(n):
            rng = random.Random(3000 + 100 * i + len(opt)); div = [100, 2000, 40, 11932, 60][i % 5]; m = [150, 60, 300, 40, 300][i % 5]
            silent = i % 4 == 3; kinds = [rng.randrange(len(STRANGERS) + 6) for _ in range(14)]; seen |= {min(k, len(STRANGERS)) for k in kinds}      # the last six: random bytes
            pages = [rng.randbytes(4096) if k >= len(STRANGERS) else page(STRANGERS[k]) for k in kinds]
            if silent: pages[0] = page("mov $%d, %%ecx\n0: dec %%rcx\njne 0b\nmovabs $0x500800, %%rsi\n1: mov $1, %%edi\nmov $1, %%edx\nmov $3, %%eax\nint $128\njmp 1b\n.org 2048\n.quad 256" % (1 << rng.randrange(8, 22)))      # some time later: 256, which to the second program means that nothing has come
            build(page(FRIEND % m) + cb.ljust(4096, b"\0") + b"".join(pages), div, opt)
            want = bytes(97 + k % 26 for k in range(m)); open("serial.in", "wb").write(b""); q = run.Q(); t = time.time(); size = lambda: os.path.getsize("serial.out")
            while time.time() - t < (20 if silent else 90) and size() < m: time.sleep(0.05)
            time.sleep(0.5); r = q.hmp("info registers"); w = struct.unpack("<131479Q", q.mem(run.sym("f70"), 131479 * 8)); q.close(); out = open("serial.out", "rb").read()
            there = w[131077] != 0 and w[131178:131180] == (0x600000, 256)                   # the process 1, with what it always has in rbx and rcx
            ok = (out == want if not silent else len(out) < m and want.startswith(out) and w[131109] == 0) and there and not run.ended(r); bad += not ok
            print("strangers, kernel optimized:", opt, "timer", div, "kinds", kinds, "and one that silences it;" if silent else ";", "it is there," if there else "IT IS GONE,", len(out), "of", m, "characters", "ok" if ok else "WRONG: " + repr(out[:60]), flush=True)
    print(f"{2 * n} runs, {bad} wrong; kinds of strangers used: {len(seen)} of {len(STRANGERS) + 1}"); return bad
if __name__ == "__main__":
    k = int(sys.argv[2]) if len(sys.argv) > 2 else 5
    ttytrace = lambda k: trace(k, lambda rng, i: open(f"tty_{['true', 'false'][i // 2 % 2]}.bin", "rb").read(), lambda rng: lines(rng, 400)[:400])
    sys.exit({"parrot": parrot, "relay": relay, "trace": trace, "tty": tty, "pipe": pipe, "ttytrace": ttytrace, "turns": turns, "heard": heard, "crowd": crowd, "flow": flow, "keys": keys, "locks": locks, "served": served, "guard": guard, "stored": stored, "believing": lambda n: guard(n, True) == 0, "strangers": strangers, "porter": porter, "desk": desk, "called": called, "prompt": prompt}[sys.argv[1]](k) > 0)
