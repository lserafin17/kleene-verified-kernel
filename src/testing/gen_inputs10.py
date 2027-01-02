# SPDX-License-Identifier: Apache-2.0
"""Inputs for tests10.rs and Tests10.lean: writes inputs10.txt.  Each line boots the kernel and lets programs run, without
knowing which one is running; see `main` in tests10.rs."""
import random
random.seed(10)
R = random.random; C = random.choice; N = random.randrange
U = lambda: C([0, 1, 16, 2**47 - 1, 2**47, 2**64 - 1, N(2**64), N(2**64)])
PAGES = [0, 4096, 511 << 12, 512 << 12, 1 << 30, 255 << 39]
PC = lambda: N(2**47) if R() < .9 else U()
def call(nr, x=0, y=0, z=0): return [f'R 0 {nr}', f'R 5 {x}', f'R 4 {y}', f'R 3 {z}', 'T 0']
def addr(): return C(PAGES) + C([0, 8, 4088, 8 * N(512)]) if R() < .95 else U()
image = lambda: [f'i {C([0, 511, 512, 8191, N(8192), 8 * N(1024)])} {U()}' for _ in range(N(12))]
def boot(): return image() + [f'B {C([0, 4096, 1 << 21, (1 << 30) - 4096, N(2**35) << 12, N(2**47 - 65536)]) if R() < .97 else C([2**47 - 65536, 2**47 - 65535, 2**47 - 1, 2**47, 2**64 - 1])}']
def life(steps, faults, pc=0):
    """the first process has its program at `pc`"""
    text = lambda: pc // 4096 * 4096 + 4096 * N(17) + 8 * C([0, 511, N(512)])
    src = lambda: C([text, text, addr])() + N(8) * (R() < .3)
    o = [x for _ in range(C([0, 1, 2, 2, 3, 4])) for x in call(0, PC(), src())]; last = None
    for _ in range(steps):
        r = R()
        if R() < .1:                               # a page is given back, and looked at; perhaps somebody gets it again
            a = C(PAGES) + N(4096) if R() < .9 else src()
            o += [f'W {a & ~7} {N(2**64)}'] * (a < 2**47) + call(5, a, U()) + [f'{C("LWX")} {N(18)} {a & ~7}'] * (a < 2**47)
            if R() < .5: o += ['T 1'] * N(3) + call(1, a, 1) + [f'L {N(18)} {a & ~7 & 2**47 - 1}']
        elif r < .14: o += call(0, PC(), src())
        elif r < .19: o += [f'{C("LX")} {N(18)} {src() & ~7 if R() < .8 else addr()}']
        elif r < .31: o += call(1, C(PAGES) + N(4096) * (R() < .2), C([1, 1, 1, 0, U()]))
        elif r < .38:
            y, a = addr(), C(PAGES) + N(4096)
            o += [f'W {y & ~7} {N(2**64)}'] * (y < 2**47) + call(4, a, y) + [f'X {N(18)} {a & ~4095 | y & 4088}', f'{C("LWX")} {N(18)} {a & ~4095 | 8 * N(512)}']
        elif r < .48: last = addr(); o += call(2, last, C([1, 2, 3, 5, 0, 513, U()]))
        elif r < .60: o += call(3, C([0, 1, 1, 2, 3, 15, 16, U()]), addr(), C([1, 1, 2, 3, 0, U()]))
        elif r < .62: o += [f'A {U()}'] + call(C([7, 7, 8, 8, 9, 99, U()]), U(), U(), U())     # 7 writes a character, 8 reads one, 9 asks who is over
        elif r < .64: o += call(6, U(), U(), U())                  # the end of this process
        elif r < .74: o += [f'W {C([a for a in (last, addr()) if a is not None]) % 2**47} {N(2**64)}']
        elif r < .80: o += [f'L {N(18)} {C([a for a in (last, addr()) if a is not None]) % 2**47}']
        elif r < .90: o += [f'R {i} {PC() if i == 16 else U()}' for i in (N(18) for _ in range(C([1, 2, 18])))]
        elif R() < faults: o += [f'T {C([2, 6, 13, 14, 2**64 - 1, 2 + N(30)])}']
        if R() < .5: o += ['T 1'] * C([1, 1, 2, 3])
    return o
out = []
for i in range(420): b = boot(); out.append(' '.join(b + life(random.randint(3, 22), C([0, .1, .5, 1]), int(b[-1][2:]))))
# histories in which most calls succeed: here it is known who is running (after each interrupt the next one), and which pages everybody has
def busy(steps):
    pc = N(2**35) << 12; o = image() + [f'B {pc}']; n, q, last = 1, 0, None
    P, X, W = {0: []}, {0: [pc]}, {}                    # pages to write, pages to execute, open windows
    for _ in range(steps):
        r = R(); new = n; b = lambda: C(P[q]) + 8 * N(512)
        if n < 4 and r < .15:
            a = N(2**35) << 12 | N(4096); o += call(0, a, C(X[q] + P[q]) + N(4096)); P[n], X[n] = [], [a & ~4095]; new = n + 1
        elif r < .35 or not P[q]:
            a = C([p for p in PAGES + [8192, last or 0] if p not in P[q] + X[q]] or [N(2**20) << 12]); P[q].append(a)
            if R() < .5 and a + 4096 not in P[q] + X[q]: o += call(1, a + 4096, 1) + ['T 1'] * (n - 1); P[q].append(a + 4096)
            o += call(1, a + N(4096), 1)
        elif r < .5: W[q] = min(b(), C(P[q]) + 4072), 1 + N(12); o += [f'W {b()} {N(2**64)}' for _ in range(3)] + call(2, *W[q])
        elif r < .75 and W:
            t = C(list(W)); a, k = W.pop(t); y = b(); k = 1 + N(k)
            o += [f'W {y + 8 * i} {N(2**64)}' for i in range(k) if (y + 8 * i) & ~4095 in P[q]] + call(3, t, y, k) + ([f'L {N(16)} {a + 8 * N(k)}'] if n == 1 else [])
        elif r < .85:
            a = N(2**35) << 12; o += [f'W {b()} {N(2**64)}'] + call(4, a, b()); X[q].append(a)
        else:
            last = P[q].pop(N(len(P[q]))); o += [f'W {last} 7'] + call(5, last + N(4096)) + ([f'{C("LW")} 3 {last}'] if n == 1 else [])
        n = new; q = (q + 1) % n
        if P[q]: o += [f'L {N(16)} {b()}'] + ([f'L {N(16)} {W[q][0]}'] if q in W else [])
    return o
for _ in range(120): out.append(' '.join(busy(N(5, 60))))
# many processes, one after the other: the first one starts another from its own page again and again, and that one ends, in one way or another, sometimes with pages far apart
for _ in range(60):
    pc = N(2**35) << 12; o = image() + [f'B {pc}']
    for _ in range(C([3, 20, 70])):
        a = N(2**35) << 12; o += call(0, a, pc) + [f'X {N(18)} {a}']                                                     # now the new one runs
        for _ in range(N(3)): b = N(2**35) << 12; o += call(1, b, 1) + ['T 1', f'W {b} {N(2**64)}', f'L 1 {b}']
        o += C([call(6), call(6, U(), U(), U()), ['T 14'], [f'R 16 {2**47 + N(2**62)}', f'T {N(3)}']]) + [f'L {N(18)} {pc}']      # and now the first one again
    out.append(' '.join(o + (call(6) + ['T 1', 'B 4096'] if R() < .5 else ['T 6', 'R 1 1', 'B 0'])))
# programs that take all they can get: each process asks for pages, near or far apart, sometimes until it is refused, uses them, and gives some back; others start and end in between
for _ in range(90):
    pc = N(2**35) << 12; o = image() + [f'B {pc}']; n, far = 1, C([0, .1, .5, 1])
    for _ in range(C([10, 40, 90])):
        r = R()
        if r < .12: o += call(0, N(2**35) << 12, C([pc, pc, 0])); n = min(n + 1, 16)
        elif r < .16: o += C([call(6), ['T 14']])
        elif r < .30: a = 4096 * N(24); o += call(5, a)
        elif r < .42: o += call(4, N(2**35) << 12 if R() < far else 4096 * (64 + N(24)), 4096 * N(24))
        else:
            for i in range(C([1, 2, 5, 12])):
                a = N(2**35) << 12 if R() < far else 4096 * N(24)
                o += call(1, a, C([1, 1, 1, 0])) + [f'{C("LW")} {N(16)} {a}'] + ['T 1'] * (n - 1)       # about the same process again
        if R() < .3: o += ['T 1'] * N(4)
    out.append(' '.join(o))
# one program takes all that it can get, and starts others; those take pages next to their program, up to their share and beyond, some also far away, and give some back
for _ in range(60):
    pc = 512 * N(2**25) + N(480) << 12; o = [f'B {pc}']; far = C([0, 0, .1, .3])
    for i in range(C([20, 70, 90])): o += call(1, 4096 * i if R() < .97 else N(2**35) << 12, 1)
    o += [x for _ in range(3) for x in call(C([1, 4]), C([2**47, 2**64 - 4096, 0, 4096]), C([1, pc]))]      # no such address, or mapped already: that costs nothing
    for _ in range(C([1, 1, 2, 4])):
        a = 512 * N(2**25) + N(480) << 12; o += call(0, a, pc)                      # the new one runs, and then the first one and the new one in turn, if there are no others
        for i in range(1, C([5, 9, 12, 20])):
            b = N(2**35) << 12 if R() < far else a + 4096 * i
            o += call(C([1, 1, 1, 4]), b, a) + [f'{C("LX")} {N(16)} {b}', 'T 1']
            if R() < .1: o += call(5, a + 4096 * N(i + 1)) + ['T 1']
        o += C([[], ['T 1'], call(6)])
    out.append(' '.join(o))
# more processes than there is room for, and then many turns
for k in (14, 15, 16, 17): out.append(' '.join(['B 7'] + call(0, 5, 0) * k + [x for j in range(2 * k) for x in (f'R {j % 18} {N(2**47)}', 'T 1')] + ['T 14', 'T 1'] * k + ['T 1', 'R 0 0', 'B 1']))
# programs that write, at good addresses and at bad ones, some of them for the timer or after an error
for _ in range(100):
    pc = N(2**35) << 12; o = [f'B {pc}'] + call(0, pc, pc) * N(3)
    for _ in range(N(5, 40)):
        o += [f'R 0 {C([7] * 12 + [6, 8])}', f'R 5 {C([N(256), N(256), U()])}'] + [f'R 16 {C([0, 2**47 - 1, 2**47, U()])}'] * (R() < .03) + [f'T {C([0] * 24 + [1] * 5 + [2, 14])}']
    out.append(' '.join(o))
# programs that read, some at bad addresses, or after an error; the answers are characters, 256 or anything
for _ in range(100):
    pc = N(2**35) << 12; o = [f'B {pc}'] + call(0, pc, pc) * N(3)
    for _ in range(N(5, 40)):
        if R() < .7: o += [f'A {C([N(256), N(256), 256, 257, U()])}']
        o += [f'R 0 {C([8] * 12 + [7, 7, 6, 9])}'] + [f'R 5 {U()}'] * (R() < .5) + [f'R 16 {C([0, 2**47 - 1, 2**47, U()])}'] * (R() < .03) + [f'T {C([0] * 24 + [1] * 5 + [2, 14])}']
    out.append(' '.join(o))
# few frames left
for _ in range(60):
    free = random.sample(range(256), random.randint(0, 40)); used = 2**256 - 1 - sum(1 << f for f in free)
    o = [f'b {i} {used >> 64 * i & 2**64 - 1}' for i in range(4)] + [f'p {f * 512 + N(512)} {N(2**64)}' for f in free]
    out.append(' '.join(o + (b := boot()) + life(random.randint(2, 9), .3, int(b[-1][2:]))))
# arbitrary contents of the kernel's structure: here `trap` may panic, or start processes that don't exist
for _ in range(400):
    big = lambda: C([0, 1, 15, 16, 17, 2**64 - 1, U()])
    o = [f'k 0 {N(17) if R() < .9 else big()}'] + [f'k {1 + i} {C([0, 0, 1, U()])}' for i in range(16) if R() < .5]
    o += [f'k {35 + N(288)} {U()}' for _ in range(N(12))] + [f't {i} {N(257) if R() < .6 else C([2**64 - 4095, 2**64 - 4096, U()])}' for i in range(16) if R() < .6]
    if R() < .8: o += [f'k {323 + i} {C([0, 1, 5, 8, 9, 12, 13, 16, 75, 76, 77, 256] + [U()] * (R() < .05))}' for i in range(16) if R() < .5]
    o += [f't {16 + N(32)} {U()}' for _ in range(N(6))] + ['C 4096'] + [f'R {i} {PC() if i == 16 else U()}' for i in range(18)]
    if R() < .7: o += [f'R 0 {C([0, 0, 1, 2, 3, 4, 5, 5, 6, 6, 7, 7, 8, 8])}', f'R 4 {C([0, 8, 4096])}', f'R 5 {C([0, 1, 2, 4096])}', f'R 3 {C([1, 2])}']
    out.append(' '.join(o + [f'T {C([0, 0, 0, 1, 2, U()])}'] * C([1, 1, 2])))
    if R() < .1: out[-1] = out[-1] + f' B {U()}'
# programs that start others from their own page, end in different ways, and ask again and again which of those that they have started are over
for _ in range(120):
    pc = N(2**35) << 12; o = [f'B {pc}']
    for _ in range(C([8, 30, 120])):
        r = R()
        if r < .35: a = N(2**35) << 12 if R() < .95 else U(); o += call(0, a, C([pc, pc, pc, a, 0]))      # only the first program has a page at `pc`
        elif r < .55: o += C([call(6), ['T 14'], [f'R 16 {2**47 + N(2**62)}', f'T {N(3)}']])
        elif r < .9: o += call(9, U(), U(), U()) * C([1, 1, 2, 5])
        else: o += ['T 1'] * N(6)
    out.append(' '.join(o + call(9) * 20))
# the same with the first program always the one that starts: most children of one process, numbers used again
for _ in range(60):
    pc = N(2**35) << 12; o = [f'B {pc}']
    for _ in range(C([5, 20])):
        k = 1 + N(4)
        for _ in range(k): o += [f'X 1 {pc}'] + call(0, N(2**35) << 12, pc) + C([['T 1'], call(6), ['T 14'], call(9)]) * N(4)
        o += (call(9) + C([['T 1'], call(6), []])) * (2 * k)
    out.append(' '.join(o))
# any words in `ready`, for services 0, 6 and 9 and for errors
for _ in range(150):
    W = lambda: C([0, 1, 1, 1 | N(2**33), 1 | N(2**33), 1 | 1 << 17 + N(16), 1 | 1 << 32 | 1 << 1 + N(16), 1 | 1 << 1 + N(16), N(2**33), U()])
    o = [f'k 0 {N(16)}'] + [f'k {1 + i} {W()}' for i in range(16)] + [f't {i} {C([0, 1 + N(256)])}' for i in range(16)] + ['C 4096'] + [f'R {i} {N(2**47)}' for i in range(18)]
    out.append(' '.join(o + sum((C([call(9), call(9), call(6), call(0, N(2**47), N(2**47)), ['T 14'], ['T 1']]) for _ in range(C([1, 2, 8]))), [])))
# programs that sleep, open windows, send to each other, and end; all have a page to write at the same address, so messages can arrive, and some have gaps
for _ in range(160):
    pc = N(2**35) << 12; o = [f'B {pc}'] + call(1, 1 << 30, 1); n = 1
    for _ in range(C([8, 30, 120])):
        r = R()
        if r < .2 and n < 16: o += call(0, N(2**35) << 12, C([pc, pc, pc, 0])); n += 1
        elif r < .27: o += C([call(6), ['T 14'], [f'R 16 {2**47 + N(2**62)}', f'T {N(3)}']]); n = max(n - 1, 1)
        elif r < .4: o += call(1, 1 << 30, 1)
        elif r < .55: o += call(2, (1 << 30) + 8 * N(512), C([1, 1, 4, 512, 0])) + (call(10) if R() < .7 else [])
        elif r < .7: o += [f'W {(1 << 30) + 8 * N(512)} {U()}'] + call(3, N(n + 1), (1 << 30) + 8 * N(512), C([1, 1, 2, 9]))
        elif r < .75: o += call(9)
        elif r < .92: o += call(10, U(), U(), U()) * C([1, 1, 2, 3])
        else: o += ['T 1'] * N(6)
    out.append(' '.join(o + call(10) * 3))
# any words in `ready`, some of processes that sleep, for all services that look at them, and with open windows
for _ in range(200):
    W = lambda: C([0, 1, 1, 1 | 1 << 33, 1 | 1 << 34, 1 | 1 << 34, 1 | N(2**35), 1 | 3 << 33, N(2**35), 1 << 34, 1 << 33, U()])
    o = [f'k 0 {N(16)}'] + [f'k {1 + i} {W()}' for i in range(16)] + [f't {i} {C([0, 1 + N(256), 1 + N(256)])}' for i in range(16)] + [f't {32 + i} {C([0, 1, 2, 512])}' for i in range(16)] + ['C 4096'] + [f'R {i} {N(2**47)}' for i in range(18)]
    out.append(' '.join(o + sum((C([call(10), call(10), call(9), call(6), call(3, N(17), 8 * N(2**44), C([0, 1, 2])), call(3, N(16), 8 * N(2**44), 1), call(0, N(2**47), N(2**47)), ['T 14'], ['T 1']]) for _ in range(C([1, 2, 8]))), [])))
# programs that sleep until something is typed (`T 3`: the serial port interrupts), and ask for it; some interrupts come at an address that isn't canonical
for _ in range(160):
    pc = N(2**35) << 12; o = [f'B {pc}'] + call(1, 1 << 30, 1); n = 1
    for _ in range(C([8, 30, 120])):
        r = R()
        if r < .2 and n < 16: o += call(0, N(2**35) << 12, C([pc, pc, pc, 0])); n += 1
        elif r < .25: o += C([call(6), ['T 14'], [f'R 16 {2**47 + N(2**62)}', f'T {C([0, 1, 2, 3, 3])}']]); n = max(n - 1, 1)
        elif r < .45: o += ['T 3'] * C([1, 1, 2])
        elif r < .6: o += [f'A {C([N(256), 256, 256])}'] + call(8, U()) + (call(10) if R() < .7 else [])
        elif r < .7: o += call(2, (1 << 30) + 8 * N(512), C([1, 1, 4, 512, 0])) + [f'W {(1 << 30) + 8 * N(512)} {U()}'] + call(3, N(n + 1), (1 << 30) + 8 * N(512), C([1, 1, 2, 9]))
        elif r < .92: o += call(10, U(), U(), U()) * C([1, 1, 2, 3])
        else: o += ['T 1'] * N(6)
    out.append(' '.join(o + call(10) * 3 + ['T 3'] + call(10) * 2))
# any words in `ready`, any registers, and the port; and other reasons near its number
for _ in range(200):
    W = lambda: C([0, 1, 1, 1 | 1 << 33, 1 | 1 << 34, 1 | 1 << 34, 1 | N(2**35), 1 | 3 << 33, N(2**35), 1 << 34, 1 << 33, U()])
    o = [f'k 0 {N(16) if R() < .95 else U()}'] + [f'k {1 + i} {W()}' for i in range(16)] + [f'k {35 + N(288)} {U()}' for _ in range(N(12))] + [f't {i} {C([0, 1 + N(256), 1 + N(256)])}' for i in range(16)] + ['C 4096'] + [f'R {i} {N(2**47)}' for i in range(18)]
    out.append(' '.join(o + sum((C([['T 3'], ['T 3'], ['T 3'], ['T 1'], call(10), call(10), [f'R 0 {C([6, 7, 8, 9, 10])}', 'T 3'], [f'R 16 {C([2**47 - 1, 2**47, U()])}', 'T 3'], [f'T {C([2, 4, 5, 2**64 - 1])}']]) for _ in range(C([1, 2, 8]))), [])))
# nearly all sleep, so that `console` has to find out whether somebody else can run (258), with and without a note, at good and bad addresses, for all reasons
for _ in range(200):
    W = lambda: C([0, 0, 1 | 1 << 34, 1 | 1 << 34, 1 | 1 << 34, 1 | 3 << 33, 1 | N(2**33) | 1 << 34] + ([1, 1 | 1 << 33, U()] if R() < .15 else []))
    q = N(16); o = [f'k 0 {q if R() < .95 else C([15, 16, 17, U()])}'] + [f'k {1 + i} {W()}' for i in range(16)] + [f'k {1 + q} {C([1, 1, 1, 1 | N(2**33), 1 | 1 << 33, 1 | 1 << 34, 0])}'] + [f't {i} {C([0, 1 + N(256), 1 + N(256)])}' for i in range(16)] + ['C 4096'] + [f'R {i} {N(2**47)}' for i in range(18)]
    out.append(' '.join(o + sum((C([call(10), call(10), call(10), call(9), ['T 1'], ['T 3'] + call(10), ['R 0 10', f'T {C([0, 0, 1, 2, 3, 4, U()])}'], [f'R 16 {C([2**47 - 1, 2**47, U()])}'] + call(10)]) for _ in range(C([1, 2, 5]))), [])))
# programs that ask who has sent them a message (11): with windows open, used, closed by themselves, opened again; messages that arrive, that arrive in part, that are refused, and to oneself; senders that end and whose numbers are used again
for _ in range(200):
    pc = N(2**35) << 12; o = [f'B {pc}'] + call(1, 1 << 30, 1); n = 1
    for _ in range(C([8, 30, 120])):
        r = R()
        if r < .18 and n < 16: o += call(0, N(2**35) << 12, C([pc, pc, pc, 0])); n += 1
        elif r < .22: o += C([call(6), ['T 14']]); n = max(n - 1, 1)
        elif r < .32: o += call(1, 1 << 30, 1)
        elif r < .52: o += call(2, C([(1 << 30) + 8 * N(512), (1 << 30) + 8 * N(512), (1 << 30) + 4088, N(2**47), 2**47]), C([1, 1, 2, 4, 512, 0, 513])) + (call(11) if R() < .4 else [])
        elif r < .74: o += [f'W {(1 << 30) + 8 * N(512)} {U()}'] + call(3, C([N(n + 1), N(n + 1), N(17)]), C([(1 << 30) + 8 * N(512), (1 << 30) + 4088]), C([1, 1, 2, 2, 9, 0]))
        elif r < .92: o += call(11, U(), U(), U()) * C([1, 1, 2]) + (call(10) if R() < .2 else [])
        else: o += C([['T 1'], ['T 3']]) * N(6)
    out.append(' '.join(o + (call(11) + ['T 1']) * 3))
# any words in `ready`, with any notes about windows, for all services that look at them or change them
for _ in range(250):
    W = lambda: C([0, 1, 1 | (16 + N(16)) << 35, 1 | (16 + N(16)) << 35, 1 | (16 + N(16)) << 35 | N(2**35), 1 | (16 + N(16)) << 35 | 1 << 34, 1 | (16 + N(16)) << 35 | 1 << 33, 1 | N(2**40), N(2**40), U()])
    o = [f'k 0 {N(16)}'] + [f'k {1 + i} {W()}' for i in range(16)] + [f't {i} {C([0, 1 + N(256), 1 + N(256)])}' for i in range(16)] + [f't {32 + i} {C([0, 1, 2, 512])}' for i in range(16)] + ['C 4096'] + [f'R {i} {N(2**47)}' for i in range(18)]
    out.append(' '.join(o + sum((C([call(11), call(11), call(11), call(10), call(9), call(6), call(2, 8 * N(2**44), N(514)), call(2, N(2**48), N(3)), call(3, N(17), 8 * N(2**44), C([0, 1, 2])), call(3, N(16), 8 * N(2**44), 1), call(0, N(2**47), N(2**47)), ['T 14'], ['T 1'], ['T 3']]) for _ in range(C([1, 2, 8]))), [])))
# programs that knock at each other (12), and ask who has knocked (13); and that ask for sleep, end, start others whose numbers were used before, and send messages in between
for _ in range(250):
    pc = N(2**35) << 12; o = [f'B {pc}'] + call(1, 1 << 30, 1); n = 1
    for _ in range(C([8, 30, 120])):
        r = R()
        if r < .18 and n < 16: o += call(0, N(2**35) << 12, pc); n += 1
        elif r < .23: o += C([call(6), ['T 14']]); n = max(n - 1, 1)
        elif r < .58: o += call(12, C([N(n + 1), N(n + 1), N(17), U()]), U(), U())
        elif r < .80: o += call(13, U(), U(), U()) * C([1, 1, 2])
        elif r < .86: o += call(10)
        elif r < .90: o += call(2, (1 << 30) + 8 * N(512), 1) + call(11)
        elif r < .93: o += call(3, N(n + 1), (1 << 30) + 8 * N(512), 1)
        else: o += C([['T 1'], ['T 3']]) * N(6)
    out.append(' '.join(o + (call(13) + ['T 1']) * 3))
# any words in `ready`, for the services 12 and 13 and those that change the same words
for _ in range(250):
    W = lambda: C([0, 1, 1 | N(2**16) << 40, 1 | N(2**16) << 40, 1 | N(2**16) << 40 | 1 << 34, 1 | N(2**16) << 40 | 1 << 33, 1 | N(2**56), N(2**56), U()])
    o = [f'k 0 {N(16)}'] + [f'k {1 + i} {W()}' for i in range(16)] + [f't {i} {C([0, 1 + N(256), 1 + N(256)])}' for i in range(16)] + [f't {32 + i} {C([0, 1, 2, 512])}' for i in range(16)] + ['C 4096'] + [f'R {i} {N(2**47)}' for i in range(18)]
    out.append(' '.join(o + sum((C([call(12, N(17), U()), call(12, N(16)), call(12, U()), call(13), call(13), call(15), call(10), call(9), call(11), call(2, 8 * N(2**44), N(514)), call(3, N(17), 8 * N(2**44), C([0, 1, 2])), call(6), ['T 1'], ['T 3']]) for _ in range(C([1, 2, 8]))), [])))
# programs that say who may use their windows (14), and send messages, open windows, knock, end, and start others whose numbers were used before, in between
for _ in range(300):
    pc = N(2**35) << 12; o = [f'B {pc}'] + call(1, 1 << 30, 1); n = 1
    for _ in range(C([8, 30, 120])):
        r = R()
        if r < .14 and n < 16: o += call(0, N(2**35) << 12, pc); n += 1
        elif r < .18: o += C([call(6), ['T 14']]); n = max(n - 1, 1)
        elif r < .26: o += call(1, 1 << 30, 1)
        elif r < .42: o += call(14, C([N(n + 1), N(n + 1), N(17), 16, U()]), U(), U())
        elif r < .56: o += call(2, (1 << 30) + 8 * N(512), C([1, 1, 2, 0]))
        elif r < .84: o += call(3, C([N(n + 1), N(n + 1), N(17)]), (1 << 30) + 8 * N(512), C([1, 1, 2, 0]))
        elif r < .88: o += call(11)
        elif r < .92: o += call(C([12, 13]), N(n + 1))
        elif r < .94: o += call(10)
        else: o += C([['T 1'], ['T 3']]) * N(6)
    out.append(' '.join(o + (call(3, N(n + 1), 1 << 30, 1) + call(11) + ['T 1']) * 3))
# any words in `ready`, for the services 14 and 3 and those that change the same words
for _ in range(300):
    W = lambda: C([0, 1, 1 | (16 + N(16)) << 56, 1 | (16 + N(16)) << 56, 1 | (16 + N(16)) << 56 | N(2**16) << 40, 1 | (16 + N(16)) << 56 | (16 + N(16)) << 35, 1 | (16 + N(16)) << 56 | 1 << C([33, 34]), 1 | N(2**61), N(2**61), U()])
    o = [f'k 0 {N(16)}'] + [f'k {1 + i} {W()}' for i in range(16)] + [f't {i} {C([0, 1 + N(256), 1 + N(256)])}' for i in range(16)] + [f't {32 + i} {C([0, 1, 2, 512])}' for i in range(16)] + ['C 4096'] + [f'R {i} {N(2**47)}' for i in range(18)]
    out.append(' '.join(o + sum((C([call(14, N(17), U()), call(14, N(16)), call(14, U()), call(3, N(17), 8 * N(2**44), C([0, 1, 2])), call(3, N(16), 8 * N(2**44), 1), call(3, N(16), 8 * N(2**44), 1), call(15), call(13), call(12, N(16)), call(11), call(10), call(9), call(2, 8 * N(2**44), N(514)), call(6), ['T 1'], ['T 3']]) for _ in range(C([1, 2, 8]))), [])))
# programs that ask who somebody is (15), and hail somebody by a name (16), right or not; and end, by themselves or not, so that numbers are used again; and sleep, knock and ask who has knocked in between
for _ in range(400):
    pc = N(2**35) << 12; o = [f'B {pc}']; n, g = 1, 1
    for _ in range(C([8, 30, 120, 250])):
        r = R()
        if r < .18 and n < 16: o += call(0, N(2**35) << 12, pc); n += 1
        elif r < .27: o += C([call(6), ['T 14'], [f'R 16 {2**47 + N(2**62)}', f'T {N(3)}']]); n = max(n - 1, 1); g += R() < .5
        elif r < .55: o += call(16, C([16 * (1 + N(g + 1)) + N(n + 1)] * 6 + [16 + N(n + 1), N(17), 16 * N(2**48) + N(16), U()]), U(), U())
        elif r < .83: o += call(15, C([N(n + 1)] * 6 + [N(17), U()]), U(), U()) * C([1, 1, 2])
        elif r < .88: o += call(10)
        elif r < .92: o += call(C([12, 13]), N(n + 1))
        else: o += C([['T 1'], ['T 3']]) * N(6)
    out.append(' '.join(o + [x for i in range(4) for x in call(15, i) + ['T 1']] * 2))
# any words in `ready` and in `name`, for the services 15 and 16 and those that change the same words; some names are the last ones, and some of those that are hailed are right
for _ in range(400):
    W = lambda: C([0, 1, 1, 1 | 1 << 34, 1 | 1 << 33, 1 | N(2**61), N(2**61), U()])
    nm = [C([0, 65536, N(4) << 16 | N(65536), (2**48 - 1 - N(3)) << 16 | N(65536), N(2**48) << 16 | N(65536), N(65536), U()]) for _ in range(16)]
    o = [f'k 0 {N(16)}'] + [f'k {1 + i} {W()}' for i in range(16)] + [f'k {339 + i} {nm[i]}' for i in range(16)] + [f't {i} {C([0, 1 + N(256), 1 + N(256)])}' for i in range(16)] + ['C 4096'] + [f'R {i} {N(2**47)}' for i in range(18)]
    right = lambda: (lambda i: nm[i] // 65536 * 16 + i)(N(16))
    out.append(' '.join(o + sum((C([call(15, N(17), U()), call(15, N(16)), call(15, U()), call(16, right()), call(16, right()), call(16, right() + C([1, 16, -1, -16]) & 2**64 - 1), call(16, U()), call(17), call(14, N(17)), call(13), call(12, N(16)), call(10), call(6), call(0, N(2**47), N(2**47)), ['T 14'], ['T 1'], ['T 3']])
        for _ in range(C([1, 2, 8]))), [])))
wrap = lambda l: ' '.join(str(int(x) % 2**64) if x.isdigit() else x for x in l.split())     # an address plus something may be too large for a usize
open('inputs10.txt', 'w').write('\n'.join(map(wrap, out)) + '\n')
