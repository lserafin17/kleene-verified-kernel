# SPDX-License-Identifier: Apache-2.0
# Writes inputs18.txt: calls of the functions in tests18.rs, with the answers of the external functions.
import random
random.seed(18)
T = {'i8': (-2**7, 2**7 - 1), 'u8': (0, 2**8 - 1), 'i16': (-2**15, 2**15 - 1), 'u16': (0, 2**16 - 1), 'i32': (-2**31, 2**31 - 1),
     'u32': (0, 2**32 - 1), 'i64': (-2**63, 2**63 - 1), 'u64': (0, 2**64 - 1)}
def val(t):
    a, b = T[t]
    k = random.random()
    if k < .25: return random.choice([a, b, a + 1, b - 1, 0, 1, (a + b) // 2])
    if k < .5: return max(a, min(b, random.randint(-300, 300)))
    return random.randint(a, b)
L = []
def out(f, a, t): L.append(f"{f} {a} / {' '.join(map(str, t))}")
for _ in range(400):
    out('echo', 0, [random.choice([0, val('u32')]) for _ in range(random.randint(0, 12))])
    out('filter', 0, [random.choice([random.randint(0, 127), random.randint(90, 130), max(0, val('i32'))]) for _ in range(random.randint(0, 12))]
        + ([random.choice([-1, -2**31, -97])] if random.random() < .8 else []))
for _ in range(1500):
    t = [val(x) for x in 'i8 u8 i16 u16 i32 u32 i64 u64 u32'.split()]
    out('types', val('u64'), t if random.random() < .95 else t[:random.randint(0, 8)])
for _ in range(500):
    n = random.randint(0, 9)
    big = random.random() < .3
    out('down', n, [val('u32') if big else random.randint(0, 2**28) for _ in range(n if random.random() < .95 else random.randint(0, n))])
for _ in range(300):
    n = random.randint(0, 9)
    out('wait', n, [random.choice([7, val('u8'), val('i8') % 256]) if i % 2 == 0 else val('i8') for i in range(2 * n)])
for k in range(300):
    n = random.choice([5, 20, 40]) if k % 10 else random.randint(80, 130)
    q = 0 if k % 10 == 0 else .12
    out('tty', 0, [10 if random.random() < q or random.random() < .02 else 8 if random.random() < .15 else random.choice([random.randint(32, 126), random.randint(32, 126), max(0, val('i32'))])
        for _ in range(n)] + ([10, 65, -1] if random.random() < .7 else []))
for _ in range(400):
    some = lambda: random.choice([0, 0, 0, 1, random.randint(0, 40), val('u32')])
    no = lambda: [random.choice([1, 2, val('u32') | 1]) for _ in range(random.choice([0, 0, 1, 3]))] + [0]    # refused so often, and then not
    if random.random() < .4: out('keeper', 0, [some() for _ in range(random.randint(0, 20))])
    else:                                                # a queue that gets longer and shorter, and sometimes is full
        t, n, held = [], 0, False
        for _ in range(random.randint(1, 60)):
            if random.random() < random.choice([.1, .5]): m = random.randint(16, 40); held = False
            else: m = random.randint(0, 15); n = min(n + 1, 15)
            t.append(m)
            if not held and n: t += no(); n -= 1; held = True
        out('keeper', 0, t)
    out('starter', 0, [some() for _ in range(random.randint(0, 20))])
    t = [val('u32')]
    for _ in range(3): t += no() + [random.choice([1, some()])] + no()
    out('writer', 0, t if random.random() < .6 else t[:random.randint(0, len(t))] if random.random() < .6 else [some() for _ in range(20)])
for _ in range(400):
    c = lambda: random.choice([random.randint(0, 15)] * 8 + [16, 17, val('u32')])
    if random.random() < .3: out('guard', 0, [random.choice([0, 0, 1, c()]) for _ in range(random.randint(0, 40))])
    else:                                                # a queue that gets longer and shorter, and sometimes is full; some don't listen
        t, q, held = [], [], 16; p = random.choice([.1, .3, .6])
        for _ in range(random.randint(1, 60)):
            if random.random() < p: m, s = 0, held if random.random() < .7 else c()
            else: m, s = random.choice([1, 1, val('u32') | 1]), c()
            t += [m, s]
            if m == 0: held = 16 if s == held else held
            elif s < 16 and len(q) < 15: q.append(s)
            while held == 16 and q:
                x = q.pop(0); no = random.choice([0, 0, 1, 5, 63, 64, 70])
                t += [val('u32') | 1 for _ in range(min(no, 64))]
                if no < 64: t.append(0); held = x
        out('guard', 0, t)
    no = lambda: [val('u32') | 1 for _ in range(random.choice([0, 0, 1, 3]))] + [0]
    k, me = random.randint(0, 15), random.randint(0, 15)
    t = [random.randint(0, 15) for _ in range(random.choice([0, 0, 2]))] + [k + 16 * me + 256 * random.choice([0, 1, val('u16')])]
    for _ in range(3):
        t += no()
        for _ in range(random.choice([0, 0, 1, 4])): t += random.choice([[1, (k + 1) % 16], [0, k], [val('u32') | 2, c()]])
        t += [1, k] + no()
    out('member', 0, t if random.random() < .7 else t[:random.randint(0, len(t))] if random.random() < .6 else [random.choice([0, 1, c(), k]) for _ in range(20)])
for _ in range(400):
    c = lambda: random.choice([random.randint(0, 15)] * 8 + [16, 17, val('u32')])
    # the store: words are changed and asked for, by their owners and by others, some of whom don't listen; the answers are worked out here only to know how many there are
    t, n = [], random.randint(0, 60); few = random.choice([2, 16]); cells = random.choice([1, 3, 16])
    for _ in range(n):
        s = c() if random.random() < .3 else random.randrange(few)
        o = random.choice([0, 0, 0, 1, 1, 2, 2, random.randint(3, 255)])
        m = (o << 24 | random.randrange(16) << 20 | random.randrange(cells) << 16 | random.randrange(65536)) if random.random() < .95 else val('u32')
        t += [m, s]
        if s < 16 and m >> 24:
            no = random.choice([0, 0, 1, 5, 63, 64, 70]); t += [val('u32') | 1 for _ in range(min(no, 64))] + ([0] if no < 64 else [])
    out('store', 0, t)
    no = lambda: [val('u32') | 1 for _ in range(random.choice([0, 0, 0, 1, 3]))] + [0]
    k, me = random.randint(0, 15), random.randint(0, 15)
    t = [random.randint(0, 15) for _ in range(random.choice([0, 0, 2]))] + [k + 16 * me + 256 * random.choice([0, 1, val('u16')])]
    for r in range(3):
        for _ in range(10): t += no()
        for i in range(10):
            t += no()
            for _ in range(random.choice([0, 0, 0, 1, 4])): t += [val('u32'), (k + random.randint(1, 15)) % 16 if random.random() < .8 else random.choice([16, 17])]
            t += [65 + 16 * r + me + i if random.random() < .8 else val('u32'), k]
    out('scribe', 0, t if random.random() < .7 else t[:random.randint(0, len(t))] if random.random() < .6 else [random.choice([0, 1, c(), k]) for _ in range(20)])
for _ in range(400):
    t = []
    for _ in range(random.randint(0, 8)):                # who has knocked, and what the kernel says to the answers
        w = random.choice([1 << random.randint(0, 15), random.randint(1, 65535), 65535, random.choice([0, 65536, val('u32')])])
        t += [w] + [random.choice([0, 0, 0, 4, val('u32')]) for i in range(16) if w >> i & 1]
    out('porter', 0, t if random.random() < .7 else t[:random.randint(0, len(t))])
for _ in range(600):
    t = []
    for _ in range(random.randint(0, 8)):                # who has knocked; whether he is still there; what the kernel says to the answer; and what he says, if anything
        w = random.choice([1 << random.randint(0, 15), random.randint(1, 65535), 65535, random.choice([0, 65536, val('u32')])])
        t += [w]
        for i in range(16):
            if w >> i & 1:
                a = random.choice([0, 0, 0, 0, 4, val('u32')]); t.append(a)
                if a == 0: t += [random.choice([0, 0, 0, 4, val('u32')]), random.choice([random.randint(0, 255)] * 4 + [255, 256, 2**32 - 1, val('u32')])]
    out('desk', 0, t if random.random() < .7 else t[:random.randint(0, len(t))])
open('inputs18.txt', 'w').write('\n'.join(L) + '\n')
