# SPDX-License-Identifier: Apache-2.0
# Altered versions of the verified functions in Echo.lean and Tty.lean: the proofs should reject each that violates the specification.
#   python3 testing/mutate18.py [how many], from src/ after `lake build Echo Tty`; about two seconds each
import random, re, subprocess, sys
random.seed(3)
n = int(sys.argv[1]) if len(sys.argv) > 1 else 60
OPS = {'.lt': '.le', '.gt': '.ge', '.ge': '.gt', '.le': '.lt', '.eq': '.ne', '.ne': '.eq', '.add': '.sub', '.sub': '.add'}
cs = []
assert 'error' not in (lambda r: r.stdout + r.stderr)(subprocess.run('lake env lean Tty.lean', shell=True, capture_output=True, text=True)), 'build first'
for f, names in [('Echo.lean', ['echo', 'upper', 'filter']), ('Tty.lean', ['flush', 'tty'])]:
    s = open(f).read()
    for name in names:
        a = s.index(f'def {name} : Prog := ['); b = s.index('\n\n', a)
        body = s[a:b]
        def put(m, t): cs.append((f, name, s[:a] + body[:m.start()] + t + body[m.end():] + s[b:], body[body.rfind('\n', 0, m.start()) + 1:body.find('\n', m.end())].strip(), t))
        for m in re.finditer(r'(?<=\.bin )\.\w+|(?<=\.ovf )\.\w+', body): put(m, OPS[m[0]])
        for m in re.finditer(r'\.int \((-?\d+)\)', body): put(m, f'.int ({int(m[1]) + 1})')
        for m in re.finditer(r'\.copy (\d+)', body): put(m, f'.copy {int(m[1]) - 1 if int(m[1]) > 1 else 2}')
        for m in re.finditer(r'(\.goto |none |\) |usize\) |some \w+\) )(\d+)(?=\)|,)', body): put(m, f'{m[1]}{int(m[2]) + 1}')
        for m in re.finditer(r'\[\(0, (\d+)\)\] \(some (\d+)\)', body): put(m, f'[(0, {m[2]})] (some {m[1]})')
        for m in re.finditer(r'"con_put"|"dev_write"', body): put(m, '"other"')
picked = random.sample(cs, min(n, len(cs)))
rej, kept = 0, []
assert 'error' not in (lambda r: r.stdout + r.stderr)(subprocess.run('lake env lean Echo.lean', shell=True, capture_output=True, text=True)), 'build first'
for f, name, t, l, new in picked:
    open('Mut18.lean', 'w').write(t)
    r = subprocess.run('lake env lean Mut18.lean', shell=True, capture_output=True, text=True)
    if 'error' in r.stdout + r.stderr: rej += 1
    else: kept.append((f, name, l, new))
subprocess.run('rm -f Mut18.lean', shell=True)
assert 'error' not in (lambda r: r.stdout + r.stderr)(subprocess.run('lake env lean Tty.lean', shell=True, capture_output=True, text=True)), 'the build changed meanwhile'
print(f'{len(picked)} of {len(cs)} altered functions: {rej} rejected')
for k in kept: print('  accepted:', *k)
