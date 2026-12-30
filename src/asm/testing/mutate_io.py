# SPDX-License-Identifier: LicenseRef-INRIA-CompCert
# Altered versions, after compare_io.sh (from this directory): each change of one instruction in the assembly of set 18 should be noticed
# by the comparison, and each altered declaration or translator should be refused or noticed.
#   python3 mutate_io.py [how many altered assembly programs]
import random, re, subprocess, sys
random.seed(int(sys.argv[2]) if len(sys.argv) > 2 else 1)
n = int(sys.argv[1]) if len(sys.argv) > 1 else 60
src = open('s18true.s').read().split('\n')
def variants(l):
    out = []
    for a, b in [('movsbl', 'movzbl'), ('movzbl', 'movsbl'), ('movswl', 'movzwl'), ('movzwl', 'movswl'), ('xorq', 'orq'), ('salq', 'shrq'),
                 ('addl', 'subl'), ('addq', 'subq'), ('subq', 'addq'), ('je', 'jne'), ('jne', 'je'), ('jl', 'jle'), ('jb', 'jbe'), ('jae', 'ja'), ('jge', 'jg'), ('sete', 'setne'), ('jbe', 'jb'), ('ja ', 'jae ')]:
        if re.match(r'\t' + a + r'\b' if a[-1] != ' ' else '\t' + a, l) and '%rsp' not in l:
            m = l.replace(a, b, 1)
            if m: out.append(m)
    if re.match(r'\tcall f\d+', l): out.append(re.sub(r'f(\d+)', lambda m: f'f{int(m[1]) + 1}', l)); out.append('\tnop')
    if re.match(r'\tmov[lq] ', l) and '%rsp' not in l: out.append('\tnop')
    m = re.search(r'\$(-?\d+)', l)
    if m and '%rsp' not in l: out.append(l.replace(m[0], f'${int(m[1]) + 1}', 1))
    return out
cs = [(i, v) for i, l in enumerate(src) for v in variants(l)]
picked = random.sample(cs, min(n, len(cs)))
rust = open('rust18.out').read()
seen, missed = 0, []
for i, v in picked:
    t = src[:]; t[i] = v
    open('mut.s', 'w').write('\n'.join(t))
    if subprocess.run('gcc -O1 -w -o xmut h18.c mut.s', shell=True, capture_output=True).returncode: seen += 1; continue
    try: r = subprocess.run('./xmut < inputs18.txt', shell=True, capture_output=True, timeout=10).stdout.decode(errors='replace')
    except subprocess.TimeoutExpired: r = ''
    if r != rust: seen += 1
    else: missed.append((i + 1, src[i].strip(), v.strip()))
print(f'{len(picked)} of {len(cs)} altered assembly programs: {seen} noticed')
for m in missed: print('  not noticed: line %d: %s  ->  %s' % m)
# declarations that don't fit
p = open('P18.lean').read()
for what, a, b in [('dev_read answers i32', '⟨"dev_read", [], .int u32⟩', '⟨"dev_read", [], .int i32⟩'), ('a8 takes u8', '⟨"a8", [.int i8]', '⟨"a8", [.int u8]'), ('two without its last argument', '[.int i16, .int u64, .int u8]', '[.int i16, .int u64]'),
                   ('flag answers', '⟨"flag", [.bool, .int u16], .unit⟩', '⟨"flag", [.bool, .int u16], .int u8⟩'), ('b64 not declared', '⟨"b64", [.int u64], .int u64⟩', '⟨"c64", [.int u64], .int u64⟩')]:
    assert p.count(a) == 1, a
    open('Pmut.lean', 'w').write(p.replace(a, b))
    r = subprocess.run('cd .. && lake env lean --run testing/Pmut.lean c', shell=True, capture_output=True)
    print(f'declaration altered ({what}):', 'refused' if b'not translated' in r.stderr else 'NOT REFUSED')
