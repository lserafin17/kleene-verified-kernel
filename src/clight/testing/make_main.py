# SPDX-License-Identifier: Apache-2.0
"""Adds a main to the printed C files, with the same input and output format as tests*.rs."""
one='''
#include <stdio.h>
#include <string.h>
#include <stdlib.h>
static long long A(char *t) { return t[0]=='-' ? strtoll(t,0,10) : (long long)strtoull(t,0,10); }
int main(void) {
  char l[400], *t[8]; static uint64_t p, q; static long long n[8]; static char name[32];
  while (fgets(l, 400, stdin)) {
    int k = 0; for (char *x = strtok(l, " \\n"); x && k < 8; x = strtok(0, " \\n")) t[k++] = x;
    strcpy(name, t[0]); for (int i = 1; i < k; i++) n[i-1] = A(t[i]);
    p = q = 0; TWO(p = n[0]; q = n[1];)
    if (setjmp(jb)) { puts("panic"); continue; }
%s
    abort();
  }
}
'''
def c(name,ret,args,pre=''):
    f='%llu' if ret=='u' else '%lld'
    call=f'{name}_({args})'
    body=f'{call}; long long r = -1;' if ret=='v' else f'{"unsigned long long" if ret=="u" else "long long"} r = {call};'
    out='printf("%s %%llu%s\\n", r, (unsigned long long)p%s);'%(f,'' if S=='' else ' %llu','' if S=='' else ', (unsigned long long)q')
    return f'    if (!strcmp(name, "{name}")) {{ {pre}{body} {out} continue; }}'
import sys
sets={'':[c0 for c0 in [('mix','s','n[0],n[1],n[2],n[3]'),('sgn','s','n[0],n[1]'),('casts','s','n[0],n[1]'),('bools','s','n[0],n[1]'),('gcd','s','n[0],n[1]'),('fact','s','n[0]'),('sw','s','n[0],n[1]'),('bump','u','&p,n[1],n[2]','p = n[0]; ')]],
'2':[('pair','u','&p,n[2],n[3],&q'),('fact','u','n[2]'),('even','s','n[2]'),('odd','s','n[2]'),('fib','s','n[2]'),('ack','s','n[2],n[3]'),('egcd','s','n[2],n[3]'),('swap','v','&p,&q'),('sort2','s','&p,&q'),('count','s','&p,n[2]')],
'3':[('gcd','s','n[2],n[3]'),('tri','u','n[2]'),('swap','v','&p,&q'),('sort2','v','&p,&q'),('bump_n','v','&p,n[2]'),('clamp','s','n[2],n[3],n[4]'),('abs_diff','s','n[2],n[3]'),('pair','u','&p,n[2],n[3],&q'),('fact','u','n[2]'),('even','s','n[2]'),('odd','s','n[2]')]}
for S,fs in sets.items():
    open(f'm{S}.c','w').write(open(f'c{S}.c').read()+f'#define TWO(x) {"" if S=="" else "x"}\n'+one%'\n'.join(c(*f) for f in fs))

# Set 4: four cells, then the arguments; see testing/tests4.rs
T4 = dict(u8='uint8_t', u16='uint16_t', u32='uint32_t', u64='uint64_t', i8='int8_t', i16='int16_t', i32='int32_t', i64='int64_t')
def c4(name, elt, ret, args, out=None):
    """`elt`: element type of the array argument, if any; `ret`: 'v', 's' or 'u'"""
    arr = f'{T4[elt]} a[4]; for (int i = 0; i < 4; i++) a[i] = n[i]; ' if elt else ''
    call = f'{name}_({args})'
    res = {'v': f'{call}; printf("-1");', 's': f'printf("%lld", (long long){call});', 'u': f'printf("%llu", (unsigned long long){call});'}[ret]
    cells = ('for (int i = 0; i < 4; i++) printf(" %s", %sa[i]);' % (('%llu', '(unsigned long long)') if elt[0] == 'u' else ('%lld', '(long long)'))
             if out else 'for (int i = 1; i <= 4; i++) printf(" %s", t[i]);')
    return f'    if (!strcmp(name, "{name}")) {{ {arr}{res} {cells} puts(""); continue; }}'
F4 = ([c4('alloc', 'u64', 'u', 'a', 1), c4('free', 'u64', 'v', 'a, n[4]', 1), c4('is_used', 'u64', 's', 'a, n[4]'), c4('kmain', 'u64', 's', 'a', 1),
       c4('sh1', None, 's', 'n[4], n[5]'), c4('sh2', None, 's', 'n[4], n[5]'), c4('sh3', None, 's', 'n[4], n[5]'), c4('rotl', None, 'u', 'n[4], n[5]'),
       c4('ones', None, 'u', 'n[4]'), c4('sum', 'u8', 'u', 'a'), c4('rev', 'i32', 'v', 'a', 1), c4('fill', 'i16', 'v', 'a, n[4]', 1),
       c4('put', 'u64', 'u', 'a, n[4], n[5]', 1), c4('mv', 'u64', 'v', 'a, n[4], n[5]', 1)]
      + [c4('b_' + t, None, t[0].replace('i', 's'), 'n[4], n[5], n[6]') for t in T4])
open('m4.c', 'w').write(open('c4.c').read() + '#define TWO(x) \n' + one % '\n'.join(F4))

# Set 5: structures, declared here as ordinary C structures, so that the C compiler's layout is compared too; see testing/tests5.rs
S5 = '''
struct Kernel { uint32_t used; uint64_t map[4]; uint64_t table[512]; };
struct Inner { uint8_t a; uint32_t b; };
struct Mix { uint8_t f; struct Inner x; int16_t y; uint16_t r[3]; int64_t *p; int64_t z; };
'''
def k5(name, args):
    return (f'    if (!strcmp(name, "{name}")) {{ static struct Kernel k; memset(&k, 0, sizeof k); k.used = n[0]; for (int i = 0; i < 4; i++) k.map[i] = n[1+i]; '
            f'if ((uint64_t)n[5] < 512) k.table[n[5]] = n[6]; long long r = {name}_((void *)&k{args}); uint64_t c = 0; for (int i = 0; i < 512; i++) c += k.table[i] * (i + 1); '
            'printf("%lld %u %llu %llu %llu %llu %llu\\n", r, k.used, (unsigned long long)k.map[0], (unsigned long long)k.map[1], (unsigned long long)k.map[2], (unsigned long long)k.map[3], (unsigned long long)c); continue; }')
def m5(name, call):
    return (f'    if (!strcmp(name, "{name}")) {{ static int64_t t; static struct Mix m; t = n[7]; m = (struct Mix){{ n[0], {{ n[1], n[2] }}, n[3], {{ n[4], n[5], n[6] }}, &t, n[8] }}; '
            f'long long r = -1; {call}; printf("%lld %d %d %u %d %d %d %d %d %lld %lld\\n", r, m.f, m.x.a, m.x.b, m.y, m.r[0], m.r[1], m.r[2], m.p == &m.z, (long long)t, (long long)m.z); continue; }}')
F5 = [k5('map_page', ', n[5]'), k5('unmap_page', ', n[5]'), k5('kstart', ''),
      m5('total', 'r = total_((void *)&m)'), m5('outer', 'r = outer_((void *)&m, n[9])'), m5('put', 'put_((void *)&m, n[9], n[10])'),
      m5('follow', 'r = follow_((void *)&m, n[9])'), m5('redirect', 'redirect_((void *)&m)'), m5('field', '*(int64_t *)field_((void *)&m) = n[9]'),
      m5('bump', 'r = bump_((void *)&m.x, n[9])')]
open('m5.c', 'w').write(open('c5.c').read() + '#define TWO(x) \n' + S5 + (one % '\n'.join(F5)).replace('t[8]', 't[12]').replace('n[8]; static', 'n[12]; static').replace('k < 8', 'k < 12'))

# Set 6: enums; only functions with scalar arguments and results are called from here
F6 = [k5('call_map', ', n[5]'), k5('call_unmap', ', n[5]'), k5('kstart', ''),
      '    if (!strcmp(name, "cmd")) { static int64_t t; t = n[2]; long long r = cmd_(n[0], n[1], &t); printf("%lld %lld\\n", r, (long long)t); continue; }',
      '    if (!strcmp(name, "pair")) { printf("%llu\\n", (unsigned long long)pair_(n[0], n[1])); continue; }'] + [
      f'    if (!strcmp(name, "{f}")) {{ printf("%lld\\n", (long long){f}_(n[0], n[1])); continue; }}' for f in ('spread', 'chained', 'recur')]
open('m6.c', 'w').write(open('c6.c').read() + '#define TWO(x) \n' + S5 + (one % '\n'.join(F6)).replace('t[8]', 't[12]').replace('n[8]; static', 'n[12]; static').replace('k < 8', 'k < 12'))

# Set 8: locals in memory.  The frame is a static buffer, full of old data before every call (for `boot`, of zeros); every function called from here has one
def f8(name, args, frame=1):
    a = [f'n[{i}]' for i in range(args)] + ['(void *)frame'] * frame
    return f'    if (!strcmp(name, "{name}")) {{ static uint64_t frame[64]; memset(frame, {0 if name == "boot" else 0xA5}, sizeof frame); long long r = {name}_({", ".join(a)}); printf("%s\\n", SHOW(r)); continue; }}'
F8 = [f8('median', 3).replace('SHOW(r)', '(sprintf(l, "%llu", r), l)')] + [f8(*x).replace('SHOW(r)', '(sprintf(l, "%lld", r), l)') for x in
      [('reverse', 1), ('minus', 2), ('kstart', 0), ('boot', 0), ('rpn', 3), ('opts', 2), ('window', 4), ('after', 1), ('nest', 2), ('dflts', 1), ('points', 2), ('rounds', 1), ('lend', 3), ('results', 2)]]
open('m8.c', 'w').write(open('c8.c').read() + '#define TWO(x) \n' + one % '\n'.join(F8))

# Set 16: arrays of structures.  `fill` gets a table declared here as an ordinary C structure, so that the C compiler's layout is compared too
S16 = '''
struct Proc { uint8_t state; uint16_t parent; uint64_t root; uint64_t regs[4]; };
struct Table { struct Proc procs[8]; uint64_t cur; uint32_t live; };
static uint64_t sum(struct Table *t) {
  uint64_t s = t->cur * 3 + t->live;
  for (int i = 0; i < 8; i++) {
    struct Proc *p = &t->procs[i]; s = ((s * 31 + p->state + p->parent) * 7) ^ p->root;
    for (int r = 0; r < 4; r++) s = s * 5 + p->regs[r];
  }
  return s;
}
'''
def f16(name, args, fmt, frame=1): return f8(name, args, frame).replace('SHOW(r)', f'(sprintf(l, "{fmt}", r), l)').replace('frame[64]', 'frame[200]')
F16 = [f16('script', 3, '%llu'), f16('matrix', 3, '%llu'), f16('grid', 2, '%llu'), f16('list', 3, '%lld'), f16('boot', 0, '%lld'),
       '    if (!strcmp(name, "fill")) { static struct Table t; memset(&t, 0, sizeof t); fill_((void *)&t, n[0]); printf("%llu\\n", (unsigned long long)sum(&t)); continue; }']
open('m16.c', 'w').write(open('c16.c').read() + '#define TWO(x) \n' + S16 + one % '\n'.join(F16))
