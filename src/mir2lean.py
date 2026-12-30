# SPDX-License-Identifier: Apache-2.0
"""mir2lean: translate a small subset of rustc's textual MIR to Core MIR (Lean).
Usage: python3 mir2lean.py [--structs=FILE.rs] [--module=NAME] [--types] [--places=NAME] [--boot=ENTRY] file.mir [function ...]
With --structs, the definitions of structures and enums are read from the Rust source.  A structure with a
single scalar field counts as that scalar, an enum without fields as its discriminant.  Other structures must
be `repr(C)` where they are in memory.  Other enums are held by value as discriminant and fields; in memory they
take one cell for the discriminant, then one for each field of each variant (our own layout, not rustc's).
A local whose address is taken, or that a register can't hold (arrays), lives in memory: in the FRAME of its
function, a structure that holds these locals and the frames of the functions it calls.  A pointer to the frame is
an extra last argument.  A frame exists once, so recursion is refused where it needs one.  See claude/locals.md.
`branch` and `from_residual` of `Result`, which `?` uses, are translated here rather than called, and so are
`is_some`, `is_none`, `is_ok`, `is_err`, `unwrap`, `expect`, `take`, `mem::replace` and `mem::swap`.
Methods get names like `Stack.push`; this needs --structs, because MIR names them by their place in the source.
With --module, also emits a module in which the listed functions can call each other.
With --types as well, also emits NAMET: the same module with the types of all locals, for clight/.
With --places=NAME, also emits the module before its locals were placed in frames (see Places.lean), as NAME, and the
places as NAME.layout; `place NAME.layout NAME = ...` can then be checked in Lean.  StorageLive and StorageDead count there.
With --boot=ENTRY, the module gets a function `boot` that calls ENTRY with static memory, frame included.
UNVERIFIED and trusted, like the parser in front of a verified compiler. Anything it does not
recognise is an error, never silently skipped. Expects panic=abort and debug-assertions=off."""
import re, sys
INTS = {'u8','u16','u32','u64','usize','i8','i16','i32','i64','isize'}
OPS = dict(Add='add',Sub='sub',Mul='mul',Div='div',Rem='rem',Eq='eq',Ne='ne',Lt='lt',Le='le',Gt='gt',
           Ge='ge',BitAnd='and',BitOr='or',BitXor='xor',Shl='shl',Shr='shr')
PTR = r'^(\*mut |\*const |&mut |&)'
def bits(t): return 64 if t.endswith('size') else int(t[1:])
def split(s):
    out, d, cur = [], 0, ''
    for ch in s:
        if ch in '([<{': d += 1
        if ch in ')]>}': d -= 1
        if ch == ',' and d == 0: out.append(cur.strip()); cur = ''
        else: cur += ch
    return out + ([cur.strip()] if cur.strip() else [])
SOURCE = []    # lines of the Rust source
class Src(str):
    """a statement or terminator; `src` is what it was before the locals were placed (None: nothing)"""
    def __new__(cls, s, src, room=0): x = str.__new__(cls, s); x.src, x.room = src, room; return x
def src(x): return x.src if isinstance(x, Src) else x
FRAMES = {}    # function -> types in its frame: locals in memory, then `Frame(g)` for the functions g it calls
STRUCTS = {}   # name -> types of the fields
REPRC = set()  # those with C's layout
ENUMS = {}     # name -> (type of the discriminant, [(variant, discriminant, types of the fields)], has a repr)
def load_structs(path):
    src = re.sub(r'//[^\n]*', '', open(path).read()); SOURCE[:] = src.split('\n')
    for m in re.finditer(r'((?:#\[[^\]]*\]\s*)*)(?:pub )?struct (\w+)\s*(?:\{(.*?)\}|\((.*?)\);)', src, re.S):
        named = m[3] is not None
        STRUCTS[m[2]] = [re.sub(r'^(?:pub )?' + (r'\w+: *' if named else ''), '', x) for x in split(' '.join((m[3] if named else m[4]).split()))]
        if 'repr(C)' in m[1]: REPRC.add(m[2])
    for m in re.finditer(r'((?:#\[[^\]]*\]\s*)*)(?:pub )?enum (\w+)\s*(\{)', src):
        e, d, vs = closing(src, m.start(3)), 0, []
        for v in split(' '.join(src[m.end(3):e].split())):
            k = re.fullmatch(r'(\w+)(?: *\((.*)\)| *\{(.*)\})?(?: *= *(-?\d+))?', v)
            if not k: raise SystemExit(f'enum {m[2]}: unsupported variant {v}')
            if k[4]: d = int(k[4])
            fs = split(k[2] or '') + [re.sub(r'^\w+: *', '', x) for x in split(k[3] or '')]
            vs.append((k[1], d, fs)); d += 1
        r = re.search(r'repr\(([ui]\w+)\)', m[1])
        if 'repr(C)' in m[1]: raise SystemExit(f'enum {m[2]}: repr(C) is not supported')
        ENUMS[m[2]] = (r[1] if r else 'isize', vs, bool(r))
def variants(t):
    """for a type that is held by value as discriminant and fields: (type of the discriminant, variants)"""
    if m := re.fullmatch(r'Option<(.*)>', t): return 'isize', [('None', 0, []), ('Some', 1, [m[1]])]
    if m := re.fullmatch(r'Result<(.*)>', t):
        a = split(m[1])
        if len(a) == 2: return 'isize', [('Ok', 0, [a[0]]), ('Err', 1, [a[1]])]
    if m := re.fullmatch(r'ControlFlow<(.*)>', t):
        a = split(m[1]) + ['()']; return 'isize', [('Continue', 0, [a[1]]), ('Break', 1, [a[0]])]
    if t in ENUMS and not clike(t): return ENUMS[t][:2]
    if t in STRUCTS and not newtype(t): return 'isize', [('', 0, STRUCTS[t])]
    if t.startswith('(') and t != '()' and not re.fullmatch(r'\((\w+), bool\)', t): return 'isize', [('', 0, split(t[1:-1]))]
def clike(t): return t in ENUMS and all(not fs for _, _, fs in ENUMS[t][1])
def slot(fs, k):
    """position of field `k` among the fields that aren't `()`"""
    return sum(x != '()' for x in fs[:k])
def newtype(t): return t in STRUCTS and len(STRUCTS[t]) == 1 and scalar(STRUCTS[t][0])
def scalar(t): return t in INTS or t == 'bool' or bool(re.match(PTR, t)) or newtype(t) or clike(t)
def valty(t):
    """can a local hold it by value?"""
    v = variants(t)
    return scalar(t) or t in ('()', '!') or bool(re.fullmatch(r'\((\w+), bool\)', t)) or bool(v) and all(x == '()' or scalar(x) for _, _, fs in v[1] for x in fs)
def fields(t):
    """types of the fields of a structure, tuple or frame"""
    if m := re.fullmatch(r'Frame\((.*)\)', t): return FRAMES[m[1]]
    if t in STRUCTS: return STRUCTS[t]
    if t.startswith('(') and t != '()' and not re.fullmatch(r'\((\w+), bool\)', t): return split(t[1:-1])
def places(t):
    """for a type that is held by value, but not a scalar: for each variant its discriminant and the cells and types of its fields in memory"""
    if fs := fields(t): return [(0, [(sum(map(cells, fs[:k])), x) for k, x in enumerate(fs)])]
    out, n = [], 1
    for _, d, fs in variants(t)[1]:
        fs = [x for x in fs if x != '()']; out.append((d, [(n + k, x) for k, x in enumerate(fs)])); n += len(fs)
    return out
def cells(t):
    """how many cells of the Core MIR memory a `t` takes"""
    if t == '()': return 0
    if t.startswith('Frame('): return sum(map(cells, fields(t)))
    if clike(t) and not ENUMS[t][2]: raise SystemExit(f'enum {t} in memory: needs repr(u8) or similar')
    if scalar(t): return 1
    if m := re.fullmatch(r'\[(.+); (\d+)\]', t):
        return int(m[2]) * cells(m[1])
    if t in STRUCTS:
        if t not in REPRC: raise SystemExit(f'struct {t} in memory: needs repr(C)')
        return sum(map(cells, STRUCTS[t]))
    if (fs := fields(t)) and all(map(scalar, fs)): return len(fs)
    if not fs and valty(t): return 1 + sum(len(fs) for _, fs in places(t))
    raise SystemExit(f'unsupported field type {t}')
def closing(l, i):
    """the position of the parenthesis that closes the one at position i"""
    d = 0
    for j in range(i, len(l)):
        d += (l[j] in '([{') - (l[j] in ')]}')
        if d == 0: return j
    return -1
CALL = r'_\d+ = (\w+(?:::\w+)?)\('
def analyse(ms, names):
    """fills FRAMES for the functions `names`"""
    mem, calls = {}, {}
    for n in names:
        sig, ret, body = ms[n][2], ms[n][3], ms[n][4]
        ty = {int(m[1]): m[2] for m in re.finditer(r'let (?:mut )?_(\d+): ([^\n]+);', body)}
        ps = [re.fullmatch(r'_\d+: (.*)', a)[1] for a in split(sig)]
        ty |= {0: ret} | dict(enumerate(ps, 1))
        for t in ps + [ret]:
            if not valty(t): raise SystemExit(f'{n}: a {t} by value as argument or result is not supported')
        # `&_3`, `&mut (_3.1: T)` and so on; there is a star before the local if the place is behind a pointer
        taken = {int(m[1]) for m in re.finditer(r'= &(?:mut |raw mut |raw const )?\(*_(\d+)', body)}
        mem[n] = {x: ty[x] for x in sorted(ty) if x in taken or not valty(ty[x])}
        if any(cells(t) == 0 for t in mem[n].values()): raise SystemExit(f'{n}: a reference to `()` is not supported')
        calls[n] = list(dict.fromkeys(c.replace('::', '.') for c in re.findall(CALL, body) if c.replace('::', '.') in names))
    need = {n for n in names if mem[n]}
    while more := {n for n in names if n not in need and need & set(calls[n])}: need |= more
    done = set()
    def visit(n, path):
        if n in path: raise SystemExit(f'{n}: recursion with locals in memory is not supported')
        if n in done: return
        for c in calls[n]:
            if c in need: visit(c, path + [n])
        done.add(n); FRAMES[n] = list(mem[n].values()) + [f'Frame({c})' for c in calls[n] if c in need]
    for n in names:
        if n in need: visit(n, [])
    return mem
class Fn:
    def __init__(self, name, sig, body, known=(), mem={}):
        self.name, self.ty, self.known = name, {}, set(known)
        args, ret = sig
        for a in split(args):
            m = re.fullmatch(r'_(\d+): (.*)', a); self.ty[int(m[1])] = m[2]
        self.nargs = n = len(self.ty); self.ty[0] = ret
        if name in FRAMES:
            # the frame is argument n + 1, so the numbers of the other locals move up by one
            body = re.sub(r'(?<!\w)_(\d+)\b', lambda m: f'_{int(m[1]) + (int(m[1]) > n)}', body)
            mem = {x + (x > n): t for x, t in mem.items()}
            self.nargs = self.fp = n + 1; self.ty[n + 1] = f'*mut Frame({name})'
        for m in re.finditer(r'let (?:mut )?_(\d+): ([^\n]+);', body): self.ty[int(m[1])] = m[2]
        self.live = {x: not re.search(rf'StorageLive\(_{x}\)', body) for x in mem}   # there from the start?
        self.mem = mem   # the locals that live in the frame; under their own numbers they hold nothing
        for x in mem:
            if x > self.nargs: self.ty[x] = '()'
        self.fresh, self.pre = max(self.ty), []
        for x in mem:
            if 0 < x < self.nargs: self.storev(self.addr(x), x)
        self.blocks, self.extra = [], []
        bs = list(re.finditer(r'bb(\d+): \{\n(.*?)\n    \}', body, re.S))
        self.count = len(bs)
        for i, m in enumerate(bs):
            assert int(m[1]) == i
            self.blocks.append(self.block([l.strip() for l in m[2].split('\n') if l.strip()]))
        self.blocks += self.extra
    def err(self, l): raise SystemExit(f'{self.name}: unsupported MIR: {l}')
    def new(self, ty, rv):
        """a fresh local of type `ty`, set to `rv` before the current statement"""
        self.fresh += 1; self.ty[self.fresh] = ty
        self.pre.append(f'.set {self.fresh} ({rv})'); return self.fresh
    # Locals in memory.  An entry of `self.pre` is a statement, or a branch: a scrutinee and for each discriminant
    # the statements to execute; afterwards the code goes on.
    def reserve(self, ty): self.fresh += 1; self.ty[self.fresh] = ty; return self.fresh
    def at(self, q, c, t):
        """the part of type `t` at cell `c` of the place `q`"""
        return self.new(f'*mut {t}', f'.field {q[0]} {c}'), t
    def addr(self, x):
        k = list(self.mem).index(x)
        y = self.at((self.fp, ''), sum(map(cells, FRAMES[self.name][:k])), self.mem[x])
        self.pre[-1] = Src(self.pre[-1], f'.addr {y[0]} {k}'); return y
    def index(self, q, i):
        return self.element(q, f'.const (.int ({i}))')
    def element(self, q, i):
        """the element of the array at `q` whose index is the operand `i`"""
        e, n = re.fullmatch(r'\[(.+); (\d+)\]', q[1]).groups()
        return self.new(f'*mut {e}', f'.elem {q[0]} ({i}) {n}' if scalar(e) else f'.elemK {q[0]} ({i}) {n} {cells(e)}'), e
    def branch(self, t, d, arm):
        """does `arm(discriminant, fields)` for the variant that is present; `d` is a local with the discriminant"""
        arms = []
        for v, fs in places(t):
            keep, self.pre = self.pre, []
            arm(v, fs); arms.append((v, self.pre)); self.pre = keep
        self.pre.append((d, arms))
    def tag(self, q): return self.new(variants(q[1])[0], f'.load {self.at(q, 0, variants(q[1])[0])[0]}')
    def loadv(self, q, x=None):
        """sets local `x`, or a fresh one, to the value at `q`"""
        if x is None: x = self.reserve(q[1])
        if scalar(q[1]): self.pre.append(f'.set {x} (.load {q[0]})'); return x
        if not valty(q[1]): self.err(f'{q[1]} by value')
        def arm(d, fs):
            os = [self.new(t, f'.load {self.at(q, c, t)[0]}') for c, t in fs]
            self.pre.append(f'.set {x} (.mk ({d}) [{", ".join(f".copy {o}" for o in os)}])')
        if fields(q[1]): arm(*places(q[1])[0])
        else: self.branch(q[1], self.tag(q), arm)
        return x
    def storev(self, q, x):
        """stores the value of local `x` at `q`"""
        if scalar(q[1]): self.pre.append(f'.store {q[0]} (.copy {x})'); return
        def arm(d, fs):
            if not fields(q[1]): self.pre.append(f'.store {self.at(q, 0, variants(q[1])[0])[0]} (.const (.int ({d})))')
            for k, (c, t) in enumerate(fs): self.pre.append(f'.store {self.at(q, c, t)[0]} (.vfld {x} {d} {k})')
        if fields(q[1]): arm(*places(q[1])[0])
        else: self.branch(q[1], self.new(variants(q[1])[0], f'.disc {x}'), arm)
    def copyv(self, q, r):
        """copies from the place `r` to the place `q`, cell by cell"""
        if scalar(q[1]): self.pre.append(f'.store {q[0]} (.copy {self.loadv(r)})')
        elif m := re.fullmatch(r'\[.+; (\d+)\]', q[1]):
            if int(m[1]) > 64: self.err(f'copy of {q[1]}')
            for i in range(int(m[1])): self.copyv(self.index(q, i), self.index(r, i))
        elif fs := fields(q[1]):
            for k, t in enumerate(fs):
                c = sum(map(cells, fs[:k])); self.copyv(self.at(q, c, t), self.at(r, c, t))
        else:
            def arm(d, fs):
                self.pre.append(f'.store {self.at(q, 0, variants(q[1])[0])[0]} (.const (.int ({d})))')
                for c, t in fs: self.copyv(self.at(q, c, t), self.at(r, c, t))
            self.branch(q[1], self.tag(r), arm)
    def fill(self, q, r, root):
        """`q = r`, where `q` is a place in memory for something that is not a scalar; `root` is the local that `q` was reached from"""
        r = r.removeprefix('no_retag '); t = q[1]
        def later(o, u):
            """evaluates an operand now, and says how to store it later"""
            if scalar(u): v = self.opnd(o)[0]; return lambda p: self.pre.append(f'.store {p[0]} ({v})')
            if root in re.findall(r'(?<!\w)_\d+', o): self.err(f'{r}: may overlap')   # might overwrite what it reads
            return lambda p: self.fill(p, o, root)
        if m := re.fullmatch(r'(?:copy|move) (.*)', r):
            if s := self.place(m[1]):
                if s[1] != t: self.err(f'{r} to {t}')
                return self.copyv(q, s)
            o, u = self.opnd(r)
            if u != t: self.err(f'{r} to {t}')
            return self.storev(q, re.fullmatch(r'\.copy (\d+)', o)[1])
        if a := re.fullmatch(r'\[(.+); (\d+)\]', t):
            n = int(a[2])
            if m := re.fullmatch(r'\[(.*); (\d+)\]', r): os = [later(m[1], a[1])] * n
            elif r[0] == '[': os = [later(o, a[1]) for o in split(r[1:-1])]
            else: self.err(r)
            if n > 64 or len(os) != n: self.err(f'{r} to {t}')
            for i, o in enumerate(os): o(self.index(q, i))
            return
        m = self.parts(r, t)
        if not m: self.err(f'{r} to {t}')
        d, os, fs = m
        [ps] = [ps for e, ps in places(t) if e == d]
        os = [later(o, u) for o, u in zip(os, fs) if u != '()']
        if not fields(t): self.pre.append(f'.store {self.at(q, 0, variants(t)[0])[0]} (.const (.int ({d})))')
        for o, (c, u) in zip(os, [p for p in ps if p[1] != '()']): o(self.at(q, c, u))
    def label(self, ss, t):
        """a new block"""
        b = self.count + len(self.extra); self.extra.append(None)
        self.extra[b - self.count] = self.finish(ss, t); return b
    def finish(self, ss, t):
        """a block; the code after a branch becomes a block of its own, and so does each arm"""
        for i, b in enumerate(ss):
            if not isinstance(b, str):
                j = self.label(ss[i+1:], t)
                arms = [(d, self.label(a, f'.goto {j}')) for d, a in b[1]]
                ss, t = ss[:i], f'.switch (.copy {b[0]}) [{", ".join(f"({d}, {l})" for d, l in arms)}] none'
                break
        x = Src(f'([{", ".join(filter(None, ss))}],\n    {t})', None)
        x.src = f'([{", ".join(filter(None, map(src, ss)))}],\n    {src(t)}, {t.room if isinstance(t, Src) else 0})'
        return x
    def root(self, l):
        """the local in memory that the place `l` is part of, if any"""
        m = re.match(r'\(*_(\d+)', l)
        return int(m[1]) if m and int(m[1]) in self.mem else None
    def place(self, l):
        """a place in memory: returns (local holding its address, type), or None.  Handles `(*P)`,
        `P[i]` and `(P.k: T)`, nested in any way"""
        if m := re.fullmatch(r'_(\d+)', l): return self.addr(int(m[1])) if int(m[1]) in self.mem else None
        if m := re.fullmatch(r'\(\*_(\d+)\)', l):
            if int(m[1]) in self.mem: t = self.mem[int(m[1])]; return self.loadv(self.addr(int(m[1]))), re.sub(PTR, '', t)
            return int(m[1]), re.sub(PTR, '', self.ty[int(m[1])])
        if l.startswith('(*') and closing(l, 0) == len(l) - 1:
            if not (q := self.place(l[2:-1])):
                if not l.startswith('(*('): return None
                o, t = self.opnd('copy ' + l[2:-1])   # a pointer in a field of a local
                return self.new(t, f'.use ({o})'), re.sub(PTR, '', t)
            return self.new(q[1], f'.load {q[0]}'), re.sub(PTR, '', q[1])
        if (m := re.fullmatch(r'(.*)\[(?:_(\d+)|(\d+) of \d+)\]', l)) and (q := self.place(m[1])):
            if not re.fullmatch(r'\[(.+); (\d+)\]', q[1]) or m[2] and int(m[2]) in self.mem: self.err(f'{l} with {q[1]}')
            return self.element(q, f'.copy {m[2]}' if m[2] else f'.const (.int ({m[3]}))')
        if re.match(r'\((\(|_)', l) and closing(l, 0) == len(l) - 1:
            e = closing(l, 1) if l[1] == '(' else re.match(r'\(_\d+', l).end() - 1
            while l[e+1] == '[': e = l.index(']', e + 2)
            m = re.fullmatch(r'\.(\d+): (.*)', l[e+1:-1])
            v = re.fullmatch(r'\((.*) as (\w+)\)', l[1:e+1])
            if not m or not (q := self.place(v[1] if v else l[1:e+1])): return None
            if v:
                [i] = [i for i, x in enumerate(variants(q[1])[1]) if x[0] == v[2]]
                fs = variants(q[1])[1][i][2]
                if fs[int(m[1])] != m[2] or m[2] == '()': self.err(f'{l} with {q[1]}')
                return self.at(q, *places(q[1])[i][1][slot(fs, int(m[1]))])
            k, fs = int(m[1]), fields(q[1])
            cells(q[1])
            if not fs or k >= len(fs) or fs[k] != m[2]: self.err(f'{l} with {q[1]}')
            if newtype(q[1]): return q[0], m[2]
            return self.new(f'*mut {m[2]}', f'.field {q[0]} {sum(map(cells, fs[:k]))}'), m[2]
    def opnd(self, o):
        """returns (lean, type)"""
        o = o.removeprefix('no_retag ')
        if (m := re.fullmatch(r'(?:copy|move) _(\d+)', o)) and int(m[1]) not in self.mem: return f'.copy {m[1]}', self.ty[int(m[1])]
        if (m := re.fullmatch(r'(?:copy|move) ([(_].*)', o)) and (q := self.place(m[1])):
            # a read through a pointer inside an operation: load into a fresh local first
            x = self.loadv(q)
            return f'.copy {x}', q[1]
        if (m := re.fullmatch(r'(?:copy|move) \(_(\d+)\.0: (.*)\)', o)) and newtype(self.ty[int(m[1])]):
            return f'.copy {m[1]}', m[2]
        if m := re.fullmatch(r'(?:copy|move) \((?:_(\d+)|\(_(\d+) as (\w+)\))\.(\d+): (.*)\)', o):
            n = int(m[1] or m[2]); v = variants(self.ty[n])
            if v:
                [(_, d, fs)] = [x for x in v[1] if x[0] == (m[3] or '')]
                if fs[int(m[4])] != m[5]: self.err(f'{o} with {self.ty[n]}')
                if m[5] == '()': return '.const .unit', '()'
                return f'.vfld {n} {d} {slot(fs, int(m[4]))}', m[5]
        if m := re.fullmatch(r'(?:copy|move) \((\(\(_\d+ as \w+\)\.\d+: (\w+)\))\.0: (.*)\)', o):
            if newtype(m[2]): return self.opnd('copy ' + m[1])[0], m[3]
        if m := re.fullmatch(r'(?:copy|move) \(_(\d+)\.([01]): (\w+)\)', o):
            return f'.fld {m[1]} {"true" if m[2]=="1" else "false"}', m[3]
        if m := re.fullmatch(r'const (-?\d+)_(\w+)', o):
            if m[2] in INTS: return f'.const (.int ({m[1]}))', m[2]
        if m := re.fullmatch(r'const (\w+)::(MIN|MAX)', o):
            t = m[1]; b = bits(t)
            v = (0 if m[2]=='MIN' else 2**b-1) if t[0]=='u' else (-2**(b-1) if m[2]=='MIN' else 2**(b-1)-1)
            return f'.const (.int ({v}))', t
        if m := re.fullmatch(r'const (true|false)', o): return f'.const (.bool {m[1]})', 'bool'
        if o == 'const ()': return '.const .unit', '()'
        self.err(o)
    def mk(self, r, t):
        """`r` builds a value of type `t`: a variant, a structure or a tuple"""
        r = r.removeprefix('const ')
        if clike(t) and (m := re.fullmatch(r'\w+::(\w+)', r)):
            for v, d, _ in ENUMS[t][1]:
                if v == m[1]: return f'.use (.const (.int ({d})))'
        if p := self.parts(r, t): return self.build(p[0], [self.opnd(o) for o in p[1]], p[2], r)
    def parts(self, r, t):
        """if `r` builds a value of type `t` from operands: discriminant, operands, types of the fields"""
        r = r.removeprefix('const ')
        if not (vs := variants(t)): return None
        if vs[1][0][0] == '': m = re.fullmatch(r'()(?:\w+(?= \{))?(?:\((.*?),?\)| \{ (.*) \})', r)
        else: m = re.fullmatch(r'\w+(?:::<.*>)?::(\w+)(?:\((.*)\)| \{ (.*) \})?', r)
        for v, d, fs in vs[1] if m else []:
            if v == m[1]:
                os = split(m[2] or '') + [re.sub(r'^\w+: ', '', x) for x in split(m[3] or '')]
                if len(os) != len(fs): self.err(r)
                return d, os, fs
    def build(self, d, os, fs, r):
        for (_, a), b in zip(os, fs):
            if a != b or b != '()' and not scalar(b): self.err(f'{r}: field of type {b}')
        return f'.mk ({d}) [{", ".join(o for o, a in os if a != "()")}]'
    def setfld(self, l, r):
        """`l = r`, where `l` is a field of a local that is held by value: build the value again"""
        m = re.fullmatch(r'\((?:_(\d+)|\(_(\d+) as (\w+)\))\.(\d+): (.*)\)', l)
        n = int(m[1] or m[2]) if m else 0
        if not m or not (vs := variants(self.ty[n])): self.err(l)
        [(_, d, fs)] = [x for x in vs[1] if x[0] == (m[3] or '')]
        x = self.new(m[5], self.rv(r, m[5]))
        os = [(f'.copy {x}', m[5]) if k == int(m[4]) else (f'.vfld {n} {d} {slot(fs, k)}', t) for k, t in enumerate(fs)]
        return f'.set {n} (.use (.copy {self.new(self.ty[n], self.build(d, os, fs, l))}))'
    def rv(self, r, t=''):
        r = r.removeprefix('no_retag ')
        if m := re.fullmatch(r'discriminant\((.*)\)', r):
            if q := self.place(m[1]):
                if clike(q[1]): cells(q[1]); return f'.load {q[0]}'
                if not fields(q[1]) and variants(q[1]): return f'.load {self.at(q, 0, variants(q[1])[0])[0]}'
            elif x := re.fullmatch(r'_(\d+)', m[1]):
                if clike(self.ty[int(x[1])]): return f'.use (.copy {x[1]})'
                if variants(self.ty[int(x[1])]): return f'.disc {x[1]}'
            elif m[1].startswith('('):
                o, t = self.opnd('copy ' + m[1])
                if clike(t): return f'.use ({o})'
            self.err(r)
        if t and (b := self.mk(r, t)): return b
        if (m := re.fullmatch(r'(?:copy|move) ([(_].*)', r)) and (q := self.place(m[1])):
            return f'.load {q[0]}' if scalar(q[1]) else f'.use (.copy {self.loadv(q)})'
        if (m := re.fullmatch(r'&(?:mut |raw mut |raw const )?([(_].*)', r)) and (q := self.place(m[1])):
            return f'.use (.copy {q[0]})'
        if m := re.fullmatch(r'(.*) as (\w+) \(IntToInt\)', r):
            if m[2] in INTS: return f'.cast {m[2]} ({self.opnd(m[1])[0]})'
        if m := re.fullmatch(r'Not\((.*)\)', r):
            o, t = self.opnd(m[1])
            if t == 'bool': return f'.not ({o})'
            if t in INTS: return f'.bin .xor {t} ({o}) (.const (.int ({-1 if t[0] == "i" else 2**bits(t) - 1})))'
        if m := re.fullmatch(r'Neg\((.*)\)', r):
            o, t = self.opnd(m[1])
            if t in INTS: return f'.bin .sub {t} (.const (.int 0)) ({o})'
        if (m := re.fullmatch(r'(\w+)\((.*)\)', r)) and newtype(m[1]): return f'.use ({self.opnd(m[2])[0]})'
        if m := re.fullmatch(r'(\w+?)(WithOverflow)?\((.*)\)', r):
            if m[1] in OPS:
                (a, t), (b, _) = [self.opnd(x) for x in split(m[3])]
                if t in INTS or t == 'bool' or t.startswith('*'):
                    if t not in INTS and m[1] in ('Shl', 'Shr'): self.err(r)
                    return f'.{"ovf" if m[2] else "bin"} .{OPS[m[1]]} {t if t in INTS else "u8"} ({a}) ({b})'
        return f'.use ({self.opnd(r)[0]})'
    def elty(self, l):
        """the type of what the place `l` holds"""
        keep = self.fresh, self.pre
        self.pre = []
        q = self.place(l)
        if not q: self.err(l)
        for x in range(keep[0] + 1, self.fresh + 1): del self.ty[x]
        self.fresh, self.pre = keep
        return q[1]
    def stmt(self, l):
        if m := re.fullmatch(r'Storage(Live|Dead)\(_(\d+)\);', l):
            x = int(m[2])
            return Src('', f'.{"live" if m[1] == "Live" else "gone"} {list(self.mem).index(x)}') if x in self.mem else f'.dead {x}'
        if (m := re.fullmatch(r'_(\d+) = const ".*";', l)) and self.ty[int(m[1])].endswith('str'):
            self.ty[int(m[1])] = '()'; return f'.set {m[1]} (.use (.const .unit))'   # the message of `expect`
        if (m := re.fullmatch(r'([(_].*?) = (.*);', l)) and self.root(m[1]) is not None or m and '(*' in m[1]:
            t = self.elty(m[1])
            if not scalar(t):
                self.fill(self.place(m[1]), m[2], re.search(r'_\d+', m[1])[0]); return None
        if (m := re.fullmatch(r'(_\d+(?:\[.*?\])?) = (.*);', l)) and self.root(m[1]) is not None:
            x = self.new(t, self.rv(m[2], t)); self.pre.append(f'.store {self.place(m[1])[0]} (.copy {x})'); return None
        if m := re.fullmatch(r'_(\d+) = (.*);', l): return f'.set {m[1]} ({self.rv(m[2], self.ty[int(m[1])])})'
        if m := re.fullmatch(r'(\(.*?) = (.*);', l):
            if re.match(r'\((?:_|\(_)', m[1]) and self.root(m[1]) is None: return self.setfld(m[1], m[2])
            if re.match(r'\w+\(|&|.* as |\w+::', m[2]): v = f'.copy {self.new(self.elty(m[1]), self.rv(m[2], self.elty(m[1])))}'
            else: v = self.opnd(m[2])[0]
            q = self.place(m[1])
            if not q: self.err(l)
            return f'.store {q[0]} ({v})'
        self.err(l)
    def block(self, ls):
        ss, t = [], ls[-1]
        for l in ls[:-1]:
            x = self.stmt(l); ss += self.pre + ([x] if x is not None else []); self.pre = []
        if t == 'return;':
            if 0 in self.mem: self.loadv(self.addr(0), 0)
            tt = '.ret'
        elif t == 'unreachable;': tt = '.unreachable'
        elif m := re.fullmatch(r'goto -> bb(\d+);', t): tt = f'.goto {m[1]}'
        elif m := re.fullmatch(r'switchInt\((.*)\) -> \[(.*)\];', t):
            ts = [x.split(': ') for x in split(m[2])]
            oth = [b for a, b in ts if a == 'otherwise']
            o, ty = self.opnd(m[1])
            n = bits(ty) if ty in INTS else 0
            def key(a):  # rustc prints targets as unsigned bit patterns
                a = int(a); return a - 2**n if ty[0] == 'i' and a >= 2**(n-1) else a
            tt = (f'.switch ({o}) [' + ', '.join(f'({key(a)}, {b[2:]})' for a, b in ts if a != 'otherwise')
                  + '] ' + (f'(some {oth[0][2:]})' if oth else 'none'))
        elif m := re.fullmatch(r'assert\((!?)([^"]*?), ".*"(?:, .*)?\) -> \[success: bb(\d+), unwind \w+\];', t):
            tt = f'.assert ({self.opnd(m[2])[0]}) {"false" if m[1] else "true"} {m[3]}'
        elif m := re.fullmatch(r'_(\d+) = core::num::<impl (\w+)>::wrapping_(add|sub|mul)\((.*)\) -> \[return: bb(\d+), unwind \w+\];', t):
            a, b = [self.opnd(x)[0] for x in split(m[4])]
            ss += self.pre; self.pre = []
            ss.append(f'.set {m[1]} (.bin .{m[3]} {m[2]} ({a}) ({b}))'); tt = f'.goto {m[5]}'
        elif m := re.fullmatch(r'_(\d+) = <(Result<.*>) as (?:Try>::branch|FromResidual<(\w+)>>::from_residual)\((.*)\) -> \[return: bb(\d+), unwind \w+\];', t):
            # `branch` turns Ok(v) into Continue(v) and Err(e) into Break(e), which are represented alike
            o, ty = self.opnd(m[4]); e = variants(m[2])[1][1][2][0]
            d = self.ty[int(m[1])]
            if m[3] is None:
                if ty != m[2] or [x[1:] for x in variants(d)[1]] != [x[1:] for x in variants(ty)[1]]: self.err(t)
                v = f'.use ({o})'
            else:
                if d != m[2] or m[3] != e or ty != e: self.err(t)
                v = self.build(1, [(o, ty)], [e], t)
            ss += self.pre; self.pre = []
            ss.append(f'.set {m[1]} ({v})'); tt = f'.goto {m[5]}'
        elif m := re.fullmatch(r'_(\d+) = (?:Option|Result)::<.*>::(is_some|is_none|is_ok|is_err|unwrap|expect|take)\((.*)\) -> \[return: bb(\d+), unwind \w+\];', t):
            d, f, l = int(m[1]), m[2], int(m[4])
            o, ty = self.opnd(split(m[3])[0])
            x = int(re.fullmatch(r'\.copy (\d+)', o)[1])
            if f == 'take':
                q = x, re.sub(PTR, '', ty)
                if not q[1].startswith('Option<'): self.err(t)
                self.loadv(q, y := self.reserve(q[1])); self.fill(q, 'Option::None', ''); tt = self.result(d, y, l)
            elif f[:2] == 'is':
                q = x, re.sub(PTR, '', ty)
                want = {'is_some': 1, 'is_none': 0, 'is_ok': 0, 'is_err': 1}[f]
                tt = self.result(d, self.new('bool', f'.bin .eq isize (.copy {self.tag(q)}) (.const (.int ({want})))'), l)
            else:
                want = 1 if ty.startswith('Option<') else 0; fs = variants(ty)[1][want][2]
                b = self.new('bool', f'.bin .eq isize (.copy {self.new("isize", f".disc {x}")}) (.const (.int ({want})))')
                keep, self.pre = self.pre, []
                y = self.new(fs[0], f'.use (.vfld {x} {want} 0)') if fs[0] != '()' else self.new('()', '.use (.const .unit)')
                j = self.result(d, y, l); j = self.label(self.pre, j)
                self.pre = keep; tt = f'.assert (.copy {b}) true {j}'
        elif m := re.fullmatch(r'_(\d+) = (?:(?:std|core)::)?(?:mem::)?(replace|swap)::<(.*)>\((.*)\) -> \[return: bb(\d+), unwind \w+\];', t):
            d, l = int(m[1]), int(m[5])
            (a, ta), (b, tb) = [self.opnd(o) for o in split(m[4])]
            q = int(re.fullmatch(r'\.copy (\d+)', a)[1]), m[3]
            if re.sub(PTR, '', ta) != m[3] or re.sub(PTR, '', tb) != m[3]: self.err(t)
            y = self.loadv(q)
            if m[2] == 'swap':
                p = int(re.fullmatch(r'\.copy (\d+)', b)[1]), m[3]
                self.copyv(q, p); self.storev(p, y); tt = f'.goto {l}'
            else:
                if scalar(tb): self.pre.append(f'.store {q[0]} ({b})')
                else: self.storev(q, int(re.fullmatch(r'\.copy (\d+)', b)[1]))
                tt = self.result(d, y, l)
        elif m := re.fullmatch(r'_(\d+) = (\w+(?:::\w+)?)\((.*)\) -> \[return: bb(\d+), unwind \w+\];', t):
            d, f, l = int(m[1]), m[2].replace('::', '.'), int(m[4])
            r = self.mem.get(d, self.ty[d])
            if r not in INTS and r != '()':
                # only a function of the same file may return anything else: its body decides
                if f not in self.known: self.err(t)
                r = '()'
            os = [self.opnd(x)[0] for x in split(m[3])]; room, given = 0, list(os)
            if f in self.known and f in FRAMES:
                fs = FRAMES[self.name]; k = fs.index(f'Frame({f})')
                room = self.at((self.fp, ""), sum(map(cells, fs[:k])), fs[k])[0]
                self.pre[-1] = Src(self.pre[-1], None); os.append(f'.copy {room}')
            if d in self.mem:
                keep, self.pre = self.pre, []
                y = self.reserve(self.mem[d]); self.storev(self.addr(d), y)
                l = self.label(self.pre, f'.goto {l}'); self.pre = keep; d = y
            call = lambda os: f'.call "{f}" [{", ".join(os)}] {d} {"none" if r=="()" else f"(some {r})"} {l}'
            tt = Src(call(os), call(given), room)
        else: self.err(t)
        ss += self.pre; self.pre = []
        return self.finish(ss, tt)
    def result(self, d, y, l):
        """`_d = _y`, then jump to block `l`"""
        if d in self.mem: self.storev(self.addr(d), y)
        else: self.pre.append(f'.set {d} (.use (.copy {y}))')
        return f'.goto {l}'
    def lean(self):
        return f'/-- generated by mir2lean from `{self.name}` -/\ndef {self.name} : Prog := [\n  ' + ',\n  '.join(self.blocks) + ']\n'
def unplaced(name, fs):
    """the module before placing, and where everything goes"""
    out = ''.join(f'/-- generated by mir2lean from `{f.name}`, before its locals were placed -/\ndef {f.name}.src : List LBlock := [\n  '
                  + ',\n  '.join(map(src, f.blocks)) + ']\n\n' for f in fs)
    out += (f'/-- generated by mir2lean: function name, number of arguments, locals in memory (cells; there from the start?), body -/\ndef {name} : LModule := [\n  '
            + ',\n  '.join(f'("{f.name}", \u27e8{f.nargs - (f.name in FRAMES)}, [{", ".join(f"({cells(t)}, {str(f.live[x]).lower()})" for x, t in f.mem.items())}], {f.name}.src\u27e9)' for f in fs) + ']\n\n')
    rows = []
    for f in fs:
        if f.name in FRAMES:
            ts = FRAMES[f.name]; at = [sum(map(cells, ts[:k])) for k in range(len(ts))]; n = len(f.mem)
            sub = ", ".join(f'("{t[6:-1]}", {a})' for t, a in zip(ts[n:], at[n:]))
            rows.append(f'("{f.name}", \u27e8{sum(map(cells, ts))}, {at[:n]}, [{sub}]\u27e9)')
    return out + f'/-- generated by mir2lean: for each frame its size, where the locals are, and where the frames of the functions called begin -/\ndef {name}.layout : Layout := [\n  ' + ',\n  '.join(rows) + ']\n'
def load(path):
    src = re.sub(r'\bstd::(?:option|result|ops|convert)::', '', open(path).read())
    # the residual that `?` passes on is the error itself; newer versions of rustc print `!` for `Infallible`
    src = re.sub(r'\bResult<(?:Infallible|!), (\w+)>', r'\1', src)
    def method(m):
        """`fn <impl at file.rs:line:...>::f` as `fn T::f`, for `impl T {` in that line; anything else stays"""
        i = re.match(r'\s*impl (\w+) \{', SOURCE[int(m[1]) - 1]) if int(m[1]) <= len(SOURCE) else None
        return f'fn {i[1]}::{m[2]}(' if i else m[0]
    src = re.sub(r'\bfn <impl at [^>]*?:(\d+):\d+: \d+:\d+>::(\w+)\(', method, src)
    ms = list(re.finditer(r'^(?:unsafe )?fn (\w+(?:::\w+)?)\(([^\n]*)\) -> ([^\n]*) \{\n(.*?)^\}', src, re.S | re.M))
    return ms
class Boot:
    """`boot(m)`: calls the entry function with pointers into the static memory `m`, and returns its result"""
    def __init__(self, f):
        self.name, self.nargs = 'boot', 1
        ps = [re.sub(PTR, '', f.ty[i]) for i in range(1, f.nargs + 1)]
        if f.ty[0] != 'i32' or any(p == f.ty[i + 1] for i, p in enumerate(ps)): f.err('entry function: needs pointers as arguments and result i32')
        FRAMES['boot'] = ps
        self.ty = {0: 'i32', 1: '*mut Frame(boot)'} | {i + 2: f'*mut {p}' for i, p in enumerate(ps)}
        ss = [f'.set {i + 2} (.field 1 {sum(map(cells, ps[:i]))})' for i in range(len(ps))]
        self.blocks = [f'([{", ".join(ss)}],\n    .call "{f.name}" [{", ".join(f".copy {i + 2}" for i in range(len(ps)))}] 0 (some i32) 1)', '([],\n    .ret)']
    lean = Fn.lean
    err = Fn.err
def module(name, fs):
    return (f'/-- generated by mir2lean: function name, number of arguments, body -/\ndef {name} : MIR.Calls.Module := [\n  '
            + ',\n  '.join(f'("{f.name}", \u27e8{f.nargs}, {f.name}\u27e9)' for f in fs) + ']\n')
def lty(f, t, mem=False):
    """the type of a local, or of something in memory, in the notation of clight/ClightGen.lean"""
    if t in ENUMS and clike(t):
        if mem: cells(t)
        return f'.int {ENUMS[t][0]}'
    if t in INTS: return f'.int {t}'
    if t == 'bool': return '.bool'
    if t in ('()', '!'): return '.unit'
    if newtype(t): return lty(f, STRUCTS[t][0], mem)
    if m := re.fullmatch(r'Frame\((.*)\)', t): return f'{m[1]}.frame'
    if mem and t not in STRUCTS and variants(t):   # an enum in memory: discriminant and slots; or a tuple
        cells(t)
        return 'MIR.Cl.struct [' + ', '.join(([] if fields(t) else [f'.int {variants(t)[0]}']) + [lty(f, x, True) for _, fs in places(t) for _, x in fs]) + ']'
    if t in STRUCTS and mem: cells(t); return f'{t}.ty'
    if not mem and (v := variants(t)):
        return f'MIR.Cl.enum {v[0]} [' + ', '.join(f'({d}, [{", ".join(lty(f, x) for x in fs if x != "()")}])' for _, d, fs in v[1]) + ']'
    if m := re.fullmatch(r'\((\w+), bool\)', t):
        if m[1] in INTS: return f'.ovf {m[1]}'
    if m := re.fullmatch(r'(?:\*mut |\*const |&mut |&)(.*)', t): return f'.ptr ({lty(f, m[1], True)})'
    if m := re.fullmatch(r'\[(.+); (\d+)\]', t): return f'.arr ({lty(f, m[1], True)}) {m[2]}'
    f.err(f'type {t}')
def typed(name, fs):
    # a local that is never declared (there are none in practice) gets type unit, which allows nothing
    row = lambda f: ', '.join(lty(f, f.ty.get(i, '()')) for i in range(max(f.ty) + 1))
    ss = ''.join(f'/-- generated by mir2lean: the fields of `{s}` -/\ndef {s}.ty : MIR.Cl.Ty := MIR.Cl.struct [{", ".join(lty(fs[0], t, True) for t in ts)}]\n'
                 for s, ts in STRUCTS.items() if s in REPRC and not newtype(s))
    ss += ''.join(f'/-- generated by mir2lean: the frame of `{g}`: its locals in memory, then the frames of what it calls -/\ndef {g}.frame : MIR.Cl.Ty := MIR.Cl.struct [{", ".join(lty(fs[0], t, True) for t in ts)}]\n'
                  for g, ts in FRAMES.items())
    return ss + (f'/-- generated by mir2lean: the module with the types of all locals -/\ndef {name}T : MIR.Cl.TModule := [\n  '
            + ',\n  '.join(f'("{f.name}", \u27e8\u27e8{f.nargs}, {f.name}\u27e9, [{row(f)}]\u27e9)' for f in fs) + ']\n')
if __name__ == '__main__':
    args = sys.argv[1:]
    if args[0].startswith('--structs='): load_structs(args.pop(0)[len('--structs='):])
    mod = args.pop(0)[len('--module='):] if args[0].startswith('--module=') else None
    types = args[0] == '--types' and args.pop(0)
    places_ = args.pop(0)[len('--places='):] if args[0].startswith('--places=') else None
    boot = args.pop(0)[len('--boot='):] if args[0].startswith('--boot=') else None
    ms = {m[1].replace('::', '.'): m for m in load(args[0])}
    names = args[1:] or [n for n in ms if n not in STRUCTS and not any(n == f'{e}.{v[0]}' for e in ENUMS for v in ENUMS[e][1])]   # rustc also emits the constructors
    # functions left out of the selection count as external calls
    mem = analyse(ms, names)
    if FRAMES and not mod: raise SystemExit(f'{next(iter(FRAMES))}: locals in memory need --module')
    fs = [Fn(n, (ms[n][2], ms[n][3]), ms[n][4], names if mod else (), mem[n]) for n in names]
    if boot: fs.append(Boot(fs[names.index(boot)]))
    for f in fs: print(f.lean())
    if mod: print(module(mod, fs))
    if FRAMES: print('/-- generated by mir2lean: how many cells the frames take -/\ndef frames : List (String × Nat) := ['
                     + ', '.join(f'("{g}", {cells(f"Frame({g})")})' for g in FRAMES) + ']\n')
    if mod and types: print(typed(mod, fs))
    if places_:
        if boot or not mod: raise SystemExit('--places needs --module, and goes without --boot')
        print(unplaced(places_, fs))
