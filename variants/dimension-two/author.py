"""Generate the four A8/A9 modules against verified ProofScaffold frames.

This is an authoring tool. The generated ordinary proofs can be verified
without the generator. The ray import supplies the full frame table here.
check.py separately checks each route with its own exact set of imports.
"""
from __future__ import annotations

import argparse
from dataclasses import dataclass
from functools import lru_cache
import io
import itertools
from pathlib import Path
import string
import textwrap

from skfd.verifier import mmverify
from check import HERE, LOCK, PIN, ROOT, digest, imports, require


def generate(setmm: Path, cayley: Path, destination: Path):
    base = setmm.read_bytes()
    require(digest(base) == PIN["sha256"], "wrong set.mm")
    prefix, _ = imports(cayley, "ray")
    mmverify.verbosity = 0
    engine = mmverify.MM()
    engine.read(mmverify.toks(io.StringIO((base + prefix).decode())))
    db = engine.labels

    # Parse the fragment of set.mm used here. A term carries its constructor
    # and children, so substitution also yields the floating RPN proof.
    name, description, hs = None, None, []
    floats = {x: 'v' + x for x in string.ascii_lowercase}
    floats.update({x: 'c' + x for x in string.ascii_uppercase})
    floats.update({x: 'w' + x for x in 'ph ps ch th ta et ze si rh mu la ka'.split()})
    floats['.-'] = 'c.mi'
    floats = {x: k for x, k in floats.items() if k in db and db[k][0] == '$f' and (db[k][1][1] == x)}
    order = [(db[k][1][0], x) for x, k in sorted(floats.items(), key=lambda p: list(db).index(p[1]))]
    atoms = {f[-1][1]: k for k, (t, f) in db.items() if t == '$a' and len(f[-1]) == 2 and (f[-1][0] == 'class') and (not f[1])}

    @dataclass(frozen=True)
    class T:
        k: str
        a: tuple = ()

        def __str__(self):
            typ, fr = db[self.k]
            if typ == '$f':
                return fr[1]
            subs = {v: str(val) for (_, v), val in zip(fr[1], self.a, strict=True)}
            return ' '.join((subs.get(x, x) for x in fr[3][1:]))

        @property
        def rpn(self):
            return tuple(itertools.chain.from_iterable((c.rpn for c in self.a))) + (self.k,)

        @property
        def vars(self):
            if db[self.k][0] == '$f':
                return {str(self)}
            return set().union(*(c.vars for c in self.a))

        def __getitem__(self, i):
            return self.a[i]

        def subst(self, m):
            if db[self.k][0] == '$f':
                return m[str(self)]
            if not self.a:
                return self
            return T(self.k, tuple((z.subst(m) for z in self.a)))

        def match(self, other, m):
            if db[self.k][0] == '$f':
                x = str(self)
                if x in m and m[x] != other:
                    raise ValueError(f'{x}: wanted {m[x]} got {other}')
                m[x] = other
            else:
                if self.k != other.k:
                    raise ValueError(f'{self.k} vs {other.k} in {self}, {other}')
                for a, b in zip(self.a, other.a, strict=True):
                    a.match(b, m)

    def t(k, *a):
        return T(k, a)

    def var(x):
        return t(floats[x])

    def convert(x, kind='class'):
        if isinstance(x, T):
            return x
        return parse(kind, tuple(str(x).split()))

    @lru_cache(None)
    def parse(kind, tok):
        i = 0

        def step(expected=None):
            nonlocal i
            y = tok[i]
            if expected is not None and y != expected:
                raise ValueError(f'want {expected} got {y}, {tok[max(i - 10, 0):i + 10]}')
            i += 1
            return y

        def val():
            x = step()
            if x == '(':
                if tok[i + 1] == 'e.':
                    a = var(step())
                    step('e.')
                    A = val()
                    step(',')
                    b = var(step())
                    step('e.')
                    B = val()
                    step('|->')
                    C = val()
                    step(')')
                    return t('cmpo', a, b, A, B, C)
                A = val()
                if tok[i] in ('`', 'i^i', '\\', '"', 'u.', 'X.'):
                    op = step()
                    B = val()
                    step(')')
                    if op == '`':
                        return t('cfv', B, A)
                    return t({'i^i': 'cin', '\\': 'cdif', '"': 'cima', 'u.': 'cun', 'X.': 'cxp'}[op], A, B)
                F = val()
                B = val()
                step(')')
                return t('co', A, B, F)
            if x == '<.':
                A = val()
                step(',')
                B = val()
                step('>.')
                return t('cop', A, B)
            if x == '{':
                if tok[i + 1] == 'e.':
                    z = var(step())
                    step('e.')
                    P = val()
                    step('|')
                    q = wff()
                    step('}')
                    return t('crab', q, z, P)
                A = val()
                if tok[i] == '|':
                    step('|')
                    q = wff()
                    step('}')
                    return t('copab', q, A[0][0], A[1][0])
                if tok[i] == '}':
                    step()
                    return t('csn', A)
                step(',')
                B = val()
                if tok[i] == '}':
                    step()
                    return t('cpr', A, B)
                step(',')
                C = val()
                step('}')
                return t('ctp', A, B, C)
            if x == "`'":
                return t('ccnv', val())
            if x == 'sum_':
                k = var(step())
                step('e.')
                return t('csu', val(), val(), k)
            if x in floats:
                return t('cv', var(x)) if db[floats[x]][1][0] == 'setvar' else var(x)
            if x not in atoms:
                raise ValueError(f'unknown class {x} in {tok[max(i - 7, 0):i + 8]}')
            return t(atoms[x])

        def wff():
            x = tok[i]
            if x in floats and db[floats[x]][1][0] == 'wff':
                return var(step())
            if x == '-.':
                step()
                return t('wn', wff())
            if x == 'Rel':
                step()
                return t('wrel', val())
            if x in ('A.', 'E.'):
                step()
                a = var(step())
                if tok[i] != 'e.':
                    return t('wal' if x == 'A.' else 'wex', wff(), a)
                step()
                A = val()
                return t('wral' if x == 'A.' else 'wrex', wff(), a, A)
            if x == '(':
                n = 0
                for a in tok[i:]:
                    if a in ('(', '{', '<.'):
                        n += 1
                    elif a in (')', '}', '>.'):
                        n -= 1
                    if n == 0:
                        break
                    if n == 1 and a in ('->', '<->', '/\\', '\\/'):
                        step('(')
                        A = wff()
                        op = step()
                        B = wff()
                        if tok[i] == op:
                            step()
                            C = wff()
                            step(')')
                            return t('w3a' if op == '/\\' else 'w3o', A, B, C)
                        step(')')
                        return t({'->': 'wi', '<->': 'wb', '/\\': 'wa', '\\/': 'wo'}[op], A, B)
            A = val()
            if tok[i] in ('e.', 'e/', '=', '=/=', 'C_'):
                return t({'e.': 'wcel', 'e/': 'wnel', '=': 'wceq', '=/=': 'wne', 'C_': 'wss'}[step()], A, val())
            R = val()
            B = val()
            return t('wbr', A, B, R)
        r = {'wff': wff, '|-': wff, 'class': val, 'setvar': lambda: var(step())}[kind]()
        if i != len(tok) or str(r) != ' '.join(tok):
            raise ValueError((kind, ' '.join(tok), str(r), i))
        return r

    def w(x):
        return convert(x, 'wff')

    def c(x):
        return convert(x)

    @dataclass
    class Proof:
        f: T
        rpn: tuple
        dv: set

        def __getitem__(self, i):
            return self.f[i]

    # Match essential hypotheses and optional goals, check types and
    # disjointness, then append substitutions, premises and the assertion.
    def app(label, *ps, goal=None, **kw):
        typ, (dv, vs, es, con) = db[label]
        require(typ in ('$a', '$p') and con[0] == '|-', label)
        require(len(ps) == len(es), (label, len(ps), len(es)))
        types = {v: k for k, v in vs}
        m = {x: convert(y, types[x]) for x, y in kw.items()}
        try:
            for h, p in zip(es, ps, strict=True):
                parse(h[0], tuple(h[1:])).match(p.f, m)
            pat = parse(con[0], tuple(con[1:]))
            if goal is not None:
                pat.match(w(goal), m)
            if types.keys() != m.keys():
                raise KeyError((label, types.keys() - m.keys()))
            for x in m:
                ty, r = db[m[x].k]
                require((r[0] if ty == '$f' else r[3][0]) == types[x], (label, x, m[x]))
            dis = set().union(*(p.dv for p in ps))
            for u, v in dv:
                for x in m[u].vars:
                    for y in m[v].vars:
                        if x == y:
                            raise ValueError(f'DV {label} {u},{v} share {x}')
                        dis.add(tuple(sorted([x, y])))
            f = pat.subst(m)
            return Proof(f, tuple(itertools.chain(*(m[x].rpn for _, x in vs), *(p.rpn for p in ps))) + (label,), dis)
        except Exception:
            print('in', label, 'with', *[str(p.f)[:200] for p in ps], 'goal', str(goal)[:175])
            raise

    def fmt(s, n=4):
        return textwrap.fill(s, 78, initial_indent=' ' * n, subsequent_indent=' ' * (n + 2), break_long_words=False, break_on_hyphens=False)

    def pairs(d):
        d = set(d)
        while d:
            x, y = min(d)
            g = [x, y]
            for z in sorted(set().union(*d) - {x, y}):
                if all((tuple(sorted((z, v))) in d for v in g)):
                    g.append(z)
            d -= {tuple(sorted(p)) for p in itertools.combinations(g, 2)}
            yield ('  $d ' + ' '.join(sorted(g)) + ' $.')
    out = []
    stats = {}

    def start(label, desc, *hyps):
        nonlocal name, description, hs
        name = label
        description = desc
        hs = []
        return tuple((hyp(x) for x in hyps))

    def hyp(x):
        h = Proof(w(x), (name + '.' + str(len(hs) + 1),), set())
        hs.append(h)
        return h

    def end(p, goal=None):
        if goal is not None and p.f != w(goal):
            raise ValueError(f'{name}: {p.f} vs {goal}')
        used = p.f.vars.union(*(h.f.vars for h in hs))
        require(name not in db, 'invalid frame')
        vs = [(kind, v) for kind, v in order if v in used]
        require({v for _, v in vs} == used, 'invalid frame')
        db[name] = ('$p', ({(x, y) for x, y in p.dv if {x, y} <= used}, vs, [['|-'] + str(h.f).split() for h in hs], ['|-'] + str(p.f).split()))
        lines = ['${', *pairs(p.dv)]
        for h in hs:
            lines.append(fmt(h.rpn[0] + ' $e |- ' + str(h.f) + ' $.', 2))
        lines.extend([fmt('$( ' + description + ' $)', 2), fmt(name + ' $p |- ' + str(p.f) + ' $=', 2), fmt(' '.join(p.rpn) + ' $.'), '$}', ''])
        out.append('\n'.join(lines))
        stats[name] = len(p.rpn)
        print(name, len(p.rpn), str(p.f)[:97])
        return name

    # Build the common frame, solve the ray instance, then set it aside
    # before deriving the same disk assertion in coordinates.
    a = app

    def inst(k):
        return a(k, **{v: v for _, v in db[k][1][1]})

    def infer(k, p):
        return a(k, goal=p)

    def lift(p, ctx='ph'):
        return a('a1i', p, ps=ctx)

    def par(ant, cons):
        return t('wi', w(ant), w(cons))

    def project(ctx, track):
        ctx = w(ctx)
        goal = ctx
        for i in track:
            goal = goal['lr'.index(i) if i in 'lr' else int(i) - 1]
        if 'simp' + track in db:
            return infer('simp' + track, par(ctx, goal))
        return a('syl', project(ctx, track[:1]), project(ctx[0 if track[0] == 'l' else 1], track[1:]))
    EE = '( EE ` 2 )'
    EG = '( EEG ` 2 )'
    EI = '( Itv ` ( EEG ` 2 ) )'
    ED = '( dist ` ( EEG ` 2 ) )'
    eb = a('ax-mp', a('2nn'), a('eengbas', N='2'))
    ei = a('eqid', A=EI)
    ed = a('eqid', A=ED)

    def flat_lower():
        start('ppflatld', 'A8 on EEG(2). Match the order of the disjunction and reverse two pairs of endpoints in axlowdim2.')
        p = a('ax-mp', a('2z'), a('uzid', M='2'))
        witness = a('ax-mp', p, a('axlowdim2', N='2', x='x', y='y', z='z'))
        ctx = w(f'( x e. {EE} /\\ ( y e. {EE} /\\ z e. {EE} ) )')
        x, y, z = [project(ctx, r) for r in ('l', 'rl', 'rr')]
        nn = lift(a('2nn'), ctx)

        def bt(X, Y, Z):
            return a('ebtwntg', nn, eb, ei, X, Y, Z)

        def rev(X, Y, Z):
            s = a('tgbtwncomb', eb, ed, ei, lift(a('ppflatg'), ctx), Y, X, Z)
            return a('bitrd', bt(Y, Z, X), s)
        b = a('3orbi123d', rev(x, y, z), rev(y, z, x), bt(x, y, z))
        rot = a('3orrot', ph=b[1][1][2], ps=b[1][1][0], ch=b[1][1][1])
        s = a('notbid', a('bitrd', b, lift(a('bicomi', rot), ctx)))
        e = a('rexbiia', a('2rexbidva', s))
        i = a('ax-mp', a('ppflatg'), a('istrkg2ld', eb, ed, ei, V='TarskiG', x='x', y='y', z='z'))
        end(a('mpbir', a('mpbi', witness, e), i), f'{EG} TarskiGDim>= 2')

    def upper():
        base, dist, itv, g, up = start('pp2upper', 'Turn the pointwise bisector law into the absence of a dimension-three witness. Reverse the two segments with congruence symmetry. No use of the upper bound as an assumption.', 'P = ( Base ` G )', 'D = ( dist ` G )', 'I = ( Itv ` G )', 'G e. TarskiG', 'A. x e. P A. y e. P A. z e. P A. u e. P A. v e. P ( ( ( ( x D u ) = ( x D v ) /\\ ( y D u ) = ( y D v ) /\\ ( z D u ) = ( z D v ) ) /\\ u =/= v ) -> ( z e. ( x I y ) \\/ x e. ( z I y ) \\/ y e. ( x I z ) ) )')
        d = a('ax-mp', g, a('istrkg3ld', base, dist, itv, V='TarskiG', x='x', y='y', z='z', u='u', v='v'))
        tests = d[1][0][0][1][0][0][0]
        ctx = w('( ( ( ( u e. P /\\ v e. P ) /\\ u =/= v ) /\\ ( x e. P /\\ y e. P /\\ z e. P ) ) /\\ ' + str(tests[0]) + ' )')
        U, V = (project(ctx, 'llll'), project(ctx, 'lllr'))

        def swap(i):
            pt = project(ctx, 'lr' + i)
            return a('tgcgrcomlr', base, dist, itv, lift(g, ctx), U, pt, V, pt, project(ctx, 'r' + i))
        xyz = a('rspec3', up)
        uv = infer('rsp2', par(xyz[1], par(ctx[0][0][0], xyz[1][0][0])))
        law = a('mpd', project(ctx, 'lll'), a('syl', project(ctx, 'lr'), a('syl', xyz, uv)))
        col = a('mp2and', a('3jca', *[swap(i) for i in '123']), project(ctx, 'llr'), law)
        no = a('sylib', a('ex', col), a('iman', ph=tests[0], ps=tests[1][0]))
        xyzno = a('sylib', a('ralrimivvva', no), a('ralnex3', ph=tests, x='x', y='y', z='z', A='P', B='P', C='P'))
        uvno = a('sylib', a('ex', xyzno), a('imnan', ph=ctx[0][0][1], ps=xyzno[1][0]))
        not3 = a('mpbi', a('rgen2', uvno), a('ralnex2', ph=uvno[1][0], x='u', y='v', A='P', B='P'))
        end(a('mtbir', not3, d), '-. G TarskiGDim>= 3')
    flat_lower()
    upper()

    def klein():
        g = inst('ppkleing')
        G = g[0]
        W = G[0]
        P, D, I = [op[1] for op in W.a]
        state, metric, interval, world, structure, neutral, orderlaw = start('pp2str', 'Read the three required components of the same LineG extension.', 'P e. _V', 'D e. _V', 'I e. _V', 'W = { <. ( Base ` ndx ) , P >. , <. ( dist ` ndx ) , D >. , <. ( Itv ` ndx ) , I >. }', 'G = ( W sSet <. ( LineG ` ndx ) , L >. )', 'G e. TarskiG', ' '.join(db['pp2upper'][1][2][-1][1:]))
        parts = [a(k, p, world, structure) for k, p in zip(('ppmbase', 'ppmdist', 'ppmitv'), (state, metric, interval))]
        end(a('pp2upper', *parts, neutral, orderlaw))
        start('ppkleinud', 'A9 for precisely the disk of ppkleinld. Specialize the ray-to-Klein bisector theorem to the radius-three chart.')
        state = a('ppdiskex', a('eqid', A=P))
        metric = a('ppmdex', state, a('eqid', A=D))
        interval = a('ppmiex', state, a('eqid', A=I))
        law = a('hckleinupper', x='a', y='b', m='c', n='p', l='q', u='x', v='y', i='i', j='j', k='k', s='s', t='t')
        end(a('pp2str', state, metric, interval, a('eqid', A=W), a('eqid', A=G), g, law), f'-. {G} TarskiGDim>= 3')
    klein()
    ray = out.pop()
    del stats['ppkleinud']
    del db['ppkleinud']

    def ee_hyps(names):
        return [f'( ph -> {x} e. {EE} )' for x in names]

    def coord(p, i):
        return a('pp2coord' + str(i), p)

    def tocc(p):
        return a('recnd', p)

    def zipop(x, op, y):
        return a('oveq12d', x, y, F=op)

    def square(p):
        return a('sqcld', p)

    # The Euclidean branch computes the two-term sum before polarization.
    def flat_sums():
        nn = a('mpbi', a('2nn'), a('elnnuz', N='2'))
        for i in ('1', '2'):
            X, = start('pp2coord' + i, 'Coordinate ' + i + ' is real.', *ee_hyps('X'))
            iz = a('ax-mp', nn, a('eluzfz' + i, M='1', N='2'))
            end(a('syl2anc', X, lift(iz), a('fveere', A='X', N='2', I=i)))
        X, Y = start('pp2sum', 'Evaluate the squared distance sum over the two points of the index set.', *ee_hyps('XY'))

        def summand(i):
            x, y = [a('fveq2', F=v, A='i', B=i) for v in 'XY']
            return a('oveq1d', zipop(x, '-', y), F='^', C='2')

        def cl(i):
            return square(a('subcld', tocc(coord(X, i)), tocc(coord(Y, i))))
        pair = a('sumpr', summand('1'), summand('2'), a('jca', cl(1), cl(2)), lift(a('pm3.2i', a('1ex'), a('2ex'))), lift(a('1ne2')))
        end(a('eqtrid', a('sumeq1i', a('fz12pr'), k='i', C=pair[1][0][1]), pair))
        X, U, V, e = start('pp2cgr', 'Convert EEG congruence to a two-term equation using ecgrtg and brcgr.', *ee_hyps('XUV'), f'( ph -> ( X {ED} U ) = ( X {ED} V ) )')
        cg = a('mpbird', e, a('ecgrtg', lift(a('2nn')), eb, ed, X, U, X, V))
        ss = a('mpbid', cg, a('syl22anc', X, U, X, V, a('brcgr', A='X', B='U', C='X', D='V', i='i', N='2')))
        end(a('3eqtr3d', ss, a('pp2sum', X, U, i='i'), a('pp2sum', X, V, i='i')))

    def normal():
        U, V, N = start('pp2normal', 'A zero flat normal would identify the two functions on their entire domain.', *ee_hyps('UV'), '( ph -> U =/= V )')
        parts = []
        for i in (1, 2):
            parts.append(a('subeq0ad', tocc(coord(U, i)), tocc(coord(V, i))))
        both = a('anbi12d', *parts)
        ctx = t('wa', w('ph'), both[1][1])
        same = a('ppeeeq', a('adantr', U, ch=ctx[1]), a('adantr', V, ch=ctx[1]), project(ctx, 'rl'), project(ctx, 'rr'))
        non = a('mtand', a('neneqd', N), same)
        nonzero = a('mtbird', non, both)
        end(a('sylibr', nonzero, a('neorian', A=parts[0][1][0][0], B='0', C=parts[1][1][0][0], D='0')))
    flat_sums()
    normal()

    def cc_hyps(names):
        return [f'( ph -> {x} e. CC )' for x in names]

    def plus(x, y):
        return a('addcld', x, y)

    def minus(x, y):
        return a('subcld', x, y)

    def times(x, y):
        return a('mulcld', x, y)

    def norm(x, y):
        return plus(square(x), square(y))

    def dot(x, y, u, v):
        return plus(times(x, u), times(y, v))

    def twice(x):
        return times(a('2cnd', ph='ph'), x)

    def trs(*p):
        r = p[0]
        for q in p[1:]:
            r = a('eqtrd', r, q)
        return r

    def algebra():
        X, A = start('pp2sq', 'Isolate the square common to the two readings in one coordinate.', *cc_hyps('XA'))
        b = a('syl2anc', X, A, a('binom2sub', A='X', B='A'))
        vals = [square(X), square(A), twice(times(X, A))]
        end(a('eqtrd', a('eqtr4d', b, a('addsubd', *vals)), a('addsubassd', *vals)))
        X, Y, A, B = start('pp2expand', 'In two coordinates, expose the common quadratic term and the linear reading.', *cc_hyps('XYAB'))
        x, y = (times(X, A), times(Y, B))
        am, bm = [minus(square(u), twice(v)) for u, v in ((A, x), (B, y))]
        expand = zipop(a('pp2sq', X, A), '+', a('pp2sq', Y, B))
        collect = a('add4d', square(X), am, square(Y), bm)
        split = a('addsub4d', square(A), square(B), twice(x), twice(y))
        factor = a('oveq2d', a('adddid', a('2cnd', ph='ph'), x, y), F='-', C=norm(A, B)[1][0])
        reverse = a('oveq2d', a('eqtrd', factor, split), F='+', C=norm(X, Y)[1][0])
        end(a('eqtr4d', a('eqtrd', expand, collect), reverse))
        X, Y, A, B, C, D, e = start('pp2polar', 'Polarization. Cancel the common square and divide by two only. Neither coordinate of the normal is a divisor.', *cc_hyps('XYABCD'), '( ph -> ( ( ( X - A ) ^ 2 ) + ( ( Y - B ) ^ 2 ) ) = ( ( ( X - C ) ^ 2 ) + ( ( Y - D ) ^ 2 ) ) )')
        u = norm(A, B)
        v = norm(C, D)
        p = dot(X, Y, A, B)
        q = dot(X, Y, C, D)
        exp = a('3eqtr3d', e, a('pp2expand', X, Y, A, B), a('pp2expand', X, Y, C, D))
        match = a('addcanad', norm(X, Y), minus(u, twice(p)), minus(v, twice(q)), exp)
        difference = a('subeqxfrd', u, twice(p), v, twice(q), match)
        pull = a('eqtr4d', difference, a('subdid', a('2cnd', ph='ph'), p, q))
        div = a('mpbird', pull, a('divmul2d', minus(u, v), minus(p, q), a('2cnd', ph='ph'), lift(a('2ne0'))))
        group = a('addsub4d', times(X, A), times(Y, B), times(X, C), times(Y, D))
        dotprod = zipop(a('subdid', X, A, C), '+', a('subdid', Y, B, D))
        end(a('eqtr4d', dotprod, a('eqtrd', div, group)))
        X, U, V, e = start('pp2bisect', 'Every flat equidistant point solves the same affine equation.', *ee_hyps('XUV'), f'( ph -> ( X {ED} U ) = ( X {ED} V ) )')
        end(a('pp2polar', *[tocc(coord(h, i)) for h in (X, U, V) for i in (1, 2)], a('pp2cgr', X, U, V, e)))
    algebra()

    def flat_upper():
        X, Y, Z, U, V, ex, ey, ez, ne = start('pp2col', 'The Euclidean bisector is a nonconstant affine level. The shared weights provided by hcplane are precisely the interval witnesses in ppbt2w.', *ee_hyps('XYZUV'), *[f'( ph -> ( {x} {ED} U ) = ( {x} {ED} V ) )' for x in 'XYZ'], '( ph -> U =/= V )')

        def n(h):
            return a('readdcld', *[a('resqcld', coord(h, i)) for i in (1, 2)])
        level = a('redivcld', a('resubcld', n(U), n(V)), lift(a('2re')), lift(a('2ne0')))
        line = a('hcplane', *[coord(h, i) for h in (X, Y, Z) for i in (1, 2)], *[a('resubcld', coord(U, i), coord(V, i)) for i in (1, 2)], level, *[a('pp2bisect', h, U, V, e) for h, e in ((X, ex), (Y, ey), (Z, ez))], a('pp2normal', U, V, ne), m='m', n='n')

        def it(A, B, C):
            return a('ppbt2w', A, B, C, s='m', t='n')
        end(a('mpbird', line, a('3orbi123d', it(X, Y, Z), it(Z, Y, X), it(X, Z, Y))))
        start('pp2flatall', 'Generalize the three points and both sites. No pairwise inequality among the three points is required.')
        law = w(' '.join(db['pp2upper'][1][2][-1][1:])).subst({**{k: var(k) for k in 'xyzuv'}, 'P': c(EE), 'D': c(ED), 'I': c(EI)})
        test = law[0][0][0][0][0][0]
        ctx = w(f'( ( ( x e. {EE} /\\ y e. {EE} /\\ z e. {EE} ) /\\ ( u e. {EE} /\\ v e. {EE} ) ) /\\ {test} )')
        col = a('pp2col', *[project(ctx, h) for h in ['ll1', 'll2', 'll3', 'lrl', 'lrr', 'rl1', 'rl2', 'rl3', 'rr']])
        end(a('rgen3', a('ralrimivva', a('ex', col))), law)
        start('ppflatud', 'A9 on the same Euclidean structure as ppflatg and ppflatld.')
        end(a('pp2upper', eb, ed, ei, a('ppflatg'), inst('pp2flatall')), f'-. {EG} TarskiGDim>= 3')
    flat_upper()

    def combine():
        g, lo, hi = start('pp2dim', 'A neutral geometry with both dimension clauses belongs to the two-dimensional neutral class. Use the inverse images of the two singleton sets in df-trkg.', 'G e. TarskiG', 'G TarskiGDim>= 2', '-. G TarskiGDim>= 3')

        def iff(i):
            k = 'TarskiGDim>='
            img = a('ax-mp', a('relcnv', A=k), a('elrelimasn', R="`' " + k, A=i, B='G'))
            return a('bitri', img, a('brcnv', a(i + 'ex'), a('elexi', g), R=k))

        def member(g, h, kind):
            return a('mpbir', a('pm3.2i', g, h), a(kind, A=g[0], B=g[1], C=h[1] if kind == 'elin' else h[0][1]))
        dim = member(member(g, a('mpbir', lo, iff('2')), 'elin'), a('mtbir', hi, iff('3')), 'eldif')
        end(dim)
        D2 = dim[1]
        for s in ('flat', 'klein'):
            kind = 'elin' if s == 'flat' else 'eldif'
            ext = 'pp' + s
            start(ext + '2', 'The very same ' + ('Euclidean plane' if s == 'flat' else 'Klein disk') + ' satisfies neutrality, A8 and A9.')
            end(a('pp2dim', inst(ext + 'g'), inst(ext + 'ld'), inst(ext + 'ud')))
            dg, eu = start('pp2' + ('pos' if s == 'flat' else 'neg'), 'Use a single witness in both factors of the ' + ('intersection.' if s == 'flat' else 'difference.'), f'G e. {D2}', f"G {('e.' if s == 'flat' else 'e/')} TarskiGE")
            end(a('ne0ii', member(dg, eu if s == 'flat' else a('neli', eu), kind)))
            start('pp2' + s + 'ne', 'A two-dimensional neutral model ' + ('satisfying' if s == 'flat' else 'refuting') + ' A10 exists.')
            end(a('pp2' + ('pos' if s == 'flat' else 'neg'), inst(ext + '2'), inst(ext + ('ge' if s == 'flat' else 'not'))))
        start('pp2indep', 'Model separation for A10 with both dimension conditions and full set continuity. This is a statement about two nonempty classes.')
        end(a('pm3.2i', a('pp2flatne'), a('pp2kleinne')))

    def lmul(p, x):
        return a('oveq2d', p, C=x, F='x.')

    def rtimes(p, q):
        return a('remulcld', p, q)

    def sub(p, q):
        return a('resubcld', p, q)

    def rr(vs):
        return [f'( ph -> {x} e. RR )' for x in vs]

    def positive(vs):
        return [f'( ph -> 0 < {x} )' for x in vs]

    def nonzero(p):
        return a('gt0ne0d', p)

    def from_def(label, i):
        return ' '.join(db[label][1][2][i][1:])

    # The disk branch clears the common positive height and proves that
    # distinct sites give a nonzero normal whenever there is a solution.
    def make_cross():
        A, B, R, S, T, r, s, t0, e = start('pp2cross', 'Cancel only a positive common factor after clearing both denominators.', *rr('ABRST'), *positive('RST'), '( ph -> ( A / ( R x. S ) ) = ( B / ( R x. T ) ) )')
        A, B, R, S, T = map(tocc, [A, B, R, S, T])

        def nz(x, pos):
            return a('mulne0d', R, x, nonzero(r), nonzero(pos))
        mul = a('mpbid', e, a('divmuleqd', A, times(R, S), B, times(R, T), nz(S, s), nz(T, t0)))
        swap = a('3eqtr3d', mul, a('mul12d', A, R, T), a('mul12d', B, R, S))
        end(a('mulcanad', times(A, T), times(B, S), R, nonzero(r), swap))
        X, Y, A, B, T = start('pp2weight', 'Move the height into each spatial coordinate.', *cc_hyps('XYABT'))
        h = lift(a('9cn'))
        r = a('subdird', h, dot(X, Y, A, B), T)
        p = trs(a('adddird', times(X, A), times(Y, B), T), zipop(a('mulassd', X, A, T), '+', a('mulassd', Y, B, T)))
        end(a('eqtrd', r, a('oveq2d', p, C=r[1][1][0], F='-')))
        X, Y, A, B, C, D, S, T, e = start('pp2klaw', 'Linearize the cross-multiplied positive square roots using the homogeneous Cayley pairing.', *rr('XYABCDST'), '( ph -> ( ( 9 - ( ( X x. A ) + ( Y x. B ) ) ) x. T ) = ( ( 9 - ( ( X x. C ) + ( Y x. D ) ) ) x. S ) )')

        def weight(a1, b1, t1):
            return a('pp2weight', *map(tocc, [X, Y, a1, b1, t1]))
        line = a('3eqtr3d', e, weight(A, B, T), weight(C, D, S))
        end(a('hclinear', T, rtimes(A, T), rtimes(B, T), S, rtimes(C, S), rtimes(D, S), lift(a('9re')), X, Y, line))

    def zero_normal():
        X, Y, S, T, G, H, e, ng, nh = start('pp2kheight', 'If the spatial normal vanishes at a point on the line, equality of the heights follows by cancelling nine.', *cc_hyps('XYSTGH'), '( ph -> ( ( X x. G ) + ( Y x. H ) ) = ( 9 x. ( T - S ) ) )', '( ph -> G = 0 )', '( ph -> H = 0 )')

        def z(h, col):
            return a('eqtrd', lmul(h, col[1][0]), a('mul01d', col))
        eq = trs(a('eqcomd', e), zipop(z(ng, X), '+', z(nh, Y)), lift(a('00id')))
        eq = a('eqtr4d', eq, a('mul01d', lift(a('9cn'))))
        end(a('subeq0d', T, S, a('mulcanad', minus(T, S), lift(a('0cn')), lift(a('9cn')), nonzero(lift(a('9pos'))), eq)))
        A, C, S, T, pos, tie, e = start('pp2kcancel', 'Recover one coordinate when the two heights agree.', *cc_hyps('ACST'), '( ph -> 0 < S )', '( ph -> T = S )', '( ph -> ( ( A x. T ) - ( C x. S ) ) = 0 )')
        equal = a('subeq0d', times(A, T), times(C, S), e)
        end(a('mulcan2ad', A, C, S, nonzero(pos), a('eqtr3d', lmul(tie, 'A'), equal)))
        X, Y, A, B, C, D, S, T, pos, line, g, h = start('pp2kzero', 'A vanishing normal forces equality of both coordinate pairs.', *cc_hyps('XYABCDST'), '( ph -> 0 < S )', ' '.join(db['pp2klaw'][1][3][1:]), '( ph -> ( ( A x. T ) - ( C x. S ) ) = 0 )', '( ph -> ( ( B x. T ) - ( D x. S ) ) = 0 )')
        eq = a('pp2kheight', X, Y, S, T, minus(times(A, T), times(C, S)), minus(times(B, T), times(D, S)), line, g, h)
        end(a('opeq12d', a('pp2kcancel', A, C, S, T, pos, eq, g), a('pp2kcancel', B, D, S, T, pos, eq, h)))
    marker = len(out)
    make_cross()
    zero_normal()
    PDEF, DDEF = (from_def('ppliftquot', 0), from_def('ppliftquot', 1))
    IDEF = from_def('ppitv', 0)

    def pts(vs):
        return [f'( ph -> {v} e. P )' for v in vs]

    def kel(P, X, i):
        return a('ppdisk' + str(i) + 'red', P, X)

    def squares(P, X):
        return a('pplifthre', P, X)

    def posh(P, X):
        return a('pplifthpos', P, X)

    def row(P, *points):
        return [kel(P, x, i) for x in points for i in (1, 2)]

    def disk_line():
        P, D, X, U, V, e = start('pp2ksqrt', 'Take the positive square roots of both readings. The common height at X is strictly positive in the open disk.', PDEF, DDEF, *pts('XUV'), '( ph -> ( X D U ) = ( X D V ) )')
        eq = a('3eqtr3d', a('fveq2d', e, F='sqrt'), a('ppliftquot', P, D, X, U), a('ppliftquot', P, D, X, V))
        end(a('pp2cross', a('ppdisknred', P, X, U), a('ppdisknred', P, X, V), *[squares(P, p) for p in (X, U, V)], *[posh(P, p) for p in (X, U, V)], eq))
        P, D, X, U, V, e = start('pp2kline', 'The same affine equation applies to every test point X. Use S for the height at U and T for the height at V.', PDEF, DDEF, *pts('XUV'), '( ph -> ( X D U ) = ( X D V ) )')
        end(a('pp2klaw', *row(P, X, U, V), squares(P, U), squares(P, V), a('pp2ksqrt', P, D, X, U, V, e)))
        X, Y, A, B, C, D, S, T, pos, line, ne = start('pp2knz', 'A single solution of the linear equation and distinct anchor pairs suffice for nondegeneracy.', *cc_hyps('XYABCDST'), '( ph -> 0 < S )', ' '.join(db['pp2klaw'][1][3][1:]), '( ph -> -. <. A , B >. = <. C , D >. )')
        normal = [v[1] for v in line[1][0].a[:2]]
        zz = [t('wceq', v, c('0')) for v in normal]
        both = t('wa', *zz)
        ctx = t('wa', w('ph'), both)

        def extend(p):
            return a('adantr', p, ch=both)
        agree = a('pp2kzero', *[extend(h) for h in (X, Y, A, B, C, D, S, T, pos, line)], project(ctx, 'rl'), project(ctx, 'rr'))
        notboth = a('mtand', ne, agree)
        end(a('sylibr', notboth, a('neorian', A=normal[0], B='0', C=normal[1], D='0')))
        P, X, U, V, line, ne = start('pp2knormal', 'Transfer nondegeneracy back to the open disk. No assumption on the other test points is used.', PDEF, *pts('XUV'), ' '.join(db['pp2kline'][1][3][1:]), '( ph -> U =/= V )')
        distinct = a('mpbid', ne, a('neeq12d', a('ppdiskpaird', P, U), a('ppdiskpaird', P, V)))
        end(a('pp2knz', *[tocc(h) for h in [*row(P, X, U, V), squares(P, U), squares(P, V)]], posh(P, U), line, a('neneqd', distinct)))

    def disk_col():
        I, P = start('pp2kitv', 'Specialize the interval first. Its dummy variables may also occur in the later metric formula.', IDEF, 'P e. _V')
        short = w('( X e. P /\\ Y e. P /\\ Z e. P )')
        end(a('ppitv', I, *[project(short, k) for k in '123'], lift(P, short)))
        P, D, I, X, Y, Z, U, V, ex, ey, ez, ne = start('pp2kcol', 'Apply affine order to the disk coordinates. Each disjunct supplies one pair of weights for both coordinates. Translate it to interval membership on this same carrier.', PDEF, DDEF, IDEF, *pts('XYZUV'), *[f'( ph -> ( {x} D U ) = ( {x} D V ) )' for x in 'XYZ'], '( ph -> U =/= V )')
        S, T = (squares(P, U), squares(P, V))
        gx, gy = [sub(rtimes(kel(P, U, i), T), rtimes(kel(P, V, i), S)) for i in (1, 2)]
        level = rtimes(lift(a('9re')), sub(T, S))
        lines = [a('pp2kline', P, D, h, U, V, e) for h, e in [(X, ex), (Y, ey), (Z, ez)]]
        good = a('pp2knormal', P, X, U, V, lines[0], ne)
        col = a('hcplane', *row(P, X, Y, Z), gx, gy, level, *lines, good, m='s', n='t')

        def it(A, B, C):
            return a('syl3anc', A, B, C, a('pp2kitv', I, a('ppdiskex', P), X=A[1][0], Y=B[1][0], Z=C[1][0]))
        end(a('mpbird', col, a('3orbi123d', it(X, Y, Z), it(Z, Y, X), it(X, Z, Y))))
        P, D, I = start('pp2kall', 'Quantify over the three test points followed by the two sites. None of the dummy variables occur in the definitions of the operations.', PDEF, DDEF, IDEF)
        law = w(' '.join(db['pp2upper'][1][2][-1][1:])).subst({**{k: var(j) for k, j in zip('xyzuv', 'abcpq')}, **{k: var(k) for k in 'PDI'}})
        test = law[0][0][0][0][0][0]
        ctx = w(f'( ( ( a e. P /\\ b e. P /\\ c e. P ) /\\ ( p e. P /\\ q e. P ) ) /\\ {test} )')
        col = a('pp2kcol', P, D, I, *[project(ctx, h) for h in ['ll1', 'll2', 'll3', 'lrl', 'lrr', 'rl1', 'rl2', 'rl3', 'rr']])
        end(a('rgen3', a('ralrimivva', a('ex', col))), law)
        g = inst('ppkleing')
        G = g[0]
        W = G[0]
        P, D, I = [op[1] for op in W.a]
        start('ppkleinud', 'A9 on exactly the expanded structure of ppkleinld and ppkleinnot. Direct proof on the radius-three chart.')
        state = a('ppdiskex', a('eqid', A=P))
        metric = a('ppmdex', state, a('eqid', A=D))
        interval = a('ppmiex', state, a('eqid', A=I))
        law = a('pp2kall', a('eqid', A=P), a('eqid', A=D), a('eqid', A=I), a='a', b='b', c='c', p='p', q='q')
        end(a('pp2str', state, metric, interval, a('eqid', A=W), a('eqid', A=G), g, law), f'-. {G} TarskiGDim>= 3')
    disk_line()
    disk_col()
    endmarker = len(out)
    combine()

    modules = {
        "common.mm": "\n".join(out[:marker]),
        "klein.mm": "\n".join(out[marker:endmarker]),
        "ray.mm": ray,
        "separation.mm": "\n".join(out[endmarker:]),
    }
    for route, middle in (("direct", "klein.mm"), ("ray", "ray.mm")):
        payload = "\n".join(modules[k] for k in ("common.mm", middle, "separation.mm"))
        require(digest(payload.encode()) == LOCK["sha256"][route], "unexpected output " + route)
    destination.mkdir(parents=True, exist_ok=True)
    for filename, content in modules.items():
        candidate = destination / filename
        require(candidate.resolve() != (HERE / filename).resolve(), "use a separate output directory")
        candidate.write_bytes(content.encode())
        if (HERE / filename).exists():
            require(candidate.read_bytes() == (HERE / filename).read_bytes(), filename)
    print("Four source modules reproduced byte for byte.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("setmm", type=Path)
    parser.add_argument("cayley", type=Path)
    parser.add_argument("--out", type=Path, default=ROOT / "build/dimension-two/generated")
    args = parser.parse_args()
    generate(args.setmm, args.cayley, args.out)
