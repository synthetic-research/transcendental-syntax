"""IK: a library for M_c^N computations: R_c+ with the sort N (constants 0, s) allowed inside
nested generated sorts. Evidence only. Standard library only.

Two executors, copied UNCHANGED into ex/ and patched here only to admit the sort N:
  E1 = VH's vh.py (sha256 1ff310dea0aa) + TFa's tfsorts.py (717d3cd6e3c8, nested sorts).
       Patch: tfsorts.inhabited is made structural, because tfsorts.values() cannot enumerate an
       infinite sort.  vh.in_T already types N (0, s(t), N-sorted variables).
       Verdicts: breadth-first diagram search with a vertex bound VB; overflow reported.
  E2 = VTb's vtb.py (f4bcf9136291).  Patch: vtb.in_T accepts the sort 'N'.
       Verdicts: the 'cover' counter (exact on tree components; cyclic components searched up to
       K sheets, reported inexact when no solvable cover is found).
Execution (wired cuts) on both: vh.wired_cut and vtb.execute, under ES2022's duality D.

Representation (E1 style, converted for E2): sorts are strings '1', 'N', '(A+B)', '(A*B)';
terms ('v', name, sort) and ('f', head, args); constructors '*', 'inl', 'inr', 'pair', '0', 's'.
An arrow presentation is a list of (guard, output) pairs; its constellation at {i, o} has one
star [+i(guard), -o(output)] per pair.
"""
import itertools
import os
import random
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, 'ex'))

import vh  # noqa: E402
import tfsorts  # noqa: E402  (patches vh.in_T, vh.typed, vh.skel for nested sorts)
import vtb  # noqa: E402

# ------------------------------------------------------------------ the N patches ----------


def _inh(s):
    """inhabited(s), structurally (Z2): every sort built from 1, N, + and x is inhabited."""
    if s == 'N':
        return True
    p = tfsorts.parse(s)
    if p is None:
        return True
    if p == '1':
        return True
    if p == '0':
        return False
    op, a, b = p
    return (_inh(a) or _inh(b)) if op == '+' else (_inh(a) and _inh(b))


tfsorts.inhabited = _inh

_vtb_in_T_orig = vtb.in_T


def _vtb_in_T(t, ty, mode='full'):
    if ty == 'N':
        if t[0] == 'V':
            return True if mode == 'nosort' else t[2] == 'N'
        if t == ('F', '0', ()):
            return True
        if t[1] == 's' and len(t[2]) == 1:
            return True if mode == 'any' else _vtb_in_T(t[2][0], 'N', mode)
        return False
    return _vtb_in_T_orig(t, ty, mode)


vtb.in_T = _vtb_in_T

# ------------------------------------------------------------------ sorts and terms ----------
ONE, NAT = '1', 'N'


def SUM(a, b):
    return '(%s+%s)' % (a, b)


def PROD(a, b):
    return '(%s*%s)' % (a, b)


TWO = SUM(ONE, ONE)
THREE = SUM(TWO, ONE)

Z = ('f', '0', ())
STAR = ('f', '*', ())


def S(t, n=1):
    for _ in range(n):
        t = ('f', 's', (t,))
    return t


def num(n):
    return S(Z, n)


def INL(t):
    return ('f', 'inl', (t,))


def INR(t):
    return ('f', 'inr', (t,))


def PAIR(a, b):
    return ('f', 'pair', (a, b))


A_ = INL(STAR)
B_ = INR(STAR)


def var(n, s):
    return ('v', n, s)


def parse(s):
    if s in ('1', 'N'):
        return s
    return tfsorts.parse(s)


def finite_sort(s):
    p = parse(s)
    if p == 'N':
        return False
    if p == '1':
        return True
    return finite_sort(p[1]) and finite_sort(p[2])


def sname(s):
    names = {TWO: '2', THREE: '3'}
    if s in names:
        return names[s]
    p = parse(s)
    if p in ('1', 'N'):
        return p
    return '(%s%s%s)' % (sname(p[1]), '+' if p[0] == '+' else 'x', sname(p[2]))


def ts(t):
    """compact printing: numerals as digits, s^k(x) as x+k, a/b for inl(*)/inr(*)."""
    if t[0] == 'v':
        n = t[1]
        while isinstance(n, tuple):
            n = n[-1]
        return str(n)
    if t == Z:
        return '0'
    if t[1] == 's':
        k, u = 0, t
        while u[0] == 'f' and u[1] == 's':
            k, u = k + 1, u[2][0]
        return str(k) if u == Z else '%s+%d' % (ts(u), k)
    if t == STAR:
        return '*'
    if t == A_:
        return 'a'
    if t == B_:
        return 'b'
    return '%s(%s)' % (t[1], ','.join(ts(a) for a in t[2]))


def arrow_str(f):
    return ' | '.join('%s->%s' % (ts(g), ts(t)) for g, t in f)


def tvars(t, acc=None):
    acc = {} if acc is None else acc
    if t[0] == 'v':
        acc.setdefault(t[1], t[2])
    else:
        for a in t[2]:
            tvars(a, acc)
    return acc


def occs(t, acc=None):
    acc = [] if acc is None else acc
    if t[0] == 'v':
        acc.append((t[1], t[2]))
    else:
        for a in t[2]:
            occs(a, acc)
    return acc


def subst(t, m):
    if t[0] == 'v':
        return m.get(t[1], t)
    return ('f', t[1], tuple(subst(a, m) for a in t[2]))


def rename(t, tag):
    if t[0] == 'v':
        return ('v', (tag, t[1]), t[2])
    return ('f', t[1], tuple(rename(a, tag) for a in t[2]))


def closed(t):
    return not tvars(t)


def mgu2(a, b):
    """mgu of a and b (variables NOT renamed apart); returns a resolving function or None."""
    bnd = vh.mgu([(a, b)])
    if bnd is None:
        return None
    return lambda t: vh.resolve(t, bnd)


def unifiable(a, b):
    return vh.unifiable(a, b)

# ------------------------------------------------------------------ closed values ----------


def values(s, d):
    """closed values of sort s with numerals <= d (a finite window of V_s)."""
    p = parse(s)
    if p == 'N':
        return [num(n) for n in range(d + 1)]
    if p == '1':
        return [STAR]
    op, a, b = p
    if op == '+':
        return [INL(x) for x in values(a, d)] + [INR(y) for y in values(b, d)]
    return [PAIR(x, y) for x in values(a, d) for y in values(b, d)]


def match(p, c, m=None):
    """first-order matching of pattern p against closed c; returns the binding dict or None."""
    m = {} if m is None else m

    def go(p, c):
        if p[0] == 'v':
            if p[1] in m:
                return m[p[1]] == c
            m[p[1]] = c
            return True
        if c[0] == 'v' or p[1] != c[1] or len(p[2]) != len(c[2]):
            return False
        return all(go(x, y) for x, y in zip(p[2], c[2]))
    return m if go(p, c) else None


def evalf(f, c):
    """outputs of presentation f at closed c: list of (alternative index, output term)."""
    out = []
    for k, (g, t) in enumerate(f):
        m = match(g, c)
        if m is not None:
            out.append((k, subst(t, m)))
    return out


def fun(f, c):
    """the value of a determinate exhaustive presentation at closed c (asserts uniqueness)."""
    r = evalf(f, c)
    assert len(r) == 1 and closed(r[0][1]), (arrow_str(f), ts(c), r)
    return r[0][1]


def exhaustive_window(f, s, d):
    return all(len(evalf(f, c)) == 1 for c in values(s, d))


def determinate(f):
    return all(set(tvars(t)) <= set(tvars(g)) for g, t in f)


def disjoint(f):
    return all(not unifiable(g1, g2) for (g1, _), (g2, _) in itertools.combinations(f, 2))

# ------------------------------------------------------------------ constellations ----------


def ray(sign, site, t):
    return ('ray', sign, site, t)


def arrow(f, i='i', o='o'):
    return [[ray(+1, i, g), ray(-1, o, t)] for g, t in f]


def present(X, i='i', o='o'):
    """constellation of single-leaf stars -> presentation (guard, output); None if not that shape."""
    out = []
    for st in X:
        gs = [r[3] for r in st if r[0] == 'ray' and r[1] == +1 and r[2] == i]
        os_ = [r[3] for r in st if r[0] == 'ray' and r[1] == -1 and r[2] == o]
        if len(gs) != 1 or len(os_) != 1 or len(st) != 2:
            return None
        out.append((gs[0], os_[0]))
    return out


def point(t, site='i'):
    return [[ray(-1, site, t)]]


def consumers(G, k=0, site='o'):
    return [[ray(+1, site, g)] for g in G] + [[] for _ in range(k)]

# ------------------------------------------------------------------ E2 conversion ----------


def sort2(s):
    if s is None:
        return None
    p = parse(s)
    if p in ('1', 'N'):
        return p
    return ('+' if p[0] == '+' else '*', sort2(p[1]), sort2(p[2]))


def term2(t):
    if t[0] == 'v':
        return ('V', t[1], sort2(t[2]))
    return ('F', t[1], tuple(term2(a) for a in t[2]))


def term1(t):
    if t[0] == 'V':
        return ('v', t[1], sort1(t[2]))
    return ('f', t[1], tuple(term1(a) for a in t[2]))


def sort1(s):
    if s is None:
        return None
    if s in ('1', 'N'):
        return s
    return (SUM if s[0] == '+' else PROD)(sort1(s[1]), sort1(s[2]))


def const2(X):
    return [[('ray', r[1], r[2], term2(r[3])) if r[0] == 'ray' else ('pad', term2(r[1]))
             for r in st] for st in X]


def const1(X):
    return [[('ray', r[1], r[2], term1(r[3])) if r[0] == 'ray' else ('pad', term1(r[1]))
             for r in st] for st in X]


def TY2(TY):
    return {k: sort2(v) for k, v in TY.items()}

# ------------------------------------------------------------------ verdicts ----------------


def v1(M, T, TY, VB=8):
    """E1 verdict: 'pass' | 'fail' | 'ovf' (a correct partial diagram needed a vertex > VB)."""
    res, info = vh.verdict(M, T, TY, VB, detail=True)
    if info.get('overflow'):
        # more diagrams can only add classes: two classes found already is a certain failure
        return 'fail' if info.get('n_classes', 0) >= 2 else 'ovf'
    return 'pass' if res else 'fail'


def v2(M, T, TY, K=3):
    """E2 verdict: 'pass' | 'fail' | 'inexact-pass' | 'inexact-fail' (a cyclic component found no
    solvable cover with <= K sheets, so its count 0 is bounded)."""
    res, info = vtb.verdict(const2(M), const2(T), TY2(TY), method='cover', K=K, detail=True)
    if info.get('fallback'):
        res2 = 'pass' if res else 'fail'
        return res2 if not info.get('overflow') else 'ovf'
    if info.get('exact', True):
        return 'pass' if res else 'fail'
    return 'inexact-pass' if res else 'inexact-fail'


def decided(v):
    return v in ('pass', 'fail')


def both(M, T, TY, VB=8, K=3):
    """(E1 verdict, E2 verdict, agreed verdict or None)."""
    a, b = v1(M, T, TY, VB), v2(M, T, TY, K)
    if decided(a) and decided(b):
        return a, b, (a if a == b else 'DISAGREE')
    if decided(a):
        return a, b, a
    if decided(b):
        return a, b, b
    return a, b, None

# ------------------------------------------------------------------ execution ---------------


def _cut_pieces(f, g, B):
    g2 = vh.relabel(g, {'i': 'm', 'o': 'o2'})
    return g2


def compose1(f, g, B, VB=14):
    """E1: executed wired cut g o f (f at {i,o} into B, g at {i,o} out of B), as a constellation
    at {i, o}, with the number of frozen rays."""
    g2 = vh.relabel(g, {'i': 'm', 'o': 'o2'})
    comp, ncorr, _, frozen = vh.wired_cut(f, g2, [('o', 'm', -1)], VB=VB, TY={'o': B, 'm': B})
    return vh.relabel(comp, {'o2': 'o'}), frozen


def compose2(f, g, B, VB=14):
    """E2: the same cut, executed by vtb.execute (duality D), cut rays frozen."""
    g2 = vh.relabel(g, {'i': 'm', 'o': 'o2'})
    z = ('v', 'zcut', B)
    K = [[ray(+1, 'o', z), ray(-1, 'm', z)]]
    X = const2(list(f) + K + list(g2))
    stars, ovf, n = vtb.execute(X, VB=VB, TY=None, duality='D')
    assert not ovf
    out, frozen = [], 0
    for st in stars:
        st1 = const1([st])[0]
        st2 = []
        for r in st1:
            if r[0] == 'ray' and r[2] in ('o', 'm'):
                frozen += 1
                st2.append(('pad', r[3]))
            elif r[0] == 'ray' and r[2] == 'o2':
                st2.append(('ray', r[1], 'o', r[3]))
            else:
                st2.append(r)
        out.append(st2)
    return out, frozen


def branchwise(f, g):
    """my own composite formula (TS Lemma A / H's T3): {(pi_a th, s_b th) : th = mgu(t_a, chi_b)}."""
    out = []
    for k, (pa, ta) in enumerate(f):
        for l, (cb, sb) in enumerate(g):
            pa_, ta_ = rename(pa, ('f', k)), rename(ta, ('f', k))
            cb_, sb_ = rename(cb, ('g', l)), rename(sb, ('g', l))
            r = mgu2(ta_, cb_)
            if r is None:
                continue
            out.append((r(pa_), r(sb_)))
    return out


def canon(X):
    return vh.canon_ps(X)


def canon_f(f):
    return vh.canon_ps(arrow(f))

# ------------------------------------------------------------------ generators --------------


class Fresh:
    def __init__(self, prefix='x'):
        self.k = 0
        self.p = prefix

    def __call__(self, s):
        self.k += 1
        return var('%s%d' % (self.p, self.k), s)


def refine_once(pat, s_of, fresh, rng, nat_depth=1):
    """refine one variable of pat exhaustively and disjointly (an eta-ref step):
    N: {0, s(y)} (or deeper: {0, ..., s^k(y)}); 1: {*}; A+B: {inl y, inr y'}; AxB: {pair(y, y')}."""
    vs = list(tvars(pat).items())
    if not vs:
        return [pat]
    n, s = rng.choice(vs)
    p = parse(s)
    if p == 'N':
        k = rng.randint(1, nat_depth)
        y = fresh('N')
        ims = [num(j) for j in range(k)] + [S(y, k)]
    elif p == '1':
        ims = [STAR]
    elif p[0] == '+':
        ims = [INL(fresh(p[1])), INR(fresh(p[2]))]
    else:
        ims = [PAIR(fresh(p[1]), fresh(p[2]))]
    return [subst(pat, {n: im}) for im in ims]


def random_split(s, rng, steps=3, fresh=None, nat_depth=2):
    """a random exhaustive disjoint linear split of sort s (a case tree)."""
    fresh = fresh or Fresh('g')
    pats = [fresh(s)]
    for _ in range(steps):
        cand = [i for i, p in enumerate(pats) if tvars(p)]
        if not cand:
            break
        i = rng.choice(cand)
        pats = pats[:i] + refine_once(pats[i], None, fresh, rng, nat_depth) + pats[i + 1:]
    return pats


def random_term(s, vars_by_sort, rng, depth=2, closed_only=False, pvar=0.35):
    """a random term of T_s whose variables are drawn from vars_by_sort (dict sort -> list)."""
    p = parse(s)
    pool = [] if closed_only else vars_by_sort.get(s, [])
    if pool and rng.random() < pvar:
        return rng.choice(pool)
    if p == 'N':
        k = rng.randint(0, depth)
        base_pool = [] if closed_only else vars_by_sort.get('N', [])
        base = rng.choice(base_pool) if base_pool and rng.random() < 0.5 else Z
        return S(base, k)
    if p == '1':
        return STAR
    if p[0] == '+':
        return INL(random_term(p[1], vars_by_sort, rng, depth, closed_only, pvar)) if rng.random() < 0.5 \
            else INR(random_term(p[2], vars_by_sort, rng, depth, closed_only, pvar))
    return PAIR(random_term(p[1], vars_by_sort, rng, depth, closed_only, pvar),
                random_term(p[2], vars_by_sort, rng, depth, closed_only, pvar))


def vars_of(pat):
    d = {}
    for n, s in tvars(pat).items():
        d.setdefault(s, []).append(('v', n, s))
    return d


def random_arrow(A, B, rng, steps=3, nat_depth=2, out_depth=2, fresh_out=False):
    """a random admissible exhaustive presentation A -> B (determinate unless fresh_out)."""
    fresh = Fresh('g%d_' % rng.randint(0, 10 ** 6))
    pats = random_split(A, rng, steps, fresh, nat_depth)
    f = []
    for g in pats:
        vb = vars_of(g)
        if fresh_out:
            fv = Fresh('w%d_' % rng.randint(0, 10 ** 6))
            for srt in [B, 'N', ONE]:
                vb.setdefault(srt, [])
                vb[srt] = vb[srt] + [fv(srt)]
        f.append((g, random_term(B, vb, rng, out_depth)))
    return f


def points(A, d=2, rng=None, extra=0):
    """points of A: closed values (window d), the generic point, partial points, + random terms."""
    pts = list(values(A, d))
    v = var('v', A)
    pts.append(v)
    rng = rng or random.Random(0)
    fr = Fresh('pv')
    for _ in range(extra):
        vb = {}
        for srt in ['N', ONE, A, TWO]:
            vb[srt] = [fr(srt) for _ in range(2)]
        pts.append(random_term(A, vb, rng, 2))
    return pts


def copoints(B, rng, n=4, d=1):
    """co-points of B: none, eps, and n random exhaustive splits."""
    out = [[], [[ray(+1, 'o', var('w', B))]]]
    for _ in range(n):
        G = random_split(B, rng, rng.randint(1, 3), Fresh('c'), nat_depth=2)
        out.append(consumers(G))
    return out


def random_test(A, B, rng, nstars=(1, 3), blank=(0, 1), depth=2):
    """a random typed interface test at {i: A, o: B}: stars of -i and +o rays, blank stars."""
    T = []
    fr = Fresh('t%d_' % rng.randint(0, 10 ** 6))
    for _ in range(rng.randint(*nstars)):
        vb = {}
        for srt in ['N', ONE, A, B]:
            vb[srt] = [fr(srt) for _ in range(2)]
        st = []
        r = rng.random()
        if r < 0.45:
            st.append(ray(-1, 'i', random_term(A, vb, rng, depth)))
        elif r < 0.8:
            st.append(ray(+1, 'o', random_term(B, vb, rng, depth)))
        else:
            st.append(ray(-1, 'i', random_term(A, vb, rng, depth)))
            st.append(ray(+1, 'o', random_term(B, vb, rng, depth)))
        T.append(st)
    for _ in range(rng.randint(*blank)):
        T.append([])
    return T


def battery(A, B, rng, n=60, d=2):
    """observer tests at {i: A, o: B}: graph probes, probe + blank, point + co-point tests, random."""
    tests = []
    vals_A, vals_B = values(A, d), values(B, d)
    for _ in range(n // 3):
        c, e = rng.choice(vals_A), rng.choice(vals_B)
        tests.append(point(c) + consumers([e]))
        tests.append(point(c) + consumers([e], 1))
    for _ in range(n // 6):
        a = rng.choice(points(A, d, rng, 3))
        C = rng.choice(copoints(B, rng, 2))
        tests.append(point(a) + C)
    while len(tests) < n:
        tests.append(random_test(A, B, rng))
    return tests
