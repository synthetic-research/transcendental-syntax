"""VTb c07: G6, reuse, on my executor. R17 (delta vs the case copiers), R18 (comonoid laws by my
own execution; naturality), R19 (absolute points = instance sets; images; not a product), R20 (the
replication boundary). Types as in TFb: 3 := 1+2."""
import itertools
import os
import random
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import vtb as V  # noqa: E402
import varrows as R  # noqa: E402
from vtb import ray, pair, inl, inr, STAR, ONE, TWO, SUM, PRD, A_, B_  # noqa: E402

THREE = SUM(ONE, TWO)
T22 = PRD(TWO, TWO)


def run(M, T, TY, **kw):
    r, info = V.verdict(M, T, TY, method='cover', K=2, detail=True, **kw)
    return r, info.get('exact') is False and info.get('classes') != 'inf'


def delta(ty, i='p', o0='q0', o1='q1'):
    x = R.fv(ty, 'x')
    return [[ray(+1, i, x), ray(-1, o0, x), ray(-1, o1, x)]]


def one_level(ty):
    if ty == ONE:
        pats = [STAR]
    elif ty[0] == '+':
        pats = [inl(R.fv(ty[1])), inr(R.fv(ty[2]))]
    else:
        pats = [pair(R.fv(ty[1]), R.fv(ty[2]))]
    return [[ray(+1, 'p', c), ray(-1, 'q0', c), ray(-1, 'q1', c)] for c in pats]


def ground(ty):
    return [[ray(+1, 'p', c), ray(-1, 'q0', c), ray(-1, 'q1', c)] for c in V.values(ty)]


print('== R17: delta_tau vs the one-level and the ground copier ==')
for ty in (TWO, THREE, T22, SUM(PRD(TWO, ONE), ONE)):
    sites = {'p': (+1, ty), 'q0': (-1, ty), 'q1': (-1, ty)}
    TY = {s: ty for s in sites}
    rng = random.Random(sum(map(ord, V.tyname(ty))))
    d = delta(ty)
    st = [0, 0, 0, 0]
    for _ in range(500):
        T = R.rand_test(sites, rng)
        r0, b0 = run(d, T, TY)
        r1, b1 = run(one_level(ty), T, TY)
        r2, b2 = run(ground(ty), T, TY)
        if b0 or b1 or b2:
            st[3] += 1
            continue
        st[0] += 1
        st[1] += r0 != r1
        st[2] += r0 != r2
    print('  %-12s decided %3d (bounded %3d): separations vs one-level %d, vs ground %d'
          % (V.tyname(ty), st[0], st[3], st[1], st[2]))

print('== R18: comonoid laws on the nose (my execution) ==')


def rel(stars, mp):
    return R.relabel(stars, mp)


for ty in (TWO, PRD(TWO, THREE)):
    d = delta(ty)

    x = R.fv(ty, 'x')
    triple = [[ray(+1, 'p', x), ray(-1, 't0', x), ray(-1, 't1', x), ray(-1, 't2', x)]]
    dl = rel(delta(ty), {'p': 'r0', 'q0': 's0', 'q1': 's1'})
    idr = rel(R.ident(ty)[2], {'p': 'r1', 'q': 's2'})
    left, _, f1 = R.cut(d, dl + idr, [('q0', 'r0', ty), ('q1', 'r1', ty)])
    idl = rel(R.ident(ty)[2], {'p': 'r0', 'q': 's0'})
    dr = rel(delta(ty), {'p': 'r1', 'q0': 's1', 'q1': 's2'})
    right, _, f2 = R.cut(d, idl + dr, [('q0', 'r0', ty), ('q1', 'r1', ty)])
    mp = {'s0': 't0', 's1': 't1', 's2': 't2'}
    print('  %s: (d x id) o d ~ps triple %s; (id x d) o d ~ps triple %s; frozen %d'
          % (V.tyname(ty), V.canon_ps(rel(left, mp)) == V.canon_ps(triple),
             V.canon_ps(rel(right, mp)) == V.canon_ps(triple), f1 + f2))
    epsl = [[ray(+1, 'r0', R.fv(ty, 'w'))]]
    c1, _, _ = R.cut(d, epsl + rel(R.ident(ty)[2], {'p': 'r1', 'q': 's'}), [('q0', 'r0', ty), ('q1', 'r1', ty)])
    c2, _, _ = R.cut(d, rel(R.ident(ty)[2], {'p': 'r0', 'q': 's'}) + [[ray(+1, 'r1', R.fv(ty, 'w'))]],
                     [('q0', 'r0', ty), ('q1', 'r1', ty)])
    idq = rel(R.ident(ty)[2], {'q': 's'})
    print('     (eps x id) o d ~ps id %s; (id x eps) o d ~ps id %s'
          % (V.canon_ps(c1) == V.canon_ps(idq), V.canon_ps(c2) == V.canon_ps(idq)))
    y1, y2 = R.fv(ty, 'y'), R.fv(ty, 'y')
    swap = [[ray(+1, 'r0', y1), ray(-1, 's1', y1)], [ray(+1, 'r1', y2), ray(-1, 's0', y2)]]
    c3, _, _ = R.cut(d, swap, [('q0', 'r0', ty), ('q1', 'r1', ty)])
    print('     swap o d ~ps d %s' % (V.canon_ps(rel(c3, {'s0': 'q0', 's1': 'q1'})) == V.canon_ps(d)))
    G = ground(ty)
    Gl = rel(G, {'p': 'r0', 'q0': 's0', 'q1': 's1'})
    Gr = rel(G, {'p': 'r1', 'q0': 's1', 'q1': 's2'})
    gl, _, _ = R.cut(G, Gl + idr, [('q0', 'r0', ty), ('q1', 'r1', ty)])
    gr, _, _ = R.cut(G, idl + Gr, [('q0', 'r0', ty), ('q1', 'r1', ty)])
    ge, _, _ = R.cut(G, epsl + rel(R.ident(ty)[2], {'p': 'r1', 'q': 's'}), [('q0', 'r0', ty), ('q1', 'r1', ty)])
    print('     ground copier: coassociative ~ps %s; counit ~ps id %s; counit result has %d stars'
          % (V.canon_ps(gl) == V.canon_ps(gr), V.canon_ps(ge) == V.canon_ps(idq), len(ge)))
    # counit up to ~=c: compare (eps x id) o G with id by random tests
    rng = random.Random(5)
    sep = dec = 0
    for _ in range(400):
        T = R.rand_test({'p': (+1, ty), 's': (-1, ty)}, rng)
        r1, b1 = run(ge, T, {'p': ty, 's': ty})
        r2, b2 = run(idq, T, {'p': ty, 's': ty})
        if b1 or b2:
            continue
        dec += 1
        sep += r1 != r2
    print('     (eps x id) o G vs id: %d decided, %d separate' % (dec, sep))

print('== R18: naturality over random determinate arrows ==')
rng = random.Random(11)
cnt = dict(n=0, delta=0, diag=0, bang_ps=0, bang_sep=0, bang_dec=0, fresh_ps=0, fresh_sep=0)
for it in range(60):
    A = rng.choice([TWO, THREE, T22])
    B = rng.choice([TWO, THREE])
    f = R.rand_arrow(A, B, rng)
    if rng.random() < 0.25 and A == T22:
        x = R.fv(TWO, 'n')
        f = (A, B, [[ray(+1, 'p', pair(x, x)), ray(-1, 'q', rng.choice(V.values(B)))],
                    [ray(+1, 'p', pair(A_, B_)), ray(-1, 'q', rng.choice(V.values(B)))],
                    [ray(+1, 'p', pair(B_, A_)), ray(-1, 'q', rng.choice(V.values(B)))]])
    cnt['n'] += 1
    fl = rel(f[2], {'p': 'r0', 'q': 's0'})
    fr = rel(f[2], {'p': 'r1', 'q': 's1'})
    lhs, _, _ = R.cut(delta(A), fl + fr, [('q0', 'r0', A), ('q1', 'r1', A)])
    rhs, _, _ = R.cut(f[2], delta(B, 'p2', 's0', 's1'), [('q', 'p2', B)])
    cnt['delta'] += V.canon_ps(lhs) == V.canon_ps(rhs)
    x = R.fv(A, 'x')
    diagA = (A, PRD(A, A), [[ray(+1, 'p', x), ray(-1, 'q', pair(x, x))]])
    xb = R.fv(B, 'x')
    diagB = (B, PRD(B, B), [[ray(+1, 'p', xb), ray(-1, 'q', pair(xb, xb))]])
    ff = R.pairing(R.compose(f, R.proj(A, A, 1))[0], R.compose(f, R.proj(A, A, 2))[0])
    l2 = R.compose(ff, diagA)[0]
    r2 = R.compose(diagB, f)[0]
    cnt['diag'] += V.canon_ps(l2[2]) == V.canon_ps(r2[2])
    bf = R.compose(R.bang(B), f)[0]
    cnt['bang_ps'] += V.canon_ps(bf[2]) == V.canon_ps(R.bang(A)[2])
    for _ in range(15):
        T = R.rand_test({'p': (+1, A), 'q': (-1, ONE)}, rng)
        a1, b1 = run(bf[2], T, {'p': A, 'q': ONE})
        a2, b2 = run(R.bang(A)[2], T, {'p': A, 'q': ONE})
        if b1 or b2:
            continue
        cnt['bang_dec'] += 1
        cnt['bang_sep'] += a1 != a2
    # fresh outputs
    g = R.rand_arrow(A, B, rng, fresh_out=1.0)
    gl = rel(g[2], {'p': 'r0', 'q': 's0'})
    gr = rel(g[2], {'p': 'r1', 'q': 's1'})
    lg, _, _ = R.cut(delta(A), gl + gr, [('q0', 'r0', A), ('q1', 'r1', A)])
    rg, _, _ = R.cut(g[2], delta(B, 'p2', 's0', 's1'), [('q', 'p2', B)])
    cnt['fresh_ps'] += V.canon_ps(lg) == V.canon_ps(rg)
    c0 = V.values(A)[0]
    d0, d1 = V.values(B)[0], V.values(B)[1]
    Tsep = [[ray(-1, 'p', c0)], [ray(+1, 's0', d0)], [ray(+1, 's1', d1)]]
    TYs = {'p': A, 's0': B, 's1': B}
    cnt['fresh_sep'] += run(lg, Tsep, TYs)[0] != run(rg, Tsep, TYs)[0]
print('  %(n)d arrows: (f x f) o delta ~ps delta o f: %(delta)d; (f x f) o Diag ~ps Diag o f: %(diag)d; '
      '! o f ~ps !: %(bang_ps)d (random tests: %(bang_dec)d decided, %(bang_sep)d separate)' % cnt)
print('  fresh outputs: (f x f) o delta ~ps delta o f in %(fresh_ps)d of %(n)d; separated by '
      '[-p(c)] + [+s0(d)] + [+s1(d\')] in %(fresh_sep)d' % cnt)

print('== R19: absolute points ==')


def points(ty, cap=60):
    """typed points up to renaming, sharing included (linear terms, then identifications)."""
    import vterms
    return vterms.all_terms(ty)[:cap]


def battery(ty, rng):
    T = [[], [[ray(+1, 'l', R.fv(ty, 'e'))]], [[]], [[ray(+1, 'l', R.fv(ty, 'e'))], []]]
    for c in V.values(ty):
        T.append([[ray(+1, 'l', c)]])
        T.append([[ray(+1, 'l', c)], []])
    for k in (2, 3):
        for S in itertools.combinations(V.values(ty), k):
            T.append([[ray(+1, 'l', c)] for c in S])
    for _ in range(10):
        T.append(R.rand_consumer('l', ty, rng))
    return T


for ty in (T22, PRD(TWO, THREE)):
    rng = random.Random(8)
    pts = points(ty)
    bat = battery(ty, rng)
    prof = {}
    for t in pts:
        prof[repr(t)] = tuple(V.verdict([[ray(-1, 'l', t)]], T, {'l': ty}) for T in bat)
    eq_same = eq_diff = sep_same = sep_diff = 0
    for s, t in itertools.combinations(pts, 2):
        same = V.inst(s) == V.inst(t)
        sep = prof[repr(s)] != prof[repr(t)]
        if same:
            eq_same += 1
            sep_same += sep
        else:
            eq_diff += 1
            sep_diff += sep
    print('  %s: %d points, %d tests; equal-instance pairs %d (separated %d); other pairs %d (separated %d)'
          % (V.tyname(ty), len(pts), len(bat), eq_same, sep_same, eq_diff, sep_diff))
x = R.fv(TWO, 'x')
diag = [[ray(+1, 'p', x), ray(-1, 'q', pair(x, x))]]
ppr = R.pairing(R.proj(TWO, TWO, 1), R.proj(TWO, TWO, 2))[2]


def pexec(s, stars, A):
    z = R.fv(A, 'z')
    X = [[ray(-1, 'c', s)], [ray(+1, 'c', z), ray(-1, 'p', z)]] + [list(st) for st in stars]
    return V.execute(X, VB=6)[0]


print('  Ex(v -> Diag) =', V.cstr(pexec(R.fv(TWO, 'v'), diag, TWO)),
      '; Ex(u -> <pi1,pi2>) =', V.cstr(pexec(R.fv(T22, 'u'), ppr, T22)),
      '; Ex(v -> delta) =', V.cstr(pexec(R.fv(TWO, 'v'), delta(TWO), TWO)))
v = R.fv(TWO, 'v')
w = R.fv(TWO, 'w')
pvv, pvw = pair(v, v), pair(v, w)
T = [[ray(+1, 'l', pair(A_, B_))]]
print('  [+l(pair(a,b))]: pair(v,v) %s, pair(v,w) %s' % (V.verdict([[ray(-1, 'l', pvv)]], T, {'l': T22}),
                                                         V.verdict([[ray(-1, 'l', pvw)]], T, {'l': T22})))
for i in (1, 2):
    e1 = pexec(pvv, R.proj(TWO, TWO, i)[2], T22)
    e2 = pexec(pvw, R.proj(TWO, TWO, i)[2], T22)
    print('  projection %d: Ex on pair(v,v) = %s, on pair(v,w) = %s, ~ps %s'
          % (i, V.cstr(e1), V.cstr(e2), V.canon_ps(e1) == V.canon_ps(e2)))
pi1g = [[ray(+1, 'p', c), ray(-1, 'q', c[2][0])] for c in V.values(T22)]
e1 = pexec(pvv, R.proj(TWO, TWO, 1)[2], T22)
e2 = pexec(pvv, pi1g, T22)
print('  pi1 vs its ground split on pair(v,v): %s vs %s; against the empty test: %s vs %s'
      % (V.cstr(e1), V.cstr(e2), V.verdict(e1, [], {'q': TWO}), V.verdict(e2, [], {'q': TWO})))

print('== R20: the replication boundary ==')
mp = [[ray(-1, 'l', A_), ray(-1, 'l', B_)]]
for part in ('h3c', 'none'):
    res = []
    for nm, T in (('empty', []), ('eps', [[ray(+1, 'l', R.fv(TWO, 'e'))]]), ('split', [[ray(+1, 'l', A_)], [ray(+1, 'l', B_)]])):
        res.append('%s %s' % (nm, V.verdict(mp, T, {'l': TWO}, method='brute' if part == 'none' else 'cover', partner=part)))
    print('  multi-ray point [-l(a), -l(b)] under %s: %s' % (part, ', '.join(res)))
x = R.fv(TWO, 'x')
dbl = [[ray(+1, 'p', x), ray(-1, 'q', x), ray(-1, 'q', x)]]
for part in ('h3c', 'none'):
    n = 0
    for s in (A_, B_, R.fv(TWO, 'v')):
        for C in ([], [[ray(+1, 'q', R.fv(TWO, 'e'))]], [[ray(+1, 'q', A_)], [ray(+1, 'q', B_)]]):
            n += V.verdict(dbl, [[ray(-1, 'p', s)]] + C, {'p': TWO, 'q': TWO}, method='brute' if part == 'none' else 'cover',
                           partner=part)
    print('  double-output arrow under %s: passes %d of 9 sequent tests' % (part, n))
eta2 = [[ray(+1, 'p', A_), ray(-1, 'q', A_)], [ray(+1, 'p', B_), ray(-1, 'q', B_)]]
copy = [[ray(-1, 'p', A_), ray(-1, 'p', B_)], [ray(+1, 'q', R.fv(TWO, 'w'))]]
X = eta2 + copy
P = V.partner_map(X, {'p': TWO, 'q': TWO})
ds, ovf = V.brute_diagrams(X, P, VB=8)
print('  eta_2 vs copycat, no partner condition: %d correct saturated diagrams (overflow %s); vertex counts %s;'
      ' a diagram holds both alternatives: %s' % (len(ds), ovf, [len(d[0]) for d in ds],
                                                  any(0 in d[0] and 1 in d[0] for d in ds)))
