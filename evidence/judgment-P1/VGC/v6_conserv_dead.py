"""VGC v6: R10 (conservativity) and R13 (the dead constellation), on my executor.
R10: (1) unlabelled unions: my verdicts (brute and shadow) against VTb's unmodified vtb.py and gcx;
     (2) determinate f, admissible g: Ex_sl vs plain Ex (loose and strict ~ps, verdicts);
     (3) ~ on R_c-shaped arrows against labelled tests: equal relations never separated;
     (4) M_c^gen hom-set sizes from ground determinate splits.
R13: (5) the dead point and dead arrow: typing, U_c^nd, behaviour as the empty relation;
     (6) (B1) at points meeting no guard with the dead repair; partial composites; (7) costs."""
import itertools
import os
import random
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import vbridge as BR
import vgx as X
import vgen as VG
from vgx import var, a, b, pr, UNIT, ONE, TWO, THREE, T22, S, P, inl, inr
G = BR.G
rng = random.Random(6006)
TYS = [ONE, TWO, THREE, T22, S(ONE, TWO)]

# (1)
st = dict(unions=0, outside=0, passes=0, mine_b_vs_vtb=0, mine_s_vs_vtb=0, gcx_vs_vtb=0, vtb_nonexact=0, unknown=0)
for it in range(400):
    A, B = rng.choice(TYS), rng.choice(TYS)
    f = VG.candidate(A, B, rng, rng.choice(['free', 'rc']), exhaustive=rng.random() < 0.7)
    T = [s_ for s_ in VG.test_pq(A, B, rng) if s_[1] is None]
    if rng.random() < 0.2:      # sometimes break the universe on purpose
        T.append((((+1, 'p', VG.rterm(A, rng, {}, prefix='bad')),), None))
    TY = {'p': A, 'q': B}
    wv, wi = BR.vtb_verdict(f, T, TY)
    vb = X.verdict(f, T, TY, VB=8)
    vs = X.verdict(f, T, TY, VB=8, method='shadow')
    g = G.verdict(BR.c_to_g(f), BR.c_to_g(T), BR.TY_to_g(TY))
    st['unions'] += 1
    st['outside'] += not X.Union([(f, 'M'), (T, 'T')], TY).check()
    st['passes'] += (vs is True)
    st['vtb_nonexact'] += (wi.get('exact') is False)
    st['unknown'] += (vb == 'unknown')
    st['mine_b_vs_vtb'] += (vb == wv) or vb == 'unknown'
    st['mine_s_vs_vtb'] += (vs == wv)
    st['gcx_vs_vtb'] += (g == wv)
print('(1) unlabelled unions:', st)

# (2)
st = dict(pairs=0, loose_equal=0, strict_equal=0, plain_in_Uc=0, tests=0, verdict_dis=0)
for it in range(120):
    A, B, C = rng.choice(TYS), rng.choice(TYS), rng.choice(TYS)
    # determinate R_c arrows: outputs use guard variables only
    def det(A_, B_):
        while True:
            f_ = VG.candidate(A_, B_, rng, 'rc')
            ok = True
            for s_, _ in f_:
                gv = {n for n, _ in X.var_occ(next(r[2] for r in s_ if r[1] == 'p'), [])}
                ov = {n for n, _ in X.var_occ(next(r[2] for r in s_ if r[1] == 'q'), [])}
                ok = ok and ov <= gv
            if ok:
                return f_
    f, g = det(A, B), det(B, C)
    sl, _ = X.compose(g, f, A, B, C)
    pl, _ = X.compose(g, f, A, B, C, sliced=False)
    st['pairs'] += 1
    st['loose_equal'] += (X.ps(sl) == X.ps(pl))
    st['strict_equal'] += (X.ps(sl, strict=True) == X.ps(pl, strict=True))
    st['plain_in_Uc'] += X.Union([(pl, 'M')], {'p': A, 'q': C}).check()
    for _ in range(5):
        T = VG.test_pq(A, C, rng)
        st['tests'] += 1
        st['verdict_dis'] += (X.verdict(sl, T, {'p': A, 'q': C}, method='shadow') != X.verdict(pl, T, {'p': A, 'q': C}, method='shadow'))
print('(2) determinate f, admissible g, Ex_sl vs plain Ex:', st)

# (3)
st = dict(pairs=0, tests=0, sep=0, labelled_tests=0, diff_pairs=0, diff_sep_closed=0)
for it in range(100):
    A, B = rng.choice(TYS), rng.choice(TYS)
    f = VG.candidate(A, B, rng, 'rc')
    R = X.rel(f)
    # an R_c-shaped arrow with the same relation: its ground split refinement (unlabelled, disjoint guards)
    if all(sum(1 for x, _ in R if x == c) == 1 for c in X.vals(A)):
        f2 = [(((+1, 'p', c), (-1, 'q', d)), None) for c, d in sorted(R, key=repr)]
    else:
        # fibres are instance sets; refine guards to closed values keeping each fibre's output term
        f2 = []
        for s_, _ in f:
            gp = next(r[2] for r in s_ if r[1] == 'p')
            op = next(r[2] for r in s_ if r[1] == 'q')
            for c in X.instset(gp):
                sb = X.unify_into([(gp, c)], {})
                f2.append((((+1, 'p', c), (-1, 'q', X.resolve(op, sb))), None))
    if X.rel(f2) != R:
        continue
    st['pairs'] += 1
    for _ in range(12):
        T = VG.test_pq(A, B, rng)
        st['tests'] += 1
        st['labelled_tests'] += any(l is not None for _, l in T)
        st['sep'] += (X.verdict(f, T, {'p': A, 'q': B}, method='shadow') != X.verdict(f2, T, {'p': A, 'q': B}, method='shadow'))
    g = VG.candidate(A, B, rng, 'rc')
    if X.rel(g) != R:
        st['diff_pairs'] += 1
        c, d = next(iter(X.rel(g) ^ R))
        T = [(((-1, 'p', c),), None), (((+1, 'q', d),), None)]
        st['diff_sep_closed'] += (X.verdict(f, T, {'p': A, 'q': B}) != X.verdict(g, T, {'p': A, 'q': B}))
print('(3) ~ on R_c-shaped arrows (U_c^nd tests, labelled ones included):', st)

# (4)
for A, B in [(TWO, TWO), (T22, TWO), (S(TWO, ONE), TWO), (TWO, S(TWO, ONE))]:
    funcs = set()
    for img in itertools.product(X.vals(B), repeat=len(X.vals(A))):
        f = [(((+1, 'p', c), (-1, 'q', d)), None) for c, d in zip(X.vals(A), img)]
        sig = tuple(X.verdict(f, [(((-1, 'p', c),), None), (((+1, 'q', d),), None)], {'p': A, 'q': B})
                    for c in X.vals(A) for d in X.vals(B))
        funcs.add(sig)
    print('(4) M_c^gen(%s, %s): %d classes separated by closed probes; |B|^|A| = %d' % (
        X.tyname(A), X.tyname(B), len(funcs), len(X.vals(B)) ** len(X.vals(A))))

# (5) the dead constellation
k = 'k'
dead_pt = [(((-1, 'q', var('dv', TWO)), (+1, k, a)), None), (((-1, k, b),), None)]
TYd = {'q': TWO, k: TWO}
print('(5) dead point', X.show_c(dead_pt), ': typed', all(X.star_typed(s_, TYd) for s_, _ in dead_pt))
res = {}
for it in range(150):
    T = VG.test_q(TWO, rng)
    vv = X.verdict(dead_pt, T, TYd, method='shadow')
    nblank = sum(1 for s_, _ in T if s_ == ())
    res[(vv, nblank == 1)] = res.get((vv, nblank == 1), 0) + 1
print('    verdict against random tests at {q}, keyed (verdict, exactly one blank star):', res)
print('    in U_c^nd with a consumer:', X.Union([(dead_pt, 'M'), ([(((+1, 'q', a),), None)], 'T')], TYd).check())
print('    dead point against the empty test: ', X.verdict(dead_pt, [], TYd, detail=True),
      '; the empty constellation against the empty test:', X.verdict([], [], TYd, detail=True))


def dead_arrow(A, B):
    x, y = var(VG.fresh('dx'), A), var(VG.fresh('dy'), B)
    return [(((+1, 'p', x), (-1, 'q', y), (+1, 'dk', a)), None), (((-1, 'dk', b),), None)]


def ex_dead_compose(g, f, A, B, C):
    """Ex_sl with the dead repair: an unrealisable cut component executes to the dead arrow."""
    r, info = X.compose(g, f, A, B, C, extra_TY={'dkf': TWO, 'dkg': TWO})
    # a dead input stays inside its component: the result's stars then carry no 'dk' site;
    # an unrealisable component executes to nothing, which the repair replaces by the dead arrow
    return (r if r else dead_arrow(A, C)), info


def rel_dead(C):
    stars = [s_ for s_, _ in C]
    if any(r[1] == 'dk' for s_ in stars for r in s_):
        return frozenset()
    return X.rel(C)


# (6)
st = dict(points0=0, tests=0, dis_dead=0, dis_plain_sl=0)
for it in range(120):
    A, B = rng.choice([TWO, THREE, T22]), rng.choice([TWO, THREE])
    f = VG.candidate(A, B, rng, rng.choice(['rc', 'lab']), exhaustive=False)
    covered = set()
    for s_, _ in f:
        covered |= X.instset(next(r[2] for r in s_ if r[1] == 'p'))
    unc = [c for c in X.vals(A) if c not in covered]
    if not unc:
        continue
    c = rng.choice(unc)
    pt = [(((-1, 'pt', c),), None)]
    st['points0'] += 1
    sl, _ = X.apply(f, pt, A, B)
    x, y = var(VG.fresh('dx'), B), None
    dead = [(((-1, 'q', x), (+1, 'dk', a)), None), (((-1, 'dk', b),), None)]
    for _ in range(5):
        T = VG.test_q(B, rng)
        z = var(VG.fresh('kz'), A)
        K = [(((+1, 'pt', z), (-1, 'p', z)), None)]
        lhs = X.verdict(f, pt + K + T, {'pt': A, 'p': A, 'q': B}, method='shadow')
        st['tests'] += 1
        st['dis_dead'] += (lhs != X.verdict(dead, T, {'q': B, 'dk': TWO}, method='shadow'))
        st['dis_plain_sl'] += (lhs != X.verdict(sl, T, {'q': B}, method='shadow'))
print('(6) points meeting no guard of a partial candidate:', st)
st = dict(pairs=0, rel_ok=0, empty=0, assoc_rel=0, triples=0)
for it in range(120):
    A, B, C, D = rng.choice([TWO, THREE]), rng.choice([TWO, THREE]), rng.choice([TWO, THREE]), rng.choice([TWO, THREE])
    f = VG.candidate(A, B, rng, rng.choice(['rc', 'lab']), exhaustive=False)
    g = VG.candidate(B, C, rng, rng.choice(['rc', 'lab']), exhaustive=False)
    h = VG.candidate(C, D, rng, rng.choice(['rc', 'lab']), exhaustive=False)
    try:
        gf, _ = ex_dead_compose(g, f, A, B, C)
    except ValueError:
        continue
    st['pairs'] += 1
    want = X.rcomp(X.rel(g), X.rel(f))
    got = rel_dead(gf)
    st['rel_ok'] += (got == want)
    st['empty'] += (not want)
    try:
        hg, _ = ex_dead_compose(h, g, B, C, D)
        l1, _ = ex_dead_compose(hg, f, A, B, D)
        r1, _ = ex_dead_compose(h, gf, A, C, D)
    except ValueError as e:
        st.setdefault('raised', 0)
        st['raised'] += 1
        continue
    st['triples'] += 1
    st['assoc_rel'] += (rel_dead(l1) == rel_dead(r1) == X.rcomp(X.rel(h), want))
print('    partial composites with the dead repair:', st)
# (7) costs: the dead arrow versus the empty constellation; located?
da = dead_arrow(TWO, TWO)
T = [(((-1, 'p', a),), None)]
print('(7) dead arrow', X.show_c(da), 'vs empty constellation against [-p(a)]:',
      X.verdict(da, T, {'p': TWO, 'q': TWO, 'dk': TWO}), X.verdict([], T, {'p': TWO, 'q': TWO}),
      '; sites of the dead arrow outside {p, q}:', sorted({r[1] for s_, _ in da for r in s_} - {'p', 'q'}))
