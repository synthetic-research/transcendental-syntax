"""GC g7 (gate C3(d)): conservativity of the sliced regime and of Ex_sl.
(1) Unlabelled unions: gcx and vtbnd (labels=None) give VTb's unmodified vtb.py verdicts (copy in
    ref/vtb_orig.py), on random R_c+ unions: members, non-members, and tests outside U_c.
(2) Ex_sl = Ex on determinate R_c+ arrows: the composite's single labelled bundle is R_c's inferred
    split of plain Ex (~ps), and the verdicts agree on random tests (unlabelled and labelled).
(3) ~ on R_c+ determinate arrows is unchanged by the new (labelled) tests: an arrow and its ground
    split are never separated; arrows with different functions are separated by a closed probe.
(4) M_c^gen's hom-set sizes |B|^|A| (determinate ground splits up to ~), so M_c^gen ~ FinSet_{≠∅}
    is unchanged.
Evidence only."""
import itertools
import os
import random
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(here, 'ref'))
import gcx as G
import gcgen as R
import gchelp as H
import bridge as BR
import vtb_orig as VO
from gcx import V, TWO, THREE, T22, ONE, SUM

rng = random.Random(77)
TYS = [TWO, THREE, T22, SUM(ONE, TWO)]
c1 = dict(unions=0, gcx_vs_orig=0, vtbnd_vs_orig=0, outside_Uc=0, passes=0)
for k in range(400):
    A, B = rng.choice(TYS), rng.choice(TYS)
    exh = rng.random() < 0.7
    f = R.rand_candidate(A, B, rng, mode='rc', exhaustive=exh)
    T = [(st, None) for st, _ in R.rand_test_pq(A, B, rng)]
    TY = {'p': A, 'q': B}
    Ms, _ = BR.sliced_to_w(f)
    Ts, _ = BR.sliced_to_w(T)
    TYw = {kk: BR.ty_to_w(t) for kk, t in TY.items()}
    o, oi = VO.verdict(Ms, Ts, TYw, method='cover', K=4, detail=True)
    g = G.verdict(f, T, TY)
    w, _ = BR.wverdict(f, T, TY)
    c1['unions'] += 1
    c1['gcx_vs_orig'] += (g != o)
    c1['vtbnd_vs_orig'] += (w != o)
    c1['outside_Uc'] += ('why' in oi)
    c1['passes'] += bool(o)
print('(1) unlabelled unions (mismatch counts against VTb unmodified):', c1)

# ---------------------------------------------------------------- (2) Ex_sl = Ex, determinate --
rng = random.Random(78)


def det_arrow(A, B, rng):
    """a determinate R_c+ admissible arrow: an R_c split whose outputs use guard variables only."""
    while True:
        f = R.rand_candidate(A, B, rng, mode='rc', fresh=0.0)
        if all(set(G.tvars([r[2] for r in s if r[1] == 'q'][0])) <= set(G.tvars([r[2] for r in s if r[1] == 'p'][0]))
               for s, _ in f):
            return f


c2 = dict(pairs=0, ps_equal=0, tests=0, verdict_dis=0)
for k in range(150):
    A, B, C = rng.choice(TYS), rng.choice(TYS), rng.choice(TYS)
    f = det_arrow(A, B, rng)
    g = R.rand_candidate(B, C, rng, mode='rc')
    sl, _ = G.compose(g, f, A, B, C, slice_=True)
    pl, _ = G.compose(g, f, A, B, C, slice_=False)
    c2['pairs'] += 1
    c2['ps_equal'] += (G.canon_ps(sl) == G.canon_ps(pl))
    TY = {'p': A, 'q': C}
    for _ in range(6):
        T = R.rand_test_pq(A, C, rng)
        a, b = G.verdict(sl, T, TY), G.verdict(pl, T, TY)
        c2['tests'] += 1
        c2['verdict_dis'] += (a != b)
print('(2) determinate f, admissible g: Ex_sl vs plain Ex:', c2)

# ---------------------------------------------------------------- (3) ~ unchanged ------------
rng = random.Random(79)
c3 = dict(pairs=0, tests=0, sep_same_function=0, diff_pairs=0, diff_separated=0, disagree=0)
for k in range(120):
    A, B = rng.choice(TYS), rng.choice(TYS)
    f = det_arrow(A, B, rng)
    Rf = G.arrow_rel(f, A, B)
    fg = [(((+1, 'p', c), (-1, 'q', d)), None) for (c, d) in sorted(Rf, key=repr)]   # ground split
    TY = {'p': A, 'q': B}
    c3['pairs'] += 1
    for _ in range(15):
        T = R.rand_test_pq(A, B, rng)                        # labelled tests included
        a, b = G.verdict(f, T, TY), G.verdict(fg, T, TY)
        wa, _ = BR.wverdict(f, T, TY)
        wb, _ = BR.wverdict(fg, T, TY)
        c3['tests'] += 1
        c3['sep_same_function'] += (a != b)
        c3['disagree'] += (a != wa) + (b != wb)
    g = det_arrow(A, B, rng)
    Rg = G.arrow_rel(g, A, B)
    if Rg != Rf:
        c3['diff_pairs'] += 1
        sep = any(G.verdict(f, [(((-1, 'p', c),), None), (((+1, 'q', d),), None)], TY) !=
                  G.verdict(g, [(((-1, 'p', c),), None), (((+1, 'q', d),), None)], TY) for (c, d) in Rf ^ Rg)
        c3['diff_separated'] += sep
print('(3) ~ on determinate arrows under U_c^nd tests:', c3)

# ---------------------------------------------------------------- (4) hom-set sizes ----------
for A, B in [(TWO, TWO), (T22, TWO), (THREE, TWO), (TWO, THREE)]:
    vals_A, vals_B = G.values(A), G.values(B)
    sigs = set()
    for img in itertools.product(vals_B, repeat=len(vals_A)):
        f = [(((+1, 'p', c), (-1, 'q', d)), None) for c, d in zip(vals_A, img)]
        sig = tuple(G.verdict(f, [(((-1, 'p', c),), None), (((+1, 'q', d),), None)], {'p': A, 'q': B})
                    for c in vals_A for d in vals_B)
        sigs.add(sig)
    print('(4) M_c^gen(%s, %s): %d classes (|B|^|A| = %d)' % (G.tname(A), G.tname(B), len(sigs),
                                                           len(vals_B) ** len(vals_A)))
