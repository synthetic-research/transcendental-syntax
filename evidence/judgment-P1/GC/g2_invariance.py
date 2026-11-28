"""GC g2: evidence for Lemma I and Corollary C1 (single-leaf candidates are ~ iff their ground
relations are equal), in U_c^nd and in R_c+ (unlabelled) alone.
For random candidates f (labelled bundles with overlapping guards, inferred R_c splits, single
stars; exhaustive), compare f with presentations of the same ground relation (the ground bundle;
a bundle with a duplicated alternative; for R_c+ splits the eta-refinement of one guard variable)
against random typed interface tests at {p, q} (points, point bundles, consumers, splits, labelled
consumer bundles, relay stars, blank stars).  Expect 0 separations.  For pairs with different
relations, a closed probe must separate.  Every verdict on gcx and on vtbnd (cover); 'unknown' and
non-exact cover verdicts are counted separately.  Evidence only."""
import os
import random
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import gcx as G
import gcgen as R
import bridge as BR
from gcx import TWO, THREE, T22, ONE, SUM

rng = random.Random(20261128)
PAIRS = [(TWO, TWO), (TWO, T22), (T22, TWO), (THREE, TWO), (SUM(ONE, TWO), T22), (ONE, T22), (T22, T22)]
NCAND = 300
NTEST = 30
stats = dict(pairs_equal=0, tests=0, sep_equal=0, disagree=0, unknown=0, nonexact=0,
             pairs_diff=0, diff_separated_by_probe=0)
outcome = {}


def verd(M, T, TY):
    g, gi = G.verdict(M, T, TY, detail=True)
    w, wi = BR.wverdict(M, T, TY, method='cover', K=4)
    if g == 'unknown':
        stats['unknown'] += 1
        return None
    if not wi.get('exact', True):
        stats['nonexact'] += 1
    if g != w:
        stats['disagree'] += 1
        print('DISAGREE', G.cstr(M), '|', G.cstr(T), g, w, wi)
    key = 'pass' if g else ('fail:' + str(gi.get('why', 'classes=%s' % (gi.get('classes'),))))
    outcome[key] = outcome.get(key, 0) + 1
    return g


def eta_refine(f, A):
    """R_c+ only: refine the first variable guard of f (a split or a single star) into closed
    values of its sort (an exhaustive, disjoint refinement), keeping the split inferred."""
    out = []
    done = False
    for st, lab in f:
        pi = st[0][2] if st[0][1] == 'p' else st[1][2]
        vs = G.tvars(pi)
        if not done and vs:
            n, s = vs[0]
            for c in G.values(s):
                out.append((tuple((r[0], r[1], G.subst(r[2], {n: c})) for r in st), lab))
            done = True
        else:
            out.append((st, lab))
    return out


for k in range(NCAND):
    A, B = PAIRS[k % len(PAIRS)]
    TY = {'p': A, 'q': B}
    f = R.rand_candidate(A, B, rng, mode='mixed')
    Rf = G.arrow_rel(f, A, B)
    pres = [('ground', R.ground_bundle(Rf))]
    lab = f[0][1] or 'D%d' % k
    pres.append(('dup', [(st, lab) for st, _ in f] + [(f[0][0], lab)]))
    if all(l is None for _, l in f):
        pres.append(('eta', eta_refine(f, A)))
    for name, f2 in pres:
        assert G.arrow_rel(f2, A, B) == Rf
        stats['pairs_equal'] += 1
        for _ in range(NTEST):
            T = R.rand_test_pq(A, B, rng)
            a, b = verd(f, T, TY), verd(f2, T, TY)
            if a is None or b is None:
                continue
            stats['tests'] += 1
            if a != b:
                stats['sep_equal'] += 1
                print('SEPARATED (equal relations)', name, G.cstr(f), '|', G.cstr(f2), '|', G.cstr(T), a, b)
    g = R.rand_candidate(A, B, rng, mode='mixed')
    Rg = G.arrow_rel(g, A, B)
    if Rg != Rf:
        stats['pairs_diff'] += 1
        sep = False
        for (c, d) in sorted(Rf ^ Rg, key=repr):
            T = [(((-1, 'p', c),), None), (((+1, 'q', d),), None)]
            if verd(f, T, TY) != verd(g, T, TY):
                sep = True
                break
        stats['diff_separated_by_probe'] += sep
print('U_c^nd, random candidates over', [(G.tname(a), G.tname(b)) for a, b in PAIRS])
for k, v in stats.items():
    print('  %-26s %s' % (k, v))
print('  verdict breakdown (all single verdicts, both members of each pair):')
for k in sorted(outcome):
    print('     %-40s %d' % (k, outcome[k]))

# ---------------------------------------------------------------- R_c+ alone ------------------
rng = random.Random(7)
st2 = dict(pairs=0, tests=0, sep=0, disagree_vtb=0)
for k in range(40):
    A, B = PAIRS[k % len(PAIRS)]
    TY = {'p': A, 'q': B}
    f = R.rand_candidate(A, B, rng, mode='rc')
    f2 = eta_refine(f, A)
    if G.canon_ps(f2) == G.canon_ps(f):
        continue
    st2['pairs'] += 1
    for _ in range(NTEST):
        T = R.rand_test_pq(A, B, rng)
        T = [(st, None) for st, lab in T]             # unlabelled: an R_c+ test
        if any(lab is not None for _, lab in T):
            continue
        a, b = G.verdict(f, T, TY), G.verdict(f2, T, TY)
        wa, _ = BR.wverdict(f, T, TY)
        wb, _ = BR.wverdict(f2, T, TY)
        if 'unknown' in (a, b):
            continue
        st2['tests'] += 1
        st2['sep'] += (a != b)
        st2['disagree_vtb'] += (a != wa) + (b != wb)
print('R_c+ alone (unlabelled candidates and tests; vtbnd with labels=None is VTb unchanged):')
for k, v in st2.items():
    print('  %-26s %s' % (k, v))
