"""VGC v8: my unlabelled R_c+ families through TFb's executor gvh.py (VH's vh.py + nested sorts;
an unmodified copy, gc_copy/ref/gvh_orig.py): R10's 'unlabelled verdicts unchanged' and my
executor's R_c+ verdicts, on a fourth, independently written executor.  Also f (x) g: relations
and bifunctoriality (R11's monoidal claim)."""
import itertools
import os
import random
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import vbridge as BR
import vgx as X
import vgen as VG
from vgx import var, a, b, pr, UNIT, ONE, TWO, THREE, T22, S, P
import gvh_orig as H

def ty_h(t):
    if t == X.ONE:
        return H.ONE
    return ('+' if t[0] == 'S' else 'x', ty_h(t[1]), ty_h(t[2]))


def term_h(t):
    if t[0] == 'var':
        return ('v', t[1], ty_h(t[2]))
    return ('f', t[1], tuple(term_h(z) for z in t[2]))


def c_h(C):
    assert all(l is None for _, l in C)
    return [[H.ray(r[0], r[1], term_h(r[2])) for r in st] for st, _ in C]


rng = random.Random(8080)
TYS = [ONE, TWO, THREE, T22, S(ONE, TWO)]
st = dict(unions=0, gvh_overflow=0, compared=0, agree=0, mine_unknown=0, cyclic=0)
bad = []
for it in range(500):
    A, B = rng.choice(TYS), rng.choice(TYS)
    f = VG.candidate(A, B, rng, rng.choice(['free', 'rc']), exhaustive=rng.random() < 0.7)
    T = [s_ for s_ in VG.test_pq(A, B, rng) if s_[1] is None]
    TY = {'p': A, 'q': B}
    hv, hi = H.verdict(c_h(f), c_h(T), {k: ty_h(v) for k, v in TY.items()}, VB=8, detail=True)
    mv = X.verdict(f, T, TY, VB=8)
    st['unions'] += 1
    st['cyclic'] += any(len(s_) == 2 for s_, _ in T)
    if hi.get('overflow'):
        st['gvh_overflow'] += 1
        continue
    if mv == 'unknown':
        st['mine_unknown'] += 1
        continue
    st['compared'] += 1
    st['agree'] += (hv == mv)
    if hv != mv:
        bad.append((X.show_c(f), X.show_c(T), hv, hi, mv))
print('(1) unlabelled R_c+ unions, my verdict (brute, VB 8) vs TFb gvh.py (VB 8, overflow = fail, so compared only without overflow):', st)
for x in bad[:10]:
    print('   ', x)


# (2) f (x) g by joint refinement: relation R_f x R_g, and (f x g) o (f' x g') ~ (f o f') x (g o g')
def tensor(f, g, A1, B1, A2, B2):
    alts = []
    labelled = any(l is not None for _, l in f + g)
    for (s1, _), (s2, _) in itertools.product(f, g):
        def ren(t):
            if t[0] == 'var':
                return var(('T', t[1]), t[2])
            return ('fn', t[1], tuple(ren(z) for z in t[2]))
        g1 = next(r[2] for r in s1 if r[1] == 'p')
        o1 = next(r[2] for r in s1 if r[1] == 'q')
        g2 = ren(next(r[2] for r in s2 if r[1] == 'p'))
        o2 = ren(next(r[2] for r in s2 if r[1] == 'q'))
        alts.append(((+1, 'p', pr(g1, g2)), (-1, 'q', pr(o1, o2))))
    lab = VG.fresh('TT') if (labelled and len(alts) >= 2) else None
    return [(s_, lab) for s_ in alts]


ok_rel = ok_fun = n = 0
for it in range(60):
    A1, B1, C1 = rng.choice([TWO, ONE]), rng.choice([TWO, ONE]), rng.choice([TWO, ONE])
    A2, B2, C2 = rng.choice([TWO, ONE]), rng.choice([TWO, ONE]), rng.choice([TWO, ONE])
    f = VG.candidate(A1, B1, rng, rng.choice(['free', 'rc', 'lab']))
    f2 = VG.candidate(B1, C1, rng, rng.choice(['free', 'rc', 'lab']))
    g = VG.candidate(A2, B2, rng, rng.choice(['free', 'rc', 'lab']))
    g2 = VG.candidate(B2, C2, rng, rng.choice(['free', 'rc', 'lab']))
    t1 = tensor(f, g, A1, B1, A2, B2)
    want = frozenset((pr(c, c2), pr(d, d2)) for c, d in X.rel(f) for c2, d2 in X.rel(g))
    ok_rel += (X.rel(t1) == want)
    lhs, _ = X.compose(tensor(f2, g2, B1, C1, B2, C2), t1, P(A1, A2), P(B1, B2), P(C1, C2))
    c1, _ = X.compose(f2, f, A1, B1, C1)
    c2, _ = X.compose(g2, g, A2, B2, C2)
    rhs = tensor(c1, c2, A1, C1, A2, C2)
    ok_fun += (X.rel(lhs) == X.rel(rhs))
    n += 1
print('(2) f (x) g: relation = R_f x R_g in %d / %d; (f\' x g\') o (f x g) ~ (f\' o f) x (g\' o g) (relations) in %d / %d'
      % (ok_rel, n, ok_fun, n))
