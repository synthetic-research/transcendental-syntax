"""GC g1 (gate C1): (K1), (K2), (K3) as one phenomenon.  For each minimal example:
  * the cut union's correct saturated diagrams and their shadow classes (vtbnd's brute enumerator,
    and gcx's skeleton enumeration);
  * plain Ex: whether R_c re-infers each shadow class as a split of the result (the criterion);
  * the verdicts that fail under Ex, and the same verdicts under Ex_sl.
Every verdict is computed on gcx (ground-relation counter) and on vtbnd (VTb's cover counter).
Evidence only."""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import gcx as G
import vtbnd as W
import bridge as BR
from gcx import V, inl, inr, pair, STAR, A_, B_, ONE, TWO, T22


def both(M, T, TY):
    g, gi = G.verdict(M, T, TY, detail=True)
    wc, wi = BR.wverdict(M, T, TY, method='cover')
    assert g == wc, (G.cstr(M), G.cstr(T), g, gi, wc, wi)
    return g, gi.get('classes', gi.get('why'))


def wex(parts, TY):
    """vtbnd Ex_sl of a cut union given as gcx parts: (stars, labels, ovf, #diagrams, #classes)."""
    X, labs, sides = [], [], []
    for C, side in parts:
        s, l = BR.sliced_to_w(C)
        X += s
        labs += [None if a is None else (side, a) for a in l]
        sides += [side] * len(s)
    TYw = {k: BR.ty_to_w(t) for k, t in TY.items()}
    return W.execute_sl(X, sides, labs, TYw, VB=12)


def reinferred(C, TY):
    """for a plain result C (no labels): is it in U_c (R_c's inferred splits), and its vertices."""
    U = G.Union([(C, 'r')], TY)
    ok = U.build()
    return ok, (U.why if not ok else sorted(len(idx) for idx, _ in U.vertices.values()))


def report(title, parts, TY, out_TY, cut, tests, member_side_first=True):
    print('=' * 100)
    print(title)
    for C, side in parts:
        print('   %s: %s' % (side, G.cstr(C)))
    plain, info = G.ex_sl(parts, TY, cut_sites=cut, keep_labels=False)
    sl, info2 = G.ex_sl(parts, TY, cut_sites=cut, keep_labels=True)
    ws, wl, wovf, wnd, wnc = wex(parts, TY)
    print('   cut union: gcx %d correct diagrams in %d skeleton component(s); vtbnd %d correct '
          'saturated diagrams in %d shadow class(es), overflow %s' % (
              info['diagrams'], info['components'], wnd, wnc, wovf))
    print('   plain Ex   = %s' % G.cstr(plain))
    print('   R_c re-inference on plain Ex: %s' % (reinferred(plain, out_TY),))
    print('   Ex_sl      = %s' % G.cstr(sl))
    wsl = BR.sliced_from_w(ws, wl)
    same = G.canon_ps(wsl) == G.canon_ps(sl)
    print('   vtbnd Ex_sl = %s   (~ps equal to gcx Ex_sl: %s)' % (G.cstr(wsl), same))
    assert same
    for tname, T, lhs in tests:
        lv = both(*lhs) if lhs else None
        pv = both(plain, T, out_TY)
        sv = both(sl, T, out_TY)
        print('   test %-22s  left(unexecuted)=%-14s  Ex: %-34s  Ex_sl: %s' % (
            tname, lv, pv, sv))
    return plain, sl


u1 = V('u', ONE)
x2, y2, v2, w2, z2 = V('x', TWO), V('y', TWO), V('v', TWO), V('w', TWO), V('z', TWO)
eps_q = [(((+1, 'q', V('e', TWO)),), None)]

# ---------------------------------------------------------------- (K1) composition ------------
# f = [+p(x:1), -q(v:2)] : 1 -> 2 (a member with a fresh output); g = eta_2 : 2 -> 2 (a split).
f = [(((+1, 'p', u1), (-1, 'c', v2)), None)]
g = [(((+1, 'd', A_), (-1, 'q', A_)), None), (((+1, 'd', B_), (-1, 'q', B_)), None)]
zc = V('zc', TWO)
K = [(((+1, 'c', zc), (-1, 'd', zc)), None)]
TYc = {'p': ONE, 'c': TWO, 'd': TWO, 'q': TWO}
TYo = {'p': ONE, 'q': TWO}
pt1 = [(((-1, 'p', STAR),), None)]
tests = []
for name, T in [('[-p(*)] + eps', pt1 + eps_q), ('[-p(*)] + [+q(a)]', pt1 + [(((+1, 'q', A_),), None)]),
                ('[-p(*)] + empty', pt1)]:
    # left: f against K + g + T (R9's left-hand side), sites p, c, d, q
    tests.append((name, T, (f, K + g + T, TYc)))
plain1, sl1 = report('(K1) f before a split g: f = [+p(x:1), -c(v:2)], K, g = eta_2 at {d, q}',
                     [(f, 'f'), (K, 'K'), (g, 'g')], TYc, TYo, ('c', 'd'), tests)
print('   f itself against the same tests (f should be ~ g o f, since g ~ id):')
fo = [(((+1, 'p', u1), (-1, 'q', v2)), None)]
for name, T, _ in tests:
    print('      %-22s %s' % (name, both(fo, T, TYo)))

# second (K1) instance: g' : 2 -> 2x2, a -> pair(a,b), b -> pair(b,a)
g2 = [(((+1, 'd', A_), (-1, 'q', pair(A_, B_))), None), (((+1, 'd', B_), (-1, 'q', pair(B_, A_))), None)]
TYc2 = {'p': ONE, 'c': TWO, 'd': TWO, 'q': T22}
TYo2 = {'p': ONE, 'q': T22}
plain2, sl2 = report("(K1') f before g' = [a -> pair(a,b), b -> pair(b,a)]", [(f, 'f'), (K, 'K'), (g2, 'g')],
                     TYc2, TYo2, ('c', 'd'), [])
R = G.arrow_rel(sl2, ONE, T22)
print('   ground relation of Ex_sl(f, g\') = %s' % sorted(BR.rel_str(R)))
fib = frozenset(d for (c, d) in R)
cands = set()
for t in [pair(V('s', TWO), V('t', TWO)), pair(V('s', TWO), V('s', TWO)), V('s', T22),
          pair(A_, V('s', TWO)), pair(B_, V('s', TWO)), pair(V('s', TWO), A_), pair(V('s', TWO), B_)]:
    cands.add(G.inst(t))
for a in (A_, B_):
    for b in (A_, B_):
        cands.add(G.inst(pair(a, b)))
print('   fibre at * = %s; equal to the instance set of some term of T_(2x2): %s  (all %d instance '
      'sets of T_(2x2) enumerated)' % (sorted(BR.set_str(fib)), fib in cands, len(cands)))

# ---------------------------------------------------------------- (K2) generic point ---------
fs = [(((+1, 'p', A_), (-1, 'q', A_)), None), (((+1, 'p', B_), (-1, 'q', B_)), None)]   # eta_2 split
gen = [(((-1, 'pt', v2),), None)]
zk = V('zk', TWO)
Kp = [(((+1, 'pt', zk), (-1, 'p', zk)), None)]
TYa = {'pt': TWO, 'p': TWO, 'q': TWO}
TYq = {'q': TWO}
tests = []
for name, T in [('empty', []), ('eps', [(((+1, 'q', V('e', TWO)),), None)]),
                ('[+q(a)]', [(((+1, 'q', A_),), None)]), ('[+q(a)] + []', [(((+1, 'q', A_),), None), ((), None)]),
                ('split a|b', [(((+1, 'q', A_),), None), (((+1, 'q', B_),), None)])]:
    tests.append((name, T, (fs, gen + Kp + T, TYa)))
report('(K2) the generic point v:2 against the split eta_2 (point at pt, K = [+pt(z), -p(z)])',
       [(gen, 'a'), (Kp, 'K'), (fs, 'f')], TYa, TYq, ('pt', 'p'), tests)

# ---------------------------------------------------------------- (K3) congruence -------------
pi1 = [(((+1, 'p', pair(x2, y2)), (-1, 'q', x2)), None)]
gsplit = [(((+1, 'p', pair(a, b)), (-1, 'q', a)), None) for a in (A_, B_) for b in (A_, B_)]
print('=' * 100)
print('(K3) pi_1 and its ground split, at {p: 2x2, q: 2}, are ~c:')
TYpq = {'p': T22, 'q': TWO}
import itertools
sep = 0
tot = 0
for s in [pair(A_, B_), pair(v2, v2), pair(v2, w2), V('t', T22), pair(A_, v2)]:
    for d in [A_, B_, V('e', TWO)]:
        for extra in ([], [((), None)]):
            T = [(((-1, 'p', s),), None), (((+1, 'q', d),), None)] + extra
            tot += 1
            sep += both(pi1, T, TYpq)[0] != both(gsplit, T, TYpq)[0]
print('   %d sequent-style tests, %d separate them' % (tot, sep))
ptvv = [(((-1, 'pt', pair(v2, v2)),), None)]
zk2 = V('zk', T22)
Kp2 = [(((+1, 'pt', zk2), (-1, 'p', zk2)), None)]
TYa2 = {'pt': T22, 'p': T22, 'q': TWO}
tests = []
for name, T in [('empty', []), ('eps', [(((+1, 'q', V('e', TWO)),), None)]), ('[+q(a)]', [(((+1, 'q', A_),), None)]),
                ('[+q(b)] + []', [(((+1, 'q', B_),), None), ((), None)])]:
    tests.append((name, T, (gsplit, ptvv + Kp2 + T, TYa2)))
pl_pi, sl_pi = report('(K3a) pi_1 applied to pair(v,v)', [(ptvv, 'a'), (Kp2, 'K'), (pi1, 'f')], TYa2, TYq,
                      ('pt', 'p'), [(n, T, None) for n, T, _ in tests])
pl_g, sl_g = report('(K3b) the ground split of pi_1 applied to pair(v,v)', [(ptvv, 'a'), (Kp2, 'K'), (gsplit, 'f')],
                    TYa2, TYq, ('pt', 'p'), tests)
print('   instance sets: Ex(pi_1) %s; Ex_sl(ground split) %s' % (
    sorted(BR.set_str(G.point_set(pl_pi))), sorted(BR.set_str(G.point_set(sl_g)))))
