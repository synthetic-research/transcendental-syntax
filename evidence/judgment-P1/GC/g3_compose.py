"""GC g3 (gate C3(a), (e)): composition under Ex_sl.
For random single-leaf members (labelled bundles with overlapping guards, inferred splits, single
stars, fresh outputs allowed; all exhaustive):
  * the Ex_sl composite on gcx and on vtbnd: ~ps equal;
  * its ground relation equals the relational composite computed by the independent Rel model;
  * associativity (h o g) o f ~ps h o (g o f), on gcx (and the triple on vtbnd for a subsample);
  * units: id o f ~ps f ~ps f o id;
  * congruence: replacing f (or g) by its ground bundle changes neither the composite's relation
    nor its verdicts on random tests;
  * members compose to members (exhaustive composite);
  * plain Ex leaves U_c^nd's unlabelled part (R_c+) exactly when a shadow class has >= 2 diagrams
    whose actualisations R_c cannot re-infer: counted.
Evidence only."""
import os
import random
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import gcx as G
import gcgen as R
import gchelp as H
import bridge as BR
import relmodel as RM
from gcx import TWO, THREE, T22, ONE, SUM

rng = random.Random(1128)
TYS = [TWO, THREE, T22, SUM(ONE, TWO), ONE]
N = 250
st = dict(pairs=0, exec_agree=0, rel_ok=0, assoc_ok=0, assoc_w_ok=0, assoc_w_n=0, unit_ok=0,
          cong_rel_ok=0, cong_tests=0, cong_sep=0, member=0, plain_leaves_Uc=0,
          plain_leaves_Uc_nondet=0, plain_leaves_Uc_det=0, w_overflow=0)
cats = {}


def rel(f, A, B):
    return BR.rel_str(G.arrow_rel(f, A, B))


def is_det(f):
    for s, lab in f:
        pi = [r[2] for r in s if r[1] == 'p'][0]
        t = [r[2] for r in s if r[1] == 'q'][0]
        if not set(G.tvars(t)) <= set(G.tvars(pi)):
            return False
    return True


for k in range(N):
    A, B, C, D = (rng.choice(TYS) for _ in range(4))
    f = R.rand_candidate(A, B, rng, mode='mixed')
    g = R.rand_candidate(B, C, rng, mode='mixed')
    h = R.rand_candidate(C, D, rng, mode='mixed')
    st['pairs'] += 1
    gf, _ = G.compose(g, f, A, B, C)
    wgf, wi = H.wcompose(g, f, A, B, C)
    st['w_overflow'] += wi['overflow']
    st['exec_agree'] += (G.canon_ps(gf) == G.canon_ps(wgf))
    Rgf = rel(gf, A, C)
    st['rel_ok'] += (Rgf == RM.compose(rel(g, B, C), rel(f, A, B)))
    st['member'] += RM.is_total(Rgf, {BR.vstr(c) for c in G.values(A)})
    # associativity
    hg, _ = G.compose(h, g, B, C, D)
    l, _ = G.compose(h, gf, A, C, D)
    r, _ = G.compose(hg, f, A, B, D)
    st['assoc_ok'] += (G.canon_ps(l) == G.canon_ps(r))
    if k % 5 == 0:
        st['assoc_w_n'] += 1
        whg, _ = H.wcompose(h, g, B, C, D)
        wl, _ = H.wcompose(h, wgf, A, C, D)
        wr, _ = H.wcompose(whg, f, A, B, D)
        st['assoc_w_ok'] += (G.canon_ps(wl) == G.canon_ps(wr) == G.canon_ps(l))
    # units
    i1, _ = G.compose(f, H.ident(A), A, A, B)
    i2, _ = G.compose(H.ident(B), f, A, B, B)
    st['unit_ok'] += (G.canon_ps(i1) == G.canon_ps(f) == G.canon_ps(i2))
    # congruence
    fg = R.ground_bundle(G.arrow_rel(f, A, B))
    gg = R.ground_bundle(G.arrow_rel(g, B, C))
    c1, _ = G.compose(g, fg, A, B, C)
    c2, _ = G.compose(gg, f, A, B, C)
    st['cong_rel_ok'] += (rel(c1, A, C) == Rgf == rel(c2, A, C))
    TY = {'p': A, 'q': C}
    for _ in range(6):
        T = R.rand_test_pq(A, C, rng)
        vs = [G.verdict(X, T, TY) for X in (gf, c1, c2)]
        if 'unknown' in vs:
            continue
        st['cong_tests'] += 1
        st['cong_sep'] += (len(set(vs)) > 1)
    # plain Ex
    plain, _ = G.compose(g, f, A, B, C, slice_=False)
    U = G.Union([(plain, 'r')], {'p': A, 'q': C})
    inUc = U.build()
    if inUc:
        # is every shadow class re-inferred as one vertex?
        nv = len(U.vertices)
        reinf = (nv == 1) or len(plain) == 0
    else:
        reinf = False
    cat = ('f:' + ('rc' if all(l is None for _, l in f) else 'lab') + ('-det' if is_det(f) else '-nondet')
           + ' g:' + ('rc' if all(l is None for _, l in g) else 'lab'))
    tot, bad = cats.get(cat, (0, 0))
    cats[cat] = (tot + 1, bad + (not reinf))
    if not reinf:
        st['plain_leaves_Uc'] += 1
        st['plain_leaves_Uc_det' if is_det(f) else 'plain_leaves_Uc_nondet'] += 1
print('random member triples over', [G.tname(t) for t in TYS])
for k, v in st.items():
    print('  %-26s %s' % (k, v))
print('  plain Ex: (pairs, pairs whose composite is not re-inferred by R_c) by category:')
for k in sorted(cats):
    print('     %-30s %s' % (k, cats[k]))
