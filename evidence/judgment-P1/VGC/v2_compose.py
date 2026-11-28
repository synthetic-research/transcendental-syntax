"""VGC v2: R7 (Theorem A).  My Ex_sl (vgx, diagram enumeration) against GC's two executors (gcx's
syntactic Ex_sl and vtbnd's brute-enumerator Ex_sl), the Rel composite, associativity, units (loose
and strict ~ps), congruence, and members composing to members.  My own generators (vgen)."""
import os
import random
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import vbridge as BR
import vgx as X
import vgen as VG
from vgx import var, ONE, TWO, THREE, T22, S
G = BR.G
import gchelp as GH   # GC's vtbnd wrapper (from my copy gc_copy/)

rng = random.Random(4711)
TYS = [ONE, TWO, THREE, T22, S(ONE, TWO)]
st = dict(pairs=0, mine_vs_gcx=0, mine_vs_vtbnd=0, rel_ok=0, member_ok=0, member_tests=0,
          assoc_loose=0, assoc_strict=0, triples=0, unit_loose=0, unit_strict=0, units=0,
          cong_rel=0, cong_tests=0, cong_sep=0, cong_unknown=0, composite_labelled=0,
          composite_overlapping=0)
bad = []


def ident(A):
    x = var(VG.fresh('i'), A)
    return [(((+1, 'p', x), (-1, 'q', x)), None)]


def overlapping(C):
    gs = [next(r[2] for r in s_ if r[1] == 'p') for s_, _ in C]
    return any(X.unifiable(g1, g2) for i, g1 in enumerate(gs) for g2 in gs[i + 1:])


for it in range(120):
    A, B, C = rng.choice(TYS), rng.choice(TYS), rng.choice(TYS)
    f = VG.candidate(A, B, rng, rng.choice(['free', 'rc', 'lab']))
    g = VG.candidate(B, C, rng, rng.choice(['free', 'rc', 'lab']))
    st['pairs'] += 1
    mine, _ = X.compose(g, f, A, B, C)
    gg, _ = G.compose(BR.c_to_g(g), BR.c_to_g(f), BR.ty_to_g(A), BR.ty_to_g(B), BR.ty_to_g(C))
    ww, wi = GH.wcompose(BR.c_to_g(g), BR.c_to_g(f), BR.ty_to_g(A), BR.ty_to_g(B), BR.ty_to_g(C))
    pm = X.ps(mine)
    st['mine_vs_gcx'] += (pm == X.ps(BR.c_from_g(gg)))
    st['mine_vs_vtbnd'] += (pm == X.ps(BR.c_from_g(ww)))
    if pm != X.ps(BR.c_from_g(gg)) or pm != X.ps(BR.c_from_g(ww)):
        bad.append(('exec', X.show_c(f), X.show_c(g), X.show_c(mine), G.cstr(gg), G.cstr(ww)))
    Rf, Rg, Rc = X.rel(f), X.rel(g), X.rel(mine)
    ok = (Rc == X.rcomp(Rg, Rf))
    st['rel_ok'] += ok
    if not ok:
        bad.append(('rel', X.show_c(f), X.show_c(g), X.show_c(mine)))
    st['composite_labelled'] += any(l is not None for _, l in mine)
    st['composite_overlapping'] += overlapping(mine)
    # members compose to members: the composite passes point (+) co-point tests at {p, q}
    okm = True
    for _ in range(4):
        T = VG.point(A, rng, 'p') + rng.choice([[], [(((+1, 'q', var(VG.fresh('e'), C)),), None)],
                                                 VG.ground_bundle([(c, c) for c in X.vals(C)])[:0] +
                                                 [(((+1, 'q', c),), 'cov') for c in X.vals(C)] if len(X.vals(C)) > 1 else
                                                 [(((+1, 'q', var(VG.fresh('e'), C)),), None)]])
        vv = X.verdict(mine, T, {'p': A, 'q': C}, method='shadow')
        st['member_tests'] += 1
        okm = okm and (vv is True)
    st['member_ok'] += okm
    # units
    st['units'] += 1
    l1, _ = X.compose(f, ident(A), A, A, B)
    l2, _ = X.compose(ident(B), f, A, B, B)
    st['unit_loose'] += (X.ps(l1) == X.ps(f) and X.ps(l2) == X.ps(f))
    st['unit_strict'] += (X.ps(l1, strict=True) == X.ps(f, strict=True) and X.ps(l2, strict=True) == X.ps(f, strict=True))
    # associativity
    if it % 2 == 0:
        D = rng.choice(TYS)
        h = VG.candidate(C, D, rng, rng.choice(['free', 'rc', 'lab']))
        st['triples'] += 1
        hg, _ = X.compose(h, g, B, C, D)
        left, _ = X.compose(hg, f, A, B, D)
        right, _ = X.compose(h, mine, A, C, D)
        st['assoc_loose'] += (X.ps(left) == X.ps(right))
        st['assoc_strict'] += (X.ps(left, strict=True) == X.ps(right, strict=True))
        if X.ps(left) != X.ps(right):
            bad.append(('assoc', X.show_c(f), X.show_c(g), X.show_c(h), X.show_c(left), X.show_c(right)))
    # congruence: replace f by the ground bundle of R_f
    fg = VG.ground_bundle(Rf)
    c2, _ = X.compose(g, fg, A, B, C)
    st['cong_rel'] += (X.rel(c2) == Rc)
    for _ in range(3):
        T = VG.test_pq(A, C, rng)
        v1 = X.verdict(mine, T, {'p': A, 'q': C}, VB=8, method='shadow')
        v2 = X.verdict(c2, T, {'p': A, 'q': C}, VB=8, method='shadow')
        st['cong_tests'] += 1
        if 'unknown' in (v1, v2):
            st['cong_unknown'] += 1
        elif v1 != v2:
            st['cong_sep'] += 1
            bad.append(('cong', X.show_c(mine), X.show_c(c2), X.show_c(T), v1, v2))
for k_, v_ in st.items():
    print('%-22s %s' % (k_, v_))
print('problems:', len(bad))
for x_ in bad[:20]:
    print('  ', x_)
# a unit example in strict form
x2 = var('x', TWO)
eta = [(((+1, 'p', X.a), (-1, 'q', X.a)), None), (((+1, 'p', X.b), (-1, 'q', X.b)), None)]
u, _ = X.compose(eta, ident(TWO), TWO, TWO, TWO)
print('unit, strict form: eta_2 (inferred split) =', X.show_c(eta), '; eta_2 o id =', X.show_c(u))
