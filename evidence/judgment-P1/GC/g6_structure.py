"""GC g6 (gate C3(e)): the category of single-leaf members under Ex_sl, calibrated against the
independent Rel model.
(1) Fullness and faithfulness on small hom-sets: every total relation is realised by its ground
    bundle; the realisations are pairwise separated by closed probes (both executors); so the
    hom-set has (2^|Y| - 1)^|X| elements, as in Rel_tot.
(2) Functoriality on all composable pairs of ground bundles 2 -> 3 -> 2 (Ex_sl vs Rel).
(3) 1 is terminal; A + B is a coproduct (copairing, beta, eta on random members).
(4) A x B is not a categorical product: Hom(1, 2x2) has 15 classes, Hom(1,2) x Hom(1,2) has 9, and
    pair(v,v), pair(v,w) (as arrows 1 -> 2x2) have equal projections but are separated.
(5) Comonoid morphisms: for random members f, Diag o f ~ (f x f) o Diag  iff  f's relation is a
    function, and ! o f ~ ! always; also at the ⅋-codomain {p, q0, q1} with delta (C_c's copier).
    In R_c+ (unlabelled f) plain Ex already stays in U_c for both composites.
Evidence only."""
import itertools
import os
import random
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import gcx as G
import gcgen as R
import gchelp as H
import bridge as BR
import relmodel as RM
from gcx import V, pair, inl, inr, STAR, A_, B_, ONE, TWO, THREE, T22, SUM, PRD

dis = [0]


def verd(M, T, TY):
    g = G.verdict(M, T, TY)
    w, wi = BR.wverdict(M, T, TY)
    if g != w:
        dis[0] += 1
    return g


def rel(f, A, B):
    return BR.rel_str(G.arrow_rel(f, A, B))


def S(ty):
    return {BR.vstr(c) for c in G.values(ty)}


# ---------------------------------------------------------------- (1) hom-sets ----------------
print('(1) hom-sets: realised total relations, pairwise separated by closed probes')
for A, B in [(TWO, TWO), (ONE, T22), (TWO, THREE), (THREE, TWO), (ONE, THREE)]:
    TY = {'p': A, 'q': B}
    pairs = [(c, d) for c in G.values(A) for d in G.values(B)]
    reals = []
    for bits in itertools.product([0, 1], repeat=len(pairs)):
        Rl = [p for p, b in zip(pairs, bits) if b]
        if not all(any(c == x for (x, _) in Rl) for c in G.values(A)):
            continue
        reals.append((frozenset(Rl), R.ground_bundle(Rl)))
    probes = [[(((-1, 'p', c),), None), (((+1, 'q', d),), None)] for (c, d) in pairs]
    sigs = {}
    for Rl, f in reals:
        assert G.arrow_rel(f, A, B) == Rl
        sig = tuple(verd(f, T, TY) for T in probes)
        sigs.setdefault(sig, []).append(Rl)
    expected = (2 ** len(G.values(B)) - 1) ** len(G.values(A))
    print('   %s -> %s: total relations %d (Rel_tot predicts %d); distinct probe signatures %d' % (
        G.tname(A), G.tname(B), len(reals), expected, len(sigs)))

# ---------------------------------------------------------------- (2) functoriality ----------
cnt = ok = 0
rels23 = [R.ground_bundle(Rl) for Rl in
          [[p for p, b in zip([(c, d) for c in G.values(TWO) for d in G.values(THREE)], bits) if b]
           for bits in itertools.product([0, 1], repeat=6)]
          if all(any(c == x for (x, _) in Rl) for c in G.values(TWO))]
rels32 = [R.ground_bundle(Rl) for Rl in
          [[p for p, b in zip([(c, d) for c in G.values(THREE) for d in G.values(TWO)], bits) if b]
           for bits in itertools.product([0, 1], repeat=6)]
          if all(any(c == x for (x, _) in Rl) for c in G.values(THREE))]
for f in rels23:
    for g in rels32:
        gf, _ = G.compose(g, f, TWO, THREE, TWO)
        cnt += 1
        ok += (rel(gf, TWO, TWO) == RM.compose(rel(g, THREE, TWO), rel(f, TWO, THREE)))
print('(2) functoriality on all %d composable pairs of ground bundles 2 -> 3 -> 2: %d agree with Rel' % (cnt, ok))
# a sample on vtbnd
okw = 0
for f, g in list(zip(rels23, rels32))[:20]:
    wgf, _ = H.wcompose(g, f, TWO, THREE, TWO)
    gf, _ = G.compose(g, f, TWO, THREE, TWO)
    okw += (G.canon_ps(wgf) == G.canon_ps(gf))
print('    vtbnd Ex_sl ~ps gcx Ex_sl on 20 of them: %d' % okw)

# ---------------------------------------------------------------- (3) terminal, coproduct ----
rng = random.Random(3)
term_ok = 0
for k in range(50):
    A = rng.choice([TWO, THREE, T22])
    f = R.rand_candidate(A, ONE, rng, mode='mixed')
    term_ok += (rel(f, A, ONE) == RM.bang(S(A)))
print('(3) members A -> 1 with relation A x 1 (so ~ !_A): %d / 50' % term_ok)
cop = dict(n=0, beta_l=0, beta_r=0, eta=0)
for k in range(60):
    A, B, C = rng.choice([TWO, ONE, THREE]), rng.choice([TWO, ONE]), rng.choice([TWO, T22, THREE])
    f = R.rand_candidate(A, C, rng, mode='mixed')
    g = R.rand_candidate(B, C, rng, mode='mixed')
    lab = 'cp%d' % k
    cp = [(tuple((r[0], r[1], inl(r[2]) if r[1] == 'p' else r[2]) for r in st), lab) for st, _ in f] + \
         [(tuple((r[0], r[1], inr(r[2]) if r[1] == 'p' else r[2]) for r in st), lab) for st, _ in g]
    AB = SUM(A, B)
    xa, xb = V('ia%d' % k, A), V('ib%d' % k, B)
    il = [(((+1, 'p', xa), (-1, 'q', inl(xa))), None)]
    ir = [(((+1, 'p', xb), (-1, 'q', inr(xb))), None)]
    l_, _ = G.compose(cp, il, A, AB, C)
    r_, _ = G.compose(cp, ir, B, AB, C)
    cop['n'] += 1
    cop['beta_l'] += (rel(l_, A, C) == rel(f, A, C))
    cop['beta_r'] += (rel(r_, B, C) == rel(g, B, C))
    h = R.rand_candidate(AB, C, rng, mode='mixed')
    hl, _ = G.compose(h, il, A, AB, C)
    hr, _ = G.compose(h, ir, B, AB, C)
    cp2 = [(tuple((r[0], r[1], inl(r[2]) if r[1] == 'p' else r[2]) for r in st), 'e') for st, _ in hl] + \
          [(tuple((r[0], r[1], inr(r[2]) if r[1] == 'p' else r[2]) for r in st), 'e') for st, _ in hr]
    cop['eta'] += (rel(cp2, AB, C) == rel(h, AB, C))
print('    coproduct: %s' % cop)

# ---------------------------------------------------------------- (4) x is not a product -----
v, w = V('v', TWO), V('w', TWO)
u = V('u', ONE)
pvv = [(((+1, 'p', u), (-1, 'q', pair(v, v))), None)]
pvw = [(((+1, 'p', u), (-1, 'q', pair(v, w))), None)]
x, y = V('x', TWO), V('y', TWO)
p1 = [(((+1, 'p', pair(x, y)), (-1, 'q', x)), None)]
p2 = [(((+1, 'p', pair(x, y)), (-1, 'q', y)), None)]
same = all(rel(G.compose(pr, h_, ONE, T22, TWO)[0], ONE, TWO) == rel(G.compose(pr, pvw, ONE, T22, TWO)[0], ONE, TWO)
           for pr in (p1, p2) for h_ in (pvv,))
T = [(((-1, 'p', STAR),), None), (((+1, 'q', pair(A_, B_)),), None)]
print('(4) pair(v,v), pair(v,w): 1 -> 2x2 have equal projections: %s; separated by [-p(*)] + '
      '[+q(pair(a,b))]: %s vs %s' % (same, verd(pvv, T, {'p': ONE, 'q': T22}), verd(pvw, T, {'p': ONE, 'q': T22})))
n12 = len(RM.nonempty_subsets(S(T22)))
n1 = len(RM.nonempty_subsets(S(TWO)))
print('    |Hom(1, 2x2)| = %d, |Hom(1,2)|^2 = %d; 2^n - 1 = %d has no solution n: no product object '
      'of 2 and 2 in Rel_tot' % (n12, n1 * n1, n1 * n1))

# ---------------------------------------------------------------- (5) comonoid morphisms -----
rng = random.Random(55)
tab = {}
for k in range(200):
    A, B = rng.choice([TWO, THREE, ONE, SUM(ONE, TWO)]), rng.choice([TWO, THREE, SUM(ONE, TWO)])
    f = R.rand_candidate(A, B, rng, mode='mixed')
    Rf = rel(f, A, B)
    func = RM.is_function(Rf, S(A))
    BB, AA = PRD(B, B), PRD(A, A)
    ya, yb = V('da%d' % k, A), V('db%d' % k, B)
    diagA = [(((+1, 'p', ya), (-1, 'q', pair(ya, ya))), None)]
    diagB = [(((+1, 'p', yb), (-1, 'q', pair(yb, yb))), None)]
    # f x f as the joint refinement of f o pi1 and f o pi2 (independent copies)
    ff = []
    lab = 'ff%d' % k
    for (s1, _), (s2, _) in itertools.product(f, f):
        t1 = tuple((r[0], r[1], G.rename(r[2], 'L')) for r in s1)
        t2 = tuple((r[0], r[1], G.rename(r[2], 'R')) for r in s2)
        g1 = [r[2] for r in t1 if r[1] == 'p'][0]
        g2 = [r[2] for r in t2 if r[1] == 'p'][0]
        o1 = [r[2] for r in t1 if r[1] == 'q'][0]
        o2 = [r[2] for r in t2 if r[1] == 'q'][0]
        ff.append((((+1, 'p', pair(g1, g2)), (-1, 'q', pair(o1, o2))), lab))
    if len(ff) == 1:
        ff = [(ff[0][0], None)]
    l_, _ = G.compose(diagB, f, A, B, BB)
    r_, _ = G.compose(ff, diagA, A, AA, BB)
    copy_ok = (rel(l_, A, BB) == rel(r_, A, BB))
    bangB = [(((+1, 'p', V('bb%d' % k, B)), (-1, 'q', STAR)), None)]
    disc, _ = G.compose(bangB, f, A, B, ONE)
    disc_ok = (rel(disc, A, ONE) == RM.bang(S(A)))
    # delta at the ⅋-codomain {p, q0, q1}
    fr = G.relabel_sites(f, {'q': 'c'})
    z = V('zd%d' % k, B)
    xd = V('xd%d' % k, B)
    K = [(((+1, 'c', z), (-1, 'd', z)), None)]
    dl = [(((+1, 'd', xd), (-1, 'q0', xd), (-1, 'q1', xd)), None)]
    lhs, _ = G.ex_sl([(fr, 'f'), (K, 'K'), (dl, 'g')], {'p': A, 'c': B, 'd': B, 'q0': B, 'q1': B}, cut_sites=('c', 'd'))
    xa = V('xa%d' % k, A)
    dA = [(((+1, 'p', xa), (-1, 'c0', xa), (-1, 'c1', xa)), None)]
    z0, z1 = V('z0%d' % k, A), V('z1%d' % k, A)
    K0 = [(((+1, 'c0', z0), (-1, 'd0', z0)), None)]
    K1 = [(((+1, 'c1', z1), (-1, 'd1', z1)), None)]
    f0 = G.relabel_sites(f, {'p': 'd0', 'q': 'q0'})
    f1 = G.relabel_sites(f, {'p': 'd1', 'q': 'q1'})
    rhs, _ = G.ex_sl([(dA, 'a'), (K0, 'K0'), (K1, 'K1'), (f0, 'f0'), (f1, 'f1')],
                     {'p': A, 'c0': A, 'c1': A, 'd0': A, 'd1': A, 'q0': B, 'q1': B}, cut_sites=('c0', 'c1', 'd0', 'd1'))

    def rel3(C):
        out = set()
        for st, lab_ in C:
            rs, ports = G.canon_rays(st)
            assert ports == (('p', 1, 0), ('q0', -1, 0), ('q1', -1, 0)), ports
            out |= G.ground_instances(st)
        return frozenset(out)
    delta_ok = (rel3(lhs) == rel3(rhs))
    # check the relation equality against random verdicts at {p, q0, q1} (both executors)
    TY3 = {'p': A, 'q0': B, 'q1': B}
    agree3 = True
    if delta_ok:
        for _ in range(4):
            T = R.rand_point(A, rng, 'p') + G.relabel_sites(R.rand_test_q(B, rng), {'q': 'q0'}) + \
                G.relabel_sites(R.rand_consumer(B, rng), {'q': 'q1'})
            if verd(lhs, T, TY3) != verd(rhs, T, TY3):
                agree3 = False
    else:
        agree3 = False
        for (c, d0, d1) in sorted(rel3(lhs) ^ rel3(rhs), key=repr):
            T = [(((-1, 'p', c),), None), (((+1, 'q0', d0),), None), (((+1, 'q1', d1),), None)]
            if verd(lhs, T, TY3) != verd(rhs, T, TY3):
                agree3 = True
                break
    rc = all(l_ is None for _, l_ in f)
    key = ('function' if func else 'not a function', 'R_c+' if rc else 'labelled')
    c = tab.setdefault(key, [0, 0, 0, 0, 0])
    c[0] += 1
    c[1] += copy_ok
    c[2] += disc_ok
    c[3] += delta_ok
    c[4] += agree3
print('(5) comonoid laws.  key -> [members, Diag-natural, !-natural, delta-natural (C_c), '
      'equal: random tests agree; unequal: a closed probe separates]')
for key in sorted(tab):
    print('   %-34s %s' % (key, tab[key]))

# R_c+ members: plain Ex keeps both delta composites in U_c (R_c's inferred splits)
rng = random.Random(77)
inuc = n = 0
for k in range(60):
    A, B = rng.choice([TWO, THREE]), rng.choice([TWO, THREE])
    f = R.rand_candidate(A, B, rng, mode='rc')
    fr = G.relabel_sites(f, {'q': 'c'})
    z, xd = V('zz%d' % k, B), V('xx%d' % k, B)
    K = [(((+1, 'c', z), (-1, 'd', z)), None)]
    dl = [(((+1, 'd', xd), (-1, 'q0', xd), (-1, 'q1', xd)), None)]
    lhs, _ = G.ex_sl([(fr, 'f'), (K, 'K'), (dl, 'g')], {'p': A, 'c': B, 'd': B, 'q0': B, 'q1': B},
                     cut_sites=('c', 'd'), keep_labels=False)
    xa = V('ya%d' % k, A)
    dA = [(((+1, 'p', xa), (-1, 'c0', xa), (-1, 'c1', xa)), None)]
    z0, z1 = V('y0%d' % k, A), V('y1%d' % k, A)
    K0 = [(((+1, 'c0', z0), (-1, 'd0', z0)), None)]
    K1 = [(((+1, 'c1', z1), (-1, 'd1', z1)), None)]
    f0 = G.relabel_sites(f, {'p': 'd0', 'q': 'q0'})
    f1 = G.relabel_sites(f, {'p': 'd1', 'q': 'q1'})
    rhs, _ = G.ex_sl([(dA, 'a'), (K0, 'K0'), (K1, 'K1'), (f0, 'f0'), (f1, 'f1')],
                     {'p': A, 'c0': A, 'c1': A, 'd0': A, 'd1': A, 'q0': B, 'q1': B},
                     cut_sites=('c0', 'c1', 'd0', 'd1'), keep_labels=False)
    TY3 = {'p': A, 'q0': B, 'q1': B}
    n += 1
    inuc += G.Union([(lhs, 'r')], TY3).build() and G.Union([(rhs, 'r')], TY3).build()
print('    R_c+ members: plain-Ex delta composites both in U_c (inferred splits): %d / %d' % (inuc, n))
print('executor disagreements:', dis[0])
