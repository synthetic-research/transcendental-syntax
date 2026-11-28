"""VGC v1: R12, the obstruction inside U_c, re-derived and probed.
(1) all instance sets of T_(2x2) (terms to depth 3, variables of sorts 1, 2, 2x2, sharing allowed);
(2) every single star [+p(pi), -q(t)] at {p:1, q:2x2}: its fibre at * is an instance set;
(3) members at {p:1, q:2x2} in a bounded pool of small typed located constellations are single stars;
(4) a NON-located constellation inside U_c (one internal case-typed site k) that realises the
    composite fibre {ab, ba} and satisfies the closure principle against every test of a battery,
    on three executors (vgx, gcx, VTb's unmodified vtb.py);
(5) the angelic reading: a demonic reading of labelled bundles only (inferred splits angelic) keeps
    every unlabelled verdict but breaks (B1) at the generic point against eta_2."""
import itertools
import os
import random
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import vbridge as BR
import vgx as X
from vgx import var, a, b, pr, UNIT, ONE, TWO, T22, inl, inr
G = BR.G


def terms(ty, depth, pool):
    """all terms of T_ty to the given depth, variables from pool[sort] (lists of names)."""
    out = [var(n, ty) for n in pool.get(ty, [])]
    if depth == 0:
        return out
    if ty == ONE:
        return out + [UNIT]
    if ty[0] == 'S':
        return out + [inl(t) for t in terms(ty[1], depth - 1, pool)] + [inr(t) for t in terms(ty[2], depth - 1, pool)]
    return out + [pr(s, t) for s in terms(ty[1], depth - 1, pool) for t in terms(ty[2], depth - 1, pool)]


pool = {ONE: ['u1', 'u2'], TWO: ['x', 'y'], T22: ['z']}
ts = terms(T22, 3, pool)
sets = {}
for t in ts:
    sets.setdefault(X.instset(t), t)
print('(1) terms of T_(2x2) enumerated: %d; distinct instance sets: %d' % (len(ts), len(sets)))
for s, t in sorted(sets.items(), key=lambda kv: (len(kv[0]), sorted(map(X.show, kv[0])))):
    print('     %-30s e.g. %s' % (sorted(X.show(c) for c in s), X.show(t)))
target = frozenset([pr(a, b), pr(b, a)])
print('    {ab, ba} is an instance set:', target in sets)

# (2) single stars at {p:1, q:2x2}
fib = set()
n2 = 0
for pi in terms(ONE, 1, {ONE: ['u1']}):
    for t in terms(T22, 3, {ONE: ['u1', 'u2'], TWO: ['x', 'y'], T22: ['z']}):
        st = ((+1, 'p', pi), (-1, 'q', t))
        if not X.star_typed(st, {'p': ONE, 'q': T22}):
            continue
        n2 += 1
        R = X.rel([(st, None)])
        fib.add(frozenset(d for (c, d) in R))
print('(2) single stars at {p:1, q:2x2}: %d typed; distinct fibres at *: %d; all are instance sets: %s; {ab,ba} among them: %s'
      % (n2, len(fib), all(F in sets for F in fib), target in fib))

# (3) bounded pool of located typed constellations at {p:1, q:2x2}
TY = {'p': ONE, 'q': T22}
P = [(((-1, 'p', UNIT),), None)]
eps = [(((+1, 'q', var('e', T22)),), None)]
split = [(((+1, 'q', pr(a, var('y', TWO))),), None), (((+1, 'q', pr(b, var('y', TWO))),), None)]
rays = [(+1, 'p', var('u', ONE)), (+1, 'p', UNIT), (-1, 'p', UNIT), (-1, 'q', pr(a, b)), (-1, 'q', pr(var('x', TWO), var('y', TWO))),
        (-1, 'q', pr(var('x', TWO), var('x', TWO))), (+1, 'q', pr(b, a))]
stars = [()]
for k in (1, 2):
    for combo in itertools.combinations_with_replacement(range(len(rays)), k):
        stars.append(tuple(rays[i] for i in combo))
cands = [[(s, None)] for s in stars] + [[(s1, None), (s2, None)] for s1, s2 in itertools.combinations_with_replacement(stars, 2)]
members = []
for C in cands:
    ok = True
    for T in (P, P + eps, P + split):
        if X.verdict(C, T, TY, VB=6) is not True:
            ok = False
            break
    if ok:
        members.append(C)
print('(3) pool: %d constellations (<= 2 stars, <= 2 rays each, 7 typed rays); members against P+empty, P+eps, P+split: %d'
      % (len(cands), len(members)))
print('    every member is one star [+p(.), -q(.)]: %s' % all(len(C) == 1 and len(C[0][0]) == 2 for C in members))
for C in members:
    print('      ', X.show_c(C))

# (4) the non-located realisation of {ab, ba}
u, y, z = var('u', ONE), var('y', TWO), var('z', TWO)
h = [(((+1, 'p', u), (-1, 'q', pr(y, z)), (-1, 'k', pr(y, z))), None),
     (((+1, 'k', pr(a, b)),), None), (((+1, 'k', pr(b, a)),), None)]
TYh = {'p': ONE, 'q': T22, 'k': T22}
f = [(((+1, 'p', var('u0', ONE)), (-1, 'c', var('v0', TWO))), None)]
gp = [(((+1, 'd', a), (-1, 'q', pr(a, b))), None), (((+1, 'd', b), (-1, 'q', pr(b, a))), None)]
K = [(((+1, 'c', var('zc', TWO)), (-1, 'd', var('zc', TWO))), None)]
TYc = {'p': ONE, 'c': TWO, 'd': TWO, 'q': T22}
print('(4) h =', X.show_c(h), ' (internal case-typed site k : 2x2)')
print('    probes [-p(*)] + [+q(e)]:')
for e in X.vals(T22):
    T = P + [(((+1, 'q', e),), None)]
    print('      e = %-10s h: %-6s  f+K+g\': %s' % (X.show(e), X.verdict(h, T, TYh), X.verdict(gp, f + K + T, TYc)))


def rterm(ty, rng, names):
    if ty == ONE:
        return UNIT if rng.random() < 0.6 else var(rng.choice(names) + '1', ONE)
    if rng.random() < 0.35:
        return var(rng.choice(names) + tyname_short(ty), ty)
    if ty[0] == 'S':
        return inl(rterm(ty[1], rng, names)) if rng.random() < 0.5 else inr(rterm(ty[2], rng, names))
    return pr(rterm(ty[1], rng, names), rterm(ty[2], rng, names))


def tyname_short(ty):
    return X.tyname(ty).replace('(', '').replace(')', '').replace('+', 's').replace('x', 'p')


rng = random.Random(20261128)
battery = []
for i in range(400):
    T = []
    r = rng.random()
    if r < 0.25:   # a relay star: makes the test cyclic against any single-leaf candidate
        T.append((((-1, 'p', rterm(ONE, rng, 'mn')), (+1, 'q', rterm(T22, rng, 'mn'))), None))
    else:
        if rng.random() < 0.85:
            T.append((((-1, 'p', rterm(ONE, rng, 'm')),), None))
        k = rng.random()
        if k < 0.2:
            pass
        elif k < 0.55:
            T.append((((+1, 'q', rterm(T22, rng, 'n')),), None))
        else:
            gs = []
            for _ in range(rng.randint(2, 4)):
                g = rterm(T22, rng, 'n')
                if all(not X.unifiable(g, g2) for g2 in gs):
                    gs.append(g)
            T += [(((+1, 'q', g),), None) for g in gs]
    if rng.random() < 0.3:
        T.append(((), None))
    battery.append(T)
stats = dict(tests=0, agree_vgx=0, unknown_vgx=0, agree_gcx=0, agree_vtb=0, cyclic=0, passes=0)
for T in battery:
    stats['tests'] += 1
    lhs = X.verdict(gp, f + K + T, TYc, VB=8)
    rhs = X.verdict(h, T, TYh, VB=8)
    if 'unknown' in (lhs, rhs):
        stats['unknown_vgx'] += 1
    elif lhs == rhs:
        stats['agree_vgx'] += 1
    gl = G.verdict(BR.c_to_g(gp), BR.c_to_g(f + K + T), BR.TY_to_g(TYc))
    gr = G.verdict(BR.c_to_g(h), BR.c_to_g(T), BR.TY_to_g(TYh))
    stats['agree_gcx'] += (gl == gr)
    wl = BR.vtb_verdict(gp, f + K + T, TYc)[0]
    wr = BR.vtb_verdict(h, T, TYh)[0]
    stats['agree_vtb'] += (wl == wr)
    stats['cyclic'] += any(len(st) == 2 for st, _ in T)
    stats['passes'] += (gr is True)
print('    closure principle, h against T versus g\' against f+K+T, %d interface tests at {p, q}:' % len(battery))
print('     ', stats)
# membership of h
for nm, T in [('P+empty', P), ('P+eps', P + eps), ('P+split', P + split)]:
    print('    h against %-8s: %s' % (nm, X.verdict(h, T, TYh, detail=True)))
U = X.Union([(h, 'M'), (P + eps, 'T')], TYh)
print('    h + (P + eps) in U_c (typed, splits, H3_c):', U.check(), U.why)

# (5) angelic versus demonic-on-labels, (B1) at the generic point against eta_2


def demonic_tree_pass(C, T, TY):
    """P_sh variant: tree components only; a component's diagram class is correct iff for EVERY
    choice of alternatives at labelled vertices there is a choice at the other vertices whose
    unification succeeds (inferred splits stay angelic).  Uses gcx's skeleton builder."""
    Ug = G.Union([(BR.c_to_g(C), 'M'), (BR.c_to_g(T), 'T')], BR.TY_to_g(TY))
    if not Ug.build():
        return False
    total = 0
    for vs, es in Ug.components():
        assert len(es) - len(vs) + 1 == 0
        lab_vs = [v_ for v_ in vs if v_[0] == 'L']
        oth_vs = [v_ for v_ in vs if v_[0] != 'L']

        def solvable(ch):
            eqs = []
            for (v1, p1), (v2, p2) in es:
                t1 = G._ray_at(Ug.stars[ch[v1]][0], p1)[2]
                t2 = G._ray_at(Ug.stars[ch[v2]][0], p2)[2]
                eqs.append((G.rename(t1, v1), G.rename(t2, v2)))
            return G.unify(eqs) is not None
        good = True
        for lc in itertools.product(*[Ug.vertices[v_][0] for v_ in lab_vs]):
            ok = False
            for oc in itertools.product(*[Ug.vertices[v_][0] for v_ in oth_vs]):
                ch = dict(zip(lab_vs, lc))
                ch.update(zip(oth_vs, oc))
                if solvable(ch):
                    ok = True
                    break
            if not ok:
                good = False
                break
        total += 1 if good else 0
    return total == 1


eta2 = [(((+1, 'p', a), (-1, 'q', a)), None), (((+1, 'p', b), (-1, 'q', b)), None)]
gen = [(((-1, 'pt', var('v', TWO)),), None)]
sl, _ = X.apply(eta2, gen, TWO, TWO, sliced=True)
Tq = [(((+1, 'q', a),), None)]
Kp = [(((+1, 'pt', var('zk', TWO)), (-1, 'p', var('zk', TWO))), None)]
print('(5) eta_2 against [-p(v)] + [+q(a)]: P_sh %s; demonic on ALL alternatives (eta_2 read demonically): %s' % (
    X.verdict(eta2, [(((-1, 'p', var('v', TWO)),), None)] + Tq, {'p': TWO, 'q': TWO}),
    demonic_tree_pass([(st, 'D') for st, _ in eta2], [(((-1, 'p', var('v', TWO)),), None)] + Tq, {'p': TWO, 'q': TWO})))
print('    (B1) with a demonic reading of LABELLED bundles only: unexecuted eta_2 against v+K+[+q(a)] (no labels): %s;'
      ' executed Ex_sl = %s against [+q(a)]: angelic %s, demonic %s' % (
          demonic_tree_pass(eta2, gen + Kp + Tq, {'pt': TWO, 'p': TWO, 'q': TWO}), X.show_c(sl),
          X.verdict(sl, Tq, {'q': TWO}), demonic_tree_pass(sl, Tq, {'q': TWO})))
