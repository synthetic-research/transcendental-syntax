"""v4: Theorem 4 (TS section 1.4) with my executor: representability and its naturality,
stability (q(tau), pasting, functoriality), strict reindexing, the terminal context, D1."""
import itertools
import os
import random
import sys
import time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from vts import *  # noqa: F401,F403
from v3_lib import rand_arrow  # noqa: E402

t0 = time.time()
rng = random.Random(4458)
p = p_family()
C = {}


def bump(k, v=1):
    C[k] = C.get(k, 0) + v


def canonP(sigma):
    """Gamma.sigma from the canonical presentation (the full ground split)."""
    return pullback(full_split(sigma), p)


def funs(X, Y):
    return list(all_functions(X, Y))


def comp(g, f):
    return compose(g, f)[0]


print('(b) representability C(D, G.s) = Sum_{f in C(D,G)} Tm_D(s o f), all composites executed')
for G in [ONE, B, E]:
    for s in funs(G, B):
        PB = canonP(s)
        for D in [ONE, B, E]:
            left = funs(D, PB['P'])
            img = []
            for m in left:
                img.append((fn(comp(PB['pi1'], m)), fn(comp(PB['pi2'], m))))
            right = set()
            for f in funs(D, G):
                sf = comp(s, f)
                for u in funs(D, E):
                    if fn(comp(p, u)) == fn(sf):
                        right.add((fn(f), fn(u)))
            bump('repr_cases')
            bump('repr_bad', not (len(set(img)) == len(img) and set(img) == right))
            # inverse (f, u) -> r0 o <f, u> recovers m (sample)
            for m in rng.sample(left, min(4, len(left))):
                f1, u1 = comp(PB['pi1'], m), comp(PB['pi2'], m)
                m2 = mediator(f1, u1, PB)
                bump('inverse_bad', fn(m2) != fn(m))
            # naturality in D: h : D' -> D
            for _ in range(2):
                D2 = rng.choice([ONE, B, E])
                h = rand_arrow(rng, D2, D)
                m = rng.choice(left)
                bump('nat_checks')
                bump('nat_bad', not (eq_ps(comp(PB['pi1'], comp(m, h)), comp(comp(PB['pi1'], m), h)) and
                                     eq_ps(comp(PB['pi2'], comp(m, h)), comp(comp(PB['pi2'], m), h))))
                f1, u1 = comp(PB['pi1'], m), comp(PB['pi2'], m)
                bump('nat_inv_bad', fn(mediator(comp(f1, h), comp(u1, h), PB)) != fn(comp(mediator(f1, u1, PB), h)))
print('   ', {k: C[k] for k in sorted(C)})

print('(c) stability: q(t) = r0_s o <t o pi1^{st}, pi2^{st}>; left square a pullback; functoriality')
for G in [B, E, BB]:
    for s in rng.sample(funs(G, B), min(6, len(funs(G, B)))):
        PBs = canonP(s)
        for Th in [ONE, B, E]:
            for t in rng.sample(funs(Th, G), min(4, len(funs(Th, G)))):
                st = comp(s, t)
                PBt = canonP(st)
                q = mediator(comp(t, PBt['pi1']), PBt['pi2'], PBs)
                bump('stab_cases')
                ok = admissible(q)[0] and exhaustive(q)
                ok = ok and fn(comp(PBs['pi1'], q)) == fn(comp(t, PBt['pi1'])) and fn(comp(PBs['pi2'], q)) == fn(PBt['pi2'])
                bump('q_bad', not ok)
                for L in [ONE, B]:
                    img = [(fn(comp(PBt['pi1'], m)), fn(comp(q, m))) for m in funs(L, PBt['P'])]
                    right = set()
                    for x in funs(L, Th):
                        tx = fn(comp(t, x))
                        for y in funs(L, PBs['P']):
                            if fn(comp(PBs['pi1'], y)) == tx:
                                right.add((fn(x), fn(y)))
                    bump('left_pb_bad', not (len(set(img)) == len(img) and set(img) == right))
                # functoriality
                Th2 = rng.choice([ONE, B])
                t2 = rng.choice(funs(Th2, Th))
                stt = comp(st, t2)
                PBtt = canonP(stt)
                q2 = mediator(comp(t2, PBtt['pi1']), PBtt['pi2'], PBt)
                q12 = mediator(comp(comp(t, t2), PBtt['pi1']), PBtt['pi2'], PBs)
                bump('funct_bad', fn(comp(q, q2)) != fn(q12))
                bump('qid_bad', fn(mediator(PBs['pi1'], PBs['pi2'], PBs)) != fn(ident(PBs['P'])))
                # Gamma.s[t] is the same object for t and for any presentation of its class
                bump('obj_bad', sstr(canonP(comp(full_split(s), t))['P']) != sstr(PBt['P']))
print('   ', {k: C[k] for k in sorted(C) if k.startswith(('stab', 'q_', 'left', 'funct', 'qid', 'obj'))})

print('(d) strict reindexing')
for _ in range(200):
    G, Th, Th2 = rng.choice([B, E, BB]), rng.choice([ONE, B, E]), rng.choice([ONE, B, E])
    s, t, r = rand_arrow(rng, G, B), rand_arrow(rng, Th, G), rand_arrow(rng, Th2, Th)
    l1, r1 = comp(comp(s, t), r), comp(s, comp(t, r))
    bump('ri_n')
    bump('assoc_ps_bad', not eq_ps(l1, r1))
    bump('P_from_both_bad', sstr(pullback(l1, p)['P']) != sstr(pullback(r1, p)['P']))
    # canonical presentations: the executed composite of two full splits IS the full split
    bump('canon_nose_bad', not eq_ps(comp(full_split(s), full_split(t)), full_split(comp(s, t))))
    # ~ps-invariance of the construction: shuffle the alternatives and rename the variables
    alts = list(s[2])
    rng.shuffle(alts)
    ren_alts = []
    for g, o in alts:
        m = {v[1]: var(v[2], 'r') for v in tvars(g)}
        ren_alts.append((subst(g, m), subst(o, m)))
    s2 = arrow(s[0], s[1], ren_alts)
    bump('ps_invariance_bad', sstr(pullback(s, p)['P']) != sstr(pullback(s2, p)['P']))
    bump('no_sort_order_dependence', sstr(pullback(s, p, order=False)['P']) != sstr(pullback(s2, p, order=False)['P']))
    u = rand_arrow(rng, G, E)
    bump('terms_bad', not eq_ps(comp(comp(u, t), r), comp(u, comp(t, r))))
    bump('terms_bad', not eq_ps(comp(p, comp(u, t)), comp(comp(p, u), t)))
print('   ', {k: C[k] for k in sorted(C) if k in ('ri_n', 'assoc_ps_bad', 'P_from_both_bad', 'canon_nose_bad',
                                                   'ps_invariance_bad', 'no_sort_order_dependence', 'terms_bad')})

print('(e) the terminal context')
for c in (a, b):
    P1 = pullback(arrow(ONE, B, [(STAR, c)]), p)['P']
    P2 = pullback(const(ONE, B, c), p)['P']
    nterms = sum(1 for u in funs(ONE, E) if fn(comp(p, u)) == (c,))
    print('    1.A[%s] = %s (canonical) ; %s (one rule) ; closed terms %d' % (tstr(c), sstr(P1), sstr(P2), nterms))

print('(f) D1: Tm_{D1+D2}(s) = Tm_D1(s o inl) x Tm_D2(s o inr), executed')
for D1, D2 in [(ONE, ONE), (A_a, A_b), (ONE, SUM(ONE, ONE)), (B, B)]:
    D = SUM(D1, D2)
    i1, i2 = inl_arrow(D1, D2), inr_arrow(D1, D2)
    for s in funs(D, B):
        s1, s2 = comp(s, i1), comp(s, i2)
        T = [u for u in funs(D, E) if fn(comp(p, u)) == fn(s)]
        T1 = [u for u in funs(D1, E) if fn(comp(p, u)) == fn(s1)]
        T2 = [u for u in funs(D2, E) if fn(comp(p, u)) == fn(s2)]
        img = {(fn(comp(u, i1)), fn(comp(u, i2))) for u in T}
        bump('d1_cases')
        bump('d1_bad', not (len(img) == len(T) == len(T1) * len(T2) and img == {(fn(x), fn(y)) for x in T1 for y in T2}))
        for x, y in itertools.islice(itertools.product(T1, T2), 3):
            cp = copair(x, y)
            bump('d1_beta_bad', not (eq_ps(comp(cp, i1), x) and eq_ps(comp(cp, i2), y)))
            bump('d1_dist_bad', not eq_ps(comp(p, cp), copair(comp(p, x), comp(p, y))))
        # flattening: P_[s1,s2] and P_s1 + P_s2 have the same summands
        Pc = pullback(s, p)

        def flat(t):
            return flat(t[1]) + flat(t[2]) if t != ONE and t[0] == '+' else [sstr(t)]
        bump('rebracket_bad', sorted(flat(Pc['P'])) != sorted(flat(SUM(pullback(s1, p)['P'], pullback(s2, p)['P']))))
print('   ', {k: C[k] for k in sorted(C) if k.startswith(('d1', 'rebracket'))})
x = var(B, 'x')
u = arrow(B, E, [(x, inl(x))])
i1, i2 = inl_arrow(ONE, ONE), inr_arrow(ONE, ONE)
cp = copair(comp(u, i1), comp(u, i2))
r = random.Random(9)
pin = all_points(B) + closed(B)
pout = all_points(E) + closed(E)
tests = sequent_tests(B, E) + [fresh_copy(random_test(r, B, E, pin, pout, exhaustive_splits(E, 30))) for _ in range(300)]
rb = battery(u, cp, tests)
print('    u = %s vs [u o inl, u o inr] = %s: %d tests, separating %d, passes %d, overflow %d' %
      (astr(u), astr(cp), rb['n'], rb['sep'], rb['pass1'], rb['overflow']))
print('all counters:', {k: C[k] for k in sorted(C)})
print('v4 done in %.1fs' % (time.time() - t0))
