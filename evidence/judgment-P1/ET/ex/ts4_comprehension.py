"""TS4 (gate 4): stable representable comprehension in M_c^gen, with 1 terminal; strict
reindexing; the "mystery of incarnation" (SA's D1): sections over a sum split into pairs of
sections. Evidence only; composites by the wired cut (stellar) unless marked branchwise.
"""
import itertools
import os
import random
import sys
import time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import vh  # noqa: E402
from tsgen import (ONE, SUM, PROD, B, E, AA, AB, BB, STAR, INL, INR, PAIR, A_PT, B_PT, fv,  # noqa: E402
                   ground, tystr, astr, arr, alts, admissible, exhaustive, fun, compose, branchwise,
                   eq_ps, ident, const, family_p, full_split, verdict, battery, sequent_tests,
                   random_test, partial_points, correlated_points, rand_arrow, all_full_splits,
                   evaluate, key, pullback, recogniser, mediator, pairing, size, pbar, copair,
                   inl_arrow, inr_arrow, ordered)

t0 = time.time()
p = family_p()
rng = random.Random(4004)
VB = 8


def C(X, Y):
    return list(all_full_splits(X, Y))


def canon(A):
    """The canonical presentation of a ~=_c class: the full ground split (canonical order)."""
    return full_split(A)


def batt(name, A1, A2, nrand, seed):
    r = random.Random(seed)
    tin, tout = A1[0], A1[1]
    pin = partial_points(tin) + correlated_points(tin) + ground(tin)
    pout = partial_points(tout) + ground(tout)
    tests = sequent_tests(tin, tout)[:60] + [random_test(r, tin, tout, pin, pout) for _ in range(nrand)]
    res = battery(A1, A2, tests, VB)
    print('   %-66s %4d tests: separating %d, passes %d / %d, overflow %d'
          % (name, res['n'], res['sep'], res['pass1'], res['pass2'], res['overflow']))
    return res


print('TS4: comprehension for p in M_c^gen')
print('(1) the terminal context 1 and closed types')
for Th in [ONE, B, E, BB, SUM(ONE, SUM(ONE, ONE))]:
    pres = [const(Th, ONE, STAR), full_split(const(Th, ONE, STAR))] + [rand_arrow(rng, Th, ONE) for _ in range(3)]
    print('   C(%s, 1): %d presentations, %d function(s)' % (tystr(Th), len(pres), len({fun(a) for a in pres})))
batt('id_1 vs const * (so 1 -> 1 has one arrow)', ident(ONE), const(ONE, ONE, STAR), 200, 1)
for c, nm in [(A_PT, 'a'), (B_PT, 'b')]:
    s1 = arr(ONE, B, [(STAR, c)])
    s2 = const(ONE, B, c)
    P1, P2 = pullback(s1, p)['P'], pullback(s2, p)['P']
    print('   closed type A[%s]: 1.A[%s] = %s (canonical presentation [* |-> %s]); %s (one rule [x |-> %s]); '
          'closed terms (sections over %s at stage 1): %d'
          % (nm, nm, tystr(P1), nm, tystr(P2), nm, nm,
             sum(1 for u in C(ONE, E) if fun(compose(p, u)[0]) == fun(s1))))

print('(2) representability C(D, G.sigma) = Sum_{f in C(D,G)} Tm_D(sigma o f), m |-> (pi1 o m, pi2 o m)')
nat_checks = nat_bad = repr_checks = repr_bad = 0
for G in [ONE, B, E]:
    for sigma in C(G, B):
        PB = pullback(sigma, p)
        for D in [ONE, B, E]:
            left = C(D, PB['P'])
            right = set()
            for f in C(D, G):
                sf = compose(sigma, f)[0]
                for u in C(D, E):
                    if fun(compose(p, u)[0]) == fun(sf):
                        right.add((fun(f), fun(u)))
            img = [(fun(branchwise(PB['pi1'], m)), fun(branchwise(PB['pi2'], m))) for m in left]
            repr_checks += 1
            repr_bad += not (len(set(img)) == len(img) and set(img) == right)
            # naturality in D: for rho : D' -> D, (pi_i o (m o rho)) ~ps ((pi_i o m) o rho)
            for _ in range(2):
                D2 = rng.choice([ONE, B, E])
                rho = rand_arrow(rng, D2, D)
                m = rng.choice(left)
                a = compose(PB['pi1'], compose(m, rho)[0])[0]
                b = compose(compose(PB['pi1'], m)[0], rho)[0]
                c1 = compose(PB['pi2'], compose(m, rho)[0])[0]
                d1 = compose(compose(PB['pi2'], m)[0], rho)[0]
                nat_checks += 1
                nat_bad += not (eq_ps(a, b) and eq_ps(c1, d1))
print('   bijection checked for every sigma : G -> B (full splits), G, D in {1, B, E}: %d cases, %d failures'
      % (repr_checks, repr_bad))
print('   naturality in D (executed, ~ps, random rho : D\' -> D): %d checks, %d failures' % (nat_checks, nat_bad))

print('(3) stability: substitution maps q(tau) = r0_sigma o <tau o pi1^{sigma tau}, pi2^{sigma tau}>')
st_cases = st_bad = pb_bad = fun_bad = 0
for G in [B, E, BB]:
    sigmas = C(G, B)
    for sigma in rng.sample(sigmas, min(6, len(sigmas))):
        PBs = pullback(sigma, p)
        for Th in [ONE, B, E]:
            for tau in rng.sample(C(Th, G), min(4, len(C(Th, G)))):
                st = compose(sigma, tau)[0]
                PBt = pullback(st, p)
                t1 = compose(tau, PBt['pi1'])[0]
                q = mediator(t1, PBt['pi2'], PBs)
                st_cases += 1
                ok = admissible(q)[0] and exhaustive(q)
                ok = ok and fun(compose(PBs['pi1'], q)[0]) == fun(t1) and \
                    fun(compose(PBs['pi2'], q)[0]) == fun(PBt['pi2'])
                st_bad += not ok
                # the left square is a pullback of (tau, pi1^sigma): bijection at stages L
                for L in [ONE, B]:
                    left = C(L, PBt['P'])
                    img = [(fun(compose(PBt['pi1'], m)[0]), fun(compose(q, m)[0])) for m in left]
                    right = set()
                    for a in C(L, Th):
                        ta = fun(compose(tau, a)[0])
                        for b_ in C(L, PBs['P']):
                            if fun(compose(PBs['pi1'], b_)[0]) == ta:
                                right.add((fun(a), fun(b_)))
                    pb_bad += not (len(set(img)) == len(img) and set(img) == right)
                # functoriality: q(tau o tau') = q(tau) o q(tau')
                Th2 = rng.choice([ONE, B])
                tau2 = rng.choice(C(Th2, Th))
                stt = compose(st, tau2)[0]
                PBtt = pullback(stt, p)
                q2 = mediator(compose(tau2, PBtt['pi1'])[0], PBtt['pi2'], PBt)
                tt = compose(tau, tau2)[0]
                q12 = mediator(compose(tt, PBtt['pi1'])[0], PBtt['pi2'], PBs)
                fun_bad += fun(compose(q, q2)[0]) != fun(q12)
                idq = mediator(PBs['pi1'], PBs['pi2'], PBs)
                fun_bad += fun(idq) != fun(ident(PBs['P']))
print('   %d (sigma, tau) cases over G in {B, E, BxB}, Theta in {1, B, E}: q(tau) admissible, exhaustive, '
      'both legs: %d failures; left square a pullback at stages 1, B: %d failures; q(tau o tau\') = '
      'q(tau) o q(tau\') and q(id) = id: %d failures' % (st_cases, st_bad, pb_bad, fun_bad))

print('(4) strict reindexing')
pres_bad = cls_bad = P_bad = can_bad = term_bad = 0
n4 = 0
for _ in range(150):
    G, Th, Th2 = rng.choice([B, E, BB]), rng.choice([ONE, B, E]), rng.choice([ONE, B, E])
    sigma = rand_arrow(rng, G, B)
    tau = rand_arrow(rng, Th, G)
    rho = rand_arrow(rng, Th2, Th)
    l1 = compose(compose(sigma, tau)[0], rho)[0]
    r1 = compose(sigma, compose(tau, rho)[0])[0]
    n4 += 1
    pres_bad += not eq_ps(l1, r1)
    cls_bad += fun(l1) != fun(r1)
    P_bad += tystr(pullback(l1, p)['P']) != tystr(pullback(r1, p)['P'])
    c1 = canon(compose(canon(compose(canon(sigma), canon(tau))[0]), canon(rho))[0])
    c2 = canon(compose(canon(sigma), canon(compose(canon(tau), canon(rho))[0]))[0])
    can_bad += not (vh.canon_ps(c1[2]) == vh.canon_ps(c2[2]) and
                    [vh.tstr(g) for g, _ in alts(c1)] == [vh.tstr(g) for g, _ in alts(c2)])
    u = rand_arrow(rng, G, E)
    term_bad += not eq_ps(compose(compose(u, tau)[0], rho)[0], compose(u, compose(tau, rho)[0])[0])
    term_bad += not eq_ps(compose(p, compose(u, tau)[0])[0], compose(compose(p, u)[0], tau)[0])
print('   %d random triples: (sigma o tau) o rho ~ps sigma o (tau o rho): %d failures; same class: %d failures; '
      'same P from both presentations: %d failures; canonical presentations equal on the nose: %d failures; '
      'terms u[tau][rho] = u[tau o rho] and p o (u o tau) = (p o u) o tau (~ps): %d failures'
      % (n4, pres_bad, cls_bad, P_bad, can_bad, term_bad))

print('(5) isomorphism between the pullbacks of two presentations of one class')
for desc, s1, s2 in [('const a: one rule vs full split', const(B, B, A_PT), full_split(const(B, B, A_PT))),
                     ('id_B: one rule vs full split', ident(B), full_split(ident(B))),
                     ('pi1 on BxB: one rule vs full split', arr(BB, B, [(PAIR(fv(B, 'x'), fv(B, 'y')), A_PT)]), None)]:
    if s2 is None:
        x, y = fv(B, 'x'), fv(B, 'y')
        s1 = arr(BB, B, [(PAIR(x, y), x)])
        s2 = full_split(s1)
    P1, P2 = pullback(s1, p), pullback(s2, p)
    m12 = mediator(P1['pi1'], P1['pi2'], P2)
    m21 = mediator(P2['pi1'], P2['pi2'], P1)
    ok = fun(compose(m21, m12)[0]) == fun(ident(P1['P'])) and fun(compose(m12, m21)[0]) == fun(ident(P2['P']))
    print('   %-36s P = %s and %s; mediators are mutually inverse: %s' % (desc, tystr(P1['P']), tystr(P2['P']), ok))

print('(6) D1, the mystery of incarnation: Tm_{D1+D2}(sigma) = Tm_D1(sigma o inl) x Tm_D2(sigma o inr)')
d1_cases = d1_bad = beta_bad = dist_bad = 0
for D1_, D2_ in [(ONE, ONE), (AA, AB), (ONE, SUM(ONE, ONE)), (B, B)]:
    D = SUM(D1_, D2_)
    i1, i2 = inl_arrow(D1_, D2_), inr_arrow(D1_, D2_)
    for sigma in C(D, B):
        s1 = compose(sigma, i1)[0]
        s2 = compose(sigma, i2)[0]
        T = [u for u in C(D, E) if fun(compose(p, u)[0]) == fun(sigma)]
        T1 = [u for u in C(D1_, E) if fun(compose(p, u)[0]) == fun(s1)]
        T2 = [u for u in C(D2_, E) if fun(compose(p, u)[0]) == fun(s2)]
        img = {(fun(compose(u, i1)[0]), fun(compose(u, i2)[0])) for u in T}
        d1_cases += 1
        d1_bad += not (len(img) == len(T) == len(T1) * len(T2) and
                       img == {(fun(a), fun(b_)) for a in T1 for b_ in T2})
        for u1, u2 in itertools.islice(itertools.product(T1, T2), 4):
            cp = copair(u1, u2)
            beta_bad += not (eq_ps(compose(cp, i1)[0], u1) and eq_ps(compose(cp, i2)[0], u2))
            dist_bad += not eq_ps(compose(p, cp)[0], copair(compose(p, u1)[0], compose(p, u2)[0]))
print('   %d (D1 + D2, sigma) cases, D1 + D2 in {1+1, (1+1)+1, 1+(1+1), B+B}: bijection with pairs: %d failures; '
      '[u1,u2] o inl ~ps u1 and o inr ~ps u2 (executed): %d failures; p o [u1,u2] ~ps [p o u1, p o u2]: %d failures'
      % (d1_cases, d1_bad, beta_bad, dist_bad))
x = fv(B, 'x')
u = arr(B, E, [(x, INL(x))])               # one rule serving both summands of B = 1+1
i1, i2 = inl_arrow(ONE, ONE), inr_arrow(ONE, ONE)
cp = copair(compose(u, i1)[0], compose(u, i2)[0])
print('   "intersection" u = %s ; its "product" [u o inl, u o inr] = %s' % (astr(u), astr(cp)))
batt('u vs [u o inl, u o inr] (eta-ref: refine x into inl(x1), inr(x2))', u, cp, 200, 21)
print('   pullback along a copairing: P_[s1,s2] vs P_s1 + P_s2')
for s1, s2 in [(const(ONE, B, A_PT), const(ONE, B, B_PT)), (ident(B), const(B, B, A_PT))]:
    sc = copair(s1, s2)
    Pc, P1, P2 = pullback(sc, p), pullback(s1, p), pullback(s2, p)
    print('     [%s] : P = %s ; P_s1 + P_s2 = %s' % (','.join(vh.tstr(evaluate(sc, d)) for d in ground(sc[0])),
                                                   tystr(Pc['P']), tystr(SUM(P1['P'], P2['P']))))
print('TS4 done in %.1fs' % (time.time() - t0))
