"""TS3 (gate 3): generated pullbacks Delta x_B E, uniformly in sigma. Evidence only.

Construction PB(sigma, p) (tsgen.pullback): one piece per pair (sigma-alternative pi_k |-> t_k,
p-alternative chi_l |-> s_l) whose outputs unify (theta = mgu); joint pattern
J = pair(pi_k, chi_l) theta; region type R = product of the sorts of J's variables;
P = R_1 + (R_2 + ...); legs pi1 = [iota(rho) |-> pi_k theta], pi2 = [iota(rho) |-> chi_l theta].
Mediator (tsgen.mediator): m = r0 o <tau, u>, executed, with r0 = [J_i |-> iota_i(rho_i)] the
partial piece recogniser.

Checks per sigma: legs admissible and exhaustive; the square commutes ON THE NOSE (~ps) through
executed cuts; the key lemma (closed points of P <-> the FinSet pullback set, via the legs);
universality at stages Theta: every cone (as full splits; plus random presentations) gets the
mediator by the construction, which is admissible, exhaustive and satisfies both beta laws; and
every arrow m' : Theta -> P is determined by (pi1 o m', pi2 o m') (uniqueness), with the image
exactly the cones (existence); non-cones give a NON-total r0 o <tau, u>, which fails an executed
membership test; the retraction r o <pi1, pi2> is an eta-refinement of id_P.
Stellar (wired cut) cross-checks on samples; the bulk uses the branchwise formula, which TS0
showed to agree with the wired cut.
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
                   evaluate, key, pullback, recogniser, mediator, retraction, pairing, tpoint,
                   size, pbar, product_map, diagonal_recogniser)

t0 = time.time()
p = family_p()
rng = random.Random(3003)
VB = 8
CAP = 5000


def sname(s):
    return ','.join(vh.tstr(evaluate(s, d)).replace('inl(*)', 'a').replace('inr(*)', 'b')
                    for d in ground(s[0]))


def sigma_list():
    L = []
    y, z = fv(ONE, 'y'), fv(ONE, 'z')
    L += [('B', 'id (one rule [x|->x])', ident(B)),
          ('B', 'eta_B', arr(B, B, [(INL(y), INL(y)), (INR(z), INR(z))])),
          ('B', 'swap (split with variables)', arr(B, B, [(INL(y), INR(y)), (INR(z), INL(z))])),
          ('B', 'swap (full split)', full_split(arr(B, B, [(INL(y), INR(y)), (INR(z), INL(z))]))),
          ('B', 'const a (one rule)', const(B, B, A_PT)),
          ('B', 'const a (full split)', full_split(const(B, B, A_PT))),
          ('B', 'const b (one rule)', const(B, B, B_PT)),
          ('B', 'const b (full split)', full_split(const(B, B, B_PT)))]
    w, w2 = fv(AA, 'w'), fv(AB, 'w')
    L += [('E', 'p itself', family_p()),
          ('E', '[inl(w) |-> w, inr(w\') |-> a] (output variable of sort B)', arr(E, B, [(INL(w), w), (INR(w2), A_PT)])),
          ('E', 'const b (one rule)', const(E, B, B_PT))]
    L += [('E', 'full split', s) for s in all_full_splits(E, B)]
    x1, x2 = fv(B, 'x'), fv(B, 'y')
    n1, n2 = fv(ONE, 'n'), fv(ONE, 'm')
    xv = fv(B, 'e')
    L += [('BxB', 'pi1 (one rule)', arr(BB, B, [(PAIR(x1, x2), x1)])),
          ('BxB', 'pi2 (one rule)', arr(BB, B, [(PAIR(x1, x2), x2)])),
          ('BxB', 'XOR (four pair patterns with variables)',
           arr(BB, B, [(PAIR(INL(n1), INL(n2)), B_PT), (PAIR(INL(n1), INR(n2)), A_PT),
                       (PAIR(INR(n1), INL(n2)), A_PT), (PAIR(INR(n1), INR(n2)), B_PT)])),
          ('BxB', 'EQ (non-linear guard pair(e,e))',
           arr(BB, B, [(PAIR(xv, xv), A_PT), (PAIR(A_PT, B_PT), B_PT), (PAIR(B_PT, A_PT), B_PT)])),
          ('BxB', 'AND-like [pair(inl n, x) |-> x, pair(inr n, x) |-> b]',
           arr(BB, B, [(PAIR(INL(n1), x1), x1), (PAIR(INR(n2), x2), B_PT)]))]
    L += [('BxB', 'full split', s) for s in all_full_splits(BB, B)]
    return L


STAGES = [ONE, B, E, BB]
tot = dict(sigmas=0, legs_bad=0, square_bad=0, keylemma_bad=0, pieces_bad=0, stages=0, cones=0, arrows=0,
           unique_bad=0, image_bad=0, med_bad=0, beta_bad=0, stellar=0, stellar_bad=0, rand_cones=0,
           rand_bad=0, noncone=0, noncone_total=0, noncone_test_pass=0, retr_bad=0, skipped=0)

print('TS3: pullbacks of p along sigma, uniformly in sigma (construction by unification)')
for stage_name, desc, sigma in sigma_list():
    tot['sigmas'] += 1
    assert admissible(sigma)[0] and exhaustive(sigma)
    PB = pullback(sigma, p)
    P, pi1, pi2 = PB['P'], PB['pi1'], PB['pi2']
    legs_ok = admissible(pi1)[0] and admissible(pi2)[0] and exhaustive(pi1) and exhaustive(pi2)
    tot['legs_bad'] += not legs_ok
    # the square, through executed cuts
    l, nl, frl = compose(sigma, pi1)
    r, nr, frr = compose(p, pi2)
    sq = eq_ps(l, r)
    tot['square_bad'] += not sq
    # key lemma against the FinSet oracle (independent: pbar and sigma's function)
    Delta = sigma[0]
    pb_set = {(key(d), key(e)) for d in ground(Delta) for e in ground(E)
              if key(evaluate(sigma, d)) == key(pbar(e))}
    img = [(key(evaluate(pi1, c)), key(evaluate(pi2, c))) for c in ground(P)]
    kl = len(set(img)) == len(img) and set(img) == pb_set
    tot['keylemma_bad'] += not kl
    # the pieces are generated by execution: guards of the executed cut D o (sigma x p), where
    # D = [pair(z, z) |-> *] recognises the diagonal of B by variable sharing
    eqc, neq, frq = compose(diagonal_recogniser(B), product_map(sigma, p))
    tot['pieces_bad'] += not (sorted(key(g) for g, _ in alts(eqc)) ==
                              sorted(key(pc['J']) for pc in PB['pieces']) and frq == 0)
    print('%-4s sigma = %-55s [%s]' % (stage_name, desc, sname(sigma)))
    print('      P = %s (size %d, %d pieces); legs ok %s; square sigma o pi1 ~ps p o pi2: %s '
          '(%d/%d correct diagrams); closed points of P <-> FinSet pullback (size %d): %s'
          % (tystr(P), size(P), len(PB['pieces']), legs_ok, sq, nl, nr, len(pb_set), kl))
    if desc in ('id (one rule [x|->x])', 'const a (one rule)', 'p itself', 'pi1 (one rule)',
                'EQ (non-linear guard pair(e,e))', 'XOR (four pair patterns with variables)',
                '[inl(w) |-> w, inr(w\') |-> a] (output variable of sort B)'):
        print('      pi1 =', astr(pi1))
        print('      pi2 =', astr(pi2))
        print('      r0  =', astr(recogniser(PB)))
    # retraction (needs ground outputs of sigma)
    if all(vh.tvars(t) == {} for _, t in alts(sigma)):
        rr = retraction(PB)
        rp = branchwise(rr, pairing(pi1, pi2))
        ok = admissible(rr)[0] and exhaustive(rr) and fun(rp) == fun(ident(P)) and \
            all(key(g) == key(t) for g, t in alts(rp))
        tot['retr_bad'] += not ok
    # universality at stages
    line = []
    for Theta in STAGES:
        nP = size(P) ** size(Theta)
        if nP > CAP:
            tot['skipped'] += 1
            line.append('%s: skipped (|P|^|Theta| = %d > %d)' % (tystr(Theta), nP, CAP))
            continue
        tot['stages'] += 1
        # every arrow m' : Theta -> P (full splits), its pair of composites (functions)
        pairs = {}
        for mm in all_full_splits(Theta, P):
            tot['arrows'] += 1
            k1 = tuple(key(evaluate(pi1, evaluate(mm, c))) for c in ground(Theta))
            k2 = tuple(key(evaluate(pi2, evaluate(mm, c))) for c in ground(Theta))
            pairs.setdefault((k1, k2), []).append(mm)
        if any(len(v) > 1 for v in pairs.values()):
            tot['unique_bad'] += 1
        # cones (tau, u) as full splits with sigma o tau = p o u
        cones = []
        for tau in all_full_splits(Theta, Delta):
            st = [key(evaluate(sigma, evaluate(tau, c))) for c in ground(Theta)]
            choices = [[e for e in ground(E) if key(pbar(e)) == st[i]] for i in range(len(st))]
            for es in itertools.product(*choices):
                u = arr(Theta, E, list(zip(ground(Theta), es)))
                cones.append((tau, u))
        tot['cones'] += len(cones)
        cone_keys = {(fun(t), fun(u)) for t, u in cones}
        if set(pairs) != cone_keys:
            tot['image_bad'] += 1
        # the mediator by construction, for every cone
        samp = set(rng.sample(range(len(cones)), min(6, len(cones))))
        for idx, (tau, u) in enumerate(cones):
            m = mediator(tau, u, PB)
            ok = admissible(m)[0] and exhaustive(m) and len(pairs[(fun(tau), fun(u))]) == 1 and \
                fun(m) == fun(pairs[(fun(tau), fun(u))][0])
            tot['med_bad'] += not ok
            b1 = branchwise(pi1, m)
            b2 = branchwise(pi2, m)
            tot['beta_bad'] += not (eq_ps(b1, tau) and eq_ps(b2, u))
            if idx in samp:
                tot['stellar'] += 1
                ms, _, frz = compose(recogniser(PB), pairing(tau, u))
                s1, _, _ = compose(pi1, ms)
                s2, _, _ = compose(pi2, ms)
                tot['stellar_bad'] += not (eq_ps(ms, m) and eq_ps(s1, tau) and eq_ps(s2, u) and frz == 0)
        # cones with random (non-full) presentations
        tries = 0
        got = 0
        while got < 4 and tries < 400:
            tries += 1
            tau = rand_arrow(rng, Theta, Delta)
            u = rand_arrow(rng, Theta, E)
            if fun(compose(sigma, tau)[0]) != fun(compose(p, u)[0]):
                if tot['noncone'] < 400 and rng.random() < 0.5:
                    tot['noncone'] += 1
                    m = mediator(tau, u, PB)
                    if exhaustive(m) and m[2]:
                        tot['noncone_total'] += 1
                    else:
                        # an uncovered closed point: the point test with no consumer
                        c = next(c for c in ground(Theta) if evaluate(m, c) is None)
                        v, info = verdict(m, [tpoint(c)], VB) if m[2] else (False, {})
                        if not m[2]:
                            tot["noncone_empty"] = tot.get("noncone_empty", 0) + 1
                            tot["empty_pointtest_pass"] = tot.get("empty_pointtest_pass", 0) + verdict(m, [tpoint(c)], VB)[0]
                        tot['noncone_test_pass'] += v
                continue
            got += 1
            tot['rand_cones'] += 1
            m = mediator(tau, u, PB)
            ms, _, _ = compose(recogniser(PB), pairing(tau, u))
            b1, _, _ = compose(pi1, ms)
            b2, _, _ = compose(pi2, ms)
            ok = admissible(m)[0] and exhaustive(m) and eq_ps(m, ms) and \
                fun(b1) == fun(tau) and fun(b2) == fun(u)
            tot['rand_bad'] += not ok
        line.append('%s: %d arrows into P, %d cones' % (tystr(Theta), nP, len(cones)))
    print('      universality: ' + '; '.join(line))

print()
print('summary over %d presentations of sigma:' % tot['sigmas'])
for k_, v_ in tot.items():
    print('   %-20s %d' % (k_, v_))
print('reading: legs_bad, square_bad, keylemma_bad, pieces_bad, unique_bad, image_bad, med_bad, beta_bad, '
      'stellar_bad, rand_bad, noncone_total, noncone_test_pass, retr_bad should all be 0')

print()
print('eta-instances behind the beta laws and the retraction (battery, VB %d)' % VB)


def batt(name, A1, A2, nrand, seed):
    r = random.Random(seed)
    tin, tout = A1[0], A1[1]
    pin = partial_points(tin) + correlated_points(tin) + ground(tin)
    pout = partial_points(tout) + ground(tout)
    tests = sequent_tests(tin, tout)[:60] + [random_test(r, tin, tout, pin, pout) for _ in range(nrand)]
    res = battery(A1, A2, tests, VB)
    print('   %-62s %4d tests: separating %d, passes %d / %d, overflow %d'
          % (name, res['n'], res['sep'], res['pass1'], res['pass2'], res['overflow']))


# a cone presented by single rules: sigma = const a, Theta = B, tau = id, u = inl_E
PB = pullback(const(B, B, A_PT), p)
x = fv(B, 'x')
inlE = arr(B, E, [(x, INL(x))])
m = mediator(ident(B), inlE, PB)
print('   const a at stage B, cone (id_B, inl_E): mediator m =', astr(m))
batt('pi1 o m vs id_B', compose(PB['pi1'], m)[0], ident(B), 200, 11)
batt('pi2 o m vs inl_E', compose(PB['pi2'], m)[0], inlE, 200, 12)
PB = pullback(ident(B), p)
m = mediator(p, ident(E), PB)
print('   id_B, cone (p, id_E): mediator m =', astr(m), '(an iso E -> P_id = E)')
batt('pi2 o m vs id_E', compose(PB['pi2'], m)[0], ident(E), 200, 13)
PB = pullback(full_split(const(B, B, A_PT)), p)
rr = retraction(PB)
rp = compose(rr, pairing(PB['pi1'], PB['pi2']))[0]
print('   const a (full split): P =', tystr(PB['P']), '; r o <pi1,pi2> =', astr(rp))
batt('r o <pi1, pi2> vs id_P', rp, ident(PB['P']), 200, 14)
print('TS3 done in %.1fs' % (time.time() - t0))
