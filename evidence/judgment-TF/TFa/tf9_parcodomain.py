"""TFa tf9: par-codomains. Under R00's convention the tests of the output formula B1 par B2 are
tests(B1 par B2) = (B1 par B2)^perp = (B1^perp (.) B2^perp)^perpperp, a biorthogonal. Typed universe with
nested sorts, P_sh, interface {o1, o2}. Evidence only; bounds printed.

(c) Within a family of typed tests at {o1, o2} (pairs of co-points, blank-star variants, single stars
    with rays at both sites, splits whose alternatives reach both sites, - rays), the tests passed by
    every par-point of B1, B2 (correlated ones included) are exactly the pairs C1 + C2 of co-points.
(d) (J-H6) for par-codomain arrows A -> B1 par B2 and A1 par A2 -> B1 par B2 (outputs attached to
    input blocks): member iff exhaustive, against par-points (x) pairs of co-points.
"""
import itertools
import os
import random
import sys
import time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from tfsorts import (ONE, TWO, THREE, Prod, terms, values, inst, sname, run, cs, ray, tvars,  # noqa: E402
                     pairwise_nonunifiable)
from tf2_sequent import copoints, case_tree, out_candidates, Fresh  # noqa: E402
from tf7_par import par_points  # noqa: E402
from vh import Var, relabel  # noqa: E402

VB = 10


def decorate(X, site, Bsort, rng, tag):
    """add a ray of the members' sign (-) at `site` to every consumer star of X (payloads renamed
    apart, so that no variable name meets two sorts)."""
    from tfsorts import rename_apart
    out = []
    for k, st in enumerate(X):
        if any(r[0] == 'ray' and r[1] == +1 for r in st):
            out.append(st + [ray(-1, site, rename_apart(rng.choice(terms(Bsort)), (tag, k)))])
        else:
            out.append(st)
    return out


def part_c(B1, B2, rng):
    TY = {'o1': B1, 'o2': B2}
    pps = [[st] for st, _ in par_points(B1, B2)]
    pps = [relabel(P, {'i1': 'o1', 'i2': 'o2'}) for P in pps]
    c1, c2 = copoints(B1, 'o1'), copoints(B2, 'o2')
    fam = [('pair of co-points', X + Y) for X in c1 for Y in c2]
    fam += [('pair + blank', X + Y + [[]]) for X in c1[:4] for Y in c2[:4]]
    T1, T2 = terms(B1), terms(B2)
    for _ in range(120):
        p, q = rng.choice(T1), rng.choice(T2)
        fam.append(('one star at both sites', [[ray(+1, 'o1', p), ray(+1, 'o2', q)]]))
        G = [g for g in rng.sample(T1, min(3, len(T1)))]
        if pairwise_nonunifiable(G) and len(G) >= 2:
            fam.append(('split reaching both sites', [[ray(+1, 'o1', g), ray(+1, 'o2', rng.choice(T2))] for g in G]))
        fam.append(('- ray at o1', rng.choice(c1) + [[ray(-1, 'o1', p)]] + rng.choice(c2)))
        fam.append(('one site only + blank', rng.choice(c1) + [[]]))
    ne1 = [X for X in c1 if X]
    ne2 = [Y for Y in c2 if Y]
    for k in range(40):
        fam.append(('decorated, other side empty', decorate(rng.choice(ne2), 'o1', B1, rng, 'd%d' % k)))
        fam.append(('decorated, other side empty', decorate(rng.choice(ne1), 'o2', B2, rng, 'e%d' % k)))
        fam.append(('decorated, other side nonempty', decorate(rng.choice(ne2), 'o1', B1, rng, 'f%d' % k) +
                    rng.choice(ne1)))
    over = 0
    kinds = {}
    ovk = {}
    for nm, X in fam:
        vs = [run(P, X, TY, VB) for P in pps]
        no = sum(1 for r in vs if r[1].get('overflow'))
        over += no
        ok = all(r[0] for r in vs)
        kinds.setdefault(nm, [0, 0])
        kinds[nm][0 if ok else 1] += 1
        # a rejection is clean when some par-point fails the test without overflow
        clean = any((not r[0]) and not r[1].get('overflow') for r in vs)
        ovk.setdefault(nm, [0, 0])
        ovk[nm][0] += no
        if not ok and not clean:
            ovk[nm][1] += 1
    print('  (c) %s par %s: %d par-points; tests passed by all of them / not, by kind: %s; overflow %d' %
          (sname(B1), sname(B2), len(pps), kinds, over))
    print('      overflow pairs by kind, and rejections resting only on overflow: %s' % ovk)


def part_d(ins, B1, B2, rng, n_arrows=25):
    TY = {'o1': B1, 'o2': B2}
    for j, A in enumerate(ins):
        TY['i%d' % (j + 1)] = A
    if len(ins) == 1:
        pts = [[[ray(-1, 'i1', a)]] for a in terms(ins[0])]
    else:
        pts = [[st] for st, _ in par_points(ins[0], ins[1])]
    c1, c2 = copoints(B1, 'o1'), copoints(B2, 'o2')
    S = [P + X + Y for P in pts for X in c1 for Y in c2]
    # decorated tests (one side empty, the other side's consumer stars carrying - rays at the empty
    # site), each paired with its undecorated base; checked on a sample of input points
    samp = pts if len(pts) <= 12 else rng.sample(pts, 12)
    dec = []
    for k, Y in enumerate([Y for Y in c2 if Y]):
        for P in samp:
            dec.append((P + decorate(Y, 'o1', B1, rng, 'g%d' % k), P + Y))
    for k, X in enumerate([X for X in c1 if X]):
        for P in samp:
            dec.append((P + decorate(X, 'o2', B2, rng, 'h%d' % k), P + X))
    dec_diff = 0
    bad = n_ex = over = 0
    for _ in range(n_arrows):
        att = [rng.randrange(len(ins)) for _ in range(2)]
        stars = []
        ex = True
        for j, A in enumerate(ins):
            fam = case_tree(A, rng.randint(0, 3), rng, Fresh())
            if len(fam) > 1 and rng.random() < 0.25:
                fam.pop(rng.randrange(len(fam)))
            if frozenset().union(*[inst(p) for p in fam]) != frozenset(values(A)):
                ex = False
            for p in fam:
                st = [ray(+1, 'i%d' % (j + 1), p)]
                for k, Bk in enumerate([B1, B2]):
                    if att[k] == j:
                        st.append(ray(-1, 'o%d' % (k + 1), rng.choice(out_candidates(p, Bk))))
                stars.append(st)
        n_ex += ex
        vs = [run(stars, T, TY, VB) for T in S]
        over += sum(1 for r in vs if r[1].get('overflow'))
        if all(r[0] for r in vs) != ex:
            bad += 1
            print('    MISMATCH', cs(stars), ex)
        for Td, Tb in dec:
            rd, idd = run(stars, Td, TY, VB)
            rb, ib = run(stars, Tb, TY, VB)
            over += bool(idd.get('overflow')) + bool(ib.get('overflow'))
            dec_diff += (rd != rb)
    print('  (d) %s -> %s par %s: %d sequent tests; %d arrows (%d exhaustive); member != exhaustive: %d; overflow %d'
          % (' par '.join(sname(A) for A in ins), sname(B1), sname(B2), len(S), n_arrows, n_ex, bad, over))
    print('      %d decorated tests: verdict differences from their undecorated bases, over all arrows: %d'
          % (len(dec), dec_diff))


if __name__ == '__main__':
    t0 = time.time()
    rng = random.Random(51)
    print('== par-codomains ==')
    part_c(TWO, TWO, rng)
    part_c(TWO, THREE, rng)
    part_d([TWO], TWO, THREE, rng)
    part_d([TWO, THREE], THREE, TWO, rng)
    print('time %.1f s' % (time.time() - t0))
