"""TFa tf1: points and co-points of generated one-leaf types at their own location L = {l}, in the
typed universe with nested sorts, under P_sh (VH's executor). Evidence only; bounds printed.

For each sort tau in the list:
  F  = test family at {l}: well-formed tests (G, k) with G a set of pairwise non-unifiable typed
       guards (every nonempty set of closed values, and every set of <= 3 patterns from T_tau) and
       k = 0, 1, 2 blank stars; plus malformed and pad variants (two + rays in a star, - rays,
       mixed signs, unifiable guards, pad-only stars, pads inside consumers).
  C  = candidate members at {l}: every single-star point [-l(t)], t in T_tau (up to renaming), and
       non-point constellations (two stars, two rays, mixed signs, blank or pad-only extras,
       member-side splits, the empty constellation).
Checks:
  (1) Theorem 1: the executor's verdict on (point, well-formed test) equals the instance-set
      prediction; every point fails every malformed test.
  (2) Bas^perp within F equals {empty} u {(G, 0): G covers V_tau} (the co-points, G2').
  (3) Bas^perpperp within C equals the single-star points (G1, IC5).
  (4) For every X subset of Bas: X^perpperp within C equals {t : [[t]] subset X} (IC3), and no
      non-point candidate is a member.
  (5) For random sets X of 1-3 typed points: X^perpperp equals Theorem 2's formula.
  (6) Points get the same verdicts on F iff they have the same instance set.
"""
import itertools
import os
import random
import sys
import time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from tfsorts import (ONE, TWO, THREE, Sum, Prod, terms, values, inst, ts, sname, point, test,  # noqa: E402
                     predict, pairwise_nonunifiable, run, cs, ray, pad, Cst)

VB = 10
L_ = Cst('l')
R_ = Cst('r')


def families(s, max_pat=3):
    T = terms(s)
    V = list(values(s))
    G_sets = set()
    for k in range(1, len(V) + 1):
        for G in itertools.combinations(V, k):
            G_sets.add(tuple(G))
    for k in range(1, max_pat + 1):
        for G in itertools.combinations(T, k):
            if pairwise_nonunifiable(G):
                G_sets.add(tuple(G))
    G_sets = sorted(G_sets, key=repr)
    wf = [((), k) for k in range(3)] + [(G, k) for G in G_sets for k in range(3)]
    rng = random.Random(1)
    samp = T if len(T) <= 8 else rng.sample(T, 8)
    mal = []
    for g, h in itertools.product(samp, repeat=2):
        mal.append(('two + rays in one star', [[ray(+1, 'l', g), ray(+1, 'l', h)]]))
        mal.append(('- ray', [[ray(-1, 'l', g)]]))
        mal.append(('- ray and consumer', [[ray(-1, 'l', g)], [ray(+1, 'l', h)]]))
        mal.append(('mixed star', [[ray(+1, 'l', g), ray(-1, 'l', h)]]))
        if not pairwise_nonunifiable([g, h]) and g != h:
            mal.append(('unifiable guards', [[ray(+1, 'l', g)], [ray(+1, 'l', h)]]))
    padv = []
    for G in G_sets[:40]:
        padv.append(((G, 1), test(G, 0) + [[pad(L_)]]))
        padv.append(((G, 0), [[ray(+1, 'l', g), pad(R_)] for g in G]))
    padv.append((((), 1), [[pad(L_)]]))
    return T, V, wf, mal, padv


def candidates(s, T):
    rng = random.Random(2)
    samp = T if len(T) <= 6 else rng.sample(T, 6)
    C = [('point', t, point(t)) for t in T]
    C += [('point+pad', t, [[ray(-1, 'l', t), pad(L_)]]) for t in samp]
    other = []
    for t, u in itertools.product(samp, repeat=2):
        other.append(('two stars', [[ray(-1, 'l', t)], [ray(-1, 'l', u)]]))
        other.append(('two rays', [[ray(-1, 'l', t), ray(-1, 'l', u)]]))
        other.append(('mixed star', [[ray(-1, 'l', t), ray(+1, 'l', u)]]))
        other.append(('point and consumer', [[ray(-1, 'l', t)], [ray(+1, 'l', u)]]))
        if pairwise_nonunifiable([t, u]):
            other.append(('member-side split', [[ray(+1, 'l', t)], [ray(+1, 'l', u)]]))
            other.append(('point beside a split', [[ray(-1, 'l', t)], [ray(+1, 'l', t)], [ray(+1, 'l', u)]]))
    for t in samp:
        other.append(('point + blank', [[ray(-1, 'l', t)], []]))
        other.append(('point + pad-only', [[ray(-1, 'l', t)], [pad(L_)]]))
        other.append(('consumer', [[ray(+1, 'l', t)]]))
    other += [('blank', [[]]), ('pad-only', [[pad(L_)]]), ('empty constellation', [])]
    C += [(k, None, X) for k, X in other]
    return C


def main():
    sorts = [ONE, TWO, THREE, Prod(ONE, ONE), Prod(TWO, ONE), Sum(ONE, Prod(ONE, ONE)), Sum(TWO, TWO),
             Prod(TWO, TWO)]
    t0 = time.time()
    tot_over = 0
    for s in sorts:
        TY = {'l': s}
        T, V, wf, mal, padv = families(s)
        C = candidates(s, T)
        allT = [('wf', (G, k), test(G, k)) for G, k in wf] + [('mal', nm, X) for nm, X in mal] + \
               [('pad', gk, X) for gk, X in padv]
        res = {}
        ovf = set()
        over = 0
        over_pts = 0
        for ci, (_, _, M) in enumerate(C):
            for ti, (_, _, X) in enumerate(allT):
                r, info = run(M, X, TY, VB)
                if info.get('overflow'):
                    over += 1
                    ovf.add((ci, ti))
                    if C[ci][0] == 'point':
                        over_pts += 1
                res[(ci, ti)] = r
        tot_over += over
        pts = [ci for ci, c in enumerate(C) if c[0] == 'point']
        # (1) Theorem 1
        bad1 = 0
        for ci in pts:
            t = C[ci][1]
            for ti, (kind, gk, X) in enumerate(allT):
                if kind == 'mal':
                    exp = False
                else:
                    exp = predict(t, gk[0], gk[1])
                if res[(ci, ti)] != exp:
                    bad1 += 1
        # (2) Bas^perp
        bas = [ci for ci in pts if not inst(C[ci][1]) or len(inst(C[ci][1])) == 1 and C[ci][1] in V]
        bas = [ci for ci in pts if C[ci][1] in V]
        basperp = [ti for ti in range(len(allT)) if all(res[(ci, ti)] for ci in bas)]
        def is_copoint(entry):
            kind, gk, X = entry
            if kind == 'mal':
                return False
            G, k = gk
            if not G:
                return k == 0
            return k == 0 and frozenset(V) <= frozenset().union(*[inst(g) for g in G])
        bad2 = sum(1 for ti in range(len(allT)) if (ti in basperp) != is_copoint(allT[ti]))
        # (3) Bas^perpperp
        mem = [ci for ci in range(len(C)) if all(res[(ci, ti)] for ti in basperp)]
        bad3 = [C[ci][0] for ci in mem if C[ci][0] not in ('point', 'point+pad')]
        missing3 = [ci for ci in range(len(C)) if C[ci][0] in ('point', 'point+pad') and ci not in mem]
        # every rejection of a non-member must have a witness in Bas^perp that does not overflow
        dirty = [C[ci][0] for ci in range(len(C)) if ci not in mem and
                 not any((not res[(ci, ti)]) and (ci, ti) not in ovf for ti in basperp)]
        # every test excluded from Bas^perp must be failed by a basis point without overflow
        dirty2 = [ti for ti in range(len(allT)) if ti not in basperp and
                  not any((not res[(ci, ti)]) and (ci, ti) not in ovf for ci in bas)]
        # (4) IC3 for every X subset of Bas
        bad4 = 0
        nX = 0
        for r_ in range(0, len(bas) + 1):
            for Xs in itertools.combinations(bas, r_):
                nX += 1
                Xset = frozenset(C[ci][1] for ci in Xs)
                perp = [ti for ti in range(len(allT)) if all(res[(ci, ti)] for ci in Xs)]
                mm = {ci for ci in range(len(C)) if all(res[(ci, ti)] for ti in perp)}
                pred = {ci for ci in pts if inst(C[ci][1]) <= Xset and Xs}
                if {ci for ci in mm if C[ci][0] == 'point'} != pred:
                    bad4 += 1
                if any(C[ci][0] not in ('point', 'point+pad') for ci in mm):
                    bad4 += 1
        # (5) Theorem 2 for random X of typed points
        rng = random.Random(3)
        bad5 = 0
        trials5 = 0
        for _ in range(60):
            Xs = rng.sample(pts, rng.randint(1, min(3, len(pts))))
            trials5 += 1
            perp = [ti for ti in range(len(allT)) if all(res[(ci, ti)] for ci in Xs)]
            mm = {ci for ci in pts if all(res[(ci, ti)] for ti in perp)}
            U = frozenset().union(*[inst(C[ci][1]) for ci in Xs])
            pred = {ci for ci in pts if inst(C[ci][1]) <= U and any(inst(C[x][1]) <= inst(C[ci][1]) for x in Xs)}
            if mm != pred:
                bad5 += 1
        # (6) verdict vectors vs instance sets
        bad6 = 0
        for c1, c2 in itertools.combinations(pts, 2):
            same_v = all(res[(c1, ti)] == res[(c2, ti)] for ti in range(len(allT)))
            same_i = inst(C[c1][1]) == inst(C[c2][1])
            if same_v != same_i:
                bad6 += 1
        print('== %-8s |V|=%d |T|=%d; tests: %d well-formed, %d malformed, %d pad variants; candidates %d '
              '(%d points); overflow %d pairs (%d with a point candidate)' %
              (sname(s), len(V), len(T), len(wf), len(mal), len(padv), len(C), len(pts), over, over_pts))
        print('   rejections resting only on overflow: members %s; tests %d' % (dirty, len(dirty2)))
        print('   (1) Theorem 1 mismatches: %d of %d point-test pairs' % (bad1, len(pts) * len(allT)))
        print('   (2) Bas^perp: %d tests; mismatches with {empty} u covering positive tests: %d' % (len(basperp), bad2))
        ex = [cs(allT[ti][2]) for ti in basperp][:6]
        print('       e.g. %s' % ex)
        print('   (3) Bas^perpperp: %d candidates; non-points among them: %s; points missing: %d' %
              (len(mem), bad3, len(missing3)))
        print('   (4) IC3 over all %d subsets X of Bas: mismatches %d' % (nX, bad4))
        print('   (5) Theorem 2 on %d random sets of points: mismatches %d' % (trials5, bad5))
        print('   (6) same verdicts on F iff same instance set: mismatching pairs %d of %d' %
              (bad6, len(pts) * (len(pts) - 1) // 2))
        sys.stdout.flush()
    print('total overflow: %d; time %.1f s' % (tot_over, time.time() - t0))


if __name__ == '__main__':
    main()
