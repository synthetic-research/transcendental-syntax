"""TFa tf8: the sequent |- A^perp, B in the UNTYPED universe (VH's section 1.7 regime: typing off;
typed duality, H3_c and the split shape kept; Robinson unification), against the typed one.
Evidence only; bounds printed.

Untyped: the points of A at i are the closed points only (tf4 (U)), and the co-points of B at o gain
junk tests ([+o(junk)] + [], exhaustive splits with an extra junk alternative). Question: which
arrows are members? Expected [hand]: exhaustive determinate arrows pass; non-exhaustive ones fail;
arrows with a fresh output variable (the generic output) fail a junk co-point, so in the untyped
universe the sequent's members have closed outputs on closed inputs.
"""
import itertools
import os
import random
import sys
import time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from tfsorts import (TWO, THREE, Prod, ONE, terms, values, inst, ts, sname, point, test, cs, ray, Cst,  # noqa: E402
                     inl, inr, pair, STAR, pairwise_nonunifiable)
from tf2_sequent import copoints, case_tree, out_candidates, Fresh, exhaustive  # noqa: E402
from vh import Var, verdict, relabel  # noqa: E402

VB = 10
L_, R_ = Cst('l'), Cst('r')


def untyped_copoints(s, site):
    """Bas^perp in the untyped universe, within typed tests plus junk-extended families."""
    T = terms(s)
    V = list(values(s))
    junk = [L_, R_] + [t for t in [inl(L_), inr(L_), pair(L_, STAR), pair(STAR, L_)]]
    pool = T + junk
    G_sets = set()
    for k in range(1, 4):
        for G in itertools.combinations(pool, k):
            if pairwise_nonunifiable(G):
                G_sets.add(tuple(G))
    for k in range(1, len(V) + 1):
        for G in itertools.combinations(V, k):
            G_sets.add(tuple(G))
    fam = [[]] + [test(G, k) for G in sorted(G_sets, key=repr) for k in range(2)]
    TY = {'l': s}
    cps = [X for X in fam if all(verdict(point(c), X, TY, VB=VB, typing='none') for c in V)]
    return [relabel(X, {'l': site}) for X in cps]


def main():
    rng = random.Random(41)
    for A, B in [(TWO, TWO), (THREE, TWO), (TWO, THREE)]:
        TY = {'i': A, 'o': B}
        cpU = untyped_copoints(B, 'o')
        SU =[point(c, 'i') + C for c in values(A) for C in cpU]
        cpT = copoints(B, 'o')
        ST = [point(a, 'i') + C for a in terms(A) for C in cpT]
        rows = {'det, exh': [0, 0, 0], 'det, non-exh': [0, 0, 0], 'generic output': [0, 0, 0],
                'one generic alternative': [0, 0, 0]}
        for _ in range(30):
            fam = case_tree(A, rng.randint(0, 3), rng, Fresh())
            if len(fam) > 1 and rng.random() < 0.3:
                fam.pop(rng.randrange(len(fam)))
            outs = [rng.choice(out_candidates(p, B)) for p in fam]
            f = [[ray(+1, 'i', p), ray(-1, 'o', t)] for p, t in zip(fam, outs)]
            key = 'det, exh' if exhaustive(fam, A) else 'det, non-exh'
            mU = all(verdict(f, T, TY, VB=VB, typing='none') for T in SU)
            mT = all(verdict(f, T, TY, VB=VB) for T in ST)
            rows[key][0] += 1
            rows[key][1] += mU
            rows[key][2] += mT
        gen = [[ray(+1, 'i', Var('w', A)), ray(-1, 'o', Var('v', B))]]
        fam = case_tree(A, 2, rng, Fresh())
        half = [[ray(+1, 'i', p), ray(-1, 'o', Var('v', B) if k == 0 else values(B)[0])] for k, p in enumerate(fam)]
        for key, f in [('generic output', gen), ('one generic alternative', half)]:
            rows[key][0] += 1
            rows[key][1] += all(verdict(f, T, TY, VB=VB, typing='none') for T in SU)
            rows[key][2] += all(verdict(f, T, TY, VB=VB) for T in ST)
        print('%s -> %s: untyped co-points %d (typed %d); untyped sequent tests %d, typed %d' %
              (sname(A), sname(B), len(cpU), len(cpT), len(SU), len(ST)))
        for k, (n, mu, mt) in rows.items():
            print('   %-24s %2d arrows: members untyped %2d, typed %2d' % (k, n, mu, mt))


if __name__ == '__main__':
    t0 = time.time()
    main()
    print('time %.1f s' % (time.time() - t0))
