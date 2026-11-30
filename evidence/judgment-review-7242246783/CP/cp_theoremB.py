"""CP, Theorem B's two constructions at finite generated types, on VH's executor (vh.py) with TFa's
nested sorts (tfsorts.py), copied unchanged. Trace shadows (vh's P_sh count), partner condition off
for the B_rec member (its union is in RE's U_c^rec, where the member is one skeleton vertex).

For every type tau in {2, 3, 2x2, 2+2} and every point t of tau:
  * the complement split G_c of a closed value c (built by induction on tau) is a set of pairwise
    non-unifiable linear guards whose instances are exactly V - {c};
  * if |inst t| >= 2: f_t = [+i(c1), -k(*)] + sum_{pi in G_c1} [+i(pi), -o(*)] + [+k(*), -o(*)]
    (c1 a closed instance of t; one internal site k : 1; computes !_tau) fails [-i(t)] + eps_1 with
    two trace-shadow classes, and passes [-i(c)] + T for every closed c and T in {empty, eps_1,
    [+o(*)]};
  * for every closed c: the partial arrow p_c = sum_{pi in G_c} [+i(pi), -o(*)] (no internal site)
    passes [-i(x)] + T for every point x with [[x]] != {c}, and fails [-i(c)] + eps_1.
"""
import itertools
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)

import vh  # noqa: E402
import tfsorts as T  # noqa: E402
from tfsorts import TWO, THREE, ONE, STAR, Prod, Sum, terms, inst, values, ray, inl, inr, pair, ts  # noqa: E402

FAIL = []
CNT = itertools.count()


def check(cond, msg):
    if not cond:
        FAIL.append(msg)
        print('  MISMATCH:', msg)


def fresh(s):
    return ('v', 'g%d' % next(CNT), s)


def compl(c, s):
    """Pairwise non-unifiable linear guards covering exactly V_s - {c}."""
    p = T.parse(s)
    if p == '1':
        return []
    op, a, b = p
    if op == '+':
        if c[1] == 'inl':
            return [inl(g) for g in compl(c[2][0], a)] + [inr(fresh(b))]
        return [inl(fresh(a))] + [inr(g) for g in compl(c[2][0], b)]
    c1, c2 = c[2]
    return [pair(g, fresh(b)) for g in compl(c1, a)] + [pair(c1, g) for g in compl(c2, b)]


def main():
    eps1 = [[ray(+1, 'o', ('v', 'w', ONE))]]
    tests1 = [[], eps1, [[ray(+1, 'o', STAR)]]]
    for tau, name in ((TWO, '2'), (THREE, '3'), (Prod(TWO, TWO), '2x2'), (Sum(TWO, TWO), '2+2')):
        V = list(values(tau))
        TY = {'i': tau, 'o': ONE, 'k': ONE}
        # the complement splits
        for c in V:
            G = compl(c, tau)
            occ = [T._occ(g, []) for g in G]
            linear = all(len(o) == len({v[1] for v in o}) for o in occ)
            ok = T.pairwise_nonunifiable(G) and linear
            cover = frozenset().union(*[inst(g) for g in G]) if G else frozenset()
            ok = ok and cover == frozenset(V) - {c}
            ok = ok and sum(len(inst(g)) for g in G) == len(V) - 1     # disjoint
            check(ok, 'complement of %s at %s' % (ts(c), name))
        n_ft = n_pc = 0
        for t in terms(tau):
            it = inst(t)
            if len(it) >= 2:
                c1 = sorted(it, key=repr)[0]
                G = compl(c1, tau)
                f = ([[ray(+1, 'i', c1), ray(-1, 'k', STAR)]] +
                     [[ray(+1, 'i', g), ray(-1, 'o', STAR)] for g in G] +
                     [[ray(+1, 'k', STAR), ray(-1, 'o', STAR)]])
                res, info = vh.verdict(f, [[ray(-1, 'i', t)]] + eps1, TY, VB=12, partner='none',
                                       detail=True)
                check(not res and info['n_classes'] == 2 and not info['overflow'],
                      'f_t at %s (%s): %s' % (ts(t), name, info))
                for c in V:
                    for Tt in tests1:
                        r = vh.verdict(f, [[ray(-1, 'i', c)]] + Tt, TY, VB=12, partner='none')
                        check(r, 'f_t at closed %s' % ts(c))
                n_ft += 1
        for c in V:
            G = compl(c, tau)
            pcst = [[ray(+1, 'i', g), ray(-1, 'o', STAR)] for g in G]
            for x in terms(tau):
                if inst(x) == frozenset([c]):
                    continue
                for Tt in tests1:
                    r = vh.verdict(pcst, [[ray(-1, 'i', x)]] + Tt, TY, VB=12)
                    check(r, 'p_c at %s' % ts(x))
            r = vh.verdict(pcst, [[ray(-1, 'i', c)]] + eps1, TY, VB=12)
            check(not r, 'p_c fails at c')
            n_pc += 1
        print('type %-4s: complement splits ok for %d values; f_t checked at %d non-closed points; '
              'p_c checked for %d closed values; mismatches so far %d'
              % (name, len(V), n_ft, n_pc, len(FAIL)))
    print('TOTAL MISMATCHES:', len(FAIL))
    print('all checks passed' if not FAIL else 'SOME CHECKS FAILED')


if __name__ == '__main__':
    main()
