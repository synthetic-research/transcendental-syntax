"""TFa tf7: the par of two case types at the interface, and (J-H6) for par-domain arrows, under R00's
convention (A1 par A2 = (A1^perp (.) A2^perp)^perp at {i1, i2}; tests of the sequent = members of the
par, tensored with the output's co-points). Typed universe with nested sorts, P_sh. Evidence only.

(a) Members of A1 par A2 at {i1, i2}, among candidates: par-points [-i1(t1), -i2(t2)] (independent
    and correlated), separate points, one-leaf points, two rays at one site, blank-extended ones.
    Expected: exactly the typed par-points, correlated ones included.
(b) Random R_c-admissible arrows A1 par A2 -> B (every input leaf held; the output attached to one
    input block; splits at the inputs; determinate): member of the sequent iff exhaustive.
"""
import itertools
import os
import random
import sys
import time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from tfsorts import (ONE, TWO, THREE, Sum, Prod, terms, values, inst, ts, sname, run, cs, ray,  # noqa: E402
                     tvars, Cst, pad)
from tf2_sequent import copoints, case_tree, out_candidates, Fresh  # noqa: E402
from vh import Var  # noqa: E402

VB = 10


def par_points(A1, A2):
    """typed par-points up to renaming: one star [-i1(t1), -i2(t2)], with all sharings across sites."""
    out = {}
    for t1 in terms(A1):
        for t2 in terms(A2):
            v1 = sorted(tvars(t1).items(), key=repr)
            v2 = sorted(tvars(t2).items(), key=repr)
            ren2 = {n: Var(n + "'", s) for n, s in v2}
            from tfsorts import substitute
            base2 = substitute(t2, ren2)
            # identify some variables of t2 with variables of t1 of the same sort (injectively)
            opts = [[None] + [n1 for n1, s1 in v1 if s1 == s] for n, s in v2]
            for ch in itertools.product(*opts):
                used = [c for c in ch if c is not None]
                if len(used) != len(set(used)):
                    continue
                m = {n + "'": Var(c, s) for (n, s), c in zip(v2, ch) if c is not None}
                u2 = substitute(base2, m)
                st = [ray(-1, 'i1', t1), ray(-1, 'i2', u2)]
                out[repr(st)] = (st, bool(m))
    return list(out.values())


def part_a(pairs):
    print('== (a) members of A1 par A2 at {i1, i2} ==')
    for A1, A2 in pairs:
        TY = {'i1': A1, 'i2': A2}
        tests = [c1 + c2 for c1 in copoints(A1, 'i1') for c2 in copoints(A2, 'i2')]
        pps = par_points(A1, A2)
        cands = [('par-point' + (' (correlated)' if corr else ''), [st]) for st, corr in pps]
        rng = random.Random(31)
        T1, T2 = terms(A1), terms(A2)
        for _ in range(40):
            t1, t2 = rng.choice(T1), rng.choice(T2)
            cands.append(('separate points', [[ray(-1, 'i1', t1)], [ray(-1, 'i2', t2)]]))
            cands.append(('one leaf only', [[ray(-1, 'i1', t1)]]))
            cands.append(('two rays at i1', [[ray(-1, 'i1', t1), ray(-1, 'i1', rng.choice(T1)), ray(-1, 'i2', t2)]]))
            cands.append(('par-point + blank', [[ray(-1, 'i1', t1), ray(-1, 'i2', t2)], []]))
            cands.append(('mixed signs', [[ray(-1, 'i1', t1), ray(+1, 'i2', t2)]]))
        over = 0
        res = {}
        for nm, M in cands:
            vs = [run(M, T, TY, VB) for T in tests]
            over += sum(1 for r in vs if r[1].get('overflow'))
            ok = all(r[0] for r in vs)
            res.setdefault(nm, [0, 0])
            res[nm][0 if ok else 1] += 1
        print('  %s par %s: %d tests (co-point pairs); members/non-members by kind: %s; overflow %d' %
              (sname(A1), sname(A2), len(tests), res, over))


def part_b(triples, n_arrows=30):
    print('== (b) (J-H6) for par-domain arrows A1 par A2 -> B: member iff exhaustive ==')
    rng = random.Random(32)
    for A1, A2, B in triples:
        TY = {'i1': A1, 'i2': A2, 'o': B}
        pps = [st for st, _ in par_points(A1, A2)]
        S = [[st] + C for st in pps for C in copoints(B, 'o')]
        bad = n_ex = n_non = over = 0
        for _ in range(n_arrows):
            att = rng.choice([1, 2])
            stars = []
            ex = True
            for j, Aj in [(1, A1), (2, A2)]:
                fam = case_tree(Aj, rng.randint(0, 3), rng, Fresh())
                if len(fam) > 1 and rng.random() < 0.25:
                    fam.pop(rng.randrange(len(fam)))
                if frozenset().union(*[inst(p) for p in fam]) != frozenset(values(Aj)):
                    ex = False
                for p in fam:
                    st = [ray(+1, 'i%d' % j, p)]
                    if j == att:
                        st.append(ray(-1, 'o', rng.choice(out_candidates(p, B))))
                    stars.append(st)
            n_ex += ex
            n_non += not ex
            vs = [run(stars, T, TY, VB) for T in S]
            over += sum(1 for r in vs if r[1].get('overflow'))
            mem = all(r[0] for r in vs)
            if mem != ex:
                bad += 1
                print('    MISMATCH', cs(stars), ex, mem)
        print('  %s par %s -> %s: %d sequent tests; %d arrows (%d exhaustive); member != exhaustive: %d; '
              'overflow %d' % (sname(A1), sname(A2), sname(B), len(S), n_ex + n_non, n_ex, bad, over))


if __name__ == '__main__':
    t0 = time.time()
    part_a([(TWO, TWO), (TWO, THREE), (Prod(ONE, ONE), TWO), (TWO, Prod(TWO, ONE))])
    part_b([(TWO, TWO, TWO), (TWO, THREE, TWO), (Prod(ONE, ONE), TWO, THREE)])
    print('time %.1f s' % (time.time() - t0))
