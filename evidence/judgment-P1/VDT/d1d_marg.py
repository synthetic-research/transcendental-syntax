"""VDT, D1-d: pairs at the par-codomain with equal marginals and different joint relations, made by
decorrelating a candidate (renaming apart the fresh variables its two outputs share). Each pair must be
separated by the tree test [-i(c)] (+) [+o0(d0)] (+) [+o1(d1)] at a tuple in one joint relation only."""
import os
import random
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import vx  # noqa: E402
import nf  # noqa: E402
from vx import V, ray, ONE, TWO, THREE, Prod  # noqa: E402


def decorrelate(f):
    out = []
    for st in f:
        gv = set(vx.tvars(vx.guard_of(st)))
        new = []
        for r in st:
            if r[0] == 'S' and r[2] == 'o1':
                fr = {n: V(('dec', n), next(iter(ss))) for n, ss in vx.tvars(r[3]).items() if n not in gv}
                new.append(ray(r[1], r[2], vx.subst(r[3], fr)))
            else:
                new.append(r)
        out.append(new)
    return out


def main():
    rng = random.Random(97)
    st = dict(pairs=0, sep=0, equal_joint=0)
    for A, B in [(TWO, TWO), (ONE, TWO), (TWO, THREE), (ONE, Prod(TWO, TWO))]:
        TY = {'i': A, 'o0': B, 'o1': B}
        for _ in range(300):
            # outputs drawn from one fresh pool per star so that o0 and o1 share fresh variables
            pats = nf.rsplit(A, rng, rng.randint(0, 2), 0.3)
            f = []
            for p in pats:
                gpool = {}
                for n, ss in vx.tvars(p).items():
                    gpool.setdefault(next(iter(ss)), []).append(n)
                fresh = {}
                f.append([ray(+1, 'i', p), ray(-1, 'o0', nf.rout(B, rng, gpool, fresh, 0.8)),
                          ray(-1, 'o1', nf.rout(B, rng, gpool, fresh, 0.8))])
            g = decorrelate(f)
            Gf, Gg = vx.graph_rel(f, A, ('o0', 'o1')), vx.graph_rel(g, A, ('o0', 'o1'))
            mf0 = {c: {d[0] for d in ds} for c, ds in Gf.items()}
            mg0 = {c: {d[0] for d in ds} for c, ds in Gg.items()}
            mf1 = {c: {d[1] for d in ds} for c, ds in Gf.items()}
            mg1 = {c: {d[1] for d in ds} for c, ds in Gg.items()}
            assert mf0 == mg0 and mf1 == mg1
            if Gf == Gg:
                st['equal_joint'] += 1
                continue
            st['pairs'] += 1
            c, d = next((c, d) for c in Gf for d in (Gf[c] ^ Gg[c]))
            T = [[ray(-1, 'i', c)], [ray(+1, 'o0', d[0])], [ray(+1, 'o1', d[1])]]
            if vx.verdict(f, T, TY) != vx.verdict(g, T, TY):
                st['sep'] += 1
            else:
                print('  NOT SEPARATED', vx.cstr(f), '|', vx.cstr(g))
    print('equal marginals, different joint relations:', st)


if __name__ == '__main__':
    main()
