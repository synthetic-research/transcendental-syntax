"""VDT, claim 3 (D1-b), the cyclic case: tests whose X = Y (a star or a split holding both -i and +o,
correlated through shared variables) with one blank star, sometimes with extra isolated stars.
Executor against my closed-walk prediction; and R-equal candidate pairs on the same tests."""
import itertools
import os
import random
import sys
import time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import vx  # noqa: E402
import nf  # noqa: E402
import terms as TM  # noqa: E402
from vx import V, ray, pad, ONE, TWO, THREE, Prod, Sum  # noqa: E402

VB = 12
NC = int(os.environ.get('VDT_NC', '12'))
NT = int(os.environ.get('VDT_NT', '60'))


def hub_test(A, B, rng):
    T = []
    if rng.random() < 0.5:
        pool = {}
        T.append([ray(-1, 'i', nf.rterm(A, rng, pool)), ray(+1, 'o', nf.rterm(B, rng, pool))])
    else:
        pats = nf.rsplit(B, rng, rng.randint(1, 3), 0.3)
        for p in pats:
            lp = {}
            for n, ss in vx.tvars(p).items():
                lp.setdefault(next(iter(ss)), []).append(n)
            T.append([ray(+1, 'o', p), ray(-1, 'i', nf.rterm(A, rng, lp, pvar=0.5))])
    r = rng.random()
    if r < 0.75:
        T.append([])
    elif r < 0.85:
        T.append([pad(vx.LJ)])
    elif r < 0.92:
        T += [[], []]
    return T


def main():
    rng = random.Random(2468)
    t0 = time.time()
    tot = dict(tests=0, passes=0, overflow=0, mismatch=0, req_pairs=0, req_tests=0, req_sep=0, req_inf=0, req_ovf=0)
    for A, B in [(ONE, TWO), (TWO, TWO), (TWO, THREE), (THREE, TWO), (THREE, THREE), (Prod(TWO, TWO), TWO), (TWO, Prod(TWO, TWO))]:
        TY = {'i': A, 'o': B}
        cands = []
        while len(cands) < NC:
            f = nf.rcand(A, [B], rng, partial=0.4, p_fresh=0.4)
            if f and vx.typed(f, TY):
                cands.append(f)
        st = dict(tests=0, passes=0, overflow=0, mismatch=0)
        tests = [hub_test(A, B, rng) for _ in range(NT)]
        for f in cands:
            for T in tests:
                st['tests'] += 1
                v = vx.verdict(f, T, TY, VB=VB)
                p = nf.predict(f, T, TY, A)
                if v == 'overflow':
                    st['overflow'] += 1
                    continue
                if v == 'pass':
                    st['passes'] += 1
                if v != p:
                    st['mismatch'] += 1
                    print('  MISMATCH exec=%s nf=%s :: %s || %s' % (v, p, vx.cstr(f), vx.cstr(T)))
        # R-equal pairs: each candidate against its ground form (same graph) and a padded eta-variant
        for f in cands:
            g = []
            for c in vx.values(A):
                hits = [s for s in f if vx.match(vx.guard_of(s), c) is not None]
                if hits:
                    m = vx.match(vx.guard_of(hits[0]), c)
                    g.append([ray(+1, 'i', c), ray(-1, 'o', vx.subst(vx.outs_of(hits[0], 'o')[0], m)), pad(vx.LJ)])
            tot['req_pairs'] += 1
            for T in tests:
                a, b = vx.verdict(f, T, TY, VB=VB), vx.verdict(g, T, TY, VB=VB)
                tot['req_tests'] += 1
                if 'overflow' in (a, b):
                    tot['req_ovf'] += 1
                    continue
                if 'pass' in (a, b):
                    tot['req_inf'] += 1
                if a != b:
                    tot['req_sep'] += 1
                    print('  R-EQUAL SEPARATED', vx.cstr(f), '|', vx.cstr(g), '|', vx.cstr(T))
        print('%s -> %s: %s (%.0fs)' % (vx.sname(A), vx.sname(B), st, time.time() - t0), flush=True)
        for k in st:
            tot[k] += st[k]
    print('TOTAL', tot)


if __name__ == '__main__':
    main()
