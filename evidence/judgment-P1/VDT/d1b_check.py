"""VDT, claim 3 (D1-b): my executor's verdicts against my re-derived normal form, on my own random
non-empty R_c-shaped candidates (pads, non-linear guards, correlated and fresh outputs included) and
my own random typed interface tests. Also: U_c membership of f (+) T does not depend on f; and
R-equal pairs are never separated. Overflow is counted apart."""
import os
import random
import sys
import time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import vx  # noqa: E402
import nf  # noqa: E402
from vx import V, ray, ONE, TWO, THREE, Prod, Sum  # noqa: E402

NC = int(os.environ.get('VDT_NC', '25'))
NT = int(os.environ.get('VDT_NT', '60'))
VB = int(os.environ.get('VDT_VB', '10'))
PAIRS = [(ONE, TWO), (TWO, TWO), (TWO, THREE), (THREE, TWO), (Prod(TWO, TWO), TWO), (TWO, Prod(TWO, TWO)),
         (Sum(ONE, Prod(ONE, ONE)), TWO), (ONE, Prod(ONE, ONE))]


def main():
    rng = random.Random(4242)
    t0 = time.time()
    tot = dict(tests=0, overflow=0, mismatch=0, unhandled=0, passes=0, cyclic_tests=0, cyclic_passes=0,
               uc_dep=0, req_pairs=0, req_tests=0, req_sep=0, req_ovf=0, req_informative=0)
    for A, B in PAIRS:
        TY = {'i': A, 'o': B}
        sites = {'i': (+1, A), 'o': (-1, B)}
        f0 = vx.rc([(V('x', A), vx.values(B)[0])])
        st = dict(tests=0, overflow=0, mismatch=0, unhandled=0, passes=0, cyclic_tests=0, cyclic_passes=0, uc_dep=0)
        cands = []
        while len(cands) < NC:
            f = nf.rcand(A, [B], rng)
            if f and vx.typed(f, TY):
                cands.append(f)
        for f in cands:
            for _ in range(NT):
                T = nf.rtest(sites, rng)
                st['tests'] += 1
                u1 = vx.universe_ok(f, T, TY)[0]
                u0 = vx.universe_ok(f0, T, TY)[0]
                if u1 != u0:
                    st['uc_dep'] += 1
                    print('  U_c DEPENDS ON f:', vx.cstr(f), '|', vx.cstr(T))
                v = vx.verdict(f, T, TY, VB=VB)
                p = nf.predict(f, T, TY, A)
                if p is None:
                    st['unhandled'] += 1
                    continue
                cyc = False
                if u1:
                    # cyclic iff one T vertex holds both -i and +o
                    sT, oT, _, _ = vx.find_splits(T, TY)
                    vs = {}
                    for j in range(len(T)):
                        vs.setdefault(('S', oT[j]) if j in oT else ('*', j), []).append(j)
                    for key, js in vs.items():
                        hi = any(r[0] == 'S' and r[2] == 'i' and r[1] < 0 for j in js for r in T[j])
                        ho = any(r[0] == 'S' and r[2] == 'o' and r[1] > 0 for j in js for r in T[j])
                        if hi and ho:
                            cyc = True
                if cyc:
                    st['cyclic_tests'] += 1
                if v == 'overflow':
                    st['overflow'] += 1
                    continue
                if v == 'pass':
                    st['passes'] += 1
                    if cyc:
                        st['cyclic_passes'] += 1
                if v != p:
                    st['mismatch'] += 1
                    if st['mismatch'] <= 5:
                        print('  MISMATCH exec=%s nf=%s :: %s || %s' % (v, p, vx.cstr(f), vx.cstr(T)))
        print('%s -> %s: %s  (%.0fs)' % (vx.sname(A), vx.sname(B), st, time.time() - t0), flush=True)
        for k2 in st:
            tot[k2] += st[k2]
        # R-equal pairs: same graph, different syntax (eta-variants, ground forms, pads)
        groups = {}
        for f in cands:
            key = tuple(sorted((repr(c), tuple(sorted(map(repr, ds)))) for c, ds in vx.graph_rel(f, A).items()))
            groups.setdefault(key, []).append(f)
        # add, for each candidate, its full ground form with pads dropped
        for f in cands[:10]:
            G = vx.graph_rel(f, A)
            # one ground split realising the same graph when every fibre is a realisable singleton or
            # empty: only then a ground form exists; otherwise use eta-expansion of the guards
            g = []
            for c in vx.values(A):
                hits = [st2 for st2 in f if vx.match(vx.guard_of(st2), c) is not None]
                if not hits:
                    continue
                st2 = hits[0]
                m = vx.match(vx.guard_of(st2), c)
                g.append([ray(+1, 'i', c), ray(-1, 'o', vx.subst(vx.outs_of(st2, 'o')[0], m))])
            key = tuple(sorted((repr(c), tuple(sorted(map(repr, ds)))) for c, ds in vx.graph_rel(g, A).items()))
            groups.setdefault(key, []).append(g)
        for key, fs in groups.items():
            for a in range(len(fs)):
                for b in range(a + 1, len(fs)):
                    tot['req_pairs'] += 1
                    for _ in range(NT // 2):
                        T = nf.rtest(sites, rng)
                        va = vx.verdict(fs[a], T, TY, VB=VB)
                        vb = vx.verdict(fs[b], T, TY, VB=VB)
                        tot['req_tests'] += 1
                        if 'overflow' in (va, vb):
                            tot['req_ovf'] += 1
                            continue
                        if 'pass' in (va, vb):
                            tot['req_informative'] += 1
                        if va != vb:
                            tot['req_sep'] += 1
                            print('  R-EQUAL SEPARATED:', vx.cstr(fs[a]), '|', vx.cstr(fs[b]), '|', vx.cstr(T))
    print('TOTAL', tot)


if __name__ == '__main__':
    main()
