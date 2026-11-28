"""VDT: cross-checks of my executor against copies of VTa's vta.py and VTb's vtb.py (through DT's
adapters in dt.py, copied unmodified), and of my composites against DT's execution (dt.wired_cut).
Test families: my random interface tests, my cyclic hub tests, par-codomain tests, the internal-site
replicating tests, and random non-R_c-shaped constellations."""
import itertools
import os
import random
import sys
import time
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(HERE, 'dtcopy'))
import vx  # noqa: E402
import nf  # noqa: E402
import terms as TM  # noqa: E402
import dt  # noqa: E402  (DT's code, copy)
import d1b_cyclic as CY  # noqa: E402
import d1e_biorth as BI  # noqa: E402
import d5_table as D5  # noqa: E402
from vx import V, ray, pad, ONE, TWO, THREE, Prod  # noqa: E402


def s2dt(s):
    if s == 'R':
        return None
    if s == '1':
        return ('1',)
    return (s[0], s2dt(s[1]), s2dt(s[2]))


def s2me(s):
    if s is None:
        return 'R'
    if s == ('1',):
        return '1'
    return (s[0], s2me(s[1]), s2me(s[2]))


def t2(t, f):
    if t[0] == 'V':
        return ('V', t[1], f(t[2]))
    return ('F', t[1], tuple(t2(x, f) for x in t[2]))


def c2dt(X):
    return [[('S', r[1], r[2], t2(r[3], s2dt)) if r[0] == 'S' else ('P', t2(r[1], s2dt)) for r in st] for st in X]


def c2me(X):
    return [[('S', r[1], r[2], t2(r[3], s2me)) if r[0] == 'S' else ('P', t2(r[1], s2me)) for r in st] for st in X]


STATS = dict(pairs=0, mine_ovf=0, vta_ovf=0, vtb_inexact=0, mine_vs_vta_disagree=0, mine_vs_vtb_disagree=0,
             compared_vta=0, compared_vtb=0)


def compare(M, T, TY):
    STATS['pairs'] += 1
    mine = vx.verdict(M, T, TY, VB=10)
    TYd = {k: s2dt(v) for k, v in TY.items()}
    a = dt.verdict_vta(c2dt(M), c2dt(T), TYd, VB=10)
    b, info = dt.verdict_vtb(c2dt(M), c2dt(T), TYd, K=3)
    ex = dt.vtb_exact(info)
    if mine == 'overflow':
        STATS['mine_ovf'] += 1
    if a == 'overflow':
        STATS['vta_ovf'] += 1
    if not ex:
        STATS['vtb_inexact'] += 1
    if mine != 'overflow' and a != 'overflow':
        STATS['compared_vta'] += 1
        if (mine == 'pass') != (a == 'pass'):
            STATS['mine_vs_vta_disagree'] += 1
            print('  MINE vs VTa:', mine, a, vx.cstr(M), '|', vx.cstr(T))
    if mine != 'overflow' and ex:
        STATS['compared_vtb'] += 1
        if (mine == 'pass') != bool(b):
            STATS['mine_vs_vtb_disagree'] += 1
            print('  MINE vs VTb:', mine, b, info, vx.cstr(M), '|', vx.cstr(T))


def main():
    rng = random.Random(1717)
    t0 = time.time()
    N = int(os.environ.get('VDT_N', '150'))
    # 1. interface tests and cyclic hubs at single leaves
    for A, B in [(ONE, TWO), (TWO, TWO), (TWO, THREE), (THREE, TWO), (Prod(TWO, TWO), TWO)]:
        TY = {'i': A, 'o': B}
        sites = {'i': (+1, A), 'o': (-1, B)}
        for _ in range(N):
            f = nf.rcand(A, [B], rng, partial=0.3, p_fresh=0.4)
            compare(f, nf.rtest(sites, rng), TY)
            compare(f, CY.hub_test(A, B, rng), TY)
    print('after single-leaf families:', STATS, '(%.0fs)' % (time.time() - t0), flush=True)
    # 2. par-codomain
    for A, B0, B1 in [(TWO, TWO, TWO), (ONE, TWO, TWO)]:
        TY = {'i': A, 'o0': B0, 'o1': B1}
        sites = {'i': (+1, A), 'o0': (-1, B0), 'o1': (-1, B1)}
        for _ in range(N):
            f = nf.rcand(A, [B0, B1], rng, partial=0.3, p_fresh=0.5)
            compare(f, nf.rtest(sites, rng, p_hub=0.5), TY)
    print('after par-codomain:', STATS, '(%.0fs)' % (time.time() - t0), flush=True)
    # 3. internal typed sites: the replicating tests
    for A, B in [(ONE, TWO), (TWO, TWO), (TWO, THREE)]:
        TY = {'i': A, 'o': B, 'q': TWO, 'qq': TWO}
        funs = BI.ground_functions(A, B)
        mems = BI.nondet_members(A, B, rng, 6)
        for c in vx.values(A):
            for d1, d2 in itertools.combinations(vx.values(B), 2):
                T = BI.rep_test(c, d1, d2, B)
                for g in funs + mems:
                    compare(g, T, TY)
    print('after internal-site tests:', STATS, '(%.0fs)' % (time.time() - t0), flush=True)
    # 4. non-R_c-shaped constellations (mutants) against sequent tests
    import d1a_members as DA
    for A, B in [(TWO, TWO), (ONE, TWO)]:
        TY = {'i': A, 'o': B}
        S = TM.sequent_tests(A, B, 3)
        for _ in range(N // 2):
            f = nf.rcand(A, [B], rng, partial=0.0, p_pad=0.0)
            m, tag = DA.mutate(f, A, B, rng)
            for T in rng.sample(S, 6):
                compare(m, T, TY)
    print('after mutants:', STATS, '(%.0fs)' % (time.time() - t0), flush=True)
    # 5. composites: mine against DT's execution, on every D5 candidate of three type pairs
    cs = dict(cands=0, mismatch=0)
    for A, B in [(ONE, TWO), (TWO, TWO), (ONE, Prod(ONE, ONE))]:
        for f in D5.candidates(A, B):
            cs['cands'] += 1
            L, R = vx.copy_par(f, A, B)
            Lx, Rx = vx.copy_times(f, A, B)
            E = vx.discard(f, B)
            fd = c2dt(f)
            (dL, *_), (dR, *_) = dt.copy_par_sides(fd, s2dt(A), s2dt(B))
            (dLx, *_), (dRx, *_) = dt.copy_times_sides(fd, s2dt(A), s2dt(B))
            dE = dt.discard_side(fd, s2dt(B))[0]
            for mine, theirs in ((L, dL), (R, dR), (Lx, dLx), (Rx, dRx), (E, dE)):
                if vx.canon_ps(mine['stars']) != vx.canon_ps(c2me(theirs)):
                    cs['mismatch'] += 1
                    print('  COMPOSITE MISMATCH', vx.cstr(mine['stars']), '|', vx.cstr(c2me(theirs)))
    print('composites, mine vs DT execution:', cs, '(%.0fs)' % (time.time() - t0))
    print('FINAL', STATS)


if __name__ == '__main__':
    main()
