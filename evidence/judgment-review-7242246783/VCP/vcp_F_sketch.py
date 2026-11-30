"""VCP check F: a bounded test of VR's sketch for RJ's open problem 6, which (R2, <=) of CP-B uses:
at {i : A, o : B} without internal sites, in the baseline universe U_c, a candidate that passes
every closed sequent test [-i(c)] + t (t a co-point of B) passes every sequent test
[-i(x)] + t for every point x of A, generic and partial points included.

Candidates at {i : 2, o : 2} (and {i : 2, o : 1}): every single star and every pair of stars from a
vocabulary of stars with 0, 1 or 2 rays (either sign, at i or o, payloads a, b, a variable, or
inl/inr of a one-value variable, with every sharing pattern), and every R_c-shaped exhaustive
two-alternative split together with one more vocabulary star.
Tests: the five presentations of B's co-points {empty, eps, the ground split, the inl/inr split,
a mixed split} (at B = 1: empty, [+o(*)], eps), against the points a, b (closed), inl(p:1),
inr(p:1) (closed, non-ground) and v (generic).
Run: python3 -I mine2/vcp_F_sketch.py
"""
import itertools
import os
import sys
import time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from vcp_core import *  # noqa: E402,F403

FAIL = []


def check(c, msg):
    if not c:
        FAIL.append(msg)
        print('  MISMATCH: ' + msg)


def vocabulary(Bsort):
    pay = {'i': [A_, B_, 'X', inl(V('p', '1')), inr(V('p', '1'))]}
    if Bsort == TWO:
        pay['o'] = [A_, B_, 'X', inl(V('p', '1'))]
    else:
        pay['o'] = [STAR, 'X1']
    kinds = [(sg, site) for sg in (+1, -1) for site in ('i', 'o')]
    rays = []
    for sg, site in kinds:
        for pl in pay[site]:
            rays.append((sg, site, pl))
    sort_of = {'i': TWO, 'o': Bsort}

    def realise(rs, share):
        out = []
        used = {}
        for n, (sg, site, pl) in enumerate(rs):
            if pl == 'X' or pl == 'X1':
                s = sort_of[site] if pl == 'X' else '1'
                nm = 'x' if share else 'x%d' % n
                if share and nm in used and used[nm] != s:
                    return None
                used[nm] = s
                pl = V(nm, s)
            out.append((sg, site, pl))
        return tuple(out)
    stars = {(): None}
    stars = [()]
    for r in rays:
        stars.append(realise([r], False))
    for r1, r2 in itertools.combinations_with_replacement(rays, 2):
        for share in (False, True):
            st = realise([r1, r2], share)
            if st is not None and st not in stars:
                stars.append(st)
    return stars


def run(name, Bsort):
    t0 = time.time()
    TY = {'i': TWO, 'o': Bsort}
    voc = vocabulary(Bsort)
    if Bsort == TWO:
        outs = [A_, B_, V('w', TWO)]
        cos = [[], [[(+1, 'o', V('w', TWO))]], [[(+1, 'o', A_)], [(+1, 'o', B_)]],
               [[(+1, 'o', inl(V('p', '1')))], [(+1, 'o', inr(V('q', '1')))]],
               [[(+1, 'o', inl(STAR))], [(+1, 'o', inr(V('q', '1')))]]]
    else:
        outs = [STAR, V('w', '1')]
        cos = [[], [[(+1, 'o', STAR)]], [[(+1, 'o', V('w', '1'))]]]
    closed_pts = [A_, B_, inl(V('p', '1')), inr(V('p', '1'))]
    open_pts = [V('v', TWO)]
    cands = [[s] for s in voc] + [list(p) for p in itertools.combinations_with_replacement(voc, 2)]
    guardsets = [(A_, B_), (inl(V('p', '1')), inr(V('q', '1'))), (A_, inr(V('q', '1'))),
                 (inl(V('p', '1')), B_)]
    for g1, g2 in guardsets:
        for u1 in outs:
            for u2 in outs:
                base = [((+1, 'i', g1), (-1, 'o', u1)), ((+1, 'i', g2), (-1, 'o', u2))]
                for s in voc:
                    cands.append(base + [s])
    n_closed_ok = n_gen_ok = 0
    stats = {'verdicts': 0, 'overflow': 0, 'overflow_decisive': 0, 'inexact_after_VB10': 0}

    def passes(f, x, T, decisive):
        U = Union([plain(f), plain([point(x, 'i')] + T)], TY)
        p, c, d, ov, u = verdict(U, VB=6)
        stats['verdicts'] += 1
        if ov:
            stats['overflow'] += 1
            if decisive:
                stats['overflow_decisive'] += 1
            if c in (0, 1):            # inexact: more diagrams may lie beyond the bound
                p, c, d, ov, u = verdict(U, VB=10)
                if ov and c in (0, 1):
                    stats['inexact_after_VB10'] += 1
        return p
    for f in cands:
        if all(passes(f, c, T, False) for c in closed_pts for T in cos):
            n_closed_ok += 1
            ok = all(passes(f, x, T, True) for x in open_pts for T in cos)
            if ok:
                n_gen_ok += 1
            check(ok, '%s: candidate %s passes the closed sequent tests but not the generic ones'
                  % (name, [[(sg, site, show(t)) for (sg, site, t) in st] for st in f]))
    print('%s: %d candidates; %d pass every closed sequent test; of these %d pass every generic '
          'one; %d verdicts, %d overflowed, %d of them on the generic tests of those candidates;'
          ' %d still inexact at VB 10;  %.1fs' % (name, len(cands), n_closed_ok, n_gen_ok, stats['verdicts'],
                       stats['overflow'], stats['overflow_decisive'], stats['inexact_after_VB10'], time.time() - t0))


def main():
    t0 = time.time()
    run('2 -> 2', TWO)
    run('2 -> 1', '1')
    print('TOTAL MISMATCHES: %d   (%.1fs)' % (len(FAIL), time.time() - t0))
    print('all checks passed' if not FAIL else 'SOME CHECKS FAILED')


if __name__ == '__main__':
    main()
