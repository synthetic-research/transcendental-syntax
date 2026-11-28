"""VTa v8: my test families run through three executors: mine (vta.py), TFa's (copy of
tfsorts.py over VH's vh.py) and TFb's (copy of gvh.py); and the check of TFa's skel patch.

Verdicts are compared as pass / not pass; each executor's overflow is counted. My 'inf' and
'untyped'/'h3c' are 'not pass'.
(a) Theorem 1 family at {l}: every point against well-formed tests and an exhaustive malformed
    family (v1's <= 2-star family for 2, <= 3 stars for 1).
(b) The sequent 2 -> 2: random admissible and non-admissible constellations against the sequent
    tests.
(c) The par-codomain 2 par 2: v4's exhaustive test family against every par-point (subsample).
(d) Location: TFa's cyclic test and SB's generalised test.
(e) TFa's skel patch: (e1) unions without a pad inside an alternative, typing switched off: VH's
    unmodified vh.py versus TFa's patched copy; (e2) unions with a pad inside an alternative: the
    unmodified code crashes; the patched verdict versus mine and versus the pad-stripped union.
"""
import itertools
import os
import random
import sys
import time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from vta import (ONE, TWO, THREE, Sum, Prod, sname, terms, values, instances, ray, pad, Vr, Fn,  # noqa: E402
                 LCON, RCON, verdict, unifiable, cstr, typed, tstr, tvars, subst, UNIT, pair, A_, B_)
from v1_copoints import exhaustive, PADS  # noqa: E402
from v2_points import wf_family  # noqa: E402
from v3_sequent import guard_families, det_output, copoints  # noqa: E402
import xadapt  # noqa: E402


def cmp3(pairs, TY, VB=10, label=''):
    t0 = time.time()
    n = 0
    dis = {'VTa/TFa': 0, 'VTa/TFb': 0}
    ovf = {'VTa': 0, 'TFa': 0, 'TFb': 0}
    crash = {'TFa': 0, 'TFb': 0}
    ex = []
    for M, T in pairs:
        n += 1
        mine = verdict(M, T, TY, VB)
        a = xadapt.tfa_verdict(M, T, TY, VB)
        b = xadapt.tfb_verdict(M, T, TY, VB)
        ovf['VTa'] += mine == 'overflow'
        ovf['TFa'] += a == 'overflow'
        ovf['TFb'] += b == 'overflow'
        crash['TFa'] += a.startswith('crash')
        crash['TFb'] += b.startswith('crash')
        pm = mine == 'pass'
        if not a.startswith('crash') and (a == 'pass') != pm:
            dis['VTa/TFa'] += 1
            if len(ex) < 4:
                ex.append(('TFa', cstr(M), cstr(T), mine, a))
        if not b.startswith('crash') and (b == 'pass') != pm:
            dis['VTa/TFb'] += 1
            if len(ex) < 4:
                ex.append(('TFb', cstr(M), cstr(T), mine, b))
    print('  %-44s %6d unions; disagreements %s; overflow %s; crashes %s; %.0f s'
          % (label, n, dis, ovf, crash, time.time() - t0))
    for e in ex:
        print('     DISAGREE', e)


def main():
    rng = random.Random(23)
    t00 = time.time()
    print('== (a) Theorem 1 families at {l} ==')
    for s in [ONE, TWO, THREE, Prod(ONE, ONE), Prod(TWO, ONE), Sum(ONE, Prod(ONE, ONE)), Prod(TWO, TWO)]:
        TY = {'o': s}
        if s in (ONE, TWO):
            fam = [X for X in exhaustive(s, 3 if s == ONE else 2, True, PADS[:2]) if typed(X, TY)]
            # pads inside alternatives crash the unpatched skel (TFb): keep them out of this run
            fam = [X for X in fam if not (len(X) >= 2 and any(r[0] == 'P' for st in X for r in st if any(q[0] == 'S' and q[1] == +1 for q in st)))]
            if len(fam) > 4000:
                fam = rng.sample(fam, 4000)
        else:
            fam = [[[ray(r[1], 'o', r[3]) if r[0] == 'S' else r for r in st] for st in X] for _, X in wf_family(s)]
            fam = [X for X in fam if not (len(X) >= 2 and any(r[0] == 'P' for st in X for r in st))]
            if len(fam) > 600:
                fam = rng.sample(fam, 600)
        pts = terms(s)
        if len(pts) > 12:
            pts = rng.sample(pts, 12)
        pairs = [([[ray(-1, 'o', t)]], X) for t in pts for X in fam]
        cmp3(pairs, TY, label='%s: %d tests x %d points' % (sname(s), len(fam), len(pts)))

    print('== (b) the sequent 2 -> 2 ==')
    TY = {'i': TWO, 'o': TWO}
    tests = [[[ray(-1, 'i', a)]] + C for a in terms(TWO) for C in copoints(TWO, 'o', 3)]
    cands = []
    for _ in range(25):
        G = rng.choice(guard_families(TWO, 2, rng.random() < 0.7))
        cands.append([[ray(+1, 'i', g), ray(-1, 'o', det_output(g, TWO, rng))] for g in G])
    cands.append([[ray(+1, 'i', Vr('w', TWO)), ray(-1, 'o', Vr('v', TWO))]])
    cands.append([[ray(+1, 'i', Vr('w', TWO)), ray(-1, 'o', Vr('w', TWO))], []])
    cands.append([[ray(+1, 'i', Vr('w', TWO)), ray(-1, 'o', Vr('w', TWO)), ray(+1, 'o', A_)]])
    pairs = [(f, X) for f in cands for X in tests]
    cmp3(pairs, TY, label='%d constellations x %d sequent tests' % (len(cands), len(tests)))

    print('== (c) the par-codomain 2 par 2 ==')
    TY = {'o1': TWO, 'o2': TWO}
    pps = [[[ray(-1, 'o1', pr[2][0]), ray(-1, 'o2', pr[2][1])]] for pr in terms(Prod(TWO, TWO)) if pr[0] == 'F']
    atoms = [(sg, si) for sg in (+1, -1) for si in ('o1', 'o2')]
    stars = [[ray(sg, si, t)] for sg, si in atoms for t in terms(TWO)]
    for (a1, a2) in itertools.combinations_with_replacement(atoms, 2):
        for pr in terms(Prod(TWO, TWO)):
            if pr[0] == 'F':
                stars.append([ray(a1[0], a1[1], pr[2][0]), ray(a2[0], a2[1], pr[2][1])])
    fam = [[list(stars[i]), list(stars[j])] for i, j in itertools.combinations_with_replacement(range(len(stars)), 2)]
    fam = [X for X in fam if typed(X, TY)]
    fam = rng.sample(fam, 1500)
    pairs = [(rng.choice(pps), X) for X in fam for _ in range(2)]
    cmp3(pairs, TY, label='1500 tests x 2 random par-points each')

    print('== (d) location tests ==')
    TYc = {'l': TWO, 'q': TWO, 'qq': TWO}
    x = Vr('x', TWO)
    Tc = [[ray(+1, 'l', A_), ray(-1, 'q', A_), ray(-1, 'qq', B_)],
          [ray(+1, 'l', B_), ray(-1, 'q', B_), ray(-1, 'qq', A_)],
          [ray(+1, 'q', x), ray(+1, 'qq', x)], []]
    for VB in (6, 10):
        row = []
        for t in terms(TWO):
            row.append('%s: VTa %s, TFa %s, TFb %s' % (tstr(t), verdict([[ray(-1, 'l', t)]], Tc, TYc, VB),
                                                      xadapt.tfa_verdict([[ray(-1, 'l', t)]], Tc, TYc, VB),
                                                      xadapt.tfb_verdict([[ray(-1, 'l', t)]], Tc, TYc, VB)))
        print('  cyclic test, VB=%d: %s' % (VB, ' | '.join(row)))
    for s in (TWO, THREE):
        TY = {'l': s}
        for t in terms(s):
            it = sorted(instances(t), key=repr)
            if len(it) < 2:
                continue
            c1 = it[0]
            Tt = [[ray(+1, 'l', c), ray(-1, 'q', LCON if c == c1 else RCON)] for c in values(s)] + [[ray(+1, 'q', LCON)]]
            pairs = [([[ray(-1, 'l', c)]], Tt) for c in values(s)] + [([[ray(-1, 'l', t)]], Tt)]
            cmp3(pairs, TY, label='SB-type test at %s for %s' % (sname(s), tstr(t)))

    print('== (e) TFa\'s skel patch ==')
    # (e1) no pad inside an alternative; typing off on both copies of VH's code
    TY = {'o': TWO}
    fam = [X for X in exhaustive(TWO, 2, True, PADS[:2]) if typed(X, TY)]
    fam = [X for X in fam if not any(r[0] == 'P' for st in X for r in st)]
    fam = rng.sample(fam, 2500)
    same = 0
    n = 0
    for X in fam:
        for t in rng.sample(terms(TWO), 2):
            n += 1
            same += xadapt.vh_orig_verdict([[ray(-1, 'o', t)]], X, TY) == xadapt.tfa_patched_untyped_verdict([[ray(-1, 'o', t)]], X, TY)
    print('  (e1) no pad in any alternative: VH unmodified vs TFa patched (typing off): identical verdicts %d of %d' % (same, n))
    # (e2) pads inside alternatives
    out = {'unmodified crashes': 0, 'patched == mine': 0, 'patched == pad-stripped (patched)': 0, 'n': 0}
    for s in (TWO, THREE, Prod(TWO, ONE)):
        TY = {'o': s}
        for G in guard_families(s, 3, True) + guard_families(s, 2, False):
            if len(G) < 2:
                continue
            for p in (pad(LCON), pad(Vr('pz')), pad(Fn('h', Vr('pz')))):
                for k in (0, 1):
                    X = [[ray(+1, 'o', g), p] for g in G] + [[] for _ in range(k)]
                    Xs = [[ray(+1, 'o', g)] for g in G] + [[] for _ in range(k)]
                    for t in terms(s)[:6]:
                        out['n'] += 1
                        M = [[ray(-1, 'o', t)]]
                        u = xadapt.vh_orig_verdict(M, X, TY)
                        out['unmodified crashes'] += u.startswith('crash')
                        pv = xadapt.tfa_verdict(M, X, TY)
                        out['patched == mine'] += (pv == 'pass') == (verdict(M, X, TY) == 'pass')
                        out['patched == pad-stripped (patched)'] += pv == xadapt.tfa_verdict(M, Xs, TY)
    print('  (e2) pads inside alternatives:', out)
    print('total time %.0f s' % (time.time() - t00))


if __name__ == '__main__':
    main()
