"""VET, claim 6: conservativity (ET's R13) and ET's R5(e).  Engine: vx.py.
(A) DT's copy and discard laws, and D4, under Ex0 and under freezing (VH's pad sorting), for R_c-shaped
    candidates (empty, partial, non-determinate) at 1->2, 2->1, 2->2, <= 2 stars; the empty candidate's
    composites (DT's D2(f) and D3);
(B) R5(e): members out of 0 (a pool of located typed constellations in the universe) composed with RA
    members g under plain Ex0 and under freezing: typed, located, in the universe."""
import itertools
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import vx  # noqa: E402
from vx import V, ONE, ZERO, TWO, THREE, S, P, UNIT, A_, B_  # noqa: E402
from vxlib import R, pad, tests_q, rc_candidates, ra_arrows  # noqa: E402


def ren(X, mp):
    return [tuple(('s', r[1], mp.get(r[2], r[2]), r[3]) if r[0] == 's' else r for r in s) for s in X]


def renv(X, sfx):
    return [tuple(('d', vx.rename_vars(r[1], sfx)) if r[0] == 'd' else ('s', r[1], r[2], vx.rename_vars(r[3], sfx))
                  for r in s) for s in X]


def ex(X, TY, cut, mode):
    try:
        r, _ = vx.execute(X, TY, cut, mode=mode)
        return vx.stars(r)
    except vx.Undefined:
        return None


def copy_sides(f, A, B, mode):
    x = V('xd', B)
    deltaB = [(R(1, 'd', x), R(-1, 'q0', x), R(-1, 'q1', x))]
    K = [(R(1, 'c', V('z', B)), R(-1, 'd', V('z', B)))]
    left = ex(ren(f, {'q': 'c'}) + K + deltaB, {'p': A, 'c': B, 'd': B, 'q0': B, 'q1': B}, ('c', 'd'), mode)
    y = V('xa', A)
    deltaA = [(R(1, 'p', y), R(-1, 'c0', y), R(-1, 'c1', y))]
    K0 = [(R(1, 'c0', V('z0', A)), R(-1, 'd0', V('z0', A)))]
    K1 = [(R(1, 'c1', V('z1', A)), R(-1, 'd1', V('z1', A)))]
    ff = ren(renv(f, 'L'), {'p': 'd0', 'q': 'q0'}) + ren(renv(f, 'R'), {'p': 'd1', 'q': 'q1'})
    right = ex(deltaA + K0 + K1 + ff, {'p': A, 'c0': A, 'c1': A, 'd0': A, 'd1': A, 'q0': B, 'q1': B},
               ('c0', 'c1', 'd0', 'd1'), mode)
    return left, right


def discard_side(f, A, B, mode):
    K = [(R(1, 'c', V('z', B)), R(-1, 'd', V('z', B)))]
    epsB = [(R(1, 'd', V('e', B)),)]
    return ex(ren(f, {'q': 'c'}) + K + epsB, {'p': A, 'c': B, 'd': B}, ('c', 'd'), mode)


def battery_copy(A, B):
    pts = [None] + [(R(-1, 'p', t),) for t in vx.vals(A)] + [(R(-1, 'p', V('gp', A)),)]
    cons0 = [[]] + [[(R(1, 'q0', c),)] for c in vx.vals(B)] + [[(R(1, 'q0', V('w0', B)),)]]
    cons1 = [[]] + [[(R(1, 'q1', c),)] for c in vx.vals(B)] + [[(R(1, 'q1', V('w1', B)),)]]
    out = []
    for pt in pts:
        for c0 in cons0:
            for c1 in cons1:
                for k in (0, 1):
                    T = ([pt] if pt else []) + c0 + c1 + [()] * k
                    out.append(T)
    return out


def battery_discard(A):
    pts = [None] + [(R(-1, 'p', t),) for t in vx.vals(A)] + [(R(-1, 'p', V('gp', A)),)]
    return [([pt] if pt else []) + [()] * k for pt in pts for k in (0, 1, 2)] + [[(pad(),)]]


def eqc(X, Y, TY, bat, pads):
    if X is None or Y is None:
        return None
    return all((vx.verdict(X, T, TY, pads=pads) == 'pass') == (vx.verdict(Y, T, TY, pads=pads) == 'pass') for T in bat)


def total_function(f, A):
    g = vx.graph(f) if f else frozenset()
    return all(sum(1 for (c, d) in g if c == vx.tstr(a)) == 1 for a in vx.vals(A))


def partA():
    st = {'candidates': 0, 'D4_fail_freeze': 0, 'D4_fail_conceal': 0, 'law_verdicts_differ': 0,
          'undefined': 0}
    for A, B in [(ONE, TWO), (TWO, ONE), (TWO, TWO)]:
        TYc = {'p': A, 'q0': B, 'q1': B}
        TYd = {'p': A}
        bc, bd = battery_copy(A, B), battery_discard(A)
        epsA = [(R(1, 'p', V('ea', A)),)]
        for f in rc_candidates(A, B, maxstars=2):
            st['candidates'] += 1
            res = {}
            for mode in ('conceal', 'freeze'):
                l, r = copy_sides(f, A, B, mode)
                d = discard_side(f, A, B, mode)
                cp = eqc(l, r, TYc, bc, 'r00')
                ds = eqc(d, epsA, TYd, bd, 'r00')
                if cp is None or ds is None:
                    st['undefined'] += 1
                    continue
                res[mode] = (cp, ds)
                tf = total_function(f, A)
                if (cp and ds) != tf:
                    st['D4_fail_' + mode] += 1
            if len(res) == 2 and res['conceal'] != res['freeze']:
                st['law_verdicts_differ'] += 1
    print('(A) copy/discard and D4:', st)
    A, B = TWO, TWO
    for mode in ('conceal', 'freeze'):
        l, r = copy_sides([], A, B, mode)
        d = discard_side([], A, B, mode)
        print('  empty candidate at 2->2, %s: delta o empty = %s ; (empty par empty) o delta = %s ; eps o empty = %s'
              % (mode, vx.cstr(l), vx.cstr(r), vx.cstr(d)))
        print('     copy (=c, pads sorted) %s ; ~ps %s ; discard (=c) %s'
              % (eqc(l, r, {'p': A, 'q0': B, 'q1': B}, battery_copy(A, B), 'r00'),
                 vx.ps_form([(s, None) for s in l]) == vx.ps_form([(s, None) for s in r]),
                 eqc(d, [(R(1, 'p', V('ea', A)),)], {'p': A}, battery_discard(A), 'r00')))


def pool0(B):
    ts = vx.terms(B, depth=2)
    rays = [R(s, 'q', vx.rename_vars(t, 'E')) for t in ts for s in (1, -1)]
    stars = [(r,) for r in rays] + [(), (pad(),)] + [tuple(c) for c in itertools.combinations(rays, 2)]
    out = [[]] + [[s] for s in stars] + [[stars[i], stars[j]] for i, j in itertools.combinations(range(len(stars)), 2)]
    return out


def partB():
    st = {'members': 0, 'pairs': 0, 'undefined': 0, 'conceal_typed': 0, 'conceal_universe': 0,
          'freeze_typed_r00': 0, 'freeze_typed_exempt': 0, 'freeze_universe_exempt': 0}
    bad = []
    for B in [ONE, TWO]:
        TY0 = {'p': ZERO, 'q': B}
        mem = [e for e in pool0(B) if vx.verdict(e, [], TY0) not in ('inf', 'h3c', 'untyped', 'overflow')]
        st['members'] += len(mem)
        for C in [ONE, TWO, THREE]:
            gs = [g for g in ra_arrows(B, C, maxstars=2) if g][:4]
            for e in mem:
                for g in gs:
                    st['pairs'] += 1
                    try:
                        r0 = vx.stars(vx.compose(g, e, ZERO, B, C, mode='conceal')[0])
                        r1 = vx.stars(vx.compose(g, e, ZERO, B, C, mode='freeze')[0])
                    except vx.Undefined:
                        st['undefined'] += 1
                        continue
                    TYc = {'p': ZERO, 'q': C}
                    v0 = vx.verdict(r0, [], TYc)
                    st['conceal_typed'] += v0 != 'untyped'
                    st['conceal_universe'] += v0 not in ('inf', 'h3c', 'untyped', 'overflow')
                    if v0 in ('inf', 'h3c', 'untyped', 'overflow') and len(bad) < 5:
                        bad.append((vx.cstr(e), vx.cstr(g), vx.cstr(r0), v0))
                    st['freeze_typed_r00'] += vx.verdict(r1, [], TYc, pads='r00') != 'untyped'
                    v1 = vx.verdict(r1, [], TYc, pads='exempt')
                    st['freeze_typed_exempt'] += v1 != 'untyped'
                    st['freeze_universe_exempt'] += v1 not in ('inf', 'h3c', 'untyped', 'overflow')
    print('(B) closure at 0 (R5(e)):', st)
    for b in bad:
        print('   not in the universe:', b)


partA()
partB()

print('vx verdict counters (overflow counted apart):', vx.STATS)
