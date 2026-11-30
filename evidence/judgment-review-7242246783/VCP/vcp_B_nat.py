"""VCP check B: Theorem CP-A's ingredients at N and at N x N (bounded families), on vcp_core.

N:   points s^n(0), n <= 6, and s^n(y), n <= 3; guards s^m(0), m <= 5, and s^m(u), m <= 4;
     tests (G, k): every pairwise non-unifiable G with |G| <= 3 and k <= 1, |G| <= 1 with k = 2,
     every complement split G_c (c <= 6) and every exhaustive split {0..m-1, s^m(y)}, m <= 5.
NxN: points pair(p, q), p, q in {0, 1, x, s(x)} with every sharing pattern, and z : NxN;
     guards pair(p, q), p, q in {0, 1, u, s(u)}, the correlated pair(u, u), pair(s(u), u),
     pair(u, s(u)), and the variable; tests: |G| <= 2, k <= 1, plus the complement splits of
     pair(0,0) and pair(1,0).
Checks: (F1) on every pair (instance sets bounded at 12, enough for these depths); the isolation
witnesses: a closed c fails (G_c, 0), which every other point of the family passes; a non-closed
t lies in X_t^pp over the family, X_t = {c0} u {t ^ pi : pi in G_c0}, with X_t disjoint from [t]
(at N x N this covers the correlated points: the claim of (3 => 1) that needs no exactness).
Run: python3 -I mine2/vcp_B_nat.py
"""
import itertools
import os
import sys
import time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from vcp_core import *  # noqa: E402,F403

FAIL = []
NMAX = 12


def check(c, msg):
    if not c:
        FAIL.append(msg)
        print('  MISMATCH: ' + msg)


def inst(t):
    return instances(t, NMAX)


def run(name, tau, pts, guards, extra_G, maxG, kmax_big):
    t0 = time.time()
    TY = {'l': tau}
    ins = {t: inst(t) for t in pts}
    n = len(guards)
    nu = [[not unifiable(guards[a], guards[b]) for b in range(n)] for a in range(n)]
    Gs = []

    def rec(start, cur):
        Gs.append([guards[i] for i in cur])
        if len(cur) == maxG:
            return
        for j in range(start, n):
            if all(nu[i][j] for i in cur):
                rec(j + 1, cur + [j])
    rec(0, [])
    Gs += extra_G
    tests = [(G, k) for G in Gs for k in (0, 1)] + [(G, 2) for G in Gs if len(G) <= kmax_big]
    rows = {}
    npairs = 0

    def row_of(t):
        r = 0
        it = inst(t)
        for ti, (G, k) in enumerate(tests):
            U = Union([plain([point(t)]), plain(test_Gk(G, k))], TY)
            p, c, d, ov, u = verdict(U, VB=6)
            meets = [g for g in G if it & inst(g)]
            pc = (1 if (not G or meets) else 0) + k
            pd = (1 if not G else len(meets)) + k
            check(u and not ov and c == pc and d == pd and p == (pc == 1),
                  '%s: %s vs %s,%d: %s vs predicted %d/%d' % (name, show(t), [show(g) for g in G],
                                                               k, (p, c, d, ov), pc, pd))
            if p:
                r |= 1 << ti
        return r
    for t in pts:
        rows[t] = row_of(t)
        npairs += len(tests)
    print('%s: %d points, %d tests, %d point-test pairs vs (F1): mismatches %d'
          % (name, len(pts), len(tests), npairs, len(FAIL)))
    allm = (1 << len(tests)) - 1
    # closed points: (G_c, 0) separates
    ok_closed = True
    for c in pts:
        if len(tvars(c)) == 0:
            Gc = complement(c, tau)
            ti = tests.index((Gc, 0)) if (Gc, 0) in tests else None
            if ti is None:
                tests.append((Gc, 0))
                for t in pts:
                    U = Union([plain([point(t)]), plain(test_Gk(Gc, 0))], TY)
                    if verdict(U)[0]:
                        rows[t] |= 1 << (len(tests) - 1)
                ti = len(tests) - 1
            others_pass = all((rows[t] >> ti) & 1 for t in pts if ins[t] != ins[c])
            c_fails = not ((rows[c] >> ti) & 1)
            if not (others_pass and c_fails):
                ok_closed = False
    check(ok_closed, '%s: each closed c fails (G_c, 0), which every other point passes' % name)
    # non-closed points: the finite witness
    ok_open = True
    nw = 0
    for t in pts:
        if len(ins[t]) < 2:
            continue
        c0 = sorted(ins[t], key=lambda u: (nat_depth(u), show(u)))[0]
        Gc = complement(c0, tau)
        X = [c0] + [m for m in (mgu_instance(t, g) for g in Gc) if m is not None]
        if any(inst(x) == ins[t] for x in X):
            ok_open = False
        Xp = allm
        for x in X:
            Xp &= rows[x] if x in rows else row_of(x)
        if (Xp & ~rows[t]) != 0:
            ok_open = False
            print('   witness fails at', show(t), [show(x) for x in X])
        nw += 1
    check(ok_open, '%s: every non-closed t lies in X_t^pp, X_t disjoint from [t]' % name)
    print('   closed points isolated by (G_c,0): %s; %d non-closed points in X_t^pp: %s;  %.1fs'
          % (ok_closed, nw, ok_open, time.time() - t0))


def main():
    t0 = time.time()
    y = V('y', 'N')
    u = V('u', 'N')
    ptsN = [num(n) for n in range(7)] + [num(n, y) for n in range(4)]
    guardsN = [num(m) for m in range(6)] + [num(m, u) for m in range(5)]
    extraN = [complement(num(c), 'N') for c in range(7)] + \
             [[num(j) for j in range(m)] + [num(m, V('w', 'N'))] for m in range(6)]
    run('N', 'N', ptsN, guardsN, extraN, 3, 1)
    NN = prod('N', 'N')
    x = V('x', 'N')
    base = [num(0), num(1), None, 'sx']
    pts = set()
    for p in [num(0), num(1), x, S(x)]:
        for q in [num(0), num(1), x, S(x), V('x2', 'N'), S(V('x2', 'N'))]:
            pts.add(canon_term(pair(p, q)))
    pts.add(canon_term(V('z', NN)))
    ptsNN = sorted(pts, key=show)
    gl = []
    for p in [num(0), num(1), u, S(u)]:
        for q in [num(0), num(1), V('u2', 'N'), S(V('u2', 'N'))]:
            gl.append(canon_term(pair(p, q)))
    gl += [canon_term(pair(u, u)), canon_term(pair(S(u), u)), canon_term(pair(u, S(u))),
           canon_term(V('g', NN))]
    extraNN = [complement(pair(num(0), num(0)), NN), complement(pair(num(1), num(0)), NN)]
    run('NxN', NN, ptsNN, gl, extraNN, 2, 1)
    print('TOTAL MISMATCHES: %d   (%.1fs)' % (len(FAIL), time.time() - t0))
    print('all checks passed' if not FAIL else 'SOME CHECKS FAILED')


if __name__ == '__main__':
    main()
