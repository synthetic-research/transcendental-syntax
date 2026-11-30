"""VCP check E: CP-A and the candidates in P1b's universe U_c^nd (GC R6), on vcp_core.

A bundle point is a labelled bundle of point stars [-l(t_j)] (one label; duplicates allowed), or an
unlabelled single point.  U(S) is the union of the alternatives' instance sets.  Tests: every
inferred split / single consumer of pairwise non-unifiable guards, every labelled consumer bundle
of 2 or 3 guards (overlaps allowed: GC's nondeterministic splits), each with k = 0 or 1 blank
stars, and a labelled bundle of two blank stars.
 (E1) #classes = [G empty or U(S) meets inst(G)] + k on every pair (F1 with U(S));
 (E2) equal verdict rows iff equal U (so the classes are the nonempty subsets: 2^|V| - 1);
 (E3) isolated classes = singletons; every subset of classes generates iff it contains every
      singleton (types 2 and 3; at 2x2 isolation only);
 (E4) groundness: the ground bundle {a, b} has the generic point's verdict row;
 (E5) multiplicity: {a, a} has two diagrams against ({a}, 0), a has one, both one class;
 (E6) VIF's alternating observer C(c1, c2) at {l, q, r}: a bundle passes iff U(S) does not contain
      both c1 and c2 (so the family {C(c1, c2)} selects the singletons among bundles).
Run: python3 -I mine2/vcp_E_bundles.py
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


def antichains(terms, maxsize):
    n = len(terms)
    nu = [[not unifiable(terms[a], terms[b]) for b in range(n)] for a in range(n)]
    out = []

    def rec(start, cur):
        out.append(tuple(cur))
        if len(cur) == maxsize:
            return
        for j in range(start, n):
            if all(nu[i][j] for i in cur):
                rec(j + 1, cur + [j])
    rec(0, [])
    return out


def run(name, tau, maxb, maxG, ovl_terms, full_subsets):
    t0 = time.time()
    TY = {'l': tau}
    terms = all_terms(tau)
    inst = {t: instances(t) for t in list(terms) + list(ovl_terms)}
    Vals = frozenset(values(tau))
    bundles = [('plain', (t,)) for t in terms]
    for m in range(1, maxb + 1):
        for ms in itertools.combinations_with_replacement(range(len(terms)), m):
            bundles.append(('lab', tuple(terms[i] for i in ms)))
    U_of = {b: frozenset().union(*[inst[t] for t in b[1]]) for b in bundles}
    tests = []
    for G in antichains(terms, maxG):
        for k in (0, 1):
            tests.append(('split', tuple(terms[g] for g in G), k))
    for m in (2, 3):
        for ms in itertools.combinations_with_replacement(range(len(ovl_terms)), m):
            for k in (0, 1):
                tests.append(('lab', tuple(ovl_terms[i] for i in ms), k))
    tests.append(('blankbundle', (), 0))

    def union(b, T, extra_site_test=None):
        if b[0] == 'plain':
            bp = plain([point(b[1][0])])
        else:
            bp = bundle([point(t) for t in b[1]], ['S'] * len(b[1]))
        kind, G, k = T
        if kind == 'split':
            tp = [plain(test_Gk(list(G), k))]
        elif kind == 'lab':
            tp = [bundle([consumer(g) for g in G] + [[] for _ in range(k)],
                         ['T'] * len(G) + [None] * k)]
        else:
            tp = [bundle([[], []], ['Z', 'Z'])]
        return Union([bp] + tp, TY)

    rows = {}
    npairs = 0
    for b in bundles:
        r = 0
        for ti, T in enumerate(tests):
            p, c, d, ov, u = verdict(union(b, T), VB=6)
            kind, G, k = T
            if kind == 'blankbundle':
                pc = 2
            else:
                pc = (1 if (not G or any(U_of[b] & inst[g] for g in G)) else 0) + k
            check(u and not ov and c == pc and p == (pc == 1),
                  '%s: bundle %s vs %s: %s, predicted %d'
                  % (name, [show(t) for t in b[1]], (kind, [show(g) for g in G], k),
                     (p, c, d, ov, u), pc))
            if p:
                r |= 1 << ti
            npairs += 1
        rows[b] = r
    print('%s: %d bundle points, %d tests (splits, overlapping labelled bundles, blank bundle), '
          '%d pairs vs (F1 with U): mismatches %d' % (name, len(bundles), len(tests), npairs,
                                                       len(FAIL)))
    # (E2)
    ok = all((rows[a] == rows[b]) == (U_of[a] == U_of[b]) for a in bundles for b in bundles)
    cls = {}
    for b in bundles:
        cls.setdefault(U_of[b], []).append(b)
    check(ok and len(cls) == 2 ** len(Vals) - 1, '%s: rows equal iff U equal; %d classes'
          % (name, len(cls)))
    # (E3)
    allm = (1 << len(tests)) - 1
    iso_ok = True
    for Uc, members in cls.items():
        Yp = allm
        for b in bundles:
            if U_of[b] != Uc:
                Yp &= rows[b]
        in_cl = (Yp & ~rows[members[0]]) == 0
        if in_cl != (len(Uc) >= 2):
            iso_ok = False
    check(iso_ok, '%s: isolated bundle classes = singletons' % name)
    gen_txt = 'not enumerated'
    if full_subsets:
        keys = list(cls)
        singles = [i for i, Uc in enumerate(keys) if len(Uc) == 1]
        ngen = 0
        gok = True
        for r_ in range(len(keys) + 1):
            for sub in itertools.combinations(range(len(keys)), r_):
                Xp = allm
                for i in sub:
                    Xp &= rows[cls[keys[i]][0]]
                g = bool(sub) and all((Xp & ~rows[b]) == 0 for b in bundles)
                ngen += g
                if g != all(i in sub for i in singles):
                    gok = False
        check(gok, '%s: generating subsets = supersets of the singletons' % name)
        gen_txt = '%d of %d subsets generate, all supersets of the singletons: %s' % (
            ngen, 2 ** len(keys), gok)
    # (E4) groundness
    ground = [b for b in bundles if b[0] == 'lab' and all(not tvars(t) for t in b[1])
              and U_of[b] == Vals]
    full = ('lab', tuple(sorted(Vals, key=show)))      # the ground bundle of all closed values
    if full not in rows:
        r = 0
        for ti, T in enumerate(tests):
            if verdict(union(full, T), VB=6)[0]:
                r |= 1 << ti
        rows[full] = r
        U_of[full] = Vals
        ground.append(full)
    gen_pt = [b for b in bundles if b[0] == 'plain' and U_of[b] == Vals]
    e4 = bool(ground) and all(rows[g] == rows[gen_pt[0]] for g in ground)
    check(e4, '%s: every ground bundle with U = V has the generic point\'s row' % name)
    # (E5) multiplicity
    c = sorted(Vals, key=show)[0]
    r1 = verdict(Union([plain([point(c)]), plain(test_Gk([c], 0))], TY))
    r2 = verdict(Union([bundle([point(c), point(c)], ['S', 'S']), plain(test_Gk([c], 0))], TY))
    check(r1[1] == 1 and r1[2] == 1 and r2[1] == 1 and r2[2] == 2,
          '%s: multiplicity of {c, c} vs c: %s %s' % (name, r1, r2))
    print('   classes %d = 2^%d - 1; isolated = singletons: %s; %s; ground bundles with U = V have '
          'v\'s row: %s; {%s,%s}: %d diagrams, %s: %d, both 1 class;  %.1fs'
          % (len(cls), len(Vals), iso_ok, gen_txt, e4, show(c), show(c), r2[2], show(c), r1[2],
             time.time() - t0))
    return bundles, U_of


def vif_observers(name, tau, bundles, U_of):
    t0 = time.time()
    TYL = {'l': tau, 'q': TWO, 'r': TWO}
    Vals = sorted(values(tau), key=show)
    x = V('x', TWO)
    n_ok = n = 0
    for c1, c2 in itertools.combinations(Vals, 2):
        C = [[(+1, 'l', c1), (-1, 'q', A_), (-1, 'r', B_)],
             [(+1, 'l', c2), (-1, 'q', B_), (-1, 'r', A_)],
             [(+1, 'q', x), (+1, 'r', x)], []]
        for b in bundles:
            if b[0] == 'plain':
                bp = plain([point(b[1][0])])
            else:
                bp = bundle([point(t) for t in b[1]], ['S'] * len(b[1]))
            p, c, d, ov, u = verdict(Union([bp, plain(C)], TYL), VB=8)
            exp = not (c1 in U_of[b] and c2 in U_of[b])
            n += 1
            if p == exp:
                n_ok += 1
            else:
                check(False, '%s: C(%s,%s) vs %s: %s, expected pass %s'
                      % (name, show(c1), show(c2), [show(t) for t in b[1]], (p, c, ov), exp))
    print('   VIF observers C(c1,c2) at {l,q,r}: %d of %d bundle verdicts as predicted '
          '(pass iff U(S) does not contain both);  %.1fs' % (n_ok, n, time.time() - t0))


def main():
    t0 = time.time()
    b2, U2 = run('2', TWO, 3, 9, all_terms(TWO), True)
    vif_observers('2', TWO, b2, U2)
    b3, U3 = run('3', THREE, 3, 9, all_terms(THREE), True)
    vif_observers('3', THREE, b3, U3)
    gt = [t for t in all_terms(prod(TWO, TWO)) if not tvars(t)] + [V('z', prod(TWO, TWO))]
    run('2x2', prod(TWO, TWO), 2, 2, gt, False)
    print('TOTAL MISMATCHES: %d   (%.1fs)' % (len(FAIL), time.time() - t0))
    print('all checks passed' if not FAIL else 'SOME CHECKS FAILED')


if __name__ == '__main__':
    main()
