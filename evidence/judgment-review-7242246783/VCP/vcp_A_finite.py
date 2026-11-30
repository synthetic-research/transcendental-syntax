"""VCP check A: Theorem CP-A at small finite generated types, on VCP's own executor (vcp_core).

For each type tau:
 (A1) points: every term of T_tau up to renaming (all sharing patterns), with instance sets;
 (A2) tests: EVERY set G of pairwise non-unifiable guards (each guard a term of T_tau, all
      representatives), with k = 0, 1, 2 blank stars; every point-test verdict, class count and
      diagram count is computed by raw diagram enumeration and compared with (F1):
      #classes = [G empty or inst(t) meets inst(G)] + k,  #diagrams = (1 if G empty else
      #{g : t meets g}) + k;
 (A3) raw tests outside that form (random constellations at {l}: two-ray stars, producers, mixed
      signs, unifiable guards, blank stars): no point passes one unless its verdict and count rows
      equal those of some (G, k <= 1);
 (A4) isolation: t in (T - [t])^{perp perp} iff |inst t| >= 2 (bit masks over the (G, k) family);
 (A5) every subset of point classes: it generates T_tau iff it contains every closed class;
 (A6) the class-count order is instance containment; its minimal points are the closed ones;
      the pass/fail preorder is instance-set equality (IF's preorder is discrete);
 (A7) multiplicity: one diagram against every co-point iff closed;
 (A8) the finite witness X_t = {c0} u {t ^ pi : pi in G_c0}: disjoint from [t], t in X_t^{pp};
 (A9) {t}^{pp} = [t] for every point (CP-A3).
Run: python3 -I mine2/vcp_A_finite.py
"""
import itertools
import os
import random
import sys
import time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from vcp_core import *  # noqa: E402,F403

FAIL = []


def check(c, msg):
    if not c:
        FAIL.append(msg)
        print('  MISMATCH: ' + msg)


def antichains(terms):
    """all sets of pairwise non-unifiable terms (as index tuples)"""
    n = len(terms)
    nu = [[not unifiable(terms[a], terms[b]) for b in range(n)] for a in range(n)]
    out = []

    def rec(start, cur):
        out.append(tuple(cur))
        for j in range(start, n):
            if all(nu[i][j] for i in cur):
                rec(j + 1, cur + [j])
    rec(0, [])
    return out


def run_type(name, tau, n_raw=300, kmax=2):
    t0 = time.time()
    TY = {'l': tau}
    pts = all_terms(tau)
    inst = {t: instances(t) for t in pts}
    Vals = values(tau)
    closed = [t for t in pts if len(inst[t]) == 1]
    # (A2) tests
    G_list = antichains(pts)
    tests = [(G, k) for G in G_list for k in range(kmax + 1)]
    rows_pass = {t: 0 for t in pts}
    rows_cnt = {t: [] for t in pts}
    npairs = 0
    for ti, (G, k) in enumerate(tests):
        Gt = [pts[g] for g in G]
        for t in pts:
            U = Union([plain([point(t)]), plain(test_Gk(Gt, k))], TY)
            p, c, d, ov, u = verdict(U, VB=6)
            npairs += 1
            meets = [g for g in Gt if inst[t] & inst[g]]
            pc = (1 if (not Gt or meets) else 0) + k
            pd = (1 if not Gt else len(meets)) + k
            check(u and not ov and c == pc and d == pd and p == (pc == 1),
                  '%s: point %s vs G=%s k=%d: got %s, predicted classes %d diagrams %d'
                  % (name, show(t), [show(g) for g in Gt], k, (p, c, d, ov, u), pc, pd))
            if p:
                rows_pass[t] |= (1 << ti)
            rows_cnt[t].append(c)
    print('%s: %d points (%d closed), %d closed values, %d guard sets, %d tests, %d point-test '
          'pairs vs (F1): mismatches %d' % (name, len(pts), len(closed), len(Vals), len(G_list),
                                              len(tests), npairs, len(FAIL)))
    # (A3) raw tests of other shapes
    rnd = random.Random(1234 + len(name))
    raw_checked = raw_passed = 0
    gk_rows = {}
    for ti, (G, k) in enumerate(tests):
        if k <= 1:
            key = tuple((rows_pass[t] >> ti) & 1 for t in pts) + \
                tuple(rows_cnt[t][ti] for t in pts)
            gk_rows[key] = (G, k)
    for _ in range(n_raw):
        nst = rnd.randint(1, 3)
        T = []
        for _s in range(nst):
            nr = rnd.choice([0, 1, 1, 2, 2])
            st = []
            for _r in range(nr):
                st.append((rnd.choice([+1, -1]), 'l', rename(rnd.choice(pts), 'r%d' % _r)))
            T.append(st)
        row_p, row_c = [], []
        for t in pts:
            U = Union([plain([point(t)]), plain(T)], TY)
            p, c, d, ov, u = verdict(U, VB=6)
            row_p.append(1 if p else 0)
            row_c.append(c if c is not None else -1)
        raw_checked += 1
        if any(row_p):
            raw_passed += 1
            key = tuple(row_p) + tuple(row_c)
            check(key in gk_rows, '%s: raw test %s passed by some point but matches no (G,k)'
                  % (name, T))
    print('   (A3) %d raw tests of other shapes; %d passed by some point, each equal in verdicts '
          'and counts to a (G, k<=1) test' % (raw_checked, raw_passed))
    # classes
    classes = {}
    for t in pts:
        classes.setdefault(inst[t], []).append(t)
    cls = list(classes)
    # (A6, part) equal instance sets <=> equal pass rows (IF's preorder discrete)
    ok = True
    for t in pts:
        for u in pts:
            le = (rows_pass[t] & ~rows_pass[u]) == 0          # every test t passes, u passes
            if le != (inst[t] == inst[u]):
                ok = False
    check(ok, '%s: pass/fail preorder is instance-set equality' % name)
    # (A6) count order, over the tests that some point passes (CP's definition)
    some = [ti for ti in range(len(tests)) if any((rows_pass[w] >> ti) & 1 for w in pts)]
    ok = True
    for t in pts:
        for u in pts:
            le = all(rows_cnt[t][ti] <= rows_cnt[u][ti] for ti in some)
            if le != (inst[t] <= inst[u]):
                ok = False
    minimal = [t for t in pts if not any(inst[u] < inst[t] for u in pts)]
    check(ok, '%s: class-count order = instance containment' % name)
    check(set(minimal) == set(closed), '%s: minimal points = closed points' % name)
    # (A4) isolation
    iso_ok = True
    for t in pts:
        Y = [u for u in pts if inst[u] != inst[t]]
        Yp = -1
        for u in Y:
            Yp &= rows_pass[u]
        if not Y:
            Yp = (1 << len(tests)) - 1
        in_cl = (Yp & ~rows_pass[t]) == 0
        if in_cl != (len(inst[t]) >= 2):
            iso_ok = False
            print('   isolation mismatch at', show(t))
    check(iso_ok, '%s: isolated <=> closed' % name)
    # (A5) generating subsets of classes
    allmask = (1 << len(tests)) - 1
    gen = 0
    gen_ok = True
    closed_cls = [i for i, c in enumerate(cls) if len(c) == 1]
    for r in range(0, len(cls) + 1):
        for sub in itertools.combinations(range(len(cls)), r):
            Xp = allmask
            for i in sub:
                Xp &= rows_pass[classes[cls[i]][0]]
            generates = all((Xp & ~rows_pass[t]) == 0 for t in pts) if sub else False
            if generates:
                gen += 1
            if generates != all(i in sub for i in closed_cls):
                gen_ok = False
    check(gen_ok, '%s: generating sets = supersets of the closed classes' % name)
    print('   classes %d (closed %d); all %d subsets of classes: %d generate, each containing every '
          'closed class: %s' % (len(cls), len(closed_cls), 2 ** len(cls), gen, gen_ok))
    # (A7) multiplicity against co-points
    co = [ti for ti in range(len(tests)) if all((rows_pass[t] >> ti) & 1 for t in pts)]
    mult_ok = True
    for t in pts:
        diag_counts = []
        for ti in co:
            G, k = tests[ti]
            U = Union([plain([point(t)]), plain(test_Gk([pts[g] for g in G], k))], TY)
            diag_counts.append(verdict(U)[2])
        one_everywhere = all(dc == 1 for dc in diag_counts)
        if one_everywhere != (len(inst[t]) == 1):
            mult_ok = False
    check(mult_ok, '%s: one diagram against every co-point iff closed' % name)
    # (A8) the finite witness
    w_ok = True
    for t in pts:
        if len(inst[t]) < 2:
            continue
        c0 = sorted(inst[t], key=show)[0]
        Gc = complement(c0, tau)
        check(frozenset().union(*[instances(g) for g in Gc]) == frozenset(Vals) - {c0} and
              all(not unifiable(g1, g2) for g1, g2 in itertools.combinations(Gc, 2)),
              '%s: complement of %s' % (name, show(c0)))
        X = [c0] + [m for m in (mgu_instance(t, g) for g in Gc) if m is not None]
        Xc = [canon_term(x) for x in X]
        if any(instances(x) == inst[t] for x in Xc):
            w_ok = False
        Xp = allmask
        for x in Xc:
            match = [u for u in pts if u == x]
            if not match:
                w_ok = False
                continue
            Xp &= rows_pass[match[0]]
        if (Xp & ~rows_pass[t]) != 0:
            w_ok = False
    check(w_ok, '%s: finite witness X_t (c0 and the mgu instances) puts t in X_t^pp' % name)
    # (A9) {t}^pp = [t]
    a9 = all(all(((rows_pass[t] & ~rows_pass[u]) == 0) == (inst[u] == inst[t]) for u in pts)
             for t in pts)
    check(a9, '%s: {t}^pp = [t]' % name)
    print('   (A4) isolated = closed: %s; (A6) count order = containment, minimal = closed; '
          '(A7) multiplicity: %s; (A8) witness: %s; (A9): %s;  %.1fs'
          % (iso_ok, mult_ok, w_ok, a9, time.time() - t0))


def main():
    t0 = time.time()
    for name, tau in [('1', '1'), ('2', TWO), ('3', THREE), ('1x2', prod('1', TWO)),
                      ('2+2', summ(TWO, TWO)), ('2x2', prod(TWO, TWO)),
                      ('2+(1x2)', summ(TWO, prod('1', TWO))), ('3x1', prod(THREE, '1'))]:
        run_type(name, tau)
    print('TOTAL MISMATCHES: %d   (%.1fs)' % (len(FAIL), time.time() - t0))
    print('all checks passed' if not FAIL else 'SOME CHECKS FAILED')


if __name__ == '__main__':
    main()
