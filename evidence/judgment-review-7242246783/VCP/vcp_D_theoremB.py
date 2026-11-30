"""VCP check D: Theorem CP-B's witnesses and section 4's example, on vcp_core.

For each type tau in {2, 3, 1x2, 2+2, 2x2, 2+(1x2)} (every non-closed point), N (y, s(y), s^2(y),
closed inputs <= 8) and N x N (pair(x,x), pair(x, s x), pair(x, y), closed inputs <= 2):
 f_t = [+i(c1), -k(*)] + sum_{pi in G_c1} [+i(pi), -o(*)] + [+k(*), -o(*)]  at {i:tau, o:1; k:1}
 (D1) f_t against RE's E1.1 clause list: (S2) two rays, one head (+ at i or k), one tail (- at k
      or o), no pads; (S4) heads' guards pairwise non-unifiable per site; (S6) k has a caller;
      (S7) k has a head; and the properties (S3) vars(tail) <= vars(head), exhaustive splits,
      SCT (its call graph has no cycle), totality (every closed input runs to o);
 (D2) [-i(t)] + eps_1, in RE's universe U_c^rec (member = one skeleton vertex), trace shadows:
      exactly 2 classes, with 1 + #{pi met} diagrams;
 (D3) [-i(c)] + T passes for every closed c and T in 1^perp = {empty, [+o(*)], [+o(w)]};
 (D4) !_tau = [+i(x), -o(*)] passes [-i(t)] + eps_1 (so f_t and ! are not =_c under trace
      shadows: section 4's example);
 (D5) p_c = sum_{pi in G_c} [+i(pi), -o(*)]: passes [-i(x)] + T for every point x with
      inst(x) != {c} and every T in 1^perp, fails [-i(c)] + eps_1 with 0 classes;
 (D6) B = 2: the constant-a variant of f_t fails [-i(t)] + eps_2 (2 classes) and passes every
      closed input against five presentations of 2's co-points; p_c with output a likewise.
 (D7) is-even (entry-star form) at {i:N, o:2; k:N}: one class at closed c <= 6; at y, s(y),
      s^2(y) the class count grows with the vertex bound (search anchored at the point, exact
      for saturated diagrams since every star's head needs a caller chain back to the point).
Run: python3 -I mine2/vcp_D_theoremB.py
"""
import itertools
import os
import sys
import time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from vcp_core import *  # noqa: E402,F403

FAIL = []
NMAX = 8


def check(c, msg):
    if not c:
        FAIL.append(msg)
        print('  MISMATCH: ' + msg)


def call_graph_acyclic(stars, K):
    n = len(stars)
    arcs = {a: [] for a in range(n)}
    for a in range(n):
        ta = [r for r in stars[a] if r[0] == -1][0]
        if ta[1] not in K:
            continue
        for b in range(n):
            hb = [r for r in stars[b] if r[0] == +1][0]
            if hb[1] == ta[1] and unifiable(ta[2], hb[2]):
                arcs[a].append(b)
    state = {}

    def dfs(a):
        state[a] = 1
        for b in arcs[a]:
            if state.get(b) == 1 or (b not in state and not dfs(b)):
                return False
        state[a] = 2
        return True
    return all(dfs(a) for a in range(n) if a not in state)


def run_of(stars, c, K, maxlen=50):
    """follow the unique matching head from the input c; return the output payload or None"""
    site, pay = 'i', c
    for _ in range(maxlen):
        m = []
        for st in stars:
            h = [r for r in st if r[0] == +1][0]
            if h[1] == site:
                sb = unify_all([(pay, rename(h[2], 'H'))])
                if sb is not None:
                    m.append((st, sb))
        if len(m) != 1:
            return None
        st, sb = m[0]
        tl = [r for r in st if r[0] == -1][0]
        out = subst(rename(tl[2], 'H'), sb)
        if tl[1] == 'o':
            return out
        site, pay = tl[1], out
    return None


def d1_clauses(f, K, tau):
    U = Union([brec(f, K)], {'i': tau, 'o': '1', 'k': '1'})
    ok = U.brec_ok(0)
    s3 = all(set(tvars([r for r in st if r[0] == -1][0][2])) <=
             set(tvars([r for r in st if r[0] == +1][0][2])) for st in f)
    vals = [c for c in values(tau, NMAX) if nat_depth(c) <= NMAX]
    exh = all(any(unifiable(c, r[2]) for st in f for r in st if r[0] == +1 and r[1] == 'i')
              for c in vals)
    sct = call_graph_acyclic(f, K)
    total = all(run_of(f, c, K) == STAR for c in vals)
    return ok and s3 and exh and sct and total


def theorem_b_at(name, tau, pts):
    TY = {'i': tau, 'o': '1', 'k': '1'}
    w1 = V('w', '1')
    eps1 = [(+1, 'o', w1)]
    co1 = [[], [[(+1, 'o', STAR)]], [eps1]]
    vals = [c for c in values(tau, NMAX)]
    n_ft = 0
    for t in pts:
        it = instances(t, NMAX)
        if len(it) < 2:
            continue
        c1 = sorted(it, key=lambda u: (nat_depth(u), show(u)))[0]
        G = complement(c1, tau)
        f = [[(+1, 'i', c1), (-1, 'k', STAR)]] + [[(+1, 'i', g), (-1, 'o', STAR)] for g in G] + \
            [[(+1, 'k', STAR), (-1, 'o', STAR)]]
        check(d1_clauses(f, ['k'], tau), '%s: f_t clauses at %s' % (name, show(t)))
        U = Union([brec(f, ['k']), plain([point(t, 'i'), eps1])], TY)
        p, c, d, ov, u = verdict(U, VB=8)
        met = sum(1 for g in G if unifiable(t, g))
        check(u and not p and c == 2 and d == 1 + met and not ov,
              '%s: f_t at %s: %s' % (name, show(t), (p, c, d, ov, u)))
        one_inst = [x for x in pts if len(instances(x, NMAX)) == 1]   # closed, ground or not
        for cc in vals + [x for x in one_inst if x not in vals]:
            for T in co1:
                U = Union([brec(f, ['k']), plain([point(cc, 'i')] + T)], TY)
                r = verdict(U, VB=8)
                check(r[0] and r[1] == 1, '%s: f_t at closed %s vs %s: %s' % (name, show(cc), T, r))
        bang = [[(+1, 'i', V('x', tau)), (-1, 'o', STAR)]]
        U = Union([plain(bang), plain([point(t, 'i'), eps1])], TY)
        check(verdict(U)[0], '%s: ! passes [-i(%s)] + eps_1' % (name, show(t)))
        # B = 2 variant
        TY2 = {'i': tau, 'o': TWO, 'k': '1'}
        fa = [[(+1, 'i', c1), (-1, 'k', STAR)]] + [[(+1, 'i', g), (-1, 'o', A_)] for g in G] + \
             [[(+1, 'k', STAR), (-1, 'o', A_)]]
        co2 = [[], [[(+1, 'o', V('w', TWO))]], [[(+1, 'o', A_)], [(+1, 'o', B_)]],
               [[(+1, 'o', inl(V('p', '1')))], [(+1, 'o', inr(V('q', '1')))]],
               [[(+1, 'o', inl(STAR))], [(+1, 'o', inr(V('q', '1')))]]]
        eps2 = [(+1, 'o', V('w', TWO))]
        U = Union([brec(fa, ['k']), plain([point(t, 'i'), eps2])], TY2)
        r = verdict(U, VB=8)
        check(not r[0] and r[1] == 2, '%s: f_t (B=2) at %s: %s' % (name, show(t), r))
        for cc in vals:
            for T in co2:
                U = Union([brec(fa, ['k']), plain([point(cc, 'i')] + T)], TY2)
                r = verdict(U, VB=8)
                check(r[0], '%s: f_t (B=2) at closed %s vs %s: %s' % (name, show(cc), T, r))
        n_ft += 1
    # p_c
    n_pc = 0
    for c0 in vals:
        G = complement(c0, tau)
        if not G:
            continue
        pc = [[(+1, 'i', g), (-1, 'o', STAR)] for g in G]
        for x in pts:
            if instances(x, NMAX) == frozenset([c0]):
                continue
            for T in co1:
                U = Union([plain(pc), plain([point(x, 'i')] + T)], TY)
                r = verdict(U)
                check(r[0], '%s: p_%s at %s vs %s: %s' % (name, show(c0), show(x), T, r))
        U = Union([plain(pc), plain([point(c0, 'i'), eps1])], TY)
        r = verdict(U)
        check(not r[0] and r[1] == 0, '%s: p_%s at itself: %s' % (name, show(c0), r))
        # B = 2: p_c with output a, against five presentations of 2's co-points
        TY2 = {'i': tau, 'o': TWO}
        pca = [[(+1, 'i', g), (-1, 'o', A_)] for g in G]
        co2 = [[], [[(+1, 'o', V('w', TWO))]], [[(+1, 'o', A_)], [(+1, 'o', B_)]],
               [[(+1, 'o', inl(V('p', '1')))], [(+1, 'o', inr(V('q', '1')))]],
               [[(+1, 'o', inl(STAR))], [(+1, 'o', inr(V('q', '1')))]]]
        for x in pts:
            if instances(x, NMAX) == frozenset([c0]):
                continue
            for T in co2:
                r = verdict(Union([plain(pca), plain([point(x, 'i')] + T)], TY2))
                check(r[0], '%s: p_%s (B=2) at %s vs %s: %s' % (name, show(c0), show(x), T, r))
        r = verdict(Union([plain(pca), plain([point(c0, 'i'), [(+1, 'o', V('w', TWO))]])], TY2))
        check(not r[0] and r[1] == 0, '%s: p_%s (B=2) at itself: %s' % (name, show(c0), r))
        n_pc += 1
    print('%s: f_t at %d non-closed points (clauses, 2 classes, closed inputs pass, ! passes, '
          'B=2 variant); p_c for %d closed values; mismatches so far %d'
          % (name, n_ft, n_pc, len(FAIL)))


def is_even_check():
    TY = {'i': 'N', 'o': TWO, 'k': 'N'}
    x, y = V('x', 'N'), V('y', 'N')
    ie = [[(+1, 'i', x), (-1, 'k', x)], [(+1, 'k', num(0)), (-1, 'o', A_)],
          [(+1, 'k', num(1)), (-1, 'o', B_)], [(+1, 'k', num(2, y)), (-1, 'k', y)]]
    eps = [(+1, 'o', V('w', TWO))]
    ok = True
    for c in range(7):
        U = Union([brec(ie, ['k']), plain([point(num(c), 'i'), eps])], TY)
        r = verdict(U, VB=c // 2 + 5, anchors=[len(ie)])
        ok = ok and r[0] and r[1] == 1 and not r[3]
    check(ok, 'is-even: one class, no overflow, at closed c <= 6 (anchored)')
    out = []
    for t in [V('v', 'N'), S(V('v', 'N')), S(S(V('v', 'N')))]:
        cs = []
        for VB in (6, 8, 10, 12):
            U = Union([brec(ie, ['k']), plain([point(t, 'i'), eps])], TY)
            r = verdict(U, VB=VB, anchors=[len(ie)])
            cs.append((VB, r[1], r[3]))
        out.append((show(t), cs))
        check(all(cs[j][1] < cs[j + 1][1] for j in range(3)),
              'is-even at %s: growing class counts %s' % (show(t), cs))
    for s_, cs in out:
        print('   is-even at %-6s (VB, classes, overflow): %s' % (s_, cs))
    # the generic point against every presentation of 2's co-points (CP-R needs only one)
    co2 = [[], [[(+1, 'o', A_)], [(+1, 'o', B_)]],
           [[(+1, 'o', inl(V('p', '1')))], [(+1, 'o', inr(V('q', '1')))]],
           [[(+1, 'o', inl(STAR))], [(+1, 'o', inr(V('q', '1')))]]]
    for T in co2:
        cs = []
        for VB in (6, 8, 10):
            U = Union([brec(ie, ['k']), plain([point(V('v', 'N'), 'i')] + T)], TY)
            r = verdict(U, VB=VB, anchors=[len(ie)])
            cs.append(r[1])
        check(cs[0] >= 2 and cs[0] < cs[1] < cs[2], 'is-even at v vs %s: %s' % (T, cs))
        print('   is-even at v against co-point %-40s classes at VB 6, 8, 10: %s'
              % ([[show(r[2]) for r in st] for st in T], cs))


def main():
    t0 = time.time()
    for name, tau in [('2', TWO), ('3', THREE), ('1x2', prod('1', TWO)), ('2+2', summ(TWO, TWO)),
                      ('2x2', prod(TWO, TWO)), ('2+(1x2)', summ(TWO, prod('1', TWO)))]:
        theorem_b_at(name, tau, all_terms(tau))
    y = V('y', 'N')
    theorem_b_at('N', 'N', [num(n) for n in range(4)] + [num(n, y) for n in range(3)])
    x = V('x', 'N')
    NN = prod('N', 'N')
    ptsNN = [canon_term(pair(x, x)), canon_term(pair(x, S(x))), canon_term(pair(x, V('x2', 'N'))),
             pair(num(0), num(0)), pair(num(1), num(0))]
    global NMAX
    NMAX = 2
    theorem_b_at('NxN', NN, ptsNN)
    NMAX = 8
    is_even_check()
    print('TOTAL MISMATCHES: %d   (%.1fs)' % (len(FAIL), time.time() - t0))
    print('all checks passed' if not FAIL else 'SOME CHECKS FAILED')


if __name__ == '__main__':
    main()
