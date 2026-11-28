"""e7 (conservativity): the P1 results and R_c+ verdicts under the extension.

(A) gcx0's patch changes no verdict on sorts without 0: run with ET_ENGINE=orig (gcx.py as copied) and
    ET_ENGINE=patched (gcx0 over gcx.py), print a digest of the verdict vector of random R_c+ unions;
    the two digests must be equal.
(B) DT's copy and discard laws (D2, D3, D4) for R_c-shaped candidates (partial, empty and
    non-determinate ones included) at inhabited types, computed under R00's freezing (VH's pad
    sorting, as DT) and under Ex0: the classification "copy and discard <=> the graph is a total
    function" is the same in both; the composites differ only for the empty candidate.
(C) GC's sliced composition of members (labelled bundles, non-determinate members included): Ex0_sl
    equals Ex_sl (no dangling cut ray), and the relations compose.
Executors: my execution and vta.py for (B), with gcx0 re-running the Ex0 verdicts; gcx0 for (C).
"""
import hashlib
import itertools
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

ENGINE = os.environ.get('ET_ENGINE', '')


def part_A():
    sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), 'ex'))
    if ENGINE == 'patched':
        import gcx0  # noqa: F401
    import gcx
    import random
    rng = random.Random(5)
    T2, T3, T22 = gcx.TWO, gcx.THREE, gcx.T22
    sorts = [gcx.ONE, T2, T3, T22]

    def rterm(s, depth=0):
        if rng.random() < 0.3:
            return gcx.V('v%d' % rng.randrange(3), s)
        if s == gcx.ONE:
            return gcx.STAR
        if s[0] == '+':
            return gcx.inl(rterm(s[1], depth + 1)) if rng.random() < 0.5 else gcx.inr(rterm(s[2], depth + 1))
        return gcx.pair(rterm(s[1], depth + 1), rterm(s[2], depth + 1))
    out = []
    for _ in range(3000):
        A, B = rng.choice(sorts), rng.choice(sorts)
        TY = {'p': A, 'q': B}
        M = []
        for _ in range(rng.randrange(0, 3)):
            M.append(((+1, 'p', rterm(A)), (-1, 'q', rterm(B))))
        T = []
        if rng.random() < 0.8:
            T.append(((-1, 'p', rterm(A)),))
        for _ in range(rng.randrange(0, 3)):
            T.append(((+1, 'q', rterm(B)),))
        for _ in range(rng.randrange(0, 2)):
            T.append(())
        r = gcx.verdict([(s, None) for s in M], [(s, None) for s in T], TY)
        out.append(str(r))
    print('  engine=%s: %d verdicts, %d pass, %d unknown (Betti >= 2, counted apart); digest %s'
          % (ENGINE, len(out), out.count('True'), out.count('unknown'),
             hashlib.sha256(','.join(out).encode()).hexdigest()[:16]))


def part_B():
    import et
    from et import ONE, TWO, ray, Vr, values
    from e1_ra import candidates

    def delta(A, sites=('p', 'q0', 'q1')):
        if not et.inhabited(A):
            return []
        x = Vr('x', A)
        return [[ray(+1, sites[0], x), ray(-1, sites[1], x), ray(-1, sites[2], x)]]

    def copy_left(f, A, B, mode):
        # delta_B o f : cut f's q with delta_B's input
        fr = et.relabel(f, {'q': 'c'})
        dB = et.relabel(delta(B), {'p': 'd'})
        z = Vr('zK', B)
        X = fr + [[ray(+1, 'c', z), ray(-1, 'd', z)]] + dB
        TY = {'p': A, 'c': B, 'd': B, 'q0': B, 'q1': B}
        R, info = et.execute(X, TY, ('c', 'd'), mode=mode)
        return R

    def copy_right(f, A, B, mode):
        # (f par f) o delta_A : delta_A's outputs cut with two copies of f
        dA = et.relabel(delta(A), {'q0': 'c0', 'q1': 'c1'})
        f0 = et.relabel(f, {'p': 'd0', 'q': 'q0'})
        f1 = et.relabel(f, {'p': 'd1', 'q': 'q1'})
        z0, z1 = Vr('z0', A), Vr('z1', A)
        K = [[ray(+1, 'c0', z0), ray(-1, 'd0', z0)], [ray(+1, 'c1', z1), ray(-1, 'd1', z1)]]
        X = dA + K + f0 + f1
        TY = {'p': A, 'c0': A, 'c1': A, 'd0': A, 'd1': A, 'q0': B, 'q1': B}
        R, info = et.execute(X, TY, ('c0', 'c1', 'd0', 'd1'), mode=mode)
        return R

    def discard(f, A, B, mode):
        fr = et.relabel(f, {'q': 'c'})
        z = Vr('zK', B)
        X = fr + [[ray(+1, 'c', z), ray(-1, 'd', z)]] + [[ray(+1, 'd', Vr('w', B))]]
        TY = {'p': A, 'c': B, 'd': B}
        R, info = et.execute(X, TY, ('c', 'd'), mode=mode)
        return R

    def obs_par(A, B):
        Cs = et.consumer_families(B, 'q0', maxg=2, ks=(0,))
        Ds = et.consumer_families(B, 'q1', maxg=2, ks=(0,))
        out = []
        for c in values(A):
            for C0 in Cs:
                for C1 in Ds:
                    for k in (0, 1):
                        out.append(et.point(c) + C0 + C1 + et.blank(k))
        out += [[], [[]]]
        return out

    def obs_disc(A):
        out = [[], [[]]]
        for c in values(A):
            out += [et.point(c), et.point(c) + [[]]]
        for t in et.terms(A):
            out.append(et.point(t))
        return out
    tot = {'candidates': 0, 'D4_fail_freeze': 0, 'D4_fail_conceal': 0, 'law_verdicts_differ': 0,
           'differ_nonempty': 0, 'gcx_disagree': 0}
    for A, B in [(ONE, TWO), (TWO, ONE), (TWO, TWO)]:
        TYc = {'p': A, 'q0': B, 'q1': B}
        TYd = {'p': A}
        oc = obs_par(A, B)
        od = obs_disc(A)
        epsA = [[ray(+1, 'p', Vr('w', A))]]
        for f in candidates(A, B, 2):
            res = {}
            for mode, pr in (('freeze', True), ('conceal', False)):
                L = et.unlabel(copy_left(f, A, B, mode))
                R = et.unlabel(copy_right(f, A, B, mode))
                Dd = et.unlabel(discard(f, A, B, mode))
                cp = all(et.p_vta(L, T, TYc, pads_r00=pr) == et.p_vta(R, T, TYc, pads_r00=pr) for T in oc)
                dc = all(et.p_vta(Dd, T, TYd, pads_r00=pr) == et.p_vta(epsA, T, TYd) for T in od)
                res[mode] = (cp, dc, et.canon_ps([(s, None) for s in L]) == et.canon_ps([(s, None) for s in R]))
                if mode == 'conceal':
                    cpg = all(et.p_gcx(L, T, TYc) == et.p_gcx(R, T, TYc) for T in oc)
                    dcg = all(et.p_gcx(Dd, T, TYd) == et.p_gcx(epsA, T, TYd) for T in od)
                    if (cpg, dcg) != (cp, dc):
                        tot['gcx_disagree'] = tot.get('gcx_disagree', 0) + 1
            G = et.graph(f)
            total_fn = all(sum(1 for (c2, d) in G if c2 == repr(c)) == 1 for c in values(A))
            key = (A, B)
            tot['candidates'] = tot.get('candidates', 0) + 1
            for mode in ('freeze', 'conceal'):
                cp, dc, _ = res[mode]
                if (cp and dc) != total_fn:
                    tot['D4_fail_' + mode] = tot.get('D4_fail_' + mode, 0) + 1
            if res['freeze'][:2] != res['conceal'][:2]:
                tot['law_verdicts_differ'] = tot.get('law_verdicts_differ', 0) + 1
                if f:
                    tot['differ_nonempty'] = tot.get('differ_nonempty', 0) + 1
            if not f:
                tot['empty: freeze (copy, discard, copy ~ps)'] = res['freeze']
                tot['empty: conceal (copy, discard, copy ~ps)'] = res['conceal']
    print('  %s' % tot)


def part_C():
    import et
    import gcx0
    from et import TWO, THREE, ONE
    from e1_ra import candidates
    rng = et.rng(3)
    tot = dict(pairs=0, raised=0, differ=0, rel_fail=0)
    for A, B, C in [(TWO, TWO, TWO), (ONE, TWO, THREE), (TWO, THREE, TWO), (THREE, TWO, TWO)]:
        F = [et.to_gcx(f) for f in candidates(A, B, 2) if f and et.exhaustive(f, A)]
        G = [et.to_gcx(g) for g in candidates(B, C, 2) if g and et.exhaustive(g, B)]
        for _ in range(150):
            f, g = rng.choice(F), rng.choice(G)
            # labelled f: first compose with the identity, which labels a non-determinate output
            f1, _ = gcx0.compose0(et.to_gcx(et.ident(B)), f, et.g_sort(A), et.g_sort(B), et.g_sort(B),
                                  dangling='conceal')
            tot['pairs'] += 1
            try:
                R1, _ = gcx0.compose0(g, f1, et.g_sort(A), et.g_sort(B), et.g_sort(C), dangling='raise')
            except ValueError:
                tot['raised'] += 1
                continue
            R0, _ = gcx0.compose0(g, f1, et.g_sort(A), et.g_sort(B), et.g_sort(C), dangling='conceal')
            if gcx0.canon_ps(R0) != gcx0.canon_ps(R1):
                tot['differ'] += 1
            want = frozenset((c, e) for (c, d) in gcx0.arrow_rel(f) for (d2, e) in gcx0.arrow_rel(g) if d == d2)
            if gcx0.arrow_rel(R0) != want:
                tot['rel_fail'] += 1
    print('  %s' % tot)


def main():
    if ENGINE:
        part_A()
        return
    print('== (B) DT\'s copy and discard laws under freezing and under Ex0 ==')
    part_B()
    print('== (C) GC\'s sliced composition of members: Ex0_sl = Ex_sl ==')
    part_C()
    import et
    print('  ' + et.stats_line())


if __name__ == '__main__':
    main()
