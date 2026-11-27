"""Agent J (B4), J4: the family of pred : N -> N (pred 0 = 0, pred s(x) = x).

Evidence only; bounds printed.
 (1) fibres at stages U, B, E: |{u : pred o u = sigma}| against 2^(number of zeros of sigma);
 (2) fibres at stage N (bounded depth): over id (the generic point), s, pred, s o pred, const 1,
     const 0, as the depth bound grows;
 (3) stellar check at stage N of the two sections over the generic point (needs eta-id);
 (4) pullbacks of pred along sigma : N -> N with finitely many zeros (total space N), checked
     against cones from U, B, N, U par N (bounded); along const 0 refuted on a window;
 (5) pullbacks along sigma from finite stages: the total space is a finite type of size
     |D| + #zeros, which must be supplied.
"""
import itertools
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import rclib as L  # noqa: E402
import msem as M  # noqa: E402
import pbcheck as PB  # noqa: E402
from j1_composition import stellar_compose  # noqa: E402

for n in (4, 5, 6):
    L.add_finite('P%d' % n, ['c%d' % i for i in range(n)])

PRED = M.U('N', 'N', (1, (0,), ('s', 0)))
PREDA = M.unary(PRED)


def fibre(sigma, stage, **kw):
    return [u for u in M.all_arrows(stage, ['N'], **kw) if M.comp(u, PREDA) == sigma]


def part1():
    for D in ('U', 'B', 'E'):
        rows = []
        for s in M.all_arrows([D], ['N'], vmax=2):
            n = len(fibre(s, [D], vmax=4))
            zeros = sum(1 for v in s.us[0].data if v == 0)
            rows.append('%s: %d (2^%d)' % (''.join(map(str, s.us[0].data)), n, zeros))
        print('(1) stage %s: ' % D + '; '.join(rows))


def part2():
    sig = {
        'id (generic point)': M.uid('N'),
        's': M.U('N', 'N', (0, (), ('s', 1))),
        'pred': PRED,
        's o pred': M.ucomp(PRED, M.U('N', 'N', (0, (), ('s', 1)))),
        'const 1': M.U('N', 'N', (0, (), ('c', 1))),
        'const 0': M.U('N', 'N', (0, (), ('c', 0))),
    }
    for name, s in sig.items():
        cnt = []
        for kmax in range(0, 5):
            us = M.homs('N', 'N', kmax=kmax, vmax=5, jmax=3)
            cnt.append(sum(1 for u in us if M.ucomp(u, PRED) == s))
        secs = [u for u in M.homs('N', 'N', kmax=2, vmax=5, jmax=3) if M.ucomp(u, PRED) == s]
        print('(2) stage N, sigma = %s %s: sections with depth <= 0..4: %s; at depth <= 2: %s'
              % (name, s, cnt, secs if len(secs) <= 4 else '%d sections' % len(secs)))


def part3():
    pred_rc = L.Arrow(['N'], ['N'], [0], [[(L.Z, {0: L.Z}), (L.S(L.V('x')), {0: L.V('x')})]])
    u1 = L.single('N', 'N', L.S(L.V('x')))
    u2 = L.Arrow(['N'], ['N'], [0], [[(L.Z, {0: L.Z}), (L.S(L.V('x')), {0: L.S(L.S(L.V('x')))})]])
    for name, u in [('u1 = x |-> s(x)', u1), ('u2 = 0 |-> 0, s(x) |-> s(s(x))', u2)]:
        c, stats = stellar_compose(u, pred_rc)
        print('(3) pred o %s = %s ; ~ps-equal to id: %s ; eta-equal to id: %s ; stats %s'
              % (name, c, L.canon_ps(c) == L.canon_ps(L.identity('N')),
                 L.sem(c) == L.sem(L.identity('N')), {k: stats[k] for k in ('correct', 'cyclic', 'frozen')}))


def legs_for(sigma, Lw=60):
    """Enumerate {(m, n) : sigma(m) = pred(n)} in lexicographic order; fit finitely patterned legs."""
    pts = []
    for m in range(Lw):
        v = sigma(m)
        ns = [0, 1] if v == 0 else [v + 1]
        for n in ns:
            pts.append((m, n))
    zeros = [m for m in range(Lw) if sigma(m) == 0]
    Ks = sigma.data[0]
    M0 = max(zeros + [Ks]) + 1
    K = sum(1 for (m, _) in pts if m < M0)
    av = [m for m, _ in pts]
    bv = [n for _, n in pts]
    ta = ('s', av[K])
    tb = ('c', bv[K]) if sigma.data[2][0] == 'c' else ('s', bv[K])
    a = M.U('N', 'N', (K, tuple(av[:K]), ta))
    b = M.U('N', 'N', (K, tuple(bv[:K]), tb))
    for k in range(len(pts) - 5):
        assert (a(k), b(k)) == pts[k], (k, a(k), b(k), pts[k])
    return a, b


def part4():
    stages = [['U'], ['B'], ['N'], ['U', 'N']]
    cone_kw, med_kw = dict(kmax=2, vmax=3, jmax=2), dict(kmax=4, vmax=6, jmax=4)
    sig = {
        'id': M.uid('N'),
        's': M.U('N', 'N', (0, (), ('s', 1))),
        'pred': PRED,
        'const 1': M.U('N', 'N', (0, (), ('c', 1))),
        '0->1, 1->0, s^2(x)->s(x)': M.U('N', 'N', (2, (1, 0), ('s', 1))),
    }
    for name, s in sig.items():
        a, b = legs_for(s)
        st = PB.check(PREDA, M.unary(s), ['N'], M.unary(a), M.unary(b), stages, cone_kw, med_kw)
        print('(4) sigma = %s : N -> N, total space N, legs a = %s, b = %s: %s' % (name, a, b, st))
    # const 0: N x {0, 1} is needed; no finitely patterned pair (a, b) on N is bijective onto it
    s0 = M.U('N', 'N', (0, (), ('c', 0)))
    tried = bij = 0
    for a in M.homs('N', 'N', kmax=3, vmax=4, jmax=2):
        for b in M.homs('N', 'N', kmax=3, vmax=1, jmax=0):
            if M.ucomp(a, s0) != M.ucomp(b, PRED):
                continue
            tried += 1
            hits = {}
            for k in range(41):
                hits.setdefault((a(k), b(k)), []).append(k)
            if all(len(hits.get((m, n), [])) == 1 for m in range(4) for n in (0, 1)):
                bij += 1
    print('(4) sigma = const 0 : N -> N, total space N: %d commuting leg pairs (depth <= 3); '
          'bijective onto {0..3} x {0, 1} via k <= 40: %d' % (tried, bij))


def part5():
    for D in ('U', 'B'):
        for s in M.all_arrows([D], ['N'], vmax=1):
            zeros = sum(1 for v in s.us[0].data if v == 0)
            size = len(L.FIN[D]) + zeros
            name = {1: 'U', 2: 'B', 3: 'E'}.get(size, 'P%d' % size)
            pts = [(d, n) for d in L.FIN[D] for n in range(4) if PRED(n) == s.us[0](d)]
            assert len(pts) == size
            a = M.unary(M.U(name, D, tuple(d for d, _ in pts)))
            b = M.unary(M.U(name, 'N', tuple(n for _, n in pts)))
            st = PB.check(PREDA, s, [name], a, b, [['U'], ['B'], ['U', 'B']], dict(vmax=3), dict(vmax=3))
            print('(5) sigma = %s on %s: total space %s (%d constants): %s'
                  % (''.join(map(str, s.us[0].data)), D, name, size, st))


def main():
    part1()
    part2()
    part3()
    part4()
    part5()


if __name__ == '__main__':
    main()
