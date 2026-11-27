"""Agent J (B4), J2: the family of p (p(x) = p(y) = a, p(z) = b) over generalised points.

Evidence only.  Fibre of p over sigma : D -> B at stage D = {u : D -> E | p o u = sigma}.
 (1) exact counts at the finite stages U, B, E, U par U, B par B (semantic model);
 (2) the same counts at the stellar level for the single-leaf finite stages: p o u executed by
     the thesis executor (wired cut), compared with sigma through eta-normal forms;
 (3) the fibres as presheaves on C_c/B: sizes at (Theta, tau) for small Theta;
 (4) stage N, bounded: sections over eventually-constant sigma, as the depth bound grows.
"""
import itertools
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import rclib as L  # noqa: E402
import msem as M  # noqa: E402
from j1_composition import stellar_compose  # noqa: E402

P = M.U('E', 'B', ('a', 'a', 'b'))
PA = M.unary(P)


def fibre(sigma, stage, **kw):
    return [u for u in M.all_arrows(stage, ['E'], **kw) if M.comp(u, PA) == sigma]


def predicted(sigma):
    u = sigma.us[0]
    sizes = {'a': 2, 'b': 1}
    out = 1
    for v in u.data:
        out *= sizes[v]
    return out


def part1():
    for stage in (['U'], ['B'], ['E'], ['U', 'U'], ['B', 'B']):
        rows = []
        for s in M.all_arrows(stage, ['B']):
            f = fibre(s, stage)
            rows.append('%s@%d: %d (pred %d)' % (list(s.us[0].data), s.phi[0], len(f), predicted(s)))
        print('(1) stage %s:' % ' par '.join(stage), '; '.join(rows))


def part2():
    p_rc = L.from_function('E', 'B', {'x': 'a', 'y': 'a', 'z': 'b'})
    for D in ('U', 'B', 'E'):
        counts = []
        for s in M.all_arrows([D], ['B']):
            n = 0
            for u in M.all_arrows([D], ['E']):
                comp, stats = stellar_compose(M.to_rc(u), p_rc)
                assert not stats['cyclic'] and not stats['frozen']
                if M.from_rc(comp) == s:
                    n += 1
            counts.append('%s: %d' % (''.join(s.us[0].data), n))
        print('(2) stage %s, stellar p o u: ' % D + '; '.join(counts))


def part3():
    stage = ['B']
    sigmas = {'const a': M.unary(M.uconst('B', 'B', 'a')), 'const b': M.unary(M.uconst('B', 'B', 'b')),
              'id': M.ident(['B']), 'swap': M.unary(M.U('B', 'B', ('b', 'a')))}
    thetas = [['U'], ['B'], ['E'], ['U', 'U'], ['B', 'E']]
    for name, s in sigmas.items():
        cells = []
        for Th in thetas:
            for tau in M.all_arrows(Th, stage):
                st = M.comp(tau, s)
                n = len(fibre(st, Th))
                cells.append(n)
        print('(3) F_{%s} on C_c/B: sizes over the %d objects (Theta, tau) with Theta in %s: %s'
              % (name, len(cells), [' par '.join(t) for t in thetas], cells))
    # the values at the terminal object (B, id)
    print('(3) at the terminal object (B, id): ' + ', '.join('%s: %d' % (n, len(fibre(s, stage)))
                                                             for n, s in sigmas.items()))


def part4():
    sig = {
        'const a': M.U('N', 'B', (0, (), ('c', 'a'))),
        'const b': M.U('N', 'B', (0, (), ('c', 'b'))),
        'iz (0->a, s(x)->b)': M.U('N', 'B', (1, ('a',), ('c', 'b'))),
        '0->b, s(x)->a': M.U('N', 'B', (1, ('b',), ('c', 'a'))),
        '0->a,1->b,2->a,s^3(x)->b': M.U('N', 'B', (3, ('a', 'b', 'a'), ('c', 'b'))),
    }
    for name, s in sig.items():
        cnt = []
        for kmax in range(0, 6):
            us = M.homs('N', 'E', kmax=kmax)
            cnt.append(sum(1 for u in us if M.ucomp(u, P) == s))
        print('(4) stage N, sigma = %s: sections with depth <= 0..5: %s' % (name, cnt))


def main():
    part1()
    part2()
    part3()
    part4()


if __name__ == '__main__':
    main()
