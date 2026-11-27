"""Agent J (B4), J3: stable comprehension for p, i.e. pullbacks of p along sigma : D -> B.

Evidence only; the stages and pools are bounded and printed.  A candidate pullback (P; a, b) with
a : P -> D, b : P -> E is checked for commutation and for the universal property: every cone
(tau, u) from a stage S (sigma o tau = p o u) has exactly one mediator m : S -> P in the pool.
 (1) finite stages D in {U, B, E}, with the supply {U, B, E} and with the supply extended by
     finite types P4, P5, P6 (4, 5, 6 constants);
 (2) refutation of every candidate object in a bounded list for sigma = const a : B -> B when the
     supply is {U, B, E} (B par B and its relatives fail at two-leaf stages);
 (3) stage N: sigma = iz, const b and 0->a,1->b,2->a,s^3(x)->b have pullbacks with total space N;
 (4) stage N: sigma = const a has none (bounded refutation of candidate objects N, finite types,
     two-leaf objects).
"""
import itertools
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import rclib as L  # noqa: E402
import msem as M  # noqa: E402

for n in (4, 5, 6):
    L.add_finite('P%d' % n, ['c%d' % i for i in range(n)])

P = M.U('E', 'B', ('a', 'a', 'b'))
PA = M.unary(P)


def check(sigma, P_obj, a, b, stages, cone_kw, med_kw, verbose=False, require_commute=True):
    commutes = M.comp(a, sigma) == M.comp(b, PA)
    if require_commute and not commutes:
        return dict(commutes=False)
    st = dict(commutes=commutes, cones=0, unique=0, none=0, many=0)
    for S in stages:
        taus = M.all_arrows(S, list(sigma.dom), **cone_kw)
        us = M.all_arrows(S, ['E'], **cone_kw)
        meds = M.all_arrows(S, list(P_obj), **med_kw)
        for tau in taus:
            ts = M.comp(tau, sigma)
            for u in us:
                if M.comp(u, PA) != ts:
                    continue
                st['cones'] += 1
                n = sum(1 for m in meds if M.comp(m, a) == tau and M.comp(m, b) == u)
                if n == 1:
                    st['unique'] += 1
                elif n == 0:
                    st['none'] += 1
                    if verbose:
                        print('      no mediator for cone from %s: tau=%s u=%s' % (S, tau, u))
                else:
                    st['many'] += 1
    return st


def finite_pullback(sigma):
    """The canonical pullback of p along sigma : D -> B (D one finite leaf): the finite type of
    size |{(d, e) : sigma(d) = p(e)}|, with its two legs."""
    D = sigma.dom[0]
    pairs = [(d, e) for d in L.FIN[D] for e in L.FIN['E'] if sigma.us[0](d) == P(e)]
    n = len(pairs)
    name = {1: 'U', 2: 'B', 3: 'E'}.get(n, 'P%d' % n)
    a = M.unary(M.U(name, D, tuple(d for d, _ in pairs)))
    b = M.unary(M.U(name, 'E', tuple(e for _, e in pairs)))
    return name, a, b, n


FIN_STAGES = [['U'], ['B'], ['E'], ['U', 'U'], ['U', 'B'], ['B', 'B']]


def part1():
    for D in ('U', 'B', 'E'):
        for sigma in M.all_arrows([D], ['B']):
            name, a, b, n = finite_pullback(sigma)
            st = check(sigma, [name], a, b, FIN_STAGES, {}, {})
            supplied = n <= 3
            print('(1) sigma = %s on %s: |pullback set| = %d, total space %s (%s); %s'
                  % (''.join(sigma.us[0].data), D, n, name,
                     'in the supply {U,B,E}' if supplied else 'needs a supplied type of size %d' % n, st))


def candidates_two_leaf(types):
    return [[s, t] for s in types for t in types]


def part2():
    sigma = M.unary(M.uconst('B', 'B', 'a'))
    cands = [[t] for t in ('U', 'B', 'E')] + candidates_two_leaf(['U', 'B', 'E'])
    stages = [['U'], ['B'], ['U', 'U'], ['B', 'B']]
    tried = good = 0
    for Q in cands:
        for a in M.all_arrows(Q, ['B']):
            for b in M.all_arrows(Q, ['E']):
                if M.comp(a, sigma) != M.comp(b, PA):
                    continue
                tried += 1
                st = check(sigma, Q, a, b, stages, {}, {})
                if st['none'] == 0 and st['many'] == 0:
                    good += 1
                    print('    REPRESENTS?', Q, a, b, st)
    print('(2) sigma = const a : B -> B, supply {U, B, E}: %d commuting candidate squares over the '
          'objects %s; universal at the stages %s: %d'
          % (tried, [' par '.join(q) for q in cands], [' par '.join(s) for s in stages], good))
    # the closest candidate: B par B with both legs on leaf 1/2 resp.
    Q = ['B', 'B']
    a = M.Arr(Q, ['B'], [0], [M.uid('B')])
    b = M.Arr(Q, ['E'], [1], [M.U('B', 'E', ('x', 'y'))])
    print('    B par B, a = pi_1, b = (a->x, b->y) o pi_2: the square commutes in C_c: %s;'
          % (M.comp(a, sigma) == M.comp(b, PA)),
          'yet every cone from a single-leaf stage factors uniquely:',
          check(sigma, Q, a, b, [['U'], ['B'], ['E']], {}, {}, require_commute=False),
          '; from two-leaf stages:', check(sigma, Q, a, b, [['U', 'U'], ['B', 'B']], {}, {},
                                          require_commute=False))


N_STAGES = [['U'], ['B'], ['E'], ['N'], ['U', 'N']]
CONE_KW = dict(kmax=2, vmax=3, jmax=2)
MED_KW = dict(kmax=3, vmax=5, jmax=3)


def part3():
    cases = {
        'iz': (M.U('N', 'B', (1, ('a',), ('c', 'b'))),
               M.U('N', 'N', (2, (0, 0), ('s', 1))), M.U('N', 'E', (2, ('x', 'y'), ('c', 'z')))),
        'const b': (M.U('N', 'B', (0, (), ('c', 'b'))),
                    M.uid('N'), M.U('N', 'E', (0, (), ('c', 'z')))),
        '0->a,1->b,2->a,s^3(x)->b': (M.U('N', 'B', (3, ('a', 'b', 'a'), ('c', 'b'))),
                                     M.U('N', 'N', (5, (0, 0, 1, 2, 2), ('s', 3))),
                                     M.U('N', 'E', (5, ('x', 'y', 'z', 'x', 'y'), ('c', 'z')))),
    }
    for name, (s, ta, ub) in cases.items():
        sigma, a, b = M.unary(s), M.unary(ta), M.unary(ub)
        st = check(sigma, ['N'], a, b, N_STAGES, CONE_KW, MED_KW)
        print('(3) sigma = %s : N -> B, total space N with legs %s, %s: %s' % (name, ta, ub, st))


def part4():
    sigma = M.unary(M.U('N', 'B', (0, (), ('c', 'a'))))
    # single-leaf N: the legs (tau, u) restricted to closed points must biject k |-> (tau(k), u(k))
    # onto N x {x, y}; test on the window n <= 3 with k <= 40
    bad = 0
    tried = 0
    for ta in M.homs('N', 'N', kmax=3, vmax=4, jmax=2):
        for ub in M.homs('N', 'E', kmax=3):
            if M.ucomp(ta, M.U('N', 'B', (0, (), ('c', 'a')))) != M.ucomp(ub, P):
                continue
            tried += 1
            hits = {}
            for k in range(41):
                hits.setdefault((ta(k), ub(k)), []).append(k)
            window = [(n, e) for n in range(4) for e in ('x', 'y')]
            if all(len(hits.get(w, [])) == 1 for w in window):
                bad += 1
                print('    window bijective?', ta, ub)
    print('(4) sigma = const a : N -> B; total space N: %d commuting leg pairs (depth <= 3); '
          'bijective onto {0..3} x {x, y} via k <= 40: %d' % (tried, bad))
    # finite single-leaf objects and two-leaf objects fail already at stage U (or at two-leaf stages)
    tried = good = 0
    for Q in ([[t] for t in ('U', 'B', 'E', 'P4', 'P5', 'P6')] + candidates_two_leaf(['U', 'B', 'N'])):
        for a in M.all_arrows(Q, ['N'], kmax=1, vmax=3, jmax=1):
            for b in M.all_arrows(Q, ['E'], kmax=1):
                if M.comp(a, sigma) != M.comp(b, PA):
                    continue
                tried += 1
                st = check(sigma, Q, a, b, [['U'], ['U', 'U']], dict(kmax=1, vmax=3, jmax=1),
                           dict(kmax=1, vmax=3, jmax=1))
                if st['none'] == 0 and st['many'] == 0:
                    good += 1
    print('    other candidate objects (finite up to 6 constants; two-leaf over U, B, N), bounded legs: '
          '%d commuting squares, universal at stages U and U par U (bounded): %d' % (tried, good))


def main():
    part1()
    part2()
    part3()
    part4()


if __name__ == '__main__':
    main()
