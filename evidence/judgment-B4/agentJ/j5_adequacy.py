"""Agent J (B4), J5: the comparison functor Phi from the finite fragment of C_c to FinSet.

Phi(G_1 par ... par G_n) = G_1 x ... x G_n; Phi(phi, (u_k)) = ((c_j)_j |-> (u_k(c_phi(k)))_k).
Evidence only (finite, exhaustive on the listed objects).
 (1) hom-set sizes, image sizes and FinSet sizes: fullness and faithfulness;
 (2) the pullbacks of p along sigma from one- and two-leaf finite stages: universal in C_c
     (bounded stages), and sent by Phi to FinSet pullbacks;
 (3) a non-invertible arrow that Phi inverts: <pi_1, pi_2> : P4 -> B par B, P4 = B x B as one leaf;
 (4) pred: closed-point fibres in C_c and in Set; fibres at finite stages.
"""
import itertools
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import rclib as L  # noqa: E402
import msem as M  # noqa: E402
import pbcheck as PB  # noqa: E402

for n in (4, 5, 6):
    L.add_finite('P%d' % n, ['c%d' % i for i in range(n)])

P = M.U('E', 'B', ('a', 'a', 'b'))
PA = M.unary(P)


def phi_obj(G):
    return list(itertools.product(*[L.FIN[T] for T in G]))


def phi_arr(h):
    return tuple(tuple(h.us[k](c[h.phi[k]]) for k in range(len(h.cod))) for c in phi_obj(h.dom))


def part1():
    objs = [['U'], ['B'], ['E'], ['U', 'U'], ['U', 'B'], ['B', 'B'], ['B', 'E']]
    for G in objs:
        row = []
        for D in objs:
            arrs = M.all_arrows(G, D)
            img = {phi_arr(h) for h in arrs}
            nfs = len(phi_obj(D)) ** len(phi_obj(G))
            row.append('%s:%d/%d/%d%s%s' % (' par '.join(D), len(arrs), len(img), nfs,
                                            '' if len(img) == len(arrs) else ' notfaithful',
                                            '' if len(img) == nfs else ' notfull'))
        print('(1) from %s: ' % ' par '.join(G) + '; '.join(row))


def pullback_of_p(sigma):
    """sigma : D -> B with D a list of finite leaves; replace leaf l = phi(0) by the Sigma-type."""
    D = list(sigma.dom)
    l = sigma.phi[0]
    pairs = [(d, e) for d in L.FIN[D[l]] for e in L.FIN['E'] if sigma.us[0](d) == P(e)]
    n = len(pairs)
    T = {1: 'U', 2: 'B', 3: 'E'}.get(n, 'P%d' % n)
    Pobj = D[:l] + [T] + D[l + 1:]
    us_a = [M.U(T, D[l], tuple(d for d, _ in pairs)) if j == l else M.uid(D[j]) for j in range(len(D))]
    a = M.Arr(Pobj, D, list(range(len(D))), us_a)
    b = M.Arr(Pobj, ['E'], [l], [M.U(T, 'E', tuple(e for _, e in pairs))])
    return Pobj, a, b


def part2():
    stages = [['U'], ['B'], ['U', 'U'], ['U', 'B']]
    for D in (['B'], ['E'], ['B', 'B'], ['B', 'U']):
        for sigma in M.all_arrows(D, ['B']):
            Pobj, a, b = pullback_of_p(sigma)
            st = PB.check(PA, sigma, Pobj, a, b, stages, {}, {})
            # Phi sends it to a FinSet pullback?
            fs = [(dl, e) for dl in phi_obj(D) for e in L.FIN['E']
                  if phi_arr(sigma)[phi_obj(D).index(dl)][0] == P(e)]
            fa, fb = phi_arr(a), phi_arr(b)
            img = sorted((fa[i], fb[i][0]) for i in range(len(phi_obj(Pobj))))
            ok = sorted((tuple(dl), e) for dl, e in fs) == img and len(set(img)) == len(img)
            print('(2) sigma = %s@%d on %s: total space %s: universal %s; Phi(pullback) is the FinSet pullback: %s'
                  % (''.join(sigma.us[0].data), sigma.phi[0] + 1, ' par '.join(D), ' par '.join(Pobj),
                     'yes' if st['commutes'] and st['none'] == st['many'] == 0 else st, ok))


def part3():
    T = 'P4'
    pairs = list(itertools.product(L.FIN['B'], L.FIN['B']))
    p1 = M.U(T, 'B', tuple(x for x, _ in pairs))
    p2 = M.U(T, 'B', tuple(y for _, y in pairs))
    pair = M.Arr([T], ['B', 'B'], [0, 0], [p1, p2])
    inv = [g for g in M.all_arrows(['B', 'B'], [T]) if M.comp(pair, g) == M.ident([T])]
    inv2 = [g for g in M.all_arrows(['B', 'B'], [T]) if M.comp(g, pair) == M.ident(['B', 'B'])]
    img = phi_arr(pair)
    print('(3) <pi_1, pi_2> : P4 (= B x B, one leaf) -> B par B: Phi of it is a bijection: %s; '
          'left inverses in C_c: %d; right inverses: %d' % (len(set(img)) == 4, len(inv), len(inv2)))


def part4():
    PRED = M.U('N', 'N', (1, (0,), ('s', 0)))
    rows = []
    for m in range(5):
        cc = sum(1 for n in range(12) if PRED(n) == m)
        rows.append('%d: %d' % (m, cc))
    print('(4) pred, closed-point fibres in C_c (stage U) and in Set:', '; '.join(rows))
    for D in ('U', 'B', 'E'):
        agree = True
        for s in M.all_arrows([D], ['N'], vmax=2):
            cc = sum(1 for u in M.all_arrows([D], ['N'], vmax=4) if M.comp(u, M.unary(PRED)) == s)
            setcount = 1
            for v in s.us[0].data:
                setcount *= sum(1 for n in range(12) if PRED(n) == v)
            agree = agree and cc == setcount
        print('(4) pred at stage %s: C_c fibres equal the Set fibres for every sigma (values <= 2): %s' % (D, agree))


def main():
    part1()
    part2()
    part3()
    part4()


if __name__ == '__main__':
    main()
