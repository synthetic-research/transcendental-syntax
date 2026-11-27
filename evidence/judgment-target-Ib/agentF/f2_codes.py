"""Agent F, task F2: code families over contexts of C (evidence only; the proofs are by hand).

1. Predicate codes P_s = [+e(s)], s in Gen(0.Y) = {V, V.W, r.W}, cut with points sigma in C(Y_0, Y_0)
   (term maps x |-> t, t in M(0,0)) and with some points of A outside C.  Acceptance: P o sigma ~E eps.
2. Sort 1: the six generalisations of (l.r).Y against points of C(Y_1, Y_1).
3. Two components: predicates on Y_0 par Y_0 against points Y_0 -> Y_0 par Y_0.
4. The hub test H = [-p_1(l), ..., -p_n(l)] decides acceptance: (P o sigma) _|_ H iff P o sigma ~E eps.
5. Strict reindexing: P o (sigma o tau) = (P o sigma) o tau, up to ~ps.
6. Graph code (K = id, L = r.x): the fibre over sigma, {u typed : L o u ~E sigma}, by bounded search.
7. Separation of two fibres by one universe test.
8. No equality predicate: no member of |- X_0 (x) X_0 (pairs of patterns, up to ~E) accepts exactly
   the diagonal pairs <a, a> on a pool of pairs; one-star candidates are not members.
"""
import itertools
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import kexec as K  # noqa: E402
import k3_morphisms as K3  # noqa: E402
from flib import (V, r_, l_, dot, rx, IDX, relabel, comp, eps, same_E, same_ps, orth, tstr,  # noqa
                  typed_terms, subst_x)

PAT0 = {'V': V('S'), 'V.W': dot(V('S'), V('T')), 'r.W': rx(V('S'))}
LR = dot(l_, r_)
PAT1 = {'V': V('S'), 'V.W': dot(V('S'), V('T')), '(V1.V2).W': dot(dot(V('A'), V('B')), V('T')),
        '(l.V2).W': dot(dot(l_, V('B')), V('T')), '(V1.r).W': dot(dot(V('A'), r_), V('T')),
        '(l.r).W': dot(LR, V('T'))}
PTS0 = {'x': V('x'), 'r.x': rx(V('x')), 'r.(x.x)': rx(dot(V('x'), V('x'))), 'r.l': rx(l_),
        'r.(l.x)': rx(dot(l_, V('x'))), 'r.(r.x)': rx(rx(V('x')))}
PTS1 = {'x': V('x'), '(l.r).x': dot(LR, V('x')), '(l.r).l': dot(LR, l_),
        '(l.r).(x.x)': dot(LR, dot(V('x'), V('x')))}


def point(t, s=None, out='o'):
    return [[('s', 1, 'p', s or V('x')), ('s', -1, out, t)]]


def pred_on(P_stars, P_ins, sig, sig_outs):
    return comp(sig, sig_outs, P_stars, P_ins)


def main():
    print('== 1. predicates on Y_0 against points Y_0 -> Y_0 (acceptance = cut ~E eps) ==')
    epsY = [[('s', 1, 'p', V('u'))]]
    table = {}
    for (np_, s), (nt, t) in itertools.product(PAT0.items(), PTS0.items()):
        res = pred_on([[('s', 1, 'e', s)]], ['e'], point(t), ['o'])
        acc = same_E(res, epsY)
        table[(np_, nt)] = acc
        print('  P_%-4s o %-8s = %-22s accepted: %s' % (np_, nt, K.show(res), acc))
    pred = all(table[(np_, nt)] == (np_ == 'V' or nt != 'x') for (np_, nt) in table)
    print('  prediction "accepted iff s is a variable or t is not the variable x": %s' % pred)
    # points of A outside C (f_z, a partial identity): for comparison only
    for nm, sg in {'f_z': point(V('z')), 'g=r.w|r.w': point(rx(V('w')), rx(V('w')))}.items():
        for np_, s in PAT0.items():
            res = pred_on([[('s', 1, 'e', s)]], ['e'], sg, ['o'])
            print('  P_%-4s o %-10s = %s' % (np_, nm, K.show(res)))

    print('== 2. sort 1: the six generalisations of (l.r).Y against points of C(Y_1, Y_1) ==')
    epsY1 = [[('s', 1, 'p', V('u'))]]
    ok1 = True
    for (np_, s), (nt, t) in itertools.product(PAT1.items(), PTS1.items()):
        res = pred_on([[('s', 1, 'e', s)]], ['e'], point(t), ['o'])
        acc = same_E(res, epsY1)
        exp = (np_ == 'V' or nt != 'x')
        ok1 &= (acc == exp)
        print('  P_%-10s o %-12s accepted: %-5s (predicted %s)' % (np_, nt, acc, exp))
    print('  sort-1 prediction holds on all cases: %s' % ok1)

    print('== 3. two components: predicates [+e1(s1)] + [+e2(s2)] on Y_0 par Y_0 ==')
    ok3 = True
    n3 = 0
    for (n1, s1), (n2, s2) in itertools.product(PAT0.items(), repeat=2):
        P = [[('s', 1, 'e1', s1)], [('s', 1, 'e2', s2)]]
        # points Y_0 -> Y_0 par Y_0 (one star) and Y_0 par Y_0 -> Y_0 par Y_0 (two stars)
        for (na, a), (nb, b) in itertools.product(PTS0.items(), repeat=2):
            sig1 = [[('s', 1, 'p', V('x')), ('s', -1, 'o1', a), ('s', -1, 'o2', b)]]
            res = pred_on(P, ['e1', 'e2'], sig1, ['o1', 'o2'])
            acc = same_E(res, [[('s', 1, 'p', V('u'))]])
            exp = (n1 == 'V' or na != 'x') and (n2 == 'V' or nb != 'x')
            ok3 &= (acc == exp)
            n3 += 1
            sig2 = [[('s', 1, 'p1', V('x')), ('s', -1, 'o1', a)], [('s', 1, 'p2', V('x')), ('s', -1, 'o2', b)]]
            res2 = pred_on(P, ['e1', 'e2'], sig2, ['o1', 'o2'])
            acc2 = same_E(res2, eps(['p1', 'p2']))
            ok3 &= (acc2 == exp)
            n3 += 1
    print('  %d cases; "accepted iff each non-variable pattern meets a non-variable term": %s' % (n3, ok3))

    print('== 4. the hub test decides acceptance ==')
    H1 = [[('s', -1, 'p', l_)]]
    H2 = [[('s', -1, 'p1', l_), ('s', -1, 'p2', l_)]]
    ok4 = True
    n4 = 0
    for (np_, s), (nt, t) in itertools.product(PAT0.items(), PTS0.items()):
        res = pred_on([[('s', 1, 'e', s)]], ['e'], point(t), ['o'])
        ok4 &= (orth(H1, res) == same_E(res, epsY))
        n4 += 1
    for (n1, s1), (n2, s2) in itertools.product(PAT0.items(), repeat=2):
        P = [[('s', 1, 'e1', s1)], [('s', 1, 'e2', s2)]]
        for (na, a), (nb, b) in itertools.product(PTS0.items(), repeat=2):
            sig2 = [[('s', 1, 'p1', V('x')), ('s', -1, 'o1', a)], [('s', 1, 'p2', V('x')), ('s', -1, 'o2', b)]]
            res2 = pred_on(P, ['e1', 'e2'], sig2, ['o1', 'o2'])
            ok4 &= (orth(H2, res2) == same_E(res2, eps(['p1', 'p2'])))
            n4 += 1
    print('  %d cases; (P o sigma) _|_ H  iff  P o sigma ~E eps: %s' % (n4, ok4))
    # the hub is needed: the two separate pendants [-p1(l)] + [-p2(l)] never accept eps of Y par Y
    print('  separate pendants accept eps_{YparY}: %s (two classes)' %
          orth([[('s', -1, 'p1', l_)], [('s', -1, 'p2', l_)]], eps(['p1', 'p2'])))

    print('== 5. strict reindexing of predicate codes ==')
    bad5 = 0
    n5 = 0
    for (np_, s), (nt, t), (nu, u) in itertools.product(PAT0.items(), PTS0.items(), PTS0.items()):
        P = [[('s', 1, 'e', s)]]
        sig = point(t, out='m')                      # sigma : Y -> Y, output m
        tau = point(u, out='n')                      # tau : Y -> Y, output n
        sig_in = relabel(sig, {'p': 'M'})
        st = comp(tau, ['n'], sig_in, ['M'])         # sigma o tau, output m
        lhs = comp(st, ['m'], P, ['e'])              # P o (sigma o tau)
        Ps = comp(sig, ['m'], P, ['e'])              # P o sigma, input p
        rhs = comp(tau, ['n'], relabel(Ps, {'p': 'M'}), ['M'])   # (P o sigma) o tau
        n5 += 1
        if not same_ps(lhs, rhs):
            bad5 += 1
            print('  FAIL', np_, nt, nu, K.show(lhs), K.show(rhs))
    print('  %d cases, failures: %d' % (n5, bad5))

    print('== 6. the graph code (K = id, L = r.x): fibres by bounded search ==')
    us = typed_terms(2)      # elements of M(0,0) with argument depth <= 2
    print('  %d typed candidate terms u' % len(us))
    for nt, t in PTS0.items():
        fib = []
        for u in us:
            Lu = comp(point(u, out='m'), ['m'], [[('s', 1, 'M', V('y')), ('s', -1, 'o', rx(V('y')))]], ['M'])
            if same_E(Lu, point(t)):
                fib.append(tstr(u))
        print('  fibre over %-8s : %s' % (nt, fib))
    # reindexing along tau = r.(x.x): the fibre of A[tau] over tau' (stage Y_0) is
    # {u typed : L o u ~E tau o tau'}; search tau' and u among the typed terms of depth <= 1
    small = typed_terms(1)
    tau = point(rx(dot(V('x'), V('x'))), out='m')
    hits = 0
    for tp in small:
        tpp = point(tp, out='n')
        st = comp(tpp, ['n'], relabel(tau, {'p': 'M'}), ['M'])     # tau o tau'
        for u in small:
            Lu = comp(point(u, out='m'), ['m'],
                      [[('s', 1, 'M', V('y')), ('s', -1, 'o', rx(V('y')))]], ['M'])
            if same_E(Lu, relabel(st, {'m': 'o'})):
                hits += 1
    print('  A[r.(x.x)]: pairs (tau\', u) of typed terms (depth <= 1, %d each) with '
          'r.u ~E r.(x.x) o tau\': %d' % (len(small), hits))

    print('== 7. one universe test separates the fibres of P_r.W over id and over r.x ==')
    Pid = pred_on([[('s', 1, 'e', rx(V('S')))]], ['e'], point(V('x')), ['o'])
    Prx = pred_on([[('s', 1, 'e', rx(V('S')))]], ['e'], point(rx(V('x'))), ['o'])
    T = [[('s', -1, 'p', l_)]]
    print('  P o id = %s, P o r.x = %s; [-p(l)] accepts them: %s, %s' %
          (K.show(Pid), K.show(Prx), orth(T, Pid), orth(T, Prx)))
    # and the two points id and r.x are separated (agent D's test)
    T2 = [[('s', -1, 'p', V('w'))], [('s', 1, 'o', ('f', 'g', ()))]]
    print('  [-p(w)] + [+o(g)] accepts id: %s, r.x: %s' %
          (orth(T2, point(V('x'))), orth(T2, point(rx(V('x'))))))

    print('== 8. no equality predicate on Y_0 par Y_0 ==')
    fam = K3.family(['e1', 'e2'], [], [0, 0], [])
    print('  test family for |- X_0 (x) X_0: %d tests' % len(fam))
    one_star = []
    for (n1, s1), (n2, s2) in itertools.product(PAT0.items(), repeat=2):
        cand = [[('s', 1, 'e1', s1), ('s', 1, 'e2', s2)]]
        one_star.append(K3.is_member(cand, fam))
    cand_shared = [[('s', 1, 'e1', V('S')), ('s', 1, 'e2', V('S'))]]
    print('  one-star candidates that are members: %d of %d; shared-variable star member: %s' %
          (sum(one_star), len(one_star), K3.is_member(cand_shared, fam)))
    pairs = list(itertools.product(PTS0.items(), repeat=2))
    found = []
    for (n1, s1), (n2, s2) in itertools.product(PAT0.items(), repeat=2):
        P = [[('s', 1, 'e1', s1)], [('s', 1, 'e2', s2)]]
        assert K3.is_member(P, fam)
        accepts = []
        for (na, a), (nb, b) in pairs:
            sig1 = [[('s', 1, 'p', V('x')), ('s', -1, 'o1', a), ('s', -1, 'o2', b)]]
            res = pred_on(P, ['e1', 'e2'], sig1, ['o1', 'o2'])
            accepts.append(same_E(res, [[('s', 1, 'p', V('u'))]]))
        diag = [na == nb for (na, _), (nb, _) in pairs]
        if accepts == diag:
            found.append((n1, n2))
    print('  two-star predicates accepting exactly the diagonal pairs: %s' % found)


if __name__ == '__main__':
    main()
