"""Agent N: further checks on the negative-atom par-comonoids of R00's admissible *-polycategory.

1. Membership against a family of tests (a necessary condition; the hand argument covers all
   tests): delta' at |- X, X^perp, X^perp; eps at |- X; p1, p2 at |- X (x) X, X^perp;
   f = [+0(x), -1(i.x)] at |- X, X^perp.
2. f is a comonoid endomorphism of Y = X^perp different from id, and a test of the universe
   (acceptance by failure) separates f from id.
3. Lemma T fails in the admissible sector: on P3 = Y par (Y par Y) the swap t of the first two
   factors fixes delta'_3 and p3, sends p1 to p2, and is not the identity.
"""
import itertools
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import stellar as M
from comonoid_adm import wired, cf, V

idx = ('f', 'r', ())                    # indexTerm 0
dot = lambda a, b: ('f', '.', (a, b))
l, r = M.colour(0), M.colour(1)
i_ = lambda t: dot(idx, t)
# payloads of tests at a positive leaf (tests of X): plain, unifying with i.Y
TPOS = [i_(l), i_(r), i_(V('W')), V('W'), dot(V('W'), V('U')), i_(i_(l))]
# payloads of members of X (generic): unify with every plain term unifying with i.Y
MGEN = [V('S'), i_(V('Z')), dot(V('Z'), V('Q'))]


def member_against(N, sites, families):
    """N must be orthogonal to every test built from the families (one choice per position)."""
    for choice in itertools.product(*families):
        T = [st for st in choice if st]
        if not M.orthogonal(sites, T, N)[0]:
            return False, T
    return True, None


def main():
    res = []
    d = [[('s', 1, 'in', V('x')), ('s', -1, 'a', V('x')), ('s', -1, 'b', V('x'))]]
    fam_d = [[[('s', -1, 'in', t)] for t in TPOS] + [[]],          # tests of X at 'in'
             [[('s', 1, 'a', s)] for s in MGEN],                      # tests of X^perp: members of X
             [[('s', 1, 'b', s)] for s in MGEN]]
    res.append(('delta\' passes the test family', member_against(d, {'in', 'a', 'b'}, fam_d)[0]))
    e = [[('s', 1, 'e', V('u'))]]
    res.append(('eps passes', member_against(e, {'e'}, [[[('s', -1, 'e', t)] for t in TPOS] + [[]]])[0]))
    p1 = [[('s', 1, 'qa', V('u')), ('s', -1, 'o', V('u'))], [('s', 1, 'qb', V('v'))]]
    p2 = [[('s', 1, 'qb', V('u')), ('s', -1, 'o', V('u'))], [('s', 1, 'qa', V('v'))]]
    fam_p = [[[('s', -1, 'qa', t), ('s', -1, 'qb', t2)] for t in TPOS for t2 in TPOS],
             [[('s', 1, 'o', s)] for s in MGEN]]
    res.append(('p1 passes', member_against(p1, {'qa', 'qb', 'o'}, fam_p)[0]))
    res.append(('p2 passes', member_against(p2, {'qa', 'qb', 'o'}, fam_p)[0]))
    f = [[('s', 1, 'i0', V('x')), ('s', -1, 'i1', i_(V('x')))]]
    fam_f = [[[('s', -1, 'i0', t)] for t in TPOS] + [[]], [[('s', 1, 'i1', s)] for s in MGEN]]
    res.append(('f = [+0(x), -1(i.x)] passes', member_against(f, {'i0', 'i1'}, fam_f)[0]))
    # f is a comonoid morphism: eps o f = eps, delta' o f = (f par f) o delta'
    e1, _ = wired(f, [[('s', 1, 'e', V('u'))]], [('i1', 'e', -1)])
    res.append(('eps o f = eps', cf(e1) == cf([[('s', 1, 'i0', V('u'))]])))
    lhs, _ = wired(f, [[('s', 1, 'in', V('z')), ('s', -1, 'c1', V('z')), ('s', -1, 'c2', V('z'))]],
                   [('i1', 'in', -1)])
    dd = [[('s', 1, 'i0', V('z')), ('s', -1, 'm1', V('z')), ('s', -1, 'm2', V('z'))]]
    s1, _ = wired(dd, [[('s', 1, 'n1', V('x')), ('s', -1, 'c1', i_(V('x')))]], [('m1', 'n1', -1)])
    rhs, _ = wired(s1, [[('s', 1, 'n2', V('x')), ('s', -1, 'c2', i_(V('x')))]], [('m2', 'n2', -1)])
    res.append(('delta\' o f = (f par f) o delta\'', cf(lhs) == cf(rhs)))
    idY = [[('s', 1, 'i0', V('x')), ('s', -1, 'i1', V('x'))]]
    res.append(('f != id up to presentation', cf(f) != cf(idY)))
    T = [[('p', V('blank'))], [('s', -1, 'i0', V('w')), ('s', 1, 'i1', V('w'))]]
    res.append(('blank + [-0(w), +1(w)]: id orthogonal', M.orthogonal({'i0', 'i1'}, T, idY)[0],
                'f orthogonal', M.orthogonal({'i0', 'i1'}, T, f)[0]))
    # Lemma T fails in the admissible sector: P3 = Y par (Y par Y), sites (q1, q2, q3) for P3^perp
    d3 = [[('s', 1, 'in', V('x')), ('s', -1, 'q1', V('x')), ('s', -1, 'q2', V('x')),
           ('s', -1, 'q3', V('x'))]]                                   # Y -> P3

    def proj(k, pre='r'):
        others = [j for j in (1, 2, 3) if j != k]
        return [[('s', 1, pre + '%d' % k, V('u')), ('s', -1, 'o', V('u'))]] + \
               [[('s', 1, pre + '%d' % j, V('v%d' % j))] for j in others]  # P3 -> Y
    tau = [[('s', 1, 'r1', V('a')), ('s', -1, 's2', V('a'))],
           [('s', 1, 'r2', V('b')), ('s', -1, 's1', V('b'))],
           [('s', 1, 'r3', V('c')), ('s', -1, 's3', V('c'))]]        # swap of the first two factors
    ident3 = [[('s', 1, 'r%d' % j, V('w')), ('s', -1, 's%d' % j, V('w'))] for j in (1, 2, 3)]
    cut_q_r = [('q1', 'r1', -1), ('q2', 'r2', -1), ('q3', 'r3', -1)]
    cut_s_r = [('s1', 't1', -1), ('s2', 't2', -1), ('s3', 't3', -1)]
    ren = lambda st, mp: [[('s', ry[1], mp.get(ry[2], ry[2]), ry[3]) for ry in s] for s in st]
    # tau o d3 (cut d3's outputs q against tau's inputs r; outputs at s)
    t_d3, _ = wired(d3, tau, cut_q_r)
    res.append(('tau o delta3 = delta3', cf(t_d3) == cf(ren(d3, {'q1': 's1', 'q2': 's2', 'q3': 's3'}))))
    # p_k o tau: cut tau's outputs s against p_k's inputs r
    p3t, _ = wired(tau, proj(3, 't'), cut_s_r)
    p1t, _ = wired(tau, proj(1, 't'), cut_s_r)
    res.append(('p3 o tau = p3', cf(p3t) == cf(proj(3))))
    res.append(('p1 o tau = p2', cf(p1t) == cf(proj(2))))
    res.append(('tau != id', cf(tau) != cf(ident3)))
    res.append(('p_k o delta3 = id (k=1,2,3)',
                all(cf(wired(d3, proj(k), cut_q_r)[0]) == cf([[('s', 1, 'in', V('x')),
                                                                ('s', -1, 'o', V('x'))]])
                    for k in (1, 2, 3))))
    for row in res:
        print(' ', *row)


if __name__ == '__main__':
    main()
