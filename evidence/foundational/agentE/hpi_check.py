"""H-PI on the smallest cases, under R0 (library execution, AtMostOnePartner dropped).

Sequents are atomic: each leaf of Gamma is one formula.  Under an all-compound assignment v
(atom i -> X_i o_i X_i, o_i in {T, P}), the leaf l becomes the binary formula
c(l)(lit, lit) at l, with leaves l.l and l.r; c(l) = o_i at a positive leaf, its dual at a
negative one.

Tests of Gamma[v] used here (each leaf's formula gets one test, as in placedTests, a
pretensor):
* c(l) = T (tensor):  the generic adapted test of lit (x) lit, one join star
  [ts l.l(X0), ts l.r(X1)] (adaptedTestWith, joinedUnion: variables renamed apart).
* c(l) = P (par):     the generic adapted test of lit (par) lit, two one-ray stars
  [ts l.l(X0)] + [ts l.r(X1)]; and its two pendant-removed forms [ts l.r(X1)] and
  [ts l.l(X0)].  Membership of the pendant-removed forms: [hand] (removing a one-ray star
  of a test whose ray has at most one partner keeps every member-test union to one class);
  at a positive leaf it is also the pretensor of the empty test of X with a one-ray test.
ts is the test sign: - at a positive leaf, + at a negative one.

Relocation pi_v: a ray s l.d(u) becomes s l(m_d . u), with m_l, m_r distinct constants.
split_v(Phi): each star sigma becomes sigma_l and sigma_r, with each site ray s l(t) moved
to s l.d(t).
"""

import itertools
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from r0diagrams import V, C, dot, classes, describe  # noqa: E402

ML, MR = C('m_l'), C('m_r')
MARK = {'l': ML, 'r': MR}
DUALC = {'T': 'P', 'P': 'T'}


def leaf_conn(leaf, v):
    atom, positive = leaf[1], leaf[2]
    o = v[atom]
    return o if positive else DUALC[o]


def leaf_test_options(leaf, v):
    name, atom, positive = leaf
    ts = -1 if positive else +1
    c = leaf_conn(leaf, v)
    L = (ts, name + '.l', V('X0'))
    R = (ts, name + '.r', V('X1'))
    if c == 'T':
        return [('join', [[L, R]])]
    return [('union', [[L], [R]]), ('r-only', [[R]]), ('l-only', [[L]])]


def relocate(test):
    out = []
    for star in test:
        new = []
        for (s, site, t) in star:
            leaf, d = site.split('.')
            new.append((s, leaf, dot(MARK[d], t)))
        out.append(new)
    return out


def split(phi):
    out = []
    for d in ('l', 'r'):
        for star in phi:
            out.append([(s, site + '.' + d, t) for (s, site, t) in star])
    return out


def assignments(gamma):
    atoms = sorted({leaf[1] for leaf in gamma})
    for combo in itertools.product('TP', repeat=len(atoms)):
        yield dict(zip(atoms, combo))


def tests_of(gamma, v):
    per_leaf = [leaf_test_options(leaf, v) for leaf in gamma]
    for choice in itertools.product(*per_leaf):
        names = [c[0] for c in choice]
        stars = [s for c in choice for s in c[1]]
        yield names, stars


def run(title, gamma, phi, bound, one_variable, show=False, only_covering=False):
    print('=' * 78)
    print(title)
    print('Gamma leaves:', gamma)
    print('Phi:', phi)
    verdict_all = True
    verdict_cov = True
    for v in assignments(gamma):
        for names, test in tests_of(gamma, v):
            covering = all(n in ('join', 'union') for n in names)
            if only_covering and not covering:
                continue
            reloc = relocate(test)
            const = phi + reloc
            found, trunc = classes(const, bound)
            line = 'v=%s tests=%s: relocated classes=%d%s' % (
                ''.join(v[a] for a in sorted(v)), names, len(found),
                ' (bound hit)' if trunc else '')
            if one_variable:
                sconst = split(phi) + test
                sfound, strunc = classes(sconst, bound)
                line += ' | split+T classes=%d%s' % (len(sfound), ' (bound hit)' if strunc else '')
            ok = (len(found) == 1 and not trunc)
            line += '  -> %s' % ('pass' if ok else 'FAIL')
            print(line)
            if show and len(found) <= 6:
                for f in sorted(found):
                    print('     ', describe(const, f))
            verdict_all &= ok
            if covering:
                verdict_cov &= ok
    print('verdict against covering adapted tests: %s' % ('pass' if verdict_cov else 'FAIL'))
    if not only_covering:
        print('verdict against all modelled tests:     %s' % ('pass' if verdict_all else 'FAIL'))


if __name__ == '__main__':
    bound = int(sys.argv[1]) if len(sys.argv) > 1 else 8
    which = sys.argv[2] if len(sys.argv) > 2 else '12345'
    x, y = V('x'), V('y')
    G1 = [('a', 'X', True), ('b', 'X', False)]
    if '1' in which:
        run('1. identity I = [+a(x), -b(x)] at |- X, X^perp', G1,
            [[(+1, 'a', x), (-1, 'b', x)]], bound, True, show=True)
    if '5' in which:
        run('5. unshared wire U = [+a(x), -b(y)] at |- X, X^perp', G1,
            [[(+1, 'a', x), (-1, 'b', y)]], bound, False, show=True)
    G2 = [('a', 'X', True), ('b', 'X', False), ('c', 'Y', True), ('d', 'Y', False)]
    if '2' in which:
        run('2. fused star F = [+a(x), -b(x), +c(y), -d(y)] at |- X, X^perp, Y, Y^perp', G2,
            [[(+1, 'a', x), (-1, 'b', x), (+1, 'c', y), (-1, 'd', y)]], bound, False,
            only_covering=True)
    G3 = [('a', 'X', True), ('b', 'X', False), ('c', 'X', True)]
    if '3' in which:
        run('3. lone-leaf star [+a(x), -b(x), +c(y)] at |- X, X^perp, X', G3,
            [[(+1, 'a', x), (-1, 'b', x), (+1, 'c', y)]], bound, False, only_covering=True)
    G4 = [('a', 'X', True), ('b', 'X', False), ('c', 'X', False)]
    if '4' in which:
        run('4. copying star [+a(x), -b(x), -c(x)] at |- X, X^perp, X^perp', G4,
            [[(+1, 'a', x), (-1, 'b', x), (-1, 'c', x)]], bound, True,
            only_covering=('c' in which))
