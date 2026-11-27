"""H-PI on small compound sequents, under R0.

Formulas: ('atom', i), ('neg', i), ('tensor', A, B), ('par', A, B).  A leaf at the address
(k, path) has the site 'k:path' (path a string over l, r).  Under an all-compound v, the
leaf at site s becomes c(s)(lit, lit) with leaves s+'l' and s+'r'.

Tests of Gamma[v] used here:
* the generic adapted test (Completeness.adaptedTestWith with payload X, one fresh variable
  per ray): a leaf of X_i gets [- s(X)], a leaf of X_i^perp gets [+ s(X)]; at a tensor the
  premises' root stars are joined; at a par the stars are kept apart and the switching
  chooses which premise's root star is the root;
* every adapted test with one one-ray star removed (membership: [hand], the pendant-removal
  argument; for a positive atomic formula under a par it is also a pretensor with the empty
  test, as in Checks2.lean).
"""

import itertools
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from r0diagrams import V, C, dot, classes  # noqa: E402

MARK = {'l': C('m_l'), 'r': C('m_r')}
DUALC = {'tensor': 'par', 'par': 'tensor'}


def instantiate(f, v):
    if f[0] == 'atom':
        c = v[f[1]]
        return (c, f, f)
    if f[0] == 'neg':
        c = DUALC[v[f[1]]]
        return (c, f, f)
    return (f[0], instantiate(f[1], v), instantiate(f[2], v))


def pars(f, addr):
    if f[0] in ('atom', 'neg'):
        return []
    here = [addr] if f[0] == 'par' else []
    return here + pars(f[1], addr + 'l') + pars(f[2], addr + 'r')


class Fresh:
    def __init__(self):
        self.n = 0

    def __call__(self):
        self.n += 1
        return V('X%d' % self.n)


def adapted(f, addr, phi, fresh):
    """Return (stars, root index)."""
    if f[0] == 'atom':
        return [[(-1, addr, fresh())]], 0
    if f[0] == 'neg':
        return [[(+1, addr, fresh())]], 0
    sa, ra = adapted(f[1], addr + 'l', phi, fresh)
    sb, rb = adapted(f[2], addr + 'r', phi, fresh)
    if f[0] == 'tensor':
        joined = sa[ra] + sb[rb]
        rest = [s for i, s in enumerate(sa) if i != ra] + [s for i, s in enumerate(sb) if i != rb]
        return [joined] + rest, 0
    stars = sa + sb
    root = ra if phi[addr] == 'l' else len(sa) + rb
    return stars, root


def tests_of(gamma_v):
    """Adapted tests of the placement for every switching, and their pendant removals."""
    par_nodes = []
    for k, f in enumerate(gamma_v):
        par_nodes += pars(f, '%d:' % k)
    seen = set()
    for choice in itertools.product('lr', repeat=len(par_nodes)):
        phi = dict(zip(par_nodes, choice))
        fresh = Fresh()
        stars = []
        for k, f in enumerate(gamma_v):
            s, _ = adapted(f, '%d:' % k, phi, fresh)
            stars += s
        key = tuple(sorted(tuple(sorted((r[0], r[1]) for r in s)) for s in stars))
        if key in seen:
            continue
        seen.add(key)
        yield ('adapted', phi), stars
        for i, s in enumerate(stars):
            if len(s) == 1:
                yield ('minus ' + s[0][1], phi), stars[:i] + stars[i + 1:]


def relocate(stars):
    out = []
    for s in stars:
        new = []
        for (sg, site, t) in s:
            leaf, d = site[:-1], site[-1]
            new.append((sg, leaf, dot(MARK[d], t)))
        out.append(new)
    return out


def split(phi):
    return [[(s, site + d, t) for (s, site, t) in star] for d in 'lr' for star in phi]


def atoms_of(gamma):
    out = set()

    def go(f):
        if f[0] in ('atom', 'neg'):
            out.add(f[1])
        else:
            go(f[1])
            go(f[2])
    for f in gamma:
        go(f)
    return sorted(out)


def run(title, gamma, phi, bound):
    print('=' * 78)
    print(title)
    atoms = atoms_of(gamma)
    worst = None
    for combo in itertools.product(['tensor', 'par'], repeat=len(atoms)):
        v = dict(zip(atoms, combo))
        gv = [instantiate(f, v) for f in gamma]
        for (kind, sw), test in tests_of(gv):
            const = phi + relocate(test)
            found, trunc = classes(const, bound)
            sfound, strunc = classes(split(phi) + test, bound)
            covering = kind == 'adapted'
            print('v=%s %-14s relocated=%d%s split+T=%d%s  %s' % (
                ''.join('T' if v[a] == 'tensor' else 'P' for a in atoms), kind,
                len(found), '+' if trunc else '', len(sfound), '+' if strunc else '',
                'pass' if (len(found) == 1 and not trunc) else 'FAIL'))


if __name__ == '__main__':
    bound = int(sys.argv[1]) if len(sys.argv) > 1 else 10
    x, y = V('x'), V('y')
    # |- X, Y, X^perp (x) Y^perp : delta 0, charge 0; its proof net
    G = [('atom', 0), ('atom', 1), ('tensor', ('neg', 0), ('neg', 1))]
    PN = [[(+1, '0:', x), (-1, '2:l', x)], [(+1, '1:', y), (-1, '2:r', y)]]
    run('proof net at |- X, Y, X^perp (x) Y^perp', G, PN, bound)
    # |- X par X^perp : delta 0, charge 0; its identity
    G2 = [('par', ('atom', 0), ('neg', 0))]
    I2 = [[(+1, '0:l', x), (-1, '0:r', x)]]
    run('identity at |- X par X^perp', G2, I2, bound)
