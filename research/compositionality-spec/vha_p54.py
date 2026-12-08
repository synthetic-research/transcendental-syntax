"""Agent VHA: infinite multiplicities, as growth under a vertex bound.
Run: python3 -I vha_p54.py NMAX

(1) Proposition 5.4's "they are ~ iff exp is injective", only-if direction.
    X = iota(s1 + s2 + Ta + Td), s1 = [+b,-b,+e], s2 = [+b,-b], Ta = [-e,a], Td = [-e,d], all nullary;
    A = {b}, D = {e}.  By hand: every labelled entry of hide_e(hide_b(X)) and of hide_{b,e}(X) is
    [a^i d^j] (i + j >= 0) and has aleph_0 stars on both sides (insert s2's), so the two lists are
    the same up to reindexing (~); yet exp is not injective (the 2-cycle s1 s1 with a, d attached).
    Computed here for the labelled entry [a, d]: the classes on both sides are exactly the
    b-cycles with two s1's and any number of s2's (words s1 s2^i s1 s2^j up to rotation), with Ta
    and Td attached to the two s1's.  The enumeration is restricted to those star multisets, which
    is complete for this entry; N bounds the length of the b-cycle on both sides.
(2) The note's Section 2.5 module Psi = s1 + s2 (b private) against the probe context W_kappa of
    the 2-cycle kappa = s1 s1: probes [-e, m0] + [-e, m1].  The probe entry [m0, m1] has growing
    counts on both sides while exp has fibres of size 2 (non-injectivity invisible on counts).
"""
import collections
import sys
import os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from vha_lib import *  # noqa


class RExec(WExec):
    """WExec restricted to the star multisets accepted by `want` (a predicate on the sorted tuple
    of star indices)."""

    def __init__(self, *a, want=None, **kw):
        self.want = want
        super().__init__(*a, **kw)

    def _multisets(self):
        for m in super()._multisets():
            if self.want is None or self.want(m):
                yield m


def hide_r(L, Sig, A, want, maxv):
    Sig2 = list(Sig) + labels_of(L)
    ex = RExec(L, 99, support=Sig2, sel=set(A), max_vertices=maxv, allow_weightless=True, want=want)
    Lp = [residual_star(c, ('h', i)) for i, c in enumerate(ex.classes)]
    return ex, Lp, Sig2


def stars():
    s1 = (ray(+1, 'b'), ray(-1, 'b'), ray(+1, 'e'))
    s2 = (ray(+1, 'b'), ray(-1, 'b'))
    Ta = (ray(-1, 'e'), neutral(Fn('a')))
    Td = (ray(-1, 'e'), neutral(Fn('d')))
    return s1, s2, Ta, Td


def two_s1(m):
    """b-cycles with exactly two s1 (index 0) and any s2 (index 1)."""
    return m.count(0) == 2 and all(i in (0, 1) for i in m)


def fibre_check(c, pre_count):
    """Is the fibre size 2 exactly when the b-cycle of the union class c has an automorphism
    swapping its two s1's?"""
    bverts = [v for v, l in enumerate(c['labels']) if l in (0, 1)]
    loc = {v: i for i, v in enumerate(bverts)}
    sub = [((loc[p[0]], p[1]), (loc[q[0]], q[1])) for (p, q) in c['matching']
           if p[0] in loc and q[0] in loc]
    auts = automorphisms(tuple(c['labels'][v] for v in bverts), sub)
    s1v = [loc[v] for v in bverts if c['labels'][v] == 0]
    swaps = any(mp[s1v[0]] == s1v[1] for mp in auts)
    return (pre_count == 2) == swaps


def prediction(N):
    pairs = [(i, j) for i in range(N) for j in range(i, N) if i + j + 2 <= N]
    return 2 * len(pairs), sum(1 if i == j else 2 for (i, j) in pairs), len(pairs)


def part1(N):
    s1, s2, Ta, Td = stars()
    L = [s1, s2, Ta, Td]
    # hide_b(X): the b-classes with two s1's, and the singletons Ta, Td
    Yex, Y, SigY = hide_r(L, [], {'b'}, lambda m: two_s1(m) or m in ((2,), (3,)), N)
    # hide_e(hide_b(X)) on [a, d]: one residual vertex with Ta and Td
    Z1ex, Z1, _ = hide_r(Y, SigY, {'e'}, None, 3)
    # hide_{b,e}(X) on [a, d]: two s1's, any s2's, one Ta, one Td
    Z2ex, Z2, _ = hide_r(L, [], {'b', 'e'},
                         lambda m: m.count(0) == 2 and m.count(2) == 1 and m.count(3) == 1, N + 2)
    key = canon_lstar([neutral(Fn('a')), neutral(Fn('d'))])
    n1 = sum(1 for s in Z1 if canon_lstar(s) == key)
    n2 = sum(1 for s in Z2 if canon_lstar(s) == key)
    image = {}
    for si, d in enumerate(Z1ex.classes):
        if d['lentry'] != key:
            continue
        labs, edges, _ = expand(d, Yex, len(Y), len(L), list(Y))
        k2, _ = canon_diagram(labs, edges)
        image[si] = Z2ex.bykey.get(k2)
    fib = collections.defaultdict(list)
    for si, ui in image.items():
        fib[ui].append(si)
    sizes = collections.Counter(len(v) for k, v in fib.items() if k is not None)
    missing = len(fib.get(None, []))
    onto = set(k for k in fib if k is not None) == set(
        ui for ui, c in enumerate(Z2ex.classes) if c['lentry'] == key)
    sym = all(fibre_check(Z2ex.classes[ui], len(pre)) for ui, pre in fib.items() if ui is not None)
    p1, p2, nw = prediction(N)
    print('(1) N = %d (b-cycles of at most N stars): words with two s1: %d' % (N, nw))
    print('    labelled entry [a, d]: hide_e(hide_b(X)) has %d, hide_{b,e}(X) has %d; '
          'by hand %d and %d' % (n1, n2, p1, p2))
    print('    exp over [a, d]: onto %s, fibre sizes %s, images outside the enumeration %d; '
          'fibre 2 exactly when a rotation swaps the two s1: %s'
          % (onto, dict(sorted(sizes.items())), missing, sym))
    sys.stdout.flush()


def part2(N):
    s1, s2, _, _ = stars()
    L = [s1, s2]
    Yex, Y, SigY = hide_r(L, [], {'b'}, two_s1, N)
    pr = lambda nm: (ray(-1, 'e'), neutral(Fn(nm)))  # noqa
    W = [pr('m0'), pr('m1')]
    nL = len(L)
    U = RExec(L + W, 99, support=[], max_vertices=N + 2, allow_weightless=True,
              want=lambda m: m.count(0) == 2 and m.count(2) == 1 and m.count(3) == 1)
    nY = len(Y)
    Sx = RExec(list(Y) + W, 99, support=SigY, max_vertices=3, allow_weightless=True,
               want=lambda m: m.count(nY) == 1 and m.count(nY + 1) == 1)
    key = canon_star2([neutral(Fn('m0'))[0], neutral(Fn('m1'))[0]])
    image = {}
    for si, d in enumerate(Sx.classes):
        if d['entry'] != key:
            continue
        labs, edges, _ = expand(d, Yex, nY, nL, list(Y) + W)
        k2, _ = canon_diagram(labs, edges)
        image[si] = U.bykey.get(k2)
    fib = collections.defaultdict(list)
    for si, ui in image.items():
        fib[ui].append(si)
    sizes = collections.Counter(len(v) for k, v in fib.items() if k is not None)
    p1, p2, nw = prediction(N)
    print('(2) N = %d: probe entry [m0, m1]: hidden %d, union %d; by hand %d and %d; '
          'fibre sizes %s, images outside the enumeration %d'
          % (N, Sx.entries().get(key, 0), U.entries().get(key, 0), p1, p2,
             dict(sorted(sizes.items())), len(fib.get(None, []))))
    sys.stdout.flush()


if __name__ == '__main__':
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 6
    for n in range(2, N + 1):
        part1(n)
    for n in range(2, N + 1):
        part2(n)
