"""Agent D: helpers for I(b1) (evidence only; the results are proved by hand in the report).

Terms and rays follow agent M's evaluator (stellar.py): ('v', name) a variable, ('f', head, args)
an application; ('s', sign, leaf, payload) a site ray, ('p', term) a plain ray. Variables are local
to a star. An *admissible-shaped* constellation over a set of leaves with member signs has exactly
one site ray at each leaf, of the member sign, and possibly plain rays.

What is here:
- one-way matching (instances), canonical forms up to ~E (erase plain rays, rename per star);
- generic ground instances (fresh unary heads 'g0', 'g1', ... applied to the constant l);
- the hub tests of the report (double-link, joint probe, single-leaf probe), and the two
  constructions for the reverse direction (H3 trick, cycle trick).
"""
import itertools
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import stellar as M

V = lambda n: ('v', n)
L_ = ('f', 'l', ())
R_ = ('f', 'r', ())
dot = lambda a, b: ('f', '.', (a, b))
idx0 = R_                                     # indexTerm 0 = r
i_ = lambda t: dot(idx0, t)                    # i.t for i = 0


# ---------------- terms ----------------

def tvars(t, acc=None):
    if acc is None:
        acc = []
    if t[0] == 'v':
        if t[1] not in acc:
            acc.append(t[1])
    else:
        for a in t[2]:
            tvars(a, acc)
    return acc


def subst(t, s):
    if t[0] == 'v':
        return s.get(t[1], t)
    return ('f', t[1], tuple(subst(a, s) for a in t[2]))


def match(pattern, term, s):
    """Extend s so that subst(pattern, s) == term (one-way); False if impossible."""
    if pattern[0] == 'v':
        x = pattern[1]
        if x in s:
            return s[x] == term
        s[x] = term
        return True
    if term[0] == 'v' or pattern[1] != term[1] or len(pattern[2]) != len(term[2]):
        return False
    return all(match(p, q, s) for p, q in zip(pattern[2], term[2]))


def is_instance(terms, patterns):
    """Is the tuple `terms` an instance of the tuple `patterns` (one substitution)?"""
    s = {}
    return all(match(p, t, s) for p, t in zip(patterns, terms))


def unifiable_apart(t, u):
    return M.solvable([(M.scope(t, 0), M.scope(u, 1))])


_fresh = [0]


def generic_ground(terms):
    """A generic ground instance of a tuple: each variable to a distinct fresh ground term."""
    s = {}
    for t in terms:
        for x in tvars(t):
            if x not in s:
                _fresh[0] += 1
                s[x] = ('f', 'g%d' % _fresh[0], (L_,))
    return tuple(subst(t, s) for t in terms)


def fresh_var():
    _fresh[0] += 1
    return V('w%d' % _fresh[0])


# ---------------- admissible-shaped constellations ----------------

def site_rays(star):
    return sorted([r for r in star if r[0] == 's'], key=lambda r: repr(r[2]))


def partition(X):
    return frozenset(frozenset(r[2] for r in st if r[0] == 's') for st in X)


def star_of(X, leaf):
    for k, st in enumerate(X):
        if any(r[0] == 's' and r[2] == leaf for r in st):
            return k
    raise KeyError(leaf)


def tuple_of(star):
    rays = site_rays(star)
    return tuple(r[2] for r in rays), tuple(r[3] for r in rays)


def canon_star(star):
    ren = {}

    def ct(t):
        if t[0] == 'v':
            if t[1] not in ren:
                ren[t[1]] = len(ren)
            return ('v', ren[t[1]])
        return ('f', t[1], tuple(ct(a) for a in t[2]))
    return tuple((repr(r[2]), r[1], ct(r[3])) for r in site_rays(star))


def canonE(X):
    """Canonical form up to ~E for constellations whose stars hold each leaf at most once."""
    return tuple(sorted((canon_star(st) for st in X), key=repr))


def eqE(X, Y):
    return canonE(X) == canonE(Y)


def check_shape(X, signs):
    seen = {}
    for st in X:
        held = [r[2] for r in st if r[0] == 's']
        assert held, 'a star holding no leaf'
        for r in st:
            if r[0] == 's':
                assert r[2] not in seen, 'leaf held twice'
                assert r[1] == signs[r[2]], 'wrong sign'
                seen[r[2]] = True
    assert set(seen) == set(signs), 'missing leaf'


# ---------------- tests ----------------

def hub_test(part, signs, payload=None, hub_leaves=None):
    """The hub test of a partition: one star with one leaf of each block (or `hub_leaves`), and a
    singleton star at every other leaf; test signs; payloads from `payload` (default: fresh
    distinct variables, one per ray)."""
    payload = payload or {}
    if hub_leaves is None:
        hub_leaves = [min(b, key=repr) for b in part]
    hub = [('s', -signs[l], l, payload.get(l, fresh_var())) for l in hub_leaves]
    rest = [[('s', -signs[l], l, payload.get(l, fresh_var()))]
            for l in sorted(signs, key=repr) if l not in hub_leaves]
    return [hub] + rest


def forward_test(X1, X2, signs):
    """The report's construction: returns (T, passer) with passer in {1, 2} the one that passes.
    Requires X1, X2 admissible-shaped over `signs` and not ~E."""
    P1, P2 = partition(X1), partition(X2)
    if P1 != P2:
        # leaves a, b together in X2 and apart in X1: double link for X2, tree for X1
        for b2 in P2:
            for a, b in itertools.combinations(sorted(b2, key=repr), 2):
                if star_of(X1, a) != star_of(X1, b):
                    others = [min(bl, key=repr) for bl in P1 if a not in bl and b not in bl]
                    return hub_test(P1, signs, hub_leaves=[a, b] + others), 1
        raise AssertionError('partitions differ but no pair found')
    for blk in P1:
        k1 = [k for k, st in enumerate(X1) if frozenset(r[2] for r in st if r[0] == 's') == blk][0]
        k2 = [k for k, st in enumerate(X2) if frozenset(r[2] for r in st if r[0] == 's') == blk][0]
        leaves, t1 = tuple_of(X1[k1])
        _, t2 = tuple_of(X2[k2])
        if canon_star(X1[k1]) == canon_star(X2[k2]):
            continue
        # passer: the one whose tuple is not an instance of the other's tuple
        if not is_instance(t2, t1):
            gen, other, passer = t2, t1, 2
        else:
            assert not is_instance(t1, t2)
            gen, other, passer = t1, t2, 1
        s = generic_ground(gen)
        bad = [j for j in range(len(leaves)) if not unifiable_apart(s[j], other[j])]
        if bad:      # single-leaf probe at a leaf where the failing tuple does not unify
            j = bad[0]
            return hub_test(P1, signs, payload={leaves[j]: s[j]}), passer
        return hub_test(P1, signs, payload=dict(zip(leaves, s))), passer   # joint probe
    raise AssertionError('X1 ~E X2')


def reverse_test(X1, X2, signs):
    """A test passed by X2 and failed by X1, for X1, X2 not ~E (the T1 property)."""
    T, passer = forward_test(X1, X2, signs)
    if passer == 2:
        return T, 'forward'
    P1, P2 = partition(X1), partition(X2)
    if P1 != P2:
        T, passer = forward_test(X2, X1, signs)
        assert passer == 1
        return T, 'partition'
    # same partition; X2's tuple t2 is a strict instance of X1's t1 on some star
    for blk in P1:
        k1 = [k for k, st in enumerate(X1) if frozenset(r[2] for r in st if r[0] == 's') == blk][0]
        k2 = [k for k, st in enumerate(X2) if frozenset(r[2] for r in st if r[0] == 's') == blk][0]
        leaves, t1 = tuple_of(X1[k1])
        _, t2 = tuple_of(X2[k2])
        if canon_star(X1[k1]) == canon_star(X2[k2]):
            continue
        assert is_instance(t2, t1) and not is_instance(t1, t2)
        # (a) H3 trick: a leaf where t1_j is not an instance of t2_j
        for j in range(len(leaves)):
            if not is_instance((t1[j],), (t2[j],)):
                base = dict(zip(leaves, generic_ground(t2)))
                T = hub_test(P1, signs, payload=base)
                s2 = generic_ground((t1[j],))[0]
                lf = leaves[j]
                T[0] = T[0] + [('s', signs[lf], lf, s2)]           # extra ray in the hub
                T.append([('s', -signs[lf], lf, s2)])              # its pendant partner
                return T, 'H3'
        # (b) cycle trick on a pair (a, b) with (t1_a, t1_b) not an instance of (t2_a, t2_b)
        for a, b in itertools.combinations(range(len(leaves)), 2):
            if not is_instance((t1[a], t1[b]), (t2[a], t2[b])):
                g = generic_ground(t1)
                q = [('s', -signs[leaves[a]], leaves[a], g[a]),
                     ('s', -signs[leaves[b]], leaves[b], g[b])]
                pend = [[('s', -signs[leaves[j]], leaves[j], g[j])]
                        for j in range(len(leaves)) if j not in (a, b)]
                rest_blocks = [bl for bl in P1 if bl != blk]
                T = [q] + pend
                if rest_blocks:
                    sub_signs = {l: signs[l] for bl in rest_blocks for l in bl}
                    T += hub_test(frozenset(rest_blocks), sub_signs)
                else:
                    T.append([('p', V('blank'))])
                return T, 'cycle'
        raise AssertionError('no witness pair: contradicts the hand argument')
    raise AssertionError('X1 ~E X2')


def verdict(T, X, Lsites):
    ok, V_ = M.orthogonal(Lsites, T, X, cover_degree=3)
    return ok, V_
