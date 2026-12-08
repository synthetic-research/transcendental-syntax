"""Helpers for agent SPEC's bounded checks, on top of stellar.py (unchanged).

Enriched objects are pairs (L, S): L a list of labelled stars, each a tuple of (value, label)
pairs (plain rays have value == label), and S a list of template rays (the support).
Execution of (L, S) against a context T (plain stars) is `SExec(T + L, nmax, support=S)`:
edges between ports whose labels are Dual, equations on values, and saturation relative to
the labels of T + L and to S (a port whose label is Dual to a template of S is linkable, so it
must be linked; S itself provides no star).
"""
import collections
import itertools
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from stellar import *  # noqa


class SExec(Execution):
    """Execution relative to a support: extra obligations, no extra stars."""

    def __init__(self, stars, nmax, support=(), **kw):
        self.support = list(support)
        super().__init__(stars, nmax, **kw)

    def _partners(self):
        super()._partners()
        for (i, k) in self.ports:
            if self.linkable[(i, k)]:
                continue
            lab = self.stars[i][k][1]
            if any(dual(lab, t, self.sel) for t in self.support):
                self.linkable[(i, k)] = True


def labels_of(L):
    return [r[1] for s in L for r in s]


def colour(r):
    return r[2] if r[0] == 'c' else None


def enrich(psi, P, nmax, **kw):
    """Ex^_P(psi) = (R, Sigma): labelled residuals of the P-classes, full support."""
    ex = Execution(psi, nmax, sel=set(P), **kw)
    R = ex.as_constellation(labelled=True)
    return ex, R, labels_of(psi)


def hide(L, S, A, nmax, **kw):
    """hide_A(L, S): execute the selection A on the labelled constellation, saturation relative
    to S + labels(L); labels kept, values updated; new support S + labels(L)."""
    S2 = list(S) + labels_of(L)
    ex = SExec(L, nmax, support=S2, sel=set(A), **kw)
    return ex, ex.as_constellation(labelled=True), S2


def stubs(templates, z='z'):
    return [((t, t), ray(+1, z), ray(+1, z), ray(-1, z)) for t in templates]


def plain_of(L):
    """Forget labels: every ray's label becomes its value."""
    return [tuple((v, v) for (v, _) in s) for s in L]


# ---------------------------------------------------------------- canonical labelled stars

def _canon_label(l):
    names = {}

    def f(x):
        if x not in names:
            names[x] = len(names)
        return names[x]
    return r_rename(l, f)


def canon_lstar(lstar):
    """A labelled star up to joint renaming of values, independent renaming of each label,
    and permutation of positions."""
    items = [(v, _canon_label(l)) for (v, l) in lstar]
    if len(items) > 7:
        raise ValueError('labelled star too long for brute force')
    best = None
    for perm in itertools.permutations(items):
        names = {}

        def f(x):
            if x not in names:
                names[x] = len(names)
            return names[x]
        key = tuple((r_rename(v, f), l) for (v, l) in perm)
        if best is None or key < best:
            best = key
    return best if best is not None else ()


def lmultiset(L):
    return collections.Counter(canon_lstar(s) for s in L)


def show_lstar(s):
    out = []
    for (v, l) in s:
        if v == l:
            out.append(show_ray(v))
        else:
            out.append('%s{%s}' % (show_ray(v), show_ray(l)))
    return '[' + ', '.join(out) + ']'


# ---------------------------------------------------------------- the gadget K4

def _alpha_equiv(a, b):
    return _canon_label(a) == _canon_label(b)


def gadget(L, start=0):
    """K4 for a labelled constellation: a plain star of values for each star whose values are
    alpha-equivalent to their labels ray by ray; otherwise G = [l_1', ..., l_n', +d(xs)] and
    W = [-d(sigma(xs))], with d fresh per star and sigma matching the labels onto the values."""
    out = []
    n = start
    for s in L:
        if all(_alpha_equiv(v, l) for (v, l) in s):
            out.append(tuple((v, v) for (v, _) in s))
            continue
        d = 'd%d' % n
        n += 1
        g = []
        xs = []
        sigma = {}
        for i, (v, l) in enumerate(s):
            li = r_rename(l, lambda x, i=i: ('g', i, x))
            g.append((li, li))
            # collect the variables of li in order
            def collect(t):
                if t[0] == 'v':
                    if t not in xs:
                        xs.append(t)
                else:
                    for a in t[2]:
                        collect(a)
            if li[0] == 'c':
                for a in li[3]:
                    collect(a)
            else:
                collect(li[1])
            sigma = unify(erase(li), erase(v), sigma)
            assert sigma is not None, 'value is not an instance of its label'
        gd = ray(+1, d, *xs)
        g.append(gd)
        w = ray(-1, d, *[resolve(x, sigma) for x in xs])
        out.append(tuple(g))
        out.append((w,))
    return out


def counts(ex):
    return ex.entries()


def eq_sets(a, b):
    return set(a) == set(b)


def eq_counts(a, b):
    return a == b
