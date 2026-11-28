"""GC: an independent model of Rel (finite sets and relations), standard library only.  Elements
are strings (printed closed values).  Used as the calibration oracle for Ex_sl: nothing here
knows about stars, diagrams or the pole."""
import itertools


def compose(S, R):
    """S o R (first R, then S)."""
    out = set()
    for (x, y) in R:
        for (y2, z) in S:
            if y == y2:
                out.add((x, z))
    return frozenset(out)


def ident(X):
    return frozenset((x, x) for x in X)


def image(R, U):
    return frozenset(y for (x, y) in R if x in U)


def is_total(R, X):
    return all(any(x == a for (a, _) in R) for x in X)


def fibres(R, X):
    return {x: frozenset(y for (a, y) in R if a == x) for x in X}


def is_function(R, X):
    return all(len(f) == 1 for f in fibres(R, X).values())


def tensor(R, S):
    """R x S on cartesian products (pairs printed 'pair(x,y)')."""
    return frozenset(('pair(%s,%s)' % (x, x2), 'pair(%s,%s)' % (y, y2)) for (x, y) in R for (x2, y2) in S)


def diag(X):
    return frozenset((x, 'pair(%s,%s)' % (x, x)) for x in X)


def bang(X):
    return frozenset((x, '*') for x in X)


def all_total(X, Y):
    """every total relation X -> Y."""
    pairs = [(x, y) for x in X for y in Y]
    out = []
    for bits in itertools.product([0, 1], repeat=len(pairs)):
        R = frozenset(p for p, b in zip(pairs, bits) if b)
        if is_total(R, X):
            out.append(R)
    return out


def nonempty_subsets(X):
    X = list(X)
    out = []
    for bits in itertools.product([0, 1], repeat=len(X)):
        U = frozenset(x for x, b in zip(X, bits) if b)
        if U:
            out.append(U)
    return out
