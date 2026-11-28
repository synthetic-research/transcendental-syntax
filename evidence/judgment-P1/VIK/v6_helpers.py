"""VIK: helpers shared by v6 and v7 (extracted verbatim from v6_k4k5.py)."""
from vikx import *

def expand_nonN(G, outs):
    """expand every non-N variable of guard G (and the outputs) fully; returns list of (G', outs')."""
    res = [(G, outs)]
    while True:
        new, changed = [], False
        for g, os_ in res:
            vs = [(n, s) for n, s in var_occ(g) if s != NAT]
            if not vs:
                new.append((g, os_))
                continue
            changed = True
            n, s = vs[0]
            if s == ONE:
                ims = [STAR]
            elif s[0] == '+':
                ims = [INL(V((n, 'l'), s[1])), INR(V((n, 'r'), s[2]))]
            else:
                ims = [PAIR(V((n, 'a'), s[1]), V((n, 'b'), s[2]))]
            for im in ims:
                new.append((subst(g, {n: im}), [subst(o, {n: im}) for o in os_]))
        res = new
        if not changed:
            return res


def same_function_exact(f, g):
    """f-bar = g-bar for exhaustive determinate presentations (exact, by the term lemma)."""
    for k, (p, t) in enumerate(f):
        for l, (q, s) in enumerate(g):
            pp, tt = rename(p, ('a', k)), rename(t, ('a', k))
            qq, ss = rename(q, ('b', l)), rename(s, ('b', l))
            th = unify([(pp, qq)])
            if th is None:
                continue
            G = resolve(pp, th)
            for G2, (o1, o2) in expand_nonN(G, [resolve(tt, th), resolve(ss, th)]):
                if o1 != o2:
                    return False
    return True


def fibres_symbolic(p, E):
    """per linear N-only cell: constant output m feeds fibre m with |cell|; output s^j(y) feeds
    every fibre n >= j with the size of the cell's other coordinates.  Returns (head, tail)
    with fibre(n) = head.get(n, 0) + tail-part for n >= its start; sizes use 'inf'."""
    cells = []
    for g, t in p:
        for g2, (t2,) in expand_nonN(g, [t]):
            cells.append((g2, t2))
    INF = float('inf')
    contrib = []
    for g, t in cells:
        coords = []

        def walk_(u):
            if u[0] == 'C' and u[1] in ('0', 's'):
                k, w = 0, u
                while w[0] == 'C' and w[1] == 's':
                    k, w = k + 1, w[2][0]
                coords.append(('c', k) if w == ZERO else ('v', w[1], k))
            elif u[0] == 'V':
                coords.append(('v', u[1], 0))
            else:
                for a in u[2]:
                    walk_(a)
        walk_(g)
        k = nat_of(t)
        if k is not None:
            size = 1 if all(c[0] == 'c' for c in coords) else INF
            contrib.append(('const', k, size))
        else:
            j, w = 0, t
            while w[0] == 'C' and w[1] == 's':
                j, w = j + 1, w[2][0]
            yv = w[1]
            a = [c[2] for c in coords if c[0] == 'v' and c[1] == yv][0]
            others = [c for c in coords if not (c[0] == 'v' and c[1] == yv)]
            size = 1 if all(c[0] == 'c' for c in others) else INF
            contrib.append(('tr', j, a, size))
    return contrib


def fibre(contrib, n):
    tot = 0
    for c in contrib:
        if c[0] == 'const':
            tot += c[2] if c[1] == n else 0
        else:
            tot += c[3] if n >= c[1] else 0
    return tot


