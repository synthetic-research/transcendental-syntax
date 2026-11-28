"""GC: Ex_sl on vtbnd (VTb's brute enumerator, grouped by shadow) for gcx-format arrows and points."""
import itertools
import gcx as G
import vtbnd as W
import bridge as BR

_c = itertools.count()


def wex(parts, TY, VB=12):
    X, labs, sides = [], [], []
    for C, side in parts:
        s, l = BR.sliced_to_w(C)
        X += s
        labs += [None if a is None else (side, a) for a in l]
        sides += [side] * len(s)
    TYw = {k: BR.ty_to_w(t) for k, t in TY.items()}
    stars, wl, ovf, nd, nc = W.execute_sl(X, sides, labs, TYw, VB=VB)
    return BR.sliced_from_w(stars, wl), dict(overflow=ovf, diagrams=nd, classes=nc)


def wcompose(g, f, A, B, C, VB=12):
    fr = G.relabel_sites(f, {'q': 'c'})
    gr = G.relabel_sites(g, {'p': 'd'})
    z = G.V('zw%d' % next(_c), B)
    K = [(((+1, 'c', z), (-1, 'd', z)), None)]
    TY = {'p': A, 'c': B, 'd': B, 'q': C}
    return wex([(fr, 'f'), (K, 'K'), (gr, 'g')], TY, VB)


def wapply(f, a, A, B, VB=12):
    z = G.V('zw%d' % next(_c), A)
    K = [(((+1, 'pt', z), (-1, 'p', z)), None)]
    TY = {'pt': A, 'p': A, 'q': B}
    return wex([(a, 'a'), (K, 'K'), (f, 'f')], TY, VB)


def ident(A):
    x = G.V('i%d' % next(_c), A)
    return [(((+1, 'p', x), (-1, 'q', x)), None)]
