"""VGC: translation between my vgx format and GC's gcx format (gcx imported from my copy gc_copy/),
and VTb's vtb format (gc_copy/ref/vtb_orig.py, imported as a module from my copy)."""
import os
import sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, 'gc_copy'))
sys.path.insert(0, os.path.join(HERE, 'gc_copy', 'ref'))
import vgx as X
import gcx as G


def ty_to_g(t):
    if t == X.ONE:
        return G.ONE
    return ('+' if t[0] == 'S' else 'x', ty_to_g(t[1]), ty_to_g(t[2]))


def ty_from_g(t):
    if t == G.ONE:
        return X.ONE
    return ('S' if t[0] == '+' else 'P', ty_from_g(t[1]), ty_from_g(t[2]))


def term_to_g(t):
    if t[0] == 'var':
        return ('v', t[1], ty_to_g(t[2]))
    return ('c', t[1], tuple(term_to_g(x) for x in t[2]))


def term_from_g(t):
    if t[0] == 'v':
        return ('var', t[1], ty_from_g(t[2]))
    return ('fn', t[1], tuple(term_from_g(x) for x in t[2]))


def c_to_g(C):
    return [(tuple((r[0], r[1], term_to_g(r[2])) for r in st), lab) for st, lab in C]


def c_from_g(C):
    return [(tuple((r[0], r[1], term_from_g(r[2])) for r in st), lab) for st, lab in C]


def TY_to_g(TY):
    return {k: ty_to_g(v) for k, v in TY.items()}


def TY_from_g(TY):
    return {k: ty_from_g(v) for k, v in TY.items()}


# ---- VTb's unmodified executor (labels unsupported) ----
import vtb_orig as W


def ty_to_w(t):
    if t == X.ONE:
        return W.ONE
    return ('+' if t[0] == 'S' else '*', ty_to_w(t[1]), ty_to_w(t[2]))


def term_to_w(t):
    if t[0] == 'var':
        return ('V', t[1], ty_to_w(t[2]))
    return ('F', t[1], tuple(term_to_w(x) for x in t[2]))


def c_to_w(C):
    assert all(lab is None for _, lab in C), 'vtb_orig has no labels'
    return [[('ray', r[0], r[1], term_to_w(r[2])) for r in st] for st, lab in C]


def vtb_verdict(M, T, TY, method='cover', K=4, VB=8):
    res, info = W.verdict(c_to_w(M), c_to_w(T), {k: ty_to_w(v) for k, v in TY.items()},
                          method=method, K=K, VB=VB, detail=True)
    return res, info
