"""Conversion from vx's representation to vta's and gcx's, for cross-runs on copies of the agents'
executors (etcopy/ex/vta.py and etcopy/gcx0.py over etcopy/ex/gcx.py, both unmodified copies)."""
import os
import sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, 'etcopy', 'ex'))
sys.path.insert(0, os.path.join(HERE, 'etcopy'))
import vta  # noqa: E402
import vx   # noqa: E402


def s_vta(s):
    if s is None:
        return None
    if s == vx.ONE:
        return vta.ONE
    if s == vx.ZERO:
        return vta.ZERO
    return (s[0], s_vta(s[1]), s_vta(s[2]))


def t_vta(t):
    if t[0] == 'v':
        return ('V', t[1], s_vta(t[2]))
    head = {'u': 'unit', 'L': 'l'}.get(t[1], t[1])
    return ('F', head, tuple(t_vta(a) for a in t[2]))


def star_vta(st):
    return [('P', t_vta(r[1])) if r[0] == 'd' else ('S', r[1], r[2], t_vta(r[3])) for r in st]


def X_vta(X):
    return [star_vta(st) for st in X]


def TY_vta(TY):
    return {k: s_vta(v) for k, v in TY.items()}


def vta_verdict(M, T, TY, VB=10, pads='r00', z2=True):
    return vta.verdict(X_vta(M), X_vta(T), TY_vta(TY), VB, z2=z2, pads_r00=(pads == 'r00'))


# ---- gcx (GC's executor, via ET's gcx0 layer which adds the sort 0) ----
_gcx0 = None


def gcx0():
    global _gcx0
    if _gcx0 is None:
        import gcx0 as g
        _gcx0 = g
    return _gcx0


def s_gcx(s):
    g = gcx0()
    if s == vx.ONE:
        return g.ONE
    if s == vx.ZERO:
        return '0'
    return (s[0], s_gcx(s[1]), s_gcx(s[2]))


def t_gcx(t):
    if t[0] == 'v':
        return ('v', repr(t[1]), s_gcx(t[2]))
    if t[1] == 'u':
        return ('c', '*', ())
    return ('c', t[1], tuple(t_gcx(a) for a in t[2]))


def X_gcx(X, labels=None):
    """pads are dropped (exempt): gcx has no pads"""
    out = []
    for k, st in enumerate(X):
        rs = tuple((r[1], r[2], t_gcx(r[3])) for r in st if r[0] == 's')
        out.append((rs, labels[k] if labels else None))
    return out


def gcx_verdict(M, T, TY, labelsM=None, labelsT=None):
    g = gcx0()
    return g.verdict(X_gcx(M, labelsM), X_gcx(T, labelsT), {k: s_gcx(v) for k, v in TY.items()})


# ---- from vta's representation (ET's et.py families) to vx ----
def s_vx(s):
    if s is None:
        return None
    if s == vta.ONE:
        return vx.ONE
    if s == vta.ZERO:
        return vx.ZERO
    return (s[0], s_vx(s[1]), s_vx(s[2]))


def t_vx(t):
    if t[0] == 'V':
        return ('v', t[1], s_vx(t[2]))
    head = {'unit': 'u', 'l': 'L'}.get(t[1], t[1])
    return ('k', head, tuple(t_vx(a) for a in t[2]))


def star_vx(st):
    return tuple(('d', t_vx(r[1])) if r[0] == 'P' else ('s', r[1], r[2], t_vx(r[3])) for r in st)


def X_vx(X):
    return [star_vx(st) for st in X]


def TY_vx(TY):
    return {k: s_vx(v) for k, v in TY.items()}
