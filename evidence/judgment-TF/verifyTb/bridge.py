"""VTb: run constellations written in my representation (vtb.py) on COPIES of the agents'
executors in agentcopies/: TFb's gvh.py and TFa's tfsorts.py (over VH's vh.py). Converters only;
the agents' code is unchanged."""
import os
import sys
sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, 'agentcopies', 'TFb'))
sys.path.insert(0, os.path.join(HERE, 'agentcopies', 'TFa'))
import gvh  # noqa: E402
import tfsorts  # noqa: E402  (patches vh in place, as TFa's scripts do)
import vh  # noqa: E402


def ty_gvh(t):
    if t is None:
        return None
    if t == '1':
        return ('1',)
    if t[0] == 'E':
        return t[1]          # B4's legacy sorts 'B', 'E', 'U' (VH's constants a^, b^, ...)
    return ('+' if t[0] == '+' else 'x', ty_gvh(t[1]), ty_gvh(t[2]))


def ty_tfa(t):
    if t is None:
        return None
    if t == '1':
        return '1'
    if t[0] == 'E':
        return t[1]
    return '(%s%s%s)' % (ty_tfa(t[1]), '+' if t[0] == '+' else '*', ty_tfa(t[2]))


def tm(t, tyf):
    if t[0] == 'V':
        return ('v', t[1], tyf(t[2]))
    return ('f', t[1], tuple(tm(x, tyf) for x in t[2]))


def cs(X, tyf):
    out = []
    for st in X:
        s2 = []
        for r in st:
            if r[0] == 'ray':
                s2.append(('ray', r[1], r[2], tm(r[3], tyf)))
            else:
                s2.append(('pad', tm(r[1], tyf)))
        out.append(s2)
    return out


def gvh_verdict(M, T, TY, VB=8, **kw):
    r, info = gvh.verdict(cs(M, ty_gvh), cs(T, ty_gvh), {k: ty_gvh(v) for k, v in TY.items()}, VB=VB,
                          detail=True, **kw)
    return r, info


def tfa_verdict(M, T, TY, VB=8, **kw):
    r, info = vh.verdict(cs(M, ty_tfa), cs(T, ty_tfa), {k: ty_tfa(v) for k, v in TY.items()}, VB=VB,
                         detail=True, **kw)
    return r, info
