"""VIK adapter: IK's library (test families, generators, presentations) with every verdict, every
execution, unification and canonical form replaced by VIK's own engine (../vikx.py).

  v1 -> VIK's brute-force diagram enumeration (verdict_brute, vertex bound VB)
  v2 -> VIK's cover counter (verdict_cover, K sheets); 'pass?' is reported as 'inexact-pass'
  compose1, compose2, cutv -> VIK's execution (direct diagram enumeration under duality D)
  unifiable, mgu2, branchwise, canon, canon_f -> VIK's unifier and canonical forms
Pads (never produced by IK's test families) would be dropped and counted in PADS."""
import os
import sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(1, os.path.dirname(HERE))
from iklib import *  # noqa: F401,F403
import iklib as _IK
import vikx as X

PADS = [0]


def _sort(s):
    if s is None:
        return None
    if isinstance(s, tuple):
        return s
    if s in ('1', 'N'):
        return s
    assert s[0] == '(' and s[-1] == ')', s
    body = s[1:-1]
    depth = 0
    for k, ch in enumerate(body):
        if ch == '(':
            depth += 1
        elif ch == ')':
            depth -= 1
        elif depth == 0 and ch in '+*':
            return (ch, _sort(body[:k]), _sort(body[k + 1:]))
    raise ValueError(s)


def _unsort(s):
    if s in ('1', 'N'):
        return s
    return '(%s%s%s)' % (_unsort(s[1]), s[0], _unsort(s[2]))


def _term(t):
    if t[0] == 'v':
        return ('V', t[1], _sort(t[2]))
    return ('C', t[1], tuple(_term(a) for a in t[2]))


def _unterm(t):
    if t[0] == 'V':
        return ('v', t[1], _unsort(t[2]))
    return ('f', t[1], tuple(_unterm(a) for a in t[2]))


def _const(M):
    out = []
    for st in M:
        rs = []
        for r in st:
            if r[0] == 'ray':
                rs.append((r[1], r[2], _term(r[3])))
            else:
                PADS[0] += 1
        out.append(tuple(rs))
    return out


def _unconst(Xs):
    return [[('ray', r[0], r[1], _unterm(r[2])) for r in st] for st in Xs]


def _ty(TY):
    return {k: _sort(v) for k, v in TY.items()}


def v1(M, T, TY, VB=8):
    return X.verdict_brute(_const(M), _const(T), _ty(TY), VB=VB)


def v2(M, T, TY, K=3):
    r = X.verdict_cover(_const(M), _const(T), _ty(TY), K=K)
    return 'inexact-pass' if r == 'pass?' else r


def both(M, T, TY, VB=8, K=3):
    a, b = v1(M, T, TY, VB), v2(M, T, TY, K)
    if decided(a) and decided(b):
        return a, b, (a if a == b else 'DISAGREE')
    if decided(a):
        return a, b, a
    if decided(b):
        return a, b, b
    return a, b, None


def cutv(Xc, Yc, pairs, TY, VB=14):
    """IK's cut signature: pairs (a, b, s) wire site a of X to site b of Y with K = [-s a(z), s b(z)].
    Executed by VIK; cut rays left free are frozen (counted) and dropped."""
    Ks = []
    for a, b, s in pairs:
        z = ('V', ('zc', a), _sort(TY.get(a)))
        Ks.append(((-s, a, z), (s, b, z)))
    res, ovf = X.execute(_const(Xc) + Ks + _const(Yc), VB=VB)
    assert not ovf
    cutsites = {a for a, _, _ in pairs} | {b for _, b, _ in pairs}
    out, frozen = [], 0
    for st in res:
        st2 = []
        for r in st:
            if r[1] in cutsites:
                frozen += 1
            else:
                st2.append(r)
        out.append(tuple(st2))
    return _unconst(out), frozen


def compose1(f, g, B, VB=14):
    g2 = relabel(g, {'i': 'm', 'o': 'o2'})
    comp, fr = cutv(f, g2, [('o', 'm', -1)], {'o': B, 'm': B}, VB)
    return relabel(comp, {'o2': 'o'}), fr


compose2 = compose1


def relabel(Xc, m):
    return [[(r[0], r[1], m.get(r[2], r[2]), r[3]) if r[0] == 'ray' else r for r in st] for st in Xc]


def unifiable(a, b):
    return X.unifiable(_term(a), _term(b))


def mgu2(a, b):
    sub = X.unify([(_term(a), _term(b))])
    if sub is None:
        return None
    return lambda t: _unterm(X.resolve(_term(t), sub))


def branchwise(f, g):
    return [(_unterm(p), _unterm(t)) for p, t in X.branchwise([(_term(p), _term(t)) for p, t in f],
                                                               [(_term(p), _term(t)) for p, t in g])]


def canon(Xc):
    return X.canon_const(_const(Xc))


def canon_f(f):
    return X.canon_const(_const(arrow(f)))


def disjoint(f):
    import itertools as _it
    return all(not unifiable(g1, g2) for (g1, _), (g2, _) in _it.combinations(f, 2))


class _VhShim:
    @staticmethod
    def relabel(Xc, m):
        return relabel(Xc, m)

    @staticmethod
    def typed(Xc, TY):
        ty = _ty(TY)
        for st in _const(Xc):
            for sg, site, t in st:
                if site not in ty or not X.wellsorted(t, ty[site]):
                    return False
        return True

    @staticmethod
    def cstr(Xc):
        return ' + '.join('[' + ', '.join(('%s%s(%s)' % ('+' if r[1] > 0 else '-', r[2], ts(r[3])))
                                          for r in st if r[0] == 'ray') + ']' for st in Xc)

    @staticmethod
    def verdict(M, T, TY, VB=8, detail=False, partner=None):
        """VH-style interface, answered by VIK's brute-force engine (universe off when
        partner == 'none')."""
        res, info = X.verdict_brute(_const(M), _const(T), _ty(TY), VB=VB, detail=True,
                                    universe=(partner != 'none'))
        out = {'why': info.get('universe', ''), 'n_classes': info.get('shadows', 0),
               'n_diagrams': info.get('classes', 0), 'overflow': info.get('ovf', False)}
        return (res == 'pass', out) if detail else res == 'pass'

    @staticmethod
    def wired_cut(Xc, Yc, pairs, VB=12, TY=None):
        comp, frozen = cutv(Xc, Yc, pairs, TY or {}, VB)
        return comp, None, None, frozen


def _from2(t):
    if t[0] == 'V':
        return ('V', t[1], t[2])
    return ('C', t[1], tuple(_from2(a) for a in t[2]))


class _VtbShim:
    @staticmethod
    def verdict(M2, T2, TY2_, method='cover', K=3, detail=False):
        """VTb-style interface (E2 format), answered by VIK's cover counter."""
        conv = lambda C: [tuple((r[1], r[2], _from2(r[3])) for r in st if r[0] == 'ray') for st in C]
        res, info = X.verdict_cover(conv(M2), conv(T2), dict(TY2_), K=K, detail=True)
        out = {'why': info.get('universe', ''), 'exact': res != 'pass?'}
        return (res in ('pass', 'pass?'), out) if detail else res in ('pass', 'pass?')


vh = _VhShim()
vtb = _VtbShim()
