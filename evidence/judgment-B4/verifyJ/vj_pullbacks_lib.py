# vj_pullbacks_lib.py -- shared helpers for verifier VJ's pullback checks (same code as in
# vj_pullbacks.py, generalised to any unary q: F_nX -> A on a finite leaf).
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from vjlib import *

def universal(P, a, b, s, q, Delta, X, stages, bounds, formula=None):
    st = {'cones': 0, 'unique': 0, 'none': 0, 'many': 0, 'formula_ok': 0, 'formula_bad': 0}
    for Th in stages:
        idx = {}
        for m in homs(Th, P, **bounds):
            key = (comp(a, m), comp(b, m))
            idx[key] = idx.get(key, 0) + 1
        taus = homs(Th, Delta, **bounds)
        us = homs(Th, X, **bounds)
        qu = {}
        for u in us:
            qu.setdefault(comp(q, u), []).append(u)
        for t in taus:
            for u in qu.get(comp(s, t), []):
                st['cones'] += 1
                c = idx.get((t, u), 0)
                st['unique' if c == 1 else ('none' if c == 0 else 'many')] += 1
                if formula is not None:
                    m = formula(Th, t, u)
                    if comp(a, m) == t and comp(b, m) == u:
                        st['formula_ok'] += 1
                    else:
                        st['formula_bad'] += 1
    return st

def pb_finite_gen(Delta, s, qmap, nX):
    """Pullback of q: F_nX -> A along s: Delta -> A attached to a finite leaf l:
       Delta with l replaced by F_n, n = #{(d, e): s(d) = q(e)}."""
    l = s[0][0]; sl = s[1][0]
    Pset = [(d, e) for d in range(Delta[l][1]) for e in range(nX) if ev(sl, d) == ev(qmap, e)]
    n = len(Pset)
    P = tuple(Fn(n) if i == l else Delta[i] for i in range(len(Delta)))
    a = (tuple(range(len(Delta))), tuple(('fun', tuple(d for d, e in Pset)) if i == l else ident(Delta[i]) for i in range(len(Delta))))
    b = ((l,), (('fun', tuple(e for d, e in Pset)),))
    return P, a, b

def pb_N_pred(s):
    k = s[1]
    if s[3] == ('c', 0):
        raise ValueError('infinitely many zeros')
    M0 = k
    if s[3][0] == 's':
        M0 = max(M0, -s[3][1] + 1)
    Z = [m for m in range(M0) if ev(s, m) == 0]
    lst = []
    for m in range(M0):
        if ev(s, m) == 0:
            lst += [(m, 0), (m, 1)]
        else:
            lst.append((m, ev(s, m) + 1))
    H = len(lst); z = len(Z)
    a = mk_pat(H, tuple(m for m, n in lst), ('s', -z))
    bt = ('c', s[3][1] + 1) if s[3][0] == 'c' else ('s', s[3][1] + 1 - z)
    b = mk_pat(H, tuple(n for m, n in lst), bt)
    def binv(m, n):
        before = m + sum(1 for x in Z if x < m)
        return before + (1 if (ev(s, m) == 0 and n == 1) else 0)
    return a, b, binv, z, M0

def mediator_N_pred(binv, z, M0):
    def f(Th, t, u):
        j = t[0][0]; assert u[0][0] == j
        tj, uj = t[1][0], u[1][0]
        if isF(Th[j]):
            m = ('fun', tuple(binv(ev(tj, d), ev(uj, d)) for d in range(Th[j][1])))
        else:
            K = max(depth(tj), depth(uj))
            if tj[3][0] == 'c':
                m = mk_pat(K, tuple(binv(ev(tj, q), ev(uj, q)) for q in range(K)), ('c', binv(tj[3][1], uj[3][1])))
            else:
                d = tj[3][1]; K = max(K, M0 - d, 0)
                m = mk_pat(K, tuple(binv(ev(tj, q), ev(uj, q)) for q in range(K)), ('s', d + z))
        return ((j,), (m,))
    return f
