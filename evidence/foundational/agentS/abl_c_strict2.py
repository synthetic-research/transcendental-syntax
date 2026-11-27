"""Ablation (c) (H3 dropped in the interpretation) recomputed under each pole, with the atomic test
sets computed under that pole from a finite candidate family (agent S, #58 D2, review 23 task 1).
Evidence only: the candidate family is finite (guardians at one site with at most 3 site rays in at
most 2 stars, fresh variable payloads), so gen^perp and gen^perp-perp are relative to it.
"""
import os, sys, itertools
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), 'vlib'))
from vmodel import Const, V, C, dot, ANC, classes, anchored_report

def pole(K, bound, strict):
    found, hit = classes(K, bound)
    rep = anchored_report(K, found)
    n = len(found)
    if n >= 2:
        return False
    if n == 1:
        labels, adj, s = list(found.values())[0]
        k = sum(1 for l in labels for r in K.stars[l] if r == ANC)
        ok = rep[0][1] and (k == 1 if strict else k >= 1)
        if not ok:
            return False
        return None if hit else True
    return None if hit else False

cnt = itertools.count()
def fresh():
    return V('T%d' % next(cnt))

LAM = (0, ())
MAXR = int(os.environ.get('MAXR', '2')) if False else 2
def candidates(test_sign):
    """Guardians at LAM as (stars, root): petiole first; signs: test_sign or its opposite."""
    out = []
    signs = (test_sign, -test_sign)
    for k0 in range(0, MAXR + 1):
        for s0 in itertools.combinations_with_replacement(signs, k0):
            out.append(([list(s0)], 0))
            for k1 in range(1, MAXR + 1 - k0):
                if k0 == 0:
                    continue  # Def 3: a singular petiole forces the guardian {[anchor]}
                for s1 in itertools.combinations_with_replacement(signs, k1):
                    out.append(([list(s0), list(s1)], 0))
    return out

def materialise(cand, site, anchored):
    stars, root = cand
    res = []
    for i, st in enumerate(stars):
        rs = [('s', sg, site, fresh()) for sg in st]
        if anchored and i == root:
            rs.append(ANC)
        res.append(rs)
    return res

def name(cand):
    stars, root = cand
    return '{' + ', '.join('[' + ''.join('+' if s > 0 else '-' for s in st) + ('⚓' if i == root else '') + ']'
                           for i, st in enumerate(stars)) + '}'

def gperp(Gstars_full, Jstars_full, strict, bound=8):
    prune = lambda S: [[r for r in st if r != ANC] for st in S]
    a = pole(Const(prune(Gstars_full) + Jstars_full), bound, strict)
    b = pole(Const(prune(Jstars_full) + Gstars_full), bound, strict)
    return a is True and b is True

def compute_atomic(strict):
    gen = [[[('s', +1, LAM, V('X')), ANC]], [[('s', +1, LAM, dot(C('i0'), V('Y'))), ANC]]]
    Wu = [c for c in candidates(-1) if all(gperp(g, materialise(c, LAM, True), strict) for g in gen)]
    Wg = [c for c in candidates(+1)
          if all(gperp(materialise(J, LAM, True), materialise(c, LAM, True), strict) for J in Wu)]
    return Wu, Wg

def atom_options(site, positive, Wu, Wg):
    return [('atom', site, c) for c in (Wu if positive else Wg)]

def formula_tests(f, path, k, Wu, Wg):
    """Generated tests as (list of star-specs, root index); a star-spec is a list of (sign, site)."""
    if f[0] == 'at':
        out = []
        for c in (Wu if f[2] else Wg):
            stars, root = c
            out.append(([[(sg, (k, path)) for sg in st] for st in stars], root))
        return out
    A = formula_tests(f[1], path + ('l',), k, Wu, Wg)
    B = formula_tests(f[2], path + ('r',), k, Wu, Wg)
    out = []
    for (SA, ra), (SB, rb) in itertools.product(A, B):
        if f[0] == 't':
            stars = [s for i, s in enumerate(SA) if i != ra] + [s for i, s in enumerate(SB) if i != rb]
            stars.append(SA[ra] + SB[rb])
            out.append((stars, len(stars) - 1))
        else:
            out.append((SA + SB, ra))
            out.append((SA + SB, len(SA) + rb))
    return out

def seq_tests(G, Wu, Wg):
    per = [formula_tests(f, (), k, Wu, Wg) for k, f in enumerate(G)]
    for choice in itertools.product(*per):
        for kk in range(len(G)):
            stars = []
            for j, (S, r) in enumerate(choice):
                for i, s in enumerate(S):
                    st = [('s', sg, site, fresh()) for sg, site in s]
                    if j == kk and i == r:
                        st.append(ANC)
                    stars.append(st)
            yield stars

def inst(f, o):
    if f[0] == 'at':
        return (o, f, f) if f[2] else ('p' if o == 't' else 't', f, f)
    return (f[0], inst(f[1], o), inst(f[2], o))

def relocate(stars):
    out = []
    for st in stars:
        ns = []
        for r in st:
            if r[0] == 's':
                (k, path) = r[2]
                ns.append(('s', r[1], (k, path[:-1]), dot(dot(C('r'), C(path[-1])), r[3])))
            else:
                ns.append(r)
        out.append(ns)
    return out

def des(G, phi, Wu, Wg, strict, bound=14):
    und = False
    for T in seq_tests(G, Wu, Wg):
        r = pole(Const(phi + T), bound, strict)
        if r is False:
            return False
        if r is None:
            und = True
    return None if und else True

def passes(G, phi, Wu, Wg, strict, bound=16):
    und = False
    for o in ('t', 'p'):
        Gv = [inst(f, o) for f in G]
        for T in seq_tests(Gv, Wu, Wg):
            r = pole(Const(phi + relocate(T)), bound, strict)
            if r is False:
                return False, o
            if r is None:
                und = True
    return (None if und else True), None

if __name__ == '__main__':
    X, Xp = ('at', 0, True), ('at', 0, False)
    G = [X, Xp]
    a, b = (0, ()), (1, ())
    x, y = V('x'), V('y')
    cands = {
        'identity': [[('s', +1, a, x), ('s', -1, b, x)]],
        'unshared wire': [[('s', +1, a, x), ('s', -1, b, y)]],
        'copying at a': [[('s', +1, a, x), ('s', +1, a, x), ('s', -1, b, x)]],
        'copying at b': [[('s', +1, a, x), ('s', -1, b, x), ('s', -1, b, x)]],
        'two identities': [[('s', +1, a, x), ('s', -1, b, x)], [('s', +1, a, y), ('s', -1, b, y)]],
    }
    for strict in (False, True):
        Wu, Wg = compute_atomic(strict)
        print('== pole: %s' % ('strict (exactly one anchor)' if strict else 'comparative (anchor may repeat)'))
        print('   candidates: %d per sign' % len(candidates(-1)))
        print('   gen^perp (no H3) among candidates:', [name(c) for c in Wu])
        print('   gen^perp-perp (no H3) among candidates:', [name(c) for c in Wg])
        for nm, phi in cands.items():
            d = des(G, phi, Wu, Wg, strict)
            p = passes(G, phi, Wu, Wg, strict) if d else (None, None)
            print('   %-15s Des_noH3=%s  Pass_noH3=%s' % (nm, d, p[0] if d else '-'))
