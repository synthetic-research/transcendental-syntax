"""IF: one neutral term language over three independent executors, extended with infinite sorts.

Executors (copied unchanged into this folder; the extension is done here by wrapping, never by
editing the copies):
  A = VH's vh.py (sha256 1ff310dea0aa) + TFa's tfsorts.py (717d3cd6e3c8): breadth-first diagram
      search to a vertex bound VB, overflow reported separately;
  B = VTa's vta.py (b321a9d428e9): depth-first search, (P1) applied directly (verdict 'inf' as soon
      as a correct saturated cyclic diagram is found);
  C = VTb's vtb.py (f4bcf9136291): the 'cover' counter (skeleton components; a tree has 0 or 1
      class, a cycle 0 or infinitely many, decided by k-sheeted covers, k <= K), with a fallback
      to brute force for non-uniform bundles.

The extension (supplied, as the finite sorts were): the sort N with constructors z (nullary) and s
(unary), N-sorted variables; nested sorts built from 1, N, + and x; the list sort L2 = mu X. 1 + 2xX
with constructors nil (nullary) and cons (binary: a 2-term and an L2-term). Sorted constructors:
z, s, nil, cons occur only at positions of their sort. Z2 holds trivially (every sort used here is
inhabited).

Neutral terms: ('Z',) | ('S', t) | ('V', name, sort) | ('U',) | ('L', t) | ('R', t) | ('P', a, b)
              | ('NIL',) | ('CONS', a, l)
Neutral sorts: 'N' | '1' | ('+', A, B) | ('x', A, B) | 'L2'
Rays: (sign, site, term); a constellation is a list of stars, a star a list of rays.
Verdicts are normalised to 'pass', 'fail', 'inf' (infinitely many classes: fail),
'overflow' (undecided within the bound), 'untyped', 'h3c'.
"""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

import vh            # noqa: E402
import tfsorts       # noqa: E402  (patches vh.in_T, vh.typed, vh.skel)
import vta           # noqa: E402
import vtb           # noqa: E402

TWO = ('+', '1', '1')

# ------------------------------------------------------------------ neutral helpers ---------


def z():
    return ('Z',)


def s(t):
    return ('S', t)


def num(n, base=None):
    t = ('Z',) if base is None else base
    for _ in range(n):
        t = ('S', t)
    return t


def var(name, sort):
    return ('V', name, sort)


def nil():
    return ('NIL',)


def cons(a, l):
    return ('CONS', a, l)


A_ = ('L', ('U',))
B_ = ('R', ('U',))


def show(t):
    k = t[0]
    if k == 'Z':
        return '0'
    if k == 'S':
        n, u = 0, t
        while u[0] == 'S':
            n += 1
            u = u[1]
        if u[0] == 'Z':
            return str(n)
        return ('s^%d(%s)' % (n, show(u))) if n > 1 else 's(%s)' % show(u)
    if k == 'V':
        return t[1]
    if k == 'U':
        return '*'
    if t == A_:
        return 'a'
    if t == B_:
        return 'b'
    if k == 'L':
        return 'inl(%s)' % show(t[1])
    if k == 'R':
        return 'inr(%s)' % show(t[1])
    if k == 'P':
        return '(%s,%s)' % (show(t[1]), show(t[2]))
    if k == 'NIL':
        return '[]'
    if k == 'CONS':
        return '%s:%s' % (show(t[1]), show(t[2]))
    raise ValueError(t)


def cshow(X):
    if not X:
        return '(empty)'
    return ' + '.join('[' + ', '.join('%s%s(%s)' % ('+' if r[0] > 0 else '-', r[1], show(r[2]))
                                      for r in st) + ']' for st in X)

# ------------------------------------------------------------------ executor A -------------


def _sortA(so):
    if so == 'N' or so == '1' or so == 'L2':
        return so
    return '(%s%s%s)' % (_sortA(so[1]), '+' if so[0] == '+' else '*', _sortA(so[2]))


def _termA(t):
    k = t[0]
    if k == 'Z':
        return ('f', '0', ())
    if k == 'S':
        return ('f', 's', (_termA(t[1]),))
    if k == 'V':
        return ('v', t[1], _sortA(t[2]))
    if k == 'U':
        return ('f', '*', ())
    if k == 'L':
        return ('f', 'inl', (_termA(t[1]),))
    if k == 'R':
        return ('f', 'inr', (_termA(t[1]),))
    if k == 'P':
        return ('f', 'pair', (_termA(t[1]), _termA(t[2])))
    if k == 'NIL':
        return ('f', 'nil', ())
    if k == 'CONS':
        return ('f', 'cons', (_termA(t[1]), _termA(t[2])))
    raise ValueError(t)


_tf_in_T = tfsorts.in_T
_tf_inhabited = tfsorts.inhabited


def _has_inf(sa):
    return isinstance(sa, str) and ('N' in sa or 'L2' in sa)


def _inhabitedA(sa):
    if _has_inf(sa):
        return True
    return _tf_inhabited(sa)


def _in_TA(t, ty, mode='full'):
    if ty == 'L2':
        if t[0] == 'v':
            return True if mode == 'nosort' else t[2] == 'L2'
        if t == ('f', 'nil', ()):
            return True
        return (t[1] == 'cons' and len(t[2]) == 2 and _in_TA(t[2][0], '(1+1)', mode)
                and _in_TA(t[2][1], 'L2', mode))
    return _tf_in_T(t, ty, mode)


tfsorts.inhabited = _inhabitedA
tfsorts.in_T = _in_TA
vh.in_T = _in_TA
tfsorts.GEN_CTORS = set(tfsorts.GEN_CTORS) | {'0', 's', 'nil', 'cons'}


def _consA(X):
    return [[('ray', r[0], r[1], _termA(r[2])) for r in st] for st in X]


def verdictA(M, T, TY, VB=10):
    TYA = {k: _sortA(v) for k, v in TY.items()}
    res, info = vh.verdict(_consA(M), _consA(T), TYA, VB, detail=True)
    if res:
        return 'pass', info
    if info.get('why') == 'untyped':
        return 'untyped', info
    if info.get('why') in ('H3c', 'H3'):
        return 'h3c', info
    if info.get('overflow'):
        return 'overflow', info
    return 'fail', info

# ------------------------------------------------------------------ executor B -------------


NAT_B = ('N',)
L2_B = ('L2',)


def _sortB(so):
    if so == 'N':
        return NAT_B
    if so == 'L2':
        return L2_B
    if so == '1':
        return vta.ONE
    return (so[0] if so[0] == '+' else 'x', _sortB(so[1]), _sortB(so[2]))


def _termB(t):
    k = t[0]
    if k == 'Z':
        return ('F', '0', ())
    if k == 'S':
        return ('F', 's', (_termB(t[1]),))
    if k == 'V':
        return ('V', t[1], _sortB(t[2]))
    if k == 'U':
        return ('F', 'unit', ())
    if k == 'L':
        return ('F', 'inl', (_termB(t[1]),))
    if k == 'R':
        return ('F', 'inr', (_termB(t[1]),))
    if k == 'P':
        return ('F', 'pair', (_termB(t[1]), _termB(t[2])))
    if k == 'NIL':
        return ('F', 'nil', ())
    if k == 'CONS':
        return ('F', 'cons', (_termB(t[1]), _termB(t[2])))
    raise ValueError(t)


_vta_in_T = vta.in_T
_vta_inhabited = vta.inhabited


def _contains_infB(sb):
    if sb in (NAT_B, L2_B):
        return True
    if isinstance(sb, tuple) and len(sb) == 3 and sb[0] in ('+', 'x'):
        return _contains_infB(sb[1]) or _contains_infB(sb[2])
    return False


def _inhabitedB(sb):
    if _contains_infB(sb):
        return True
    return _vta_inhabited(sb)


def _in_TB(t, so, z2=True):
    if so == NAT_B:
        if t[0] == 'V':
            return t[2] == NAT_B
        if t == ('F', '0', ()):
            return True
        return t[1] == 's' and len(t[2]) == 1 and _in_TB(t[2][0], NAT_B, z2)
    if so == L2_B:
        if t[0] == 'V':
            return t[2] == L2_B
        if t == ('F', 'nil', ()):
            return True
        return (t[1] == 'cons' and len(t[2]) == 2 and _in_TB(t[2][0], vta.TWO, z2)
                and _in_TB(t[2][1], L2_B, z2))
    return _vta_in_T(t, so, z2)


vta.inhabited = _inhabitedB
vta.in_T = _in_TB
vta.GEN = set(vta.GEN) | {'0', 's', 'nil', 'cons'}


def _consB(X):
    return [[('S', r[0], r[1], _termB(r[2])) for r in st] for st in X]


def verdictB(M, T, TY, VB=10):
    TYB = {k: _sortB(v) for k, v in TY.items()}
    v, info = vta.verdict(_consB(M), _consB(T), TYB, VB, detail=True)
    return v, info

# ------------------------------------------------------------------ executor C -------------


def _sortC(so):
    if so in ('N', '1', 'L2'):
        return so
    return (so[0] if so[0] == '+' else '*', _sortC(so[1]), _sortC(so[2]))


def _termC(t):
    k = t[0]
    if k == 'Z':
        return ('F', '0', ())
    if k == 'S':
        return ('F', 's', (_termC(t[1]),))
    if k == 'V':
        return ('V', t[1], _sortC(t[2]))
    if k == 'U':
        return ('F', '*', ())
    if k == 'L':
        return ('F', 'inl', (_termC(t[1]),))
    if k == 'R':
        return ('F', 'inr', (_termC(t[1]),))
    if k == 'P':
        return ('F', 'pair', (_termC(t[1]), _termC(t[2])))
    if k == 'NIL':
        return ('F', 'nil', ())
    if k == 'CONS':
        return ('F', 'cons', (_termC(t[1]), _termC(t[2])))
    raise ValueError(t)


_vtb_in_T = vtb.in_T


def _in_TC(t, ty, mode='full'):
    if ty == 'N':
        if t[0] == 'V':
            return True if mode == 'nosort' else t[2] == 'N'
        if t == ('F', '0', ()):
            return True
        return t[1] == 's' and len(t[2]) == 1 and _in_TC(t[2][0], 'N', mode)
    if ty == 'L2':
        if t[0] == 'V':
            return True if mode == 'nosort' else t[2] == 'L2'
        if t == ('F', 'nil', ()):
            return True
        return (t[1] == 'cons' and len(t[2]) == 2 and _in_TC(t[2][0], vtb.TWO, mode)
                and _in_TC(t[2][1], 'L2', mode))
    return _vtb_in_T(t, ty, mode)


vtb.in_T = _in_TC
vtb.GEN = set(vtb.GEN) | {'0', 's', 'nil', 'cons'}


def _consC(X):
    return [[('ray', r[0], r[1], _termC(r[2])) for r in st] for st in X]


def verdictC(M, T, TY, K=3, VB=8, method='cover'):
    TYC = {k: _sortC(v) for k, v in TY.items()}
    res, info = vtb.verdict(_consC(M), _consC(T), TYC, method=method, K=K, VB=VB, detail=True)
    if res:
        return 'pass', info
    if info.get('why') == 'untyped':
        return 'untyped', info
    if info.get('why'):
        return 'h3c', info
    if info.get('classes') == 'inf':
        return 'inf', info
    if info.get('overflow'):
        return 'overflow', info
    return 'fail', info

# ------------------------------------------------------------------ common -------------------


def point(t, site='l'):
    return [[(-1, site, t)]]


def test(G, k=0, site='l'):
    return [[(+1, site, g)] for g in G] + [[] for _ in range(k)]


def passes(v):
    return v == 'pass'
