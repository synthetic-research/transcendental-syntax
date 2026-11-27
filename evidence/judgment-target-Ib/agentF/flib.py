"""Agent F: helpers for B3 (codes, the witness profunctor, comprehension). Evidence only.

Built on agent K's executor `kexec.py` (copied unchanged from
evidence/judgment-target-Ib/agentK), which executes R00's wired cut under H3 and compares
constellations up to ~ps (canon_ps) and ~E (canon_E).

Terms: ('v', name) | ('f', head, args).  Rays: ('s', sign, site, payload) | ('p', payload).
An arrow between negative par-products Y_{i_1} par ... par Y_{i_n} -> Y_{i'_1} par ... is a list of
stars over input sites (sign +, the members' sign of X_i) and output sites (sign -, the members'
sign of Y_i).  Composition along a negative par-product is the wired cut along all its leaves at
once, with member sign -1 at the cut sites (K's convention in k2_fox.py).
"""
import itertools
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import kexec as K  # noqa: E402

V = lambda n: ('v', n)
r_ = ('f', 'r', ())
l_ = ('f', 'l', ())
dot = lambda a, b: ('f', '.', (a, b))
rx = lambda t: dot(r_, t)
IDX = {0: r_, 1: dot(l_, r_)}


def subst_x(t, u):
    if t[0] == 'v':
        return u if t[1] == 'x' else t
    return ('f', t[1], tuple(subst_x(a, u) for a in t[2]))


def relabel(stars, mp):
    return [[(r[0], r[1], mp.get(r[2], r[2]), r[3]) if r[0] == 's' else r for r in st]
            for st in stars]


def comp(f, f_outs, g, g_ins, sign=-1):
    """g o f: cut f's outputs f_outs against g's inputs g_ins (pairwise), wiring sign = member
    sign of f at its outputs (-1 for negative literals)."""
    return K.wcut(f, g, [(a, b, sign) for a, b in zip(f_outs, g_ins)])


def termmap(n, phi, t, ins, outs, s=None):
    """h_{phi,t}: star j = [+ins[j](s_j), -outs[k](t_k) : phi[k] = j]."""
    s = s or [V('x')] * n
    out = []
    for j in range(n):
        st = [('s', 1, ins[j], s[j])]
        st += [('s', -1, outs[k], t[k]) for k in range(len(t)) if phi[k] == j]
        out.append(st)
    return out


def eps(ins, var='u'):
    return [[('s', 1, p, V(var))] for p in ins]


def same_E(a, b):
    return K.canon_E(a) == K.canon_E(b)


def same_ps(a, b):
    return K.canon_ps(a) == K.canon_ps(b)


def partition(stars):
    return sorted(sorted(r[2] for r in st if r[0] == 's') for st in stars)


def orth(T, N):
    v, out = K.execute(T + N)
    return v == 'ok' and len(out) == 1


def tstr(t):
    if t[0] == 'v':
        return str(t[1]) if not isinstance(t[1], tuple) else 'v'
    if not t[2]:
        return t[1]
    if t[1] == '.':
        return '(%s.%s)' % (tstr(t[2][0]), tstr(t[2][1]))
    return '%s(%s)' % (t[1], ','.join(tstr(a) for a in t[2]))


def typed_terms(depth, sort=0, var='x', src=0):
    """Elements of M(src, sort) up to the given depth of the argument b (sort 0 only):
    x (if src == sort) and r.b for b in plain terms over {x, l, r} of depth <= depth."""
    assert sort == 0
    base = [V(var), l_, r_]
    layers = [base]
    allb = list(base)
    for _ in range(depth):
        new = [dot(a, b) for a in allb for b in allb]
        allb = list({repr(t): t for t in allb + new}.values())
    out = ([V(var)] if src == sort else []) + [rx(b) for b in allb]
    return out


def in_M0(t):
    """t in M(0, 0)."""
    return t == V('x') or (t[0] == 'f' and t[1] == '.' and t[2][0] == r_)
