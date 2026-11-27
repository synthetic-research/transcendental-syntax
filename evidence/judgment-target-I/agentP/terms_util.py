"""Agent P: plain terms of the localised stellar model (agent M's conventions), helpers."""
import os
import sys
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), 'evalM'))
from stellar import solvable, scope

LL = ('f', 'l', ())
RR = ('f', 'r', ())


def dot(a, b):
    return ('f', 'dot', (a, b))


def V(n):
    return ('v', n)


def terms(depth, nvars=2):
    """Plain terms up to the depth, with variables 0..nvars-1 (repeats allowed)."""
    base = [V(k) for k in range(nvars)] + [LL, RR]
    out = list(base)
    prev = base
    for _ in range(depth):
        new = [dot(a, b) for a in prev for b in prev]
        out = list(dict.fromkeys(out + new))
        prev = out
    return out


def unifies(a, b):
    return solvable([(scope(a, 0), scope(b, 1))])


def generalises(t, s):
    """s is an instance of t (one-way matching)."""
    ren = {}

    def m(a, b):
        if a[0] == 'v':
            if a[1] in ren:
                return ren[a[1]] == b
            ren[a[1]] = b
            return True
        if b[0] == 'v':
            return False
        return a[1] == b[1] and len(a[2]) == len(b[2]) and all(m(x, y) for x, y in zip(a[2], b[2]))
    return m(t, s)
