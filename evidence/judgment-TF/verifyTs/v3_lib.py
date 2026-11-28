"""Shared helpers for my scripts: random admissible exhaustive arrows (nested sorts, non-linear
guard families, variable outputs). Same generator as in v3_pullbacks.py."""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from vts import (ONE, STAR, inl, inr, pair, var, tvars, subst, arrow, admissible, exhaustive,  # noqa: E402
                 exhaustive_splits, astr)


def rand_out(rng, s, avail, pv=0.5):
    vs = [v for v in avail if v[2] == s]
    if vs and rng.random() < pv:
        return rng.choice(vs)
    if s == ONE:
        return STAR
    if s[0] == '+':
        return inl(rand_out(rng, s[1], avail, pv)) if rng.random() < 0.5 else inr(rand_out(rng, s[2], avail, pv))
    return pair(rand_out(rng, s[1], avail, pv), rand_out(rng, s[2], avail, pv))


SPL = {}


def fams(s):
    if s not in SPL:
        SPL[s] = [[var(s, 'z')]] + exhaustive_splits(s, 40)
    return SPL[s]


def rand_arrow(rng, dom, cod):
    fam = rng.choice(fams(dom))
    alts = []
    for g in fam:
        m = {v[1]: var(v[2], 'a') for v in tvars(g)}
        g2 = subst(g, m)
        alts.append((g2, rand_out(rng, cod, tvars(g2))))
    A = arrow(dom, cod, alts)
    assert admissible(A)[0] and exhaustive(A), astr(A)
    return A
