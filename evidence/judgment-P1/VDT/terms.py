"""VDT: all typed terms of a finite sort up to renaming (sharing allowed), exhaustive disjoint pattern
sets, and the sequent test family S at {i, o} (points (x) co-points), for small types."""
import itertools
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import vx  # noqa: E402
from vx import V, UNIT, inl, inr, pair, ONE  # noqa: E402


def shapes(s):
    """terms with holes ('H', sort) for variables."""
    out = [('H', s)]
    if s == ONE:
        out.append(UNIT)
    elif s[0] == '+':
        out += [inl(t) for t in shapes(s[1])] + [inr(t) for t in shapes(s[2])]
    else:
        out += [pair(a, b) for a in shapes(s[1]) for b in shapes(s[2])]
    return out


def holes(t, acc):
    if t[0] == 'H':
        acc.append(t[1])
    elif t[0] == 'F':
        for x in t[2]:
            holes(x, acc)
    return acc


def fill(t, names, it):
    if t[0] == 'H':
        return V(names[next(it)], t[1])
    if t[0] == 'F':
        return ('F', t[1], tuple(fill(x, names, it) for x in t[2]))
    return t


def terms(s, prefix='x', linear=False):
    """every typed term of sort s up to renaming; variables named prefix0, prefix1, ..."""
    out = []
    seen = set()
    for sh in shapes(s):
        hs = holes(sh, [])
        n = len(hs)
        # restricted growth strings respecting sorts
        def rec(i, assign, sorts_of):
            if i == n:
                yield list(assign)
                return
            for k in range(len(sorts_of)):
                if sorts_of[k] == hs[i] and not linear:
                    assign.append(k)
                    yield from rec(i + 1, assign, sorts_of)
                    assign.pop()
            assign.append(len(sorts_of))
            sorts_of.append(hs[i])
            yield from rec(i + 1, assign, sorts_of)
            sorts_of.pop()
            assign.pop()
        for a in rec(0, [], []):
            names = ['%s%d' % (prefix, k) for k in a]
            t = fill(sh, names, iter(range(n)))
            key = repr(t)
            if key not in seen:
                seen.add(key)
                out.append(t)
    return out


def exhaustive_splits(s, maxsize=4, prefix='g'):
    """pattern sets (pairwise non-unifiable) covering every closed value, up to renaming, size <= maxsize,
    size >= 2 (proper splits)."""
    pats = [t for t in terms(s, prefix) if t[0] != 'V']
    inst = {repr(p): vx.instances(p) for p in pats}
    allv = set(vx.values(s))
    out = []
    for k in range(2, maxsize + 1):
        for combo in itertools.combinations(pats, k):
            ok = True
            for p, q in itertools.combinations(combo, 2):
                if inst[repr(p)] & inst[repr(q)]:
                    ok = False
                    break
            if ok and set().union(*[inst[repr(p)] for p in combo]) == allv:
                out.append(list(combo))
    return out


def copoints(B, site='o', maxsplit=3):
    """co-points of B at site: empty, the total single consumers, the exhaustive splits (size <= maxsplit)."""
    out = [[]]
    allv = set(vx.values(B))
    for p in terms(B, 'w'):
        if vx.instances(p) == allv:
            out.append([[vx.ray(+1, site, p)]])
    for sp in exhaustive_splits(B, maxsplit, 'w'):
        out.append([[vx.ray(+1, site, p)] for p in sp])
    return out


def sequent_tests(A, B, maxsplit=3):
    pts = [[vx.ray(-1, 'i', a)] for a in terms(A, 'p')]
    return [[p] + C for p in pts for C in copoints(B, 'o', maxsplit)]
