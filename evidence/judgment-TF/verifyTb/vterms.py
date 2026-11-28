"""VTb: enumeration of typed terms (linear terms, then all identifications of same-sorted
variables). The same enumerator as in c02_located.py, as a library."""
import itertools
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import vtb as V  # noqa: E402
from vtb import pair, inl, inr, STAR, ONE  # noqa: E402

_cnt = itertools.count()


def linear_terms(ty):
    out = [V.V('x%d' % next(_cnt), ty)]
    if ty == ONE:
        out.append(STAR)
    elif ty[0] == '+':
        out += [inl(t) for t in linear_terms(ty[1])] + [inr(t) for t in linear_terms(ty[2])]
    else:
        out += [pair(a, b) for a in linear_terms(ty[1]) for b in linear_terms(ty[2])]
    return out


def set_partitions(items):
    if not items:
        yield []
        return
    first, rest = items[0], items[1:]
    for part in set_partitions(rest):
        yield [[first]] + part
        for i in range(len(part)):
            yield part[:i] + [[first] + part[i]] + part[i + 1:]


def with_sharing(terms):
    vs = []
    for t in terms:
        for n, s in V.occ(t):
            vs.append((n, s))
    bysort = {}
    for n, s in vs:
        bysort.setdefault(s, []).append(n)
    sorts = sorted(bysort, key=repr)
    for parts in itertools.product(*[list(set_partitions(bysort[s])) for s in sorts]):
        m = {}
        for s, part in zip(sorts, parts):
            for block in part:
                for n in block:
                    m[n] = V.V(block[0], s)
        yield tuple(V.subst(t, m) for t in terms)


def all_terms(ty):
    """T_ty up to renaming, sharing included."""
    out = {}
    for lt in linear_terms(ty):
        for (t,) in with_sharing((lt,)):
            out[V.canon_ps([[('ray', -1, 'l', t)]])] = t
    return list(out.values())
