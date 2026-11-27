"""Agent P: disputes, erased disputes and outputs on top of agent M's evaluator (evidence only).

Conventions are agent M's (evalM/stellar.py): a ray is ('s', sign, leaf, payload) or ('p', term);
a star is a list of rays; a constellation is a list of stars.

- dispute(X, T, L): when X _|_ T at L (R00: union in the universe, exactly one class), the unique
  class as (vertex list, edge list); vertices are indices into X + T (X first).
- iso_over_T(...): an isomorphism of two such classes that fixes the T-vertices and their ports,
  maps X1-vertices onto X2-vertices, and matches each X-vertex's star (erased or raw) up to a
  renaming of its variables and a bijection of its rays, with the edges carried along.
- output(X, T, L): the residual of the unique class (its free rays under a most general solution),
  in a canonical form up to presentation.
"""
import itertools
import os
import sys
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), 'evalM'))
from stellar import (evaluate, union, links, components, solvable, scope, unify_into, walk,
                     is_site)


def erase(star):
    return [r for r in star if is_site(r)]


def subst(t, sub):
    t = walk(t, sub)
    if t[0] == 'v':
        return t
    return ('f', t[1], tuple(subst(a, sub) for a in t[2]))


def canon_term(t, ren):
    if t[0] == 'v':
        if t[1] not in ren:
            ren[t[1]] = len(ren)
        return ('v', ren[t[1]])
    return ('f', t[1], tuple(canon_term(a, ren) for a in t[2]))


def canon_ray(r, ren):
    if r[0] == 's':
        return ('s', r[1], r[2], canon_term(r[3], ren))
    return ('p', canon_term(r[1], ren))


def canon_star(star):
    """Least form of a star over all orders of its rays, variables renamed in order of
    appearance: equal forms exactly when the stars are equal up to renaming and ray order."""
    best = None
    for perm in itertools.permutations(star):
        ren = {}
        form = tuple(canon_ray(r, ren) for r in perm)
        key = repr(form)
        if best is None or key < best[0]:
            best = (key, form)
    return best[1] if best else ()


def unique_class(X, T, L):
    U = union(X, T)
    V = evaluate(U, L)
    if not (V.universe and V.finite and V.classes == 1):
        return None
    edges, _ = links(U)
    for comp in components(len(U), edges):
        cs = set(comp)
        ce = [e for e in edges if e[0][0] in cs]
        if len(ce) == len(comp) - 1:
            eqs = [(scope(U[i][p][3], i), scope(U[j][q][3], j)) for (i, p), (j, q) in ce]
            if solvable(eqs):
                return U, sorted(comp), ce
    return None


def output(X, T, L):
    """The residual of the unique class, canonical up to presentation; None if not orthogonal."""
    res = unique_class(X, T, L)
    if res is None:
        return None
    U, comp, ce = res
    sub = {}
    for (i, p), (j, q) in ce:
        assert unify_into(scope(U[i][p][3], i), scope(U[j][q][3], j), sub)
    used = {(i, p) for e in ce for (i, p) in e}
    free = []
    for i in comp:
        for p, r in enumerate(U[i]):
            if (i, p) in used:
                continue
            if r[0] == 's':
                free.append(('s', r[1], r[2], subst(scope(r[3], i), sub)))
            else:
                free.append(('p', subst(scope(r[1], i), sub)))
    return canon_star(free)


def dispute(X, T, L, erased=True):
    """(nX, labels, edges): the unique class, with X-vertices labelled by their stars (erased or
    raw, canonical up to renaming) and T-vertices labelled by their index in T."""
    res = unique_class(X, T, L)
    if res is None:
        return None
    U, comp, ce = res
    nX = len(X)
    return nX, comp, ce, U, erased


def _star_maps(s1, s2):
    """All ray bijections pi from s1 to s2 with s2[pi(k)] = s1[k] up to one renaming."""
    if len(s1) != len(s2):
        return []
    out = []
    for perm in itertools.permutations(range(len(s2))):
        ren12 = {}
        ok = True
        for k, r in enumerate(s1):
            r2 = s2[perm[k]]
            if r[0] != r2[0]:
                ok = False
                break
            if r[0] == 's' and (r[1] != r2[1] or r[2] != r2[2]):
                ok = False
                break
            a, b = (r[3], r2[3]) if r[0] == 's' else (r[1], r2[1])
            if not _match(a, b, ren12):
                ok = False
                break
        if ok and len(set(ren12.values())) == len(ren12):
            out.append(perm)
    return out


def _match(a, b, ren):
    if a[0] == 'v' and b[0] == 'v':
        if a[1] in ren:
            return ren[a[1]] == b[1]
        ren[a[1]] = b[1]
        return True
    if a[0] == 'v' or b[0] == 'v':
        return False
    if a[1] != b[1] or len(a[2]) != len(b[2]):
        return False
    return all(_match(x, y, ren) for x, y in zip(a[2], b[2]))


def iso_over_T(d1, d2):
    """Disputes d1 = dispute(X1, T, L), d2 = dispute(X2, T, L), with the same T: is there an
    isomorphism of the classes fixing T (vertices and ports) and matching X-stars up to renaming?"""
    if d1 is None or d2 is None:
        return d1 is None and d2 is None
    n1, c1, e1, U1, er = d1
    n2, c2, e2, U2, _ = d2
    t1 = [v - n1 for v in c1 if v >= n1]
    t2 = [v - n2 for v in c2 if v >= n2]
    if sorted(t1) != sorted(t2):
        return False
    x1 = [v for v in c1 if v < n1]
    x2 = [v for v in c2 if v < n2]
    if len(x1) != len(x2):
        return False
    lab = (lambda s: erase(s)) if er else (lambda s: s)
    # ports of erased stars: map positions of the erased star back to the raw positions
    def pos_map(U, v):
        if not er:
            return list(range(len(U[v])))
        return [p for p, r in enumerate(U[v]) if is_site(r)]

    def edge_set(U, ce, nX, vmap, pmap):
        out = set()
        for (i, p), (j, q) in ce:
            a = (vmap(i), pmap(i, p))
            b = (vmap(j), pmap(j, q))
            out.add((min(a, b), max(a, b)))
        return out
    for bij in itertools.permutations(x2):
        beta = dict(zip(x1, bij))
        choices = []
        ok = True
        for v in x1:
            s1 = lab(U1[v])
            s2 = lab(U2[beta[v]])
            maps = _star_maps(s1, s2)
            if not maps:
                ok = False
                break
            choices.append(maps)
        if not ok:
            continue
        for combo in itertools.product(*choices):
            pm = {}
            for v, perm in zip(x1, combo):
                raw1 = pos_map(U1, v)
                raw2 = pos_map(U2, beta[v])
                for k, p in enumerate(raw1):
                    pm[(v, p)] = raw2[perm[k]]

            def vmap1(i):
                return ('X', beta[i]) if i < n1 else ('T', i - n1)

            def pmap1(i, p):
                return pm[(i, p)] if i < n1 else p

            def vmap2(i):
                return ('X', i) if i < n2 else ('T', i - n2)

            def pmap2(i, p):
                return p
            if edge_set(U1, e1, n1, vmap1, pmap1) == edge_set(U2, e2, n2, vmap2, pmap2):
                return True
    return False
