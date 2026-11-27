"""Agent M: brute-force enumeration of ray-injective saturated diagrams, from the definitions.

A diagram (Diagrams.lean: PresentedDiagram) is a finite connected multigraph with a homomorphism
to the dependency graph: each vertex is labelled by a star, each edge joins a port (vertex, ray
position) to another with dual rays. Ray-injective (DiagramRayInjective): each port carries at
most one edge. Saturated among ray-injective diagrams (rayInjectiveSaturated_iff_not_linkable):
no free port whose ray has a dual ray somewhere in the constellation. Correct (correct2022): the
equations, one per edge with each vertex's variables kept apart, are solvable. Classes are
isomorphism classes (DiagramOverIsomorphism: star labels and ray positions kept).

This does not assume Lemma D (covers); it is used to check it.
"""
import itertools
from stellar import dual, solvable, scope


def partner_table(X):
    """For each ray (i, p), the dual rays (j, q) anywhere in X."""
    tab = {}
    for i, s in enumerate(X):
        for p in range(len(s)):
            tab[(i, p)] = [(j, q) for j, t in enumerate(X) for q in range(len(t))
                           if (j, q) != (i, p) and dual(X[i][p], X[j][q])]
    return tab


def canonical(labels, edges):
    """The least relabelling, over the bijections that sort the vertices by star label."""
    n = len(labels)
    groups = {}
    for v, k in enumerate(labels):
        groups.setdefault(k, []).append(v)
    keys = sorted(groups)
    lab = tuple(k for k in keys for _ in groups[k])
    best = None
    for choice in itertools.product(*[itertools.permutations(groups[k]) for k in keys]):
        order = [v for grp in choice for v in grp]
        perm = [0] * n
        for pos, v in enumerate(order):
            perm[v] = pos
        es = []
        for (v, p), (w, q) in edges:
            a, b = (perm[v], p), (perm[w], q)
            es.append((min(a, b), max(a, b)))
        key = (lab, tuple(sorted(es)))
        if best is None or key < best:
            best = key
    return best


def enumerate_diagrams(X, vmax):
    """All connected ray-injective saturated diagrams with at most vmax vertices, up to
    isomorphism, as canonical forms."""
    tab = partner_table(X)
    found = set()

    def free_linkable(labels, used):
        for v, k in enumerate(labels):
            for p in range(len(X[k])):
                if (v, p) not in used and tab[(k, p)]:
                    return (v, p)
        return None

    def grow(labels, edges, used):
        port = free_linkable(labels, used)
        if port is None:
            found.add(canonical(labels, edges))
            return
        v, p = port
        k = labels[v]
        for (j, q) in tab[(k, p)]:
            # an existing vertex over j with the port q free (not the same port)
            for w, kw in enumerate(labels):
                if kw == j and (w, q) not in used and (w, q) != (v, p):
                    grow(labels, edges + [((v, p), (w, q))], used | {(v, p), (w, q)})
            # a new vertex over j
            if len(labels) < vmax:
                w = len(labels)
                grow(labels + [j], edges + [((v, p), (w, q))], used | {(v, p), (w, q)})

    for k in range(len(X)):
        grow([k], [], frozenset())
    return found


def correct(X, diagram):
    labels, edges = diagram
    eqs = [(scope(X[labels[v]][p][3], v), scope(X[labels[w]][q][3], w)) for (v, p), (w, q) in edges]
    return solvable(eqs)


def classes_upto(X, vmax):
    ds = enumerate_diagrams(X, vmax)
    return [d for d in ds if correct(X, d)], ds
