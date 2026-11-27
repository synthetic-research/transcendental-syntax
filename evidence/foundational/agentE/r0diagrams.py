"""R0 diagrams with star reuse, for tiny located constellations.

A small checking script for verifier E (issue #58, H-PI). It models the library's
ray-injective execution (TranscendentalSyntax/Execution.lean, DiagramAdmissibility.lean,
UnderlyingEquations.lean, DiagramCorrectness.lean) in simplified form:

* a ray is (sign, site, payload); two rays are dual when their signs are opposite, their
  sites are equal and their payloads unify with variables kept apart (Core: dual_siteRay_iff);
* a diagram is a finite connected multigraph whose vertices are labelled by stars of the
  constellation (copies allowed) and whose edges join two ray ports with dual rays
  (Diagrams: GraphHomomorphism, PresentedDiagram);
* ray-injective: each port carries at most one edge (DiagramRayInjective); no edge joins a
  port to itself (SimpleRayLinks);
* correct: the edge equations, with one variable scope per vertex, have one common solution
  (DiagramOver.correct2022, equationsSolvable);
* saturated: no free port whose ray has a dual ray anywhere in the constellation.  This is
  RayInjectiveSaturated (maximality among ray-injective extensions, correct or not): a free
  port with a partner can always be extended by a fresh vertex, and an extension of a
  diagram with no such port adds no vertex and no edge;
* classes: diagrams up to label- and port-preserving isomorphism (SourceDiagram).

Only diagrams with at most `bound` vertices are enumerated.  The search reports whether
it hit the bound, so a count is exact only when `truncated` is False.
"""

import itertools

# ---------------------------------------------------------------- terms

def V(name):
    return ('v', name)


def C(name):
    return ('c', name)


def dot(a, b):
    return ('d', a, b)


def scoped(t, scope):
    if t[0] == 'v':
        return ('v', (scope, t[1]))
    if t[0] == 'c':
        return t
    return ('d', scoped(t[1], scope), scoped(t[2], scope))


def walk(t, s):
    while t[0] == 'v' and t[1] in s:
        t = s[t[1]]
    return t


def occurs(x, t, s):
    t = walk(t, s)
    if t[0] == 'v':
        return t[1] == x
    if t[0] == 'c':
        return False
    return occurs(x, t[1], s) or occurs(x, t[2], s)


def unify(a, b, s):
    """Return an extended substitution or None."""
    a = walk(a, s)
    b = walk(b, s)
    if a == b:
        return s
    if a[0] == 'v':
        if occurs(a[1], b, s):
            return None
        s2 = dict(s)
        s2[a[1]] = b
        return s2
    if b[0] == 'v':
        return unify(b, a, s)
    if a[0] == 'c' or b[0] == 'c':
        return None
    s1 = unify(a[1], b[1], s)
    if s1 is None:
        return None
    return unify(a[2], b[2], s1)


def unifiable_apart(t, u):
    return unify(scoped(t, 0), scoped(u, 1), {}) is not None


# ---------------------------------------------------------------- rays and constellations

def dual(r1, r2):
    (s1, site1, t1), (s2, site2, t2) = r1, r2
    if site1 is None or site2 is None:  # plain padding: never linked
        return False
    return s1 == -s2 and site1 == site2 and unifiable_apart(t1, t2)


def partners(const):
    """For each port (j, p): the list of ports (j2, p2) of the constellation dual to it."""
    P = {}
    for j, star in enumerate(const):
        for p, r in enumerate(star):
            P[(j, p)] = [(j2, p2) for j2, s2 in enumerate(const)
                         for p2, r2 in enumerate(s2) if dual(r, r2)]
    return P


# ---------------------------------------------------------------- canonical form

def canonical(labels, adj):
    """labels[v] = star index; adj[(v, p)] = (v2, p2).  Port graphs: BFS from each root."""
    n = len(labels)
    best = None
    for root in range(n):
        order = {root: 0}
        queue = [root]
        rows = []
        i = 0
        while i < len(queue):
            v = queue[i]
            i += 1
            row = []
            ports = sorted(p for (w, p) in adj if w == v)
            for p in ports:
                w, q = adj[(v, p)]
                if w not in order:
                    order[w] = len(queue)
                    queue.append(w)
                row.append((p, order[w], q))
            rows.append((labels[v], tuple(row)))
        if len(queue) != n:
            raise ValueError('disconnected diagram')
        key = tuple(rows)
        if best is None or key < best:
            best = key
    return best


# ---------------------------------------------------------------- enumeration

def classes(const, bound):
    """Correct saturated ray-injective connected diagrams of `const` with at most `bound`
    vertices, up to isomorphism.  Returns (set of canonical forms, truncated flag)."""
    P = partners(const)
    found = set()
    truncated = [False]

    def open_ports(labels, adj):
        for v, j in enumerate(labels):
            for p in range(len(const[j])):
                if (v, p) not in adj and P[(j, p)]:
                    return (v, p)
        return None

    def rec(labels, adj, subst):
        port = open_ports(labels, adj)
        if port is None:
            found.add(canonical(labels, adj))
            return
        v, p = port
        j = labels[v]
        ray = const[j][p]
        # link to a free port of an existing vertex
        for w, jw in enumerate(labels):
            for q in range(len(const[jw])):
                if (w, q) in adj or (w, q) == (v, p):
                    continue
                if (jw, q) not in P[(j, p)]:
                    continue
                s2 = unify(scoped(ray[2], v), scoped(const[jw][q][2], w), subst)
                if s2 is None:
                    continue
                adj2 = dict(adj)
                adj2[(v, p)] = (w, q)
                adj2[(w, q)] = (v, p)
                rec(labels, adj2, s2)
        # link to a fresh vertex
        if len(labels) >= bound:
            truncated[0] = True
            return
        w = len(labels)
        for (j2, q) in P[(j, p)]:
            s2 = unify(scoped(ray[2], v), scoped(const[j2][q][2], w), subst)
            if s2 is None:
                continue
            adj2 = dict(adj)
            adj2[(v, p)] = (w, q)
            adj2[(w, q)] = (v, p)
            rec(labels + [j2], adj2, s2)

    for j in range(len(const)):
        rec([j], {}, {})
    return found, truncated[0]


def describe(const, form):
    out = []
    for idx, (lab, row) in enumerate(form):
        out.append('v%d=star%d%s' % (idx, lab, ''.join(
            ' p%d->v%d.p%d' % (p, w, q) for (p, w, q) in row)))
    return '; '.join(out)
