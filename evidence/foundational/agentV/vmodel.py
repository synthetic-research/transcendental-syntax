"""Verifier V's own diagram model (independent of sat3.py and r0diagrams.py).

Terms: ('v', name) variables, ('f', head, (args...)) applications; constants are 0-ary.
Rays: ('s', sign, site, payload) site rays; ('p', payload) plain rays (padding, anchor).
A constellation is a list of stars (lists of rays). Variables are local to a star.

Links (regime R01, intrinsic): two site rays with opposite signs, the same site and payloads
unifiable with variables kept apart. Links may join two rays of one star (self-loop) or two
occurrences of one star. Role links (R11) are obtained by the caller painting signs.

Diagrams: finite connected multigraphs, vertices labelled by star indices (reuse allowed),
each edge joins (vertex, ray position) to (vertex, ray position) along a link, each port used
at most once (ray-injective), no edge from a port to itself. Correct: the edge equations,
with one variable scope per vertex, are jointly unifiable. Saturated (static, the library's
`rayInjectiveSaturated_iff_not_linkable`): no free port whose ray has a link in the
constellation. Classes: up to label- and port-preserving isomorphism (BFS canonical form).

The search starts from every star, always links the first free linkable port in every
possible way (to a free port of an existing vertex, or to a new vertex), and prunes
incorrect partial diagrams (correctness is antitone in extension). Every correct saturated
diagram with at most `bound` vertices is reached. `hit` records that a correct unsaturated
partial diagram needed a vertex beyond the bound (then counts are lower bounds).
"""
import itertools

def V(n): return ('v', n)
def F(h, *a): return ('f', h, tuple(a))
def C(h): return ('f', h, ())
def dot(a, b): return F('dot', a, b)

ANC = ('p', C('ANCHOR'))

def walk(t, s):
    while t[0] == 'v' and t in s:
        t = s[t]
    return t

def occurs(v, t, s):
    t = walk(t, s)
    if t == v:
        return True
    if t[0] == 'f':
        return any(occurs(v, a, s) for a in t[2])
    return False

def unify(a, b, s):
    """Return an extended substitution or None. s is not mutated."""
    stack = [(a, b)]
    s = dict(s)
    while stack:
        x, y = stack.pop()
        x = walk(x, s); y = walk(y, s)
        if x == y:
            continue
        if x[0] == 'v':
            if occurs(x, y, s):
                return None
            s[x] = y
        elif y[0] == 'v':
            if occurs(y, x, s):
                return None
            s[y] = x
        else:
            if x[1] != y[1] or len(x[2]) != len(y[2]):
                return None
            stack.extend(zip(x[2], y[2]))
    return s

def rename(t, tag):
    if t[0] == 'v':
        return ('v', (t[1], tag))
    return ('f', t[1], tuple(rename(a, tag) for a in t[2]))

def is_site(r): return r[0] == 's'

class Const:
    def __init__(self, stars):
        self.stars = stars
        # dependency edges per port
        self.partners = {}
        for i, si in enumerate(stars):
            for p, r in enumerate(si):
                self.partners[(i, p)] = []
        for i, si in enumerate(stars):
            for p, r in enumerate(si):
                if not is_site(r):
                    continue
                for j, sj in enumerate(stars):
                    for q, u in enumerate(sj):
                        if not is_site(u) or (i, p) == (j, q):
                            continue
                        if r[1] == -u[1] and r[2] == u[2]:
                            if unify(rename(r[3], 'A'), rename(u[3], 'B'), {}) is not None:
                                self.partners[(i, p)].append((j, q))

    def linkable(self, i, p):
        return bool(self.partners[(i, p)])

def canon(labels, adj):
    """adj: dict (v,p) -> (w,q). Canonical form of a connected port graph."""
    n = len(labels)
    best = None
    for root in range(n):
        ids = {root: 0}
        order = [root]
        k = 0
        while k < len(order):
            v = order[k]; k += 1
            ports = sorted(p for (u, p) in adj if u == v)
            for p in ports:
                w, q = adj[(v, p)]
                if w not in ids:
                    ids[w] = len(order); order.append(w)
        if len(order) != n:
            return None  # disconnected (should not happen)
        enc = []
        for v in order:
            ports = sorted(p for (u, p) in adj if u == v)
            enc.append((labels[v], tuple((p, ids[adj[(v, p)][0]], adj[(v, p)][1]) for p in ports)))
        enc = tuple(enc)
        if best is None or enc < best:
            best = enc
    return best

def classes(K, bound):
    """Return (dict canon -> (labels, adj, subst), hit)."""
    found = {}
    hit = [False]
    stars = K.stars

    def first_free(labels, adj):
        for v, lab in enumerate(labels):
            for p in range(len(stars[lab])):
                if (v, p) not in adj and K.linkable(lab, p):
                    return v, p
        return None

    def grow(labels, adj, s):
        ff = first_free(labels, adj)
        if ff is None:
            c = canon(labels, adj)
            if c not in found:
                found[c] = (list(labels), dict(adj), s)
            return
        v, p = ff
        lab = labels[v]
        tv = rename(stars[lab][p][3], v)
        for (j, q) in K.partners[(lab, p)]:
            # existing vertices
            for w, labw in enumerate(labels):
                if labw != j or (w, q) in adj or (w, q) == (v, p):
                    continue
                s2 = unify(tv, rename(stars[j][q][3], w), s)
                if s2 is None:
                    continue
                adj2 = dict(adj); adj2[(v, p)] = (w, q); adj2[(w, q)] = (v, p)
                grow(labels, adj2, s2)
            # new vertex
            if len(labels) >= bound:
                hit[0] = True
                continue
            w = len(labels)
            s2 = unify(tv, rename(stars[j][q][3], w), s)
            if s2 is None:
                continue
            adj2 = dict(adj); adj2[(v, p)] = (w, q); adj2[(w, q)] = (v, p)
            grow(labels + [j], adj2, s2)

    for i in range(len(stars)):
        grow([i], {}, {})
    return found, hit[0]

def anchored_report(K, found):
    """For each class: (has anchor, no free site port, size)."""
    out = []
    for c, (labels, adj, s) in found.items():
        has_anc = any(ANC in K.stars[l] for l in labels)
        free_site = any((v, p) not in adj and is_site(K.stars[l][p])
                        for v, l in enumerate(labels) for p in range(len(K.stars[l])))
        out.append((has_anc, not free_site, len(labels)))
    return out

def at_most_one_partner(K):
    return all(len(ps) <= 1 for ps in K.partners.values())

def anchored_success(K, bound, require_h3=False):
    """Strict anchored pole: exactly one class in all, containing the anchor, with no site
    ray in its residual. Returns (verdict, nclasses, hit, report). verdict None = undecided."""
    if require_h3 and not at_most_one_partner(K):
        return (False, None, False, 'H3 fails')
    found, hit = classes(K, bound)
    rep = anchored_report(K, found)
    n = len(found)
    if n >= 2:
        return (False, n, hit, rep)
    if n == 1:
        ok = rep[0][0] and rep[0][1]
        if not ok:
            return (False, n, hit, rep)
        return (None if hit else True, n, hit, rep)
    return (None if hit else False, n, hit, rep)
