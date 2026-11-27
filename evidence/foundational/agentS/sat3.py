"""Three saturations on small located constellations (agent S, #58 D2, task 1).

Simplified model of the library's ray-injective execution (Execution.lean,
RayInjectiveSaturation.lean), written for checking hand claims; it proves nothing
universal.

* term: ('v', name) | ('c', name) | ('f', name, (args...))
* ray: (sign, site, payload); sign +1 / -1 for a site ray, 0 for plain padding
* two rays are dual when the signs are opposite and nonzero, the sites are equal,
  and the payloads unify with their variables kept apart (Core.dual_siteRay_iff)
* a diagram: connected multigraph, vertices labelled by star indices (copies allowed),
  each edge joins two ports (vertex, ray position) whose rays are dual; each port
  carries at most one edge (ray-injective); no edge joins a port to itself
* correct: the edge equations, one variable scope per vertex, have a common solution
* static saturation (iii-s): no free port whose ray has a dual ray in the constellation
  (rayInjectiveSaturated_iff_not_linkable)
* maximal-correct (iii-m): correct, and no one-step extension (new vertex or new edge
  between existing free ports) is correct
* complete (iii-c): correct, and no free port carries a site ray
Classes are diagrams up to label- and port-preserving isomorphism.  Enumeration is
bounded by a vertex count; `hit` reports whether a correct diagram at the bound still
had a correct extension (then (iii-m) counts are lower bounds).
"""

import sys
from itertools import count

def V(n): return ('v', n)
def C(n): return ('c', n)
def F(n, *a): return ('f', n, tuple(a))

def scoped(t, sc):
    if t[0] == 'v':
        return ('v', (sc, t[1]))
    if t[0] == 'c':
        return t
    return ('f', t[1], tuple(scoped(a, sc) for a in t[2]))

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
    return any(occurs(x, a, s) for a in t[2])

def unify(a, b, s):
    a = walk(a, s); b = walk(b, s)
    if a == b:
        return s
    if a[0] == 'v':
        if occurs(a[1], b, s):
            return None
        s2 = dict(s); s2[a[1]] = b
        return s2
    if b[0] == 'v':
        return unify(b, a, s)
    if a[0] == 'c' or b[0] == 'c':
        return None
    if a[1] != b[1] or len(a[2]) != len(b[2]):
        return None
    for x, y in zip(a[2], b[2]):
        s = unify(x, y, s)
        if s is None:
            return None
    return s

def dual(r, q):
    if r[0] == 0 or q[0] == 0 or r[0] != -q[0] or r[1] != q[1]:
        return False
    return unify(scoped(r[2], 'L'), scoped(q[2], 'R'), {}) is not None

class Const:
    def __init__(self, stars):
        self.stars = [tuple(s) for s in stars]
        self.partners = {}
        for k, s in enumerate(self.stars):
            for j, r in enumerate(s):
                self.partners[(k, j)] = [(k2, j2) for k2, s2 in enumerate(self.stars)
                                         for j2, r2 in enumerate(s2) if dual(r, r2)]

    def h3(self):
        return all(len(v) <= 1 for v in self.partners.values())

# a diagram: (labels tuple, edges frozenset of ((v,j),(w,j2)) with (v,j) < (w,j2))

def used_ports(edges):
    u = set()
    for a, b in edges:
        u.add(a); u.add(b)
    return u

def correct(C_, labels, edges):
    s = {}
    for (v, j), (w, j2) in edges:
        r = C_.stars[labels[v]][j]; q = C_.stars[labels[w]][j2]
        s = unify(scoped(r[2], v), scoped(q[2], w), s)
        if s is None:
            return False
    return True

def canon(labels, edges):
    n = len(labels)
    adj = {v: {} for v in range(n)}
    for (v, j), (w, j2) in edges:
        adj[v][j] = (w, j2); adj[w][j2] = (v, j)
    best = None
    for root in range(n):
        order = {root: 0}; queue = [root]; i = 0
        while i < len(queue):
            v = queue[i]; i += 1
            for j in sorted(adj[v]):
                w, _ = adj[v][j]
                if w not in order:
                    order[w] = len(order); queue.append(w)
        if len(order) < n:
            continue
        lab = tuple(labels[v] for v in sorted(order, key=order.get))
        es = []
        for (v, j), (w, j2) in edges:
            a = (order[v], j); b = (order[w], j2)
            es.append((a, b) if a <= b else (b, a))
        key = (lab, tuple(sorted(es)))
        if best is None or key < best:
            best = key
    return best

def extensions(C_, labels, edges):
    """All one-step extensions: (labels, edges)."""
    used = used_ports(edges)
    out = []
    for v, k in enumerate(labels):
        for j in range(len(C_.stars[k])):
            if (v, j) in used:
                continue
            for (k2, j2) in C_.partners[(k, j)]:
                # external
                w = len(labels)
                e = ((v, j), (w, j2))
                out.append((labels + (k2,), edges | {e}))
                # internal
                for w2, kk in enumerate(labels):
                    if kk != k2 or (w2, j2) in used or (w2, j2) == (v, j):
                        continue
                    a, b = (v, j), (w2, j2)
                    e = (a, b) if a <= b else (b, a)
                    if e in edges:
                        continue
                    out.append((labels, edges | {e}))
    return out

def enumerate_diagrams(C_, bound, max_edges=None):
    seen = {}
    frontier = []
    for k in range(len(C_.stars)):
        d = ((k,), frozenset())
        key = canon(*d)
        if key not in seen:
            seen[key] = d; frontier.append(d)
    while frontier:
        new = []
        for labels, edges in frontier:
            for l2, e2 in extensions(C_, labels, edges):
                if len(l2) > bound:
                    continue
                if max_edges is not None and len(e2) > max_edges:
                    continue
                key = canon(l2, frozenset(e2))
                if key not in seen:
                    seen[key] = (l2, frozenset(e2)); new.append((l2, frozenset(e2)))
        frontier = new
    return list(seen.values())

def classes(C_, bound, max_edges=None):
    ds = enumerate_diagrams(C_, bound, max_edges)
    stat, maxc, comp = [], [], []
    hit = False
    for labels, edges in ds:
        if not correct(C_, labels, edges):
            continue
        used = used_ports(edges)
        free = [(v, j) for v, k in enumerate(labels) for j in range(len(C_.stars[k]))
                if (v, j) not in used]
        if all(not C_.partners[(labels[v], j)] for v, j in free):
            stat.append((labels, edges))
        if all(C_.stars[labels[v]][j][0] == 0 for v, j in free):
            comp.append((labels, edges))
        ok = True
        for l2, e2 in extensions(C_, labels, edges):
            if correct(C_, l2, e2):
                ok = False
                if len(l2) > bound or (max_edges is not None and len(e2) > max_edges):
                    hit = True
                break
        if ok:
            maxc.append((labels, edges))
    return stat, maxc, comp, hit

def show(name, stars, bound=6, max_edges=None):
    C_ = Const(stars)
    st, mx, cp, hit = classes(C_, bound, max_edges)
    print(f"{name}: H3={C_.h3()} static={len(st)} maxcorrect={len(mx)} complete={len(cp)}"
          f" (bound {bound}{', mc lower bound' if hit else ''})")
    for labels, edges in mx:
        print("   mc:", labels, sorted(edges))
    return st, mx, cp, hit

if __name__ == '__main__':
    x, y, z, X, Y, W = V('x'), V('y'), V('z'), V('X'), V('Y'), V('W')
    l, r, a, b, c, d = C('l'), C('r'), C('a'), C('b'), C('c'), C('d')
    blank = [(0, 'p', X)]
    L = [(+1, 0, x), (-1, 1, x), (+1, 2, y), (-1, 3, y)]
    N = [(+1, 0, x), (-1, 1, x), (+1, 2, y), (-1, 3, z)]
    col = [[(-1, 0, l)], [(+1, 1, l)], [(-1, 2, l)], [(+1, 3, r)]]
    which = sys.argv[1] if len(sys.argv) > 1 else 'all'
    if which in ('all', 'm21'):
        show("L + colour test", [L, blank] + col)
        show("N + colour test", [N, blank] + col)
    if which in ('all', 'tprime'):
        Tp = [(-1, 2, a), (+1, 3, b)]
        show("L + T'", [L, Tp], bound=7)
        show("N + T'", [N, Tp], bound=7)
        show("L + blank + T'", [L, blank, Tp], bound=7)
        Npr = [(+1, 0, x), (-1, 1, W), (+1, 2, y), (-1, 3, y)]
        Tpp = [(-1, 0, c), (+1, 1, d)]
        show("L + T''", [L, Tpp], bound=7)
        show("N' + T''", [Npr, Tpp], bound=7)
        show("N' + T'", [Npr, Tp], bound=7)
        show("N + T''", [N, Tpp], bound=7)
    if which in ('all', 'cyc2'):
        show("[+c(X),+d(X)] + [-c(a),-d(b)]",
             [[(+1, 'c', X), (+1, 'd', X)], [(-1, 'c', a), (-1, 'd', b)]], bound=7)
    if which in ('all', 'preex'):
        Phi = [[(+1, 'a', X), (+1, 'b', X)], [(-1, 'b', C('0'))],
               [(-1, 'a', Y), (+1, 'c', Y)], [(-1, 'c', C('1'))]]
        show("PreExecution Phi (A u B)", Phi)
    if which in ('all', 'sigma'):
        g = lambda t: F('g', t); f = lambda t: F('f', t)
        Sex = [[(0, 'u', g(X)), (0, 'u', f(X)), (+1, 'a', f(X))],
               [(-1, 'a', Y), (+1, 'b', Y)],
               [(0, 'u', X), (-1, 'b', g(X))],
               [(+1, 'b', X), (0, 'u', X)]]
        show("ES2020 Sigma_ex", Sex)
