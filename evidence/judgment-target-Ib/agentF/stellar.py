"""Agent M: an independent evaluator of relative orthogonality in the localised stellar model.

Written from the Lean definitions (Experiments/LocalisedStellar/Core.lean and the main library),
not from agent A's scripts.

Terms: ('v', name) is a variable; ('f', head, args) an application (constants have args == ()).
Rays: ('s', sign, leaf, payload) is a site ray +/-leaf(payload), sign in {+1, -1};
      ('p', term) is a plain ray (padding), which has no colour and is never linked.
A star is a list of rays; its variables are local to it. A constellation is a list of stars.

Definitions followed:
- Dual (dual_siteRay_iff): opposite signs, one site, payloads unifiable with variables apart.
- Universe L (Core.Universe): linearBase (bounded support: automatic for finite lists; at most one
  partner for each ray; finitely many correct saturated classes) and every ray located at L.
- Orthogonal L X Y: Universe L (X + Y) and exactly one correct saturated class.
- Classes (RawConstellation.SingleClass / FiniteClasses): isomorphism classes of ray-injective,
  saturated (no linkable free port), correct (equations solvable, correct2022) diagrams.

Lemma D [hand, checked by brute force in validate.py]: with at most one partner per ray, the
ray-injective saturated diagrams are the finite connected covers of the components of the link
multigraph. A tree component has exactly one; a component with a cycle has n-fold connected
covers for every n; a solution of the base lifts to every cover.
"""
import itertools

# ---------------- terms and unification ----------------


def is_ground(t):
    if t[0] == 'v':
        return False
    return all(is_ground(a) for a in t[2])


def term_vars(t, acc=None):
    if acc is None:
        acc = set()
    if t[0] == 'v':
        acc.add(t[1])
    else:
        for a in t[2]:
            term_vars(a, acc)
    return acc


def scope(t, s):
    """Rename every variable x of t to (s, x): variables of different vertices kept apart."""
    if t[0] == 'v':
        return ('v', (s, t[1]))
    return ('f', t[1], tuple(scope(a, s) for a in t[2]))


def walk(t, sub):
    while t[0] == 'v' and t[1] in sub:
        t = sub[t[1]]
    return t


def occurs(x, t, sub):
    t = walk(t, sub)
    if t[0] == 'v':
        return t[1] == x
    return any(occurs(x, a, sub) for a in t[2])


def unify_into(a, b, sub):
    """Extend the substitution sub (in place) to unify a and b; return False on failure."""
    stack = [(a, b)]
    while stack:
        a, b = stack.pop()
        a, b = walk(a, sub), walk(b, sub)
        if a[0] == 'v' and b[0] == 'v' and a[1] == b[1]:
            continue
        if a[0] == 'v':
            if occurs(a[1], b, sub):
                return False
            sub[a[1]] = b
            continue
        if b[0] == 'v':
            if occurs(b[1], a, sub):
                return False
            sub[b[1]] = a
            continue
        if a[1] != b[1] or len(a[2]) != len(b[2]):
            return False
        stack.extend(zip(a[2], b[2]))
    return True


def solvable(equations):
    sub = {}
    for a, b in equations:
        if not unify_into(a, b, sub):
            return False
    return True

# ---------------- rays and links ----------------


def is_site(r):
    return r[0] == 's'


def dual(r1, r2):
    """dual_siteRay_iff: opposite signs, the same site, unifiable payloads (variables apart)."""
    if not (is_site(r1) and is_site(r2)):
        return False
    if r1[1] != -r2[1] or r1[2] != r2[2]:
        return False
    return solvable([(scope(r1[3], 0), scope(r2[3], 1))])


def union(X, Y):
    """The disjoint union: the stars of X, then those of Y (presentation is immaterial)."""
    return list(X) + list(Y)


def located(X, L):
    for star in X:
        for r in star:
            if is_site(r) and r[2] not in L:
                return False
    return True


def links(X):
    """All unordered links ((i, p), (j, q)) between dual rays, and the partner counts."""
    refs = [(i, p) for i, star in enumerate(X) for p in range(len(star))]
    out = []
    partners = {ref: 0 for ref in refs}
    for a in range(len(refs)):
        for b in range(a + 1, len(refs)):
            (i, p), (j, q) = refs[a], refs[b]
            if dual(X[i][p], X[j][q]):
                out.append((refs[a], refs[b]))
                partners[refs[a]] += 1
                partners[refs[b]] += 1
    return out, partners


def components(nv, edges):
    par = list(range(nv))

    def find(x):
        while par[x] != x:
            par[x] = par[par[x]]
            x = par[x]
        return x
    for (i, _), (j, _) in edges:
        ri, rj = find(i), find(j)
        if ri != rj:
            par[ri] = rj
    comp = {}
    for v in range(nv):
        comp.setdefault(find(v), []).append(v)
    return list(comp.values())


def cover_equations(X, verts, edges, vmap):
    """Equations of a diagram: vertices are diagram vertices with vmap[v] = star index; edges are
    ((v, p), (w, q)) between diagram ports."""
    eqs = []
    for (v, p), (w, q) in edges:
        eqs.append((scope(X[vmap[v]][p][3], v), scope(X[vmap[w]][q][3], w)))
    return eqs


def ground_sided(X, comp_edges):
    """Every link of the component has a ground payload on at least one side: then solvability
    is the same for every cover (each vertex's equations only match its payloads against ground
    terms, one star at a time)."""
    for (i, p), (j, q) in comp_edges:
        if not (is_ground(X[i][p][3]) or is_ground(X[j][q][3])):
            return False
    return True


def cyclic_covers(comp, comp_edges, degree):
    """All connected covers of the given degree, as (vertices, edges, vmap), built from permutation
    voltages on the edges of the component (every cover of a connected graph arises so)."""
    nv = len(comp)
    vid = {v: k for k, v in enumerate(comp)}
    perms = list(itertools.permutations(range(degree)))
    out = []
    for assign in itertools.product(perms, repeat=len(comp_edges)):
        verts = [(v, a) for v in comp for a in range(degree)]
        idx = {x: k for k, x in enumerate(verts)}
        vmap = {idx[(v, a)]: v for (v, a) in verts}
        edges = []
        for e, ((i, p), (j, q)) in enumerate(comp_edges):
            for a in range(degree):
                edges.append(((idx[(i, a)], p), (idx[(j, assign[e][a])], q)))
        # connectivity
        par = list(range(len(verts)))

        def find(x):
            while par[x] != x:
                par[x] = par[par[x]]
                x = par[x]
            return x
        for (v, _), (w, _) in edges:
            rv, rw = find(v), find(w)
            if rv != rw:
                par[rv] = rw
        if len({find(x) for x in range(len(verts))}) == 1:
            out.append((verts, edges, vmap))
    return out


class Verdict:
    def __init__(self):
        self.amop = True        # at most one partner
        self.located = True
        self.finite = True      # finitely many correct saturated classes
        self.classes = 0        # number of classes when finite
        self.general = False    # some cyclic component needed the bounded cover search
        self.comp_info = []

    @property
    def universe(self):
        return self.amop and self.located and self.finite


def evaluate(X, L, cover_degree=3):
    """Universe membership and class count of the constellation X at the location L."""
    V = Verdict()
    V.located = located(X, L)
    edges, partners = links(X)
    if any(c > 1 for c in partners.values()):
        V.amop = False
        return V
    comps = components(len(X), edges)
    for comp in comps:
        cs = set(comp)
        ce = [e for e in edges if e[0][0] in cs]
        is_tree = (len(ce) == len(comp) - 1)
        ident = {v: v for v in comp}
        base_ok = solvable(cover_equations(X, comp, ce, ident))
        if is_tree:
            V.classes += 1 if base_ok else 0
            V.comp_info.append(('tree', len(comp), base_ok))
            continue
        # a cycle: a solution of the base lifts to every cover, so infinitely many classes
        if base_ok:
            V.finite = False
            V.comp_info.append(('cycle', len(comp), True))
            continue
        if ground_sided(X, ce):
            V.comp_info.append(('cycle', len(comp), False))
            continue  # every cover is unsolvable
        # general case: bounded search through covers of degree 2..cover_degree
        V.general = True
        found = False
        for d in range(2, cover_degree + 1):
            for verts, cedges, vmap in cyclic_covers(comp, ce, d):
                if solvable(cover_equations(X, verts, cedges, vmap)):
                    found = True
                    break
            if found:
                break
        if found:
            V.finite = False  # a solvable cover; its own covers are solvable too
        V.comp_info.append(('cycle-general', len(comp), found))
    return V


def orthogonal(L, T, N, cover_degree=3):
    V = evaluate(union(T, N), L, cover_degree)
    return V.universe and V.finite and V.classes == 1, V


def in_universe(T, L, cover_degree=3):
    V = evaluate(T, L, cover_degree)
    return V.universe

# ---------------- ground payloads of the model ----------------

LEFT = ('f', 'l', ())
RIGHT = ('f', 'r', ())
X = ('v', 'X')


def colour(c):
    return LEFT if c == 0 else RIGHT


BLANK = [('p', ('v', 0))]  # blank = [X]: one plain ray
