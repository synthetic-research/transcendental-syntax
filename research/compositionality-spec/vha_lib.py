"""Agent VHA: an independent enumerator for enriched stellar execution, with expansion,
contraction, automorphisms and reattachments, written on top of stellar.py's term layer
(unify, dual, canon_star) but not on its Execution class.

Objects
- ray: stellar.py's ('c', pol, colour, args) or ('n', term); a labelled ray is (value, label).
- labelled star: tuple of labelled rays; values share one scope, labels each their own.
- enriched object: (L, Sig), L a list of labelled stars, Sig a list of template rays.

Bounds
- weight(star) := number of neutral rays.  Neutral rays never link, so every one of them is
  free in every diagram, and the entry of a class lists them.  When every star has weight >= 1,
  a class with entry e has at most |neutral(e)| vertices.  `WExec(..., K)` enumerates exactly
  the correct saturated classes of weight <= K, so it is complete for every entry with at most K
  neutral rays.  Residual stars of a hiding carry all neutral rays of their class, so the same
  holds on the hidden side.
"""
import collections
import itertools
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from stellar import (V, Fn, ZERO, ONE, S, ray, neutral, t_rename, r_rename, unify, resolve,  # noqa
                     r_resolve, erase, dual, canon_star, show_ray, show_star, show_term)


def is_neutral(r):
    return r[0] == 'n'


def colour(r):
    return r[2] if r[0] == 'c' else None


def weight(star):
    return sum(1 for (v, _) in star if v[0] == 'n')


def lab_rename_apart(l, tag):
    return r_rename(l, lambda x, tag=tag: ('lab', tag, x))


# ------------------------------------------------------------------ canonical labelled stars

def canon_label(l):
    names = {}

    def f(x):
        if x not in names:
            names[x] = len(names)
        return names[x]
    return r_rename(l, f)


def _vshape(r):
    return r_rename(r, lambda x: '_')


def _ray_has_var(r):
    def hv(t):
        return t[0] == 'v' or (t[0] == 'f' and any(hv(a) for a in t[2]))
    if r[0] == 'c':
        return any(hv(a) for a in r[3])
    return hv(r[1])


def _occ_term(t, path, out):
    if t[0] == 'v':
        out.append((t[1], path))
        return
    for i, a in enumerate(t[2]):
        _occ_term(a, path + (i,), out)


def _ray_occ(r):
    out = []
    if r[0] == 'c':
        for i, a in enumerate(r[3]):
            _occ_term(a, (i,), out)
    else:
        _occ_term(r[1], (), out)
    return out


def _skey(v):
    """A sortable rendering of a value with every variable blanked (types made uniform)."""
    return repr(_vshape(v))


def canon_items(items):
    """Canonical form of a list of (value ray, extra) items up to joint renaming of the values'
    variables and permutation of the items; `extra` must be renaming-invariant and is compared
    through repr.  Individualisation-refinement: colour refinement on items and variables, then
    branching on the first non-singleton class (one branch per literally distinct item), taking the
    least leaf key.  Exact (the search tree is isomorphism-invariant)."""
    n = len(items)
    if n == 0:
        return ()
    occ = [_ray_occ(v) for (v, _) in items]
    init = [(_skey(v), repr(x)) for (v, x) in items]
    ranks = {s: r for r, s in enumerate(sorted(set(init)))}
    col0 = [ranks[s] for s in init]
    lit = [repr(it) for it in items]

    def refine(col):
        while True:
            vs = collections.defaultdict(list)
            for i in range(n):
                for (x, p) in occ[i]:
                    vs[x].append((col[i], p))
            vsig = {x: tuple(sorted(l)) for x, l in vs.items()}
            sig = [(col[i], tuple(vsig[x] for (x, p) in occ[i])) for i in range(n)]
            rk = {s: r for r, s in enumerate(sorted(set(sig)))}
            new = [rk[s] for s in sig]
            if len(set(new)) == len(set(col)):
                return new
            col = new

    def leaf_key(col):
        order = sorted(range(n), key=lambda i: (col[i], lit[i]))
        names = {}

        def f(x):
            if x not in names:
                names[x] = len(names)
            return names[x]
        return tuple((repr(r_rename(items[i][0], f)), repr(items[i][1])) for i in order)

    best = [None]

    def search(col):
        col = refine(col)
        classes = collections.defaultdict(list)
        for i in range(n):
            classes[col[i]].append(i)
        target = None
        for c in sorted(classes):
            mem = classes[c]
            if len(mem) > 1 and len(set(lit[i] for i in mem)) > 1:
                target = mem
                break
        if target is None:
            k = leaf_key(col)
            if best[0] is None or k < best[0]:
                best[0] = k
            return
        done = set()
        for i in target:
            if lit[i] in done:
                continue
            done.add(lit[i])
            col2 = [2 * c + 1 for c in col]
            col2[i] = 2 * col[i]
            rk = {s: r for r, s in enumerate(sorted(set(col2)))}
            search([rk[c] for c in col2])
    search(col0)
    return best[0]


def canon_star2(values):
    return canon_items([(v, None) for v in values])


def canon_lstar(lstar, limit=None):
    """A labelled star up to joint renaming of values, independent renaming of each label and
    permutation of positions."""
    return canon_items([(v, canon_label(l)) for (v, l) in lstar])


def show_lstar(s):
    out = []
    for (v, l) in s:
        if canon_label(v) == canon_label(l):
            out.append(show_ray(v))
        else:
            out.append('%s{%s}' % (show_ray(v), show_ray(l)))
    return '[' + ', '.join(out) + ']'


# ------------------------------------------------------------------ diagrams up to isomorphism

def refined_colours(labels, matching):
    """An isomorphism-invariant colouring of the vertices refining the star index: colour
    refinement on (own colour, sorted (position, neighbour colour, neighbour position))."""
    n = len(labels)
    inc = collections.defaultdict(list)
    for (p, q) in matching:
        inc[p[0]].append((p[1], q[0], q[1]))
        inc[q[0]].append((q[1], p[0], p[1]))
    rk = {s: r for r, s in enumerate(sorted(set(labels)))}
    col = [rk[l] for l in labels]
    while True:
        sig = [(col[v], tuple(sorted((k, col[w], l) for (k, w, l) in inc[v]))) for v in range(n)]
        rk = {s: r for r, s in enumerate(sorted(set(sig)))}
        new = [rk[s] for s in sig]
        if len(set(new)) == len(set(col)):
            return new
        col = new


def canon_diagram(labels, matching):
    """Canonical key of a diagram (vertex star indices, list of edges between ports), under
    isomorphisms preserving star indices, positions and incidence.  Returns (key, mapping) with
    mapping[v] the canonical position of vertex v.  Vertices are first split by an invariant
    refined colouring; all orderings within each colour class are tried."""
    n = len(labels)
    col = refined_colours(labels, matching)
    groups = collections.OrderedDict()
    for v in sorted(range(n), key=lambda v: col[v]):
        groups.setdefault(col[v], []).append(v)
    glist = list(groups.values())
    canon_labels = tuple((labels[g[0]], col[g[0]]) for g in glist for _ in g)
    best = None
    bestmap = None
    starts = []
    s = 0
    for g in glist:
        starts.append(s)
        s += len(g)
    for perms in itertools.product(*[itertools.permutations(g) for g in glist]):
        mp = {}
        for st, pg in zip(starts, perms):
            for i, v in enumerate(pg):
                mp[v] = st + i
        edges = []
        for (p, q) in matching:
            a = (mp[p[0]], p[1])
            b = (mp[q[0]], q[1])
            edges.append((a, b) if a <= b else (b, a))
        key = (canon_labels, tuple(sorted(edges)))
        if best is None or key < best:
            best = key
            bestmap = dict(mp)
    return best, bestmap


def automorphisms(labels, matching):
    """All automorphisms (vertex permutations preserving star index and the edge multiset);
    they preserve the refined colouring, so only permutations inside its classes are tried."""
    n = len(labels)
    col = refined_colours(labels, matching)
    groups = collections.OrderedDict()
    for v in range(n):
        groups.setdefault(col[v], []).append(v)
    glist = list(groups.values())
    E = collections.Counter()
    for (p, q) in matching:
        E[frozenset([p, q]) if p != q else frozenset([p])] += 1
    out = []
    for perms in itertools.product(*[itertools.permutations(g) for g in glist]):
        mp = {}
        for g, pg in zip(glist, perms):
            for a, b in zip(g, pg):
                mp[a] = b
        E2 = collections.Counter()
        for (p, q) in matching:
            a = (mp[p[0]], p[1])
            b = (mp[q[0]], q[1])
            E2[frozenset([a, b]) if a != b else frozenset([a])] += 1
        if E2 == E:
            out.append(mp)
    return out


def connected(n, matching):
    parent = list(range(n))

    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x
    for (p, q) in matching:
        a, b = find(p[0]), find(q[0])
        if a != b:
            parent[a] = b
    r = find(0)
    return all(find(v) == r for v in range(n))


# ------------------------------------------------------------------ execution, weight-bounded

class WExec:
    """Correct saturated ray-injective classes of weight <= K of the enriched object
    (stars, support) for the selection `sel` (None: every colour).

    - edges join ports whose *labels* are Dual (for sel);
    - a port is linkable when its label is Dual (for sel) to a label of some star or to a
      template of the support; saturation: every linkable port is linked;
    - correctness: the equations between *values*, one scope per vertex, are solvable.
    Every star must have weight >= 1 unless `allow_weightless` (then max_vertices bounds)."""

    def __init__(self, stars, K, support=(), sel=None, max_vertices=None, max_matchings=3_000_000,
                 allow_weightless=False):
        self.stars = [tuple(s) for s in stars]
        self.K = K
        self.support = list(support)
        self.sel = sel
        self.max_matchings = max_matchings
        self.w = [weight(s) for s in self.stars]
        if not allow_weightless:
            assert all(w >= 1 for w in self.w), 'a star without a neutral ray'
        self.max_vertices = max_vertices if max_vertices is not None else K
        self.truncated = False
        self._partners()
        self.classes = []
        self.bykey = {}
        self._run()

    def _partners(self):
        st = self.stars
        self.ports = [(i, k) for i, s in enumerate(st) for k in range(len(s))]
        self.part = {}
        self.linkable = {}
        for (i, k) in self.ports:
            li = st[i][k][1]
            self.part[(i, k)] = set()
            for (j, l) in self.ports:
                if dual(li, st[j][l][1], self.sel):
                    self.part[(i, k)].add((j, l))
            self.linkable[(i, k)] = bool(self.part[(i, k)]) or any(
                dual(li, t, self.sel) for t in self.support)

    def _multisets(self):
        m = len(self.stars)
        order = list(range(m))

        def rec(start, wleft, nleft, cur):
            if cur:
                yield tuple(cur)
            if nleft == 0:
                return
            for i in range(start, m):
                wi = self.w[i]
                if wi <= wleft:
                    cur.append(i)
                    yield from rec(i, wleft - wi, nleft - 1, cur)
                    cur.pop()
        yield from rec(0, self.K, self.max_vertices, [])

    def _run(self):
        st = self.stars
        seen = set()
        for labels in self._multisets():
            n = len(labels)
            ports = [(v, k) for v in range(n) for k in range(len(st[labels[v]]))
                     if self.linkable[(labels[v], k)]]
            if len(ports) % 2:
                continue
            bal = collections.Counter()
            for (v, k) in ports:
                r = st[labels[v]][k][1]
                bal[r[2]] += r[1]
            if any(bal.values()):
                continue
            count = 0
            for matching in self._matchings(labels, ports):
                count += 1
                if count > self.max_matchings:
                    self.truncated = True
                    break
                if not connected(n, matching):
                    continue
                sol = self._solve(labels, matching)
                if sol is None:
                    continue
                key, _ = canon_diagram(labels, matching)
                if key in seen:
                    continue
                seen.add(key)
                rec = self._record(labels, matching, sol, key)
                self.bykey[key] = len(self.classes)
                self.classes.append(rec)

    def _matchings(self, labels, ports):
        def rec(rem):
            if not rem:
                yield []
                return
            p = rem[0]
            ip = (labels[p[0]], p[1])
            for q in rem[1:]:
                iq = (labels[q[0]], q[1])
                if iq in self.part[ip]:
                    rest = [x for x in rem[1:] if x != q]
                    for mm in rec(rest):
                        yield [(p, q)] + mm
        return rec(list(ports))

    def _solve(self, labels, matching):
        return solve_values(self.stars, labels, matching)

    def _record(self, labels, matching, sol, key):
        st = self.stars
        used = set()
        for (p, q) in matching:
            used.add(p)
            used.add(q)
        free = []
        for v, l in enumerate(labels):
            for k in range(len(st[l])):
                if (v, k) not in used:
                    val = r_rename(st[l][k][0], lambda x, v=v: (v, x))
                    free.append(((v, k), r_resolve(val, sol), st[l][k][1]))
        entry = canon_star2([f[1] for f in free])
        lentry = canon_lstar([(f[1], f[2]) for f in free])
        return {'labels': tuple(labels), 'matching': list(matching), 'sol': sol, 'key': key,
                'free': free, 'entry': entry, 'lentry': lentry, 'size': len(labels),
                'weight': sum(self.w[l] for l in labels)}

    def entries(self):
        return collections.Counter(c['entry'] for c in self.classes)

    def lentries(self):
        return collections.Counter(c['lentry'] for c in self.classes)


def solve_values(stars, labels, matching):
    s = {}
    for (p, q) in matching:
        rp = stars[labels[p[0]]][p[1]][0]
        rq = stars[labels[q[0]]][q[1]][0]
        a = r_rename(rp, lambda x, v=p[0]: (v, x))
        b = r_rename(rq, lambda x, v=q[0]: (v, x))
        s = unify(erase(a), erase(b), s)
        if s is None:
            return None
    return s


def residual_star(cls, tag):
    """The labelled residual of a class: values jointly renamed, labels renamed apart."""
    names = {}

    def f(x):
        if x not in names:
            names[x] = ('r', tag, len(names))
        return names[x]
    out = []
    for (pk, val, label) in cls['free']:
        out.append((r_rename(val, f), lab_rename_apart(label, (tag, pk))))
    return tuple(out)


# ------------------------------------------------------------------ hiding

def labels_of(L):
    return [r[1] for s in L for r in s]


def hide(L, Sig, A, K, **kw):
    """hide_A(L, Sig), weight-bounded: L' lists the residuals of the A-classes of weight <= K
    (saturated relative to Sig + labels(L)); Sig' = Sig + labels(L).  Returns (ex, L', Sig')."""
    Sig2 = list(Sig) + labels_of(L)
    ex = WExec(L, K, support=Sig2, sel=set(A), **kw)
    Lp = [residual_star(c, ('h', id(ex), i)) for i, c in enumerate(ex.classes)]
    return ex, Lp, Sig2


# ------------------------------------------------------------------ expansion, contraction

def expand(dprime, hid_ex, nLp, nL, Sstars):
    """exp(delta') as (labels, matching) over L ++ L_W, for delta' over L' ++ L_W, where L'[i] is
    the residual of hid_ex.classes[i]."""
    labels = []
    edges = []
    portmap = {}
    copies = []
    for v, i in enumerate(dprime['labels']):
        base = len(labels)
        if i < nLp:
            c = hid_ex.classes[i]
            for j in c['labels']:
                labels.append(j)
            for (p, q) in c['matching']:
                edges.append(((base + p[0], p[1]), (base + q[0], q[1])))
            for k, (pk, _, _) in enumerate(c['free']):
                portmap[(v, k)] = (base + pk[0], pk[1])
            copies.append(list(range(base, len(labels))))
        else:
            labels.append(i - nLp + nL)
            for k in range(len(Sstars[i])):
                portmap[(v, k)] = (base, k)
    for (p, q) in dprime['matching']:
        edges.append((portmap[p], portmap[q]))
    return tuple(labels), edges, copies


def free_port_perm(c, mp):
    """The permutation of a class's free-port positions induced by an automorphism mp."""
    idx = {pk: k for k, (pk, _, _) in enumerate(c['free'])}
    return tuple(idx[(mp[pk[0]], pk[1])] for (pk, _, _) in c['free'])


def reattachments(dprime, hid_ex, nLp, auts_of):
    """All reattachments delta'^alpha, as (labels, matching) over L' ++ L_W."""
    res_vertices = [v for v, i in enumerate(dprime['labels']) if i < nLp]
    choices = []
    for v in res_vertices:
        c = hid_ex.classes[dprime['labels'][v]]
        choices.append(sorted(set(free_port_perm(c, mp) for mp in auts_of(dprime['labels'][v]))))
    out = []
    for combo in itertools.product(*choices):
        al = dict(zip(res_vertices, combo))

        def mv(p):
            if p[0] in al:
                return (p[0], al[p[0]][p[1]])
            return p
        out.append((dprime['labels'], [(mv(p), mv(q)) for (p, q) in dprime['matching']]))
    return out


def a_components(labels, matching, stars, A, nL):
    """The A-components lying in L (vertices with star index < nL), as lists of vertices."""
    n = len(labels)
    parent = list(range(n))

    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x
    for (p, q) in matching:
        l1 = stars[labels[p[0]]][p[1]][1]
        if colour(l1) in A:
            a, b = find(p[0]), find(q[0])
            if a != b:
                parent[a] = b
    comps = collections.defaultdict(list)
    for v in range(n):
        if labels[v] < nL:
            comps[find(v)].append(v)
    return list(comps.values())


def contract(delta, stars_U, A, nL, hid_ex, nLp):
    """con(delta) over L' ++ L_W for a class delta over L ++ L_W, with chosen isomorphisms; also
    returns whether every A-component is a class of the hidden execution (Lemma 2.2)."""
    labels, matching = delta['labels'], delta['matching']
    comps = a_components(labels, matching, stars_U, A, nL)
    vmap = {}
    newlabels = []
    portmap = {}
    for comp in comps:
        cs = set(comp)
        sub_edges = [(p, q) for (p, q) in matching if p[0] in cs and q[0] in cs and
                     colour(stars_U[labels[p[0]]][p[1]][1]) in A]
        loc = {v: i for i, v in enumerate(comp)}
        sl = tuple(labels[v] for v in comp)
        se = [((loc[p[0]], p[1]), (loc[q[0]], q[1])) for (p, q) in sub_edges]
        key, mp = canon_diagram(sl, se)
        if key not in hid_ex.bykey:
            return None, False
        ci = hid_ex.bykey[key]
        c = hid_ex.classes[ci]
        _, mprep = canon_diagram(c['labels'], c['matching'])
        inv = {cv: u for u, cv in mprep.items()}
        phi = {v: inv[mp[loc[v]]] for v in comp}       # beta vertex -> representative vertex
        idx = {pk: k for k, (pk, _, _) in enumerate(c['free'])}
        nv = len(newlabels)
        newlabels.append(ci)
        for v in comp:
            for k in range(len(stars_U[labels[v]])):
                rp = (phi[v], k)
                if rp in idx:
                    portmap[(v, k)] = (nv, idx[rp])
        for v in comp:
            vmap[v] = nv
    for v, l in enumerate(labels):
        if l >= nL:
            nv = len(newlabels)
            newlabels.append(l - nL + nLp)
            for k in range(len(stars_U[l])):
                portmap[(v, k)] = (nv, k)
            vmap[v] = nv
    newm = []
    for (p, q) in matching:
        if vmap[p[0]] == vmap[q[0]] and labels[p[0]] < nL and \
                colour(stars_U[labels[p[0]]][p[1]][1]) in A:
            continue  # an edge inside an A-component
        newm.append((portmap[p], portmap[q]))
    return (tuple(newlabels), newm), True


# ------------------------------------------------------------------ rigidity

def rig_pub(c, A, B):
    """Every automorphism of the class fixes each free port with a colour in B minus A
    (B None: every colour).  Returns (holds, number of automorphisms)."""
    auts = automorphisms(c['labels'], c['matching'])
    pub = []
    for k, (pk, val, lab) in enumerate(c['free']):
        col = colour(lab)
        if col is not None and col not in A and (B is None or col in B):
            pub.append(pk)
    ok = True
    for mp in auts:
        for pk in pub:
            if (mp[pk[0]], pk[1]) != pk:
                ok = False
    return ok, len(auts)
