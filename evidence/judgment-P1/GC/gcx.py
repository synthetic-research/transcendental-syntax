"""GC: an independent executor for the sliced regime R_c^nd, and for R_c+ as its unlabelled part.

Written from the definitions: H's R_c (final report 1.2), VH's repairs, the R_c+ baseline of the
TFa brief, and GC's extension (labelled bundles, which may overlap and may hold producers; the
shadow-keeping execution Ex_sl). Evidence only.

Deliberately different from vtb.py and gvh.py:
  * class counting by GROUND RELATIONS (GC's Lemma I).  Every skeleton vertex (a free star, an
    inferred R_c split, or a labelled bundle) gets its ground relation: the union, over its
    alternatives, of their sort-respecting ground instances, as tuples over the vertex's ports
    (site, sign, rank).  A tree component counts 1 iff a message-passing CSP over these ground
    tuples succeeds, else 0.  A component with first Betti number 1 is decided EXACTLY: it counts
    'inf' iff the transfer relation across one cycle edge has a directed cycle, else 0.  Higher
    Betti numbers are reported as 'unknown' (never silently decided).
  * Ex_sl is syntactic, with its own unification: for a cut union whose skeleton components are
    trees, every choice of alternatives per vertex is unified along the skeleton edges; the
    actualisations of the solvable choices of one component form one labelled bundle (for a tree
    component the component IS the shadow class).  Plain Ex is the same multiset without labels.

Terms: ('v', name, sort) | ('c', sym, args), sym in {'*', 'inl', 'inr', 'pair'}.
Types: '1' | ('+', A, B) | ('x', A, B).   Rays: (sign, site, term).   Stars: tuples of rays.
A sliced constellation is a list of (star, label); label None means unlabelled.
"""
import itertools

ONE = '1'


def SUM(a, b):
    return ('+', a, b)


def PRD(a, b):
    return ('x', a, b)


TWO = SUM(ONE, ONE)
THREE = SUM(TWO, ONE)
T22 = PRD(TWO, TWO)
STAR = ('c', '*', ())


def inl(t):
    return ('c', 'inl', (t,))


def inr(t):
    return ('c', 'inr', (t,))


def pair(s, t):
    return ('c', 'pair', (s, t))


A_ = inl(STAR)
B_ = inr(STAR)


def V(name, sort):
    return ('v', name, sort)


def tname(ty):
    if ty == ONE:
        return '1'
    if ty == TWO:
        return '2'
    return '(%s%s%s)' % (tname(ty[1]), '+' if ty[0] == '+' else 'x', tname(ty[2]))


def tstr(t):
    if t[0] == 'v':
        n = t[1]
        while isinstance(n, tuple):
            n = n[-1]
        return str(n)
    if t == A_:
        return 'a'
    if t == B_:
        return 'b'
    if not t[2]:
        return t[1]
    return '%s(%s)' % (t[1], ','.join(tstr(x) for x in t[2]))


def sstr(st):
    return '[' + ', '.join('%s%s(%s)' % ('+' if r[0] > 0 else '-', r[1], tstr(r[2])) for r in st) + ']'


def cstr(C):
    if not C:
        return '(empty)'
    parts = []
    for st, lab in C:
        parts.append(sstr(st) + ('{%s}' % (lab,) if lab is not None else ''))
    return ' + '.join(parts)


_VALS = {}


def values(ty):
    if ty in _VALS:
        return _VALS[ty]
    if ty == ONE:
        out = [STAR]
    elif ty[0] == '+':
        out = [inl(v) for v in values(ty[1])] + [inr(v) for v in values(ty[2])]
    else:
        out = [pair(u, v) for u in values(ty[1]) for v in values(ty[2])]
    _VALS[ty] = out
    return out


def tvars(t, acc=None):
    """ordered list of (name, sort) of distinct variables."""
    acc = [] if acc is None else acc
    if t[0] == 'v':
        if (t[1], t[2]) not in acc:
            acc.append((t[1], t[2]))
    else:
        for x in t[2]:
            tvars(x, acc)
    return acc


def occs(t, acc=None):
    acc = [] if acc is None else acc
    if t[0] == 'v':
        acc.append((t[1], t[2]))
    else:
        for x in t[2]:
            occs(x, acc)
    return acc


def subst(t, m):
    if t[0] == 'v':
        return m.get(t[1], t)
    return ('c', t[1], tuple(subst(x, m) for x in t[2]))


def rename(t, tag):
    if t[0] == 'v':
        return ('v', (tag, t[1]), t[2])
    return ('c', t[1], tuple(rename(x, tag) for x in t[2]))

# ------------------------------------------------------------------ typing (nested sorts) ----


def in_T(t, ty):
    """t in T_ty: every variable occurrence carries exactly the sort of its position."""
    if t[0] == 'v':
        return t[2] == ty
    if ty == ONE:
        return t == STAR
    if ty[0] == '+':
        if t[1] == 'inl' and len(t[2]) == 1:
            return in_T(t[2][0], ty[1])
        if t[1] == 'inr' and len(t[2]) == 1:
            return in_T(t[2][0], ty[2])
        return False
    if t[1] == 'pair' and len(t[2]) == 2:
        return in_T(t[2][0], ty[1]) and in_T(t[2][1], ty[2])
    return False


def typed_star(st, TY):
    seen = {}
    for sign, site, t in st:
        if site not in TY:
            return False            # this executor handles case-typed sites only
        if not in_T(t, TY[site]):
            return False
        for n, s in occs(t):
            seen.setdefault(n, set()).add(s)
    return all(len(v) == 1 for v in seen.values())

# ------------------------------------------------------------------ unification (own) -------


def unify(eqs):
    """Martelli-Montanari style solved form with occurs check; returns an idempotent dict or None."""
    sub = {}
    work = list(eqs)

    def apply(t):
        return subst_full(t, sub)
    while work:
        a, b = work.pop()
        a, b = apply(a), apply(b)
        if a == b:
            continue
        if a[0] == 'v' or b[0] == 'v':
            if a[0] != 'v':
                a, b = b, a
            if occurs(a[1], b):
                return None
            # bind and propagate
            for k in list(sub):
                sub[k] = subst_full(sub[k], {a[1]: b})
            sub[a[1]] = b
            continue
        if a[1] != b[1] or len(a[2]) != len(b[2]):
            return None
        work.extend(zip(a[2], b[2]))
    return sub


def subst_full(t, m):
    if t[0] == 'v':
        if t[1] in m:
            return subst_full(m[t[1]], m)
        return t
    return ('c', t[1], tuple(subst_full(x, m) for x in t[2]))


def occurs(n, t):
    if t[0] == 'v':
        return t[1] == n
    return any(occurs(n, x) for x in t[2])


def unifiable(s, t):
    return unify([(rename(s, 'L'), rename(t, 'R'))]) is not None

# ------------------------------------------------------------------ ports and ground relations


def canon_rays(st):
    """rays sorted stably by (site, sign); ports (site, sign, rank) in that order."""
    rs = sorted(st, key=lambda r: (r[1], r[0]))
    ports = []
    cnt = {}
    for sign, site, t in rs:
        k = (site, sign)
        ports.append((site, sign, cnt.get(k, 0)))
        cnt[k] = cnt.get(k, 0) + 1
    return rs, tuple(ports)


def ground_instances(st):
    """set of tuples of closed payloads, one per ray in canon_rays order."""
    rs, _ = canon_rays(st)
    vs = []
    for r in rs:
        tvars(r[2], vs)
    out = set()
    for combo in itertools.product(*[values(s) for _, s in vs]):
        m = {n: c for (n, _), c in zip(vs, combo)}
        out.add(tuple(subst(r[2], m) for r in rs))
    return out


def inst(t):
    vs = tvars(t)
    out = set()
    for combo in itertools.product(*[values(s) for _, s in vs]):
        out.add(subst(t, {n: c for (n, _), c in zip(vs, combo)}))
    return frozenset(out)

# ------------------------------------------------------------------ the skeleton ------------


class Union:
    """A union of sliced constellations, each given as (list of (star, label), side tag)."""

    def __init__(self, parts, TY):
        self.TY = TY
        self.stars = []      # (star, label, side)
        for C, side in parts:
            for st, lab in C:
                self.stars.append((tuple(st), lab, side))
        self.why = ''

    def build(self):
        """typing, bundle shape, skeleton, H3_c.  Returns True iff the union is in U_c^nd."""
        TY = self.TY
        for st, lab, side in self.stars:
            if not typed_star(st, TY):
                self.why = 'untyped'
                return False
        vert_of = {}
        groups = {}
        # labelled bundles
        for i, (st, lab, side) in enumerate(self.stars):
            if lab is not None:
                groups.setdefault(('L', side, lab), []).append(i)
        # inferred R_c splits among unlabelled stars, per side
        hold = {}
        for i, (st, lab, side) in enumerate(self.stars):
            if lab is not None:
                continue
            ds = sorted({r[1] for r in st if r[0] == +1})
            for d in ds:
                hold.setdefault((side, d), []).append(i)
        for (side, d), idx in hold.items():
            if len(idx) < 2:
                continue
            for i in idx:
                if i in vert_of:
                    self.why = 'alternative of two splits'
                    return False
                vert_of[i] = ('I', side, d)
            guards = []
            for i in idx:
                g = [r[2] for r in self.stars[i][0] if r[0] == +1 and r[1] == d]
                if len(g) != 1:
                    self.why = 'not one guard'
                    return False
                guards.append(g[0])
            for g1, g2 in itertools.combinations(guards, 2):
                if unifiable(g1, g2):
                    self.why = 'unifiable guards (inferred split)'
                    return False
            groups[('I', side, d)] = idx
        for key, idx in groups.items():
            if key[0] == 'L':
                for i in idx:
                    vert_of[i] = key
        for i in range(len(self.stars)):
            if i not in vert_of:
                vert_of[i] = ('F', i)
                groups[('F', i)] = [i]
        # profiles
        self.vertices = {}
        for key, idx in groups.items():
            profs = {canon_rays(self.stars[i][0])[1] for i in idx}
            if len(profs) != 1:
                self.why = 'uneven bundle'
                return False
            self.vertices[key] = (idx, profs.pop())
        # port graph by typed duality (all sites case-typed)
        allports = [(v, p) for v, (idx, ports) in self.vertices.items() for p in ports]
        self.partner = {vp: [] for vp in allports}
        for a in range(len(allports)):
            for b in range(a + 1, len(allports)):
                (v, p), (w, q) = allports[a], allports[b]
                if p[0] == q[0] and p[1] == -q[1]:
                    self.partner[(v, p)].append((w, q))
                    self.partner[(w, q)].append((v, p))
        for vp, ps in self.partner.items():
            if len(ps) > 1:
                self.why = 'two skeleton partners'
                return False
        self.vert_of = vert_of
        return True

    def ground_rel(self, v):
        idx, ports = self.vertices[v]
        out = set()
        for i in idx:
            out |= ground_instances(self.stars[i][0])
        return ports, out

    def components(self):
        vs = list(self.vertices)
        par = {v: v for v in vs}

        def f(x):
            while par[x] != x:
                par[x] = par[par[x]]
                x = par[x]
            return x
        for (v, p), ps in self.partner.items():
            for (w, q) in ps:
                rv, rw = f(v), f(w)
                if rv != rw:
                    par[rv] = rw
        comps = {}
        for v in vs:
            comps.setdefault(f(v), []).append(v)
        out = []
        for vs_ in comps.values():
            S = set(vs_)
            es = set()
            for (v, p), ps in self.partner.items():
                if v in S:
                    for (w, q) in ps:
                        e = tuple(sorted([(repr(v), p), (repr(w), q)]))
                        es.add((e, ((v, p), (w, q)) if (repr(v), p) <= (repr(w), q) else ((w, q), (v, p))))
            out.append((vs_, [x[1] for x in sorted(es)]))
        return out

    # ---------------------------------------------------------------- counting (semantic) ---

    def _tree_values(self, vs, es, fixed=None):
        """CSP on a forest given by edge list es over vertices vs.  fixed: {(v, port): value}.
        Returns the set of admissible full assignments projected to nothing (bool) via DP;
        implemented as backtracking over vertices in BFS order with ground tuples."""
        rel = {v: self.ground_rel(v) for v in vs}
        adj = {v: [] for v in vs}
        for (v, p), (w, q) in es:
            adj[v].append((p, w, q))
            adj[w].append((q, v, p))
        order = []
        seen = set()
        for r in vs:
            if r in seen:
                continue
            stack = [r]
            seen.add(r)
            while stack:
                x = stack.pop(0)
                order.append(x)
                for (p, w, q) in adj[x]:
                    if w not in seen:
                        seen.add(w)
                        stack.append(w)
        choice = {}

        def ok(v, tup):
            ports = rel[v][0]
            val = dict(zip(ports, tup))
            if fixed:
                for (fv, fp), c in fixed.items():
                    if fv == v and val[fp] != c:
                        return False
            for (p, w, q) in adj[v]:
                if w in choice:
                    wp = dict(zip(rel[w][0], choice[w]))
                    if w == v:
                        continue
                    if val[p] != wp[q]:
                        return False
            # self-loops at v
            for (p, w, q) in adj[v]:
                if w == v and val[p] != val[q]:
                    return False
            return True

        def rec(n):
            if n == len(order):
                return True
            v = order[n]
            for tup in rel[v][1]:
                if ok(v, tup):
                    choice[v] = tup
                    if rec(n + 1):
                        return True
                    del choice[v]
            return False
        return rec(0)

    def count_component(self, vs, es):
        beta = len(es) - len(vs) + 1
        if beta == 0:
            return 1 if self._tree_values(vs, es) else 0
        if beta == 1:
            # find a cycle edge: an edge whose removal keeps the component connected
            for k, e in enumerate(es):
                rest = es[:k] + es[k + 1:]
                if self._connected(vs, rest):
                    (x, a), (y, b) = e
                    site = a[0]
                    vals = values(self.TY[site])
                    # transfer pairs (value at a, value at b) over realisations of the tree `rest`
                    S = set()
                    for u in vals:
                        for w in vals:
                            fx = {(x, a): u, (y, b): w}
                            if x == y and a == b:
                                continue
                            if self._tree_values(vs, rest, fixed=fx):
                                S.add((u, w))
                    # a k-cover realisation <=> directed cycle in edges b_val -> a_val
                    succ = {}
                    for (u, w) in S:
                        succ.setdefault(w, set()).add(u)
                    return 'inf' if _has_cycle(succ) else 0
            raise AssertionError('no cycle edge found')
        return 'unknown'

    def _connected(self, vs, es):
        if not vs:
            return True
        adj = {v: set() for v in vs}
        for (v, p), (w, q) in es:
            adj[v].add(w)
            adj[w].add(v)
        seen = {vs[0]}
        stack = [vs[0]]
        while stack:
            x = stack.pop()
            for y in adj[x]:
                if y not in seen:
                    seen.add(y)
                    stack.append(y)
        return len(seen) == len(vs)

    def classes(self):
        total = 0
        comps = []
        for vs, es in self.components():
            c = self.count_component(vs, es)
            comps.append(c)
            if c == 'unknown':
                return 'unknown', comps
            if c == 'inf':
                total = 'inf'
            elif total != 'inf':
                total += c
        return total, comps


def _has_cycle(succ):
    nodes = set(succ) | {y for s in succ.values() for y in s}
    color = {n: 0 for n in nodes}

    def dfs(n):
        color[n] = 1
        for m in succ.get(n, ()):
            if color[m] == 1:
                return True
            if color[m] == 0 and dfs(m):
                return True
        color[n] = 2
        return False
    return any(color[n] == 0 and dfs(n) for n in list(nodes))


def verdict(M, T, TY, detail=False):
    """P_sh in U_c^nd: M, T are sliced constellations (lists of (star, label)).  Returns True/False,
    or 'unknown' when a component has Betti number >= 2."""
    U = Union([(M, 'M'), (T, 'T')], TY)
    if not U.build():
        return (False, {'why': U.why}) if detail else False
    total, comps = U.classes()
    if total == 'unknown':
        return ('unknown', {'comps': comps}) if detail else 'unknown'
    res = (total == 1)
    return (res, {'classes': total, 'comps': comps}) if detail else res

# ------------------------------------------------------------------ Ex_sl -------------------


_fresh = itertools.count()


def ex_sl(parts, TY, cut_sites=(), keep_labels=True):
    """Ex_sl of a cut union.  parts: list of (sliced constellation, side).  The skeleton must be in
    U_c^nd with tree components.  Returns (sliced constellation, info).  With keep_labels=False it
    returns plain Ex (same stars, no labels)."""
    U = Union(parts, TY)
    if not U.build():
        raise ValueError('cut union not in U_c^nd: ' + U.why)
    out = []
    info = {'components': 0, 'diagrams': 0}
    for vs, es in U.components():
        if len(es) - len(vs) + 1 != 0:
            raise ValueError('cyclic cut component: Ex_sl not computed here')
        info['components'] += 1
        # every choice of alternatives per vertex
        alts = [U.vertices[v][0] for v in vs]
        results = []
        for choice in itertools.product(*alts):
            ch = dict(zip(vs, choice))
            eqs = []
            linked = set()
            for (v, p), (w, q) in es:
                tp = _ray_at(U.stars[ch[v]][0], p)
                tq = _ray_at(U.stars[ch[w]][0], q)
                eqs.append((rename(tp[2], v), rename(tq[2], w)))
                linked.add((v, p))
                linked.add((w, q))
            s = unify(eqs)
            if s is None:
                continue
            info['diagrams'] += 1
            st = []
            for v in vs:
                rs, ports = canon_rays(U.stars[ch[v]][0])
                for r, p in zip(rs, ports):
                    if (v, p) in linked:
                        continue
                    if r[1] in cut_sites:
                        raise ValueError('unlinked ray at a cut site (would be frozen)')
                    st.append((r[0], r[1], subst_full(rename(r[2], v), s)))
            results.append(freshen(st))
        if not results:
            continue
        if keep_labels and len(results) >= 2:
            lab = 'x%d' % next(_fresh)
            out.extend((st, lab) for st in results)
        else:
            out.extend((st, None) for st in results)
    return out, info


def _ray_at(st, port):
    rs, ports = canon_rays(st)
    return rs[ports.index(port)]


def freshen(st):
    m = {}
    out = []
    for sign, site, t in st:
        for n, s in tvars(t):
            if n not in m:
                m[n] = ('v', 'w%d' % len(m), s)
        out.append((sign, site, subst(t, m)))
    return tuple(out)

# ------------------------------------------------------------------ arrows ------------------


def relabel_sites(C, mp):
    return [(tuple((r[0], mp.get(r[1], r[1]), r[2]) for r in st), lab) for st, lab in C]


def compose(g, f, A, B, C, slice_=True):
    """g o f for single-leaf arrows f: A -> B at {p, q}, g: B -> C at {p, q}.  Wiring
    K = [+c(z), -d(z)] between f's output (renamed c) and g's input (renamed d)."""
    fr = relabel_sites(f, {'q': 'c'})
    gr = relabel_sites(g, {'p': 'd'})
    z = V('z%d' % next(_fresh), B)
    K = [(((+1, 'c', z), (-1, 'd', z)), None)]
    TY = {'p': A, 'c': B, 'd': B, 'q': C}
    res, info = ex_sl([(fr, 'f'), (K, 'K'), (gr, 'g')], TY, cut_sites=('c', 'd'), keep_labels=slice_)
    return res, info


def apply_point(f, a, A, B, slice_=True):
    """Ex_sl(a + K + f) for an absolute point a at site 'pt' (stars with one -pt ray)."""
    z = V('z%d' % next(_fresh), A)
    K = [(((+1, 'pt', z), (-1, 'p', z)), None)]
    TY = {'pt': A, 'p': A, 'q': B}
    res, info = ex_sl([(a, 'a'), (K, 'K'), (f, 'f')], TY, cut_sites=('pt', 'p'), keep_labels=slice_)
    return res, info


def arrow_rel(f, A, B):
    """ground relation of a single-leaf candidate: set of (c, d)."""
    out = set()
    for st, lab in f:
        rs, ports = canon_rays(st)
        assert ports == (('p', 1, 0), ('q', -1, 0)), ports
        for tup in ground_instances(st):
            out.add(tup)
    return frozenset(out)


def point_set(a):
    out = set()
    for st, lab in a:
        assert len(st) == 1
        out |= inst(st[0][2])
    return frozenset(out)


def canon_term(t, ren):
    if t[0] == 'v':
        if t[1] not in ren:
            ren[t[1]] = len(ren)
        return 'V%d:%s' % (ren[t[1]], tname(t[2]))
    if not t[2]:
        return t[1]
    return '%s(%s)' % (t[1], ','.join(canon_term(x, ren) for x in t[2]))


def canon_star(st):
    rs, ports = canon_rays(st)
    best = None
    groups = {}
    for r, p in zip(rs, ports):
        groups.setdefault((p[0], p[1]), []).append(r)
    keys = sorted(groups)
    for perm in itertools.product(*[list(itertools.permutations(groups[k])) for k in keys]):
        seq = [r for g in perm for r in g]
        ren = {}
        enc = tuple((r[0], r[1], canon_term(r[2], ren)) for r in seq)
        if best is None or enc < best:
            best = enc
    return best


def canon_ps(C):
    """~ps for sliced constellations: the multiset of bundles, each a multiset of canonical stars.
    Labelled stars group by label; unlabelled stars group by R_c's inference rule (the unlabelled
    stars holding a + ray at one site d form the split at d when there are >= 2); other stars are
    singleton bundles."""
    groups = {}
    plus = {}
    for k, (st, lab) in enumerate(C):
        if lab is None:
            ds = sorted({r[1] for r in st if r[0] == +1})
            if len(ds) == 1:
                plus.setdefault(ds[0], []).append(k)
    inferred = {}
    for d, ks in plus.items():
        if len(ks) >= 2:
            for k in ks:
                inferred[k] = ('I', d)
    for k, (st, lab) in enumerate(C):
        if lab is not None:
            key = ('L', lab)
        else:
            key = inferred.get(k, ('F', k))
        groups.setdefault(key, []).append(canon_star(st))
    return tuple(sorted(tuple(sorted(g)) for g in groups.values()))
