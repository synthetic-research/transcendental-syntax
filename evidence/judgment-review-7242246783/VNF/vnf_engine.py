"""Verifier VNF: an independent executor for R_c+ with internal sites, written from H s1.2,
VH's repairs (bundle shadows), RE s1 (B_rec, U_c^rec, readings (i) and (ii)) and NF s1 (NF_int,
ghost ports, P_ext).  Standard library only.  Not derived from any agent's code.

Conventions
- term: ('V', name) or ('F', head, args).  Variables are star-local; a diagram renames them per
  occurrence: ('V', (name, vertex)).
- ray: (sign, site, term), sign in {+1, -1}.  star: tuple of rays.  constellation: list of stars.
- typed sites (a set): duality there ignores payloads (typed duality); elsewhere ES2022's.
- a diagram: vertices vs (star indices), adj: {(v, r): (v2, r2)} symmetric, sub: an mgu.
"""
import itertools

# ------------------------------------------------------------------ terms ------------------
VARCH = set('xyzuvwmnpqrt')


def _tok(s):
    out, i = [], 0
    while i < len(s):
        c = s[i]
        if c.isspace():
            i += 1
        elif c in '(),':
            out.append(c)
            i += 1
        else:
            j = i
            while j < len(s) and (s[j].isalnum() or s[j] in "_'"):
                j += 1
            out.append(s[i:j])
            i = j
    return out


def num(n, base=None):
    t = base if base is not None else ('F', '0', ())
    for _ in range(n):
        t = ('F', 's', (t,))
    return t


def parse_term(s):
    toks = _tok(s)
    pos = [0]

    def term():
        t = toks[pos[0]]
        pos[0] += 1
        if pos[0] < len(toks) and toks[pos[0]] == '(':
            pos[0] += 1
            args = [term()]
            while toks[pos[0]] == ',':
                pos[0] += 1
                args.append(term())
            assert toks[pos[0]] == ')', s
            pos[0] += 1
            if set(t) == {'s'}:          # shorthand ss(y) = s(s(y))
                a = args[0]
                for _ in t:
                    a = ('F', 's', (a,))
                return a
            return ('F', t, tuple(args))
        if t.isdigit():
            return num(int(t))
        if t[0] in VARCH and (len(t) == 1 or t[1:].isdigit() or t[1:] == "'"):
            return ('V', t)
        return ('F', t, ())
    r = term()
    assert pos[0] == len(toks), s
    return r


def parse_star(s):
    """'[+i(0), -o(a)]' -> star; '[]' -> blank star."""
    s = s.strip()
    assert s[0] == '[' and s[-1] == ']', s
    body = s[1:-1].strip()
    if not body:
        return ()
    rays, depth, cur = [], 0, ''
    for c in body:
        if c == ',' and depth == 0:
            rays.append(cur)
            cur = ''
            continue
        depth += (c == '(') - (c == ')')
        cur += c
    rays.append(cur)
    out = []
    for r in rays:
        r = r.strip()
        sign = +1 if r[0] == '+' else -1
        k = r.index('(')
        out.append((sign, r[1:k], parse_term(r[k + 1:-1])))
    return tuple(out)


def C(*stars):
    return [parse_star(s) for s in stars]


def tstr(t):
    if t[0] == 'V':
        n = t[1]
        return n if isinstance(n, str) else '%s_%s' % n
    k, a = 0, t
    while a[0] == 'F' and a[1] == 's':
        k += 1
        a = a[2][0]
    if a == ('F', '0', ()):
        return str(k)
    if k:
        return 's' * k + '(' + tstr(a) + ')'
    if not t[2]:
        return t[1]
    return t[1] + '(' + ','.join(tstr(x) for x in t[2]) + ')'


def rstr(r):
    return ('+' if r[0] > 0 else '-') + r[1] + '(' + tstr(r[2]) + ')'


def sstr(st):
    return '[' + ', '.join(rstr(r) for r in st) + ']'


def cstr(X):
    return ' + '.join(sstr(s) for s in X) if X else '(empty)'


def tvars(t, acc=None):
    acc = set() if acc is None else acc
    if t[0] == 'V':
        acc.add(t[1])
    else:
        for a in t[2]:
            tvars(a, acc)
    return acc


def rename(t, v):
    if t[0] == 'V':
        return ('V', (t[1], v))
    if not t[2]:
        return t
    return ('F', t[1], tuple(rename(a, v) for a in t[2]))


def walk(t, sub):
    while t[0] == 'V' and t[1] in sub:
        t = sub[t[1]]
    return t


def occurs(n, t, sub):
    t = walk(t, sub)
    if t[0] == 'V':
        return t[1] == n
    return any(occurs(n, a, sub) for a in t[2])


def unify(a, b, sub):
    """Robinson unification with occurs check; returns an extended copy of sub, or None."""
    sub = dict(sub)
    stack = [(a, b)]
    while stack:
        x, y = stack.pop()
        x, y = walk(x, sub), walk(y, sub)
        if x == y:
            continue
        if x[0] == 'V':
            if occurs(x[1], y, sub):
                return None
            sub[x[1]] = y
            continue
        if y[0] == 'V':
            if occurs(y[1], x, sub):
                return None
            sub[y[1]] = x
            continue
        if x[1] != y[1] or len(x[2]) != len(y[2]):
            return None
        stack.extend(zip(x[2], y[2]))
    return sub


def resolve(t, sub):
    t = walk(t, sub)
    if t[0] == 'V' or not t[2]:
        return t
    return ('F', t[1], tuple(resolve(a, sub) for a in t[2]))


def unifiable(t, u):
    return unify(rename(t, 0), rename(u, 1), {}) is not None


def canon_vars(rays):
    """Rename variables to x0, x1, ... in order of first occurrence."""
    m = {}

    def go(t):
        if t[0] == 'V':
            if t[1] not in m:
                m[t[1]] = 'x%d' % len(m)
            return ('V', m[t[1]])
        if not t[2]:
            return t
        return ('F', t[1], tuple(go(a) for a in t[2]))
    return tuple((s, site, go(t)) for (s, site, t) in rays)


def star_key(st):
    """Key of a star up to variable renaming and ray order."""
    best = None
    for perm in itertools.permutations(st):
        k = canon_vars(perm)
        if best is None or k < best:
            best = k
    return best


# ------------------------------------------------------------------ duality ----------------
def dual(r1, r2, TS):
    if r1[0] != -r2[0] or r1[1] != r2[1]:
        return False
    return r1[1] in TS or unifiable(r1[2], r2[2])


class Graph:
    """Static dependency data of a constellation (ES2022 Defs 2.11, 2.14, with typed duality)."""

    def __init__(self, X, TS, ghosts=frozenset(), link_sites=None):
        self.X, self.TS = X, TS
        self.nr = [len(s) for s in X]
        self.duals = {}
        self.needs = {}
        for s, st in enumerate(X):
            for r, ray in enumerate(st):
                ok = link_sites is None or ray[1] in link_sites
                ds = []
                if ok:
                    for s2, st2 in enumerate(X):
                        for r2, ray2 in enumerate(st2):
                            if (s2, r2) != (s, r) and dual(ray, ray2, TS):
                                ds.append((s2, r2))
                            elif (s2, r2) == (s, r):
                                pass
                self.duals[(s, r)] = ds
                ghost = ray[1] in TS and (ray[1], -ray[0]) in ghosts
                self.needs[(s, r)] = ok and (bool(ds) or ghost)


def canon(vs, adj, nr, want_order=False):
    """Canonical code of a connected diagram up to isomorphism (rays are positions)."""
    n = len(vs)
    best, best_orders = None, []
    for root in range(n):
        order, numb = [root], {root: 0}
        i = 0
        while i < len(order):
            u = order[i]
            i += 1
            for r in range(nr[vs[u]]):
                e = adj.get((u, r))
                if e is not None and e[0] not in numb:
                    numb[e[0]] = len(order)
                    order.append(e[0])
        if len(order) < n:
            continue
        code = tuple((vs[u], tuple((numb[adj[(u, r)][0]], adj[(u, r)][1]) if (u, r) in adj
                                   else (-1, -1) for r in range(nr[vs[u]]))) for u in order)
        if best is None or code < best:
            best, best_orders = code, [order]
        elif code == best:
            best_orders.append(order)
    if want_order:
        return best, best_orders
    return best


def csat(X, TS, VB, ghosts=frozenset(), link_sites=None, roots=None):
    """Correct saturated diagrams of X up to isomorphism, with at most VB vertices.
    Saturation is static (no free ray with a dual, ghosts counting as duals); incorrect partial
    diagrams are pruned (unsolvability is monotone).  Returns (diagrams, overflow), where
    overflow means that some correct partial diagram needed a vertex beyond VB."""
    G = Graph(X, TS, ghosts, link_sites)
    nr = G.nr
    frontier = {}
    for s in (range(len(X)) if roots is None else roots):
        vs, adj = (s,), {}
        frontier[canon(vs, adj, nr)] = (vs, adj, {})
    done, overflow = {}, False
    while frontier:
        nxt = {}
        for code, (vs, adj, sub) in frontier.items():
            pick = None
            for v in range(len(vs)):
                for r in range(nr[vs[v]]):
                    if (v, r) not in adj and G.needs[(vs[v], r)]:
                        pick = (v, r)
                        break
                if pick:
                    break
            if pick is None:
                done[code] = (vs, adj, sub)
                continue
            v, r = pick
            t1 = rename(X[vs[v]][r][2], v)
            dl = G.duals[(vs[v], r)]
            dset = set(dl)
            for v2 in range(len(vs)):
                for r2 in range(nr[vs[v2]]):
                    if (v2, r2) == (v, r) or (v2, r2) in adj or (vs[v2], r2) not in dset:
                        continue
                    sub2 = unify(t1, rename(X[vs[v2]][r2][2], v2), sub)
                    if sub2 is None:
                        continue
                    adj2 = dict(adj)
                    adj2[(v, r)] = (v2, r2)
                    adj2[(v2, r2)] = (v, r)
                    c2 = canon(vs, adj2, nr)
                    if c2 not in nxt:
                        nxt[c2] = (vs, adj2, sub2)
            if dl and len(vs) >= VB:
                # a new vertex would be needed: overflow if some link could be solvable
                for (s2, r2) in dl:
                    if unify(t1, rename(X[s2][r2][2], len(vs)), sub) is not None:
                        overflow = True
                        break
                continue
            for (s2, r2) in dl:
                n = len(vs)
                sub2 = unify(t1, rename(X[s2][r2][2], n), sub)
                if sub2 is None:
                    continue
                vs2 = vs + (s2,)
                adj2 = dict(adj)
                adj2[(v, r)] = (n, r2)
                adj2[(n, r2)] = (v, r)
                c2 = canon(vs2, adj2, nr)
                if c2 not in nxt:
                    nxt[c2] = (vs2, adj2, sub2)
        frontier = nxt
    return list(done.values()), overflow


def actualise(X, d, nr):
    """The free rays of a diagram under its mgu, in canonical order, variables renamed."""
    vs, adj, sub = d
    code, orders = canon(vs, adj, nr, want_order=True)
    order = orders[0]
    rays = []
    for u in order:
        for r in range(nr[vs[u]]):
            if (u, r) not in adj:
                sg, site, t = X[vs[u]][r]
                rays.append((sg, site, resolve(rename(t, u), sub)))
    return canon_vars(rays), code, len(orders)


# ------------------------------------------------------------------ NF_int -----------------
def nf_int(f, K, TS, VB):
    """NF_int(f): one star per isomorphism class of correct K-saturated K-linked diagrams of f
    alone, as an indexed family (list).  Returns (stars, provenance codes, sizes, overflow)."""
    ds, ov = csat(f, TS, VB, link_sites=set(K))
    nr = [len(s) for s in f]
    out = []
    for d in ds:
        st, code, nauto = actualise(f, d, nr)
        out.append((len(d[0]), code, st, nauto))
    out.sort(key=lambda e: (e[0], e[1]))
    return [e[2] for e in out], [e[1] for e in out], [e[0] for e in out], ov, [e[3] for e in out]


def ports(f, K):
    return frozenset((r[1], r[0]) for s in f for r in s if r[1] not in K)


# ------------------------------------------------------------------ B_rec ------------------
def brec(f, K, I='i', O='o'):
    rep = {}
    rep['S2'] = all(len(s) == 2 and sum(r[0] > 0 for r in s) == 1 and
                    all((r[0] > 0 and r[1] in (I,) + tuple(K)) or (r[0] < 0 and r[1] in tuple(K) + (O,))
                        for r in s) for s in f)
    ok3 = True
    for s in f:
        h = [r for r in s if r[0] > 0]
        tl = [r for r in s if r[0] < 0]
        if h and tl and not tvars(tl[0][2]) <= tvars(h[0][2]):
            ok3 = False
    rep['S3'] = ok3
    ok4 = True
    sites = {r[1] for s in f for r in s if r[0] > 0}
    for d in sites:
        gs = [r[2] for s in f for r in s if r[0] > 0 and r[1] == d]
        for a, b in itertools.combinations(gs, 2):
            if unifiable(a, b):
                ok4 = False
    rep['S4'] = ok4
    rep['S6'] = all(any(r[0] < 0 and r[1] == k for s in f for r in s) for k in K)
    rep['S7'] = all(any(r[0] > 0 and r[1] == k for s in f for r in s) for k in K)
    return rep


# ------------------------------------------------------------------ splits, universes -------
def side_splits(X, idxs, TS, tag):
    """R_c+'s per-side split rules on the stars X[i], i in idxs.  Returns (alts, ok, why), where
    alts maps a star index to its split label (tag, site)."""
    alts, why = {}, None
    for d in sorted(TS):
        A = [i for i in idxs if any(r[0] > 0 and r[1] == d for r in X[i])]
        if len(A) < 2:
            continue
        for i in A:
            if sum(1 for r in X[i] if r[0] > 0 and r[1] == d) != 1:
                why = why or 'two guards'
            if i in alts:
                why = why or 'two splits'
            alts[i] = (tag, d)
        guards = [[r[2] for r in X[i] if r[0] > 0 and r[1] == d][0] for i in A]
        for a, b in itertools.combinations(guards, 2):
            if unifiable(a, b):
                why = why or 'unifiable guards'
        profs = {tuple(sorted((r[1], r[0]) for r in X[i])) for i in A}
        if len(profs) > 1:
            why = why or 'uneven split'
    return alts, why is None, why


def h3c(ports_list):
    """ports_list: list of (vertex, site, sign, mult).  AtMostOnePartner on the skeleton, and a
    bundle with a partner holds one ray per alternative (mult == 1)."""
    for a, (va, sa, ga, ma) in enumerate(ports_list):
        partners = [b for b, (vb, sb, gb, mb) in enumerate(ports_list)
                    if b != a and sb == sa and gb == -ga]
        if len(partners) > 1:
            return False
        if partners and ma > 1:
            return False
    return True


def skeleton_ports(X, idxs, alts, vtag):
    out = []
    bundles = {}
    for i in idxs:
        if i in alts:
            cnt = {}
            for r in X[i]:
                cnt[(r[1], r[0])] = cnt.get((r[1], r[0]), 0) + 1
            for k, m in cnt.items():
                key = (alts[i],) + k
                bundles[key] = max(bundles.get(key, 0), m)
        else:
            for p, r in enumerate(X[i]):
                out.append(((vtag, i, p), r[1], r[0], 1))
    for key, m in bundles.items():
        out.append(((vtag, key[0]), key[1], key[2], m))
    return out


# ------------------------------------------------------------------ shadows -----------------
def shadow_code(vlab, edges, n):
    """Canonical code of a labelled port graph.  vlab[v]: vertex label; edges: list of
    ((v, p), (w, q)) with port labels p, q.  Connected."""
    inc = {v: [] for v in range(n)}
    for (v, p), (w, q) in edges:
        inc[v].append((p, w, q))
        if (v, p) != (w, q):
            inc[w].append((q, v, p))
    for v in inc:
        inc[v].sort(key=lambda e: (repr(e[0]), repr(e[2])))
    best = None
    for root in range(n):
        order, numb = [root], {root: 0}
        i = 0
        while i < len(order):
            u = order[i]
            i += 1
            for (p, w, q) in inc[u]:
                if w not in numb:
                    numb[w] = len(order)
                    order.append(w)
        if len(order) < n:
            continue
        code = tuple((repr(vlab[u]), tuple((repr(p), numb[w], repr(q)) for (p, w, q) in inc[u]))
                     for u in order)
        if best is None or code < best:
            best = code
    return best


def trace_shadow(X, d, lab, plab):
    vs, adj, sub = d
    edges = []
    for (v, r), (w, q) in adj.items():
        if (v, r) < (w, q):
            edges.append(((v, plab(vs[v], r)), (w, plab(vs[w], q))))
    return shadow_code([lab(s) for s in vs], edges, len(vs))


def iface_shadow(X, d, nm, K, lab, plab):
    """RE's reading (ii): each maximal member segment meeting the interface becomes one vertex
    'M' whose ports are (site, sign); closed member segments keep their trace shadows."""
    vs, adj, sub = d
    n = len(vs)
    comp = {}
    for v in range(n):
        if vs[v] >= nm or v in comp:
            continue
        comp[v] = v
        stack = [v]
        while stack:
            u = stack.pop()
            for r in range(len(X[vs[u]])):
                e = adj.get((u, r))
                if e is not None and vs[e[0]] < nm and X[vs[u]][r][1] in K and e[0] not in comp:
                    comp[e[0]] = v
                    stack.append(e[0])
    groups = {}
    for v, c in comp.items():
        groups.setdefault(c, []).append(v)
    closed = set()
    for c, mem in groups.items():
        ms = set(mem)
        if all((u, r) in adj and adj[(u, r)][0] in ms
               for u in mem for r in range(len(X[vs[u]]))):
            closed.add(c)
    newid, vlab = {}, []
    for v in range(n):
        if v in comp and comp[v] not in closed:
            c = comp[v]
            if ('g', c) not in newid:
                newid[('g', c)] = len(vlab)
                vlab.append('M')
            newid[v] = newid[('g', c)]
        else:
            newid[v] = len(vlab)
            vlab.append(lab(vs[v]))
    edges = []
    for (v, r), (w, q) in adj.items():
        if not (v, r) < (w, q):
            continue
        gv = v in comp and comp[v] not in closed
        gw = w in comp and comp[w] not in closed
        if gv and gw and comp[v] == comp[w] and X[vs[v]][r][1] in K:
            continue
        pv = (X[vs[v]][r][1], X[vs[v]][r][0]) if gv else plab(vs[v], r)
        pw = (X[vs[w]][q][1], X[vs[w]][q][0]) if gw else plab(vs[w], q)
        edges.append(((newid[v], pv), (newid[w], pw)))
    return shadow_code(vlab, edges, len(vlab))


class Verdict:
    def __init__(self, universe, classes, ndiag, overflow, why=''):
        self.universe, self.classes, self.ndiag, self.overflow, self.why = \
            universe, classes, ndiag, overflow, why

    @property
    def passes(self):
        return self.universe and len(self.classes) == 1

    @property
    def exact(self):
        return (not self.universe) or (not self.overflow) or len(self.classes) >= 2

    def tag(self):
        if not self.universe:
            return 'fail(U:%s)' % self.why
        k = len(self.classes)
        s = 'pass' if k == 1 else 'fail(%d)' % k
        return s + ('?' if self.overflow and k < 2 else '')


def labels_for(X, sides, TS):
    """Per-side split inference.  sides: list of index lists.  Returns lab, plab, ok, why."""
    alts, ok, why = {}, True, None
    for k, idxs in enumerate(sides):
        a, okk, w = side_splits(X, idxs, TS, k)
        alts.update(a)
        if not okk:
            ok, why = False, why or ('side %d: %s' % (k, w))

    def lab(s):
        return ('S',) + alts[s] if s in alts else ('s', s)

    def plab(s, r):
        if s in alts:
            ray = X[s][r]
            rank = sum(1 for q in range(r) if (X[s][q][1], X[s][q][0]) == (ray[1], ray[0]))
            return ('b', ray[1], ray[0], rank)
        return ('r', r)
    return alts, lab, plab, ok, why


def p_trace(sides_stars, TS, VB, ghosts=frozenset(), phantom=frozenset(), roots=None):
    """P_trace on a union of sides (splits inferred per side), R_c+'s literal universe, trace
    shadows.  ghosts: ports counting as duals in saturation; phantom: ports of a phantom skeleton
    vertex in H3_c."""
    X, sides = [], []
    for S in sides_stars:
        sides.append(list(range(len(X), len(X) + len(S))))
        X += list(S)
    alts, lab, plab, ok, why = labels_for(X, sides, TS)
    if not ok:
        return Verdict(False, set(), 0, False, why)
    pl = []
    for k, idxs in enumerate(sides):
        pl += skeleton_ports(X, idxs, alts, k)
    for (site, sg) in phantom:
        pl.append((('phantom',), site, sg, 1))
    if not h3c(pl):
        return Verdict(False, set(), 0, False, 'H3c')
    ds, ov = csat(X, TS, VB, ghosts=ghosts, roots=roots)
    classes = {trace_shadow(X, d, lab, plab) for d in ds}
    return Verdict(True, classes, len(ds), ov)


def p_ext(f, K, T, TS, VB, nfVB, fiat=False, NF=None):
    """P_ext(f, T) = P_trace(NF_int(f) + T), with the ghost ports of f (its own interface
    ports, or the location's (i,+), (o,-) when fiat)."""
    if NF is None:
        NF = nf_int(f, K, TS, nfVB)[0]
    dports = frozenset({('i', 1), ('o', -1)}) if fiat else ports(f, K)
    carried = {(r[1], r[0]) for s in NF for r in s}
    phantom = frozenset(p for p in dports if p not in carried)
    return p_trace([NF, T], TS, VB, ghosts=dports, phantom=phantom)


def raw_pole(f, K, T, TS, VB, mode, fiat=True, roots=None):
    """Readings (i) and (ii) on the unexecuted member, universe U_c^rec: the member is one
    skeleton vertex with ports (i,+), (o,-) (fiat, as RE states it) or with its own ports."""
    X = list(f) + list(T)
    nm = len(f)
    talt, tok, twhy = side_splits(X, range(nm, len(X)), TS, 1)
    if not tok:
        return Verdict(False, set(), 0, False, 'test ' + twhy)
    malt, _, _ = side_splits(X, range(nm), TS, 0)
    alts = dict(malt)
    alts.update(talt)
    mports = [('i', 1), ('o', -1)] if fiat else sorted(ports(f, K))
    pl = [(('M',), s, g, 1) for (s, g) in mports]
    pl += skeleton_ports(X, range(nm, len(X)), talt, 1)
    if not h3c(pl):
        return Verdict(False, set(), 0, False, 'H3c')
    ds, ov = csat(X, TS, VB, roots=roots)

    def lab(s):
        return ('S',) + alts[s] if s in alts else ('s', s)

    def plab(s, r):
        if s in alts:
            ray = X[s][r]
            rank = sum(1 for q in range(r) if (X[s][q][1], X[s][q][0]) == (ray[1], ray[0]))
            return ('b', ray[1], ray[0], rank)
        return ('r', r)
    if mode == 'i':
        classes = {trace_shadow(X, d, lab, plab) for d in ds}
    else:
        classes = {iface_shadow(X, d, nm, set(K), lab, plab) for d in ds}
    return Verdict(True, classes, len(ds), ov)


# ------------------------------------------------------------------ NF-1's collapse --------
def collapse_check(f, K, T, TS, VB, nfVB):
    """Compare the correct saturated diagrams of f + T (at most VB vertices) with those of
    NF_int(f) + T whose expansion has at most VB vertices, through the collapse of maximal
    K-components.  Returns a dict of counts."""
    NF, codes, sizes, nfov, nauto = nf_int(f, K, TS, nfVB)
    idx = {c: j for j, c in enumerate(codes)}
    dports = ports(f, K)
    nf_n = len(f)
    nr_f = [len(s) for s in f]
    X = list(f) + list(T)
    nr = [len(s) for s in X]
    raw, rov = csat(X, TS, VB)
    Y = list(NF) + list(T)
    nrY = [len(s) for s in Y]
    nfd, nov = csat(Y, TS, VB, ghosts=dports)
    res = {'raw': len(raw), 'nf': 0, 'ambiguous': 0, 'missing_nf_star': 0, 'collapsed': 0}
    collapsed = {}
    for (vs, adj, sub) in raw:
        n = len(vs)
        comp = {}
        for v in range(n):
            if vs[v] >= nf_n or v in comp:
                continue
            comp[v] = v
            st = [v]
            while st:
                u = st.pop()
                for r in range(nr[vs[u]]):
                    e = adj.get((u, r))
                    if e is not None and vs[e[0]] < nf_n and X[vs[u]][r][1] in K and e[0] not in comp:
                        comp[e[0]] = v
                        st.append(e[0])
        groups = {}
        for v, c in comp.items():
            groups.setdefault(c, []).append(v)
        newv, newvs, rayof = {}, [], {}
        bad = False
        for c, mem in sorted(groups.items()):
            loc = {u: j for j, u in enumerate(mem)}
            cvs = tuple(vs[u] for u in mem)
            cadj = {}
            for u in mem:
                for r in range(nr[vs[u]]):
                    e = adj.get((u, r))
                    if e is not None and e[0] in loc and X[vs[u]][r][1] in K:
                        cadj[(loc[u], r)] = (loc[e[0]], e[1])
            code, orders = canon(cvs, cadj, nr_f, want_order=True)
            if len(orders) > 1:
                res['ambiguous'] += 1
            if code not in idx:
                res['missing_nf_star'] += 1
                bad = True
                break
            order = orders[0]
            pos, k = {}, 0
            for uu in order:
                for r in range(nr_f[cvs[uu]]):
                    if (uu, r) not in cadj:
                        pos[(mem[uu], r)] = k
                        k += 1
            nid = len(newvs)
            newvs.append(idx[code])
            for u in mem:
                newv[u] = nid
            rayof.update({key: (nid, p) for key, p in pos.items()})
        if bad:
            continue
        for v in range(n):
            if vs[v] >= nf_n:
                newv[v] = len(newvs)
                newvs.append(len(NF) + vs[v] - nf_n)
        nadj = {}
        for (v, r), (w, q) in adj.items():
            if vs[v] < nf_n and vs[w] < nf_n and X[vs[v]][r][1] in K:
                continue
            a = rayof[(v, r)] if vs[v] < nf_n else (newv[v], r)
            b = rayof[(w, q)] if vs[w] < nf_n else (newv[w], q)
            nadj[a] = b
        cc = canon(tuple(newvs), nadj, nrY)
        collapsed[cc] = collapsed.get(cc, 0) + 1
    res['collapsed'] = len(collapsed)
    res['collapse_not_injective'] = sum(m - 1 for m in collapsed.values())
    direct = set()
    for (vs, adj, sub) in nfd:
        size = sum(sizes[s] if s < len(NF) else 1 for s in vs)
        if size <= VB:
            direct.add(canon(vs, adj, nrY))
    res['nf'] = len(direct)
    res['nf_only'] = len(direct - set(collapsed))
    res['raw_only'] = len(set(collapsed) - direct)
    res['overflow'] = (rov, nov, nfov)
    res['bijection'] = (res['nf_only'] == 0 and res['raw_only'] == 0 and
                        res['collapse_not_injective'] == 0 and res['missing_nf_star'] == 0)
    return res


# ------------------------------------------------------------------ stepwise execution -------
def nf_sites(X, K, TS, VB):
    """Execute only the sites K of an arbitrary constellation (the indexed family)."""
    return nf_int(X, K, TS, VB)[0]


def prune(X, sites, mode, own=None):
    """mode 'one': remove stars whose head (+ ray) sits at one of `sites` with no caller;
    mode 'two': remove stars with any ray at one of `sites` with no opposite ray.  Until stable.
    own: restrict to sites where the original constellation had the opposite ray."""
    X = list(X)
    while True:
        rm = None
        for j, st in enumerate(X):
            for r in st:
                if r[1] not in sites:
                    continue
                if mode == 'one' and r[0] < 0:
                    continue
                if own is not None and (r[1], -r[0]) not in own:
                    continue
                if not any(r2[1] == r[1] and r2[0] == -r[0] for s2 in X for r2 in s2):
                    rm = j
                    break
            if rm is not None:
                break
        if rm is None:
            return X
        del X[rm]


def family_key(X):
    return sorted(star_key(s) for s in X)
