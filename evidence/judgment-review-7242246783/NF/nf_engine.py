"""Agent NF: an executor for P_ext(f, T) = P_trace(NF_int(f) + T), written from H's section 1.2
(R_c), VH's repairs (bundle shadows, sorting), TFa's brief (R_c+), and RE's section 1 (B_rec, the
universe U_c^rec, readings (i) and (ii)). Evidence only; every decisive claim is argued by hand.

Conventions.
  * Terms: ('v', name, sort) | ('f', head, args). Sorts: 'N' (0, s), 'B' (= 2, constants a, b),
    '1' (*), ('x', s, t) (pair). Every site is case-typed, so duality is typed: opposite sign and
    same site, whatever the payloads (D_c).
  * A star is a tuple of rays (sign, site, term); a constellation is a list of stars, i.e. an
    indexed family (thesis 48.14): two equal stars are two stars.
  * Diagrams: finite, connected, ray-injective (a ray is linked at most once; a star may link to
    itself through two different rays); saturated = no free ray has a dual in the union (static);
    correct = the equations of the links are solvable (Robinson unification, occurs check).
  * Classes: diagrams identified when their shadows are isomorphic as labelled graphs.
      'i'     trace shadows: each star replaced by its split (per side, at its + case-typed site,
              when the side has >= 2 stars there), else by itself; edges labelled (site, sign).
      'ii'    RE's interface shadows: each maximal member segment that meets the test is one
              vertex 'M'; a closed member component keeps its trace shadow.
  * Universe U_c^rec (readings i, ii): typed; the test's per-side splits well shaped; H3_c on the
    skeleton in which the member is ONE vertex with ports (i,+) and (o,-); internal sites leave
    the skeleton. Universe for P_ext: U_c literally, on NF + T: the normal form's own inferred
    split must be well shaped (that is where determinacy enters), H3_c on its skeleton.
"""
import itertools

# ------------------------------------------------------------------ terms and sorts ---------


def V(n, s):
    return ('v', n, s)


def F(h, *a):
    return ('f', h, tuple(a))


Z = F('0')
A_ = F('a')
B_ = F('b')
UNIT = F('*')


def S(t):
    return F('s', t)


def num(n, base=None):
    t = Z if base is None else base
    for _ in range(n):
        t = S(t)
    return t


def PAIR(x, y):
    return F('pair', x, y)


def PROD(s, t):
    return ('x', s, t)


def in_T(t, s):
    if t[0] == 'v':
        return t[2] == s
    if s == 'N':
        return t == Z or (t[1] == 's' and len(t[2]) == 1 and in_T(t[2][0], 'N'))
    if s == 'B':
        return t in (A_, B_)
    if s == '1':
        return t == UNIT
    if isinstance(s, tuple) and s[0] == 'x':
        return t[1] == 'pair' and len(t[2]) == 2 and in_T(t[2][0], s[1]) and in_T(t[2][1], s[2])
    return False


def values(s, depth):
    """Closed values of sort s, numerals up to depth."""
    if s == 'N':
        return [num(n) for n in range(depth + 1)]
    if s == 'B':
        return [A_, B_]
    if s == '1':
        return [UNIT]
    if isinstance(s, tuple) and s[0] == 'x':
        return [PAIR(a, b) for a in values(s[1], depth) for b in values(s[2], depth)]
    raise ValueError(s)


def tstr(t):
    if t[0] == 'v':
        n = t[1]
        while isinstance(n, tuple):
            n = n[-1]
        return str(n)
    if t[1] == 's' or t[1] == '0':
        k, u = 0, t
        while u[0] == 'f' and u[1] == 's':
            k, u = k + 1, u[2][0]
        if u == Z:
            return str(k)
        return 's' * k + '(' + tstr(u) + ')' if k else tstr(u)
    if not t[2]:
        return t[1]
    return '%s(%s)' % (t[1], ','.join(tstr(a) for a in t[2]))


def rstr(r):
    return '%s%s(%s)' % ('+' if r[0] > 0 else '-', r[1], tstr(r[2]))


def sstr(st):
    return '[' + ', '.join(rstr(r) for r in st) + ']'


def cstr(X):
    return ' + '.join(sstr(st) for st in X) if X else '(empty)'


def tvars(t, acc=None):
    acc = {} if acc is None else acc
    if t[0] == 'v':
        acc[t[1]] = t[2]
    else:
        for a in t[2]:
            tvars(a, acc)
    return acc


def scoped(t, k):
    if t[0] == 'v':
        return ('v', (k, t[1]), t[2])
    return ('f', t[1], tuple(scoped(a, k) for a in t[2]))

# ------------------------------------------------------------------ unification -------------


def _walk(t, b):
    while t[0] == 'v' and t[1] in b:
        t = b[t[1]]
    return t


def _occ(n, t, b):
    t = _walk(t, b)
    if t[0] == 'v':
        return t[1] == n
    return any(_occ(n, a, b) for a in t[2])


def mgu(eqs, b=None):
    b = dict(b) if b else {}
    stack = list(eqs)
    while stack:
        s, t = stack.pop()
        s, t = _walk(s, b), _walk(t, b)
        if s[0] == 'v' and t[0] == 'v' and s[1] == t[1]:
            continue
        if s[0] != 'v' and t[0] == 'v':
            s, t = t, s
        if s[0] == 'v':
            if _occ(s[1], t, b):
                return None
            b[s[1]] = t
            continue
        if s[1] != t[1] or len(s[2]) != len(t[2]):
            return None
        stack.extend(zip(s[2], t[2]))
    return b


def resolve(t, b):
    t = _walk(t, b)
    if t[0] == 'v':
        return t
    return ('f', t[1], tuple(resolve(a, b) for a in t[2]))


def unifiable(t, u):
    return mgu([(scoped(t, 'L'), scoped(u, 'R'))]) is not None

# ------------------------------------------------------------------ typing ------------------


def typed(X, TY):
    for st in X:
        sorts = {}
        for (sg, site, t) in st:
            if site not in TY or not in_T(t, TY[site]):
                return False
            for n, s in tvars(t).items():
                sorts.setdefault(n, set()).add(s)
        if any(len(v) > 1 for v in sorts.values()):
            return False
    return True

# ------------------------------------------------------------------ partners ----------------


def partners(X, sites=None):
    """Typed duality: opposite sign, same site. sites: restrict links to these sites."""
    refs = [(i, p) for i, st in enumerate(X) for p in range(len(st))]
    by = {}
    for (i, p) in refs:
        sg, site, _ = X[i][p]
        by.setdefault((site, sg), []).append((i, p))
    P = {}
    for (i, p) in refs:
        sg, site, _ = X[i][p]
        if sites is not None and site not in sites:
            P[(i, p)] = []
            continue
        P[(i, p)] = [r for r in by.get((site, -sg), []) if r != (i, p)]
    return P

# ------------------------------------------------------------------ canonical forms ---------


def canon(X, verts, links, vlabel, plabel):
    """Canonical form of a connected diagram as a labelled graph: DFS from every root, visiting
    rays in port-label order (port labels must be distinct within a vertex); least encoding."""
    n = len(verts)
    best = None
    for root in range(n):
        ids = {}
        order = []
        stack = [root]
        # iterative DFS with explicit port order
        def visit(v):
            ids[v] = len(order)
            order.append(v)
            st = X[verts[v]]
            ports = sorted(range(len(st)), key=lambda p: plabel(verts[v], p))
            for p in ports:
                if (v, p) in links:
                    w = links[(v, p)][0]
                    if w not in ids:
                        visit(w)
        visit(root)
        if len(order) != n:
            raise ValueError('disconnected')
        lab = tuple(vlabel(verts[v]) for v in order)
        ed = set()
        for (v, p), (w, q) in links.items():
            a = (ids[v], plabel(verts[v], p))
            c = (ids[w], plabel(verts[w], q))
            ed.add((a, c) if a <= c else (c, a))
        enc = (lab, tuple(sorted(ed)))
        if best is None or enc < best:
            best = enc
    return best


def exact_key(X, verts, links):
    return canon(X, verts, links, lambda i: i, lambda i, p: p)


def exact_key_order(X, verts, links):
    """As exact_key, with a DFS vertex order realising the least encoding: two diagrams with the
    same key are isomorphic through order1[j] <-> order2[j]."""
    n = len(verts)
    best, best_order = None, None
    for root in range(n):
        ids, order = {}, []

        def visit(v):
            ids[v] = len(order)
            order.append(v)
            for p in range(len(X[verts[v]])):
                if (v, p) in links:
                    w = links[(v, p)][0]
                    if w not in ids:
                        visit(w)
        visit(root)
        lab = tuple(verts[v] for v in order)
        ed = set()
        for (v, p), (w, q) in links.items():
            a, c = (ids[v], p), (ids[w], q)
            ed.add((a, c) if a <= c else (c, a))
        enc = (lab, tuple(sorted(ed)))
        if best is None or enc < best:
            best, best_order = enc, list(order)
    return best, best_order


def equations(X, verts, links):
    eqs = []
    for (v, p), (w, q) in links.items():
        if (v, p) < (w, q):
            eqs.append((scoped(X[verts[v]][p][2], v), scoped(X[verts[w]][q][2], w)))
    return eqs

# ------------------------------------------------------------------ diagrams ----------------


def diagrams(X, P, VB, ghost=None, roots=None):
    """Correct saturated diagrams of X up to isomorphism (exact labels), with at most VB vertices.
    ghost: set of (site, sign) that count as having a dual although no ray carries it (ghost
    ports of a normal form). A free ray with only a ghost dual can never be linked, so a diagram
    holding one is never saturated. Returns (list of (verts, links)), overflow)."""
    ghost = ghost or set()
    start = range(len(X)) if roots is None else roots
    frontier = {}
    for i in start:
        d = ((i,), {})
        frontier[exact_key(X, *d)] = d
    seen = set(frontier)
    found = {}
    overflow = False
    while frontier:
        nxt = {}
        for key, (verts, links) in frontier.items():
            if mgu(equations(X, verts, links)) is None:
                continue
            opens = []
            dead = False
            for v in range(len(verts)):
                for p in range(len(X[verts[v]])):
                    if (v, p) in links:
                        continue
                    sg, site, _ = X[verts[v]][p]
                    if P[(verts[v], p)]:
                        opens.append((v, p))
                    elif (site, -sg) in ghost:
                        dead = True
            if dead:
                continue
            if not opens:
                found[key] = (verts, links)
                continue
            v, p = opens[0]
            i = verts[v]
            for (j, q) in P[(i, p)]:
                for w in range(len(verts)):
                    if verts[w] == j and (w, q) not in links and (w, q) != (v, p):
                        nl = dict(links)
                        nl[(v, p)] = (w, q)
                        nl[(w, q)] = (v, p)
                        k2 = exact_key(X, verts, nl)
                        if k2 not in seen:
                            seen.add(k2)
                            nxt[k2] = (verts, nl)
                if len(verts) >= VB:
                    overflow = True
                    continue
                nv = verts + (j,)
                w = len(verts)
                nl = dict(links)
                nl[(v, p)] = (w, q)
                nl[(w, q)] = (v, p)
                k2 = exact_key(X, nv, nl)
                if k2 not in seen:
                    seen.add(k2)
                    nxt[k2] = (nv, nl)
        frontier = nxt
    return list(found.values()), overflow


def actualise(X, verts, links, tag):
    b = mgu(equations(X, verts, links))
    assert b is not None
    out = []
    for v, i in enumerate(verts):
        for p, (sg, site, t) in enumerate(X[i]):
            if (v, p) in links:
                continue
            out.append((sg, site, resolve(scoped(t, v), b)))
    # rename variables to short, star-local names
    names = {}
    def ren(t):
        if t[0] == 'v':
            if t[1] not in names:
                names[t[1]] = ('x%d' % len(names))
            return ('v', (tag, names[t[1]]), t[2])
        return ('f', t[1], tuple(ren(a) for a in t[2]))
    return tuple((sg, site, ren(t)) for (sg, site, t) in out)

# ------------------------------------------------------------------ splits and H3_c ---------


def side_splits(X, idxs, TY):
    """Per side: stars of idxs holding a + ray at site d form a split at d when there are >= 2.
    Returns (alt: star -> d, shape_ok)."""
    hold = {}
    for i in idxs:
        for d in sorted({site for (sg, site, t) in X[i] if sg > 0 and site in TY}):
            hold.setdefault(d, []).append(i)
    alt, ok = {}, True
    for d, stars in hold.items():
        if len(stars) < 2:
            continue
        guards = []
        for i in stars:
            if i in alt:
                ok = False
            alt[i] = d
            gs = [t for (sg, site, t) in X[i] if sg > 0 and site == d]
            if len(gs) != 1:
                ok = False
            guards.append(gs[0])
        for g1, g2 in itertools.combinations(guards, 2):
            if unifiable(g1, g2):
                ok = False
        prof = {tuple(sorted((site, sg) for (sg, site, t) in X[i])) for i in stars}
        if len(prof) != 1:
            ok = False
    return alt, ok


def h3c(X, P, skel, excluded=()):
    """AtMostOnePartner on the skeleton; and a ray meets each partner star at most once."""
    sk = {}
    for (i, p), ps in P.items():
        if (i, p) in excluded:
            continue
        ps = [r for r in ps if r not in excluded]
        if len({j for (j, q) in ps}) != len(ps):
            return False
        key = skel(i, p)
        for (j, q) in ps:
            sk.setdefault(key, set()).add(skel(j, q))
    return all(len(v) <= 1 for v in sk.values())

# ------------------------------------------------------------------ B_rec -------------------


def head_tail(st):
    pos = [r for r in st if r[0] > 0]
    neg = [r for r in st if r[0] < 0]
    return pos, neg


def brec_report(f, K, I='i', O='o'):
    """RE's clauses: (S2) two rays, a head (+ at i or K) and a tail (- at K or o); (S4) heads'
    guards pairwise non-unifiable per site; (S6) every internal site has a caller; (S7) every
    internal site has a head. Properties: (S3) vars(tail) <= vars(head)."""
    rep = {}
    s2 = True
    for st in f:
        pos, neg = head_tail(st)
        if len(st) != 2 or len(pos) != 1 or len(neg) != 1:
            s2 = False
            continue
        if pos[0][1] not in K and pos[0][1] != I:
            s2 = False
        if neg[0][1] not in K and neg[0][1] != O:
            s2 = False
    rep['S2'] = s2
    s4 = True
    heads = {}
    for st in f:
        for r in st:
            if r[0] > 0:
                heads.setdefault(r[1], []).append(r[2])
    for site, gs in heads.items():
        for g1, g2 in itertools.combinations(gs, 2):
            if unifiable(g1, g2):
                s4 = False
    rep['S4'] = s4
    rep['S6'] = all(any(r[0] < 0 and r[1] == k for st in f for r in st) for k in K)
    rep['S7'] = all(any(r[0] > 0 and r[1] == k for st in f for r in st) for k in K)
    s3 = True
    for st in f:
        pos, neg = head_tail(st)
        hv = set()
        for r in pos:
            hv |= set(tvars(r[2]))
        for r in neg:
            if not set(tvars(r[2])) <= hv:
                s3 = False
    rep['S3'] = s3
    return rep

# ------------------------------------------------------------------ the three poles ---------


class Result:
    def __init__(self, universe, classes, ndiag, overflow, why=''):
        self.universe, self.classes, self.ndiag, self.overflow, self.why = \
            universe, classes, ndiag, overflow, why

    @property
    def passes(self):
        return self.universe and len(self.classes) == 1

    def tag(self):
        if not self.universe:
            return 'fail(U:%s)' % self.why
        n = len(self.classes)
        s = 'pass' if n == 1 else 'fail(%d)' % n
        return s + ('?' if self.overflow else '')


def raw_pole(f, T, TY, K, VB, mode):
    """Readings (i) and (ii) of P_sh on the unexecuted member f, universe U_c^rec."""
    X = list(f) + list(T)
    nf = len(f)
    if not typed(X, TY):
        return Result(False, set(), 0, False, 'untyped')
    P = partners(X)
    talt, tok = side_splits(X, range(nf, len(X)), TY)
    if not tok:
        return Result(False, set(), 0, False, 'test split')
    malt, _ = side_splits(X, range(nf), TY)

    def skel(i, p):
        if i < nf:
            return ('M', X[i][p][1], X[i][p][0])
        if i in talt:
            return ('T', talt[i], X[i][p][1], X[i][p][0])
        return ('t', i, p)
    excluded = {(i, p) for i in range(nf) for p in range(len(X[i])) if X[i][p][1] in K}
    if not h3c(X, P, skel, excluded):
        return Result(False, set(), 0, False, 'H3c')
    ds, ov = diagrams(X, P, VB)

    def vl_i(i):
        if i < nf:
            return ('m', malt[i]) if i in malt else ('ms', i)
        return ('t', talt[i]) if i in talt else ('ts', i)

    def pl(i, p):
        return (X[i][p][1], X[i][p][0])
    keys = set()
    for (verts, links) in ds:
        if mode == 'i':
            keys.add(canon(X, verts, links, vl_i, pl))
        else:
            keys.add(contract_key(X, nf, verts, links, vl_i, pl))
    return Result(True, keys, len(ds), ov)


def contract_key(X, nf, verts, links, vl_i, pl):
    """Interface shadow: contract every maximal member segment meeting the test to one vertex 'M'
    (ports keep their (site, sign) labels); a closed member component keeps its trace shadow."""
    n = len(verts)
    comp = {}
    for v in range(n):
        if verts[v] >= nf or v in comp:
            continue
        stack, c = [v], len(set(comp.values()))
        comp[v] = c
        while stack:
            u = stack.pop()
            for p in range(len(X[verts[u]])):
                if (u, p) in links:
                    w = links[(u, p)][0]
                    if verts[w] < nf and w not in comp:
                        comp[w] = c
                        stack.append(w)
    # a closed member segment: a member component with no free ray and no link to the test (a
    # cycle); it is then the whole diagram, and keeps its trace shadow
    free = any((v, p) not in links for v in comp for p in range(len(X[verts[v]])))
    touches = any(u in comp and w not in comp for (u, p), (w, q) in links.items())
    if comp and not free and not touches:
        return ('closed', canon(X, verts, links, vl_i, pl))
    # build contracted graph: vertices = test occurrences + one per member component
    newv = []
    idmap = {}
    for v in range(n):
        if v in comp:
            key = ('c', comp[v])
            if key not in idmap:
                idmap[key] = len(newv)
                newv.append(('M',))
            idmap[v] = idmap[key]
        else:
            idmap[v] = len(newv)
            newv.append(vl_i(verts[v]))
    # edges with port labels; member internal edges disappear
    edges = set()
    adj = {}
    for (u, p), (w, q) in links.items():
        if u in comp and w in comp:
            continue
        a = (idmap[u], pl(verts[u], p))
        c = (idmap[w], pl(verts[w], q))
        adj.setdefault(a[0], []).append((a[1], c[0], c[1]))
    m = len(newv)
    best = None
    for root in range(m):
        ids, order = {}, []

        def visit(x):
            ids[x] = len(order)
            order.append(x)
            for (pa, y, qa) in sorted(adj.get(x, [])):
                if y not in ids:
                    visit(y)
        visit(root)
        if len(order) != m:
            raise ValueError('disconnected contraction')
        lab = tuple(newv[x] for x in order)
        ed = set()
        for x in range(m):
            for (pa, y, qa) in adj.get(x, []):
                a, c = (ids[x], pa), (ids[y], qa)
                ed.add((a, c) if a <= c else (c, a))
        enc = (lab, tuple(sorted(ed)))
        if best is None or enc < best:
            best = enc
    return ('open', best)


def nf_int(f, K, L, multiset=True):
    """NF_int(f): actualisations of the correct K-saturated diagrams of f alone, links only at
    internal sites, one star per diagram up to isomorphism (an indexed family). Truncated at L
    vertices. Returns (stars, provenance list, overflow, ports)."""
    X = list(f)
    P = partners(X, sites=set(K))
    ds, ov = diagrams(X, P, L)
    stars, prov = [], []
    for n, (verts, links) in enumerate(ds):
        stars.append(actualise(X, verts, links, ('nf', n)))
        prov.append((verts, links))
    if not multiset:
        # the set convention: stars up to renaming, multiplicity dropped
        seen, s2, p2 = set(), [], []
        for st, pv in zip(stars, prov):
            k = star_key(st)
            if k not in seen:
                seen.add(k)
                s2.append(st)
                p2.append(pv)
        stars, prov = s2, p2
    ports = {(site, sg) for st in f for (sg, site, t) in st if site not in K}
    return stars, prov, ov, ports


def star_key(st):
    """A star up to variable renaming and ray order."""
    names = {}
    def ren(t):
        if t[0] == 'v':
            if t[1] not in names:
                names[t[1]] = 'v%d' % len(names)
            return ('v', names[t[1]], t[2])
        return ('f', t[1], tuple(ren(a) for a in t[2]))
    best = None
    for perm in itertools.permutations(st):
        names.clear()
        enc = tuple((sg, site, ren(t)) for (sg, site, t) in perm)
        if best is None or enc < best:
            best = enc
    return best


def ext_pole(NF, T, TY, VB, ghost=frozenset(), bundle=False, phantom_h3c=True):
    """P_trace on NF + T: the literal universe U_c (NF's own inferred split must be well shaped),
    trace shadows, ghost ports for saturation. bundle=True: the normal form's interface stars form
    ONE labelled bundle (GC's U_c^nd: overlapping guards allowed, equal profiles required)."""
    X = list(NF) + list(T)
    n = len(NF)
    if not typed(X, TY):
        return Result(False, set(), 0, False, 'untyped')
    P = partners(X)
    if bundle:
        holders = [i for i in range(n) if any(r[0] > 0 for r in X[i])]
        nalt = {i: 'bundle' for i in holders} if len(holders) >= 2 else {}
        prof = {tuple(sorted((site, sg) for (sg, site, t) in X[i])) for i in holders}
        nok = len(prof) <= 1
    else:
        nalt, nok = side_splits(X, range(n), TY)
    if not nok:
        return Result(False, set(), 0, False, 'NF split')
    talt, tok = side_splits(X, range(n, len(X)), TY)
    if not tok:
        return Result(False, set(), 0, False, 'test split')

    def skel(i, p):
        if i < n:
            if i in nalt:
                return ('N', nalt[i], X[i][p][1], X[i][p][0])
            return ('n', i, p)
        if i in talt:
            return ('T', talt[i], X[i][p][1], X[i][p][0])
        return ('t', i, p)
    if not h3c(X, P, skel):
        return Result(False, set(), 0, False, 'H3c')
    if ghost and phantom_h3c:
        # the ghost ports form one phantom skeleton vertex: each faces at most one skeleton port
        for (gsite, gsign) in ghost:
            facing = {skel(j, q) for j in range(n, len(X)) for q in range(len(X[j]))
                      if X[j][q][1] == gsite and X[j][q][0] == -gsign}
            if len(facing) > 1:
                return Result(False, set(), 0, False, 'H3c(ports)')
    ds, ov = diagrams(X, P, VB, ghost=set(ghost))

    def vl(i):
        if i < n:
            return ('n', nalt[i]) if i in nalt else ('ns', i)
        return ('t', talt[i]) if i in talt else ('ts', i)

    def pl(i, p):
        return (X[i][p][1], X[i][p][0])
    keys = {canon(X, verts, links, vl, pl) for (verts, links) in ds}
    return Result(True, keys, len(ds), ov)

# ------------------------------------------------------------------ NL, the collapse --------


def collapse_check(f, T, TY, K, VB, NF, prov, ghost=frozenset()):
    """The normalisation lemma, checked: every correct saturated diagram of f + T with at most VB
    vertices collapses (each maximal K-connected component of f-occurrences -> the NF star indexed
    by that component, through an explicit isomorphism with its provenance diagram) to a correct
    saturated diagram of NF + T, and every correct saturated diagram of NF + T whose expansion has
    at most VB vertices arises exactly once. NF must hold every K-saturated diagram of f with at
    most VB vertices; prov[i] is NF[i]'s provenance (verts, links) as a diagram of f alone.
    Returns (n_raw, n_nf, ok, detail)."""
    X = list(f) + list(T)
    nf = len(f)
    Kset = set(K)
    P = partners(X)
    raw, _ = diagrams(X, P, VB)
    Xf = list(f)
    prov_info = {}
    for idx, (verts, links) in enumerate(prov):
        key, order = exact_key_order(Xf, verts, links)
        free = [(v, p) for v in range(len(verts)) for p in range(len(Xf[verts[v]]))
                if (v, p) not in links]
        prov_info[key] = (idx, order, {vp: k for k, vp in enumerate(free)})
    Y = list(NF) + list(T)
    n = len(NF)
    images, unmatched = {}, 0
    for (verts, links) in raw:
        # maximal K-connected components of member occurrences
        comp = {}
        for v in range(len(verts)):
            if verts[v] >= nf or v in comp:
                continue
            c = len(set(comp.values()))
            stack = [v]
            comp[v] = c
            while stack:
                u = stack.pop()
                for p in range(len(X[verts[u]])):
                    if (u, p) in links and X[verts[u]][p][1] in Kset:
                        w2 = links[(u, p)][0]
                        if verts[w2] < nf and w2 not in comp:
                            comp[w2] = c
                            stack.append(w2)
        groups = {}
        for v, c in comp.items():
            groups.setdefault(c, []).append(v)
        newverts, cid, raymap, ok = [], {}, {}, True
        for c, vs in sorted(groups.items()):
            vs = sorted(vs)
            loc = {v: k for k, v in enumerate(vs)}
            sub_verts = tuple(verts[v] for v in vs)
            sub_links = {}
            for v in vs:
                for p in range(len(X[verts[v]])):
                    if (v, p) in links and X[verts[v]][p][1] in Kset and links[(v, p)][0] in loc:
                        w2, q = links[(v, p)]
                        sub_links[(loc[v], p)] = (loc[w2], q)
            key, order = exact_key_order(Xf, sub_verts, sub_links)
            if key not in prov_info:
                ok = False
                break
            idx, porder, freepos = prov_info[key]
            # isomorphism: sub-diagram vertex order[j] <-> provenance vertex porder[j]
            iso = {order[j]: porder[j] for j in range(len(order))}
            cid[c] = len(newverts)
            newverts.append(idx)
            for v in vs:
                for p in range(len(X[verts[v]])):
                    if (loc[v], p) in sub_links:
                        continue
                    raymap[(v, p)] = (cid[c], freepos[(iso[loc[v]], p)])
        if not ok:
            unmatched += 1
            continue
        tmap = {}
        for v in range(len(verts)):
            if v not in comp:
                tmap[v] = len(newverts)
                newverts.append(n + verts[v] - nf)
        newlinks = {}
        for (u, p), (w2, q) in links.items():
            if u in comp and w2 in comp and comp[u] == comp[w2] and X[verts[u]][p][1] in Kset:
                continue
            a = raymap[(u, p)] if u in comp else (tmap[u], p)
            b = raymap[(w2, q)] if w2 in comp else (tmap[w2], q)
            newlinks[a] = b
        key = exact_key(Y, tuple(newverts), newlinks)
        images[key] = images.get(key, 0) + 1
    Pn = partners(Y)
    nfd, _ = diagrams(Y, Pn, VB, ghost=set(ghost))
    target = {}
    for (verts, links) in nfd:
        size = sum(len(prov[i][0]) if i < n else 1 for i in verts)
        if size <= VB:
            target[exact_key(Y, verts, links)] = size
    ok = (not unmatched and set(images) == set(target)
          and all(v == 1 for v in images.values()))
    detail = {'unmatched': unmatched, 'raw_only': len(set(images) - set(target)),
              'nf_only': len(set(target) - set(images)),
              'dup': sum(1 for v in images.values() if v != 1)}
    return len(raw), len(target), ok, detail
