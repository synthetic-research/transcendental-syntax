"""VCP's independent stellar executor (written for this verification, from the definitions in
H's report 1.2, VH's repairs as listed in TFa's brief, GC's report R6 and RE's report E1.1-E1.3).
It shares no code with vh.py, tfsorts.py, gvh.py, CP's scripts, or the earlier partial run's stel.py.

Terms:  ('v', name, sort)  |  ('f', symbol, args)
Sorts:  '1' | 'N' | ('+', A, B) | ('*', A, B)
Rays:   (sign, site, term), sign in {+1, -1}
A union is built from parts; each part has a role:
  'plain'  : points, tests, R_c-shaped members (inferred splits, per side);
  'bundle' : P1b labelled bundles (one label per star, or None for unlabelled stars);
  'brec'   : a B_rec member (RE E1.1), one skeleton vertex with ports (i,+), (o,-).

Typed duality: every site is case-typed, so two rays are dual iff they have opposite signs at the
same site (H 1.2, repair R3), whatever their payloads.
Diagrams: finite connected multigraphs of star occurrences; each ray occurrence is in at most one
link; links join dual rays.  Saturated: no free ray has a dual anywhere in the union (static).
Correct: the link equations, with each occurrence renamed apart, are unifiable (Robinson, occurs
check).  Trace shadows: each occurrence is replaced by its split / bundle / star, with its ray
profile, and each link end by its (site, sign).  A correct saturated diagram with a cycle gives
infinitely many shadow classes (cut a cycle edge in two copies and cross-link them), reported INF.
P_sh: the union is in the universe and has exactly one class.
"""
import itertools

INF = float('inf')

# ------------------------------------------------------------------ terms
STAR = ('f', 'star', ())
ZERO = ('f', 'z', ())


def inl(t):
    return ('f', 'inl', (t,))


def inr(t):
    return ('f', 'inr', (t,))


def pair(a, b):
    return ('f', 'pair', (a, b))


def S(t):
    return ('f', 's', (t,))


def num(n, base=ZERO):
    t = base
    for _ in range(n):
        t = S(t)
    return t


def V(name, sort):
    return ('v', name, sort)


A_ = inl(STAR)   # a
B_ = inr(STAR)   # b
TWO = ('+', '1', '1')
THREE = ('+', TWO, '1')


def prod(a, b):
    return ('*', a, b)


def summ(a, b):
    return ('+', a, b)


def show(t):
    if t[0] == 'v':
        n = t[1]
        if isinstance(n, tuple):
            n = '_'.join(str(x) for x in n)
        return str(n)
    sym, args = t[1], t[2]
    if sym == 'star':
        return '*'
    if sym == 'z':
        return '0'
    if sym == 's':
        k, u = 0, t
        while u[0] == 'f' and u[1] == 's':
            k += 1
            u = u[2][0]
        return ('%d' % k) if u == ZERO else ('s%d(%s)' % (k, show(u)))
    if t == A_:
        return 'a'
    if t == B_:
        return 'b'
    return sym + '(' + ','.join(show(a) for a in args) + ')'


def sort_ok(t, sort):
    if t[0] == 'v':
        return t[2] == sort
    sym, args = t[1], t[2]
    if sort == '1':
        return sym == 'star'
    if sort == 'N':
        return sym == 'z' or (sym == 's' and sort_ok(args[0], 'N'))
    if sort[0] == '+':
        return (sym == 'inl' and sort_ok(args[0], sort[1])) or \
               (sym == 'inr' and sort_ok(args[0], sort[2]))
    if sort[0] == '*':
        return sym == 'pair' and sort_ok(args[0], sort[1]) and sort_ok(args[1], sort[2])
    return False


def tvars(t, acc=None):
    if acc is None:
        acc = []
    if t[0] == 'v':
        if t not in acc:
            acc.append(t)
    else:
        for a in t[2]:
            tvars(a, acc)
    return acc


def subst(t, sb):
    if t[0] == 'v':
        u = sb.get(t)
        return t if u is None else subst(u, sb)
    if not t[2]:
        return t
    return ('f', t[1], tuple(subst(a, sb) for a in t[2]))


def rename(t, tag):
    if t[0] == 'v':
        return ('v', (tag, t[1]), t[2])
    if not t[2]:
        return t
    return ('f', t[1], tuple(rename(a, tag) for a in t[2]))


def _walk(t, sb):
    while t[0] == 'v' and t in sb:
        t = sb[t]
    return t


def _occurs(v, t, sb):
    t = _walk(t, sb)
    if t == v:
        return True
    if t[0] == 'f':
        for a in t[2]:
            if _occurs(v, a, sb):
                return True
    return False


def unify_all(eqs):
    """Robinson unification with occurs check; sort-respecting bindings. Returns dict or None."""
    sb = {}
    stack = list(eqs)
    while stack:
        a, b = stack.pop()
        a, b = _walk(a, sb), _walk(b, sb)
        if a == b:
            continue
        if a[0] == 'v' and b[0] == 'v':
            if a[2] != b[2]:
                return None
            sb[a] = b
            continue
        if a[0] == 'v' or b[0] == 'v':
            # unions are checked typed before any diagram is built, so equations only ever
            # equate terms at positions of one sort; no further sort check is needed here
            if b[0] == 'v':
                a, b = b, a
            if _occurs(a, b, sb):
                return None
            sb[a] = b
            continue
        if a[1] != b[1] or len(a[2]) != len(b[2]):
            return None
        stack.extend(zip(a[2], b[2]))
    return sb


def unifiable(t, u):
    return unify_all([(rename(t, 'L'), rename(u, 'R'))]) is not None


def mgu_instance(t, u):
    sb = unify_all([(rename(t, 'L'), rename(u, 'R'))])
    if sb is None:
        return None
    return canon_term(subst(rename(t, 'L'), sb))


def _simul(t, mp):
    if t[0] == 'v':
        return mp.get(t, t)
    if not t[2]:
        return t
    return ('f', t[1], tuple(_simul(a, mp) for a in t[2]))


def canon_term(t):
    """rename variables x0, x1, ... in order of first occurrence (a simultaneous renaming)"""
    vs = tvars(t)
    return _simul(t, {v: ('v', 'x%d' % k, v[2]) for k, v in enumerate(vs)})


# ------------------------------------------------------------------ values, terms, instances
def values(sort, nmax=6):
    if sort == '1':
        return [STAR]
    if sort == 'N':
        return [num(n) for n in range(nmax + 1)]
    if sort[0] == '+':
        return [inl(x) for x in values(sort[1], nmax)] + [inr(y) for y in values(sort[2], nmax)]
    return [pair(x, y) for x in values(sort[1], nmax) for y in values(sort[2], nmax)]


def nat_depth(t):
    """max numeral size occurring in a closed term"""
    if t[0] == 'v':
        return 0
    if t[1] in ('z', 's'):
        k, u = 0, t
        while u[0] == 'f' and u[1] == 's':
            k += 1
            u = u[2][0]
        return k
    return max([nat_depth(a) for a in t[2]] + [0])


def instances(t, nmax=6):
    vs = tvars(t)
    out = set()
    for ch in itertools.product(*[values(v[2], nmax) for v in vs]):
        u = subst(t, dict(zip(vs, ch)))
        if nat_depth(u) <= nmax:
            out.add(u)
    return frozenset(out)


_CNT = itertools.count()


def fresh(sort):
    return ('v', 'q%d' % next(_CNT), sort)


def _shapes(sort, dN):
    if sort == '1':
        return [STAR, fresh('1')]
    if sort == 'N':
        return [num(n) for n in range(dN + 1)] + [num(n, fresh('N')) for n in range(dN + 1)]
    if sort[0] == '+':
        return [inl(x) for x in _shapes(sort[1], dN)] + [inr(y) for y in _shapes(sort[2], dN)] + \
               [fresh(sort)]
    return [pair(x, y) for x in _shapes(sort[1], dN) for y in _shapes(sort[2], dN)] + [fresh(sort)]


def _partitions(xs):
    if not xs:
        yield []
        return
    h, rest = xs[0], xs[1:]
    for p in _partitions(rest):
        for k in range(len(p)):
            yield p[:k] + [[h] + p[k]] + p[k + 1:]
        yield [[h]] + p


def all_terms(sort, dN=2, sharing=True):
    """T_sort up to renaming; every pattern of sharing between same-sort variables."""
    out = set()
    for sh in _shapes(sort, dN):
        vs = tvars(sh)
        if not sharing:
            out.add(canon_term(sh))
            continue
        groups = {}
        for v in vs:
            groups.setdefault(v[2], []).append(v)
        for parts in itertools.product(*[list(_partitions(g)) for g in groups.values()]):
            sb = {}
            for p in parts:
                for blk in p:
                    for v in blk[1:]:
                        sb[v] = blk[0]
            out.add(canon_term(subst(sh, sb)))
    return sorted(out, key=lambda t: (len(show(t)), show(t)))


def complement(c, sort):
    """Pairwise non-unifiable linear patterns whose instances are V_sort - {c} (built by induction:
    my own construction of the complement lemma; checked against instance sets by the caller)."""
    if sort == '1':
        return []
    if sort == 'N':
        n = nat_depth(c)
        return [num(m) for m in range(n)] + [num(n + 1, fresh('N'))]
    sym, args = c[1], c[2]
    if sort[0] == '+':
        if sym == 'inl':
            return [inl(g) for g in complement(args[0], sort[1])] + [inr(fresh(sort[2]))]
        return [inl(fresh(sort[1]))] + [inr(g) for g in complement(args[0], sort[2])]
    c1, c2 = args
    return [pair(g, fresh(sort[2])) for g in complement(c1, sort[1])] + \
           [pair(c1, g) for g in complement(c2, sort[2])]


# ------------------------------------------------------------------ unions
class Union:
    """stars: list of tuples of rays.  meta per star: (part index, role, label)."""

    def __init__(self, parts, TY):
        self.TY = TY
        self.parts = parts
        self.stars, self.meta = [], []
        for pi, p in enumerate(parts):
            labels = p.get('labels') or [None] * len(p['stars'])
            for si, st in enumerate(p['stars']):
                self.stars.append(tuple(st))
                self.meta.append((pi, p['role'], labels[si], si))
        by = {}
        for i, st in enumerate(self.stars):
            for r, (sg, site, _) in enumerate(st):
                by.setdefault((site, sg), []).append((i, r))
        self.duals = {}
        for i, st in enumerate(self.stars):
            for r, (sg, site, _) in enumerate(st):
                self.duals[(i, r)] = [d for d in by.get((site, -sg), []) if d != (i, r)]
        self._shadow_ids()

    # --- splits, bundles, shadow ids
    def _shadow_ids(self):
        self.sid = [None] * len(self.stars)
        self.shape_ok = True
        for pi, p in enumerate(self.parts):
            idx = [i for i in range(len(self.stars)) if self.meta[i][0] == pi]
            role = p['role']
            if role == 'bundle':
                labelled = [i for i in idx if self.meta[i][2] is not None]
                plain = [i for i in idx if self.meta[i][2] is None]
                for i in labelled:
                    self.sid[i] = ('bundle', pi, self.meta[i][2])
                groups = {}
                for i in labelled:
                    groups.setdefault(self.meta[i][2], []).append(i)
                for g in groups.values():
                    profs = {profile(self.stars[i]) for i in g}
                    if len(profs) > 1:
                        self.shape_ok = False
            else:
                plain = idx
            # inferred splits among the plain stars of this part
            heads = {}
            for i in plain:
                for (sg, site, t) in self.stars[i]:
                    if sg == +1:
                        heads.setdefault(site, [])
                        if i not in heads[site]:
                            heads[site].append(i)
            owner = {}
            for site, members in heads.items():
                if len(members) >= 2:
                    for i in members:
                        if i in owner:
                            self.shape_ok = False
                        owner[i] = site
                        self.sid[i] = ('split', pi, site)
                    guards = []
                    for i in members:
                        gs = [t for (sg, s2, t) in self.stars[i] if sg == +1 and s2 == site]
                        if len(gs) != 1:
                            self.shape_ok = False
                        guards.append(gs[0])
                    for g1, g2 in itertools.combinations(guards, 2):
                        if unifiable(g1, g2):
                            self.shape_ok = False
                    if role != 'brec':
                        profs = {profile(self.stars[i]) for i in members}
                        if len(profs) > 1:
                            self.shape_ok = False      # the even-split clause (R_c+)
            for i in plain:
                if self.sid[i] is None:
                    self.sid[i] = ('star', pi, self.meta[i][3])

    # --- the universe
    def typed(self):
        for st in self.stars:
            names = {}
            for (sg, site, t) in st:
                if site not in self.TY or not sort_ok(t, self.TY[site]):
                    return False
                for v in tvars(t):
                    if names.setdefault(v[1], v[2]) != v[2]:
                        return False
        return True

    def brec_ok(self, pi):
        """RE E1.1: (S2) two rays, a head (+ at i or k) and a tail (- at k or o); (S4) heads'
        guards pairwise non-unifiable per site; (S6) every internal site has a caller; (S7) and a
        head."""
        p = self.parts[pi]
        K = set(p['K'])
        sts = p['stars']
        for st in sts:
            if len(st) != 2:
                return False
            hs = [r for r in st if r[0] == +1]
            ts = [r for r in st if r[0] == -1]
            if len(hs) != 1 or len(ts) != 1:
                return False
            if hs[0][1] not in K | {'i'} or ts[0][1] not in K | {'o'}:
                return False
        for site in K | {'i'}:
            gs = [r[2] for st in sts for r in st if r[0] == +1 and r[1] == site]
            for g1, g2 in itertools.combinations(gs, 2):
                if unifiable(g1, g2):
                    return False
        for k in K:
            if not any(r[0] == -1 and r[1] == k for st in sts for r in st):
                return False
            if not any(r[0] == +1 and r[1] == k for st in sts for r in st):
                return False
        return True

    def skeleton_ok(self):
        """H3_c: AtMostOnePartner on the skeleton (splits, bundles and B_rec members collapsed)."""
        verts = {}
        for i, st in enumerate(self.stars):
            pi, role = self.meta[i][0], self.meta[i][1]
            if role == 'brec':
                key = ('brec', pi)
                ports = {}
                for (sg, site, _) in st:
                    if site in ('i', 'o'):
                        ports[(site, sg)] = 1
            else:
                key = self.sid[i] if self.sid[i][0] in ('split', 'bundle') else ('star', pi, i)
                ports = {}
                for (sg, site, _) in st:
                    ports[(site, sg)] = ports.get((site, sg), 0) + 1
            pm = verts.setdefault(key, {})
            for k, m in ports.items():
                pm[k] = max(pm.get(k, 0), m)
        for v, pm in verts.items():
            for (site, sg), m in pm.items():
                tot = 0
                for w, pm2 in verts.items():
                    tot += pm2.get((site, -sg), 0)
                if tot > 1:
                    return False
        return True

    def in_universe(self):
        if not self.typed() or not self.shape_ok:
            return False
        for pi, p in enumerate(self.parts):
            if p['role'] == 'brec' and not self.brec_ok(pi):
                return False
        return self.skeleton_ok()


def profile(st):
    return tuple(sorted((site, sg) for (sg, site, _) in st))


# ------------------------------------------------------------------ diagrams
def _correct(U, occs, links):
    eqs = []
    for (o1, r1), (o2, r2) in links:
        eqs.append((rename(U.stars[occs[o1]][r1][2], o1), rename(U.stars[occs[o2]][r2][2], o2)))
    return unify_all(eqs) is not None


def _canon(n, nbr, vlabel, port_orders):
    """canonical code of a connected port graph; port_orders: list (per vertex) of candidate
    orderings of its linked ports; nbr[(o, r)] = (o2, r2); vlabel(o); plabel(o, r) inside orders"""
    best = None
    for combo in itertools.product(*port_orders):
        for root in range(n):
            num_ = {root: 0}
            q = [root]
            code = []
            k = 0
            while k < len(q):
                o = q[k]
                k += 1
                row = [vlabel(o)]
                for (r, lab) in combo[o]:
                    o2, r2 = nbr[(o, r)]
                    if o2 not in num_:
                        num_[o2] = len(num_)
                        q.append(o2)
                    row.append((lab, num_[o2]))
                code.append(tuple(row))
            code = tuple(code)
            if best is None or code < best:
                best = code
    return best


def raw_key(U, occs, links):
    nbr = {}
    for a, b in links:
        nbr[a] = b
        nbr[b] = a
    # the label of a link end is (this ray index, far ray index): the code is a complete invariant
    orders2 = []
    for o, i in enumerate(occs):
        rs = [(r, (r, nbr[(o, r)][1])) for r in range(len(U.stars[i])) if (o, r) in nbr]
        orders2.append([rs])
    return _canon(len(occs), nbr, lambda o: occs[o], orders2) + (len(occs),)


def shadow_key(U, occs, links):
    nbr = {}
    for a, b in links:
        nbr[a] = b
        nbr[b] = a
    orders = []
    for o, i in enumerate(occs):
        st = U.stars[i]
        rs = [r for r in range(len(st)) if (o, r) in nbr]
        lab = {}
        for r in rs:
            far_o, far_r = nbr[(o, r)]
            fs = U.stars[occs[far_o]][far_r]
            lab[r] = ((st[r][1], st[r][0]), (fs[1], fs[0]))
        groups = {}
        for r in rs:
            groups.setdefault(lab[r], []).append(r)
        keys = sorted(groups)
        choices = []
        for perm in itertools.product(*[list(itertools.permutations(groups[k])) for k in keys]):
            seq = []
            for k, p in zip(keys, perm):
                seq.extend((r, lab[r]) for r in p)
            choices.append(seq)
        orders.append(choices)
    vl = lambda o: (U.sid[occs[o]], profile(U.stars[occs[o]]))
    return _canon(len(occs), nbr, vl, orders) + (len(occs),)


def csat(U, VB=8, anchors=None):
    """All correct saturated diagrams (up to isomorphism), and an overflow flag."""
    found = {}
    seen = set()
    overflow = [False]

    def first_free(occs, used):
        for o, i in enumerate(occs):
            for r in range(len(U.stars[i])):
                if (o, r) not in used and U.duals[(i, r)]:
                    return (o, r)
        return None

    def rec(occs, links, used):
        key = raw_key(U, occs, links)
        if key in seen:
            return
        seen.add(key)
        fr = first_free(occs, used)
        if fr is None:
            found[key] = (tuple(occs), tuple(links))
            return
        o, r = fr
        i = occs[o]
        for (j, q) in U.duals[(i, r)]:
            n = len(occs)
            l = ((o, r), (n, q))
            if n < VB:
                if _correct(U, occs + [j], links + [l]):
                    rec(occs + [j], links + [l], used | {(o, r), (n, q)})
            else:
                if _correct(U, occs + [j], links + [l]):
                    overflow[0] = True
            for o2, i2 in enumerate(occs):
                if i2 == j and (o2, q) not in used and (o2, q) != (o, r):
                    l2 = ((o, r), (o2, q))
                    if _correct(U, occs, links + [l2]):
                        rec(occs, links + [l2], used | {(o, r), (o2, q)})

    roots = range(len(U.stars)) if anchors is None else anchors
    for i in roots:
        rec([i], [], frozenset())
    return list(found.values()), overflow[0]


def verdict(U, VB=8, anchors=None):
    """(passes, #classes, #diagrams, overflow, in_universe)"""
    if not U.in_universe():
        return False, None, None, False, False
    ds, ov = csat(U, VB, anchors)
    if any(len(l) >= len(o) for o, l in ds):
        return False, INF, len(ds), ov, True
    keys = {shadow_key(U, o, l) for o, l in ds}
    return len(keys) == 1, len(keys), len(ds), ov, True


# ------------------------------------------------------------------ builders
def point(t, site='l'):
    return [(-1, site, t)]


def consumer(g, site='l'):
    return [(+1, site, g)]


def test_Gk(G, k, site='l'):
    return [consumer(g, site) for g in G] + [[] for _ in range(k)]


def plain(stars):
    return {'role': 'plain', 'stars': stars}


def bundle(stars, labels):
    return {'role': 'bundle', 'stars': stars, 'labels': labels}


def brec(stars, K):
    return {'role': 'brec', 'stars': stars, 'K': K}
