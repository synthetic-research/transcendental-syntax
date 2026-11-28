"""VIF: an independent executor for R_c+ (H's R_c, section 1.2, with VH's repairs), written from the
definitions, sharing no code with vh.py, vta.py, vtb.py, tfsorts.py, nx.py or ifsem.py.

Regime implemented
  * typed duality D_c: at a case-typed site two rays are dual iff they have opposite signs and the
    same site, whatever the payloads. Every site used here is case-typed (TY gives its sort).
  * typed universe: every payload at a site of sort tau lies in T_tau, with sorted variables, and a
    variable name is never used with two sorts inside one star.
  * splits per side: the stars of one side that hold a + ray at a case-typed site d form that side's
    split at d when there are at least two. Shape: each star an alternative of at most one split,
    exactly one + ray at d per alternative, pairwise non-unifiable guards (renamed apart), the same
    (site, sign) profile for every alternative (even split).
  * H3_c: the skeleton maps a ray of an alternative to its bundle (split, site, sign); every skeleton
    ray has at most one skeleton partner, and no ray has two partner rays in one star.
  * diagrams: connected, ray-injective (each ray occurrence in at most one link), links only between
    dual rays; saturated = no free ray has a dual in the union; correct = the equations (variables
    renamed apart per occurrence) are solvable (my own unifier: worklist with triangular bindings and
    occurs check).
  * pole P_sh: exactly one class of correct saturated diagrams up to shadows (alternatives replaced by
    their split, ports labelled (site, sign, rank)), and finitely many classes.
    - (P1) [VH; Lean not_finiteClasses_of_onCycle]: a correct saturated diagram with a cycle has
      k-fold covers for every k, so infinitely many classes: verdict 'inf' (a decided fail).
    - two or more shadows among the correct saturated diagrams found: a decided fail.
    - search: breadth-first growth from single stars, the first open ray in my own order, branch over
      every partner (an existing free ray, or a new copy); partial diagrams with unsolvable equations
      are pruned (equations only grow). OVERFLOW: a solvable partial diagram needs a new vertex beyond
      the vertex bound VB; then a verdict that is not already decided is 'overflow' (undecided).
  * dedup by isomorphism: canonical form by BREADTH-first traversal from every root, ports in order.
Terms: ('v', name, sort) | ('f', symbol, args).  Sorts: 'N', '1', 'L2' (lists over 2), 'LN' (lists
over N), 'TR' (binary trees), ('+', A, B), ('x', A, B)."""
import itertools

TWO = ('+', '1', '1')


# ------------------------------------------------------------------ terms -------------------------
def V(name, so):
    return ('v', name, so)


def F(sym, *args):
    return ('f', sym, tuple(args))


Z = F('z')
U = F('u')
A = F('inl', U)
B = F('inr', U)
NIL = F('nil')
LEAF = F('leaf')


def S(t):
    return F('s', t)


def num(n, base=None):
    t = Z if base is None else base
    for _ in range(n):
        t = S(t)
    return t


def pair(a, b):
    return F('pair', a, b)


def inl(a):
    return F('inl', a)


def inr(a):
    return F('inr', a)


def cons(a, l):
    return F('cons', a, l)


def node(a, b):
    return F('node', a, b)


def ctors(so):
    """the constructors of a sort: list of (symbol, argument sorts)."""
    if so == 'N':
        return [('z', ()), ('s', ('N',))]
    if so == '1':
        return [('u', ())]
    if so == 'L2':
        return [('nil', ()), ('cons', (TWO, 'L2'))]
    if so == 'LN':
        return [('nil', ()), ('cons', ('N', 'LN'))]
    if so == 'TR':
        return [('leaf', ()), ('node', ('TR', 'TR'))]
    if so[0] == '+':
        return [('inl', (so[1],)), ('inr', (so[2],))]
    if so[0] == 'x':
        return [('pair', (so[1], so[2]))]
    raise ValueError(so)


def in_T(t, so):
    """t in T_so: constructors at their own sort, variables of exactly that sort."""
    if t[0] == 'v':
        return t[2] == so
    for sym, ar in ctors(so):
        if t[1] == sym and len(t[2]) == len(ar):
            return all(in_T(a, s) for a, s in zip(t[2], ar))
    return False


def tvars(t, acc=None):
    acc = {} if acc is None else acc
    if t[0] == 'v':
        acc.setdefault(t[1], set()).add(t[2])
    else:
        for a in t[2]:
            tvars(a, acc)
    return acc


def var_occurrences(t, acc=None):
    acc = {} if acc is None else acc
    if t[0] == 'v':
        acc[t[1]] = acc.get(t[1], 0) + 1
    else:
        for a in t[2]:
            var_occurrences(a, acc)
    return acc


def rename(t, tag):
    if t[0] == 'v':
        return ('v', (t[1], tag), t[2])
    return ('f', t[1], tuple(rename(a, tag) for a in t[2]))


def show(t):
    if t[0] == 'v':
        n = t[1]
        return n if isinstance(n, str) else str(n)
    if t[1] in ('z', 's'):
        k, u = 0, t
        while u[0] == 'f' and u[1] == 's':
            k += 1
            u = u[2][0]
        if u == Z:
            return str(k)
        inner = show(u)
        return inner if k == 0 else ('s(%s)' % inner if k == 1 else 's^%d(%s)' % (k, inner))
    if t == U:
        return '*'
    if t == A:
        return 'a'
    if t == B:
        return 'b'
    if t[1] == 'nil':
        return '[]'
    if t[1] == 'leaf':
        return 'lf'
    if t[1] == 'cons':
        return '%s:%s' % (show(t[2][0]), show(t[2][1]))
    if t[1] == 'pair':
        return '(%s,%s)' % (show(t[2][0]), show(t[2][1]))
    return '%s(%s)' % (t[1], ','.join(show(a) for a in t[2]))


# ------------------------------------------------------------------ unification ------------------
def _walk(t, b):
    while t[0] == 'v' and t[1] in b:
        t = b[t[1]]
    return t


def _occurs(n, t, b):
    t = _walk(t, b)
    if t[0] == 'v':
        return t[1] == n
    return any(_occurs(n, a, b) for a in t[2])


def unify(eqs):
    """worklist unification with triangular bindings; returns the bindings or None."""
    b = {}
    work = list(eqs)
    while work:
        s, t = work.pop()
        s, t = _walk(s, b), _walk(t, b)
        if s[0] == 'v' and t[0] == 'v' and s[1] == t[1]:
            continue
        if s[0] == 'v':
            if _occurs(s[1], t, b):
                return None
            b[s[1]] = t
            continue
        if t[0] == 'v':
            if _occurs(t[1], s, b):
                return None
            b[t[1]] = s
            continue
        if s[1] != t[1] or len(s[2]) != len(t[2]):
            return None
        work.extend(zip(s[2], t[2]))
    return b


def unifiable(s, t):
    return unify([(rename(s, 0), rename(t, 1))]) is not None


def resolve(t, b):
    t = _walk(t, b)
    if t[0] == 'v':
        return t
    return ('f', t[1], tuple(resolve(a, b) for a in t[2]))


# ------------------------------------------------------------------ closed values, matching -----
def values(so, W):
    """closed values of sort so, bounded: N < W; lists of length < W//2 (elements of N < W//2);
    trees of depth < 4 (W ignored beyond that); products and sums componentwise."""
    if so == '1':
        return [U]
    if so == 'N':
        return [num(n) for n in range(W)]
    if so == 'L2':
        out, layer = [NIL], [NIL]
        for _ in range(max(1, W // 2) - 1):
            layer = [cons(c, l) for c in (A, B) for l in layer]
            out += layer
        return out
    if so == 'LN':
        out, layer = [NIL], [NIL]
        el = [num(n) for n in range(max(2, W // 2))]
        for _ in range(max(1, W // 2) - 1):
            layer = [cons(c, l) for c in el for l in layer]
            out += layer
        return out
    if so == 'TR':
        # trees of depth <= min(4, W): W = 3 gives 26 trees, W = 4 gives 677
        out = [LEAF]
        for _ in range(min(4, max(1, W))):
            out = [LEAF] + [node(x, y) for x in out for y in out]
        return out
    if so[0] == '+':
        return [inl(x) for x in values(so[1], W)] + [inr(y) for y in values(so[2], W)]
    return [pair(x, y) for x in values(so[1], W) for y in values(so[2], W)]


def match(pat, val, m):
    if pat[0] == 'v':
        if pat[1] in m:
            return m[pat[1]] == val
        m[pat[1]] = val
        return True
    if val[0] != 'f' or pat[1] != val[1] or len(pat[2]) != len(val[2]):
        return False
    return all(match(p, v, m) for p, v in zip(pat[2], val[2]))


def inst(t, so, W):
    return frozenset(v for v in values(so, W) if match(t, v, {}))


# exact semantics at N: [[s^n z]] = {n}  ('pt', n);  [[s^n y]] = up-set from n  ('up', n)
def instN(t):
    k = 0
    while t[0] == 'f' and t[1] == 's':
        k += 1
        t = t[2][0]
    return ('pt', k) if t == Z else ('up', k)


def meetsN(a, b):
    (ka, na), (kb, nb) = a, b
    if ka == 'pt' and kb == 'pt':
        return na == nb
    if ka == 'pt':
        return na >= nb
    if kb == 'pt':
        return nb >= na
    return True


def subsetN(a, b):
    """[[a]] subset of [[b]]"""
    (ka, na), (kb, nb) = a, b
    if kb == 'pt':
        return ka == 'pt' and na == nb
    return na >= nb


# ------------------------------------------------------------------ constellations ---------------
def typed(X, TY):
    for st in X:
        sorts = {}
        for (sg, site, t) in st:
            if site not in TY:
                return False
            for n, ss in tvars(t).items():
                sorts.setdefault(n, set()).update(ss)
            if not in_T(t, TY[site]):
                return False
        if any(len(ss) > 1 for ss in sorts.values()):
            return False
    return True


def partner_map(X):
    P = {}
    for i, st in enumerate(X):
        for p, (sg, site, _) in enumerate(st):
            P[(i, p)] = [(j, q) for j, st2 in enumerate(X) for q, (sg2, site2, _) in enumerate(st2)
                         if (j, q) != (i, p) and sg2 == -sg and site2 == site]
    return P


def split_structure(X, side):
    hold = {}
    for i, st in enumerate(X):
        for d in sorted({site for (sg, site, _) in st if sg > 0}):
            hold.setdefault((side[i], d), []).append(i)
    alt, ok = {}, True
    for key, members in hold.items():
        if len(members) < 2:
            continue
        guards = []
        for i in members:
            if i in alt:
                ok = False
            alt[i] = key
            gs = [t for (sg, site, t) in X[i] if sg > 0 and site == key[1]]
            if len(gs) != 1:
                ok = False
            guards.append(gs[0])
        for g, h in itertools.combinations(guards, 2):
            if unifiable(g, h):
                ok = False
        profiles = {tuple(sorted((site, sg) for (sg, site, _) in X[i])) for i in members}
        if len(profiles) != 1:
            ok = False
    return alt, ok


def h3c(X, P, alt):
    def sk(i, p):
        if i in alt:
            return ('B', alt[i], X[i][p][1], X[i][p][0])
        return ('R', i, p)
    seen = {}
    for (i, p), ps in P.items():
        if len({j for (j, q) in ps}) != len(ps):
            return False
        for (j, q) in ps:
            seen.setdefault(sk(i, p), set()).add(sk(j, q))
    return all(len(s) <= 1 for s in seen.values())


def _canon(verts, links, vlab, plab, nports):
    """BFS canonical form of a connected port-labelled graph; links: dict (v,p)->(w,q)."""
    best = None
    n = len(verts)
    for root in range(n):
        order = [root]
        idx = {root: 0}
        k = 0
        while k < len(order):
            v = order[k]
            k += 1
            for p in sorted(range(nports(v)), key=lambda p: plab(v, p)):
                if (v, p) in links:
                    w = links[(v, p)][0]
                    if w not in idx:
                        idx[w] = len(order)
                        order.append(w)
        if len(order) != n:
            raise ValueError('disconnected diagram')
        labs = tuple(vlab(v) for v in order)
        edges = sorted({tuple(sorted(((idx[v], plab(v, p)), (idx[w], plab(w, q)))))
                        for (v, p), (w, q) in links.items()})
        enc = (labs, tuple(edges))
        if best is None or enc < best:
            best = enc
    return best


def _equations(X, verts, links):
    out = []
    for (v, p), (w, q) in links.items():
        if (v, p) < (w, q):
            out.append((rename(X[verts[v]][p][2], v), rename(X[verts[w]][q][2], w)))
    return out


def diagrams(X, P, VB, stop_on_cycle=False):
    """correct saturated diagrams (up to iso) and the overflow flag."""
    ident_v = None

    def key(verts, links):
        return _canon(verts, links, lambda v: verts[v], lambda v, p: p, lambda v: len(X[verts[v]]))
    frontier, seen = [], set()
    for i in range(len(X)):
        d = ((i,), {})
        k = key(*d)
        if k not in seen:
            seen.add(k)
            frontier.append(d)
    found, overflow = [], False
    while frontier:
        nxt = []
        for verts, links in frontier:
            if unify(_equations(X, verts, links)) is None:
                continue
            opens = [(v, p) for v in range(len(verts)) for p in range(len(X[verts[v]]))
                     if (v, p) not in links and P[(verts[v], p)]]
            if not opens:
                found.append((verts, links))
                if stop_on_cycle and len(links) // 2 >= len(verts):
                    return found, overflow
                continue
            v, p = opens[0]
            for (j, q) in P[(verts[v], p)]:
                for w in range(len(verts)):
                    if verts[w] == j and (w, q) not in links and (w, q) != (v, p):
                        nl = dict(links)
                        nl[(v, p)] = (w, q)
                        nl[(w, q)] = (v, p)
                        k = key(verts, nl)
                        if k not in seen:
                            seen.add(k)
                            nxt.append((verts, nl))
                if len(verts) >= VB:
                    overflow = True
                    continue
                nv = verts + (j,)
                w = len(verts)
                nl = dict(links)
                nl[(v, p)] = (w, q)
                nl[(w, q)] = (v, p)
                k = key(nv, nl)
                if k not in seen:
                    seen.add(k)
                    nxt.append((nv, nl))
        frontier = nxt
    return found, overflow


def verdict(M, T, TY, VB=10, detail=False):
    """M: member, T: test (lists of stars; a star is a list of rays (sign, site, term))."""
    X = list(M) + list(T)
    side = [0] * len(M) + [1] * len(T)
    info = {}

    def out(v):
        return (v, info) if detail else v
    if not typed(X, TY):
        return out('untyped')
    P = partner_map(X)
    alt, ok = split_structure(X, side)
    if not ok or not h3c(X, P, alt):
        return out('h3c')
    found, overflow = diagrams(X, P, VB, stop_on_cycle=True)
    info['n_correct'] = len(found)
    info['overflow'] = overflow
    if any(len(links) // 2 >= len(verts) for verts, links in found):
        info['why'] = 'P1'
        return out('inf')

    def plab_for(verts):
        def plab(v, p):
            st = X[verts[v]]
            sg, site, _ = st[p]
            rank = sum(1 for r in st[:p] if r[0] == sg and r[1] == site)
            return (site, sg, rank)
        return plab
    shadows = set()
    for verts, links in found:
        shadows.add(_canon(verts, links,
                           lambda v, verts=verts: ('S',) + alt[verts[v]] if verts[v] in alt
                           else ('X', verts[v]),
                           plab_for(verts), lambda v, verts=verts: len(X[verts[v]])))
    info['n_classes'] = len(shadows)
    if len(shadows) >= 2:
        return out('fail')
    if overflow:
        return out('overflow')
    return out('pass' if len(shadows) == 1 else 'fail')


# ------------------------------------------------------------------ helpers -----------------------
def point(t, site='l'):
    return [[(-1, site, t)]]


def test(G, k=0, site='l'):
    return [[(+1, site, g)] for g in G] + [[] for _ in range(k)]


def predict_thm1(meets, G_empty, k):
    """Theorem 1: G empty -> k == 0; else (k == 0 and meets) or (k == 1 and not meets)."""
    if G_empty:
        return k == 0
    return (k == 0 and meets) or (k == 1 and not meets)


# ------------------------------------------------------------------ complements of linear terms --
_fresh = [0]


def fresh(so):
    _fresh[0] += 1
    return V('_f%d' % _fresh[0], so)


def is_linear(t):
    return all(c == 1 for c in var_occurrences(t).values())


def complement(t, so):
    """t linear in T_so: a list of linear patterns whose instance sets partition V_so minus [[t]]
    (first position of difference)."""
    if t[0] == 'v':
        return []
    out = []
    for sym, ar in ctors(so):
        if sym != t[1]:
            out.append(F(sym, *[fresh(s) for s in ar]))
    ar = dict(ctors(so))[t[1]]
    args = t[2]
    for i in range(len(args)):
        for c in complement(args[i], ar[i]):
            new = list(args[:i]) + [c] + [fresh(ar[k]) for k in range(i + 1, len(args))]
            out.append(F(t[1], *new))
    return out
