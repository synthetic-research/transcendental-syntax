"""VTa: an independent executor for the regime R_c+ (H's R_c with VH's repairs, plus generated
types with nested sorts), written from the definitions in H's report section 1.2, VH's report
section 2 and the TF briefs. Evidence only.

Design choices that differ from VH's vh.py (and from TFa's tfsorts.py layer over it):
  * sorts are tuples: ONE, ZERO, ('+', A, B), ('x', A, B); legacy case sorts 'B' and 'E' are
    constant sorts (for the conservativity check); None is the R00 sort;
  * diagrams are enumerated depth-first with a global table of canonical forms, the canonical
    form being a BREADTH-first traversal from each root (VH: depth-first traversal, breadth-first
    search);
  * (P1) is applied directly: as soon as a correct saturated diagram with a cycle (as many links
    as vertices or more; loops and parallel links count) is found, the union has infinitely many
    classes, and the verdict is 'inf' (VH instead grows covers to the vertex bound);
  * shadows label an alternative's vertex by its split and its linked rays by their bundle
    (site, sign) ONLY, ties being broken by trying every order (VH: (site, sign, rank) ports);
  * the even-split clause can be read with profiles as sets or as multisets (switch);
  * Z2 (no variable of an uninhabited sort) is a switch.
A verdict is one of: 'pass', 'fail' (0 or >= 2 classes, all diagrams found within the bound),
'inf' (a correct saturated cyclic diagram exists), 'untyped', 'h3c' (outside the universe), or
'overflow' (a solvable partial diagram needs a vertex beyond the bound and nothing above decided).
"""
import itertools

# ------------------------------------------------------------------ sorts -------------------
ONE = ('1',)
ZERO = ('0',)


def Sum(a, b):
    return ('+', a, b)


def Prod(a, b):
    return ('x', a, b)


TWO = Sum(ONE, ONE)
THREE = Sum(TWO, ONE)
LEGACY = {'B': ('a^', 'b^'), 'E': ('x^', 'y^', 'z^')}


def is_gen(s):
    return isinstance(s, tuple) and s[0] in ('1', '0', '+', 'x')


def sname(s):
    if s is None:
        return 'R00'
    if s in LEGACY:
        return s
    if s == ONE:
        return '1'
    if s == ZERO:
        return '0'
    if s == TWO:
        return '2'
    if s == THREE:
        return '3'
    return '(%s%s%s)' % (sname(s[1]), s[0], sname(s[2]))

# ------------------------------------------------------------------ terms -------------------
# variable: ('V', key, sort); application: ('F', head, args)


def Vr(name, sort=None):
    return ('V', name, sort)


def Fn(h, *args):
    return ('F', h, tuple(args))


UNIT = Fn('unit')


def inl(t):
    return Fn('inl', t)


def inr(t):
    return Fn('inr', t)


def pair(a, b):
    return Fn('pair', a, b)


A_ = inl(UNIT)
B_ = inr(UNIT)
GEN = {'unit', 'inl', 'inr', 'pair'}
LCON = Fn('l')
RCON = Fn('r')

_VAL = {}


def values(s):
    """closed values of a generated or legacy sort, as a tuple"""
    if s in _VAL:
        return _VAL[s]
    if s in LEGACY:
        out = tuple(Fn(c) for c in LEGACY[s])
    elif s == ONE:
        out = (UNIT,)
    elif s == ZERO:
        out = ()
    elif s[0] == '+':
        out = tuple(inl(x) for x in values(s[1])) + tuple(inr(y) for y in values(s[2]))
    else:
        out = tuple(pair(x, y) for x in values(s[1]) for y in values(s[2]))
    _VAL[s] = out
    return out


def inhabited(s):
    return len(values(s)) > 0


def tstr(t):
    if t[0] == 'V':
        k = t[1]
        while isinstance(k, tuple):
            k = k[-1]
        return str(k)
    if t[1] == 'unit':
        return '*'
    if t == A_:
        return 'a'
    if t == B_:
        return 'b'
    if not t[2]:
        return t[1]
    return '%s(%s)' % (t[1], ','.join(tstr(a) for a in t[2]))


def tvars(t, acc=None):
    """dict key -> sort, in order of first occurrence"""
    if acc is None:
        acc = {}
    if t[0] == 'V':
        acc.setdefault(t[1], t[2])
    else:
        for a in t[2]:
            tvars(a, acc)
    return acc


def subst(t, m):
    if t[0] == 'V':
        return m.get(t[1], t)
    return ('F', t[1], tuple(subst(a, m) for a in t[2]))


def rename(t, tag):
    if t[0] == 'V':
        return ('V', (tag, t[1]), t[2])
    return ('F', t[1], tuple(rename(a, tag) for a in t[2]))


def has_gen(t):
    if t[0] == 'V':
        return False
    return t[1] in GEN or any(has_gen(a) for a in t[2])


def in_T(t, s, z2=True):
    """t in T_s (nested sorts)."""
    if t[0] == 'V':
        return t[2] == s and (not z2 or inhabited(s))
    if s in LEGACY:
        return t[2] == () and t[1] in LEGACY[s]
    if s == ONE:
        return t == UNIT
    if s == ZERO:
        return False
    if s[0] == '+':
        if t[1] == 'inl' and len(t[2]) == 1:
            return in_T(t[2][0], s[1], z2)
        if t[1] == 'inr' and len(t[2]) == 1:
            return in_T(t[2][0], s[2], z2)
        return False
    if t[1] == 'pair' and len(t[2]) == 2:
        return in_T(t[2][0], s[1], z2) and in_T(t[2][1], s[2], z2)
    return False


def r00_term(t):
    """an R00 payload: no generated constructor, no legacy constant, only unsorted variables"""
    if t[0] == 'V':
        return t[2] is None
    if t[1] in GEN:
        return False
    if t[2] == () and any(t[1] in cs for cs in LEGACY.values()):
        return False
    return all(r00_term(a) for a in t[2])

# ------------------------------------------------------------------ unification -------------


def solve(eqs):
    """Robinson unification with occurs check, on a binding table; returns the table or None."""
    b = {}

    def walk(t):
        while t[0] == 'V' and t[1] in b:
            t = b[t[1]]
        return t

    def occurs(k, t):
        t = walk(t)
        if t[0] == 'V':
            return t[1] == k
        return any(occurs(k, a) for a in t[2])

    todo = list(eqs)
    while todo:
        x, y = todo.pop()
        x, y = walk(x), walk(y)
        if x[0] == 'V' and y[0] == 'V' and x[1] == y[1]:
            continue
        if x[0] != 'V' and y[0] == 'V':
            x, y = y, x
        if x[0] == 'V':
            if occurs(x[1], y):
                return None
            b[x[1]] = y
            continue
        if x[1] != y[1] or len(x[2]) != len(y[2]):
            return None
        todo.extend(zip(x[2], y[2]))
    return b


def unifiable(t, u):
    return solve([(rename(t, 'L'), rename(u, 'R'))]) is not None


def resolve(t, b):
    while t[0] == 'V' and t[1] in b:
        t = b[t[1]]
    if t[0] == 'V':
        return t
    return ('F', t[1], tuple(resolve(a, b) for a in t[2]))

# ------------------------------------------------------------------ rays ---------------------
# site ray: ('S', sign, site, payload); pad (plain ray): ('P', payload)


def ray(sign, site, t):
    return ('S', sign, site, t)


def pad(t):
    return ('P', t)


def rstr(r):
    if r[0] == 'P':
        return 'pad(%s)' % tstr(r[1])
    return '%s%s(%s)' % ('+' if r[1] > 0 else '-', r[2], tstr(r[3]))


def cstr(X):
    if not X:
        return '(empty)'
    return ' + '.join('[' + ', '.join(rstr(r) for r in st) + ']' for st in X)


def pl(r):
    return r[3] if r[0] == 'S' else r[1]

# ------------------------------------------------------------------ the typed universe ------


def typed(X, TY, z2=True, pads_r00=True):
    for st in X:
        sorts = {}
        for r in st:
            for k, s in tvars(pl(r)).items():
                sorts.setdefault(k, set()).add(s)
        if any(len(v) > 1 for v in sorts.values()):
            return False
        for r in st:
            if r[0] == 'S' and r[2] in TY:
                if not in_T(r[3], TY[r[2]], z2):
                    return False
            elif r[0] == 'P' and not pads_r00:
                continue
            else:
                if not r00_term(pl(r)):
                    return False
    return True


def dual(r1, r2, TY):
    if r1[0] != 'S' or r2[0] != 'S' or r1[1] != -r2[1] or r1[2] != r2[2]:
        return False
    if r1[2] in TY:
        return True          # typed duality at case-typed sites
    return unifiable(r1[3], r2[3])


def partner_table(X, TY):
    P = {}
    refs = [(i, p) for i, st in enumerate(X) for p in range(len(st))]
    for a in refs:
        P[a] = [b for b in refs if b != a and dual(X[a[0]][a[1]], X[b[0]][b[1]], TY)]
    return P


def find_splits(X, side, TY, profile='multiset'):
    """per side: stars of one side holding a + ray at a case-typed site d form a split at d when
    there are at least two. Returns (alt: star -> split key, shape_ok, why)."""
    hold = {}
    for i, st in enumerate(X):
        for d in {r[2] for r in st if r[0] == 'S' and r[1] == +1 and r[2] in TY}:
            hold.setdefault((side[i], d), []).append(i)
    alt = {}
    for key, stars in sorted(hold.items(), key=repr):
        if len(stars) < 2:
            continue
        d = key[1]
        for i in stars:
            if i in alt:
                return alt, False, 'star in two splits'
            alt[i] = key
        guards = []
        for i in stars:
            gs = [r[3] for r in X[i] if r[0] == 'S' and r[1] == +1 and r[2] == d]
            if len(gs) != 1:
                return alt, False, 'alternative with two guards'
            guards.append(gs[0])
        for g, h in itertools.combinations(guards, 2):
            if unifiable(g, h):
                return alt, False, 'unifiable guards'
        if profile == 'multiset':
            profs = {tuple(sorted((r[2], r[1]) for r in X[i] if r[0] == 'S')) for i in stars}
        else:
            profs = {frozenset((r[2], r[1]) for r in X[i] if r[0] == 'S') for i in stars}
        if len(profs) != 1:
            return alt, False, 'uneven split'
    return alt, True, ''


def skey(alt, X, i, p):
    r = X[i][p]
    if i in alt and r[0] == 'S':
        return ('bundle', alt[i], r[2], r[1])
    return ('ray', i, p)


def h3c(X, side, TY, P, profile='multiset'):
    alt, ok, why = find_splits(X, side, TY, profile)
    if not ok:
        return alt, False, why
    sk = {}
    for (i, p), ps in P.items():
        if len({j for j, _ in ps}) != len(ps):
            return alt, False, 'a ray meets one star twice'
        if not ps:
            continue
        k = skey(alt, X, i, p)
        for (j, q) in ps:
            sk.setdefault(k, set()).add(skey(alt, X, j, q))
    for k, v in sk.items():
        if len(v) > 1:
            return alt, False, 'two skeleton partners'
    return alt, True, ''

# ------------------------------------------------------------------ diagrams ----------------


def _bfs_code(X, verts, links, root):
    num = {root: 0}
    order = [root]
    k = 0
    while k < len(order):
        v = order[k]
        k += 1
        for p in range(len(X[verts[v]])):
            if (v, p) in links:
                w = links[(v, p)][0]
                if w not in num:
                    num[w] = len(order)
                    order.append(w)
    if len(order) != len(verts):
        return None, None
    lab = tuple(verts[v] for v in order)
    ed = []
    for (v, p), (w, q) in links.items():
        a, c = (num[v], p), (num[w], q)
        if a < c:
            ed.append((a, c))
    return (lab, tuple(sorted(ed))), order


def canon_exact(X, verts, links):
    best, best_order = None, None
    for root in range(len(verts)):
        code, order = _bfs_code(X, verts, links, root)
        if best is None or code < best:
            best, best_order = code, order
    return best, best_order


def equations(X, verts, links):
    eqs = []
    for (v, p), (w, q) in links.items():
        if (v, p) < (w, q):
            eqs.append((rename(pl(X[verts[v]][p]), v), rename(pl(X[verts[w]][q]), w)))
    return eqs


def search(X, P, VB):
    """All correct saturated diagrams (connected, ray-injective, links between dual rays) up to
    isomorphism, depth-first. Returns (list of (verts, links), inf, overflow). inf: a correct
    saturated diagram with a cycle was found (P1)."""
    seen = set()
    stack = []
    for i in range(len(X)):
        d = ((i,), {})
        c, _ = canon_exact(X, *d)
        if c not in seen:
            seen.add(c)
            stack.append(d)
    found = []
    overflow = False
    while stack:
        verts, links = stack.pop()
        if solve(equations(X, verts, links)) is None:
            continue
        opens = [(v, p) for v in range(len(verts)) for p in range(len(X[verts[v]]))
                 if (v, p) not in links and P[(verts[v], p)]]
        if not opens:
            if len(links) // 2 >= len(verts):
                return found, True, overflow
            found.append((verts, links))
            continue
        v, p = opens[0]
        for (j, q) in P[(verts[v], p)]:
            for w in range(len(verts)):
                if verts[w] == j and (w, q) not in links and (w, q) != (v, p):
                    nl = dict(links)
                    nl[(v, p)] = (w, q)
                    nl[(w, q)] = (v, p)
                    c, _ = canon_exact(X, verts, nl)
                    if c not in seen:
                        seen.add(c)
                        stack.append((verts, nl))
            if len(verts) >= VB:
                overflow = True
                continue
            nv = verts + (j,)
            nl = dict(links)
            nl[(v, p)] = (len(verts), q)
            nl[(len(verts), q)] = (v, p)
            c, _ = canon_exact(X, nv, nl)
            if c not in seen:
                seen.add(c)
                stack.append((nv, nl))
    return found, False, overflow


def canon_shadow(X, alt, verts, links):
    """Shadow: an alternative's vertex labelled by its split, its linked rays by their bundle
    (site, sign); other stars keep their index and ray index. Ties tried in every order."""
    def vlab(i):
        return ('A',) + alt[i] if i in alt else ('X', i)

    def plab(i, p):
        r = X[i][p]
        if i in alt:
            return ('b', r[2], r[1])
        return ('r', p)

    n = len(verts)
    best = None
    for root in range(n):
        # breadth-first, branching over the order of tied linked ports
        states = [({root: 0}, [root], 0)]
        while states:
            num, order, k = states.pop()
            if k == len(order):
                if len(order) != n:
                    continue
                lab = tuple(vlab(verts[v]) for v in order)
                ed = []
                seen_l = set()
                for (v, p), (w, q) in links.items():
                    key = frozenset([(v, p), (w, q)])
                    if key in seen_l:
                        continue
                    seen_l.add(key)
                    a = (num[v], plab(verts[v], p))
                    c = (num[w], plab(verts[w], q))
                    ed.append((a, c) if a <= c else (c, a))
                code = (lab, tuple(sorted(ed)))
                if best is None or code < best:
                    best = code
                continue
            v = order[k]
            ports = [p for p in range(len(X[verts[v]])) if (v, p) in links]
            groups = {}
            for p in ports:
                groups.setdefault(plab(verts[v], p), []).append(p)
            keys = sorted(groups)
            perms = [list(itertools.permutations(groups[g])) for g in keys]
            for choice in itertools.product(*perms):
                seq = [p for grp in choice for p in grp]
                num2 = dict(num)
                order2 = list(order)
                for p in seq:
                    w = links[(v, p)][0]
                    if w not in num2:
                        num2[w] = len(order2)
                        order2.append(w)
                states.append((num2, order2, k + 1))
    return best


def verdict(M, T, TY, VB=10, profile='multiset', z2=True, pads_r00=True, detail=False, typing=True):
    X = [list(st) for st in M] + [list(st) for st in T]
    side = [0] * len(M) + [1] * len(T)
    info = {}

    def out(v):
        info['v'] = v
        return (v, info) if detail else v

    if typing and not typed(X, TY, z2, pads_r00):
        return out('untyped')
    P = partner_table(X, TY)
    alt, ok, why = h3c(X, side, TY, P, profile)
    if not ok:
        info['why'] = why
        return out('h3c')
    ds, inf, ovf = search(X, P, VB)
    info['n_correct'] = len(ds)
    info['overflow'] = ovf
    if inf:
        return out('inf')
    shadows = {canon_shadow(X, alt, *d) for d in ds}
    info['n_classes'] = len(shadows)
    if len(shadows) >= 2:
        return out('fail')          # more diagrams can only add classes
    if ovf:
        return out('overflow')
    return out('pass' if len(shadows) == 1 else 'fail')


def passes(M, T, TY, VB=10, **kw):
    return verdict(M, T, TY, VB, **kw) == 'pass'


def skeleton_component_is_tree(M, T, TY, star_index=0, profile='multiset'):
    """The skeleton of M + T (splits collapsed to one vertex, bundles as ports, one edge per
    partner pair of skeleton ports): is the component of star `star_index` (of M) a tree?
    Returns None when the union is outside H3_c."""
    X = [list(st) for st in M] + [list(st) for st in T]
    side = [0] * len(M) + [1] * len(T)
    P = partner_table(X, TY)
    alt, ok, why = h3c(X, side, TY, P, profile)
    if not ok:
        return None

    def owner(i):
        return ('split',) + alt[i] if i in alt else ('star', i)
    edges = set()
    for (i, p), ps in P.items():
        for (j, q) in ps:
            a = (owner(i), skey(alt, X, i, p))
            b = (owner(j), skey(alt, X, j, q))
            edges.add(frozenset([a, b]) if a != b else frozenset([a]))
    adj = {}
    for e in edges:
        ends = list(e)
        if len(ends) == 1:
            u = w = ends[0][0]
        else:
            u, w = ends[0][0], ends[1][0]
        adj.setdefault(u, []).append(w)
        adj.setdefault(w, []).append(u)
    start = owner(star_index)
    comp = {start}
    todo = [start]
    while todo:
        u = todo.pop()
        for w in adj.get(u, []):
            if w not in comp:
                comp.add(w)
                todo.append(w)
    ne = 0
    for e in edges:
        ends = list(e)
        if ends[0][0] in comp:
            ne += 1
    return ne == len(comp) - 1

# ------------------------------------------------------------------ terms of a sort ---------


def _shapes(s, z2):
    """linear shapes of T_s: terms with placeholder variables ('?', sort)"""
    out = []
    if not z2 or inhabited(s):
        out.append(('V', '?', s))
    if s == ONE:
        out.append(UNIT)
    elif s == ZERO:
        pass
    elif s[0] == '+':
        out += [inl(t) for t in _shapes(s[1], z2)] + [inr(t) for t in _shapes(s[2], z2)]
    else:
        out += [pair(a, b) for a in _shapes(s[1], z2) for b in _shapes(s[2], z2)]
    return out


def _holes(t, acc):
    if t[0] == 'V':
        acc.append(t[2])
    else:
        for a in t[2]:
            _holes(a, acc)
    return acc


def _fill(t, names, it):
    if t[0] == 'V':
        return ('V', names[next(it)], t[2])
    return ('F', t[1], tuple(_fill(a, names, it) for a in t[2]))


def normal_names(t, prefix='x'):
    ren = {}
    order = []

    def go(u):
        if u[0] == 'V':
            if u[1] not in ren:
                ren[u[1]] = ('V', '%s%d' % (prefix, len(ren)), u[2])
        else:
            for a in u[2]:
                go(a)
    go(t)
    return subst(t, {k: v for k, v in ren.items()})


def _restricted_growth(n):
    """all set partitions of range(n) as restricted growth strings"""
    if n == 0:
        yield ()
        return
    def rec(prefix, m):
        if len(prefix) == n:
            yield tuple(prefix)
            return
        for c in range(m + 2):
            yield from rec(prefix + [c], max(m, c))
    yield from rec([0], 0)


_TERMS = {}


def terms(s, z2=True):
    """T_s up to renaming, with every sharing pattern (variables shared only within a sort)"""
    key = (s, z2)
    if key in _TERMS:
        return list(_TERMS[key])
    res = {}
    for sh in _shapes(s, z2):
        hs = _holes(sh, [])
        for rg in _restricted_growth(len(hs)):
            # a block may only join holes of one sort
            blocks = {}
            okb = True
            for h, c in zip(hs, rg):
                if blocks.setdefault(c, h) != h:
                    okb = False
                    break
            if not okb:
                continue
            names = ['y%d' % c for c in rg]
            t = normal_names(_fill(sh, names, iter(range(len(hs)))))
            res[repr(t)] = t
    out = sorted(res.values(), key=lambda t: (len(repr(t)), repr(t)))
    _TERMS[key] = tuple(out)
    return list(out)


def instances(t):
    vs = list(tvars(t).items())
    res = set()
    for vals in itertools.product(*[values(s) for _, s in vs]):
        res.add(subst(t, {k: v for (k, _), v in zip(vs, vals)}))
    return frozenset(res)


def point(t, site='l'):
    return [[ray(-1, site, t)]]


def consumers(G, k=0, site='l'):
    return [[ray(+1, site, g)] for g in G] + [[] for _ in range(k)]
