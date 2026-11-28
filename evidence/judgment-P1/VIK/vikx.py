"""VIK's independent executor for R_c+ with the sort N (written from the definitions in H's
report 1.2, VH's repairs, TFa's brief and TFb's conventions).  Standard library only.

Representation
  sorts : '1', 'N', ('+', A, B), ('*', A, B)
  terms : ('V', name, sort) | ('C', head, args)   heads: '*', 'inl', 'inr', 'pair', '0', 's'
  ray   : (sign, site, term), sign in (+1, -1)
  star  : tuple of rays;  constellation: list of stars
  TY    : dict site -> sort (every site used here is case-typed)

Two independent verdict engines for the pole P_sh:
  verdict_cover : skeleton + H3_c + covering of skeleton components (exact on trees; cyclic
                  components searched up to K sheets; the only inexact outcome is 'pass?')
  verdict_brute : direct enumeration of ray-injective connected diagrams under typed duality,
                  saturation, correctness, iso classes and bundle shadows, with a vertex bound
Execution (wired cut) under ES2022's duality D: execute(), by direct diagram enumeration.
"""
import itertools

ONE, NAT = '1', 'N'


def Sum(a, b):
    return ('+', a, b)


def Prod(a, b):
    return ('*', a, b)


TWO = Sum(ONE, ONE)
THREE = Sum(TWO, ONE)


def V(n, s):
    return ('V', n, s)


def Cn(h, *args):
    return ('C', h, tuple(args))


ZERO = Cn('0')
STAR = Cn('*')


def S(t, k=1):
    for _ in range(k):
        t = ('C', 's', (t,))
    return t


def num(n):
    return S(ZERO, n)


def INL(t):
    return ('C', 'inl', (t,))


def INR(t):
    return ('C', 'inr', (t,))


def PAIR(a, b):
    return ('C', 'pair', (a, b))


A_ = INL(STAR)
B_ = INR(STAR)


def sstr(s):
    if s in (ONE, NAT):
        return s
    if s == TWO:
        return '2'
    return '(%s%s%s)' % (sstr(s[1]), '+' if s[0] == '+' else 'x', sstr(s[2]))


def tstr(t):
    if t[0] == 'V':
        n = t[1]
        while isinstance(n, tuple):
            n = n[-1]
        return str(n)
    if t == ZERO:
        return '0'
    if t[1] == 's':
        k, u = 0, t
        while u[0] == 'C' and u[1] == 's':
            k, u = k + 1, u[2][0]
        return str(k) if u == ZERO else '%s+%d' % (tstr(u), k)
    if t == STAR:
        return '*'
    if t == A_:
        return 'a'
    if t == B_:
        return 'b'
    return '%s(%s)' % (t[1], ','.join(tstr(a) for a in t[2]))


def pstr(f):
    return ' | '.join('%s->%s' % (tstr(g), tstr(o)) for g, o in f)

# ------------------------------------------------------------------ typing -------------------


def wellsorted(t, s):
    if t[0] == 'V':
        return t[2] == s
    h, args = t[1], t[2]
    if s == NAT:
        return (h == '0' and not args) or (h == 's' and len(args) == 1 and wellsorted(args[0], NAT))
    if s == ONE:
        return h == '*' and not args
    if s[0] == '+':
        return len(args) == 1 and ((h == 'inl' and wellsorted(args[0], s[1])) or
                                   (h == 'inr' and wellsorted(args[0], s[2])))
    return h == 'pair' and len(args) == 2 and wellsorted(args[0], s[1]) and wellsorted(args[1], s[2])


def var_occ(t, acc=None):
    acc = [] if acc is None else acc
    if t[0] == 'V':
        acc.append((t[1], t[2]))
    else:
        for a in t[2]:
            var_occ(a, acc)
    return acc


def tvars(t):
    return {n for n, _ in var_occ(t)}


def is_closed(t):
    return not var_occ(t)


def finite_sort(s):
    if s == NAT:
        return False
    if s == ONE:
        return True
    return finite_sort(s[1]) and finite_sort(s[2])

# ------------------------------------------------------------------ unification --------------


def rename(t, tag):
    if t[0] == 'V':
        return ('V', (tag, t[1]), t[2])
    return ('C', t[1], tuple(rename(a, tag) for a in t[2]))


def walk(t, sub):
    while t[0] == 'V' and t[1] in sub:
        t = sub[t[1]]
    return t


def occurs(n, t, sub):
    t = walk(t, sub)
    if t[0] == 'V':
        return t[1] == n
    return any(occurs(n, a, sub) for a in t[2])


def unify(eqs, sub=None):
    """Robinson unification with occurs check.  Returns a (triangular) substitution or None."""
    sub = dict(sub) if sub else {}
    stack = list(eqs)
    while stack:
        a, b = stack.pop()
        a, b = walk(a, sub), walk(b, sub)
        if a[0] == 'V' and b[0] == 'V' and a[1] == b[1]:
            continue
        if a[0] == 'V':
            if occurs(a[1], b, sub):
                return None
            sub[a[1]] = b
            continue
        if b[0] == 'V':
            if occurs(b[1], a, sub):
                return None
            sub[b[1]] = a
            continue
        if a[1] != b[1] or len(a[2]) != len(b[2]):
            return None
        stack.extend(zip(a[2], b[2]))
    return sub


def resolve(t, sub):
    t = walk(t, sub)
    if t[0] == 'V':
        return t
    return ('C', t[1], tuple(resolve(a, sub) for a in t[2]))


def unifiable(a, b):
    return unify([(rename(a, 'L'), rename(b, 'R'))]) is not None


def subst(t, m):
    if t[0] == 'V':
        return m.get(t[1], t)
    return ('C', t[1], tuple(subst(a, m) for a in t[2]))


def match(p, c, m=None):
    """first-order matching of pattern p against closed c."""
    m = {} if m is None else dict(m)

    def go(p, c):
        if p[0] == 'V':
            if p[1] in m:
                return m[p[1]] == c
            m[p[1]] = c
            return True
        if c[0] != 'C' or p[1] != c[1] or len(p[2]) != len(c[2]):
            return False
        return all(go(x, y) for x, y in zip(p[2], c[2]))
    return m if go(p, c) else None

# ------------------------------------------------------------------ closed values ------------


def values(s, d):
    """closed values of sort s with numerals <= d."""
    if s == NAT:
        return [num(n) for n in range(d + 1)]
    if s == ONE:
        return [STAR]
    if s[0] == '+':
        return [INL(x) for x in values(s[1], d)] + [INR(y) for y in values(s[2], d)]
    return [PAIR(x, y) for x in values(s[1], d) for y in values(s[2], d)]


def nat_positions(s):
    """max number of N positions in a closed value of s."""
    if s == NAT:
        return 1
    if s == ONE:
        return 0
    if s[0] == '+':
        return max(nat_positions(s[1]), nat_positions(s[2]))
    return nat_positions(s[1]) + nat_positions(s[2])


def max_const(t):
    """largest numeral constant or offset occurring in t."""
    if t[0] == 'V':
        return 0
    if t[1] == 's':
        k, u = 0, t
        while u[0] == 'C' and u[1] == 's':
            k, u = k + 1, u[2][0]
        return max(k, max_const(u))
    return max([0] + [max_const(a) for a in t[2]])


def exact_window(pats, s):
    """W such that coverage/disjointness of V_s by the pattern family is decided on numerals <= W
    (VIK's compression lemma: W = d * C with C > every constant and offset)."""
    C = 1 + max([0] + [max_const(p) for p in pats])
    return nat_positions(s) * C


def covers(pats, s, W=None):
    """exact exhaustiveness check (with W = exact_window) of a pattern family over V_s."""
    W = exact_window(pats, s) if W is None else W
    for c in values(s, W):
        if not any(match(p, c) is not None for p in pats):
            return False, c
    return True, None

# ------------------------------------------------------------------ presentations ------------


def arrow(f, i='i', o='o'):
    return [((+1, i, g), (-1, o, t)) for g, t in f]


def evalf(f, c):
    out = []
    for k, (g, t) in enumerate(f):
        m = match(g, c)
        if m is not None:
            out.append((k, subst(t, m)))
    return out


def fun(f, c):
    r = evalf(f, c)
    if len(r) != 1 or not is_closed(r[0][1]):
        return None
    return r[0][1]


def determinate(f):
    return all(tvars(t) <= tvars(g) for g, t in f)


def disjoint(f):
    return all(not unifiable(g1, g2) for (g1, _), (g2, _) in itertools.combinations(f, 2))


def exhaustive(f, s):
    return covers([g for g, _ in f], s)[0]


def branchwise(f, g):
    """g o f by the branchwise formula {(pi th, s th) : th = mgu(t, chi)}."""
    out = []
    for k, (pa, ta) in enumerate(f):
        for l, (cb, sb) in enumerate(g):
            pa_, ta_ = rename(pa, ('f', k)), rename(ta, ('f', k))
            cb_, sb_ = rename(cb, ('g', l)), rename(sb, ('g', l))
            th = unify([(ta_, cb_)])
            if th is None:
                continue
            out.append((resolve(pa_, th), resolve(sb_, th)))
    return out

# ------------------------------------------------------------------ canonical forms (~ps) ----


def canon_term(t, names):
    if t[0] == 'V':
        if t[1] not in names:
            names[t[1]] = len(names)
        return ('V', names[t[1]], t[2])
    return ('C', t[1], tuple(canon_term(a, names) for a in t[2]))


def canon_star(st):
    """canonical form of a star up to renaming and ray permutation (small stars: brute force)."""
    best = None
    for perm in itertools.permutations(st):
        names = {}
        key = tuple((r[0], r[1], canon_term(r[2], names)) for r in perm)
        if best is None or repr(key) < repr(best):
            best = key
    return best


def canon_const(X):
    return tuple(sorted((canon_star(st) for st in X), key=repr))

# ------------------------------------------------------------------ the universe U_c ---------


class Skel:
    pass


def analyse(M, T, TY):
    """Typing, per-side splits with their shape clauses, and the H3_c skeleton.
    Returns (ok, reason, skel)."""
    stars = [('M', st) for st in M] + [('T', st) for st in T]
    for side, st in stars:
        sorts = {}
        for sg, site, t in st:
            if site not in TY or not wellsorted(t, TY[site]):
                return False, 'untyped', None
            for n, s in var_occ(t):
                if sorts.setdefault(n, s) != s:
                    return False, 'two-sort name', None
    sites = sorted({r[1] for _, st in stars for r in st})
    member = {}
    splits = []
    for side in ('M', 'T'):
        for site in sites:
            hs = [g for g, (sd, st) in enumerate(stars) if sd == side and any(r[0] == +1 and r[1] == site for r in st)]
            if len(hs) >= 2:
                sid = len(splits)
                splits.append((side, site, hs))
                for g in hs:
                    if g in member:
                        return False, 'alternative of two splits', None
                    member[g] = sid
    for sid, (side, site, hs) in enumerate(splits):
        guards = []
        for g in hs:
            pl = [r for r in stars[g][1] if r[0] == +1 and r[1] == site]
            if len(pl) != 1:
                return False, 'two guards in one alternative', None
            guards.append(pl[0][2])
        for a, b in itertools.combinations(guards, 2):
            if unifiable(a, b):
                return False, 'unifiable guards', None
        profs = [sorted((r[1], r[0]) for r in stars[g][1]) for g in hs]
        if any(p != profs[0] for p in profs):
            return False, 'uneven split', None
    # vertices and ports
    verts = []   # (kind, [star ids], ports) ; port = key
    vert_of = {}
    for sid, (side, site, hs) in enumerate(splits):
        keys = sorted(set((r[1], r[0]) for r in stars[hs[0]][1]))
        mult = {k: sum(1 for r in stars[hs[0]][1] if (r[1], r[0]) == k) for k in keys}
        verts.append(('split', hs, [('b', k[0], k[1], mult[k]) for k in keys]))
        for g in hs:
            vert_of[g] = len(verts) - 1
    for g, (side, st) in enumerate(stars):
        if g in member:
            continue
        verts.append(('star', [g], [('r', r[1], r[0], j) for j, r in enumerate(st)]))
        vert_of[g] = len(verts) - 1
    allports = [(v, p) for v, (_, _, ports) in enumerate(verts) for p in range(len(ports))]
    partners = {vp: [] for vp in allports}
    for (v1, p1), (v2, p2) in itertools.combinations(allports, 2):
        a, b = verts[v1][2][p1], verts[v2][2][p2]
        if a[1] == b[1] and a[2] == -b[2]:
            partners[(v1, p1)].append((v2, p2))
            partners[(v2, p2)].append((v1, p1))
    for vp, ps in partners.items():
        if len(ps) > 1:
            return False, 'H3_c: two partners', None
        if ps and verts[vp[0]][2][vp[1]][0] == 'b' and verts[vp[0]][2][vp[1]][3] > 1:
            return False, 'H3_c: bundle met twice', None
    edges = []
    seen = set()
    for vp, ps in partners.items():
        for q in ps:
            e = tuple(sorted([vp, q]))
            if e not in seen:
                seen.add(e)
                edges.append(e)
    sk = Skel()
    sk.stars, sk.verts, sk.edges, sk.splits, sk.member, sk.vert_of = stars, verts, edges, splits, member, vert_of
    return True, 'ok', sk


def port_ray(sk, v, p, g):
    """the ray of star g (an alternative of vertex v, or v's star) in port p of v."""
    kind, _, ports = sk.verts[v]
    key = ports[p]
    st = sk.stars[g][1]
    if key[0] == 'r':
        return st[key[3]]
    rs = [r for r in st if r[1] == key[1] and r[0] == key[2]]
    return rs[0]


def _components(sk):
    adj = {v: [] for v in range(len(sk.verts))}
    for (v1, p1), (v2, p2) in sk.edges:
        adj[v1].append(v2)
        adj[v2].append(v1)
    comps, seen = [], set()
    for v in range(len(sk.verts)):
        if v in seen:
            continue
        comp, stack = [], [v]
        seen.add(v)
        while stack:
            u = stack.pop()
            comp.append(u)
            for w in adj[u]:
                if w not in seen:
                    seen.add(w)
                    stack.append(w)
        comps.append(sorted(comp))
    return comps


def _solve_cover(sk, cverts, cedges, limit_nodes=200000):
    """cverts: list of (v, sheet); cedges: list of ((cv1, p1), (cv2, p2)) between cover vertices
    (indices into cverts).  Backtrack over alternatives with incremental unification.
    Returns True if some choice of alternatives makes the system solvable."""
    n = len(cverts)
    # order cover vertices by BFS so that each vertex (after the first) meets an earlier one
    adj = {i: [] for i in range(n)}
    for (a, pa), (b, pb) in cedges:
        adj[a].append(b)
        adj[b].append(a)
    order, seen = [], set()
    for r in range(n):
        if r in seen:
            continue
        seen.add(r)
        q = [r]
        while q:
            u = q.pop(0)
            order.append(u)
            for w in adj[u]:
                if w not in seen:
                    seen.add(w)
                    q.append(w)
    pos = {u: k for k, u in enumerate(order)}
    edges_at = {u: [] for u in range(n)}
    for (a, pa), (b, pb) in cedges:
        later = a if pos[a] >= pos[b] else b
        edges_at[later].append(((a, pa), (b, pb)))
    choice = {}
    budget = [limit_nodes]

    def payload(cv, p):
        v, sheet = cverts[cv]
        g = choice[cv]
        r = port_ray(sk, v, p, g)
        return rename(r[2], (cv,))

    def rec(k, sub):
        if k == n:
            return True
        budget[0] -= 1
        if budget[0] < 0:
            raise RuntimeError('budget')
        cv = order[k]
        v, sheet = cverts[cv]
        for g in sk.verts[v][1]:
            choice[cv] = g
            eqs = [(payload(a, pa), payload(b, pb)) for (a, pa), (b, pb) in edges_at[cv]]
            s2 = unify(eqs, sub)
            if s2 is not None and rec(k + 1, s2):
                return True
        del choice[cv]
        return False
    return rec(0, {})


def component_count(sk, comp, K=3):
    """0 / 1 for a tree component (exact); 'inf' or '0?' for a cyclic one (searched to K sheets)."""
    cset = set(comp)
    cedges = [e for e in sk.edges if e[0][0] in cset]
    if len(cedges) == len(comp) - 1:
        idx = {v: k for k, v in enumerate(comp)}
        cverts = [(v, 0) for v in comp]
        ce = [((idx[a], pa), (idx[b], pb)) for (a, pa), (b, pb) in cedges]
        return 1 if _solve_cover(sk, cverts, ce) else 0
    # build a spanning tree by BFS over edges
    in_tree = set()
    seen = {comp[0]}
    frontier = [comp[0]]
    while frontier:
        u = frontier.pop(0)
        for k, e in enumerate(cedges):
            (a, pa), (b, pb) = e
            if k in in_tree:
                continue
            if a == u and b not in seen:
                seen.add(b)
                in_tree.add(k)
                frontier.append(b)
            elif b == u and a not in seen:
                seen.add(a)
                in_tree.add(k)
                frontier.append(a)
    nontree = [k for k in range(len(cedges)) if k not in in_tree]
    for ksh in range(1, K + 1):
        perms = list(itertools.permutations(range(ksh)))
        for choice in itertools.product(perms, repeat=len(nontree)):
            pm = dict(zip(nontree, choice))
            cverts = [(v, s) for v in comp for s in range(ksh)]
            cid = {(v, s): k for k, (v, s) in enumerate(cverts)}
            ce = []
            for k, ((a, pa), (b, pb)) in enumerate(cedges):
                for s in range(ksh):
                    t = pm[k][s] if k in pm else s
                    ce.append(((cid[(a, s)], pa), (cid[(b, t)], pb)))
            # connected?
            adj = {i: set() for i in range(len(cverts))}
            for (x, _), (y, _) in ce:
                adj[x].add(y)
                adj[y].add(x)
            st, sn = [0], {0}
            while st:
                u = st.pop()
                for w in adj[u]:
                    if w not in sn:
                        sn.add(w)
                        st.append(w)
            if len(sn) != len(cverts):
                continue
            if _solve_cover(sk, cverts, ce):
                return 'inf'
    return '0?'


def verdict_cover(M, T, TY, K=3, detail=False):
    """'pass' | 'fail' | 'pass?' (a cyclic component had no solvable cover up to K sheets, all
    other components gave exactly one class)."""
    ok, why, sk = analyse(M, T, TY)
    if not ok:
        return ('fail', {'universe': why}) if detail else 'fail'
    total, inf, unknown = 0, False, False
    counts = []
    for comp in _components(sk):
        c = component_count(sk, comp, K)
        counts.append(c)
        if c == 'inf':
            inf = True
        elif c == '0?':
            unknown = True
        else:
            total += c
    if inf or total != 1:
        res = 'fail'
    else:
        res = 'pass?' if unknown else 'pass'
    return (res, {'counts': counts}) if detail else res

# ------------------------------------------------------------------ brute-force diagrams -----


def _dual_typed(r1, r2):
    return r1[1] == r2[1] and r1[0] == -r2[0]


def enumerate_diagrams(stars, dual, VB=8, correct_only=True, max_nodes=400000):
    """All connected, ray-injective, saturated diagrams over `stars` (list of stars) under the
    duality predicate dual(r1, r2) on rays (payloads renamed apart by the caller's predicate if it
    needs them), with at most VB vertices.  Incorrect partial diagrams are pruned when
    correct_only.  Returns (list of (labels, edges, sub), overflow flag)."""
    rays = [(g, j) for g, st in enumerate(stars) for j in range(len(st))]
    duals = {}
    for (g, j) in rays:
        duals[(g, j)] = [(h, k) for (h, k) in rays if dual(stars[g][j], stars[h][k]) and (g, j) != (h, k)]
    results = {}
    overflow = [False]
    seen = set()
    budget = [max_nodes]

    def canon(labels, edges):
        best = None
        n = len(labels)
        for r in range(n):
            num_ = {r: 0}
            order = [r]
            q = [r]
            while q:
                u = q.pop(0)
                for j in range(len(stars[labels[u]])):
                    e = edges.get((u, j))
                    if e is not None and e[0] not in num_:
                        num_[e[0]] = len(order)
                        order.append(e[0])
                        q.append(e[0])
            key = tuple((labels[u], tuple((num_[edges[(u, j)][0]], edges[(u, j)][1]) if (u, j) in edges else (-1, -1)
                                          for j in range(len(stars[labels[u]])))) for u in order)
            if best is None or key < best:
                best = key
        return best

    def rec(labels, edges, sub):
        budget[0] -= 1
        if budget[0] < 0:
            raise RuntimeError('budget')
        key = canon(labels, edges)
        if key in seen:
            return
        seen.add(key)
        # first free ray occurrence with a dual
        target = None
        for u in range(len(labels)):
            for j in range(len(stars[labels[u]])):
                if (u, j) not in edges and duals[(labels[u], j)]:
                    target = (u, j)
                    break
            if target:
                break
        if target is None:
            results[key] = (list(labels), dict(edges), sub)
            return
        u, j = target
        pu = rename(stars[labels[u]][j][2], (u,))
        for (h, k) in duals[(labels[u], j)]:
            # link to an existing free occurrence
            for w in range(len(labels)):
                if labels[w] == h and (w, k) not in edges and (w, k) != (u, j):
                    s2 = unify([(pu, rename(stars[h][k][2], (w,)))], sub)
                    if s2 is None and correct_only:
                        continue
                    e2 = dict(edges)
                    e2[(u, j)] = (w, k)
                    e2[(w, k)] = (u, j)
                    rec(labels, e2, s2 if s2 is not None else sub)
            # a new occurrence
            w = len(labels)
            s2 = unify([(pu, rename(stars[h][k][2], (w,)))], sub)
            if s2 is None and correct_only:
                continue
            if len(labels) >= VB:
                overflow[0] = True
                continue
            e2 = dict(edges)
            e2[(u, j)] = (w, k)
            e2[(w, k)] = (u, j)
            rec(labels + [h], e2, s2 if s2 is not None else sub)

    for g in range(len(stars)):
        rec([g], {}, {})
    return list(results.values()), overflow[0]


def _splits_only(M, T):
    """per-side splits (holders of + rays at a site, when >= 2), with no shape or partner check:
    used only to compute shadows when the universe check is switched off."""
    stars = [('M', st) for st in M] + [('T', st) for st in T]
    sk = Skel()
    sk.stars = stars
    sk.member = {}
    sites = sorted({r[1] for _, st in stars for r in st})
    sid = 0
    for side in ('M', 'T'):
        for site in sites:
            hs = [g for g, (sd, st) in enumerate(stars) if sd == side and any(r[0] == +1 and r[1] == site for r in st)]
            if len(hs) >= 2:
                for g in hs:
                    sk.member.setdefault(g, sid)
                sid += 1
    return sk


def verdict_brute(M, T, TY, VB=8, detail=False, universe=True):
    """Direct P_sh: universe, correct saturated D_c-diagrams up to iso, one shadow class, finitely
    many classes.  'pass' | 'fail' | 'ovf' (a correct partial diagram needed more than VB
    vertices and fewer than two shadows were found).  universe=False drops typing, the split
    shape clauses and H3_c (the 'partner conditions off' calibration)."""
    if universe:
        ok, why, sk = analyse(M, T, TY)
    else:
        ok, why, sk = True, 'universe check off', _splits_only(M, T)
    if not ok:
        return ('fail', {'universe': why}) if detail else 'fail'
    stars = [st for _, st in sk.stars]
    diags, ovf = enumerate_diagrams(stars, _dual_typed, VB=VB, correct_only=True)
    shadows = set()
    for labels, edges, sub in diags:
        shadows.add(shadow_key(sk, stars, labels, edges))
    if ovf:
        res = 'fail' if len(shadows) >= 2 else 'ovf'
    else:
        res = 'pass' if len(shadows) == 1 else 'fail'
    return (res, {'classes': len(diags), 'shadows': len(shadows), 'ovf': ovf}) if detail else res


def shadow_key(sk, stars, labels, edges):
    """canonical form of a diagram with each alternative replaced by its split and its rays by
    their bundles (site, sign)."""
    def lab(g):
        return ('split', sk.member[g]) if g in sk.member else ('star', g)

    def port(g, j):
        if g in sk.member:
            r = stars[g][j]
            return ('b', r[1], r[0])
        return ('r', j)
    n = len(labels)
    best = None
    for r0 in range(n):
        num_ = {r0: 0}
        order = [r0]
        q = [r0]
        while q:
            u = q.pop(0)
            js = sorted(range(len(stars[labels[u]])), key=lambda j: repr(port(labels[u], j)))
            for j in js:
                e = edges.get((u, j))
                if e is not None and e[0] not in num_:
                    num_[e[0]] = len(order)
                    order.append(e[0])
                    q.append(e[0])
        key = []
        for u in order:
            g = labels[u]
            js = sorted(range(len(stars[g])), key=lambda j: repr(port(g, j)))
            cells = []
            for j in js:
                if (u, j) in edges:
                    w, k = edges[(u, j)]
                    cells.append((repr(port(g, j)), num_[w], repr(port(labels[w], k))))
                else:
                    cells.append((repr(port(g, j)), -1, ''))
            key.append((lab(g), tuple(cells)))
        key = tuple(key)
        if best is None or repr(key) < repr(best):
            best = key
    return repr(best)

# ------------------------------------------------------------------ execution (duality D) ----


def _dual_D(r1, r2):
    return r1[1] == r2[1] and r1[0] == -r2[0] and unify([(rename(r1[2], 'L'), rename(r2[2], 'R'))]) is not None


def execute(stars, VB=10):
    """ES2022 execution: actualisations of the correct saturated diagrams (up to iso) under the
    duality D.  Returns (list of stars, overflow)."""
    diags, ovf = enumerate_diagrams(stars, _dual_D, VB=VB, correct_only=True)
    out = []
    for labels, edges, sub in diags:
        st = []
        for u, g in enumerate(labels):
            for j, r in enumerate(stars[g]):
                if (u, j) not in edges:
                    st.append((r[0], r[1], resolve(rename(r[2], (u,)), sub)))
        out.append(tuple(st))
    return out, ovf


def wired_cut(f_stars, g_stars, B, VB=10):
    """g o f as R00's wired cut: f at {i, o}, g at {i, o}; f's o -> c, g's i -> d, g's o -> o2,
    K = [+c(z), -d(z)].  Returns (composite stars at {i, o}, frozen count, overflow)."""
    def rs(st, m):
        return tuple((r[0], m.get(r[1], r[1]), r[2]) for r in st)
    F = [rs(st, {'o': 'c'}) for st in f_stars]
    G = [rs(st, {'i': 'd', 'o': 'o2'}) for st in g_stars]
    z = V('zcut', B)
    Kst = ((+1, 'c', z), (-1, 'd', z))
    res, ovf = execute(F + [Kst] + G, VB=VB)
    out, frozen = [], 0
    for st in res:
        st2 = []
        for r in st:
            if r[1] in ('c', 'd'):
                frozen += 1
            elif r[1] == 'o2':
                st2.append((r[0], 'o', r[2]))
            else:
                st2.append(r)
        out.append(tuple(st2))
    return out, frozen, ovf


def as_presentation(X, i='i', o='o'):
    out = []
    for st in X:
        gs = [r[2] for r in st if r[0] == +1 and r[1] == i]
        os_ = [r[2] for r in st if r[0] == -1 and r[1] == o]
        if len(gs) != 1 or len(os_) != 1 or len(st) != 2:
            return None
        out.append((gs[0], os_[0]))
    return out


def canon_pres(f):
    return canon_const(arrow(f))

# ------------------------------------------------------------------ semantic helpers ---------


def fun_table(f, s, d):
    return {c: fun(f, c) for c in values(s, d)}


def same_function_window(f, g, s, d):
    return all(fun(f, c) == fun(g, c) for c in values(s, d))


def nat_of(t):
    k = 0
    while t[0] == 'C' and t[1] == 's':
        k, t = k + 1, t[2][0]
    return k if t == ZERO else None
