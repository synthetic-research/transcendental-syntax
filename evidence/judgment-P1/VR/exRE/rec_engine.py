"""RE's engine for recursive constellations (P4, gates E1-E5).  Standard library only.
Written from the definitions (ES2022 / thesis 49.16-49.27, H 1.2 with VH's repairs, TFa's
baseline R_c+, IK's (S-N1)); it does not import any other agent's code.

Representation (deliberately the same encoding as VIK's vikx, so that stars can be passed to the
second executor unchanged):
  sorts : '1', 'N', ('+', A, B), ('*', A, B)
  terms : ('V', name, sort) | ('C', head, args)    heads '*', 'inl', 'inr', 'pair', '0', 's'
  ray   : (sign, site, term)      star : tuple of rays     constellation : list of stars
  TY    : dict site -> sort (every site is case-typed)

Recursive constellations (shape B_rec, section E1 of the report): every star is (head, tail) with
the head a + ray at the input site or an internal site, the tail a - ray at an internal site or
the output site.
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


def nat_of(t):
    k = 0
    while t[0] == 'C' and t[1] == 's':
        k, t = k + 1, t[2][0]
    return k if t == ZERO else None


def tstr(t):
    if t[0] == 'V':
        n = t[1]
        while isinstance(n, tuple):
            n = n[-1]
        return str(n)
    if t[1] in ('s', '0'):
        k, u = 0, t
        while u[0] == 'C' and u[1] == 's':
            k, u = k + 1, u[2][0]
        if u == ZERO:
            return str(k)
        return '%s+%d' % (tstr(u), k) if k else tstr(u)
    if t == STAR:
        return '*'
    if t == A_:
        return 'a'
    if t == B_:
        return 'b'
    return '%s(%s)' % (t[1], ','.join(tstr(a) for a in t[2]))


def rstr(r):
    return '%s%s(%s)' % ('+' if r[0] > 0 else '-', r[1], tstr(r[2]))


def cstr(X):
    return ' + '.join('[' + ', '.join(rstr(r) for r in st) + ']' for st in X)

# ------------------------------------------------------------------ typing ------------------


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


def var_occ(t, acc=None, pos=()):
    """list of (name, sort, position)"""
    acc = [] if acc is None else acc
    if t[0] == 'V':
        acc.append((t[1], t[2], pos))
    else:
        for j, a in enumerate(t[2]):
            var_occ(a, acc, pos + (j,))
    return acc


def tvars(t):
    return {n for n, _, _ in var_occ(t)}


def is_closed(t):
    return not var_occ(t)


def size(t):
    if t[0] == 'V':
        return 1
    return 1 + sum(size(a) for a in t[2])

# ------------------------------------------------------------------ unification (own) ---------


def rename(t, tag):
    if t[0] == 'V':
        return ('V', (tag, t[1]), t[2])
    return ('C', t[1], tuple(rename(a, tag) for a in t[2]))


def _walk(t, sub):
    while t[0] == 'V' and t[1] in sub:
        t = sub[t[1]]
    return t


def _occurs(n, t, sub):
    t = _walk(t, sub)
    if t[0] == 'V':
        return t[1] == n
    return any(_occurs(n, a, sub) for a in t[2])


def unify(eqs, sub=None):
    """Robinson unification with occurs check on a list of equations; triangular substitution."""
    sub = dict(sub) if sub else {}
    todo = list(eqs)
    while todo:
        a, b = todo.pop()
        a, b = _walk(a, sub), _walk(b, sub)
        if a[0] == 'V' and b[0] == 'V' and a[1] == b[1]:
            continue
        if a[0] == 'V':
            if _occurs(a[1], b, sub):
                return None
            sub[a[1]] = b
        elif b[0] == 'V':
            if _occurs(b[1], a, sub):
                return None
            sub[b[1]] = a
        elif a[1] != b[1] or len(a[2]) != len(b[2]):
            return None
        else:
            todo.extend(zip(a[2], b[2]))
    return sub


def resolve(t, sub):
    t = _walk(t, sub)
    if t[0] == 'V':
        return t
    return ('C', t[1], tuple(resolve(a, sub) for a in t[2]))


def unifiable(a, b):
    return unify([(rename(a, 'L'), rename(b, 'R'))]) is not None


def match(p, c, m=None):
    """first-order matching of pattern p (variables allowed, possibly non-linear) against closed c"""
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


def subst(t, m):
    if t[0] == 'V':
        return m.get(t[1], t)
    return ('C', t[1], tuple(subst(a, m) for a in t[2]))

# ------------------------------------------------------------------ closed values -------------


def values(s, d):
    if s == NAT:
        return [num(n) for n in range(d + 1)]
    if s == ONE:
        return [STAR]
    if s[0] == '+':
        return [INL(x) for x in values(s[1], d)] + [INR(y) for y in values(s[2], d)]
    return [PAIR(x, y) for x in values(s[1], d) for y in values(s[2], d)]


def finite_sort(s):
    if s == NAT:
        return False
    if s == ONE:
        return True
    return finite_sort(s[1]) and finite_sort(s[2])

# ------------------------------------------------------------------ exhaustiveness (Maranget) --


def _ctors(s):
    if s == NAT:
        return [('0', []), ('s', [NAT])]
    if s == ONE:
        return [('*', [])]
    if s[0] == '+':
        return [('inl', [s[1]]), ('inr', [s[2]])]
    return [('pair', [s[1], s[2]])]


def _useful(P, q, sorts):
    """Maranget's usefulness for LINEAR patterns: is the vector q useful w.r.t. the rows of P?
    Variables are wildcards.  Exhaustive  <=>  not useful(P, (_,...))."""
    if not sorts:
        return not P
    s0 = sorts[0]
    head = q[0]
    if head[0] == 'C':
        c = head[1]
        arity = len(head[2])
        sub_sorts = dict(_ctors(s0))[c]
        P2 = []
        for row in P:
            r0 = row[0]
            if r0[0] == 'V':
                P2.append([('V', ('_w', k), ss) for k, ss in enumerate(sub_sorts)] + row[1:])
            elif r0[1] == c:
                P2.append(list(r0[2]) + row[1:])
        return _useful(P2, list(head[2]) + q[1:], sub_sorts + sorts[1:])
    # q0 is a wildcard
    used = {row[0][1] for row in P if row[0][0] == 'C'}
    ctors = _ctors(s0)
    if all(c in used for c, _ in ctors):
        for c, sub_sorts in ctors:
            q2 = [('V', ('_w', k), ss) for k, ss in enumerate(sub_sorts)] + q[1:]
            P2 = []
            for row in P:
                r0 = row[0]
                if r0[0] == 'V':
                    P2.append([('V', ('_w', k), ss) for k, ss in enumerate(sub_sorts)] + row[1:])
                elif r0[1] == c:
                    P2.append(list(r0[2]) + row[1:])
            if _useful(P2, q2, sub_sorts + sorts[1:]):
                return True
        return False
    D = [row[1:] for row in P if row[0][0] == 'V']
    return _useful(D, q[1:], sorts[1:])


def linear(t):
    names = [n for n, _, _ in var_occ(t)]
    return len(names) == len(set(names))


def exhaustive(guards, s):
    """exact exhaustiveness of a family of linear patterns over V_s."""
    assert all(linear(g) for g in guards), 'non-linear guard: use the bounded check'
    return not _useful([[g] for g in guards], [('V', 'q', s)], [s])


def exhaustive_bounded(guards, s, d):
    return all(any(match(g, c) is not None for g in guards) for c in values(s, d))

# ------------------------------------------------------------------ B_rec shape -----------------


def head(st):
    return st[0]


def tail(st):
    return st[1]


def shape_check(Phi, TY, i='i', o='o'):
    """(S1)-(S7) of the report.  Returns list of violations (empty = in B_rec), and separately the
    determinacy (S3) and disjointness (S4) properties, which are properties, not universe clauses."""
    bad = []
    K = sorted({r[1] for st in Phi for r in st} - {i, o})
    for st in Phi:
        if len(st) != 2 or st[0][0] != +1 or st[1][0] != -1:
            bad.append('S2 shape: %s' % cstr([st]))
            continue
        h, t = st
        if h[1] not in [i] + K:
            bad.append('S2 head site')
        if t[1] not in K + [o]:
            bad.append('S2 tail site')
        sorts = {}
        for r in st:
            if r[1] not in TY or not wellsorted(r[2], TY[r[1]]):
                bad.append('S1 untyped: %s' % rstr(r))
            for n, s, _ in var_occ(r[2]):
                if sorts.setdefault(n, s) != s:
                    bad.append('S1 two-sort name')
    for k in K:
        if not any(st[0][1] == k for st in Phi):
            bad.append('S7 no head at internal site %s' % k)
        if not any(st[1][1] == k for st in Phi):
            bad.append('S6 no caller of internal site %s' % k)
    return bad


def determinate(Phi):
    return all(tvars(st[1][2]) <= tvars(st[0][2]) for st in Phi)


def disjoint(Phi):
    out = True
    for a, b in itertools.combinations(Phi, 2):
        if a[0][1] == b[0][1] and unifiable(a[0][2], b[0][2]):
            out = False
    return out


def exhaustive_sites(Phi, TY, i='i'):
    sites = sorted({st[0][1] for st in Phi})
    res = {}
    for x in sites:
        gs = [st[0][2] for st in Phi if st[0][1] == x]
        if all(linear(g) for g in gs):
            res[x] = exhaustive(gs, TY[x])
        else:
            res[x] = ('bounded', exhaustive_bounded(gs, TY[x], 8))
    return res

# ------------------------------------------------------------------ size-change termination -----


def _sc_graph(caller, callee):
    """Size-change graph of the arc caller -> callee (caller's tail meets callee's head at an
    internal site).  Arcs (x, y, strict): for every closed instance in which the link is correct,
    |value of callee variable y| <= (strict: <) |value of caller variable x|."""
    t = caller[1][2]
    pi2 = callee[0][2]
    arcs = {}
    for yname, ysort, ypos in var_occ(pi2):
        u = t
        k = 0
        ok = True
        while True:
            if u[0] == 'V':
                strict = k < len(ypos)
                key = (u[1], yname)
                arcs[key] = arcs.get(key, False) or strict
                break
            if k == len(ypos):
                break            # y is bound to an instance of a constructor term of t: no arc
            # u is a constructor term; the callee pattern has a constructor at this position too
            # (otherwise y would not be below it); descend.
            u = u[2][ypos[k]] if ypos[k] < len(u[2]) else None
            k += 1
            if u is None:
                ok = False
                break
        if not ok:
            continue
    return frozenset((x, y, s) for (x, y), s in arcs.items())


def _compose(G, H):
    best = {}
    for (x, y, s1) in G:
        for (y2, z, s2) in H:
            if y == y2:
                best[(x, z)] = best.get((x, z), False) or s1 or s2
    return frozenset((x, z, s) for (x, z), s in best.items())


def call_arcs(Phi, i='i', o='o'):
    arcs = []
    for a, sa in enumerate(Phi):
        k = sa[1][1]
        if k == o:
            continue
        for b, sb in enumerate(Phi):
            if sb[0][1] != k:
                continue
            if unifiable(sa[1][2], sb[0][2]):
                arcs.append((a, b, _sc_graph(sa, sb)))
    return arcs


def sct(Phi, i='i', o='o', limit=200000):
    """Lee-Jones-Ben-Amram size-change termination on the call graph.  Returns (ok, witness):
    ok iff every idempotent self-composition in the closure has a strict self-arc."""
    arcs = call_arcs(Phi, i, o)
    closure = set(arcs)
    frontier = list(arcs)
    by_src = {}
    for (a, b, G) in arcs:
        by_src.setdefault(a, []).append((b, G))
    while frontier:
        new = []
        for (a, b, G) in frontier:
            for (c, H) in by_src.get(b, []):
                item = (a, c, _compose(G, H))
                if item not in closure:
                    closure.add(item)
                    new.append(item)
                    if len(closure) > limit:
                        return None, 'closure limit'
        frontier = new
    for (a, b, G) in closure:
        if a == b and _compose(G, G) == G:
            if not any(x == y and s for (x, y, s) in G):
                return False, (a, sorted(G))
    return True, len(closure)

# ------------------------------------------------------------------ runs (execution vs closed) --


def run(Phi, c, i='i', o='o', max_steps=100000):
    """The run from the closed input c.  Returns (status, output, trace) with status in
    'halt' | 'stuck' | 'branch' | 'bound'.  trace = list of (star index, site, payload)."""
    site, val = i, c
    trace = []
    for _ in range(max_steps):
        ms = []
        for a, st in enumerate(Phi):
            if st[0][1] == site:
                m = match(st[0][2], val)
                if m is not None:
                    ms.append((a, m))
        if not ms:
            return 'stuck', None, trace
        if len(ms) > 1:
            return 'branch', None, trace
        a, m = ms[0]
        trace.append((a, site, val))
        t = Phi[a][1]
        nv = subst(t[2], m)
        if t[1] == o:
            return 'halt', nv, trace
        site, val = t[1], nv
    return 'bound', None, trace


def fbar(Phi, c, i='i', o='o'):
    st, out, _ = run(Phi, c, i, o)
    return out if st == 'halt' else None

# ------------------------------------------------------------------ composition -----------------


def relabel_sites(Phi, mp):
    return [tuple((r[0], mp.get(r[1], r[1]), r[2]) for r in st) for st in Phi]


def internal_sites(Phi, i='i', o='o'):
    return sorted({r[1] for st in Phi for r in st} - {i, o})


def cut_union(f, g, TYf, TYg, B, tag=('f', 'g')):
    """g o f as a recursive constellation that keeps the cut: f's o -> c, g's i -> d, the wiring
    K = [+c(z), -d(z)], internal sites of f and g renamed apart.  Returns (Phi, TY)."""
    Kf, Kg = internal_sites(f), internal_sites(g)
    mf = {k: '%s.%s' % (tag[0], k) for k in Kf}
    mf['o'] = 'c'
    mg = {k: '%s.%s' % (tag[1], k) for k in Kg}
    mg['i'] = 'd'
    F = relabel_sites(f, mf)
    G = relabel_sites(g, mg)
    z = V('zcut', B)
    Kst = ((+1, 'c', z), (-1, 'd', z))
    TY = {}
    for k, s in TYf.items():
        TY[mf.get(k, k)] = s
    for k, s in TYg.items():
        TY[mg.get(k, k)] = s
    TY['c'] = B
    TY['d'] = B
    return F + [Kst] + G, TY


def partial_exec(f, g, TYf, TYg, tag=('f', 'g')):
    """g o f with the wiring eliminated: every star of f with its tail at o is composed with g's
    input alternatives by branchwise substitution; internal sites of both are kept (renamed)."""
    Kf, Kg = internal_sites(f), internal_sites(g)
    mf = {k: '%s.%s' % (tag[0], k) for k in Kf}
    mg = {k: '%s.%s' % (tag[1], k) for k in Kg}
    F = relabel_sites(f, mf)
    G = relabel_sites(g, mg)
    out = []
    for a, st in enumerate(F):
        if st[1][1] != 'o':
            out.append(st)
            continue
        hd, tl = rename(st[0][2], ('f', a)), rename(st[1][2], ('f', a))
        for b, gs in enumerate(G):
            if gs[0][1] != 'i':
                continue
            gh, gt = rename(gs[0][2], ('g', b)), rename(gs[1][2], ('g', b))
            th = unify([(tl, gh)])
            if th is None:
                continue
            out.append(((+1, st[0][1], resolve(hd, th)), (-1, gs[1][1], resolve(gt, th))))
    out += [gs for gs in G if gs[0][1] != 'i']
    TY = {}
    for k, s in TYf.items():
        if k != 'o':
            TY[mf.get(k, k)] = s
    for k, s in TYg.items():
        if k != 'i':
            TY[mg.get(k, k)] = s
    return canon_names(out), TY


def canon_names(Phi):
    """rename variables star by star to short names (presentation only)."""
    out = []
    for st in Phi:
        names = {}
        def ren(t):
            if t[0] == 'V':
                if t[1] not in names:
                    names[t[1]] = 'x%d' % len(names)
                return ('V', names[t[1]], t[2])
            return ('C', t[1], tuple(ren(a) for a in t[2]))
        out.append(tuple((r[0], r[1], ren(r[2])) for r in st))
    return out


def frame_extend(Phi, TY, frame_sort, retsite, fname='yfr'):
    """step (x) id_frame: every site k of Phi gets type C_k x F; star [+h(p), -t(q)] becomes
    [+h(pair(p, y)), -t(pair(q, y))]; tails at o are redirected to retsite with pair(y, q)
    (the loop's counter first).  Used for folds of recursive steps."""
    out = []
    TY2 = {}
    for a, st in enumerate(Phi):
        y = V('%s%d' % (fname, a), frame_sort)
        (hs, hsite, hp), (ts, tsite, tp) = st
        nh = (+1, 'st.' + hsite, PAIR(hp, y))
        if tsite == 'o':
            nt = (-1, retsite, PAIR(y, tp))
        else:
            nt = (-1, 'st.' + tsite, PAIR(tp, y))
        out.append((nh, nt))
    for k, s in TY.items():
        if k != 'o':
            TY2['st.' + k] = Prod(s, frame_sort)
    return out, TY2

# ------------------------------------------------------------------ folds -----------------------


def fold(C, c0, step, pres_step=None, name='k'):
    """Fold of the PM algebra (C, [c0, step]) as a recursive constellation N -> C (encoding F2):
       [+i(y), -k(pair(y, c0))],  [+k(pair(0, x)), -o(x)],
       [+k(pair(s y, pi_j)), -k(pair(y, t_j))]  for each branch pi_j -> t_j of step.
    step: list of (pattern, output) over C (a PM presentation)."""
    k = name
    TY = {'i': NAT, 'o': C, k: Prod(NAT, C)}
    y = V('y', NAT)
    x = V('x', C)
    Phi = [((+1, 'i', y), (-1, k, PAIR(y, c0))),
           ((+1, k, PAIR(ZERO, x)), (-1, 'o', x))]
    for j, (p, t) in enumerate(step):
        yj = V('y%d' % j, NAT)
        Phi.append(((+1, k, PAIR(S(yj), p)), (-1, k, PAIR(yj, t))))
    return Phi, TY


def fold_rec(C, c0, step_Phi, step_TY, name='k'):
    """Fold of an algebra whose step is itself a recursive constellation C -> C (frame extension):
       [+i(y), -k(pair(y, c0))], [+k(pair(0, x)), -o(x)], [+k(pair(s y, x)), -st.i(pair(x, y))],
       and step (x) id_N with its exits returning to k with pair(y, new acc)."""
    k = name
    y = V('y', NAT)
    x = V('x', C)
    Phi = [((+1, 'i', y), (-1, k, PAIR(y, c0))),
           ((+1, k, PAIR(ZERO, x)), (-1, 'o', x)),
           ((+1, k, PAIR(S(V('y1', NAT)), V('x1', C))), (-1, 'st.i', PAIR(V('x1', C), V('y1', NAT))))]
    ext, TY2 = frame_extend(step_Phi, step_TY, NAT, k)
    TY = {'i': NAT, 'o': C, k: Prod(NAT, C)}
    TY.update(TY2)
    return Phi + ext, TY


def pm_arrow(pres, i='i', o='o'):
    return [((+1, i, g), (-1, o, t)) for g, t in pres]

# ------------------------------------------------------------------ diagrams (own enumerator) --


def typed_dual(r1, r2):
    return r1[1] == r2[1] and r1[0] == -r2[0]


def enum_diagrams(stars, anchors, VB, has_dual=None):
    """Correct saturated diagrams over `stars` under typed duality that contain at least one anchor
    star, up to isomorphism, searched with at most VB vertices; partial diagrams are pruned as
    soon as they are unsolvable (unsolvability is monotone under extension).  Returns (number of
    solvable partial diagrams visited, list of correct saturated diagrams as (labels, edges, sub),
    overflow flag).  overflow = some SOLVABLE partial diagram needed a vertex beyond VB; without
    overflow the list is complete.  has_dual(g, j): whether ray j of star g has a dual in the
    whole union (saturation is relative to the whole union)."""
    nst = len(stars)
    duals = {}
    for g in range(nst):
        for j in range(len(stars[g])):
            duals[(g, j)] = [(h, k) for h in range(nst) for k in range(len(stars[h]))
                             if (g, j) != (h, k) and typed_dual(stars[g][j], stars[h][k])]
    if has_dual is None:
        def has_dual(g, j):
            return bool(duals[(g, j)])
    seen = set()
    sat = {}
    overflow = [False]
    count = [0]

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
            if len(order) != n:
                return None
            key = tuple((labels[u], tuple((num_[edges[(u, j)][0]], edges[(u, j)][1]) if (u, j) in edges
                                          else (-1, -1) for j in range(len(stars[labels[u]])))) for u in order)
            if best is None or key < best:
                best = key
        return best

    def rec(labels, edges, sub):
        key = canon(labels, edges)
        if key in seen:
            return
        seen.add(key)
        count[0] += 1
        opens = [(u, j) for u in range(len(labels)) for j in range(len(stars[labels[u]]))
                 if (u, j) not in edges and duals[(labels[u], j)]]
        if not opens:
            # saturated relative to the union?
            if all(not has_dual(labels[u], j) for u in range(len(labels))
                   for j in range(len(stars[labels[u]])) if (u, j) not in edges):
                sat[key] = (list(labels), dict(edges), sub)
            return
        # extend the FIRST open ray only.  Complete for saturated diagrams: if P is a connected
        # sub-diagram of a saturated D and P != D, some ray of P is unlinked in P, linked in D,
        # hence has a dual, hence is open; extending it along D keeps P inside D.
        for (u, j) in opens[:1]:
            pu = rename(stars[labels[u]][j][2], (u,))
            for (h, k) in duals[(labels[u], j)]:
                for w in range(len(labels)):
                    if labels[w] == h and (w, k) not in edges and (w, k) != (u, j):
                        s2 = unify([(pu, rename(stars[h][k][2], (w,)))], sub)
                        if s2 is None:
                            continue
                        e2 = dict(edges)
                        e2[(u, j)] = (w, k)
                        e2[(w, k)] = (u, j)
                        rec(labels, e2, s2)
                w = len(labels)
                s2 = unify([(pu, rename(stars[h][k][2], (w,)))], sub)
                if s2 is None:
                    continue
                if len(labels) >= VB:
                    overflow[0] = True
                    continue
                e2 = dict(edges)
                e2[(u, j)] = (w, k)
                e2[(w, k)] = (u, j)
                rec(labels + [h], e2, s2)

    for g in anchors:
        rec([g], {}, {})
    return count[0], list(sat.values()), overflow[0]

# ------------------------------------------------------------------ shadows -----------------------


def side_splits(stars, side):
    """per-side splits (R_c+): stars of one side holding a + ray at a site, when >= 2."""
    member = {}
    sites = sorted({r[1] for st in stars for r in st})
    for sd in sorted(set(side)):
        for site in sites:
            hs = [g for g, st in enumerate(stars) if side[g] == sd and any(r[0] == +1 and r[1] == site for r in st)]
            if len(hs) >= 2:
                for g in hs:
                    member.setdefault(g, (sd, site))
    return member


def shadow_key(stars, side, labels, edges, mode, rec_blocks=(), boundary=None):
    """mode 'i': every alternative replaced by its split (trace shadows, literal P_sh);
    mode 'ii': every maximal connected segment of a recursive block that MEETS THE BLOCK'S
    BOUNDARY (has a ray, linked or free, at a boundary site of the block; default {i, o}) is
    replaced by one vertex labelled by the block, with ports (site, sign); segments that do not
    meet the boundary (closed member cycles) keep their trace shadows, so that their covers stay
    distinct (P1); other alternatives are replaced by their splits."""
    member = side_splits(stars, side)
    n = len(labels)
    if mode == 'ii':
        if boundary is None:
            boundary = {b: {'i', 'o'} for b in rec_blocks}
        blk = {}
        for u in range(n):
            if side[labels[u]] in rec_blocks:
                blk[u] = side[labels[u]]
        # keep only segments that meet their block's boundary
        segs = []
        seen_u = set()
        for u0 in list(blk):
            if u0 in seen_u:
                continue
            comp_u = [u0]
            seen_u.add(u0)
            stack = [u0]
            while stack:
                a = stack.pop()
                for j in range(len(stars[labels[a]])):
                    e = edges.get((a, j))
                    if e and e[0] in blk and blk[e[0]] == blk[u0] and e[0] not in seen_u:
                        seen_u.add(e[0])
                        comp_u.append(e[0])
                        stack.append(e[0])
            meets = any(r[1] in boundary[blk[u0]] for a in comp_u for r in stars[labels[a]])
            if not meets:
                for a in comp_u:
                    del blk[a]
        # segments: connected components among block vertices of the same block
        comp = {}
        cid = 0
        for u in blk:
            if u in comp:
                continue
            stack = [u]
            comp[u] = cid
            while stack:
                a = stack.pop()
                for j in range(len(stars[labels[a]])):
                    e = edges.get((a, j))
                    if e and e[0] in blk and blk[e[0]] == blk[u] and e[0] not in comp:
                        comp[e[0]] = cid
                        stack.append(e[0])
            cid += 1
        # build the quotient graph: vertices = segments + other vertices
        vid = {}
        vlab = []
        for u in range(n):
            if u in comp:
                key = ('seg', comp[u])
                if key not in vid:
                    vid[key] = len(vlab)
                    vlab.append(('block', blk[u]))
            else:
                vid[('v', u)] = len(vlab)
                g = labels[u]
                vlab.append(('split',) + member[g] if g in member else ('star', g))
        def vof(u):
            return vid[('seg', comp[u])] if u in comp else vid[('v', u)]
        ports = {v: [] for v in range(len(vlab))}
        for u in range(n):
            g = labels[u]
            for j, r in enumerate(stars[g]):
                e = edges.get((u, j))
                if e is not None and u in comp and e[0] in comp and comp[e[0]] == comp[u]:
                    continue        # internal link of a segment
                plab = (r[1], r[0]) if (u in comp or g in member) else ('r', j)
                if e is None:
                    ports[vof(u)].append((repr(plab), None, None))
                else:
                    w, k = e
                    rw = stars[labels[w]][k]
                    qlab = (rw[1], rw[0]) if (w in comp or labels[w] in member) else ('r', k)
                    ports[vof(u)].append((repr(plab), vof(w), repr(qlab)))
        return _canon_quot(vlab, ports)
    # mode 'i'
    vlab = []
    ports = {}
    for u in range(n):
        g = labels[u]
        vlab.append(('split',) + member[g] if g in member else ('star', g))
    for u in range(n):
        g = labels[u]
        ports[u] = []
        for j, r in enumerate(stars[g]):
            plab = (r[1], r[0]) if g in member else ('r', j)
            e = edges.get((u, j))
            if e is None:
                ports[u].append((repr(plab), None, None))
            else:
                w, k = e
                rw = stars[labels[w]][k]
                qlab = (rw[1], rw[0]) if labels[w] in member else ('r', k)
                ports[u].append((repr(plab), w, repr(qlab)))
    return _canon_quot(vlab, ports)


def _canon_quot(vlab, ports):
    n = len(vlab)
    best = None
    for r in range(n):
        num_ = {r: 0}
        order = [r]
        q = [r]
        while q:
            u = q.pop(0)
            for (pl, w, ql) in sorted(ports[u], key=lambda x: (x[0], x[2] or '', repr(vlab[x[1]]) if x[1] is not None else '')):
                if w is not None and w not in num_:
                    num_[w] = len(order)
                    order.append(w)
                    q.append(w)
        if len(order) != n:
            return None
        key = tuple((repr(vlab[u]), tuple(sorted((pl, num_[w] if w is not None else -1, ql or '') for (pl, w, ql) in ports[u])))
                    for u in order)
        if best is None or key < best:
            best = key
    return repr(best)
