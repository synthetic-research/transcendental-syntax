"""TFb: gvh.py = VH's executor vh.py (sha256 1ff310dea0aa, copied unchanged into ref/vh.py) with ONE
extension: generated finite types with NESTED SORTS (regime R_c+). Changes, all marked 'TFb':
  * types: ONE = ('1',), SUM(a, b) = ('+', a, b), PROD(a, b) = ('x', a, b); variables carry such a
    type as their sort; constructors STAR (nullary *), INL, INR (unary), PAIR (binary);
  * in_T: T_1 = {*} u Var_1, T_{a+b} = inl(T_a) u inr(T_b) u Var_{a+b}, T_{axb} = pair(T_a, T_b) u
    Var_{axb}, checked at every nested position (mode 'full'); necessity modes 'outer' (only the
    head constructor is checked, nested positions unconstrained) and 'nosort' (shape only);
  * gvals: the closed values of a generated type; sort printing (sstr) in tstr and _ct.
Everything else (duality D/Dc, splits per side, H3_c, diagram search, shadows by (site, sign,
rank) ports, the wired cut, ~E/~ps) is VH's code, unchanged. Evidence only.

VH's original docstring follows.

Verifier VH: an independent executor for H's regime R_c (B4), written from the definitions in
ES2022 Defs 2.11-2.27, thesis v2 49.10-49.42, and H's report section 1.2. Evidence only.

Design (deliberately different from H's rc.py):
  * variables carry their sort explicitly: ('v', name, sort), sort in {'B','E','N','U',None};
  * diagrams are enumerated breadth-first over ISOMORPHISM CLASSES of partial diagrams (dedup at
    every step), always extending the first open ray in canonical order;
  * canonical forms use a depth-first traversal from each root (H uses breadth-first);
  * the shadow uses port labels (site, sign, rank) instead of ray indices after a sort;
  * star canonical forms are invariant under ray permutation (all permutations within ties).
Regime switches (for the necessity checks): duality 'Dc' (typed) or 'D' (ES2022); typing
'full' | 'nosort' | 'none'; partner condition 'h3c' | 'r00' | 'none'; counting 'shadow' | 'exact'.
"""
import itertools

# ------------------------------------------------------------------ terms -------------------


def Var(n, s=None):
    return ('v', n, s)


def Fn(h, *a):
    return ('f', h, tuple(a))


def Cst(h):
    return ('f', h, ())


CASE = {'B': ['a', 'b'], 'E': ['x', 'y', 'z'], 'U': ['u']}


def hat(c):
    return ('f', c + '^', ())


ZERO = ('f', '0', ())


def suc(t):
    return ('f', 's', (t,))


def num(n, base=None):
    t = ZERO if base is None else base
    for _ in range(n):
        t = suc(t)
    return t


L = Cst('l')
Rr = Cst('r')


def dot(a, b):
    return ('f', '.', (a, b))


# ---- TFb: generated finite types and their constructors --------------------------------------
ONE = ('1',)


def SUM(a, b):
    return ('+', a, b)


def PROD(a, b):
    return ('x', a, b)


TWO = SUM(ONE, ONE)
STAR = ('f', '*', ())


def INL(t):
    return ('f', 'inl', (t,))


def INR(t):
    return ('f', 'inr', (t,))


def PAIR(s, t):
    return ('f', 'pair', (s, t))


A_ = INL(STAR)      # a := inl(*) in 2 = 1+1
B_ = INR(STAR)      # b := inr(*)


def is_gen(ty):
    return isinstance(ty, tuple) and ty and ty[0] in ('1', '+', 'x')


def sstr(s):
    if s is None:
        return ''
    if isinstance(s, str):
        return s
    if s == ONE:
        return '1'
    if s == TWO:
        return '2'
    op = '+' if s[0] == '+' else 'x'
    return '(%s%s%s)' % (sstr(s[1]), op, sstr(s[2]))


def gen_closed(ty):
    """TFb: all closed values of a generated type, in a fixed order."""
    if ty == ONE:
        return [STAR]
    if ty[0] == '+':
        return [INL(t) for t in gen_closed(ty[1])] + [INR(t) for t in gen_closed(ty[2])]
    return [PAIR(s, t) for s in gen_closed(ty[1]) for t in gen_closed(ty[2])]


def tstr(t):
    if t[0] == 'v':
        n = t[1]
        while isinstance(n, tuple):
            n = n[-1]
        return '%s%s' % (n, ':' + sstr(t[2]) if t[2] else '')
    if t == STAR:
        return '*'
    if t == A_:
        return 'a'
    if t == B_:
        return 'b'
    if not t[2]:
        return t[1]
    return '%s(%s)' % (t[1], ','.join(tstr(a) for a in t[2]))


def tvars(t, acc=None):
    acc = {} if acc is None else acc
    if t[0] == 'v':
        acc[t[1]] = t[2]
    else:
        for a in t[2]:
            tvars(a, acc)
    return acc


def tvar_occ(t, acc=None):
    """TFb: the list of (name, sort) over ALL variable occurrences of t."""
    acc = [] if acc is None else acc
    if t[0] == 'v':
        acc.append((t[1], t[2]))
    else:
        for a in t[2]:
            tvar_occ(a, acc)
    return acc


def scoped(t, k):
    if t[0] == 'v':
        return ('v', (k, t[1]), t[2])
    return ('f', t[1], tuple(scoped(a, k) for a in t[2]))


def substitute(t, m):
    """m maps variable NAMES to terms."""
    if t[0] == 'v':
        return m.get(t[1], t)
    return ('f', t[1], tuple(substitute(a, m) for a in t[2]))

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
    """Martelli-Montanari style, with occurs check; returns a triangular binding dict or None."""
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


def ground_of(t):
    return not tvars(t)

# ------------------------------------------------------------------ rays, stars -------------
# site ray: ('ray', sign, site, payload); plain ray: ('pad', payload)


def ray(sign, site, t):
    return ('ray', sign, site, t)


def pad(t):
    return ('pad', t)


def rstr(r):
    if r[0] == 'pad':
        return 'pad(%s)' % tstr(r[1])
    return '%s%s(%s)' % ('+' if r[1] > 0 else '-', r[2], tstr(r[3]))


def cstr(X):
    return ' + '.join('[' + ', '.join(rstr(r) for r in st) + ']' for st in X)


def payload(r):
    return r[3] if r[0] == 'ray' else r[1]

# ------------------------------------------------------------------ the typed universe ------


def in_T(t, ty, mode='full'):
    """t in T_ty. mode 'full': variables must be of sort ty; 'nosort': any variable.
    TFb: for generated ty, 'full' checks every nested position; 'outer' checks only the head
    constructor (nested positions unconstrained: any term, any variable)."""
    if is_gen(ty):
        if t[0] == 'v':
            return True if mode == 'nosort' else t[2] == ty
        sub = 'any' if mode == 'outer' else mode
        if ty == ONE:
            return t == STAR
        if ty[0] == '+':
            if t[1] in ('inl', 'inr') and len(t[2]) == 1:
                return sub == 'any' or in_T(t[2][0], ty[1] if t[1] == 'inl' else ty[2], sub)
            return False
        if t[1] == 'pair' and len(t[2]) == 2:
            return sub == 'any' or (in_T(t[2][0], ty[1], sub) and in_T(t[2][1], ty[2], sub))
        return False
    if t[0] == 'v':
        return True if mode == 'nosort' else t[2] == ty
    if ty in CASE:
        return t[2] == () and t[1] in [c + '^' for c in CASE[ty]]
    if ty == 'N':
        if t == ZERO:
            return True
        return t[1] == 's' and len(t[2]) == 1 and in_T(t[2][0], 'N', mode)
    raise ValueError(ty)


def typed(X, TY, mode='full', pads_are_r00=True):
    """X: list of stars. 'full': payloads at a tau-site in T_tau with tau-sorted variables, and no
    sorted variable at an R00 position (R00 variables only at R00 positions); plain rays count as
    R00 positions when pads_are_r00. 'nosort': only the T_tau shape. 'none': nothing."""
    if mode == 'none':
        return True
    # TFb: 'outer' and 'twosort' are 'full' with one ingredient changed: 'outer' leaves nested
    # positions unchecked; 'twosort' skips the rejection of one name carried with two sorts.
    strict = mode in ('full', 'outer', 'twosort')
    tmode = 'full' if mode == 'twosort' else mode
    for st in X:
        if mode in ('full', 'outer'):
            sorts = {}
            for r in st:
                for n, s in tvar_occ(payload(r)):      # TFb: every occurrence, not one per name
                    sorts.setdefault(n, set()).add(s)
            if any(len(s) > 1 for s in sorts.values()):
                return False        # one variable carried with two sorts
        for r in st:
            if r[0] == 'ray' and r[2] in TY:
                if not in_T(r[3], TY[r[2]], tmode):
                    return False
            elif strict:
                if r[0] == 'pad' and not pads_are_r00:
                    continue
                if any(s is not None for _, s in tvar_occ(payload(r))):   # TFb: all occurrences
                    return False
    return True

# ------------------------------------------------------------------ duality, partners -------


def dual(r1, r2, TY, duality):
    if r1[0] != 'ray' or r2[0] != 'ray':
        return False
    if r1[1] != -r2[1] or r1[2] != r2[2]:
        return False
    if duality == 'Dc' and r1[2] in TY:
        return True
    return unifiable(r1[3], r2[3])


def partners(X, TY, duality):
    refs = [(i, p) for i, st in enumerate(X) for p in range(len(st))]
    P = {ref: [] for ref in refs}
    for (i, p) in refs:
        for (j, q) in refs:
            if (i, p) != (j, q) and dual(X[i][p], X[j][q], TY, duality):
                P[(i, p)].append((j, q))
    return P

# ------------------------------------------------------------------ splits, skeleton, H3_c --


def splits(X, side, TY):
    """Per side: the stars of one side holding a + ray at a case-typed site d form that side's
    split at d when there are at least two. Returns (alt: star -> (side, d), shape_ok)."""
    hold = {}
    for i, st in enumerate(X):
        ds = sorted({r[2] for r in st if r[0] == 'ray' and r[1] == +1 and r[2] in TY})
        for d in ds:
            hold.setdefault((side[i], d), []).append(i)
    alt = {}
    ok = True
    for key, stars in hold.items():
        if len(stars) < 2:
            continue
        for i in stars:
            if i in alt:
                ok = False          # an alternative of two splits
            alt[i] = key
        d = key[1]
        guards = []
        for i in stars:
            gs = [r[3] for r in X[i] if r[0] == 'ray' and r[1] == +1 and r[2] == d]
            if len(gs) != 1:
                ok = False          # not one guard per alternative
            guards.append(gs[0])
        for g1, g2 in itertools.combinations(guards, 2):
            if unifiable(g1, g2):
                ok = False
        prof = {tuple(sorted((r[2], r[1]) for r in X[i] if r[0] == 'ray')) for i in stars}
        if len(prof) != 1:
            ok = False
    return alt, ok


def skel(alt, X, i, p):
    if i in alt:
        return ('B', alt[i], X[i][p][2], X[i][p][1])
    return ('R', i, p)


def h3c_ok(X, side, TY, P):
    alt, ok = splits(X, side, TY)
    if not ok:
        return False
    sk = {}
    for (i, p), ps in P.items():
        if len({j for (j, q) in ps}) != len(ps):
            return False            # a ray meets one star twice
        key = skel(alt, X, i, p)
        for (j, q) in ps:
            sk.setdefault(key, set()).add(skel(alt, X, j, q))
    return all(len(v) <= 1 for v in sk.values())


def amop_ok(P):
    return all(len(v) <= 1 for v in P.values())

# ------------------------------------------------------------------ diagrams ----------------


def canon(verts, links, vlabel, port):
    """Canonical form of a connected diagram: DFS from every root, rays visited in port order;
    least encoding. vlabel(star) and port(star, ray index) give comparable labels."""
    n = len(verts)
    best = None
    best_order = None
    for root in range(n):
        ids = {}
        order = []

        def visit(v):
            ids[v] = len(order)
            order.append(v)
            st = verts[v]
            for p in sorted(range(len(PORTS[st])), key=lambda p: PORTS[st][p]):
                if (v, p) in links:
                    w = links[(v, p)][0]
                    if w not in ids:
                        visit(w)
        PORTS = {}
        for st in set(verts):
            PORTS[st] = [port(st, p) for p in range(NRAYS[st])]
        visit(root)
        if len(order) != n:
            raise ValueError('disconnected')
        lab = tuple(vlabel(verts[v]) for v in order)
        ed = set()
        for (v, p), (w, q) in links.items():
            a = (ids[v], PORTS[verts[v]][p])
            c = (ids[w], PORTS[verts[w]][q])
            ed.add((a, c) if a <= c else (c, a))
        enc = (lab, tuple(sorted(ed)))
        if best is None or enc < best:
            best, best_order = enc, list(order)
    return best, best_order


NRAYS = {}


def equations(X, verts, links):
    eqs = []
    for (v, p), (w, q) in links.items():
        if (v, p) < (w, q):
            eqs.append((scoped(payload(X[verts[v]][p]), v), scoped(payload(X[verts[w]][q]), w)))
    return eqs


def diagrams(X, P, VB=10, prune=True):
    """All saturated diagrams up to equivalence (correct ones only when prune). Returns
    (list of (verts, links)), overflow). Overflow: a (solvable, when prune) partial diagram with
    an open ray that can only be served by a new vertex beyond the bound VB."""
    global NRAYS
    NRAYS = {i: len(st) for i, st in enumerate(X)}
    exact = (lambda i: i, lambda i, p: p)
    frontier = {}
    for i in range(len(X)):
        d = ((i,), {})
        frontier[canon(d[0], d[1], *exact)[0]] = d
    found = {}
    overflow = False
    seen = set(frontier)
    while frontier:
        nxt = {}
        for key, (verts, links) in frontier.items():
            if prune and mgu(equations(X, verts, links)) is None:
                continue
            opens = [(v, p) for v in range(len(verts)) for p in range(len(X[verts[v]]))
                     if (v, p) not in links and P[(verts[v], p)]]
            if not opens:
                found[key] = (verts, links)
                continue
            _, order = canon(verts, links, *exact)
            pos = {v: k for k, v in enumerate(order)}
            v, p = min(opens, key=lambda vp: (pos[vp[0]], vp[1]))
            i = verts[v]
            for (j, q) in P[(i, p)]:
                for w in range(len(verts)):
                    if verts[w] == j and (w, q) not in links and (w, q) != (v, p):
                        nl = dict(links)
                        nl[(v, p)] = (w, q)
                        nl[(w, q)] = (v, p)
                        k2 = canon(verts, nl, *exact)[0]
                        if k2 not in seen:
                            seen.add(k2)
                            nxt[k2] = (verts, nl)
                if len(verts) >= VB:
                    if not prune or mgu(equations(X, verts, links)) is not None:
                        overflow = True
                    continue
                nv = verts + (j,)
                w = len(verts)
                nl = dict(links)
                nl[(v, p)] = (w, q)
                nl[(w, q)] = (v, p)
                k2 = canon(nv, nl, *exact)[0]
                if k2 not in seen:
                    seen.add(k2)
                    nxt[k2] = (nv, nl)
        frontier = nxt
    out = list(found.values())
    if prune:
        out = [d for d in out if mgu(equations(X, *d)) is not None]
    return out, overflow


def actualise(X, verts, links):
    b = mgu(equations(X, verts, links))
    assert b is not None
    st = []
    for v, i in enumerate(verts):
        for p, r in enumerate(X[i]):
            if (v, p) in links:
                continue
            if r[0] == 'pad':
                st.append(('pad', resolve(scoped(r[1], v), b)))
            else:
                st.append(('ray', r[1], r[2], resolve(scoped(r[3], v), b)))
    return st

# ------------------------------------------------------------------ the poles ---------------


def ports_shadow(X):
    """port label (site, sign, rank) for each ray; pads get ('~', rank)."""
    out = {}
    for i, st in enumerate(X):
        cnt = {}
        lab = []
        for r in st:
            k = (r[2], r[1]) if r[0] == 'ray' else ('~', 0)
            lab.append(k + (cnt.get(k, 0),))
            cnt[k] = cnt.get(k, 0) + 1
        out[i] = lab
    return out


def verdict(M, T, TY, VB=10, duality='Dc', typing='full', partner='h3c', counting='shadow',
            pads_are_r00=True, detail=False):
    """Pass/fail of member M against test T (lists of stars) in a regime. Default: H's P_sh."""
    X = list(M) + list(T)
    side = [0] * len(M) + [1] * len(T)
    info = {}
    if not typed(X, TY, typing, pads_are_r00):
        info['why'] = 'untyped'
        return (False, info) if detail else False
    P = partners(X, TY, duality)
    if partner == 'h3c' and not h3c_ok(X, side, TY, P):
        info['why'] = 'H3c'
        return (False, info) if detail else False
    if partner == 'r00' and not amop_ok(P):
        info['why'] = 'H3'
        return (False, info) if detail else False
    ds, ov = diagrams(X, P, VB)
    if counting == 'shadow':
        alt, _ = splits(X, side, TY)
        pt = ports_shadow(X)
        global NRAYS
        NRAYS = {i: len(st) for i, st in enumerate(X)}
        keys = {canon(v, l, lambda i: ('S',) + alt[i] if i in alt else ('X', i),
                      lambda i, p: pt[i][p])[0] for (v, l) in ds}
    else:
        keys = {canon(v, l, lambda i: i, lambda i, p: p)[0] for (v, l) in ds}
    info.update(n_diagrams=len(ds), n_classes=len(keys), overflow=ov)
    res = (not ov) and len(keys) == 1
    return (res, info) if detail else res


def r00(M, T, VB=10, detail=False):
    return verdict(M, T, {}, VB, duality='D', typing='none', partner='r00', counting='exact',
                   detail=detail)

# ------------------------------------------------------------------ the wired cut -----------


def relabel(X, mp):
    return [[('ray', r[1], mp.get(r[2], r[2]), r[3]) if r[0] == 'ray' else r for r in st] for st in X]


def wired_cut(f, g, pairs, VB=12, count_all=False, TY=None):
    """pairs: (site of f, site of g, f's sign there). Execution under ES2022's duality D (which is
    D_c on cut unions when the wiring's payloads are variables). The wiring variable gets the sort
    of the cut site (TY), so that the composite stays sorted. Returns (composite, #correct
    saturated, #all saturated or None, #frozen rays)."""
    TY = TY or {}
    K = []
    for a, b, s in pairs:
        z = Var('z_' + a, TY.get(a))
        K.append([ray(-s, a, z), ray(s, b, z)])
    X = [list(st) for st in f] + K + [list(st) for st in g]
    P = partners(X, {}, 'D')
    ds, ov = diagrams(X, P, VB, prune=True)
    assert not ov
    nall = None
    if count_all:
        da, ova = diagrams(X, P, VB, prune=False)
        assert not ova
        nall = len(da)
    cut = {a for a, _, _ in pairs} | {b for _, b, _ in pairs}
    out = []
    frozen = 0
    for v, l in ds:
        st = actualise(X, v, l)
        st2 = []
        for r in st:
            if r[0] == 'ray' and r[2] in cut:
                frozen += 1
                st2.append(('pad', r[3]))
            else:
                st2.append(r)
        out.append(st2)
    return fresh(out), len(ds), nall, frozen


def fresh(X):
    """Rename each star's variables apart, keeping sorts: x0, x1, ... per star."""
    out = []
    for st in X:
        m = {}
        for r in st:
            for n, s in tvars(payload(r)).items():
                if n not in m:
                    m[n] = ('v', 'w%d' % len(m), s)
        out.append([('ray', r[1], r[2], substitute(r[3], m)) if r[0] == 'ray'
                    else ('pad', substitute(r[1], m)) for r in st])
    return out

# ------------------------------------------------------------------ ~E, ~ps -----------------


def _ct(t, ren):
    if t[0] == 'v':
        if t[1] not in ren:
            ren[t[1]] = len(ren)
        return 'V%d%s' % (ren[t[1]], ':' + sstr(t[2]) if t[2] else '')   # TFb: sstr
    if not t[2]:
        return t[1]
    return '%s(%s)' % (t[1], ','.join(_ct(a, ren) for a in t[2]))


def canon_star(st, erase=True):
    rs = [r for r in st if not (erase and r[0] == 'pad')]
    groups = {}
    for r in rs:
        k = ('ray', r[2], r[1]) if r[0] == 'ray' else ('pad',)
        groups.setdefault(repr(k), []).append(r)
    gkeys = sorted(groups)
    best = None
    for perm in itertools.product(*[list(itertools.permutations(groups[k])) for k in gkeys]):
        seq = [r for grp in perm for r in grp]
        ren = {}
        enc = tuple((r[1], r[2], _ct(r[3], ren)) if r[0] == 'ray' else ('pad', _ct(r[1], ren))
                    for r in seq)
        if best is None or enc < best:
            best = enc
    return best


def canon_E(X):
    return tuple(sorted(canon_star(st) for st in X))


def canon_ps(X):
    return tuple(sorted(canon_star(st, erase=False) for st in X))

# ------------------------------------------------------------------ helpers -----------------


def refine(star, name, images):
    """Replace star by its instances under name -> each image."""
    return [[('ray', r[1], r[2], substitute(r[3], {name: im})) if r[0] == 'ray'
             else ('pad', substitute(r[1], {name: im})) for r in star] for im in images]


def gvals(ty, depth=4):
    if is_gen(ty):                  # TFb
        return gen_closed(ty)
    if ty in CASE:
        return [hat(c) for c in CASE[ty]]
    return [num(n) for n in range(depth + 1)]
