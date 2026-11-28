"""vts.py -- verifier VTs: an independent executor and model for the regime R_c+ (#58, C3).

Written from the definitions, not from any agent's code:
  * H's R_c (B4 agentH/final-report.md section 1.2): typed duality D_c, the typed universe with
    sorted variables, splits per side, H3_c on the skeleton (bundles (split, site, sign)), the
    pole P_sh (one class of correct saturated diagrams up to shadows, finitely many classes);
  * VH's repairs (verifyH/final-report.md section 2): shadows by bundles; a name used with two
    sorts is untyped (checked at EVERY occurrence);
  * the TF briefs: generated types tau ::= 1 | tau+tau | tau x tau with nested sorts, constructors
    *, inl, inr, pair; tests at the interface (sites of the location only), blank stars allowed.
  * execution: ES2022 Def 2.27 read as in H section 1.1: Ex = actualisations of the correct
    saturated diagrams; diagrams are connected, ray-injective, stars may repeat; saturation =
    no free ray with a dual.

Design differences from vh.py (VH), tfsorts.py (TFa), gvh.py (TFb), tsgen.py (TS):
  * terms: variables ('?', name, sort), constructor terms (ctor, arg, ...);
  * unification: recursive Robinson with occurs check, fully resolved at the end;
  * diagram canonical forms: BREADTH-first traversal from every root, with brute force over
    port-label ties (bundles of an alternative are labelled (site, sign) with NO rank);
  * the open ray to extend is the first in the representative's own numbering;
  * H3_c is checked from the definition: AtMostOnePartner on the skeleton, plus "a ray meets
    each alternative of a partner split at most once"; split shape: >= 2 stars of one side with a
    + ray at a typed site d; pairwise non-unifiable guards; one + ray at d per alternative; equal
    (site, sign) multisets; a star is an alternative of at most one split.
Overflow: a solvable partial diagram that must grow beyond VB vertices. Reported, never a pass.
"""
import itertools

# ============================================================== sorts and closed values =====
ONE = '1'


def SUM(a, b):
    return ('+', a, b)


def PRD(a, b):
    return ('x', a, b)


def sstr(s):
    if s == ONE:
        return '1'
    return '(%s%s%s)' % (sstr(s[1]), '+' if s[0] == '+' else 'x', sstr(s[2]))


STAR = ('*',)


def inl(t):
    return ('inl', t)


def inr(t):
    return ('inr', t)


def pair(a, b):
    return ('pair', a, b)


def closed(s):
    """Closed values of a generated type, canonical order (inl before inr; lexicographic)."""
    if s == ONE:
        return [STAR]
    if s[0] == '+':
        return [inl(v) for v in closed(s[1])] + [inr(v) for v in closed(s[2])]
    return [pair(a, b) for a in closed(s[1]) for b in closed(s[2])]


def card(s):
    if s == ONE:
        return 1
    if s[0] == '+':
        return card(s[1]) + card(s[2])
    return card(s[1]) * card(s[2])


B = SUM(ONE, ONE)
A_a = SUM(ONE, ONE)
A_b = ONE
E = SUM(A_a, A_b)
BB = PRD(B, B)
a = inl(STAR)
b = inr(STAR)

# ============================================================== terms =====================
_n = [0]


def var(sort, stem='v'):
    _n[0] += 1
    return ('?', '%s%d' % (stem, _n[0]), sort)


def isvar(t):
    return t[0] == '?'


def tvars(t, out=None):
    """Variables of t in order of first occurrence (left to right, preorder), as terms."""
    out = [] if out is None else out
    if isvar(t):
        if all(v[1] != t[1] for v in out):
            out.append(t)
    else:
        for x in t[1:]:
            tvars(x, out)
    return out


def occ(t, out=None):
    """All variable occurrences (name, sort)."""
    out = [] if out is None else out
    if isvar(t):
        out.append((t[1], t[2]))
    else:
        for x in t[1:]:
            occ(x, out)
    return out


def tstr(t):
    if isvar(t):
        n = t[1]
        while isinstance(n, tuple):
            n = n[-1]
        return '%s:%s' % (n, sstr(t[2]))
    if t == STAR:
        return '*'
    if t == a:
        return 'a'
    if t == b:
        return 'b'
    return '%s(%s)' % (t[0], ','.join(tstr(x) for x in t[1:]))


def tag(t, k):
    """Rename apart: every variable name n becomes (k, n)."""
    if isvar(t):
        return ('?', (k, t[1]), t[2])
    return (t[0],) + tuple(tag(x, k) for x in t[1:])


def subst(t, m):
    """m: name -> term (simultaneous)."""
    if isvar(t):
        return m.get(t[1], t)
    return (t[0],) + tuple(subst(x, m) for x in t[1:])


def is_ground(t):
    return not tvars(t)


def in_T(t, s):
    if isvar(t):
        return t[2] == s
    if s == ONE:
        return t == STAR
    if s[0] == '+':
        return len(t) == 2 and ((t[0] == 'inl' and in_T(t[1], s[1])) or
                                (t[0] == 'inr' and in_T(t[1], s[2])))
    return len(t) == 3 and t[0] == 'pair' and in_T(t[1], s[1]) and in_T(t[2], s[2])

# ============================================================== unification ===============


def _w(t, s):
    while isvar(t) and t[1] in s:
        t = s[t[1]]
    return t


def _occurs(n, t, s):
    t = _w(t, s)
    if isvar(t):
        return t[1] == n
    return any(_occurs(n, x, s) for x in t[1:])


def unify(eqs, s=None):
    """Robinson unification of a list of equations; returns a binding dict or None."""
    s = dict(s) if s else {}
    for (l, r) in eqs:
        s = _unify1(l, r, s)
        if s is None:
            return None
    return s


def _unify1(l, r, s):
    l, r = _w(l, s), _w(r, s)
    if isvar(l) and isvar(r) and l[1] == r[1]:
        return s
    if isvar(l):
        if _occurs(l[1], r, s):
            return None
        s[l[1]] = r
        return s
    if isvar(r):
        if _occurs(r[1], l, s):
            return None
        s[r[1]] = l
        return s
    if l[0] != r[0] or len(l) != len(r):
        return None
    for x, y in zip(l[1:], r[1:]):
        s = _unify1(x, y, s)
        if s is None:
            return None
    return s


def res(t, s):
    t = _w(t, s)
    if isvar(t):
        return t
    return (t[0],) + tuple(res(x, s) for x in t[1:])


def unifiable(t, u):
    return unify([(tag(t, 'L'), tag(u, 'R'))]) is not None


def match(pat, t):
    """Matching substitution (name -> subterm) with pat's variables only, or None."""
    m = {}

    def go(p, u):
        if isvar(p):
            if p[1] in m:
                return m[p[1]] == u
            m[p[1]] = u
            return True
        if isvar(u) or p[0] != u[0] or len(p) != len(u):
            return False
        return all(go(x, y) for x, y in zip(p[1:], u[1:]))
    return m if go(pat, t) else None

# ============================================================== rays, stars ===============
# ray: (sign, site, payload); star: tuple/list of rays; constellation: list of stars


def rstr(r):
    return '%s%s(%s)' % ('+' if r[0] > 0 else '-', r[1], tstr(r[2]))


def cstr(X):
    return ' + '.join('[' + ', '.join(rstr(r) for r in st) + ']' for st in X)


def star_typed(st, TY):
    sorts = {}
    for (sg, site, pl) in st:
        if site not in TY or not in_T(pl, TY[site]):
            return False
        for n, srt in occ(pl):
            sorts.setdefault(n, set()).add(srt)
    return all(len(v) == 1 for v in sorts.values())


def ren_star(st, k):
    return [(sg, site, tag(pl, k)) for (sg, site, pl) in st]

# ============================================================== duality, splits, H3_c =====


def dual(r1, r2, TY):
    if r1[0] != -r2[0] or r1[1] != r2[1]:
        return False
    if r1[1] in TY:                       # typed duality D_c at case-typed sites
        return True
    return unifiable(r1[2], r2[2])


def partner_map(X, TY):
    P = {}
    for i, st in enumerate(X):
        for p, r in enumerate(st):
            P[(i, p)] = [(j, q) for j, st2 in enumerate(X) for q, r2 in enumerate(st2)
                         if (i, p) != (j, q) and dual(r, r2, TY)]
    return P


def find_splits(X, side, TY):
    """Splits per side. Returns (alt: star -> split key, ok)."""
    holders = {}
    for i, st in enumerate(X):
        for d in sorted({r[1] for r in st if r[0] > 0 and r[1] in TY}):
            holders.setdefault((side[i], d), []).append(i)
    alt, ok = {}, True
    for key, idx in holders.items():
        if len(idx) < 2:
            continue
        d = key[1]
        guards = []
        for i in idx:
            if i in alt:
                ok = False
            alt[i] = key
            g = [r[2] for r in X[i] if r[0] > 0 and r[1] == d]
            if len(g) != 1:
                ok = False
            guards.append(g[0])
        for g1, g2 in itertools.combinations(guards, 2):
            if unifiable(g1, g2):
                ok = False
        profiles = {tuple(sorted((r[1], r[0]) for r in X[i])) for i in idx}
        if len(profiles) != 1:
            ok = False
    return alt, ok


def h3c(X, side, TY, P):
    alt, ok = find_splits(X, side, TY)
    if not ok:
        return False

    def sk(i, p):
        if i in alt:
            return ('bundle', alt[i], X[i][p][1], X[i][p][0])
        return ('ray', i, p)
    skp = {}
    for (i, p), ps in P.items():
        # a ray meets each star (in particular each alternative of a partner split) at most once
        stars = [j for (j, q) in ps]
        if len(stars) != len(set(stars)):
            return False
        skp.setdefault(sk(i, p), set()).update(sk(j, q) for (j, q) in ps)
    return all(len(v) <= 1 for v in skp.values())

# ============================================================== diagrams ==================


def _bfs_codes(verts, links, vlab, plab, root):
    """All BFS encodings from root, branching over port-label ties."""
    out = []

    def rec(order, ids, queue, edges):
        if not queue:
            if len(order) != len(verts):
                raise ValueError('disconnected diagram')
            lab = tuple(vlab(verts[v]) for v in order)
            out.append((lab, tuple(sorted(edges))))
            return
        v = queue[0]
        st = verts[v]
        ports = [p for p in range(NR[st])]
        groups = {}
        for p in ports:
            groups.setdefault(plab(st, p), []).append(p)
        keys = sorted(groups)
        perms = [list(itertools.permutations(groups[k])) for k in keys]
        for choice in itertools.product(*perms):
            seq = [p for grp in choice for p in grp]
            order2, ids2, queue2, edges2 = list(order), dict(ids), list(queue[1:]), set(edges)
            for p in seq:
                if (v, p) in links:
                    w, q = links[(v, p)]
                    if w not in ids2:
                        ids2[w] = len(order2)
                        order2.append(w)
                        queue2.append(w)
                    e1 = (ids2[v], plab(st, p))
                    e2 = (ids2[w], plab(verts[w], q))
                    edges2.add((e1, e2) if e1 <= e2 else (e2, e1))
            rec(order2, ids2, queue2, edges2)
    rec([root], {root: 0}, [root], set())
    return out


NR = {}


def canon_diag(verts, links, vlab, plab):
    best = None
    for root in range(len(verts)):
        for code in _bfs_codes(verts, links, vlab, plab, root):
            if best is None or code < best:
                best = code
    return best


def _eqs(X, verts, links):
    out = []
    for (v, p), (w, q) in links.items():
        if (v, p) < (w, q):
            out.append((tag(X[verts[v]][p][2], v), tag(X[verts[w]][q][2], w)))
    return out


def enumerate_diagrams(X, P, VB, prune=True):
    """Saturated diagrams up to isomorphism (correct ones only if prune). Returns (list, overflow)."""
    global NR
    NR = {i: len(st) for i, st in enumerate(X)}
    ex_v = lambda i: i                       # noqa: E731
    ex_p = lambda i, p: p                    # noqa: E731
    frontier = {}
    for i in range(len(X)):
        d = ((i,), {})
        frontier[canon_diag(d[0], d[1], ex_v, ex_p)] = d
    seen = set(frontier)
    found = {}
    overflow = False
    while frontier:
        nxt = {}
        for key, (verts, links) in frontier.items():
            solv = unify(_eqs(X, verts, links)) is not None
            if prune and not solv:
                continue
            opens = [(v, p) for v in range(len(verts)) for p in range(len(X[verts[v]]))
                     if (v, p) not in links and P[(verts[v], p)]]
            if not opens:
                found[key] = (verts, links)
                continue
            v, p = opens[0]
            for (j, q) in P[(verts[v], p)]:
                for w in range(len(verts)):
                    if verts[w] == j and (w, q) not in links and (w, q) != (v, p):
                        nl = dict(links)
                        nl[(v, p)] = (w, q)
                        nl[(w, q)] = (v, p)
                        k2 = canon_diag(verts, nl, ex_v, ex_p)
                        if k2 not in seen:
                            seen.add(k2)
                            nxt[k2] = (verts, nl)
                if len(verts) >= VB:
                    if solv:
                        overflow = True
                    continue
                nv = verts + (j,)
                w = len(verts)
                nl = dict(links)
                nl[(v, p)] = (w, q)
                nl[(w, q)] = (v, p)
                k2 = canon_diag(nv, nl, ex_v, ex_p)
                if k2 not in seen:
                    seen.add(k2)
                    nxt[k2] = (nv, nl)
        frontier = nxt
    out = list(found.values())
    if prune:
        out = [d for d in out if unify(_eqs(X, *d)) is not None]
    return out, overflow


def actualise(X, verts, links):
    s = unify(_eqs(X, verts, links))
    assert s is not None
    st = []
    for v, i in enumerate(verts):
        for p, r in enumerate(X[i]):
            if (v, p) not in links:
                st.append((r[0], r[1], res(tag(r[2], v), s)))
    return st

# ============================================================== the pole P_sh =============


def verdict(M, T, TY, VB=8):
    """P_sh: (pass, info). info: why / n_diagrams / n_classes / overflow."""
    X = [list(st) for st in M] + [list(st) for st in T]
    side = [0] * len(M) + [1] * len(T)
    if not all(star_typed(st, TY) for st in X):
        return False, dict(why='untyped', overflow=False)
    P = partner_map(X, TY)
    if not h3c(X, side, TY, P):
        return False, dict(why='H3c', overflow=False)
    ds, ov = enumerate_diagrams(X, P, VB)
    alt, _ = find_splits(X, side, TY)
    global NR
    NR = {i: len(st) for i, st in enumerate(X)}

    def vl(i):
        return ('S',) + alt[i] if i in alt else ('X', i)

    def pl(i, p):
        return ('b', X[i][p][1], X[i][p][0]) if i in alt else ('r', p)
    keys = {canon_diag(v, l, vl, pl) for (v, l) in ds}
    return (not ov) and len(keys) == 1, dict(why='', n_diagrams=len(ds), n_classes=len(keys),
                                              overflow=ov)

# ============================================================== arrows =====================
# A single-leaf arrow Theta -> Delta: (dom, cod, [(guard, output), ...]); stars [+i(g), -o(t)]


def arrow(dom, cod, alts):
    return (dom, cod, [(g, t) for g, t in alts])


def stars_of(A, i='i', o='o'):
    return [[(+1, i, g), (-1, o, t)] for g, t in A[2]]


def TYof(A):
    return {'i': A[0], 'o': A[1]}


def astr(A):
    return '%s -> %s : ' % (sstr(A[0]), sstr(A[1])) + ' + '.join(
        '[%s |-> %s]' % (tstr(g), tstr(t)) for g, t in A[2])


def admissible(A):
    dom, cod, alts = A
    for g, t in alts:
        if not star_typed([(+1, 'i', g), (-1, 'o', t)], TYof(A)):
            return False, 'untyped'
        if not {v[1] for v in tvars(t)} <= {v[1] for v in tvars(g)}:
            return False, 'not determinate'
    for (g1, _), (g2, _) in itertools.combinations(alts, 2):
        if unifiable(g1, g2):
            return False, 'overlapping guards'
    return True, 'ok'


def ev(A, c):
    """f-bar(c): the output of the unique matching alternative, or None."""
    hits = []
    for g, t in A[2]:
        m = match(g, c)
        if m is not None:
            hits.append(subst(t, m))
    return hits[0] if len(hits) == 1 else None


def exhaustive(A):
    return all(ev(A, c) is not None for c in closed(A[0]))


def fn(A):
    v = [ev(A, c) for c in closed(A[0])]
    return None if any(x is None for x in v) else tuple(v)


def full_split(A):
    return arrow(A[0], A[1], [(c, ev(A, c)) for c in closed(A[0])])


def from_values(dom, cod, vals):
    return arrow(dom, cod, list(zip(closed(dom), vals)))


def all_functions(dom, cod):
    for vals in itertools.product(closed(cod), repeat=len(closed(dom))):
        yield from_values(dom, cod, vals)


def ident(s):
    x = var(s, 'x')
    return arrow(s, s, [(x, x)])


def const(dom, cod, c):
    return arrow(dom, cod, [(var(dom, 'x'), c)])

# ---------------------------------------------------------------- canonical form, ~ps -----


def _cterm(t, ren):
    if isvar(t):
        if t[1] not in ren:
            ren[t[1]] = 'V%d' % len(ren)
        return ('?', ren[t[1]], t[2])
    return (t[0],) + tuple(_cterm(x, ren) for x in t[1:])


def canon_star(st):
    """Renaming- and ray-order-invariant form of a star (rays sorted by (sign, site); all
    permutations inside equal (sign, site) groups)."""
    groups = {}
    for r in st:
        groups.setdefault((r[0], r[1]), []).append(r)
    keys = sorted(groups)
    best = None
    for choice in itertools.product(*[list(itertools.permutations(groups[k])) for k in keys]):
        ren = {}
        enc = tuple((r[0], r[1], repr(_cterm(r[2], ren))) for grp in choice for r in grp)
        if best is None or enc < best:
            best = enc
    return best


def canon_ps(X):
    return tuple(sorted(canon_star(st) for st in X))


def eq_ps(A1, A2):
    return A1[0] == A2[0] and A1[1] == A2[1] and canon_ps(stars_of(A1)) == canon_ps(stars_of(A2))


def tkey(t):
    """Renaming-invariant text of one term (the canonical order used for pieces)."""
    return repr(_cterm(t, {}))

# ============================================================== execution ==================


def wired_cut(f_stars, g_stars, wires, TY, VB=14, count_all=False):
    """Execution of f + K + g. wires: list of (out site of f [f has - rays there], in site of g
    [g has + rays there], sort). Returns (composite stars, #correct saturated, #all saturated or
    None, #frozen)."""
    K = []
    TY2 = dict(TY)
    cut_sites = set()
    for k, (so, si, srt) in enumerate(wires):
        c, d = ('c', k), ('d', k)
        cut_sites |= {c, d}
        TY2[c] = srt
        TY2[d] = srt
        z = ('?', ('z', k), srt)
        K.append([(+1, c, z), (-1, d, z)])
    f2 = [[(sg, ('c', [w[0] for w in wires].index(site)) if site in [w[0] for w in wires] else site, pl)
           for (sg, site, pl) in st] for st in f_stars]
    g2 = [[(sg, ('d', [w[1] for w in wires].index(site)) if site in [w[1] for w in wires] else site, pl)
           for (sg, site, pl) in st] for st in g_stars]
    X = f2 + K + g2
    P = partner_map(X, TY2)
    ds, ov = enumerate_diagrams(X, P, VB, prune=True)
    assert not ov, 'execution overflow'
    nall = None
    if count_all:
        da, ova = enumerate_diagrams(X, P, VB, prune=False)
        assert not ova
        nall = len(da)
    out, frozen = [], 0
    for v, l in ds:
        st = actualise(X, v, l)
        frozen += sum(1 for r in st if r[1] in cut_sites)
        out.append(st)
    return out, len(ds), nall, frozen


def compose(g, f, count_all=False):
    """g o f for single-leaf arrows, by the wired cut. Returns (arrow, #correct, #all, #frozen)."""
    assert f[1] == g[0], (sstr(f[1]), sstr(g[0]))
    fs = [[(+1, 'i', gd), (-1, 'm', t)] for gd, t in f[2]]
    gs = [[(+1, 'n', gd), (-1, 'o', t)] for gd, t in g[2]]
    comp, nc, na, fr = wired_cut(fs, gs, [('m', 'n', f[1])], {'i': f[0], 'o': g[1]},
                                 count_all=count_all)
    alts = []
    for st in comp:
        ins = [r for r in st if r[1] == 'i']
        outs = [r for r in st if r[1] == 'o']
        assert len(ins) == 1 and len(outs) == 1 and len(st) == 2, st
        alts.append((ins[0][2], outs[0][2]))
    return arrow(f[0], g[1], alts), nc, na, fr

# ============================================================== constructions ===============


def joint(f, g):
    """<f, g> : Theta -> X x Y, the joint refinement (written down from f and g)."""
    assert f[0] == g[0]
    out = []
    for i, (gf, tf) in enumerate(f[2]):
        for j, (gg, tg) in enumerate(g[2]):
            s = unify([(tag(gf, ('f', i)), tag(gg, ('g', j)))])
            if s is None:
                continue
            out.append((res(tag(gf, ('f', i)), s),
                        pair(res(tag(tf, ('f', i)), s), res(tag(tg, ('g', j)), s))))
    return arrow(f[0], PRD(f[1], g[1]), out)


def product_map(f, g):
    out = []
    for i, (gf, tf) in enumerate(f[2]):
        for j, (gg, tg) in enumerate(g[2]):
            out.append((pair(tag(gf, ('f', i)), tag(gg, ('g', j))),
                        pair(tag(tf, ('f', i)), tag(tg, ('g', j)))))
    return arrow(PRD(f[0], g[0]), PRD(f[1], g[1]), out)


def diag_recogniser(s):
    z = var(s, 'z')
    return arrow(PRD(s, s), ONE, [(pair(z, z), STAR)])


def copair(f, g):
    assert f[1] == g[1]
    return arrow(SUM(f[0], g[0]), f[1], [(inl(x), t) for x, t in f[2]] + [(inr(x), t) for x, t in g[2]])


def inl_arrow(X, Y):
    x = var(X, 'x')
    return arrow(X, SUM(X, Y), [(x, inl(x))])


def inr_arrow(X, Y):
    y = var(Y, 'y')
    return arrow(Y, SUM(X, Y), [(y, inr(y))])


def p_family():
    w, w2 = var(A_a, 'w'), var(A_b, 'w')
    return arrow(E, B, [(inl(w), a), (inr(w2), b)])


def pbar(e):
    """Reference function of p (oracle side only)."""
    return a if e[0] == 'inl' else b


def rsum(ts):
    return ts[0] if len(ts) == 1 else SUM(ts[0], rsum(ts[1:]))


def rprod(ts):
    if not ts:
        return ONE
    return ts[0] if len(ts) == 1 else PRD(ts[0], rprod(ts[1:]))


def rpair(vs):
    if not vs:
        return STAR
    return vs[0] if len(vs) == 1 else pair(vs[0], rpair(vs[1:]))


def injection(i, n, t):
    """i-th injection (0-based) into R_1 + (R_2 + ( ... + R_n))."""
    if n == 1:
        return t
    if i == 0:
        return inl(t)
    return inr(injection(i - 1, n - 1, t))


def canonical_order(A):
    return arrow(A[0], A[1], sorted(A[2], key=lambda gt: (tkey(gt[0]), tkey(gt[1]))))


def pullback(sigma, q, order=True):
    """PB(sigma, q) from TS's section 1.3, re-implemented from the report text."""
    sg = canonical_order(sigma) if order else sigma
    qq = canonical_order(q) if order else q
    pieces = []
    for k, (pk, tk) in enumerate(sg[2]):
        for l, (cl, sl) in enumerate(qq[2]):
            pk2, tk2, cl2, sl2 = tag(pk, ('s', k)), tag(tk, ('s', k)), tag(cl, ('q', l)), tag(sl, ('q', l))
            th = unify([(tk2, sl2)])
            if th is None:
                continue
            J = res(pair(pk2, cl2), th)
            vs = tvars(J)
            ren = {v[1]: var(v[2], 'j') for v in vs}
            J = subst(J, ren)
            vs = tvars(J)
            pieces.append(dict(k=k, l=l, J=J, R=rprod([v[2] for v in vs]), rho=rpair(vs)))
    if not pieces:
        return None
    n = len(pieces)
    Pt = rsum([pc['R'] for pc in pieces])
    for i, pc in enumerate(pieces):
        pc['guard'] = injection(i, n, pc['rho'])
    pi1 = arrow(Pt, sigma[0], [(pc['guard'], pc['J'][1]) for pc in pieces])
    pi2 = arrow(Pt, q[0], [(pc['guard'], pc['J'][2]) for pc in pieces])
    r0 = arrow(PRD(sigma[0], q[0]), Pt, [(pc['J'], pc['guard']) for pc in pieces])
    return dict(P=Pt, pieces=pieces, pi1=pi1, pi2=pi2, r0=r0)


def mediator(tau, u, PB):
    """m = r0 o <tau, u>, EXECUTED by the wired cut (not by a branchwise formula)."""
    return compose(PB['r0'], joint(tau, u))[0]

# ============================================================== points and tests ===========


def linear_patterns(s, cap=200):
    """All linear patterns of T_s (fresh variable at every non-constructor position)."""
    out = [var(s, 'g')]
    if s == ONE:
        out.append(STAR)
    elif s[0] == '+':
        out += [inl(t) for t in linear_patterns(s[1])] + [inr(t) for t in linear_patterns(s[2])]
    else:
        out += [pair(x, y) for x in linear_patterns(s[1]) for y in linear_patterns(s[2])]
    return out[:cap]


def correlate(t):
    """All ways to identify same-sort variables of a linear pattern (set partitions per sort)."""
    vs = tvars(t)
    bysort = {}
    for v in vs:
        bysort.setdefault(v[2], []).append(v)

    def partitions(xs):
        if not xs:
            yield []
            return
        first, rest = xs[0], xs[1:]
        for p in partitions(rest):
            for i in range(len(p)):
                yield p[:i] + [[first] + p[i]] + p[i + 1:]
            yield [[first]] + p
    per = []
    for srt, group in bysort.items():
        per.append(list(partitions(group)))
    out = []
    for choice in itertools.product(*per):
        m = {}
        for part in choice:
            for blk in part:
                for v in blk:
                    m[v[1]] = blk[0]
        out.append(subst(t, m))
    return out


def all_points(s, cap=400):
    """Typed points: linear patterns and all their correlations (dedup up to renaming)."""
    seen, out = set(), []
    for t in linear_patterns(s):
        for u in correlate(t):
            k = tkey(u)
            if k not in seen:
                seen.add(k)
                out.append(u)
    return out[:cap]


def refine_once(t, x):
    """Replace variable x of t by the constructor family of its sort (fresh variables)."""
    s = x[2]
    if s == ONE:
        ims = [STAR]
    elif s[0] == '+':
        ims = [inl(var(s[1], 'r')), inr(var(s[2], 'r'))]
    else:
        ims = [pair(var(s[1], 'r'), var(s[2], 'r'))]
    return [subst(t, {x[1]: im}) for im in ims]


def exhaustive_splits(s, cap=60):
    """Exhaustive disjoint linear pattern families (>= 2 members), by refinement, plus the
    non-linear family {pair(x,x)} + off-diagonal ground pairs when s = A x A."""
    start = (var(s, 'z'),)
    fams = {(tkey(start[0]),): start}
    frontier = [start]
    while frontier and len(fams) < 4 * cap:
        nxt = []
        for fam in frontier:
            for i, t in enumerate(fam):
                for x in tvars(t):
                    new = fam[:i] + tuple(refine_once(t, x)) + fam[i + 1:]
                    kk = tuple(sorted(tkey(u) for u in new))
                    if kk not in fams:
                        fams[kk] = new
                        nxt.append(new)
        frontier = nxt
    out = [list(f) for f in fams.values() if len(f) >= 2][:cap]
    if s != ONE and s[0] == 'x' and s[1] == s[2] and card(s[1]) >= 2:
        x = var(s[1], 'n')
        vals = closed(s[1])
        out.append([pair(x, x)] + [pair(u, v) for u in vals for v in vals if u != v])
    return out


def sequent_tests(dom, cod, pts=None, cons_cap=40):
    """S: a point [-i(t)] plus a consumer at o: none, eps, a total single consumer, or an
    exhaustive typed split (non-linear included)."""
    pts = all_points(dom) if pts is None else pts
    cons = [[], [[(+1, 'o', var(cod, 'w'))]]]
    if cod != ONE and cod[0] == 'x':
        cons.append([[(+1, 'o', pair(var(cod[1], 'w'), var(cod[2], 'w')))]])
    for fam in exhaustive_splits(cod, cons_cap):
        cons.append([[(+1, 'o', g)] for g in fam])
    return [[[(-1, 'i', t)]] + c for t in pts for c in cons]


def random_test(rng, dom, cod, pin, pout, splits_out):
    T = []
    for _ in range(rng.choice([0, 1, 1, 1, 1, 2])):
        T.append([(-1, 'i', rng.choice(pin))])
    c = rng.random()
    if c < 0.3:
        T.append([(+1, 'o', rng.choice(pout))])
    elif c < 0.75 and splits_out:
        fam = list(rng.choice(splits_out))
        if rng.random() < 0.3 and len(fam) > 2:
            fam = rng.sample(fam, len(fam) - 1)
        T += [[(+1, 'o', g)] for g in fam]
    if rng.random() < 0.25:
        T.append([])
    if rng.random() < 0.1:
        T.append([(-1, 'i', rng.choice(pin)), (+1, 'o', rng.choice(pout))])
    return T


def fresh_copy(T):
    """Rename every star's variables apart (fresh names, same sorts)."""
    out = []
    for st in T:
        m = {}
        st2 = []
        for (sg, site, pl) in st:
            for v in tvars(pl):
                if v[1] not in m:
                    m[v[1]] = var(v[2], 't')
            st2.append((sg, site, subst(pl, m)))
        out.append(st2)
    return out


def battery(A1, A2, tests, VB=8):
    r = dict(n=0, sep=0, pass1=0, pass2=0, overflow=0, ex=[])
    for T in tests:
        v1, i1 = verdict(stars_of(A1), T, TYof(A1), VB)
        v2, i2 = verdict(stars_of(A2), T, TYof(A2), VB)
        r['n'] += 1
        if i1.get('overflow') or i2.get('overflow'):
            r['overflow'] += 1
            continue
        r['pass1'] += v1
        r['pass2'] += v2
        if v1 != v2:
            r['sep'] += 1
            if len(r['ex']) < 3:
                r['ex'].append(cstr(T))
    return r


def member_S(A, VB=8, pts=None):
    """Verdicts of A against the sequent tests S. Returns (passed, total, overflow, first failure)."""
    tests = sequent_tests(A[0], A[1], pts)
    ok = ov = 0
    first = None
    for T in tests:
        v, info = verdict(stars_of(A), T, TYof(A), VB)
        ov += bool(info.get('overflow'))
        ok += v
        if not v and first is None:
            first = cstr(T)
    return ok, len(tests), ov, first
