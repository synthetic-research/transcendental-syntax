"""VTb: an independent executor for R_c+ (H's R_c, VH's repairs, nested sorts), written from the
definitions in the briefs (H final-report 1.2; VH final-report 2; TFb brief, baseline R_c+).
Evidence only. Deliberately different from vh.py / gvh.py / tfsorts.py:
  * terms ('V', name, sort) / ('F', sym, args); types '1', ('+',A,B), ('*',A,B);
  * Robinson unification with eager walking (not Martelli-Montanari triangular stacks);
  * TWO class counters for P_sh:
      - 'cover': exact structural counter for unions in U_c. It builds the skeleton (splits
        collapsed, bundles as ports), and counts each component: a tree component has 1 class iff
        some choice of alternatives is solvable (else 0); a cyclic component has 0 or infinitely
        many classes, decided by searching k-sheeted covers, k <= K (bound reported);
      - 'brute': a general enumerator of connected, ray-injective, saturated diagrams straight from
        the ES2022 definitions (no use of H3_c's structure), with a vertex bound VB; classes by
        shadow canonical forms; overflow = a correct partial diagram that needs a vertex beyond VB.
  * execution Ex(.) by the brute enumerator under ES2022's duality D (branching rays allowed).

GC (target-P1): this file is VTb's vtb.py (sha256 f4bcf9136291...), copied, with ONE extension,
every change marked 'GC':
  * explicit bundle LABELS (the sliced regime R_c^nd).  verdict(..., labels=L) takes a list L
    parallel to M + T; a star with a label is an alternative of the bundle (side, label); labelled
    bundles need only a uniform (site, sign) profile: their guards may overlap and they may hold
    producers.  Unlabelled stars keep VTb's inferred R_c splits unchanged (so with labels=None
    every verdict is VTb's);
  * execute_sl(X, sides, labels, TY): the brute enumerator's correct saturated diagrams grouped by
    their SHADOW canonical form (VTb's canon with alt); each class of >= 2 diagrams becomes one
    labelled bundle.
"""
import itertools
from collections import Counter

_LABELS = None   # GC: labels parallel to the current union, or None

# ------------------------------------------------------------------ types and terms ---------
ONE = '1'


def SUM(a, b):
    return ('+', a, b)


def PRD(a, b):
    return ('*', a, b)


TWO = SUM(ONE, ONE)
THREE = SUM(TWO, ONE)
T22 = PRD(TWO, TWO)


def V(n, s=None):
    return ('V', n, s)


def F(f, *args):
    return ('F', f, tuple(args))


STAR = ('F', '*', ())


def inl(t):
    return ('F', 'inl', (t,))


def inr(t):
    return ('F', 'inr', (t,))


def pair(a, b):
    return ('F', 'pair', (a, b))


A_ = inl(STAR)
B_ = inr(STAR)
GEN = {'*', 'inl', 'inr', 'pair'}


def ENUM(name, consts):
    """a B4-style case type supplied with its constants (B, E, U): ('E', name, consts)."""
    return ('E', name, tuple(consts))


def is_type(t):
    return t == ONE or (isinstance(t, tuple) and len(t) == 3 and t[0] in ('+', '*', 'E'))


_VALS = {}


def values(ty):
    if ty in _VALS:
        return _VALS[ty]
    if ty == ONE:
        r = [STAR]
    elif ty[0] == 'E':
        r = [('F', c, ()) for c in ty[2]]
    elif ty[0] == '+':
        r = [inl(v) for v in values(ty[1])] + [inr(v) for v in values(ty[2])]
    else:
        r = [pair(u, v) for u in values(ty[1]) for v in values(ty[2])]
    _VALS[ty] = r
    return r


def tyname(ty):
    if ty is None:
        return ''
    if ty == ONE:
        return '1'
    if ty == TWO:
        return '2'
    if ty[0] == 'E':
        return ty[1]
    return '(%s%s%s)' % (tyname(ty[1]), '+' if ty[0] == '+' else 'x', tyname(ty[2]))


def tstr(t):
    if t[0] == 'V':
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


def occ(t, acc=None):
    """all variable occurrences (name, sort), with repetition."""
    acc = [] if acc is None else acc
    if t[0] == 'V':
        acc.append((t[1], t[2]))
    else:
        for x in t[2]:
            occ(x, acc)
    return acc


def tvarnames(t):
    return {n for n, _ in occ(t)}


def subst(t, m):
    if t[0] == 'V':
        return m.get(t[1], t)
    return ('F', t[1], tuple(subst(x, m) for x in t[2]))


def scope(t, k):
    if t[0] == 'V':
        return ('V', (k, t[1]), t[2])
    return ('F', t[1], tuple(scope(x, k) for x in t[2]))

# ------------------------------------------------------------------ unification -------------


def _walk(t, s):
    while t[0] == 'V' and t[1] in s:
        t = s[t[1]]
    return t


def _occurs(n, t, s):
    t = _walk(t, s)
    if t[0] == 'V':
        return t[1] == n
    return any(_occurs(n, x, s) for x in t[2])


def unify(eqs, s=None):
    """Robinson unification; returns a (non-idempotent, walked) substitution dict or None."""
    s = {} if s is None else dict(s)
    todo = list(eqs)
    while todo:
        a, b = todo.pop()
        a, b = _walk(a, s), _walk(b, s)
        if a[0] == 'V' and b[0] == 'V' and a[1] == b[1]:
            continue
        if a[0] == 'V':
            if _occurs(a[1], b, s):
                return None
            s[a[1]] = b
            continue
        if b[0] == 'V':
            if _occurs(b[1], a, s):
                return None
            s[b[1]] = a
            continue
        if a[1] != b[1] or len(a[2]) != len(b[2]):
            return None
        todo.extend(zip(a[2], b[2]))
    return s


def resolve(t, s):
    t = _walk(t, s)
    if t[0] == 'V':
        return t
    return ('F', t[1], tuple(resolve(x, s) for x in t[2]))


def unifiable(t, u):
    return unify([(scope(t, 'L'), scope(u, 'R'))]) is not None


def match(pat, t):
    """substitution m with subst(pat, m) == t (t closed or treated rigidly), or None."""
    m = {}

    def go(p, u):
        if p[0] == 'V':
            if p[1] in m:
                return m[p[1]] == u
            m[p[1]] = u
            return True
        if u[0] == 'V' or p[1] != u[1] or len(p[2]) != len(u[2]):
            return False
        return all(go(x, y) for x, y in zip(p[2], u[2]))
    return m if go(pat, t) else None


def inst(t):
    """closed instances of a typed term (all its variables sorted by generated types)."""
    vs = {}
    for n, s in occ(t):
        vs[n] = s
    names = sorted(vs, key=repr)
    out = set()
    for combo in itertools.product(*[values(vs[n]) for n in names]):
        out.add(subst(t, dict(zip(names, combo))))
    return frozenset(out)

# ------------------------------------------------------------------ rays, stars ------------


def ray(sign, site, t):
    return ('ray', sign, site, t)


def pad(t):
    return ('pad', t)


def payload(r):
    return r[3] if r[0] == 'ray' else r[1]


def rstr(r):
    if r[0] == 'pad':
        return 'pad(%s)' % tstr(r[1])
    return '%s%s(%s)' % ('+' if r[1] > 0 else '-', r[2], tstr(r[3]))


def cstr(X):
    if not X:
        return '(empty)'
    return ' + '.join('[' + ', '.join(rstr(r) for r in st) + ']' for st in X)

# ------------------------------------------------------------------ typing -------------------


def in_T(t, ty, mode='full'):
    """t at a position of generated sort ty. 'full': every variable occurrence carries the sort
    of its position (nested); 'outer': only the head is checked (nested positions free);
    'nosort': shapes checked, any variable anywhere."""
    if t[0] == 'V':
        return True if mode == 'nosort' else t[2] == ty
    if ty == ONE:
        return t == STAR
    if ty[0] == 'E':
        return t[2] == () and t[1] in ty[2]
    sub = 'any' if mode == 'outer' else mode
    if ty[0] == '+':
        if t[1] in ('inl', 'inr') and len(t[2]) == 1:
            if sub == 'any':
                return True
            return in_T(t[2][0], ty[1] if t[1] == 'inl' else ty[2], sub)
        return False
    if t[1] == 'pair' and len(t[2]) == 2:
        if sub == 'any':
            return True
        return in_T(t[2][0], ty[1], sub) and in_T(t[2][1], ty[2], sub)
    return False


def typed(X, TY, mode='full', twosort=True, sorted_ctors=False):
    """mode 'full' | 'outer' | 'nosort' | 'none'. twosort: reject a name with two sorts in one
    star (every occurrence counted). sorted_ctors (TFa's convention): generated constructors only
    at generated positions."""
    if mode == 'none':
        return True
    for st in X:
        if mode in ('full', 'outer') and twosort:
            seen = {}
            for r in st:
                for n, s in occ(payload(r)):
                    seen.setdefault(n, set()).add(s)
            if any(len(v) > 1 for v in seen.values()):
                return False
        for r in st:
            if r[0] == 'ray' and r[2] in TY:
                if not in_T(r[3], TY[r[2]], mode):
                    return False
            elif mode in ('full', 'outer'):
                if any(s is not None for _, s in occ(payload(r))):
                    return False
                if sorted_ctors and _has_gen(payload(r)):
                    return False
    return True


def _has_gen(t):
    if t[0] == 'V':
        return False
    return t[1] in GEN or any(_has_gen(x) for x in t[2])

# ------------------------------------------------------------------ duality ------------------


def is_dual(r1, r2, TY, duality='Dc'):
    if r1[0] != 'ray' or r2[0] != 'ray':
        return False
    if r1[1] != -r2[1] or r1[2] != r2[2]:
        return False
    if duality == 'Dc' and r1[2] in TY:
        return True
    return unifiable(r1[3], r2[3])


def partner_map(X, TY, duality='Dc'):
    rays = [(i, p) for i, st in enumerate(X) for p in range(len(st))]
    P = {rp: [] for rp in rays}
    for a in range(len(rays)):
        for b in range(a + 1, len(rays)):
            (i, p), (j, q) = rays[a], rays[b]
            if is_dual(X[i][p], X[j][q], TY, duality):
                P[(i, p)].append((j, q))
                P[(j, q)].append((i, p))
    return P

# ------------------------------------------------------------------ splits, H3_c --------------


def find_splits(X, side, TY):
    """Per side: stars of one side holding a + ray at a case-typed site d form the split (side, d)
    if there are >= 2 of them. Returns (alt: i -> (side, d), shape_ok, reason)."""
    holders = {}
    for i, st in enumerate(X):
        if _LABELS is not None and _LABELS[i] is not None:
            continue                                     # GC: labelled stars are not inferred
        for d in sorted({r[2] for r in st if r[0] == 'ray' and r[1] == +1 and r[2] in TY}):
            holders.setdefault((side[i], d), []).append(i)
    alt = {}
    if _LABELS is not None:                              # GC: labelled bundles
        lab = {}
        for i in range(len(X)):
            if _LABELS[i] is not None:
                # key shaped like VTb's (side, site) keys, so that canon's encodings compare
                lab.setdefault((side[i], '~L:%s' % (_LABELS[i],)), []).append(i)
        for key, idx in lab.items():
            for i in idx:
                alt[i] = key
            profs = {tuple(sorted(Counter((r[2], r[1]) for r in X[i] if r[0] == 'ray').items()))
                     for i in idx}
            if len(profs) != 1:
                return alt, False, 'uneven labelled bundle'
    for key, idx in holders.items():
        if len(idx) < 2:
            continue
        for i in idx:
            if i in alt:
                return alt, False, 'alternative of two splits'
            alt[i] = key
        guards = []
        for i in idx:
            g = [r[3] for r in X[i] if r[0] == 'ray' and r[1] == +1 and r[2] == key[1]]
            if len(g) != 1:
                return alt, False, 'not one guard'
            guards.append(g[0])
        for g1, g2 in itertools.combinations(guards, 2):
            if unifiable(g1, g2):
                return alt, False, 'unifiable guards'
        profs = {tuple(sorted(Counter((r[2], r[1]) for r in X[i] if r[0] == 'ray').items()))
                 for i in idx}
        if len(profs) != 1:
            return alt, False, 'uneven split'
    return alt, True, ''


def sk_port(alt, X, i, p):
    r = X[i][p]
    if i in alt and r[0] == 'ray':
        return ('S', alt[i], r[2], r[1])
    return ('R', i, p)


def sk_vertex(alt, i):
    return ('S', alt[i]) if i in alt else ('R', i)


def h3c(X, side, TY, P, partner='h3c'):
    """partner: 'h3c' (H3_c), 'r00' (AtMostOnePartner on raw rays, no bundles), 'none'."""
    alt, ok, why = find_splits(X, side, TY)
    if partner == 'none':
        return True, alt, ''
    if partner == 'plain':
        # VH's reading (b): split shape kept; for rays of NON-alternative stars, at most one
        # skeleton partner and each partner star met once; no condition on bundles.
        if not ok:
            return False, alt, why
        for (i, p), ps in P.items():
            if i in alt:
                continue
            js = [j for j, _ in ps]
            if len(js) != len(set(js)):
                return False, alt, 'ray meets a star twice'
            if len({sk_port(alt, X, j, q) for (j, q) in ps}) > 1:
                return False, alt, 'two skeleton partners'
        return True, alt, ''
    if partner == 'r00':
        if any(len(v) > 1 for v in P.values()):
            return False, alt, 'H3'
        return True, alt, ''
    if not ok:
        return False, alt, why
    nb = {}
    for (i, p), ps in P.items():
        js = [j for j, _ in ps]
        if len(js) != len(set(js)):
            return False, alt, 'ray meets a star twice'
        k = sk_port(alt, X, i, p)
        for (j, q) in ps:
            nb.setdefault(k, set()).add(sk_port(alt, X, j, q))
    for k, v in nb.items():
        if len(v) > 1:
            return False, alt, 'two skeleton partners'
    return True, alt, ''

# ------------------------------------------------------------------ cover counter -------------


def _skeleton(X, alt, P):
    """skeleton port graph: vertices, edges (port pairs), and realisers port -> {star: ray idx}."""
    verts = []
    vmembers = {}
    for i in range(len(X)):
        v = sk_vertex(alt, i)
        if v not in vmembers:
            vmembers[v] = []
            verts.append(v)
        vmembers[v].append(i)
    edges = set()
    for (i, p), ps in P.items():
        for (j, q) in ps:
            a, b = sk_port(alt, X, i, p), sk_port(alt, X, j, q)
            edges.add((a, b) if repr(a) <= repr(b) else (b, a))
    real = {}
    for i, st in enumerate(X):
        for p in range(len(st)):
            real.setdefault(sk_port(alt, X, i, p), {})[i] = p
    return verts, vmembers, sorted(edges, key=repr), real


def _port_vertex(port):
    if port[0] == 'S':
        return ('S', port[1])
    return ('R', port[1])


def _components(verts, edges):
    par = {v: v for v in verts}

    def f(v):
        while par[v] != v:
            par[v] = par[par[v]]
            v = par[v]
        return v
    for a, b in edges:
        ra, rb = f(_port_vertex(a)), f(_port_vertex(b))
        if ra != rb:
            par[ra] = rb
    comps = {}
    for v in verts:
        comps.setdefault(f(v), []).append(v)
    out = []
    for r, vs in comps.items():
        vset = set(vs)
        es = [e for e in edges if _port_vertex(e[0]) in vset]
        out.append((vs, es))
    return out


def _solve_cover(X, vmembers, real, cv, ce):
    """cv: list of cover vertices (skeleton vertex, sheet); ce: list of ((sv, i, port), (sw, j,
    port)). Backtracking: assign a concrete star to each cover vertex; unify incrementally."""
    order = list(cv)
    idx = {c: n for n, c in enumerate(order)}
    adj = {c: [] for c in order}
    for (a, pa), (b, pb) in ce:
        adj[a].append((pa, b, pb))
        adj[b].append((pb, a, pa))
    choice = {}

    def rec(n, s):
        if n == len(order):
            return True
        c = order[n]
        for i in vmembers[c[0]]:
            eqs = []
            okc = True
            for (pa, b, pb) in adj[c]:
                if b == c:
                    # loop at this cover vertex: both ends here
                    if pa not in real or i not in real[pa] or pb not in real or i not in real[pb]:
                        okc = False
                        break
                    eqs.append((scope(payload(X[i][real[pa][i]]), c),
                                scope(payload(X[i][real[pb][i]]), c)))
                    continue
                if b in choice:
                    j = choice[b]
                    if i not in real.get(pa, {}) or j not in real.get(pb, {}):
                        okc = False
                        break
                    eqs.append((scope(payload(X[i][real[pa][i]]), c),
                                scope(payload(X[j][real[pb][j]]), b)))
            if not okc:
                continue
            s2 = unify(eqs, s)
            if s2 is None:
                continue
            choice[c] = i
            if rec(n + 1, s2):
                return True
            del choice[c]
        return False
    return rec(0, {})


def _bfs_order(vs, es):
    adj = {v: [] for v in vs}
    for a, b in es:
        adj[_port_vertex(a)].append(_port_vertex(b))
        adj[_port_vertex(b)].append(_port_vertex(a))
    seen = [vs[0]]
    k = 0
    while k < len(seen):
        for w in adj[seen[k]]:
            if w not in seen:
                seen.append(w)
        k += 1
    return seen


def count_component(X, vmembers, real, vs, es, K=3):
    """returns (count, exact): count in {0, 1, 'inf'}; exact False when a cyclic component found
    no solvable cover with <= K sheets (then 0 is a bounded verdict)."""
    order = _bfs_order(vs, es)
    beta = len(es) - len(vs) + 1
    if beta == 0:
        cv = [(v, 0) for v in order]
        ce = [((_port_vertex(a), 0), a) for a, _ in es]
        ce = [(((_port_vertex(a), 0), a), ((_port_vertex(b), 0), b)) for a, b in es]
        return (1 if _solve_cover(X, vmembers, real, cv, ce) else 0), True
    # spanning tree edges get the identity permutation
    tree = []
    reached = {order[0]}
    rest = list(es)
    changed = True
    while changed:
        changed = False
        for e in list(rest):
            u, w = _port_vertex(e[0]), _port_vertex(e[1])
            if (u in reached) != (w in reached):
                tree.append(e)
                rest.remove(e)
                reached |= {u, w}
                changed = True
    nontree = rest
    for k in range(1, K + 1):
        perms = list(itertools.permutations(range(k)))
        cv = [(v, i) for v in order for i in range(k)]
        base = []
        for a, b in tree:
            for i in range(k):
                base.append((((_port_vertex(a), i), a), ((_port_vertex(b), i), b)))
        for ps in itertools.product(perms, repeat=len(nontree)):
            ce = list(base)
            for (a, b), pm in zip(nontree, ps):
                for i in range(k):
                    ce.append((((_port_vertex(a), i), a), ((_port_vertex(b), pm[i]), b)))
            if _solve_cover(X, vmembers, real, cv, ce):
                return 'inf', True
    return 0, False


def _uniform(X, alt, P):
    """every bundle whose rays have partners has partners for the ray of EVERY alternative."""
    has = {}
    for i, st in enumerate(X):
        if i not in alt:
            continue
        for p, r in enumerate(st):
            if r[0] != 'ray':
                continue
            k = sk_port(alt, X, i, p)
            has.setdefault(k, set()).add(bool(P[(i, p)]))
    return all(len(v) == 1 for v in has.values())


def verdict(M, T, TY, method='cover', K=3, VB=8, duality='Dc', typing='full', twosort=True,
            sorted_ctors=False, partner='h3c', counting='shadow', detail=False, labels=None):
    global _LABELS                                       # GC
    _LABELS = labels
    try:
        return _verdict(M, T, TY, method, K, VB, duality, typing, twosort, sorted_ctors, partner,
                        counting, detail)
    finally:
        _LABELS = None


def _verdict(M, T, TY, method='cover', K=3, VB=8, duality='Dc', typing='full', twosort=True,
             sorted_ctors=False, partner='h3c', counting='shadow', detail=False):
    X = [list(s) for s in M] + [list(s) for s in T]
    side = [0] * len(M) + [1] * len(T)
    info = {}

    def out(res):
        return (res, info) if detail else res
    if not typed(X, TY, typing, twosort, sorted_ctors):
        info['why'] = 'untyped'
        return out(False)
    P = partner_map(X, TY, duality)
    ok, alt, why = h3c(X, side, TY, P, partner)
    if not ok:
        info['why'] = why
        return out(False)
    if method == 'cover' and not _uniform(X, alt, P):
        # an alternative's ray in a bundle has no partner while another alternative's ray in the
        # same bundle has one (possible only at an untyped site, where duality reads payloads):
        # diagrams are then not covers of the skeleton, so use the general enumerator.
        method = 'brute'
        info['fallback'] = 'brute'
    if method == 'cover':
        if partner != 'h3c' or counting != 'shadow':
            raise ValueError('cover method needs H3_c and shadow counting')
        verts, vmembers, edges, real = _skeleton(X, alt, P)
        total = 0
        exact = True
        comps = []
        for vs, es in _components(verts, edges):
            c, ex = count_component(X, vmembers, real, vs, es, K)
            comps.append(c)
            exact = exact and ex
            if c == 'inf':
                total = 'inf'
            elif total != 'inf':
                total += c
        info.update(classes=total, exact=exact, comps=comps)
        return out(total == 1)
    ds, ovf = brute_diagrams(X, P, VB=VB, prune=True)
    keys = set()
    for d in ds:
        keys.add(canon(X, d, alt if counting == 'shadow' else None))
    info.update(n_diagrams=len(ds), classes=len(keys), overflow=ovf)
    return out((not ovf) and len(keys) == 1)

# ------------------------------------------------------------------ brute-force diagrams -----


def diagram_eqs(X, d):
    verts, links = d
    eqs = []
    for (v, p), (w, q) in links:
        eqs.append((scope(payload(X[verts[v]][p]), v), scope(payload(X[verts[w]][q]), w)))
    return eqs


def canon(X, d, alt=None):
    """canonical form of a connected diagram: BFS from each root, ports in label order; least
    encoding. alt given: shadow labels (alternatives replaced by their split, ports by
    (site, sign, rank)); else exact labels (star index, ray index)."""
    verts, links = d
    n = len(verts)
    L = {}
    for (v, p), (w, q) in links:
        L[(v, p)] = (w, q)
        L[(w, q)] = (v, p)

    def vlab(i):
        if alt is not None and i in alt:
            return ('S',) + tuple(alt[i])
        return ('X', i)

    def plab(i, p):
        if alt is None:
            return (p,)
        r = X[i][p]
        key = (r[2], r[1]) if r[0] == 'ray' else ('~', 0)
        rank = sum(1 for q in range(p) if (((X[i][q][2], X[i][q][1]) if X[i][q][0] == 'ray'
                                            else ('~', 0)) == key))
        return key + (rank,)
    best = None
    for root in range(n):
        num = {root: 0}
        queue = [root]
        k = 0
        while k < len(queue):
            v = queue[k]
            k += 1
            i = verts[v]
            for p in sorted(range(len(X[i])), key=lambda p: plab(i, p)):
                if (v, p) in L:
                    w = L[(v, p)][0]
                    if w not in num:
                        num[w] = len(queue)
                        queue.append(w)
        if len(queue) != n:
            raise ValueError('disconnected diagram')
        inv = sorted(range(n), key=lambda v: num[v])
        labs = tuple(vlab(verts[v]) for v in inv)
        es = []
        for (v, p), (w, q) in L.items():
            a = (num[v], plab(verts[v], p))
            b = (num[w], plab(verts[w], q))
            if a < b:
                es.append((a, b))
        enc = (labs, tuple(sorted(es)))
        if best is None or enc < best:
            best = enc
    return best


def brute_diagrams(X, P, VB=8, prune=True):
    """all correct (prune) saturated connected ray-injective diagrams up to isomorphism; overflow
    if a correct partial diagram needs a new vertex beyond VB."""
    start = []
    for i in range(len(X)):
        start.append(((i,), frozenset()))
    stack = list(start)
    seen = set()
    found = {}
    overflow = False
    while stack:
        d = stack.pop()
        key = canon(X, d)
        if key in seen:
            continue
        seen.add(key)
        verts, links = d
        if prune and unify(diagram_eqs(X, d)) is None:
            continue
        linked = set()
        for a, b in links:
            linked.add(a)
            linked.add(b)
        opens = [(v, p) for v in range(len(verts)) for p in range(len(X[verts[v]]))
                 if (v, p) not in linked and P[(verts[v], p)]]
        if not opens:
            found[key] = d
            continue
        v, p = opens[0]
        i = verts[v]
        for (j, q) in P[(i, p)]:
            for w in range(len(verts)):
                if verts[w] == j and (w, q) not in linked and (w, q) != (v, p):
                    stack.append((verts, links | {((v, p), (w, q))}))
            if len(verts) >= VB:
                overflow = True
                continue
            w = len(verts)
            stack.append((verts + (j,), links | {((v, p), (w, q))}))
    out = list(found.values())
    if prune:
        out = [d for d in out if unify(diagram_eqs(X, d)) is not None]
    return out, overflow


def actualise(X, d):
    verts, links = d
    s = unify(diagram_eqs(X, d))
    linked = set()
    for a, b in links:
        linked.add(a)
        linked.add(b)
    st = []
    for v, i in enumerate(verts):
        for p, r in enumerate(X[i]):
            if (v, p) in linked:
                continue
            if r[0] == 'pad':
                st.append(('pad', resolve(scope(r[1], v), s)))
            else:
                st.append(('ray', r[1], r[2], resolve(scope(r[3], v), s)))
    return st


def fresh_star(st, tag='w'):
    m = {}
    for r in st:
        for n, s in occ(payload(r)):
            if n not in m:
                m[n] = ('V', '%s%d' % (tag, len(m)), s)
    return [('ray', r[1], r[2], subst(r[3], m)) if r[0] == 'ray' else ('pad', subst(r[1], m))
            for r in st]


def execute(X, VB=12, TY=None, duality='D'):
    """Ex(X) under duality D (ES2022) by default: actualisations of the correct saturated
    diagrams. Returns (stars, overflow)."""
    P = partner_map(X, TY or {}, duality)
    ds, ovf = brute_diagrams(X, P, VB=VB, prune=True)
    return [fresh_star(actualise(X, d)) for d in ds], ovf, len(ds)


_SLC = itertools.count()


def execute_sl(X, sides, labels, TY, VB=12, duality='D'):
    """GC: Ex_sl(X): VTb's brute enumerator, correct saturated diagrams grouped by shadow canonical
    form (alternatives replaced by their bundle: VTb's inferred splits, or GC's labels).  Returns
    (stars, labels of the result, overflow, number of diagrams, number of shadow classes)."""
    global _LABELS
    _LABELS = labels
    try:
        alt, ok, why = find_splits([list(s) for s in X], sides, TY)
    finally:
        _LABELS = None
    if not ok:
        raise ValueError('cut union: ' + why)
    P = partner_map(X, TY or {}, duality)
    ds, ovf = brute_diagrams(X, P, VB=VB, prune=True)
    classes = {}
    for d in ds:
        classes.setdefault(canon(X, d, alt), []).append(d)
    stars, labs = [], []
    for key in sorted(classes, key=repr):
        group = classes[key]
        lab = ('s%d' % next(_SLC)) if len(group) >= 2 else None
        for d in group:
            stars.append(fresh_star(actualise(X, d)))
            labs.append(lab)
    return stars, labs, ovf, len(ds), len(classes)

# ------------------------------------------------------------------ ~ps -----------------------


def canon_star(st):
    groups = {}
    for r in st:
        k = ('ray', r[2], r[1]) if r[0] == 'ray' else ('pad',)
        groups.setdefault(repr(k), []).append(r)
    gk = sorted(groups)
    best = None
    for perm in itertools.product(*[list(itertools.permutations(groups[k])) for k in gk]):
        seq = [r for g in perm for r in g]
        ren = {}

        def ct(t):
            if t[0] == 'V':
                if t[1] not in ren:
                    ren[t[1]] = len(ren)
                return 'V%d:%s' % (ren[t[1]], tyname(t[2]))
            if not t[2]:
                return t[1]
            return '%s(%s)' % (t[1], ','.join(ct(x) for x in t[2]))
        enc = tuple((r[1], r[2], ct(r[3])) if r[0] == 'ray' else ('pad', ct(r[1])) for r in seq)
        if best is None or enc < best:
            best = enc
    return best


def canon_ps(X):
    return tuple(sorted(canon_star(st) for st in X))
