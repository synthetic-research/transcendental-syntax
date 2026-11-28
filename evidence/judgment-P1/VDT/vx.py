"""VDT's own executor for R_c+ (verifier VDT, #58 C3, P1).  Standard library only.

Written from the definitions (H's report 1.2, VH's repairs 2, TFa's brief), not from any agent's code:
  * sorts: '1', ('+',A,B), ('x',A,B), and 'R' (R00 payloads); terms ('V',name,sort) | ('F',head,args)
    with case heads 'unit','inl','inr','pair' and any other head an R00 symbol;
  * rays ('S',sign,site,term) and pads ('P',term);
  * typing of the universe U_c: site payloads in T_tau (nested sorts), pads carry R00 payloads,
    one sort per variable name inside a star;
  * per-side splits (stars holding a + ray at a case-typed site, when >= 2), their shape
    (one guard per alternative, pairwise non-unifiable guards, one split per star, even profiles);
  * the skeleton (splits collapsed, bundles = (site, sign)) and H3_c (at most one partner per skeleton
    ray; a ray meets each alternative of a partner split at most once);
  * typed duality D_c: at a case-typed site, opposite sign and same site; elsewhere unifiable payloads;
  * diagrams: connected, ray-injective, saturated (no free ray with a dual), correct (solvable),
    enumerated by depth-first growth from the first open ray, pruned when unsolvable, deduplicated
    by a canonical form, up to a vertex bound VB;
  * the pole P_sh: in U_c, finitely many correct saturated diagrams, exactly one shadow class;
    a correct saturated diagram containing a cycle gives infinitely many (P1, VH), so 'inf';
    an unfinished search is reported as 'overflow', never as a verdict;
  * ES2022 execution (duality D, unifiable payloads) and R00's wired cut with freezing.
"""
import itertools

CASE_HEADS = ('unit', 'inl', 'inr', 'pair')
ONE = '1'


def Sum(a, b):
    return ('+', a, b)


def Prod(a, b):
    return ('x', a, b)


TWO = Sum(ONE, ONE)
THREE = Sum(TWO, ONE)
UNIT = ('F', 'unit', ())


def V(n, s):
    return ('V', n, s)


def F(h, *a):
    return ('F', h, tuple(a))


def inl(t):
    return ('F', 'inl', (t,))


def inr(t):
    return ('F', 'inr', (t,))


def pair(a, b):
    return ('F', 'pair', (a, b))


A_ = inl(UNIT)
B_ = inr(UNIT)
LJ = ('F', 'l', ())          # an R00 constant (junk at case positions)


def sname(s):
    if s == ONE:
        return '1'
    if s == 'R':
        return 'R'
    if s == TWO:
        return '2'
    if s == THREE:
        return '3'
    return '(%s%s%s)' % (sname(s[1]), s[0], sname(s[2]))


_VALS = {}


def values(s):
    if s in _VALS:
        return _VALS[s]
    if s == ONE:
        out = (UNIT,)
    elif s[0] == '+':
        out = tuple(inl(x) for x in values(s[1])) + tuple(inr(y) for y in values(s[2]))
    else:
        out = tuple(pair(x, y) for x in values(s[1]) for y in values(s[2]))
    _VALS[s] = out
    return out


def tstr(t):
    if t[0] == 'V':
        n = t[1]
        while isinstance(n, tuple):
            n = n[-1]
        return '%s:%s' % (n, sname(t[2]))
    if t == UNIT:
        return '*'
    if t == A_:
        return 'a'
    if t == B_:
        return 'b'
    if not t[2]:
        return t[1]
    return '%s(%s)' % (t[1], ','.join(tstr(x) for x in t[2]))


def rstr(r):
    if r[0] == 'P':
        return 'pad(%s)' % tstr(r[1])
    return '%s%s(%s)' % ('+' if r[1] > 0 else '-', r[2], tstr(r[3]))


def cstr(X):
    if not X:
        return '(empty)'
    return ' + '.join('[' + ', '.join(rstr(r) for r in st) + ']' for st in X)


def tvars(t, acc=None):
    if acc is None:
        acc = {}
    if t[0] == 'V':
        acc.setdefault(t[1], set()).add(t[2])
    else:
        for x in t[2]:
            tvars(x, acc)
    return acc


def svars(st):
    acc = {}
    for r in st:
        tvars(pl(r), acc)
    return acc


def subst(t, m):
    if t[0] == 'V':
        return m.get(t[1], t)
    return ('F', t[1], tuple(subst(x, m) for x in t[2]))


def tag(t, k):
    if t[0] == 'V':
        return ('V', (k, t[1]), t[2])
    return ('F', t[1], tuple(tag(x, k) for x in t[2]))


def pl(r):
    return r[3] if r[0] == 'S' else r[1]


def ray(sign, site, t):
    return ('S', sign, site, t)


def pad(t):
    return ('P', t)


# ---------------------------------------------------------------- typing ----------------------
def in_T(t, s):
    """t in T_s with nested sorts: a variable's own sort must be its position's sort."""
    if t[0] == 'V':
        return t[2] == s
    if s == ONE:
        return t == UNIT
    if s == 'R':
        return False
    if s[0] == '+':
        if t[1] == 'inl' and len(t[2]) == 1:
            return in_T(t[2][0], s[1])
        if t[1] == 'inr' and len(t[2]) == 1:
            return in_T(t[2][0], s[2])
        return False
    return t[1] == 'pair' and len(t[2]) == 2 and in_T(t[2][0], s[1]) and in_T(t[2][1], s[2])


def is_r00(t):
    """an R00 payload: R00 variables, no case constructor."""
    if t[0] == 'V':
        return t[2] == 'R'
    if t[1] in CASE_HEADS:
        return False
    return all(is_r00(x) for x in t[2])


def star_typed(st, TY):
    for r in st:
        if r[0] == 'P':
            if not is_r00(r[1]):
                return False
        elif r[2] in TY:
            if not in_T(r[3], TY[r[2]]):
                return False
        else:
            if not is_r00(r[3]):
                return False
    # one sort per variable name inside a star
    return all(len(ss) == 1 for ss in svars(st).values())


def typed(X, TY):
    return all(star_typed(st, TY) for st in X)


# ---------------------------------------------------------------- unification -----------------
def unify(eqs):
    b = {}

    def walk(t):
        while t[0] == 'V' and t[1] in b:
            t = b[t[1]]
        return t

    def occurs(n, t):
        t = walk(t)
        if t[0] == 'V':
            return t[1] == n
        return any(occurs(n, x) for x in t[2])

    stack = list(eqs)
    while stack:
        x, y = stack.pop()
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
        stack.extend(zip(x[2], y[2]))
    return b


def resolve(t, b):
    while t[0] == 'V' and t[1] in b:
        t = b[t[1]]
    if t[0] == 'V':
        return t
    return ('F', t[1], tuple(resolve(x, b) for x in t[2]))


def unifiable(t, u):
    return unify([(tag(t, 0), tag(u, 1))]) is not None


def instances(t):
    vs = sorted(((n, next(iter(ss))) for n, ss in tvars(t).items()), key=repr)
    out = set()
    for combo in itertools.product(*[values(s) for _, s in vs]):
        out.add(subst(t, {n: v for (n, _), v in zip(vs, combo)}))
    return frozenset(out)


def joint_instances(ts):
    """closed instances of a tuple of terms sharing variables"""
    return instances(('F', 'tuple', tuple(ts)))


def match(p, c):
    m = {}

    def go(a, b):
        if a[0] == 'V':
            if a[1] in m:
                return m[a[1]] == b
            m[a[1]] = b
            return True
        if b[0] == 'V' or a[1] != b[1] or len(a[2]) != len(b[2]):
            return False
        return all(go(x, y) for x, y in zip(a[2], b[2]))
    return m if go(p, c) else None


# ---------------------------------------------------------------- splits and H3_c -------------
def find_splits(X, TY):
    """per-side splits of the constellation X: list of (site, [star indices]); ok flag; reason."""
    splits = []
    owner = {}
    for d in sorted(TY):
        hold = [i for i, st in enumerate(X) if any(r[0] == 'S' and r[1] > 0 and r[2] == d for r in st)]
        if len(hold) >= 2:
            splits.append((d, hold))
    for si, (d, hold) in enumerate(splits):
        for i in hold:
            if i in owner:
                return splits, owner, False, 'star in two splits'
            owner[i] = si
        guards = []
        for i in hold:
            g = [r[3] for r in X[i] if r[0] == 'S' and r[1] > 0 and r[2] == d]
            if len(g) != 1:
                return splits, owner, False, 'alternative with %d guards' % len(g)
            guards.append(g[0])
        for g, h in itertools.combinations(guards, 2):
            if unifiable(g, h):
                return splits, owner, False, 'unifiable guards'
        profs = set()
        for i in hold:
            prof = tuple(sorted(((r[2], r[1]) for r in X[i] if r[0] == 'S')))
            profs.add(prof)
        if len(profs) > 1:
            return splits, owner, False, 'uneven split'
    return splits, owner, True, ''


def dualD(r1, r2):
    """ES2022 duality: opposite signs, same site, unifiable payloads (renamed apart)."""
    return (r1[0] == 'S' and r2[0] == 'S' and r1[1] == -r2[1] and r1[2] == r2[2]
            and unifiable(r1[3], r2[3]))


def dualC(r1, r2, TY):
    """typed duality D_c."""
    if not (r1[0] == 'S' and r2[0] == 'S' and r1[1] == -r2[1] and r1[2] == r2[2]):
        return False
    if r1[2] in TY:
        return True
    return unifiable(r1[3], r2[3])


def universe_ok(M, T, TY, typing=True):
    """M (+) T in U_c: typing, per-side split shape, H3_c on the skeleton. Returns (ok, why, info)."""
    if typing and not (typed(M, TY) and typed(T, TY)):
        return False, 'untyped', None
    X = list(M) + list(T)
    nM = len(M)
    sM, oM, okM, whyM = find_splits(M, TY)
    if not okM:
        return False, 'member split: ' + whyM, None
    sT, oT, okT, whyT = find_splits(T, TY)
    if not okT:
        return False, 'test split: ' + whyT, None
    # skeleton vertices: ('S', side, split index) or ('*', star index in X)
    vert_of = {}
    for i in range(len(X)):
        if i < nM and i in oM:
            vert_of[i] = ('S', 0, oM[i])
        elif i >= nM and (i - nM) in oT:
            vert_of[i] = ('S', 1, oT[i - nM])
        else:
            vert_of[i] = ('*', i)
    # skeleton rays: key (vertex, port); a bundle's port is (site, sign); a plain star's port is p
    skr = {}
    for i, st in enumerate(X):
        v = vert_of[i]
        for p, r in enumerate(st):
            if r[0] != 'S':
                continue
            port = (r[2], r[1]) if v[0] == 'S' else p
            skr.setdefault((v, port), []).append((i, p))
    keys = list(skr)
    partners = {k: [] for k in keys}
    for a, b in itertools.combinations(keys, 2):
        if any(dualC(X[i][p], X[j][q], TY) for (i, p) in skr[a] for (j, q) in skr[b]):
            partners[a].append(b)
            partners[b].append(a)
    for k in keys:
        if len(partners[k]) > 1:
            return False, 'H3_c: skeleton ray with %d partners' % len(partners[k]), None
    # a ray meets each alternative of a partner split at most once
    alts = {}
    for i, v in vert_of.items():
        if v[0] == 'S':
            alts.setdefault(v, []).append(i)
    for i, st in enumerate(X):
        for p, r in enumerate(st):
            if r[0] != 'S':
                continue
            for v, members in alts.items():
                for j in members:
                    if j == i:
                        continue
                    cnt = sum(1 for q, r2 in enumerate(X[j]) if dualC(r, r2, TY))
                    if cnt > 1:
                        return False, 'H3_c: a ray meets an alternative twice', None
    return True, '', (vert_of, skr, partners)


# ---------------------------------------------------------------- diagrams --------------------
def _canon(labels, ports, links):
    """canonical code of a connected port graph: labels[v] vertex label, ports[v] = ordered list of
    (port label, port id), links (v,pid)->(w,qid). Min over roots of the BFS numbering."""
    n = len(labels)
    best = None
    plab = [dict((pid, lab) for lab, pid in ports[v]) for v in range(n)]
    for root in range(n):
        num = {root: 0}
        order = [root]
        k = 0
        while k < len(order):
            v = order[k]
            k += 1
            for lab, pid in ports[v]:
                if (v, pid) in links:
                    w = links[(v, pid)][0]
                    if w not in num:
                        num[w] = len(order)
                        order.append(w)
        if len(order) != n:
            return None
        ed = []
        for (v, p), (w, q) in links.items():
            a = (num[v], plab[v][p])
            b = (num[w], plab[w][q])
            if a <= b:
                ed.append((a, b))
        code = (tuple(labels[v] for v in order), tuple(sorted(ed)))
        if best is None or code < best:
            best = code
    return best


def _exact_code(X, verts, links):
    labels = [verts[v] for v in range(len(verts))]
    ports = [[(p, p) for p in range(len(X[verts[v]])) if X[verts[v]][p][0] == 'S'] for v in range(len(verts))]
    return _canon(labels, ports, links)


def _eqs(X, verts, links):
    out = []
    for (v, p), (w, q) in links.items():
        if (v, p) < (w, q):
            out.append((tag(pl(X[verts[v]][p]), v), tag(pl(X[verts[w]][q]), w)))
    return out


def diagrams(X, dual, VB=10, keep_incorrect=False):
    """all correct saturated diagrams of X (up to isomorphism) under the duality dual(r1, r2).
    Returns (list of (verts, links), overflow flag)."""
    P = {}
    for i, st in enumerate(X):
        for p, r in enumerate(st):
            if r[0] != 'S':
                continue
            P[(i, p)] = [(j, q) for j, st2 in enumerate(X) for q, r2 in enumerate(st2)
                         if (j, q) != (i, p) and dual(r, r2)]
    seen = set()
    stack = []
    for i in range(len(X)):
        d = ((i,), {})
        c = _exact_code(X, *d)
        if c not in seen:
            seen.add(c)
            stack.append(d)
    found = []
    overflow = False
    while stack:
        verts, links = stack.pop()
        if not keep_incorrect and unify(_eqs(X, verts, links)) is None:
            continue
        opens = [(v, p) for v in range(len(verts)) for p in range(len(X[verts[v]]))
                 if X[verts[v]][p][0] == 'S' and (v, p) not in links and P[(verts[v], p)]]
        if not opens:
            found.append((verts, links))
            continue
        v, p = opens[0]
        for (j, q) in P[(verts[v], p)]:
            for w in range(len(verts)):
                if verts[w] == j and (w, q) not in links and (w, q) != (v, p):
                    nl = dict(links)
                    nl[(v, p)] = (w, q)
                    nl[(w, q)] = (v, p)
                    c = _exact_code(X, verts, nl)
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
            c = _exact_code(X, nv, nl)
            if c not in seen:
                seen.add(c)
                stack.append((nv, nl))
    return found, overflow


def is_cyclic(verts, links):
    return len(links) // 2 >= len(verts)


def shadow_code(X, vert_of, verts, links):
    labels = []
    ports = []
    for v in range(len(verts)):
        i = verts[v]
        sv = vert_of[i]
        labels.append(sv)
        st = X[i]
        pp = []
        rank = {}
        for p, r in enumerate(st):
            if r[0] != 'S':
                continue
            if sv[0] == 'S':
                key = (r[2], r[1])
                k = rank.get(key, 0)
                rank[key] = k + 1
                pp.append(((r[2], r[1], k), p))
            else:
                pp.append(((p,), p))
        pp.sort()
        ports.append(pp)
    return _canon(labels, ports, links)


def verdict(M, T, TY, VB=10, typing=True, detail=False):
    """P_sh: 'pass' | 'fail' | 'overflow'. With detail, also a dict."""
    ok, why, info = universe_ok(M, T, TY, typing=typing)
    if not ok:
        return ('fail', {'why': why}) if detail else 'fail'
    vert_of = info[0]
    X = list(M) + list(T)
    ds, ovf = diagrams(X, lambda r1, r2: dualC(r1, r2, TY), VB)
    if any(is_cyclic(v, l) for v, l in ds):
        return ('fail', {'why': 'inf', 'ndiag': len(ds)}) if detail else 'fail'
    shadows = set(shadow_code(X, vert_of, v, l) for v, l in ds)
    if len(shadows) >= 2:
        return ('fail', {'why': '%d classes' % len(shadows), 'ndiag': len(ds)}) if detail else 'fail'
    if ovf:
        return ('overflow', {'why': 'overflow', 'ndiag': len(ds)}) if detail else 'overflow'
    v = 'pass' if len(shadows) == 1 else 'fail'
    return (v, {'why': '%d classes' % len(shadows), 'ndiag': len(ds)}) if detail else v


# ---------------------------------------------------------------- execution and the wired cut -
_fresh = itertools.count()


def canon_star(st):
    """rename a star's variables in order of occurrence (sorts kept)"""
    m = {}
    k = next(_fresh)
    for r in st:
        for n, ss in sorted(tvars(pl(r)).items(), key=lambda kv: repr(kv[0])):
            pass
    out = []
    for r in st:
        def go(t):
            if t[0] == 'V':
                if t[1] not in m:
                    m[t[1]] = ('V', 'e%d_%d' % (k, len(m)), t[2])
                return m[t[1]]
            return ('F', t[1], tuple(go(x) for x in t[2]))
        out.append(('S', r[1], r[2], go(r[3])) if r[0] == 'S' else ('P', go(r[1])))
    return out


def freeze_payload(site, t):
    """R00's freezing: a site ray at a cut site becomes a plain ray site(u); the payload u is kept.
    We keep ('P', u): its sorting is then VH's sorting of pads (u must be an R00 payload)."""
    return ('P', t)


def execute(X, cut_sites=(), VB=12, dual=None):
    """ES2022 execution: actualisations of the correct saturated diagrams (duality D unless given).
    Returns dict(stars, overflow, infinite, ndiag, frozen)."""
    if dual is None:
        dual = dualD
    ds, ovf = diagrams(X, dual, VB)
    inf = any(is_cyclic(v, l) for v, l in ds)
    out = []
    frozen = 0
    for verts, links in ds:
        b = unify(_eqs(X, verts, links))
        st = []
        for v, i in enumerate(verts):
            for p, r in enumerate(X[i]):
                if (v, p) in links:
                    continue
                t = resolve(tag(pl(r), v), b)
                if r[0] == 'S' and r[2] in cut_sites:
                    frozen += 1
                    st.append(freeze_payload(r[2], t))
                elif r[0] == 'S':
                    st.append(('S', r[1], r[2], t))
                else:
                    st.append(('P', t))
        out.append(canon_star(st))
    return dict(stars=out, overflow=ovf, infinite=inf, ndiag=len(ds), frozen=frozen)


def relabel(X, mp):
    return [[('S', r[1], mp.get(r[2], r[2]), r[3]) if r[0] == 'S' else r for r in st] for st in X]


_cutn = itertools.count()


def wired_cut(Fc, Gc, pairs, VB=12):
    """R00's wired cut: F's output sites -> c_k, G's input sites -> d_k, K_k = [+c_k(z), -d_k(z)],
    ES2022 execution, leftover cut rays frozen. pairs = [(F site, G site, sort)]."""
    n = next(_cutn)
    mf, mg, K, cs = {}, {}, [], set()
    for k, (fs, gs, s) in enumerate(pairs):
        c, d = '#c%d_%d' % (n, k), '#d%d_%d' % (n, k)
        mf[fs], mg[gs] = c, d
        cs |= {c, d}
        z = V('z', s)
        K.append([ray(+1, c, z), ray(-1, d, z)])
    X = relabel(Fc, mf) + K + relabel(Gc, mg)
    return execute(X, cut_sites=cs, VB=VB)


# ---------------------------------------------------------------- constructions ---------------
def delta(A, i='i', o0='o0', o1='o1'):
    x = V('x', A)
    return [[ray(+1, i, x), ray(-1, o0, x), ray(-1, o1, x)]]


def Diag(A, i='i', o='o'):
    x = V('x', A)
    return [[ray(+1, i, x), ray(-1, o, pair(x, x))]]


def eps(A, i='i'):
    return [[ray(+1, i, V('x', A))]]


def par2(f, a='i', b='o'):
    """f par f: copies at (i0 -> o0) and (i1 -> o1); stars keep local variables."""
    return relabel(f, {a: 'i0', b: 'o0'}) + relabel(f, {a: 'i1', b: 'o1'})


def proj(A, k):
    x, y = V('x', A), V('y', A)
    return [[ray(+1, 'i', pair(x, y)), ray(-1, 'o', x if k == 1 else y)]]


def rc(pairs_, pads=None):
    """the R_c-shaped candidate [+i(g), -o(t)] (+ optional pads per star)."""
    out = []
    for n, (g, t) in enumerate(pairs_):
        st = [ray(+1, 'i', g), ray(-1, 'o', t)]
        if pads and pads[n]:
            st = st + [pad(u) for u in pads[n]]
        out.append(st)
    return out


def guard_of(st, site='i'):
    g = [r[3] for r in st if r[0] == 'S' and r[1] > 0 and r[2] == site]
    return g[0] if len(g) == 1 else None


def outs_of(st, site):
    return [r[3] for r in st if r[0] == 'S' and r[1] < 0 and r[2] == site]


def joint_refinement(g, h, keep_pads=False):
    out = []
    for s in g:
        for t in h:
            s2 = [(r if r[0] == 'P' else r) for r in s]
            ta = [('S', r[1], r[2], tag(r[3], 'R')) if r[0] == 'S' else ('P', tag(r[1], 'R')) for r in t]
            sa = [('S', r[1], r[2], tag(r[3], 'L')) if r[0] == 'S' else ('P', tag(r[1], 'L')) for r in s2]
            b = unify([(guard_of(sa), guard_of(ta))])
            if b is None:
                continue
            st = [ray(+1, 'i', resolve(guard_of(sa), b)),
                  ray(-1, 'o', pair(resolve(outs_of(sa, 'o')[0], b), resolve(outs_of(ta, 'o')[0], b)))]
            if keep_pads:
                st += [('P', resolve(r[1], b)) for r in sa + ta if r[0] == 'P']
            out.append(canon_star(st))
    return out


def compose(g, f, B, VB=12):
    """g o f along f's o and g's i."""
    return wired_cut(f, g, [('o', 'i', B)], VB)


def times2(f, A, keep_pads=False):
    r1 = compose(f, proj(A, 1), A)
    r2 = compose(f, proj(A, 2), A)
    assert not (r1['overflow'] or r2['overflow'] or r1['infinite'] or r2['infinite'] or r1['frozen'] or r2['frozen'])
    return joint_refinement(r1['stars'], r2['stars'], keep_pads)


def copy_par(f, A, B, VB=12):
    L = wired_cut(f, delta(B), [('o', 'i', B)], VB)
    R = wired_cut(delta(A, 'i', 'c0', 'c1'), par2(f), [('c0', 'i0', A), ('c1', 'i1', A)], VB)
    return L, R


def copy_times(f, A, B, VB=12, keep_pads=False):
    L = wired_cut(f, Diag(B), [('o', 'i', B)], VB)
    R = wired_cut(Diag(A), times2(f, A, keep_pads), [('o', 'i', Prod(A, A))], VB)
    return L, R


def discard(f, B, VB=12):
    return wired_cut(f, eps(B), [('o', 'i', B)], VB)


# ---------------------------------------------------------------- ~ps ------------------------
def canon_ps(X):
    """up to renaming (per star) and ray order; pads counted (R00's ~ps keeps plain rays)."""
    def cst(st):
        best = None
        rays = list(st)
        for perm in itertools.permutations(range(len(rays))):
            ren = {}

            def ct(t):
                if t[0] == 'V':
                    if t[1] not in ren:
                        ren[t[1]] = len(ren)
                    return ('V', ren[t[1]], repr(t[2]))
                return (t[1], tuple(ct(x) for x in t[2]))
            enc = tuple(((r[1], r[2], ct(r[3])) if r[0] == 'S' else ('P', ct(r[1]))) for r in (rays[k] for k in perm))
            enc = tuple(sorted(enc, key=repr)) if False else enc
            if best is None or repr(enc) < repr(best):
                best = enc
        return repr(best)
    return tuple(sorted(cst(st) for st in X))


def strip_pads(X):
    return [[r for r in st if r[0] == 'S'] for st in X]


# ---------------------------------------------------------------- relations ------------------
def graph_rel(f, A, out_sites=('o',), in_site='i'):
    """R_f from the syntax: closed c -> frozenset of closed output tuples (the alternative whose guard
    matches c, its outputs under the matcher, all closed instances jointly)."""
    R = {}
    for c in values(A):
        hits = []
        for st in f:
            g = guard_of(st, in_site)
            if g is None:
                continue
            m = match(g, c)
            if m is not None:
                hits.append((st, m))
        if len(hits) > 1:
            raise ValueError('overlapping guards')
        if not hits:
            R[c] = frozenset()
            continue
        st, m = hits[0]
        tup = [subst(outs_of(st, s)[0], m) for s in out_sites]
        R[c] = frozenset(t[2] for t in joint_instances(tup))
    return R
