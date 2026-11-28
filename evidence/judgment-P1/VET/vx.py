"""VET's independent executor for R_c+ extended by the sort 0 (#58, C3, review 32 P2).  Evidence only.

Written from the definitions (H's report par. 1.2, VH's repairs, TFa's brief), not from the agents' code:
  * terms with nested sorts; sorts '1', '0', ('+', A, B), ('x', A, B); Z2 / Z1 switch;
  * rays: ('s', sign, site, term) at a site, ('d', term) a pad (plain, inert, never dual);
  * typing: payload in T_tau at case-typed sites, R00 terms elsewhere, one sort per variable name in a
    star; pads either exempt or R00-sorted (VH's pad sorting);
  * typed duality at case-typed sites (opposite sign, same site); unification-based at other sites;
  * splits per side (stars of one side holding a + ray at a case-typed site, >= 2 of them), with the
    shape clauses; labelled bundles (GC's U_c^nd) as explicit splits; H3_c on the skeleton;
  * diagrams: connected, ray-injective multigraphs of star occurrences (loops allowed), linked along
    dual rays; saturated = no free ray has a dual in the union; correct = the unification problem is
    solvable; enumeration up to isomorphism (DFS port-order canonical forms, min over roots), with a
    vertex bound VB.  A correct saturated diagram with a cycle -> infinitely many classes (P1);
  * P_sh: one class up to shadows (alternatives replaced by their split, linked rays by their bundle),
    with finitely many classes, and the union in U_c;
  * execution of a wired cut (K = [+c(z), -d(z)], z : B), with three treatments of a free ray at a cut
    site: 'conceal' (Ex0: the diagram is dropped), 'freeze' (R00: the ray becomes a pad), and labels
    (Ex_sl: one labelled bundle per shadow class, all classes or classes of >= 2 diagrams);
  * Resolution B's pre-concealing of a union at given internal sites.
Unification is my own (recursive, triangular substitution with occurs check).
"""
import itertools

# ----------------------------------------------------------------- sorts and terms --------------
ONE = '1'
ZERO = '0'


def S(a, b):
    return ('+', a, b)


def P(a, b):
    return ('x', a, b)


TWO = S(ONE, ONE)
THREE = S(TWO, ONE)

UNIT = ('k', 'u', ())
LC = ('k', 'L', ())          # an R00 constant, for pads


def V(name, sort):
    return ('v', name, sort)


def inl(t):
    return ('k', 'inl', (t,))


def inr(t):
    return ('k', 'inr', (t,))


def pair(a, b):
    return ('k', 'pair', (a, b))


A_ = inl(UNIT)
B_ = inr(UNIT)
GENH = {'u', 'inl', 'inr', 'pair'}

_vals = {}


def vals(s):
    """closed values of a generated sort"""
    if s in _vals:
        return _vals[s]
    if s == ONE:
        r = [UNIT]
    elif s == ZERO:
        r = []
    elif s[0] == '+':
        r = [inl(x) for x in vals(s[1])] + [inr(y) for y in vals(s[2])]
    else:
        r = [pair(x, y) for x in vals(s[1]) for y in vals(s[2])]
    _vals[s] = r
    return r


def inhab(s):
    return len(vals(s)) > 0


def sname(s):
    if s is None:
        return 'R'
    if s == ONE:
        return '1'
    if s == ZERO:
        return '0'
    if s == TWO:
        return '2'
    if s == THREE:
        return '3'
    return '(%s%s%s)' % (sname(s[1]), s[0], sname(s[2]))


def tstr(t):
    if t[0] == 'v':
        return str(t[1]) if not isinstance(t[1], tuple) else 'v%s' % (t[1],)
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
    if r[0] == 'd':
        return 'pad(%s)' % tstr(r[1])
    return '%s%s(%s)' % ('+' if r[1] > 0 else '-', r[2], tstr(r[3]))


def cstr(X):
    if not X:
        return '(empty)'
    return ' + '.join('[' + ', '.join(rstr(r) for r in st) + ']' for st in X)


def payload(r):
    return r[1] if r[0] == 'd' else r[3]


def tvars(t, out=None):
    if out is None:
        out = []
    if t[0] == 'v':
        if (t[1], t[2]) not in out:
            out.append((t[1], t[2]))
    else:
        for a in t[2]:
            tvars(a, out)
    return out


def in_T(t, s, z2=True):
    if t[0] == 'v':
        return t[2] == s and (inhab(s) or not z2)
    if s == ONE:
        return t == UNIT
    if s == ZERO or s is None:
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


def r00(t):
    if t[0] == 'v':
        return t[2] is None
    if t[1] in GENH:
        return False
    return all(r00(a) for a in t[2])

# ----------------------------------------------------------------- unification ----------------
# variables inside diagrams are tagged: ('v', (vertex, name), sort)


def tag(t, v):
    if t[0] == 'v':
        return ('v', (v, t[1]), t[2])
    return ('k', t[1], tuple(tag(a, v) for a in t[2]))


def walk(t, sub):
    while t[0] == 'v' and t[1] in sub:
        t = sub[t[1]]
    return t


def occurs(n, t, sub):
    t = walk(t, sub)
    if t[0] == 'v':
        return t[1] == n
    return any(occurs(n, a, sub) for a in t[2])


def unify1(a, b, sub):
    a, b = walk(a, sub), walk(b, sub)
    if a[0] == 'v' and b[0] == 'v' and a[1] == b[1]:
        return True
    if a[0] == 'v':
        if occurs(a[1], b, sub):
            return False
        sub[a[1]] = b
        return True
    if b[0] == 'v':
        return unify1(b, a, sub)
    if a[1] != b[1] or len(a[2]) != len(b[2]):
        return False
    for x, y in zip(a[2], b[2]):
        if not unify1(x, y, sub):
            return False
    return True


def mgu(eqs):
    sub = {}
    for a, b in eqs:
        if not unify1(a, b, sub):
            return None
    return sub


def apply(t, sub):
    t = walk(t, sub)
    if t[0] == 'v':
        return t
    return ('k', t[1], tuple(apply(a, sub) for a in t[2]))


def unifiable(a, b):
    return mgu([(tag(a, 'L'), tag(b, 'R'))]) is not None

# ----------------------------------------------------------------- typing ----------------------


def typed(X, TY, z2=True, pads='r00'):
    for st in X:
        srt = {}
        for r in st:
            if r[0] == 'd' and pads == 'exempt':
                continue
            for n, s in tvars(payload(r)):
                srt.setdefault(n, set()).add(s)
        if any(len(v) > 1 for v in srt.values()):
            return False
        for r in st:
            if r[0] == 's':
                if r[2] in TY:
                    if not in_T(r[3], TY[r[2]], z2):
                        return False
                elif not r00(r[3]):
                    return False
            else:
                if pads == 'r00' and not r00(r[1]):
                    return False
    return True

# ----------------------------------------------------------------- duality, splits, H3_c ---------


def is_dual(r1, r2, TY):
    if r1[0] != 's' or r2[0] != 's':
        return False
    if r1[1] != -r2[1] or r1[2] != r2[2]:
        return False
    if r1[2] in TY:
        return True
    return unifiable(r1[3], r2[3])


def partners(X, TY):
    refs = [(i, p) for i in range(len(X)) for p in range(len(X[i]))]
    Pt = {}
    for a in refs:
        Pt[a] = [b for b in refs if b != a and is_dual(X[a[0]][a[1]], X[b[0]][b[1]], TY)]
    return Pt


def splits(X, sides, TY, labels=None):
    """returns (alt: star -> vertex key, ok, why).  Labelled stars form explicit bundles (GC); the
    other stars of a side holding a + ray at a case-typed site d form a split at d when >= 2."""
    alt = {}
    if labels is not None:
        groups = {}
        for i, l in enumerate(labels):
            if l is not None:
                groups.setdefault(l, []).append(i)
        for l, members in groups.items():
            profs = {tuple(sorted((r[2], r[1]) for r in X[i] if r[0] == 's')) for i in members}
            if len(profs) != 1:
                return alt, False, 'non-uniform labelled bundle'
            for i in members:
                alt[i] = ('L', l)
    hold = {}
    for i, st in enumerate(X):
        if i in alt:
            continue
        for d in sorted({r[2] for r in st if r[0] == 's' and r[1] == 1 and r[2] in TY}):
            hold.setdefault((sides[i], d), []).append(i)
    for key in sorted(hold):
        stars = hold[key]
        if len(stars) < 2:
            continue
        d = key[1]
        for i in stars:
            if i in alt:
                return alt, False, 'star in two splits'
            alt[i] = ('S',) + key
        gs = []
        for i in stars:
            g = [r[3] for r in X[i] if r[0] == 's' and r[1] == 1 and r[2] == d]
            if len(g) != 1:
                return alt, False, 'two guards'
            gs.append(g[0])
        for g1, g2 in itertools.combinations(gs, 2):
            if unifiable(g1, g2):
                return alt, False, 'unifiable guards'
        profs = {tuple(sorted((r[2], r[1]) for r in X[i] if r[0] == 's')) for i in stars}
        if len(profs) != 1:
            return alt, False, 'uneven split'
    return alt, True, ''


def port(alt, X, i, p):
    r = X[i][p]
    if i in alt:
        return ('B', alt[i], r[2], r[1])
    return ('R', i, p)


def h3c(X, sides, TY, Pt, labels=None):
    alt, ok, why = splits(X, sides, TY, labels)
    if not ok:
        return alt, False, why
    part = {}
    for (i, p), ps in Pt.items():
        if len({j for j, _ in ps}) != len(ps):
            return alt, False, 'ray meets a star twice'
        if not ps:
            continue
        k = port(alt, X, i, p)
        for (j, q) in ps:
            part.setdefault(k, set()).add(port(alt, X, j, q))
    for k, v in part.items():
        if len(v) > 1:
            return alt, False, 'two skeleton partners'
    return alt, True, ''

# ----------------------------------------------------------------- diagrams --------------------


def canon(X, verts, links):
    """exact isomorphism code of a connected diagram: DFS in port order from each root, min."""
    best = None
    n = len(verts)
    for root in range(n):
        num = {root: 0}
        order = [root]
        stack = [root]
        # iterative DFS, ports in index order
        def visit(v):
            for p in range(len(X[verts[v]])):
                if (v, p) in links:
                    w = links[(v, p)][0]
                    if w not in num:
                        num[w] = len(order)
                        order.append(w)
                        visit(w)
        visit(root)
        if len(order) != n:
            return None
        lab = tuple(verts[v] for v in order)
        ed = sorted({tuple(sorted([(num[v], p), (num[w], q)])) for (v, p), (w, q) in links.items()})
        code = (lab, tuple(ed))
        if best is None or code < best:
            best = code
    return best


def eqs_of(X, verts, links):
    out = []
    for (v, p), (w, q) in links.items():
        if (v, p) < (w, q):
            out.append((tag(payload(X[verts[v]][p]), v), tag(payload(X[verts[w]][q]), w)))
    return out


def diagrams(X, Pt, VB=10):
    """all correct saturated diagrams up to isomorphism.  Returns (list, cyclic_found, overflow).
    The search stops at the first correct saturated cyclic diagram (P1)."""
    seen = set()
    todo = []
    for i in range(len(X)):
        d = ((i,), {})
        c = canon(X, *d)
        if c not in seen:
            seen.add(c)
            todo.append(d)
    out = []
    overflow = False
    while todo:
        verts, links = todo.pop()
        if mgu(eqs_of(X, verts, links)) is None:
            continue
        openr = None
        for v in range(len(verts)):
            for p in range(len(X[verts[v]])):
                if (v, p) not in links and Pt[(verts[v], p)]:
                    openr = (v, p)
                    break
            if openr:
                break
        if openr is None:
            if len(links) // 2 >= len(verts):
                return out, True, overflow
            out.append((verts, links))
            continue
        v, p = openr
        for (j, q) in Pt[(verts[v], p)]:
            for w in range(len(verts)):
                if verts[w] == j and (w, q) not in links and (w, q) != (v, p):
                    nl = dict(links)
                    nl[(v, p)] = (w, q)
                    nl[(w, q)] = (v, p)
                    c = canon(X, verts, nl)
                    if c not in seen:
                        seen.add(c)
                        todo.append((verts, nl))
            if len(verts) >= VB:
                overflow = True
                continue
            nv = verts + (j,)
            nl = dict(links)
            nl[(v, p)] = (len(verts), q)
            nl[(len(verts), q)] = (v, p)
            c = canon(X, nv, nl)
            if c not in seen:
                seen.add(c)
                todo.append((nv, nl))
    return out, False, overflow


def shadow(X, alt, verts, links):
    """shadow code: alternatives labelled by their vertex key, their linked rays by the bundle
    (site, sign); other stars by their index and port.  Min over roots and over orders of tied
    ports."""
    def vl(i):
        return ('A',) + tuple(map(str, alt[i])) if i in alt else ('S', i)

    def pl(i, p):
        r = X[i][p]
        if i in alt:
            return ('b', r[2], r[1])
        return ('p', p)
    n = len(verts)
    best = None
    for root in range(n):
        states = [({root: 0}, [root], 0)]
        while states:
            num, order, k = states.pop()
            if k == len(order):
                if len(order) != n:
                    continue
                lab = tuple(vl(verts[v]) for v in order)
                # one entry per link, with multiplicity (parallel links between bundles)
                edl = []
                for (v, p), (w, q) in links.items():
                    if (v, p) < (w, q):
                        a = (num[v], pl(verts[v], p))
                        b = (num[w], pl(verts[w], q))
                        edl.append((a, b) if a <= b else (b, a))
                code = (lab, tuple(sorted(edl)))
                if best is None or code < best:
                    best = code
                continue
            v = order[k]
            ps = [p for p in range(len(X[verts[v]])) if (v, p) in links]
            grp = {}
            for p in ps:
                grp.setdefault(pl(verts[v], p), []).append(p)
            keys = sorted(grp)
            for choice in itertools.product(*[list(itertools.permutations(grp[g])) for g in keys]):
                num2 = dict(num)
                order2 = list(order)
                for g in choice:
                    for p in g:
                        w = links[(v, p)][0]
                        if w not in num2:
                            num2[w] = len(order2)
                            order2.append(w)
                states.append((num2, order2, k + 1))
    return best

# ----------------------------------------------------------------- the pole --------------------


STATS = {"verdicts": 0}


def verdict(M, T, TY, VB=10, z2=True, pads='r00', labels=None, typing=True, conceal_at=None,
            detail=False):
    """P_sh.  M and T: lists of stars.  labels: per-star labels of M + T (or None).
    conceal_at: a set of internal case-typed sites for Resolution B's pre-concealing."""
    X = [tuple(s) for s in M] + [tuple(s) for s in T]
    sides = [0] * len(M) + [1] * len(T)
    labs = list(labels) if labels is not None else None
    info = {}

    def out(v):
        info['v'] = v
        STATS['verdicts'] += 1
        STATS[v] = STATS.get(v, 0) + 1
        return (v, info) if detail else v
    if typing and not typed(X, TY, z2, pads):
        return out('untyped')
    if conceal_at:
        keep = conceal_indices(X, conceal_at, TY)
        X = [X[i] for i in keep]
        sides = [sides[i] for i in keep]
        if labs is not None:
            labs = [labs[i] for i in keep]
    Pt = partners(X, TY)
    alt, ok, why = h3c(X, sides, TY, Pt, labs)
    if not ok:
        info['why'] = why
        return out('h3c')
    ds, cyc, ovf = diagrams(X, Pt, VB)
    if cyc:
        return out('inf')
    sh = {shadow(X, alt, *d) for d in ds}
    info['classes'] = len(sh)
    info['ovf'] = ovf
    if len(sh) >= 2:
        return out('fail')
    if ovf:
        return out('overflow')
    return out('pass' if len(sh) == 1 else 'fail')


def conceal_indices(X, internal, TY):
    cur = list(range(len(X)))
    while True:
        sg = {}
        for i in cur:
            for r in X[i]:
                if r[0] == 's' and r[2] in internal and r[2] in TY:
                    sg.setdefault(r[2], set()).add(r[1])
        keep = [i for i in cur
                if not any(r[0] == 's' and r[2] in internal and r[2] in TY and -r[1] not in sg[r[2]]
                           for r in X[i])]
        if len(keep) == len(cur):
            return keep
        cur = keep

# ----------------------------------------------------------------- execution -------------------


def freshen(st):
    m = {}

    def ren(t):
        if t[0] == 'v':
            if t[1] not in m:
                m[t[1]] = ('v', 'u%d' % len(m), t[2])
            return m[t[1]]
        return ('k', t[1], tuple(ren(a) for a in t[2]))
    return tuple(('d', ren(r[1])) if r[0] == 'd' else ('s', r[1], r[2], ren(r[3])) for r in st)


class Undefined(Exception):
    pass


def execute(X, TY, cut, mode='conceal', label=None, sides=None, VB=12, labels_in=None):
    """Ex of the union X at the cut sites.  mode: 'conceal' | 'freeze'.  label: None (plain Ex),
    'all' (one labelled bundle per shadow class) or 'multi' (classes of >= 2 diagrams).  Returns a
    list of (star, label)."""
    X = [tuple(s) for s in X]
    Pt = partners(X, TY)
    ds, cyc, ovf = diagrams(X, Pt, VB)
    if cyc or ovf:
        raise Undefined('cyclic' if cyc else 'overflow')
    alt = {}
    if label:
        sd = sides if sides is not None else [0] * len(X)
        alt, ok, why = h3c(X, sd, TY, Pt, labels_in)
        if not ok:
            raise Undefined('cut union outside U_c: ' + why)
    groups = {}
    order = []
    stats = {'diagrams': len(ds), 'concealed': 0, 'frozen': 0}
    for verts, links in ds:
        sub = mgu(eqs_of(X, verts, links))
        st = []
        drop = False
        for v in range(len(verts)):
            for p, r in enumerate(X[verts[v]]):
                if (v, p) in links:
                    continue
                if r[0] == 's' and r[2] in cut:
                    if mode == 'conceal':
                        drop = True
                    else:
                        stats['frozen'] += 1
                        st.append(('d', apply(tag(r[3], v), sub)))
                    continue
                if r[0] == 'd':
                    st.append(('d', apply(tag(r[1], v), sub)))
                else:
                    st.append(('s', r[1], r[2], apply(tag(r[3], v), sub)))
        if drop:
            stats['concealed'] += 1
            continue
        key = shadow(X, alt, verts, links) if label else len(order)
        if key not in groups:
            groups[key] = []
            order.append(key)
        groups[key].append(freshen(st))
    res = []
    for n, key in enumerate(order):
        g = groups[key]
        lab = None
        if label == 'all' or (label == 'multi' and len(g) >= 2):
            lab = 'L%d_%d' % (id(groups) % 100000, n)
        res.extend((s, lab) for s in g)
    return res, stats


def rename_site(X, a, b):
    return [tuple(('s', r[1], b if r[2] == a else r[2], r[3]) if r[0] == 's' else r for r in st) for st in X]


def compose(g, f, A, B, C, mode='conceal', label=None, wire0='empty', VB=12, fl=None, gl=None):
    """g o f for f at {p: A, q: B} and g at {p: B, q: C}.  f, g: lists of stars; fl, gl: their
    labels (or None).  wire0: at an uninhabited B, 'empty' (S4) or 'exempt' (a wire whose variable
    ignores Z2).  Returns (list of (star, label), stats)."""
    f0 = [tuple(s) for s in f]
    g0 = [tuple(s) for s in g]
    fl = list(fl) if fl is not None else [None] * len(f0)
    gl = list(gl) if gl is not None else [None] * len(g0)
    fr = rename_site(f0, 'q', 'c')
    gr = rename_site(g0, 'p', 'd')
    TY = {'p': A, 'c': B, 'd': B, 'q': C}
    K = []
    if inhab(B) or wire0 == 'exempt':
        z = V('zK', B)
        K = [(('s', 1, 'c', z), ('s', -1, 'd', z))]
    X = fr + K + gr
    sides = ['f'] * len(fr) + ['K'] * len(K) + ['g'] * len(gr)
    labs = fl + [None] * len(K) + gl
    li = labs if any(l is not None for l in labs) else None
    return execute(X, TY, ('c', 'd'), mode=mode, label=label, sides=sides, VB=VB, labels_in=li)


def stars(R):
    return [s for s, _ in R]


def labs_of(R):
    return [l for _, l in R]


def canon_star(st):
    best = None
    rs = list(st)
    for perm in itertools.permutations(range(len(rs))):
        m = {}
        enc = []
        for i in perm:
            r = rs[i]
            def ct(t):
                if t[0] == 'v':
                    if t[1] not in m:
                        m[t[1]] = len(m)
                    return ('v', m[t[1]], sname(t[2]))
                return ('k', t[1], tuple(ct(a) for a in t[2]))
            enc.append(('d', ct(r[1])) if r[0] == 'd' else ('s', r[1], r[2], ct(r[3])))
        enc = tuple(enc)
        if best is None or enc < best:
            best = enc
    return best


def ps_form(R):
    """~ps: multiset of bundles (labelled classes; unlabelled stars as singletons)."""
    groups = {}
    for k, (s, l) in enumerate(R):
        groups.setdefault(('L', l) if l is not None else ('F', k), []).append(canon_star(s))
    return tuple(sorted(tuple(sorted(g)) for g in groups.values()))

# ----------------------------------------------------------------- arrows and helpers ------------


def st(guard, out):
    return (('s', 1, 'p', guard), ('s', -1, 'q', out))


def arrow(pairs):
    return [st(g, t) for g, t in pairs]


def ident(s):
    return arrow([(V('x', s), V('x', s))]) if inhab(s) else []


def eta(s):
    return arrow([(c, c) for c in vals(s)])


def const(sin, c):
    return arrow([(V('x', sin), c)]) if inhab(sin) else []


def graph(f):
    out = set()
    for s in f:
        g = [r[3] for r in s if r[0] == 's' and r[1] == 1 and r[2] == 'p']
        t = [r[3] for r in s if r[0] == 's' and r[1] == -1 and r[2] == 'q']
        if len(g) != 1 or len(t) != 1:
            raise ValueError('not R_c-shaped')
        vs = tvars(g[0], tvars(t[0]))
        for combo in itertools.product(*[vals(sr) for _, sr in vs]):
            sub = {('L', n): c for (n, _), c in zip(vs, combo)}
            out.add((tstr(apply(tag(g[0], 'L'), sub)), tstr(apply(tag(t[0], 'L'), sub))))
    return frozenset(out)


def is_RA(f, A, B):
    if not typed(f, {'p': A, 'q': B}):
        return False
    gs = []
    for s in f:
        if len(s) != 2:
            return False
        g = [r for r in s if r[0] == 's' and r[1] == 1 and r[2] == 'p']
        t = [r for r in s if r[0] == 's' and r[1] == -1 and r[2] == 'q']
        if len(g) != 1 or len(t) != 1:
            return False
        if not {n for n, _ in tvars(t[0][3])} <= {n for n, _ in tvars(g[0][3])}:
            return False
        gs.append(g[0][3])
    return all(not unifiable(a, b) for a, b in itertools.combinations(gs, 2))


def exhaustive(f, A):
    gs = [r[3] for s in f for r in s if r[0] == 's' and r[1] == 1 and r[2] == 'p']
    return all(any(unifiable(g, c) for g in gs) for c in vals(A))

# ----------------------------------------------------------------- term enumeration --------------


def terms(s, z2=True, depth=3, _names=None):
    """linear-or-shared terms of T_s, up to renaming, small: closed values, a variable, and
    constructor patterns with variables (sharing within a sort allowed)."""
    shapes = _shapes(s, z2, depth)
    res = {}
    for sh in shapes:
        holes = []
        _holes(sh, holes)
        for rg in _rgs(len(holes)):
            blocks = {}
            ok = True
            for h, c in zip(holes, rg):
                if blocks.setdefault(c, h) != h:
                    ok = False
                    break
            if not ok:
                continue
            it = iter(range(len(holes)))
            t = _fill(sh, rg, it)
            res[repr(_norm(t))] = _norm(t)
    return sorted(res.values(), key=lambda t: (len(repr(t)), repr(t)))


def _shapes(s, z2, depth):
    out = []
    if inhab(s) or not z2:
        out.append(('v', '?', s))
    if depth == 0:
        return out
    if s == ONE:
        out.append(UNIT)
    elif s == ZERO:
        pass
    elif s[0] == '+':
        out += [inl(t) for t in _shapes(s[1], z2, depth - 1)] + [inr(t) for t in _shapes(s[2], z2, depth - 1)]
    else:
        out += [pair(a, b) for a in _shapes(s[1], z2, depth - 1) for b in _shapes(s[2], z2, depth - 1)]
    return out


def _holes(t, acc):
    if t[0] == 'v':
        acc.append(t[2])
    else:
        for a in t[2]:
            _holes(a, acc)


def _rgs(n):
    if n == 0:
        yield ()
        return

    def rec(pre, m):
        if len(pre) == n:
            yield tuple(pre)
            return
        for c in range(m + 2):
            yield from rec(pre + [c], max(m, c))
    yield from rec([0], 0)


def _fill(t, rg, it):
    if t[0] == 'v':
        return ('v', 'y%d' % rg[next(it)], t[2])
    return ('k', t[1], tuple(_fill(a, rg, it) for a in t[2]))


def _norm(t):
    m = {}

    def go(u):
        if u[0] == 'v':
            if u[1] not in m:
                m[u[1]] = 'x%d' % len(m)
            return ('v', m[u[1]], u[2])
        return ('k', u[1], tuple(go(a) for a in u[2]))
    return go(t)


def rename_vars(t, suffix):
    if t[0] == 'v':
        return ('v', '%s%s' % (t[1], suffix), t[2])
    return ('k', t[1], tuple(rename_vars(a, suffix) for a in t[2]))
