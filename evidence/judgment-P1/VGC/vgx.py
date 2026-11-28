"""VGC: an independent executor for R_c+ and for GC's sliced extension U_c^nd / Ex_sl.

Written by VGC from the definitions only (H final report 1.2, VH's repairs, TFa brief's R_c+,
GC final report R6).  It does NOT count classes by ground relations (GC's Lemma I, which gcx.py
builds in) and does NOT use the covering lemma (which vtb.py's 'cover' counter builds in):

  * diagrams are enumerated straight from the ES2022 definitions, over the typed duality D_c:
    finite connected multigraphs of star occurrences, ray-injective (each ray occurrence linked at
    most once, loops allowed), SATURATED (no unlinked ray occurrence has a dual ray anywhere in the
    union), deduplicated up to isomorphism by a canonical traversal;
  * correctness = solvability of the link equations by my own Robinson unification, with each
    occurrence's variables renamed apart;
  * shadows = the same multigraph with every star replaced by its skeleton vertex (inferred R_c
    split, labelled bundle, or the star itself) and every ray by its port (site, sign, rank);
    classes = distinct shadow canonical forms among correct saturated diagrams;
  * a vertex bound VB; a correct partial diagram that needs an occurrence beyond VB sets OVERFLOW,
    and a verdict that depends on what lies beyond the bound is returned as 'unknown'.

Universe U_c^nd: typing (nested sorts, one sort per name), inferred R_c splits per side among the
unlabelled stars (stars holding a + ray at a site d, when >= 2: one + ray at d each, pairwise
non-unifiable guards, equal (site, sign) profiles, each star in at most one split), labelled bundles
per side (uniform (site, sign) multiset only), and H3_c stated at the level of bundle rays
(vertex, site, sign): every ray has partner bundle rays in at most one vertex, and meets each
alternative of that vertex at most once.  With no labels this is R_c+'s U_c.

Terms: ('var', name, sort) | ('fn', sym, args).  Types: '1' | ('S', A, B) | ('P', A, B).
Rays: (sign, site, term) with sign in {+1, -1}.  A sliced constellation: list of (star, label).
"""
import itertools

ONE = '1'


def S(a, b):
    return ('S', a, b)


def P(a, b):
    return ('P', a, b)


TWO = S(ONE, ONE)
THREE = S(TWO, ONE)
T22 = P(TWO, TWO)
UNIT = ('fn', '*', ())


def inl(t):
    return ('fn', 'inl', (t,))


def inr(t):
    return ('fn', 'inr', (t,))


def pr(s, t):
    return ('fn', 'pair', (s, t))


a = inl(UNIT)
b = inr(UNIT)


def var(n, s):
    return ('var', n, s)


def tyname(t):
    if t == ONE:
        return '1'
    if t == TWO:
        return '2'
    return '(%s%s%s)' % (tyname(t[1]), '+' if t[0] == 'S' else 'x', tyname(t[2]))


def show(t):
    if t[0] == 'var':
        n = t[1]
        while isinstance(n, tuple):
            n = n[-1]
        return str(n)
    if t == a:
        return 'a'
    if t == b:
        return 'b'
    if not t[2]:
        return t[1]
    return '%s(%s)' % (t[1], ','.join(show(x) for x in t[2]))


def show_star(st):
    return '[' + ', '.join(('+' if r[0] > 0 else '-') + r[1] + '(' + show(r[2]) + ')' for r in st) + ']'


def show_c(C):
    if not C:
        return '(empty)'
    return ' + '.join(show_star(st) + ('{%s}' % (lab,) if lab is not None else '') for st, lab in C)


# --------------------------------------------------------------------- values and typing ------
_VAL = {}


def vals(ty):
    if ty in _VAL:
        return _VAL[ty]
    if ty == ONE:
        r = [UNIT]
    elif ty[0] == 'S':
        r = [inl(x) for x in vals(ty[1])] + [inr(x) for x in vals(ty[2])]
    else:
        r = [pr(x, y) for x in vals(ty[1]) for y in vals(ty[2])]
    _VAL[ty] = r
    return r


def well_typed(t, ty):
    """t in T_ty, every variable occurrence at a position of exactly its own sort."""
    if t[0] == 'var':
        return t[2] == ty
    if ty == ONE:
        return t == UNIT
    if ty[0] == 'S':
        return (t[1] in ('inl', 'inr') and len(t[2]) == 1 and
                well_typed(t[2][0], ty[1] if t[1] == 'inl' else ty[2]))
    return t[1] == 'pair' and len(t[2]) == 2 and well_typed(t[2][0], ty[1]) and well_typed(t[2][1], ty[2])


def var_occ(t, out):
    if t[0] == 'var':
        out.append((t[1], t[2]))
    else:
        for x in t[2]:
            var_occ(x, out)
    return out


def star_typed(st, TY):
    sorts = {}
    for sg, site, t in st:
        if site not in TY or not well_typed(t, TY[site]):
            return False
        for n, s in var_occ(t, []):
            if sorts.setdefault(n, s) != s:
                return False
    return True


# --------------------------------------------------------------------- unification (own) ------
def walk(t, sb):
    while t[0] == 'var' and t[1] in sb:
        t = sb[t[1]]
    return t


def occurs_in(n, t, sb):
    t = walk(t, sb)
    if t[0] == 'var':
        return t[1] == n
    return any(occurs_in(n, x, sb) for x in t[2])


def unify_into(eqs, sb):
    """extend triangular substitution sb (a dict, copied) by eqs; None if unsolvable."""
    sb = dict(sb)
    stack = list(eqs)
    while stack:
        s, t = stack.pop()
        s, t = walk(s, sb), walk(t, sb)
        if s == t:
            continue
        if s[0] == 'var':
            if occurs_in(s[1], t, sb):
                return None
            sb[s[1]] = t
        elif t[0] == 'var':
            if occurs_in(t[1], s, sb):
                return None
            sb[t[1]] = s
        else:
            if s[1] != t[1] or len(s[2]) != len(t[2]):
                return None
            stack.extend(zip(s[2], t[2]))
    return sb


def resolve(t, sb):
    t = walk(t, sb)
    if t[0] == 'var':
        return t
    return ('fn', t[1], tuple(resolve(x, sb) for x in t[2]))


def tag(t, k):
    if t[0] == 'var':
        return ('var', (k, t[1]), t[2])
    return ('fn', t[1], tuple(tag(x, k) for x in t[2]))


def unifiable(s, t):
    return unify_into([(tag(s, 'L'), tag(t, 'R'))], {}) is not None


# --------------------------------------------------------------------- universe U_c^nd --------
def profile(st):
    return tuple(sorted((r[1], r[0]) for r in st))


def ports_of(st):
    """port label (site, sign, rank) of each ray, rank = order among same (site, sign) rays."""
    cnt = {}
    out = []
    for r in st:
        k = (r[1], r[0])
        out.append((r[1], r[0], cnt.get(k, 0)))
        cnt[k] = cnt.get(k, 0) + 1
    return out


class Union:
    def __init__(self, parts, TY):
        """parts: list of (sliced constellation, side)."""
        self.TY = TY
        self.stars, self.labels, self.sides = [], [], []
        for C, side in parts:
            for st, lab in C:
                self.stars.append(tuple(st))
                self.labels.append(lab)
                self.sides.append(side)
        self.why = None
        self.vertex = None

    def check(self):
        n = len(self.stars)
        for st in self.stars:
            if not star_typed(st, self.TY):
                self.why = 'untyped'
                return False
        vertex = [None] * n
        # labelled bundles, per side
        groups = {}
        for i in range(n):
            if self.labels[i] is not None:
                groups.setdefault(('lab', self.sides[i], self.labels[i]), []).append(i)
        for key, idx in groups.items():
            if len({profile(self.stars[i]) for i in idx}) != 1:
                self.why = 'uneven labelled bundle'
                return False
            for i in idx:
                vertex[i] = key
        # inferred R_c splits among unlabelled stars, per side
        holders = {}
        for i in range(n):
            if self.labels[i] is None:
                for d in {r[1] for r in self.stars[i] if r[0] > 0}:
                    holders.setdefault((self.sides[i], d), []).append(i)
        for (side, d), idx in sorted(holders.items(), key=repr):
            if len(idx) < 2:
                continue
            gs = []
            for i in idx:
                if vertex[i] is not None:
                    self.why = 'star in two splits'
                    return False
                g = [r[2] for r in self.stars[i] if r[0] > 0 and r[1] == d]
                if len(g) != 1:
                    self.why = 'split alternative without exactly one guard'
                    return False
                gs.append(g[0])
            if any(unifiable(g1, g2) for g1, g2 in itertools.combinations(gs, 2)):
                self.why = 'unifiable guards in an inferred split'
                return False
            if len({profile(self.stars[i]) for i in idx}) != 1:
                self.why = 'uneven inferred split'
                return False
            for i in idx:
                vertex[i] = ('split', side, d)
        for i in range(n):
            if vertex[i] is None:
                vertex[i] = ('star', i)
        self.vertex = vertex
        # H3_c at the level of bundle rays (vertex, site, sign)
        for i, st in enumerate(self.stars):
            for r in st:
                vs = set()
                for j, st2 in enumerate(self.stars):
                    k = sum(1 for r2 in st2 if r2[1] == r[1] and r2[0] == -r[0])
                    if k:
                        if k > 1:
                            self.why = 'a ray meets one alternative twice'
                            return False
                        vs.add(vertex[j])
                if len(vs) > 1:
                    self.why = 'a ray has partners in two skeleton vertices'
                    return False
        return True


# --------------------------------------------------------------------- diagrams ---------------
def dual(r1, r2):
    """typed duality D_c; every site in this fragment is case-typed: opposite signs, same site."""
    return r1[1] == r2[1] and r1[0] == -r2[0]


def canon(occ, links, label_of):
    """canonical form of a connected port graph.  occ: list of star indices; links: dict
    (o, k) -> (o2, k2); label_of(star index) -> (vertex label, list of port labels per ray)."""
    best = None
    m = len(occ)
    info = [label_of(s) for s in occ]
    for root in range(m):
        num = {root: 0}
        order = [root]
        q = 0
        while q < len(order):
            o = order[q]
            q += 1
            lab, plabs = info[o]
            for k in sorted(range(len(plabs)), key=lambda kk: plabs[kk]):
                if (o, k) in links:
                    o2 = links[(o, k)][0]
                    if o2 not in num:
                        num[o2] = len(order)
                        order.append(o2)
        if len(order) != m:
            raise AssertionError('disconnected diagram')
        enc = []
        for o in order:
            lab, plabs = info[o]
            row = []
            for k in sorted(range(len(plabs)), key=lambda kk: plabs[kk]):
                if (o, k) in links:
                    o2, k2 = links[(o, k)]
                    row.append((plabs[k], num[o2], info[o2][1][k2]))
                else:
                    row.append((plabs[k], -1, plabs[k]))
            enc.append((lab, tuple(row)))
        enc = tuple(enc)
        if best is None or enc < best:
            best = enc
    return best


def enumerate_diagrams(stars, VB=10):
    """correct, saturated, connected, ray-injective diagrams up to isomorphism (labels: star
    indices, ports: ray indices).  Returns (list of (occ, links, subst), overflow)."""
    n = len(stars)
    has_dual = [[any(dual(r, r2) for st2 in stars for r2 in st2) for r in st] for st in stars]
    lab_exact = lambda s: (s, list(range(len(stars[s]))))
    seen = set()
    out = []
    overflow = False
    stack = []
    for s in range(n):
        stack.append(([s], {}, {}))
    while stack:
        occ, links, sb = stack.pop()
        key = canon(occ, links, lab_exact)
        if key in seen:
            continue
        seen.add(key)
        # first unlinked ray (in occurrence order) that has a dual somewhere
        todo = None
        for o, s in enumerate(occ):
            for k in range(len(stars[s])):
                if (o, k) not in links and has_dual[s][k]:
                    todo = (o, k)
                    break
            if todo:
                break
        if todo is None:
            out.append((occ, links, sb))
            continue
        o, k = todo
        r = stars[occ[o]][k]
        rt = tag(r[2], o)
        # link to an unlinked ray of an existing occurrence
        for o2, s2 in enumerate(occ):
            for k2, r2 in enumerate(stars[s2]):
                if (o2, k2) == (o, k) or (o2, k2) in links or not dual(r, r2):
                    continue
                sb2 = unify_into([(rt, tag(r2[2], o2))], sb)
                if sb2 is None:
                    continue
                l2 = dict(links)
                l2[(o, k)] = (o2, k2)
                l2[(o2, k2)] = (o, k)
                stack.append((occ, l2, sb2))
        # or to a ray of a fresh occurrence
        for s2 in range(n):
            for k2, r2 in enumerate(stars[s2]):
                if not dual(r, r2):
                    continue
                o2 = len(occ)
                sb2 = unify_into([(rt, tag(r2[2], o2))], sb)
                if sb2 is None:
                    continue
                if len(occ) >= VB:
                    overflow = True
                    continue
                l2 = dict(links)
                l2[(o, k)] = (o2, k2)
                l2[(o2, k2)] = (o, k)
                stack.append((occ + [s2], l2, sb2))
    return out, overflow


def count_classes(U, VB=10):
    """number of shadow classes of correct saturated diagrams (U checked)."""
    ds, ovf = enumerate_diagrams(U.stars, VB)
    vlab = {}
    for i, st in enumerate(U.stars):
        vlab[i] = (repr(U.vertex[i]), sorted(ports_of(st)))

    def lab_shadow(s):
        st = U.stars[s]
        pl = ports_of(st)
        return (repr(U.vertex[s]), pl)
    shadows = set()
    for occ, links, sb in ds:
        shadows.add(canon(occ, links, lab_shadow))
    return len(shadows), ovf, ds


def count_classes_shadow(U, VB=10):
    """shadow-first counter: enumerate saturated connected port graphs over the skeleton vertices
    (every alternative of a vertex has the vertex's ports, so these are exactly the shadows of
    saturated diagrams), and count those that admit SOME choice of alternatives at each occurrence
    making the link equations solvable (backtracking, incremental unification).  Uses uniform
    bundles (checked by U.check) but neither H3_c's structure nor the covering lemma."""
    vid = {}
    verts = []
    for i, v in enumerate(U.vertex):
        if v not in vid:
            vid[v] = len(verts)
            verts.append([])
        verts[vid[v]].append(i)
    # ports of a vertex: from its first alternative, sorted; each alternative's rays mapped to them
    vports = []
    rayidx = []          # rayidx[v][alt_pos][port_pos] = ray index in that alternative
    for v, alts in enumerate(verts):
        pl0 = sorted(ports_of(U.stars[alts[0]]))
        vports.append(pl0)
        maps = []
        for i in alts:
            pl = ports_of(U.stars[i])
            m = [pl.index(p) for p in pl0]
            maps.append(m)
        rayidx.append(maps)
    nv = len(verts)
    has_dual = [[any(p[0] == q[0] and p[1] == -q[1] for w in range(nv) for q in vports[w])
                 for p in vports[v]] for v in range(nv)]
    lab = lambda v: (v, vports[v])

    def solvable(occ, links):
        """exists a choice of alternative per occurrence with solvable link equations."""
        edges = [(o, k, o2, k2) for (o, k), (o2, k2) in links.items() if (o, k) < (o2, k2)]
        order = list(range(len(occ)))
        ch = {}

        def rec(i, sb):
            if i == len(order):
                return True
            o = order[i]
            v = occ[o]
            for ai, s in enumerate(verts[v]):
                ch[o] = ai
                eqs = []
                for (o1, k1, o2, k2) in edges:
                    if (o1 == o and o2 in ch and order.index(o2) <= i) or (o2 == o and o1 in ch and order.index(o1) <= i):
                        t1 = U.stars[verts[occ[o1]][ch[o1]]][rayidx[occ[o1]][ch[o1]][k1]][2]
                        t2 = U.stars[verts[occ[o2]][ch[o2]]][rayidx[occ[o2]][ch[o2]][k2]][2]
                        eqs.append((tag(t1, o1), tag(t2, o2)))
                sb2 = unify_into(eqs, sb)
                if sb2 is not None and rec(i + 1, sb2):
                    return True
                del ch[o]
            return False
        return rec(0, {})
    seen = set()
    shadows = set()
    overflow = False
    stack = [([v], {}) for v in range(nv)]
    while stack:
        occ, links = stack.pop()
        key = canon(occ, links, lab)
        if key in seen:
            continue
        seen.add(key)
        if not solvable(occ, links):
            continue
        todo = None
        for o, v in enumerate(occ):
            for k in range(len(vports[v])):
                if (o, k) not in links and has_dual[v][k]:
                    todo = (o, k)
                    break
            if todo:
                break
        if todo is None:
            shadows.add(key)
            continue
        o, k = todo
        p = vports[occ[o]][k]
        for o2, v2 in enumerate(occ):
            for k2, q in enumerate(vports[v2]):
                if (o2, k2) == (o, k) or (o2, k2) in links or not (p[0] == q[0] and p[1] == -q[1]):
                    continue
                l2 = dict(links)
                l2[(o, k)] = (o2, k2)
                l2[(o2, k2)] = (o, k)
                stack.append((occ, l2))
        for v2 in range(nv):
            for k2, q in enumerate(vports[v2]):
                if not (p[0] == q[0] and p[1] == -q[1]):
                    continue
                if len(occ) >= VB:
                    overflow = True
                    continue
                l2 = dict(links)
                l2[(o, k)] = (len(occ), k2)
                l2[(len(occ), k2)] = (o, k)
                stack.append((occ + [v2], l2))
    return len(shadows), overflow


def verdict(M, T, TY, VB=10, detail=False, method='brute'):
    """P_sh in U_c^nd.  Returns True / False / 'unknown' (overflow with < 2 classes found).
    method 'brute': diagram enumeration; 'shadow': shadow-first enumeration."""
    U = Union([(M, 'M'), (T, 'T')], TY)
    if not U.check():
        return (False, {'why': U.why}) if detail else False
    if method == 'shadow':
        k, ovf = count_classes_shadow(U, VB)
    else:
        k, ovf, _ = count_classes(U, VB)
    if k >= 2:
        res = False
    elif ovf:
        res = 'unknown'
    else:
        res = (k == 1)
    return (res, {'classes': k, 'overflow': ovf}) if detail else res


def verdict_union(parts, TY, VB=10, detail=False):
    U = Union(parts, TY)
    if not U.check():
        return (False, {'why': U.why}) if detail else False
    k, ovf, _ = count_classes(U, VB)
    res = False if k >= 2 else ('unknown' if ovf else k == 1)
    return (res, {'classes': k, 'overflow': ovf}) if detail else res


# --------------------------------------------------------------------- execution --------------
_lab = itertools.count()


def normalise_star(rays):
    m = {}
    out = []
    for sg, site, t in rays:
        def ren(u):
            if u[0] == 'var':
                if u[1] not in m:
                    m[u[1]] = ('var', 'w%d' % len(m), u[2])
                return m[u[1]]
            return ('fn', u[1], tuple(ren(x) for x in u[2]))
        out.append((sg, site, ren(t)))
    return tuple(out)


def execute(parts, TY, VB=12, sliced=True, cut_sites=()):
    """Ex (sliced=False) or Ex_sl (sliced=True) of a union.  Raises on overflow or on a free ray
    at a cut site (a frozen ray)."""
    U = Union(parts, TY)
    if not U.check():
        raise ValueError('union not in U_c^nd: ' + U.why)
    ds, ovf = enumerate_diagrams(U.stars, VB)
    if ovf:
        raise ValueError('overflow in execution')

    def lab_shadow(s):
        return (repr(U.vertex[s]), ports_of(U.stars[s]))
    classes = {}
    for occ, links, sb in ds:
        rays = []
        for o, s in enumerate(occ):
            for k, r in enumerate(U.stars[s]):
                if (o, k) in links:
                    continue
                if r[1] in cut_sites:
                    raise ValueError('frozen ray at a cut site')
                rays.append((r[0], r[1], resolve(tag(r[2], o), sb)))
        classes.setdefault(canon(occ, links, lab_shadow), []).append(normalise_star(rays))
    out = []
    for key in sorted(classes, key=repr):
        grp = classes[key]
        lab = ('E%d' % next(_lab)) if (sliced and len(grp) >= 2) else None
        out.extend((st, lab) for st in grp)
    return out, {'diagrams': len(ds), 'classes': len(classes)}


_k = itertools.count()


def rename_sites(C, mp):
    return [(tuple((r[0], mp.get(r[1], r[1]), r[2]) for r in st), lab) for st, lab in C]


def relabel(C, prefix):
    """fresh labels for a sliced constellation (labels are local names)."""
    m = {}
    out = []
    for st, lab in C:
        if lab is not None and lab not in m:
            m[lab] = '%s%d' % (prefix, next(_k))
        out.append((st, None if lab is None else m[lab]))
    return out


def compose(g, f, A, B, C, sliced=True, VB=12, extra_TY=None):
    """g o f for single-leaf candidates at {p, q}: wiring K = [+c(z), -d(z)].  extra_TY: types of
    internal sites (used only for R13's dead constellations, whose internal site is renamed apart
    on each side)."""
    fr = rename_sites(relabel(f, 'f'), {'q': 'c', 'dk': 'dkf'})
    gr = rename_sites(relabel(g, 'g'), {'p': 'd', 'dk': 'dkg'})
    z = var('k%d' % next(_k), B)
    K = [(((+1, 'c', z), (-1, 'd', z)), None)]
    TY = {'p': A, 'c': B, 'd': B, 'q': C}
    if extra_TY:
        TY.update(extra_TY)
    return execute([(fr, 'f'), (K, 'K'), (gr, 'g')], TY, VB=VB, sliced=sliced, cut_sites=('c', 'd'))


def apply(f, pt, A, B, sliced=True, VB=12):
    """Ex_sl(pt + K + f), pt at site 'pt' (stars with one -pt ray)."""
    z = var('k%d' % next(_k), A)
    K = [(((+1, 'pt', z), (-1, 'p', z)), None)]
    TY = {'pt': A, 'p': A, 'q': B}
    return execute([(relabel(pt, 'a'), 'a'), (K, 'K'), (relabel(f, 'f'), 'f')], TY, VB=VB,
                   sliced=sliced, cut_sites=('pt', 'p'))


# --------------------------------------------------------------------- relations --------------
def ground(st):
    """sort-respecting closed instances of a star, as tuples of payloads in ray order."""
    vs = []
    for r in st:
        for n, s in var_occ(r[2], []):
            if (n, s) not in vs:
                vs.append((n, s))
    out = set()
    for combo in itertools.product(*[vals(s) for _, s in vs]):
        m = dict(zip([n for n, _ in vs], combo))

        def sub(t):
            if t[0] == 'var':
                return m[t[1]]
            return ('fn', t[1], tuple(sub(x) for x in t[2]))
        out.add(tuple(sub(r[2]) for r in st))
    return out


def rel(f):
    """R_f for a single-leaf candidate (stars [+p(pi), -q(t)] in any ray order)."""
    out = set()
    for st, lab in f:
        ip = [k for k, r in enumerate(st) if r[1] == 'p' and r[0] > 0]
        oq = [k for k, r in enumerate(st) if r[1] == 'q' and r[0] < 0]
        assert len(st) == 2 and len(ip) == 1 and len(oq) == 1, st
        for tup in ground(st):
            out.add((tup[ip[0]], tup[oq[0]]))
    return frozenset(out)


def instset(t):
    return frozenset(x[0] for x in ground(((-1, 'l', t),)))


def pointset(C, site=None):
    out = set()
    for st, lab in C:
        assert len(st) == 1
        out |= instset(st[0][2])
    return frozenset(out)


def rcomp(S_, R_):
    return frozenset((x, z) for (x, y) in R_ for (y2, z) in S_ if y == y2)


# --------------------------------------------------------------------- ~ps --------------------
def cstar(st):
    """canonical star: rays sorted by (site, sign); minimal encoding over permutations within
    equal (site, sign) groups; variables renamed by first occurrence."""
    groups = {}
    for r in st:
        groups.setdefault((r[1], r[0]), []).append(r)
    keys = sorted(groups)
    best = None
    for perm in itertools.product(*[itertools.permutations(groups[k_]) for k_ in keys]):
        m = {}

        def enc(t):
            if t[0] == 'var':
                if t[1] not in m:
                    m[t[1]] = len(m)
                return 'v%d:%s' % (m[t[1]], tyname(t[2]))
            return t[1] + '(' + ','.join(enc(x) for x in t[2]) + ')'
        e = tuple((r[1], r[0], enc(r[2])) for g in perm for r in g)
        if best is None or e < best:
            best = e
    return best


def ps(C, strict=False):
    """~ps form: multiset of bundles (multisets of canonical stars).  strict=False: unlabelled
    stars are grouped by R_c's inference (one + site, >= 2 holders), so an inferred split and the
    labelled bundle of the same stars coincide (GC's convention).  strict=True: a labelled bundle
    is tagged 'L' and an inferred split 'I', so they differ."""
    groups = {}
    holders = {}
    for i, (st, lab) in enumerate(C):
        if lab is None:
            ds = {r[1] for r in st if r[0] > 0}
            if len(ds) == 1:
                holders.setdefault(ds.pop(), []).append(i)
    inferred = {}
    for d, idx in holders.items():
        if len(idx) >= 2:
            for i in idx:
                inferred[i] = ('I', d)
    for i, (st, lab) in enumerate(C):
        key = ('L', lab) if lab is not None else inferred.get(i, ('F', i))
        groups.setdefault(key, []).append(cstar(st))
    if strict:
        return tuple(sorted((k[0] if k[0] != 'F' else 'F', tuple(sorted(g))) for k, g in groups.items()))
    return tuple(sorted(tuple(sorted(g)) for g in groups.values()))
