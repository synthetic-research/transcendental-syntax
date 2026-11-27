"""Agent H (B4): an executor for designated case analysis. Evidence only.

Terms, rays and unification follow agent K's kexec.py (copied in spirit, rewritten here):
  term  ('v', name) | ('f', head, args)
  ray   ('s', sign, site, payload) | ('p', payload)        sign in {+1, -1}
  star  list of rays (variables local to the star); constellation: list of stars.

Variables are *sorted* by a name prefix: 'B_', 'E_', 'N_' for the case types, anything else is an
R00 (untyped) variable.  Case-typed sites are given by a map TYPES: site -> 'B' | 'E' | 'N'.

What this file implements (ES2022 Defs 2.11-2.27, thesis 49.10-49.41, with branching rays):
  * diagrams: connected, ray-injective homomorphisms into a dependency graph (enumerated as
    graphs built by linking free rays; vertices are copies of stars);
  * static saturation: no free ray of the diagram has a partner in the dependency graph;
  * correctness: the unification problem of the links is solvable (Robinson, occurs check);
  * actualisation: the free rays under the most general unifier.
Two dependency graphs:
  * 'D'  : ES2022's, two site rays are dual iff opposite signs, same site, unifiable payloads;
  * 'Dc' : R_c's typed duality: at a case-typed site, opposite signs and the same site suffice
           (the payload clash is left to correctness); elsewhere as 'D'.
Enumeration is bounded by a vertex bound VB; a solvable partial diagram that reaches the bound is
reported (flag 'overflow'), which on these examples signals a solvable cycle (infinitely many
classes through covers).
"""
import itertools

# ------------------------------------------------------------------ terms -----------------

def V(n):
    return ('v', n)


def F(h, *a):
    return ('f', h, tuple(a))


def C(h):
    return ('f', h, ())


def sort_of(name):
    if isinstance(name, tuple):
        name = name[-1]
    if isinstance(name, str):
        for s in ('B', 'E', 'N'):
            if name.startswith(s + '_'):
                return s
    return None


def scope(t, k):
    if t[0] == 'v':
        return ('v', (k, t[1]))
    return ('f', t[1], tuple(scope(a, k) for a in t[2]))


def walk(t, s):
    while t[0] == 'v' and t[1] in s:
        t = s[t[1]]
    return t


def occurs(x, t, s):
    t = walk(t, s)
    if t[0] == 'v':
        return t[1] == x
    return any(occurs(x, a, s) for a in t[2])


def unify(eqs, s=None):
    s = dict(s or {})
    todo = list(eqs)
    while todo:
        a, b = todo.pop()
        a, b = walk(a, s), walk(b, s)
        if a[0] == 'v' and b[0] == 'v' and a[1] == b[1]:
            continue
        if a[0] == 'v':
            if occurs(a[1], b, s):
                return None
            s[a[1]] = b
        elif b[0] == 'v':
            if occurs(b[1], a, s):
                return None
            s[b[1]] = a
        else:
            if a[1] != b[1] or len(a[2]) != len(b[2]):
                return None
            todo.extend(zip(a[2], b[2]))
    return s


def resolve(t, s):
    t = walk(t, s)
    if t[0] == 'v':
        return t
    return ('f', t[1], tuple(resolve(a, s) for a in t[2]))


def term_vars(t, acc=None):
    acc = set() if acc is None else acc
    if t[0] == 'v':
        acc.add(t[1])
    else:
        for a in t[2]:
            term_vars(a, acc)
    return acc


def subst(t, m):
    if t[0] == 'v':
        return m.get(t[1], t)
    return ('f', t[1], tuple(subst(a, m) for a in t[2]))


def subst_star(st, m):
    return [(r[0], r[1], r[2], subst(r[3], m)) if r[0] == 's' else ('p', subst(r[1], m)) for r in st]


def unifiable(t, u):
    return unify([(scope(t, 0), scope(u, 1))]) is not None

# ------------------------------------------------------------------ the case types --------

CONS = {'B': ['a', 'b'], 'E': ['x', 'y', 'z']}   # constants a^, b^, x^, y^, z^


def hat(c):
    return C('^' + c)


ZERO = C('0')


def S(t):
    return F('s', t)


def num(n, base=None):
    t = ZERO if base is None else base
    for _ in range(n):
        t = S(t)
    return t


def typed_term(t, ty):
    """t is in T_ty, with variables of sort ty only."""
    if t[0] == 'v':
        return sort_of(t[1]) == ty
    if ty in CONS:
        return t[0] == 'f' and t[2] == () and t[1] in ['^' + c for c in CONS[ty]]
    if ty == 'N':
        if t == ZERO:
            return True
        return t[1] == 's' and len(t[2]) == 1 and typed_term(t[2][0], 'N')
    return False


def ground_values(ty, depth=4):
    if ty in CONS:
        return [hat(c) for c in CONS[ty]]
    return [num(n) for n in range(depth + 1)]


def typed_ok(X, TYPES):
    """The typed universe: payloads at case-typed sites are in T_ty, and every variable that
    occurs at a case-typed position of sort ty occurs only at positions of that sort."""
    for st in X:
        for r in st:
            if r[0] == 's' and r[2] in TYPES:
                if not typed_term(r[3], TYPES[r[2]]):
                    return False
            else:
                pay = r[3] if r[0] == 's' else r[1]
                for v in term_vars(pay):
                    if sort_of(v) is not None:
                        return False
    return True

# ------------------------------------------------------------------ duality and partners ---


def dual(r1, r2, mode, TYPES):
    if r1[0] != 's' or r2[0] != 's':
        return False
    if r1[1] != -r2[1] or r1[2] != r2[2]:
        return False
    if mode == 'Dc' and r1[2] in TYPES:
        return True
    return unifiable(r1[3], r2[3])


def partner_table(X, mode, TYPES):
    refs = [(i, p) for i, st in enumerate(X) for p in range(len(st)) if st[p][0] == 's']
    P = {ref: [] for ref in refs}
    for a in range(len(refs)):
        for b in range(len(refs)):
            if a == b:
                continue
            (i, p), (j, q) = refs[a], refs[b]
            if dual(X[i][p], X[j][q], mode, TYPES):
                P[refs[a]].append(refs[b])
    return P

# ------------------------------------------------------------------ diagrams ---------------


class Diagram:
    __slots__ = ('verts', 'links')

    def __init__(self, verts, links):
        self.verts = verts          # list of star indices
        self.links = links          # dict (v, p) -> (w, q), symmetric


def canon(verts, links, X, label):
    """Canonical form of a connected ray-injective diagram: BFS from each root, children in the
    order of the parent's ray indices; least encoding over roots."""
    best = None
    n = len(verts)
    for root in range(n):
        ids = {root: 0}
        order = [root]
        k = 0
        while k < len(order):
            v = order[k]
            k += 1
            for p in range(len(X[verts[v]])):
                if (v, p) in links:
                    w, _ = links[(v, p)]
                    if w not in ids:
                        ids[w] = len(order)
                        order.append(w)
        if len(order) != n:
            raise ValueError('disconnected diagram')
        lab = tuple(label(verts[v]) for v in order)
        ed = tuple(sorted({tuple(sorted(((ids[v], p), (ids[w], q))))
                           for (v, p), (w, q) in links.items()}))
        enc = (lab, ed)
        if best is None or enc < best:
            best = enc
    return best


def equations(X, verts, links):
    eqs = []
    seen = set()
    for (v, p), (w, q) in links.items():
        key = tuple(sorted(((v, p), (w, q))))
        if key in seen:
            continue
        seen.add(key)
        eqs.append((scope(X[verts[v]][p][3], v), scope(X[verts[w]][q][3], w)))
    return eqs


def saturated_diagrams(X, mode, TYPES, VB=8, prune=True):
    """All correct saturated diagrams (up to isomorphism), and an overflow flag. With
    prune=False: all saturated diagrams, correct or not (the overflow flag then also fires on
    incorrect unbounded growth)."""
    P = partner_table(X, mode, TYPES)
    BOT = '__unsolvable__'
    found = {}
    overflow = [False]

    def open_rays(verts, links):
        out = []
        for v, i in enumerate(verts):
            for p, r in enumerate(X[i]):
                if r[0] == 's' and (v, p) not in links and P[(i, p)]:
                    out.append((v, p))
        return out

    def rec(verts, links, sub):
        op = open_rays(verts, links)
        if not op:
            key = canon(verts, links, X, lambda i: i)
            if key not in found:
                found[key] = Diagram(list(verts), dict(links))
            return
        if len(verts) >= VB:
            overflow[0] = True
            return
        v, p = op[0]
        i = verts[v]

        def step(eq):
            if sub is BOT:
                return BOT
            s2 = unify([eq], sub)
            return BOT if s2 is None else s2
        for (j, q) in P[(i, p)]:
            # link to an existing free ray
            for w, jw in enumerate(verts):
                if jw == j and (w, q) not in links and (w, q) != (v, p):
                    nl = dict(links)
                    nl[(v, p)] = (w, q)
                    nl[(w, q)] = (v, p)
                    s2 = step((scope(X[i][p][3], v), scope(X[j][q][3], w)))
                    if s2 is not BOT or not prune:
                        rec(verts, nl, s2)
            # link to a new copy
            w = len(verts)
            nv = verts + [j]
            nl = dict(links)
            nl[(v, p)] = (w, q)
            nl[(w, q)] = (v, p)
            s2 = step((scope(X[i][p][3], v), scope(X[j][q][3], w)))
            if s2 is not BOT or not prune:
                rec(nv, nl, s2)

    for i in range(len(X)):
        rec([i], {}, {})
    return list(found.values()), overflow[0]


def actualise(X, d):
    s = unify(equations(X, d.verts, d.links))
    assert s is not None
    star = []
    for v, i in enumerate(d.verts):
        for p, r in enumerate(X[i]):
            if (v, p) in d.links:
                continue
            if r[0] == 'p':
                star.append(('p', resolve(scope(r[1], v), s)))
            else:
                star.append(('s', r[1], r[2], resolve(scope(r[3], v), s)))
    return star

# ------------------------------------------------------------------ splits -----------------


def splits(X, TYPES, owners=None):
    """The split at a case-typed site d: the stars holding a + ray at d, when there are >= 2.
    Returns (alt, ok): alt maps a star index to its split site; ok is False when a star is an
    alternative of two splits, or the guards of a split are not pairwise disjoint, or the
    alternatives of a split do not hold the same sites with the same signs."""
    holders = {}
    for i, st in enumerate(X):
        for p, r in enumerate(st):
            if r[0] == 's' and r[2] in TYPES and r[1] == +1:
                holders.setdefault((owners[i] if owners else 0, r[2]), []).append((i, p))
    alt = {}
    ok = True
    for d, hs in holders.items():
        if len(hs) < 2:
            continue
        for (i, p) in hs:
            if i in alt:
                ok = False
            alt[i] = d
        for (i, p), (j, q) in itertools.combinations(hs, 2):
            if i == j or unifiable(X[i][p][3], X[j][q][3]):
                ok = False
        shapes = {tuple(sorted((r[1], r[2]) for r in X[i] if r[0] == 's')) for (i, p) in hs}
        if len(shapes) != 1:
            ok = False
    return alt, ok


def skel_ray(X, alt, i, p):
    """The skeleton ray of ray (i, p): the bundle (split, site, sign) for a ray of an alternative,
    the ray itself otherwise."""
    if i in alt:
        return ('bundle', alt[i], X[i][p][2], X[i][p][1])
    return ('ray', i, p)


def h3c(X, TYPES, mode="Dc", owners=None):
    """R_c's universe condition H3_c: AtMostOnePartner on the skeleton, where the alternatives of a
    split are collapsed (their rays at one site form one bundle). So: every skeleton ray has at
    most one skeleton partner, and a ray meets each alternative of that partner at most once."""
    alt, ok = splits(X, TYPES, owners)
    if not ok:
        return False
    P = partner_table(X, mode, TYPES)
    sk = {}
    for (i, p), ps in P.items():
        key = skel_ray(X, alt, i, p)
        for (j, q) in ps:
            sk.setdefault(key, set()).add(skel_ray(X, alt, j, q))
        if len({j for (j, q) in ps}) != len(ps):
            return False
    return all(len(v) <= 1 for v in sk.values())


def amop(X, mode='D', TYPES=None):
    P = partner_table(X, mode, TYPES or {})
    return all(len(v) <= 1 for v in P.values())

# ------------------------------------------------------------------ poles ------------------


def classes_up_to_alternatives(X, TYPES, VB=8, owners=None):
    alt, _ = splits(X, TYPES, owners)
    ds, ov = saturated_diagrams(X, 'Dc', TYPES, VB)
    keys = set()
    for d in ds:
        keys.add(canon(d.verts, d.links, X, lambda i: ('alt', alt[i]) if i in alt else ('st', i)))
    return keys, ds, ov


def norm(X):
    """Order the site rays of each star by (site, sign), plain rays last, so that the alternatives
    of a split list their rays in the same order (needed for the identification up to
    alternatives)."""
    return [sorted([r for r in st if r[0] == 's'], key=lambda r: (repr(r[2]), r[1])) +
            [r for r in st if r[0] == 'p'] for st in X]


class Union(list):
    """A union member + test that remembers which stars belong to the member (owner 0) and which
    to the test (owner 1): splits are taken per constellation (designation is per side)."""
    owners = None


class Mem(list):
    """A member: Mem(stars) + T is a Union with ownership recorded."""

    def __add__(self, other):
        u = Union(list.__add__(list(self), list(other)))
        u.owners = [0] * len(self) + [1] * len(other)
        return u


def pole_sh(X, TYPES, VB=8, check_typed=True, owners=None):
    """R_c's pole: in the typed universe (typing, H3_c), with the typed dependency graph, exactly
    one correct saturated class up to the choice of alternatives, and no overflow. Splits are
    per constellation when X records its owners (a Union), else taken over the whole union."""
    owners = owners or getattr(X, 'owners', None)
    X = norm(X)
    if check_typed and not typed_ok(X, TYPES):
        return False
    if not h3c(X, TYPES, owners=owners):
        return False
    keys, ds, ov = classes_up_to_alternatives(X, TYPES, VB, owners)
    return (not ov) and len(keys) == 1


def pole_r00(X, VB=8):
    """R00's pole: AtMostOnePartner (D), exactly one correct saturated class, finitely many."""
    if not amop(X):
        return False
    ds, ov = saturated_diagrams(X, 'D', {}, VB)
    return (not ov) and len(ds) == 1


def pole_glob(X, VB=8):
    """Rejected candidate (a): ES2022 diagrams with branching, exactly one class in all."""
    ds, ov = saturated_diagrams(X, 'D', {}, VB)
    return (not ov) and len(ds) == 1


def branches(X, TYPES):
    alt, ok = splits(X, TYPES)
    groups = {}
    for i, d in alt.items():
        groups.setdefault(d, []).append(i)
    ctx = [i for i in range(len(X)) if i not in alt]
    keys = sorted(groups)
    for choice in itertools.product(*[groups[k] for k in keys]):
        yield ctx + list(choice), dict(zip(keys, choice))


def pole_branch_exists(X, TYPES, VB=8):
    """Rejected candidate (d): some branch (one alternative per split, unforced links) is
    R00-orthogonal."""
    for idx, ch in branches(X, TYPES):
        if pole_r00([X[i] for i in idx], VB):
            return True
    return False


def pole_branch_static(X, TYPES, VB=8):
    """Rejected candidate (b): a branch is live when every chosen guard has a unifiable partner;
    pass iff some branch is live and every live branch is R00-orthogonal."""
    live_any = False
    for idx, ch in branches(X, TYPES):
        Y = [X[i] for i in idx]
        live = True
        for d, i in ch.items():
            k = idx.index(i)
            g = [p for p, r in enumerate(Y[k]) if r[0] == 's' and r[2] == d[1] and r[1] == +1][0]
            if not any(dual(Y[k][g], r2, 'D', {}) for st in Y for r2 in st):
                live = False
        if live:
            live_any = True
            if not pole_r00(Y, VB):
                return False
    return live_any

# ------------------------------------------------------------------ the wired cut ----------


def wcut(f, g, pairs, VB=10, TYPES=None):
    """Executed wired cut (ES2022 execution with branching rays, dependency graph D, which equals
    Dc here because the wiring's payloads are variables). pairs = [(site of f, site of g,
    member sign of f there)]. Unlinked rays at cut sites would be frozen into plain rays.
    The wiring's variable is sorted like the cut site (TYPES), so that typing survives."""
    TYPES = TYPES or {}

    def zvar(a):
        ty = TYPES.get(a)
        return V((ty + '_z') if ty else 'z')
    K = [[('s', -s, a, zvar(a)), ('s', s, b, zvar(a))] for a, b, s in pairs]
    frozen = {a for a, _, _ in pairs} | {b for _, b, _ in pairs}
    X = list(f) + K + list(g)
    ds, ov = saturated_diagrams(X, 'D', {}, VB)
    assert not ov, 'overflow in a cut'
    out = []
    for d in ds:
        st = actualise(X, d)
        out.append([('p', r[3]) if r[0] == 's' and r[2] in frozen else r for r in st])
    return out, len(ds)


def relabel(stars, mp):
    return [[(r[0], r[1], mp.get(r[2], r[2]), r[3]) if r[0] == 's' else r for r in st]
            for st in stars]


def rename_sorted(stars):
    """Give the variables of each star sort-preserving fresh names (after a cut, variables are
    pairs (vertex, name)); keeps the sort prefix so that typing checks still apply."""
    out = []
    for k, st in enumerate(stars):
        mp = {}
        for r in st:
            pay = r[3] if r[0] == 's' else r[1]
            for v in sorted(term_vars(pay), key=repr):
                if v not in mp:
                    s = sort_of(v)
                    mp[v] = V(('%s_' % s if s else 'u') + 'c%d_%d' % (k, len(mp)))
        out.append(subst_star(st, mp))
    return out

# ------------------------------------------------------------------ canonical forms --------


def _ct(t, ren):
    if t[0] == 'v':
        if t[1] not in ren:
            ren[t[1]] = len(ren)
        return ('v', ren[t[1]])
    return ('f', t[1], tuple(_ct(a, ren) for a in t[2]))


def canon_star(st):
    site = sorted([r for r in st if r[0] == 's'], key=lambda r: (repr(r[2]), r[1]))
    ren = {}
    return tuple(('s', r[1], r[2], _ct(r[3], ren)) for r in site)


def canon_E(stars):
    """~E: plain rays erased, star by star up to renaming, as a multiset of stars."""
    return tuple(sorted((canon_star(s) for s in stars), key=repr))


def show_t(t):
    if t[0] == 'v':
        v = t[1]
        while isinstance(v, tuple):
            v = v[-1]
        return str(v)
    if not t[2]:
        return t[1]
    return '%s(%s)' % (t[1], ','.join(show_t(a) for a in t[2]))


def show(stars):
    def rr(r):
        if r[0] == 'p':
            return 'pad(%s)' % show_t(r[1])
        return '%s%s(%s)' % ('+' if r[1] > 0 else '-', r[2], show_t(r[3]))
    return ' + '.join('[' + ', '.join(rr(r) for r in st) + ']' for st in stars)
