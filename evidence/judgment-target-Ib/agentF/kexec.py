"""Agent K: an independent executor for R00's wired cut (evidence only).

Written from the Lean definitions (Core.lean: links of site rays; WiredCut.lean: the executed wired
cut = execution of member + polarised wiring + member, frozen at the cut sites), NOT from agent N's
a1.execute, so that it can cross-check N's `wired`.

Terms: ('v', name) | ('f', head, args).  Rays: ('s', sign, site, payload) | ('p', payload).
A star is a list of rays (variables local to the star); a constellation is a list of stars.

Execution under H3 (at most one partner per ray): the classes are the tree components of the link
graph with solvable equations (Lemma CL / agent M's Lemma D); a component with a cycle and a
solvable base gives infinitely many classes. A cyclic component with an unsolvable base is reported
as 'cyclic-unsolvable' (never expected in the computations below: wiredCut_mem says composites of
members are members, whose unions with tests are trees).
Freezing turns the remaining rays at the cut sites into plain rays (payload kept, site forgotten,
as PlainSiteEquivalent forgets the sites of plain rays).
"""
import itertools


def is_var(t):
    return t[0] == 'v'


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
    """Robinson unification with occurs check; returns a (triangular) substitution or None."""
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


def linkable(r1, r2):
    if r1[0] != 's' or r2[0] != 's':
        return False
    if r1[1] != -r2[1] or r1[2] != r2[2]:
        return False
    return unify([(scope(r1[3], 0), scope(r2[3], 1))]) is not None


def links(X):
    refs = [(i, p) for i, st in enumerate(X) for p in range(len(st))]
    E = []
    for a in range(len(refs)):
        for b in range(a + 1, len(refs)):
            (i, p), (j, q) = refs[a], refs[b]
            if linkable(X[i][p], X[j][q]):
                E.append((refs[a], refs[b]))
    return E


def execute(X, frozen=()):
    """Returns (verdict, stars). verdict in {'ok', 'notamop', 'infinite', 'cyclic-unsolvable'}."""
    E = links(X)
    deg = {}
    for a, b in E:
        deg[a] = deg.get(a, 0) + 1
        deg[b] = deg.get(b, 0) + 1
    if any(v > 1 for v in deg.values()):
        return 'notamop', None
    par = list(range(len(X)))

    def find(x):
        while par[x] != x:
            par[x] = par[par[x]]
            x = par[x]
        return x
    for (i, _), (j, _) in E:
        par[find(i)] = find(j)
    comps = {}
    for v in range(len(X)):
        comps.setdefault(find(v), []).append(v)
    out = []
    for comp in comps.values():
        cs = set(comp)
        ce = [e for e in E if e[0][0] in cs]
        eqs = [(scope(X[i][p][3], i), scope(X[j][q][3], j)) for (i, p), (j, q) in ce]
        s = unify(eqs)
        if len(ce) != len(comp) - 1:
            return ('infinite' if s is not None else 'cyclic-unsolvable'), None
        if s is None:
            continue   # an incorrect tree: no class
        linked = {a for e in ce for a in e}
        star = []
        for i in sorted(comp):
            for p, r in enumerate(X[i]):
                if (i, p) in linked:
                    continue
                if r[0] == 'p':
                    star.append(('p', resolve(scope(r[1], i), s)))
                elif r[2] in frozen:
                    star.append(('p', resolve(scope(r[3], i), s)))
                else:
                    star.append(('s', r[1], r[2], resolve(scope(r[3], i), s)))
        out.append(star)
    return 'ok', out


def wcut(f, g, pairs):
    """The executed wired cut of f and g. pairs = [(site in f, site in g, member sign of f at it)].
    The polarised wiring has one star per pair: [-s a(z), +s b(z)]."""
    K = [[('s', -s, a, ('v', 'z')), ('s', s, b, ('v', 'z'))] for a, b, s in pairs]
    frozen = {a for a, _, _ in pairs} | {b for _, b, _ in pairs}
    v, out = execute(list(f) + K + list(g), frozen)
    assert v == 'ok', v
    return out


def nfrozen(stars):
    return sum(1 for st in stars for r in st if r[0] == 'p')


# ---------------- canonical forms ----------------

def _canon_term(t, ren):
    if t[0] == 'v':
        if t[1] not in ren:
            ren[t[1]] = len(ren)
        return ('v', ren[t[1]])
    return ('f', t[1], tuple(_canon_term(a, ren) for a in t[2]))


def _shape(t):
    if t[0] == 'v':
        return ('v',)
    return ('f', t[1], tuple(_shape(a) for a in t[2]))


def canon_star(star, erase_plain=False):
    """Canonical presentation of one star: site rays ordered by (site, sign) (distinct in what we
    compare), plain rays ordered by every permutation with the least result kept; variables
    renamed in order of appearance. Plain rays lose their site (they have none here)."""
    site = sorted([r for r in star if r[0] == 's'], key=lambda r: (repr(r[2]), r[1], repr(_shape(r[3]))))
    plain = [r for r in star if r[0] == 'p'] if not erase_plain else []
    best = None
    perms = itertools.permutations(plain) if len(plain) <= 6 else [tuple(sorted(plain, key=repr))]
    for perm in perms:
        ren = {}
        rep = tuple(('s', r[1], r[2], _canon_term(r[3], ren)) for r in site) + \
            tuple(('p', _canon_term(r[1], ren)) for r in perm)
        if best is None or repr(rep) < repr(best):
            best = rep
    return best


def canon_ps(stars):
    """Up to PlainSiteEquivalent (~ps): per-star presentation, plain rays kept."""
    return tuple(sorted((canon_star(s) for s in stars), key=repr))


def canon_E(stars):
    """Up to ErasedEquivalent (~E): plain rays erased, then per-star presentation."""
    return tuple(sorted((canon_star(s, erase_plain=True) for s in stars), key=repr))


def show(stars):
    def tt(t):
        if t[0] == 'v':
            v = t[1]
            return 'v%s' % (v if not isinstance(v, tuple) else '_'.join(map(str, _flat(v))))
        if not t[2]:
            return t[1]
        if t[1] == '.':
            return '(%s.%s)' % (tt(t[2][0]), tt(t[2][1]))
        return '%s(%s)' % (t[1], ','.join(tt(a) for a in t[2]))

    def rr(r):
        if r[0] == 'p':
            return 'pad(%s)' % tt(r[1])
        return '%s%s(%s)' % ('+' if r[1] > 0 else '-', r[2], tt(r[3]))
    return ' + '.join('[' + ', '.join(rr(r) for r in st) + ']' for st in stars)


def _flat(v):
    if isinstance(v, tuple):
        out = []
        for x in v:
            out.extend(_flat(x))
        return out
    return [v]
