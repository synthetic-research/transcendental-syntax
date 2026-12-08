"""Bounded enumeration of stellar execution, objective fragment, ray-injective diagrams.

Model (the repository's, on paper):
- a ray is a pair (value, label); a plain ray has value == label.  Labels decide
  linkability (template-level `Dual`), values give the equations and outputs.
- coloured ray: ('c', pol, colour, args) with pol in (+1, -1); neutral: ('n', term).
- every colour is selected (selection = all colour names, closed under op).
- Dual(r, s): both coloured, same colour, opposite polarity, arguments unify after
  renaming apart (RayDuality.Dual on objective rays).
- a diagram: a finite connected multiset of star occurrences, links between ports
  (occurrence, position) that are Dual by labels, each port used at most once
  (ray-injective), no link from a port to itself.
- saturated: every free port is non-linkable (no Dual partner among the labels of the
  ambient constellation) -- `rayInjectiveSaturated_iff_freePort_not_linkable`.
  So the links form a perfect matching of the linkable ports.
- correct: the colour-erased equations, one per link, with per-occurrence scopes,
  are jointly solvable (ES2022 Def 2.23).
- classes: up to label- and position-preserving isomorphism.
- entry: free rays' values under the most general unifier, up to joint renaming and
  reordering.

Everything is bounded by the number of vertices; callers state their bounds.
"""
import itertools

# ---------------------------------------------------------------- terms

def V(x):
    return ('v', x)

def Fn(sym, *args):
    return ('f', sym, tuple(args))

ZERO = Fn('0')
ONE = Fn('1')

def S(t):
    return Fn('s', t)

def ray(pol, col, *args):
    r = ('c', pol, col, tuple(args))
    return (r, r)

def neutral(term):
    r = ('n', term)
    return (r, r)

def lab(value, label):
    return (value, label)


def t_rename(t, f):
    if t[0] == 'v':
        return ('v', f(t[1]))
    return ('f', t[1], tuple(t_rename(a, f) for a in t[2]))


def r_rename(r, f):
    if r[0] == 'c':
        return ('c', r[1], r[2], tuple(t_rename(a, f) for a in r[3]))
    return ('n', t_rename(r[1], f))


def walk(t, s):
    while t[0] == 'v' and t[1] in s:
        t = s[t[1]]
    return t


def occurs(x, t, s):
    t = walk(t, s)
    if t[0] == 'v':
        return t[1] == x
    return any(occurs(x, a, s) for a in t[2])


def unify(a, b, s):
    a = walk(a, s)
    b = walk(b, s)
    if a[0] == 'v':
        if b[0] == 'v' and b[1] == a[1]:
            return s
        if occurs(a[1], b, s):
            return None
        s2 = dict(s)
        s2[a[1]] = b
        return s2
    if b[0] == 'v':
        return unify(b, a, s)
    if a[1] != b[1] or len(a[2]) != len(b[2]):
        return None
    for x, y in zip(a[2], b[2]):
        s = unify(x, y, s)
        if s is None:
            return None
    return s


def resolve(t, s):
    t = walk(t, s)
    if t[0] == 'v':
        return t
    return ('f', t[1], tuple(resolve(a, s) for a in t[2]))


def r_resolve(r, s):
    if r[0] == 'c':
        return ('c', r[1], r[2], tuple(resolve(a, s) for a in r[3]))
    return ('n', resolve(r[1], s))


def erase(r):
    if r[0] == 'c':
        return ('f', r[2], r[3])
    return r[1]


def dual(r, s, sel=None):
    """Template-level duality of two coloured objective rays (renamed apart).
    `sel`: the selected colour names (both polarities), or None for every colour."""
    if r[0] != 'c' or s[0] != 'c':
        return False
    if sel is not None and r[2] not in sel:
        return False
    if r[2] != s[2] or r[1] != -s[1] or len(r[3]) != len(s[3]):
        return False
    a = r_rename(r, lambda x: ('L', x))
    b = r_rename(s, lambda x: ('R', x))
    return unify(erase(a), erase(b), {}) is not None

# ---------------------------------------------------------------- canonical stars

def _shape(r):
    return r_rename(r, lambda x: '_')


def _has_var(t):
    if t[0] == 'v':
        return True
    return any(_has_var(a) for a in t[2])


def _ray_has_var(r):
    if r[0] == 'c':
        return any(_has_var(a) for a in r[3])
    return _has_var(r[1])


def canon_star(rays):
    """A star (list of ray values) up to joint renaming of variables and reordering.
    Rays are sorted by shape (variables blanked); only rays of equal shape that
    contain variables are permuted among themselves (ground rays of equal shape are
    equal, so their order is irrelevant)."""
    rays = sorted(rays, key=_shape)
    groups = []
    for r in rays:
        if groups and _shape(groups[-1][0]) == _shape(r):
            groups[-1].append(r)
        else:
            groups.append([r])
    choices = []
    total = 1
    for g in groups:
        if len(g) > 1 and any(_ray_has_var(r) for r in g):
            choices.append(list(itertools.permutations(g)))
            total *= len(choices[-1])
        else:
            choices.append([tuple(g)])
    if total > 50000:
        raise ValueError('star too symmetric for brute-force canonical form')
    best = None
    for parts in itertools.product(*choices):
        perm = [r for p in parts for r in p]
        names = {}

        def f(x):
            if x not in names:
                names[x] = len(names)
            return names[x]
        key = tuple(r_rename(r, f) for r in perm)
        if best is None or key < best:
            best = key
    return best if best is not None else ()


def show_term(t):
    if t[0] == 'v':
        return 'X%s' % (t[1],)
    if not t[2]:
        return str(t[1])
    return '%s(%s)' % (t[1], ','.join(show_term(a) for a in t[2]))


def show_ray(r):
    if r[0] == 'c':
        sgn = '+' if r[1] > 0 else '-'
        if r[3]:
            return '%s%s(%s)' % (sgn, r[2], ','.join(show_term(a) for a in r[3]))
        return sgn + r[2]
    return show_term(r[1])


def show_star(rays):
    return '[' + ', '.join(show_ray(r) for r in rays) + ']'

# ---------------------------------------------------------------- execution


class Execution:
    """Correct saturated ray-injective classes of a finite constellation, by size."""

    def __init__(self, stars, nmax, max_matchings=2_000_000, max_ports=14, sel=None,
                 closed=False):
        self.stars = [tuple(s) for s in stars]
        self.nmax = nmax
        self.max_matchings = max_matchings
        self.max_ports = max_ports
        self.sel = sel
        # closed=True: Girard's closed residuals (every selected coloured port linked),
        # i.e. execution with universal stubs, i.e. explicit forms after deleting marks
        self.closed = closed
        self._partners()
        self.classes = []      # list of dicts
        self._run()

    def _partners(self):
        st = self.stars
        self.ports = [(i, k) for i, s in enumerate(st) for k in range(len(s))]
        self.part = {}
        for (i, k) in self.ports:
            li = st[i][k][1]
            self.part[(i, k)] = set()
            for (j, l) in self.ports:
                if dual(li, st[j][l][1], self.sel):
                    self.part[(i, k)].add((j, l))
        self.linkable = {p: bool(self.part[p]) for p in self.ports}
        if self.closed:
            for (i, k) in self.ports:
                r = st[i][k][1]
                if r[0] == 'c' and (self.sel is None or r[2] in self.sel):
                    self.linkable[(i, k)] = True

    def _run(self):
        st = self.stars
        m = len(st)
        seen = set()
        self.truncated = False
        for n in range(1, self.nmax + 1):
            for labels in itertools.combinations_with_replacement(range(m), n):
                ports = [(v, k) for v in range(n) for k in range(len(st[labels[v]]))
                         if self.linkable[(labels[v], k)]]
                if len(ports) % 2:
                    continue
                # links join one colour's opposite polarities: a perfect matching
                # needs, colour by colour, as many positive as negative ports
                bal = {}
                for (v, k) in ports:
                    r = st[labels[v]][k][1]
                    bal[r[2]] = bal.get(r[2], 0) + r[1]
                if any(bal.values()):
                    continue
                if len(ports) > self.max_ports:
                    self.truncated = True
                    continue
                count = [0]
                for matching in self._matchings(labels, ports):
                    count[0] += 1
                    if count[0] > self.max_matchings:
                        self.truncated = True
                        break
                    if not self._connected(n, matching):
                        continue
                    key = self._canon(labels, matching)
                    if key in seen:
                        continue
                    sol = self._solve(labels, matching)
                    if sol is None:
                        seen.add(key)
                        continue
                    seen.add(key)
                    self.classes.append(self._record(labels, matching, sol, key))

    def _matchings(self, labels, ports):
        st = self.stars
        ports = list(ports)

        def rec(rem):
            if not rem:
                yield []
                return
            p = rem[0]
            ip = (labels[p[0]], p[1])
            for q in rem[1:]:
                iq = (labels[q[0]], q[1])
                if iq in self.part[ip]:
                    rest = [x for x in rem[1:] if x != q]
                    for mm in rec(rest):
                        yield [(p, q)] + mm
        return rec(ports)

    @staticmethod
    def _connected(n, matching):
        adj = {v: set() for v in range(n)}
        for (p, q) in matching:
            adj[p[0]].add(q[0])
            adj[q[0]].add(p[0])
        seen = {0}
        stack = [0]
        while stack:
            v = stack.pop()
            for w in adj[v]:
                if w not in seen:
                    seen.add(w)
                    stack.append(w)
        return len(seen) == n

    @staticmethod
    def _canon(labels, matching):
        n = len(labels)
        groups = {}
        for v, l in enumerate(labels):
            groups.setdefault(l, []).append(v)
        glist = [groups[l] for l in sorted(groups)]
        best = None
        for perms in itertools.product(*[itertools.permutations(g) for g in glist]):
            mp = {}
            for g, pg in zip(glist, perms):
                for a, b in zip(g, pg):
                    mp[a] = b
            edges = []
            for (p, q) in matching:
                a = (mp[p[0]], p[1])
                b = (mp[q[0]], q[1])
                edges.append(tuple(sorted((a, b))))
            key = (labels, tuple(sorted(edges)))
            if best is None or key < best:
                best = key
        return best

    def _solve(self, labels, matching):
        st = self.stars
        s = {}
        for (p, q) in matching:
            rp = st[labels[p[0]]][p[1]][0]
            rq = st[labels[q[0]]][q[1]][0]
            a = r_rename(rp, lambda x, v=p[0]: (v, x))
            b = r_rename(rq, lambda x, v=q[0]: (v, x))
            s = unify(erase(a), erase(b), s)
            if s is None:
                return None
        return s

    def _record(self, labels, matching, sol, key):
        st = self.stars
        used = set()
        for (p, q) in matching:
            used.add(p)
            used.add(q)
        free = []
        for v, l in enumerate(labels):
            for k in range(len(st[l])):
                if (v, k) not in used:
                    val = r_rename(st[l][k][0], lambda x, v=v: (v, x))
                    free.append(((v, k), r_resolve(val, sol), st[l][k][1]))
        entry = canon_star([f[1] for f in free])
        return {'labels': labels, 'matching': matching, 'sol': sol, 'key': key,
                'free': free, 'entry': entry, 'size': len(labels)}

    # -- summaries
    def entries(self):
        d = {}
        for c in self.classes:
            d[c['entry']] = d.get(c['entry'], 0) + 1
        return d

    def max_size(self):
        return max([c['size'] for c in self.classes], default=0)

    def probably_finite(self):
        """Heuristic: no class in the top two sizes of the bound."""
        return self.max_size() <= self.nmax - 2 and not self.truncated

    def as_constellation(self, labelled=False):
        """Ex as a constellation: one star per class, rays renamed apart per star.
        labelled=True keeps each free port's template label (the enriched form)."""
        out = []
        for c in self.classes:
            names = {}

            def f(x):
                if x not in names:
                    names[x] = 'x%d' % len(names)
                return names[x]
            star = []
            for (_, val, label) in c['free']:
                v2 = r_rename(val, f)
                if labelled:
                    # label: the original template ray, renamed apart from the values
                    l2 = r_rename(label, lambda x, pk=_: ('l', pk, x))
                    star.append((v2, l2))
                else:
                    star.append((v2, v2))
            out.append(tuple(star))
        return out


def entries_str(d):
    return '{' + ', '.join('%s x%d' % (show_star(e), m) for e, m in sorted(d.items())) + '}'


def same_counts(d1, d2):
    return d1 == d2


def same_sets(d1, d2):
    return set(d1) == set(d2)
