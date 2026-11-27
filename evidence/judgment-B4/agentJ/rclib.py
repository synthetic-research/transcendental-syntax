"""Agent J (B4): case-defined arrows of the baseline regime R_c^0, abstractly and as constellations.

Evidence only.  Standard library only.  Terms, rays and unification follow agent K's kexec.py
(copied unchanged into this folder); everything else is new.

Terms: ('v', name) | ('f', head, args).  Rays: ('s', sign, site, payload) | ('p', payload).

Encoding of the base types (the signature of R00 extended by fresh symbols, see the report):
  finite type F with constants c_1..c_n : fresh nullary symbols  F.c  (e.g. 'B.a', 'E.x');
  N                                    : fresh nullary 'N.0' and fresh unary 'N.s'.
No fresh symbol occurs in R00's signature (l, r, g, the binary '.', unary h), so a pattern
unifies with a constant F.c iff it is F.c or a variable.

A case-defined arrow h : G_1 par ... par G_n -> D_1 par ... par D_m is
  dom   : list of base type names, cod : list of base type names,
  phi   : phi[k] = the input leaf to which output k is attached,
  alts  : alts[j] = list of (pattern, {k: output term}) for the input leaf j; the k range over
          phi^{-1}(j).  Star of an alternative: [+p_j(pattern), -q_k(t_k) : phi(k) = j].
"""
import itertools

FIN = {
    'U': ['u'],
    'B': ['a', 'b'],
    'E': ['x', 'y', 'z'],
}


def add_finite(name, consts):
    FIN[name] = list(consts)


V = lambda n: ('v', n)


def C(F, c):
    return ('f', '%s.%s' % (F, c), ())


Z = ('f', 'N.0', ())


def S(t):
    return ('f', 'N.s', (t,))


def num(n, base=Z):
    t = base
    for _ in range(n):
        t = S(t)
    return t


def is_var(t):
    return t[0] == 'v'


def term_vars(t, acc=None):
    acc = set() if acc is None else acc
    if t[0] == 'v':
        acc.add(t[1])
    else:
        for a in t[2]:
            term_vars(a, acc)
    return acc


def rename(t, tag):
    if t[0] == 'v':
        return ('v', (tag, t[1]))
    return ('f', t[1], tuple(rename(a, tag) for a in t[2]))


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
    """Robinson unification with occurs check (as in kexec.py); triangular substitution or None."""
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


def unifiable(t, u):
    return unify([(rename(t, 0), rename(u, 1))]) is not None


# ---------------------------------------------------------------- closed points of base types

def is_finite(T):
    return T in FIN


def closed_points(T, bound=6):
    if is_finite(T):
        return [C(T, c) for c in FIN[T]]
    if T == 'N':
        return [num(n) for n in range(bound)]
    raise ValueError(T)


def decode_point(T, t):
    """A closed point as a plain value: the constant's name, or the numeral's value."""
    if is_finite(T):
        assert t[0] == 'f' and not t[2] and t[1].startswith(T + '.'), (T, t)
        return t[1][len(T) + 1:]
    if T == 'N':
        n = 0
        while t[1] == 'N.s':
            n += 1
            t = t[2][0]
        assert t == Z, t
        return n
    raise ValueError(T)


def encode_point(T, v):
    return C(T, v) if is_finite(T) else num(v)


# ---------------------------------------------------------------- case-defined arrows

class Arrow:
    def __init__(self, dom, cod, phi, alts):
        self.dom = list(dom)
        self.cod = list(cod)
        self.phi = list(phi)
        self.alts = [list(a) for a in alts]
        assert len(self.alts) == len(self.dom)
        assert len(self.phi) == len(self.cod)
        for j, al in enumerate(self.alts):
            for pat, outs in al:
                assert set(outs) == {k for k in range(len(cod)) if phi[k] == j}, (j, outs, phi)

    def __repr__(self):
        return show_arrow(self)


def tstr(t):
    if t[0] == 'v':
        v = t[1]
        return str(v) if not isinstance(v, tuple) else 'v' + '_'.join(map(str, flat(v)))
    if t[1] == 'N.s':
        n, u = 0, t
        while u[0] == 'f' and u[1] == 'N.s':
            n += 1
            u = u[2][0]
        if u == Z:
            return str(n)
        return 's^%d(%s)' % (n, tstr(u)) if n > 1 else 's(%s)' % tstr(u)
    if t == Z:
        return '0'
    if not t[2]:
        return t[1].split('.')[-1] if '.' in t[1] and t[1] != '.' else t[1]
    if t[1] == '.':
        return '(%s.%s)' % (tstr(t[2][0]), tstr(t[2][1]))
    return '%s(%s)' % (t[1], ','.join(tstr(a) for a in t[2]))


def flat(v):
    if isinstance(v, tuple):
        out = []
        for x in v:
            out.extend(flat(x))
        return out
    return [v]


def show_arrow(h):
    parts = []
    for j, al in enumerate(h.alts):
        for pat, outs in al:
            parts.append('[+p%d(%s)%s]' % (j, tstr(pat), ''.join(', -q%d(%s)' % (k, tstr(outs[k]))
                                                                 for k in sorted(outs))))
    return ' + '.join(parts)


def single(dom_T, cod_T, t):
    """The single-rule unary arrow x |-> t."""
    return Arrow([dom_T], [cod_T], [0], [[(V('x'), {0: t})]])


def identity(T):
    return single(T, T, V('x'))


def split_of(T, depth=1):
    """The exhaustive constructor split of the identity on a base type."""
    if is_finite(T):
        return Arrow([T], [T], [0], [[(C(T, c), {0: C(T, c)}) for c in FIN[T]]])
    if T == 'N':
        al = [(num(i), {0: num(i)}) for i in range(depth)]
        al.append((num(depth, V('x')), {0: num(depth, V('x'))}))
        return Arrow(['N'], ['N'], [0], [al])
    raise ValueError(T)


def from_function(F, A, f):
    """The canonical split of a function on the constants of the finite type F, values closed
    points of A (given as plain values)."""
    return Arrow([F], [A], [0], [[(C(F, c), {0: encode_point(A, f[c])}) for c in FIN[F]]])


def from_nmap(A, K, head, tail):
    """The canonical split of a finitely patterned map N -> A: S^i(0) |-> head[i] (i < K) and
    S^K(x) |-> tail, with tail ('c', value) or ('s', j) meaning S^j(x) (A = N)."""
    al = [(num(i), {0: encode_point(A, head[i])}) for i in range(K)]
    if tail[0] == 'c':
        al.append((num(K, V('x')), {0: encode_point(A, tail[1])}))
    else:
        assert A == 'N'
        al.append((num(K, V('x')), {0: num(tail[1], V('x'))}))
    return Arrow(['N'], [A], [0], [al])


def compose(h, g):
    """g o h by branchwise substitution: for each alternative of h at input j, and each choice of
    an alternative of g at every output of h attached to j, unify jointly; keep the solvable ones."""
    assert h.cod == g.dom, (h.cod, g.dom)
    phi = [h.phi[g.phi[l]] for l in range(len(g.cod))]
    alts = []
    for j, al in enumerate(h.alts):
        ks = sorted(k for k in range(len(h.cod)) if h.phi[k] == j)
        new = []
        for ai, (pat, outs) in enumerate(al):
            for choice in itertools.product(*[range(len(g.alts[k])) for k in ks]):
                eqs = []
                for k, bi in zip(ks, choice):
                    gpat = g.alts[k][bi][0]
                    eqs.append((rename(outs[k], ('h', ai)), rename(gpat, ('g', k, bi))))
                s = unify(eqs)
                if s is None:
                    continue
                newouts = {}
                for k, bi in zip(ks, choice):
                    for l, t in g.alts[k][bi][1].items():
                        newouts[l] = resolve(rename(t, ('g', k, bi)), s)
                newpat = resolve(rename(pat, ('h', ai)), s)
                new.append(norm_vars(newpat, newouts))
        alts.append(new)
    return Arrow(h.dom, g.cod, phi, alts)


def norm_vars(pat, outs):
    """Rename the variables of one alternative to x0, x1, ... in order of appearance."""
    ren = {}

    def go(t):
        if t[0] == 'v':
            if t[1] not in ren:
                ren[t[1]] = 'x%d' % len(ren)
            return ('v', ren[t[1]])
        return ('f', t[1], tuple(go(a) for a in t[2]))
    p2 = go(pat)
    o2 = {k: go(outs[k]) for k in sorted(outs)}
    return (p2, o2)


def par(h, g):
    """h par g: concatenation of inputs and outputs."""
    n, m = len(h.dom), len(h.cod)
    phi = list(h.phi) + [p + n for p in g.phi]
    alts = [list(a) for a in h.alts] + [[(pat, {k + m: t for k, t in outs.items()}) for pat, outs in al]
                                         for al in g.alts]
    return Arrow(h.dom + g.dom, h.cod + g.cod, phi, alts)


def delta(dom):
    """The generic comultiplication of a par-product: outputs (copy 1 of all leaves, copy 2 of
    all leaves); leaf j sends x to outputs j and n + j."""
    n = len(dom)
    phi = list(range(n)) + list(range(n))
    alts = [[(V('x'), {j: V('x'), n + j: V('x')})] for j in range(n)]
    return Arrow(dom, dom + dom, phi, alts)


def eps(dom):
    return Arrow(dom, [], [], [[(V('x'), {})] for _ in dom])


def proj(dom, keep):
    """The projection of a par-product onto the leaves in `keep` (in order)."""
    phi = list(keep)
    alts = [[(V('x'), ({keep.index(j): V('x')} if j in keep else {}))] for j in range(len(dom))]
    return Arrow(dom, [dom[j] for j in keep], phi, alts)


def tuple_arrow(dom, cod, phi, unary):
    """An arrow given by unary case-defined maps per output: unary[k] is an Arrow [dom[phi[k]]] ->
    [cod[k]]; outputs attached to one input are combined by joint refinement (pairing)."""
    alts = []
    for j in range(len(dom)):
        ks = [k for k in range(len(cod)) if phi[k] == j]
        if not ks:
            alts.append([(V('x'), {})])
            continue
        cur = [(V('x'), {})]
        for k in ks:
            nxt = []
            for pat, outs in cur:
                for upat, uouts in unary[k].alts[0]:
                    s = unify([(rename(pat, 'c'), rename(upat, 'u'))])
                    if s is None:
                        continue
                    o = {kk: resolve(rename(t, 'c'), s) for kk, t in outs.items()}
                    o[k] = resolve(rename(uouts[0], 'u'), s)
                    nxt.append(norm_vars(resolve(rename(pat, 'c'), s), o))
            cur = nxt
        alts.append(cur)
    return Arrow(dom, cod, phi, alts)


# ---------------------------------------------------------------- presentation equality (~ps)

def canon_term(t, ren):
    if t[0] == 'v':
        if t[1] not in ren:
            ren[t[1]] = len(ren)
        return ('v', ren[t[1]])
    return ('f', t[1], tuple(canon_term(a, ren) for a in t[2]))


def canon_alt(pat, outs):
    ren = {}
    p = canon_term(pat, ren)
    return (p, tuple((k, canon_term(outs[k], ren)) for k in sorted(outs)))


def canon_ps(h):
    """~ps: per input leaf, the multiset of alternatives up to renaming; phi; types."""
    return (tuple(h.dom), tuple(h.cod), tuple(h.phi),
            tuple(tuple(sorted((canon_alt(p, o) for p, o in al), key=repr)) for al in h.alts))


# ---------------------------------------------------------------- stellar encoding

def to_stars(h, insite=lambda j: 'p%d' % j, outsite=lambda k: 'q%d' % k):
    stars = []
    meta = []
    for j, al in enumerate(h.alts):
        for ai, (pat, outs) in enumerate(al):
            st = [('s', 1, insite(j), pat)] + [('s', -1, outsite(k), outs[k]) for k in sorted(outs)]
            stars.append(st)
            meta.append((j, ai))
    return stars, meta


def from_stars(stars, dom, cod, insite=lambda j: 'p%d' % j, outsite=lambda k: 'q%d' % k):
    """Read a constellation back as a case-defined arrow (it must have the shape of Lemma S_c)."""
    ins = {insite(j): j for j in range(len(dom))}
    outs_ = {outsite(k): k for k in range(len(cod))}
    alts = [[] for _ in dom]
    phi = [None] * len(cod)
    for st in stars:
        assert all(r[0] == 's' for r in st), ('plain ray', st)
        inr = [r for r in st if r[2] in ins]
        assert len(inr) == 1 and inr[0][1] == 1, ('shape', st)
        j = ins[inr[0][2]]
        o = {}
        for r in st:
            if r[2] in outs_:
                assert r[1] == -1
                k = outs_[r[2]]
                o[k] = r[3]
                assert phi[k] in (None, j), ('output attached to two inputs', st)
                phi[k] = j
            else:
                assert r[2] in ins
        alts[j].append(norm_vars(inr[0][3], o))
    assert None not in phi, ('unheld output', phi)
    return Arrow(dom, cod, phi, alts)


# ---------------------------------------------------------------- the semantic layer (eta-normal forms)

def depth(t):
    d = 0
    while t[0] == 'f' and t[1] == 'N.s':
        d += 1
        t = t[2][0]
    return d


def eval_alt_on(al, point):
    """The unique alternative of `al` whose pattern matches the closed point; its output terms
    instantiated.  Raises if none or several match (non-exhaustive or overlapping)."""
    hits = []
    for pat, outs in al:
        s = unify([(rename(pat, 'P'), point)])
        if s is not None:
            hits.append({k: resolve(rename(t, 'P'), s) for k, t in outs.items()})
    if len(hits) != 1:
        raise ValueError('%d alternatives match %s' % (len(hits), tstr(point)))
    return hits[0]


def unary_sem(h, j):
    """The eta-normal form of the outputs attached to input j: a hashable description.
    Finite input: ('fin', ((value tuple) per constant)).  N input: ('N', K, head, tail) minimal."""
    T = h.dom[j]
    ks = sorted(k for k in range(len(h.cod)) if h.phi[k] == j)
    al = h.alts[j]
    if is_finite(T):
        rows = []
        for c in FIN[T]:
            o = eval_alt_on(al, C(T, c))
            row = []
            for k in ks:
                assert not term_vars(o[k]), ('fresh variable in an output', tstr(o[k]))
                row.append(decode_point(h.cod[k], o[k]))
            rows.append(tuple(row))
        return ('fin', tuple(ks), tuple(rows))
    assert T == 'N'
    dmax = max(depth(p) for p, _ in al)
    head = []
    for i in range(dmax):
        o = eval_alt_on(al, num(i))
        head.append(tuple(decode_point(h.cod[k], o[k]) for k in ks))
    # tail: the outputs on S^dmax(x) for a generic x
    hits = []
    for pat, outs in al:
        s = unify([(rename(pat, 'P'), num(dmax, V('X')))])
        if s is not None:
            # the generic point must be an instance of the pattern (no constraint on X)
            if resolve(V('X'), s)[0] != 'v' and resolve(V('X'), s) != V('X'):
                continue
            hits.append({k: resolve(rename(t, 'P'), s) for k, t in outs.items()})
    assert len(hits) == 1, ('tail', len(hits))
    tail = []
    for k in ks:
        t = hits[0][k]
        if not term_vars(t):
            tail.append(('c', decode_point(h.cod[k], t)))
        else:
            assert h.cod[k] == 'N' and term_vars(t) == {'X'}, ('ill-typed or fresh tail', tstr(t))
            d = depth(t)
            base = t
            for _ in range(d):
                base = base[2][0]
            assert base[0] == 'v', ('ill-typed tail', tstr(t))
            tail.append(('s', d))
    K, tail = dmax, tuple(tail)
    # minimise jointly
    while K > 0:
        prev = head[K - 1]
        ok = True
        newtail = []
        for (kind, v), pv in zip(tail, prev):
            if kind == 'c':
                ok = ok and pv == v
                newtail.append((kind, v))
            else:
                ok = ok and v >= 1 and pv == v - 1
                newtail.append((kind, v - 1))
        if not ok:
            break
        K -= 1
        head = head[:K]
        tail = tuple(newtail)
    return ('N', tuple(ks), K, tuple(head), tail)


def sem(h):
    """The semantic (eta-normal) form of an arrow: (types, phi, per-input normal forms).  Under
    (J-H2) and (J-H3) two arrows are identified by the observational equality iff their
    semantic forms are equal."""
    return (tuple(h.dom), tuple(h.cod), tuple(h.phi), tuple(unary_sem(h, j) for j in range(len(h.dom))))


def apply_sem(h, pts):
    """Apply an arrow to a tuple of closed points (plain values); returns the output values."""
    out = [None] * len(h.cod)
    for j, T in enumerate(h.dom):
        o = eval_alt_on(h.alts[j], encode_point(T, pts[j]))
        for k, t in o.items():
            out[k] = decode_point(h.cod[k], t)
    return tuple(out)
