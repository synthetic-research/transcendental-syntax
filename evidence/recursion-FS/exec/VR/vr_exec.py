"""VR's independent executor (standard library only).

Scope: constellations whose stars have at most two rays (every B_rec member star has exactly two;
the interface tests used here have one or two).  Then every diagram (finite connected multigraph
of star occurrences, each ray used at most once) is a path or a cycle, so diagrams are enumerated
as sequences.  Definitions follow H's R_c (s1.2) with VH's repairs, as fixed in TFa's brief:

- typed duality: two rays are dual iff opposite signs and the same site (every site here is
  case-typed: i, o, internal sites, wiring sites);
- saturation is static: an unlinked ray must have no dual anywhere in the union;
- correctness: the edge equations, with every vertex's variables renamed apart, are solvable
  (Robinson unification with occurs check; all terms used here are well sorted);
- shadows (i) "trace": every star is replaced by its per-side split (stars of one side holding a +
  ray at one site, when there are at least two), every ray by its bundle (label, site, sign);
- shadows (ii) "interface": every maximal run of member vertices that has a ray (linked or free)
  at i or o is replaced by one vertex ('M') with its interface ports; closed member cycles keep
  their trace shadows;
- pole: exactly one shadow class (up to isomorphism: paths up to reversal, cycles up to rotation
  and reflection) among the correct saturated diagrams; universe checked separately (hand, or the
  small skeleton check below).

Search: every start star and start ray, extended ray by ray up to VB vertices, pruned as soon as
the equations are unsolvable (monotone).  overflow = some solvable diagram could still be extended
at VB (the class list may then be incomplete)."""

import itertools

# ---------------------------------------------------------------- terms
def V(n):
    return ('V', n)

def F(f, *a):
    return ('F', f, tuple(a))

Z = F('0')
def s(t, k=1):
    for _ in range(k):
        t = F('s', t)
    return t
def num(n):
    return s(Z, n)
A = F('a')
B = F('b')
STAR = F('*')
def pair(x, y):
    return F('pair', x, y)

def ren(t, tag):
    if t[0] == 'V':
        return ('V', (t[1], tag))
    return ('F', t[1], tuple(ren(x, tag) for x in t[2]))

def walk(t, sub):
    while t[0] == 'V' and t[1] in sub:
        t = sub[t[1]]
    return t

def occurs(n, t, sub):
    t = walk(t, sub)
    if t[0] == 'V':
        return t[1] == n
    return any(occurs(n, x, sub) for x in t[2])

def unify(eqs, sub):
    sub = dict(sub)
    stack = list(eqs)
    while stack:
        a, b = stack.pop()
        a, b = walk(a, sub), walk(b, sub)
        if a == b:
            continue
        if a[0] == 'V':
            if occurs(a[1], b, sub):
                return None
            sub[a[1]] = b
        elif b[0] == 'V':
            if occurs(b[1], a, sub):
                return None
            sub[b[1]] = a
        else:
            if a[1] != b[1] or len(a[2]) != len(b[2]):
                return None
            stack.extend(zip(a[2], b[2]))
    return sub

def resolve(t, sub):
    t = walk(t, sub)
    if t[0] == 'V':
        return t
    return ('F', t[1], tuple(resolve(x, sub) for x in t[2]))

def tstr(t):
    if t[0] == 'V':
        return str(t[1]) if not isinstance(t[1], tuple) else '%s_%s' % t[1]
    if t[1] == 's':
        k, u = 0, t
        while u[0] == 'F' and u[1] == 's':
            k += 1
            u = u[2][0]
        if u == Z:
            return str(k)
        return 's^%d(%s)' % (k, tstr(u)) if k > 1 else 's(%s)' % tstr(u)
    if not t[2]:
        return t[1]
    return '%s(%s)' % (t[1], ','.join(tstr(x) for x in t[2]))

# ---------------------------------------------------------------- rays and stars
def P(site, t):
    return (+1, site, t)
def N(site, t):
    return (-1, site, t)

def dual(r1, r2):
    return r1[0] == -r2[0] and r1[1] == r2[1]

def splits(stars, side):
    """per-side splits: label of each star."""
    lab = {}
    for sd in set(side):
        sites = {r[1] for g, st in enumerate(stars) if side[g] == sd for r in st if r[0] == +1}
        for site in sites:
            hs = [g for g, st in enumerate(stars) if side[g] == sd and any(r[0] == +1 and r[1] == site for r in st)]
            if len(hs) >= 2:
                for g in hs:
                    if g in lab:
                        raise ValueError('star in two splits')
                    lab[g] = (sd, 'split', site)
    for g in range(len(stars)):
        lab.setdefault(g, (side[g], 'star', g))
    return lab

# ---------------------------------------------------------------- diagrams (paths and cycles)
def enum(stars, VB):
    """returns (list of correct saturated diagrams, overflow).
    A diagram is ('path'|'cycle', [(g, in_ray, out_ray)], sub); in_ray/out_ray are ray indices
    or None (path ends)."""
    n = len(stars)
    for st in stars:
        assert len(st) <= 2
    hasdual = {}
    for g in range(n):
        for j in range(len(stars[g])):
            hasdual[(g, j)] = any(dual(stars[g][j], stars[h][k])
                                  for h in range(n) for k in range(len(stars[h])) if (h, k) != (g, j))
    out = []
    ovf = [False]

    def other(g, j):
        rs = [k for k in range(len(stars[g])) if k != j]
        return rs[0] if rs else None

    def term(v, g, j):
        return ren(stars[g][j][2], v)

    def consider_path(seq, sub):
        # seq: list of (g, in, out) with first in=free-start ray, last out=free-end ray
        free = []
        for (g, a, b) in seq:
            pass
        # free rays: start vertex's 'start' ray, end vertex's 'end' ray
        (g0, s0, _) = seq[0]
        (gl, _, el) = seq[-1]
        frees = []
        if len(seq) == 1:
            frees = [(g0, j) for j in range(len(stars[g0]))]
        else:
            if s0 is not None:
                frees.append((g0, s0))
            if el is not None:
                frees.append((gl, el))
        if all(not hasdual[f] for f in frees):
            out.append(('path', list(seq), sub))

    # single-vertex diagrams
    for g in range(n):
        consider_path([(g, None, None)], {}) if False else None
    for g in range(n):
        frees = [(g, j) for j in range(len(stars[g]))]
        if all(not hasdual[f] for f in frees):
            out.append(('path', [(g, None, None)], {}))

    def extend(seq, sub, start_ray):
        # seq[-1] = (g, in, out) where out is the ray to link next (not None)
        g, a, b = seq[-1]
        v = len(seq) - 1
        tb = term(v, g, b)
        for h in range(n):
            for k in range(len(stars[h])):
                if not dual(stars[g][b], stars[h][k]):
                    continue
                # close a cycle back to the start vertex's start ray?
                if h == seq[0][0] and k == start_ray and len(seq) >= 1:
                    # link last out-ray to vertex 0's start ray
                    if not (len(seq) == 1 and b == start_ray):
                        s2 = unify([(tb, term(0, h, k))], sub)
                        if s2 is not None:
                            out.append(('cycle', [(seq[0][0], start_ray, seq[0][2])] + seq[1:], s2))
                if len(seq) >= VB:
                    s2 = unify([(tb, term(len(seq), h, k))], sub)
                    if s2 is not None:
                        ovf[0] = True
                    continue
                w = len(seq)
                s2 = unify([(tb, term(w, h, k))], sub)
                if s2 is None:
                    continue
                nb = other(h, k)
                # option 1: end the path at h (its other ray, if any, stays free)
                seq_end = seq + [(h, k, nb)]
                frees = []
                if start_ray is not None:
                    frees.append((seq[0][0], start_ray))
                if nb is not None:
                    frees.append((h, nb))
                if all(not hasdual[f] for f in frees):
                    out.append(('path', [(seq[0][0], start_ray, seq[0][2])] + seq[1:] + [(h, k, None)], s2))
                # option 2: continue through h's other ray
                if nb is not None:
                    extend(seq + [(h, k, nb)], s2, start_ray)

    for g in range(n):
        for b in range(len(stars[g])):
            start_ray = other(g, b)
            extend([(g, start_ray, b)], {}, start_ray)
    return out, ovf[0]

# ---------------------------------------------------------------- shadows
def vertex_code(stars, lab, g, a, b, mode_label=None):
    L = lab[g] if mode_label is None else mode_label
    def bund(j):
        if j is None:
            return None
        r = stars[g][j]
        return (L, r[1], r[0])
    frees = tuple(sorted(bund(j) for j in range(len(stars[g])) if j not in (a, b)))
    return (L, bund(a), bund(b), frees)

def rev_code(c):
    return (c[0], c[2], c[1], c[3])

def path_canon(codes):
    # codes are compared through repr (they mix str, tuples and None)
    f = tuple(repr(c) for c in codes)
    r = tuple(repr(rev_code(c)) for c in reversed(codes))
    return ('path', min(f, r))

def cycle_canon(codes):
    n = len(codes)
    best = None
    for seqs in ([repr(c) for c in codes], [repr(rev_code(c)) for c in reversed(codes)]):
        for k in range(n):
            t = tuple(seqs[k:] + seqs[:k])
            if best is None or t < best:
                best = t
    return ('cycle', best)

def shadow(stars, side, lab, diag, mode, iface=('i', 'o')):
    kind, seq, _ = diag
    # free/linked status: in path, first vertex's 'in' is its start (free) ray -> treat as free
    norm = []
    for idx, (g, a, b) in enumerate(seq):
        if kind == 'path':
            # the start vertex's start ray and the end vertex's end ray are free
            ai = a if idx > 0 else None
            bi = b if idx < len(seq) - 1 else None
            norm.append((g, ai, bi))
        else:
            norm.append((g, a, b))
    if mode == 'i' or kind == 'cycle' and all(side[g] == 'M' for (g, _, _) in norm):
        codes = [vertex_code(stars, lab, g, a, b) for (g, a, b) in norm]
        return path_canon(codes) if kind == 'path' else cycle_canon(codes)
    # mode ii: collapse maximal runs of member vertices that touch the interface
    def touches(run):
        return any(r[1] in iface for (g, _, _) in run for r in stars[g])
    items = list(norm)
    # for cycles, rotate so that position 0 is a non-member vertex (cycle not all-member here)
    if kind == 'cycle':
        k0 = next(i for i, (g, _, _) in enumerate(items) if side[g] != 'M')
        items = items[k0:] + items[:k0]
    codes = []
    i = 0
    while i < len(items):
        g, a, b = items[i]
        if side[g] != 'M':
            codes.append(vertex_code(stars, lab, g, a, b))
            i += 1
            continue
        j = i
        while j < len(items) and side[items[j][0]] == 'M':
            j += 1
        run = items[i:j]
        if not touches(run):
            codes.extend(vertex_code(stars, lab, gg, aa, bb) for (gg, aa, bb) in run)
        else:
            ga, aa, _ = run[0]
            gb, _, bb = run[-1]
            ina = None if aa is None else ('M', stars[ga][aa][1], stars[ga][aa][0])
            outb = None if bb is None else ('M', stars[gb][bb][1], stars[gb][bb][0])
            # free interface rays of the run (path ends): rays not linked, at i/o
            frees = []
            for (gg, x, y) in run:
                for jj, r in enumerate(stars[gg]):
                    if jj not in (x, y) and r[1] in iface:
                        frees.append(('M', r[1], r[0]))
            codes.append(('M', ina, outb, tuple(sorted(frees))))
        i = j
    return path_canon(codes) if kind == 'path' else cycle_canon(codes)

# ---------------------------------------------------------------- universe (skeleton check)
def universe(M, T):
    """H3_c on the skeleton in which M is one vertex with ports (i,+), (o,-) of multiplicity 1;
    test splits are one vertex each with bundles; test stars otherwise vertex per star."""
    ports = []
    if any(r[0] == +1 and r[1] == 'i' for st in M for r in st):
        ports.append(('M', 'i', +1, 1))
    if any(r[0] == -1 and r[1] == 'o' for st in M for r in st):
        ports.append(('M', 'o', -1, 1))
    side = ['T'] * len(T)
    lab = splits(T, side)
    seen = set()
    for g, st in enumerate(T):
        L = lab[g]
        if L[1] == 'split':
            if L in seen:
                continue
            seen.add(L)
            prof = {}
            for r in st:
                prof[(r[1], r[0])] = prof.get((r[1], r[0]), 0) + 1
            for (site, sg), m in prof.items():
                ports.append((L, site, sg, m))
        else:
            for j, r in enumerate(st):
                ports.append((('Tstar', g, j), r[1], r[0], 1))
    for p in ports:
        partners = [q for q in ports if q is not p and q[1] == p[1] and q[2] == -p[2]]
        if len(partners) > 1:
            return False
        if partners and p[3] > 1:
            return False
    return True

# ---------------------------------------------------------------- pole
def classes(M, T, mode, VB):
    stars = list(M) + list(T)
    side = ['M'] * len(M) + ['T'] * len(T)
    lab = splits(stars, side)
    diags, ovf = enum(stars, VB)
    keys = set(shadow(stars, side, lab, d, mode) for d in diags)
    return keys, diags, ovf

def verdict(M, T, mode, VB, check_universe=True):
    if check_universe and not universe(M, T):
        return 'fail(universe)', 0, False
    keys, diags, ovf = classes(M, T, mode, VB)
    k = len(keys)
    if k >= 2:
        v = 'fail'
    elif k == 1:
        v = 'pass?' if ovf else 'pass'
    else:
        v = 'fail?' if ovf else 'fail'
    return v, k, ovf

# ---------------------------------------------------------------- runs (deterministic members)
def run(M, c, maxsteps=10000):
    """closed run of a B_rec member from closed input c: list of star indices and the output."""
    site, val, trace = 'i', c, []
    for _ in range(maxsteps):
        hits = []
        for g, st in enumerate(M):
            h, t = st[0], st[1]
            if h[0] == +1 and h[1] == site:
                sub = unify([(ren(h[2], 'x'), val)], {})
                if sub is not None:
                    hits.append((g, resolve(ren(t[2], 'x'), sub), t[1]))
        if len(hits) != 1:
            return trace, None if not hits else 'nondet'
        g, val, site = hits[0]
        trace.append(g)
        if site == 'o':
            return trace, val
    return trace, 'diverge'

def shape_violations(M, i='i', o='o'):
    bad = []
    K = sorted({r[1] for st in M for r in st} - {i, o})
    for st in M:
        if len(st) != 2 or st[0][0] != +1 or st[1][0] != -1:
            bad.append('S2')
            continue
        if st[0][1] not in [i] + K:
            bad.append('S2 head')
        if st[1][1] not in K + [o]:
            bad.append('S2 tail')
    for k in K:
        if not any(st[0][1] == k for st in M):
            bad.append('S7 no head at %s' % k)
        if not any(st[1][1] == k for st in M):
            bad.append('S6 no caller at %s' % k)
    return bad

def cstr(M):
    return ' + '.join('[' + ', '.join(('+' if r[0] > 0 else '-') + r[1] + '(' + tstr(r[2]) + ')' for r in st) + ']'
                      for st in M)
