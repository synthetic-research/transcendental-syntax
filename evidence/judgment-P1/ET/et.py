"""ET's own layer for the empty type (#58, C3, review 32 P2).  Evidence only.

Base: VTa's executor vta.py (copied unchanged into ex/, sha256 b321a9d428e9): sorts with ZERO, Z2,
typed duality, H3_c with bundles, P_sh with bundle shadows, (P1) applied directly ('inf').

Added here, written from the definitions:
  * single-leaf arrows at sites p (input) and q (output), the relaxed admissibility RA, exhaustiveness
    and closed-point graphs;
  * execution of the wired cut g o f, from vta.search's correct saturated diagrams of f + K + g
    (K = [+c(z), -d(z)], z : B), actualised by my own code, with three treatments of a ray left at a
    cut site:  'freeze' (R00: the ray becomes a pad), 'conceal' (ET's Ex0: the diagram is discarded,
    thesis v2 par. 56.6), and the labels of GC's Ex_sl (one labelled bundle per shadow class with at
    least two diagrams), as an option;
  * conversion to GC's gcx representation, for cross-runs on the second executor (gcx0.py);
  * observer batteries at a location, and the input-anchored sub-battery.
"""
import itertools
import os
import random
import sys
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), 'ex'))
import vta  # noqa: E402
from vta import (ONE, ZERO, Sum, Prod, ray, pad, Vr, Fn, inl, inr, pair, UNIT, values,  # noqa: E402,F401
                 terms, instances, tvars, subst, rename, solve, resolve, unifiable, in_T, sname)

TWO = Sum(ONE, ONE)
THREE = Sum(TWO, ONE)
A_, B_ = inl(UNIT), inr(UNIT)
LCON = Fn('l')          # an R00 constant, for pads


def inhabited(s):
    return len(values(s)) > 0

# ------------------------------------------------------------------ arrows ------------------


def st(g, t):
    return [ray(+1, 'p', g), ray(-1, 'q', t)]


def arrow(pairs):
    return [st(g, t) for g, t in pairs]


def fresh_var(s, stem):
    return Vr(stem, s)


def ident(s):
    if not inhabited(s):
        return []
    x = Vr('x', s)
    return arrow([(x, x)])


def const(sin, sout, c):
    if not inhabited(sin):
        return []
    return arrow([(Vr('x', sin), c)])


def full_split(sin, f):
    """the full ground split of a function given as a dict on closed values (keys repr)"""
    return arrow([(c, f[repr(c)]) for c in values(sin)])


def all_functions(sin, sout):
    pts = values(sin)
    for vals in itertools.product(values(sout), repeat=len(pts)):
        yield {repr(c): d for c, d in zip(pts, vals)}


def guards_outs(f):
    out = []
    for s_ in f:
        g = [r[3] for r in s_ if r[0] == 'S' and r[1] == +1 and r[2] == 'p']
        t = [r[3] for r in s_ if r[0] == 'S' and r[1] == -1 and r[2] == 'q']
        out.append((g, t, s_))
    return out


def is_RA(f, A, B):
    """Relaxed admissibility (ET's S2): leaf coverage per alternative.  f is typed, every star is
    exactly [+p(pi), -q(t)] (no pad, no other ray), determinate (vars(t) <= vars(pi)), and the
    guards are pairwise non-unifiable.  The empty constellation is RA at every location."""
    TY = {'p': A, 'q': B}
    if not vta.typed(f, TY):
        return False
    gs = []
    for s_ in f:
        if len(s_) != 2:
            return False
        g = [r for r in s_ if r[0] == 'S' and r[1] == +1 and r[2] == 'p']
        t = [r for r in s_ if r[0] == 'S' and r[1] == -1 and r[2] == 'q']
        if len(g) != 1 or len(t) != 1:
            return False
        if not set(tvars(t[0][3])) <= set(tvars(g[0][3])):
            return False
        gs.append(g[0][3])
    return all(not unifiable(a, b) for a, b in itertools.combinations(gs, 2))


def is_Rc_admissible(f, A, B):
    """H's R_c-admissibility (with R00's leaf coverage): RA and non-empty."""
    return len(f) > 0 and is_RA(f, A, B)


def covers(f, c):
    return any(unifiable(g[0], c) for g, t, _ in guards_outs(f) if g)


def exhaustive(f, A):
    return all(covers(f, c) for c in values(A))


def graph(f):
    """closed-point relation of an R_c-shaped candidate (stars [+p(pi), -q(t)])"""
    out = set()
    for g, t, _ in guards_outs(f):
        vs = {}
        tvars(g[0], vs)
        tvars(t[0], vs)
        ks = list(vs.items())
        for combo in itertools.product(*[values(s) for _, s in ks]):
            m = {k: c for (k, _), c in zip(ks, combo)}
            out.add((repr(subst(g[0], m)), repr(subst(t[0], m))))
    return frozenset(out)

# ------------------------------------------------------------------ execution ---------------


def relabel(X, mp):
    return [[(r[0], r[1], mp.get(r[2], r[2]), r[3]) if r[0] == 'S' else r for r in s_] for s_ in X]


def _freshen(s_):
    m = {}
    out = []

    def ren(t):
        if t[0] == 'V':
            if t[1] not in m:
                m[t[1]] = ('V', 'w%d' % len(m), t[2])
            return m[t[1]]
        return ('F', t[1], tuple(ren(a) for a in t[2]))
    for r in s_:
        out.append(('S', r[1], r[2], ren(r[3])) if r[0] == 'S' else ('P', ren(r[1])))
    return out


def execute(X, TY, cut_sites, mode='conceal', labels=False, sides=None, VB=12):
    """Ex of the union X (list of stars), from vta.search's correct saturated diagrams.
    mode: 'conceal' (Ex0) or 'freeze' (R00).  labels: GC's Ex_sl grouping by shadow (needs the
    union in U_c; sides: per-star side tags for the per-side splits).  Returns
    (list of (star, label), info) or (None, info) when a cyclic correct saturated diagram ('inf')
    or an overflow occurs."""
    P = vta.partner_table(X, TY)
    ds, inf, ovf = vta.search(X, P, VB)
    info = {'diagrams': len(ds), 'inf': inf, 'overflow': ovf, 'concealed': 0, 'frozen': 0}
    if inf or ovf:
        return None, info
    alt = {}
    if labels:
        side = sides if sides is not None else [0] * len(X)
        alt, ok, why = vta.h3c(X, side, TY, P)
        if not ok:
            info['why'] = why
            return None, info
    groups = {}
    order = []
    for verts, links in ds:
        b = solve(vta.equations(X, verts, links))
        assert b is not None
        s_ = []
        dangling = False
        for v, i in enumerate(verts):
            for p, r in enumerate(X[i]):
                if (v, p) in links:
                    continue
                if r[0] == 'S':
                    t = resolve(rename(r[3], v), b)
                    if r[2] in cut_sites:
                        if mode == 'conceal':
                            dangling = True
                        else:
                            info['frozen'] += 1
                            s_.append(('P', t))
                        continue
                    s_.append(('S', r[1], r[2], t))
                else:
                    s_.append(('P', resolve(rename(r[1], v), b)))
        if dangling:
            info['concealed'] += 1
            continue
        key = vta.canon_shadow(X, alt, verts, links) if labels else len(order)
        if key not in groups:
            groups[key] = []
            order.append(key)
        groups[key].append(_freshen(s_))
    out = []
    for n, key in enumerate(order):
        g = groups[key]
        lab = ('sl%d' % n) if (labels and len(g) >= 2) else None
        out.extend((s_, lab) for s_ in g)
    return out, info


def compose(g, f, A, B, C, mode='conceal', labels=False, wire_on_empty=True, VB=12):
    """g o f for f at {p: A, q: B} and g at {p: B, q: C} (constellations: lists of stars, or of
    (star, label) pairs).  Result at {p: A, q: C}, as a list of (star, label)."""
    def strip(X):
        return [s_ for s_, _ in X] if X and isinstance(X[0], tuple) else X

    def labs(X):
        return [l_ for _, l_ in X] if X and isinstance(X[0], tuple) else [None] * len(X)
    f0, g0 = strip(f), strip(g)
    fr = relabel(f0, {'q': 'c'})
    gr = relabel(g0, {'p': 'd'})
    TY = {'p': A, 'c': B, 'd': B, 'q': C}
    K = []
    if inhabited(B) or wire_on_empty:
        z = Vr('zK', B)
        K = [[ray(+1, 'c', z), ray(-1, 'd', z)]]
    X = fr + K + gr
    sides = ['f'] * len(fr) + ['K'] * len(K) + ['g'] * len(gr)
    if labels and (any(l_ is not None for l_ in labs(f)) or any(l_ is not None for l_ in labs(g))):
        raise NotImplementedError('labelled operands: use gcx0.ex_sl0')
    return execute(X, TY, ('c', 'd'), mode=mode, labels=labels, sides=sides, VB=VB)


def unlabel(R):
    return [s_ for s_, _ in R]

# ------------------------------------------------------------------ ~ps canonical forms ------


def _ct(t, ren):
    if t[0] == 'V':
        if t[1] not in ren:
            ren[t[1]] = len(ren)
        return 'V%d:%s' % (ren[t[1]], sname(t[2]))
    if not t[2]:
        return t[1]
    return '%s(%s)' % (t[1], ','.join(_ct(a, ren) for a in t[2]))


def canon_star(s_):
    rs = [r for r in s_]
    groups = {}
    for r in rs:
        k = ('S', r[2], r[1]) if r[0] == 'S' else ('P',)
        groups.setdefault(k, []).append(r)
    keys = sorted(groups, key=repr)
    best = None
    for perm in itertools.product(*[list(itertools.permutations(groups[k])) for k in keys]):
        seq = [r for gp in perm for r in gp]
        ren = {}
        enc = tuple((r[1], r[2], _ct(r[3], ren)) if r[0] == 'S' else ('P', _ct(r[1], ren))
                    for r in seq)
        if best is None or enc < best:
            best = enc
    return best


def canon_ps(R):
    """~ps of a list of (star, label): multiset of bundles (labelled classes; unlabelled stars as
    singletons -- inferred splits are a property of the stars, so singletons suffice for ~ps)."""
    groups = {}
    for k, (s_, lab) in enumerate(R):
        groups.setdefault(('L', lab) if lab is not None else ('F', k), []).append(canon_star(s_))
    return tuple(sorted(tuple(sorted(g)) for g in groups.values()))

# ------------------------------------------------------------------ conversion to gcx --------


def g_sort(s):
    if s == ONE:
        return '1'
    if s == ZERO:
        return '0'
    return (s[0], g_sort(s[1]), g_sort(s[2]))


def g_term(t):
    if t[0] == 'V':
        k = t[1]
        return ('v', repr(k), g_sort(t[2]))
    if t[1] == 'unit':
        return ('c', '*', ())
    return ('c', t[1], tuple(g_term(a) for a in t[2]))


def g_star(s_, pads='exempt'):
    """pads: 'exempt' drops them (inert); 'r00' -> None if a pad carries a case-sorted variable or
    a generated constructor (untyped under VH's sorting)."""
    out = []
    for r in s_:
        if r[0] == 'P':
            if pads == 'r00' and not vta.r00_term(r[1]):
                return None
            continue
        out.append((r[1], r[2], g_term(r[3])))
    return tuple(out)


def to_gcx(R, pads='exempt'):
    """list of stars or of (star, label) -> gcx sliced constellation, or None if untyped (r00)."""
    if R and isinstance(R[0], tuple) and len(R[0]) == 2 and isinstance(R[0][0], list):
        items = R
    else:
        items = [(s_, None) for s_ in R]
    out = []
    for s_, lab in items:
        g = g_star(s_, pads)
        if g is None:
            return None
        out.append((g, lab))
    return out

# ------------------------------------------------------------------ verdicts -----------------


def v_vta(M, T, TY, pads_r00=True, VB=10):
    return vta.verdict(M, T, TY, VB, pads_r00=pads_r00)


STATS = {'vta_calls': 0, 'vta_overflow': 0, 'vta_inf': 0, 'gcx_calls': 0, 'gcx_unknown': 0,
         'vtb_calls': 0, 'vtb_inexact': 0}


def stats_line():
    """bounded or undecided verdicts, counted apart: vta 'overflow' (search bound VB reached with
    nothing decided; read as not-pass), gcx 'unknown' (Betti number >= 2), vtbnd inexact (a cyclic
    component decided only within its cover bound).  'inf' is an exact verdict (P1)."""
    return 'verdict engines: %s' % STATS


def p_vta(M, T, TY, pads_r00=True, VB=10):
    v = v_vta(M, T, TY, pads_r00, VB)
    STATS['vta_calls'] += 1
    if v == 'overflow':
        STATS['vta_overflow'] += 1
    elif v == 'inf':
        STATS['vta_inf'] += 1
    return v == 'pass'


def p_gcx(M, T, TY, pads='exempt'):
    """the second executor; M, T in vta representation (or labelled lists for M)."""
    import gcx0
    Mg = to_gcx(M, pads)
    Tg = to_gcx(T, pads)
    if Mg is None or Tg is None:
        return False
    TYg = {k: g_sort(v) for k, v in TY.items()}
    r = gcx0.verdict(Mg, Tg, TYg)
    STATS['gcx_calls'] += 1
    if r == 'unknown':
        STATS['gcx_unknown'] += 1
    return r

# ------------------------------------------------------------------ observer batteries -------


def blank(k):
    return [[] for _ in range(k)]


def point(t, site='p'):
    return [[ray(-1, site, t)]]


def consumer_families(s, site='q', maxg=3, ks=(0, 1)):
    """typed consumer tests at one site: subsets of closed values as guard sets (non-unifiable),
    total patterns (eps and eta-expansions), partial patterns; with k blank stars."""
    fams = [[]]
    vals = values(s)
    for n in range(1, min(maxg, len(vals)) + 1):
        for G in itertools.combinations(vals, n):
            fams.append(list(G))
    if inhabited(s):
        for t in terms(s):
            if t not in vals:
                fams.append([t])
    out = []
    for G in fams:
        for k in ks:
            out.append([[ray(+1, site, g)] for g in G] + blank(k))
    return out


def observers(A, B, rich=True):
    """typed interface tests at {p: A, q: B}.  Each item: (test, anchored) where anchored means the
    test contains a star [-p(c)] with c closed (an input point)."""
    out = []
    Cs = consumer_families(B) if inhabited(B) else [blank(0), blank(1), blank(2)]
    pts = values(A)
    for c in pts:
        for C in Cs:
            out.append((point(c) + C, True))
    if inhabited(A):
        for t in terms(A):
            if t in pts:
                continue
            for C in Cs[:12]:
                out.append((point(t) + C, False))
    for C in Cs:
        out.append((C, False))
    if rich and inhabited(B):
        # points at the output and - rays at the output (they fail or isolate)
        for d in values(B)[:2]:
            out.append(([[ray(-1, 'q', d)]], False))
            for c in pts[:2]:
                out.append((point(c) + [[ray(-1, 'q', d)]], True))
    if rich:
        out.append(([[pad(LCON)]], False))
        for c in pts[:2]:
            out.append((point(c) + [[pad(LCON)]], True))
    return out


def separated(M1, M2, obs, TY, f=p_vta, **kw):
    for T, anch in obs:
        if f(M1, T, TY, **kw) != f(M2, T, TY, **kw):
            return T, anch
    return None


def rng(seed):
    return random.Random(seed)

# ------------------------------------------------------------------ third engine: vtbnd ------


def b_sort(s):
    if s == ONE:
        return '1'
    if s == ZERO:
        raise ValueError('vtbnd has no sort 0')
    return ('+' if s[0] == '+' else '*', b_sort(s[1]), b_sort(s[2]))


def b_term(t):
    if t[0] == 'V':
        return ('V', repr(t[1]), b_sort(t[2]) if t[2] is not None else None)
    if t[1] == 'unit':
        return ('F', '*', ())
    return ('F', t[1], tuple(b_term(a) for a in t[2]))


def b_items(R):
    if R and isinstance(R[0], tuple) and len(R[0]) == 2 and isinstance(R[0][0], list):
        items = R
    else:
        items = [(s_, None) for s_ in R]
    stars, labs = [], []
    for s_, lab in items:
        stars.append([('ray', r[1], r[2], b_term(r[3])) if r[0] == 'S' else ('pad', b_term(r[1]))
                      for r in s_])
        labs.append(lab)
    return stars, labs


def p_vtb(M, T, TY, pads='exempt'):
    """VTb's cover counter with GC's labels (vtbnd.py, copied unchanged).  Pads exempt: dropped."""
    import vtbnd
    if pads == 'exempt':
        def strip(R):
            if R and isinstance(R[0], tuple) and len(R[0]) == 2 and isinstance(R[0][0], list):
                return [([r for r in s_ if r[0] != 'P'], l_) for s_, l_ in R]
            return [[r for r in s_ if r[0] != 'P'] for s_ in R]
        M, T = strip(M), strip(T)
    try:
        Ms, Ml = b_items(M)
        Ts, Tl = b_items(T)
        TYb = {k: b_sort(v) for k, v in TY.items() if inhabited(v)}
    except ValueError:
        return None          # not applicable: a sort containing 0
    labels = Ml + Tl
    r, info = vtbnd.verdict(Ms, Ts, TYb, labels=labels if any(l_ is not None for l_ in labels) else None,
                            detail=True)
    STATS['vtb_calls'] += 1
    if info.get('exact') is False or info.get('overflow'):
        STATS['vtb_inexact'] += 1
    return r

# ------------------------------------------------------------------ iterated concealing ------


def conceal_star(X, internal, TY):
    """Resolution B's reduction of a union before the pole: repeatedly remove every star holding a
    ray at an internal case-typed site that has no ray of the opposite sign at that site in the
    current union.  Returns the indices (into X) of the remaining stars, in order."""
    cur = list(range(len(X)))
    while True:
        signs = {}
        for i in cur:
            for r in X[i]:
                if r[0] == 'S' and r[2] in internal and r[2] in TY:
                    signs.setdefault(r[2], set()).add(r[1])
        keep = []
        for i in cur:
            bad = any(r[0] == 'S' and r[2] in internal and r[2] in TY and -r[1] not in signs.get(r[2], set())
                      for r in X[i])
            if not bad:
                keep.append(i)
        if len(keep) == len(cur):
            return keep
        cur = keep
