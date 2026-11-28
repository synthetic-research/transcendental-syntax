"""Agent TS (#58 C3, type formers): generated finite types with nested sorts, single-leaf arrows,
the uniform pullback construction, and the mediator construction. Evidence only.

Base: vh.py is verifier VH's executor, copied UNCHANGED (sha256 prefix 1ff310dea0aa). This module
overrides, by assignment into vh's namespace, exactly the three functions of vh.py that depend on
the shape of a sort, so that a sort may be a generated type expression:
  * vh.in_T  -- membership of a payload in T_tau (nested sorts);
  * vh._ct   -- canonical text of a term (used by the ~ps / ~E canonical forms);
  * vh.tstr  -- printing.
Everything else (typed duality D_c, splits per side, H3_c on the skeleton, the pole P_sh with
shadows labelled (site, sign, rank), the diagram search, the wired cut, ~ps, ~E) is VH's code.

Types: ONE = ('1',), ('+', s, t), ('x', s, t).  Constructors: * (nullary), inl, inr (unary),
pair (binary).  Variables carry their sort: ('v', name, sort).
Single-leaf arrows Theta -> Delta: (tin, tout, stars); each star is [+p0(guard), -q0(output)].
"""
import itertools
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import vh  # noqa: E402
from vh import ray, mgu, resolve, scoped, substitute, tvars, unifiable, canon_ps  # noqa: E402,F401

# ------------------------------------------------------------------ types ---------------------
ONE = ('1',)


def SUM(a, b):
    return ('+', a, b)


def PROD(a, b):
    return ('x', a, b)


def tystr(t):
    if t == ONE:
        return '1'
    if isinstance(t, str):
        return t
    op = '+' if t[0] == '+' else 'x'
    return '(%s%s%s)' % (tystr(t[1]), op, tystr(t[2]))


B = SUM(ONE, ONE)                 # 2 = 1+1
AA = SUM(ONE, ONE)                # A(a) = 1+1
AB = ONE                          # A(b) = 1
E = SUM(AA, AB)                   # (1+1)+1, built by +
BB = PROD(B, B)                   # 2x2, needs x

# ------------------------------------------------------------------ terms ---------------------
STAR = ('f', '*', ())


def INL(t):
    return ('f', 'inl', (t,))


def INR(t):
    return ('f', 'inr', (t,))


def PAIR(a, b):
    return ('f', 'pair', (a, b))


A_PT = INL(STAR)    # a
B_PT = INR(STAR)    # b

_ctr = [0]


def fv(sort, stem='v'):
    """A fresh variable of the given sort."""
    _ctr[0] += 1
    return ('v', '%s%d' % (stem, _ctr[0]), sort)


def ground(ty):
    """Closed points of a generated type, in canonical order (inl before inr, lexicographic)."""
    if ty == ONE:
        return [STAR]
    if ty[0] == '+':
        return [INL(g) for g in ground(ty[1])] + [INR(g) for g in ground(ty[2])]
    if ty[0] == 'x':
        return [PAIR(g, h) for g in ground(ty[1]) for h in ground(ty[2])]
    raise ValueError(ty)


def size(ty):
    return len(ground(ty))


def in_T(t, ty, mode='full'):
    """t in T_ty for a generated type ty (nested sorts). Variables must carry exactly sort ty."""
    if isinstance(ty, str):
        return _orig_in_T(t, ty, mode)
    if t[0] == 'v':
        return True if mode == 'nosort' else t[2] == ty
    if ty == ONE:
        return t == STAR
    if ty[0] == '+':
        if t[1] == 'inl' and len(t[2]) == 1:
            return in_T(t[2][0], ty[1], mode)
        if t[1] == 'inr' and len(t[2]) == 1:
            return in_T(t[2][0], ty[2], mode)
        return False
    if ty[0] == 'x':
        return (t[1] == 'pair' and len(t[2]) == 2 and in_T(t[2][0], ty[1], mode)
                and in_T(t[2][1], ty[2], mode))
    raise ValueError(ty)


def sortstr(s):
    if s is None:
        return ''
    return s if isinstance(s, str) else tystr(s)


def tstr(t):
    if t[0] == 'v':
        n = t[1]
        while isinstance(n, tuple):
            n = n[-1]
        return '%s%s' % (n, ':' + sortstr(t[2]) if t[2] else '')
    if not t[2]:
        return t[1]
    return '%s(%s)' % (t[1], ','.join(tstr(a) for a in t[2]))


def _ct(t, ren):
    if t[0] == 'v':
        if t[1] not in ren:
            ren[t[1]] = len(ren)
        return 'V%d%s' % (ren[t[1]], ':' + sortstr(t[2]) if t[2] else '')
    if not t[2]:
        return t[1]
    return '%s(%s)' % (t[1], ','.join(_ct(a, ren) for a in t[2]))


_orig_in_T = vh.in_T
vh.in_T = in_T
vh._ct = _ct
vh.tstr = tstr


def key(t):
    """Renaming-invariant text of a term."""
    return _ct(t, {})


def vars_in_order(t, acc=None):
    """Variables of t in order of first occurrence (left to right), with sorts."""
    acc = [] if acc is None else acc
    if t[0] == 'v':
        if all(v[1] != t[1] for v in acc):
            acc.append(t)
    else:
        for a in t[2]:
            vars_in_order(a, acc)
    return acc


def is_ground(t):
    return not tvars(t)


def partial_points(ty, maxn=None):
    """Linear partial points of T_ty (distinct fresh variables), all shapes."""
    out = [fv(ty, 'g')]
    if ty == ONE:
        out.append(STAR)
    elif ty[0] == '+':
        out += [INL(t) for t in partial_points(ty[1])]
        out += [INR(t) for t in partial_points(ty[2])]
    elif ty[0] == 'x':
        out += [PAIR(a, b) for a in partial_points(ty[1]) for b in partial_points(ty[2])]
    return out if maxn is None else out[:maxn]


def correlated_points(ty):
    """Partial points with one variable shared across components (pair(v, v) style)."""
    out = []
    if ty != ONE and ty[0] == 'x':
        if ty[1] == ty[2]:
            v = fv(ty[1], 'c')
            out.append(PAIR(v, v))
        for a in correlated_points(ty[1]):
            out.append(PAIR(a, fv(ty[2], 'g')))
        for b in correlated_points(ty[2]):
            out.append(PAIR(fv(ty[1], 'g'), b))
    elif ty != ONE and ty[0] == '+':
        out += [INL(t) for t in correlated_points(ty[1])]
        out += [INR(t) for t in correlated_points(ty[2])]
    return out


def one_step(ty):
    """The constructor refinement family of a variable of sort ty (exhaustive, disjoint)."""
    if ty == ONE:
        return [STAR]
    if ty[0] == '+':
        return [INL(fv(ty[1], 'r')), INR(fv(ty[2], 'r'))]
    return [PAIR(fv(ty[1], 'r'), fv(ty[2], 'r'))]

# ------------------------------------------------------------------ arrows --------------------


def arr(tin, tout, pairs):
    return (tin, tout, [[ray(+1, 'p0', g), ray(-1, 'q0', t)] for g, t in pairs])


def alts(A):
    """(guard, output) for each star, assuming a single-leaf arrow."""
    out = []
    for st in A[2]:
        gs = [r[3] for r in st if r[0] == 'ray' and r[1] == +1 and r[2] == 'p0']
        os_ = [r[3] for r in st if r[0] == 'ray' and r[1] == -1 and r[2] == 'q0']
        assert len(gs) == 1 and len(os_) == 1 and len(st) == 2, st
        out.append((gs[0], os_[0]))
    return out


def ordered(A):
    """Canonical order of alternatives (by renaming-invariant text of the guard)."""
    return arr(A[0], A[1], sorted(alts(A), key=lambda go: (key(go[0]), key(go[1]))))


def astr(A):
    return '%s -> %s : ' % (tystr(A[0]), tystr(A[1])) + ' + '.join(
        '[%s |-> %s]' % (tstr(g), tstr(t)) for g, t in alts(A))


def TYof(A):
    return {'p0': A[0], 'q0': A[1]}


def admissible(A):
    """R_c+-admissible single-leaf arrow: typed (nested sorts, one sort per name), one input
    leaf per star, shape [+p0, -q0], determinate, guards pairwise non-unifiable."""
    tin, tout, stars = A
    if not vh.typed(stars, TYof(A)):
        return False, 'untyped'
    for st in stars:
        if len(st) != 2:
            return False, 'shape'
        ins = [r for r in st if r[0] == 'ray' and r[2] == 'p0' and r[1] == +1]
        outs = [r for r in st if r[0] == 'ray' and r[2] == 'q0' and r[1] == -1]
        if len(ins) != 1 or len(outs) != 1:
            return False, 'shape'
        if not set(tvars(outs[0][3])) <= set(tvars(ins[0][3])):
            return False, 'not determinate'
    gs = [g for g, _ in alts(A)]
    for g1, g2 in itertools.combinations(gs, 2):
        if unifiable(g1, g2):
            return False, 'overlapping guards'
    return True, 'ok'


def evaluate(A, c):
    """Output of A on the closed point c, or None if no / several alternatives match."""
    hits = []
    for g, t in alts(A):
        m = mgu([(scoped(g, 0), c)])
        if m is not None:
            hits.append(resolve(scoped(t, 0), m))
    return hits[0] if len(hits) == 1 else None


def exhaustive(A):
    return all(evaluate(A, c) is not None for c in ground(A[0]))


def fun(A):
    """The function on closed points (tuple of keys), or None if not total and disjoint."""
    vals = [evaluate(A, c) for c in ground(A[0])]
    if any(v is None for v in vals):
        return None
    return tuple(key(v) for v in vals)


def full_split(A):
    return arr(A[0], A[1], [(c, evaluate(A, c)) for c in ground(A[0])])


def from_fun(tin, tout, f):
    """Full ground split realising f (dict or callable on closed points)."""
    return arr(tin, tout, [(c, f(c) if callable(f) else f[key(c)]) for c in ground(tin)])


def all_full_splits(tin, tout):
    pts = ground(tin)
    outs = ground(tout)
    for vals in itertools.product(outs, repeat=len(pts)):
        yield arr(tin, tout, list(zip(pts, vals)))


def ident(ty):
    x = fv(ty, 'x')
    return arr(ty, ty, [(x, x)])


def const(tin, tout, c):
    return arr(tin, tout, [(fv(tin, 'x'), c)])


def compose(g, f, VB=12):
    """g o f by the wired cut (VH's wired_cut: ES2022 execution, D = D_c on cut unions).
    Returns (composite arrow, #correct saturated diagrams, #frozen rays)."""
    assert f[1] == g[0], (tystr(f[1]), tystr(g[0]))
    f2 = vh.relabel(f[2], {'q0': 'c0'})
    g2 = vh.relabel(g[2], {'p0': 'd0'})
    comp, ncorr, _, frozen = vh.wired_cut(f2, g2, [('c0', 'd0', -1)], VB=VB, TY={'c0': f[1]})
    stars = []
    for st in comp:
        ins = [r for r in st if r[0] == 'ray' and r[2] == 'p0']
        outs = [r for r in st if r[0] == 'ray' and r[2] == 'q0']
        assert len(ins) == 1 and len(outs) == 1 and len(st) == 2, st
        stars.append([ins[0], outs[0]])
    return (f[0], g[1], stars), ncorr, frozen


def branchwise(g, f):
    """Independent formula for g o f: for each f-alternative and each g-alternative whose guard
    unifies with f's output (renamed apart), one composite alternative."""
    out = []
    for i, (gf, tf) in enumerate(alts(f)):
        for j, (gg, tg) in enumerate(alts(g)):
            m = mgu([(scoped(tf, ('f', i)), scoped(gg, ('g', j)))])
            if m is None:
                continue
            out.append((resolve(scoped(gf, ('f', i)), m), resolve(scoped(tg, ('g', j)), m)))
    return (f[0], g[1], vh.fresh([[ray(+1, 'p0', a), ray(-1, 'q0', b)] for a, b in out]))


def eq_ps(A, B):
    return A[0] == B[0] and A[1] == B[1] and canon_ps(A[2]) == canon_ps(B[2])


def copair(f, g):
    """[f, g] : X + Y -> Z, guards prefixed by inl / inr."""
    assert f[1] == g[1]
    return arr(SUM(f[0], g[0]), f[1], [(INL(a), b) for a, b in alts(f)] +
               [(INR(a), b) for a, b in alts(g)])


def inl_arrow(X, Y):
    x = fv(X, 'x')
    return arr(X, SUM(X, Y), [(x, INL(x))])


def inr_arrow(X, Y):
    y = fv(Y, 'y')
    return arr(Y, SUM(X, Y), [(y, INR(y))])


def pairing(f, g):
    """<f, g> : Theta -> X x Y, the joint refinement of f and g."""
    assert f[0] == g[0]
    out = []
    for i, (a, s) in enumerate(alts(f)):
        for j, (b, t) in enumerate(alts(g)):
            m = mgu([(scoped(a, ('a', i)), scoped(b, ('b', j)))])
            if m is None:
                continue
            out.append((resolve(scoped(a, ('a', i)), m),
                        PAIR(resolve(scoped(s, ('a', i)), m), resolve(scoped(t, ('b', j)), m))))
    return (f[0], PROD(f[1], g[1]), vh.fresh([[ray(+1, 'p0', a), ray(-1, 'q0', b)] for a, b in out]))


def proj1(X, Y):
    x, y = fv(X, 'x'), fv(Y, 'y')
    return arr(PROD(X, Y), X, [(PAIR(x, y), x)])


def proj2(X, Y):
    x, y = fv(X, 'x'), fv(Y, 'y')
    return arr(PROD(X, Y), Y, [(PAIR(x, y), y)])

# ------------------------------------------------------------------ the family ---------------


def family_p():
    """p : E -> B, p(inl w) = a, p(inr w') = b."""
    w, w2 = fv(AA, 'w'), fv(AB, 'w')
    return arr(E, B, [(INL(w), A_PT), (INR(w2), B_PT)])


def pbar(e):
    """The function of p on a closed point of E (independent of the arrow; used as reference)."""
    return A_PT if e[1] == 'inl' else B_PT

# ------------------------------------------------------------------ pullbacks ----------------


def nested_sum(ts):
    if len(ts) == 1:
        return ts[0]
    return SUM(ts[0], nested_sum(ts[1:]))


def inj(i, n, e):
    """i-th injection (0-based) into a right-nested sum of n summands."""
    t = e if i == n - 1 else INL(e)
    for _ in range(min(i, n - 1)):
        t = INR(t)
    return t


def nested_prod(ts):
    if not ts:
        return ONE
    if len(ts) == 1:
        return ts[0]
    return PROD(ts[0], nested_prod(ts[1:]))


def nested_pair(vs):
    if not vs:
        return STAR
    if len(vs) == 1:
        return vs[0]
    return PAIR(vs[0], nested_pair(vs[1:]))


def pullback(sigma, q):
    """The uniform construction (pullback by unification of output patterns).
    sigma : Delta -> Gamma and q : X -> Gamma, both admissible and exhaustive.
    Pieces: for each sigma-alternative (pi_k |-> t_k) and q-alternative (chi_l |-> s_l) whose
    outputs unify (theta = mgu(t_k, s_l), renamed apart), the joint pattern
    J_kl = pair(pi_k, chi_l) theta; its region type R_kl is the product of the sorts of the
    variables of J_kl (in order of first occurrence; 1 if none), and rho_kl the nested pair of
    those variables. P = R_1 + (R_2 + ... ), legs pi1 = [iota_i(rho_i) |-> pi_k theta],
    pi2 = [iota_i(rho_i) |-> chi_l theta]. Returns a dict."""
    sig = ordered(sigma)
    qq = ordered(q)
    pieces = []
    for k, (pk, tk) in enumerate(alts(sig)):
        for l_, (cl, sl) in enumerate(alts(qq)):
            pk2, tk2 = scoped(pk, ('S', k)), scoped(tk, ('S', k))
            cl2, sl2 = scoped(cl, ('Q', l_)), scoped(sl, ('Q', l_))
            th = mgu([(tk2, sl2)])
            if th is None:
                continue
            J = resolve(PAIR(pk2, cl2), th)
            # rename the joint pattern's variables to fresh simple names
            ren = {v[1]: fv(v[2], 'j') for v in vars_in_order(J)}
            J = substitute(J, ren)
            vs = vars_in_order(J)
            pieces.append(dict(k=k, l=l_, J=J, R=nested_prod([v[2] for v in vs]),
                               rho=nested_pair(vs), left=J[2][0], right=J[2][1]))
    n = len(pieces)
    if n == 0:
        return None
    P = nested_sum([pc['R'] for pc in pieces])
    for i, pc in enumerate(pieces):
        pc['guard'] = inj(i, n, pc['rho'])
    pi1 = arr(P, sigma[0], [(pc['guard'], pc['left']) for pc in pieces])
    pi2 = arr(P, q[0], [(pc['guard'], pc['right']) for pc in pieces])
    return dict(P=P, pieces=pieces, pi1=pi1, pi2=pi2, sigma=sig, q=qq)


def product_map(f, g):
    """f x g : X x Y -> X' x Y', the joint split [pair(pi_k, chi_l) |-> pair(t_k, s_l)]."""
    out = []
    for k, (a, s) in enumerate(alts(f)):
        for l_, (b, t) in enumerate(alts(g)):
            out.append((PAIR(scoped(a, ('f', k)), scoped(b, ('g', l_))),
                        PAIR(scoped(s, ('f', k)), scoped(t, ('g', l_)))))
    return (PROD(f[0], g[0]), PROD(f[1], g[1]),
            vh.fresh([[ray(+1, 'p0', a), ray(-1, 'q0', b)] for a, b in out]))


def diagonal_recogniser(ty):
    """D = [pair(z, z) |-> *] : ty x ty -> 1, PARTIAL: it recognises the diagonal by sharing."""
    z = fv(ty, 'z')
    return arr(PROD(ty, ty), ONE, [(PAIR(z, z), STAR)])


def recogniser(PB):
    """r0 : Delta x X -> P, the PARTIAL piece recogniser [J_i |-> iota_i(rho_i)] (not exhaustive
    in general; not an arrow of M_c^gen)."""
    Delta, X = PB['sigma'][0], PB['q'][0]
    return arr(PROD(Delta, X), PB['P'], [(pc['J'], pc['guard']) for pc in PB['pieces']])


def mediator(tau, u, PB):
    """The calculus construction of the mediator: m = r0 o <tau, u>, computed by branchwise
    substitution: joint refinement of tau and u, then unification with each piece pattern."""
    return branchwise(recogniser(PB), pairing(tau, u))


def retraction(PB):
    """A TOTAL retraction r : Delta x X -> P of <pi1, pi2>, when sigma's and q's outputs are
    ground: pieces as in r0, and the complement pieces pair(pi_k, chi_l) with t_k != s_l sent to
    a fixed closed point of P."""
    sig, qq = PB['sigma'], PB['q']
    c0 = ground(PB['P'])[0]
    pairs = [(pc['J'], pc['guard']) for pc in PB['pieces']]
    for k, (pk, tk) in enumerate(alts(sig)):
        for l_, (cl, sl) in enumerate(alts(qq)):
            assert is_ground(tk) and is_ground(sl)
            if key(tk) != key(sl):
                pk2, cl2 = scoped(pk, ('S', k)), scoped(cl, ('Q', l_))
                pairs.append((PAIR(pk2, cl2), c0))
    return (PROD(sig[0], qq[0]), PB['P'],
            vh.fresh([[ray(+1, 'p0', a), ray(-1, 'q0', b)] for a, b in pairs]))


def ground_outputs(sigma):
    """Refine (by one-step constructor refinements, i.e. eta-ref steps) every alternative whose
    output is not ground, at a variable of the output, until all outputs are ground."""
    out = []
    work = list(alts(sigma))
    while work:
        g, t = work.pop()
        vs = vars_in_order(t)
        if not vs:
            out.append((g, t))
            continue
        x = vs[0]
        for im in one_step(x[2]):
            th = {x[1]: im}
            work.append((substitute(g, th), substitute(t, th)))
    return arr(sigma[0], sigma[1], out)

# ------------------------------------------------------------------ random arrows ------------


def rand_term(rng, ty, avail, pvar=0.5):
    """A random term of T_ty, using available variables of the right sort (sharing allowed)."""
    vs = [v for v in avail if v[2] == ty]
    if vs and rng.random() < pvar:
        return rng.choice(vs)
    if ty == ONE:
        return STAR
    if ty[0] == '+':
        if rng.random() < 0.5:
            return INL(rand_term(rng, ty[1], avail, pvar))
        return INR(rand_term(rng, ty[2], avail, pvar))
    return PAIR(rand_term(rng, ty[1], avail, pvar), rand_term(rng, ty[2], avail, pvar))


def nonlinear_families(ty):
    """Hand-written exhaustive disjoint families with a non-linear guard (correlated pattern)."""
    if ty == BB:
        x = fv(B, 'n')
        return [[PAIR(x, x), PAIR(A_PT, B_PT), PAIR(B_PT, A_PT)]]
    return []


def rand_arrow(rng, tin, tout, pvar=0.5):
    fams = exhaustive_pattern_splits(tin) + nonlinear_families(tin)
    fam = rng.choice(fams)
    pairs = []
    for g in fam:
        ren = {v[1]: fv(v[2], 'a') for v in vars_in_order(g)}
        g2 = substitute(g, ren)
        pairs.append((g2, rand_term(rng, tout, vars_in_order(g2), pvar)))
    return arr(tin, tout, pairs)

# ------------------------------------------------------------------ tests --------------------


def tpoint(t):
    return [ray(-1, 'p0', t)]


def tcons(s):
    return [ray(+1, 'q0', s)]


BLANK = []


def verdict(A, T, VB=8):
    """P_sh verdict of the member A against the test T (list of stars) at the location
    {p0 : tin, q0 : tout}. Returns (pass, info) with info['overflow'] reported."""
    return vh.verdict(A[2], T, TYof(A), VB=VB, detail=True)


def probe(c, d):
    return [tpoint(c), tcons(d)]


def exhaustive_pattern_splits(ty, depth=8, cap=80):
    """Exhaustive disjoint linear pattern families of a type, by repeated one-step refinement
    of variables, to the given number of refinement rounds (closure for small types), at most
    `cap` families (the first ones found, breadth-first)."""
    fams = {(key(fv(ty, 'z')),): [fv(ty, 'z')]}
    frontier = [[fv(ty, 'z')]]
    for _ in range(depth):
        if len(fams) >= cap:
            break
        nxt = []
        for fam in frontier:
            for idx, pat in enumerate(fam):
                vs = vars_in_order(pat)
                for x in vs:
                    new = list(fam[:idx])
                    for im in one_step(x[2]):
                        new.append(substitute(pat, {x[1]: im}))
                    new += fam[idx + 1:]
                    kk = tuple(sorted(key(p) for p in new))
                    if kk not in fams:
                        fams[kk] = new
                        nxt.append(new)
        frontier = nxt
    return list(fams.values())[:cap]


def sequent_tests(tin, tout, points=None, splits_depth=8):
    """VH's sequent tests S at the location {p0 : tin, q0 : tout}: a point [-p0(t)] (t a partial
    point, linear or correlated), plus a consumer at q0: none, eps = [+q0(w)], or an exhaustive
    typed split at q0 (two or more stars)."""
    pts = points if points is not None else partial_points(tin) + correlated_points(tin)
    cons = [[]]
    for fam in exhaustive_pattern_splits(tout, splits_depth):
        cons.append([tcons(s) for s in fam])
    for fam in nonlinear_families(tout):
        cons.append([tcons(s) for s in fam])
    tests = []
    for t in pts:
        for c in cons:
            tests.append([tpoint(t)] + c)
    return tests


def random_test(rng, tin, tout, pts_in, pts_out):
    """A random typed test at the interface: optional point star(s), optional consumer (single
    star or a disjoint split), optional blank star, optional combined star."""
    T = []
    r = rng.random()
    if r < 0.85:
        T.append(tpoint(rng.choice(pts_in)))
    c = rng.random()
    if c < 0.3:
        T.append(tcons(rng.choice(pts_out)))
    elif c < 0.75:
        fams = _split_pool(tout)
        fam = rng.choice(fams)
        if rng.random() < 0.3 and len(fam) > 2:
            fam = rng.sample(fam, len(fam) - 1)   # a non-exhaustive split
        T += [tcons(s) for s in fam]
    if rng.random() < 0.25:
        T.append([])
    if rng.random() < 0.08:
        T.append([ray(-1, 'p0', rng.choice(pts_in)), ray(+1, 'q0', rng.choice(pts_out))])
    return T


_SPLIT_CACHE = {}


def _split_pool(ty):
    if ty not in _SPLIT_CACHE:
        _SPLIT_CACHE[ty] = [f for f in exhaustive_pattern_splits(ty) if len(f) >= 2] or [[fv(ty)]]
    return _SPLIT_CACHE[ty]


def battery(A1, A2, tests, VB=8):
    """Compare verdicts of two members over a list of tests. Returns counts:
    n, separating, passes of each, overflow (either side), and up to 3 separating tests."""
    res = dict(n=0, sep=0, pass1=0, pass2=0, overflow=0, examples=[])
    for T in tests:
        v1, i1 = verdict(A1, T, VB)
        v2, i2 = verdict(A2, T, VB)
        res['n'] += 1
        if i1.get('overflow') or i2.get('overflow'):
            res['overflow'] += 1              # counted separately: neither pass, fail nor compared
            continue
        res['pass1'] += v1
        res['pass2'] += v2
        if v1 != v2:
            res['sep'] += 1
            if len(res['examples']) < 3:
                res['examples'].append(vh.cstr(T))
    return res
