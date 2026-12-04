"""FS: shared definitions for the recursion slice's computations (spec.md, tasks 2, 3, 5, 6, 7).

Three executors, loaded UNCHANGED from the copies in ../exec (extracted with git show from the
evidence branch 934b2761; sha256 prefixes printed by fs_members.py):
  E1  VH's vh.py with TFa's tfsorts.py, patched for N by IK's iklib.py exactly as RJ ran them, with
      RJ's anchored diagram loop rjlib.vh_diagrams.  Trace shadows and actualisation are vh's own:
      vh.canon with vh.splits and vh.ports_shadow, as vh.verdict counts (counting='shadow'), and
      vh.actualise.  The plan's reference executor (plan section 0: vh, tfsorts).
  E2  RE's engine rec_engine.py: its own unification and enumerator (enum_diagrams), trace shadows
      shadow_key(..., 'i'); RE's universe rec_pole.universe_rec (U_c^rec, the member as one vertex).
  E3  VR's vr_exec.py: two-ray stars, paths and cycles, unanchored, verdict(..., 'i').
Members and tests are written in RE's representation and converted for E1 and E3.

Nothing here computes a member's output by a reference function.  Outputs are read off the
executors' unifiers (actualisations, the consumer's binding, the alternative linked); the reference
functions parity(n) and 2n are only compared with them, at the end of each line.
"""
import itertools
import os
import sys

sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, os.path.join(ROOT, 'exec', 'VR'))
sys.path.insert(0, os.path.join(ROOT, 'exec', 'RJ'))
sys.path.insert(0, os.path.join(ROOT, 'exec', 'RE'))

import rec_engine as RE      # noqa: E402
import rec_pole as RP        # noqa: E402
import zoo as ZOO            # noqa: E402
import rjlib as RJL          # noqa: E402  (imports iklib, which patches vh/tfsorts/vtb for N)
import vr_exec as VRX        # noqa: E402

vh = RJL.vh
NAT, TWO, ONE = RE.NAT, RE.TWO, RE.ONE
A, B = RE.A_, RE.B_
num, S, PAIR, V, ZERO, Prod = RE.num, RE.S, RE.PAIR, RE.V, RE.ZERO, RE.Prod
x, y = V('x', NAT), V('y', NAT)

# ------------------------------------------------------------------ the members ----------------
# The slice's two members, as RE's zoo builds them (RE's fold applied to a PM algebra; the result
# is an ordinary finite constellation, printed below star by star).
PAR, TY_PAR = ZOO.fold_parity()          # fold(2, a, not), sites {i : N, o : 2, k : N x 2}
DBL, TY_DBL = ZOO.doubling()             # fold(N, 0, ss), sites {i : N, o : N, k : N x N}
# Other presentations, for congruence and calibration.
ISEVEN_H, TY_H = ZOO.ISEVEN, ZOO.TY_ISEVEN      # H's is-even, {i : N, k : N, o : 2}
ISEVEN4, TY_4 = ZOO.ISEVEN4, ZOO.TY_ISEVEN4     # RE's is-even unrolled four steps
ISEVEN_E = [((+1, 'i', x), (-1, 'k', x)),        # RJ's entry-star is-even (j2_iseven.py ll. 27-29,
            ((+1, 'k', ZERO), (-1, 'o', A)),      # site p renamed i)
            ((+1, 'k', num(1)), (-1, 'o', B)),
            ((+1, 'k', S(y, 2)), (-1, 'k', y))]
TY_E = {'i': NAT, 'k': NAT, 'o': TWO}
D3 = [((+1, 'i', ZERO), (-1, 'o', ZERO)),        # VR's second doubling (vr_checks.py ll. 51-53)
      ((+1, 'i', num(1)), (-1, 'o', num(2))),
      ((+1, 'i', S(y, 2)), (-1, 'k', PAIR(y, num(4)))),
      ((+1, 'k', PAIR(ZERO, x)), (-1, 'o', x)),
      ((+1, 'k', PAIR(S(y), x)), (-1, 'k', PAIR(y, S(x, 2))))]
TY_D3 = {'i': NAT, 'o': NAT, 'k': Prod(NAT, NAT)}

NAMES = {'PAR': ['p1', 'p2', 'p3', 'p4'], 'DBL': ['d1', 'd2', 'd3']}

# ------------------------------------------------------------------ case-defined arrows ---------
w2, wN, xN = V('w', TWO), V('w', NAT), V('x', NAT)
CASE = {
    'succ': ([(xN, S(xN))], NAT, NAT),
    'pred': ([(ZERO, ZERO), (S(xN), xN)], NAT, NAT),
    'plus2': ([(xN, S(xN, 2))], NAT, NAT),
    'const0': ([(xN, ZERO)], NAT, NAT),
    'swap01': ([(ZERO, num(1)), (num(1), ZERO), (S(xN, 2), S(xN, 3))], NAT, NAT),
    'iszero': ([(ZERO, A), (S(xN), B)], NAT, TWO),
    'constA_N': ([(xN, A)], NAT, TWO),
    'not': ([(A, B), (B, A)], TWO, TWO),
    'constA': ([(w2, A)], TWO, TWO),
    'toN': ([(A, ZERO), (B, num(1))], TWO, NAT),
}


def case_arrow(name):
    pres, dom, cod = CASE[name]
    return RE.pm_arrow(pres), {'i': dom, 'o': cod}

# ------------------------------------------------------------------ tests ----------------------


def point(c):
    return [((-1, 'i', c),)]


def copoints(Bsort):
    """The co-points of B used by the regime (B18): the empty test, eps and exhaustive one-ray
    splits.  For 2 the split a|b; for N the splits 0|s(w) and 0|1|ss(w)."""
    w = V('w', Bsort)
    out = [('0', []), ('eps', [((+1, 'o', w),)])]
    if Bsort == TWO:
        out.append(('a|b', [((+1, 'o', A),), ((+1, 'o', B),)]))
    elif Bsort == NAT:
        out.append(('0|sw', [((+1, 'o', ZERO),), ((+1, 'o', S(w)),)]))
        out.append(('0|1|ssw', [((+1, 'o', ZERO),), ((+1, 'o', num(1)),), ((+1, 'o', S(w, 2)),)]))
    return out


def probes(Bsort, n_max):
    if Bsort == TWO:
        return [A, B]
    if Bsort == NAT:
        return [num(d) for d in range(n_max + 1)]
    raise ValueError(Bsort)


def in_battery(Bsort, n_max=14):
    """Typed tests at {o} for the input-anchored equality (ET's S5: 'every typed interface test T at
    {q}, blank stars and pads included'): the co-points, the closed probes [+o(d)], a blank star,
    eps with a blank star, and a lone point [-o(d)] at o."""
    w = V('w', Bsort)
    out = list(copoints(Bsort))
    for d in probes(Bsort, n_max):
        out.append(('[+o(%s)]' % RE.tstr(d), [((+1, 'o', d),)]))
    out.append(('[]', [tuple()]))
    out.append(('eps+[]', [((+1, 'o', w),), tuple()]))
    d0 = probes(Bsort, 0)[0]
    out.append(('[-o(%s)]' % RE.tstr(d0), [((-1, 'o', d0),)]))
    return out

# ------------------------------------------------------------------ conversions -----------------


def vname(n):
    return n if isinstance(n, str) else repr(n)


def sort_vh(s):
    if s in ('1', 'N'):
        return s
    return '(%s%s%s)' % (sort_vh(s[1]), s[0], sort_vh(s[2]))


def term_vh(t):
    if t[0] == 'V':
        return ('v', vname(t[1]), sort_vh(t[2]))
    return ('f', t[1], tuple(term_vh(a) for a in t[2]))


def star_vh(st):
    return [('ray', r[0], r[1], term_vh(r[2])) for r in st]


def ty_vh(TY):
    return {k: sort_vh(s) for k, s in TY.items()}


def term_vr(t):
    if t[0] == 'V':
        return ('V', vname(t[1]))
    return ('F', t[1], tuple(term_vr(a) for a in t[2]))


def star_vr(st):
    return tuple((r[0], r[1], term_vr(r[2])) for r in st)


def vh_tstr(t):
    """print a vh term with numerals and a/b in RE's style."""
    k, u = 0, t
    while u[0] == 'f' and u[1] == 's':
        k, u = k + 1, u[2][0]
    if u == ('f', '0', ()):
        return str(k)
    if t == term_vh(A):
        return 'a'
    if t == term_vh(B):
        return 'b'
    if t[0] == 'v':
        n = t[1]
        while isinstance(n, tuple):
            n = n[-1]
        return '%s+%d' % (n, k) if k else str(n)
    return '%s(%s)' % (t[1], ','.join(vh_tstr(a) for a in t[2]))

# ------------------------------------------------------------------ E1 (vh) ---------------------


def isolated_or_points(X, P, first_test):
    """Anchors: the test's points at i and its stars with no partner.  Exact only when the test has
    a point at i (spec section 4's lemma); a test with no point at i is searched from every star
    (inexact when the search overflows, as recursive members' generic chains make it)."""
    if not any(r[0] == 'ray' and r[1] == -1 and r[2] == 'i' for g in range(first_test, len(X))
               for r in X[g]):
        return list(range(len(X)))
    out = []
    for g in range(first_test, len(X)):
        st = X[g]
        if any(r[0] == 'ray' and r[1] == -1 and r[2] == 'i' for r in st):
            out.append(g)
        elif all(not P[(g, p)] for p in range(len(st))):
            out.append(g)
    return out


def e1(M, TY, T, VB=14, anchors=None):
    """E1 census of M + T under D_c: correct saturated diagrams found by RJ's anchored vh loop from
    the test's points and isolated stars (exact when ovf is False: every correct saturated diagram
    contains a point copy or is a lone star with no partner, the hand lemma of spec section 4), the
    number of trace-shadow classes as vh.verdict counts them, and each diagram's actualisation."""
    X = [star_vh(s) for s in M] + [star_vh(s) for s in T]
    TYv = ty_vh(TY)
    if not vh.typed(X, TYv, 'full', True):
        return dict(typed=False)
    P = vh.partners(X, TYv, 'Dc')
    if anchors is None:
        anchors = isolated_or_points(X, P, len(M))
    ds, ovf = RJL.vh_diagrams(X, P, anchors, VB)
    side = [0] * len(M) + [1] * len(T)
    alt, _ = vh.splits(X, side, TYv)
    pt = vh.ports_shadow(X)
    vh.NRAYS = {i: len(st) for i, st in enumerate(X)}

    def shadow(d):
        return vh.canon(d[0], d[1], lambda i: ('S',) + alt[i] if i in alt else ('X', i),
                        lambda i, p: pt[i][p])[0]
    keys = {shadow(d) for d in ds}
    out = []
    for (verts, links) in ds:
        b = vh.mgu(vh.equations(X, verts, links))
        act = vh.actualise(X, verts, links)
        binds = {}
        for v, g in enumerate(verts):
            if g >= len(M):
                for p, r in enumerate(X[g]):
                    if r[0] == 'ray':
                        binds.setdefault(g, []).append(vh_tstr(vh.resolve(vh.scoped(r[3], v), b)))
        out.append(dict(verts=verts, links=links, act=act, binds=binds))
    return dict(typed=True, n=len(ds), classes=len(keys), ovf=ovf, diagrams=out, X=X, P=P)


def e1_unanchored(M, TY, T, VB):
    """vh's own breadth-first loop from every star (vh.diagrams), for the overflow picture."""
    X = [star_vh(s) for s in M] + [star_vh(s) for s in T]
    TYv = ty_vh(TY)
    P = vh.partners(X, TYv, 'Dc')
    ds, ovf = vh.diagrams(X, P, VB, prune=True)
    with_pt = [d for d in ds if any(g >= len(M) and any(r[1] == -1 and r[2] == 'i' for r in X[g])
                                   for g in d[0])]
    return len(ds), len(with_pt), ovf


def path_names(res, M, T, names):
    """the vertices of a path diagram, from its point, as star names."""
    X, out = res['X'], []
    tnames = test_names(T)
    for d in res['diagrams']:
        verts, links = d['verts'], d['links']
        start = [v for v, g in enumerate(verts) if g >= len(M) and
                 any(r[1] == -1 and r[2] == 'i' for r in X[g])]
        if not start:
            out.append('/'.join(nm(g, M, names, tnames) for g in verts))
            continue
        seq, v, prev = [], start[0], None
        seen = set()
        while v is not None and v not in seen:
            seen.add(v)
            seq.append(nm(verts[v], M, names, tnames))
            nxt = None
            for p in range(len(X[verts[v]])):
                e = links.get((v, p))
                if e is not None and e[0] != prev and e[0] not in seen:
                    nxt = e[0]
            prev, v = v, nxt
        out.append('-'.join(seq))
    return out


def test_names(T):
    out = []
    for st in T:
        if not st:
            out.append('[]')
        else:
            out.append('[' + ','.join(RE.rstr(r) for r in st) + ']')
    return out


def nm(g, M, names, tnames):
    return names[g] if g < len(M) else tnames[g - len(M)]

# ------------------------------------------------------------------ E2 (RE) ---------------------


def re_actualise(X, labels, edges, sub):
    st = []
    for u, g in enumerate(labels):
        for j, r in enumerate(X[g]):
            if (u, j) not in edges:
                st.append((r[0], r[1], RE.resolve(RE.rename(r[2], (u,)), sub)))
    return tuple(st)


def e2(M, TY, T, VB=14):
    X = list(M) + list(T)
    side = ['M'] * len(M) + ['T'] * len(T)
    duals_free = []
    for g in range(len(M), len(X)):
        st = X[g]
        has_partner = any(RE.typed_dual(st[j], X[h][k]) for j in range(len(st))
                          for h in range(len(X)) for k in range(len(X[h])) if (g, j) != (h, k))
        if any(r[0] == -1 and r[1] == 'i' for r in st) or not has_partner:
            duals_free.append(g)
    if not any(r[0] == -1 and r[1] == 'i' for st in T for r in st):
        duals_free = list(range(len(X)))     # no point at i: search from every star
    cnt, sat, ovf = RE.enum_diagrams(X, duals_free, VB)
    keys = {RE.shadow_key(X, side, d[0], d[1], 'i', rec_blocks=('M',)) for d in sat}
    acts = [re_actualise(X, *d) for d in sat]
    uni = RP.universe_rec(M, T, TY)
    return dict(n=len(sat), classes=len(keys), ovf=ovf, acts=acts, universe=uni, sat=sat)


def e2_verdict(M, TY, T, VB=14):
    r = e2(M, TY, T, VB)
    if not r['universe'][0]:
        return 'fail(U:%s)' % r['universe'][1], r
    if r['classes'] >= 2:
        return 'fail', r
    if r['ovf']:
        return ('pass?' if r['classes'] == 1 else 'fail?'), r
    return ('pass' if r['classes'] == 1 else 'fail'), r

# ------------------------------------------------------------------ E3 (VR) ---------------------


def e3_verdict(M, T, VB=12):
    v, k, ovf = VRX.verdict([star_vr(s) for s in M], [star_vr(s) for s in T], 'i', VB)
    return v, k, ovf

# ------------------------------------------------------------------ universes -------------------


def h3c_two_waivers(M, TY, T, internal):
    """FS's candidate universe for the slice (spec section 1.6): R_c+'s B10-B11 on the pair, with
    exactly two waivers, both at internal sites: (1) B10's even-profile clause for a split at an
    internal site; (2) B11(ii) for a + ray or + bundle at an internal site.  Everything else as vh's
    h3c_ok: splits per side, one guard, pairwise non-unifiable guards, one split per star, even
    profiles elsewhere, AtMostOnePartner on the skeleton elsewhere, a ray meeting a star once.
    Also: the test located at the interface {i, o}; the member in B_rec (RE's shape_check)."""
    if RE.shape_check(M, TY):
        return False, 'member not in B_rec: %s' % RE.shape_check(M, TY)
    for st in T:
        for r in st:
            if r[1] not in ('i', 'o'):
                return False, 'test not at the interface'
    X = [star_vh(s) for s in M] + [star_vh(s) for s in T]
    TYv = ty_vh(TY)
    if not vh.typed(X, TYv, 'full', True):
        return False, 'untyped'
    side = [0] * len(M) + [1] * len(T)
    hold = {}
    for i, st in enumerate(X):
        for d in sorted({r[2] for r in st if r[0] == 'ray' and r[1] == +1 and r[2] in TYv}):
            hold.setdefault((side[i], d), []).append(i)
    alt = {}
    for key, stars in hold.items():
        if len(stars) < 2:
            continue
        d = key[1]
        guards = []
        for i in stars:
            if i in alt:
                return False, 'alternative of two splits'
            alt[i] = key
            gs = [r[3] for r in X[i] if r[0] == 'ray' and r[1] == +1 and r[2] == d]
            if len(gs) != 1:
                return False, 'not one guard'
            guards.append(gs[0])
        for g1, g2 in itertools.combinations(guards, 2):
            if vh.unifiable(g1, g2):
                return False, 'unifiable guards'
        if d not in internal:
            prof = {tuple(sorted((r[2], r[1]) for r in X[i] if r[0] == 'ray')) for i in stars}
            if len(prof) != 1:
                return False, 'uneven split at interface site %s' % d
    P = vh.partners(X, TYv, 'Dc')
    sk = {}
    for (i, p), ps in P.items():
        if len({j for (j, q) in ps}) != len(ps):
            return False, 'a ray meets one star twice'
        key = vh.skel(alt, X, i, p)
        for (j, q) in ps:
            sk.setdefault(key, set()).add(vh.skel(alt, X, j, q))
    for key, v in sk.items():
        if len(v) <= 1:
            continue
        if key[0] == 'B':
            site, sign = key[2], key[3]
        else:
            site, sign = X[key[1]][key[2]][2], X[key[1]][key[2]][1]
        if site in internal and sign == +1:
            continue
        return False, 'two skeleton partners at %s %s' % (site, '+' if sign > 0 else '-')
    return True, 'ok'


def h3c_base(M, TY, T):
    """R_c+'s own H3_c (vh.h3c_ok), at the location with the internal sites made case-typed."""
    X = [star_vh(s) for s in M] + [star_vh(s) for s in T]
    TYv = ty_vh(TY)
    side = [0] * len(M) + [1] * len(T)
    P = vh.partners(X, TYv, 'Dc')
    alt, ok = vh.splits(X, side, TYv)
    if not ok:
        return False, 'B10 fails (uneven or ill-shaped split)'
    return (True, 'ok') if vh.h3c_ok(X, side, TYv, P) else (False, 'B11 fails')


def internal_sites(M):
    return sorted({r[1] for st in M for r in st} - {'i', 'o'})


def fs_verdict(M, TY, T, VB=14):
    """E-rec's pole on the slice's reading: the two-waiver universe and one trace-shadow class
    (E1's anchored count, exact when no overflow)."""
    ok, why = h3c_two_waivers(M, TY, T, set(internal_sites(M)))
    if not ok:
        return 'fail(U:%s)' % why, None
    r = e1(M, TY, T, VB)
    if r['classes'] >= 2:
        return 'fail', r
    if r['ovf']:
        return ('pass?' if r['classes'] == 1 else 'fail?'), r
    return ('pass' if r['classes'] == 1 else 'fail'), r


def parity_ref(n):
    return A if n % 2 == 0 else B
