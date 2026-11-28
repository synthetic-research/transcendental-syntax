"""DT core (agent DT, #58 C3, review 32 P1a). Evidence only; the hand proofs are in the report.

Written by DT from the definitions (H's report 1.2, VH's repairs, the TF briefs):
  * my own Robinson unifier and closed-instance enumeration;
  * my own ES2022 execution: connected, ray-injective, saturated, correct diagrams under the
    duality D (opposite signs, same site, unifiable payloads), up to isomorphism, actualised, with
    the rays left at cut sites frozen into plain pads (R00's wired cut, Freezing.lean);
  * the R_c-shaped candidates, the copiers delta/Diag, the counit, f(par)f and the joint
    refinement f x f;
  * the relational model Rel (an independent semantic model): R_f from the syntax, and the
    relational composites.
The verdicts under P_sh are NOT computed here: they come from two executors written by others,
VTa's vta.py and VTb's vtb.py (copies in ex/), through the adapters at the end.

Representation (vta's): types ('1',), ('+',A,B), ('x',A,B); terms ('V',name,type) and
('F',head,args) with heads unit/inl/inr/pair; rays ('S',sign,site,term) and pads ('P',term).
"""
import itertools
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, 'ex'))
import vta  # noqa: E402  (VTa's executor, verdicts only)
import vtb  # noqa: E402  (VTb's executor, verdicts only)

# ------------------------------------------------------------------ types and terms ----------
ONE = ('1',)


def Sum(a, b):
    return ('+', a, b)


def Prod(a, b):
    return ('x', a, b)


TWO = Sum(ONE, ONE)
THREE = Sum(TWO, ONE)
UNIT = ('F', 'unit', ())


def inl(t):
    return ('F', 'inl', (t,))


def inr(t):
    return ('F', 'inr', (t,))


def pair(a, b):
    return ('F', 'pair', (a, b))


A_ = inl(UNIT)
B_ = inr(UNIT)


def V(n, s):
    return ('V', n, s)


def tname(s):
    if s == ONE:
        return '1'
    if s == TWO:
        return '2'
    if s == THREE:
        return '3'
    return '(%s%s%s)' % (tname(s[1]), s[0], tname(s[2]))


_VALS = {}


def values(s):
    if s in _VALS:
        return _VALS[s]
    if s == ONE:
        out = (UNIT,)
    elif s[0] == '+':
        out = tuple(inl(x) for x in values(s[1])) + tuple(inr(y) for y in values(s[2]))
    else:
        out = tuple(pair(x, y) for x in values(s[1]) for y in values(s[2]))
    _VALS[s] = out
    return out


def tstr(t):
    if t[0] == 'V':
        k = t[1]
        while isinstance(k, tuple):
            k = k[-1]
        return str(k)
    if t == UNIT:
        return '*'
    if t == A_:
        return 'a'
    if t == B_:
        return 'b'
    return '%s(%s)' % (t[1], ','.join(tstr(x) for x in t[2]))


def tvars(t, acc=None):
    """ordered dict name -> sort"""
    if acc is None:
        acc = {}
    if t[0] == 'V':
        acc.setdefault(t[1], t[2])
    else:
        for x in t[2]:
            tvars(x, acc)
    return acc


def subst(t, m):
    if t[0] == 'V':
        return m.get(t[1], t)
    return ('F', t[1], tuple(subst(x, m) for x in t[2]))


def tag(t, k):
    """rename apart: every variable name n becomes (k, n)"""
    if t[0] == 'V':
        return ('V', (k, t[1]), t[2])
    return ('F', t[1], tuple(tag(x, k) for x in t[2]))


def in_T(t, s):
    """t in T_s with nested sorts (variables carry their position's sort)"""
    if t[0] == 'V':
        return t[2] == s
    if s == ONE:
        return t == UNIT
    if s[0] == '+':
        if t[1] == 'inl' and len(t[2]) == 1:
            return in_T(t[2][0], s[1])
        if t[1] == 'inr' and len(t[2]) == 1:
            return in_T(t[2][0], s[2])
        return False
    return t[1] == 'pair' and len(t[2]) == 2 and in_T(t[2][0], s[1]) and in_T(t[2][1], s[2])


# ------------------------------------------------------------------ my unifier ---------------
def unify(eqs):
    """Robinson unification with occurs check; returns a triangular binding dict or None."""
    b = {}

    def walk(t):
        while t[0] == 'V' and t[1] in b:
            t = b[t[1]]
        return t

    def occurs(n, t):
        t = walk(t)
        if t[0] == 'V':
            return t[1] == n
        return any(occurs(n, x) for x in t[2])

    stack = list(eqs)
    while stack:
        x, y = stack.pop()
        x, y = walk(x), walk(y)
        if x[0] == 'V' and y[0] == 'V' and x[1] == y[1]:
            continue
        if x[0] != 'V' and y[0] == 'V':
            x, y = y, x
        if x[0] == 'V':
            if occurs(x[1], y):
                return None
            b[x[1]] = y
            continue
        if x[1] != y[1] or len(x[2]) != len(y[2]):
            return None
        stack.extend(zip(x[2], y[2]))
    return b


def resolve(t, b):
    while t[0] == 'V' and t[1] in b:
        t = b[t[1]]
    if t[0] == 'V':
        return t
    return ('F', t[1], tuple(resolve(x, b) for x in t[2]))


def unifiable(t, u):
    return unify([(tag(t, 'L'), tag(u, 'R'))]) is not None


def match(p, c):
    """substitution m with subst(p, m) == c for a closed c (non-linear patterns allowed)"""
    m = {}

    def go(a, b):
        if a[0] == 'V':
            if a[1] in m:
                return m[a[1]] == b
            m[a[1]] = b
            return True
        if b[0] == 'V' or a[1] != b[1] or len(a[2]) != len(b[2]):
            return False
        return all(go(x, y) for x, y in zip(a[2], b[2]))
    return m if go(p, c) else None


def instances(t):
    """closed instances of a typed term (a frozenset)"""
    vs = list(tvars(t).items())
    out = set()
    for combo in itertools.product(*[values(s) for _, s in vs]):
        out.add(subst(t, {n: v for (n, _), v in zip(vs, combo)}))
    return frozenset(out)


# ------------------------------------------------------------------ rays and stars -----------
def ray(sign, site, t):
    return ('S', sign, site, t)


def padr(t):
    return ('P', t)


def pl(r):
    return r[3] if r[0] == 'S' else r[1]


def rstr(r):
    if r[0] == 'P':
        return 'pad(%s)' % tstr(r[1])
    return '%s%s(%s)' % ('+' if r[1] > 0 else '-', r[2], tstr(r[3]))


def cstr(X):
    if not X:
        return '(empty)'
    return ' + '.join('[' + ', '.join(rstr(r) for r in st) + ']' for st in X)


def relabel(X, mp):
    return [[('S', r[1], mp.get(r[2], r[2]), r[3]) if r[0] == 'S' else r for r in st] for st in X]


def canon_star_names(st, pre='w'):
    m = {}
    for r in st:
        for n, s in tvars(pl(r)).items():
            if n not in m:
                m[n] = ('V', '%s%d' % (pre, len(m)), s)
    return [('S', r[1], r[2], subst(r[3], m)) if r[0] == 'S' else ('P', subst(r[1], m))
            for r in st]


_fresh = itertools.count()


def fresh_star(st, pre='v'):
    """rename a star's variables to globally fresh names (sorts kept)"""
    k = next(_fresh)
    m = {}
    for r in st:
        for n, s in tvars(pl(r)).items():
            if n not in m:
                m[n] = ('V', '%s%d_%d' % (pre, k, len(m)), s)
    return [('S', r[1], r[2], subst(r[3], m)) if r[0] == 'S' else ('P', subst(r[1], m))
            for r in st]


# ------------------------------------------------------------------ my ES2022 execution -------
def _dualD(r1, r2):
    return (r1[0] == 'S' and r2[0] == 'S' and r1[1] == -r2[1] and r1[2] == r2[2]
            and unifiable(r1[3], r2[3]))


def _partners(X):
    P = {}
    refs = [(i, p) for i, st in enumerate(X) for p in range(len(st))]
    for a in refs:
        P[a] = [b for b in refs if b != a and _dualD(X[a[0]][a[1]], X[b[0]][b[1]])]
    return P


def _code(X, verts, links, root):
    num = {root: 0}
    order = [root]
    k = 0
    while k < len(order):
        v = order[k]
        k += 1
        for p in range(len(X[verts[v]])):
            if (v, p) in links:
                w = links[(v, p)][0]
                if w not in num:
                    num[w] = len(order)
                    order.append(w)
    if len(order) != len(verts):
        return None
    lab = tuple(verts[v] for v in order)
    ed = sorted(((num[v], p), (num[w], q)) for (v, p), (w, q) in links.items()
                if (num[v], p) < (num[w], q))
    return (lab, tuple(ed))


def _canon(X, verts, links):
    return min(c for c in (_code(X, verts, links, r) for r in range(len(verts))) if c is not None)


def _eqs(X, verts, links):
    out = []
    for (v, p), (w, q) in links.items():
        if (v, p) < (w, q):
            out.append((tag(pl(X[verts[v]][p]), v), tag(pl(X[verts[w]][q]), w)))
    return out


def diagrams(X, VB=12):
    """all correct saturated diagrams of X under D, up to isomorphism (depth-first growth with
    pruning of unsolvable partial diagrams). Returns (list of (verts, links), overflow)."""
    P = _partners(X)
    seen = set()
    stack = []
    for i in range(len(X)):
        d = ((i,), {})
        c = _canon(X, *d)
        if c not in seen:
            seen.add(c)
            stack.append(d)
    found = []
    overflow = False
    while stack:
        verts, links = stack.pop()
        if unify(_eqs(X, verts, links)) is None:
            continue
        opens = [(v, p) for v in range(len(verts)) for p in range(len(X[verts[v]]))
                 if (v, p) not in links and P[(verts[v], p)]]
        if not opens:
            found.append((verts, links))
            continue
        v, p = opens[0]
        for (j, q) in P[(verts[v], p)]:
            for w in range(len(verts)):
                if verts[w] == j and (w, q) not in links and (w, q) != (v, p):
                    nl = dict(links)
                    nl[(v, p)] = (w, q)
                    nl[(w, q)] = (v, p)
                    c = _canon(X, verts, nl)
                    if c not in seen:
                        seen.add(c)
                        stack.append((verts, nl))
            if len(verts) >= VB:
                overflow = True
                continue
            nv = verts + (j,)
            nl = dict(links)
            nl[(v, p)] = (len(verts), q)
            nl[(len(verts), q)] = (v, p)
            c = _canon(X, nv, nl)
            if c not in seen:
                seen.add(c)
                stack.append((nv, nl))
    return found, overflow


def execute(X, cut_sites=(), VB=12):
    """Ex(X): the actualisations of the correct saturated diagrams; rays left at cut sites are
    frozen into pads. Returns (stars, overflow, n_diagrams, n_frozen)."""
    ds, ovf = diagrams(X, VB)
    out = []
    frozen = 0
    for verts, links in ds:
        b = unify(_eqs(X, verts, links))
        st = []
        for v, i in enumerate(verts):
            for p, r in enumerate(X[i]):
                if (v, p) in links:
                    continue
                t = resolve(tag(pl(r), v), b)
                if r[0] == 'S' and r[2] not in cut_sites:
                    st.append(('S', r[1], r[2], t))
                else:
                    if r[0] == 'S':
                        frozen += 1
                    st.append(('P', t))
        out.append(fresh_star(st, 'e'))
    return out, ovf, len(ds), frozen


_cutc = itertools.count()


def wired_cut(F, G, pairs, VB=12):
    """the wired cut of F and G along pairs [(F's output site, G's input site, sort)]:
    F's site -> c_k, G's site -> d_k, K_k = [+c_k(z), -d_k(z)], then my execution."""
    n = next(_cutc)
    mf, mg, K, cs = {}, {}, [], set()
    for k, (fs, gs, s) in enumerate(pairs):
        c, d = 'c%d_%d' % (n, k), 'd%d_%d' % (n, k)
        mf[fs], mg[gs] = c, d
        cs |= {c, d}
        z = V('z%d_%d' % (n, k), s)
        K.append([ray(+1, c, z), ray(-1, d, z)])
    X = [fresh_star(st) for st in relabel(F, mf)] + K + [fresh_star(st) for st in relabel(G, mg)]
    return execute(X, cut_sites=cs, VB=VB)


# ------------------------------------------------------------------ candidates and constructions
# an R_c-shaped candidate A -> B: stars [+i(pi_k), -o(t_k)], guards pairwise non-unifiable.
def cand(pairs_):
    return [[ray(+1, 'i', g), ray(-1, 'o', t)] for g, t in pairs_]


def guards_ok(gs):
    return all(not unifiable(g, h) for g, h in itertools.combinations(gs, 2))


def guard(st, site='i'):
    g = [r[3] for r in st if r[0] == 'S' and r[1] == +1 and r[2] == site]
    assert len(g) == 1, st
    return g[0]


def outs(st, sites):
    res = []
    for s in sites:
        o = [r[3] for r in st if r[0] == 'S' and r[1] == -1 and r[2] == s]
        assert len(o) == 1, (st, s)
        res.append(o[0])
    return res


def fresh_vars(st, site_in='i'):
    gv = set(tvars(guard(st, site_in)))
    fv = {}
    for r in st:
        if r[0] == 'S' and r[1] == -1:
            for n, s in tvars(r[3]).items():
                if n not in gv:
                    fv[n] = s
    return fv


def determinate(f):
    return all(not fresh_vars(st) for st in f)


def delta(A, i='i', o0='o0', o1='o1'):
    x = V('x', A)
    return [[ray(+1, i, x), ray(-1, o0, x), ray(-1, o1, x)]]


def diag(A, i='i', o='o'):
    x = V('x', A)
    return [[ray(+1, i, x), ray(-1, o, pair(x, x))]]


def counit(A, i='i'):
    return [[ray(+1, i, V('x', A))]]


def par2(f):
    """f(par)f : A(par)A -> B(par)B, the two copies at (i0 -> o0) and (i1 -> o1)."""
    return relabel(f, {'i': 'i0', 'o': 'o0'}) + relabel([fresh_star(st) for st in f], {'i': 'i1', 'o': 'o1'})


def joint_refinement(g, h):
    """<g, h>: the joint refinement of two candidates C -> X and C -> Y (supplied syntax)."""
    out = []
    for s in g:
        for t in h:
            s2, t2 = fresh_star(s), fresh_star(t)
            b = unify([(guard(s2), guard(t2))])
            if b is None:
                continue
            out.append([ray(+1, 'i', resolve(guard(s2), b)),
                        ray(-1, 'o', pair(resolve(outs(s2, ['o'])[0], b), resolve(outs(t2, ['o'])[0], b)))])
    return out


def proj(A, k):
    x, y = V('x', A), V('y', A)
    return [[ray(+1, 'i', pair(x, y)), ray(-1, 'o', x if k == 1 else y)]]


def compose(g, f, B, VB=12):
    """g o f for f: . -> B at (i, o) and g: B -> . at (i, ...): the wired cut of f's o with g's i."""
    return wired_cut(f, g, [('o', 'i', B)], VB)


def times2(f, A):
    """f x f := <f o pi1, f o pi2> (joint refinement of the executed composites)."""
    f1, o1, _, z1 = compose(f, proj(A, 1), A)
    f2, o2, _, z2 = compose(f, proj(A, 2), A)
    assert not (o1 or o2 or z1 or z2)
    return joint_refinement(f1, f2)


def copy_par_sides(f, A, B, VB=12):
    """(delta_B o f, (f par f) o delta_A), both at {i, o0, o1}."""
    L = wired_cut(f, delta(B, i='i', o0='o0', o1='o1'), [('o', 'i', B)], VB)
    R = wired_cut(delta(A, i='i', o0='c0', o1='c1'), par2(f), [('c0', 'i0', A), ('c1', 'i1', A)], VB)
    return L, R


def copy_times_sides(f, A, B, VB=12):
    """(Diag_B o f, (f x f) o Diag_A), both at {i, o} with o : B x B."""
    L = wired_cut(f, diag(B), [('o', 'i', B)], VB)
    R = wired_cut(diag(A), times2(f, A), [('o', 'i', Prod(A, A))], VB)
    return L, R


def discard_side(f, B, VB=12):
    """epsilon_B o f, at {i}."""
    return wired_cut(f, counit(B), [('o', 'i', B)], VB)


# ------------------------------------------------------------------ the relational model -----
def R_of(f, A, sites=('o',)):
    """R_f from the syntax: closed c -> set of closed output tuples (the unique matching
    alternative's outputs, with the matcher applied, all closed instances, jointly)."""
    R = {}
    for c in values(A):
        hits = []
        for st in f:
            m = match(guard(st), c)
            if m is not None:
                hits.append((st, m))
        assert len(hits) <= 1, 'overlapping guards'
        if not hits:
            R[c] = frozenset()
            continue
        st, m = hits[0]
        tup = tuple(subst(o, m) for o in outs(st, sites))
        R[c] = instances(('F', 'tuple', tup))
    return R


def rel_fibres(R):
    return {c: frozenset(t[2] for t in ds) for c, ds in R.items()}


def rel_copy(R1):
    """R1: c -> set of closed d (single output). Returns (delta o R, (R x R) o delta) as
    c -> set of pairs."""
    left = {c: frozenset((d, d) for d in ds) for c, ds in R1.items()}
    right = {c: frozenset((d, e) for d in ds for e in ds) for c, ds in R1.items()}
    return left, right


def rel_discard(R1, A):
    left = {c: frozenset([()]) if ds else frozenset() for c, ds in R1.items()}
    right = {c: frozenset([()]) for c in values(A)}
    return left, right


def single_out(R):
    """c -> set of tuples of length 1  ==>  c -> set of closed terms"""
    return {c: frozenset(t[2][0] for t in ds) for c, ds in R.items()}


# ------------------------------------------------------------------ uU_c checks ---------------
def in_Uc_alone(X, TY):
    """the constellation alone: typed, valid splits, H3_c (no internal two-partner)."""
    Xv = to_vta(X)
    TYv = {k: v for k, v in TY.items()}
    if not vta.typed(Xv, TYv):
        return False, 'untyped'
    side = [0] * len(Xv)
    P = vta.partner_table(Xv, TYv)
    alt, ok, why = vta.h3c(Xv, side, TYv, P)
    return ok, why


# ------------------------------------------------------------------ adapters -----------------
def to_vta(X):
    return [[('S', r[1], r[2], r[3]) if r[0] == 'S' else ('P', r[1]) for r in st] for st in X]


def _ty_vtb(s):
    if s is None:
        return None
    if s == ONE:
        return '1'
    return (s[0] if s[0] == '+' else '*', _ty_vtb(s[1]), _ty_vtb(s[2]))


def _tm_vtb(t):
    if t[0] == 'V':
        return ('V', t[1], _ty_vtb(t[2]))
    if t == UNIT:
        return ('F', '*', ())
    return ('F', t[1], tuple(_tm_vtb(x) for x in t[2]))


def to_vtb(X):
    return [[('ray', r[1], r[2], _tm_vtb(r[3])) if r[0] == 'S' else ('pad', _tm_vtb(r[1]))
             for r in st] for st in X]


def verdict_vta(M, T, TY, VB=10):
    """'pass' | 'fail' | 'inf' | 'untyped' | 'h3c' | 'overflow' (VTa's engine)"""
    return vta.verdict(to_vta(M), to_vta(T), dict(TY), VB=VB)


def verdict_vtb(M, T, TY, K=3, VB=8):
    """True/False with info (VTb's cover counter; falls back to brute on non-uniform bundles)."""
    TYb = {k: _ty_vtb(v) for k, v in TY.items()}
    res, info = vtb.verdict(to_vtb(M), to_vtb(T), TYb, method='cover', K=K, VB=VB, detail=True)
    return res, info


def vtb_exact(info):
    """did VTb's counter decide exactly (no bounded cyclic component, no brute overflow)?"""
    if info.get('why'):
        return True
    if 'exact' in info:
        return info['exact'] or info.get('classes') == 'inf'
    return not info.get('overflow', False)


JSTATS = {'judged': 0, 'undecided': 0, 'both_exact': 0, 'both_exact_disagree': 0,
          'vtb_bounded': 0, 'vtb_bounded_disagree': 0, 'vta_overflow_vtb_exact': 0}


def judge(M, T, TY, VB=10, K=3):
    """One verdict from two engines. VTa decides exactly unless it overflows; VTb's cover counter
    is exact on trees and on 'inf', and only BOUNDED (K sheets) when a cyclic component has no
    solvable cover. Rule: v = VTa's verdict when VTa decided, else VTb's when VTb is exact, else
    None (undecided). Agreement is recorded in JSTATS, bounded VTb answers apart.
    Returns v in {'pass', 'fail', None}."""
    a = verdict_vta(M, T, TY, VB=VB)
    b, info = verdict_vtb(M, T, TY, K=K)
    ex = vtb_exact(info)
    JSTATS['judged'] += 1
    if a != 'overflow':
        ap = (a == 'pass')
        if ex:
            JSTATS['both_exact'] += 1
            if ap != b:
                JSTATS['both_exact_disagree'] += 1
                print('   ENGINES DISAGREE (both exact):', cstr(M), '|', cstr(T), a, b)
        else:
            JSTATS['vtb_bounded'] += 1
            if ap != b:
                JSTATS['vtb_bounded_disagree'] += 1
        return 'pass' if ap else 'fail'
    if ex:
        JSTATS['vta_overflow_vtb_exact'] += 1
        return 'pass' if b else 'fail'
    JSTATS['undecided'] += 1
    return None


def both(M, T, TY, VB=10, K=3):
    """compatibility wrapper: (verdict string, verdict string, decided, True)."""
    v = judge(M, T, TY, VB, K)
    return (v if v else 'overflow'), (v == 'pass'), (v is not None), True


# ------------------------------------------------------------------ ~ps (on the nose) --------
def canon_ps(X):
    """presentation canon of a constellation: star by star, every order of same-site rays,
    variables renamed in order of occurrence (sorts kept)."""
    def cst(st):
        groups = {}
        for r in st:
            k = ('S', r[2], r[1]) if r[0] == 'S' else ('P',)
            groups.setdefault(repr(k), []).append(r)
        best = None
        for perm in itertools.product(*[list(itertools.permutations(groups[k])) for k in sorted(groups)]):
            seq = [r for g in perm for r in g]
            ren = {}

            def ct(t):
                if t[0] == 'V':
                    if t[1] not in ren:
                        ren[t[1]] = len(ren)
                    return 'V%d:%s' % (ren[t[1]], tname(t[2]))
                if not t[2]:
                    return t[1]
                return '%s(%s)' % (t[1], ','.join(ct(x) for x in t[2]))
            enc = tuple((r[1], r[2], ct(r[3])) if r[0] == 'S' else ('P', ct(r[1])) for r in seq)
            if best is None or enc < best:
                best = enc
        return best
    return tuple(sorted(cst(st) for st in X))


def strip_pads(X):
    return [[r for r in st if r[0] == 'S'] for st in X]
