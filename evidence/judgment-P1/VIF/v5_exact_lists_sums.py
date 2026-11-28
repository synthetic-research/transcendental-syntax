"""VIF v5: the exactness theorem's (iii) => (ii) construction, lists over 2, and N + N.
(a) complements: for random terms t with no repeated infinite-sort variable, at N, N x N (linear
    only), N + N, 2 x N, (2 x N) x 2, L2, LN (linear only) and TR (linear only): expand shared
    finite-sort variables, complement each linear piece (first position of difference), intersect
    by mgus. Check on a window: the pieces are pairwise non-unifiable, disjoint, and their union
    is exactly the window minus [[t]]; and on my executor: t fails (pieces, 0) while points with an
    instance outside [[t]] pass it.
(b) lists over 2: phi_L(X) = ({nil} u cons(T_2, X))^perpperp. Stages from empty (n <= 3) and from
    {w} (n <= 2), predicted by Theorem 2's formula (finite generators); each prediction checked on
    my executor: a predicted non-member against the separating test of the formula's proof (a
    singleton with a blank star, or a finite closed transversal), a predicted member against every
    test of a family F_L inside the generators' orthogonal.
(c) N + N: TFa's sum formula (inl G u inr H)^perpperp = inl G u inr H u (w iff U_G = U_H = N) for
    G, H in B_N given by random finite generators; same method."""
import itertools
import os
import random
import sys
import time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import vif  # noqa: E402
from vif import (num, V, F, point, test, verdict, pair, inl, inr, cons, NIL, A, B, TWO, show,  # noqa
                 unify, rename, resolve, unifiable, complement, ctors, values, match)

T0 = time.time()
rng = random.Random(2026)
bad = 0


def finite_sort(so):
    if so == '1':
        return True
    if so in ('N', 'L2', 'LN', 'TR'):
        return False
    return finite_sort(so[1]) and finite_sort(so[2])


def var_sorts(t, acc=None):
    acc = {} if acc is None else acc
    if t[0] == 'v':
        acc[t[1]] = t[2]
    else:
        for a in t[2]:
            var_sorts(a, acc)
    return acc


def subst(t, m):
    if t[0] == 'v':
        return m.get(t[1], t)
    return ('f', t[1], tuple(subst(a, m) for a in t[2]))


def expand_finite(t):
    """replace every finite-sort variable occurring at least twice by each of its closed values."""
    occ = vif.var_occurrences(t)
    srt = var_sorts(t)
    shared = [n for n, c in occ.items() if c > 1 and finite_sort(srt[n])]
    out = [t]
    for n in shared:
        out = [subst(u, {n: c}) for u in out for c in values(srt[n], 2)]
    return out


def meet(p, q):
    b = unify([(rename(p, 0), rename(q, 1))])
    return None if b is None else resolve(rename(p, 0), b)


def complement_general(t, so):
    pieces_list = []
    for u in expand_finite(t):
        if not vif.is_linear(u):
            return None
        pieces_list.append(complement(u, so))
    acc = pieces_list[0]
    for nxt in pieces_list[1:]:
        acc = [m for p in acc for q in nxt for m in [meet(p, q)] if m is not None]
    return acc


def rterm(so, d, names, sh):
    """random term of sort so, depth <= d; variables drawn from names (shared across positions)."""
    if so == '1':
        return vif.U if rng.random() < 0.5 else V(rng.choice(names) + '1', '1')
    if d == 0 or rng.random() < 0.3:
        return V(rng.choice(names) + sh(so), so)
    sym, ar = rng.choice(ctors(so))
    return F(sym, *[rterm(s, d - 1, names, sh) for s in ar])


def sortkey(so):
    return str(abs(hash(str(so))) % 997)


W_OF = {'N': 14, ('x', 'N', 'N'): 10, ('+', 'N', 'N'): 12, ('x', TWO, 'N'): 10,
        ('x', ('x', TWO, 'N'), TWO): 8, 'L2': 10, 'LN': 8, 'TR': 3}
print('(a) complements of terms without a repeated infinite-sort variable:')
for so, W in W_OF.items():
    vals = values(so, W)
    tried = okc = 0
    exbad = []
    execk = exok = 0
    for _ in range(120):
        names = ['p', 'q', 'r'] if so in ('N', 'LN', 'TR', ('x', 'N', 'N')) else ['p', 'q']
        t = rterm(so, 3 if so != 'TR' else 2, names, sortkey)
        if not vif.in_T(t, so) or any(len(s) > 1 for s in vif.tvars(t).values()):
            continue
        comp = complement_general(t, so)
        if comp is None:
            continue
        tried += 1
        it = frozenset(x for x in vals if match(t, x, {}))
        insts = [frozenset(x for x in vals if match(p, x, {})) for p in comp]
        disjoint = all(not (a & b) for a, b in itertools.combinations(insts, 2))
        nonunif = all(not unifiable(a, b) for a, b in itertools.combinations(comp, 2))
        union = frozenset().union(*insts) if insts else frozenset()
        exact = union == frozenset(vals) - it
        if disjoint and nonunif and exact:
            okc += 1
        elif len(exbad) < 3:
            exbad.append((show(t), [show(p) for p in comp], disjoint, nonunif, exact))
        if comp and execk < 15:
            execk += 1
            TY = {'l': so}
            tf = verdict(point(t), test(comp), TY, VB=8)
            outsiders = [x for x in vals if x not in it][:3]
            op = all(verdict(point(x), test(comp), TY, VB=8) == 'pass' for x in outsiders)
            exok += (tf == 'fail') and op
    bad += (tried - okc) + (execk - exok)
    print('   %-28s %3d terms: %3d complements exact on the window; executor: %d of %d separate' % (
        str(so), tried, okc, exok, execk))
    for e in exbad:
        print('     BAD', e)

# ---------------------------------------------------------------- (b) lists over 2 -------------
print('(b) lists over 2, phi_L stages; window: lists of length < 6')
L2 = 'L2'
TYL = {'l': L2}
WL = 12
VALS = values(L2, WL)
x2, w = V('x', TWO), V('w', L2)
T2 = [A, B, x2]


def I(t):
    return frozenset(v for v in VALS if match(t, v, {}))


def formula(X, t):
    it = I(t)
    U = frozenset().union(*[I(x) for x in X]) if X else frozenset()
    return any(I(x) <= it for x in X) and it <= U


def fresh_copy(t, tag):
    return vif.rename(t, tag) if t[0] == 'v' or True else t


CANDS = [NIL, cons(A, NIL), cons(B, NIL), cons(x2, NIL), cons(A, cons(A, NIL)), cons(A, cons(B, NIL)),
         cons(x2, cons(x2, NIL)), cons(x2, cons(B, NIL)), w, cons(A, w), cons(B, w), cons(x2, w),
         cons(A, cons(B, w)), cons(x2, cons(x2, w)), cons(A, cons(A, cons(A, NIL)))]


def separating(X, t):
    it = I(t)
    U = frozenset().union(*[I(x) for x in X])
    out = [c for c in it if c not in U]
    if out:
        return test([min(out, key=len)], 1)
    # finite closed transversal avoiding [[t]]
    Y = []
    for x in X:
        cand = sorted((c for c in I(x) if c not in it), key=lambda c: (len(repr(c)), repr(c)))
        if cand and not any(c in I(x) for c in Y):
            Y.append(cand[0])
    return test(Y)


FAM_L = [((), 0)]
pats = [NIL, cons(A, NIL), cons(B, NIL), cons(x2, NIL), cons(A, w), cons(B, w), w, cons(x2, w),
        cons(A, cons(A, NIL)), cons(x2, cons(x2, w))]
for m in (1, 2, 3):
    for G in itertools.combinations(pats, m):
        if all(not unifiable(a, b) for a, b in itertools.combinations(G, 2)):
            FAM_L += [(G, 0), (G, 1)]


def check_stage(gens, label):
    """compare the formula's prediction on CANDS with executor evidence."""
    global bad
    pred = [t for t in CANDS if formula(gens, t)]
    perp = [Tk for Tk in FAM_L if all(verdict(point(g), test(*Tk), TYL) == 'pass' for g in gens)]
    mism = []
    for t in CANDS:
        if t in pred:
            if not all(verdict(point(t), test(*Tk), TYL) == 'pass' for Tk in perp):
                mism.append(('member fails a test of the perp', show(t)))
        else:
            T = separating(gens, t)
            if not (verdict(point(t), T, TYL) != 'pass' and
                    all(verdict(point(g), T, TYL) == 'pass' for g in gens)):
                mism.append(('no separation', show(t)))
    bad += len(mism)
    print('   %-16s predicted on the %d candidates: %s; perp in F_L: %d; %s' % (
        label, len(CANDS), sorted(show(t) for t in pred), len(perp),
        'all confirmed' if not mism else 'MISMATCH %s' % mism))
    return pred


def phiL_gens(stage):
    gens = [NIL]
    for k, t in enumerate(stage):
        for e in (A, B, V('e%d' % k, TWO)):
            gens.append(cons(e, vif.rename(t, 'g%d' % k)))
    return gens


stage = []
for n in range(4):
    gens = phiL_gens(stage) if n > 0 else []
    if n == 0:
        print('   phi_L^0(empty) = []')
        stage = []
        continue
    stage = check_stage(gens, 'phi_L^%d(empty)' % n)
stage = [w]
print('   phi_L^0({w}) = [w]')
for n in (1, 2):
    stage = check_stage(phiL_gens(stage), 'phi_L^%d({w})' % n)

# ---------------------------------------------------------------- (c) N + N ---------------------
print('(c) N + N: the sum formula for G, H in B_N (random finite generators)')
NpN = ('+', 'N', 'N')
TYS = {'l': NpN}
y = V('y', 'N')
NP = [num(n) for n in range(4)] + [num(j, y) for j in range(3)]
CAND = [inl(t) for t in NP] + [inr(t) for t in NP] + [V('w', NpN)]
WS = 12
VS = values(NpN, WS)


def IS(t):
    return frozenset(v for v in VS if match(t, v, {}))


poolS = [inl(num(n)) for n in range(4)] + [inr(num(n)) for n in range(4)] + \
    [inl(num(j, V('yy', 'N'))) for j in range(4)] + [inr(num(j, V('yy', 'N'))) for j in range(4)] + \
    [V('ww', NpN)]
FAM_S = [((), 0)] + [(G, k) for m in (1, 2, 3) for G in itertools.combinations(poolS, m)
                     if all(not unifiable(a, b) for a, b in itertools.combinations(G, 2)) for k in (0, 1)]
print('   member check family F_S: %d tests (<= 3 guards from inl/inr of 0..3 and s^j(y), j <= 3, '
      'and w)' % len(FAM_S))
cbad = 0
for _ in range(30):
    WG = rng.sample(NP, rng.randint(1, 3))
    WH = rng.sample(NP, rng.randint(1, 3))
    gens = [inl(vif.rename(t, 'G%d' % i)) for i, t in enumerate(WG)] + \
           [inr(vif.rename(t, 'H%d' % i)) for i, t in enumerate(WH)]
    # TFa's formula via Theorem 2_N for G = WG^perpperp and H = WH^perpperp
    def inB(Wset, t):
        it = vif.instN(t)
        ups = [n for (k, n) in map(vif.instN, Wset) if k == 'up']
        pts_ = {n for (k, n) in map(vif.instN, Wset) if k == 'pt'}
        lo = min(ups) if ups else None
        inside = any(vif.subsetN(vif.instN(x), it) for x in Wset)
        if it[0] == 'pt':
            cov = it[1] in pts_ or (lo is not None and it[1] >= lo)
        else:
            cov = lo is not None and all(k in pts_ for k in range(it[1], lo))
        return inside and cov

    def exh(Wset):
        return inB(Wset, y)
    pred = [inl(t) for t in NP if inB(WG, t)] + [inr(t) for t in NP if inB(WH, t)] + (
        [V('w', NpN)] if exh(WG) and exh(WH) else [])
    # check: predicted members pass the complement-based tests that all generators pass; predicted
    # non-members fail the separating test built from the exactness proof
    for t in CAND:
        member = any(t == p for p in pred)
        it = IS(t)
        U = frozenset().union(*[IS(g) for g in gens])
        if member:
            ok = it <= U and any(IS(g) <= it for g in gens)
            perpS = [Tk for Tk in FAM_S if all(verdict(point(g), test(*Tk), TYS) == 'pass' for g in gens)]
            ok = ok and all(verdict(point(t), test(*Tk), TYS) == 'pass' for Tk in perpS)
        else:
            if not it <= U:
                c = min((c for c in it if c not in U), key=lambda c: len(repr(c)))
                T = test([c], 1)
            else:
                T = test(complement_general(t, NpN))
            ok = verdict(point(t), T, TYS) != 'pass' and all(
                verdict(point(g), T, TYS) == 'pass' for g in gens)
        if not ok:
            cbad += 1
            print('   MISMATCH', [show(g) for g in gens], show(t), member)
bad += cbad
print('   30 random (G, H), %d candidates each: %d mismatches' % (len(CAND), cbad))
print('total mismatches %d; elapsed %.0f s' % (bad, time.time() - T0))
