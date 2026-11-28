"""v5: A4 (composition), K3 ([z,s] and u, beta for copairing and pairing), A3 (copy and discard
at N, on VIK's execution), the comonoid laws at N ((J-H4)), and the non-determinate composite."""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import random
import time
from vikx import *
from vikgen import *

t0 = time.time()
rng = random.Random(4242)
N2 = Prod(NAT, NAT)
objs = [NAT, TWO, Sum(ONE, NAT), Prod(NAT, TWO), Sum(NAT, NAT), N2]


def cut(F, G, wires, sorts, VB=12):
    """execute F + K + G where wire k joins F's output site a_k (rays -a_k) to G's input site
    b_k (rays +b_k).  Returns (stars, frozen, overflow)."""
    mF = {a: 'cA%d' % k for k, (a, b) in enumerate(wires)}
    mG = {b: 'cB%d' % k for k, (a, b) in enumerate(wires)}
    F2 = [tuple((r[0], mF.get(r[1], r[1]), r[2]) for r in st) for st in F]
    G2 = [tuple((r[0], mG.get(r[1], r[1]), r[2]) for r in st) for st in G]
    Ks = [((+1, 'cA%d' % k, V('z%d' % k, sorts[k])), (-1, 'cB%d' % k, V('z%d' % k, sorts[k])))
          for k in range(len(wires))]
    res, ovf = execute(F2 + Ks + G2, VB=VB)
    out, frozen = [], 0
    for st in res:
        st2 = []
        for r in st:
            if r[1].startswith('cA') or r[1].startswith('cB'):
                frozen += 1
            else:
                st2.append(r)
        out.append(tuple(st2))
    return out, frozen, ovf


def relabel(X, m):
    return [tuple((r[0], m.get(r[1], r[1]), r[2]) for r in st) for st in X]


def compose(f, g, B):
    """g o f for presentations at {i, o}."""
    F = arrow(f)
    G = relabel(arrow(g), {'o': 'o2'})
    res, frozen, ovf = cut(F, G, [('o', 'i')], [B])
    return as_presentation(relabel(res, {'o2': 'o'})), frozen, ovf


# ------------------------------------------------------------------ (a) composition
st = {'pairs': 0, 'exec_eq_branchwise_ps': 0, 'frozen': 0, 'ovf': 0, 'typed_det_disj_exh': 0, 'computes_gf': 0}
for trial in range(120):
    A, B, Cc = rng.choice(objs), rng.choice(objs), rng.choice(objs)
    f = random_arrow(A, B, rng, steps=rng.randint(0, 3))
    g = random_arrow(B, Cc, rng, steps=rng.randint(0, 3))
    h, frozen, ovf = compose(f, g, B)
    bw = branchwise(f, g)
    st['pairs'] += 1
    st['frozen'] += frozen
    st['ovf'] += ovf
    st['exec_eq_branchwise_ps'] += (h is not None and canon_pres(h) == canon_pres(bw))
    typed = h is not None and all(wellsorted(gg, A) and wellsorted(tt, Cc) for gg, tt in h)
    st['typed_det_disj_exh'] += (typed and determinate(h) and disjoint(h) and exhaustive(h, A))
    st['computes_gf'] += (h is not None and all(fun(h, c) == fun(g, fun(f, c)) for c in values(A, 5)))
print('(a) composition:', st)

st = {'triples': 0, 'assoc_ps': 0, 'left_unit_ps': 0, 'right_unit_ps': 0}
for trial in range(60):
    A, B, Cc, D = [rng.choice(objs) for _ in range(4)]
    f = random_arrow(A, B, rng, steps=rng.randint(0, 2))
    g = random_arrow(B, Cc, rng, steps=rng.randint(0, 2))
    h = random_arrow(Cc, D, rng, steps=rng.randint(0, 2))
    l1 = compose(compose(f, g, B)[0], h, Cc)[0]
    l2 = compose(f, compose(g, h, Cc)[0], B)[0]
    st['triples'] += 1
    st['assoc_ps'] += canon_pres(l1) == canon_pres(l2)
    xa, xb = V('ida', A), V('idb', B)
    st['left_unit_ps'] += canon_pres(compose(f, [(xb, xb)], B)[0]) == canon_pres(f)
    st['right_unit_ps'] += canon_pres(compose([(xa, xa)], f, A)[0]) == canon_pres(f)
print('(a) laws:', st)

# congruence: g o f against g o f' (f' an eta-refinement of f), on random tests
st = {'pairs': 0, 'tests_exact': 0, 'separated': 0, 'inexact': 0}
for trial in range(20):
    A, B, Cc = rng.choice(objs), rng.choice(objs), rng.choice(objs)
    f = random_arrow(A, B, rng, steps=rng.randint(0, 3))
    f2 = eta_refine(f, rng, steps=2)
    g = random_arrow(B, Cc, rng, steps=rng.randint(0, 3))
    h1, h2 = compose(f, g, B)[0], compose(f2, g, B)[0]
    st['pairs'] += 1
    TY = {'i': A, 'o': Cc}
    for _ in range(25):
        T = random_test(A, Cc, rng, max_stars=3, p_cyclic=0.4)
        a, b = verdict_cover(arrow(h1), T, TY), verdict_cover(arrow(h2), T, TY)
        if a in ('pass', 'fail') and b in ('pass', 'fail'):
            st['tests_exact'] += 1
            st['separated'] += a != b
        else:
            st['inexact'] += 1
print('(a) congruence:', st)

# ------------------------------------------------------------------ (b) [z, s] and u
w1, xx, yy = V('w', ONE), V('x', NAT), V('y', NAT)
zs = [(INL(w1), ZERO), (INR(xx), S(xx))]
uu = [(ZERO, INL(STAR)), (S(yy), INR(yy))]
c1, fr1, _ = compose(uu, zs, Sum(ONE, NAT))     # [z,s] o u : N -> N
c2, fr2, _ = compose(zs, uu, NAT)               # u o [z,s] : 1+N -> 1+N
print('(b) [z,s] o u =', pstr(c1), '  frozen', fr1)
print('(b) u o [z,s] =', pstr(c2), '  frozen', fr2)
etaN = [(ZERO, ZERO), (S(V('q', NAT)), S(V('q', NAT)))]
print('    [z,s] o u ~ps eta_N:', canon_pres(c1) == canon_pres(etaN))
idN = [(V('m', NAT), V('m', NAT))]
id1N = [(V('m2', Sum(ONE, NAT)), V('m2', Sum(ONE, NAT)))]
for name, h, idp, Ty in [('[z,s] o u vs id_N', c1, idN, NAT), ('u o [z,s] vs id_1+N', c2, id1N, Sum(ONE, NAT))]:
    sep = ex = inx = 0
    for _ in range(150):
        T = random_test(Ty, Ty, rng, max_stars=3, p_cyclic=0.4)
        a, b = verdict_cover(arrow(h), T, {'i': Ty, 'o': Ty}), verdict_cover(arrow(idp), T, {'i': Ty, 'o': Ty})
        if a in ('pass', 'fail') and b in ('pass', 'fail'):
            ex += 1
            sep += a != b
        else:
            inx += 1
    print('    %-22s 150 random tests: %d exact, %d separating, %d inexact' % (name, ex, sep, inx))
print('    [z,s] exhaustive/disjoint/determinate:', exhaustive(zs, Sum(ONE, NAT)), disjoint(zs), determinate(zs),
      ' u:', exhaustive(uu, NAT), disjoint(uu), determinate(uu))

# ------------------------------------------------------------------ (c) copairing and pairing beta
st = {'copair': 0, 'copair_beta_ps': 0, 'pair': 0, 'pair_beta_fun': 0, 'pair_beta_ps': 0}
for trial in range(30):
    A, B, Cc = rng.choice(objs), rng.choice(objs), rng.choice(objs)
    f = random_arrow(A, Cc, rng, steps=2)
    g = random_arrow(B, Cc, rng, steps=2)
    cop = [(INL(p), t) for p, t in f] + [(INR(p), t) for p, t in g]
    inl_ = [(V('k', A), INL(V('k', A)))]
    st['copair'] += 1
    st['copair_beta_ps'] += canon_pres(compose(inl_, cop, Sum(A, B))[0]) == canon_pres(f)
    # pairing <f, g> : A -> C x D as the joint refinement
    D = rng.choice(objs)
    f1 = random_arrow(A, Cc, rng, steps=2)
    g1 = random_arrow(A, D, rng, steps=2)
    pr = []
    for p, t in f1:
        for q, s in g1:
            pp, tt = rename(p, 'L'), rename(t, 'L')
            qq, ss = rename(q, 'R'), rename(s, 'R')
            th = unify([(pp, qq)])
            if th is not None:
                pr.append((resolve(pp, th), PAIR(resolve(tt, th), resolve(ss, th))))
    pi1 = [(PAIR(V('a', Cc), V('b', D)), V('a', Cc))]
    st['pair'] += 1
    h = compose(pr, pi1, Prod(Cc, D))[0]
    st['pair_beta_fun'] += all(fun(h, c) == fun(f1, c) for c in values(A, 5))
    st['pair_beta_ps'] += canon_pres(h) == canon_pres(f1)
print('(c) beta:', st)

# ------------------------------------------------------------------ (d) copy and discard at N
print('(d) copy law at N:')


def copy_composites(f, A, B):
    xA, xB = V('dA', A), V('dB', B)
    dA = [((+1, 'i', xA), (-1, 'd0', xA), (-1, 'd1', xA))]
    dB = [((+1, 'e', xB), (-1, 'o0', xB), (-1, 'o1', xB))]
    F = arrow(f)
    left, fr1, _ = cut(F, dB, [('o', 'e')], [B])                    # delta_B o f
    ff = relabel(F, {'i': 'a0', 'o': 'o0'}) + relabel(F, {'i': 'a1', 'o': 'o1'})
    right, fr2, _ = cut(dA, ff, [('d0', 'a0'), ('d1', 'a1')], [A, A])  # (f par f) o delta_A
    return left, right, fr1 + fr2


cases = []
for A, B in [(NAT, NAT), (NAT, TWO), (TWO, NAT), (Sum(ONE, NAT), Prod(NAT, TWO))]:
    for _ in range(4):
        cases.append((A, B, random_arrow(A, B, rng, steps=2), 'determinate'))
    for _ in range(4):
        cases.append((A, B, random_arrow(A, B, rng, steps=2, fresh_out=True), 'fresh allowed'))
st = {'cases': 0, 'nose_eq': 0, 'nose_eq_iff_determinate': 0, 'frozen': 0, 'rel_pred_diff': 0, 'witnessed': 0,
      'rel_pred_eq': 0, 'eq_tests_sep': 0}
for A, B, f, kind in cases:
    left, right, frozen = copy_composites(f, A, B)
    st['cases'] += 1
    st['frozen'] += frozen
    eq = canon_const(left) == canon_const(right)
    st['nose_eq'] += eq
    st['nose_eq_iff_determinate'] += (eq == determinate(f))
    TY = {'i': A, 'o0': B, 'o1': B}
    # relational prediction: copy holds up to ~c iff every fibre has <= 1 element
    multi = None
    for c in values(A, 3):
        outs = evalf(f, c)
        if outs and not is_closed(outs[0][1]):
            ds = [d for d in values(B, 3) if match(outs[0][1], d) is not None]
            if len(ds) >= 2:
                multi = (c, ds[0], ds[1])
                break
    if multi:
        st['rel_pred_diff'] += 1
        c, d, d2 = multi
        T = [((-1, 'i', c),), ((+1, 'o0', d),), ((+1, 'o1', d2),)]
        a, b = verdict_cover(left, T, TY), verdict_cover(right, T, TY)
        st['witnessed'] += (a == 'fail' and b == 'pass')
    else:
        st['rel_pred_eq'] += 1
        for _ in range(40):
            T = [((-1, 'i', random_term(A, {NAT: [V('r', NAT)]}, rng)),)]
            for o in ('o0', 'o1'):
                if rng.random() < 0.7:
                    T.append(((+1, o, random_term(B, {NAT: [V('r2', NAT)], B: [V('r3', B)]}, rng)),))
            if rng.random() < 0.3:
                T.append(tuple())
            a, b = verdict_cover(left, T, TY), verdict_cover(right, T, TY)
            st['eq_tests_sep'] += (a != b)
print('   ', st)

st = {'cases': 0, 'discard_iff_exhaustive': 0}
for A, B in [(NAT, NAT), (Sum(ONE, NAT), TWO), (N2, NAT)]:
    for _ in range(8):
        f = random_arrow(A, B, rng, steps=2, fresh_out=rng.random() < 0.5)
        if rng.random() < 0.5 and len(f) >= 2:
            f = f[1:]
        eps = [((+1, 'e', V('we', B)),)]
        ef = cut(arrow(f), eps, [('o', 'e')], [B])[0]          # eps_B o f, at {i}
        epsA = [((+1, 'i', V('wa', A)),)]
        exh, c = covers([g for g, _ in f], A)
        TYi = {'i': A}
        if exh:
            sep = 0
            for _ in range(30):
                T = [((-1, 'i', random_term(A, {NAT: [V('r', NAT)], A: [V('ra', A)]}, rng)),)]
                if rng.random() < 0.3:
                    T.append(tuple())
                sep += verdict_cover(ef, T, TYi) != verdict_cover(epsA, T, TYi)
            ok = sep == 0
        else:
            T = [((-1, 'i', c),)]
            ok = verdict_cover(ef, T, TYi) == 'fail' and verdict_cover(epsA, T, TYi) == 'pass'
        st['cases'] += 1
        st['discard_iff_exhaustive'] += ok
print('(d) discard law at N:', st)

# ------------------------------------------------------------------ (e) comonoid laws at N
print('(e) comonoid laws at N ((J-H4)), executed, on the nose:')
for Ty in [NAT, Sum(ONE, NAT), Prod(NAT, TWO)]:
    xv = V('cx', Ty)
    delta = [((+1, 'i', xv), (-1, 'd0', xv), (-1, 'd1', xv))]
    idY = lambda a, b: [((+1, a, V('iy', Ty)), (-1, b, V('iy', Ty)))]
    dl = [((+1, 'a0', V('dx', Ty)), (-1, 'o0', V('dx', Ty)), (-1, 'o1', V('dx', Ty)))] + idY('a1', 'o2')
    lhs = cut(delta, dl, [('d0', 'a0'), ('d1', 'a1')], [Ty, Ty])[0]
    dr = idY('a0', 'o0') + [((+1, 'a1', V('dx', Ty)), (-1, 'o1', V('dx', Ty)), (-1, 'o2', V('dx', Ty)))]
    rhs = cut(delta, dr, [('d0', 'a0'), ('d1', 'a1')], [Ty, Ty])[0]
    triple = [((+1, 'i', V('t', Ty)), (-1, 'o0', V('t', Ty)), (-1, 'o1', V('t', Ty)), (-1, 'o2', V('t', Ty)))]
    el = [((+1, 'a0', V('ex', Ty)),)] + idY('a1', 'o')
    cl = cut(delta, el, [('d0', 'a0'), ('d1', 'a1')], [Ty, Ty])[0]
    idT = [((+1, 'i', V('iz', Ty)), (-1, 'o', V('iz', Ty)))]
    sw = [((+1, 'a0', V('s0', Ty)), (-1, 'o1', V('s0', Ty))), ((+1, 'a1', V('s1', Ty)), (-1, 'o0', V('s1', Ty)))]
    swd = cut(delta, sw, [('d0', 'a0'), ('d1', 'a1')], [Ty, Ty])[0]
    dlt = [((+1, 'i', xv), (-1, 'o0', xv), (-1, 'o1', xv))]
    print('   %-8s coassoc ~ps triple: %s / %s   counit (eps par id) o delta ~ps id: %s   cocommutative: %s'
          % (sstr(Ty), canon_const(lhs) == canon_const(triple), canon_const(rhs) == canon_const(triple),
             canon_const(cl) == canon_const(idT), canon_const(swd) == canon_const(dlt)))

# ------------------------------------------------------------------ (f) the broader class
fz = [(V('x', NAT), V('w', NAT))]
pred = [(ZERO, ZERO), (S(V('y', NAT)), V('y', NAT))]
h, frozen, _ = compose(fz, pred, NAT)
print('(f) pred o [x -> w] =', pstr(h), ' frozen', frozen, ' disjoint guards:', disjoint(h))
fails = sum(verdict_cover(arrow(h), random_test(NAT, NAT, rng), {'i': NAT, 'o': NAT}) == 'fail' for _ in range(100))
print('    fails %d of 100 random tests; universe:' % fails, analyse(arrow(h), [], {'i': NAT, 'o': NAT})[1])
print('time %.1fs' % (time.time() - t0))
