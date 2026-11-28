"""v3: Theorem 3 (TS section 1.3), checked with my own executor vts.py.
Everything composite is EXECUTED by the wired cut (mediators included); functions on closed
points are computed by matching (f-bar). The FinSet side (pullback sets) uses only integers/keys."""
import itertools
import os
import random
import sys
import time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from vts import *  # noqa: F401,F403

t0 = time.time()
rng = random.Random(58003)
p = p_family()
cnt = {}


def bump(k, v=1):
    cnt[k] = cnt.get(k, 0) + v


def rand_out(rng, s, avail, pv=0.5):
    vs = [v for v in avail if v[2] == s]
    if vs and rng.random() < pv:
        return rng.choice(vs)
    if s == ONE:
        return STAR
    if s[0] == '+':
        return inl(rand_out(rng, s[1], avail, pv)) if rng.random() < 0.5 else inr(rand_out(rng, s[2], avail, pv))
    return pair(rand_out(rng, s[1], avail, pv), rand_out(rng, s[2], avail, pv))


SPL = {}


def fams(s):
    if s not in SPL:
        SPL[s] = [[var(s, 'z')]] + exhaustive_splits(s, 40)
    return SPL[s]


def rand_arrow(rng, dom, cod):
    fam = rng.choice(fams(dom))
    alts = []
    for g in fam:
        m = {v[1]: var(v[2], 'a') for v in tvars(g)}
        g2 = subst(g, m)
        alts.append((g2, rand_out(rng, cod, tvars(g2))))
    A = arrow(dom, cod, alts)
    assert admissible(A)[0] and exhaustive(A), astr(A)
    return A


def fs_pullback(sigma, q):
    return {(repr(d), repr(x)) for d in closed(sigma[0]) for x in closed(q[0]) if ev(sigma, d) == ev(q, x)}


def check_pb(sigma, q, stages, label, cone_cap=None, verbose=False):
    assert admissible(sigma)[0] and exhaustive(sigma) and admissible(q)[0] and exhaustive(q), label
    PB = pullback(sigma, q)
    pbset = fs_pullback(sigma, q)
    if PB is None:
        bump('no_object')
        bump('no_object_but_nonempty', bool(pbset))
        return None
    P, pi1, pi2, r0 = PB['P'], PB['pi1'], PB['pi2'], PB['r0']
    bump('pullbacks')
    # (a) legs: typed, determinate, disjoint guards, exhaustive
    for leg in (pi1, pi2):
        bump('legs_bad', not (admissible(leg)[0] and exhaustive(leg)))
    # pieces pairwise non-unifiable
    Js = [pc['J'] for pc in PB['pieces']]
    bump('pieces_overlap', any(unifiable(x, y) for x, y in itertools.combinations(Js, 2)))
    # pieces = guards of the executed cut D o (sigma x q)
    Dq = diag_recogniser(sigma[1])
    ex, nc, na, fr = compose(Dq, product_map(sigma, q), count_all=True)
    bump('pieces_vs_cut_bad', sorted(tkey(g) for g, _ in ex[2]) != sorted(tkey(J) for J in Js) or fr != 0)
    # (b) the square on the nose, by executed cuts
    l, nl, _, frl = compose(sigma, pi1)
    r, nr, _, frr = compose(q, pi2)
    bump('square_bad', not eq_ps(l, r) or frl or frr)
    # key lemma, directly: (d, x) in the FinSet pullback iff pair(d, x) is an instance of a piece;
    # then of exactly one piece, with a unique instance; and closed points of P biject with it
    for d in closed(sigma[0]):
        for x in closed(q[0]):
            inst = [(i, match(J, pair(d, x))) for i, J in enumerate(Js)]
            inst = [(i, m) for i, m in inst if m is not None]
            inpb = (repr(d), repr(x)) in pbset
            bump('key_bad', (len(inst) == 1) != inpb or len(inst) > 1)
    img = [(repr(ev(pi1, c)), repr(ev(pi2, c))) for c in closed(P)]
    bump('bij_bad', not (len(set(img)) == len(img) == card(P) and set(img) == pbset))
    if verbose:
        print('   P = %s ; pi1 = %s ; pi2 = %s' % (sstr(P), astr(pi1), astr(pi2)))
    # universality at stages
    for Th in stages:
        cones = []
        for tau in all_functions(Th, sigma[0]):
            st = [ev(sigma, ev(tau, c)) for c in closed(Th)]
            ch = [[x for x in closed(q[0]) if ev(q, x) == st[i]] for i in range(len(st))]
            for xs in itertools.product(*ch):
                cones.append((tau, from_values(Th, q[0], list(xs))))
        nP = card(P) ** card(Th)
        bump('cones', len(cones))
        bump('arrows_into_P', nP)
        bump('count_bad', len(cones) != nP)
        # uniqueness at the level of functions: m' -> (pi1-bar m', pi2-bar m') injective
        seen = {}
        for mm in all_functions(Th, P):
            kk = (tuple(repr(ev(pi1, ev(mm, c))) for c in closed(Th)),
                  tuple(repr(ev(pi2, ev(mm, c))) for c in closed(Th)))
            seen[kk] = seen.get(kk, 0) + 1
        bump('unique_bad', any(v > 1 for v in seen.values()))
        sample = cones if cone_cap is None or len(cones) <= cone_cap else rng.sample(cones, cone_cap)
        for tau, u in sample:
            m = mediator(tau, u, PB)                       # EXECUTED r0 o <tau, u>
            bump('mediators')
            ok = admissible(m)[0] and exhaustive(m)
            b1 = compose(pi1, m)[0]
            b2 = compose(pi2, m)[0]
            ok = ok and fn(b1) == fn(tau) and fn(b2) == fn(u)
            bump('med_bad', not ok)
            bump('beta_ps_full', eq_ps(b1, tau) and eq_ps(b2, u))
    return PB


print('V3 (a): the presentations of TS section 1.3, against p; P read literally')
x1, x2 = var(B, 'x'), var(B, 'y')
y, z = var(ONE, 'y'), var(ONE, 'z')
n1, n2 = var(ONE, 'n'), var(ONE, 'm')
e = var(B, 'e')
w, w2 = var(A_a, 'w'), var(A_b, 'w')
swap = arrow(B, B, [(inl(y), inr(y)), (inr(z), inl(z))])
LIST = [('B', 'id (one rule)', ident(B)),
        ('B', 'eta_B', arrow(B, B, [(inl(y), inl(y)), (inr(z), inr(z))])),
        ('B', 'swap', swap), ('B', 'swap (full split)', full_split(swap)),
        ('B', 'const a (one rule)', const(B, B, a)), ('B', 'const a (full)', full_split(const(B, B, a))),
        ('B', 'const b (one rule)', const(B, B, b)), ('B', 'const b (full)', full_split(const(B, B, b))),
        ('E', 'p (kernel pair)', p_family()),
        ('E', '[inl(w) |-> w, inr(w\') |-> a]', arrow(E, B, [(inl(w), w), (inr(w2), a)])),
        ('E', 'const b (one rule)', const(E, B, b))]
LIST += [('E', 'full split %s' % ''.join(tstr(v) for v in fn(s)), s) for s in all_functions(E, B)]
LIST += [('BxB', 'pi1', arrow(BB, B, [(pair(x1, x2), x1)])),
         ('BxB', 'pi2', arrow(BB, B, [(pair(x1, x2), x2)])),
         ('BxB', 'XOR', arrow(BB, B, [(pair(inl(n1), inl(n2)), b), (pair(inl(n1), inr(n2)), a),
                                      (pair(inr(n1), inl(n2)), a), (pair(inr(n1), inr(n2)), b)])),
         ('BxB', 'EQ (non-linear)', arrow(BB, B, [(pair(e, e), a), (pair(a, b), b), (pair(b, a), b)])),
         ('BxB', 'AND-like', arrow(BB, B, [(pair(inl(n1), x1), x1), (pair(inr(n2), x2), b)]))]
LIST += [('BxB', 'full split %s' % ''.join(tstr(v) for v in fn(s)), s) for s in all_functions(BB, B)]
print('   %d presentations' % len(LIST))
stg = {'B': [ONE, B, E], 'E': [ONE, B, E], 'BxB': [ONE, B]}
for sn, desc, s in LIST:
    PB = check_pb(s, p, stg[sn], desc, cone_cap=None)
    if not desc.startswith('full split'):
        print('   %-4s %-32s P = %-40s |P| = %d' % (sn, desc, sstr(PB['P']), card(PB['P'])))
print('   counters so far:', dict(sorted(cnt.items())))
print('   the remaining stages of TS (E for BxB-sigmas, BxB for all), cones sampled (cap 120 each):')
before = dict(cnt)
for sn, desc, s in LIST:
    sts = [BB] if sn in ('B', 'E') else [E, BB]
    check_pb(s, p, sts, desc, cone_cap=120)
print('   changes:', {k: cnt[k] - before.get(k, 0) for k in sorted(cnt) if cnt[k] != before.get(k, 0)})

print()
print('V3 (b): TS\'s table, literally')
PB = pullback(ident(B), p)
etaE = arrow(E, E, [(inl(var(A_a, 'u')), inl(var(A_a, 'u'))), (inr(var(A_b, 'u')), inr(var(A_b, 'u')))])
# rebuild eta_E with shared variables per star
u1, u2 = var(A_a, 'u'), var(A_b, 'u')
etaE = arrow(E, E, [(inl(u1), inl(u1)), (inr(u2), inr(u2))])
print('   id_B (one rule): P = %s ; pi1 ~ps p: %s ; pi2 ~ps eta_E: %s' %
      (sstr(PB['P']), eq_ps(PB['pi1'], p), eq_ps(PB['pi2'], etaE)))
for Dl in [ONE, B, E, BB]:
    print('   const a (one rule) at %s: P = %s ; const b: P = %s' %
          (sstr(Dl), sstr(pullback(const(Dl, B, a), p)['P']), sstr(pullback(const(Dl, B, b), p)['P'])))
for s in all_functions(E, B):
    want = rsum([A_a if v == a else A_b for v in fn(s)])
    bump('fullsplit_table_bad', sstr(pullback(s, p)['P']) != sstr(want))
print('   full splits out of E: P = +_d A(sigma(d)) literally: failures %d' % cnt.get('fullsplit_table_bad', 0))
for s in all_functions(BB, B):
    want = rsum([A_a if v == a else A_b for v in fn(s)])
    bump('fullsplit_table_bad', sstr(pullback(s, p)['P']) != sstr(want))
print('   full splits out of BxB too: failures %d' % cnt.get('fullsplit_table_bad', 0))

print()
print('V3 (c): random GENERAL cospans sigma : D -> G <- X : q (nested sorts, non-linear guards,'
      ' variable outputs), stages 1 and B')
TYPES = [ONE, B, E, BB, SUM(ONE, B), PRD(B, ONE), SUM(BB, ONE), PRD(B, E), SUM(B, B)]
before = dict(cnt)
ncs = 0
while ncs < 220:
    Dl, X = rng.choice(TYPES), rng.choice(TYPES)
    G = rng.choice([B, E, BB, SUM(ONE, B), PRD(B, ONE), SUM(B, B)])
    s = rand_arrow(rng, Dl, G)
    q = rand_arrow(rng, X, G)
    if card(Dl) * card(X) > 40:
        continue
    ncs += 1
    sts = [ONE, B] if card(Dl) * card(X) <= 16 else [ONE]
    check_pb(s, q, sts, 'random', cone_cap=40)
print('   %d cospans; changes in counters:' % ncs,
      {k: cnt[k] - before.get(k, 0) for k in sorted(cnt) if cnt[k] != before.get(k, 0)})

print()
print('V3 (d): hand-built hard cases')
x = var(B, 'x')
vp, vq, vf, vk, vl = var(B, 'p'), var(B, 'q'), var(B, 'f'), var(E, 'k'), var(B, 'l')
cases = [('diagonal vs id (output correlated)', arrow(B, BB, [(x, pair(x, x))]), ident(BB)),
         ('diagonal vs swap', arrow(B, BB, [(x, pair(x, x))]),
          arrow(BB, BB, [(pair(vp, vq), pair(vq, vp))])),
         ('EQ-guard sigma with shared output', arrow(BB, B, [(pair(e, e), e), (pair(a, b), b), (pair(b, a), a)]), p_family()),
         ('non-linear q too', arrow(BB, B, [(pair(e, e), a), (pair(a, b), b), (pair(b, a), b)]),
          arrow(BB, B, [(pair(vf, vf), b), (pair(a, b), a), (pair(b, a), a)])),
         ('nested: E x B -> E (pair(x, y) |-> x) vs id_E', arrow(PRD(E, B), E, [(pair(vk, vl), vk)]), ident(E)),
         ('nested: E x B -> E vs p-like E -> E collapse', arrow(PRD(E, B), E, [(pair(vk, vl), vk)]),
          arrow(E, E, [(inl(var(A_a, 'g')), inl(a)), (inr(var(A_b, 'h')), inr(STAR))]))]
for desc, s, q in cases:
    assert admissible(s)[0] and exhaustive(s) and admissible(q)[0] and exhaustive(q), desc
    print('   %s: sigma = %s ; q = %s' % (desc, astr(s), astr(q)))
    before = dict(cnt)
    PB = check_pb(s, q, [ONE, B], desc, verbose=True)
    print('     changes:', {k: cnt[k] - before.get(k, 0) for k in sorted(cnt) if cnt[k] != before.get(k, 0)})

print()
print('V3 (e): non-cones. m = r0 o <tau, u> executed; is it ever EMPTY, and what does the point test do?')
emp = nonempty = 0
pt_pass_empty = eps_fail_empty = pt_fail_nonempty = 0
for _ in range(400):
    sn, desc, s = rng.choice(LIST)
    PB = pullback(s, p)
    Th = rng.choice([ONE, B, E])
    tau = rand_arrow(rng, Th, s[0])
    u = rand_arrow(rng, Th, E)
    if fn(compose(s, tau)[0]) == fn(compose(p, u)[0]):
        continue
    m = mediator(tau, u, PB)
    assert not exhaustive(m)
    c = next(c for c in closed(Th) if ev(m, c) is None)
    vpt = verdict(stars_of(m), [[(-1, 'i', c)]], TYof(m))[0]
    veps = verdict(stars_of(m), [[(-1, 'i', c)], [(+1, 'o', var(PB['P'], 'w'))]], TYof(m))[0]
    if not m[2]:
        emp += 1
        pt_pass_empty += vpt
        eps_fail_empty += not veps
    else:
        nonempty += 1
        pt_fail_nonempty += not vpt
print('   non-cones: %d with EMPTY m (point test [-i(c)] passes %d of them; [-i(c)] + eps fails %d);'
      ' %d with non-empty m (point test fails %d)' % (emp, pt_pass_empty, eps_fail_empty, nonempty, pt_fail_nonempty))
print()
print('final counters:', dict(sorted(cnt.items())))
print('reading: every *_bad, pieces_overlap, no_object_but_nonempty counter should be 0')
print('V3 done in %.1fs' % (time.time() - t0))
