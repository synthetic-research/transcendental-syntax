"""TFb tf2: the universal properties in M_c^gen, and the pairing obstruction. Evidence only.
A. Product A x B (A = 2, B = 3 = 1+2) over stages C in {2x2, 3}: <f, g> by joint refinement is a
   typed, disjoint, exhaustive, determinate member; pi_i o <f, g> has f's (g's) function and is
   never separated from it; uniqueness: for random h: C -> A x B, h vs <pi1 o h, pi2 o h>.
B. Terminal 1: random arrows A -> 1 against bang_A.
C. Pairing obstruction: random constellations P at {p0: 2, p1: 2, q0: 2x2} with an optional
   internal typed site k; members of the par-point sequent tests (closed points, eps); their
   executed outputs; is any output jointly dependent, is any P a pairing?
Bounds and overflow counts printed."""
import itertools
import os
import random
import sys
import time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import gvh as G  # noqa: E402
import garrows as R  # noqa: E402
from gvh import Var, ray, cstr, verdict, ONE, TWO, SUM, PROD, PAIR, INL, INR, STAR, A_, B_, gen_closed, tstr  # noqa: E402

VB = 8
t0 = time.time()


def run(M, T, TY):
    r, info = verdict(M, T, TY, VB=VB, detail=True)
    return r, bool(info.get('overflow'))


def campaign(M1, M2, TY, sites, n, seed):
    rng = random.Random(seed)
    dec = ov = sep = 0
    ex = None
    for _ in range(n):
        T = R.struct_test(sites, rng)
        r1, o1 = run(M1, T, TY)
        r2, o2 = run(M2, T, TY)
        if o1 or o2:
            ov += 1
            continue
        dec += 1
        if r1 != r2:
            sep += 1
            ex = ex or T
    return dec, ov, sep, ex


def rand_arrow(C, D, rng):
    """a random admissible exhaustive arrow C -> D: random exhaustive linear split of C; outputs are
    random terms of T_D over the guard's variables (determinate) or closed."""
    pats = R.rand_split_patterns(C, rng, steps=rng.randint(0, 3))
    stars = []
    for p in pats:
        vs = {}
        for n, s in G.tvar_occ(p):
            vs.setdefault(s, []).append(n)

        def names(ty, vs=vs):
            return vs.get(ty) or None
        out = out_term(D, rng, vs)
        stars.append([ray(+1, 'p0', p), ray(-1, 'q0', out)])
    return ([C], [D], stars)


def out_term(D, rng, vs, depth=2):
    if D in vs and rng.random() < 0.4:
        return Var(rng.choice(vs[D]), D)
    if depth <= 0:
        return rng.choice(gen_closed(D))
    if D == ONE:
        return STAR
    if D[0] == '+':
        return INL(out_term(D[1], rng, vs, depth - 1)) if rng.random() < 0.5 else INR(out_term(D[2], rng, vs, depth - 1))
    return PAIR(out_term(D[1], rng, vs, depth - 1), out_term(D[2], rng, vs, depth - 1))


A, B = TWO, SUM(ONE, TWO)
AB = PROD(A, B)
print('== A. the product %s with projections ==' % G.sstr(AB))
pi1, pi2 = R.proj(A, B, 1), R.proj(A, B, 2)
print('  pi1 = %s; pi2 = %s' % (cstr(pi1[2]), cstr(pi2[2])))
st = dict(pairs=0, adm=0, member=0, beta_tab=0, dec=0, ov=0, sep=0, uniq_tab=0, udec=0, uov=0, usep=0)
for C in (PROD(TWO, TWO), SUM(ONE, TWO)):
    rng = random.Random(5)
    TYc = R.TYof([C], [AB])
    pts = R.point_pool(C, rng, n=5)
    S = R.sequent_tests(C, AB, pts, n_cons=2, rng=random.Random(6))
    for it in range(12):
        f = rand_arrow(C, A, rng)
        g = rand_arrow(C, B, rng)
        h = R.pairing(f, g)
        st['pairs'] += 1
        st['adm'] += G.typed(h[2], TYc) and R.disjoint(h[2]) and R.determinate(h[2]) and \
            all(R.evaluate(h, 0, v)[0] != 'bad' if isinstance(R.evaluate(h, 0, v), tuple) else True for v in gen_closed(C))
        st['member'] += all(run(h[2], T, TYc)[0] for T in S)
        for pi, k in ((pi1, f), (pi2, g)):
            c = R.comp(pi, h)
            st['beta_tab'] += R.table(c) == R.table(k)
            d, o, s, ex = campaign(c[2], k[2], R.TYof([C], k[1]), {'p0': (+1, C), 'q0': (-1, k[1][0])}, 25, 300 + it)
            st['dec'] += d
            st['ov'] += o
            st['sep'] += s
        hh = rand_arrow(C, AB, rng)
        rebuilt = R.pairing(R.comp(pi1, hh), R.comp(pi2, hh))
        st['uniq_tab'] += R.table(rebuilt) == R.table(hh)
        d, o, s, ex = campaign(hh[2], rebuilt[2], TYc, {'p0': (+1, C), 'q0': (-1, AB)}, 25, 400 + it)
        st['udec'] += d
        st['uov'] += o
        st['usep'] += s
        if s:
            print('    UNIQUENESS SEPARATED', cstr(hh[2]), '|', cstr(rebuilt[2]), '|', cstr(ex))
print('  %(pairs)d pairings <f, g> over stages 2x2 and 1+2: admissible and exhaustive %(adm)d; members %(member)d' % st)
print('  beta: pi_i o <f, g> has the function of f (g): %(beta_tab)d of 2x; random tests: %(dec)d decided, '
      '%(ov)d overflow, %(sep)d separations' % st)
print('  uniqueness: h vs <pi1 o h, pi2 o h>: same function %(uniq_tab)d; random tests: %(udec)d decided, '
      '%(uov)d overflow, %(usep)d separations' % st)
eta = R.pairing(pi1, pi2)
print('  <pi1, pi2> = %s' % cstr(eta[2]))
print('  (%.0fs)' % (time.time() - t0))

print()
print('== B. the terminal object 1 ==')
tot = [0, 0, 0]
for Aa in (TWO, PROD(TWO, ONE), SUM(ONE, PROD(ONE, ONE))):
    rng = random.Random(8)
    for it in range(4):
        h = rand_arrow(Aa, ONE, rng)
        d, o, s, ex = campaign(h[2], R.bang(Aa)[2], R.TYof([Aa], [ONE]), {'p0': (+1, Aa), 'q0': (-1, ONE)}, 40, 500 + it)
        tot[0] += d
        tot[1] += o
        tot[2] += s
        if s:
            print('    SEPARATED', cstr(h[2]), cstr(ex))
print('  12 random arrows into 1 (from 2, 2x1, 1+(1x1)) vs bang: %d decided, %d overflow, %d separations' % tuple(tot))

print()
print('== C. the pairing obstruction: random constellations P at {p0:2, p1:2, q0:2x2}, internal k:2 ==')
T22 = PROD(TWO, TWO)
TYp = {'p0': TWO, 'p1': TWO, 'q0': T22, 'k': TWO}
closed = gen_closed(TWO)


def rand_P(rng):
    n = rng.randint(1, 4)
    P = []
    for _ in range(n):
        names = {TWO: ['x', 'y'], ONE: ['e']}
        st_ = []
        for site, sign, ty in (('p0', +1, TWO), ('p1', +1, TWO), ('q0', -1, T22), ('k', +1, TWO), ('k', -1, TWO)):
            if rng.random() < (0.5 if site != 'k' else 0.25):
                st_.append(ray(sign, site, R.rand_term(ty, rng, depth=2, pvar=0.5,
                                                         names=lambda t, nm=names: nm.get(t, ['z']))))
        P.append(st_)
    return P


def par_test(s, t, cons):
    return [[ray(-1, 'p0', s), ray(-1, 'p1', t)]] + cons


def outputs(P, s, t):
    pt = [[ray(-1, 'cp0', s), ray(-1, 'cp1', t)]]
    try:
        comp, n, _, _ = G.wired_cut(pt, P, [('cp0', 'p0', -1), ('cp1', 'p1', -1)], VB=10)
    except AssertionError:
        return None
    return frozenset(G.canon_ps([[r for r in st_ if r[0] == 'ray' and r[2] == 'q0']]) for st_ in comp)


rng = random.Random(9)
stats = dict(sampled=0, typed=0, members=0, joint=0, pairing=0, ovf=0, exfail=0)
eps = [[ray(+1, 'q0', Var('w', T22))]]
for it in range(40000):
    P = rand_P(rng)
    stats['sampled'] += 1
    if not G.typed(P, TYp):
        continue
    stats['typed'] += 1
    ok = True
    for s in closed:
        for t in closed:
            r, o = run(P, par_test(s, t, eps), TYp)
            if o:
                stats['ovf'] += 1
            if not r:
                ok = False
                break
        if not ok:
            break
    if not ok:
        continue
    stats['members'] += 1
    outs = {(s, t): outputs(P, s, t) for s in closed for t in closed}
    if any(v is None for v in outs.values()):
        stats['exfail'] += 1
        continue
    dep_s = any(outs[(s, t)] != outs[(s, t2)] for s in closed for t in closed for t2 in closed)
    dep_t = any(outs[(s, t)] != outs[(s2, t)] for s in closed for s2 in closed for t in closed)
    if dep_s and dep_t:
        stats['joint'] += 1
        print('    JOINTLY DEPENDENT MEMBER', cstr(P))
    if all(outs[(s, t)] == frozenset([G.canon_ps([[ray(-1, 'q0', PAIR(s, t))]])]) for s in closed for t in closed):
        stats['pairing'] += 1
        print('    PAIRING MEMBER', cstr(P))
print('  sampled %(sampled)d, typed %(typed)d, members of the 4 closed par-point tests with eps %(members)d '
      '(tests overflowing: %(ovf)d); executed outputs depending on both inputs: %(joint)d; pairings: %(pairing)d; '
      'execution over bound: %(exfail)d' % stats)
print('  (%.0fs)' % (time.time() - t0))
