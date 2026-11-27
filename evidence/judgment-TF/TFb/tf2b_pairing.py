"""TFb tf2b: the pairing obstruction, with the two exact formulations. Evidence only.
P ranges over random typed constellations at {p0: 2, p1: 2, q0: 2x2} with an optional internal
typed site k: 2 (both signs). Members: P passes the four closed par-point tests with eps at q0.
(alpha) behavioural: the probe matrix M(s, t) = {d in CP(2x2) : P passes [-p0(s), -p1(t)] + [+q0(d)]};
        P computes a function iff every M(s, t) is a singleton {c(s, t)}.
(beta)  execution: Ex(P + K + par-point(s, t)) is a closed point [-q0(c)] up to the interface tests
        at {q0} (passes empty and eps, and exactly one closed consumer).
For each, record whether c depends on both inputs, and whether c is the pairing.
The generator is biased towards functional stars (one input ray, one output ray) and also
produces two-input stars, internal links, blank stars and fresh outputs."""
import os
import random
import sys
import time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import gvh as G  # noqa: E402
import garrows as R  # noqa: E402
from gvh import Var, ray, cstr, verdict, ONE, TWO, PROD, PAIR, gen_closed  # noqa: E402

VB = 8
T22 = PROD(TWO, TWO)
TYp = {'p0': TWO, 'p1': TWO, 'q0': T22, 'k': TWO}
closed = gen_closed(TWO)
CP22 = gen_closed(T22)
t0 = time.time()


def run(M, T, TY):
    r, info = verdict(M, T, TY, VB=VB, detail=True)
    return r, bool(info.get('overflow'))


def rand_star(rng):
    names = {TWO: ['x', 'y'], ONE: ['e'], T22: ['m']}

    def term(ty):
        return R.rand_term(ty, rng, depth=2, pvar=0.5, names=lambda t: names.get(t, ['z']))
    kind = rng.random()
    if kind < 0.45:                       # functional: one input, one output
        site = rng.choice(['p0', 'p1'])
        st = [ray(+1, site, term(TWO)), ray(-1, 'q0', term(T22))]
    elif kind < 0.6:                      # a consumer at one input
        st = [ray(+1, rng.choice(['p0', 'p1']), term(TWO))]
    elif kind < 0.7:                      # two inputs (pack-like)
        st = [ray(+1, 'p0', term(TWO)), ray(+1, 'p1', term(TWO)), ray(-1, 'q0', term(T22))]
    elif kind < 0.95:                     # internal relays at k
        st = []
        for site, sign, ty in (('p0', +1, TWO), ('p1', +1, TWO), ('q0', -1, T22), ('k', +1, TWO), ('k', -1, TWO)):
            if rng.random() < 0.45:
                st.append(ray(sign, site, term(ty)))
    else:
        st = []
    return st


def rand_P(rng):
    return [rand_star(rng) for _ in range(rng.randint(1, 4))]


def par(s, t):
    return [[ray(-1, 'p0', s), ray(-1, 'p1', t)]]


eps = [[ray(+1, 'q0', Var('w', T22))]]


def exec_point(P, s, t):
    pt = [[ray(-1, 'cp0', s), ray(-1, 'cp1', t)]]
    try:
        comp, n, _, _ = G.wired_cut(pt, P, [('cp0', 'p0', -1), ('cp1', 'p1', -1)], VB=10)
    except AssertionError:
        return None
    return comp


def closed_point_of(X):
    """c if X behaves as the closed point [-q0(c)] on {empty, eps, the closed consumers}; else None."""
    TY = {'q0': T22, 'k': TWO}
    if not run(X, [], TY)[0] or not run(X, eps, TY)[0]:
        return None
    hits = [c for c in CP22 if run(X, [[ray(+1, 'q0', c)]], TY)[0]]
    return hits[0] if len(hits) == 1 else None


def dep(c):
    ds = any(c[(s, t)] != c[(s, t2)] for s in closed for t in closed for t2 in closed)
    dt = any(c[(s, t)] != c[(s2, t)] for s in closed for s2 in closed for t in closed)
    return ds, dt


rng = random.Random(17)
st = dict(sampled=0, typed=0, members=0, ovf=0, a_fun=0, a_joint=0, a_pair=0, b_fun=0, b_joint=0, b_pair=0,
          b_exfail=0, a_sep_s=0, a_sep_t=0, a_const=0)
for it in range(30000):
    P = rand_P(rng)
    st['sampled'] += 1
    if not G.typed(P, TYp):
        continue
    st['typed'] += 1
    ok = True
    for s in closed:
        for t in closed:
            r, o = run(P, par(s, t) + eps, TYp)
            st['ovf'] += o
            if not r:
                ok = False
                break
        if not ok:
            break
    if not ok:
        continue
    st['members'] += 1
    # (alpha)
    M = {}
    for s in closed:
        for t in closed:
            M[(s, t)] = [d for d in CP22 if run(P, par(s, t) + [[ray(+1, 'q0', d)]], TYp)[0]]
    if all(len(v) == 1 for v in M.values()):
        st['a_fun'] += 1
        c = {k: v[0] for k, v in M.items()}
        ds, dt = dep(c)
        st['a_joint'] += ds and dt
        st['a_sep_s'] += ds and not dt
        st['a_sep_t'] += dt and not ds
        st['a_const'] += not ds and not dt
        if all(c[(s, t)] == PAIR(s, t) for s in closed for t in closed):
            st['a_pair'] += 1
            print('    (alpha) PAIRING', cstr(P))
        if ds and dt:
            print('    (alpha) JOINT', cstr(P))
    # (beta)
    cb = {}
    for s in closed:
        for t in closed:
            X = exec_point(P, s, t)
            if X is None:
                cb = None
                break
            cb[(s, t)] = closed_point_of(X)
        if cb is None:
            break
    if cb is None:
        st['b_exfail'] += 1
        continue
    if all(v is not None for v in cb.values()):
        st['b_fun'] += 1
        ds, dt = dep(cb)
        st['b_joint'] += ds and dt
        if all(cb[(s, t)] == PAIR(s, t) for s in closed for t in closed):
            st['b_pair'] += 1
            print('    (beta) PAIRING', cstr(P))
        if ds and dt:
            print('    (beta) JOINT', cstr(P))
print('  sampled %(sampled)d; typed %(typed)d; members of the closed par-point tests with eps %(members)d'
      ' (overflowing membership tests %(ovf)d)' % st)
print('  (alpha) members computing a function by probes: %(a_fun)d: constant %(a_const)d, depending on p0 only '
      '%(a_sep_s)d, on p1 only %(a_sep_t)d, on both %(a_joint)d; pairings %(a_pair)d' % st)
print('  (beta)  members whose execution is a closed point at every input: %(b_fun)d; depending on both '
      '%(b_joint)d; pairings %(b_pair)d; executions over the bound %(b_exfail)d' % st)
print('  (%.0fs)' % (time.time() - t0))
