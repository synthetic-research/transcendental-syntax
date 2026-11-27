"""VH t1b: eta-ref on admissible-shaped stars against STRUCTURED tests that pass often: a hub
star over a random subset of the placement's leaves, pendants elsewhere, consumer SPLITS at
case-typed outputs (sometimes with extra R00 rays), extra producer/consumer stars, and double
links (cyclic skeletons). Instrumented: tests with a test-side split, with a cyclic skeleton.
Evidence only."""
import os
import random
import sys
import time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from vh import Var, hat, ZERO, suc, num, ray, cstr, verdict, refine, L, Rr, dot, CASE  # noqa: E402

a_, b_ = hat('a'), hat('b')


def val(ty, rng, k, ground_bias=0.5):
    if ty in CASE:
        if rng.random() < ground_bias:
            return hat(rng.choice(CASE[ty]))
        return Var('g%d' % k + ty, ty)
    if ty == 'N':
        if rng.random() < ground_bias:
            return num(rng.randint(0, 3))
        return num(rng.randint(0, 2), Var('g%dN' % k, 'N'))
    return rng.choice([L, Rr, Var('g%dR' % k), dot(L, Var('h%dR' % k))])


def split_of(ty, rng, k):
    """an exhaustive (or, rarely, partial) consumer split over ty."""
    if ty in CASE:
        vals = [hat(c) for c in CASE[ty]]
    elif ty == 'N':
        d = rng.randint(1, 2)
        vals = [num(i) for i in range(d)] + [num(d, Var('t%dN' % k, 'N'))]
    else:
        return None
    if rng.random() < 0.15:
        vals = vals[:-1]
    return vals


def struct_test(sites, rng):
    """sites: site -> (member sign, type). Tests' sign is the opposite."""
    names = sorted(sites)
    hub_sites = [s for s in names if rng.random() < 0.5]
    T = []
    k = 0
    covered = set()
    if hub_sites:
        T.append([ray(-sites[s][0], s, val(sites[s][1], rng, k)) for s in hub_sites])
        covered |= set(hub_sites)
        k += 1
    for s in names:
        if s in covered or rng.random() < 0.15:
            continue
        ms, ty = sites[s]
        if ms < 0 and ty and rng.random() < 0.45:
            vals = split_of(ty, rng, k)
            extra = None
            rsites = [q for q in names if sites[q][1] is None and sites[q][0] > 0]
            if rsites and rng.random() < 0.3:
                extra = rng.choice(rsites)
            for t in vals:
                st = [ray(+1, s, t)]
                if extra:
                    st.append(ray(-1, extra, rng.choice([L, Rr, Var('e%dR' % k)])))
                T.append(st)
                k += 1
        else:
            T.append([ray(-ms, s, val(ty, rng, k))])
            k += 1
    # occasional double link: a star holding a producer at an input and a consumer at an output
    if rng.random() < 0.15:
        ins = [s for s in names if sites[s][0] > 0]
        outs = [s for s in names if sites[s][0] < 0]
        if ins and outs:
            si, so = rng.choice(ins), rng.choice(outs)
            T.append([ray(-1, si, val(sites[si][1], rng, k)), ray(+1, so, val(sites[so][1], rng, k + 1))])
    if rng.random() < 0.1:
        T.append([])
    return T


def has_test_split(T, TY):
    cnt = {}
    for st in T:
        for d in {r[2] for r in st if r[0] == 'ray' and r[1] > 0 and r[2] in TY}:
            cnt[d] = cnt.get(d, 0) + 1
    return any(c >= 2 for c in cnt.values())


def campaign(name, Phi, Phi2, sites, n, seed, VB=9):
    rng = random.Random(seed)
    TY = {s: t for s, (_, t) in sites.items() if t}
    sep = []
    stats = dict(passed=0, tsplit=0, tsplit_pass=0, ov=0)
    t0 = time.time()
    for _ in range(n):
        T = struct_test(sites, rng)
        r1, i1 = verdict(Phi, T, TY, VB, detail=True)
        r2, i2 = verdict(Phi2, T, TY, VB, detail=True)
        stats['passed'] += r1
        ts = has_test_split(T, TY)
        stats['tsplit'] += ts
        stats['tsplit_pass'] += ts and r1
        stats['ov'] += bool(i1.get('overflow') or i2.get('overflow'))
        if r1 != r2:
            sep.append((T, r1, i1, r2, i2))
    print('%-40s %5d tests: %4d pass; %4d with a test split (%d pass); %3d overflow; %d separate (%.0fs)'
          % (name, n, stats['passed'], stats['tsplit'], stats['tsplit_pass'], stats['ov'], len(sep),
             time.time() - t0))
    for T, r1, i1, r2, i2 in sep[:3]:
        print('    SEPARATING', cstr(T), r1, i1, r2, i2)


x = Var('x', 'B')
xr = Var('xr')
n_ = Var('n', 'N')
m_ = Var('m', 'N')
SB = {'i': (+1, 'B'), 'o': (-1, 'B')}
idB = [[ray(+1, 'i', x), ray(-1, 'o', x)]]
campaign('id_B vs eta_B', idB, refine(idB[0], 'x', [a_, b_]), SB, 3000, 21)
SM = {'i': (+1, 'B'), 'o': (-1, 'B'), 'qi': (+1, None), 'qo': (-1, None)}
idBY = [[ray(+1, 'i', x), ray(-1, 'o', x)], [ray(+1, 'qi', xr), ray(-1, 'qo', xr)]]
campaign('id_B par id_Y vs eta_B par id_Y', idBY, refine(idBY[0], 'x', [a_, b_]) + [idBY[1]], SM, 3000, 22)
mix1 = [[ray(+1, 'i', x), ray(-1, 'o', x), ray(-1, 'qo', L)], [ray(+1, 'qi', xr)]]
campaign('mixed, R00 output l on the B input', mix1, refine(mix1[0], 'x', [a_, b_]) + [mix1[1]], SM, 3000, 23)
mix2 = [[ray(+1, 'i', x), ray(-1, 'o', x), ray(-1, 'qo', Var('f'))], [ray(+1, 'qi', xr)]]
campaign('mixed, fresh R00 output on the B input', mix2, refine(mix2[0], 'x', [a_, b_]) + [mix2[1]], SM, 3000, 24)
mix3 = [[ray(+1, 'qi', xr), ray(-1, 'o', a_), ray(-1, 'qo', xr)], [ray(+1, 'i', x)]]
campaign('mixed, eps_B refined beside a Y block', mix3, [mix3[0]] + refine(mix3[1], 'x', [a_, b_]), SM, 3000, 25)
SBB = {'i': (+1, 'B'), 'a': (-1, 'B'), 'b': (-1, 'B')}
dB = [[ray(+1, 'i', x), ray(-1, 'a', x), ray(-1, 'b', x)]]
campaign('delta_B vs its split', dB, refine(dB[0], 'x', [a_, b_]), SBB, 3000, 26)
SN = {'p': (+1, 'N'), 'o': (-1, 'N')}
idN = [[ray(+1, 'p', n_), ray(-1, 'o', n_)]]
campaign('id_N vs depth-3 refinement', idN, refine(idN[0], 'n', [ZERO, num(1), num(2), num(3, m_)]), SN, 3000, 27)
pred = [[ray(+1, 'p', ZERO), ray(-1, 'o', ZERO)], [ray(+1, 'p', suc(n_)), ray(-1, 'o', n_)]]
campaign('pred vs pred refined, depth 2', pred, [pred[0]] + refine(pred[1], 'n', [ZERO, num(1), num(2, m_)]),
         SN, 3000, 28)
SNB = {'p': (+1, 'N'), 'o': (-1, 'B'), 'o2': (-1, 'N')}
iz = [[ray(+1, 'p', ZERO), ray(-1, 'o', a_), ray(-1, 'o2', ZERO)],
      [ray(+1, 'p', suc(n_)), ray(-1, 'o', b_), ray(-1, 'o2', n_)]]
campaign('(iz, pred) N -> B par N, refined', iz, [iz[0]] + refine(iz[1], 'n', [ZERO, suc(m_)]), SNB, 3000, 29)
S2 = {'i1': (+1, 'B'), 'o1': (-1, 'B'), 'i2': (+1, 'E'), 'o2': (-1, 'B')}
e_ = Var('e', 'E')
pp = [[ray(+1, 'i1', x), ray(-1, 'o1', x)], [ray(+1, 'i2', hat('x')), ray(-1, 'o2', a_)],
      [ray(+1, 'i2', hat('y')), ray(-1, 'o2', a_)], [ray(+1, 'i2', hat('z')), ray(-1, 'o2', b_)]]
campaign('id_B par p vs eta_B par p', pp, refine(pp[0], 'x', [a_, b_]) + pp[1:], S2, 3000, 30)
