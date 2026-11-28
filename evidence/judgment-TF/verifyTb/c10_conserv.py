"""VTb c10: conservativity (TFb section 1.8) on my executor, and against copies of gvh/tfsorts.
(a) R00 fragment: no case-typed site. P_sh (my cover counter, TY = {}) against R00's pole (my brute
    enumerator: ES2022 duality, AtMostOnePartner, exact counting), and against gvh's r00().
    Payloads: R00 constants, unsorted variables, and the new constructors used as R00 symbols.
(b) B4's case types (supplied B, E, U with constants a^, b^, x^, ...): id_B vs eta_B on my executor;
    my executor vs gvh vs tfsorts on random B/E pairs.
(c) B ~= 2, E ~= 1+2, U ~= 1: j o i vs id, i o j vs id (random tests; functions).
(d) Mixed placement: id_2 x id_Y vs eta_2 x id_Y, with Y an R00 leaf."""
import os
import random
import sys
sys.dont_write_bytecode = True
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import vtb as V  # noqa: E402
import varrows as R  # noqa: E402
import bridge as Bg  # noqa: E402
from vtb import ray, pair, inl, inr, STAR, ONE, TWO, SUM, PRD, A_, B_  # noqa: E402

THREE = SUM(ONE, TWO)
Bt = V.ENUM('B', ('a^', 'b^'))
Et = V.ENUM('E', ('x^', 'y^', 'z^'))
Ut = V.ENUM('U', ('u^',))
rng = random.Random(10)


def r00term(depth=2):
    r = rng.random()
    if depth == 0 or r < 0.35:
        return rng.choice([V.F('l'), V.F('r'), V.V(rng.choice(['X', 'Y', 'Z']))])
    if r < 0.55:
        return V.F('.', r00term(depth - 1), r00term(depth - 1))
    if r < 0.7:
        return rng.choice([inl(r00term(depth - 1)), pair(r00term(depth - 1), r00term(depth - 1)), STAR])
    return V.F('h', r00term(depth - 1))


def r00star(sites, signs):
    return [ray(rng.choice(signs), rng.choice(sites), r00term()) for _ in range(rng.randint(0, 3))]


print('== (a) the R00 fragment ==')
agree = [0, 0, 0, 0]
for _ in range(1500):
    M = [r00star(['i', 'o', 'k'], [+1, -1]) for _ in range(rng.randint(1, 3))]
    T = [r00star(['i', 'o'], [+1, -1]) for _ in range(rng.randint(1, 3))]
    a = V.verdict(M, T, {}, method='cover', K=3)
    b, bi = V.verdict(M, T, {}, method='brute', VB=8, partner='r00', counting='exact', detail=True)
    g = Bg.gvh.r00(Bg.cs(M, Bg.ty_gvh), Bg.cs(T, Bg.ty_gvh), VB=8)
    agree[0] += 1
    agree[1] += a == b
    agree[2] += b == g
    agree[3] += a
print('  1500 random R00 pairs (%d passing): P_sh = R00 pole (mine) %d; R00 pole mine = gvh.r00 %d'
      % (agree[3], agree[1], agree[2]))

print('== (b) B4\'s case types ==')
a, b = V.F('a^'), V.F('b^')
x = R.fv(Bt, 'x')
idB = [[ray(+1, 'p', x), ray(-1, 'q', x)]]
etaB = [[ray(+1, 'p', a), ray(-1, 'q', a)], [ray(+1, 'p', b), ray(-1, 'q', b)]]
dec = sep = 0
agr = [0, 0, 0]
for _ in range(800):
    T = R.rand_test({'p': (+1, Bt), 'q': (-1, Bt)}, rng)
    r1, i1 = V.verdict(idB, T, {'p': Bt, 'q': Bt}, method='cover', K=2, detail=True)
    r2, i2 = V.verdict(etaB, T, {'p': Bt, 'q': Bt}, method='cover', K=2, detail=True)
    g1, _ = Bg.gvh_verdict(idB, T, {'p': Bt, 'q': Bt}, VB=8)
    t1, _ = Bg.tfa_verdict(idB, T, {'p': Bt, 'q': Bt}, VB=8)
    agr[0] += 1
    agr[1] += r1 == g1
    agr[2] += r1 == t1
    if i1.get('exact') is False or i2.get('exact') is False:
        continue
    dec += 1
    sep += r1 != r2
print('  id_B vs eta_B: %d decided, %d separate; id_B verdicts mine = gvh %d of %d, mine = tfsorts %d'
      % (dec, sep, agr[1], agr[0], agr[2]))

print('== (c) B ~= 2, E ~= 1+2, U ~= 1 ==')


def iso(Lt, G):
    i = (Lt, G, [[ray(+1, 'p', c), ray(-1, 'q', g)] for c, g in zip(V.values(Lt), V.values(G))])
    j = (G, Lt, [[ray(+1, 'p', g), ray(-1, 'q', c)] for c, g in zip(V.values(Lt), V.values(G))])
    return i, j


for Lt, G in ((Bt, TWO), (Et, THREE), (Ut, ONE)):
    i, j = iso(Lt, G)
    ji = R.compose(j, i)[0]
    ij = R.compose(i, j)[0]
    res = []
    for comp, Tt in ((ji, Lt), (ij, G)):
        idt = R.ident(Tt)[2]
        d = s = 0
        for _ in range(300):
            T = R.rand_test({'p': (+1, Tt), 'q': (-1, Tt)}, rng)
            r1, i1 = V.verdict(comp[2], T, {'p': Tt, 'q': Tt}, method='cover', K=2, detail=True)
            r2, i2 = V.verdict(idt, T, {'p': Tt, 'q': Tt}, method='cover', K=2, detail=True)
            if i1.get('exact') is False or i2.get('exact') is False:
                continue
            d += 1
            s += r1 != r2
        res.append('%s vs id_%s: function = id %s, %d decided, %d separate'
                   % ('j o i' if Tt == Lt else 'i o j', V.tyname(Tt), all(R.fn(comp)[c] == c for c in V.values(Tt)), d, s))
    print('  %s ~= %s: %s' % (V.tyname(Lt), V.tyname(G), '; '.join(res)))

print('== (d) mixed placement: id_2 x id_Y vs eta_2 x id_Y ==')
xY = V.V('XY')
x2 = R.fv(TWO, 'x')
idmix = [[ray(+1, 'p', x2), ray(-1, 'q', x2)], [ray(+1, 'py', xY), ray(-1, 'qy', xY)]]
etamix = [[ray(+1, 'p', c), ray(-1, 'q', c)] for c in V.values(TWO)] + [[ray(+1, 'py', xY), ray(-1, 'qy', xY)]]
d = s = 0
for _ in range(800):
    T = R.rand_test({'p': (+1, TWO), 'q': (-1, TWO)}, rng)
    if rng.random() < 0.7:
        hub = rng.choice(T) if T else []
        T = [list(st) for st in T]
        extra = [ray(-1, 'py', r00term(1))] if rng.random() < 0.6 else []
        extra += [ray(+1, 'qy', r00term(1))] if rng.random() < 0.6 else []
        if T and rng.random() < 0.5:
            T[rng.randrange(len(T))] += extra
        else:
            T.append(extra)
    TY = {'p': TWO, 'q': TWO}
    r1, i1 = V.verdict(idmix, T, TY, method='cover', K=2, detail=True)
    r2, i2 = V.verdict(etamix, T, TY, method='cover', K=2, detail=True)
    if i1.get('exact') is False or i2.get('exact') is False:
        continue
    d += 1
    s += r1 != r2
print('  %d decided, %d separate' % (d, s))
