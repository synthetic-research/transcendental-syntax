# vj_sums.py -- J1.8(d): F + N = N in M_c; no N + N (bounded); coproducts in C_c^fin as
# par_{(i,j)} (Gamma_i + Delta_j).  Model: vjlib.
import itertools, os, random, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from vjlib import *
random.seed(3)

print('== (1) F + N = N: injections c_i |-> i and x |-> x + |F|; copairings exist and are unique (bounded)')
for nF in [1, 2, 3]:
    Fx = Fn(nF)
    i1 = ('fun', tuple(range(nF)))
    i2 = mk_pat(0, (), ('s', nF))
    bad = 0; n = 0
    for X in [U, B, N]:
        hs = maps1(N, X, K=3, V=3, D=3)
        for f in maps1(Fx, X, V=3):
            for g in maps1(N, X, K=2, V=3, D=2):
                n += 1
                # copairing by formula
                k = depth(g)
                head = tuple(ev(f, i) for i in range(nF)) + tuple(ev(g, i) for i in range(k))
                tail = g[3] if g[3][0] == 'c' else ('s', g[3][1] - nF)
                h = mk_pat(nF + k, head, tail)
                if comp1(h, i1) != f or comp1(h, i2) != g:
                    bad += 1
                # uniqueness within the bounded pool
                cnt = sum(1 for hh in hs if comp1(hh, i1) == f and comp1(hh, i2) == g)
                if cnt > 1:
                    bad += 1
    print('  |F| = %d: %d pairs (f, g) into U, B, N; copairing by formula exact and unique in the pool: failures %d' % (nF, n, bad))

print('== (2) no N + N: injective finitely patterned maps N -> N have cofinite images, which meet')
inj = [f for f in maps1(N, N, K=3, V=5, D=3) if f[3][0] == 's' and len(set(ev(f, q) for q in range(40))) == 40]
meet = all(set(ev(f, q) for q in range(60)) & set(ev(g, q) for q in range(60)) for f in inj for g in inj)
print('  %d injective maps (depth<=3, values<=5, shifts<=3); every pair of images meets within [0,60): %s' % (len(inj), meet))
print('  (a coproduct needs the copairing [const a, const b] to exist, so the images of the injections are disjoint)')

print('== (3) coproducts in C_c^fin: Gamma + Delta = par_{(i,j)} (Gamma_i + Delta_j), checked on hom-set sizes and injections')
def coprod(G, D):
    S = tuple(Fn(G[i][1] + D[j][1]) for i in range(len(G)) for j in range(len(D)))
    # injections G -> S: component (i,j) <- leaf i, c |-> c ; D -> S: component (i,j) <- leaf j, c |-> |G_i| + c
    inG = (tuple(i for i in range(len(G)) for j in range(len(D))),
           tuple(('fun', tuple(range(G[i][1]))) for i in range(len(G)) for j in range(len(D))))
    inD = (tuple(j for i in range(len(G)) for j in range(len(D))),
           tuple(('fun', tuple(G[i][1] + c for c in range(D[j][1]))) for i in range(len(G)) for j in range(len(D))))
    return S, inG, inD
objs = [(U,), (B,), (U, U), (U, B), (B, B)]
bad = 0; n = 0
for G in objs:
    for D in objs:
        S, inG, inD = coprod(G, D)
        for T in [(U,), (B,), (U, B)]:
            HS = homs(S, T)
            idx = {}
            for h in HS:
                idx.setdefault((comp(h, inG), comp(h, inD)), []).append(h)
            for f in homs(G, T):
                for g in homs(D, T):
                    n += 1
                    if len(idx.get((f, g), [])) != 1:
                        bad += 1
print('  %d pairs (f, g) over Gamma, Delta in %s and targets U, B, UparB: copairing unique: failures %d' % (n, ['x'.join(str(A[1]) for A in o) for o in objs], bad))
