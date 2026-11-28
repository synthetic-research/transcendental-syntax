"""VTb c10a: find and print the R00-fragment pair on which my cover counter and my R00 pole differ."""
import os
import random
import sys
sys.dont_write_bytecode = True
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import vtb as V  # noqa: E402
import bridge as Bg  # noqa: E402
from vtb import ray, pair, inl, STAR  # noqa: E402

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


for _ in range(1500):
    M = [r00star(['i', 'o', 'k'], [+1, -1]) for _ in range(rng.randint(1, 3))]
    T = [r00star(['i', 'o'], [+1, -1]) for _ in range(rng.randint(1, 3))]
    a, ai = V.verdict(M, T, {}, method='cover', K=3, detail=True)
    b, bi = V.verdict(M, T, {}, method='brute', VB=8, partner='r00', counting='exact', detail=True)
    if a != b:
        print('M =', V.cstr(M))
        print('T =', V.cstr(T))
        print('cover:', a, ai)
        print('brute exact r00:', b, bi)
        for VB in (10, 12, 14):
            print('brute exact r00 VB=%d:' % VB, V.verdict(M, T, {}, method='brute', VB=VB, partner='r00',
                                                        counting='exact', detail=True))
        for K in (4, 5):
            print('cover K=%d:' % K, V.verdict(M, T, {}, method='cover', K=K, detail=True))
        print('brute shadow VB=10:', V.verdict(M, T, {}, method='brute', VB=10, detail=True))
        print('gvh P_sh:', Bg.gvh_verdict(M, T, {}, VB=10))
