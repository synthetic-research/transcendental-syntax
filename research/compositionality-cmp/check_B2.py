"""Question B, private/public split: a denser random test than check_B.py.

Modules: 2-3 stars over private a and public c (ground: 1-4 rays over {+-a, +-c, n};
unary: 1-3 rays over {+-a(t), +-c(t)}, t in {0, 1, X, Y}).  Contexts: 1-2 stars of 1-2
rays over {+-c(t), m}.  Encodings as in check_B.py (plain, stubbed, labelled, gadget).
Predictions: ground -> stubbed agrees whenever the private execution is finite (B1);
unary -> labelled and gadget agree (B2, K4); plain and stubbed may fail.
Bound 6 vertices; instances that look infinite are discarded.
"""
import os
import random
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from stellar import *  # noqa
import check_B  # noqa
from check_B import ex_private, plain, stubbed, labelled, gadget  # noqa

NMAX = 6
check_B.PRIV.clear()
check_B.PRIV.update({'a'})


def module(rng, mode):
    def rr():
        if rng.random() < 0.08:
            return neutral(Fn('n'))
        pol = rng.choice([+1, -1])
        col = rng.choice(['a', 'a', 'c'])
        if mode == 'ground':
            return ray(pol, col)
        return ray(pol, col, rng.choice([ZERO, ONE, V('X'), V('Y'), V('X')]))
    k = 4 if mode == 'ground' else 3
    return [tuple(rr() for _ in range(rng.randint(1, k))) for _ in range(rng.randint(2, 3))]


def context(rng, mode):
    def rr():
        if rng.random() < 0.2:
            return neutral(Fn('m'))
        pol = rng.choice([+1, -1])
        if mode == 'ground':
            return ray(pol, 'c')
        return ray(pol, 'c', rng.choice([ZERO, ONE, V('Z')]))
    return [tuple(rr() for _ in range(rng.randint(1, 2))) for _ in range(rng.randint(1, 2))]


def run(mode, modules, contexts, seed, variants):
    rng = random.Random(seed)
    stats = {v: [0, 0] for v in variants}
    kept = mods = 0
    for _ in range(modules):
        psi = module(rng, mode)
        exb = ex_private(psi)
        if not exb.probably_finite():
            continue
        mods += 1
        ks = {v: getattr(check_B, v)(psi, exb) for v in variants}
        for _ in range(contexts):
            T = context(rng, mode)
            U = Execution(T + psi, NMAX)
            if not U.probably_finite():
                continue
            res = {}
            for v in variants:
                E = Execution(T + ks[v], NMAX, max_ports=16)
                if not E.probably_finite():
                    break
                res[v] = (E.entries() == U.entries())
            if len(res) < len(variants):
                continue
            kept += 1
            for v in variants:
                stats[v][0] += 1
                stats[v][1] += res[v]
    print('mode=%s seed=%d modules kept=%d (module, context) pairs=%d' % (mode, seed, mods, kept))
    for v in variants:
        print('  %-9s agrees counting classes in %d of %d' % (v, stats[v][1], stats[v][0]))


if __name__ == '__main__':
    run('ground', 150, 8, 51, ['plain', 'stubbed'])
    run('unary', 150, 8, 52, ['plain', 'stubbed', 'labelled', 'gadget'])
