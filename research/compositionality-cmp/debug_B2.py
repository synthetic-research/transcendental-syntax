"""Debug helper: print the (module, context) pairs where check_B2's stubbed encoding disagrees."""
import os
import random
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from stellar import *  # noqa
import check_B  # noqa
from check_B import ex_private, stubbed  # noqa
from check_B2 import module, context  # noqa

NMAX = 6


def show(c):
    return ' + '.join(show_star([r[0] for r in s]) for s in c)


def run(mode, modules, contexts, seed):
    rng = random.Random(seed)
    for _ in range(modules):
        psi = module(rng, mode)
        exb = ex_private(psi)
        if not exb.probably_finite():
            continue
        K = stubbed(psi, exb)
        for _ in range(contexts):
            T = context(rng, mode)
            U = Execution(T + psi, NMAX)
            if not U.probably_finite():
                continue
            E = Execution(T + K, NMAX, max_ports=16)
            if not E.probably_finite():
                continue
            if E.entries() != U.entries():
                print('Psi =', show(psi), '| T =', show(T))
                print('   Ex_a(Psi) classes:', [(c['labels'], c['size']) for c in exb.classes])
                print('   union  :', entries_str(U.entries()))
                print('   stubbed:', entries_str(E.entries()))
                big = Execution(psi, 9, sel={'a'}, max_ports=18)
                print('   Ex_a(Psi) sizes up to 9:', sorted(c['size'] for c in big.classes))


run('ground', 150, 8, 51)
