"""Question A: bounded random test of Theorems A1/A2.

Random bracketings (Psi, Psi'), ground or with unary rays over {0, 1, X, Y}.
For each: compute Ex(Psi), Ex(Psi' + Psi), Ex(Psi' + Ex(Psi)) with at most NMAX
vertices, keep only instances where all three look finite (no class in the top two
sizes of the bound, nothing truncated), and tabulate the conditions against agreement.
Claim checked: (Sep) & (L1) & (L2) => equal counting classes (finite case, A2).
This is bounded evidence: the finiteness filter is a heuristic, not a proof.
"""
import os
import random
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from stellar import *  # noqa
from check_A_examples import conditions  # noqa

NMAX = 6


def rnd_ray(rng, mode):
    if rng.random() < 0.12:
        return neutral(Fn(rng.choice(['d', 'e'])))
    pol = rng.choice([+1, -1])
    if mode == 'ground':
        return ray(pol, rng.choice(['a', 'b', 'c']))
    col = rng.choice(['a', 'b', 'c'])
    arg = rng.choice([ZERO, ONE, V('X'), V('Y'), V('X')])
    return ray(pol, col, arg)


def rnd_star(rng, mode, kmax):
    return tuple(rnd_ray(rng, mode) for _ in range(rng.randint(1, kmax)))


def run(mode, trials, seed):
    rng = random.Random(seed)
    table = {}
    bad = []
    kept = 0
    for t in range(trials):
        psi = [rnd_star(rng, mode, 3 if mode == 'ground' else 2) for _ in range(rng.randint(1, 3))]
        psi2 = [rnd_star(rng, mode, 2) for _ in range(rng.randint(1, 2))]
        ex_psi = Execution(psi, NMAX)
        if not ex_psi.probably_finite():
            continue
        U = Execution(psi2 + psi, NMAX)
        if not U.probably_finite():
            continue
        St = Execution(psi2 + ex_psi.as_constellation(), NMAX)
        if not St.probably_finite():
            continue
        kept += 1
        c = conditions(psi, psi2, ex_psi)
        key = (c['Sep'], c['L1'], c['L2'])
        cnt = same_counts(U.entries(), St.entries())
        sts = same_sets(U.entries(), St.entries())
        row = table.setdefault(key, [0, 0, 0])
        row[0] += 1
        row[1] += cnt
        row[2] += sts
        if all(key) and not cnt:
            bad.append((psi, psi2))
    print('mode=%s trials=%d kept(finite by heuristic)=%d seed=%d' % (mode, trials, kept, seed))
    print('  (Sep, L1, L2) : instances, equal counting classes, equal sets of entries')
    for key in sorted(table, reverse=True):
        print('  %-22s: %s' % (key, table[key]))
    print('  counterexamples to A2 among kept instances:', len(bad))
    for psi, psi2 in bad[:3]:
        print('   ', psi, psi2)


if __name__ == '__main__':
    run('ground', 1500, 1)
    run('unary', 1500, 2)
