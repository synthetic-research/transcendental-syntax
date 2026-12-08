"""Questions A and B: bounded random test of the staged identity for four encodings.

Random bracketings (Psi first, Psi' the rest), ground over {+-a, +-c, n} or unary over
{+-a(t), +-c(t)} with t in {0, 1, X, Y}.  For each instance we compute the union
Ex(Psi' + Psi) and the staged execution Ex(Psi' + E(Psi)) for the encodings
  plain (ES2022), stubs, labelled (+ stubs), EF (closed residuals; see check_B_EF.py)
and record (Sep), (L1), (L2).  The note's statements predict agreement counting classes:
  plain    when Sep, L1, L2 hold          (Theorem A2, finite case)
  stubs    when Sep and L1 hold
  labelled when Sep holds                 (Theorem B2')
  EF       when Sep holds, for the closed observable
Instances where some execution looks infinite (a class in the top two sizes of the
bound, or a truncated enumeration) are discarded.  Bound: 6 vertices.
"""
import os
import random
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from stellar import *  # noqa
from check_A_examples import conditions  # noqa
from check_B_EF import enc, templates  # noqa

NMAX = 6
ENCS = ('plain', 'stubs', 'labelled', 'EF')


def rnd_ray(rng, mode):
    if rng.random() < 0.12:
        return neutral(Fn(rng.choice(['n', 'm'])))
    pol = rng.choice([+1, -1])
    col = rng.choice(['a', 'c'])
    if mode == 'ground':
        return ray(pol, col)
    return ray(pol, col, rng.choice([ZERO, ONE, V('X'), V('Y'), V('X')]))


def rnd_const(rng, mode, nstars, kmax):
    return [tuple(rnd_ray(rng, mode) for _ in range(rng.randint(1, kmax)))
            for _ in range(rng.randint(*nstars))]


def predicted(e, c):
    if e == 'plain':
        return c['Sep'] and c['L1'] and c['L2']
    if e == 'stubs':
        return c['Sep'] and c['L1']
    return c['Sep']


def run(mode, trials, seed):
    rng = random.Random(seed)
    tally = {e: [0, 0, 0, 0] for e in ENCS}   # predicted, agree when predicted, not predicted, agree
    kept = 0
    bad = []
    for _ in range(trials):
        psi = rnd_const(rng, mode, (2, 3), 3 if mode == 'ground' else 2)
        psi2 = rnd_const(rng, mode, (1, 2), 2)
        ex = Execution(psi, NMAX)
        if not ex.probably_finite():
            continue
        U = Execution(psi2 + psi, NMAX)
        UC = Execution(psi2 + psi, NMAX, closed=True)
        if not (U.probably_finite() and UC.probably_finite()):
            continue
        res = {}
        ok = True
        for e in ENCS:
            S_ = Execution(psi2 + enc(e, psi), NMAX, closed=(e == 'EF'), max_ports=16)
            if not S_.probably_finite():
                ok = False
                break
            ref = UC if e == 'EF' else U
            res[e] = (S_.entries() == ref.entries())
        if not ok:
            continue
        kept += 1
        c = conditions(psi, psi2, ex)
        for e in ENCS:
            if predicted(e, c):
                tally[e][0] += 1
                tally[e][1] += res[e]
                if not res[e]:
                    bad.append((e, psi, psi2))
            else:
                tally[e][2] += 1
                tally[e][3] += res[e]
    print('mode=%s seed=%d trials=%d kept=%d' % (mode, seed, trials, kept))
    print('  encoding : [predicted, agree | not predicted, agree anyway]')
    for e in ENCS:
        print('  %-9s: %s' % (e, tally[e]))
    print('  prediction failures:', len(bad))
    for e, psi, psi2 in bad[:4]:
        print('   ', e, ' + '.join(show_star([r[0] for r in s]) for s in psi), ' | ',
              ' + '.join(show_star([r[0] for r in s]) for s in psi2))


if __name__ == '__main__':
    run('ground', 1200, 31)
    run('unary', 1200, 32)
