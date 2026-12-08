"""Question C, Proposition C0: sealing a public link loses eligibility, live or not.

Ground modules over {+-a, +-c, n} (2-3 stars of 1-3 rays) that contain both +c and -c,
so that a c-link exists in the dependency graph; c is public.  Sealing recolours every
c-ray to a fresh colour k.  For each single probe T = [-c] and T = [+c], C0 predicts
that the sets of entries of Ex(Psi + T) and Ex(Psi^R + T) differ, whether or not a
class of Psi uses a c-link.  Seed 43, 600 trials, 20 seconds per module, at most 20,000
matchings per multiset.  Bound: 6 vertices; finiteness by the heuristic filter.
"""
import os
import random
import signal
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from stellar import *  # noqa
from check_C import recolour, live_c_link  # noqa

NMAX = 6
CAP = 20_000


class Slow(Exception):
    pass


def _alarm(signum, frame):
    raise Slow()


def X(stars):
    return Execution(stars, NMAX, max_matchings=CAP)


def main(trials, seed):
    signal.signal(signal.SIGALRM, _alarm)
    rng = random.Random(seed)

    def rr():
        if rng.random() < 0.12:
            return neutral(Fn('n'))
        return ray(rng.choice([+1, -1]), rng.choice(['a', 'c']))
    tally = {'live': [0, 0], 'not live': [0, 0]}
    slow = 0
    for _ in range(trials):
        psi = [tuple(rr() for _ in range(rng.randint(1, 3))) for _ in range(rng.randint(2, 3))]
        rays = [r[0] for s in psi for r in s]
        if not (ray(+1, 'c')[0] in rays and ray(-1, 'c')[0] in rays):
            continue
        signal.alarm(20)
        try:
            ex = X(psi)
            if not ex.probably_finite():
                continue
            key = 'live' if live_c_link(ex) else 'not live'
            sealed = recolour(psi, 'c', 'k')
            for T in ([(ray(-1, 'c'),)], [(ray(+1, 'c'),)]):
                U, Sd = X(T + psi), X(T + sealed)
                if not (U.probably_finite() and Sd.probably_finite()):
                    continue
                tally[key][0] += 1
                tally[key][1] += set(U.entries()) != set(Sd.entries())
        except Slow:
            slow += 1
        finally:
            signal.alarm(0)
    print('seed=%d trials=%d, modules skipped for time=%d: [(module, probe) pairs, sets differ]'
          % (seed, trials, slow))
    for k, v in tally.items():
        print('  %-9s %s' % (k, v))


if __name__ == '__main__':
    main(600, 43)
