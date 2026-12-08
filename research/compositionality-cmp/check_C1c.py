"""check_C1b.py with every execution capped at 20,000 perfect matchings per multiset of
stars.  check_C1.py (seed 41) hit its 30-minute timeout before printing, and check_C1b.py
(seed 42) stalled on one module after 200 trials; a capped execution counts as truncated,
so the instance is discarded by the finiteness filter, independently of the outcome.
Same generator (seed 42), probes and encodings as check_C1b.py.  Budget: 600 seconds.
Bound: 6 vertices.
"""
import os
import random
import sys
import time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from stellar import *  # noqa
from check_C import recolour, live_c_link, STUB  # noqa

NMAX = 6
BUDGET = 600
CAP = 20_000


def X(stars, **kw):
    return Execution(stars, NMAX, max_matchings=CAP, **kw)


def main(trials, seed):
    rng = random.Random(seed)
    t0 = time.time()

    def rr():
        if rng.random() < 0.12:
            return neutral(Fn('n'))
        return ray(rng.choice([+1, -1]), rng.choice(['a', 'c']))
    m = neutral(Fn('m'))
    probes = {'C1': [(ray(+1, 'c'),), (ray(-1, 'c'),)],
              "C1'-": [(ray(-1, 'c'), m)], "C1'+": [(ray(+1, 'c'), m)]}
    tally = {k: [0, 0, 0] for k in probes}
    done = 0
    for i in range(trials):
        if time.time() - t0 > BUDGET:
            break
        done = i + 1
        psi = [tuple(rr() for _ in range(rng.randint(1, 3))) for _ in range(rng.randint(2, 3))]
        ex = X(psi)
        if ex.probably_finite() and live_c_link(ex):
            sealed = recolour(psi, 'c', 'k')
            el = X(sealed).as_constellation() + \
                [STUB(r) for r in [ray(+1, 'c'), ray(-1, 'c')]]
            for name, T in probes.items():
                U = X(T + psi)
                Sd = X(T + sealed)
                E = X(T + el, max_ports=16)
                if not (U.probably_finite() and Sd.probably_finite() and E.probably_finite()):
                    continue
                tally[name][0] += 1
                if name == 'C1':
                    tally[name][1] += len(U.classes) > len(Sd.classes)
                    tally[name][2] += len(U.classes) > len(E.classes)
                else:
                    tally[name][1] += set(U.entries()) != set(Sd.entries())
                    tally[name][2] += set(U.entries()) != set(E.entries())
        if (i + 1) % 50 == 0:
            print('after %d trials (%.0f s): %s' % (i + 1, time.time() - t0, tally), flush=True)
    print('seed=%d trials drawn=%d: [modules with a live c-link, separated from Psi^R, from E_L]'
          % (seed, done))
    for k, v in tally.items():
        print('  %-5s %s' % (k, v), flush=True)


if __name__ == '__main__':
    main(800, 42)
