"""check_C1.py with a time budget and running tallies (seed 42), because check_C1.py
(seed 41, 800 trials) prints nothing until it ends.  Same generator, probes and
encodings as check_C1.py; the tallies are printed every 50 trials and at the end.
Budget: stop drawing new modules after 600 seconds.  Bound: 6 vertices.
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
        ex = Execution(psi, NMAX)
        if ex.probably_finite() and live_c_link(ex):
            sealed = recolour(psi, 'c', 'k')
            el = Execution(sealed, NMAX).as_constellation() + \
                [STUB(r) for r in [ray(+1, 'c'), ray(-1, 'c')]]
            for name, T in probes.items():
                U = Execution(T + psi, NMAX)
                Sd = Execution(T + sealed, NMAX)
                E = Execution(T + el, NMAX, max_ports=16)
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
