"""Question C, Theorems C1 (counts, two probes) and C1' (entries, one probe), bounded test.

Ground modules Psi over {+-a, +-c, n} (2-3 stars of 1-3 rays); c is public.  Keep the
modules whose execution looks finite and has a live c-link (a correct saturated class
linking +c to -c).  Sealing recolours every c-ray to a fresh colour k (partner-closed).
  C1 : T = [+c] + [-c]           |Ex(Psi + T)| > |Ex(Psi^R + T)|  and  > |Ex(E_L + T)|
  C1': T = [-c, m] and [+c, m]   the sets of entries differ, for Psi^R and for E_L
where E_L = Ex(Psi^R) + stubs for Psi's c-templates (an interface that executes the
c-links and keeps eligibility).  Bound: 6 vertices; finiteness by the heuristic filter.
"""
import os
import random
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from stellar import *  # noqa
from check_C import recolour, live_c_link, STUB  # noqa

NMAX = 6


def main(trials, seed):
    rng = random.Random(seed)

    def rr():
        if rng.random() < 0.12:
            return neutral(Fn('n'))
        return ray(rng.choice([+1, -1]), rng.choice(['a', 'c']))
    m = neutral(Fn('m'))
    probes = {'C1': [(ray(+1, 'c'),), (ray(-1, 'c'),)],
              "C1'-": [(ray(-1, 'c'), m)], "C1'+": [(ray(+1, 'c'), m)]}
    tally = {k: [0, 0, 0] for k in probes}
    for _ in range(trials):
        psi = [tuple(rr() for _ in range(rng.randint(1, 3))) for _ in range(rng.randint(2, 3))]
        ex = Execution(psi, NMAX)
        if not (ex.probably_finite() and live_c_link(ex)):
            continue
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
    print('seed=%d trials=%d: [modules with a live c-link, separated from Psi^R, from E_L]' % (seed, trials))
    for k, v in tally.items():
        print('  %-5s %s' % (k, v))


if __name__ == '__main__':
    main(800, 41)
