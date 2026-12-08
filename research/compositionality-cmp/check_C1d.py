"""check_C1c.py with a 20-second limit per module (signal.alarm): a module whose
executions take longer is skipped and counted, independently of the outcome.
check_C1c.py, like check_C1b.py, stalls on one module after 200 trials (seed 42).
Same generator (seed 42), probes, encodings and matching cap (20,000) as check_C1c.py.
Budget: 600 seconds.  Bound: 6 vertices.
"""
import os
import random
import signal
import sys
import time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from stellar import *  # noqa
from check_C import recolour, live_c_link, STUB  # noqa

NMAX = 6
BUDGET = 600
CAP = 20_000
PER_MODULE = 20


class Slow(Exception):
    pass


def _alarm(signum, frame):
    raise Slow()


def X(stars, **kw):
    return Execution(stars, NMAX, max_matchings=CAP, **kw)


def module_result(psi, probes):
    out = {}
    ex = X(psi)
    if not (ex.probably_finite() and live_c_link(ex)):
        return None
    sealed = recolour(psi, 'c', 'k')
    el = X(sealed).as_constellation() + [STUB(r) for r in [ray(+1, 'c'), ray(-1, 'c')]]
    for name, T in probes.items():
        U = X(T + psi)
        Sd = X(T + sealed)
        E = X(T + el, max_ports=16)
        if not (U.probably_finite() and Sd.probably_finite() and E.probably_finite()):
            continue
        if name == 'C1':
            out[name] = (len(U.classes) > len(Sd.classes), len(U.classes) > len(E.classes))
        else:
            out[name] = (set(U.entries()) != set(Sd.entries()),
                         set(U.entries()) != set(E.entries()))
    return out


def main(trials, seed):
    signal.signal(signal.SIGALRM, _alarm)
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
    done = slow = 0
    for i in range(trials):
        if time.time() - t0 > BUDGET:
            break
        done = i + 1
        psi = [tuple(rr() for _ in range(rng.randint(1, 3))) for _ in range(rng.randint(2, 3))]
        signal.alarm(PER_MODULE)
        try:
            res = module_result(psi, probes)
        except Slow:
            slow += 1
            print('  skipped for time:', ' + '.join(show_star([r[0] for r in s]) for s in psi),
                  flush=True)
            res = None
        finally:
            signal.alarm(0)
        for name, (s1, s2) in (res or {}).items():
            tally[name][0] += 1
            tally[name][1] += s1
            tally[name][2] += s2
        if (i + 1) % 50 == 0:
            print('after %d trials (%.0f s): %s' % (i + 1, time.time() - t0, tally), flush=True)
    print('seed=%d trials drawn=%d, modules skipped for time=%d: '
          '[modules with a live c-link, separated from Psi^R, from E_L]' % (seed, done, slow))
    for k, v in tally.items():
        print('  %-5s %s' % (k, v), flush=True)


if __name__ == '__main__':
    main(800, 42)
