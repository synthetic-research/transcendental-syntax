"""Question C: executing a contested link, against class counts.

C1 (two-sided probes).  Ground modules with private a and public c, e (nullary).
For Psi with a live c-link (a correct saturated class of Psi links +c to -c) and
finitely many classes, compare, for the probe context T = [+c] + [-c],
  F(Psi) = |Ex(Psi + T)|,  F(seal) = |Ex(Psi[c := k private] + T)|,
  F(E_L) = |Ex(Ex_{a,c}(Psi) + stubs + T)|   (the c-links executed, eligibility kept).
The note's Theorem C1 predicts F(Psi) >= F(other) + 1 for both.

C2 (one-sided contexts).  Psi = [+c] + [-c] against contexts whose public rays are
all negative: sealing c preserves every class count (and not the entries).  With two
sources of +c it does not.
Bounds: 6 vertices; finiteness by the heuristic filter of stellar.py.
"""
import os
import random
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from stellar import *  # noqa

NMAX = 6
STUB = lambda r: (r, ray(+1, 'z'), ray(+1, 'z'), ray(-1, 'z'))  # noqa


def recolour(c, frm, to):
    def rr(r):
        v = r[0]
        if v[0] == 'c' and v[2] == frm:
            v = ('c', v[1], to, v[3])
        return (v, v)
    return [tuple(rr(r) for r in s) for s in c]


def live_c_link(ex):
    for cl in ex.classes:
        for (p, q) in cl['matching']:
            if ex.stars[cl['labels'][p[0]]][p[1]][0][2] == 'c':
                return True
    return False


def c1(trials, seed):
    rng = random.Random(seed)

    def rr():
        u = rng.random()
        if u < 0.1:
            return neutral(Fn('n'))
        return ray(rng.choice([+1, -1]), rng.choice(['a', 'a', 'c', 'c', 'e']))
    tally = {'live': [0, 0, 0], 'not live': [0, 0, 0]}
    for _ in range(trials):
        psi = [tuple(rr() for _ in range(rng.randint(1, 3))) for _ in range(rng.randint(1, 3))]
        ex = Execution(psi, NMAX)
        if not ex.probably_finite():
            continue
        T = [(ray(+1, 'c'),), (ray(-1, 'c'),)]
        U = Execution(T + psi, NMAX)
        seal = Execution(T + recolour(psi, 'c', 'k'), NMAX)
        exl = Execution(psi, NMAX, sel={'a', 'c'})
        if not (U.probably_finite() and seal.probably_finite() and exl.probably_finite()):
            continue
        pub = []
        for s in psi:
            for r in s:
                if r[0][0] == 'c' and r[0][2] in ('c', 'e') and r not in pub:
                    pub.append(r)
        EL = Execution(T + exl.as_constellation() + [STUB(r) for r in pub], NMAX)
        if not EL.probably_finite():
            continue
        key = 'live' if live_c_link(ex) else 'not live'
        f, fs, fl = len(U.classes), len(seal.classes), len(EL.classes)
        tally[key][0] += 1
        tally[key][1] += (f >= fs + 1)
        tally[key][2] += (f >= fl + 1)
    print('C1 seed=%d: [instances, F(Psi) > F(seal), F(Psi) > F(E_L)]' % seed)
    for k, v in tally.items():
        print('  %-9s %s' % (k, v))


def c2(trials, seed, psi, name):
    rng = random.Random(seed)

    def rr():
        return rng.choice([ray(-1, 'c'), ray(-1, 'c'), ray(-1, 'e'), ray(+1, 'x'),
                           ray(-1, 'x'), neutral(Fn('m'))])
    sealed = recolour(psi, 'c', 'k')
    same_count = same_entries = kept = 0
    example = None
    for _ in range(trials):
        T = [tuple(rr() for _ in range(rng.randint(1, 3))) for _ in range(rng.randint(1, 2))]
        U = Execution(T + psi, NMAX)
        Sd = Execution(T + sealed, NMAX)
        if not (U.probably_finite() and Sd.probably_finite()):
            continue
        kept += 1
        a, b = U.entries(), Sd.entries()
        same_count += (sum(a.values()) == sum(b.values()))
        same_entries += (a == b)
        if example is None and sum(a.values()) != sum(b.values()):
            example = (T, a, b)
    print('C2 %s, negative contexts, seed=%d: kept %d, equal class counts %d, equal entries %d'
          % (name, seed, kept, same_count, same_entries))
    if example:
        T, a, b = example
        print('   separating context:', ' + '.join(show_star([r[0] for r in s]) for s in T),
              ':', entries_str(a), 'vs', entries_str(b))


if __name__ == '__main__':
    c1(600, 21)
    c2(300, 22, [(ray(+1, 'c'),), (ray(-1, 'c'),)], '[+c] + [-c]')
    c2(300, 23, [(ray(+1, 'c'),), (ray(+1, 'c'),), (ray(-1, 'c'),)], '[+c] + [+c] + [-c]')
