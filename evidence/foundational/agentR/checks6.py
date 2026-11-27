"""Check 12: R11 petiole-at-a-leaf colour tests G_l0; multi-star designs passing all of them."""
import sys, os, itertools
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from regimes import *
l, r, v = C('l'), C('r'), V('v')
pol = [True, False, True, False, True, False]
VARS = [V('x'), V('y'), V('z')]
def G_l0(n, l0):
    G = [([(True, l0, v)], True)]
    for k in range(n):
        if k != l0:
            G.append(([(True, k, l if pol[k] else r)], False))
    return G
def designs(n, nstars):
    # each leaf assigned to a star (or absent) with a variable payload
    for assign in itertools.product(range(-1, nstars), repeat=n):
        if any(all(s != j for s in assign) for j in range(nstars)):
            continue
        for pays in itertools.product(range(len(VARS)), repeat=n):
            stars = [[] for _ in range(nstars)]
            for k, s in enumerate(assign):
                if s >= 0:
                    stars[s].append((True, k, VARS[pays[k]]))
            yield [(st, False) for st in stars]
for n in (4, 5, 6):
    for ns in (2, 3):
        if ns > n // 2 + 1:
            continue
        tot = ok = bad = 0
        exbad = None
        for D in designs(n, ns):
            tot += 1
            if all(anchored(D, G_l0(n, l0), True) for l0 in range(n)):
                ok += 1
                good = True
                held = sorted(k for st, _ in D for (_, k, _) in st)
                if held != list(range(n)):
                    good = False
                for st, _ in D:
                    if len(st) != 2:
                        good = False
                    else:
                        (_, k1, t1), (_, k2, t2) = st
                        if pol[k1] == pol[k2] or t1 != t2:
                            good = False
                if not good:
                    bad += 1
                    exbad = exbad or show(D)
        print('12. n=%d stars=%d designs=%d pass-all=%d not-binary-dual=%d %s' % (n, ns, tot, ok, bad, exbad or ''))
