"""VET: cross-check of my executor vx.py against copies of vta.py (VTa) and gcx.py (GC, with ET's
gcx0 layer for the sort 0) on random typed unions, sort 0 included.  Bounds: VB = 9 on vx and vta;
unions of <= 5 stars of <= 3 rays; payloads from T_tau (Z2) at depth <= 2; pads with an R00 constant."""
import os
import random
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import vx  # noqa: E402
from vx import V, ONE, ZERO, TWO, THREE, S, P  # noqa: E402
import vxbridge as br  # noqa: E402

TYPES = [ONE, TWO, THREE, S(ONE, ZERO), S(TWO, ZERO), P(TWO, ONE), ZERO, P(ZERO, TWO)]


def rand_term(rng, s, names):
    ts = vx.terms(s, depth=2)
    if not ts:
        return None
    t = rng.choice(ts)
    # rename variables with a per-star pool so that sharing across rays happens sometimes
    m = {}

    def go(u):
        if u[0] == 'v':
            if u[1] not in m:
                m[u[1]] = rng.choice(names)
            return ('v', '%s_%s' % (m[u[1]], vx.sname(u[2])), u[2])
        return ('k', u[1], tuple(go(a) for a in u[2]))
    return go(t)


def rand_star(rng, TY, maxr=3):
    st = []
    for _ in range(rng.choice([0, 1, 1, 2, 2, 3][:maxr * 2])):
        if rng.random() < 0.08:
            st.append(('d', vx.LC))
            continue
        site = rng.choice(sorted(TY))
        t = rand_term(rng, TY[site], ['x', 'y'])
        if t is None:
            continue
        st.append(('s', rng.choice([1, -1]), site, t))
    return tuple(st)


def main():
    rng = random.Random(20261128)
    stats = {'unions': 0, 'vta_agree': 0, 'vta_differ': 0, 'gcx_cmp': 0, 'gcx_agree': 0,
             'gcx_differ': 0, 'gcx_unknown': 0, 'vx_overflow': 0}
    cats = {}
    ex_diff = []
    for n in range(3000):
        A = rng.choice(TYPES)
        B = rng.choice(TYPES)
        TY = {'p': A, 'q': B}
        M = [rand_star(rng, TY) for _ in range(rng.randint(0, 3))]
        T = [rand_star(rng, TY) for _ in range(rng.randint(0, 2))]
        v1 = vx.verdict(M, T, TY, VB=9)
        v2 = br.vta_verdict(M, T, TY, VB=9)
        stats['unions'] += 1
        cats[v1] = cats.get(v1, 0) + 1
        if v1 == 'overflow':
            stats['vx_overflow'] += 1
        if v1 == v2:
            stats['vta_agree'] += 1
        else:
            stats['vta_differ'] += 1
            if len(ex_diff) < 8:
                ex_diff.append((vx.cstr(M), vx.cstr(T), TY, v1, v2))
        # gcx: pads exempt, typed check on its side; compare pass bit when both decided and typed
        if v1 in ('pass', 'fail', 'inf') and all(r[0] == 's' for s in M + T for r in s):
            try:
                g = br.gcx_verdict(M, T, TY)
            except Exception as e:  # noqa: BLE001
                g = 'error:%s' % type(e).__name__
            if g == 'unknown':
                stats['gcx_unknown'] += 1
            else:
                stats['gcx_cmp'] += 1
                if (g is True or g == 'pass') == (v1 == 'pass'):
                    stats['gcx_agree'] += 1
                else:
                    stats['gcx_differ'] += 1
                    if len(ex_diff) < 12:
                        ex_diff.append(('gcx', vx.cstr(M), vx.cstr(T), TY, v1, g))
    print('vx verdict categories:', cats)
    print(stats)
    for e in ex_diff:
        print('  differ:', e)


main()

print('vx verdict counters (overflow counted apart):', vx.STATS)
