"""VDT, claim 1 with internal typed sites, the fully enlarged reading. Random tests C located at
{o, q, qq} (q, qq : 2 internal, internal links allowed): a split or star at o whose alternatives emit
closed values at q and qq, plus stars [+q(s), +qq(t)] with shared variables, plus blank stars.
Keep C when every closed point [-o(e)] of B passes it (C is then a co-point of B in the enlarged class).
For each kept C and each closed c of A: every ground function must pass [-i(c)] (+) C (my hand claim that
admissible arrows stay members of the enlarged sequent); and count how many kept C reject B's generic point
and how many separate some non-function member from all functions."""
import itertools
import os
import random
import sys
import time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import vx  # noqa: E402
import nf  # noqa: E402
import d1e_biorth as BI  # noqa: E402
from vx import V, ray, ONE, TWO, THREE, Prod, A_, B_  # noqa: E402

VB = 10


def rand_C(B, rng):
    C = []
    vals = vx.values(B)
    if rng.random() < 0.6:
        alts = [e for e in vals if rng.random() < 0.85] or [vals[0]]
        for e in alts:
            st = [ray(+1, 'o', e)]
            if rng.random() < 0.9:
                st.append(ray(-1, 'q', rng.choice([A_, B_])))
            if rng.random() < 0.9:
                st.append(ray(-1, 'qq', rng.choice([A_, B_])))
            C.append(st)
        # make the split even: every alternative gets the same profile
        prof = set((r[2], r[1]) for st in C for r in st)
        for st in C:
            for site, sign in prof:
                if not any(r[2] == site and r[1] == sign for r in st):
                    st.append(ray(sign, site, rng.choice([A_, B_])))
    else:
        C.append([ray(+1, 'o', V('w', B)), ray(-1, 'q', rng.choice([A_, B_, V('u', TWO)]))])
    y = V('y', TWO)
    kind = rng.randrange(3)
    if kind == 0:
        C.append([ray(+1, 'q', y), ray(+1, 'qq', y)])
    elif kind == 1:
        C.append([ray(+1, 'q', y)])
        C.append([ray(+1, 'qq', rng.choice([A_, B_, y]))])
    else:
        C.append([ray(+1, 'q', rng.choice([A_, B_])), ray(+1, 'qq', y)])
    if rng.random() < 0.6:
        C.append([])
    return C


def main():
    rng = random.Random(2718)
    t0 = time.time()
    for A, B in [(ONE, TWO), (TWO, TWO), (TWO, THREE)]:
        TYb = {'o': B, 'q': TWO, 'qq': TWO}
        TY = {'i': A, 'o': B, 'q': TWO, 'qq': TWO}
        funs = BI.ground_functions(A, B)
        mems = BI.nondet_members(A, B, rng, 6)
        st = dict(drawn=0, kept=0, ovf=0, reject_generic=0, fun_checks=0, fun_fail=0, separating=0)
        for _ in range(int(os.environ.get('VDT_N', '150'))):
            C = rand_C(B, rng)
            st['drawn'] += 1
            vs = [vx.verdict([[ray(-1, 'o', e)]], C, TYb, VB=VB) for e in vx.values(B)]
            if 'overflow' in vs:
                st['ovf'] += 1
                continue
            if any(v != 'pass' for v in vs):
                continue
            st['kept'] += 1
            g = vx.verdict([[ray(-1, 'o', V('w', B))]], C, TYb, VB=VB)
            st['reject_generic'] += (g == 'fail')
            sep_here = False
            for c in vx.values(A):
                T = [[ray(-1, 'i', c)]] + C
                for h in funs:
                    v = vx.verdict(h, T, TY, VB=VB)
                    st['fun_checks'] += 1
                    if v == 'overflow':
                        st['ovf'] += 1
                    elif v != 'pass':
                        st['fun_fail'] += 1
                        print('  GROUND FUNCTION FAILS', vx.cstr(h), '|', vx.cstr(T))
                for f in mems:
                    if vx.verdict(f, T, TY, VB=VB) == 'fail':
                        sep_here = True
            st['separating'] += sep_here
        print('%s -> %s: %s (%.0fs)' % (vx.sname(A), vx.sname(B), st, time.time() - t0), flush=True)


if __name__ == '__main__':
    main()
