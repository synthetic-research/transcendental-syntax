"""VDT, claim 1 (D1-e) at three more type pairs: random typed interface tests passed by every ground
function must be passed by every member in a sample of non-function members (pads included);
cyclic tests in Adm^perp are counted (none expected)."""
import os
import random
import sys
import time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import vx  # noqa: E402
import nf  # noqa: E402
import d1e_biorth as BI  # noqa: E402
from vx import ONE, TWO, THREE, Prod  # noqa: E402

VB = 10


def main():
    rng = random.Random(8080)
    t0 = time.time()
    NT = int(os.environ.get('VDT_NT', '300'))
    for A, B in [(Prod(TWO, TWO), TWO), (ONE, Prod(TWO, TWO)), (THREE, THREE)]:
        TY = {'i': A, 'o': B}
        sites = {'i': (+1, A), 'o': (-1, B)}
        funs = BI.ground_functions(A, B)
        mems = BI.nondet_members(A, B, rng, 6)
        st = dict(tests=0, in_adm_perp=0, overflow=0, member_checks=0, member_fail=0, cyclic_in_adm_perp=0)
        for _ in range(NT):
            T = nf.rtest(sites, rng, p_hub=0.45)
            st['tests'] += 1
            ok = True
            for g in funs:
                v = vx.verdict(g, T, TY, VB=VB)
                if v == 'overflow':
                    st['overflow'] += 1
                    ok = False
                    break
                if v != 'pass':
                    ok = False
                    break
            if not ok:
                continue
            st['in_adm_perp'] += 1
            if any(any(r[0] == 'S' and r[2] == 'i' and r[1] < 0 for r in s) and
                   any(r[0] == 'S' and r[2] == 'o' and r[1] > 0 for r in s) for s in T):
                st['cyclic_in_adm_perp'] += 1
            for f in mems:
                v = vx.verdict(f, T, TY, VB=VB)
                st['member_checks'] += 1
                if v == 'overflow':
                    st['overflow'] += 1
                elif v != 'pass':
                    st['member_fail'] += 1
                    print('   COUNTEREXAMPLE', vx.cstr(f), '|', vx.cstr(T))
        print('%s -> %s (%d ground functions): %s (%.0fs)' % (vx.sname(A), vx.sname(B), len(funs), st, time.time() - t0), flush=True)


if __name__ == '__main__':
    main()
