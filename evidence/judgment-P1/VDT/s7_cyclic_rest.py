"""VDT, claim 3: the cyclic stress of d1b_cyclic.py on the type pairs that run did not reach, at smaller
size (VDT_NC candidates x VDT_NT hub tests per pair, VB = 10). Same generator (d1b_cyclic.hub_test) and
the same prediction (nf.predict); overflow counted apart."""
import os
import random
import sys
import time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import vx  # noqa: E402
import nf  # noqa: E402
import d1b_cyclic as CY  # noqa: E402
from vx import TWO, THREE, Prod  # noqa: E402

VB = 10


def main():
    rng = random.Random(1357)
    t0 = time.time()
    NC = int(os.environ.get('VDT_NC', '6'))
    NT = int(os.environ.get('VDT_NT', '30'))
    for A, B in [(TWO, THREE), (THREE, TWO), (THREE, THREE), (Prod(TWO, TWO), TWO), (TWO, Prod(TWO, TWO))]:
        TY = {'i': A, 'o': B}
        cands = []
        while len(cands) < NC:
            f = nf.rcand(A, [B], rng, partial=0.4, p_fresh=0.4)
            if f and vx.typed(f, TY):
                cands.append(f)
        tests = [CY.hub_test(A, B, rng) for _ in range(NT)]
        st = dict(tests=0, passes=0, overflow=0, mismatch=0)
        for f in cands:
            for T in tests:
                st['tests'] += 1
                v = vx.verdict(f, T, TY, VB=VB)
                if v == 'overflow':
                    st['overflow'] += 1
                    continue
                p = nf.predict(f, T, TY, A)
                st['passes'] += (v == 'pass')
                if v != p:
                    st['mismatch'] += 1
                    print('  MISMATCH exec=%s nf=%s :: %s || %s' % (v, p, vx.cstr(f), vx.cstr(T)))
        print('%s -> %s: %s (%.0fs)' % (vx.sname(A), vx.sname(B), st, time.time() - t0), flush=True)


if __name__ == '__main__':
    main()
