"""VET: labelled verdicts (Resolution A's right side: g o empty under Ex_sl with freezing, pads exempt)
on my executor and on a copy of GC's gcx (pads dropped, which is 'exempt'); also the left sides
empty |_ (K + g + T) on both."""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import vx  # noqa: E402
from vx import ONE, ZERO, TWO, THREE  # noqa: E402
from vxlib import tests_q, ra_arrows, b2_left, cut_union  # noqa: E402
import vxbridge as br  # noqa: E402

st = {'g': 0, 'tests': 0, 'right_disagree': 0, 'left_disagree': 0, 'gcx_unknown': 0}
for B in [ONE, TWO, THREE]:
    for C in [ONE, TWO, THREE]:
        gs = [f for f in ra_arrows(B, C, maxstars=2) if f]
        gs += [f for f in ra_arrows(B, C, maxstars=2, determinate=False) if f and not vx.is_RA(f, B, C)]
        for g in gs[:25]:
            st['g'] += 1
            comp, _ = vx.compose(g, [], ZERO, B, C, mode='freeze', label='multi')
            S_, L_ = vx.stars(comp), vx.labs_of(comp)
            for T in tests_q(C, ks=(0, 1)):
                if any(r[0] == 'd' for s in T for r in s):
                    continue
                st['tests'] += 1
                a = vx.verdict(S_, T, {'p': ZERO, 'q': C}, pads='exempt', labels=L_ + [None] * len(T)) == 'pass'
                b = br.gcx_verdict(S_, T, {'p': ZERO, 'q': C}, labelsM=L_)
                if b == 'unknown':
                    st['gcx_unknown'] += 1
                elif a != b:
                    st['right_disagree'] += 1
                fr, Kg = cut_union([], g, B)
                l1 = b2_left([], g, T, ZERO, B, C, pads='exempt') == 'pass'
                l2 = br.gcx_verdict(fr, Kg + T, {'p': ZERO, 'c': B, 'd': B, 'q': C})
                if l2 != 'unknown' and l1 != l2:
                    st['left_disagree'] += 1
print(st)

print('vx verdict counters (overflow counted apart):', vx.STATS)
