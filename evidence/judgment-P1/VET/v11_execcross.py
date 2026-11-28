"""VET: ET's execution (et.compose over vta.search, from etcopy/) against mine (vx.compose), up to ~ps,
on pairs of ET's own candidates (e1_ra.candidates: empty, partial and non-determinate included), in the
modes conceal and freeze, unlabelled and labelled (GC's grouping of classes with >= 2 diagrams)."""
import os
import random
import sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(HERE, 'etcopy'))
import vx  # noqa: E402
import vxbridge as br  # noqa: E402
import et  # noqa: E402
import e1_ra  # noqa: E402
from et import ONE, ZERO, TWO, THREE, Sum, Prod  # noqa: E402

rng = random.Random(9)
st = {'pairs': 0, 'differ': 0, 'et_undefined': 0, 'vx_undefined': 0, 'both_undefined': 0}
ex = []
for (A, B, C) in [(TWO, TWO, TWO), (ONE, TWO, THREE), (ZERO, TWO, TWO), (Sum(ONE, ZERO), TWO, ONE),
                  (TWO, THREE, TWO), (ZERO, ZERO, TWO), (TWO, ONE, TWO)]:
    fs = e1_ra.candidates(A, B, maxk=2)
    gs = e1_ra.candidates(B, C, maxk=2)
    for _ in range(120):
        f, g = rng.choice(fs), rng.choice(gs)
        for mode in ('conceal', 'freeze'):
            for lab in (False, True):
                st['pairs'] += 1
                R1, info = et.compose(g, f, A, B, C, mode=mode, labels=lab, wire_on_empty=False)
                try:
                    R2, _ = vx.compose(br.X_vx(g), br.X_vx(f), br.s_vx(A), br.s_vx(B), br.s_vx(C), mode=mode,
                                       label=('multi' if lab else None))
                except vx.Undefined:
                    R2 = None
                if R1 is None and R2 is None:
                    st['both_undefined'] += 1
                    continue
                if R1 is None:
                    st['et_undefined'] += 1
                    continue
                if R2 is None:
                    st['vx_undefined'] += 1
                    if len(ex) < 4:
                        ex.append(('vx undefined', vx.cstr(br.X_vx(f)), vx.cstr(br.X_vx(g)), mode, lab, info))
                    continue
                a = vx.ps_form([(br.star_vx(s), l) for s, l in R1])
                b = vx.ps_form(R2)
                if a != b:
                    st['differ'] += 1
                    if len(ex) < 8:
                        ex.append((vx.cstr(br.X_vx(f)), vx.cstr(br.X_vx(g)), mode, lab,
                                   vx.cstr([br.star_vx(s) for s, _ in R1]), vx.cstr(vx.stars(R2))))
print(st)
for e in ex:
    print('  ', e)

print('vx verdict counters (overflow counted apart):', vx.STATS)
