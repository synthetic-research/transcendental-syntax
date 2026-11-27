"""SA check 3 (evidence only): the recursive test of check 2 (C4) is excluded by H3_c itself.
Here H3_c AND the split shape check are both switched off, to see how points would fare if a
regime admitted recursive tests (as ludics admits infinite counter-designs). Classes are still
counted up to alternatives (H's shadows), dependency graph Dc, vertex bound VB. Unmodified copy
of H's rc.py."""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import rc  # noqa: E402
from rc import V, S, ZERO, num, show  # noqa: E402
from sa_helpers import point, R  # noqa: E402


TY = {'l': 'N', 'k': 'N'}
Trec = [[R(+1, 'l', S(V('x'))), R(-1, 'k', V('x'))], [R(+1, 'l', ZERO)],
        [R(+1, 'k', S(V('y'))), R(-1, 'k', V('y'))], [R(+1, 'k', ZERO)]]


def count_no_h3c(X, TYPES, VB):
    owners = getattr(X, 'owners', None)
    Xn = rc.norm(X)
    # identification up to alternatives with the shape check off (as in sa_helpers.pole_noshape)
    holders = {}
    for i, st in enumerate(Xn):
        for p, r in enumerate(st):
            if r[0] == 's' and r[2] in TYPES and r[1] == +1:
                holders.setdefault(((owners[i] if owners else 0), r[2]), []).append(i)
    alt = {}
    for d, hs in holders.items():
        if len(hs) >= 2:
            for i in hs:
                alt[i] = d
    ds, ov = rc.saturated_diagrams(Xn, 'Dc', TYPES, VB)
    keys = {rc.canon(d.verts, d.links, Xn, lambda i: ('alt', alt[i]) if i in alt else ('st', i))
            for d in ds}
    return len(keys), ov


print('recursive test:', show(Trec))
for VB in (8, 10):
    print('vertex bound', VB)
    for t in [ZERO, num(1), num(2), num(3), V('v'), S(V('v')), S(rc.C('junk'))]:
        n, ov = count_no_h3c(point(t) + Trec, TY, VB)
        print('   %-10s %d correct saturated classes%s -> %s' % (
            rc.show_t(t), n, ', overflow' if ov else '', 'pass' if (n == 1 and not ov) else 'fail'))
