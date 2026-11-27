"""SA check 3b (evidence only): where check 3's overflow comes from. The recursive test alone
(no point), and its recursive part alone, with the same counting as check 3."""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import rc  # noqa: E402
from rc import V, S, ZERO, show  # noqa: E402
from sa_helpers import R  # noqa: E402

TY = {'l': 'N', 'k': 'N'}
Trec = [[R(+1, 'l', S(V('x'))), R(-1, 'k', V('x'))], [R(+1, 'l', ZERO)],
        [R(+1, 'k', S(V('y'))), R(-1, 'k', V('y'))], [R(+1, 'k', ZERO)]]
loop = Trec[2:]
for nm, X in [('test alone', Trec), ('k-loop alone', loop)]:
    for VB in (8, 10):
        ds, ov = rc.saturated_diagrams(rc.norm(X), 'Dc', TY, VB)
        print('%-13s VB=%-3d correct saturated diagrams found: %d%s' % (
            nm, VB, len(ds), ', overflow' if ov else ''))
print('k-loop:', show(loop))
