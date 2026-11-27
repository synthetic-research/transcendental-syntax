import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), 'evalM'))
import io, contextlib
with contextlib.redirect_stdout(io.StringIO()):
    import check_sector as C
from stellar import orthogonal
bad = [T for T in C.testsC if not orthogonal(C.LC, T, C.Phi1)[0]]
print(len(bad), 'of', len(C.testsC))
for T in bad[:3]:
    ok, V = orthogonal(C.LC, T, C.Phi1)
    print(T)
    print('  universe', V.universe, 'amop', V.amop, 'classes', V.classes, V.comp_info)
print('u1 sample:', C.u1[:3])
