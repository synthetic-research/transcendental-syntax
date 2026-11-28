"""IF c7b: print the cases of c7 on which the three executors disagree, with details."""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), 'exec'))
import c7_conserv as c7  # noqa: E402  (reruns c7 on import; prints its summary)
import vh, vta, vtb      # noqa: E402,E401
for (TY, M, T), (ra, rb, rc) in zip(c7.cases, c7.before):
    if not ((ra is True) == (rb == 'pass') == (rc is True)):
        TA = {k: c7.sA(v) for k, v in TY.items()}
        TB = {k: c7.sB(v) for k, v in TY.items()}
        TC = {k: c7.sC(v) for k, v in TY.items()}
        print('TY', TY)
        print('  M:', vh.cstr(c7.cons_(M, 'A')))
        print('  T:', vh.cstr(c7.cons_(T, 'A')))
        print('  A:', vh.verdict(c7.cons_(M, 'A'), c7.cons_(T, 'A'), TA, 12, detail=True))
        print('  B:', vta.verdict(c7.cons_(M, 'B'), c7.cons_(T, 'B'), TB, 12, detail=True))
        print('  C cover:', vtb.verdict(c7.cons_(M, 'C'), c7.cons_(T, 'C'), TC, method='cover', K=3, detail=True))
        print('  C brute:', vtb.verdict(c7.cons_(M, 'C'), c7.cons_(T, 'C'), TC, method='brute', VB=10, detail=True))
