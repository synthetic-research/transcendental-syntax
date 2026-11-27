"""Agent N: copy-like and discard-like members of R00 outside the sign-tested sector (evidence).
Membership is checked against finite test families (a necessary condition only)."""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from comonoid_adm2 import member_against, TPOS, MGEN
from comonoid_adm import V
# |- X^perp, X (x) X at sites 0 (X^perp) and 1, 2 (the tensor's leaves)
fam = [[[('s', 1, 0, s)] for s in MGEN],                                  # members of X at 0
       [[('s', -1, 1, t), ('s', -1, 2, t2)] for t in TPOS for t2 in TPOS]]  # one-star tests of X(x)X
cands = {
    '[-0(x), +1(x)] + [+2(y)]  (d = 0, unary star)': [[('s', -1, 0, V('x')), ('s', 1, 1, V('x'))], [('s', 1, 2, V('y'))]],
    '[-0(x), +1(x)]            (d = 1)': [[('s', -1, 0, V('x')), ('s', 1, 1, V('x'))]],
    '[-0(x), +1(x), +2(x)]     (one star, copies x)': [[('s', -1, 0, V('x')), ('s', 1, 1, V('x')), ('s', 1, 2, V('x'))]],
    '[-0(x), +1(x), +2(y)]     (one star)': [[('s', -1, 0, V('x')), ('s', 1, 1, V('x')), ('s', 1, 2, V('y'))]],
}
for name, N in cands.items():
    ok, T = member_against(N, {0, 1, 2}, fam)
    print('  %-50s passes the family: %s%s' % (name, ok, '' if ok else '  (fails ' + repr(T) + ')'))
fam1 = [[[('s', 1, 0, s)] for s in MGEN]]
for name, N in {'empty constellation (d = 1)': [], '[-0(x)] (unary star)': [[('s', -1, 0, V('x'))]]}.items():
    print('  discard |- X^perp: %-30s passes: %s' % (name, member_against(N, {0}, fam1)[0]))
