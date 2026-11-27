"""VH probe: is H's computed evidence for id_U ~c const u (h10_jcheck.py section (7)) vacuous?
Runs an UNMODIFIED copy of H's rc.py (hcopy/rc.py, sha256 prefix b82165e503f2) on H's own test
family, rebuilt here exactly as in h10_jcheck.py lines 150-157. Used only to diagnose H's script,
not as evidence for any claim of the regime."""
import itertools
import os
import sys
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), 'hcopy'))
import rc  # noqa: E402
from rc import V, hat, pole_sh  # noqa: E402

rc.CONS['U'] = ['u']


def R(sign, site, t):
    return ('s', sign, site, t)


print("rc.sort_of('U_x') =", rc.sort_of('U_x'), "; rc.typed_term(V('U_x'), 'U') =", rc.typed_term(V('U_x'), 'U'))
TUu = {'i': 'U', 'o': 'U'}
idU = rc.Mem([[R(+1, 'i', V('U_x')), R(-1, 'o', V('U_x'))]])
cU = rc.Mem([[R(+1, 'i', V('U_x')), R(-1, 'o', hat('u'))]])
pool = [R(s, site, t) for site in ('i', 'o') for s in (+1, -1) for t in (hat('u'), V('U_v'), V('U_w'))]
st = [[r] for r in pool] + [list(c) for c in itertools.combinations(pool, 2)]
testsU = [[]] + [[s] for s in st] + [list(c) for c in itertools.combinations(st, 2)]
pid = sum(1 for T in testsU if pole_sh(idU + T, TUu))
pc = sum(1 for T in testsU if pole_sh(cU + T, TUu))
print('H\'s family: %d tests; id_U passes %d; const u passes %d; typed_ok(id_U) = %s'
      % (len(testsU), pid, pc, rc.typed_ok(list(idU), TUu)))
# the same family with sort prefixes that rc.py recognises would need a 'U_' entry in sort_of
