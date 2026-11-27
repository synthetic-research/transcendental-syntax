"""H2: is the typed duality needed? Two variants with ES2022's own duality D (unifiable payloads):
  galt  : correct saturated D-diagrams counted up to the choice of alternatives;
  gdisc : the same, after discarding diagrams in which an alternative's guard is free (inactive).
On pred against E1 = [-p(0)]+[+o(w)] (should pass) and E2 = [-p(0)]+[+o(s w)] (should fail), and the
generic test. Evidence only."""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import rc  # noqa: E402
from rc import V, S, ZERO, show  # noqa: E402


def R(sign, site, t):
    return ('s', sign, site, t)


TN = {'p': 'N', 'o': 'N'}
pred = rc.Mem([[R(+1, 'p', ZERO), R(-1, 'o', ZERO)], [R(+1, 'p', S(V('N_x'))), R(-1, 'o', V('N_x'))]])


def count(U, discard):
    X = rc.norm(U)
    alt, _ = rc.splits(X, TN, U.owners)
    ds, ov = rc.saturated_diagrams(X, 'D', {}, 8)
    keys = set()
    for d in ds:
        if discard:
            inactive = any(v_i in alt and any(r[0] == 's' and r[2] == 'p' and r[1] == +1 and (v, p) not in d.links
                                             for p, r in enumerate(X[v_i]))
                           for v, v_i in enumerate(d.verts))
            if inactive:
                continue
        keys.add(rc.canon(d.verts, d.links, X, lambda i: ('alt', alt[i]) if i in alt else ('st', i)))
    return len(keys), ov


tests = [('generic', [[R(-1, 'p', V('N_v'))], [R(+1, 'o', V('N_w'))]], True),
         ('E1', [[R(-1, 'p', ZERO)], [R(+1, 'o', V('N_w'))]], True),
         ('E2', [[R(-1, 'p', ZERO)], [R(+1, 'o', S(V('N_w')))]], False)]
for nm, T, exp in tests:
    U = pred + T
    g, _ = count(U, False)
    d, _ = count(U, True)
    print('%-8s expected %-5s  galt: %d classes -> %-5s  gdisc: %d classes -> %-5s  sh: %s'
          % (nm, exp, g, g == 1, d, d == 1, rc.pole_sh(U, TN)))
