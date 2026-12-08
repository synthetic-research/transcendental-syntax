"""Question B with variables: I.2's module against fixed contexts.

Psi = [+a(X), +b(X)] + [-b(0)] + [-a(Y), +c(Y)], with a, b private and c public.
Candidates (see check_B.py): plain, stubbed (a constellation over the same signature
with dead private links), labelled (values + template labels), gadget (one frozen
private link per class).  Bound: 6 vertices; every execution here is finite (each
star has at most two rays and the private part is one path).
"""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from stellar import *  # noqa
from check_B import ex_private, plain, stubbed, labelled, gadget  # noqa

X, Y, Z = V('X'), V('Y'), V('Z')
psi = [(ray(+1, 'a', X), ray(+1, 'b', X)), (ray(-1, 'b', ZERO),), (ray(-1, 'a', Y), ray(+1, 'c', Y))]
exb = ex_private(psi)
cands = {'plain': plain(psi, exb), 'stubbed': stubbed(psi, exb),
         'labelled': labelled(psi, exb), 'gadget': gadget(psi, exb)}
for k, v in cands.items():
    print('%-9s' % k, ' + '.join(show_star([r[0] for r in s]) +
                                 ('' if all(r[0] == r[1] for r in s) else
                                  '{labels ' + show_star([r[1] for r in s]) + '}') for s in v))
contexts = {
    '{}': [],
    '[-c(1)]': [(ray(-1, 'c', ONE),)],
    '[-c(0)]': [(ray(-1, 'c', ZERO),)],
    '[+c(0)]': [(ray(+1, 'c', ZERO),)],
    '[-c(Z)]': [(ray(-1, 'c', Z),)],
    '[-c(1)] + [+c(0)]': [(ray(-1, 'c', ONE),), (ray(+1, 'c', ZERO),)],
    '[-c(1)] + [-c(0)]': [(ray(-1, 'c', ONE),), (ray(-1, 'c', ZERO),)],
    '[+c(0), -c(1)]': [(ray(+1, 'c', ZERO), ray(-1, 'c', ONE))],
    '[-c(1), m] + [-c(Z), m]': [(ray(-1, 'c', ONE), neutral(Fn('m'))), (ray(-1, 'c', Z), neutral(Fn('m')))],
}
for name, T in contexts.items():
    U = Execution(T + psi, 6)
    line = '%-26s union %-28s' % (name, entries_str(U.entries()))
    for k, K in cands.items():
        E = Execution(T + K, 6)
        line += ' %s:%s' % (k, 'ok' if same_counts(E.entries(), U.entries()) else entries_str(E.entries()))
    print(line)
