"""VET smoke test of vx.py on hand-computed cases."""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from vx import *

TY2 = {'p': TWO, 'q': TWO}
x2 = V('x', TWO)
w2 = V('w', TWO)
res = []


def chk(name, got, exp):
    ok = got == exp
    res.append(ok)
    print('%-60s %-10s expected %-10s %s' % (name, got, exp, 'ok' if ok else 'MISMATCH'))


idd = ident(TWO)
et = eta(TWO)
chk('id_2 vs [-p(a)]+[+q(a)]', verdict(idd, [(('s', -1, 'p', A_),), (('s', 1, 'q', A_),)], TY2), 'pass')
chk('id_2 vs [-p(a)]+[+q(b)]', verdict(idd, [(('s', -1, 'p', A_),), (('s', 1, 'q', B_),)], TY2), 'fail')
chk('eta_2 vs [-p(a)]+[+q(a)]', verdict(et, [(('s', -1, 'p', A_),), (('s', 1, 'q', A_),)], TY2), 'pass')
chk('eta_2 vs [-p(x)]+[+q(w)]', verdict(et, [(('s', -1, 'p', x2),), (('s', 1, 'q', w2),)], TY2), 'pass')
chk('id_2 vs [-p(x)]+[+q(w)]', verdict(idd, [(('s', -1, 'p', x2),), (('s', 1, 'q', w2),)], TY2), 'pass')
chk('empty vs [-p(a)]+[+q(w)]', verdict([], [(('s', -1, 'p', A_),), (('s', 1, 'q', w2),)], TY2), 'fail')
chk('empty vs [-p(a)]', verdict([], [(('s', -1, 'p', A_),)], TY2), 'pass')
chk('[+q(x),-q(y)] alone at {q:2}', verdict([(('s', 1, 'q', x2), ('s', -1, 'q', V('y', TWO)))], [], {'q': TWO}), 'inf')
chk('[] alone', verdict([()], [], {}), 'pass')
chk('[]+[] alone', verdict([(), ()], [], {}), 'fail')
chk('empty alone', verdict([], [], {}), 'fail')
# id_2 against a cyclic test [-p(v), +q(a)] : solvable double link -> inf
chk('id_2 vs [-p(v),+q(a)]', verdict(idd, [(('s', -1, 'p', V('v', TWO)), ('s', 1, 'q', A_))], TY2), 'inf')
# eta_2 vs the same: branch a closes a cycle too
chk('eta_2 vs [-p(v),+q(a)]', verdict(et, [(('s', -1, 'p', V('v', TWO)), ('s', 1, 'q', A_))], TY2), 'inf')
# copycat [-p(a), -p(b)] + [+q(w)] against eta_2 -> h3c (a ray meets... two rays of one star face the split bundle)
chk('eta_2 vs copycat', verdict(et, [(('s', -1, 'p', A_), ('s', -1, 'p', B_)), (('s', 1, 'q', w2),)], TY2), 'h3c')
# K1: f = [+p(u:1), -q(v:2)], g = eta_2 : Ex = [+p(w), -q(a)] + [+p(w), -q(b)]
f = [(('s', 1, 'p', V('u', ONE)), ('s', -1, 'q', V('v', TWO)))]
R, stt = compose(et, f, ONE, TWO, TWO)
print('  K1 composite:', cstr(stars(R)), stt)
chk('K1: two stars', len(R), 2)
# eta_2 o f is outside U_c (unifiable guards): fails [-p(*)] + eps
chk('K1: eta o f vs [-p(*)]+eps', verdict(stars(R), [(('s', -1, 'p', UNIT),), (('s', 1, 'q', w2),)], {'p': ONE, 'q': TWO}), 'h3c')
chk('K1: f vs [-p(*)]+eps', verdict(f, [(('s', -1, 'p', UNIT),), (('s', 1, 'q', w2),)], {'p': ONE, 'q': TWO}), 'pass')
# labelled: one bundle
R2, _ = compose(et, f, ONE, TWO, TWO, label='multi')
chk('K1 sliced vs [-p(*)]+eps', verdict(stars(R2), [(('s', -1, 'p', UNIT),), (('s', 1, 'q', w2),)], {'p': ONE, 'q': TWO},
                                       labels=labs_of(R2) + [None, None]), 'pass')
# composition with the empty arrow, conceal and freeze
R, stt = compose(ident(TWO), [], ZERO, TWO, TWO, mode='conceal')
chk('id_2 o0 empty (conceal)', cstr(stars(R)), '(empty)')
R, stt = compose(ident(TWO), [], ZERO, TWO, TWO, mode='freeze')
print('  id_2 o empty (freeze):', cstr(stars(R)))
chk('id_2 o empty (freeze) one star', len(R), 1)
# swap o id = swap
sw = arrow([(A_, B_), (B_, A_)])
R, _ = compose(sw, ident(TWO), TWO, TWO, TWO)
print('  swap o id_2:', cstr(stars(R)))
chk('swap o id_2 ~ps swap', ps_form(R) == ps_form([(s, None) for s in sw]), True)
# graph
chk('graph swap', sorted(graph(sw)), [('a', 'b'), ('b', 'a')])
print('ALL OK' if all(res) else 'SOME MISMATCH')
