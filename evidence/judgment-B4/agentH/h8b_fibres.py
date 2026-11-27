"""Cross-check for agent J's track (not H's task): at stage B, the maps s: B -> E with
p o s equal to a given map t: B -> B under the observational equality of R_c (pass/fail under the
pole sh against the probe tests [-p(v)] + [+o(w)], v in B, w in B, which by the D2 analogue
decide the equality on these arrows). Expected (review 29, 3(5)): over const a: 4; over const b:
1; over id_B: 2; over not: 2. Evidence only."""
import itertools
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import rc  # noqa: E402
from rc import V, hat, show, pole_sh  # noqa: E402


def R(sign, site, t):
    return ('s', sign, site, t)


p_ = [[R(+1, 'p', hat('x')), R(-1, 'o', hat('a'))], [R(+1, 'p', hat('y')), R(-1, 'o', hat('a'))],
      [R(+1, 'p', hat('z')), R(-1, 'o', hat('b'))]]
maps = {}
for img in itertools.product('xyz', repeat=2):
    maps['a->%s,b->%s' % img] = [[R(+1, 'p', hat('a')), R(-1, 'o', hat(img[0]))],
                                  [R(+1, 'p', hat('b')), R(-1, 'o', hat(img[1]))]]
targets = {'const a': [[R(+1, 'p', V('B_u')), R(-1, 'o', hat('a'))]],
           'const b': [[R(+1, 'p', V('B_u')), R(-1, 'o', hat('b'))]],
           'id_B': [[R(+1, 'p', V('B_u')), R(-1, 'o', V('B_u'))]],
           'not': [[R(+1, 'p', hat('a')), R(-1, 'o', hat('b'))], [R(+1, 'p', hat('b')), R(-1, 'o', hat('a'))]]}
TY = {'p': 'B', 'o': 'B'}
probes = [[[R(-1, 'p', hat(v))], [R(+1, 'o', hat(w))]] for v in 'ab' for w in 'ab'] + \
         [[[R(-1, 'p', V('B_v'))], [R(+1, 'o', V('B_w'))]], [[R(-1, 'p', hat('a'))]], []]


def comp(g, f):
    res, nd = rc.wcut(rc.relabel(f, {'o': 'c1'}), rc.relabel(g, {'p': 'c2'}), [('c1', 'c2', -1)],
                      TYPES={'c1': 'E', 'c2': 'E'})
    return rc.rename_sorted(res)


def obs(f):
    return tuple(pole_sh(rc.Mem(f) + T, TY) for T in probes)


for tn, t in targets.items():
    secs = [n for n, s in maps.items() if obs(comp(p_, s)) == obs(t)]
    print('over %-8s: %d sections %s' % (tn, len(secs), secs))
