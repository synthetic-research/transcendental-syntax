import os, sys, itertools
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), 'vlib'))
from vmodel import Const, anchored_success, classes, anchored_report, V, C, dot, ANC
a, b = (0, ()), (1, ())
x = V('x')
I = [[('s', +1, a, x), ('s', -1, b, x)]]
T1 = [[('s', -1, a, V('A1')), ('s', -1, a, V('A2')), ANC], [('s', +1, b, V('B1'))]]
T2 = [[('s', -1, a, V('A1')), ('s', -1, a, V('A2'))], [('s', +1, b, V('B1')), ANC]]
T3 = [[('s', -1, a, V('A1')), ANC], [('s', +1, b, V('B1')), ('s', +1, b, V('B2'))]]
for name, T in [('copycat a anchored', T1), ('copycat a pruned, b anchored', T2), ('copycat b pruned', T3)]:
    K = Const(I + T)
    found, hit = classes(K, 10)
    print(name, 'classes', len(found), 'hit', hit, anchored_report(K, found))
    for c, (labels, adj, s) in found.items():
        print('   labels', labels)
