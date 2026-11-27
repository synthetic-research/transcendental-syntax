"""Diagnostics for the garbage star gamma = [+lam(l.V), -lam(V)] (agent S, #58 D2). Evidence only:
classes found at growing bounds; the hand proof (permutation cycles force V = l.V) shows gamma is in
no finite correct diagram, which V's bounded search can only report as 'bound hit'."""
import os, sys
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), 'vlib'))
from vmodel import Const, V, C, dot, ANC, classes
LAM = (0, ())
g1 = [('s', +1, LAM, V('X')), ANC]
J0m = [('s', -1, LAM, dot(C('i0'), V('Yp')))]
gam = [('s', +1, LAM, dot(C('l'), V('V'))), ('s', -1, LAM, V('V'))]
for b in (6, 8, 10, 12):
    f1, h1 = classes(Const([g1, gam]), b)
    f2, h2 = classes(Const([g1, J0m, gam]), b)
    lab2 = sorted(tuple(sorted(lb)) for (lb, adj, s) in f2.values())
    print('bound %2d: {g1, gamma}: %d classes (hit=%s); {g1, J0^-, gamma}: %d classes %s (hit=%s)' % (b, len(f1), h1, len(f2), lab2, h2))
