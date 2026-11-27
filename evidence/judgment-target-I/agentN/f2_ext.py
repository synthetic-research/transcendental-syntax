"""Agent N: extension of f2.py's exhaustive Lemma T check (evidence only)."""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from f2 import part23, X, Xn
from mll import show

which = sys.argv[1]
if which == 'atom':
    Ys, maxP = [X], 7
else:
    Ys, maxP = [('t', X, Xn), ('p', X, Xn), ('t', X, X), ('p', X, X), ('t', Xn, X), ('p', Xn, X)], 6
st, maxret = part23(Ys, maxP)
print('Y in', [show(Y) for Y in Ys], ', P up to', maxP, 'leaves:')
for k, v in sorted(st.items()):
    print('  ', k, v)
print('   sections by number of retractions:', dict(sorted(maxret.items())))
