import os, sys
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from acforms import gen_all
L, T, Pn = gen_all(9, (0,))
for n in range(1, 10): print(n, len(L[n]) + len(T[n]) + len(Pn[n]))
