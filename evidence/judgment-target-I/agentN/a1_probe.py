import os, sys, time, random
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from a1 import Setting, execute
X, Xn = ('a', 0, 1), ('a', 0, -1)
for A in [('p', ('p', Xn, Xn), ('t', X, X)), ('p', Xn, ('p', Xn, X))]:
    t = time.time(); S = Setting(A); print('setting', time.time() - t, len(S.members))
    t = time.time(); G = S.gnet_duplicators(); print('gnet dups', len(G), time.time() - t)
    t = time.time()
    for d in G[:200]:
        S.duplicated(d)
    print('200 dup checks', time.time() - t)
    rng = random.Random(5)
    t = time.time(); worst = 0
    for k in range(200):
        d = S.random_d(rng) if k % 2 == 0 else S.perturbed_d(rng)
        t0 = time.time(); S.duplicated(d); worst = max(worst, time.time() - t0)
    print('200 random', time.time() - t, 'worst', worst)
