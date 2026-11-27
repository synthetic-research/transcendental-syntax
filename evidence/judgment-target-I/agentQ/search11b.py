"""Agent Q: two-object products X x X in {X, P} for P with exactly nmax leaves over one atom,
generating the top level lazily and only with d(P) = 0, b_X(P) = 1 (children grouped by (d, b)).
Same tests as search11.py: |S(X,P)| = 1, m = |S(P,X)| >= 2, then the good-link filter (proved per
instance), then the full bijection check for what is left."""
import os, sys, time, itertools
from collections import Counter, defaultdict
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from qlib import *
from acforms import gen_all, binary, stats, show as ashow, partitions, key
from linktypes import classify
from search2 import check_pair
nmax = int(sys.argv[1])
L, T, Pn = gen_all(nmax - 1, (0,))
def db(F):
    t, p, b = stats(F)
    return (t - p, b.get(0, 0))
groups = {}   # (size, top-allowed) -> {(d,b): [forms]}
for s in range(1, nmax):
    for top, pool in (('T', L[s] + Pn[s]), ('P', L[s] + T[s])):   # children allowed under a T / P node
        g = defaultdict(list)
        for F in pool: g[db(F)].append(F)
        groups[(s, top)] = dict(g)
print('children stored', time.strftime('%H:%M:%S'), flush=True)
t0 = time.time(); summ = Counter(); left = []
def candidates():
    for top in ('T', 'P'):
        for pt in partitions(nmax):
            r = len(pt)
            need_d = -(r - 1) if top == 'T' else (r - 1)
            cnt = Counter(pt)
            sizes = sorted(cnt)
            per = []
            for s in sizes:
                gk = sorted(groups[(s, top)])
                per.append([(s, combo) for combo in itertools.combinations_with_replacement(gk, cnt[s])])
            for choice in itertools.product(*per):
                if sum(k[0] for _, combo in choice for k in combo) != need_d: continue
                if sum(k[1] for _, combo in choice for k in combo) != 1: continue
                # expand forms
                parts = []
                for s, combo in choice:
                    for gkey, mult in Counter(combo).items():
                        forms = groups[(s, top)][gkey]
                        parts.append(list(itertools.combinations_with_replacement(forms, mult)))
                for pick in itertools.product(*parts):
                    ch = tuple(sorted((x for grp in pick for x in grp), key=key))
                    yield (top, ch)
for F in candidates():
    summ['d=0,b=1'] += 1
    if summ['d=0,b=1'] % 50000 == 0:
        print('  ..', dict(summ), '%.0fs' % (time.time() - t0), flush=True)
    P = binary(F)
    hXP = correct_linkings(Seq([Xd, P]), limit=2)
    if len(hXP) != 1: continue
    summ['|S(X,P)|=1'] += 1
    hPX = correct_linkings(Seq([dual(P), X])); m = len(hPX)
    if m < 2: continue
    summ['m>=2'] += 1
    D = hXP[0]; sD = Seq([Xd, P]); sT = Seq([dual(P), X])
    if 'good' in classify(sD, list(D), 0).values():
        summ['excluded: Delta has a good link'] += 1; continue
    if any('good' in classify(sT, list(t), nmax).values() for t in hPX):
        summ['excluded: some t has a good link'] += 1; continue
    summ['no good link: full check'] += 1
    hPP = correct_linkings(Seq([dual(P), P]), limit=m * m + 1)
    if len(hPP) != m * m:
        summ['full check: |End P| != m^2'] += 1; continue
    good = [(i, j) for i in range(m) for j in range(m) if i != j and
            check_pair(X, P, hom(X, X), hXP, hPX, hPP, hPX[i], hPX[j])]
    if good: left.append(ashow(F)); summ['PRODUCT'] += 1
    else: summ['full check: no bijective pair'] += 1
print('n=%d done %.0fs %s' % (nmax, time.time() - t0, dict(summ)), flush=True)
print('products found:', left, flush=True)
