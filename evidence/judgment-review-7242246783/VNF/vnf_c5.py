"""VNF check 5: NF-5, stepwise execution against one-shot NF_int, on seeded random two-ray
constellations with (S2), (S4), (S6), (S7) and two internal sites, in both orders, with no,
one-sided and two-sided pruning.  Exact within a raw size bound B: a K2-diagram of the pruned
family is kept when the raw sizes of its K1-segments sum to at most B.
Run: python3 -I vnf_c5.py [count]"""
import os
import random
import sys
import time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from vnf_engine import (C, cstr, csat, actualise, nf_int, prune, star_key, brec, unifiable,
                        parse_term, tvars)
from vnf_zoo import TS

t0 = time.time()
random.seed(301120261)
COUNT = int(sys.argv[1]) if len(sys.argv) > 1 else 150
B = 7
HEADS = ['0', '1', 's(x)', 'ss(x)', 'x', 's(0)']
TAILS_K = ['x', 's(x)', '0', '1']
TAILS_O = ['a', 'b']


def rand_member():
    while True:
        stars = []
        for _ in range(random.randint(3, 6)):
            hs = random.choice(['i', 'k1', 'k2'])
            ts = random.choice(['k1', 'k2', 'o'])
            h = random.choice(HEADS)
            t = random.choice(TAILS_O if ts == 'o' else TAILS_K)
            if 'x' in t and 'x' not in h:
                t = '0'
            stars.append('[+%s(%s), -%s(%s)]' % (hs, h, ts, t))
        f = C(*stars)
        rep = brec(f, ['k1', 'k2'])
        if all(rep.values()):
            return f


def nf_weighted(X, K, w, bound):
    """NF over the sites K of a weighted family: one star per K-diagram of weighted size <= bound."""
    ds, ov = csat(X, TS, bound, link_sites=set(K))
    nr = [len(s) for s in X]
    out = []
    for d in ds:
        size = sum(w[s] for s in d[0])
        if size <= bound:
            out.append((actualise(X, d, nr)[0], size))
    return out


def key(fam):
    return sorted((star_key(s), n) for s, n in fam)


stats = {'none': 0, 'one': 0, 'two': 0}
diffs = {'none': [], 'one': [], 'two': []}
n = 0
for _ in range(COUNT):
    f = rand_member()
    one = nf_weighted(f, ['k1', 'k2'], [1] * len(f), B)
    for K1, K2 in ((['k1'], ['k2']), (['k2'], ['k1'])):
        n += 1
        s1 = nf_weighted(f, K1, [1] * len(f), B)
        stars1 = [s for s, _ in s1]
        for mode in ('none', 'one', 'two'):
            keep = list(range(len(stars1)))
            while mode != 'none':
                rm = None
                for j in keep:
                    for r in stars1[j]:
                        if r[1] not in K2 or (mode == 'one' and r[0] < 0):
                            continue
                        if not any(r2[1] == r[1] and r2[0] == -r[0] for jj in keep for r2 in stars1[jj]):
                            rm = j
                            break
                    if rm is not None:
                        break
                if rm is None:
                    break
                keep.remove(rm)
            P = [stars1[j] for j in keep]
            w = [s1[j][1] for j in keep]
            s2 = nf_weighted(P, K2, w, B)
            if key(s2) == key(one):
                stats[mode] += 1
            else:
                diffs[mode].append((cstr(f), K1[0]))
print('== NF-5: %d random constellations x 2 orders, raw bound %d ==' % (COUNT, B))
for mode in ('none', 'one', 'two'):
    print('   pruning %-4s: stepwise = one-shot in %d of %d' % (mode, stats[mode], n))
for mode in ('two',):
    for r in diffs[mode][:5]:
        print('   two-sided mismatch:', r)
if diffs['one']:
    print('   e.g. a one-sided mismatch:', diffs['one'][0])
print('time %.1fs' % (time.time() - t0))
