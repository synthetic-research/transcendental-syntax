"""Agent M: agent A's abstract evaluate() against the evaluator of stellar.py, on every call that
A's separated() makes, over A's own G-net enumeration."""
import itertools, os, sys
here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, here)
sys.path.insert(1, os.path.join(os.path.dirname(here), 'agentA'))
from collections import Counter
import sep_check as A
from stellar import evaluate, union, BLANK

st = Counter()
orig = A.evaluate

def to_mine(seq, net, tstars, kappa, blank):
    blocks, classes = net
    cls = {j: k for k, c in enumerate(classes) for j in c}
    N = [[('s', seq.leaves[j][3], j, ('v', cls[j])) for j in b] for b in blocks]
    T = ([BLANK] if blank else []) + [[('s', -seq.leaves[j][3], j, ('f', 'k%d' % kappa[j], ())) for j in ts]
                                     for ts in tstars]
    return T, N

def patched(seq, net, tstars, kappa, blank):
    a = orig(seq, net, tstars, kappa, blank)
    T, N = to_mine(seq, net, tstars, kappa, blank)
    V = evaluate(union(T, N), set(range(seq.n)))
    m = V.universe and V.classes == 1
    st['calls'] += 1
    if a != m:
        st['DISAGREE'] += 1
        if st['DISAGREE'] <= 3:
            print('disagree', seq.fs, net, tstars, kappa, blank, a, m, V.comp_info)
    if any(k == 'cycle' and ok for k, _, ok in V.comp_info):
        st['consistent cycle met'] += 1
    return a

A.evaluate = patched
maxn = int(sys.argv[1])
atoms = tuple(range(int(sys.argv[2])))
fbyn = A.formulas(min(3, maxn), atoms)
allf = [f for n in fbyn for f in fbyn[n]]
seqs = set(); frontier = {()}
for _ in range(maxn):
    new = set()
    for ctx in frontier:
        used = sum(len(A.leaves(f)) for f in ctx)
        for f in allf:
            if used + len(A.leaves(f)) <= maxn:
                new.add(tuple(sorted(ctx + (f,), key=repr)))
    frontier = new - seqs; seqs |= new
res = Counter()
for fs in sorted(seqs, key=repr):
    s = A.Seq(list(fs))
    if s.delta < 0:
        continue
    nets = A.gnets(s)
    if len(nets) < 2:
        continue
    W = A.switching_partition(s)
    for n1, n2 in itertools.combinations(nets, 2):
        r = A.separated(s, n1, n2, W)
        res[r] += 1
print('A separated() labels:', dict(res))
print('evaluate calls compared:', dict(st))
