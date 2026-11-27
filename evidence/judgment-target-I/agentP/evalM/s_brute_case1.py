"""Agent M: brute force (diagrams.py) on case-1 pairs of S's construction only."""
import itertools, os, sys, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from collections import Counter
from stellar import evaluate, union
from gnets import Sequent, gnets, net_constellation
from run_m29 import sequents
from m29_s import separate_s
from diagrams import classes_upto
vmax = int(sys.argv[1]); limit = int(sys.argv[2])
st = Counter(); t0 = time.time()
for fs in sequents((0, 1), 2, 5):
    seq = Sequent(fs)
    if seq.k == 0:
        continue
    nets = gnets(seq)
    L = set(range(seq.n))
    for n1, n2 in itertools.combinations(nets, 2):
        if set(n1[0]) == set(n2[0]):
            continue
        case, T, x, y = separate_s(seq, n1, n2)
        for who, net in (('x', x), ('y', y)):
            X = union(T, net_constellation(seq, net))
            if len(X) > vmax:
                continue
            V = evaluate(X, L)
            cls, alld = classes_upto(X, vmax)
            sizes = Counter(len(d[0]) for d in cls)
            st['checks ' + who] += 1
            if who == 'x':
                if not (V.finite and V.classes == 1 and len(cls) == 1):
                    st['FAIL x'] += 1; print('FAIL x', fs, net, T, V.comp_info, dict(sizes))
            else:
                ms = [m for kind, m, ok in V.comp_info if kind == 'cycle' and ok]
                if V.finite or not ms:
                    st['FAIL y evaluator'] += 1; print('FAIL y', fs, net, T, V.comp_info)
                    continue
                expect = {d * m for m in ms for d in range(1, vmax // m + 1)}
                if not expect <= set(sizes):
                    st['FAIL y brute force'] += 1; print('FAIL y bf', fs, net, T, V.comp_info, dict(sizes))
                if any(2 * m <= vmax for m in ms):
                    st['y: a degree-2 cover seen among correct classes'] += 1
        st['pairs'] += 1
        if st['pairs'] >= limit:
            break
    if st['pairs'] >= limit:
        break
print(dict(st), f'({time.time()-t0:.0f} s)')
