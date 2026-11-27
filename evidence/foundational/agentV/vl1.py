"""Full L1 sweep: for every one-variable object in Des(Gamma) (as found by in_des), every v, every
test structure of Gamma[v] and every payload variant, compare the classes of
U = Phi + pi_v(G) and U' = split_v(Phi) + G: number of classes, anchored-complete flags, sizes.
Also records the maximum number of occurrences of one Phi-star in a class of U."""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from collections import Counter
from vcheck import designs, in_des, fmt, CASES, test_payloads
from vmodel import Const, classes, anchored_report
from vformulas import seq_structs, build_test, relocate, split, all_v, inst

def one_var(phi):
    return all(len({r[3] for r in st if r[0] == 's'}) == 1 for st in phi)

def sweep(G, name, extra=3):
    n_obj = n_cmp = n_bad = n_hit = 0
    for phi in designs(G):
        if not one_var(phi):
            continue
        ok, _ = in_des(G, phi)
        if not ok:
            continue
        n_obj += 1
        for v in all_v(G):
            Gv = [inst(f, v) for f in G]
            for blocks, root in seq_structs(Gv):
                for pname, pl in test_payloads(Gv):
                    T = build_test(Gv, blocks, root, pl)
                    bound = 2 * len(phi) + len(T) + extra
                    KU = Const(phi + relocate(T)); KS = Const(split(phi) + T)
                    fU, hU = classes(KU, bound); fS, hS = classes(KS, bound)
                    if hU or hS:
                        n_hit += 1
                    n_cmp += 1
                    rU = sorted(anchored_report(KU, fU)); rS = sorted(anchored_report(KS, fS))
                    if rU != rS:
                        n_bad += 1
                        print('L1 FAIL', name, fmt(phi), v, blocks, root, pname, rU, rS)
                    # multiplicity of Phi stars per class of U
                    for c, (labels, adj, s) in fU.items():
                        cnt = Counter(l for l in labels if l < len(phi))
                        if cnt and max(cnt.values()) > 2:
                            print('  star used >2 times in a class of U:', name, fmt(phi), v, pname)
    print(name, 'objects', n_obj, 'comparisons', n_cmp, 'mismatches', n_bad, 'bound hits', n_hit)

if __name__ == '__main__':
    for c in sys.argv[1:]:
        sweep(CASES[c], c)
