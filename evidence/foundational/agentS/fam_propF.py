"""Check Proposition F per instantiation: for Phi in Des(Gamma) and one all-compound v,
Pass_v(Phi) <=> Phi has one-variable stars and every star has exactly one leaf that v makes a tensor.
Usage: python3 -I fam_propF.py typed|untyped case1 case2 ..."""
import sys, os, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from famlib import *

EXTRA = {
    'x0x1x2': [('at', 0, True), ('at', 1, True), ('at', 2, True)],
    'x0x1px2': [('at', 0, True), ('at', 1, False), ('at', 2, True)],
    'x0p': [('at', 0, False)],
    'x0': [('at', 0, True)],
    't3a': [('t', ('at', 0, True), ('at', 1, False)), ('at', 2, True), ('at', 0, False)],
    'p3a': [('p', ('at', 0, True), ('at', 1, True)), ('at', 2, False), ('at', 1, False)],
    'xxp3': [('at', 0, True), ('at', 0, False), ('at', 0, False)],
}

if __name__ == "__main__":
    typed = sys.argv[1] == "typed"
    for case in sys.argv[2:]:
        G = CASES.get(case) or EXTRA[case]
        t0 = time.time()
        for rname, succ in READINGS:
            ndes = nchk = mism = und = 0
            for phi in designs(G):
                if not in_des(G, phi, typed, succ):
                    continue
                ndes += 1
                for v in all_v(G):
                    act = pass_v(G, phi, v, typed, succ)
                    if act is None:
                        act = pass_v(G, phi, v, typed, succ, extra=7)
                    pre = predicted_v(G, phi, v)
                    nchk += 1
                    if act is None:
                        und += 1
                        if pre:
                            print('   UNDECIDED (predicted pass)', vname(v), fmt(phi))
                        continue
                    if act != pre:
                        mism += 1
                        print('   MISMATCH actual=%s predicted=%s v=%s %s' % (act, pre, vname(v), fmt(phi)))
            print('%-9s %-7s %-11s inDes=%3d (Phi,v) checks=%4d mismatches=%d undecided=%d  [%.0fs]'
                  % (case, 'typed' if typed else 'untyped', rname, ndes, nchk, mism, und, time.time() - t0))
