"""Single-atom instantiation (ablation (e)) under the strict pole and the comparative pole.
Agent S, #58 D2, review 23 task 3. Evidence only.

Steps: for each atom i, the two partial instantiations {i -> tensor} and {i -> par}; other atoms stay
atomic; only rays at the new sub-leaves are relocated (markers r.l, r.r).
Usage: python3 -I single_atom.py typed|untyped case1 case2 ...
"""
import sys, os, itertools
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from famlib import *

def inst_partial(f, v):
    if f[0] == 'at':
        if f[1] not in v:
            return f
        o = v[f[1]]
        return (o, f, f) if f[2] else ('p' if o == 't' else 't', f, f)
    return (f[0], inst_partial(f[1], v), inst_partial(f[2], v))

def relocate_partial(stars, G_orig):
    orig = {lf for lf, i, pos in seq_leaves(G_orig)}
    out = []
    for st in stars:
        ns = []
        for r in st:
            if r[0] == 's' and r[2] not in orig:
                (k, path) = r[2]
                ns.append(('s', r[1], (k, path[:-1]), dot(dot(C('r'), C(path[-1])), r[3])))
            else:
                ns.append(r)
        out.append(ns)
    return out

def steps(G):
    return [{i: o} for i in atoms_of(G) for o in ('t', 'p')]

def pass_step(G, phi, v, typed, succ, extra=3):
    Gv = [inst_partial(f, v) for f in G]
    und = False
    for blocks, root in seq_structs(Gv):
        for pl in payloads(Gv, typed):
            T = build_test(Gv, blocks, root, pl)
            K = Const(phi + relocate_partial(T, G))
            r = succ(K, 2 * (len(phi) + len(T)) + extra)
            if r is None:
                r = succ(K, 2 * (len(phi) + len(T)) + extra + 6)
            if r is False:
                return False
            if r is None:
                und = True
    return None if und else True

def fused_shape(G, phi):
    """Every star: for each atom, either no leaf or exactly one positive and one negative leaf."""
    info = {lf: (i, pos) for lf, i, pos in seq_leaves(G)}
    for st in phi:
        cnt = {}
        for r in st:
            if r[0] == 's':
                i, pos = info[r[2]]
                cnt.setdefault(i, [0, 0])[0 if pos else 1] += 1
        if any(c != [1, 1] for c in cnt.values()):
            return False
    return True

EXTRA = {
    'x0x1x2': [('at', 0, True), ('at', 1, True), ('at', 2, True)],
    'x0x1px2': [('at', 0, True), ('at', 1, False), ('at', 2, True)],
    't3a': [('t', ('at', 0, True), ('at', 1, False)), ('at', 2, True), ('at', 0, False)],
    'p3a': [('p', ('at', 0, True), ('at', 1, True)), ('at', 2, False), ('at', 1, False)],
    'xy4t': [('t', ('at', 0, True), ('at', 1, True)), ('at', 0, False), ('at', 1, False)],
    'pxy': [('p', ('at', 0, True), ('at', 1, True)), ('at', 0, False), ('at', 1, False)],
    'pxxp': [('p', ('at', 0, True), ('at', 0, False)), ('at', 1, True), ('at', 1, False)],
    'tz6': [('t', ('at', 0, True), ('at', 1, True)), ('at', 0, False), ('at', 1, False), ('at', 2, True), ('at', 2, False)],
    'mix2': [('at', 0, True), ('at', 0, False), ('at', 1, True), ('at', 1, False), ('at', 2, True), ('at', 2, False)],
}

if __name__ == '__main__':
    typed = sys.argv[1] == 'typed'
    for case in sys.argv[2:]:
        G = CASES.get(case) or EXTRA[case]
        res = {}
        for rname, succ in READINGS:
            ndes = 0
            passed, undec = [], []
            for phi in designs(G):
                if not in_des(G, phi, typed, succ):
                    continue
                ndes += 1
                ok = True
                for v in steps(G):
                    r = pass_step(G, phi, v, typed, succ)
                    if r is False:
                        ok = False
                        break
                    if r is None:
                        ok = None
                if ok is True:
                    passed.append(phi)
                elif ok is None:
                    undec.append(phi)
            nets = [p for p in passed if is_mll_net(G, p)]
            others = [p for p in passed if not is_mll_net(G, p)]
            print('%-8s %-7s %-11s inDes=%3d pass=%2d (nets %d, non-nets %d) undecided=%d'
                  % (case, 'typed' if typed else 'untyped', rname, ndes, len(passed), len(nets), len(others), len(undec)))
            for p in others:
                print('      non-net passes: %s  fused-shape=%s' % (fmt(p), fused_shape(G, p)))
            for p in undec:
                print('      undecided: %s' % fmt(p))
            res[rname] = passed
        allnets = [p for p in designs(G) if is_mll_net(G, p)]
        print('         nets of the sequent: %d; strict pass set == nets: %s'
              % (len(allnets), sorted(map(fmt, res['exactly-one'])) == sorted(map(fmt, allnets))))
