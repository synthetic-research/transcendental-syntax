"""Verifier V driver: enumerate small objects, check Des(Gamma), Pass, L1 and MLL-ness.
Usage: python3 -I vcheck.py <case> [extra-bound]"""
import sys, itertools
import os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from vmodel import Const, anchored_success, classes, anchored_report, V, at_most_one_partner
from vformulas import (seq_leaves, ktensor, inst, seq_structs, build_test, payload_generic,
                       payload_typed, payload_typed_same, payload_odd, relocate, split, all_v,
                       dr_correct)

def set_partitions(xs):
    if not xs:
        yield []
        return
    first, rest = xs[0], xs[1:]
    for p in set_partitions(rest):
        for k in range(len(p)):
            yield p[:k] + [[first] + p[k]] + p[k + 1:]
        yield [[first]] + p

def designs(G, max_vars=None):
    """All B4-shaped objects: each leaf once with the member sign, variable payloads,
    any star partition and any variable partition inside each star."""
    L = seq_leaves(G)
    info = {lf: pos for lf, i, pos in L}
    lfs = [lf for lf, i, pos in L]
    for P in set_partitions(lfs):
        per_block = [list(set_partitions(b)) for b in P]
        for vp in itertools.product(*per_block):
            phi = []
            for bi, (b, varp) in enumerate(zip(P, vp)):
                st = []
                for vi, cls in enumerate(varp):
                    for lf in cls:
                        st.append(('s', +1 if info[lf] else -1, lf, V('x%d_%d' % (bi, vi))))
                # keep ray order by leaf order for readability
                st.sort(key=lambda r: lfs.index(r[2]))
                phi.append(st)
            yield phi

def is_mll_net(G, phi):
    info = {lf: (i, pos) for lf, i, pos in seq_leaves(G)}
    pairs = []
    for st in phi:
        if len(st) != 2:
            return False
        (a, b) = st
        if a[3] != b[3]:
            return False
        ia, pa = info[a[2]]; ib, pb = info[b[2]]
        if ia != ib or pa == pb:
            return False
        pairs.append((a[2], b[2]))
    return dr_correct(G, pairs)

def test_payloads(G, odd_seeds=(1, 2)):
    out = [('generic', payload_generic(G)), ('typed', payload_typed(G))]
    for sd in odd_seeds:
        out.append(('odd%d' % sd, payload_odd(G, sd)))
    return out

def in_des(G, phi, bound_extra=2):
    for blocks, root in seq_structs(G):
        for name, pl in test_payloads(G):
            T = build_test(G, blocks, root, pl)
            K = Const(phi + T)
            verdict, n, hit, rep = anchored_success(K, len(phi) + len(T) + bound_extra, require_h3=True)
            if verdict is not True:
                return False, (blocks, root, name, n, hit, rep)
    return True, None

def passes(G, phi, bound_extra=2, check_l1=True):
    """Instantiation pass (Des(Gamma) assumed checked separately). Returns (ok, witness)."""
    for v in all_v(G):
        Gv = [inst(f, v) for f in G]
        for blocks, root in seq_structs(Gv):
            for name, pl in test_payloads(Gv):
                T = build_test(Gv, blocks, root, pl)
                U = Const(phi + relocate(T))
                bound = 2 * len(phi) + len(T) + bound_extra
                verdict, n, hit, rep = anchored_success(U, bound)
                if check_l1 and all(len({r[3] for r in st if r[0]=='s'})==1 for st in phi):
                    U2 = Const(split(phi) + T)
                    v2, n2, hit2, rep2 = anchored_success(U2, bound)
                    if not hit and not hit2 and (n != n2 or verdict != v2):
                        print('L1 MISMATCH', v, blocks, root, name, (verdict, n, rep), (v2, n2, rep2))
                if verdict is not True:
                    return False, (v, blocks, root, name, verdict, n, hit, rep)
    return True, None

def fmt(phi):
    out = []
    for st in phi:
        out.append('[' + ', '.join(('+' if r[1] > 0 else '-') + '%d%s(%s)' % (r[2][0], ''.join(r[2][1]), r[3][1]) for r in st) + ']')
    return ' '.join(out)

def run(G, name, bound_extra=2, only_count=False):
    kt = sum(ktensor(f) for f in G)
    print('====', name, 'k_tensor =', kt, 'leaves =', len(seq_leaves(G)))
    tot = des = pas = 0
    for phi in designs(G):
        if only_count and len(phi) != kt + 1:
            continue
        tot += 1
        ok, w = in_des(G, phi, bound_extra)
        mll = is_mll_net(G, phi)
        if not ok:
            if mll:
                print('  SOUNDNESS FAILURE at Des(Gamma):', fmt(phi), w)
            continue
        des += 1
        ok2, w2 = passes(G, phi, bound_extra)
        if ok2:
            pas += 1
        if ok2 != mll:
            print('  MISMATCH: passes =', ok2, 'mll =', mll, fmt(phi), w2)
        else:
            print('  ', 'PASS' if ok2 else 'fail', fmt(phi), '' if ok2 else str(w2)[:200])
    print('  objects', tot, 'in Des', des, 'pass', pas)

X = lambda i: ('at', i, True)
Xp = lambda i: ('at', i, False)
CASES = {
    'id': [X(0), Xp(0)],
    'idpar': [('p', X(0), Xp(0))],
    'tens3': [('t', X(0), X(1)), Xp(0), Xp(1)],
    'xx4': [X(0), Xp(0), X(0), Xp(0)],
    'xy4': [X(0), Xp(0), X(1), Xp(1)],
    'tpp': [('t', X(0), Xp(0)), X(0), Xp(0)],
    'parpar': [('p', X(0), X(0)), ('t', Xp(0), Xp(0))],
    'mix1': [('t', X(0), Xp(0)), ('p', Xp(0), X(0))],
    'tensT': [('t', X(0), X(0)), Xp(0), Xp(0)],
    'x3': [X(0), Xp(0), X(0)],
    'tens3b': [('t', ('t', X(0), X(1)), X(2)), Xp(0), Xp(1), Xp(2)],
    'tens6': [('t', ('t', X(0), Xp(0)), X(0)), Xp(0), X(0), Xp(0)],
    'cut6': [('t', X(0), ('p', Xp(0), X(0))), ('t', Xp(0), X(0)), Xp(0)],
    'dual6': [('t', X(0), ('t', X(1), X(2))), ('p', ('p', Xp(2), Xp(1)), Xp(0))],
    'nprov6': [('t', X(0), X(0)), ('t', Xp(0), Xp(0)), ('p', X(0), Xp(0))],
    'ptp': [('p', ('t', X(0), Xp(0)), ('t', Xp(0), X(0)))],
    'nonprov4': [('t', ('p', X(0), X(0)), ('p', Xp(0), Xp(0)))],
    'nonprov4b': [('t', ('p', X(0), X(1)), ('p', Xp(0), Xp(1)))],
    'swap': [('t', X(0), X(1)), ('p', Xp(1), Xp(0))],
}

if __name__ == '__main__':
    case = sys.argv[1]
    be = int(sys.argv[2]) if len(sys.argv) > 2 else 2
    oc = len(sys.argv) > 3 and sys.argv[3] == 'count'
    run(CASES[case], case, be, oc)
