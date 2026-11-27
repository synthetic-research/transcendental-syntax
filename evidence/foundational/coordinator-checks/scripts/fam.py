"""Main-session check of minimal instantiation families, using verifier V's model."""
import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'agentV'))
import vcheck
from vcheck import designs, is_mll_net, fmt, CASES, X, Xp
from vmodel import Const, anchored_success
from vformulas import (seq_leaves, ktensor, inst, seq_structs, build_test, payload_generic,
                       payload_typed, payload_odd, relocate, atoms_of)

def payloads(G, typed):
    if typed:
        return [('generic', payload_generic(G)), ('typed', payload_typed(G)),
                ('odd1', payload_odd(G, 1)), ('odd2', payload_odd(G, 2))]
    return [('generic', payload_generic(G))]

def in_des(G, phi, typed, be=2):
    for blocks, root in seq_structs(G):
        for name, pl in payloads(G, typed):
            T = build_test(G, blocks, root, pl)
            verdict, n, hit, rep = anchored_success(Const(phi + T), len(phi) + len(T) + be, require_h3=True)
            if verdict is not True:
                return False
    return True

def passes(G, phi, fam, typed, be=2):
    for v in fam:
        Gv = [inst(f, v) for f in G]
        for blocks, root in seq_structs(Gv):
            for name, pl in payloads(Gv, typed):
                T = build_test(Gv, blocks, root, pl)
                verdict, n, hit, rep = anchored_success(Const(phi + relocate(T)), 2 * len(phi) + len(T) + be)
                if verdict is not True:
                    return False, verdict
    return True, None

def run(G, name, fam, typed, show_pass=True):
    des = pas = mism = und = 0
    for phi in designs(G):
        if not in_des(G, phi, typed):
            continue
        des += 1
        ok, verdict = passes(G, phi, fam, typed)
        mll = is_mll_net(G, phi)
        pas += ok
        if ok != mll:
            mism += 1
            print('   MISMATCH passes=%s mll=%s %s' % (ok, mll, fmt(phi)))
        elif ok and show_pass:
            print('   pass', fmt(phi))
    print('%-10s typed=%-5s fam=%-28s inDes=%3d pass=%2d mismatches=%d' % (name, typed, [''.join(v[a] for a in sorted(v)) for v in fam], des, pas, mism))

def const_fam(G, c):
    return [{a: c for a in atoms_of(G)}]

if __name__ == '__main__':
    mode = sys.argv[1]
    if mode == 'typed2':
        for name in ['id', 'idpar', 'tens3', 'xx4', 'xy4', 'tpp', 'parpar', 'mix1', 'tensT', 'x3', 'swap', 'nonprov4b', 'ptp']:
            G = CASES[name]
            run(G, name, const_fam(G, 't') + const_fam(G, 'p'), True, show_pass=False)
    elif mode == 'single':
        for G, name in [([X(0)], 'X'), ([Xp(0)], 'Xperp')]:
            for fam in (const_fam(G, 't'), const_fam(G, 'p'), const_fam(G, 't') + const_fam(G, 'p')):
                run(G, name, fam, True)
    elif mode == 'rows3':
        G = [X(0), X(1), X(2)]
        rows = [{0: 't', 1: 'p', 2: 'p'}, {0: 'p', 1: 't', 2: 'p'}, {0: 'p', 1: 'p', 2: 't'}]
        run(G, 'X0,X1,X2', rows, False)
        run(G, 'X0,X1,X2', rows + [{0: 't', 1: 't', 2: 't'}], False)
