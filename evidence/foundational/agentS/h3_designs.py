"""Designs under the strict pole without H3, against the clean generated tests (agent S, #58 D2,
review 25 sec. 4). Evidence only.
Family: designs with <= MAXS stars and <= MAXR site rays in all, each ray at a leaf with the member
sign or the test sign (internal links allowed), one variable per star, no padding; every leaf must
carry a member-sign ray (a proved necessary condition). Tests: Girard's generated tests with
generic payloads (clean wires), every switching and every root formula. Strict pole, no H3.
Reports the designs in Des that are not B4-shaped (B4: member sign only, each leaf exactly once).
Usage: python3 -I h3_designs.py case MAXS MAXR"""
import sys, os, itertools
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from famlib import *

SEQS = {
    'id': [('at', 0, True), ('at', 0, False)],
    'idpar': [('p', ('at', 0, True), ('at', 0, False))],
    'swap': [('t', ('at', 0, True), ('at', 1, True)), ('p', ('at', 1, False), ('at', 0, False))],
    'ptt': [('p', ('t', ('at', 0, True), ('at', 1, True)), ('t', ('at', 0, False), ('at', 1, False)))],
    'tens3': [('t', ('at', 0, True), ('at', 1, True)), ('at', 0, False), ('at', 1, False)],
    'pp': [('p', ('at', 0, True), ('at', 1, True)), ('at', 0, False), ('at', 1, False)],
}

def des_noh3(G, phi, extra=3):
    und = False
    for blocks, root in seq_structs(G):
        T = build_test(G, blocks, root, payload_generic(G))
        K = Const(phi + T)
        r = succ_once(K, len(phi) + len(T) + extra)
        if r is False:
            return False
        if r is None:
            und = True
    return None if und else True

def main(case, MAXS, MAXR):
    G = SEQS[case]
    L = seq_leaves(G)
    msign = {lf: (+1 if pos else -1) for lf, i, pos in L}
    kinds = [(lf, s) for lf, i, pos in L for s in (msign[lf], -msign[lf])]
    stars = []
    for k in range(1, MAXR + 1):
        stars.extend(itertools.combinations_with_replacement(range(len(kinds)), k))
    tot = des = und = 0
    odd = []
    undl = []
    seen = set()
    for ns in range(1, MAXS + 1):
        for combo in itertools.combinations_with_replacement(range(len(stars)), ns):
            if sum(len(stars[c]) for c in combo) > MAXR:
                continue
            key = tuple(sorted(combo))
            if key in seen:
                continue
            seen.add(key)
            rays = [kinds[r] for c in combo for r in stars[c]]
            if any(not any(lf == l2 and s == msign[lf] for l2, s in rays) for lf, i, pos in L):
                continue
            phi = [[('s', kinds[r][1], kinds[r][0], V('x%d' % j)) for r in stars[c]] for j, c in enumerate(combo)]
            tot += 1
            d = des_noh3(G, phi)
            if d is None:
                und += 1
                undl.append(phi)
                continue
            if d:
                des += 1
                b4 = all(s == msign[lf] for st in phi for (_, s, lf, _) in st) and \
                     all(sum(1 for st in phi for r in st if r[2] == lf) == 1 for lf, i, pos in L)
                if not b4:
                    odd.append(phi)
    print('%-6s stars<=%d rays<=%d: %d designs checked, %d in Des (strict, no H3), %d undecided; non-B4 members: %d'
          % (case, MAXS, MAXR, tot, des, und, len(odd)))
    for phi in odd[:20]:
        print('   non-B4 member:', fmt(phi))
    for phi in undl[:12]:
        print('   undecided:', fmt(phi))

if __name__ == '__main__':
    main(sys.argv[1], int(sys.argv[2]), int(sys.argv[3]))
