"""Random soundness and selection checks on larger sequents (evidence only).
For a provable sequent and its proof nets V_pi, sample random tests of Gamma[v] (random switching,
random root, random payloads from Wu / Wg) and check that V_pi passes; also check that each
one-star perturbation (swap two partners, merge two stars) fails some sampled test."""
import os, sys, random, itertools
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from vmodel import Const, anchored_success, V, C, dot
from vformulas import (seq_leaves, inst, build_test, payload_generic, payload_typed, payload_odd,
                       relocate, all_v, dr_correct, idx)
from vcheck import fmt

def rand_struct(G, rnd):
    def go(f, path):
        if f[0] == 'at':
            return [[path]], 0
        PA, ra = go(f[1], path + ('l',)); PB, rb = go(f[2], path + ('r',))
        if f[0] == 't':
            blocks = [b for k, b in enumerate(PA) if k != ra] + [b for k, b in enumerate(PB) if k != rb]
            blocks.append(PA[ra] + PB[rb])
            return blocks, len(blocks) - 1
        blocks = PA + PB
        return blocks, (ra if rnd.random() < 0.5 else len(PA) + rb)
    blocks, root = [], None
    k = rnd.randrange(len(G))
    for j, f in enumerate(G):
        P, r = go(f, ())
        base = len(blocks)
        blocks.extend([[(j, p) for p in b] for b in P])
        if j == k:
            root = base + r
    return blocks, root

def rand_payload(G, rnd):
    c = rnd.random()
    if c < 0.3:
        return payload_generic(G)
    if c < 0.6:
        return payload_typed(G, tag='c%d' % rnd.randrange(1000))
    return payload_odd(G, rnd.randrange(10 ** 6))

def net(G, pairs):
    info = {lf: pos for lf, i, pos in seq_leaves(G)}
    phi = []
    for n, (a, b) in enumerate(pairs):
        phi.append([('s', +1 if info[a] else -1, a, V('x%d' % n)), ('s', +1 if info[b] else -1, b, V('x%d' % n))])
    return phi

def passes_sampled(G, phi, rnd, per_v):
    for v in all_v(G):
        Gv = [inst(f, v) for f in G]
        for _ in range(per_v):
            blocks, root = rand_struct(Gv, rnd)
            T = build_test(Gv, blocks, root, rand_payload(Gv, rnd))
            verdict, n, hit, rep = anchored_success(Const(phi + relocate(T)), 2 * len(phi) + len(T) + 2)
            if verdict is not True:
                return False, (v, blocks, root, verdict, n, hit)
    return True, None

X = lambda i: ('at', i, True)
Xp = lambda i: ('at', i, False)

def all_linkings(G):
    L = seq_leaves(G)
    pos = [lf for lf, i, p in L if p]
    neg = [lf for lf, i, p in L if not p]
    atom = {lf: i for lf, i, p in L}
    if len(pos) != len(neg):
        return
    for perm in itertools.permutations(neg):
        pairs = list(zip(pos, perm))
        if all(atom[a] == atom[b] for a, b in pairs) and dr_correct(G, pairs):
            yield pairs

CASES = {
    'eight1': [('t', ('t', X(0), Xp(1)), X(1)), ('p', Xp(0), X(2)), ('t', Xp(2), ('p', X(3), Xp(3)))],
    'eight2': [('t', X(0), X(0)), ('t', Xp(0), Xp(0)), ('p', X(0), Xp(0)), ('t', X(0), Xp(0))],
    'eight3': [('p', ('t', X(0), X(1)), ('t', Xp(1), X(0))), ('p', Xp(0), Xp(0))],
}

if __name__ == '__main__':
    rnd = random.Random(int(sys.argv[2]) if len(sys.argv) > 2 else 0)
    per_v = int(sys.argv[3]) if len(sys.argv) > 3 else 40
    G = CASES[sys.argv[1]]
    nets = list(all_linkings(G))
    print(sys.argv[1], 'leaves', len(seq_leaves(G)), 'MLL nets', len(nets))
    for pairs in nets:
        phi = net(G, pairs)
        ok, w = passes_sampled(G, phi, rnd, per_v)
        print('  net', fmt(phi), 'passes sampled tests:', ok, '' if ok else w)
        # perturbations: merge two stars into one (one variable), or two variables
        for a, b in itertools.combinations(range(len(phi)), 2):
            merged1 = [st for k, st in enumerate(phi) if k not in (a, b)] + [phi[a] + [(r[0], r[1], r[2], phi[a][0][3]) for r in phi[b]]]
            ok1, _ = passes_sampled(G, merged1, rnd, max(4, per_v // 4))
            if ok1:
                print('   UNEXPECTED: one-variable merge passes', fmt(merged1))
            break
