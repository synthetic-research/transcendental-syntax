# Do linear fibre-mates escape the recorded case (b) of M2.9 (H19: "the other has exactly one star inside B")?
import itertools, sys
sys.path.insert(0, '.')
from check import formulas, build, linkings, correct, fibre
def covered(P1, P2):
    s1 = {frozenset(b) for b in P1}; s2 = {frozenset(b) for b in P2}
    for A, Bs in ((s1, s2), (s2, s1)):
        for B in A - Bs:
            if sum(1 for C in Bs if C <= B) == 1:
                return True
    return False
def run(name, atoms, fmax, smax):
    F = formulas(fmax, atoms); flist = [A for m in F for A in F[m]]
    size = lambda A: 1 if A[0] == 'a' else size(A[1]) + size(A[2])
    tens = lambda A: 0 if A[0] == 'a' else (A[0] == 't') + tens(A[1]) + tens(A[2])
    pairs = escape = 0; example = None
    for r in range(1, smax + 1):
        for s in itertools.combinations_with_replacement(range(len(flist)), r):
            seq = [flist[i] for i in s]
            if sum(map(size, seq)) > smax or sum(map(size, seq)) % 2: continue
            leaves, nodes, leafnode, nn, WG = build(seq); k = sum(map(tens, seq))
            for links in linkings(leaves):
                fib = fibre(links, k, WG, len(leaves))
                for P1, P2 in itertools.combinations(fib, 2):
                    pairs += 1
                    if not covered(P1, P2):
                        escape += 1
                        if example is None: example = (seq, links, P1, P2)
    print(f'{name}: fibre-mate pairs {pairs}, not covered by the recorded case (b) {escape}')
    if example: print('  example:', example)
run('F1 (2 atoms, formulas <=2 leaves, <=6 leaves)', (0, 1), 2, 6)
run('F3 (1 atom, formulas <=2 leaves, <=8 leaves)', (0,), 2, 8)
