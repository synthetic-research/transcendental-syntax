"""Agent M: run the M2.9 constructions on the coordinator's linear families and on all G-net pairs.

usage: python3 -I run_m29.py linear | all <atoms> <fmax> <smax> [even]
"""
import itertools
import os
import sys
import time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from collections import Counter
from gnets import Sequent, gnets, formulas, size
from m29 import run_pairs


def sequents(atoms, fmax, smax, even_only=False):
    F = formulas(fmax, atoms)
    flist = [A for m in F for A in F[m]]
    sz = [size(A) for A in flist]
    out = []

    def rec(start, budget, acc):
        if acc:
            tot = smax - budget
            if not even_only or tot % 2 == 0:
                out.append([flist[i] for i in acc])
        for i in range(start, len(flist)):
            if sz[i] <= budget:
                rec(i, budget - sz[i], acc + [i])
    rec(0, smax, [])
    return out


def linear_family(name, atoms, fmax, smax):
    t0 = time.time()
    st = Counter()
    for fs in sequents(atoms, fmax, smax, even_only=True):
        seq = Sequent(fs)
        nets = gnets(seq, linear_only=True)
        byC = {}
        for net in nets:
            byC.setdefault(net[1], []).append(net)
        for C, fib in byC.items():
            st['pairings with nonempty fibre'] += 1
            pairs = list(itertools.combinations(fib, 2))
            run_pairs(seq, pairs, st)
    print(f'{name}: {dict(st)} ({time.time() - t0:.0f} s)', flush=True)


def all_family(name, atoms, fmax, smax, even_only):
    t0 = time.time()
    st = Counter()
    for fs in sequents(atoms, fmax, smax, even_only):
        seq = Sequent(fs)
        nets = gnets(seq)
        st['sequents'] += 1
        st['G-nets'] += len(nets)
        st['non-linear G-nets'] += sum(1 for n in nets if any(
            not (len(D) == 2 and sum(1 for j in D if seq.sign[j] == 1) == 1) for D in n[1]))
        run_pairs(seq, itertools.combinations(nets, 2), st)
    print(f'{name}: {dict(st)} ({time.time() - t0:.0f} s)', flush=True)


if __name__ == '__main__':
    if sys.argv[1] == 'linear':
        linear_family('F1 (2 atoms, formulas <= 2 leaves, <= 6 leaves), linear fibre-mates', (0, 1), 2, 6)
        linear_family('F3 (1 atom, formulas <= 2 leaves, <= 8 leaves), linear fibre-mates', (0,), 2, 8)
    else:
        atoms = tuple(range(int(sys.argv[2])))
        fmax, smax = int(sys.argv[3]), int(sys.argv[4])
        even = len(sys.argv) > 5 and sys.argv[5] == 'even'
        all_family(f'all G-net pairs ({len(atoms)} atoms, formulas <= {fmax} leaves, <= {smax} leaves'
                   f'{", even" if even else ""})', atoms, fmax, smax, even)
