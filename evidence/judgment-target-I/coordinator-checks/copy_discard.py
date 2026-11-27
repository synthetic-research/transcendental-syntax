"""Defect parity: for formulas A (<= 4 leaves, atoms {0,1}), can a G-net exist both at the copy
placement |- A^, A(x)A and at the discard placement |- A^ ?  Also the par-copy |- A^, A, A.
G-nets = sign-tested members up to ~E (gnetIso), enumerated with agent M's gnets.py."""
import os, sys, itertools
M = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'foundational', 'agentM')
sys.path.insert(0, M)
from gnets import Sequent, gnets
def forms(n, atoms=(0, 1), memo={}):
    if n in memo: return memo[n]
    out = [('a', i, s) for i in atoms for s in (1, -1)] if n == 1 else \
          [(c, A, B) for k in range(1, n) for A in forms(k) for B in forms(n - k) for c in ('t', 'p')]
    memo[n] = out; return out
def dual(A):
    if A[0] == 'a': return ('a', A[1], -A[2])
    return ('p' if A[0] == 't' else 't', dual(A[1]), dual(A[2]))
def tp(A):
    if A[0] == 'a': return 0, 0
    t1, p1 = tp(A[1]); t2, p2 = tp(A[2])
    return t1 + t2 + (A[0] == 't'), p1 + p2 + (A[0] == 'p')
both = 0; stats = {}; examples = []
for n in (1, 2, 3):
    for A in forms(n):
        t, p = tp(A)
        copy = bool(gnets(Sequent([dual(A), ('t', A, A)])))
        disc = bool(gnets(Sequent([dual(A)])))
        pcopy = bool(gnets(Sequent([dual(A), A, A])))
        key = (p - t, copy, disc, pcopy); stats[key] = stats.get(key, 0) + 1
        if copy and disc: both += 1; examples.append(A)
print('formulas with both copy (A -> A(x)A) and discard (A -> []):', both)
for k in sorted(stats): print('p-t=%d copy=%s discard=%s parcopy=%s : %d' % (k[0], k[1], k[2], k[3], stats[k]))
