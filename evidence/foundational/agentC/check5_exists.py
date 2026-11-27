"""Existential versus universal quantification of a static pole over the test family.

(a) one acyclic test, (S1), delta = 0  =>  every cell binary and kappa = 1  [prediction, hand];
(b) smallest configurations accepted by 'some switching is a tree' but not by 'every switching is
    a tree', at delta = 0, binary cells.
"""
import sys, pickle
sys.path.insert(0, sys.argv[1])
from regcore import *

data = pickle.load(open(sys.argv[2], 'rb'))
viol = 0
examples = []
for seq, rows in data.items():
    d = seq_delta(seq)
    kt = seq_kt(seq)
    for (P, psw, pw) in rows:
        for prof in (psw, pw):
            if d == 0 and LOCAL['S1'](P) and any(b == 0 for (c, b) in prof):
                if not (all(len(x) == 2 for x in P) and len(P) - kt == 1):
                    viol += 1
        if d == 0 and all(len(x) == 2 for x in P) and (1, 0) in psw and not accepted(psw, 'tree'):
            examples.append((seq_n(seq), seq, P, sorted(psw)))
print("violations of (a):", viol)
examples.sort(key=lambda e: (e[0], repr(e[1])))
print("binary delta=0 configurations accepted by exists-tree but not forall-tree (switchings):", len(examples))
for e in examples[:5]:
    print("  ", show_seq(e[1]), [sorted(b) for b in e[2]], e[3])
