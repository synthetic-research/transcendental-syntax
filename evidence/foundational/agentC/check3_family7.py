"""At n = NN: for sequents with W != Sw, compare acyclic-pole acceptance under the two families,
and count cycle-pole differences. Evidence only; the general argument is by hand."""
import sys
sys.path.insert(0, sys.argv[1])
from regcore import *

NN = int(sys.argv[2])
seqs = sequents(NN)
print("sequents:", len(seqs), flush=True)
diff = {p: 0 for p in POLES}
checked = 0
for seq in seqs:
    Tsw = seq_tests(seq, 'sw')
    Tw = seq_tests(seq, 'wit')
    if set(Tsw) == set(Tw):
        continue
    checked += 1
    for P in set_partitions(NN):
        psw = profile(P, Tsw, NN)
        pw = profile(P, Tw, NN)
        for pole in POLES:
            if accepted(psw, pole) != accepted(pw, pole):
                diff[pole] += 1
print("sequents with W != Sw:", checked)
print("configurations where the families disagree, per pole:", diff)
