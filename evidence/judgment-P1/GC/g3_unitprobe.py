"""GC: diagnose the unit-law mismatches of g3 (temporary probe, kept for the record)."""
import os, random, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import gcx as G
import gcgen as R
import gchelp as H
from gcx import TWO, THREE, T22, ONE, SUM
rng = random.Random(1128)
TYS = [TWO, THREE, T22, SUM(ONE, TWO), ONE]
bad = {}
for k in range(250):
    A, B, C, D = (rng.choice(TYS) for _ in range(4))
    f = R.rand_candidate(A, B, rng, mode='mixed')
    g = R.rand_candidate(B, C, rng, mode='mixed')
    h = R.rand_candidate(C, D, rng, mode='mixed')
    i1, _ = G.compose(f, H.ident(A), A, A, B)
    i2, _ = G.compose(H.ident(B), f, A, B, B)
    if not (G.canon_ps(i1) == G.canon_ps(f) == G.canon_ps(i2)):
        unl = all(l is None for _, l in f)
        stars_equal = sorted(G.canon_star(s) for s, _ in i1) == sorted(G.canon_star(s) for s, _ in f) == sorted(G.canon_star(s) for s, _ in i2)
        key = ('f unlabelled' if unl else 'f labelled', 'len %d' % len(f), 'star multisets equal: %s' % stars_equal)
        bad[key] = bad.get(key, 0) + 1
for k, v in sorted(bad.items()):
    print(k, v)
