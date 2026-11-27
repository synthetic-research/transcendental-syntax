"""Agent Q: V1 of validate_q.py on the larger range, unbuffered: one atom, formulas <= 6 leaves,
sequents <= 8 leaves (agent M's set-partition enumerator is the slow part)."""
import os, sys, time
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from validate_q import v1
t0 = time.time()
print('V1 atom {0}, formulas <= 6 leaves, sequents <= 8 leaves:', v1((0,), 6, 8), '%.0fs' % (time.time() - t0), flush=True)
