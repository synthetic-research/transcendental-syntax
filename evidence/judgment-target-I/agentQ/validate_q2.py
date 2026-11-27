"""Agent Q: a quicker, unbuffered run of validate_q's checks (V1 on a smaller range; V2/V3 as there).
The full run (validate_q.py) is still going in the background with buffered output."""
import os, sys, time
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from validate_q import v1, v2_v3
t0 = time.time()
print('V1 atoms {0,1}, formulas <= 3 leaves, sequents <= 6 leaves:', v1((0, 1), 3, 6), '%.0fs' % (time.time() - t0), flush=True)
print('V1 atom {0}, formulas <= 5 leaves, sequents <= 6 leaves:', v1((0,), 5, 6), '%.0fs' % (time.time() - t0), flush=True)
print('V2/V3 atoms {0,1}, objects <= 3 leaves (composites, associativity checks):', v2_v3((0, 1), 3), '%.0fs' % (time.time() - t0), flush=True)
print('V2/V3 atom {0}, objects <= 4 leaves:', v2_v3((0,), 4), '%.0fs' % (time.time() - t0), flush=True)
