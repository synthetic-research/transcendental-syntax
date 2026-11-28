"""count the exhaustive D5 candidates per type pair (no verdicts)."""
import os
import sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import dt  # noqa: E402
from d5_exhaustive import candidates  # noqa: E402
from dt import ONE, TWO, THREE, Prod  # noqa: E402

for A, B in [(ONE, ONE), (ONE, TWO), (TWO, ONE), (TWO, TWO), (ONE, Prod(ONE, ONE)), (TWO, THREE)]:
    n = sum(1 for _ in candidates(A, B))
    print(dt.tname(A), '->', dt.tname(B), n)
