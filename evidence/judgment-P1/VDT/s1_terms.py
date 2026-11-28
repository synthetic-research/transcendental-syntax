"""VDT: sanity of terms.py (term counts, instance sets, realisable sets Real+(B))."""
import os
import sys
import itertools
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import vx  # noqa: E402
import terms as TM  # noqa: E402
from vx import ONE, TWO, THREE, Prod, Sum  # noqa: E402

for s in [ONE, TWO, THREE, Prod(ONE, ONE), Prod(TWO, TWO), Sum(ONE, Prod(ONE, ONE))]:
    ts = TM.terms(s)
    real = sorted({tuple(sorted(map(vx.tstr, vx.instances(t)))) for t in ts})
    vals = vx.values(s)
    nonempty = 2 ** len(vals) - 1
    print('%-10s |T| up to renaming = %3d ; |V| = %d ; |Real+| = %2d of %2d nonempty subsets ; exhaustive splits (<=3) = %d'
          % (vx.sname(s), len(ts), len(vals), len(real), nonempty, len(TM.exhaustive_splits(s, 3))))
    if s in (THREE, Prod(TWO, TWO)):
        print('   Real+ =', real)
        missing = [set(c) for k in range(1, len(vals) + 1) for c in itertools.combinations(map(vx.tstr, vals), k)
                   if tuple(sorted(c)) not in real]
        print('   not realisable:', missing)
print('copoints of 2:', len(TM.copoints(TWO)), '; sequent tests 2 -> 2:', len(TM.sequent_tests(TWO, TWO)))
