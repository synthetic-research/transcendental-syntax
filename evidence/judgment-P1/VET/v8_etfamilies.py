"""VET: ET's own test families (e1's candidates and sequent tests, et.observers batteries, e5's
Resolution B pairs) run through my executor vx.py, from copies in etcopy/ (unmodified).  Every verdict
is computed twice: ET's p_vta (vta.py) and mine; disagreements are counted."""
import os
import sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(HERE, 'etcopy'))
import vx  # noqa: E402
import vxbridge as br  # noqa: E402
import et  # noqa: E402
import e1_ra  # noqa: E402
from et import ONE, ZERO, TWO, THREE, Sum, Prod  # noqa: E402

st = {'membership_cands': 0, 'membership_disagree': 0, 'verdicts': 0, 'verdict_disagree': 0,
      'observer_verdicts': 0, 'observer_disagree': 0}
ex = []
TYPES = [ZERO, ONE, TWO, Sum(ONE, ZERO), Prod(ZERO, TWO), Sum(TWO, ZERO)]
for A in TYPES:
    for B in TYPES:
        maxk = 2 if len(et.values(A)) * len(et.values(B)) > 4 else 3
        cands = e1_ra.candidates(A, B, maxk=maxk)
        tests = e1_ra.sequent_tests(A, B)
        TY = {'p': A, 'q': B}
        TYv = br.TY_vx(TY)
        for f in cands:
            st['membership_cands'] += 1
            m_et = True
            m_vx = True
            for T in tests:
                a = et.p_vta(f, T, TY)
                b = vx.verdict(br.X_vx(f), br.X_vx(T), TYv) == 'pass'
                st['verdicts'] += 1
                if a != b:
                    st['verdict_disagree'] += 1
                    if len(ex) < 5:
                        ex.append((vx.cstr(br.X_vx(f)), vx.cstr(br.X_vx(T)), a, b))
                m_et &= a
                m_vx &= b
            st['membership_disagree'] += m_et != m_vx
# et.observers batteries on RA arrows at a few pairs (input-anchored and not)
for A, B in [(TWO, TWO), (ONE, TWO), (Sum(ONE, ZERO), TWO), (ZERO, TWO), (TWO, Sum(ONE, ZERO))]:
    TY = {'p': A, 'q': B}
    TYv = br.TY_vx(TY)
    for f in e1_ra.candidates(A, B, maxk=2)[:60]:
        for T, anch in et.observers(A, B):
            st['observer_verdicts'] += 1
            a = et.p_vta(f, T, TY)
            b = vx.verdict(br.X_vx(f), br.X_vx(T), TYv) == 'pass'
            if a != b:
                st['observer_disagree'] += 1
                if len(ex) < 10:
                    ex.append(('obs', vx.cstr(br.X_vx(f)), vx.cstr(br.X_vx(T)), a, b))
print(st)
print('engine counters (ET):', et.stats_line())
for e in ex:
    print('  ', e)

print('vx verdict counters (overflow counted apart):', vx.STATS)
