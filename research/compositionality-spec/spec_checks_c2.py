"""Agent SPEC: section C (the split of T1/T2) with a cap on matchings and progress output.

Same random generator and predictions as spec_checks.section_C, but every execution is capped
(max_matchings) so that a single trial cannot run for minutes; a capped execution counts as not
finite and its trial is skipped. Run: python3 -I spec_checks_c2.py SEED TRIALS NMAX CAP
"""
import collections
import os
import random
import sys
import time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from spec_checks import *  # noqa
import check_A_examples  # noqa


def run(seed, trials, nmax, cap):
    print('== C2: the split on random star bracketings (unary, colours a and c), seed %d, %d trials, '
          'bound %d, max_matchings %d' % (seed, trials, nmax, cap))
    sys.stdout.flush()
    rng = random.Random(seed)
    tab = collections.Counter()
    fails = []
    t0 = time.time()
    for t in range(trials):
        psi = rand_module(rng, ['a', 'c'], k=3)
        psi2 = rand_module(rng, ['a', 'c'], k=2, nstars=(1, 2))
        ex = Execution(psi, nmax, max_matchings=cap)
        if not ex.probably_finite():
            tab['skipped'] += 1
            continue
        U = Execution(list(psi2) + list(psi), nmax, max_matchings=cap)
        S_ = Execution(list(psi2) + ex.as_constellation(), nmax, max_matchings=cap)
        if not finite(U, S_):
            tab['skipped'] += 1
            continue
        cond = check_A_examples.conditions(psi, psi2, ex)
        eu, es = ents(U), ents(S_)
        tab['kept'] += 1
        sep, l1, l2 = cond['Sep'], cond['L1'], cond['L2']
        if l1 and l2:
            tab['L1&L2'] += 1
            ok = set(es) <= set(eu)
            tab['L1&L2: E_S subset E_U'] += ok
            if not ok:
                fails.append(('L1&L2 but E_S not in E_U', psi, psi2))
            okc = all(es[e] <= eu.get(e, 0) for e in es)
            tab['L1&L2 (finite, so rigid): |S_e| <= |U_e|'] += okc
            if not okc:
                fails.append(('L1&L2, finite, but |S_e| > |U_e|', psi, psi2))
        if sep:
            tab['Sep'] += 1
            ok = set(eu) <= set(es)
            tab['Sep: E_U subset E_S'] += ok
            if not ok:
                fails.append(('Sep but E_U not in E_S', psi, psi2))
            okc = all(eu[e] <= es.get(e, 0) for e in eu)
            tab['Sep: |U_e| <= |S_e|'] += okc
            if not okc:
                fails.append(('Sep but |U_e| > |S_e|', psi, psi2))
        if sep and l1 and l2:
            tab['all three'] += 1
            tab['all three (finite): equal counts'] += (eu == es)
            if eu != es:
                fails.append(('all three, finite, but counts differ', psi, psi2))
        if set(eu) != set(es):
            tab['sets differ'] += 1
            if not set(eu) <= set(es):
                tab['  some union-only entry'] += 1
                tab['  ... and Sep fails'] += (not sep)
            if not set(es) <= set(eu):
                tab['  some staged-only entry'] += 1
                tab['  ... and L1 or L2 fails'] += (not (l1 and l2))
        if (t + 1) % 50 == 0:
            print('   ... %d trials, %d kept, %.0f s' % (t + 1, tab['kept'], time.time() - t0))
            sys.stdout.flush()
    for k in ['skipped', 'kept', 'L1&L2', 'L1&L2: E_S subset E_U', 'L1&L2 (finite, so rigid): |S_e| <= |U_e|',
              'Sep', 'Sep: E_U subset E_S', 'Sep: |U_e| <= |S_e|', 'all three',
              'all three (finite): equal counts', 'sets differ', '  some union-only entry',
              '  ... and Sep fails', '  some staged-only entry', '  ... and L1 or L2 fails']:
        print('   %-44s %d' % (k, tab[k]))
    for f in fails[:5]:
        print('   FAIL', f[0], ' + '.join(show_star([r[0] for r in s]) for s in f[1]), '|',
              ' + '.join(show_star([r[0] for r in s]) for s in f[2]))
    print('   prediction failures:', len(fails))
    print('   (%.0f s)' % (time.time() - t0))
    sys.stdout.flush()


if __name__ == '__main__':
    seed, trials, nmax, cap = (int(a) for a in sys.argv[1:5])
    run(seed, trials, nmax, cap)
