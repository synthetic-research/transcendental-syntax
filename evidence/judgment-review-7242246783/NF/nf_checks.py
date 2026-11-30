"""Agent NF, check C1-C3: B_rec clauses, NF_int, the normalisation lemma (diagram bijection),
and the verdicts of readings (i), (ii) and P_ext on the zoo. Run: python3 -I nf_checks.py"""
import os
import sys
import time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from nf_engine import (brec_report, nf_int, raw_pole, ext_pole, collapse_check, cstr, sstr,
                       tvars)
from nf_zoo import MEMBERS, tests, closed_inputs

VB = int(sys.argv[1]) if len(sys.argv) > 1 else 8
L = VB + 1
t0 = time.time()

print('== C1. B_rec clauses and NF_int (truncated at %d vertices) ==' % L)
NFS = {}
for name, (f, TY, K) in MEMBERS.items():
    rep = brec_report(f, K)
    stars, prov, ov, ports = nf_int(f, K, L)
    blanks = sum(1 for s in stars if not s)
    iface = [s for s in stars if s]
    internal_left = [s for s in iface if any(r[1] in K for r in s)]
    NFS[name] = (stars, prov, ov, ports)
    print('%-12s %s' % (name, cstr(f)))
    print('   clauses: %s' % ' '.join('%s=%s' % (k, 'y' if v else 'n') for k, v in sorted(rep.items())))
    print('   NF_int: %d stars (%d interface, %d blank, %d with internal rays), overflow=%s'
          % (len(stars), len(iface), blanks, len(internal_left), ov))
    shown = sorted(iface, key=lambda s: len(sstr(s)))[:5]
    print('   first:', ' + '.join(sstr(s) for s in shown) if shown else '(none)')

print()
print('== C2. The normalisation lemma: diagram bijection f+T <-> NF_int(f)+T (VB=%d) ==' % VB)
tot_ok = tot = 0
for name, (f, TY, K) in MEMBERS.items():
    stars, prov, ov, ports = NFS[name]
    rep = brec_report(f, K)
    has_iface = any(s for s in stars)
    ghost = frozenset() if has_iface else frozenset(ports)
    bad = []
    nraw = nnf = 0
    for tn, T in tests(TY):
        r, n, ok, det = collapse_check(f, T, TY, K, VB, stars, prov, ghost=ghost)
        nraw += r
        nnf += n
        tot += 1
        tot_ok += ok
        if not ok:
            bad.append((tn, det))
    print('%-12s S6=%s S7=%s ghost=%s: %d tests, raw diagrams %d, NF diagrams %d, mismatches %d'
          % (name, rep['S6'], rep['S7'], bool(ghost), len(tests(TY)), nraw, nnf, len(bad)))
    for tn, det in bad[:4]:
        print('      mismatch at %s: %s' % (tn, det))
print('   total: %d/%d tests with an exact bijection' % (tot_ok, tot))

print()
print('== C3. Verdicts: (i) trace, (ii) interface, P_ext (NF_int then trace pole) ==')
print('   VB=%d for diagrams; NF truncated at %d vertices; "?" = some diagram reached VB.' % (VB, L))
print('   ext = P_ext with R_c+\'s inferred split; extB = P_ext with one labelled bundle (GC).')


def exact(r):
    """A raw verdict is exact when no diagram reached VB, or when it fails with >= 2 classes
    found (more diagrams only add classes), or on a universe failure."""
    return (not r.universe) or (not r.overflow) or len(r.classes) >= 2


DET = [m for m in MEMBERS if brec_report(MEMBERS[m][0], MEMBERS[m][2])['S3']]
summ = {k: [] for k in ('F1', 'F1bad', 'P1', 'P1bad', 'P1inexact', 'F3', 'F3bad', 'F3inexact',
                        'diff', 'F2bad', 'B', 'Bbad')}
for name, (f, TY, K) in MEMBERS.items():
    stars, prov, ov, ports = NFS[name]
    has_iface = any(s for s in stars)
    ghost = frozenset() if has_iface else frozenset(ports)
    det = name in DET
    print('%s%s' % (name, '' if det else '   (not determinate: S3 fails)'))
    for tn, T in tests(TY):
        ri = raw_pole(f, T, TY, K, VB, 'i')
        rii = raw_pole(f, T, TY, K, VB, 'ii')
        re = ext_pole(stars, T, TY, VB, ghost=ghost)
        reb = ext_pole(stars, T, TY, VB, ghost=ghost, bundle=True)
        ci = closed_inputs(T)
        print('    %-18s (i)%-10s (ii)%-10s ext %-12s extB %-10s%s'
              % (tn, ri.tag(), rii.tag(), re.tag(), reb.tag(), '  closed inputs' if ci else ''))
        summ['B'].append(1)
        if reb.passes != rii.passes:
            summ['Bbad'].append((name, tn, rii.tag(), reb.tag()))
        if not det:
            continue
        if ri.passes and exact(ri):
            summ['F1'].append(1)
            if not re.passes:
                summ['F1bad'].append((name, tn))
        summ['P1'].append(1)
        if re.passes != rii.passes:
            (summ['P1bad'] if exact(rii) else summ['P1inexact']).append(
                (name, tn, rii.tag(), re.tag()))
        if ci:
            summ['F3'].append(1)
            if re.passes != ri.passes:
                (summ['F3bad'] if exact(ri) else summ['F3inexact']).append(
                    (name, tn, ri.tag(), re.tag()))
        if re.passes != ri.passes and exact(ri):
            summ['diff'].append((name, tn, ri.tag(), rii.tag(), re.tag(),
                                 len(ri.classes), len(rii.classes)))
            # (F2): P_ext pass and (i) fail => one (ii)-class, >= 2 (i)-classes, inputs not all closed
            if not (re.passes and len(rii.classes) == 1 and len(ri.classes) >= 2 and not ci):
                summ['F2bad'].append((name, tn))

print()
print('== Summary (determinate members: %s) ==' % ', '.join(DET))
print('(F1) (i) passes, exactly => P_ext passes: %d cases, %d violations'
      % (len(summ['F1']), len(summ['F1bad'])))
for d in summ['F1bad']:
    print('      ', d)
print('(E2) P_ext = (ii): %d cases, %d exact disagreements, %d disagreements at the bound'
      % (len(summ['P1']), len(summ['P1bad']), len(summ['P1inexact'])))
for d in summ['P1bad'] + summ['P1inexact']:
    print('      ', d)
print('(F3) every -i ray of T closed => P_ext = (i): %d cases, %d exact disagreements, %d at the bound'
      % (len(summ['F3']), len(summ['F3bad']), len(summ['F3inexact'])))
for d in summ['F3bad'] + summ['F3inexact']:
    print('      ', d)
print('(F2) exact differences between P_ext and (i): %d; violating the shape of (F2): %d'
      % (len(summ['diff']), len(summ['F2bad'])))
for d in summ['diff']:
    print('      %-12s %-20s (i)%-10s (ii)%-10s ext %-10s #(i)=%d #(ii)=%d' % d)
print('All members, P_ext with one labelled bundle = (ii): %d cases, %d disagreements'
      % (len(summ['B']), len(summ['Bbad'])))
for d in summ['Bbad']:
    print('      ', d)
print('time %.1fs' % (time.time() - t0))
