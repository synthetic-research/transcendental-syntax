"""FS task 3: the members' executions on the closed inputs s^n(z), n <= 6 (and to 12 for the class
counts), against the tests the regime uses at N under convention (b): the closed point [-i(s^n z)]
with each co-point of the output type (the empty test, eps, the exhaustive splits), and the closed
graph probes [-i(s^n z)] + [+o(d)].

For each case: E1's correct saturated diagrams (RJ's anchored vh loop, exact without overflow), as a
path of star names; the number of trace-shadow classes (vh's own count); the observed output, read
off the diagram's unifier (vh.actualise for the empty test; the consumer's binding for eps; the
alternative linked for a split); E2 (RE's engine) and E3 (VR's executor) as cross-checks.  The
reference functions are compared only in the last column.
"""
import os
import sys
import time
sys.dont_write_bytecode = True
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fslib import *  # noqa: F401,F403

t0 = time.time()
# a second presentation of doubling inside the slice's universe (one -o bundle, even splits at i)
DBL2 = [((+1, 'i', y), (-1, 'm', y)),
        ((+1, 'm', ZERO), (-1, 'k', PAIR(ZERO, ZERO))),
        ((+1, 'm', num(1)), (-1, 'k', PAIR(ZERO, num(2)))),
        ((+1, 'm', S(y, 2)), (-1, 'k', PAIR(y, num(4)))),
        ((+1, 'k', PAIR(ZERO, x)), (-1, 'o', x)),
        ((+1, 'k', PAIR(S(y), x)), (-1, 'k', PAIR(y, S(x, 2))))]
TY_DBL2 = {'i': NAT, 'm': NAT, 'o': NAT, 'k': Prod(NAT, NAT)}

CASES = [('PAR', PAR, TY_PAR, TWO, ['p1', 'p2', 'p3', 'p4'], lambda n: parity_ref(n)),
         ('DBL', DBL, TY_DBL, NAT, ['d1', 'd2', 'd3'], lambda n: num(2 * n))]


def observed(res, M, T, cname):
    """the output the diagram shows, read off its unifier."""
    outs = []
    for d in res['diagrams']:
        if cname == '0':
            rays = [r for r in d['act'] if r[0] == 'ray']
            outs.append('act=[%s]' % ', '.join('%s%s(%s)' % ('+' if r[1] > 0 else '-', r[2], vh_tstr(r[3]))
                                                for r in rays))
        elif cname == 'eps':
            g = [g for g in d['binds'] if any('o' in RE.rstr(r) for r in T[g - len(M)])]
            outs.append('w=%s' % (d['binds'][g[0]][0] if g else '?'))
        else:
            alts = [g for g in d['verts'] if g >= len(M) and T[g - len(M)] and T[g - len(M)][0][1] == 'o']
            outs.append('alt=%s' % ','.join(RE.rstr(T[g - len(M)][0]) for g in alts))
    return '; '.join(outs) if outs else 'none'


for name, M, TY, Bsort, names, ref in CASES:
    print('=' * 100)
    print('%s: %s' % (name, RE.cstr(M)))
    print('   sites %s' % sorted(TY))
    for n in range(7):
        print(' n = %d' % n)
        for cname, C in copoints(Bsort):
            T = point(num(n)) + C
            r1 = e1(M, TY, T, VB=n + 7)
            path = path_names(r1, M, T, names)
            obs = observed(r1, M, T, cname)
            r2 = e2(M, TY, T, VB=n + 7)
            v3 = e3_verdict(M, T, VB=n + 6)
            act2 = '; '.join(RE.cstr([a]) for a in r2['acts']) if cname == '0' else ''
            print('   [-i(%d)] + %-8s E1: %d diagram(s), %d class(es), ovf %s | %s | %s'
                  % (n, cname, r1['n'], r1['classes'], r1['ovf'], ' / '.join(path), obs))
            print('   %-22s E2: %d diagram(s), %d class(es), ovf %s, U_c^rec %s %s | E3: %s'
                  % ('', r2['n'], r2['classes'], r2['ovf'], r2['universe'][0], act2, v3[0]))
        # the closed graph probes: which d pass
        passing = []
        for d in probes(Bsort, 2 * 6 + 2):
            v, _ = fs_verdict(M, TY, point(num(n)) + [((+1, 'o', d),)], VB=n + 7)
            if v.startswith('pass'):
                passing.append(RE.tstr(d) + ('' if v == 'pass' else '?'))
        print('   probes [-i(%d)] + [+o(d)] passing: {%s}   reference value: %s'
              % (n, ', '.join(passing), RE.tstr(ref(n))))
    # class counts on more inputs, all co-points, exact
    bad = 0
    tot = 0
    for n in range(13):
        for cname, C in copoints(Bsort):
            r1 = e1(M, TY, point(num(n)) + C, VB=n + 7)
            tot += 1
            bad += not (r1['classes'] == 1 and not r1['ovf'] and r1['n'] == 1)
    print('   n <= 12, every co-point: %d tests, %d without exactly one diagram and one class, exact' % (tot, bad))

print('=' * 100)
print('The unanchored vh loop (vh.diagrams from every star): correct saturated diagrams found, those')
print('with the point, and overflow (generic chains), at VB = n + 4, against [-i(n)] + eps')
for name, M, TY, Bsort, names, ref in CASES:
    row = []
    for n in range(5):
        T = point(num(n)) + copoints(Bsort)[1][1]
        tot, withpt, ovf = e1_unanchored(M, TY, T, n + 4)
        row.append('n=%d: %d/%d%s' % (n, tot, withpt, ' ovf' if ovf else ''))
    print('   %s  %s' % (name, '  '.join(row)))

print('=' * 100)
print('DBL2, a second presentation of doubling in the slice universe:', RE.cstr(DBL2))
print('   shape %s, det %s, disj %s, exh %s, SCT %s' % (RE.shape_check(DBL2, TY_DBL2) or 'B_rec',
      RE.determinate(DBL2), RE.disjoint(DBL2), RE.exhaustive_sites(DBL2, TY_DBL2), RE.sct(DBL2)[0]))
outs = []
for n in range(7):
    r1 = e1(DBL2, TY_DBL2, point(num(n)), VB=n + 8)
    acts = [vh_tstr(rr[3]) for d in r1['diagrams'] for rr in d['act'] if rr[0] == 'ray']
    outs.append('%d:%s(%d cls)' % (n, ','.join(acts), r1['classes']))
print('   Ex(DBL2 + [-i(n)]) actualised, n <= 6:', '  '.join(outs))
print('time %.1fs' % (time.time() - t0))
