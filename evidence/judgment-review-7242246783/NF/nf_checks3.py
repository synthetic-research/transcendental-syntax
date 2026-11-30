"""Agent NF, checks C10-C12: random interface tests (readings (i), (ii) and P_ext; the
normalisation lemma), the phantom ports, and the normalisation lemma beyond B_rec's shape.
Run: python3 -I nf_checks3.py"""
import os
import random
import sys
import time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from nf_engine import (V, Z, S, A_, B_, num, nf_int, raw_pole, ext_pole, collapse_check, cstr,
                       sstr, tvars, brec_report)
from nf_zoo import MEMBERS, pl, mi, st, x, y, w, xb, yb, wb, TY_NB, TY_BB, closed_inputs

t0 = time.time()
VB = 7
L = 9
random.seed(30112026)


def exact(r):
    return (not r.universe) or (not r.overflow) or len(r.classes) >= 2


def pool(sort):
    if sort == 'B':
        return [A_, B_, V('u', 'B'), V('u2', 'B')]
    return [Z, num(1), num(2), num(3), V('u', 'N'), S(V('u', 'N')), V('u2', 'N')]


def rand_test(TY):
    stars = []
    for _ in range(random.randint(1, 3)):
        r = random.random()
        if r < 0.1:
            stars.append(st())
            continue
        rays = []
        for _ in range(random.choice([1, 1, 1, 2])):
            site = random.choice(['i', 'o'])
            sign = -1 if site == 'i' else +1
            if random.random() < 0.1:
                sign = -sign
            rays.append((sign, site, random.choice(pool(TY[site]))))
        if len({(r[1], r[0]) for r in rays}) < len(rays):
            continue
        stars.append(tuple(rays))
    return stars


NAMES = ['is-even', 'rec-const-a', "Phi'", 'const-a', 'Fold(N,0,s)', 'D3', 'id_N', 'cyc', 'div',
         'stuck', 'dom0']
stats = {'n': 0, 'E2': 0, 'E2bad': [], 'E2bound': 0, 'F1': 0, 'F1bad': [], 'F3': 0, 'F3bad': [],
         'F3bound': 0, 'diff': 0, 'F2bad': [], 'NL': 0, 'NLbad': [], 'uni': 0}
print('== C10. Random interface tests (VB=%d, NF truncated at %d) ==' % (VB, L))
for name in NAMES:
    f, TY, K = MEMBERS[name]
    stars, prov, ov, ports = nf_int(f, K, L)
    ghost = frozenset() if any(s for s in stars) else frozenset(ports)
    seen = 0
    tries = 0
    while seen < 45 and tries < 400:
        tries += 1
        T = rand_test(TY)
        ri = raw_pole(f, T, TY, K, VB, 'i')
        rii = raw_pole(f, T, TY, K, VB, 'ii')
        re = ext_pole(stars, T, TY, VB, ghost=ghost)
        seen += 1
        stats['n'] += 1
        stats['uni'] += (not rii.universe)
        if re.passes != rii.passes:
            if exact(rii) and (exact(re)):
                stats['E2bad'].append((name, cstr(T), rii.tag(), re.tag()))
            else:
                stats['E2bound'] += 1
        stats['E2'] += 1
        if ri.passes and exact(ri):
            stats['F1'] += 1
            if not re.passes:
                stats['F1bad'].append((name, cstr(T), ri.tag(), re.tag()))
        if closed_inputs(T):
            stats['F3'] += 1
            if re.passes != ri.passes:
                if exact(ri):
                    stats['F3bad'].append((name, cstr(T), ri.tag(), re.tag()))
                else:
                    stats['F3bound'] += 1
        if re.passes != ri.passes and exact(ri):
            stats['diff'] += 1
            if not (re.passes and len(rii.classes) == 1 and len(ri.classes) >= 2
                    and not closed_inputs(T)):
                stats['F2bad'].append((name, cstr(T), ri.tag(), rii.tag(), re.tag()))
        if seen <= 12:
            r, n, ok, det = collapse_check(f, T, TY, K, VB, stars, prov, ghost=ghost)
            stats['NL'] += 1
            if not ok:
                stats['NLbad'].append((name, cstr(T), det))
print('tests: %d (universe failures under (ii): %d)' % (stats['n'], stats['uni']))
print('(E2) P_ext = (ii): %d cases; exact disagreements %d; at the bound %d'
      % (stats['E2'], len(stats['E2bad']), stats['E2bound']))
for d in stats['E2bad'][:6]:
    print('      ', d)
print('(F1) (i) passes exactly => P_ext passes: %d cases, %d violations' % (stats['F1'], len(stats['F1bad'])))
for d in stats['F1bad'][:6]:
    print('      ', d)
print('(F3) all -i rays closed => P_ext = (i): %d cases, %d exact disagreements, %d at the bound'
      % (stats['F3'], len(stats['F3bad']), stats['F3bound']))
for d in stats['F3bad'][:6]:
    print('      ', d)
print('(F2) exact differences P_ext vs (i): %d; of the wrong shape: %d' % (stats['diff'], len(stats['F2bad'])))
for d in stats['F2bad'][:6]:
    print('      ', d)
print('(NL) diagram bijection on %d random tests: %d mismatches' % (stats['NL'], len(stats['NLbad'])))
for d in stats['NLbad'][:4]:
    print('      ', d)

# split-point tests: a test split at o whose alternatives carry closed points
print()
print('Split-point tests (a test split at o whose alternatives carry closed input points):')
for name in ('is-even', 'rec-const-a', "Phi'"):
    f, TY, K = MEMBERS[name]
    stars = nf_int(f, K, L)[0]
    for T in ([st(mi('i', Z), pl('o', A_)), st(mi('i', num(1)), pl('o', B_))],
              [st(mi('i', num(2)), pl('o', A_)), st(mi('i', num(3)), pl('o', B_)), st(mi('i', Z))],
              [st(mi('i', Z), pl('o', A_)), st(mi('i', num(3)), pl('o', B_)), st()]):
        ri = raw_pole(f, T, TY, K, VB, 'i')
        rii = raw_pole(f, T, TY, K, VB, 'ii')
        re = ext_pole(stars, T, TY, VB)
        print('   %-12s %-48s (i)%-10s (ii)%-10s ext %s' % (name, cstr(T), ri.tag(), rii.tag(), re.tag()))

# ------------------------------------------------------------------ phantom ports ------------
print()
print('== C11. Ghost ports in H3_c ==')
f, TY, K = MEMBERS['dom0']
stars, prov, ov, ports = nf_int(f, K, L)
for T in ([st(mi('i', Z)), st(mi('i', num(1))), st()], [st(pl('o', A_)), st(pl('o', B_)), st()]):
    print('   dom0 against %-30s (ii) %-10s P_ext, ports in saturation only: %-8s ports also in H3_c: %s'
          % (cstr(T), raw_pole(f, T, TY, K, VB, 'ii').tag(),
             ext_pole(stars, T, TY, VB, ghost=frozenset(ports), phantom_h3c=False).tag(),
             ext_pole(stars, T, TY, VB, ghost=frozenset(ports)).tag()))

# ------------------------------------------------------------------ beyond B_rec -------------
print()
print('== C12. The normalisation lemma beyond B_rec ==')
orphan = [st(pl('i', x), mi('o', A_)), st(pl('k', x), mi('o', B_))]
deadend = [st(pl('i', Z), mi('o', A_)), st(pl('i', S(x)), mi('k', x))]
k_, m_ = 'k', 'm'
lolli = [st(pl('i', xb), mi('o', xb), mi('m', xb)), st(pl('k', yb), mi('k', yb), pl('m', yb))]
TYl = {'i': 'B', 'o': 'B', 'k': 'B', 'm': 'B'}
cases = [('orphan', orphan, TY_NB, ['k']), ('dead end', deadend, TY_NB, ['k']),
         ('lollipop', lolli, TYl, ['k', 'm'])]
for nm, f, TY, K in cases:
    stars, prov, ov, ports = nf_int(f, K, L)
    print('%s: %s   clauses %s' % (nm, cstr(f), brec_report(f, K)))
    print('   NF_int: %s%s' % (' + '.join(sstr(s) for s in stars[:4]), ' + ...' if len(stars) > 4 else ''))
    bad = 0
    tot = 0
    for _ in range(25):
        T = rand_test(TY)
        r, n, ok, det = collapse_check(f, T, TY, K, VB, stars, prov, ghost=frozenset(ports))
        tot += 1
        bad += not ok
    print('   bijection f+T <-> NF_int(f)+T (ports as ghosts) on %d random tests: %d mismatches' % (tot, bad))
    for T in ([st(mi('i', A_ if TY['i'] == 'B' else Z)), st(pl('o', wb))],
              [st(mi('i', xb if TY['i'] == 'B' else x)), st(pl('o', wb))]):
        print('   against %-24s (i) %-10s P_ext %s' % (cstr(T), raw_pole(f, T, TY, K, VB, 'i').tag(),
                                                     ext_pole(stars, T, TY, VB, ghost=frozenset(ports)).tag()))
print('time %.1fs' % (time.time() - t0))
