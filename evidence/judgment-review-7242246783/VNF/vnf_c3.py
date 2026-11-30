"""VNF check 3: NF-2 (P_ext = (ii)) and NF-3 (what P_ext forgets) on a sample of determinate
B_rec members with both ports, against a fixed battery and seeded random interface tests.
Run: python3 -I vnf_c3.py [VB] [random tests per member]"""
import os
import random
import sys
import time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from vnf_engine import C, cstr, nf_int, p_ext, raw_pole, parse_term, tvars
from vnf_zoo import Z, TS

t0 = time.time()
random.seed(20261130)
VB = int(sys.argv[1]) if len(sys.argv) > 1 else 7
NRAND = int(sys.argv[2]) if len(sys.argv) > 2 else 20
SORT = {'is-even': ('N', '2'), 'is-even_E': ('N', '2'), 'rec-const-a': ('N', '2'),
        "Phi'": ('N', '2'), 'Psi': ('N', '2'), 'const-a': ('N', '2'), 'D1': ('N', 'N'),
        'D3': ('N', 'N'), 'Fold(N,0,s)': ('N', 'N'), 'id_N': ('N', 'N'), 'div': ('N', '2'),
        'stuck': ('N', '2'), 'partial': ('N', '2'), 'dom0': ('N', '2'), 'deadend': ('N', '2'),
        'cyc': ('2', '2')}
POOL = {'N': ['0', '1', '2', '3', 'u', 's(u)', 'u2'], '2': ['a', 'b', 'u', 'u2']}


def battery(si, so):
    pts = POOL[si][:4] + ['v', 's(v)'] if si == 'N' else ['a', 'b', 'v']
    cps = {'0': [], 'eps': ['[+o(w)]'],
           'split': ['[+o(0)]', '[+o(s(w))]'] if so == 'N' else ['[+o(a)]', '[+o(b)]']}
    out = []
    for p in pts:
        for cp in cps.values():
            out.append(['[-i(%s)]' % p] + cp)
        out.append(['[-i(%s)]' % p, '[]'])
    for cp in cps.values():
        out.append(cp)
    out.append(['[+o(%s)]' % ('2' if so == 'N' else 'a')])
    out.append(['[]'])
    if si == so:
        out.append(['[-i(x), +o(x)]'])
    return out


def rand_test(si, so):
    stars = []
    for _ in range(random.randint(1, 3)):
        if random.random() < 0.1:
            stars.append('[]')
            continue
        rays = []
        for _ in range(random.choice([1, 1, 1, 2])):
            site = random.choice(['i', 'o'])
            sign = '-' if site == 'i' else '+'
            if random.random() < 0.15:
                sign = '+' if sign == '-' else '-'
            rays.append('%s%s(%s)' % (sign, site, random.choice(POOL[si if site == 'i' else so])))
        stars.append('[' + ', '.join(rays) + ']')
    return stars


def closed_inputs(T):
    neg = [r for s in T for r in s if r[0] < 0 and r[1] == 'i']
    return bool(neg) and all(not tvars(r[2]) for r in neg)


st = {'n': 0, 'E2': 0, 'E2bad': [], 'E2bound': 0, 'F1': 0, 'F1bad': [], 'F3': 0, 'F3bad': [],
      'F3bound': 0, 'diff': 0, 'F2bad': [], 'uni': 0}
for name, (si, so) in SORT.items():
    f, K = Z[name]
    NF = nf_int(f, K, TS, 10)[0]
    tests = battery(si, so) + [rand_test(si, so) for _ in range(NRAND)]
    for Ts in tests:
        T = C(*Ts)
        vi = raw_pole(f, K, T, TS, VB, 'i')
        vii = raw_pole(f, K, T, TS, VB, 'ii')
        ve = p_ext(f, K, T, TS, VB, 10, NF=NF)
        st['n'] += 1
        st['uni'] += not vii.universe
        if ve.passes != vii.passes:
            if vii.exact and ve.exact:
                st['E2bad'].append((name, cstr(T), vii.tag(), ve.tag()))
            else:
                st['E2bound'] += 1; print('      at the bound (NF-2):', name, cstr(T), vii.tag(), ve.tag())
        st['E2'] += 1
        if vi.passes and vi.exact:
            st['F1'] += 1
            if not ve.passes:
                st['F1bad'].append((name, cstr(T), vi.tag(), ve.tag()))
        if closed_inputs(T):
            st['F3'] += 1
            same = vi.passes == ve.passes == vii.passes
            if not same:
                if vi.exact and ve.exact and vii.exact:
                    st['F3bad'].append((name, cstr(T), vi.tag(), vii.tag(), ve.tag()))
                else:
                    st['F3bound'] += 1; print('      at the bound (NF-3(3)):', name, cstr(T), vi.tag(), vii.tag(), ve.tag())
        if ve.passes and ve.exact and not vi.passes and vi.exact:
            st['diff'] += 1
            ok = (vi.universe and len(vi.classes) >= 2 and len(vii.classes) == 1 and
                  not closed_inputs(T))
            if not ok:
                st['F2bad'].append((name, cstr(T), vi.tag(), vii.tag(), ve.tag()))
    print('   %-12s done, %d tests so far' % (name, st['n']))

print('== NF-2 and NF-3 on %d member-test pairs (raw VB %d, NF_int truncated at 10 vertices) ==' % (st['n'], VB))
print('   tests outside U_c^rec: %d' % st['uni'])
print('   NF-2, P_ext = (ii): %d pairs, %d exact disagreements, %d undecided at the bound' % (
    st['E2'], len(st['E2bad']), st['E2bound']))
for r in st['E2bad'][:10]:
    print('      ', r)
print('   NF-3(1), (i) passes exactly => P_ext passes: %d pairs, %d violations' % (st['F1'], len(st['F1bad'])))
for r in st['F1bad'][:10]:
    print('      ', r)
print('   NF-3(3), closed -i payloads => (i) = (ii) = P_ext: %d pairs, %d exact violations, %d at the bound' % (
    st['F3'], len(st['F3bad']), st['F3bound']))
for r in st['F3bad'][:10]:
    print('      ', r)
print('   NF-3(2), exact differences P_ext pass / (i) fail: %d, of the wrong shape %d' % (st['diff'], len(st['F2bad'])))
for r in st['F2bad'][:10]:
    print('      ', r)
print('time %.1fs' % (time.time() - t0))
