"""VNF check 1: NF_int on the records' examples; X1 (multiplicity); X2 (ports); the dead end
and VR's orphan under stepwise execution.  Run: python3 -I vnf_c1.py"""
import os
import sys
import time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from vnf_engine import (C, cstr, sstr, nf_int, ports, brec, p_ext, p_trace, raw_pole, prune,
                        family_key, star_key)
from vnf_zoo import Z, TS

t0 = time.time()
print('== 1. NF_int on the examples (K-diagrams up to 9 vertices) ==')
for name in ['is-even', 'is-even_E', 'rec-const-a', 'const-a', "Phi'", 'Psi', 'id_N',
             'Fold(N,0,s)', 'D1', 'cyc', 'div', 'stuck', 'dom0', 'deadend', 'nohead', 'notail']:
    f, K = Z[name]
    NF, codes, sizes, ov, nauto = nf_int(f, K, TS, 9)
    nb = sum(1 for s in NF if not s)
    print('%-12s B_rec %s  ports %s' % (name, ''.join(k for k, v in brec(f, K).items() if v),
                                         sorted(ports(f, K))))
    print('   NF_int: %d stars (%d blank), overflow %s, max automorphisms %d' %
          (len(NF), nb, ov, max(nauto) if nauto else 0))
    shown = [s for s in NF if s][:6]
    print('   first: ' + cstr(shown) + (' + %d blank' % nb if nb else ''))

print()
print("== 2. NF_int(Phi') = Psi literally, as indexed families ==")
NFp = nf_int(*Z["Phi'"], TS, 9)[0]
print('   equal up to renaming and order:', family_key(NFp) == family_key(Z['Psi'][0]))

print()
print('== 3. X1, multiplicity: cyc = [+i(x), -o(x)] + [+k(y), -k(y)] against [-i(a)] + [+o(b)] ==')
f, K = Z['cyc']
T = C('[-i(a)]', '[+o(b)]')
for VB in (6, 8):
    NF = nf_int(f, K, TS, VB)[0]
    as_set = []
    for s in NF:
        if star_key(s) not in [star_key(t) for t in as_set]:
            as_set.append(s)
    vi = raw_pole(f, K, T, TS, VB, 'i')
    vii = raw_pole(f, K, T, TS, VB, 'ii')
    ve = p_ext(f, K, T, TS, VB, VB, NF=NF)
    vs = p_ext(f, K, T, TS, VB, VB, NF=as_set)
    prim = [s for s in NF if s][:1] + [()]           # only the primitive cycle kept
    vp = p_ext(f, K, T, TS, VB, VB, NF=prim)
    print('   VB %d: |NF| = %d (%d blank); (i) %s  (ii) %s  P_ext family %s  P_ext set %s'
          '  P_ext primitive-only %s' % (VB, len(NF), sum(1 for s in NF if not s), vi.tag(),
                                          vii.tag(), ve.tag(), vs.tag(), vp.tag()))

print()
print('== 4. X2, ports: dom0 = [+i(x), -k(s(x))] + [+k(0), -o(a)] (empty domain) ==')
f, K = Z['dom0']
NF = nf_int(f, K, TS, 9)[0]
print('   NF_int(dom0) =', cstr(NF), ' ports', sorted(ports(f, K)))
for Ts in (['[-i(0)]'], ['[+o(a)]'], ['[-i(x)]', '[+o(w)]'], ['[-i(0)]', '[-i(1)]', '[]'],
           ['[+o(a)]', '[+o(b)]', '[]']):
    T = C(*Ts)
    vi = raw_pole(f, K, T, TS, 8, 'i')
    vii = raw_pole(f, K, T, TS, 8, 'ii')
    no = p_trace([NF, T], TS, 8)
    sat = p_trace([NF, T], TS, 8, ghosts=ports(f, K))
    both = p_ext(f, K, T, TS, 8, 9)
    print('   %-26s (i) %-12s (ii) %-12s P_ext: no ports %-10s saturation only %-12s'
          ' saturation + H3_c %s' % (cstr(T), vi.tag(), vii.tag(), no.tag(), sat.tag(), both.tag()))

print()
print('== 5. Stepwise execution: the dead end, and VR orphan ==')
f, K = Z['deadend']
print('   dead end f =', cstr(f), ' B_rec', brec(f, K))
one = nf_int(f, K, TS, 9)[0]
s1 = nf_int(f, ['k1'], TS, 9)[0]
print('   one-shot NF_int:', cstr(one))
print('   NF_{k1}(f):', cstr(s1))
for mode in ('none', 'one', 'two'):
    P = s1 if mode == 'none' else prune(s1, {'k2'}, mode)
    s2 = nf_int(P, ['k2'], TS, 9)[0]
    T = C('[-i(0)]')
    ve = p_trace([s2, T], TS, 8, ghosts=ports(f, K),
                 phantom=frozenset(p for p in ports(f, K)
                                   if p not in {(r[1], r[0]) for s in s2 for r in s}))
    print('   prune %-4s: NF_{k2}(..) = %-24s against [-i(0)]: %s' % (mode, cstr(s2), ve.tag()))
print('   reference against [-i(0)]: (i) %s, one-shot P_ext with ports %s' % (
    raw_pole(f, K, C('[-i(0)]'), TS, 8, 'i').tag(), p_ext(f, K, C('[-i(0)]'), TS, 8, 9).tag()))

# VR's orphan: the cut-union g1 . const0
g1 = Z['g1'][0]
cu = C('[+i(x), -c(0)]', '[+c(z), -d(z)]', '[+d(0), -o(a)]', '[+d(s(y)), -k(y)]', '[+k(x), -o(b)]')
Kc = ['k', 'c', 'd']
print('   VR orphan: cut-union g1 . const0 =', cstr(cu), ' B_rec', brec(cu, Kc))
one = nf_int(cu, Kc, TS, 9)[0]
s1 = nf_int(cu, ['c', 'd'], TS, 9)[0]
print('   one-shot:', cstr(one), '   NF_{c,d}:', cstr(s1))
T = C('[-i(2)]', '[+o(w)]')
for mode in ('none', 'one', 'two'):
    P = s1 if mode == 'none' else prune(s1, {'k'}, mode)
    s2 = nf_int(P, ['k'], TS, 9)[0]
    ve = p_trace([s2, T], TS, 8, ghosts=ports(cu, Kc))
    print('   prune %-4s: %-34s against [-i(2)] + [+o(w)]: %s' % (mode, cstr(s2), ve.tag()))
print('   one-shot P_ext against it:', p_ext(cu, Kc, T, TS, 8, 9).tag())
print('time %.1fs' % (time.time() - t0))
