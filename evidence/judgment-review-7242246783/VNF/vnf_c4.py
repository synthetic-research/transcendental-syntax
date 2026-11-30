"""VNF check 4: (B) a determinate B_rec member without a head at i; (C) the block-form closure
principle against tests with a + ray at i, with splits inferred per side (two sides, as the
record defines P_ext(X, Y)) and per block (four parts, as NF's C8 computes); (D) coherence with
the cut-union, with ghost ports; idempotence.  Run: python3 -I vnf_c4.py"""
import os
import sys
import time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from vnf_engine import (C, cstr, nf_int, ports, brec, p_ext, p_trace, raw_pole, csat, actualise,
                        star_key, family_key)
from vnf_zoo import Z, TS

t0 = time.time()
VB = 8
print('== B. A member without a head at i: f0 = [+k(s(x)), -k(x)] + [+k(0), -o(a)] at '
      '{i : N, o : 2; k : N} ==')
f, K = Z['nohead']
print('   clauses', brec(f, K), ' ports', sorted(ports(f, K)), ' NF_int', cstr(nf_int(f, K, TS, 9)[0]))
copts = {'0': [], 'eps': ['[+o(w)]'], 'split': ['[+o(a)]', '[+o(b)]']}
pts = ['0', '1', '2', 'v', 's(v)']
rows = {'(i) fiat': [], '(ii) fiat': [], '(ii) own ports': [], 'P_ext own ports': [],
        'P_ext fiat ports': []}
for p in pts:
    for cn, cp in copts.items():
        T = C('[-i(%s)]' % p, *cp)
        rows['(i) fiat'].append(raw_pole(f, K, T, TS, VB, 'i').passes)
        rows['(ii) fiat'].append(raw_pole(f, K, T, TS, VB, 'ii').passes)
        rows['(ii) own ports'].append(raw_pole(f, K, T, TS, VB, 'ii', fiat=False).passes)
        rows['P_ext own ports'].append(p_ext(f, K, T, TS, VB, 9).passes)
        rows['P_ext fiat ports'].append(p_ext(f, K, T, TS, VB, 9, fiat=True).passes)
for k, v in rows.items():
    print('   %-17s passes %2d of %d sequent tests [-i(t)] + C, t in {0,1,2,v,s(v)}, C in {0, eps, '
          'split}' % (k, sum(v), len(v)))
T = C('[-i(0)]', '[+o(w)]')
print('   detail against [-i(0)] + [+o(w)]: (i) %s, (ii) %s, P_ext own ports %s, P_ext fiat %s' % (
    raw_pole(f, K, T, TS, VB, 'i').tag(), raw_pole(f, K, T, TS, VB, 'ii').tag(),
    p_ext(f, K, T, TS, VB, 9).tag(), p_ext(f, K, T, TS, VB, 9, fiat=True).tag()))
for Ts in (['[-i(0), -i(1)]'], ['[-i(0)]', '[-i(1)]'], ['[-i(0)]', '[+o(w)]']):
    T = C(*Ts)
    print('   %-22s (ii) fiat %-12s (ii) own ports %-12s P_ext own %-12s P_ext fiat %s' % (
        cstr(T), raw_pole(f, K, T, TS, VB, 'ii').tag(), raw_pole(f, K, T, TS, VB, 'ii', fiat=False).tag(),
        p_ext(f, K, T, TS, VB, 9).tag(), p_ext(f, K, T, TS, VB, 9, fiat=True).tag()))
# empty-domain members: dom0 (both ports) against f0 (no head) against nohead_b
for Ts in (['[-i(0)]', '[+o(w)]'], ['[+o(a)]'], ['[+o(a)]', '[]']):
    T = C(*Ts)
    print('   empty domains, %-20s dom0 %-10s f0 %-10s f0 with b %-10s (P_ext own ports)' % (
        cstr(T), p_ext(*Z['dom0'], T, TS, VB, 9).tag(), p_ext(f, K, T, TS, VB, 9).tag(),
        p_ext(*Z['nohead_b'], T, TS, VB, 9).tag()))
# the converse case: no tail at o
f2, K2 = Z['notail']
for Ts in (['[-i(0)]'], ['[-i(0)]', '[+o(w)]']):
    T = C(*Ts)
    print('   notail %-20s (i) %-10s (ii) %-10s P_ext own %-10s P_ext fiat %s' % (
        cstr(T), raw_pole(f2, K2, T, TS, VB, 'i').tag(), raw_pole(f2, K2, T, TS, VB, 'ii').tag(),
        p_ext(f2, K2, T, TS, VB, 9).tag(), p_ext(f2, K2, T, TS, VB, 9, fiat=True).tag()))

print()
print('== C. The block form against tests with a + ray at i ==')
W = C('[+c(z), -d(z)]')


def ren(X, a, b):
    """Rename site a to b, and keep internal sites apart: k -> kf when the interface o is
    renamed (the first factor), k -> kg when i is renamed (the second factor)."""
    kk = 'kf' if a == 'o' else 'kg'
    m = {a: b, 'k': kk}
    return [tuple((s, m.get(site, site), t) for (s, site, t) in st) for st in X]


def renK(K, a):
    kk = 'kf' if a == 'o' else 'kg'
    return [kk if k == 'k' else k for k in K]


pairs = [('id_N', 'const-a'), ('id_N', 'is-even_E'), ('D1', 'is-even'), ('const0', 'g1')]
tests = [['[+i(1)]', '[+o(b)]'], ['[+i(3)]', '[+o(w)]'], ['[+i(1)]', '[+i(2)]', '[+o(b)]'],
         ['[-i(1)]', '[+o(w)]'], ['[-i(v)]', '[+o(a)]', '[+o(b)]'], ['[+o(a)]'], ['[]', '[-i(2)]']]
for fn, gn in pairs:
    f, Kf = Z[fn]
    g, Kg = Z[gn]
    nff = ren(nf_int(f, Kf, TS, 9)[0], 'o', 'c')
    nfg = ren(nf_int(g, Kg, TS, 9)[0], 'i', 'd')
    fr = ren(f, 'o', 'c')
    gr = ren(g, 'i', 'd')
    cu = fr + W + gr
    Kc = renK(Kf, 'o') + renK(Kg, 'i') + ['c', 'd']
    nfc = nf_int(cu, Kc, TS, 11)[0]
    for Ts in tests:
        T = C(*Ts)
        comp = p_trace([nfc, T], TS, VB)
        fside = p_trace([nff, W + nfg + T], TS, VB)
        gside = p_trace([nfg, nff + W + T], TS, VB)
        four = p_trace([nff, W, nfg, T], TS, VB)
        flag = '' if comp.passes == fside.passes == gside.passes else '   <-- differs'
        print('   %-8s then %-10s %-28s (g.f) %-10s f-side %-10s g-side %-22s per block %-10s%s' % (
            fn, gn, cstr(T), comp.tag(), fside.tag(), gside.tag(), four.tag(), flag))

print()
print('== D. Coherence: NF_int(g .K f) = Ex_{c,d}(NF(f)[o:=c] + W + NF(g)[i:=d]), ghost ports kept ==')


def ex_cd(X, gh):
    ds, ov = csat(X, TS, 12, ghosts=gh, link_sites={'c', 'd'})
    nr = [len(s) for s in X]
    return [actualise(X, d, nr)[0] for d in ds]


def small(X, n=5):
    out = []
    for s in X:
        inp = [r for r in s if r[1] == 'i']
        if not inp:
            out.append(star_key(s))
            continue
        t, k = inp[0][2], 0
        while t[0] == 'F' and t[1] == 's':
            t, k = t[2][0], k + 1
        if t[0] == 'V' or k <= n:
            out.append(star_key(s))
    return sorted(out)


def covered(X, cap=5):
    """Largest n <= cap such that X has a closed star at every input 0..n (-1 if none)."""
    have = set()
    for s in X:
        inp = [r for r in s if r[1] == 'i']
        if not inp:
            continue
        t, k = inp[0][2], 0
        while t[0] == 'F' and t[1] == 's':
            t, k = t[2][0], k + 1
        if t == ('F', '0', ()):
            have.add(k)
    n = -1
    while n + 1 <= cap and n + 1 in have:
        n += 1
    return n if have or not X else cap


for fn, gn in [('D1', 'is-even'), ('Fold(N,0,s)', 'is-even'), ('id_N', 'rec-const-a'),
               ('const0', 'g1'), ('dom0', 'const-a'), ('const0', 'nohead')]:
    f, Kf = Z[fn]
    g, Kg = Z[gn]
    nff = ren(nf_int(f, Kf, TS, 11)[0], 'o', 'c')
    nfg = ren(nf_int(g, Kg, TS, 11)[0], 'i', 'd')
    gh = frozenset({(('c' if s == 'o' else s), sg) for (s, sg) in ports(f, Kf)} |
                   {(('d' if s == 'i' else s), sg) for (s, sg) in ports(g, Kg)})
    rhs = ex_cd(nff + W + nfg, gh)
    rhs_noghost = ex_cd(nff + W + nfg, frozenset())
    cu = ren(f, 'o', 'c') + W + ren(g, 'i', 'd')
    lhs = nf_int(cu, renK(Kf, 'o') + renK(Kg, 'i') + ['c', 'd'], TS, 12)[0]
    n = covered(lhs)
    print('   %-11s then %-11s one-shot %-50s | composite of NFs (ghosts) %s | equal on inputs <= %d: %s;'
          ' without ghosts: %s' % (fn, gn, cstr(lhs[:3]) + (' ...' if len(lhs) > 3 else ''),
                                   cstr(rhs[:3]) + (' ...' if len(rhs) > 3 else ''), n,
                                   small(lhs, n) == small(rhs, n), cstr(rhs_noghost[:3])))

print()
print('== E. Idempotence: NF_int(NF_int(f)) = NF_int(f) as indexed families ==')
for name in ['is-even', 'rec-const-a', "Phi'", 'cyc', 'dom0', 'D1']:
    f, K = Z[name]
    NF = nf_int(f, K, TS, 8)[0]
    NF2 = nf_int(NF, K, TS, 8)[0]
    print('   %-12s |NF| %2d, |NF(NF)| %2d, equal %s' % (name, len(NF), len(NF2),
                                                       family_key(NF) == family_key(NF2)))
orph = C('[+i(x), -o(a)]', '[+k(x), -o(b)]')
NF = nf_int(orph, ['k'], TS, 8)[0]
print('   orphan       NF', cstr(NF), ' NF(NF) equal', family_key(NF) == family_key(nf_int(NF, ['k'], TS, 8)[0]))
print('time %.1fs' % (time.time() - t0))
