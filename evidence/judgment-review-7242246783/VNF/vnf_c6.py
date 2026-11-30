"""VNF check 6: C15 (untyped interface), X4 (non-determinacy, with and without one labelled
bundle), CP's witness f_t under (i) and P_ext, and NF-1 for a member violating (S4).
Run: python3 -I vnf_c6.py"""
import os
import sys
import time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from vnf_engine import (C, cstr, csat, nf_int, ports, brec, p_ext, raw_pole, collapse_check,
                        side_splits, skeleton_ports, h3c, trace_shadow, Verdict)
from vnf_zoo import Z, TS

t0 = time.time()
print('== C15: untyped interface site i (ES2022 duality there) ==')
f = C('[+i(x), -k(x)]', '[+k(0), -o(a)]', '[+k(s(z)), -o(b)]')
U = C('[-i(s(y))]')
NF = nf_int(f, ['k'], TS, 8)[0]
print('   NF_int(f) =', cstr(NF))
for label, ts in (('typed i  ', TS), ('untyped i', TS - {'i'})):
    a, _ = csat(f + U, ts, 8)
    b, _ = csat(NF + U, ts, 8)
    print('   %s: f + U has %d correct saturated diagrams; NF_int(f) + U has %d' % (label, len(a), len(b)))

print()
print('== X4: f = [+i(x), -k(y)] + [+k(0), -o(a)] + [+k(s(z)), -o(b)] (fails (S3)) ==')
f = C('[+i(x), -k(y)]', '[+k(0), -o(a)]', '[+k(s(z)), -o(b)]')
K = ['k']
NF = nf_int(f, K, TS, 8)[0]
print('   clauses', brec(f, K), ' NF_int =', cstr(NF))


def p_bundle(NF, T, VB):
    """P_trace with the whole normal form as one labelled bundle (GC's Ex_sl, one per member):
    no split rules for it, its stars share the label L, ports are (site, sign) bundles."""
    X = list(NF) + list(T)
    nm = len(NF)
    talt, ok, why = side_splits(X, range(nm, len(X)), TS, 1)
    if not ok:
        return Verdict(False, set(), 0, False, why)
    profs = {tuple(sorted((r[1], r[0]) for r in s)) for s in NF}
    if len(profs) > 1:
        return Verdict(False, set(), 0, False, 'non-uniform bundle')
    alts = {j: ('L', 'member') for j in range(nm)}
    alts.update(talt)
    pl = skeleton_ports(X, range(nm), alts, 0) + skeleton_ports(X, range(nm, len(X)), talt, 1)
    if not h3c(pl):
        return Verdict(False, set(), 0, False, 'H3c')
    ds, ov = csat(X, TS, VB)

    def lab(s):
        return ('S',) + alts[s] if s in alts else ('s', s)

    def plab(s, r):
        if s in alts:
            ray = X[s][r]
            rank = sum(1 for q in range(r) if (X[s][q][1], X[s][q][0]) == (ray[1], ray[0]))
            return ('b', ray[1], ray[0], rank)
        return ('r', r)
    return Verdict(True, {trace_shadow(X, d, lab, plab) for d in ds}, len(ds), ov)


battery = [['[-i(%s)]' % p] + c for p in ('a', 'b', 'v')
           for c in ([], ['[+o(w)]'], ['[+o(a)]', '[+o(b)]'], ['[+o(a)]'], ['[]'])]
battery += [['[+o(a)]'], ['[+o(a)]', '[+o(b)]'], ['[]'], ['[-i(v)]', '[-i(a)]'], ['[-i(x), +o(x)]']]
cnt = {'ext_fail_others_pass': 0, 'bundle_eq_ii': 0, 'n': 0, 'bundle_ne': []}
for Ts in battery:
    T = C(*Ts)
    vi = raw_pole(f, K, T, TS, 8, 'i')
    vii = raw_pole(f, K, T, TS, 8, 'ii')
    ve = p_ext(f, K, T, TS, 8, 8, NF=NF)
    vb = p_bundle(NF, T, 8)
    cnt['n'] += 1
    if not ve.passes and vi.passes and vii.passes:
        cnt['ext_fail_others_pass'] += 1
    if vb.passes == vii.passes:
        cnt['bundle_eq_ii'] += 1
    else:
        cnt['bundle_ne'].append((cstr(T), vii.tag(), vb.tag()))
print('   %d tests: P_ext fails where (i) and (ii) pass: %d; P_ext with one labelled bundle = (ii): %d'
      % (cnt['n'], cnt['ext_fail_others_pass'], cnt['bundle_eq_ii']))
for r in cnt['bundle_ne']:
    print('      differs:', r)

print()
print("== CP's witness f_t at A = 2, t = v: [+i(a), -k(star)] + [+i(b), -o(star)] + [+k(star), -o(star)] ==")
ft = C('[+i(a), -k(star)]', '[+i(b), -o(star)]', '[+k(star), -o(star)]')
for Ts in (['[-i(v)]', '[+o(w)]'], ['[-i(v)]'], ['[-i(a)]', '[+o(w)]'], ['[-i(b)]', '[+o(w)]']):
    T = C(*Ts)
    print('   %-20s (i) %-10s (ii) %-10s P_ext %s' % (cstr(T), raw_pole(ft, ['k'], T, TS, 8, 'i').tag(),
                                                   raw_pole(ft, ['k'], T, TS, 8, 'ii').tag(),
                                                   p_ext(ft, ['k'], T, TS, 8, 8).tag()))
print('   NF_int(f_t) =', cstr(nf_int(ft, ['k'], TS, 8)[0]))

print()
print('== NF-1 for a member violating (S4): [+i(x), -k(x)] + [+k(y), -o(a)] + [+k(0), -o(b)] ==')
f = C('[+i(x), -k(x)]', '[+k(y), -o(a)]', '[+k(0), -o(b)]')
print('   clauses', brec(f, ['k']))
good = 0
tests = [['[-i(0)]', '[+o(w)]'], ['[-i(v)]', '[+o(a)]', '[+o(b)]'], ['[+o(a)]'], ['[-i(1)]'],
         ['[+i(1)]', '[+o(b)]', '[]']]
for Ts in tests:
    r = collapse_check(f, ['k'], C(*Ts), TS, 8, 8)
    good += r['bijection']
print('   bijection in %d of %d tests' % (good, len(tests)))
print('time %.1fs' % (time.time() - t0))
