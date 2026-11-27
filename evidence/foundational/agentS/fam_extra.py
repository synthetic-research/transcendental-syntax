"""Review 24 additions to the exact-cover task (agent S, #58 D2). Evidence only.
 1. binary-code families satisfy the exact condition; sizes 2 + ceil(log2 k);
 2. f(n) table, f(5) = 20 (restricted brute force for the singleton-free, full-set-free case),
    and the lemma 'a singleton or the full set caps the family at 2^(n-1)' (brute force, n <= 4);
 3. Kleitman's family K(n) (sizes floor(n/3)+1 .. 2 floor(n/3)+1) is DUF; the resulting m(k) table;
 4. stellar instances with V's model, untyped, both poles.
Usage: python3 -I fam_extra.py comb | stellar"""
import sys, os, itertools, math
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from famlib import *
from fam_uniform import exact_condition, fam

def duf(family):
    """No member is a disjoint union of >= 2 other members (bitmask sets)."""
    fs = set(family)
    for A in family:
        others = [B for B in family if B != A and B & ~A == 0]
        def part(rem, cnt):
            if rem == 0:
                return cnt >= 2
            low = rem & -rem
            return any(B & low and B & ~rem == 0 and part(rem ^ B, cnt + 1) for B in others)
        if part(A, 0):
            return False
    return True

def binary_code_family(k):
    w = max(1, math.ceil(math.log2(k))) if k > 1 else 0
    codes = [format(i, '0%db' % w) if w else '' for i in range(k)]
    rows = ['1' * k] + [''.join(codes[a][j] for a in range(k)) for j in range(w)] + ['0' * k]
    return rows

def comb():
    print('== 1. binary-code families')
    for k in range(1, 9):
        rows = binary_code_family(k)
        F = fam(rows)
        print('   k=%d rows=%d (2+ceil(log2 k)=%d) exact condition: %s' % (k, len(rows), 2 + math.ceil(math.log2(k)) if k > 1 else 2, exact_condition(F, list(range(k)))))
    print('== 2. f(n) and the singleton/full-set lemma')
    for n in range(1, 5):
        sets = list(range(1, 2 ** n))
        full = 2 ** n - 1
        best = 0; best_cap = 0
        for r in range(len(sets), 0, -1):
            for famc in itertools.combinations(sets, r):
                if duf(list(famc)):
                    best = max(best, r)
                    if any(bin(A).count('1') == 1 or A == full for A in famc):
                        best_cap = max(best_cap, r)
            if best and best_cap:
                break
        print('   n=%d f(n)=%d; max DUF family with a singleton or the full set = %d (2^(n-1)=%d)' % (n, best, best_cap, 2 ** (n - 1)))
    n = 5
    two = [m for m in range(1, 32) if bin(m).count('1') == 2]
    three = [m for m in range(1, 32) if bin(m).count('1') == 3]
    four = [m for m in range(1, 32) if bin(m).count('1') == 4]
    best = 0
    for mask in range(2 ** 15):
        pick = [s for i, s in enumerate(two + four) if mask >> i & 1]
        if len(pick) + 10 <= best:
            continue
        if duf(pick + three):
            best = len(pick) + 10
    print('   n=5, no singleton and no full set: max DUF = %d (3-sets all in, 2^15 choices of 2- and 4-sets)' % best)
    print('== 3. Kleitman family K(n) and m(k)')
    for n in range(1, 9):
        m = n // 3
        K = [A for A in range(1, 2 ** n) if m + 1 <= bin(A).count('1') <= 2 * m + 1]
        print('   n=%d |K(n)|=%d DUF=%s  2^(n-1)=%d' % (n, len(K), duf(K) if n <= 6 else 'skipped', 2 ** (n - 1)))

def stellar():
    cases2 = ['xy4', 'tens3', 'swap', 'nonprov4b', 'xy4t', 'pxy', 'pxxp', 'id', 'idpar', 'xx4', 'tensT']
    from single_atom import EXTRA
    fams = [('{⊗⊗, ⊗⅋, ⅋⅋}', ['11', '10', '00'], cases2),
            ('binary code k=3', binary_code_family(3), ['x0x1x2', 'x0x1px2', 't3a', 'p3a'])]
    for fname, rows, cases in fams:
        F = fam(rows)
        print('== family %s = %s' % (fname, [vname(v) for v in F]))
        for case in cases:
            G = CASES.get(case) or EXTRA[case]
            ats = atoms_of(G)
            for rname, succ in READINGS:
                ndes = npass = mism = und = 0
                for phi in designs(G):
                    if not in_des(G, phi, False, succ):
                        continue
                    ndes += 1
                    ok = True
                    for v in F:
                        vv = {a: v[a] for a in ats}
                        r = pass_v(G, phi, vv, False, succ)
                        if r is None:
                            r = pass_v(G, phi, vv, False, succ, extra=7)
                        if r is False:
                            ok = False
                            break
                        if r is None:
                            ok = None
                    if ok is None:
                        und += 1
                        continue
                    npass += ok
                    if ok != is_mll_net(G, phi):
                        mism += 1
                        print('      MISMATCH pass=%s %s' % (ok, fmt(phi)))
                print('   %-9s %-11s inDes=%3d pass=%d mismatches-with-nets=%d undecided=%d' % (case, rname, ndes, npass, mism, und))

if __name__ == '__main__':
    {'comb': comb, 'stellar': stellar}[sys.argv[1]]()
