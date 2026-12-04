"""E1/E4: the two shadow readings, with and without convention (a), on presentations of the same
function.  Pairs: (is-even, fold(2,a,not), is-even unrolled x4) at {i:N, o:2};
(id, eta_N, id_rec = fold(N,0,s)) at {i:N, o:N}.
Verdict marks: pass/fail exact; 'pass?'/'fail?' inexact (a solvable partial diagram overflowed
the vertex bound VB and at most one class was found).  A 'fail' with >= 2 classes is exact."""
import os
import sys
import time
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from zoo import *
from rec_pole import verdict, ground_test

t0 = time.time()
v = V('v', NAT)
u = V('u', NAT)
wB = V('w', TWO)
wN = V('wn', NAT)


def battery(B):
    tests = []
    if B == TWO:
        cops = [('none', []), ('eps', [((+1, 'o', wB),)]), ('[+o(a)]', [((+1, 'o', A_),)]),
                ('[+o(b)]', [((+1, 'o', B_),)]), ('a|b', [((+1, 'o', A_),), ((+1, 'o', B_),)])]
        dvals = [A_, B_]
    else:
        cops = [('none', []), ('eps', [((+1, 'o', wN),)]), ('[+o(0)]', [((+1, 'o', ZERO),)]),
                ('[+o(s w)]', [((+1, 'o', S(wN)),)]), ('0|s w', [((+1, 'o', ZERO),), ((+1, 'o', S(wN)),)])]
        dvals = [ZERO, num(1), num(2)]
    pts = [('0', ZERO), ('1', num(1)), ('2', num(2)), ('3', num(3)), ('v', v), ('s v', S(v)), ('ss v', S(v, 2))]
    for pn, pt in pts:
        for cn, C in cops:
            for bl in (0, 1):
                tests.append(('seq [-i(%s)]+%s%s' % (pn, cn, '+[]' if bl else ''), 'seq-closed (=in observers)' if is_closed(pt) else 'seq-generic',
                              [((-1, 'i', pt),)] + C + ([tuple()] if bl else [])))
    for cn, C in cops:
        for bl in (0, 1):
            tests.append(('free %s%s' % (cn, '+[]' if bl else ''), 'free', C + ([tuple()] if bl else [])))
    for pn, pt in pts:
        for d in dvals:
            tests.append(('cyc [-i(%s),+o(%s)]+[]' % (pn, tstr(d)), 'cyc', [((-1, 'i', pt), (+1, 'o', d)), tuple()]))
    if B == NAT:
        tests.append(('cyc T_fix [-i(u),+o(u)]+[]', 'cyc', [((-1, 'i', u), (+1, 'o', u)), tuple()]))
    # a test split at o whose alternatives feed the input
    if B == TWO:
        for c1 in range(3):
            for c2 in range(3):
                tests.append(('loop [+o(a),-i(%d)]+[+o(b),-i(%d)]+[]' % (c1, c2), 'cyc',
                              [((+1, 'o', A_), (-1, 'i', num(c1))), ((+1, 'o', B_), (-1, 'i', num(c2))), tuple()]))
    return tests


def compare(name, members, B, VB=9, depth=3):
    tests = battery(B)
    print('== %s: %d tests' % (name, len(tests)))
    modes = [('(ii) P_sh as is', 'ii', False), ('(i) P_sh as is', 'i', False),
             ('(ii) + (a) [cf.]', 'ii', True), ('(i) + (a) [cf.]', 'i', True)]
    for mlabel, mode, ground in modes:
        sep = {}
        inexact = 0
        examples = {}
        for tname, kind, T in tests:
            vs = []
            for mn, Phi, TY in members:
                r, info = verdict(Phi, T, TY, mode=mode, VB=VB, ground=ground, depth=depth)
                vs.append(r)
                if r.endswith('?'):
                    inexact += 1
            base = [x.rstrip('?') for x in vs]
            if len(set(base)) > 1:
                sep[kind] = sep.get(kind, 0) + 1
                examples.setdefault(kind, (tname, list(zip([m for m, _, _ in members], vs))))
        print('  %-18s separating tests by kind: %s   inexact verdicts: %d' % (mlabel, sep if sep else 'none', inexact))
        for kind, (tname, vs) in examples.items():
            print('      e.g. %-34s %s' % (tname, vs))
    print('  (%.0fs)' % (time.time() - t0))


compare('parity presentations at {i:N, o:2}',
        [('is-even', ISEVEN, TY_ISEVEN), ('fold(2,a,not)',) + fold_parity(), ('is-even x4', ISEVEN4, TY_ISEVEN4)],
        TWO)
TYN = {'i': NAT, 'o': NAT}
compare('identity presentations at {i:N, o:N}',
        [('id (PM)', pm_arrow(ID_N), TYN), ('eta_N (PM)', pm_arrow([(ZERO, ZERO), (S(x), S(x))]), TYN),
         ('id_rec = fold(N,0,s)',) + fold(NAT, ZERO, SUCC)],
        NAT)


# ---------------------------------------------------------------------------------------------
# The Gr-oracle (Theorem C): the (ii) verdict of a total member depends only on its function f,
# and equals the verdict of the ground graph Gr(f) = {[+i(c), -o(f(c))]}.  For the battery's
# shapes this verdict is computed semantically (closed inputs searched up to CB):
#   seq [-i(t)] + C + k blanks : classes = [exists c in [[t]]: C accepts f(c)] + k
#   free C + k blanks           : classes = [exists c: C accepts f(c)] + k
#   cyc [-i(t), +o(d)] + []     : fail iff the relation c -> c' (d theta = f(c), t theta = c') has a
#                                 closed walk; otherwise one class (the blank star)
#   loop (split at o feeding i) : fail (a finite functional graph always has a cycle)
CB = 12


def accepts(C, val):
    if not C:
        return True
    return any(match(st[0][2], val) is not None for st in C)


def inst(t, cmax=CB):
    return [c for c in values(NAT, cmax) if match(t, c) is not None]


def oracle(f, tname, kind, T, ground):
    def closed_verdict(Tc):
        return oracle(f, tname, kind, Tc, False)
    if ground:
        vs = set()
        for Ti in ground_test(T, None, 3):
            vs.add(closed_verdict(Ti))
            if 'fail' in vs:
                return 'fail'
        return 'pass'
    blanks = sum(1 for st in T if st == tuple())
    if kind.startswith('seq'):
        pt = T[0][0][2]
        C = [st for st in T[1:] if st]
        ex = any(accepts(C, f(c)) for c in inst(pt))
        return 'pass' if int(ex) + blanks == 1 else 'fail'
    if kind == 'free':
        C = [st for st in T if st]
        ex = any(accepts(C, f(c)) for c in values(NAT, CB))
        return 'pass' if int(ex) + blanks == 1 else 'fail'
    if kind == 'cyc':
        stars = [st for st in T if st]
        if len(stars) == 2:
            return 'fail'           # the loop tests
    return None


def oracle_cyc(f, T):
    st = [s for s in T if s][0]
    tpt = [r[2] for r in st if r[1] == 'i'][0]
    dpt = [r[2] for r in st if r[1] == 'o'][0]
    # edges c -> c' iff exists theta: t theta = c' and d theta = f(c)
    nodes = values(NAT, CB)
    succ = {}
    for c in nodes:
        out = f(c)
        succ[c] = []
        for c2 in nodes:
            m = match(tpt, c2)
            if m is None:
                continue
            # extend m on d's remaining variables to match f(c)
            if match(dpt, out, m) is not None:
                succ[c].append(c2)
    # closed walk?
    color = {}
    def dfs(u):
        color[u] = 1
        for w in succ[u]:
            if color.get(w) == 1:
                return True
            if color.get(w) is None and dfs(w):
                return True
        color[u] = 2
        return False
    return any(color.get(c) is None and dfs(c) for c in nodes)


def oracle_full(f, tname, kind, T, ground):
    if ground:
        res = 'pass'
        for Ti in ground_test(T, None, 3):
            if oracle_full(f, tname, kind, Ti, False) == 'fail':
                return 'fail'
        return res
    if kind == 'cyc':
        stars = [st for st in T if st]
        if len(stars) == 2:
            return 'fail'
        return 'fail' if oracle_cyc(f, T) else 'pass'
    return oracle(f, tname, kind, T, False)


print()
print('== Gr-oracle check of the (ii) verdicts (inexact pass?/fail? read as pass/fail):')
fams = [('parity', [('is-even', ISEVEN, TY_ISEVEN), ('fold(2,a,not)',) + fold_parity(), ('is-even x4', ISEVEN4, TY_ISEVEN4)],
         TWO, parity),
        ('identity', [('id (PM)', pm_arrow(ID_N), TYN), ('id_rec',) + fold(NAT, ZERO, SUCC)], NAT, lambda c: c)]
for fam, members, B, fref in fams:
    f = (lambda c, fr=fref: fr(nat_of(c))) if fam == 'parity' else fref
    for ground in (False, True):
        dis = 0
        tot = 0
        exact_dis = 0
        for tname, kind, T in battery(B):
            o = oracle_full(f, tname, kind, T, ground)
            for mn, Phi, TY in members:
                r, _ = verdict(Phi, T, TY, mode='ii', VB=9, ground=ground, depth=3)
                tot += 1
                if r.rstrip('?') != o:
                    dis += 1
                    if not r.endswith('?'):
                        exact_dis += 1
                    print('   disagreement', fam, mn, tname, 'computed', r, 'oracle', o)
        print('  %-9s %-12s %d verdicts, %d disagreements with the Gr-oracle (%d of them exact)'
              % (fam, '(a)' if ground else 'existential', tot, dis, exact_dis))
print('  (%.0fs)' % (time.time() - t0))

print()
print('== P1 survives reading (ii): a member with a solvable internal cycle (no SCT) fails every test,')
print('   because a closed member segment keeps its trace shadow and its covers stay distinct:')
LOOPY = [((+1, 'i', y), (-1, 'k', y)), ((+1, 'k', ZERO), (-1, 'o', A_)), ((+1, 'k', S(y)), (-1, 'k', S(y)))]
TYL = {'i': NAT, 'k': NAT, 'o': TWO}
print('   member:', cstr(LOOPY), ' SCT:', sct(LOOPY)[0])
for tname, T in [('[-i(0)]+eps', [((-1, 'i', ZERO),), ((+1, 'o', wB),)]), ('eps', [((+1, 'o', wB),)]),
                 ('empty test', []), ('[-i(0)]+none', [((-1, 'i', ZERO),)])]:
    r, info = verdict(LOOPY, T, TYL, mode='ii', VB=8)
    print('   %-14s (ii): %-5s %s' % (tname, r, info))
