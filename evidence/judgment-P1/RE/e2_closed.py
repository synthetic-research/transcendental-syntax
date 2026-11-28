"""E2: execution against closed inputs, at the level of diagrams.
For Phi in the zoo, a closed input n, and test shapes at o (none, eps, [+o(d)], an exhaustive
split, each with or without a blank star):
  (A) RE engine, anchored at the point [-i(n)]: every SOLVABLE partial diagram containing the
      point is visited (first-open-ray strategy, unsolvable ones pruned); reports how many, the
      correct saturated ones, overflow.  Prediction: the solvable point-diagrams are the prefixes
      of the run; exactly one correct saturated diagram (run + matching consumer), or none.
  (B) RE engine, UNanchored (every star a start) with a vertex bound: no correct saturated
      diagram without the point appears; overflow here comes from generic chains (solvable
      chains not containing the point, which are never saturated).
  (C) VIK's enumerate_diagrams (second executor, unchanged copy), unanchored, same bound.
  (D) VH's diagrams (third executor, unchanged copy) for is-even (sorts N and B only).
Bounds are printed with every line; overflow is counted separately, never as a failure."""
import os
import sys
import time
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(1, os.path.join(HERE, 'exec-copies', 'vik'))
sys.path.insert(2, os.path.join(HERE, 'exec-copies', 'vh'))
from zoo import *
import vikx
import vh

t0 = time.time()


def tests_at_o(B):
    w = V('w', B)
    vals = values(B, 1) if not finite_sort(B) else values(B, 0)
    out = [('none', []), ('eps', [((+1, 'o', w),)])]
    for d in vals[:2]:
        out.append(('[+o(%s)]' % tstr(d), [((+1, 'o', d),)]))
    if B == TWO:
        out.append(('split a|b', [((+1, 'o', A_),), ((+1, 'o', B_),)]))
    if B == NAT:
        out.append(('split 0|s', [((+1, 'o', ZERO),), ((+1, 'o', S(w)),)]))
    return out


def predicted(Phi, n, T):
    st, out, tr = run(Phi, num(n))
    if st != 'halt':
        return 0, len(tr)
    if not T:
        return 1, len(tr)
    ok = [st_ for st_ in T if st_ and match(st_[0][2], out) is not None]
    return (1 if ok else 0), len(tr)


tot = {'cases': 0, 'agreeA': 0, 'ovfA': 0, 'agreeB': 0, 'ovfB': 0, 'extraB': 0, 'agreeC': 0, 'ovfC': 0, 'extraC': 0}
cases = [('is-even (H)', ISEVEN, TY_ISEVEN, TWO, 7),
         ('fold(2,a,not)', fold_parity()[0], fold_parity()[1], TWO, 5),
         ('doubling', doubling()[0], doubling()[1], NAT, 4),
         ('fold(Nx2) halving', halving_fold()[0], halving_fold()[1], NAT2, 4),
         ('fold(NxN) troot', troot_fold()[0], troot_fold()[1], NN, 4)]
print('Bounds: inputs n = 0..nmax per constellation; RE anchored search VB = run length + 4;')
print('        unanchored searches (RE and VIK) VB = run length + 4.')
for name, Phi, TY, B, nmax in cases:
    for n in range(nmax + 1):
        for tname, T in tests_at_o(B):
            for blank in (0, 1):
                X = list(Phi) + [((-1, 'i', num(n)),)] + list(T) + ([tuple()] if blank else [])
                anchor = len(Phi)
                npred, rl = predicted(Phi, n, T)
                VB = rl + 4
                cnt, sat, ovf = enum_diagrams(X, [anchor], VB)
                sat_pt = [d for d in sat if anchor in d[0]]
                tot['cases'] += 1
                tot['ovfA'] += ovf
                if len(sat_pt) == npred and not ovf:
                    tot['agreeA'] += 1
                else:
                    print('  A mismatch', name, n, tname, blank, len(sat_pt), npred, ovf)
                # (B) unanchored, RE engine
                cntB, satB, ovfB = enum_diagrams(X, list(range(len(X))), VB)
                withpt = [d for d in satB if anchor in d[0]]
                nopt = [d for d in satB if anchor not in d[0] and len(d[0]) > 0 and not (len(d[0]) == 1 and X[d[0][0]] == tuple())]
                tot['ovfB'] += ovfB
                tot['extraB'] += len(nopt)
                if len(withpt) == npred:
                    tot['agreeB'] += 1
                else:
                    print('  B mismatch', name, n, tname, blank, len(withpt), npred)
                # (C) VIK, unanchored
                diags, ovfC = vikx.enumerate_diagrams(X, vikx._dual_typed, VB=VB, correct_only=True)
                withptC = [d for d in diags if anchor in d[0]]
                noptC = [d for d in diags if anchor not in d[0] and not all(X[g] == tuple() for g in d[0])]
                tot['ovfC'] += ovfC
                tot['extraC'] += len(noptC)
                if len(withptC) == npred:
                    tot['agreeC'] += 1
                else:
                    print('  C mismatch', name, n, tname, blank, len(withptC), npred)
    print('  %-20s n=0..%d done (%.0fs)' % (name, nmax, time.time() - t0))

print()
print('(A) RE anchored at the point: %d/%d cases agree with the run prediction; overflow in %d'
      % (tot['agreeA'], tot['cases'], tot['ovfA']))
print('(B) RE unanchored:            %d/%d agree on point-diagrams; %d correct saturated diagrams without the point'
      ' (blank stars excluded); overflow in %d (generic chains)' % (tot['agreeB'], tot['cases'], tot['extraB'], tot['ovfB']))
print('(C) VIK enumerate_diagrams:   %d/%d agree on point-diagrams; %d correct saturated diagrams without the point'
      ' (blank stars excluded); overflow in %d (generic chains)' % (tot['agreeC'], tot['cases'], tot['extraC'], tot['ovfC']))

# (D) VH's executor on is-even (B constants a^, b^)
print()
print('(D) VH diagrams() on is-even, typed duality Dc, against [-i(n)] + [+o(w)]:')


def to_vh_term(t):
    if t[0] == 'V':
        return vh.Var(str(t[1]), 'N' if t[2] == NAT else 'B')
    if t == A_:
        return vh.hat('a')
    if t == B_:
        return vh.hat('b')
    if t == ZERO:
        return vh.ZERO
    return vh.suc(to_vh_term(t[2][0]))


def to_vh(X):
    return [[vh.ray(r[0], r[1], to_vh_term(r[2])) for r in st] for st in X]


TYvh = {'i': 'N', 'k': 'N', 'o': 'B'}
for n in range(7):
    X = to_vh(ISEVEN) + [[vh.ray(-1, 'i', vh.num(n))], [vh.ray(+1, 'o', vh.Var('w', 'B'))]]
    P = vh.partners(X, TYvh, 'Dc')
    ds, ov = vh.diagrams(X, P, VB=n + 5, prune=True)
    withpt = [d for d in ds if len(ISEVEN) in d[0]]
    acts = []
    for d in withpt:
        st = vh.actualise(X, d[0], d[1])
        acts.append(vh.cstr([st]))
    print('   n=%d VB=%d: correct saturated with the point: %d %s; without the point: %d; overflow %s'
          % (n, n + 5, len(withpt), acts, len(ds) - len(withpt), ov))
print('(%.0fs)' % (time.time() - t0))

print()
print('(D2) VH, thesis 61.3 form: Ex(is-even + [-i(n)]) with no consumer (the free -o ray is the output):')
for n in range(7):
    X = to_vh(ISEVEN) + [[vh.ray(-1, 'i', vh.num(n))]]
    P = vh.partners(X, TYvh, 'Dc')
    ds, ov = vh.diagrams(X, P, VB=n + 4, prune=True)
    acts = [vh.cstr([vh.actualise(X, d[0], d[1])]) for d in ds if len(ISEVEN) in d[0]]
    print('   n=%d: %s   (diagrams without the point: %d; overflow %s)' % (n, acts, len([d for d in ds if len(ISEVEN) not in d[0]]), ov))

print()
print('(E) RE anchored search: number of SOLVABLE partial diagrams containing the point, against')
print('    the run length (prediction: run length + 1 prefixes, + 1 with the consumer eps):')
for name, Phi, TY, B, nmax in cases[:3]:
    row = []
    for n in range(nmax + 1):
        X = list(Phi) + [((-1, 'i', num(n)),), ((+1, 'o', V('w', B)),)]
        _, _, tr = run(Phi, num(n))
        cnt, sat, ovf = enum_diagrams(X, [len(Phi)], len(tr) + 4)
        row.append('%d:%d/%d' % (n, cnt, len(tr)))
    print('   %-18s n:visited/run-length  %s' % (name, '  '.join(row)))
