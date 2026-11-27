"""Uniform family conditions (agent S, #58 D2, review 22 sec. 4). Evidence only.

Exact condition (untyped), from Proposition F: F is sufficient for every sequent over the atoms iff
no 1-in-k clause on distinct atoms (k >= 1, any signs) is satisfied by every member of F.
Part 1: brute force with V's model on literal sequents |- C (the one-variable star on all leaves).
Part 2: small extremal values: max number of atoms for |F| = N rows, exact condition vs pairwise coverage.
"""
import sys, os, itertools
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from famlib import *

def clause_sat_all(F, clause):
    """clause: list of (atom, pos); literal true at v iff the leaf is a tensor in Gamma[v]."""
    return all(sum(1 for (a, pos) in clause if (v[a] == 't') == pos) == 1 for v in F)

def simple_clauses(atoms):
    for k in range(1, len(atoms) + 1):
        for S in itertools.combinations(atoms, k):
            for signs in itertools.product([True, False], repeat=k):
                yield list(zip(S, signs))

def exact_condition(F, atoms):
    return not any(clause_sat_all(F, c) for c in simple_clauses(atoms))

def pairwise_cover(F, atoms):
    if len(atoms) == 1:
        return {v[atoms[0]] for v in F} == {'t', 'p'}
    return all({(v[a], v[b]) for v in F} == {('t', 't'), ('t', 'p'), ('p', 't'), ('p', 'p')}
               for a, b in itertools.combinations(atoms, 2))

def fam(rows):
    return [{i: ('t' if ch == '1' else 'p') for i, ch in enumerate(r)} for r in rows]

def part1(name, rows, readings=READINGS):
    F = fam(rows)
    atoms = sorted(F[0])
    print('== family %s = %s  exact=%s pairwise=%s' % (name, [vname(v) for v in F],
          exact_condition(F, atoms), pairwise_cover(F, atoms)))
    for rname, succ in readings:
        n = mism = und = 0
        passed = []
        for cl in simple_clauses(atoms):
            G = [('at', a, pos) for (a, pos) in cl]
            phi = [[('s', +1 if pos else -1, (k, ()), V('x')) for k, (a, pos) in enumerate(cl)]]
            if not in_des(G, phi, False, succ):
                print('   not in Des?', cl)
                continue
            act = True
            for v in F:
                r = pass_v(G, phi, {a: v[a] for a, _ in cl}, False, succ)
                if r is None:
                    r = pass_v(G, phi, {a: v[a] for a, _ in cl}, False, succ, extra=7)
                if r is not True:
                    act = r
                    if r is False:
                        break
            pre = clause_sat_all(F, cl)
            n += 1
            if act is None:
                und += 1
            elif act != pre:
                mism += 1
                print('   MISMATCH', cl, act, pre)
            if act is True:
                passed.append(''.join(('+' if pos else '-') + str(a) for a, pos in cl))
        print('   %-11s literal sequents=%d mismatches=%d undecided=%d  passing one-variable stars: %s'
              % (rname, n, mism, und, passed))

def colsets(N):
    """Proper nonempty subsets of range(N) containing row 0: one per complementary pair."""
    out = []
    for m in range(1, 2 ** N - 1):
        if m & 1:
            out.append(m)
    return out

def exact_ok_cols(cols, N):
    """Q-criterion: with Q_a the complement of P_a, no Q_a is a disjoint union of >= 2 other Q_b."""
    full = 2 ** N - 1
    Q = [full ^ c for c in cols]
    for a, qa in enumerate(Q):
        others = [q for b, q in enumerate(Q) if b != a and q & ~qa == 0]
        # can qa be partitioned by >= 2 of the others?  (no single other equals qa: columns distinct)
        def part(rem, start, cnt):
            if rem == 0:
                return cnt >= 2
            low = rem & -rem
            for i in range(len(others)):
                q = others[i]
                if q & low and q & ~rem == 0:
                    if part(rem ^ q, 0, cnt + 1):
                        return True
            return False
        if part(qa, 0, 0):
            return False
    return True

def rows_of(cols, N):
    return [''.join('1' if c >> r & 1 else '0' for c in cols) for r in range(N)]

def part2(maxN):
    for N in range(2, maxN + 1):
        cs = colsets(N)
        best_e = best_p = 0
        ex_e = ex_p = None
        for k in range(len(cs), 0, -1):
            if best_e:
                break
            for sub in itertools.combinations(cs, k):
                if exact_ok_cols(list(sub), N):
                    best_e, ex_e = k, sub
                    break
        for k in range(len(cs), 0, -1):
            if best_p:
                break
            for sub in itertools.combinations(cs, k):
                F = fam(rows_of(list(sub), N))
                if pairwise_cover(F, list(range(k))):
                    best_p, ex_p = k, sub
                    break
        print('N=%d rows: max atoms, exact condition = %d (e.g. rows %s); pairwise coverage = %d'
              % (N, best_e, rows_of(list(ex_e), N), best_p))

def crosscheck(maxN):
    """Q-criterion == direct clause criterion, on every column set for N <= maxN."""
    bad = tot = 0
    for N in range(2, maxN + 1):
        cs = colsets(N)
        for k in range(1, len(cs) + 1):
            for sub in itertools.combinations(cs, k):
                F = fam(rows_of(list(sub), N))
                tot += 1
                if exact_ok_cols(list(sub), N) != exact_condition(F, list(range(k))):
                    bad += 1
    print('Q-criterion vs clause criterion: %d column sets, %d disagreements' % (tot, bad))

if __name__ == '__main__':
    mode = sys.argv[1]
    if mode == 'part1':
        part1('rows3', ['100', '010', '001'])
        part1('rows3+all-tensor', ['100', '010', '001', '111'])
        part1('F2 (not pairwise)', ['00', '01', '10'])
        part1('equal-only', ['11', '00'])
        part1('complementary', ['10', '01'])
        part1('F4 (not pairwise)', ['1111', '1000', '0100', '0010'])
    elif mode == 'part2':
        crosscheck(4)
        part2(int(sys.argv[2]))
