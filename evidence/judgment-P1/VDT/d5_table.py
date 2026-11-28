"""VDT, claims 4-5 (D2-D5): my own enumeration of the R_c-shaped candidates over DT's six type pairs,
my Rel model, and my executor.
Enumeration: guards = every non-empty set of pairwise non-unifiable typed terms of A (up to renaming);
outputs = every typed term of B whose variables are guard variables of the right sort or fresh ones
(sharing allowed), up to renaming of the fresh ones.
For each candidate:
  * the composites delta o f, (f par f) o delta, Diag o f, (f x f) o Diag, eps o f by my wired cut;
    checked against DT's formulas up to ~ps, in U_c (typed, valid splits), nothing frozen, finite;
  * Rel: fibres; copy iff every fibre <= 1; discard iff every fibre >= 1; admissible iff total function;
  * stellar verdicts: a Rel-predicted difference needs an explicit witness test on my executor; a
    Rel-predicted equality gets a battery of NB random tests (separations counted); "~=_c to an
    admissible arrow" is checked against the ground function with the same graph (battery), or by a
    separating probe from every ground function."""
import itertools
import os
import random
import sys
import time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import vx  # noqa: E402
import nf  # noqa: E402
import terms as TM  # noqa: E402
from vx import V, ray, ONE, TWO, THREE, Prod, Sum, UNIT, pair  # noqa: E402

NB = int(os.environ.get('VDT_NB', '30'))
VB = 10
PAIRS = [(ONE, ONE), (ONE, TWO), (TWO, ONE), (TWO, TWO), (ONE, Prod(ONE, ONE)), (TWO, THREE)]


def outputs_for(guard, B):
    gv = {}
    for n, ss in vx.tvars(guard).items():
        gv.setdefault(next(iter(ss)), []).append(n)
    out = []
    seen = set()
    for sh in TM.shapes(B):
        hs = TM.holes(sh, [])

        def rec(i, acc, fresh_sorts):
            if i == len(hs):
                yield list(acc)
                return
            s = hs[i]
            for n in gv.get(s, []):
                acc.append(V(n, s))
                yield from rec(i + 1, acc, fresh_sorts)
                acc.pop()
            for k, fs in enumerate(fresh_sorts):
                if fs == s:
                    acc.append(V('f%d' % k, s))
                    yield from rec(i + 1, acc, fresh_sorts)
                    acc.pop()
            acc.append(V('f%d' % len(fresh_sorts), s))
            fresh_sorts.append(s)
            yield from rec(i + 1, acc, fresh_sorts)
            fresh_sorts.pop()
            acc.pop()
        for fill in rec(0, [], []):
            it = iter(fill)

            def put(t):
                if t[0] == 'H':
                    return next(it)
                if t[0] == 'F':
                    return ('F', t[1], tuple(put(x) for x in t[2]))
                return t
            t = put(sh)
            if repr(t) not in seen:
                seen.add(repr(t))
                out.append(t)
    return out


def candidates(A, B):
    gts = TM.terms(A, 'g')
    out = []
    for k in range(1, len(gts) + 1):
        for gs in itertools.combinations(gts, k):
            if any(vx.unifiable(g, h) for g, h in itertools.combinations(gs, 2)):
                continue
            outs = [outputs_for(g, B) for g in gs]
            for choice in itertools.product(*outs):
                out.append(vx.rc(list(zip(gs, choice))))
    return out


def fresh_of(st):
    gv = set(vx.tvars(vx.guard_of(st)))
    return {n: next(iter(ss)) for r in st if r[0] == 'S' and r[1] < 0 for n, ss in vx.tvars(r[3]).items() if n not in gv}


def battery(X, Y, sites, TY, rng, n):
    sep = ovf = inf_ = 0
    for _ in range(n):
        T = nf.rtest(sites, rng)
        a, b = vx.verdict(X, T, TY, VB=VB), vx.verdict(Y, T, TY, VB=VB)
        if 'overflow' in (a, b):
            ovf += 1
            continue
        if 'pass' in (a, b):
            inf_ += 1
        if a != b:
            sep += 1
            print('      SEPARATION:', vx.cstr(X), '|', vx.cstr(Y), '|', vx.cstr(T))
    return sep, ovf, inf_


def main():
    rng = random.Random(5150)
    t0 = time.time()
    grand = dict(cands=0, disagreements=0, formula_mismatch=0, not_in_Uc=0, frozen=0, infinite=0,
                 bat_tests=0, bat_sep=0, bat_ovf=0, bat_inf=0, witness_fail=0)
    print('| A->B | candidates | total functions | copy (par and x) | discard | ~=_c-admissible | disagreements |')
    for A, B in PAIRS:
        TYc = {'i': A, 'o0': B, 'o1': B}
        TYx = {'i': A, 'o': Prod(B, B)}
        TYd = {'i': A}
        TY = {'i': A, 'o': B}
        cands = candidates(A, B)
        row = dict(cands=len(cands), total=0, copy=0, discard=0, adm=0, dis=0)
        funs = [vx.rc(list(zip(vx.values(A), img))) for img in itertools.product(vx.values(B), repeat=len(vx.values(A)))]
        for f in cands:
            grand['cands'] += 1
            G = vx.graph_rel(f, A)
            fib = {c: {d[0] for d in ds} for c, ds in G.items()}
            rel_copy = all(len(s) <= 1 for s in fib.values())
            rel_disc = all(len(s) >= 1 for s in fib.values())
            rel_total = rel_copy and rel_disc
            # formula side of the fresh-variable criterion
            onevalue = all(len(vx.values(s)) == 1 for st in f for s in fresh_of(st).values())
            if onevalue != rel_copy:
                print('   FRESH-VARIABLE CRITERION FAILS', vx.cstr(f))
                grand['disagreements'] += 1
            # composites
            L, R = vx.copy_par(f, A, B)
            Lx, Rx = vx.copy_times(f, A, B)
            E = vx.discard(f, B)
            for res, ty in ((L, TYc), (R, TYc), (Lx, TYx), (Rx, TYx), (E, TYd)):
                if res['frozen']:
                    grand['frozen'] += 1
                if res['infinite'] or res['overflow']:
                    grand['infinite'] += 1
                if not vx.typed(res['stars'], ty) or not vx.find_splits(res['stars'], ty)[2]:
                    grand['not_in_Uc'] += 1
                    print('   COMPOSITE NOT IN U_c', vx.cstr(res['stars']))
            # DT's formulas
            fL = [[ray(+1, 'i', vx.guard_of(st)), ray(-1, 'o0', vx.outs_of(st, 'o')[0]), ray(-1, 'o1', vx.outs_of(st, 'o')[0])] for st in f]

            def ren(t):
                fr = fresh_of(st)
                return vx.subst(t, {n: V(('copy', n), s) for n, s in fr.items()})
            fR = []
            for st in f:
                fR.append([ray(+1, 'i', vx.guard_of(st)), ray(-1, 'o0', vx.outs_of(st, 'o')[0]), ray(-1, 'o1', ren(vx.outs_of(st, 'o')[0]))])
            fLx = [[ray(+1, 'i', vx.guard_of(st)), ray(-1, 'o', pair(vx.outs_of(st, 'o')[0], vx.outs_of(st, 'o')[0]))] for st in f]
            fRx = []
            for st in f:
                fRx.append([ray(+1, 'i', vx.guard_of(st)), ray(-1, 'o', pair(vx.outs_of(st, 'o')[0], ren(vx.outs_of(st, 'o')[0])))])
            fE = [[ray(+1, 'i', vx.guard_of(st))] for st in f]
            for got, want in ((L, fL), (R, fR), (Lx, fLx), (Rx, fRx), (E, fE)):
                if vx.canon_ps(got['stars']) != vx.canon_ps(want):
                    grand['formula_mismatch'] += 1
                    print('   FORMULA MISMATCH', vx.cstr(got['stars']), 'vs', vx.cstr(want))
            # stellar verdicts
            sitesc = {'i': (+1, A), 'o0': (-1, B), 'o1': (-1, B)}
            sitesx = {'i': (+1, A), 'o': (-1, Prod(B, B))}
            sitesd = {'i': (+1, A)}
            st_copy_par = st_copy_x = st_disc = st_adm = None
            if rel_copy:
                for (X, Y, s_, ty) in ((L['stars'], R['stars'], sitesc, TYc), (Lx['stars'], Rx['stars'], sitesx, TYx)):
                    sep, ovf, inf_ = battery(X, Y, s_, ty, rng, NB)
                    grand['bat_tests'] += NB
                    grand['bat_sep'] += sep
                    grand['bat_ovf'] += ovf
                    grand['bat_inf'] += inf_
                st_copy_par = st_copy_x = True
            else:
                c = next(c for c, s in fib.items() if len(s) >= 2)
                d1, d2 = sorted(fib[c], key=repr)[:2]
                T1 = [[ray(-1, 'i', c)], [ray(+1, 'o0', d1)], [ray(+1, 'o1', d2)]]
                T2 = [[ray(-1, 'i', c)], [ray(+1, 'o', pair(d1, d2))]]
                w1 = (vx.verdict(L['stars'], T1, TYc), vx.verdict(R['stars'], T1, TYc))
                w2 = (vx.verdict(Lx['stars'], T2, TYx), vx.verdict(Rx['stars'], T2, TYx))
                if w1 != ('fail', 'pass') or w2 != ('fail', 'pass'):
                    grand['witness_fail'] += 1
                    print('   COPY WITNESS FAILED', vx.cstr(f), w1, w2)
                st_copy_par = st_copy_x = False
            if rel_disc:
                sep, ovf, inf_ = battery(E['stars'], vx.eps(A), sitesd, TYd, rng, NB)
                grand['bat_tests'] += NB
                grand['bat_sep'] += sep
                grand['bat_ovf'] += ovf
                grand['bat_inf'] += inf_
                st_disc = True
            else:
                c = next(c for c, s in fib.items() if not s)
                T = [[ray(-1, 'i', c)], []]
                w = (vx.verdict(E['stars'], T, TYd), vx.verdict(vx.eps(A), T, TYd))
                if w != ('pass', 'fail'):
                    grand['witness_fail'] += 1
                    print('   DISCARD WITNESS FAILED', vx.cstr(f), w)
                st_disc = False
            if rel_total:
                g = vx.rc([(c, next(iter(fib[c]))) for c in vx.values(A)])
                sep, ovf, inf_ = battery(f, g, {'i': (+1, A), 'o': (-1, B)}, TY, rng, NB)
                grand['bat_tests'] += NB
                grand['bat_sep'] += sep
                grand['bat_ovf'] += ovf
                grand['bat_inf'] += inf_
                st_adm = True
            else:
                # separate from every ground function by a probe (with a blank star where needed)
                allsep = True
                for g in funs:
                    found = False
                    for c in vx.values(A):
                        for d in vx.values(B):
                            for extra in ([], [[]]):
                                T = [[ray(-1, 'i', c)], [ray(+1, 'o', d)]] + extra
                                if vx.verdict(f, T, TY) != vx.verdict(g, T, TY):
                                    found = True
                                    break
                            if found:
                                break
                        if found:
                            break
                    allsep = allsep and found
                if not allsep:
                    grand['witness_fail'] += 1
                    print('   NOT SEPARATED FROM SOME GROUND FUNCTION', vx.cstr(f))
                st_adm = False
            row['total'] += rel_total
            row['copy'] += (st_copy_par and st_copy_x)
            row['discard'] += st_disc
            row['adm'] += st_adm
            dis = (st_copy_par != rel_copy) or (st_copy_x != rel_copy) or (st_disc != rel_disc) or (st_adm != rel_total)
            # the theorem: copy and discard  <=>  admissible  <=>  total  <=>  exhaustive and one-value
            thm = ((st_copy_par and st_disc) == st_adm == rel_total == (rel_disc and onevalue))
            if dis or not thm:
                row['dis'] += 1
                grand['disagreements'] += 1
        print('| %s->%s | %d | %d | %d | %d | %d | %d |' % (vx.sname(A), vx.sname(B), row['cands'], row['total'], row['copy'],
                                                     row['discard'], row['adm'], row['dis']), flush=True)
    print('totals:', grand, '(%.0fs)' % (time.time() - t0))


if __name__ == '__main__':
    main()
