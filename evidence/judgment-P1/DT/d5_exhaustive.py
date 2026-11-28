"""D5 calibration, exhaustive for tiny types (evidence): EVERY R_c-shaped candidate A -> B built
from the typed terms of A (guards: all pairwise non-unifiable sets, partial ones included) and of
B (outputs: every term up to renaming, each variable either a guard variable of its sort or
fresh). For each candidate, case by case:
  Rel   : the fibres R_f(c) (syntax), the relational copy law (fibres <= 1), the relational
          discard law (fibres nonempty), and whether R_f is a total function;
  stellar (my execution, verdicts on VTa's and VTb's engines):
          copy (par form): delta o f vs (f par f) o delta -- a separating tree test, or a battery
          with no separation; copy (x form) likewise with graph probes at BxB; discard:
          eps o f vs eps_A -- a separating point, or a battery;
          ~=_c to an admissible arrow: the ground function g with R_g = R_f if R_f is a total
          function (battery f vs g), otherwise f is separated from every ground function by a
          graph probe or an uncovered-point test.
The theorem predicts: copy and discard hold  <=>  f ~=_c an admissible arrow  <=>  R_f total
function. Every disagreement is printed."""
import itertools
import os
import random
import sys
import time
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import dt  # noqa: E402
import dt_tests as G  # noqa: E402
from dt import V, ray, pair, ONE, TWO, THREE, Prod  # noqa: E402

NB = int(os.environ.get('DT_NB', '60'))
rng = random.Random(5)


def guard_sets(A):
    ts = dt.vta.terms(A)
    out = []
    for k in range(1, len(ts) + 1):
        for comb in itertools.combinations(ts, k):
            if dt.guards_ok(list(comb)):
                out.append(list(comb))
    return out


def outputs_for(g, B):
    gv = dt.tvars(g)
    res = {}
    for t in dt.vta.terms(B):
        tv = list(dt.tvars(t).items())
        choices = []
        for n, s in tv:
            opts = [('fresh', n)] + [('guard', m) for m, s2 in gv.items() if s2 == s]
            choices.append(opts)
        for pick in itertools.product(*choices):
            m = {}
            for (n, s), (kind, nm) in zip(tv, pick):
                m[n] = V(('F', n), s) if kind == 'fresh' else V(nm, s)
            o = dt.subst(t, m)
            res[repr(dt.canon_ps([[ray(+1, 'i', g), ray(-1, 'o', o)]]))] = o
    return list(res.values())


def candidates(A, B):
    seen = set()
    for gs in guard_sets(A):
        gs = [dt.tag(g, ('G', k)) for k, g in enumerate(gs)]
        per = [outputs_for(g, B) for g in gs]
        for outs in itertools.product(*per):
            f = dt.cand(list(zip(gs, outs)))
            key = dt.canon_ps(f)
            if key not in seen:
                seen.add(key)
                yield f


def sep_battery(X, Y, sites, TY, n):
    for _ in range(n):
        T = G.rand_test(sites, rng)
        v1, v2 = dt.judge(X, T, TY), dt.judge(Y, T, TY)
        if v1 is None or v2 is None:
            continue
        if v1 != v2:
            return True
    return False


def main():
    t0 = time.time()
    grand = {}
    for A, B in [(ONE, ONE), (ONE, TWO), (TWO, ONE), (TWO, TWO), (ONE, Prod(ONE, ONE)), (TWO, THREE)]:
        st = dict(cands=0, rel_fn=0, copy_par=0, copy_x=0, discard=0, laws=0, cong_adm=0,
                  rel_vs_stellar_copy=0, par_vs_x=0, rel_vs_stellar_discard=0, theorem_violations=0,
                  adm_battery_sep=0)
        TY3 = {'i': A, 'o0': B, 'o1': B}
        TYx = {'i': A, 'o': Prod(B, B)}
        TY = {'i': A, 'o': B}
        gfs = [dt.cand(list(zip(dt.values(A), img))) for img in itertools.product(dt.values(B), repeat=len(dt.values(A)))]
        for f in candidates(A, B):
            st['cands'] += 1
            R1 = dt.single_out(dt.R_of(f, A))
            rel_copy = all(len(R1[c]) <= 1 for c in R1)
            rel_disc = all(R1[c] for c in R1)
            rel_fn = rel_copy and rel_disc
            st['rel_fn'] += rel_fn
            # copy, par form
            (L, *_), (R, *_) = dt.copy_par_sides(f, A, B)
            sep = False
            for c in dt.values(A):
                for d0 in dt.values(B):
                    for d1 in dt.values(B):
                        T = [[ray(-1, 'i', c)], [ray(+1, 'o0', d0)], [ray(+1, 'o1', d1)]]
                        if dt.judge(L, T, TY3) != dt.judge(R, T, TY3):
                            sep = True
            if not sep:
                sep = sep_battery(L, R, {'i': (+1, A), 'o0': (-1, B), 'o1': (-1, B)}, TY3, NB)
            cp = not sep
            # copy, x form
            (Lx, *_), (Rx, *_) = dt.copy_times_sides(f, A, B)
            sepx = False
            for c in dt.values(A):
                for d0 in dt.values(B):
                    for d1 in dt.values(B):
                        T = [[ray(-1, 'i', c)], [ray(+1, 'o', pair(d0, d1))]]
                        if dt.judge(Lx, T, TYx) != dt.judge(Rx, T, TYx):
                            sepx = True
            if not sepx:
                sepx = sep_battery(Lx, Rx, {'i': (+1, A), 'o': (-1, Prod(B, B))}, TYx, NB)
            cx = not sepx
            # discard
            E = dt.discard_side(f, B)[0]
            epsA = dt.counit(A)
            sepd = any(dt.judge(E, [[ray(-1, 'i', c)]], {'i': A}) != dt.judge(epsA, [[ray(-1, 'i', c)]], {'i': A})
                       for c in dt.values(A))
            if not sepd:
                sepd = sep_battery(E, epsA, {'i': (+1, A)}, {'i': A}, NB)
            dc = not sepd
            st['copy_par'] += cp
            st['copy_x'] += cx
            st['discard'] += dc
            st['laws'] += (cp and dc)
            if cp != rel_copy or cx != rel_copy:
                st['rel_vs_stellar_copy'] += 1
                print('  COPY: Rel %s, stellar par %s, x %s :' % (rel_copy, cp, cx), dt.cstr(f))
            if cp != cx:
                st['par_vs_x'] += 1
            if dc != rel_disc:
                st['rel_vs_stellar_discard'] += 1
                print('  DISCARD: Rel %s, stellar %s :' % (rel_disc, dc), dt.cstr(f))
            # ~=_c to an admissible arrow
            adm = False
            if rel_fn:
                g = dt.cand([(c, next(iter(R1[c]))) for c in dt.values(A)])
                if sep_battery(f, g, {'i': (+1, A), 'o': (-1, B)}, TY, NB):
                    st['adm_battery_sep'] += 1
                    print('  ADMISSIBLE PARTNER SEPARATED:', dt.cstr(f), dt.cstr(g))
                else:
                    adm = True
            else:
                # separated from every ground function by a probe or by an uncovered point
                for g in gfs:
                    found = False
                    for c in dt.values(A):
                        for d in dt.values(B):
                            T = [[ray(-1, 'i', c)], [ray(+1, 'o', d)]]
                            if dt.judge(f, T, TY) != dt.judge(g, T, TY):
                                found = True
                                break
                        if found:
                            break
                    if not found:
                        print('  NOT SEPARATED FROM A GROUND FUNCTION:', dt.cstr(f), dt.cstr(g))
                        adm = True
            st['cong_adm'] += adm
            if (cp and dc) != adm or adm != rel_fn:
                st['theorem_violations'] += 1
                print('  THEOREM VIOLATION:', dt.cstr(f), cp, dc, adm, rel_fn)
        print('%s -> %s: %s' % (dt.tname(A), dt.tname(B), st), flush=True)
        for k, v in st.items():
            grand[k] = grand.get(k, 0) + v
    print('TOTAL:', grand)
    print('engines (VTa, VTb):', dt.JSTATS)
    print('time %.0f s' % (time.time() - t0))


if __name__ == '__main__':
    main()
