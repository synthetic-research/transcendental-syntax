"""VDT, claim 1 (D1-e): Adm(A,B)^perp-perp = |- A^perp, B at {i, o}.
(A) Interface tests. Adm is represented by the ground functions (full ground splits); a test is in
    Adm^perp iff every ground function passes it (each class of M_c^gen has a ground representative,
    and verdicts are ~=_c-invariant). For random tests in Adm^perp, every member in a sample
    (non-determinate, padded, eta-variants) must pass. Plus an exhaustive sweep of the cyclic tests
    [-i(a), +o(p)] (+) [] (a, p over all typed terms up to renaming, shared variables included) and of
    two-alternative hub splits: none may be in Adm^perp.
(B) Tests with internal typed sites (TFa's replicating cyclic test, transposed to arrows):
    T(c; d1, d2) = [-i(c)] + sum_e [+o(e), -q(al(e)), -q'(be(e))] + [+q(y), +q'(y)] + [],
    q, q' : 2, al(d1)=a, be(d1)=b, al(d2)=b, be(d2)=a, al(e)=a, be(e)=b otherwise.
    Every ground function must pass; every member with d1, d2 in R_f(c) must fail. Its co-point part
    must be passed by every closed point of B and failed by B's generic point."""
import itertools
import os
import random
import sys
import time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import vx  # noqa: E402
import nf  # noqa: E402
import terms as TM  # noqa: E402
from vx import V, F, ray, pad, ONE, TWO, THREE, Prod, Sum, UNIT, inl, inr, pair, A_, B_  # noqa: E402

VB = 10
NT = int(os.environ.get('VDT_NT', '400'))


def ground_functions(A, B):
    vs = vx.values(A)
    return [vx.rc(list(zip(vs, img))) for img in itertools.product(vx.values(B), repeat=len(vs))]


def nondet_members(A, B, rng, n):
    out = []
    while len(out) < n:
        f = nf.rcand(A, [B], rng, partial=0.0, p_fresh=0.7, p_pad=0.4)
        G = vx.graph_rel(f, A)
        if any(len(ds) >= 2 for ds in G.values()):
            out.append(f)
    return out


def partA(rng):
    for A, B in [(ONE, TWO), (TWO, TWO), (TWO, THREE), (THREE, TWO)]:
        TY = {'i': A, 'o': B}
        sites = {'i': (+1, A), 'o': (-1, B)}
        funs = ground_functions(A, B)
        mems = nondet_members(A, B, rng, 8)
        st = dict(tests=0, in_adm_perp=0, overflow=0, member_checks=0, member_fail=0, cyclic_in_adm_perp=0)
        for n in range(NT):
            T = nf.rtest(sites, rng, p_hub=0.45)
            st['tests'] += 1
            vs = [vx.verdict(g, T, TY, VB=VB) for g in funs]
            if 'overflow' in vs:
                st['overflow'] += 1
                continue
            if any(v != 'pass' for v in vs):
                continue
            st['in_adm_perp'] += 1
            if any(any(r[0] == 'S' and r[2] == 'i' and r[1] < 0 for r in s) and
                   any(r[0] == 'S' and r[2] == 'o' and r[1] > 0 for r in s) for s in T):
                st['cyclic_in_adm_perp'] += 1
            for f in mems:
                v = vx.verdict(f, T, TY, VB=VB)
                st['member_checks'] += 1
                if v == 'overflow':
                    st['overflow'] += 1
                elif v != 'pass':
                    st['member_fail'] += 1
                    print('   COUNTEREXAMPLE', vx.cstr(f), '|', vx.cstr(T))
        # exhaustive sweep of single-star cyclic tests with one blank star
        sweep = dict(single_hubs=0, single_in_adm_perp=0, split_hubs=0, split_in_adm_perp=0, overflow=0)
        for a in TM.terms(A, 'p'):
            for pterm in TM.terms(B, 'p'):
                # shared variables between a and p arise when names coincide with equal sorts
                T = [[ray(-1, 'i', a), ray(+1, 'o', pterm)], []]
                if not vx.typed(T, TY):
                    continue
                sweep['single_hubs'] += 1
                vs = [vx.verdict(g, T, TY, VB=VB) for g in funs]
                if 'overflow' in vs:
                    sweep['overflow'] += 1
                elif all(v == 'pass' for v in vs):
                    sweep['single_in_adm_perp'] += 1
                    print('   CYCLIC TEST IN Adm^perp:', vx.cstr(T))
        for sp in TM.exhaustive_splits(B, 2, 'w')[:6]:
            for a1 in TM.terms(A, 'p')[:6]:
                for a2 in TM.terms(A, 'p')[:6]:
                    T = [[ray(+1, 'o', sp[0]), ray(-1, 'i', a1)], [ray(+1, 'o', sp[1]), ray(-1, 'i', a2)], []]
                    if not vx.typed(T, TY):
                        continue
                    sweep['split_hubs'] += 1
                    vs = [vx.verdict(g, T, TY, VB=VB) for g in funs]
                    if 'overflow' in vs:
                        sweep['overflow'] += 1
                    elif all(v == 'pass' for v in vs):
                        sweep['split_in_adm_perp'] += 1
                        print('   CYCLIC SPLIT TEST IN Adm^perp:', vx.cstr(T))
        print('(A) %s -> %s: %s ; cyclic sweep: %s' % (vx.sname(A), vx.sname(B), st, sweep), flush=True)


def rep_test(c, d1, d2, B, with_point=True):
    al, be = {}, {}
    for e in vx.values(B):
        al[e], be[e] = A_, B_
    al[d2], be[d2] = B_, A_
    T = [[ray(-1, 'i', c)]] if with_point else []
    for e in vx.values(B):
        T.append([ray(+1, 'o', e), ray(-1, 'q', al[e]), ray(-1, 'qq', be[e])])
    y = V('y', TWO)
    T.append([ray(+1, 'q', y), ray(+1, 'qq', y)])
    T.append([])
    return T


def partB(rng):
    for A, B in [(ONE, TWO), (TWO, TWO), (TWO, THREE), (ONE, Prod(TWO, TWO))]:
        TY = {'i': A, 'o': B, 'q': TWO, 'qq': TWO}
        funs = ground_functions(A, B)
        mems = nondet_members(A, B, rng, 10)
        st = dict(tests=0, fun_checks=0, fun_fail=0, mem_checks=0, mem_expected_fail=0, mem_fail=0,
                  mem_pass_when_no_pair=0, overflow=0)
        for c in vx.values(A):
            for d1, d2 in itertools.permutations(vx.values(B), 2):
                if repr(d1) > repr(d2):
                    continue
                T = rep_test(c, d1, d2, B)
                st['tests'] += 1
                for g in funs:
                    v = vx.verdict(g, T, TY, VB=VB)
                    st['fun_checks'] += 1
                    if v == 'overflow':
                        st['overflow'] += 1
                    elif v != 'pass':
                        st['fun_fail'] += 1
                        print('   GROUND FUNCTION FAILS', vx.cstr(g), '|', vx.cstr(T))
                for f in mems:
                    G = vx.graph_rel(f, A)
                    expect_fail = (d1,) in G[c] and (d2,) in G[c]
                    v = vx.verdict(f, T, TY, VB=VB)
                    st['mem_checks'] += 1
                    if v == 'overflow':
                        st['overflow'] += 1
                        continue
                    if expect_fail:
                        st['mem_expected_fail'] += 1
                        if v == 'fail':
                            st['mem_fail'] += 1
                        else:
                            print('   MEMBER WITH d1,d2 PASSES', vx.cstr(f), '|', vx.cstr(T))
        # the co-point part against B's points at o
        TYp = {'o': B, 'q': TWO, 'qq': TWO}
        cp = []
        for d1, d2 in itertools.combinations(vx.values(B), 2):
            C = rep_test(None, d1, d2, B, with_point=False)
            closed = [vx.verdict([[ray(-1, 'o', e)]], C, TYp, VB=VB) for e in vx.values(B)]
            gen = vx.verdict([[ray(-1, 'o', V('w', B))]], C, TYp, VB=VB)
            cp.append((all(v == 'pass' for v in closed), gen))
        print('(B) %s -> %s: %s ; co-point part: closed points all pass / generic point: %s'
              % (vx.sname(A), vx.sname(B), st, sorted(set(cp))), flush=True)
    # the smallest case in full
    T = rep_test(UNIT, A_, B_, TWO)
    TY = {'i': ONE, 'o': TWO, 'q': TWO, 'qq': TWO}
    print('    example test:', vx.cstr(T))
    for name, f in [('generic output [+i(x), -o(v:2)]', vx.rc([(V('x', ONE), V('v', TWO))])),
                    ('const a', vx.rc([(V('x', ONE), A_)])), ('const b', vx.rc([(V('x', ONE), B_)])),
                    ('one-value fresh 1 -> 1x... n/a', None)]:
        if f is None:
            continue
        print('    %-36s %s' % (name, vx.verdict(f, T, TY, VB=12, detail=True)))


def main():
    t0 = time.time()
    rng = random.Random(9090)
    partA(rng)
    print('(%.0fs)' % (time.time() - t0))
    partB(rng)
    print('(%.0fs)' % (time.time() - t0))


if __name__ == '__main__':
    main()
