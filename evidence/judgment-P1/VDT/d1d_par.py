"""VDT, claim 3 at the par-codomain (D1-d), location {i, o0, o1}.
(a) members: mutations of exhaustive splits [+i(pi), -o0(t), -o1(u)], membership against the
    necessity tests [-i(c)] (+) C0 (+) C1 with C0, C1 in {0, eps}, then pairs of co-points;
(b) tree tests: executor against my prediction from the joint graph;
(c) pairs with equal marginals and different joint relations: separated by the tree test at a
    joint tuple of one and not the other;
(d) pairs with equal joint graphs: random tests (cyclic ones included) never separate."""
import itertools
import os
import random
import sys
import time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import vx  # noqa: E402
import nf  # noqa: E402
import terms as TM  # noqa: E402
from vx import V, ray, pad, ONE, TWO, THREE, Prod  # noqa: E402

VB = 10


def joint(f, A):
    return vx.graph_rel(f, A, ('o0', 'o1'))


def marg(G, j):
    return {c: frozenset(d[j] for d in ds) for c, ds in G.items()}


def shape_ok(Phi, A, TY):
    if not vx.typed(Phi, TY):
        return False
    S = [[r for r in st if r[0] == 'S'] for st in Phi]
    if not S:
        return False
    gs = []
    for st in S:
        if len(st) != 3:
            return False
        ins = [r for r in st if r[2] == 'i' and r[1] > 0]
        o0 = [r for r in st if r[2] == 'o0' and r[1] < 0]
        o1 = [r for r in st if r[2] == 'o1' and r[1] < 0]
        if len(ins) != 1 or len(o0) != 1 or len(o1) != 1:
            return False
        gs.append(ins[0][3])
    if any(vx.unifiable(g, h) for g, h in itertools.combinations(gs, 2)):
        return False
    return set().union(*[vx.instances(g) for g in gs]) == set(vx.values(A))


def member(Phi, A, B0, B1, TY, full):
    und = False
    for c in vx.values(A):
        for C0 in ([], [[ray(+1, 'o0', V('w', B0))]]):
            for C1 in ([], [[ray(+1, 'o1', V('w', B1))]]):
                v = vx.verdict(Phi, [[ray(-1, 'i', c)]] + C0 + C1, TY, VB=VB)
                if v == 'fail':
                    return False
                und |= (v == 'overflow')
    for T in full:
        v = vx.verdict(Phi, T, TY, VB=VB)
        if v == 'fail':
            return False
        und |= (v == 'overflow')
    return None if und else True


def main():
    rng = random.Random(8642)
    t0 = time.time()
    for A, B0, B1 in [(TWO, TWO, TWO), (ONE, TWO, TWO), (TWO, TWO, ONE), (THREE, TWO, TWO)]:
        TY = {'i': A, 'o0': B0, 'o1': B1}
        sites = {'i': (+1, A), 'o0': (-1, B0), 'o1': (-1, B1)}
        pts = [[ray(-1, 'i', a)] for a in TM.terms(A, 'p')]
        cps0, cps1 = TM.copoints(B0, 'o0', 2), TM.copoints(B1, 'o1', 2)
        full = [[p] + C0 + C1 for p in pts for C0 in cps0 for C1 in cps1]
        if len(full) > 300:
            full = rng.sample(full, 300)
        st = dict(mutants=0, members=0, disagree=0, overflow=0, tree_tests=0, tree_mismatch=0, tree_ovf=0,
                  marg_pairs=0, marg_sep=0, req_pairs=0, req_tests=0, req_sep=0, req_ovf=0, req_inf=0)
        # (a) membership
        for _ in range(int(os.environ.get('VDT_NMUT', '150'))):
            f = nf.rcand(A, [B0, B1], rng, partial=0.0, p_pad=0.2)
            g = [list(s) for s in f]
            k = rng.randrange(len(g))
            kind = rng.randrange(7)
            if kind == 0:
                g[k] = [r for r in g[k] if not (r[0] == 'S' and r[2] == 'o1')]
            elif kind == 1:
                g.append([ray(-1, 'o0', vx.values(B0)[0]), ray(-1, 'o1', vx.values(B1)[0])])
            elif kind == 2:
                g[k].append(ray(-1, 'o0', vx.values(B0)[0]))
            elif kind == 3:
                g[k] = [r for r in g[k] if not (r[0] == 'S' and r[2] == 'o0')]
                g.append([ray(-1, 'o0', vx.values(B0)[-1])])
            elif kind == 4 and len(g) > 1:
                g.pop(k)
            elif kind == 5:
                g[k].append(pad(vx.LJ))
            m = member(g, A, B0, B1, TY, full)
            st['mutants'] += 1
            if m is None:
                st['overflow'] += 1
                continue
            st['members'] += bool(m)
            if m != shape_ok(g, A, TY):
                st['disagree'] += 1
                print('  MEMBERSHIP DISAGREES', m, vx.cstr(g))
        # (b) tree tests
        cands = [nf.rcand(A, [B0, B1], rng, partial=0.3, p_fresh=0.5) for _ in range(20)]
        for f in cands:
            for _ in range(40):
                T = nf.rtest(sites, rng, p_hub=0.0)
                p = nf.predict(f, T, TY, A, ('o0', 'o1'))
                if p is None:
                    continue
                v = vx.verdict(f, T, TY, VB=VB)
                st['tree_tests'] += 1
                if v == 'overflow':
                    st['tree_ovf'] += 1
                elif v != p:
                    st['tree_mismatch'] += 1
                    print('  TREE MISMATCH', v, p, vx.cstr(f), '|', vx.cstr(T))
        # (c) equal marginals, different joint relations
        for f, g in itertools.combinations(cands, 2):
            Gf, Gg = joint(f, A), joint(g, A)
            if Gf != Gg and marg(Gf, 0) == marg(Gg, 0) and marg(Gf, 1) == marg(Gg, 1):
                st['marg_pairs'] += 1
                c, d = next((c, d) for c in Gf for d in (Gf[c] ^ Gg[c]))
                T = [[ray(-1, 'i', c)], [ray(+1, 'o0', d[0])], [ray(+1, 'o1', d[1])]]
                if vx.verdict(f, T, TY) != vx.verdict(g, T, TY):
                    st['marg_sep'] += 1
        # a hand-made correlated pair: shared versus independent fresh outputs
        sh = vx.rc([(V('x', A), V('v', B0))])
        sh = [[ray(+1, 'i', V('x', A)), ray(-1, 'o0', V('v', B0)), ray(-1, 'o1', V('v', B0) if B0 == B1 else vx.values(B1)[0])]]
        ind = [[ray(+1, 'i', V('x', A)), ray(-1, 'o0', V('v', B0)), ray(-1, 'o1', V('u', B1))]]
        if B0 == B1:
            Gs, Gi = joint(sh, A), joint(ind, A)
            st['marg_pairs'] += 1
            c, d = next((c, d) for c in Gs for d in (Gs[c] ^ Gi[c]))
            T = [[ray(-1, 'i', c)], [ray(+1, 'o0', d[0])], [ray(+1, 'o1', d[1])]]
            if vx.verdict(sh, T, TY) != vx.verdict(ind, T, TY):
                st['marg_sep'] += 1
        # (d) R-equal pairs: each candidate against its ground form (with a pad)
        for f in cands:
            g = []
            for c in vx.values(A):
                hits = [s for s in f if vx.match(vx.guard_of(s), c) is not None]
                if hits:
                    m = vx.match(vx.guard_of(hits[0]), c)
                    g.append([ray(+1, 'i', c), ray(-1, 'o0', vx.subst(vx.outs_of(hits[0], 'o0')[0], m)),
                              ray(-1, 'o1', vx.subst(vx.outs_of(hits[0], 'o1')[0], m)), pad(vx.LJ)])
            st['req_pairs'] += 1
            for _ in range(40):
                T = nf.rtest(sites, rng, p_hub=0.5)
                a, b = vx.verdict(f, T, TY, VB=VB), vx.verdict(g, T, TY, VB=VB)
                st['req_tests'] += 1
                if 'overflow' in (a, b):
                    st['req_ovf'] += 1
                    continue
                st['req_inf'] += ('pass' in (a, b))
                if a != b:
                    st['req_sep'] += 1
                    print('  R-EQUAL SEPARATED', vx.cstr(f), '|', vx.cstr(g), '|', vx.cstr(T))
        print('%s -> %s par %s: %s (%.0fs)' % (vx.sname(A), vx.sname(B0), vx.sname(B1), st, time.time() - t0), flush=True)


if __name__ == '__main__':
    main()
