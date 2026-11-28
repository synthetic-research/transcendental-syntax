"""VTa v3: the sequent |- A^perp, B at its root placement {i, o} (claims 2 and 3), my executor.

Tests of the sequent (R00's convention, transported): every typed point [-i(a)], a in T_A, beside
every co-point C of B at o (empty; total single consumers and exhaustive disjoint splits with
<= 4 guards; some pad variants).
(B) Random R_c-admissible arrows A -> B (typed, determinate, disjoint guards from exhaustive or
    non-exhaustive guard families, non-linear guards included): member iff exhaustive?
(C) Non-determinate members: the generic output and one-generic-alternative arrows: members? how
    many graph probes [-i(c)] + [+o(d)] do they pass per c?
(D) The singleton codomain: f = [+i(w), -o(v:1)] (non-determinate) against const * =
    [+i(w), -o(*)] over a broad family of typed observers at {i, o}.
"""
import itertools
import os
import random
import sys
import time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from vta import (ONE, TWO, THREE, Sum, Prod, sname, terms, values, instances, ray, pad, Vr, Fn,  # noqa: E402
                 LCON, RCON, verdict, unifiable, cstr, typed, tstr, tvars, subst, UNIT, pair)


def guard_families(s, max_alts=4, exhaustive=True):
    T = terms(s)
    V = set(values(s))
    out = []
    for k in range(1, max_alts + 1):
        for G in itertools.combinations(T, k):
            if all(not unifiable(g, h) for g, h in itertools.combinations(G, 2)):
                cov = set()
                for g in G:
                    cov |= instances(g)
                if (cov == V) == exhaustive:
                    out.append(list(G))
    return out


def copoints(s, site, max_alts=4, rng=None):
    out = [[]]
    for G in guard_families(s, max_alts, True):
        out.append([[ray(+1, site, g)] for g in G])
    if rng is not None:
        fams = guard_families(s, max_alts, True)
        for G in rng.sample(fams, min(3, len(fams))):
            out.append([[ray(+1, site, g), pad(RCON)] for g in G])
    return out


def rename_vars(t, tag):
    return subst(t, {k: Vr('%s%s' % (tag, k), so) for k, so in tvars(t).items()})


def det_output(g, sB, rng):
    """an output term in T_B whose case-typed variables all occur in the guard g (determinate)"""
    gv = tvars(g)
    by = {}
    for k, so in gv.items():
        by.setdefault(so, []).append(k)
    t = rng.choice(terms(sB))
    m = {}
    for k, so in tvars(t).items():
        if so in by and rng.random() < 0.7:
            m[k] = Vr(rng.choice(by[so]), so)
        else:
            m[k] = rng.choice(values(so))
    return subst(t, m)


def arrow(G, outs, si='i', so='o'):
    return [[ray(+1, si, g), ray(-1, so, t)] for g, t in zip(G, outs)]


def main():
    rng = random.Random(7)
    t00 = time.time()
    pairs = [(TWO, TWO), (THREE, TWO), (TWO, THREE), (Prod(TWO, TWO), TWO), (TWO, Prod(TWO, TWO)),
             (Prod(ONE, ONE), THREE), (Sum(ONE, Prod(ONE, ONE)), TWO), (TWO, ONE), (Prod(TWO, ONE), Prod(ONE, ONE))]
    print('== (B) member iff exhaustive, (C) non-determinate members ==')
    tot_bad = 0
    tot_arrows = 0
    tot_ovf = 0
    for A, B in pairs:
        t0 = time.time()
        TY = {'i': A, 'o': B}
        pts = [[[ray(-1, 'i', a)]] for a in terms(A)]
        pts += [[[ray(-1, 'i', a), pad(LCON)]] for a in rng.sample(terms(A), 2)]
        cps = copoints(B, 'o', max_alts=4 if len(values(B)) <= 3 else 3, rng=rng)
        tests = [P + C for P in pts for C in cps]
        exh = guard_families(A, 4 if len(values(A)) <= 3 else 3, True)
        nex = guard_families(A, 3, False)
        arrows = []
        for _ in range(14):
            G = rng.choice(exh)
            arrows.append(('exhaustive', arrow(G, [det_output(g, B, rng) for g in G])))
        for _ in range(8 if nex else 0):
            G = rng.choice(nex)
            arrows.append(('non-exhaustive', arrow(G, [det_output(g, B, rng) for g in G])))
        bad = 0
        ovf = 0
        for kind, f in arrows:
            if not typed(f, TY):
                print('   untyped arrow?', cstr(f))
                continue
            mem = True
            for X in tests:
                v = verdict(f, X, TY)
                ovf += v == 'overflow'
                if v != 'pass':
                    mem = False
                    break
            if mem != (kind == 'exhaustive'):
                bad += 1
                print('   MISMATCH', kind, cstr(f))
        tot_bad += bad
        tot_arrows += len(arrows)
        tot_ovf += ovf
        # (C) non-determinate members
        w = Vr('w', A)
        gen_out = [[ray(+1, 'i', w), ray(-1, 'o', Vr('v', B))]]
        G = rng.choice([g for g in exh if len(g) >= 2] or exh)
        outs = [det_output(g, B, rng) for g in G]
        outs[0] = Vr('vv', B) if not tvars(G[0]) or B not in tvars(G[0]).values() else Vr('vv', B)
        one_gen = arrow(G, outs)
        line = []
        for nm, f in [('generic output', gen_out), ('one generic alternative', one_gen)]:
            mem = all(verdict(f, X, TY) == 'pass' for X in tests)
            probes = {}
            for c in values(A):
                probes[repr(c)] = sum(verdict(f, [[ray(-1, 'i', c)], [ray(+1, 'o', d)]], TY) == 'pass'
                                      for d in values(B))
            line.append('%s: member %s, graph probes passed per c %s' % (nm, mem, sorted(probes.values())))
        print('  %-14s %3d tests; %2d arrows; member != exhaustive: %d; overflow %d; %s; %.0f s'
              % ('%s -> %s' % (sname(A), sname(B)), len(tests), len(arrows), bad, ovf, ' | '.join(line),
                 time.time() - t0))
    print('  total: %d arrows, %d mismatches, %d overflow verdicts' % (tot_arrows, tot_bad, tot_ovf))

    print('== (D) a non-determinate member at a singleton codomain versus const * ==')
    for A, B in [(TWO, ONE), (TWO, Prod(ONE, ONE)), (THREE, ONE)]:
        t0 = time.time()
        TY = {'i': A, 'o': B}
        f = [[ray(+1, 'i', Vr('w', A)), ray(-1, 'o', Vr('v', B))]]
        c1 = values(B)[0]
        g = [[ray(+1, 'i', Vr('w', A)), ray(-1, 'o', c1)]]
        obs = []
        TA, TB = terms(A), terms(B)
        # structured observers: points, co-points, probes, blanks, feedback stars
        for a in TA:
            for C in copoints(B, 'o', 3):
                obs.append([[ray(-1, 'i', a)]] + C)
                obs.append([[ray(-1, 'i', a)]] + C + [[]])
            for d in TB:
                obs.append([[ray(-1, 'i', a)], [ray(+1, 'o', d)]])
                obs.append([[ray(-1, 'i', a), ray(+1, 'o', d)]])
        # random typed observers at {i, o}
        for _ in range(1500):
            X = []
            for _k in range(rng.randint(1, 4)):
                st = []
                for _r in range(rng.randint(0, 3)):
                    site = rng.choice(['i', 'o'])
                    t = rng.choice(TA if site == 'i' else TB)
                    t = rename_vars(t, 'r%d' % rng.randint(0, 1))
                    st.append(ray(rng.choice([+1, -1]), site, t))
                if rng.random() < 0.2:
                    st.append(pad(LCON))
                X.append(st)
            if typed(X, TY):
                obs.append(X)
        diff = []
        npass = 0
        ovf = 0
        for X in obs:
            vf, vg = verdict(f, X, TY), verdict(g, X, TY)
            ovf += (vf == 'overflow') + (vg == 'overflow')
            npass += vf == 'pass'
            if (vf == 'pass') != (vg == 'pass'):
                diff.append((cstr(X), vf, vg))
        print('  %s -> %s: f = %s, g = %s; %d typed observers, f passes %d; differences %d; overflow %d; %.0f s'
              % (sname(A), sname(B), cstr(f), cstr(g), len(obs), npass, len(diff), ovf, time.time() - t0))
        for x in diff[:5]:
            print('     DIFF', x)
    print('total time %.0f s' % (time.time() - t00))


if __name__ == '__main__':
    main()
