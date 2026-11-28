"""VTa v5: location (claim 6), my executor.

(U) VH's untyped test [+l(l)] + [] in the untyped universe (typing off, typed duality kept): in
    Bas^perp, rejects every non-closed point; untyped in U_c.
(Q) SB's extra-site test generalised: T_t = sum_c [+l(c), -q(r_c)] + [+q(l)], q an R00 site,
    r_c1 = l for one c1 in [[t]], r otherwise: every closed point passes, t fails when
    |[[t]]| >= 2. Points with one instance versus their instance on random L'-tests.
(C) TFa's cyclic test with case-typed extra sites, at several bounds.
(T) The forest-skeleton claim, completed: random structured tests at L u {q1, q2}. For each test
    in Bas^perp: is the point's skeleton component a tree? does any typed point fail? Run once with
    case-typed extra sites and once with R00 extra sites.
"""
import itertools
import os
import random
import sys
import time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from vta import (ONE, TWO, THREE, Sum, Prod, sname, terms, values, instances, ray, pad, Vr, Fn,  # noqa: E402
                 LCON, RCON, verdict, unifiable, cstr, typed, tstr, tvars, subst, UNIT, pair, A_, B_,
                 skeleton_component_is_tree, inl)
from v3_sequent import guard_families  # noqa: E402


def main():
    rng = random.Random(13)
    t00 = time.time()
    sorts = [TWO, THREE, Prod(ONE, ONE), Prod(TWO, ONE), Sum(ONE, Prod(ONE, ONE)), Prod(TWO, TWO)]
    print('== (U) VH untyped test ==')
    for s in sorts:
        TY = {'l': s}
        T = [[ray(+1, 'l', LCON)], []]
        closed_ok = all(verdict([[ray(-1, 'l', c)]], T, TY, typing=False) == 'pass' for c in values(s))
        nonclosed = [t for t in terms(s) if tvars(t)]
        rej = sum(verdict([[ray(-1, 'l', t)]], T, TY, typing=False) != 'pass' for t in nonclosed)
        typed_v = {verdict([[ray(-1, 'l', c)]], T, TY) for c in values(s)}
        # TFa's generalisation: [+l(t[x := l])] + [] for a variable x of t
        gen_bad = 0
        for t in nonclosed:
            x = list(tvars(t).keys())[0]
            Tg = [[ray(+1, 'l', subst(t, {x: LCON}))], []]
            ok1 = all(verdict([[ray(-1, 'l', c)]], Tg, TY, typing=False) == 'pass' for c in values(s))
            ok2 = verdict([[ray(-1, 'l', t)]], Tg, TY, typing=False) != 'pass'
            gen_bad += not (ok1 and ok2)
        print('  %-10s [+l(l)]+[] untyped: all closed points pass %s; non-closed points rejected %d of %d; typed universe verdicts %s'
              ' | [+l(t[x:=l])]+[]: failures %d of %d'
              % (sname(s), closed_ok, rej, len(nonclosed), typed_v, gen_bad, len(nonclosed)))
    print('== (Q) SB extra-site test, generalised (q an R00 site) ==')
    for s in sorts:
        TY = {'l': s}
        bad = 0
        nmulti = 0
        for t in terms(s):
            it = sorted(instances(t), key=repr)
            if len(it) < 2:
                continue
            nmulti += 1
            c1 = it[0]
            Tt = [[ray(+1, 'l', c), ray(-1, 'q', LCON if c == c1 else RCON)] for c in values(s)] + [[ray(+1, 'q', LCON)]]
            closed = all(verdict([[ray(-1, 'l', c)]], Tt, TY) == 'pass' for c in values(s))
            rej = verdict([[ray(-1, 'l', t)]], Tt, TY) != 'pass'
            bad += not (closed and rej)
        # single-instance points vs their instance on random L'-tests (R00 site q, extra structure)
        diff = 0
        nsing = 0
        for t in terms(s):
            it = instances(t)
            if len(it) != 1 or not tvars(t):
                continue
            nsing += 1
            c = list(it)[0]
            for _ in range(150):
                X = []
                for _k in range(rng.randint(1, 4)):
                    st = []
                    for _r in range(rng.randint(0, 3)):
                        if rng.random() < 0.5:
                            st.append(ray(rng.choice([+1, -1]), 'l', rng.choice(terms(s))))
                        else:
                            st.append(ray(rng.choice([+1, -1]), 'q', rng.choice([LCON, RCON, Vr('rz'), Fn('h', Vr('rz'))])))
                    X.append(st)
                if not typed(X, TY):
                    continue
                if (verdict([[ray(-1, 'l', t)]], X, TY) == 'pass') != (verdict([[ray(-1, 'l', c)]], X, TY) == 'pass'):
                    diff += 1
        print('  %-10s %2d points with >= 2 instances: SB-type test not passed by Bas or not rejecting: %d;'
              ' %d single-instance non-closed points vs their instance, differences %d'
              % (sname(s), nmulti, bad, nsing, diff))
    print('== (C) the cyclic test with case-typed extra sites q, qq : 2 ==')
    TYc = {'l': TWO, 'q': TWO, 'qq': TWO}
    x = Vr('x', TWO)
    Tc = [[ray(+1, 'l', A_), ray(-1, 'q', A_), ray(-1, 'qq', B_)],
          [ray(+1, 'l', B_), ray(-1, 'q', B_), ray(-1, 'qq', A_)],
          [ray(+1, 'q', x), ray(+1, 'qq', x)], []]
    for t in terms(TWO):
        row = []
        for VB in (4, 6, 8, 10, 12, 14):
            v, info = verdict([[ray(-1, 'l', t)]], Tc, TYc, VB=VB, detail=True)
            row.append('%d:%s' % (VB, v))
        tree = skeleton_component_is_tree([[ray(-1, 'l', t)]], Tc, TYc)
        print('  point %-8s %s; point component of the skeleton a tree: %s' % (tstr(t), ' '.join(row), tree))
    print('== (T) random structured tests at L u {q1, q2} ==')
    for label, qsorts in [('case-typed q1:2, q2:2', (TWO, TWO)), ('case-typed q1:3, q2:1', (THREE, ONE)),
                          ('R00 q1, q2', (None, None))]:
        for s in [TWO, THREE]:
            t0 = time.time()
            TY = {'l': s}
            Q = ['q1', 'q2']
            for qn, qs in zip(Q, qsorts):
                if qs is not None:
                    TY[qn] = qs

            def payload(site, share_from):
                qs = TY.get(site)
                if qs is None:
                    return rng.choice([LCON, RCON, Vr('rz'), Fn('h', LCON)])
                cands = [Vr(k, so) for k, so in share_from.items() if so == qs]
                if cands and rng.random() < 0.5:
                    return rng.choice(cands)
                return rng.choice(terms(qs))
            stats = {'tests': 0, 'in Bas^perp': 0, 'tree': 0, 'tree & rejects': 0, 'cyclic': 0,
                     'cyclic & rejects': 0, 'overflow': 0}
            examples = []
            for _ in range(1500):
                G = rng.choice(guard_families(s, 3, True) + [[Vr('w', s)]])
                used = [q for q in Q if rng.random() < 0.6]
                pays = {q: [payload(q, tvars(g)) for g in G] for q in used}
                X = [[ray(+1, 'l', g)] + [ray(-1, q, pays[q][k]) for q in used] for k, g in enumerate(G)]
                for q in used:
                    r = rng.random()
                    if r < 0.35:
                        X.append([ray(+1, q, payload(q, {}))])
                    elif r < 0.6 and TY.get(q) is not None:
                        fams = guard_families(TY[q], 2, rng.random() < 0.7) or guard_families(TY[q], 2, True)
                        H = rng.choice(fams)
                        X += [[ray(+1, q, h)] for h in H]
                    elif r < 0.85:
                        other = [o for o in Q if o != q]
                        o = other[0]
                        z = payload(q, {})
                        X.append([ray(+1, q, z), ray(+1 if rng.random() < 0.5 else -1, o, payload(o, tvars(z)))])
                if rng.random() < 0.3:
                    X.append([])
                if not typed(X, TY):
                    continue
                stats['tests'] += 1
                vs = [verdict([[ray(-1, 'l', c)]], X, TY, VB=8) for c in values(s)]
                stats['overflow'] += sum(v == 'overflow' for v in vs)
                if not all(v == 'pass' for v in vs):
                    continue
                stats['in Bas^perp'] += 1
                tree = skeleton_component_is_tree([[ray(-1, 'l', values(s)[0])]], X, TY)
                rej = [t for t in terms(s) if verdict([[ray(-1, 'l', t)]], X, TY, VB=8) != 'pass']
                if tree:
                    stats['tree'] += 1
                    if rej:
                        stats['tree & rejects'] += 1
                        examples.append(('TREE', cstr(X), [tstr(t) for t in rej]))
                else:
                    stats['cyclic'] += 1
                    if rej:
                        stats['cyclic & rejects'] += 1
                        if len(examples) < 6:
                            examples.append(('cyclic', cstr(X), [tstr(t) for t in rej]))
            print('  %-22s s=%-3s %s; %.0f s' % (label, sname(s), stats, time.time() - t0))
            for e in examples[:3]:
                print('     e.g.', e)
    print('== (T2) deliberately cyclic tests: split at l with - rays at q1 and q2, and one star [+q1, +q2] ==')
    for qs in [TWO, THREE]:
        for s in [TWO, THREE]:
            t0 = time.time()
            TY = {'l': s, 'q1': qs, 'q2': qs}
            stats = {'tests': 0, 'in Bas^perp': 0, 'tree': 0, 'tree & rejects': 0, 'cyclic & rejects': 0,
                     'rejects the generic point': 0}
            ex = []
            for _ in range(600):
                G = rng.choice(guard_families(s, 3, True))
                X = []
                for g in G:
                    gv = [Vr(k, so) for k, so in tvars(g).items() if so == qs]
                    p1 = rng.choice(gv) if gv and rng.random() < 0.3 else rng.choice(values(qs))
                    p2 = rng.choice(gv) if gv and rng.random() < 0.3 else rng.choice(values(qs))
                    X.append([ray(+1, 'l', g), ray(-1, 'q1', p1), ray(-1, 'q2', p2)])
                z = Vr('z', qs)
                z2 = z if rng.random() < 0.6 else rng.choice(terms(qs))
                X.append([ray(+1, 'q1', z), ray(+1, 'q2', z2)])
                if rng.random() < 0.5:
                    X.append([])
                if not typed(X, TY):
                    continue
                stats['tests'] += 1
                if not all(verdict([[ray(-1, 'l', c)]], X, TY, VB=10) == 'pass' for c in values(s)):
                    continue
                stats['in Bas^perp'] += 1
                tree = skeleton_component_is_tree([[ray(-1, 'l', values(s)[0])]], X, TY)
                rej = [t for t in terms(s) if verdict([[ray(-1, 'l', t)]], X, TY, VB=10) != 'pass']
                if tree:
                    stats['tree'] += 1
                    stats['tree & rejects'] += bool(rej)
                elif rej:
                    stats['cyclic & rejects'] += 1
                    if any(t[0] == 'V' for t in rej):
                        stats['rejects the generic point'] += 1
                    if len(ex) < 2:
                        ex.append((cstr(X), [tstr(t) for t in rej]))
            print('  q:%-3s s=%-3s %s; %.0f s' % (sname(qs), sname(s), stats, time.time() - t0))
            for e in ex:
                print('     e.g.', e)
    print('total time %.0f s' % (time.time() - t00))


if __name__ == '__main__':
    main()
