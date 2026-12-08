"""Agent SPEC's bounded checks.  Run: python3 -I spec_checks.py [section ...]

Sections (each prints its seed and bounds):
  A  T7 on I.2's module against check_B_I2's nine contexts, with ablations
  B  T7 on random unary modules (private a, public c), with ablations
  C  the coordinator's split of T1/T2 on random star bracketings
  D  hiding: adequacy (HA), staging (iv), coherence (iii), and two ablations
  E  T6: the identity wire and the swap wire, with labels and support
  F  the counting probe for (Rig_pub): [+b,-b,+e] against [-e,a] + [-e,d]
"""
import collections
import os
import random
import sys
import time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from spec_lib import *  # noqa
from spec_lib import _alpha_equiv  # noqa
import check_A_examples  # noqa  (definitions only; its main is guarded)

X, Y, Z = V('X'), V('Y'), V('Z')


def finite(*exs):
    return all(e.probably_finite() for e in exs)


def ents(ex):
    return ex.entries()


# ---------------------------------------------------------------- A

def section_A():
    print('== A: T7 on I.2, bound 6 vertices')
    psi = [(ray(+1, 'a', X), ray(+1, 'b', X)), (ray(-1, 'b', ZERO),), (ray(-1, 'a', Y), ray(+1, 'c', Y))]
    P = {'a', 'b'}
    exP, R, Sig = enrich(psi, P, 6)
    pub = [t for t in Sig if colour(t) not in P]
    print('   R =', ' + '.join(show_lstar(s) for s in R), ' public support =', show_star(pub))
    K4 = gadget(R)
    print('   K4 =', ' + '.join(show_lstar(s) for s in K4))
    cands = {
        'lab+supp': (R, Sig),
        'lab+stubs': (R + stubs(pub), []),
        'K4+stubs': (K4 + stubs(pub), []),
        'K1 plain': (plain_of(R), []),
        'K2 plain+stubs': (plain_of(R) + stubs(pub), []),
        'lab, no supp': (R, []),
    }
    contexts = {
        '{}': [],
        '[-c(1)]': [(ray(-1, 'c', ONE),)],
        '[-c(0)]': [(ray(-1, 'c', ZERO),)],
        '[+c(0)]': [(ray(+1, 'c', ZERO),)],
        '[-c(Z)]': [(ray(-1, 'c', Z),)],
        '[-c(1)] + [+c(0)]': [(ray(-1, 'c', ONE),), (ray(+1, 'c', ZERO),)],
        '[-c(1)] + [-c(0)]': [(ray(-1, 'c', ONE),), (ray(-1, 'c', ZERO),)],
        '[+c(0), -c(1)]': [(ray(+1, 'c', ZERO), ray(-1, 'c', ONE))],
        '[-c(1), m] + [-c(Z), m]': [(ray(-1, 'c', ONE), neutral(Fn('m'))), (ray(-1, 'c', Z), neutral(Fn('m')))],
    }
    tally = collections.Counter()
    for name, T in contexts.items():
        U = Execution(T + psi, 6)
        line = '   %-26s union %-24s' % (name, entries_str(ents(U)))
        for k, (L, S) in cands.items():
            E = SExec(T + L, 6, support=S, max_ports=16)
            ok = eq_counts(ents(E), ents(U))
            tally[k] += ok
            line += ' %s:%s' % (k.split()[0], 'ok' if ok else entries_str(ents(E)))
        print(line)
    print('   agreements counting classes, out of %d:' % len(contexts), dict(tally))


# ---------------------------------------------------------------- B

def rand_module(rng, cols, ground=False, k=3, nstars=(2, 3), terms=None):
    terms = terms or [ZERO, ONE, X, Y, X]

    def rr():
        if rng.random() < 0.08:
            return neutral(Fn('n'))
        pol = rng.choice([+1, -1])
        col = rng.choice(cols)
        if ground:
            return ray(pol, col)
        return ray(pol, col, rng.choice(terms))
    return [tuple(rr() for _ in range(rng.randint(1, k))) for _ in range(rng.randint(*nstars))]


def rand_context(rng, cols, ground=False):
    def rr():
        if rng.random() < 0.2:
            return neutral(Fn('m'))
        pol = rng.choice([+1, -1])
        col = rng.choice(cols)
        if ground:
            return ray(pol, col)
        return ray(pol, col, rng.choice([ZERO, ONE, Z]))
    return [tuple(rr() for _ in range(rng.randint(1, 2))) for _ in range(rng.randint(1, 2))]


def instantiated(R):
    return any(not _alpha_equiv(v, l) for s in R for (v, l) in s)


def dropped(exP, psi):
    used = set()
    for c in exP.classes:
        used.update(c['labels'])
    return any(i not in used for i in range(len(psi)))


def section_B(seed=61, modules=160, contexts=6, nmax=6):
    print('== B: T7 on random unary modules (private a, public c), seed %d, %d modules x %d '
          'contexts, bound %d' % (seed, modules, contexts, nmax))
    rng = random.Random(seed)
    names = ['lab+supp', 'lab+stubs', 'K4+stubs', 'K1 plain', 'K2 plain+stubs', 'lab, no supp']
    st = {k: collections.Counter() for k in names}
    kept = 0
    flags = collections.Counter()
    for _ in range(modules):
        psi = rand_module(rng, ['a', 'a', 'c'])
        exP, R, Sig = enrich(psi, {'a'}, nmax)
        if not exP.probably_finite() or len(R) > 6:
            continue
        pub = [t for t in Sig if colour(t) != 'a']
        try:
            K4 = gadget(R)
        except AssertionError:
            print('   gadget failed on', psi)
            continue
        cands = {
            'lab+supp': (R, Sig), 'lab+stubs': (R + stubs(pub), []), 'K4+stubs': (K4 + stubs(pub), []),
            'K1 plain': (plain_of(R), []), 'K2 plain+stubs': (plain_of(R) + stubs(pub), []),
            'lab, no supp': (R, []),
        }
        inst, drop = instantiated(R), dropped(exP, psi)
        for _ in range(contexts):
            T = rand_context(rng, ['c'])
            U = Execution(T + psi, nmax)
            if not U.probably_finite():
                continue
            res = {}
            base = ents(SExec(T + R, nmax, support=Sig, max_ports=16))
            for k, (L, S) in cands.items():
                E = SExec(T + L, nmax, support=S, max_ports=16)
                if not E.probably_finite():
                    break
                res[k] = (eq_sets(ents(E), ents(U)), eq_counts(ents(E), ents(U)),
                          eq_counts(ents(E), base))
            if len(res) < len(cands):
                continue
            kept += 1
            flags['instantiated R'] += inst
            flags['drop-out'] += drop
            for k in names:
                st[k]['sets'] += res[k][0]
                st[k]['counts'] += res[k][1]
                st[k]['same classes as lab+supp'] += res[k][2]
    print('   (module, context) pairs kept: %d; of them with an instantiated label: %d, with drop-out: %d'
          % (kept, flags['instantiated R'], flags['drop-out']))
    for k in names:
        print('   %-15s agrees with the union on sets %d/%d, counting %d/%d; same entry multiset as '
              'lab+supp %d/%d' % (k, st[k]['sets'], kept, st[k]['counts'], kept,
                                  st[k]['same classes as lab+supp'], kept))


# ---------------------------------------------------------------- C

def section_C(seed=71, trials=700, nmax=6):
    print('== C: the split on random star bracketings (unary, colours a and c), seed %d, %d trials, '
          'bound %d' % (seed, trials, nmax))
    rng = random.Random(seed)
    tab = collections.Counter()
    fails = []
    for _ in range(trials):
        psi = rand_module(rng, ['a', 'c'], k=3)
        psi2 = rand_module(rng, ['a', 'c'], k=2, nstars=(1, 2))
        ex = Execution(psi, nmax)
        U = Execution(list(psi2) + list(psi), nmax)
        S_ = Execution(list(psi2) + ex.as_constellation(), nmax)
        if not finite(ex, U, S_):
            continue
        cond = check_A_examples.conditions(psi, psi2, ex)
        eu, es = ents(U), ents(S_)
        tab['kept'] += 1
        sep, l1, l2 = cond['Sep'], cond['L1'], cond['L2']
        if l1 and l2:
            tab['L1&L2'] += 1
            ok = set(es) <= set(eu)
            tab['L1&L2: S subset U'] += ok
            if not ok:
                fails.append(('L1&L2 but S not in U', psi, psi2))
            # finite here, so the classes of psi are trees and rigid: q injective
            okc = all(es[e] <= eu.get(e, 0) for e in es)
            tab['L1&L2 (finite): |S_e| <= |U_e|'] += okc
            if not okc:
                fails.append(('L1&L2, finite, but |S_e| > |U_e|', psi, psi2))
        if sep:
            tab['Sep'] += 1
            ok = set(eu) <= set(es)
            tab['Sep: U subset S'] += ok
            if not ok:
                fails.append(('Sep but U not in S', psi, psi2))
            okc = all(eu[e] <= es.get(e, 0) for e in eu)
            tab['Sep: |U_e| <= |S_e|'] += okc
            if not okc:
                fails.append(('Sep but |U_e| > |S_e|', psi, psi2))
        if sep and l1 and l2:
            tab['all three'] += 1
            tab['all three (finite): equal counts'] += (eu == es)
        if set(eu) != set(es):
            tab['sets differ'] += 1
            if not set(eu) <= set(es):
                tab['  some union-only entry'] += 1
                tab['  ... and Sep fails'] += (not sep)
            if not set(es) <= set(eu):
                tab['  some staged-only entry'] += 1
                tab['  ... and L1 or L2 fails'] += (not (l1 and l2))
    for k in ['kept', 'L1&L2', 'L1&L2: S subset U', 'L1&L2 (finite): |S_e| <= |U_e|', 'Sep',
              'Sep: U subset S', 'Sep: |U_e| <= |S_e|', 'all three', 'all three (finite): equal counts',
              'sets differ', '  some union-only entry', '  ... and Sep fails',
              '  some staged-only entry', '  ... and L1 or L2 fails']:
        print('   %-36s %d' % (k, tab[k]))
    for f in fails[:5]:
        print('   FAIL', f[0], ' + '.join(show_star([r[0] for r in s]) for s in f[1]), '|',
              ' + '.join(show_star([r[0] for r in s]) for s in f[2]))
    print('   prediction failures:', len(fails))


# ---------------------------------------------------------------- D

def section_D(seed=81, modules=220, contexts=5, nmax=6):
    print('== D: hiding on random modules (private a; public c, to be hidden; public e), seed %d, '
          '%d modules x %d contexts, bound %d' % (seed, modules, contexts, nmax))
    rng = random.Random(seed)
    tab = collections.Counter()
    fails = []
    for _ in range(modules):
        psi = rand_module(rng, ['a', 'c', 'e'], k=3)
        exP, R, Sig = enrich(psi, {'a'}, nmax)
        if not exP.probably_finite() or len(R) > 6:
            continue
        hc, Rc, Sc = hide(R, Sig, {'c'}, nmax)
        exPc, Rpc, _ = enrich(psi, {'a', 'c'}, nmax)
        he, Re, Se = hide(R, Sig, {'e'}, nmax)
        if not finite(hc, exPc, he) or len(Rc) > 6 or len(Re) > 6:
            continue
        hce, Rce, _ = hide(Rc, Sc, {'e'}, nmax)
        hec, Rec, _ = hide(Re, Se, {'c'}, nmax)
        hboth, Rb, _ = hide(R, Sig, {'c', 'e'}, nmax)
        if not finite(hce, hec, hboth):
            continue
        tab['modules kept'] += 1
        tab['  with drop-out in the a- or c-stage'] += dropped(exP, psi) or dropped(exPc, psi)
        tab['  with an instantiated label after hiding c'] += instantiated(Rc)
        # (iv) staging
        m1, m2 = lmultiset(Rc), lmultiset(Rpc)
        tab['(iv) hide_c(Ex^_a) = Ex^_{a,c}: sets'] += (set(m1) == set(m2))
        tab['(iv) ... multisets'] += (m1 == m2)
        if set(m1) != set(m2):
            fails.append(('(iv) sets', psi))
        # (iii) coherence
        a1, a2, a3 = lmultiset(Rce), lmultiset(Rec), lmultiset(Rb)
        tab['(iii) hide_e hide_c = hide_c hide_e = hide_{c,e}: sets'] += (set(a1) == set(a2) == set(a3))
        tab['(iii) ... multisets'] += (a1 == a2 == a3)
        if not (set(a1) == set(a2) == set(a3)):
            fails.append(('(iii) sets', psi))
        # ablations of hiding: drop the support, or drop the labels
        _, Rc_ns, Sc_ns = hide(R, [], {'c'}, nmax)        # saturation only relative to labels(R)
        Rp = plain_of(R)
        _, Rc_pl, Sc_pl = hide(Rp, [], {'c'}, nmax)       # plain values, no support
        for _ in range(contexts):
            T = rand_context(rng, ['e'])
            X_ = SExec(T + R, nmax, support=Sig, max_ports=16)
            H = SExec(T + Rc, nmax, support=Sc, max_ports=16)
            Uq = Execution(T + psi, nmax)
            Hns = SExec(T + Rc_ns, nmax, support=Sc_ns, max_ports=16)
            Hpl = SExec(T + Rc_pl, nmax, support=Sc_pl, max_ports=16)
            if not finite(X_, H, Uq, Hns, Hpl):
                continue
            tab['(module, context) pairs'] += 1
            tab['HA: Ex(hide_c X + T) = Ex(X + T), sets'] += eq_sets(ents(H), ents(X_))
            tab['HA ... counting'] += eq_counts(ents(H), ents(X_))
            tab['T7+HA: Ex(hide_c X + T) = Ex(Psi + T), sets'] += eq_sets(ents(H), ents(Uq))
            tab['T7+HA ... counting'] += eq_counts(ents(H), ents(Uq))
            tab['ablation, no support in hide_c: sets agree'] += eq_sets(ents(Hns), ents(X_))
            tab['ablation, plain values, no support: sets agree'] += eq_sets(ents(Hpl), ents(X_))
            if not eq_sets(ents(H), ents(X_)):
                fails.append(('HA sets', psi, T))
    order = ['modules kept', '  with drop-out in the a- or c-stage', '  with an instantiated label after hiding c',
             '(iv) hide_c(Ex^_a) = Ex^_{a,c}: sets', '(iv) ... multisets',
             '(iii) hide_e hide_c = hide_c hide_e = hide_{c,e}: sets', '(iii) ... multisets',
             '(module, context) pairs', 'HA: Ex(hide_c X + T) = Ex(X + T), sets', 'HA ... counting',
             'T7+HA: Ex(hide_c X + T) = Ex(Psi + T), sets', 'T7+HA ... counting',
             'ablation, no support in hide_c: sets agree', 'ablation, plain values, no support: sets agree']
    for k in order:
        print('   %-52s %d' % (k, tab[k]))
    for f in fails[:5]:
        print('   FAIL', f[0], ' + '.join(show_star([r[0] for r in s]) for s in f[1]))
    print('   prediction failures:', len(fails))


def section_D_examples(nmax=6):
    print('== D, worked examples, bound %d' % nmax)
    # drop-out: the dropped star's c-template must stay in the support when hiding c
    psi = [(ray(-1, 'a'), ray(+1, 'a'), ray(+1, 'a'), ray(+1, 'c')), (ray(-1, 'c'), neutral(Fn('n')))]
    exP, R, Sig = enrich(psi, {'a'}, nmax)
    _, Rc, Sc = hide(R, Sig, {'c'}, nmax)
    _, Rc_ns, _ = hide(R, [], {'c'}, nmax)
    _, Rpc, _ = enrich(psi, {'a', 'c'}, nmax)
    print('   drop-out: Psi = [-a,+a,+a,+c] + [-c,n], P = {a}, hide c')
    print('     Ex^_a residuals:', ' + '.join(show_lstar(s) for s in R))
    print('     hide_c with support:', ' + '.join(show_lstar(s) for s in Rc) or '(none)',
          '| without support:', ' + '.join(show_lstar(s) for s in Rc_ns) or '(none)',
          '| Ex^_{a,c}(Psi):', ' + '.join(show_lstar(s) for s in Rpc) or '(none)')
    # witness symmetry: staging on counts fails without rigidity
    psi = [(ray(+1, 'b'), ray(-1, 'b'), ray(+1, 'e')), (ray(-1, 'e'), neutral(Fn('a'))),
           (ray(-1, 'e'), neutral(Fn('d')))]
    exP, R, Sig = enrich(psi, {'b'}, 4)
    _, Re, _ = hide(R, Sig, {'e'}, 6, max_ports=16)
    _, Rbe, _ = enrich(psi, {'b', 'e'}, 6)
    m1, m2 = lmultiset(Re), lmultiset(Rbe)
    key = canon_lstar((neutral(Fn('a')), neutral(Fn('d'))))
    print('   symmetry: Psi = [+b,-b,+e] + [-e,a] + [-e,d], P = {b}, hide e (b-cycles up to 4 stars)')
    print('     residual [a, d]: hide_e(Ex^_b(Psi)) has %d, Ex^_{b,e}(Psi) has %d' % (m1[key], m2[key]))


# ---------------------------------------------------------------- E

def section_E(nmax=6):
    print('== E: T6, a cycle-only public link executed with labels and support, bound %d' % nmax)
    # identity wire
    psi = [(ray(+1, 'c'), ray(-1, 'c'))]
    Xl = [()]  # the closed residuals (entry []), one copy suffices for sets
    Sig = [ray(+1, 'c')[0], ray(-1, 'c')[0]]
    T = [(ray(+1, 'c'), neutral(Fn('m'))), (ray(-1, 'c'), neutral(Fn('n')))]
    U = Execution(T + psi, nmax)
    E = SExec(T + Xl, nmax, support=Sig)
    print('   identity wire [+c,-c] against [+c,m] + [-c,n]: union', entries_str(ents(U)),
          '| executed', entries_str(ents(E)), '| sets equal:', eq_sets(ents(U), ents(E)))
    # swap wire
    Z1, Z2, W1, W2 = V('Z1'), V('Z2'), V('W1'), V('W2')
    psi = [(ray(-1, 'c', X, Y), ray(+1, 'b', Y, X)), (ray(-1, 'b', V('U'), V('V')), ray(+1, 'c', V('U'), V('V')))]
    ex_all = Execution(psi, nmax)
    print('   swap wire Psi =', ' + '.join(show_star([r[0] for r in s]) for s in psi))
    print('     Ex(Psi) within the bound:', entries_str(ents(ex_all)))
    Sig = [ray(-1, 'c', X, Y)[0], ray(+1, 'c', V('U'), V('V'))[0]]
    T = [(ray(+1, 'c', Z1, Z2), neutral(Fn('m', Z1, Z2))), (ray(-1, 'c', W1, W2), neutral(Fn('n', W1, W2)))]
    U = Execution(T + psi, nmax)
    E = SExec(T + [()], nmax, support=Sig)
    print('     against [+c(Z1,Z2), m(Z1,Z2)] + [-c(W1,W2), n(W1,W2)]: union', entries_str(ents(U)))
    print('     executed with labels and support:', entries_str(ents(E)),
          '| sets equal:', eq_sets(ents(U), ents(E)))
    # the two-probe count test on the identity wire: [p_r, m] + [p_s]
    psi = [(ray(+1, 'c'), ray(-1, 'c'))]
    T = [(ray(-1, 'c'), neutral(Fn('m'))), (ray(+1, 'c'),)]
    U = Execution(T + psi, nmax)
    E = SExec(T + [()], nmax, support=[ray(+1, 'c')[0], ray(-1, 'c')[0]])
    print('   identity wire against [-c,m] + [+c]: union', entries_str(ents(U)), '| executed',
          entries_str(ents(E)))


# ---------------------------------------------------------------- F

def section_F():
    print('== F: (Rig_pub) fails for [+b,-b,+e] (b private): T7 counting against [-e,a] + [-e,d]')
    psi = [(ray(+1, 'b'), ray(-1, 'b'), ray(+1, 'e'))]
    exP, R, Sig = enrich(psi, {'b'}, 4)
    T = [(ray(-1, 'e'), neutral(Fn('a'))), (ray(-1, 'e'), neutral(Fn('d')))]
    U = Execution(T + psi, 6, max_ports=16)
    E = SExec(T + R, 6, support=Sig, max_ports=16)
    key = canon_star([neutral(Fn('a'))[0], neutral(Fn('d'))[0]])
    print('   P-classes found (b-cycles up to 4 stars):', len(R))
    print('   entry [a, d]: union %d, labelled %d (bound 6 vertices; every class with this entry has '
          '2 + 2 vertices)' % (ents(U).get(key, 0), ents(E).get(key, 0)))


if __name__ == '__main__':
    secs = sys.argv[1:] or ['A', 'F', 'E', 'D_examples', 'B', 'C', 'D']
    for s in secs:
        t0 = time.time()
        globals()['section_' + s]()
        print('   (%.0f s)' % (time.time() - t0))
        sys.stdout.flush()
