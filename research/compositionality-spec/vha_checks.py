"""Agent VHA's bounded checks of SPEC's Theorem HA and Theorem B(iii), on NON-rigid cases.

Run: python3 -I vha_checks.py SECTION [seed] [trials] [K]

Family: every star (of X and of W) has at least one neutral ray, so a class with entry e has at
most |neutral(e)| vertices, and the weight bound K (total neutral rays <= K) is complete for every
entry with at most K neutral rays, on both sides (residual stars carry all neutral rays of their
class).  Cycles of hidden colours are allowed and frequent; they are bounded by K.

Sections
  HA  hiding adequacy against random enriched contexts W (labels, supports, shared colours):
      Lemma 2.2-2.4 class by class, exp/con, surjectivity, fibres = reattachment sets, the exact
      per-entry counting criterion, Rig_pub sufficiency.
  PR  the probe: for every A-class violating Rig_pub, W_kappa separates counts.
  CO  coherence: hide_e o hide_b, hide_{b,e}, hide_b o hide_e on sets and counts, with the
      injectivity criterion and Rig_pub(A, A u D).
"""
import collections
import random
import sys
import time
import os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from vha_lib import *  # noqa

X_, Y_, Z_ = V('X'), V('Y'), V('Z')


def gen_term(rng, vars_):
    c = rng.random()
    if c < 0.25:
        return ZERO
    if c < 0.35:
        return ONE
    if c < 0.85:
        return rng.choice(vars_)
    return S(rng.choice(vars_))


def generalise(rng, v, tag):
    """A label of which v is an instance: v itself, or v with its argument made a fresh variable."""
    if v[0] == 'c' and v[3] and rng.random() < 0.35:
        return ('c', v[1], v[2], tuple(V(('g', tag, i)) for i in range(len(v[3]))))
    return v


def gen_ray(rng, cols, nullary, vars_, tag):
    pol = rng.choice([+1, -1])
    col = rng.choice(cols)
    if nullary:
        v = ('c', pol, col, ())
    else:
        v = ('c', pol, col, (gen_term(rng, vars_),))
    return (v, generalise(rng, v, tag))


def gen_neutral(rng, vars_, names=('n',)):
    nm = rng.choice(names)
    if rng.random() < 0.5:
        r = ('n', Fn(nm))
    else:
        r = ('n', Fn(nm, rng.choice(vars_)))
    return (r, r)


def gen_X(rng, nullary):
    """A random enriched object over colours b (hidden), e, c, with cycle-prone stars."""
    L = []
    nst = rng.randint(2, 3)
    for i in range(nst):
        vars_ = [X_, Y_]
        rays = []
        if rng.random() < 0.7:  # a cycle star: one +b and one -b
            for pol in (+1, -1):
                t = () if nullary else (gen_term(rng, vars_),)
                v = ('c', pol, 'b', t)
                rays.append((v, generalise(rng, v, (i, pol))))
            for j in range(rng.choice([0, 1, 1, 1, 2])):
                rays.append(gen_ray(rng, ['e', 'c', 'e', 'c', 'b'], nullary, vars_, (i, 'x', j)))
        else:
            for j in range(rng.randint(1, 2)):
                rays.append(gen_ray(rng, ['b', 'e', 'c'], nullary, vars_, (i, 'y', j)))
        rays.append(gen_neutral(rng, vars_))
        rng.shuffle(rays)
        L.append(tuple(rays))
    Sig = []
    for j in range(rng.randint(0, 2)):
        Sig.append(gen_ray(rng, ['b', 'e', 'c'], nullary, [X_, Y_], ('s', j))[1])
    return L, Sig


def gen_W(rng, nullary, cols=('e', 'c')):
    L = []
    for i in range(rng.randint(1, 2)):
        rays = [gen_ray(rng, list(cols), nullary, [Z_], ('w', i, j)) for j in range(rng.randint(1, 2))]
        rays.append(gen_neutral(rng, [Z_], names=('m1', 'm2')))
        L.append(tuple(rays))
    Sig = []
    if rng.random() < 0.4:
        Sig.append(gen_ray(rng, list(cols), nullary, [Z_], ('ws',))[1])
    return L, Sig


def show_obj(L, Sig):
    return ' + '.join(show_lstar(s) for s in L) + '  | Sig = ' + show_star(Sig)


class TrialTimeout(Exception):
    pass


def _alarm(signum, frame):
    raise TrialTimeout()


def with_alarm(sec, fn, *args, **kw):
    """Run fn under a per-trial time limit; None if it is exceeded (the trial is then skipped and
    counted as such)."""
    import signal
    signal.signal(signal.SIGALRM, _alarm)
    signal.alarm(sec)
    try:
        return ('ok', fn(*args, **kw))
    except TrialTimeout:
        return ('timeout', None)
    finally:
        signal.alarm(0)


# ------------------------------------------------------------------ HA

def check_HA(L, Sig, LW, SigW, A, K, tab, fails, label="", B=None):
    hex_, Lp, Sigp = hide(L, Sig, A, K)
    nL, nLp = len(L), len(Lp)
    U = WExec(list(L) + list(LW), K, support=list(Sig) + list(SigW), sel=B)
    Sx = WExec(list(Lp) + list(LW), K, support=list(Sigp) + list(SigW), sel=B)
    if U.truncated or Sx.truncated or hex_.truncated:
        tab['skipped: matchings cap'] += 1
        return None
    tab['pairs'] += 1
    stars_U = list(L) + list(LW)
    stars_S = list(Lp) + list(LW)
    autcache = {}

    def auts_of(i):
        if i not in autcache:
            c = hex_.classes[i]
            autcache[i] = automorphisms(c['labels'], c['matching'])
        return autcache[i]
    # no S-edge has a colour of A (Lemma 2.4, step 4)
    bad = any(colour(stars_S[d['labels'][p[0]]][p[1]][1]) in A for d in Sx.classes
              for (p, q) in d['matching'])
    tab['S has an A-edge (should be 0)'] += bad
    if bad:
        fails.append(('A-edge in S', label))
    # expansion, class by class
    image = {}
    ok_exp = True
    for si, d in enumerate(Sx.classes):
        labs, edges, _ = expand(d, hex_, nLp, nL, stars_S)
        key, _ = canon_diagram(labs, edges)
        if key not in U.bykey:
            ok_exp = False
            fails.append(('exp not a union class', label, show_lstar([(f[1], f[2]) for f in d['free']])))
            continue
        ui = U.bykey[key]
        if U.classes[ui]['lentry'] != d['lentry']:
            ok_exp = False
            fails.append(('exp changes the labelled entry', label))
        image[si] = ui
    tab['Lemma 2.4 (exp is a class, same labelled entry) holds'] += ok_exp
    # surjectivity and contraction
    hit = set(image.values())
    onto = (hit == set(range(len(U.classes))))
    tab['exp onto'] += onto
    if not onto:
        fails.append(('exp not onto', label))
    ok_con = True
    for ui, dl in enumerate(U.classes):
        res, ok22 = contract(dl, stars_U, A, nL, hex_, nLp)
        if not ok22:
            ok_con = False
            fails.append(('Lemma 2.2: an A-component is not an A-class', label))
            continue
        key, _ = canon_diagram(*res)
        if key not in Sx.bykey:
            ok_con = False
            fails.append(('Lemma 2.3: con not a hidden class', label))
            continue
        if image.get(Sx.bykey[key]) != ui:
            ok_con = False
            fails.append(('exp(con(d)) not iso to d', label))
    tab['Lemma 2.2-2.3 (con is a class, exp o con = id) holds'] += ok_con
    # fibres
    fib = collections.defaultdict(set)
    for si, ui in image.items():
        fib[ui].add(si)
    ok_fib = True
    for ui, pre in fib.items():
        si = min(pre)
        reatt = set()
        for (labs, m) in reattachments(Sx.classes[si], hex_, nLp, auts_of):
            key, _ = canon_diagram(labs, m)
            if key not in Sx.bykey:
                ok_fib = False
                fails.append(('a reattachment is not a hidden class', label))
                continue
            reatt.add(Sx.bykey[key])
        if reatt != pre:
            ok_fib = False
            fails.append(('fibre != reattachments', label, len(pre), len(reatt)))
    tab['fibres = reattachment sets'] += ok_fib
    injective = all(len(p) == 1 for p in fib.values())
    tab['exp injective'] += injective
    # sets
    eU, eS = U.entries(), Sx.entries()
    tab['HA sets: same entries'] += (set(eU) == set(eS))
    tab['HA sets: same labelled entries'] += (set(U.lentries()) == set(Sx.lentries()))
    if set(eU) != set(eS):
        fails.append(('HA sets', label))
    # counts: per entry, |S_e| = |U_e| iff exp injective over e (all U_e are finite here)
    ok_crit = True
    for e in set(eU) | set(eS):
        inj_e = all(len(fib[ui]) == 1 for ui, c in enumerate(U.classes) if c['entry'] == e)
        if (eS.get(e, 0) == eU.get(e, 0)) != inj_e:
            ok_crit = False
        if eS.get(e, 0) < eU.get(e, 0):
            ok_crit = False
    tab['per-entry criterion and |S_e| >= |U_e|'] += ok_crit
    if not ok_crit:
        fails.append(('counting criterion', label))
    counts_equal = (eU == eS)
    tab['counts equal'] += counts_equal
    # Rig_pub(A, all) on the hidden classes within the bound
    rig = all(rig_pub(c, A, B)[0] for c in hex_.classes)
    tab['Rig_pub within bound'] += rig
    nonrigid_used = any(not rig_pub(hex_.classes[i], A, B)[0]
                        for d in Sx.classes for i in d['labels'] if i < nLp)
    tab['a non-Rig_pub class occurs in a hidden class'] += nonrigid_used
    if rig and not injective:
        fails.append(('Rig_pub but not injective', label))
    tab['Rig_pub => injective'] += (not rig or injective)
    return {'injective': injective, 'counts_equal': counts_equal, 'rig': rig, 'nonrigid_used': nonrigid_used,
            'cyclic_hidden': any(len(c['matching']) >= len(c['labels']) for c in hex_.classes)}


def section_HA(seed=101, trials=150, K=5, limit=60):
    print('== HA on random enriched X and W, hidden colour b, weight bound K = %d, seed %d, %d trials, '
          'per-trial limit %d s' % (K, seed, trials, limit))
    sys.stdout.flush()
    rng = random.Random(seed)
    tab = collections.Counter()
    fails = []
    examples = []
    t0 = time.time()
    for t in range(trials):
        nullary = rng.random() < 0.5
        L, Sig = gen_X(rng, nullary)
        LW, SigW = gen_W(rng, nullary)
        tl, fl = collections.Counter(), []
        st, r = with_alarm(limit, check_HA, L, Sig, LW, SigW, {'b'}, K, tl, fl, label=t)
        if st == 'timeout':
            tab['skipped: per-trial time limit'] += 1
            continue
        tab.update(tl)
        fails.extend(fl)
        if t % 25 == 0:
            print('   ... trial %d, %.0f s' % (t, time.time() - t0))
            sys.stdout.flush()
        if r is None:
            continue
        tab['  ... with a cyclic b-class within the bound'] += r['cyclic_hidden']
        tab['  ... with counts different'] += (not r['counts_equal'])
        if not r['counts_equal'] and len(examples) < 3:
            examples.append((t, show_obj(L, Sig), show_obj(LW, SigW)))
    for k in sorted(tab):
        print('   %-58s %d' % (k, tab[k]))
    for ex in examples:
        print('   example with different counts: trial %d\n     X = %s\n     W = %s' % ex)
    for f in fails[:8]:
        print('   FAIL', f)
    print('   prediction failures:', len(fails), ' (%.0f s)' % (time.time() - t0))


HA_VARIANTS = [
    # (A, B, colours of W): W must avoid A; B None = every colour
    ({'b'}, {'b', 'e'}, ('e', 'c')),          # partial final selection: c unselected
    ({'b', 'c'}, None, ('e',)),               # two hidden colours
    ({'b', 'e'}, {'b', 'e', 'c'}, ('c',)),    # hidden e as well; W only on c
]


def section_HAV(seed=505, trials=150, K=5, limit=60):
    print('== HAV: HA variants (A, B) cycled by trial: %s; weight bound K = %d, seed %d, %d trials, '
          'per-trial limit %d s' % ([(sorted(a), sorted(b) if b else 'all') for a, b, _ in HA_VARIANTS],
                                    K, seed, trials, limit))
    sys.stdout.flush()
    rng = random.Random(seed)
    tab = collections.Counter()
    fails = []
    t0 = time.time()
    for t in range(trials):
        A, B, wcols = HA_VARIANTS[t % len(HA_VARIANTS)]
        nullary = rng.random() < 0.5
        L, Sig = gen_X(rng, nullary)
        LW, SigW = gen_W(rng, nullary, cols=wcols)
        tl, fl = collections.Counter(), []
        st, r = with_alarm(limit, check_HA, L, Sig, LW, SigW, A, K, tl, fl, label=t, B=B)
        if st == 'timeout':
            tab['skipped: per-trial time limit'] += 1
            continue
        tab.update(tl)
        fails.extend(fl)
        if r is None:
            continue
        tab['  ... with counts different'] += (not r['counts_equal'])
        tab['  ... variant %d' % (t % len(HA_VARIANTS))] += 1
        if t % 25 == 0:
            print('   ... trial %d, %.0f s' % (t, time.time() - t0))
            sys.stdout.flush()
    for k in sorted(tab):
        print('   %-58s %d' % (k, tab[k]))
    for f in fails[:8]:
        print('   FAIL', f)
    print('   prediction failures:', len(fails), ' (%.0f s)' % (time.time() - t0))


# ------------------------------------------------------------------ probe

def probe_context(c, A):
    """W_kappa: one plain star [op(v_q)', m_q] per free port q of the residual with a colour not in
    A, with fresh variables and a fresh neutral marker per port."""
    res = residual_star(c, 'probe')
    W = []
    for k, (v, l) in enumerate(res):
        if v[0] == 'c' and v[2] not in A:
            op = ('c', -v[1], v[2], v[3])
            op = r_rename(op, lambda x, k=k: ('pv', k, x))
            m = ('n', Fn('mk%d' % k))
            W.append(((op, op), (m, m)))
    return W


def check_PR_class(L, Sig, c, ci, t, tab, fails):
    W = probe_context(c, {'b'})
    Kp = c['weight'] + len(W)
    hex2, Lp2, Sigp2 = hide(L, Sig, {'b'}, Kp)
    U = WExec(list(L) + W, Kp, support=list(Sig))
    Sx = WExec(list(Lp2) + W, Kp, support=list(Sigp2))
    if U.truncated or Sx.truncated:
        tab['skipped: cap'] += 1
        return
    tab['probes run'] += 1
    # the probe diagram's entry: the residual's A-rays and neutral rays, plus the markers
    res = residual_star(c, 'probe')
    ent = canon_star2([v for (v, l) in res if not (v[0] == 'c' and v[2] not in {'b'})] +
                      [w[1][0] for w in W])
    eU, eS = U.entries(), Sx.entries()
    tab['probe entry found on both sides'] += (ent in eU and ent in eS)
    sep = eS.get(ent, 0) > eU.get(ent, 0)
    tab['counts separated at the probe entry (|S_e| > |U_e|)'] += sep
    if not sep:
        fails.append(('probe does not separate', t, ci, eS.get(ent, 0), eU.get(ent, 0)))
    tab['entry sets still equal at the probe context (HA sets)'] += (set(eU) == set(eS))


def section_PR(seed=202, trials=120, K=4, limit=60, maxKp=6):
    print('== PR: the probe W_kappa for every b-class violating Rig_pub(b, all), seed %d, %d trials, '
          'classes of weight <= %d, probe contexts with weight(kappa) + #probes <= %d, per-probe '
          'limit %d s' % (seed, trials, K, maxKp, limit))
    sys.stdout.flush()
    rng = random.Random(seed)
    tab = collections.Counter()
    fails = []
    t0 = time.time()
    for t in range(trials):
        nullary = rng.random() < 0.5
        L, Sig = gen_X(rng, nullary)
        st, res = with_alarm(limit, hide, L, Sig, {'b'}, K)
        if st == 'timeout':
            tab['skipped: per-trial time limit'] += 1
            continue
        hex_, Lp, Sigp = res
        for ci, c in enumerate(hex_.classes):
            ok, naut = rig_pub(c, {'b'}, None)
            if ok:
                continue
            tab['non-Rig_pub b-classes'] += 1
            if c['weight'] + len(probe_context(c, {'b'})) > maxKp:
                tab['skipped: probe context above the weight bound'] += 1
                continue
            tl, fl = collections.Counter(), []
            st, _ = with_alarm(limit, check_PR_class, L, Sig, c, ci, t, tl, fl)
            if st == 'timeout':
                tab['skipped: per-probe time limit'] += 1
                continue
            tab.update(tl)
            fails.extend(fl)
        if t % 20 == 0:
            print('   ... trial %d, %.0f s, %s' % (t, time.time() - t0, dict(tab)))
            sys.stdout.flush()
    for k in sorted(tab):
        print('   %-58s %d' % (k, tab[k]))
    for f in fails[:8]:
        print('   FAIL', f)
    print('   prediction failures:', len(fails), ' (%.0f s)' % (time.time() - t0))


def probe_structural(L, Sig, hex_, Lp, ci, c):
    """The probe diagram delta' = rho_kappa with every probe attached at its port, and its
    reattachments by Aut(kappa): returns (number of distinct reattachment classes,
    number of distinct expansion classes), computed directly on the diagrams."""
    W = probe_context(c, {'b'})
    nLp, nL = len(Lp), len(L)
    Sstars = list(Lp) + W
    res = Lp[ci]
    # delta': vertex 0 = rho_kappa (star index ci), vertex 1 + j = probe j attached at its port
    pub = [k for k, (v, l) in enumerate(res) if v[0] == 'c' and v[2] != 'b']
    labels = (ci,) + tuple(nLp + j for j in range(len(W)))
    matching = [((0, k), (1 + j, 0)) for j, k in enumerate(pub)]
    # the probe diagram is a correct saturated class of S: check by solving and by linkability
    sol = solve_values(Sstars, labels, matching)
    dprime = {'labels': labels, 'matching': matching}
    auts = automorphisms(c['labels'], c['matching'])
    rkeys, ekeys = set(), set()
    for (labs, m) in reattachments(dprime, hex_, nLp, lambda i: auts if i == ci else
                                   automorphisms(hex_.classes[i]['labels'], hex_.classes[i]['matching'])):
        rkeys.add(canon_diagram(labs, m)[0])
        el, ee, _ = expand({'labels': labs, 'matching': m}, hex_, nLp, nL, Sstars)
        ekeys.add(canon_diagram(el, ee)[0])
    return sol is not None, len(rkeys), len(ekeys)


def section_PRS(seed=202, trials=300, K=5, limit=30):
    print('== PRS: probe diagrams, structurally: for every b-class kappa of weight <= %d violating '
          'Rig_pub(b, all), the reattachments of the probe diagram by Aut(kappa) are pairwise '
          'non-isomorphic hidden classes with one common expansion; seed %d, %d trials'
          % (K, seed, trials))
    rng = random.Random(seed)
    tab = collections.Counter()
    fails = []
    t0 = time.time()
    for t in range(trials):
        nullary = rng.random() < 0.5
        L, Sig = gen_X(rng, nullary)
        st, res = with_alarm(limit, hide, L, Sig, {'b'}, K)
        if st == 'timeout':
            tab['skipped: per-trial time limit'] += 1
            continue
        hex_, Lp, Sigp = res
        for ci, c in enumerate(hex_.classes):
            ok, naut = rig_pub(c, {'b'}, None)
            if ok:
                continue
            tab['non-Rig_pub b-classes'] += 1
            correct, nr, ne = probe_structural(L, Sig, hex_, Lp, ci, c)
            tab['probe diagram correct'] += correct
            tab['reattachment classes > 1'] += (nr > 1)
            tab['exactly one expansion class'] += (ne == 1)
            if not (correct and nr > 1 and ne == 1):
                fails.append(('probe', t, ci, correct, nr, ne))
    for k in sorted(tab):
        print('   %-58s %d' % (k, tab[k]))
    for f in fails[:8]:
        print('   FAIL', f)
    print('   prediction failures:', len(fails), ' (%.0f s)' % (time.time() - t0))


# ------------------------------------------------------------------ coherence

def check_CO(L, Sig, A, D, K, tab, fails, label=''):
    AD = set(A) | set(D)
    Yex, Y, SigY = hide(L, Sig, A, K)
    Z1ex, Z1, _ = hide(Y, SigY, D, K)                 # hide_D o hide_A
    Z2ex, Z2, _ = hide(L, Sig, AD, K)                 # hide_{A u D}
    Y2ex, Y2, SigY2 = hide(L, Sig, D, K)
    Z3ex, Z3, _ = hide(Y2, SigY2, A, K)               # hide_A o hide_D
    if any(e.truncated for e in (Yex, Z1ex, Z2ex, Y2ex, Z3ex)):
        tab['skipped: cap'] += 1
        return None
    tab['objects'] += 1
    m1 = collections.Counter(canon_lstar(s) for s in Z1)
    m2 = collections.Counter(canon_lstar(s) for s in Z2)
    m3 = collections.Counter(canon_lstar(s) for s in Z3)
    tab['sets: hide_D hide_A = hide_AD = hide_A hide_D'] += (set(m1) == set(m2) == set(m3))
    if not (set(m1) == set(m2) == set(m3)):
        fails.append(('coherence sets', label))
    # Prop 5.4 step 1: the D-classes of Y are its (A u D)-classes
    Z1b = WExec(Y, K, support=SigY, sel=AD)
    tab['D-classes of hide_A(X) = its (A u D)-classes'] += (set(Z1b.bykey) == set(Z1ex.bykey))
    for (Yx, Ys, Zx, first, mm) in ((Yex, Y, Z1ex, A, m1), (Y2ex, Y2, Z3ex, D, m3)):
        # exp from Cl_{AuD}(Y) onto Cl_{AuD}(X), W = empty
        image = {}
        for si, d in enumerate(Zx.classes):
            labs, edges, _ = expand(d, Yx, len(Ys), len(L), list(Ys))
            key, _ = canon_diagram(labs, edges)
            if key not in Z2ex.bykey:
                fails.append(('coherence: exp not a class', label))
                continue
            image[si] = Z2ex.bykey[key]
        fib = collections.defaultdict(set)
        for si, ui in image.items():
            fib[ui].add(si)
        onto = set(fib) == set(range(len(Z2ex.classes)))
        tab['exp onto (W empty)'] += onto
        injective = all(len(p) == 1 for p in fib.values())
        counts_eq = (mm == m2)
        # per labelled entry: equal counts iff injective over it
        ok = True
        for le in set(mm) | set(m2):
            inj = all(len(fib[ui]) == 1 for ui, c in enumerate(Z2ex.classes) if c['lentry'] == le)
            if (mm.get(le, 0) == m2.get(le, 0)) != inj or mm.get(le, 0) < m2.get(le, 0):
                ok = False
        tab['per labelled entry: equal iff exp injective'] += ok
        if not ok:
            fails.append(('coherence counting criterion', label))
        rig = all(rig_pub(c, first, AD)[0] for c in Yx.classes)
        tab['Rig_pub(first, AuD) => equal counts'] += (not rig or counts_eq)
        if rig and not counts_eq:
            fails.append(('rigid but counts differ', label))
        tab['counts equal'] += counts_eq
        tab['exp injective'] += injective
        tab['non-rigid first stage'] += (not rig)
    return True


def section_CO(seed=303, trials=150, K=5, limit=60):
    print('== CO: coherence of hidings, A = {b}, D = {e}, weight bound K = %d, seed %d, %d trials, '
          'per-trial limit %d s' % (K, seed, trials, limit))
    rng = random.Random(seed)
    tab = collections.Counter()
    fails = []
    examples = []
    t0 = time.time()
    for t in range(trials):
        nullary = rng.random() < 0.5
        L, Sig = gen_X(rng, nullary)
        # add a context-like star so that e-ports get attached: [-e, m1] or [+e(Z), m2]
        if rng.random() < 0.7:
            LW, _ = gen_W(rng, nullary, cols=('e',))
            L = list(L) + list(LW)
        if rng.random() < 0.3:   # the staging case: X = iota(Psi), labels = values, no support
            L = [tuple((v, v) for (v, l) in s) for s in L]
            Sig = []
            tab['  of which X = iota(Psi)'] += 1
        tl, fl = collections.Counter(), []
        st, r = with_alarm(limit, check_CO, L, Sig, {'b'}, {'e'}, K, tl, fl, label=t)
        if st == 'timeout':
            tab['skipped: per-trial time limit'] += 1
            continue
        tab.update(tl)
        fails.extend(fl)
    for k in sorted(tab):
        print('   %-58s %d' % (k, tab[k]))
    for f in fails[:8]:
        print('   FAIL', f)
    print('   prediction failures:', len(fails), ' (%.0f s)' % (time.time() - t0))


if __name__ == '__main__':
    sec = sys.argv[1]
    args = [int(a) for a in sys.argv[2:]]
    globals()['section_' + sec](*args)
    sys.stdout.flush()
