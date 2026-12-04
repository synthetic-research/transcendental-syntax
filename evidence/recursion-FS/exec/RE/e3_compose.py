"""E3: composition of recursive arrows with PM arrows and with each other.
Part 1: the cut-union g.f (wiring kept, cut sites internal) and the partial execution (wiring
        eliminated by branchwise substitution at the cut, recursion sites kept): shape B_rec,
        determinacy, disjointness, exhaustiveness, SCT, and the computed function = g o f.
        Full execution (ES2022 abstract execution of all internal links, interface rays free):
        the number of correct saturated diagrams found grows with the vertex bound for genuinely
        recursive composites (infinite normal form) and is stable for PM o PM.
Part 2: the closure principle in block form, (ii) shadows, on the union f + K + g + T:
        member g.f | member f, test K+g+T | member g, test f+K+T | member partial g.f,
        with T's point grounded ('observer' form of (a)), with nothing grounded (existential),
        and with H's literal inst (every - ray variable of the whole test side grounded)."""
import os
import sys
import time
import itertools
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from zoo import *
from rec_pole import test_splits_ok

t0 = time.time()
TYN = {'i': NAT, 'o': NAT}
TY2 = {'i': NAT, 'o': TWO}
NOT2 = [(A_, B_), (B_, A_)]
CONSTA = [(V('w', TWO), A_)]
TYB2 = {'i': TWO, 'o': TWO}


def props(Phi, TY):
    ex = exhaustive_sites(Phi, TY)
    return 'B_rec=%s det=%s disj=%s exh=%s SCT=%s' % (
        'yes' if not shape_check(Phi, TY) else shape_check(Phi, TY)[:1], determinate(Phi), disjoint(Phi),
        all(v is True for v in ex.values()), sct(Phi)[0])


def actualise(X, labels, edges, sub):
    st = []
    for u, g in enumerate(labels):
        for j, r in enumerate(X[g]):
            if (u, j) not in edges:
                st.append((r[0], r[1], resolve(rename(r[2], (u,)), sub)))
    return tuple(st)


def nf_growth(Phi, bounds=(6, 10, 14)):
    out = []
    for VB in bounds:
        cnt, sat, ovf = enum_diagrams(Phi, list(range(len(Phi))), VB)
        out.append(len(sat))
    return out


def nf_sample(Phi, VB=8, k=4):
    cnt, sat, ovf = enum_diagrams(Phi, list(range(len(Phi))), VB)
    acts = sorted((actualise(Phi, *d) for d in sat), key=lambda s: size(s[0][2]) if s else 0)
    return [cstr([a]) for a in acts[:k]]


# ---- the composites --------------------------------------------------------------------------
ISEV = (ISEVEN, TY_ISEVEN)
FOLDP = fold_parity()
DBL = doubling()
HALVF = halving_fold()
HALV_PROJ = proj1(NAT, TWO)
TRIF = troot_fold()
cases = []
# PM then recursive
cases.append(('is-even o s', (pm_arrow(SUCC), TYN), ISEV, NAT, lambda n: parity(n + 1)))
cases.append(('is-even o pred', (pm_arrow(PRED), TYN), ISEV, NAT, lambda n: parity(max(n - 1, 0))))
cases.append(('is-even o (n+2)', (pm_arrow(PLUS2), TYN), ISEV, NAT, lambda n: parity(n + 2)))
cases.append(('is-even o const0', (pm_arrow(CONST0), TYN), ISEV, NAT, lambda n: A_))
# recursive then PM
cases.append(('not o is-even', ISEV, (pm_arrow(NOT2), TYB2), TWO, lambda n: parity(n + 1)))
cases.append(('const a o is-even', ISEV, (pm_arrow(CONSTA), TYB2), TWO, lambda n: A_))
cases.append(('pi1 o fold(Nx2) = halving', HALVF, (pm_arrow(HALV_PROJ), {'i': NAT2, 'o': NAT}), NAT2, lambda n: num(n // 2)))
cases.append(('pi1 o fold(NxN) = troot', TRIF, (pm_arrow(proj1(NAT, NAT)), {'i': NN, 'o': NAT}), NN, lambda n: num(troot(n))))
# recursive then recursive
HALVING = partial_exec(HALVF[0], pm_arrow(HALV_PROJ), HALVF[1], {'i': NAT2, 'o': NAT})
HALVING = (HALVING[0], dict(HALVING[1], i=NAT, o=NAT))
TROOT = partial_exec(TRIF[0], pm_arrow(proj1(NAT, NAT)), TRIF[1], {'i': NN, 'o': NAT})
TROOT = (TROOT[0], dict(TROOT[1], i=NAT, o=NAT))
cases.append(('is-even o doubling', DBL, ISEV, NAT, lambda n: A_))
cases.append(('halving o doubling', DBL, HALVING, NAT, lambda n: num(n)))
cases.append(('doubling o halving', HALVING, DBL, NAT, lambda n: num(2 * (n // 2))))
cases.append(('is-even o troot', TROOT, ISEV, NAT, lambda n: parity(troot(n))))
cases.append(('troot o doubling', DBL, TROOT, NAT, lambda n: num(troot(2 * n))))
# PM o PM control
cases.append(('pred o s (PM o PM)', (pm_arrow(SUCC), TYN), (pm_arrow(PRED), TYN), NAT, lambda n: num(n)))

print('Part 1. Composites g.f (cut kept) and partial execution; functions checked on n = 0..30.')
print('        Full execution: correct saturated diagrams of the union alone at vertex bounds 6/10/14.')
for name, (f, TYf), (g, TYg), B, ref in cases:
    TYf2 = dict(TYf)
    TYg2 = dict(TYg)
    cu, TYc = cut_union(f, g, TYf2, TYg2, B)
    pe, TYp = partial_exec(f, g, TYf2, TYg2)
    TYp = dict(TYp, i=TYf2['i'], o=TYg2['o'])
    bad_c = sum(1 for n in range(31) if fbar(cu, num(n)) != ref(n))
    bad_p = sum(1 for n in range(31) if fbar(pe, num(n)) != ref(n))
    print('  %-26s cut-union: %d stars, %s; %d mismatches' % (name, len(cu), props(cu, TYc), bad_c))
    print('  %-26s partial:   %d stars, %s; %d mismatches' % ('', len(pe), props(pe, TYp), bad_p))
    print('  %-26s full execution of the cut-union, diagrams at VB 6/10/14: %s' % ('', nf_growth(cu)))
    if name in ('is-even o s', 'pred o s (PM o PM)', 'halving o doubling'):
        print('  %-26s   sample of the normal form: %s' % ('', '  '.join(nf_sample(cu, 9))))
print('  (%.0fs)' % (time.time() - t0))

# ---- Part 2: closure principle in block form ---------------------------------------------------


def block_universe(blocks, T, TY):
    """H3_c on the skeleton in which every recursive block is one vertex with its boundary ports;
    the test T keeps R_c+'s split rules."""
    ok, why, alt = test_splits_ok(T, TY)
    if not ok:
        return False, why
    ports = []
    for name, stars, bnd in blocks:
        ps = set()
        for st in stars:
            if st[0][1] in bnd:
                ps.add((st[0][1], +1))
            if st[1][1] in bnd:
                ps.add((st[1][1], -1))
        for (site, sign) in ps:
            ports.append((('B', name), site, sign, 1))
    done = set()
    for gi, st in enumerate(T):
        if gi in alt:
            key = ('Tsplit', alt[gi])
            if key in done:
                continue
            done.add(key)
            prof = {}
            for r in st:
                prof[(r[1], r[0])] = prof.get((r[1], r[0]), 0) + 1
            for (site, sign), mlt in prof.items():
                ports.append((key, site, sign, mlt))
        else:
            for j, r in enumerate(st):
                ports.append((('Tstar', gi, j), r[1], r[0], 1))
    for p in ports:
        partners = [q for q in ports if q is not p and q[1] == p[1] and q[2] == -p[2]]
        if len(partners) > 1:
            return False, 'H3_c: two partners'
        if partners and p[3] > 1:
            return False, 'H3_c: bundle met twice'
    return True, 'ok'


def neg_vars(stars):
    vs = {}
    for st in stars:
        for r in st:
            if r[0] == -1:
                for n_, s_, _ in var_occ(r[2]):
                    vs[n_] = s_
    return vs


def ground(stars, m):
    return [tuple((r[0], r[1], subst(r[2], m)) for r in st) for st in stars]


def block_verdict_once(blocks, T, TY, VB, mode='ii'):
    ok, why = block_universe(blocks, T, TY)
    if not ok:
        return 'fail'
    X, side, bnd = [], [], {}
    for name, stars, b in blocks:
        X += list(stars)
        side += [name] * len(stars)
        bnd[name] = b
    nb = len(X)
    X += list(T)
    side += ['T'] * len(T)
    has_in = any(r[0] == -1 and r[1] == 'i' for st in T for r in st)
    anchors = ([nb + g for g, st in enumerate(T) if st == tuple() or any(r[0] == -1 and r[1] == "i" for r in st)]
               if has_in else list(range(len(X))))
    cnt, sat, ovf = enum_diagrams(X, anchors, VB)
    keys = {shadow_key(X, side, d[0], d[1], mode, rec_blocks=tuple(bnd), boundary=bnd) for d in sat}
    if len(keys) >= 2:
        return 'fail'
    if ovf:
        return 'pass?' if len(keys) == 1 else 'fail?'
    return 'pass' if len(keys) == 1 else 'fail'


def block_verdict(blocks, T, TY, VB, grounding, member, depth=2, mode='ii'):
    """grounding: None (P_sh as it is: judgment (b) for closed tests, the existential reading for
    generic ones) | 'inst' (H's literal inst, a remark on (a): every - ray variable of the test
    side, i.e. of T and of every block other than `member`, is grounded)."""
    if grounding is None:
        return block_verdict_once(blocks, T, TY, VB, mode)
    vs = neg_vars(T)
    for name, stars, b in blocks:
        if name != member:
            vs.update(neg_vars(stars))
    names = sorted(vs, key=repr)
    worst = 'pass'
    rank = {'pass': 0, 'pass?': 1, 'fail?': 2, 'fail': 3}
    for combo in itertools.product(*[values(vs[n_], depth) for n_ in names]):
        m = dict(zip(names, combo))
        bl = [(name, ground(stars, m) if name != member else stars, b) for name, stars, b in blocks]
        r = block_verdict_once(bl, ground(T, m), TY, VB, mode)
        if rank[r] > rank[worst]:
            worst = r
        if worst == 'fail':
            break
    return worst


def split_cut(f, g, TYf, TYg, B):
    """the three blocks f', K, g' of the cut-union, with their boundary sites."""
    cu, TYc = cut_union(f, g, TYf, TYg, B)
    nf = len(f)
    fb, Kb, gb = cu[:nf], cu[nf:nf + 1], cu[nf + 1:]
    return [('f', fb, {'i', 'c'}), ('K', Kb, {'c', 'd'}), ('g', gb, {'d', 'o'})], cu, TYc


print()
print('Part 2. Closure principle on the union f + K + g + T, four forms: member g.f (cut kept) |')
print('        member f, test K+g+T | member g, test f+K+T | member: the partial execution of g.f.')
print('        Closed sequent tests (judgment (b)); generic points (existential, for the equality);')
print('        H\'s literal inst (a remark on (a)).  Vertex bound 12; inst groundings at depth 2.')
for name, (f, TYf), (g, TYg), B, ref in [cases[0], cases[4], cases[8]]:
    blocks, cu, TYc = split_cut(f, g, dict(TYf), dict(TYg), B)
    pe, TYp = partial_exec(f, g, dict(TYf), dict(TYg))
    Bout = TYg['o']
    w = V('w', Bout)
    cops = [('none', []), ('eps', [((+1, 'o', w),)])] + [('[+o(%s)]' % tstr(d), [((+1, 'o', d),)]) for d in values(Bout, 1)[:2]]
    for mode in ('ii', 'i'):
        stats = {'closed': [0, 0], 'generic': [0, 0]}
        inst_bad = {'f': 0, 'g': 0}
        for pt in [ZERO, num(1), num(2), num(3), V('v', NAT), S(V('v', NAT))]:
            kind = 'closed' if is_closed(pt) else 'generic'
            for cn, C in cops:
                T = [((-1, 'i', pt),)] + C
                a = block_verdict([('C', cu, {'i', 'o'})], T, TYc, 12, None, 'C', mode=mode)
                b = block_verdict(blocks, T, TYc, 12, None, 'f', mode=mode)
                c = block_verdict(blocks, T, TYc, 12, None, 'g', mode=mode)
                d = block_verdict([('P', pe, {'i', 'o'})], T, TYp, 12, None, 'P', mode=mode)
                stats[kind][1] += 1
                if len({x.rstrip('?') for x in (a, b, c, d)}) == 1:
                    stats[kind][0] += 1
                else:
                    print('    %s (%s) %s + %s: g.f %s | f %s | g %s | partial %s' % (name, mode, tstr(pt), cn, a, b, c, d))
                if mode == 'ii' and kind == 'closed':
                    fi = block_verdict(blocks, T, TYc, 12, 'inst', 'f')
                    gi = block_verdict(blocks, T, TYc, 12, 'inst', 'g')
                    inst_bad['f'] += fi.rstrip('?') != a.rstrip('?')
                    inst_bad['g'] += gi.rstrip('?') != a.rstrip('?')
        line = '  %-22s (%s): closed tests %d/%d agree; generic points %d/%d agree' % (
            name, mode, stats['closed'][0], stats['closed'][1], stats['generic'][0], stats['generic'][1])
        if mode == 'ii':
            line += '; H-inst changes the f-half on %d and the g-half on %d closed tests' % (inst_bad['f'], inst_bad['g'])
        print(line)
print('  (%.0fs)' % (time.time() - t0))
