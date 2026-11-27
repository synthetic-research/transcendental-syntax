"""H2 and H6: the candidate poles on the calibration tests, and the eta-law campaign.

Candidates (rc.py):
  glob    : ES2022 diagrams with branching rays, exactly one correct saturated class in all;
  bstatic : branchwise R00, a branch live when its guards have unifiable partners;
  bexists : some branch (unforced links) is R00-orthogonal;
  sh      : R_c's pole: typed universe, H3_c, typed duality at case-typed sites, exactly one
            correct saturated class up to the choice of alternatives.
For an R00-shaped arrow (no split) the reference verdict is R00's pole.
Evidence only. Bounds are printed with each campaign."""
import itertools
import os
import random
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import rc  # noqa: E402
from rc import V, S, ZERO, hat, num, show, pole_sh, pole_r00, pole_glob, \
    pole_branch_exists, pole_branch_static  # noqa: E402

a_, b_ = hat('a'), hat('b')


def R(sign, site, t):
    return ('s', sign, site, t)


TB = {'i': 'B', 'o': 'B'}
TN = {'p': 'N', 'o': 'N'}
idB = rc.Mem([[R(+1, 'i', V('B_x')), R(-1, 'o', V('B_x'))]])
etaB = rc.Mem([[R(+1, 'i', a_), R(-1, 'o', a_)], [R(+1, 'i', b_), R(-1, 'o', b_)]])
idN = rc.Mem([[R(+1, 'p', V('N_x')), R(-1, 'o', V('N_x'))]])
etaN = rc.Mem([[R(+1, 'p', ZERO), R(-1, 'o', ZERO)], [R(+1, 'p', S(V('N_x'))), R(-1, 'o', S(V('N_x')))]])
pred = rc.Mem([[R(+1, 'p', ZERO), R(-1, 'o', ZERO)], [R(+1, 'p', S(V('N_x'))), R(-1, 'o', V('N_x'))]])
succ = rc.Mem([[R(+1, 'p', V('N_x')), R(-1, 'o', S(V('N_x')))]])
succ_r = rc.Mem([[R(+1, 'p', ZERO), R(-1, 'o', S(ZERO))], [R(+1, 'p', S(V('N_x'))), R(-1, 'o', S(S(V('N_x'))))]])


def verdicts(member, T, TY):
    U = member + T
    return {'sh': pole_sh(U, TY), 'glob': pole_glob(U), 'bstatic': pole_branch_static(U, TY),
            'bexists': pole_branch_exists(U, TY), 'r00': pole_r00(U)}


print('== H2: the candidates on pred, against tests of its own sequent and two calibration tests ==')
v, w = V('N_v'), V('N_w')
tests = [
    ('generic [-p(v)]+[+o(w)]', [[R(-1, 'p', v)], [R(+1, 'o', w)]], True),
    ('E1 [-p(0)]+[+o(w)]', [[R(-1, 'p', ZERO)], [R(+1, 'o', w)]], True),
    ('E2 [-p(0)]+[+o(s w)]', [[R(-1, 'p', ZERO)], [R(+1, 'o', S(w))]], False),
    ('[-p(s0)]+[+o(0)]', [[R(-1, 'p', S(ZERO))], [R(+1, 'o', ZERO)]], True),
    ('[-p(s0)]+[+o(s w)]', [[R(-1, 'p', S(ZERO))], [R(+1, 'o', S(w))]], False),
    ('[-p(v)]+[+o(s w)]', [[R(-1, 'p', v)], [R(+1, 'o', S(w))]], True),
    ('split consumer [-p(v)]+[+o(0)]+[+o(s w)]', [[R(-1, 'p', v)], [R(+1, 'o', ZERO)], [R(+1, 'o', S(w))]], True),
    ('empty test', [], True),
]
print('%-42s %-8s %-6s %-6s %-8s %-8s' % ('test', 'expected', 'sh', 'glob', 'bstatic', 'bexists'))
for name, T, exp in tests:
    d = verdicts(pred, T, TN)
    print('%-42s %-8s %-6s %-6s %-8s %-8s' % (name, exp, d['sh'], d['glob'], d['bstatic'], d['bexists']))

print()
print('the indirect test, at pred par id: N par N -> N par N (sites p1,o1 for pred; p2,o2 for id)')
TY4 = {'p1': 'N', 'o1': 'N', 'p2': 'N', 'o2': 'N'}
predp = rc.relabel(pred, {'p': 'p1', 'o': 'o1'})
etap = rc.relabel(etaN, {'p': 'p1', 'o': 'o1'})
id1 = rc.relabel(idN, {'p': 'p1', 'o': 'o1'})
id2 = [[R(+1, 'p2', V('N_y')), R(-1, 'o2', V('N_y'))]]
Tind = [[R(-1, 'p1', v), R(+1, 'o2', v)], [R(-1, 'p2', ZERO)], [R(+1, 'o1', w)]]
for nm, mem in [('pred par id', rc.Mem(predp + id2)), ('etaN par id', rc.Mem(etap + id2)), ('id par id', rc.Mem(id1 + id2))]:
    d = verdicts(mem, Tind, TY4)
    print('  %-12s sh=%s glob=%s bstatic=%s bexists=%s r00=%s' % (nm, d['sh'], d['glob'], d['bstatic'],
                                                             d['bexists'], d['r00']))

print()
print('== H6: eta-id at B (id_B versus eta_B), exhaustive over small typed tests ==')
# ray pool at sites i, o of both signs, typed payloads (B constants and B-sorted variables)
pays = [a_, b_, V('B_u'), V('B_w')]
pool = [R(s, site, t) for site in ('i', 'o') for s in (+1, -1) for t in pays]
stars1 = [[r] for r in pool]
stars2 = [list(c) for c in itertools.combinations(pool, 2)]
allstars = stars1 + stars2
random.seed(29)
tests = [[]] + [[s] for s in allstars] + [list(c) for c in itertools.combinations(allstars, 2)]
extra = [list(c) for c in itertools.combinations(stars1, 3)]
tests += extra
print('tests: %d (<= 2 stars of <= 2 rays, plus all 3-star tests of single rays; payloads %s)'
      % (len(tests), [show([[('p', t)]]) for t in pays]))
def plain_test(T, cons_sites, prod_sites):
    """Only the tests' signs (- at the member's consumer sites, + at its producer sites), and no
    split (at most one + ray at each case-typed site)."""
    for st in T:
        for r in st:
            if r[2] in cons_sites and r[1] != -1:
                return False
            if r[2] in prod_sites and r[1] != +1:
                return False
    for s in prod_sites:
        if sum(1 for st in T for r in st if r[2] == s and r[1] == +1) > 1:
            return False
    return True


sep = {'sh': [], 'glob': [], 'bstatic': [], 'bexists': []}
seq_plain = {'sh': 0, 'glob': 0, 'bstatic': 0, 'bexists': 0}
nplain = 0
for T in tests:
    ref_id = pole_sh(idB + T, TB)
    ref_r00 = pole_r00(idB + T)
    e = verdicts(etaB, T, TB)
    pl = plain_test(T, {'i'}, {'o'})
    nplain += pl
    if e['sh'] != ref_id:
        sep['sh'].append(T)
        seq_plain['sh'] += pl
    for k in ('glob', 'bstatic', 'bexists'):
        if e[k] != ref_r00:
            sep[k].append(T)
            seq_plain[k] += pl
print('  (%d of the tests are plain: tests signs only, no split)' % nplain)
for k, L in sep.items():
    print('  candidate %-8s: %5d tests separate eta_B from id_B (%d plain ones)' % (k, len(L), seq_plain[k]),
          ('; e.g. ' + show(L[0])) if L else '')
# id_B under sh versus R00 on plain tests (the typed duality changes nothing for variable payloads)
diff = sum(1 for T in tests if plain_test(T, {'i'}, {'o'}) and pole_sh(idB + T, TB) != pole_r00(idB + T))
print('  id_B: sh versus R00 verdicts differ on %d plain tests' % diff)

print()
print('== the necessity of each ingredient of sh, on explicit tests ==')
Hcyc = [[R(-1, 'i', V('B_u')), R(+1, 'o', a_)]]
print('  H-cycle test %s: id_B r00=%s; eta_B bexists=%s (unforced branch b escapes the cycle), sh=%s, id sh=%s'
      % (show(Hcyc), pole_r00(idB + Hcyc), pole_branch_exists(etaB + Hcyc, TB), pole_sh(etaB + Hcyc, TB),
         pole_sh(idB + Hcyc, TB)))
gen = [[R(-1, 'i', V('B_u'))], [R(+1, 'o', V('B_w'))]]
print('  generic test %s: id_B=%s; eta_B glob=%s (two classes in all), sh=%s'
      % (show(gen), pole_r00(idB + gen), pole_glob(etaB + gen), pole_sh(etaB + gen, TB)))
l_ = ('f', 'l', ())
untyped = [[R(-1, 'i', l_)], [R(+1, 'o', V('w'))]]
print('  untyped test %s: id_B sh(untyped allowed)=%s; eta_B sh(untyped allowed)=%s; typed universe admits it: %s'
      % (show(untyped), pole_sh(idB + untyped, TB, check_typed=False), pole_sh(etaB + untyped, TB, check_typed=False),
         rc.typed_ok(idB + untyped, TB)))
copy = [[R(-1, 'i', a_), R(-1, 'i', b_)], [R(+1, 'o', V('B_w'))]]


def sh_noh3c(X, TY):
    X = rc.norm(X)
    keys, ds, ov = rc.classes_up_to_alternatives(X, TY)
    return (not ov) and len(keys) == 1


print('  copycat test %s: id_B r00=%s (H3 fails); eta_B without H3_c=%s; eta_B sh=%s'
      % (show(copy), pole_r00(idB + copy), sh_noh3c(etaB + copy, TB), pole_sh(etaB + copy, TB)))
# sortedness: a test sharing one variable between a B position and an R00 position
TBm = {'i': 'B', 'o': 'B'}
idY = [[R(+1, 'qi', V('y')), R(-1, 'qo', V('y'))]]
rl = ('f', '.', (('f', 'r', ()), ('f', 'l', ())))
Tsort = [[R(-1, 'i', V('u')), R(-1, 'qi', ('f', '.', (('f', 'r', ()), V('u'))))],
         [R(+1, 'o', V('B_w'))], [R(+1, 'qo', ('f', '.', (('f', 'r', ()), l_)))]]
print('  unsorted test %s at id_B par id_Y0: id=%s, eta=%s (sortedness not enforced); typed universe admits it: %s'
      % (show(Tsort), pole_sh(rc.Mem(idB + idY) + Tsort, TBm, check_typed=False),
         pole_sh(rc.Mem(etaB + idY) + Tsort, TBm, check_typed=False), rc.typed_ok(idB + idY + Tsort, TBm)))

print()
print('== H6: eta-epsilon at B and N; eta-id and other refinements at N ==')
epsB = rc.Mem([[R(+1, 'i', V('B_u'))]])
epsBs = rc.Mem([[R(+1, 'i', a_)], [R(+1, 'i', b_)]])
pool1 = [R(s, 'i', t) for s in (+1, -1) for t in pays]
st1 = [[r] for r in pool1] + [list(c) for c in itertools.combinations(pool1, 2)]
testsE = [[]] + [[s] for s in st1] + [list(c) for c in itertools.combinations(st1, 2)] + \
         [list(c) for c in itertools.combinations([[r] for r in pool1], 3)]
bad = sum(1 for T in testsE if pole_sh(epsB + T, {'i': 'B'}) != pole_sh(epsBs + T, {'i': 'B'}))
print('  eps_B versus its split [+i(a)]+[+i(b)]: %d tests, %d separate' % (len(testsE), bad))
paysN = [ZERO, S(ZERO), S(S(ZERO)), V('N_v'), S(V('N_v')), V('N_w')]
poolN = [R(s, site, t) for site in ('p', 'o') for s in (+1, -1) for t in paysN]
stN1 = [[r] for r in poolN]
stN2 = [list(c) for c in itertools.combinations(poolN, 2)]
random.seed(58)
testsN = [[]] + [[s] for s in stN1 + stN2] + [list(c) for c in itertools.combinations(stN1, 2)]
testsN += [random.sample(stN1 + stN2, 2) for _ in range(3000)] + [random.sample(stN1, 3) for _ in range(2000)]
print('  N tests: %d (all 1-star tests, all pairs of 1-ray stars, 3000 random pairs, 2000 random triples;'
      ' payloads 0, s0, ss0, v, s v, w)' % len(testsN))
pairs = [('id_N', idN, 'eta_N', etaN), ('succ', succ, 'succ refined', succ_r),
         ('pred', pred, 'pred refined at s(x)',
          rc.Mem([[R(+1, 'p', ZERO), R(-1, 'o', ZERO)], [R(+1, 'p', S(ZERO)), R(-1, 'o', ZERO)],
           [R(+1, 'p', S(S(V('N_x')))), R(-1, 'o', S(V('N_x')))]]))]
for n1, f1, n2, f2 in pairs:
    bad = [T for T in testsN if pole_sh(f1 + T, TN) != pole_sh(f2 + T, TN)]
    print('  %-6s versus %-20s: %d separate' % (n1, n2, len(bad)), ('e.g. ' + show(bad[0])) if bad else '')
epsN = rc.Mem([[R(+1, 'p', V('N_u'))]])
epsNs = rc.Mem([[R(+1, 'p', ZERO)], [R(+1, 'p', S(V('N_x')))]])
poolNp = [R(s, 'p', t) for s in (+1, -1) for t in paysN]
tE = [[]] + [[[r]] for r in poolNp] + [[[r1], [r2]] for r1, r2 in itertools.combinations(poolNp, 2)] + \
     [[[r1, r2]] for r1, r2 in itertools.combinations(poolNp, 2)]
bad = sum(1 for T in tE if pole_sh(epsN + T, {'p': 'N'}) != pole_sh(epsNs + T, {'p': 'N'}))
print('  eps_N versus eps_N o pred = [+p(0)]+[+p(s x)]: %d tests, %d separate' % (len(tE), bad))
print()
print('== H2: the instance-wise candidate (inst): ground the TEST side producer variables at case-typed')
print('   sites (N values up to depth 3), typed duality, one class up to alternatives for EVERY instance ==')


def ground_instances(T, TY, depth=3):
    vs = sorted({v for st in T for r in st if r[0] == 's' and r[2] in TY and r[1] == -1
                 for v in rc.term_vars(r[3])}, key=repr)
    doms = [rc.ground_values(rc.sort_of(v), depth) for v in vs]
    for vals in itertools.product(*doms):
        m = dict(zip(vs, vals))
        yield [rc.subst_star(st, m) for st in T]


def pole_inst(member, T, TY):
    return all(pole_sh(member + Ti, TY) for Ti in ground_instances(T, TY))


for nm, mem in [('pred par id', rc.Mem(predp + id2)), ('etaN par id', rc.Mem(etap + id2)), ('id par id', rc.Mem(id1 + id2))]:
    print('  indirect test, %-12s inst=%s sh=%s' % (nm, pole_inst(mem, Tind, TY4), pole_sh(mem + Tind, TY4)))
Tex = [[R(-1, 'p', v)], [R(+1, 'o', ZERO)]]
print('  id_N against [-p(v)]+[+o(0)]: sh=%s (exists an instance), inst=%s (for all instances)'
      % (pole_sh(idN + Tex, TN), pole_inst(idN, Tex, TN)))
# asymmetry: which side is grounded matters
T2 = [[R(-1, 'i', a_)], [R(+1, 'o', V('B_w'))]]
print('  asymmetry at B: inst(id_B, T)=%s but inst(T, id_B)=%s for T=%s (id_B output variable grounded)'
      % (pole_inst(idB, T2, TB), pole_inst(T2, idB, TB), show(T2)))
sep_inst = sum(1 for T in tests if pole_inst(idB, T, TB) != pole_inst(etaB, T, TB))
print('  eta-id at B under inst: %d of %d tests separate' % (sep_inst, len(tests)))

# sanity: sh and R00 agree on unions without case-typed sites (the common fragment)
print()
print('== H9 sanity: on R00 placements (no case-typed site) sh equals R00 ==')
rpays = [V('u'), V('w'), l_, ('f', 'r', ()), rl]
rpool = [R(s, site, t) for site in ('i', 'o') for s in (+1, -1) for t in rpays]
r1 = [[r] for r in rpool] + [list(c) for c in itertools.combinations(rpool, 2)]
random.seed(9)
rtests = [[]] + [[s] for s in r1] + [random.sample(r1, 2) for _ in range(3000)] + \
         [random.sample([[r] for r in rpool], 3) for _ in range(1000)]
members = [[[R(+1, 'i', V('x')), R(-1, 'o', V('x'))]], [[R(+1, 'i', V('x')), R(-1, 'o', ('f', '.', (('f', 'r', ()), V('x'))))]],
           [[R(+1, 'i', V('x')), R(-1, 'o', V('z'))]], [[R(+1, 'i', V('x'))], [R(-1, 'o', V('z'))]]]
bad = 0
for m in members:
    for T in rtests:
        if pole_sh(m + T, {}) != pole_r00(m + T):
            bad += 1
print('  %d members x %d untyped tests: %d disagreements' % (len(members), len(rtests), bad))
