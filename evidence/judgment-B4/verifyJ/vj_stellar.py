# vj_stellar.py -- stellar-level cross-checks with my own executor (vjstellar.py):
#  (1) H's calibration composites (diagram counts) and J1.1 on random typed case-defined pairs;
#  (2) sections of p at stages U, B, E computed through executed wired cuts;
#  (3) sections of pred at stage U and at stage N (bounded presentations).
import itertools, os, random, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from vjstellar import *

random.seed(58)
CONST = {'U': ['u'], 'B': ['a', 'b'], 'E': ['x', 'y', 'z']}
def c(n): return F(n)
def star(inp, outs):
    return tuple([('+', 'p%d' % inp[0], inp[1])] + [('-', 'q%d' % k, t) for k, t in outs])

p_cons = [star((0, c('x')), [(0, c('a'))]), star((0, c('y')), [(0, c('a'))]), star((0, c('z')), [(0, c('b'))])]
pred_cons = [star((0, num(0)), [(0, num(0))]), star((0, F('s', V('x'))), [(0, V('x'))])]
succ_cons = [star((0, V('x')), [(0, F('s', V('x')))])]
id_N = [star((0, V('x')), [(0, V('x'))])]

print('== (1a) calibration composites (compare H section 1.5 table)')
def show_cons(cons):
    def tm(t):
        if t[0] == 'v':
            return 'v' + str(abs(hash(t[1])) % 97)
        return t[1] + ('(' + ','.join(tm(a) for a in t[2]) + ')' if t[2] else '')
    return ' + '.join('[' + ', '.join(r[0] + r[1] + '(' + tm(r[2]) + ')' for r in st) + ']' for st in cons)
swapE = [star((0, c('x')), [(0, c('y'))]), star((0, c('y')), [(0, c('x'))]), star((0, c('z')), [(0, c('z'))])]
idE = [star((0, V('w')), [(0, V('w'))])]
sig1 = [star((0, c('a')), [(0, c('x'))]), star((0, c('b')), [(0, c('z'))])]
constx = [star((0, V('w')), [(0, c('x'))])]
cases = [('pred o pred', pred_cons, pred_cons), ('pred o s', succ_cons, pred_cons), ('s o pred', pred_cons, succ_cons),
         ('p o id_E', idE, p_cons), ('p o swap', swapE, p_cons), ('p o sigma_1', sig1, p_cons), ('p o const x', constx, p_cons)]
for name, h, g in cases:
    res, st = composite(h, g, 1)
    same = canon_cons(res) == canon_cons(branchwise(h, g))
    print('  %-12s saturated %d, correct %d, cyclic %d, frozen %d, overflow %d; = branchwise: %s; result %s' % (
        name, st['saturated'], st['correct'], st['cyclic'], st['frozen'], st['overflow'], same, show_cons(res)))
res, _ = composite(succ_cons, pred_cons, 1)
print('  pred o s ~ps id_N: %s' % (canon_cons(res) == canon_cons(id_N)))

print('== (1b) J1.1 on random typed case-defined pairs (objects of 1-2 leaves over U, B, E, N)')
TYPES = ['U', 'B', 'E', 'N']
def rand_out(src, tgt, var):
    """a typed output at a tgt-position, given the guard (ground or with N/finite variable var)."""
    if tgt == 'N':
        if var is not None and src == 'N' and random.random() < 0.6:
            return num(random.randint(0, 2), base=V(var))
        return num(random.randint(0, 2))
    if var is not None and src == tgt and random.random() < 0.5:
        return V(var)
    return c(random.choice(CONST[tgt]))
def rand_arrow(dom, cod):
    phi = [random.randrange(len(dom)) for _ in cod]
    stars = []
    for j, T in enumerate(dom):
        outs = [k for k in range(len(cod)) if phi[k] == j]
        if T == 'N':
            k = random.randint(0, 2)
            guards = [(num(i), None) for i in range(k)] + [(num(k, base=V('v%d' % j)), 'v%d' % j)]
        else:
            if random.random() < 0.3:
                guards = [(V('w%d' % j), 'w%d' % j)]
            else:
                guards = [(c(x), None) for x in CONST[T]]
        for gd, var in guards:
            stars.append(star((j, gd), [(k, rand_out(T, cod[k], var)) for k in outs]))
    return stars
tot = {'pairs': 0, 'mismatch': 0, 'cyclic': 0, 'frozen': 0, 'overflow': 0, 'saturated': 0, 'correct': 0}
for _ in range(300):
    G = [random.choice(TYPES) for _ in range(random.randint(1, 2))]
    D = [random.choice(TYPES) for _ in range(random.randint(1, 2))]
    T = [random.choice(TYPES) for _ in range(random.randint(1, 2))]
    h = rand_arrow(G, D); g = rand_arrow(D, T)
    res, st = composite(h, g, len(D))
    tot['pairs'] += 1
    for key in ['cyclic', 'frozen', 'overflow', 'saturated', 'correct']:
        tot[key] += st[key]
    if canon_cons(res) != canon_cons(branchwise(h, g)):
        tot['mismatch'] += 1
print('  %s' % tot)
print('  (N splits of depth <= 2, numerals <= 2, single rules or full splits on finite leaves; vertex bound 10)')

print('== (2) sections of p through executed cuts p o u (stages U, B, E; u: all typed presentations)')
def presentations(T, tgt):
    """All typed case-defined presentations T -> tgt for finite T: the single rules (constant
       outputs, or the identity when tgt = T) and the full splits."""
    out = []
    w = V('w')
    for e in CONST[tgt]:
        out.append([star((0, w), [(0, c(e))])])
    if T == tgt:
        out.append([star((0, w), [(0, w)])])
    for vals in itertools.product(CONST[tgt], repeat=len(CONST[T])):
        out.append([star((0, c(d)), [(0, c(e))]) for d, e in zip(CONST[T], vals)])
    return out
for T in ['U', 'B', 'E']:
    us = presentations(T, 'E')
    inputs = {d: c(d) for d in CONST[T]}
    counts = {}
    nps_id = 0
    for u in us:
        res, st = composite(u, p_cons, 1)
        gf = ground_function(res, inputs)
        if any(isinstance(v, tuple) and v and v[0] == 'BAD' for v in gf.values()):
            counts['BAD'] = counts.get('BAD', 0) + 1
            continue
        key = ''.join(gf[d][0][1][1] for d in CONST[T])
        counts.setdefault(key, set()).add(tuple(ground_function(u, inputs)[d][0][1][1] for d in CONST[T]))
        if T == 'B' and canon_cons(res) == canon_cons([star((0, V('w')), [(0, V('w'))])]):
            nps_id += 1
    print('  stage %s: %d presentations u; sections per sigma (distinct ground functions u): %s' % (
        T, len(us), ', '.join('%s:%d' % (k, len(v)) for k, v in sorted(counts.items()))))
    if T == 'B':
        print('    p o u ~ps the single rule id_B for %d presentations u (J: none)' % nps_id)

print('== (3) sections of pred through executed cuts (stage U; stage N with presentations of depth <= 2)')
inputsN = {n: num(n) for n in range(12)}
def eval_N(cons, n):
    gf = ground_function(cons, {n: num(n)})[n]
    if isinstance(gf, tuple) and gf and gf[0] == 'BAD':
        return None
    t = gf[0][1]
    k = 0
    while t[1] == 's':
        t = t[2][0]; k += 1
    return k if t[1] == '0' else None
for n in range(4):
    cnt = 0
    for m in range(8):
        u = [star((0, V('w')), [(0, num(m))])]
        res, st = composite(u, pred_cons, 1)
        if eval_N(res, 0) == n:
            cnt += 1
    print('  stage U, over %d: %d sections (numerals <= 7)' % (n, cnt))
def presN(kmax=2, vmax=3):
    out = []
    for k in range(kmax + 1):
        for head in itertools.product(range(vmax + 1), repeat=k):
            tails = [num(j) for j in range(vmax + 1)] + [num(j, base=V('v')) for j in range(vmax + 1)]
            for t in tails:
                stars = [star((0, num(i)), [(0, num(head[i]))]) for i in range(k)]
                stars.append(star((0, num(k, base=V('v'))), [(0, t)]))
                out.append(stars)
    return out
us = presN()
targets = {'id': lambda n: n, 's': lambda n: n + 1, 'pred': lambda n: max(n - 1, 0), 'const 0': lambda n: 0}
W = 10
for name, f in targets.items():
    funs = set(); pres = 0; ps_split = 0
    for u in us:
        res, st = composite(u, pred_cons, 1)
        vals = [eval_N(res, n) for n in range(W)]
        if vals == [f(n) for n in range(W)]:
            pres += 1
            funs.add(tuple(eval_N(u, n) for n in range(W)))
            if name == 'id' and canon_cons(res) != canon_cons(id_N):
                ps_split += 1
    print('  stage N, over %-8s: %d presentations, %d distinct functions on [0,%d) (depth<=2, values<=3)' % (name, pres, len(funs), W))
    if name == 'id':
        print('    of these presentations, %d give pred o u not ~ps id_N (equal only up to eta)' % ps_split)
