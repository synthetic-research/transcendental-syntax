"""k6: conservativity of the N extension on the finite types, as an executor regression.
The same random battery (finite types 2, 3, 2x2, 1+2 at {i, o}; random typed arrows, exhaustive or
not, with and without fresh outputs; random typed interface tests, cyclic ones included) is run
twice in one process on E1 and E2: first with the pristine executors (ex/vh.py + ex/tfsorts.py,
ex/vtb.py), then after importing iklib, which adds N to both.  Prediction: identical verdicts and
identical executed composites.  Evidence only.
"""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), 'ex'))
import random
import time
import vh
import tfsorts
import vtb

T0 = time.time()
STAR = ('f', '*', ())


def inl(t):
    return ('f', 'inl', (t,))


def inr(t):
    return ('f', 'inr', (t,))


def pair(a, b):
    return ('f', 'pair', (a, b))


TWO = '(1+1)'
TYPES = [TWO, '((1+1)+1)', '((1+1)*(1+1))', '(1+(1+1))']


def rterm(s, vb, rng, depth=2):
    if s in vb and vb[s] and rng.random() < 0.35:
        return rng.choice(vb[s])
    p = tfsorts.parse(s)
    if p == '1':
        return STAR
    if p[0] == '+':
        return inl(rterm(p[1], vb, rng)) if rng.random() < 0.5 else inr(rterm(p[2], vb, rng))
    return pair(rterm(p[1], vb, rng), rterm(p[2], vb, rng))


def rsplit(s, rng, cnt):
    pats = [('v', 'g%d' % next(cnt), s)]
    for _ in range(rng.randint(0, 3)):
        idx = [k for k, p in enumerate(pats) if vh.tvars(p)]
        if not idx:
            break
        k = rng.choice(idx)
        n, srt = rng.choice(list(vh.tvars(pats[k]).items()))
        p = tfsorts.parse(srt)
        if p == '1':
            ims = [STAR]
        elif p[0] == '+':
            ims = [inl(('v', 'g%d' % next(cnt), p[1])), inr(('v', 'g%d' % next(cnt), p[2]))]
        else:
            ims = [pair(('v', 'g%d' % next(cnt), p[1]), ('v', 'g%d' % next(cnt), p[2]))]
        pats = pats[:k] + [vh.substitute(pats[k], {n: im}) for im in ims] + pats[k + 1:]
    return pats


def battery(seed):
    import itertools
    rng = random.Random(seed)
    cnt = itertools.count()
    out = []
    for _ in range(60):
        A, B = rng.choice(TYPES), rng.choice(TYPES)
        pats = rsplit(A, rng, cnt)
        f = []
        for g in pats:
            vb = {}
            for n, s in vh.tvars(g).items():
                vb.setdefault(s, []).append(('v', n, s))
            if rng.random() < 0.3:
                vb.setdefault(B, []).append(('v', 'fresh%d' % next(cnt), B))
            f.append([('ray', 1, 'i', g), ('ray', -1, 'o', rterm(B, vb, rng))])
        if rng.random() < 0.3 and len(f) > 1:
            f.pop()
        tests = []
        for _ in range(8):
            T = []
            for _ in range(rng.randint(1, 3)):
                vb = {s: [('v', 't%d' % next(cnt), s) for _ in range(2)] for s in (A, B, '1')}
                r = rng.random()
                st = []
                if r < 0.45:
                    st = [('ray', -1, 'i', rterm(A, vb, rng))]
                elif r < 0.8:
                    st = [('ray', 1, 'o', rterm(B, vb, rng))]
                else:
                    st = [('ray', -1, 'i', rterm(A, vb, rng)), ('ray', 1, 'o', rterm(B, vb, rng))]
                T.append(st)
            if rng.random() < 0.3:
                T.append([])
            tests.append(T)
        out.append((A, B, f, tests))
    return out


def run(bat):
    res = []
    for A, B, f, tests in bat:
        TY = {'i': A, 'o': B}
        for T in tests:
            r1, i1 = vh.verdict(f, T, TY, 8, detail=True)
            r2, i2 = vtb.verdict(conv(f), conv(T), conv_ty(TY), method='cover', K=3, detail=True)
            res.append((r1, i1.get('overflow'), i1.get('n_classes'), r2, i2.get('classes'),
                        i2.get('exact')))
        # executed composite with the identity of B and with eps
        g = [[('ray', 1, 'm', ('v', 'zz', B)), ('ray', -1, 'o2', ('v', 'zz', B))]]
        comp, nc, _, fr = vh.wired_cut(f, g, [('o', 'm', -1)], VB=12, TY={'o': B, 'm': B})
        res.append(('cut', vh.canon_ps(comp), nc, fr))
    return res


def conv_sort(s):
    p = tfsorts.parse(s)
    if p == '1':
        return '1'
    return (p[0], conv_sort(p[1]), conv_sort(p[2]))


def conv_t(t):
    if t[0] == 'v':
        return ('V', t[1], conv_sort(t[2]) if t[2] else None)
    return ('F', t[1], tuple(conv_t(a) for a in t[2]))


def conv(X):
    return [[('ray', r[1], r[2], conv_t(r[3])) if r[0] == 'ray' else ('pad', conv_t(r[1]))
             for r in st] for st in X]


def conv_ty(TY):
    return {k: conv_sort(v) for k, v in TY.items()}


bat = battery(1234)
before = run(bat)
import iklib  # noqa: E402,F401  (adds N to both executors)
after = run(bat)
diff = sum(1 for a, b in zip(before, after) if a != b)
npass = sum(1 for r in before if r[0] is True)
print('finite-type regression: %d verdict/composite records (%d E1 passes); differences after adding '
      'N: %d' % (len(before), npass, diff))
print('E1/E2 agreement on decided records: %d disagreements' % sum(
    1 for r in before if r[0] != 'cut' and not r[1] and r[5] and (r[0] != r[3])))
print('time %.1fs' % (time.time() - T0))
