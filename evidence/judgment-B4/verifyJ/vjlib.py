# vjlib.py -- verifier VJ's independent semantic model of C_c = Fam_x(M_c) on case types.
# Written from the definitions (H's regime R_c, J's statements), not from J's code.
#
# Base literals:  ('F', n)  a finite type with constants 0..n-1;  ('N',)  the naturals.
#   (R00's Y_i are not modelled; they are handled by hand in the report.)
# Single-leaf maps (M_c), always in normal form:
#   out of ('F', n):  ('fun', vals)            vals[i] = image of constant i (an int)
#   out of ('N',):    ('pat', k, head, tail)   head: tuple of length k
#                      tail ('c', v): f(n) = v for n >= k
#                      tail ('s', d): f(n) = n + d for n >= k   (target N only; k + d >= 0)
#   Normal form: minimal k.
# Fam_x arrows Gamma -> Delta:  (phi, comps), phi[k] = input leaf of output k,
#   comps[k] a single-leaf map Gamma[phi[k]] -> Delta[k].
import itertools

U = ('F', 1); B = ('F', 2); E = ('F', 3); N = ('N',)
def Fn(n): return ('F', n)
def isF(A): return A[0] == 'F'
def size(A): return A[1] if isF(A) else None

# ---------- single-leaf maps ----------
def ev(f, n):
    if f[0] == 'fun':
        return f[1][n]
    _, k, head, tail = f
    if n < k:
        return head[n]
    return tail[1] if tail[0] == 'c' else n + tail[1]

def norm(f):
    if f[0] == 'fun':
        return ('fun', tuple(f[1]))
    _, k, head, tail = f
    head = list(head)
    while k > 0:
        # can the tail formula be extended down to n = k-1 ?
        n = k - 1
        tv = tail[1] if tail[0] == 'c' else n + tail[1]
        if tail[0] == 's' and tv < 0:
            break
        if head[n] != tv:
            break
        head.pop(); k -= 1
    return ('pat', k, tuple(head), tail)

def mk_pat(k, head, tail):
    assert len(head) == k
    if tail[0] == 's':
        assert k + tail[1] >= 0
    return norm(('pat', k, tuple(head), tail))

def ident(A):
    if isF(A):
        return ('fun', tuple(range(A[1])))
    return ('pat', 0, (), ('s', 0))

def depth(f):
    return 0 if f[0] == 'fun' else f[1]

def comp1(g, f):
    """g o f for single-leaf maps (f first)."""
    if f[0] == 'fun':
        return ('fun', tuple(ev(g, v) for v in f[1]))
    _, k, head, tail = f
    if tail[0] == 'c':
        return norm(('pat', k, tuple(ev(g, v) for v in head), ('c', ev(g, tail[1]))))
    d = tail[1]
    if g[0] == 'fun':
        raise ValueError('shift tail into a finite type')
    _, k2, head2, tail2 = g
    K = max(k, k2 - d, 0)
    newhead = tuple(ev(g, ev(f, i)) for i in range(K))
    if tail2[0] == 'c':
        t = ('c', tail2[1])
    else:
        t = ('s', d + tail2[1])
    return norm(('pat', K, newhead, t))

def finite_to_one1(f):
    if f[0] == 'fun':
        return True
    return f[3][0] == 's'

# enumerations of single-leaf maps (bounded where needed)
def maps1(A, Bc, K=2, V=2, D=2):
    """All maps A -> Bc; bounded when N is involved:
       out of F into N: values <= V;  out of N: normal-form depth <= K,
       values <= V (heads and constant tails), shifts with |d| <= max(D,K) as allowed."""
    out = []
    if isF(A):
        vals = range(Bc[1]) if isF(Bc) else range(V + 1)
        for t in itertools.product(vals, repeat=A[1]):
            out.append(('fun', t))
        return out
    seen = set()
    vals = list(range(Bc[1])) if isF(Bc) else list(range(V + 1))
    for k in range(K + 1):
        for head in itertools.product(vals, repeat=k):
            tails = [('c', v) for v in vals]
            if not isF(Bc):
                tails += [('s', d) for d in range(-k, D + 1)]
            for t in tails:
                f = mk_pat(k, head, t)
                if f not in seen:
                    seen.add(f); out.append(f)
    return out

# ---------- Fam_x arrows ----------
def arrow(phi, comps):
    return (tuple(phi), tuple(comps))

def comp(g, h):
    """g o h (h first). h: Gamma -> Delta, g: Delta -> Theta."""
    phig, cg = g; phih, ch = h
    phi = tuple(phih[phig[l]] for l in range(len(phig)))
    cs = tuple(comp1(cg[l], ch[phig[l]]) for l in range(len(phig)))
    return (phi, cs)

def idarrow(G):
    return (tuple(range(len(G))), tuple(ident(A) for A in G))

def proj(G, i):
    return ((i,), (ident(G[i]),))

def pair(*arrs):
    phi = sum((a[0] for a in arrs), ())
    cs = sum((a[1] for a in arrs), ())
    return (phi, cs)

def homs(G, Dl, **bounds):
    """All arrows G -> Dl (bounded as in maps1)."""
    per = []
    for Dk in Dl:
        opts = []
        for j, Gj in enumerate(G):
            for f in maps1(Gj, Dk, **bounds):
                opts.append((j, f))
        per.append(opts)
    out = []
    for choice in itertools.product(*per):
        out.append((tuple(c[0] for c in choice), tuple(c[1] for c in choice)))
    return out

def finite_to_one(a):
    return all(finite_to_one1(c) for c in a[1])

# ---------- the functor Phi to FinSet (finite leaves only) ----------
def phi_fun(a, G):
    """The function prod G -> prod D, as a dict on tuples of constants."""
    phi, cs = a
    res = {}
    for pt in itertools.product(*[range(A[1]) for A in G]):
        res[pt] = tuple(ev(cs[k], pt[phi[k]]) for k in range(len(phi)))
    return tuple(sorted(res.items()))

# ---------- the calibration arrows ----------
P_MAP = ('fun', (0, 0, 1))          # p: E -> B, x,y |-> a, z |-> b   (a=0, b=1; x=0,y=1,z=2)
p_arr = ((0,), (P_MAP,))
PRED = mk_pat(1, (0,), ('s', -1))   # pred: N -> N
pred_arr = ((0,), (PRED,))
SUCC = mk_pat(0, (), ('s', 1))

def show1(f):
    if f[0] == 'fun':
        return 'fun' + str(list(f[1]))
    _, k, head, tail = f
    s = ', '.join('%d->%d' % (i, v) for i, v in enumerate(head))
    t = ('n>=%d->%d' % (k, tail[1])) if tail[0] == 'c' else ('n>=%d->n%+d' % (k, tail[1]))
    return '[' + (s + ', ' if s else '') + t + ']'

def show(a):
    return ' ; '.join('out%d<-in%d:%s' % (k, a[0][k], show1(a[1][k])) for k in range(len(a[0])))
