"""TFa: nested sorts for generated one-leaf types, on top of VH's executor vh.py (copied unchanged).

Sorts of generated types are strings: '1', '0', '(A+B)', '(A*B)'. B4's legacy sorts 'B', 'E', 'U',
'N' keep VH's own T_tau. Constructors: '*' (the unit point), 'inl', 'inr', 'pair'.

Conventions (switches in CONFIG):
  empty_vars   False (Z2, the default): no variable of an uninhabited sort, so T_sigma is empty
               when sigma has no closed value. True (Z1): every sort has variables.
  sorted_ctors True (default): a generated constructor may occur only at a generated position, so
               R00 positions and pads carry R00 terms exactly as before.
Evidence only. Nothing here changes vh.py's diagrams, duality, H3_c, shadows or counting.
"""
import functools
import itertools

import vh
from vh import Var, Cst, ray, pad, tvars, substitute, unifiable, payload, verdict  # noqa: F401

CONFIG = {'empty_vars': False, 'sorted_ctors': True}

STAR = ('f', '*', ())
GEN_CTORS = {'*', 'inl', 'inr', 'pair'}


def inl(t):
    return ('f', 'inl', (t,))


def inr(t):
    return ('f', 'inr', (t,))


def pair(a, b):
    return ('f', 'pair', (a, b))


def Sum(a, b):
    return '(%s+%s)' % (a, b)


def Prod(a, b):
    return '(%s*%s)' % (a, b)


ONE, ZERO_T = '1', '0'
TWO = Sum(ONE, ONE)
THREE = Sum(TWO, ONE)


@functools.lru_cache(maxsize=None)
def parse(s):
    """'1' | '0' | (op, A, B) for a generated sort; None for a legacy or R00 sort."""
    if s in ('1', '0'):
        return s
    if not (isinstance(s, str) and s.startswith('(') and s.endswith(')')):
        return None
    depth = 0
    for i, ch in enumerate(s):
        if ch == '(':
            depth += 1
        elif ch == ')':
            depth -= 1
        elif ch in '+*' and depth == 1:
            return (ch, s[1:i], s[i + 1:-1])
    raise ValueError(s)


def is_gen(s):
    return parse(s) is not None


@functools.lru_cache(maxsize=None)
def values(s):
    """The closed values V_s, in a fixed order."""
    p = parse(s)
    if p == '1':
        return (STAR,)
    if p == '0':
        return ()
    op, a, b = p
    if op == '+':
        return tuple(inl(x) for x in values(a)) + tuple(inr(y) for y in values(b))
    return tuple(pair(x, y) for x in values(a) for y in values(b))


def inhabited(s):
    return len(values(s)) > 0


_orig_in_T = vh.in_T
_orig_typed = vh.typed


def in_T(t, ty, mode='full'):
    if not is_gen(ty):
        return _orig_in_T(t, ty, mode)
    if t[0] == 'v':
        if mode == 'nosort':
            return True
        return t[2] == ty and (CONFIG['empty_vars'] or inhabited(ty))
    p = parse(ty)
    if p == '1':
        return t == STAR
    if p == '0':
        return False
    op, a, b = p
    if op == '+':
        if t[1] == 'inl' and len(t[2]) == 1:
            return in_T(t[2][0], a, mode)
        if t[1] == 'inr' and len(t[2]) == 1:
            return in_T(t[2][0], b, mode)
        return False
    if t[1] == 'pair' and len(t[2]) == 2:
        return in_T(t[2][0], a, mode) and in_T(t[2][1], b, mode)
    return False


def has_gen_ctor(t):
    if t[0] == 'v':
        return False
    return t[1] in GEN_CTORS or any(has_gen_ctor(a) for a in t[2])


def typed(X, TY, mode='full', pads_are_r00=True):
    if not _orig_typed(X, TY, mode, pads_are_r00):
        return False
    if mode == 'full' and CONFIG['sorted_ctors']:
        for st in X:
            for r in st:
                if r[0] == 'pad' and not pads_are_r00:
                    continue        # pads exempt from sorting carry anything
                if r[0] == 'pad' or r[2] not in TY:
                    if has_gen_ctor(payload(r)):
                        return False
    return True


vh.in_T = in_T
vh.typed = typed

_orig_skel = vh.skel


def skel(alt, X, i, p):
    """VH's skel indexes the site of every ray, which crashes on a pad inside a split alternative.
    Pads are never linked, so their skeleton key only has to be distinct."""
    if X[i][p][0] == 'pad':
        return ('P', i, p)
    return _orig_skel(alt, X, i, p)


vh.skel = skel

# ------------------------------------------------------------------ printing ----------------

SORT_NAMES = {TWO: '2', THREE: '3', Prod(TWO, TWO): '2x2', Prod(ONE, ONE): '1x1'}


def sname(s):
    if s is None:
        return ''
    if s in SORT_NAMES:
        return SORT_NAMES[s]
    p = parse(s)
    if isinstance(p, tuple):
        return '(%s%s%s)' % (sname(p[1]), '+' if p[0] == '+' else 'x', sname(p[2]))
    return s


def ts(t):
    if t[0] == 'v':
        n = t[1]
        while isinstance(n, tuple):
            n = n[-1]
        return '%s' % n
    if t[1] == '*':
        return '*'
    if not t[2]:
        return t[1]
    return '%s(%s)' % (t[1], ','.join(ts(a) for a in t[2]))


def rs(r):
    if r[0] == 'pad':
        return 'pad(%s)' % ts(r[1])
    return '%s%s(%s)' % ('+' if r[1] > 0 else '-', r[2], ts(r[3]))


def cs(X):
    if not X:
        return '(empty)'
    return ' + '.join('[' + ', '.join(rs(r) for r in st) + ']' for st in X)

# ------------------------------------------------------------------ terms of a sort ---------


def _linear(s, fresh):
    out = []
    if CONFIG['empty_vars'] or inhabited(s):
        out.append(('v', next(fresh), s))
    p = parse(s)
    if p == '1':
        out.append(STAR)
    elif p == '0':
        pass
    elif p[0] == '+':
        out += [inl(t) for t in _linear(p[1], fresh)] + [inr(t) for t in _linear(p[2], fresh)]
    else:
        out += [pair(a, b) for a in _linear(p[1], fresh) for b in _linear(p[2], fresh)]
    return out


def _occ(t, acc):
    if t[0] == 'v':
        acc.append(t)
    else:
        for a in t[2]:
            _occ(a, acc)
    return acc


def _set_partitions(items):
    if not items:
        yield []
        return
    first, rest = items[0], items[1:]
    for part in _set_partitions(rest):
        yield [[first]] + part
        for i in range(len(part)):
            yield part[:i] + [[first] + part[i]] + part[i + 1:]


def canon_term(t, prefix='v'):
    """Rename variables in order of first (depth-first) occurrence: v0, v1, ..."""
    ren = {}
    for v in _occ(t, []):
        if v[1] not in ren:
            ren[v[1]] = ('v', '%s%d' % (prefix, len(ren)), v[2])
    return substitute(t, ren)


@functools.lru_cache(maxsize=None)
def _terms_cached(s, share, flag):
    cnt = itertools.count()
    fresh = ('x%d' % next(cnt) for _ in itertools.count())
    out = {}
    for t in _linear(s, fresh):
        occs = _occ(t, [])
        if not share:
            groups = [[]]
            c = canon_term(t)
            out[repr(c)] = c
            continue
        bysort = {}
        for v in occs:
            bysort.setdefault(v[2], []).append(v[1])
        sorts = sorted(bysort)
        for parts in itertools.product(*[list(_set_partitions(bysort[k])) for k in sorts]):
            m = {}
            for k, part in zip(sorts, parts):
                for block in part:
                    for n in block:
                        m[n] = ('v', block[0], k)
            c = canon_term(substitute(t, m))
            out[repr(c)] = c
    return tuple(sorted(out.values(), key=lambda x: (len(repr(x)), repr(x))))


def terms(s, share=True):
    """T_s up to renaming (finite for a generated finite sort), with all sharing patterns."""
    return list(_terms_cached(s, share, CONFIG['empty_vars']))


def inst(t):
    """The instance set [[t]]: its closed instances."""
    vs = sorted(tvars(t).items(), key=lambda kv: repr(kv[0]))
    res = set()
    for vals in itertools.product(*[values(s) for _, s in vs]):
        res.add(substitute(t, {n: v for (n, _), v in zip(vs, vals)}))
    return frozenset(res)


def rename_apart(t, tag):
    ren = {n: ('v', (tag, n), s) for n, s in tvars(t).items()}
    return substitute(t, ren)

# ------------------------------------------------------------------ points and tests at {l} -


def point(t, site='l'):
    return [[ray(-1, site, t)]]


def test(G, k=0, site='l'):
    """Consumers [+site(g)] for g in G, plus k blank stars."""
    return [[ray(+1, site, g)] for g in G] + [[] for _ in range(k)]


def predict(t, G, k):
    """Theorem 1 (instance-set semantics) for a well-formed test (G, k) at the own location."""
    if not G:
        return k == 0
    meets = bool(inst(t) & frozenset().union(*[inst(g) for g in G]))
    return (meets and k == 0) or ((not meets) and k == 1)


def pairwise_nonunifiable(G):
    return all(not unifiable(a, b) for a, b in itertools.combinations(G, 2))


def run(M, T, TY, VB=10):
    """P_sh verdict with detail: (pass, info)."""
    return verdict(M, T, TY, VB=VB, detail=True)
