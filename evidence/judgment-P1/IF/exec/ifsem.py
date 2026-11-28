"""IF: the semantic side, independent of the executors. Closed values of the infinite sorts are
enumerated up to a size window; instance sets are computed by MATCHING a term against closed values
(no unification). Theorem 1's prediction for a point t against a test (G, k) is
  G empty: k == 0;  G non-empty: (k == 0 and [[t]] meets [[G]]) or (k == 1 and it does not).
For the terms used here (depth <= d), intersections of instance sets are non-empty iff they are
non-empty inside the window, when the window is larger than 3d + 3 (checked per family by the
callers, which print the window and the maximal depth)."""
import itertools

TWO = ('+', '1', '1')


def values(so, W):
    """closed values of sort `so` of size < W (N: numerals < W; L2: lists of length < W//2)."""
    if so == '1':
        return [('U',)]
    if so == 'N':
        out = [('Z',)]
        for _ in range(W - 1):
            out.append(('S', out[-1]))
        return out
    if so == 'L2':
        out = []
        ls = [('NIL',)]
        out += ls
        for _ in range(max(1, W // 2) - 1):
            ls = [('CONS', c, l) for c in values(TWO, W) for l in ls]
            out += ls
        return out
    if so[0] == '+':
        return [('L', a) for a in values(so[1], W)] + [('R', b) for b in values(so[2], W)]
    return [('P', a, b) for a in values(so[1], W) for b in values(so[2], W)]


def match(pat, val, m):
    """extend substitution m (name -> closed value) so that pat m == val; False if impossible."""
    if pat[0] == 'V':
        if pat[1] in m:
            return m[pat[1]] == val
        m[pat[1]] = val
        return True
    if pat[0] != val[0] or len(pat) != len(val):
        return False
    return all(match(p, v, m) for p, v in zip(pat[1:], val[1:])
               if isinstance(p, tuple))


def is_inst(val, pat):
    return match(pat, val, {})


def inst(t, so, W):
    return frozenset(v for v in values(so, W) if is_inst(v, t))


def depth(t):
    if t[0] in ('V', 'Z', 'U', 'NIL'):
        return 0
    return 1 + max(depth(a) for a in t[1:] if isinstance(a, tuple))


def predict(t, G, k, so, W):
    if not G:
        return k == 0
    it = inst(t, so, W)
    meets = any(it & inst(g, so, W) for g in G)
    return (k == 0 and meets) or (k == 1 and not meets)


def nonunif_sem(g, h, so, W):
    """guards g, h (variables renamed apart by the caller) have disjoint instance sets."""
    return not (inst(g, so, W) & inst(h, so, W))
