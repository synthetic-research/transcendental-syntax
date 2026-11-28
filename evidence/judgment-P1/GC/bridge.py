"""GC: translation between gcx.py's format and vtbnd.py's (VTb's) format, plus printing of closed
values as strings for the Rel model."""
import gcx as G
import vtbnd as W


def ty_to_w(ty):
    if ty == G.ONE:
        return W.ONE
    return ('+' if ty[0] == '+' else '*', ty_to_w(ty[1]), ty_to_w(ty[2]))


def term_to_w(t):
    if t[0] == 'v':
        return ('V', t[1], ty_to_w(t[2]))
    return ('F', t[1], tuple(term_to_w(x) for x in t[2]))


def star_to_w(st):
    return [('ray', r[0], r[1], term_to_w(r[2])) for r in st]


def sliced_to_w(C):
    """returns (stars in VTb format, labels list)."""
    return [star_to_w(st) for st, lab in C], [lab for st, lab in C]


def ty_from_w(ty):
    if ty == W.ONE:
        return G.ONE
    return ('+' if ty[0] == '+' else 'x', ty_from_w(ty[1]), ty_from_w(ty[2]))


def term_from_w(t):
    if t[0] == 'V':
        return ('v', t[1], ty_from_w(t[2]) if t[2] is not None else None)
    return ('c', t[1], tuple(term_from_w(x) for x in t[2]))


def sliced_from_w(stars, labs):
    out = []
    for st, lab in zip(stars, labs):
        out.append((tuple((r[1], r[2], term_from_w(r[3])) for r in st if r[0] == 'ray'), lab))
    return out


def vstr(t):
    """closed value as a string (gcx format)."""
    if t == G.STAR:
        return '*'
    if t == G.A_:
        return 'a'
    if t == G.B_:
        return 'b'
    return '%s(%s)' % (t[1], ','.join(vstr(x) for x in t[2]))


def rel_str(R):
    return frozenset((vstr(c), vstr(d)) for (c, d) in R)


def set_str(U):
    return frozenset(vstr(c) for c in U)


def wverdict(M, T, TY, method='cover', K=4, VB=8):
    """VTb-format verdict for gcx-format sliced constellations M, T."""
    Ms, Ml = sliced_to_w(M)
    Ts, Tl = sliced_to_w(T)
    labels = [None if l is None else ('M', l) for l in Ml] + [None if l is None else ('T', l) for l in Tl]
    TYw = {k: ty_to_w(v) for k, v in TY.items()}
    res, info = W.verdict(Ms, Ts, TYw, method=method, K=K, VB=VB, detail=True, labels=labels)
    return res, info
