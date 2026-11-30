"""Agent NF: the constellations and tests used by nf_checks.py. Stars are written as in the
records; variables are star-local (every diagram scopes them per occurrence)."""
from nf_engine import V, Z, S, A_, B_, PAIR, PROD, num

N, B = 'N', 'B'
NN = PROD('N', 'N')


def pl(site, t):
    return (+1, site, t)


def mi(site, t):
    return (-1, site, t)


def st(*rays):
    return tuple(rays)


x, y, z, w = V('x', N), V('y', N), V('z', N), V('w', N)
xb, yb, wb = V('x', B), V('y', B), V('w', B)
xp, yp = V('xp', NN), V('yp', NN)

TY_NB = {'i': N, 'o': B, 'k': N}
TY_NB2 = {'i': N, 'o': B, 'k1': N, 'k2': N}
TY_NN = {'i': N, 'o': N}
TY_NNk = {'i': N, 'o': N, 'k': NN}
TY_BB = {'i': B, 'o': B, 'k': B}
TY_BBn = {'i': B, 'o': B, 'k': N}

# ---------------------------------------------------------------- members --------------------
MEMBERS = {}

# H's is-even, literally: the p-split sends its tails to o, o and k
MEMBERS['is-even'] = ([st(pl('i', Z), mi('o', A_)), st(pl('i', S(Z)), mi('o', B_)),
                       st(pl('i', S(S(y))), mi('k', y)),
                       st(pl('k', Z), mi('o', A_)), st(pl('k', S(Z)), mi('o', B_)),
                       st(pl('k', S(S(y))), mi('k', y))], TY_NB, ['k'])
# entry-star variant
MEMBERS['is-even_E'] = ([st(pl('i', x), mi('k', x)),
                         st(pl('k', Z), mi('o', A_)), st(pl('k', S(Z)), mi('o', B_)),
                         st(pl('k', S(S(y))), mi('k', y))], TY_NB, ['k'])
# RJ's rec-const-a and const-a
MEMBERS['rec-const-a'] = ([st(pl('i', Z), mi('o', A_)), st(pl('i', S(y)), mi('k', y)),
                           st(pl('k', Z), mi('o', A_)), st(pl('k', S(y)), mi('k', y))], TY_NB, ['k'])
MEMBERS['const-a'] = ([st(pl('i', x), mi('o', A_))], {'i': N, 'o': B}, [])
# RE's Phi' and Psi (section 1.4)
MEMBERS["Phi'"] = ([st(pl('i', Z), mi('o', A_)), st(pl('i', S(Z)), mi('k', Z)),
                    st(pl('i', S(S(y))), mi('o', B_)), st(pl('k', Z), mi('o', B_))], TY_NB, ['k'])
MEMBERS['Psi'] = ([st(pl('i', Z), mi('o', A_)), st(pl('i', S(Z)), mi('o', B_)),
                   st(pl('i', S(S(y))), mi('o', B_))], {'i': N, 'o': B}, [])
# identity and its fold, Fold(N, 0, s)
MEMBERS['id_N'] = ([st(pl('i', x), mi('o', x))], TY_NN, [])
MEMBERS['Fold(N,0,s)'] = ([st(pl('i', y), mi('k', PAIR(y, Z))),
                           st(pl('k', PAIR(Z, x)), mi('o', x)),
                           st(pl('k', PAIR(S(y), x)), mi('k', PAIR(y, S(x))))], TY_NNk, ['k'])
# VR's two presentations of doubling
D1 = [st(pl('i', y), mi('k', PAIR(y, Z))),
      st(pl('k', PAIR(Z, x)), mi('o', x)),
      st(pl('k', PAIR(S(y), x)), mi('k', PAIR(y, S(S(x)))))]
MEMBERS['D1'] = (D1, TY_NNk, ['k'])
MEMBERS['D3'] = ([st(pl('i', Z), mi('o', Z)), st(pl('i', S(Z)), mi('o', num(2))),
                  st(pl('i', S(S(y))), mi('k', PAIR(y, num(4))))] + D1[1:], TY_NNk, ['k'])
MEMBERS['double'] = ([st(pl('i', Z), mi('o', Z))], TY_NN, [])  # placeholder, replaced below
# errors
MEMBERS['cyc'] = ([st(pl('i', xb), mi('o', xb)), st(pl('k', yb), mi('k', yb))], TY_BB, ['k'])
MEMBERS['div'] = ([st(pl('i', Z), mi('o', A_)), st(pl('i', S(x)), mi('k', x)),
                   st(pl('k', y), mi('k', S(y)))], TY_NB, ['k'])
MEMBERS['stuck'] = ([st(pl('i', Z), mi('o', A_)), st(pl('i', S(x)), mi('k', S(x))),
                     st(pl('k', Z), mi('o', B_))], TY_NB, ['k'])
MEMBERS['partial'] = ([st(pl('i', Z), mi('o', A_))], {'i': N, 'o': B}, [])
MEMBERS['dom0'] = ([st(pl('i', x), mi('k', S(x))), st(pl('k', Z), mi('o', A_))], TY_NB, ['k'])
MEMBERS['nondet'] = ([st(pl('i', xb), mi('k', y)), st(pl('k', Z), mi('o', A_)),
                      st(pl('k', S(z)), mi('o', B_))], TY_BBn, ['k'])
del MEMBERS['double']

# ---------------------------------------------------------------- tests ----------------------


def copoints(osort):
    if osort == B:
        return {'0': [], 'eps': [st(pl('o', wb))], 'sp': [st(pl('o', A_)), st(pl('o', B_))]}
    return {'0': [], 'eps': [st(pl('o', w))], 'sp': [st(pl('o', Z)), st(pl('o', S(w)))]}


def points(isort):
    if isort == B:
        return {'a': A_, 'b': B_, 'v': xb}
    return {'0': Z, '1': num(1), '2': num(2), '3': num(3), 'v': x, 'sv': S(x)}


def outvals(osort):
    if osort == B:
        return {'a': A_, 'b': B_}
    return {'0': Z, '1': num(1), '2': num(2), '4': num(4)}


def tests(TY):
    isort, osort = TY['i'], TY['o']
    out = []
    cps = copoints(osort)
    pts = points(isort)
    for pn, pt in pts.items():
        for cn, cp in cps.items():
            out.append(('[-i(%s)]+%s' % (pn, cn), [st(mi('i', pt))] + cp))
        out.append(('[-i(%s)]+[]' % pn, [st(mi('i', pt)), st()]))
        for dn, d in outvals(osort).items():
            if pn in ('v', 'sv'):
                continue
            out.append(('probe(%s,%s)' % (pn, dn), [st(mi('i', pt)), st(pl('o', d))]))
    for cn, cp in cps.items():
        out.append(('pointfree:%s' % cn, cp))
    for dn, d in outvals(osort).items():
        out.append(('pointfree:[+o(%s)]' % dn, [st(pl('o', d))]))
    out.append(('blank', [st()]))
    if isort == osort:
        v = xb if isort == B else x
        out.append(('Tfix', [st(mi('i', v), pl('o', v))]))
        out.append(('Tfix+[]', [st(mi('i', v), pl('o', v)), st()]))
    return out


def closed_inputs(T):
    """True when T has a -i ray and every -i ray of T carries a closed payload."""
    neg_i = [r for s in T for r in s if r[0] < 0 and r[1] == 'i']
    if not neg_i:
        return False
    from nf_engine import tvars
    return all(not tvars(r[2]) for r in neg_i)
