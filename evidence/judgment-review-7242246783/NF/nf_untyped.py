"""Agent NF, check C15: the normalisation lemma needs typed duality at the interface. With ES2022's
duality at i (dual iff opposite sign, same site and unifiable payloads), the normal form's
specialised guards lose partners. Run: python3 -I nf_untyped.py"""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from nf_engine import Z, S, A_, B_, V, nf_int, diagrams, cstr, unifiable, exact_key
from nf_zoo import pl, mi, st, x, y, z

f = [st(pl('i', x), mi('k', x)), st(pl('k', Z), mi('o', A_)), st(pl('k', S(z)), mi('o', B_))]
U = [st(mi('i', S(y)))]


def partners_mixed(X, untyped):
    refs = [(i, p) for i, s in enumerate(X) for p in range(len(s))]
    P = {}
    for (i, p) in refs:
        sg, site, t = X[i][p]
        P[(i, p)] = [(j, q) for (j, q) in refs if (j, q) != (i, p) and X[j][q][0] == -sg
                     and X[j][q][1] == site
                     and (site not in untyped or unifiable(t, X[j][q][2]))]
    return P


NF = nf_int(f, ['k'], 8)[0]
print('f = %s;  NF_int(f) = %s;  U = %s' % (cstr(f), cstr(NF), cstr(U)))
for label, untyped in (('typed duality at i', set()), ("ES2022's duality at i", {'i'})):
    for name, X in (('f + U', f + U), ('NF_int(f) + U', NF + U)):
        ds, ov = diagrams(X, partners_mixed(X, untyped), 8)
        print('   %-22s %-14s correct saturated diagrams: %d  %s'
              % (label, name, len(ds), '; '.join(cstr([X[i] for i in v]) for v, l in ds)))
