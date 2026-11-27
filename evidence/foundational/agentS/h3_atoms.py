"""Strict pole without H3, atomic superego (agent S, #58 D2, review 25 sec. 4). Evidence only.
R01, one site lam (a positive leaf: member sign +, test sign -).
gen = {g1 = [+lam(X), anchor], g2 = [+lam(i0.Y), anchor]};  J in gen^perp iff for k = 1, 2:
  strict(gk^- + J) and strict(J^- + gk)   (Def 8, no H3 anywhere).
Part 1: the garbage example J = {[-lam(i0.Y'), anchor], [+lam(l.V), -lam(V)]}.
Part 2: all guardians with <= MAXR site rays in <= 2 stars, payloads from a small grammar
        (star variable V, l.V, r.V, i0.V, a fresh variable); report members and their live part.
"""
import os, sys, itertools
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), 'vlib'))
from vmodel import Const, V, C, dot, ANC, classes, anchored_report, at_most_one_partner

LAM = (0, ())
def strict(K, bound):
    found, hit = classes(K, bound)
    rep = anchored_report(K, found)
    n = len(found)
    if n >= 2:
        return False, found
    if n == 1:
        labels, adj, s = list(found.values())[0]
        k = sum(1 for l in labels for r in K.stars[l] if r == ANC)
        if not (rep[0][1] and k == 1):
            return False, found
        return (None if hit else True), found
    return (None if hit else False), found

def prune(S):
    return [[r for r in st if r != ANC] for st in S]

GEN = [[[('s', +1, LAM, V('X')), ANC]], [[('s', +1, LAM, dot(C('i0'), V('Y'))), ANC]]]

def in_genperp(J, bound=9):
    """Returns (verdict, live star indices of J over the four unions)."""
    live = set()
    verdict = True
    for g in GEN:
        for K, offset in ((Const(prune(g) + J), len(g)), (Const(prune(J) + g), 0)):
            r, found = strict(K, bound)
            for c, (labels, adj, s) in found.items():
                for l in labels:
                    j = l - offset
                    if 0 <= j < len(J):
                        live.add(j)
            if r is False:
                return False, live
            if r is None:
                verdict = None
    return verdict, live

if __name__ == '__main__':
    Vv, Yp = V('V'), V('Yp')
    J = [[('s', -1, LAM, dot(C('i0'), Yp)), ANC], [('s', +1, LAM, dot(C('l'), Vv)), ('s', -1, LAM, Vv)]]
    print('== Part 1: garbage example')
    print('   J =', J)
    print('   J in strict gen^perp (no H3):', in_genperp(J, bound=10))
    for g in GEN:
        U = Const(prune(g) + J)
        print('   union g^- + J satisfies H3:', at_most_one_partner(U), '; partners of the generator ray:', U.partners[(0, 0)])
    # Part 2
    MAXR = int(sys.argv[1]) if len(sys.argv) > 1 else 2
    def payloads(tag):
        return [('V', V('V%s' % tag)), ('l.V', dot(C('l'), V('V%s' % tag))), ('r.V', dot(C('r'), V('V%s' % tag))),
                ('i0.V', dot(C('i0'), V('V%s' % tag))), ('W', None)]
    cnt = itertools.count()
    def ray(sign, pname, tag):
        p = dict(payloads(tag))[pname]
        if p is None:
            p = V('W%d' % next(cnt))
        return ('s', sign, LAM, p)
    kinds = [(sg, pn) for sg in (-1, +1) for pn, _ in payloads('x')]
    members = []
    undl = []
    total = und = 0
    for k0 in range(1, MAXR + 1):
        for k1 in range(0, MAXR + 1 - k0):
            for r0 in itertools.combinations_with_replacement(kinds, k0):
                for r1 in itertools.combinations_with_replacement(kinds, k1):
                    st0 = [ray(sg, pn, 'a') for sg, pn in r0] + [ANC]
                    Jc = [st0] + ([[ray(sg, pn, 'b') for sg, pn in r1]] if k1 else [])
                    total += 1
                    v, live = in_genperp(Jc)
                    if v is None:
                        und += 1
                        undl.append((r0, r1, sorted(live)))
                    elif v:
                        members.append((r0, r1, sorted(live)))
    print('== Part 2: guardians with <= %d site rays in <= 2 stars: %d candidates, %d undecided (bound)' % (MAXR, total, und))
    name = lambda rs: '[' + ', '.join(('+' if s > 0 else '-') + 'lam(' + p + ')' for s, p in rs) + ']'
    for r0, r1, live in members:
        print('   member: petiole %s anchor; other star %s; live stars %s' % (name(r0), name(r1) if r1 else '-', live))
    for r0, r1, live in undl:
        print('   undecided: petiole %s anchor; other star %s; stars live in found classes %s' % (name(r0), name(r1) if r1 else '-', live))
