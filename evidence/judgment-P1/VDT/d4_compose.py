"""VDT, claim 4 (D4's corollary): members satisfying the copy law (every fibre a singleton; one-value
fresh variables and pads allowed) compose by execution: the composite is finite, nothing is frozen,
it is typed with valid splits, and R_{g o f} = R_g o R_f. Also the literal wording 'an output with only
one-value fresh variables meets at most one guard', and a non-function member's composite (TFb R9)."""
import itertools
import os
import random
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import vx  # noqa: E402
import nf  # noqa: E402
from vx import V, ray, pad, ONE, TWO, THREE, Prod, Sum, UNIT, A_, B_, inl, pair  # noqa: E402


def fn_member(A, B, rng):
    while True:
        f = nf.rcand(A, [B], rng, partial=0.0, p_fresh=0.5, p_pad=0.3)
        G = vx.graph_rel(f, A)
        if all(len(ds) == 1 for ds in G.values()):
            return f


def main():
    rng = random.Random(3141)
    st = dict(pairs=0, infinite=0, frozen=0, untyped_or_bad_split=0, rel_mismatch=0, with_onevalue_fresh=0)
    triples = [(TWO, TWO, TWO), (TWO, THREE, TWO), (THREE, Prod(ONE, ONE), TWO), (TWO, Prod(TWO, ONE), THREE),
               (Prod(TWO, TWO), TWO, Prod(TWO, ONE)), (ONE, Sum(ONE, Prod(ONE, ONE)), TWO)]
    for A, B, C in triples:
        for _ in range(60):
            f, g = fn_member(A, B, rng), fn_member(B, C, rng)
            if any(n for s in f for r in s if r[0] == 'S' and r[1] < 0 for n in vx.tvars(r[3])
                   if n not in vx.tvars(vx.guard_of(s))):
                st['with_onevalue_fresh'] += 1
            res = vx.compose(g, f, B)
            st['pairs'] += 1
            if res['infinite'] or res['overflow']:
                st['infinite'] += 1
                continue
            if res['frozen']:
                st['frozen'] += 1
            TY = {'i': A, 'o': C}
            if not vx.typed(res['stars'], TY) or not vx.find_splits(res['stars'], TY)[2]:
                st['untyped_or_bad_split'] += 1
                print('  BAD COMPOSITE', vx.cstr(f), '|', vx.cstr(g), '->', vx.cstr(res['stars']))
                continue
            Gf, Gg, Ggf = vx.graph_rel(f, A), vx.graph_rel(g, B), vx.graph_rel(res['stars'], A)
            comp = {c: frozenset(e for d in Gf[c] for e in Gg[d[0]]) for c in vx.values(A)}
            if comp != Ggf:
                st['rel_mismatch'] += 1
                print('  R MISMATCH', vx.cstr(f), '|', vx.cstr(g))
    print('composition of copy-satisfying members:', st)
    # the literal wording
    idB = vx.rc([(V('x', TWO), V('x', TWO))])
    eta = vx.rc([(A_, A_), (B_, B_)])
    out = vx.outs_of(idB[0], 'o')[0]
    print('id_2 output x (no fresh variable at all) meets', sum(vx.unifiable(out, vx.guard_of(s)) for s in eta),
          'guards of the split eta_2; eta o id =', vx.cstr(vx.compose(eta, idB, TWO)['stars']))
    # a non-function member: fresh output into swap (TFb R9): overlapping guards, outside U_c
    f = vx.rc([(V('x', ONE), V('v', TWO))])
    sw = vx.rc([(A_, B_), (B_, A_)])
    r = vx.compose(sw, f, TWO)
    print('swap o [+i(x), -o(v:2)] =', vx.cstr(r['stars']), '; valid split:', vx.find_splits(r['stars'], {'i': ONE, 'o': TWO})[2:])


if __name__ == '__main__':
    main()
