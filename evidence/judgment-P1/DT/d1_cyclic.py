"""D1: the double-link (cyclic) tests, deliberately. For R_c-shaped f at {i:A, o:B}, a test star
X = [-i(a), +o(g)] (or a split of such alternatives) meets f's skeleton vertex twice, so the
component is a cycle and its count is 0 or infinite (P1): with one blank star the test passes iff
no cover is solvable, i.e. iff there is no closed walk c1 -> d1 -> c2 -> ... -> c1 with
d_m in R_f(c_m) and (d_m, c_{m+1}) in rel(X) = {(g th, a th)}. That is a function of R_f only.
(a) the hand prediction against both engines, for many f and X;
(b) R-equal pairs on cyclic tests only (separations counted)."""
import itertools
import os
import random
import sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import dt  # noqa: E402
import dt_tests as G  # noqa: E402
from d1_equiv import ground_variant, eta_out_variant  # noqa: E402
from dt import V, ray, pair, ONE, TWO, THREE, Prod  # noqa: E402


def rel_of_test_star(alts, A, B):
    """rel(X): pairs (d, c) with d an instance of g and c the matching instance of a, over X's
    alternatives [-i(a), +o(g)]."""
    rel = set()
    for a, g in alts:
        vs = list(dt.tvars(('F', 't', (a, g))).items())
        for combo in itertools.product(*[dt.values(s) for _, s in vs]):
            m = {n: v for (n, _), v in zip(vs, combo)}
            rel.add((dt.subst(g, m), dt.subst(a, m)))
    return rel


def predict_cycle(Rf, rel, A):
    """is there a closed walk c -> d -> c' ... ? (graph on V_A: c -> c' iff some d in R_f(c)
    with (d, c') in rel); a cycle exists iff some c reaches itself."""
    succ = {c: {c2 for d in Rf[c] for (d2, c2) in rel if d2 == d} for c in dt.values(A)}
    for c0 in dt.values(A):
        seen, todo = set(), [c0]
        while todo:
            c = todo.pop()
            for c2 in succ[c]:
                if c2 == c0:
                    return True
                if c2 not in seen:
                    seen.add(c2)
                    todo.append(c2)
    return False


def main():
    rng = random.Random(99)
    st = dict(tests=0, decided=0, overflow=0, mismatch=0, engine_disagree=0, passes=0, pairs=0,
              pair_tests=0, pair_sep=0, pair_informative=0, pair_overflow=0)
    for A, B in [(TWO, TWO), (ONE, TWO), (TWO, THREE), (THREE, TWO), (TWO, Prod(TWO, TWO)), (TWO, ONE)]:
        TY = {'i': A, 'o': B}
        for _ in range(30):
            f = G.rand_cand(A, B, rng, partial=0.3, p_fresh=0.45)
            Rf = dt.single_out(dt.R_of(f, A))
            variants = [ground_variant(f, A), eta_out_variant(f)]
            for _ in range(12):
                # X: a single double-link star or a split of them, sharing variables where sorts allow
                if rng.random() < 0.6:
                    a = G.rand_term(A, rng, ('h',))
                    g = G.rand_term(B, rng, ('h',))
                    alts = [(a, g)]
                else:
                    pats = G.rand_split(B, rng, steps=rng.randint(1, 3), partial=0.2)
                    alts = []
                    for p in pats:
                        a = G.rand_term(A, rng, ('h',))
                        # share: rename a variable of the guard to a variable of the point of the
                        # same sort, when there is one (correlated alternatives)
                        av = dt.tvars(a)
                        for n, s in list(dt.tvars(p).items()):
                            same = [m for m, s2 in av.items() if s2 == s]
                            if same and rng.random() < 0.7:
                                p = dt.subst(p, {n: V(same[0], s)})
                        alts.append((a, p))
                    if not dt.guards_ok([p for _, p in alts]):
                        continue
                T = [[ray(-1, 'i', a), ray(+1, 'o', g)] for a, g in alts] + [[]]
                rel = rel_of_test_star(alts, A, B)
                want_pass = not predict_cycle(Rf, rel, A)
                x, y, dec, agree = dt.both(f, T, TY)
                st['tests'] += 1
                if not dec:
                    st['overflow'] += 1
                    continue
                st['decided'] += 1
                if not agree:
                    st['engine_disagree'] += 1
                if (x == 'pass') != want_pass:
                    st['mismatch'] += 1
                    if st['mismatch'] <= 5:
                        print('  MISMATCH', dt.cstr(f), '|', dt.cstr(T), x, y, want_pass)
                st['passes'] += (x == 'pass')
                for g2 in variants:
                    if dt.canon_ps(g2) == dt.canon_ps(f):
                        continue
                    x2, y2, dec2, agree2 = dt.both(g2, T, TY)
                    st['pair_tests'] += 1
                    if not dec2:
                        st['pair_overflow'] += 1
                        continue
                    if not agree2:
                        st['engine_disagree'] += 1
                    if x == 'pass' or x2 == 'pass':
                        st['pair_informative'] += 1
                    if (x == 'pass') != (x2 == 'pass'):
                        st['pair_sep'] += 1
                        print('  SEPARATION', dt.cstr(f), '|', dt.cstr(g2), '|', dt.cstr(T))
        print(dt.tname(A), '->', dt.tname(B), st, flush=True)
    print('TOTAL', st)
    print('engines (VTa, VTb):', dt.JSTATS)


if __name__ == '__main__':
    main()
