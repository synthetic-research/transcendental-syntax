"""D1-e (evidence for the hand proposition): determinacy is not an orthogonality condition at
{i:A, o:B}. Every typed interface test passed by ALL admissible arrows (the ground functions,
which represent every class) is passed by every member, determinate or not; hence
Adm^perp-perp = |- A^perp, B. Random tests (plus deliberate double-link ones); for those passed
by every ground function, every member in a sample of non-determinate members is checked."""
import itertools
import os
import random
import sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import dt  # noqa: E402
import dt_tests as G  # noqa: E402
from dt import V, ray, ONE, TWO, THREE, Prod  # noqa: E402

NT = int(os.environ.get('DT_NT', '1500'))


def main():
    rng = random.Random(31337)
    for A, B in [(ONE, TWO), (TWO, TWO), (TWO, THREE), (THREE, TWO)]:
        TY = {'i': A, 'o': B}
        sites = {'i': (+1, A), 'o': (-1, B)}
        funs = [dt.cand(list(zip(dt.values(A), img))) for img in itertools.product(dt.values(B), repeat=len(dt.values(A)))]
        mems = []
        while len(mems) < 12:
            f = G.rand_cand(A, B, rng, partial=0.0, p_fresh=0.6)
            if not dt.determinate(f):
                mems.append(f)
        st = dict(tests=0, all_fun_pass=0, undecided=0, member_checks=0, member_fail=0, cyclic_kept=0)
        for n in range(NT):
            if n % 3 == 0:
                a = G.rand_term(A, rng, ('h',))
                g = G.rand_term(B, rng, ('h',))
                T = [[ray(-1, 'i', a), ray(+1, 'o', g)], []]
            else:
                T = G.rand_test(sites, rng)
            st['tests'] += 1
            vs = [dt.judge(h, T, TY) for h in funs]
            if None in vs:
                st['undecided'] += 1
                continue
            if any(v != 'pass' for v in vs):
                continue
            st['all_fun_pass'] += 1
            if dt.vta.skeleton_component_is_tree(dt.to_vta(funs[0]), dt.to_vta(T), dict(TY)) is False:
                st['cyclic_kept'] += 1
            for f in mems:
                v = dt.judge(f, T, TY)
                st['member_checks'] += 1
                if v is None:
                    st['undecided'] += 1
                elif v != 'pass':
                    st['member_fail'] += 1
                    print('  COUNTEREXAMPLE', dt.cstr(f), '|', dt.cstr(T))
        print('%s -> %s: %s' % (dt.tname(A), dt.tname(B), st), flush=True)
    print('engines (VTa, VTb):', dt.JSTATS)


if __name__ == '__main__':
    main()
