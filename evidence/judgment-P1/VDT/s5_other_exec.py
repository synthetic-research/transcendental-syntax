"""VDT: my test families through two more executors, from unmodified copies in dtcopy/ex:
TFa's tfsorts.py (over VH's vh.py) and TFb's gvh.py. Families: the internal-site replicating tests of
d1e_biorth (B) against ground functions and non-function members, and the R_c copy-law witnesses
[-i(c)] (+) [+o0(d1)] (+) [+o1(d2)] against delta o f and (f par f) o delta. Their verdict is
(not overflow) and one class; overflow is read from their info and counted apart."""
import itertools
import os
import random
import sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(HERE, 'dtcopy', 'ex'))
import vx  # noqa: E402
import nf  # noqa: E402
import d1e_biorth as BI  # noqa: E402
import tfsorts  # noqa: E402  (TFa, copy)
import gvh  # noqa: E402  (TFb, copy)
from vx import V, ray, ONE, TWO, THREE, Prod, pair  # noqa: E402


def s_tf(s):
    if s == 'R':
        return None
    if s == '1':
        return '1'
    return '(%s%s%s)' % (s_tf(s[1]), '+' if s[0] == '+' else '*', s_tf(s[2]))


def s_g(s):
    if s == 'R':
        return None
    if s == '1':
        return ('1',)
    return (s[0], s_g(s[1]), s_g(s[2]))


def t_conv(t, sf):
    if t[0] == 'V':
        return ('v', t[1], sf(t[2]))
    if t[1] == 'unit':
        return ('f', '*', ())
    return ('f', t[1], tuple(t_conv(x, sf) for x in t[2]))


def c_conv(X, sf):
    return [[('ray', r[1], r[2], t_conv(r[3], sf)) if r[0] == 'S' else ('pad', t_conv(r[1], sf)) for r in st] for st in X]


def other(mod, sf, M, T, TY):
    try:
        res, info = mod.verdict(c_conv(M, sf), c_conv(T, sf), {k: sf(v) for k, v in TY.items()}, VB=10, detail=True)
    except IndexError:
        # VH's skel crashes on a pad inside a split alternative (TFa patched it, TFb did not):
        # rerun on the constellations with their pads erased, and mark the verdict
        res, info = mod.verdict(c_conv(vx.strip_pads(M), sf), c_conv(vx.strip_pads(T), sf),
                                {k: sf(v) for k, v in TY.items()}, VB=10, detail=True)
        CRASH[0] += 1
    if info.get('overflow'):
        return 'overflow'
    return 'pass' if res else 'fail'


CRASH = [0]


ST = {}


def cmp3(M, T, TY, tag):
    mine = vx.verdict(M, T, TY, VB=10)
    a = other(tfsorts, s_tf, M, T, TY)
    b = other(gvh, s_g, M, T, TY)
    st = ST.setdefault(tag, dict(n=0, tfa_ovf=0, tfb_ovf=0, mine_ovf=0, tfa_dis=0, tfb_dis=0))
    st['n'] += 1
    st['mine_ovf'] += (mine == 'overflow')
    st['tfa_ovf'] += (a == 'overflow')
    st['tfb_ovf'] += (b == 'overflow')
    if 'overflow' not in (mine, a) and mine != a:
        st['tfa_dis'] += 1
        print('  TFa DISAGREES', tag, mine, a, vx.cstr(M), '|', vx.cstr(T))
    if 'overflow' not in (mine, b) and mine != b:
        st['tfb_dis'] += 1
        print('  TFb DISAGREES', tag, mine, b, vx.cstr(M), '|', vx.cstr(T))


def main():
    rng = random.Random(4711)
    for A, B in [(ONE, TWO), (TWO, TWO), (TWO, THREE)]:
        TY = {'i': A, 'o': B, 'q': TWO, 'qq': TWO}
        funs = BI.ground_functions(A, B)
        mems = BI.nondet_members(A, B, rng, 5)
        for c in vx.values(A):
            for d1, d2 in itertools.combinations(vx.values(B), 2):
                T = BI.rep_test(c, d1, d2, B)
                for g in funs + mems:
                    cmp3(g, T, TY, 'internal-site replicating tests')
        # copy-law witnesses on the R_c side
        TYc = {'i': A, 'o0': B, 'o1': B}
        for _ in range(15):
            f = nf.rcand(A, [B], rng, partial=0.2, p_fresh=0.6)
            L, R = vx.copy_par(f, A, B)
            for c in vx.values(A):
                for d1 in vx.values(B):
                    for d2 in vx.values(B):
                        T = [[ray(-1, 'i', c)], [ray(+1, 'o0', d1)], [ray(+1, 'o1', d2)]]
                        cmp3(L['stars'], T, TYc, 'copy-law tree tests')
                        cmp3(R['stars'], T, TYc, 'copy-law tree tests')
    print("gvh crashes on a pad inside a split alternative, rerun with pads erased:", CRASH[0])
    for k, v in ST.items():
        print('%s: %s' % (k, v))


if __name__ == '__main__':
    main()
