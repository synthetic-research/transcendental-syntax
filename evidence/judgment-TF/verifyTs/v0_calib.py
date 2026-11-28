"""v0_calib: calibrate my executor vts.py on facts fixed by the definitions or by H/VH/TFa/TFb."""
import os
import random
import sys
import time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from vts import *  # noqa: F401,F403
import vts

t0 = time.time()
rng = random.Random(1)


def V(A, T, VB=8):
    return verdict(stars_of(A), T, TYof(A), VB)


p = p_family()
print('p =', astr(p), '| admissible', admissible(p), '| exhaustive', exhaustive(p))

# 1. eta_B vs id_B
y, z = var(ONE, 'y'), var(ONE, 'z')
etaB = arrow(B, B, [(inl(y), inl(y)), (inr(z), inr(z))])
idB = ident(B)
pin = all_points(B) + closed(B)
pout = all_points(B) + closed(B)
spl = exhaustive_splits(B)
tests = sequent_tests(B, B) + [random_test(rng, B, B, pin, pout, spl) for _ in range(300)]
r = battery(idB, etaB, tests)
print('(1) id_B vs eta_B:', {k: r[k] for k in ('n', 'sep', 'pass1', 'pass2', 'overflow')}, r['ex'])

# 2. probes
for c in closed(B):
    for d in closed(B):
        T = [[(-1, 'i', c)], [(+1, 'o', d)]]
        print('(2) id_B against probe (%s, %s): %s' % (tstr(c), tstr(d), V(idB, T)[0]))
# probe + blank against a partial arrow
part = arrow(B, B, [(a, a)])
T = [[(-1, 'i', b)], [(+1, 'o', a)], []]
print('(2b) partial [a|->a] against [-i(b)] + [+o(a)] + []:', V(part, T), '; eta_B:', V(etaB, T))

# 3. copycat
T = [[(-1, 'i', a), (-1, 'i', b)], [(+1, 'o', var(B, 'w'))]]
print('(3) copycat against id_B:', V(idB, T), '; against eta_B:', V(etaB, T))

# 4. a cyclic test: combined star creates a double link with a single-star member
T = [[(-1, 'i', var(B, 'u'), ), (+1, 'o', a)]]
print('(4) [-i(u), +o(a)] against id_B (solvable cycle):', V(idB, T, 6), V(idB, T, 8))

# 5. p: membership against S
ok, n, ov, first = member_S(p)
print('(5) p against S at {i:E, o:B}: %d / %d pass, overflow %d, first failure %s' % (ok, n, ov, first))
pp = arrow(E, B, [(inl(var(A_a, 'w')), a)])
ok, n, ov, first = member_S(pp)
print('    p without inr: %d / %d pass, overflow %d, first failure %s' % (ok, n, ov, first))
po = arrow(E, B, [(inl(var(A_a, 'w')), a), (var(E, 'x'), b)])
print('    overlapping guards admissible?', admissible(po))
ok, n, ov, first = member_S(po)
print('    overlapping guards: %d / %d pass' % (ok, n))

# 6. composition calibrations
inlE = inl_arrow(A_a, A_b)
c1, n1, na1, f1 = compose(p, inlE, count_all=True)
print('(6) p o inl =', astr(c1), '| correct %d of %d saturated, frozen %d' % (n1, na1, f1),
      '| ~ps const_a:', eq_ps(c1, arrow(A_a, B, [(var(A_a, 'x'), a)])))
inrE = inr_arrow(A_a, A_b)
c2, n2, na2, f2 = compose(p, inrE, count_all=True)
print('    p o inr =', astr(c2), '| correct %d of %d, ~ps const_b:' % (n2, na2),
      eq_ps(c2, arrow(A_b, B, [(var(A_b, 'x'), b)])))
idE = ident(E)
c3, n3, na3, _ = compose(p, idE, count_all=True)
print('    p o id_E ~ps p:', eq_ps(c3, p), '(%d of %d)' % (n3, na3))

# 7. (p par p) o delta_E, executed with two cut sites
x = var(E, 'x')
deltaE = [[(+1, 'i', x), (-1, 'o1', x), (-1, 'o2', x)]]
pstars = [[(+1, 'n1', g), (-1, 'q1', t)] for g, t in p[2]] + \
         [[(+1, 'n2', g), (-1, 'q2', t)] for g, t in p_family()[2]]
comp, nc, na, fr = wired_cut(deltaE, pstars, [('o1', 'n1', E), ('o2', 'n2', E)],
                             {'i': E, 'q1': B, 'q2': B}, count_all=True)
yb = var(B, 'y')
dB_p = [[(+1, 'i', g), (-1, 'q1', t), (-1, 'q2', t)] for g, t in p[2]]
print('(7) (p par p) o delta_E:', cstr(comp), '| %d saturated, %d correct, %d frozen' % (na, nc, fr),
      '| ~ps delta_B o p:', canon_ps(comp) == canon_ps(dB_p))

# 8. Lemma C against a non-determinate arrow (fresh output)
nd = arrow(B, B, [(var(B, 'x'), var(B, 'v'))])
print('(8) non-determinate [x |-> v] admissible?', admissible(nd))
for c in closed(B):
    print('    probe (%s, a): %s ; (%s, b): %s' % (tstr(c), V(nd, [[(-1, 'i', c)], [(+1, 'o', a)]])[0],
                                                 tstr(c), V(nd, [[(-1, 'i', c)], [(+1, 'o', b)]])[0]))
ok, n, ov, _ = member_S(nd)
print('    [x |-> v] against S: %d / %d' % (ok, n))
print('v0 done in %.1fs' % (time.time() - t0))
