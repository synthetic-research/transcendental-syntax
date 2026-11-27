"""Agent K, task K3: admissible arrows between negative par-products, by enumeration (evidence only).

Arrows N -> N' with N = Y_{i_1} par ... par Y_{i_n}, N' = Y_{i'_1} par ... par Y_{i'_m}, Y_i = X_i^perp,
are the admissible members of |- X_{i_1} (x) ... (x) X_{i_n}, X_{i'_1}^perp, ..., X_{i'_m}^perp.
Input leaves p1..pn (positive), output leaves q1..qm (negative).

Candidates: every set partition of the n + m leaves into stars, one ray per leaf with the member
sign (so admissible), payloads from a pool, optionally one plain ray. Membership is tested against
a finite family of tests of the placement (necessary condition only). On the survivors we check:
 (S)  every star holds exactly one input leaf                         [Lemma S]
 (D)  delta-preservation  <=> no plain ray and vars(t_k) in vars(s_phi(k))   [Prop K3(i)]
 (E)  eps-preservation    <=> no plain ray and every input payload a variable  [Prop K3(ii)]
 (M)  output terms of comonoid morphisms lie in M(i, i') = {x | i = i'} u {(indexTerm i').b(x)}
Indices: X_0 has index term r, X_1 has index term l.r.
"""
import itertools
import os
import sys
import time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import kexec as K

V = lambda n: ('v', n)
r_ = ('f', 'r', ())
l_ = ('f', 'l', ())
dot = lambda a, b: ('f', '.', (a, b))
IDX = {0: r_, 1: dot(l_, r_)}


def iY(i, v):
    return dot(IDX[i], V(v))


def set_partitions(items):
    if not items:
        yield []
        return
    first, rest = items[0], items[1:]
    for p in set_partitions(rest):
        for k in range(len(p)):
            yield p[:k] + [[first] + p[k]] + p[k + 1:]
        yield [[first]] + p


def orth(T, N):
    v, out = K.execute(T + N)
    return v == 'ok' and len(out) == 1


# ---- tests of the placement ----
def tests_input(ins, idx):
    """Tests of X_{i_1} (x) ... (x) X_{i_n} at its leaves = members of |- Y_{i_1}, ..., Y_{i_n}:
    for n = 1 also the empty test; one star [-p_j(u_j)] with u_j ~ i_j.Y, independent or sharing
    variables, plus a variant with an extra positive ray that unifies with no u_j."""
    n = len(ins)
    pools = [[dot(IDX[idx[j]], l_), dot(IDX[idx[j]], dot(r_, l_)), iY(idx[j], 'U'), V('U%d' % j),
              dot(V('A%d' % j), V('B%d' % j))] for j in range(n)]
    out = [[]] if n == 1 else []
    for us in itertools.product(*pools):
        out.append([[('s', -1, ins[j], us[j]) for j in range(n)]])
    # shared variable across positions
    out.append([[('s', -1, ins[j], iY(idx[j], 'Z')) for j in range(n)]])
    if len(set(idx)) == 1 and n > 1:
        out.append([[('s', -1, ins[j], V('Z')) for j in range(n)]])
    out.append([[('s', -1, ins[j], dot(IDX[idx[j]], l_)) for j in range(n)] + [('s', 1, ins[0], l_)]])
    # validation: each test is orthogonal to every union of members [+p_j(s_j)], s_j in Gen(i_j.Y)
    gens = lambda i: [V('S'), dot(V('S'), V('T')), iY(i, 'S')]
    for T in out:
        for ss in itertools.product(*[gens(idx[j]) for j in range(n)]):
            Mm = [[('s', 1, ins[j], ss[j])] for j in range(n)]
            assert orth(T, Mm), ('invalid input test', T, Mm)
    return out


def tests_output(q, i):
    """Tests of Y_i at an output leaf = members of X_i: [+q(s)], s in Gen(i.Y), + pads."""
    gens = [V('S'), dot(V('S'), V('T')), iY(i, 'S')]
    if i == 1:
        gens.append(dot(dot(V('S1'), V('S2')), V('T')))
    out = []
    for s in gens:
        out.append([[('s', 1, q, s)]])
    out.append([[('s', 1, q, V('S')), ('p', V('S'))]])
    return out


def family(ins, outs, idx_in, idx_out):
    fams = [tests_input(ins, idx_in)] + [tests_output(q, i) for q, i in zip(outs, idx_out)]
    return [sum((list(c) for c in choice), []) for choice in itertools.product(*fams)]


def is_member(N, fam):
    for T in fam:
        if not orth(T, N):
            return False
    return True


def term_vars(t, acc=None):
    acc = set() if acc is None else acc
    if t[0] == 'v':
        acc.add(t[1])
    else:
        for a in t[2]:
            term_vars(a, acc)
    return acc


def in_M(t, i, ip):
    """t in M(i, i') = {x | i = i'} u {(indexTerm i').b(x)}, for a term t whose variables are
    those of a variable input x."""
    if t[0] == 'v':
        return i == ip
    return t[1] == '.' and t[2][0] == IDX[ip]


def run(n, m, idx_in, idx_out, in_pool, out_pool, with_pads):
    ins = ['p%d' % j for j in range(n)]
    outs = ['q%d' % k for k in range(m)]
    fam = family(ins, outs, idx_in, idx_out)
    leaves = ins + outs
    stats = dict(cands=0, members=0, shape_bad=0, D_bad=0, E_bad=0, M_bad=0, comon=0,
                 two_inputs_member=0)
    eps_in = [[('s', 1, p, V('u'))] for p in ins]
    for part in set_partitions(leaves):
        for pay_in in itertools.product(in_pool, repeat=n):
            for pay_out in itertools.product(out_pool, repeat=m):
                pad_opts = [None] + ([0] if with_pads else [])
                for pad in pad_opts:
                    stars = []
                    for b in part:
                        st = []
                        for leaf in b:
                            if leaf in ins:
                                j = ins.index(leaf)
                                st.append(('s', 1, leaf, pay_in[j]))
                            else:
                                k = outs.index(leaf)
                                st.append(('s', -1, leaf, pay_out[k]))
                        stars.append(st)
                    if pad is not None:
                        stars[0] = stars[0] + [('p', V('x'))]
                    stats['cands'] += 1
                    if not is_member(stars, fam):
                        continue
                    stats['members'] += 1
                    # (S) shape
                    nin = [sum(1 for r in st if r[0] == 's' and r[2] in ins) for st in stars]
                    if any(c != 1 for c in nin):
                        stats['shape_bad'] += 1
                        if any(c >= 2 for c in nin):
                            stats['two_inputs_member'] += 1
                        print('  SHAPE VIOLATION:', K.show(stars))
                        continue
                    # predicted properties
                    star_of = {}
                    for si, st in enumerate(stars):
                        for r in st:
                            if r[0] == 's':
                                star_of[r[2]] = si
                    has_pad = any(r[0] == 'p' for st in stars for r in st)
                    fresh = False
                    for k, q in enumerate(outs):
                        st = stars[star_of[q]]
                        s_in = [r[3] for r in st if r[0] == 's' and r[2] in ins][0]
                        if not term_vars(pay_out[k]) <= term_vars(s_in):
                            fresh = True
                    pred_D = (not has_pad) and not fresh
                    pred_E = (not has_pad) and all(pay_in[j][0] == 'v' for j in range(n))
                    # actual delta-preservation:
                    # delta_{N'} o h  vs  (h par h) o delta_N
                    dN = [[('s', 1, p, V('y')), ('s', -1, 'c_' + p, V('y')), ('s', -1, 'd_' + p, V('y'))]
                          for p in ins]
                    dNp = [[('s', 1, 'w_' + q, V('y')), ('s', -1, 'a_' + q, V('y')), ('s', -1, 'b_' + q, V('y'))]
                           for q in outs]
                    lhs = K.wcut(stars, dNp, [(q, 'w_' + q, -1) for q in outs])
                    h1 = [[(r[0], r[1], ('c_' + r[2]) if r[2] in ins else ('a_' + r[2]), r[3])
                           if r[0] == 's' else r for r in st] for st in stars]
                    h2 = [[(r[0], r[1], ('d_' + r[2]) if r[2] in ins else ('b_' + r[2]), r[3])
                           if r[0] == 's' else r for r in st] for st in stars]
                    # rename h1's input sites to the dual sites cut against delta's outputs
                    h1c = [[(r[0], r[1], ('C_' + r[2][2:]) if r[0] == 's' and r[2].startswith('c_') else r[2], r[3])
                            if r[0] == 's' else r for r in st] for st in h1]
                    h2c = [[(r[0], r[1], ('D_' + r[2][2:]) if r[0] == 's' and r[2].startswith('d_') else r[2], r[3])
                            if r[0] == 's' else r for r in st] for st in h2]
                    s1 = K.wcut(dN, h1c, [('c_' + p, 'C_' + p, -1) for p in ins])
                    rhs = K.wcut(s1, h2c, [('d_' + p, 'D_' + p, -1) for p in ins])
                    act_D = K.canon_ps(lhs) == K.canon_ps(rhs)
                    # actual eps-preservation: eps_{N'} o h = eps_N
                    eo = [[('s', 1, 'e_' + q, V('u'))] for q in outs]
                    lhsE = K.wcut(stars, eo, [(q, 'e_' + q, -1) for q in outs])
                    act_E = K.canon_ps(lhsE) == K.canon_ps(eps_in)
                    if act_D != pred_D:
                        stats['D_bad'] += 1
                        print('  D MISMATCH:', K.show(stars), act_D, pred_D)
                    if act_E != pred_E:
                        stats['E_bad'] += 1
                        print('  E MISMATCH:', K.show(stars), act_E, pred_E)
                    if act_D and act_E:
                        stats['comon'] += 1
                        for k, q in enumerate(outs):
                            j = [jj for jj, p in enumerate(ins) if star_of[p] == star_of[q]][0]
                            if not in_M(pay_out[k], idx_in[j], idx_out[k]):
                                stats['M_bad'] += 1
                                print('  M VIOLATION:', K.show(stars))
    return stats


def main():
    t0 = time.time()
    in_pool = [V('x'), dot(V('x'), V('y')), iY(0, 'x'), r_, dot(r_, l_)]
    out_pool = [V('x'), iY(0, 'x'), dot(r_, dot(V('x'), V('x'))), dot(r_, l_), dot(V('x'), V('x')),
                l_, V('z'), iY(0, 'z'), dot(V('z'), V('x')), dot(r_, dot(V('x'), V('z')))]
    for (n, m) in [(1, 1), (1, 2), (2, 1)]:
        st = run(n, m, [0] * n, [0] * m, in_pool, out_pool, with_pads=True)
        print('n=%d m=%d (one atom X_0):' % (n, m), st, '%.0fs' % (time.time() - t0))
        sys.stdout.flush()
    # two sorts: X_0 and X_1 (index term l.r)
    in_pool2 = [V('x'), iY(0, 'x'), dot(V('x'), V('y'))]
    out_pool2 = [V('x'), iY(1, 'x'), iY(0, 'x'), dot(IDX[1], dot(V('x'), V('x'))), V('z'),
                 dot(IDX[1], l_), dot(dot(V('z'), r_), V('x'))]
    for (n, m, ii, io) in [(1, 1, [0], [1]), (1, 1, [1], [0]), (2, 1, [0, 1], [1]), (1, 2, [0], [0, 1])]:
        in_p = in_pool2 if ii[0] == 0 else [V('x'), iY(1, 'x'), dot(V('x'), V('y'))]
        st = run(n, m, ii, io, in_p, out_pool2, with_pads=False)
        print('n=%d m=%d sorts %s -> %s:' % (n, m, ii, io), st, '%.0fs' % (time.time() - t0))
        sys.stdout.flush()
    # n = m = 2, one atom, smaller pools
    in_pool3 = [V('x'), iY(0, 'x'), dot(r_, l_)]
    out_pool3 = [V('x'), iY(0, 'x'), dot(r_, l_), V('z'), l_]
    st = run(2, 2, [0, 0], [0, 0], in_pool3, out_pool3, with_pads=False)
    print('n=2 m=2 (one atom X_0):', st, '%.0fs' % (time.time() - t0))


if __name__ == '__main__':
    main()
