"""Blind reproduction of the computations reported in H7-R15 (issue #58, comment 7339539732),
end of section R15f: "Python checked Hall criterion versus brute-force distinct choices for all
ordered domain families length 1..4 on 3 values (4680 cases), two/three Boolean uses, joint
correlation fixture and assignment-vs-footprint count."

My reading of the note's definitions.

* R15f: address variables z_1..z_k at one role, allowed sets D_i inside a 3-element value set
  (any subset, the empty one included).  A resource solution = a choice z_i in D_i with the z_i
  pairwise distinct.  Hall's criterion: |union of D_i over J| >= |J| for every set J of indices.
  One case = one ordered family (D_1, ..., D_k), k = 1..4.
* "Two/three Boolean uses" (R15c): k independent Boolean requests at one role; solutions are the
  injective assignments.
* "Joint correlation fixture" (R15e): the residual has output a with footprint {r_a} or output b
  with footprint {r_b}.  A continuation that demands output a and consumes r_a is admitted iff
  some row (a, U) has U disjoint from {r_a}.  Compared: the joint relation against the product
  of its two marginals.
* "Assignment-vs-footprint count" (R15d): two Boolean requests q != w with unit output: the
  number of assignments against the number of distinct (boundary, footprint) records.
* The anti-diagonal of R15c: output (q, w), requests (r, q), (r, w).

Extra, not claimed as run: the relabelling map h_! of R15e is multiplicative; and R15f's
reduction (an allocation with edge roles exists iff the graph is 3-colourable) on all graphs
with at most four vertices.

Nothing below reads the note's numbers; they appear only in the final comparison.
Usage: python3 -I scripts/H7-R15.py
"""
import itertools
import platform


def subsets(xs):
    xs = list(xs)
    return [frozenset(x for x, b in zip(xs, bits) if b) for bits in itertools.product((0, 1), repeat=len(xs))]


def main():
    out = [f"Python {platform.python_version()}", "", "## Hall's criterion against brute force"]
    doms = subsets(range(3))
    cases = bad = feasible = 0
    by_len = []
    for k in range(1, 5):
        c = 0
        for fam in itertools.product(doms, repeat=k):
            c += 1
            brute = any(len(set(ch)) == k for ch in itertools.product(*fam))
            hall = all(len(frozenset().union(*[fam[i] for i in J])) >= len(J)
                       for r in range(1, k + 1) for J in itertools.combinations(range(k), r))
            feasible += brute
            if brute != hall:
                bad += 1
        by_len.append(c)
        cases += c
    out.append(f"domains {len(doms)}; ordered families by length {by_len}; total {cases}; feasible {feasible}; disagreements {bad}")

    out.append("")
    out.append("## Boolean uses, correlation, counts")
    bools = ('a', 'b')
    two = [(q, w) for q in bools for w in bools if q != w]
    three = [t for t in itertools.product(bools, repeat=3) if len(set(t)) == 3]
    out.append(f"two Boolean requests at one role: {len(two)} allocations {two}; three: {len(three)}")
    anti = {((q, w), frozenset([('r', q), ('r', w)])) for (q, w) in two}
    out.append(f"anti-diagonal branch: outputs {sorted(o for o, _ in anti)}; footprints {len({U for _, U in anti})} distinct")
    joint = {('a', frozenset(['r_a'])), ('b', frozenset(['r_b']))}
    marg = {(y, U) for (y, _) in joint for (_, U) in joint}
    cont = ('a', frozenset(['r_a']))
    admits = lambda rel: any(y == cont[0] and not (U & cont[1]) for (y, U) in rel)
    spurious = sorted((y, sorted(U)) for (y, U) in marg - joint)
    out.append(f"joint relation rows {len(joint)}; product of marginals rows {len(marg)}; spurious rows {spurious}; "
               f"continuation (demand a, consume r_a) admitted by the joint relation: {admits(joint)}; by the marginals: {admits(marg)}")
    records = {('*', frozenset([('r', q), ('r', w)])) for (q, w) in two}
    out.append(f"unit output with q != w: assignments {len(two)}; distinct (boundary, footprint) records {len(records)}")

    out.append("")
    out.append("## Extra: h_! is multiplicative; the 3-colouring reduction")
    K = ['k1', 'k2', 'k3']
    mult_ok = True
    nmaps = 0
    for L in (['l1', 'l2'], ['l1', 'l2', 'l3']):
        for img in itertools.product(L, repeat=len(K)):
            nmaps += 1
            h = dict(zip(K, img))

            def push(U):
                im = frozenset(h[k] for k in U)
                return im if len(im) == len(U) else None       # None = 0

            def mul(U, V):
                if U is None or V is None or (U & V):
                    return None
                return U | V
            for U in subsets(K):
                for V in subsets(K):
                    lhs = push(mul(U, V)) if mul(U, V) is not None else None
                    rhs = mul(push(U), push(V))
                    if lhs != rhs:
                        mult_ok = False
    out.append(f"relabelling maps tested {nmaps}; h_!(e_U e_V) = h_!(e_U) h_!(e_V) for all U, V: {mult_ok}")
    red_ok = True
    ngraphs = 0
    for n in range(1, 5):
        all_edges = list(itertools.combinations(range(n), 2))
        for bits in itertools.product((0, 1), repeat=len(all_edges)):
            edges = [e for e, b in zip(all_edges, bits) if b]
            ngraphs += 1
            colourable = any(all(col[u] != col[v] for u, v in edges) for col in itertools.product(range(3), repeat=n))
            # requests: (role e, z_v) for each incident edge; all request keys pairwise distinct
            alloc = False
            for z in itertools.product(range(3), repeat=n):
                reqs = [(e, z[v]) for e in edges for v in e]
                if len(set(reqs)) == len(reqs):
                    alloc = True
                    break
            if alloc != colourable:
                red_ok = False
    out.append(f"labelled graphs on 1..4 vertices {ngraphs}; allocation exists iff 3-colourable: {red_ok}")

    out.append("")
    out.append("## Comparison with H7-R15 as posted")
    rep = [
        ("ordered domain families of length 1..4 on 3 values", 4680, cases),
        ("Hall criterion agrees with brute force", 0, bad),
        ("two Boolean uses feasible, three not", [True, False], [len(two) > 0, len(three) > 0]),
        ("joint correlation: marginals admit a spurious pair, joint relation does not", [True, False], [admits(marg), admits(joint)]),
        ("assignments vs admitted branch records", [2, 1], [len(two), len(records)]),
        ("anti-diagonal outputs (R15c)", [('a', 'b'), ('b', 'a')], sorted(o for o, _ in anti)),
    ]
    for label, reported, got in rep:
        out.append(f"{'OK      ' if reported == got else 'DIFFERS '} {label}: reported {reported}; computed {got}")
    print("\n".join(out))


if __name__ == "__main__":
    main()
