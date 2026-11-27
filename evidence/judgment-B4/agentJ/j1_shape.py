"""Agent J (B4): what the pole must do for (J-H2), (J-H5) and (J-H6), in diagram counts.

Thesis execution (rcexec), no designed pole.  Evidence only.
 (a) a star holding two input leaves (an AND-like table B par B -> B) against a par-point test
     [-p1(a), -p2(b)] + [+o(w)]: a solvable cycle appears (so a pole that rejects solvable cycles,
     as R00's does, excludes it: Lemma S_c);
 (b) id_E against split_E: generic test [-i(u)] + [+o(w)] and ground tests [-i(c)] + [+o(d)]:
     counts of correct saturated diagrams, separating active from inactive alternatives.
"""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import rclib as L  # noqa: E402
import rcexec as X  # noqa: E402


def active(st_nodes, X_, desig_sites, diag):
    """An occurrence is an inactive alternative if its ray at a designated site is unlinked."""
    nodes, edges = diag
    used = {(u, p) for (u, p, v, q) in edges} | {(v, q) for (u, p, v, q) in edges}
    for u, i in enumerate(nodes):
        if i not in st_nodes:
            continue
        for p, r in enumerate(X_[i]):
            if r[0] == 's' and r[2] in desig_sites and (u, p) not in used:
                return False
    return True


def part_a():
    a, b = L.C('B', 'a'), L.C('B', 'b')
    table = {('a', 'a'): 'a', ('a', 'b'): 'b', ('b', 'a'): 'b', ('b', 'b'): 'b'}
    AND = [[('s', 1, 'p1', L.C('B', x)), ('s', 1, 'p2', L.C('B', y)), ('s', -1, 'o', L.C('B', z))]
           for (x, y), z in table.items()]
    T = [[('s', -1, 'p1', a), ('s', -1, 'p2', b)], [('s', 1, 'o', L.V('w'))]]
    out, stats = X.execute(T + AND, max_nodes=12)
    print('(a) two-input stars (an AND table) against [-p1(a), -p2(b)] + [+o(w)]:', stats)


def part_b():
    idE = [[('s', 1, 'i', L.V('x')), ('s', -1, 'o', L.V('x'))]]
    splitE = [[('s', 1, 'i', L.C('E', c)), ('s', -1, 'o', L.C('E', c))] for c in L.FIN['E']]
    for name, arr in [('id_E', idE), ('split_E', splitE)]:
        rows = []
        tests = [('generic', L.V('u'), L.V('w'))] + [('%s/%s' % (c, d), L.C('E', c), L.C('E', d))
                                                      for c in ('x', 'y') for d in ('x', 'y')]
        for tname, tin, tout in tests:
            T = [[('s', -1, 'i', tin)], [('s', 1, 'o', tout)]]
            Xc = T + arr
            diags, flags = X.saturated_tree_diagrams(Xc)
            cor = [d for d in diags if X.actualise(Xc, *d) is not None]
            act = [d for d in cor if active(set(range(len(T), len(Xc))), Xc, {'i'}, d)]
            rows.append('%s: %d correct (%d active)' % (tname, len(cor), len(act)))
        print('(b) %s: %s' % (name, '; '.join(rows)))


def pruned_classes(T, arr, desig):
    """A candidate pole reading (not H's): (1) remove the alternatives whose designated ray has no
    partner in the dependency graph of the union; (2) execute; (3) count the correct saturated
    diagrams, identifying two that differ only in the choice of alternative at a designated leaf."""
    Xc = T + arr
    nb = X.dep_graph(Xc)
    keep = list(range(len(T)))
    for i in range(len(T), len(Xc)):
        des = [p for p, r in enumerate(Xc[i]) if r[0] == 's' and r[2] in desig]
        if all(nb[(i, p)] for p in des):
            keep.append(i)
    Y = [Xc[i] for i in keep]
    alt_label = {}
    for n, i in enumerate(keep):
        if i >= len(T):
            alt_label[n] = 'alt'
    diags, flags = X.saturated_tree_diagrams(Y)
    cor = [d for d in diags if X.actualise(Y, *d) is not None]
    shapes = set()
    for nodes, edges in cor:
        relab = [alt_label.get(i, i) for i in nodes]
        shapes.add(X.canon(relab, edges))
    return len(cor), len(shapes)


def part_c():
    idE = [[('s', 1, 'i', L.V('x')), ('s', -1, 'o', L.V('x'))]]
    splitE = [[('s', 1, 'i', L.C('E', c)), ('s', -1, 'o', L.C('E', c))] for c in L.FIN['E']]
    tests = [('generic', L.V('u'), L.V('w'))] + [('%s/%s' % (c, d), L.C('E', c), L.C('E', d))
                                                  for c in ('x', 'y') for d in ('x', 'y')]
    agree = True
    rows = []
    for tname, tin, tout in tests:
        T = [[('s', -1, 'i', tin)], [('s', 1, 'o', tout)]]
        v = []
        for arr in (idE, splitE):
            ncor, ncls = pruned_classes(T, arr, {'i'})
            v.append(ncls == 1)
            rows.append('%s %s: %d diagrams, %d classes' % ('id' if arr is idE else 'split', tname, ncor, ncls))
        agree = agree and v[0] == v[1]
    print('(c) candidate pole (prune inactive alternatives, identify alternative choices): ' + '; '.join(rows))
    print('    pass/fail verdicts of id_E and split_E agree on all these tests: %s' % agree)


def main():
    part_a()
    part_b()
    part_c()


if __name__ == '__main__':
    main()
