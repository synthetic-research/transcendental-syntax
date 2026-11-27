"""Agent J (B4): execution of finite constellations by enumeration of saturated diagrams.

Evidence only.  Written from Eng's thesis v2, Ch. 7: diagrams are finite connected multigraph
homomorphisms into the dependency graph, each ray occurrence used by at most one edge (§49.16,
the injections delta_v); a diagram is saturated when it is maximal for the extension preorder
(§49.23), i.e. when no free ray occurrence has a neighbour in the dependency graph; it is correct
when its unification problem is solvable (§49.34); the normal form collects the actualisations of
the correct saturated diagrams (§49.42).  ES2022 Defs 2.16, 2.19, 2.23 and 2.27 agree, without the
explicit injections.

Only tree-shaped diagrams are enumerated.  Whenever a cyclic diagram could be formed (a free ray
occurrence dual to another free occurrence already in the diagram, or to a ray of its own
occurrence), the flag 'cyclic' is raised; whenever growth reaches max_nodes, 'unbounded' is
raised.  Every computation reported in the report checks that neither flag is raised, unless the
point is to exhibit a cycle.

No H3 is assumed: a ray may have any number of potential partners.  So this executes R_c^0's
relaxed unions as the thesis does, with no designed pole.
"""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from rclib import V, rename, unify, resolve, unifiable  # noqa: E402


def dual(r1, r2):
    return (r1[0] == 's' and r2[0] == 's' and r1[1] == -r2[1] and r1[2] == r2[2]
            and unifiable(r1[3], r2[3]))


def dep_graph(X):
    refs = [(i, p) for i, st in enumerate(X) for p in range(len(st))]
    nb = {r: [] for r in refs}
    for a in range(len(refs)):
        for b in range(a + 1, len(refs)):
            (i, p), (j, q) = refs[a], refs[b]
            if dual(X[i][p], X[j][q]):
                nb[(i, p)].append((j, q))
                nb[(j, q)].append((i, p))
    return nb


def canon(nodes, edges):
    adj = {u: [] for u in range(len(nodes))}
    for (u, p, v, q) in edges:
        adj[u].append((p, v, q))
        adj[v].append((q, u, p))

    def rooted(u, parent, inray):
        ch = sorted(((p, q, rooted(v, u, q)) for (p, v, q) in adj[u] if v != parent), key=repr)
        return (nodes[u], inray, tuple(ch))
    return min((rooted(r, None, None) for r in range(len(nodes))), key=repr)


def saturated_tree_diagrams(X, max_nodes=40):
    nb = dep_graph(X)
    results = {}
    flags = {'cyclic': False, 'unbounded': False}
    for root in range(len(X)):
        stack = [([root], [], frozenset())]
        while stack:
            nodes, edges, used = stack.pop()
            pend = None
            for u, i in enumerate(nodes):
                for p in range(len(X[i])):
                    if (u, p) not in used and nb[(i, p)]:
                        pend = (u, p)
                        break
                if pend:
                    break
            if pend is None:
                results.setdefault(canon(nodes, edges), (nodes, edges))
                continue
            u, p = pend
            i = nodes[u]
            for (j, q) in nb[(i, p)]:
                for w, jw in enumerate(nodes):
                    if jw == j and (w, q) not in used and not (w == u and q == p):
                        flags['cyclic'] = True
            if len(nodes) >= max_nodes:
                flags['unbounded'] = True
                continue
            for (j, q) in nb[(i, p)]:
                v = len(nodes)
                stack.append((nodes + [j], edges + [(u, p, v, q)], used | {(u, p), (v, q)}))
    return list(results.values()), flags


def actualise(X, nodes, edges):
    eqs = [(rename(X[nodes[u]][p][3], u), rename(X[nodes[v]][q][3], v)) for (u, p, v, q) in edges]
    s = unify(eqs)
    if s is None:
        return None
    used = {(u, p) for (u, p, v, q) in edges} | {(v, q) for (u, p, v, q) in edges}
    star = []
    for u, i in enumerate(nodes):
        for p, r in enumerate(X[i]):
            if (u, p) in used:
                continue
            if r[0] == 'p':
                star.append(('p', resolve(rename(r[1], u), s)))
            else:
                star.append(('s', r[1], r[2], resolve(rename(r[3], u), s)))
    return star


def execute(X, max_nodes=40):
    """Returns (normal form, stats): the actualisations of the correct saturated tree diagrams."""
    diags, flags = saturated_tree_diagrams(X, max_nodes)
    out = []
    ncorrect = 0
    for nodes, edges in diags:
        st = actualise(X, nodes, edges)
        if st is None:
            continue
        ncorrect += 1
        out.append(st)
    stats = dict(saturated=len(diags), correct=ncorrect, **flags)
    return out, stats


def wired_cut(f, g, pairs, max_nodes=40):
    """The executed wired cut: f + polarised wiring + g, executed; rays left at cut sites are
    frozen into plain rays (counted in stats['frozen']).  pairs = [(site of f, site of g, member
    sign of f at it)], wiring star [-s a(z), +s b(z)] per pair (agent K's convention)."""
    W = [[('s', -s, a, V('z')), ('s', s, b, V('z'))] for a, b, s in pairs]
    cut = {a for a, _, _ in pairs} | {b for _, b, _ in pairs}
    out, stats = execute(list(f) + W + list(g), max_nodes)
    frozen = 0
    res = []
    for st in out:
        st2 = []
        for r in st:
            if r[0] == 's' and r[2] in cut:
                st2.append(('p', r[3]))
                frozen += 1
            else:
                st2.append(r)
        res.append(st2)
    stats['frozen'] = frozen
    return res, stats
