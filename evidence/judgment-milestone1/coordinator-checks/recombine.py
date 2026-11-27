"""Duplication then recombination of a term across two stars, in agent M's R00 evaluator.
S = [-q(y), +p1(y), +p2(y)] shares y between two outputs; F = [-p1(u), -p2(v), +r(g(u,v))] recombines them.
Static fusion along both links would give [-q(y), +r(g(y,y))]. Execution in R00: the two links form a
cycle; a solvable cycle has n-fold covers for every n (Lemma D), so infinitely many classes."""
import os
import sys
M = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'foundational', 'agentM')
sys.path.insert(0, M)
from stellar import evaluate
y, u, v = ('v', 'y'), ('v', 'u'), ('v', 'v')
S = [('s', -1, 'q', y), ('s', 1, 'p1', y), ('s', 1, 'p2', y)]
F = [('s', -1, 'p1', u), ('s', -1, 'p2', v), ('s', 1, 'r', ('f', 'g', (u, v)))]
pt = [('s', 1, 'q', ('f', 'a', ()))]          # a ground term point at q
sink = [('s', -1, 'r', ('v', 'w'))]             # a consumer at r
L = {'q', 'p1', 'p2', 'r'}
for name, X in [('S+F', [S, F]), ('point+S+F+sink', [pt, S, F, sink]),
                ('split S (no sharing): wires', [[('s', -1, 'q', y), ('s', 1, 'p1', y)], [('s', -1, 'q2', y), ('s', 1, 'p2', y)], F])]:
    V = evaluate(X, L | {'q2'})
    print(name, '| at most one partner:', V.amop, '| finitely many classes:', V.finite, '| classes:', V.classes, V.comp_info)
