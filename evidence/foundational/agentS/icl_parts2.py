"""I_cl partition level, more cases (agent S, task 3). Evidence only. Uses icl_parts.py."""
import sys, itertools
sys.path.insert(0, '.')
import icl_parts as ip

def compare(f, name):
    L = [p for p, i, s in ip.leaves(f)]
    U = [ip.norm(P) for P in ip.set_partitions(L)]
    S = {ip.norm(P) for P, r in ip.switchings(f)}
    Sd = {ip.norm(P) for P, r in ip.switchings(ip.dual(f))}
    Spp = ip.perp(ip.perp(S, L, U), L, U)
    Sdp = ip.perp(Sd, L, U)
    G = ip.GP(f)
    print(f"{name}: |Sw|={len(S)} |Sw^pp|={len(Spp)} |Sw(dual)^p|={len(Sdp)} "
          f"Sw(dual)^p==Sw^pp:{Sdp == Spp} GP==Sw^pp:{G == Spp}")

def seq_check(G2, name):
    # sequent |- C1, C2: test partitions Q1 u Q2 with Qj in GP(Cj) (relocated to formula index)
    def relabel(Q, k):
        return frozenset(frozenset((k,) + (p,) for p in b) for b in Q)
    GPs = [ {relabel(Q, k) for Q in ip.GP(f)} for k, f in enumerate(G2)]
    Ls = [[(k, p) for p, i, s in ip.leaves(f)] for k, f in enumerate(G2)]
    L = [x for l in Ls for x in l]
    tests = {frozenset(Q1 | Q2) for Q1 in GPs[0] for Q2 in GPs[1]}
    # switchings of the sequent: unions of per-formula switchings
    sws = [{relabel(ip.norm(P), k) for P, r in ip.switchings(f)} for k, f in enumerate(G2)]
    SW = {frozenset(a | b) for a in sws[0] for b in sws[1]}
    # linkings of the sequent
    lf = [((k, p), i, s) for k, f in enumerate(G2) for p, i, s in ip.leaves(f)]
    pos = [(x, i) for x, i, s in lf if s]; neg = [(x, i) for x, i, s in lf if not s]
    correct = []
    if len(pos) == len(neg):
        for perm in itertools.permutations(neg):
            if all(a[1] == b[1] for a, b in zip(pos, perm)):
                P = [[a[0], b[0]] for a, b in zip(pos, perm)]
                if all(ip.is_tree(P, [list(b) for b in Q], L) for Q in SW):
                    correct.append(P)
    bad = [(P, Q) for P in correct for Q in tests if not ip.is_tree(P, [list(b) for b in Q], L)]
    print(f"sequent {name}: |tests|={len(tests)} |Sw|={len(SW)} correct linkings={len(correct)} soundness failures={len(bad)}")

X = lambda i: ('at', i, True); Xn = lambda i: ('at', i, False)
T = lambda a, b: ('t', a, b); P = lambda a, b: ('p', a, b)
forms = {
  'X0(x)(X1(x)(X2 par X3))': T(X(0), T(X(1), P(X(2), X(3)))),
  '(X0 par X1)(x)(X2 par X3)': T(P(X(0), X(1)), P(X(2), X(3))),
  '((X0 par X1)(x)X2) par X3': P(T(P(X(0), X(1)), X(2)), X(3)),
  'X0(x)((X1 par X2)(x)X3)': T(X(0), T(P(X(1), X(2)), X(3))),
  '((X0(x)X1) par X2)(x)(X3 par X4)': T(P(T(X(0), X(1)), X(2)), P(X(3), X(4))),
  '(X0 par (X1 (x) X2)) (x) (X3 par X4)': T(P(X(0), T(X(1), X(2))), P(X(3), X(4))),
}
for name, f in forms.items():
    compare(f, name)
seqs = {
  '|- X0(x)X1, X1^ par X0^': [T(X(0), X(1)), P(Xn(1), Xn(0))],
  '|- (X0 par X1)(x)X2, X2^ par (X1^(x)X0^)... ': [T(P(X(0), X(1)), X(2)), P(Xn(2), T(Xn(1), Xn(0)))],
  '|- X0(x)(X1 par X2), (X2^(x)X1^) par X0^': [T(X(0), P(X(1), X(2))), P(T(Xn(2), Xn(1)), Xn(0))],
  '|- (X0(x)X1) par X2, X2^ (x) (X1^ par X0^)': [P(T(X(0), X(1)), X(2)), T(Xn(2), P(Xn(1), Xn(0)))],
}
for name, G2 in seqs.items():
    seq_check(G2, name)
