# Computed checks

These scripts compute both sides of the main identities of *Execution in
Transcendental Syntax as an Algebra of Contraction* on examples and random
programmes, exactly, with rational coefficients. Appendix A of the paper
describes them. They need Python 3 and its standard library only.

    python3 -I -B checks.py            every check
    python3 -I -B checks.py C3 C7      only the named checks
    python3 -I -B mutations.py         the mutation tests

The random generators have fixed seeds, so every run gives the same cases.

## Files

| file | contents |
| --- | --- |
| `terms.py` | the code both sides share: terms, literals and items; Robinson unification with the occurs check; the canonical form of configurations |
| `tsalg.py` | the algebra side: the graded configuration algebra, the contraction operator, the closure projection, exponential and logarithm, expectation, hiding, the fusion bracket, the contraction flow, the augmentation |
| `interactions.py` | the enumeration side: weighted execution, by listing interactions, sorting them into isomorphism classes and counting automorphisms by brute force |
| `checks.py` | runs the checks C0 to C10 and prints a table; C9 and C10 test Section 10, the category of programmes and its types; it also holds the test-only code (a second unification algorithm, the brute-force canonical form, power series, determinants and graph walks) |
| `mutations.py` | breaks one function at a time and records which of the checks C0 to C8 notice; a test of the checks, not part of them |

`tsalg.py` and `interactions.py` do not import each other; each imports only
`canonical`, `rename`, `substitute` and `unify` from `terms.py`.

## Reading of the definitions

- `f^s` is `f^s(nil)`, and `f(t)` is the pair `(f, t)`.
- A pair is unordered: one occurrence holds `f^+(t)`, the other `f^-(u)`,
  with `f` in `A`. Inside a configuration the variables are shared: the two
  ends of a pair are not renamed apart.
- Isomorphisms of interactions are bijections between instances of the same
  clause that keep positions and pairs. Pairs inside one instance are
  allowed.
- The canonical form puts each connected factor in its least serialisation
  over all orders of its items, with variables numbered in order of first
  appearance, and sorts the factors.

## Recorded run

Every check passes. The run below, of these files with Python 3.14.0,
took 588 s. The degree is the largest power of z compared; "at 1" means
values at z = 1.

| check | what | result | degrees | cases | seconds | note |
| --- | --- | --- | --- | --- | --- | --- |
| C0a | canonical form = least serialisation (brute force) | pass | - | 400 short lists, 13418 pairs, 300 long lists | 0.4 |  |
| C0b | unification = second algorithm, up to renaming | pass | - | 3000 lists (545 solvable) | 0.0 |  |
| C1 | small examples: H = Ex = hand value | pass | z^1..z^6 | 7 | 0.0 |  |
| C2 | hiding twice, S = X | pass | z^1..z^10 | 3 | 3.8 | all three = closed form |
| C2 | same, by enumeration (5 Ex = H) | pass | z^1..z^8 | 5 | 0.3 |  |
| C2 | hiding twice, S = X + 1/3 z [b+, b-] | pass | z^1..z^10 | 3 | 5.6 | all three = closed form |
| C2 | same, by enumeration (5 Ex = H) | pass | z^1..z^8 | 5 | 2.8 |  |
| C3a | H = Ex, hand-picked cases | pass | z^1..z^6 | 12 | 0.5 |  |
| C3b | H = Ex, random: 2-3 clauses of 1-3 items | pass | z^1..z^6 | 600 (263 nontrivial, 138 with a nontrivial automorphism) | 21.8 |  |
| C3b | H = Ex, random: 3 clauses of 3 items | pass | z^1..z^6 | 150 (75 nontrivial, 45 with a nontrivial automorphism) | 94.2 |  |
| C4a | H_B H_A (S) = H_{A u B}(S) | pass | z^1..z^5 | 294 (72 disjoint, 42 equal, 144 nested, 36 overlapping; 157 nontrivial, 99 at both stages) | 40.4 |  |
| C4b | H_B(H_A(S) + T) = H_{A u B}(S + T), T A-free | pass | z^1..z^5 | 294 (72 disjoint, 42 equal, 144 nested, 36 overlapping; 203 nontrivial, 161 at both stages) | 120.3 |  |
| C4c | counterexample when T has an A-literal | pass | z^1..z^5 | 1 shown; random: fails 15/37 | 4.1 | identity fails, as it should |
| C5 | D_A D_B = D_B D_A (any A, B) | pass | elements of degree 1, N = 3 | 150 (106 nonzero) | 0.1 |  |
| C5 | pi_A D_B = D_B pi_A (A, B disjoint) | pass | elements of degree 1, N = 3 | 150 (145 nonzero) | 0.1 |  |
| C5 | D_A(F G) = D_A(F) G (G A-free) | pass | elements of degree 1, N = 3 | 150 (132 nonzero) | 0.3 |  |
| C5 | second-order identity for D_A | pass | elements of degree 1, N = 3 | 150 (145 nonzero) | 1.1 |  |
| C5 | {F, GH}_A = {F, G}_A H + G {F, H}_A | pass | elements of degree 1, N = 3 | 150 (140 nonzero) | 1.1 |  |
| C5 | D_A [ ] = 0 | pass | - | 7 | 0.0 |  |
| C6 | flow: pi_A(sum W_k) = H_A(S) | pass | z^1..z^5 | 162 (130 with fusion) | 10.5 |  |
| C7a | two graphs: [ ] = -log det(1 - z^2 F_c G_c) | pass | z^1..z^6 | 1 | 19.6 |  |
| C7a | two graphs: rest = alternating walks | pass | z^1..z^6 | 8 configurations | 0.0 |  |
| C7a | two graphs: H = Ex | pass | z^1..z^6 | 1 | 0.1 |  |
| C7b | three graphs, both orders (9 identities) | pass | z^1..z^6 | 9 | 117.3 |  |
| C8 | Ex(split labels) = Ex(merged clause) | pass | z^1..z^5 | 62 | 3.4 |  |
| C8 | plain class counts break presentation invariance | pass | z^1..z^5 | 2 shown; random: 11/60 differ | 0.0 | breaks, as it should |
| C9 | identity laws: H = Ex = F relabelled | pass | z^1..z^4 | 60 (46 with literals on X, 46 on Y) | 2.7 | degree raised by the wires used |
| C9 | H_b(S) = (cap on b1, b2) o split(S) | pass | z^1..z^6 | 40 | 13.8 | degree raised by the b+ literals |
| C9 | zigzag: a path of four wires hides to one wire | pass | z^1..z^8 | 2 | 4.2 |  |
| C9 | dimension: two wires joined at both ends | pass | z^1..z^10 | 1 | 1.1 | sum of z^2m / m |
| C9 | associativity, random arguments | pass | z^1..z^5 | 150 (23 with a composite of 2 or more clauses) | 60.7 |  |
| C9 | associativity, mostly unifiable arguments | pass | z^1..z^5 | 60 (45 with a composite of 3 or more clauses) | 30.8 |  |
| C9 | (F' + G') o (F + G) = (F' o F) + (G' o G) | pass | z^1..z^5 | 25 (14 with a composite of 2 or more clauses) | 21.0 |  |
| C10 | partitions: x_q o u_p = components of a forest, else a double cover | pass | z^1..z^6 | 30 pairs on up to 3 elements (11 with a cycle) | 5.1 |  |
| C10 | constructor M and destructor N: N o M = id, M o N is not | pass | at 1 | 8 identities | 0.2 |  |
| C10 | addresses: Q o P = id, P o Q is a projection | pass | at 1 | 2 | 0.6 |  |
