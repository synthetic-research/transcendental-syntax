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
| `checks.py` | runs the checks C0 to C8 and prints a table; it also holds the test-only code (a second unification algorithm, the brute-force canonical form, power series, determinants and graph walks) |
| `mutations.py` | breaks one function at a time and records which checks notice; a test of the checks, not part of them |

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
took 557 s. The degree is the largest power of z compared.

| check | what | result | degrees | cases | seconds | note |
| --- | --- | --- | --- | --- | --- | --- |
| C0a | canonical form = least serialisation (brute force) | pass | - | 400 short lists, 13418 pairs, 300 long lists | 0.9 | |
| C0b | unification = second algorithm, up to renaming | pass | - | 3000 lists (545 solvable) | 0.1 | |
| C1 | small examples: H = Ex = hand value | pass | z^1..z^6 | 7 | 0.1 | |
| C2 | hiding twice, S = X | pass | z^1..z^10 | 3 | 8.8 | all three = closed form |
| C2 | same, by enumeration (5 Ex = H) | pass | z^1..z^8 | 5 | 0.8 | |
| C2 | hiding twice, S = X + 1/3 z [b+, b-] | pass | z^1..z^10 | 3 | 10.6 | all three = closed form |
| C2 | same, by enumeration (5 Ex = H) | pass | z^1..z^8 | 5 | 5.2 | |
| C3a | H = Ex, hand-picked cases | pass | z^1..z^6 | 12 | 0.9 | |
| C3b | H = Ex, random: 2-3 clauses of 1-3 items | pass | z^1..z^6 | 600 (263 nontrivial, 138 with a nontrivial automorphism) | 41.2 | |
| C3b | H = Ex, random: 3 clauses of 3 items | pass | z^1..z^6 | 150 (75 nontrivial, 45 with a nontrivial automorphism) | 129.0 | |
| C4a | H_B H_A (S) = H_{A u B}(S) | pass | z^1..z^5 | 294 (72 disjoint, 42 equal, 144 nested, 36 overlapping; 157 nontrivial, 99 at both stages) | 53.2 | |
| C4b | H_B(H_A(S) + T) = H_{A u B}(S + T), T A-free | pass | z^1..z^5 | 294 (72 disjoint, 42 equal, 144 nested, 36 overlapping; 203 nontrivial, 161 at both stages) | 144.3 | |
| C4c | counterexample when T has an A-literal | pass | z^1..z^5 | 1 shown; random: fails 15/37 | 4.4 | identity fails, as it should |
| C5 | D_A D_B = D_B D_A (any A, B) | pass | elements of degree 1, N = 3 | 150 (106 nonzero) | 0.1 | |
| C5 | pi_A D_B = D_B pi_A (A, B disjoint) | pass | elements of degree 1, N = 3 | 150 (145 nonzero) | 0.1 | |
| C5 | D_A(F G) = D_A(F) G (G A-free) | pass | elements of degree 1, N = 3 | 150 (132 nonzero) | 0.3 | |
| C5 | second-order identity for D_A | pass | elements of degree 1, N = 3 | 150 (145 nonzero) | 1.2 | |
| C5 | {F, GH}_A = {F, G}_A H + G {F, H}_A | pass | elements of degree 1, N = 3 | 150 (140 nonzero) | 1.1 | |
| C5 | D_A [ ] = 0 | pass | - | 7 | 0.0 | |
| C6 | flow: pi_A(sum W_k) = H_A(S) | pass | z^1..z^5 | 162 (130 with fusion) | 10.6 | |
| C7a | two graphs: [ ] = -log det(1 - z^2 F_c G_c) | pass | z^1..z^6 | 1 | 17.3 | |
| C7a | two graphs: rest = alternating walks | pass | z^1..z^6 | 8 configurations | 0.0 | |
| C7a | two graphs: H = Ex | pass | z^1..z^6 | 1 | 0.1 | |
| C7b | three graphs, both orders (9 identities) | pass | z^1..z^6 | 9 | 123.3 | |
| C8 | Ex(split labels) = Ex(merged clause) | pass | z^1..z^5 | 62 | 3.7 | |
| C8 | plain class counts break linearity | pass | z^1..z^5 | 2 shown; random: 11/60 differ | 0.0 | breaks, as it should |
