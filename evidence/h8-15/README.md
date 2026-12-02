# H8-15: a blind reproduction of §d's finite computations

H8-15 (#58, comment 7342327667) reported finite computations whose execution its author could not later substantiate (correction: comment 7343109274). This folder re-derives them from scratch.

**Command** (Python 3.14.0, standard library only, about 30 seconds):

```
python3 -I evidence/h8-15/reproduce.py > evidence/h8-15/reproduce.out
```

## What it computes
Everything is brute force, from two systems, on the fixtures that H8-15d describes. The script never reads H8-15d's numbers.
- **The local system:** H8-15b's seven laws, over every well-typed index. They are the cocycle, functor, naturality, vertical, compositor naturality, associativity and horizontal laws, with H8-15b's normalisation.
- **The total system:** H8-13b's generic evaluation, composed with the name.
  - On the total 2-groupoid `∫E`, the compositor is `C̃(g,f) = b_w(h) + c(k, E(w)h) + t(w,u,x)`. That is H8-13b's `C_e` plus `e` of the name's compositor cell `κ = (id, −t)` (H8-15b's convention) at the source `x`.
  - The 2-cell action is `L̃ = −z_θ(x) − c(h′, α_x)`.
  - They are checked against a normal pseudofunctor's laws: the compositor cocycle (P1), vertical additivity (P2), and H8-13b's horizontal law (P3).
- **Also computed:**
  - the compiled guards: one forbidden cylinder per violating assignment of each nontrivial law's scope, plus one reserve guard per coordinate;
  - variable endpoints;
  - the restriction along the trivial base 1-group;
  - H8-15a's rigidity lemma, by enumerating sorted patterns with shared variables.

**Conventions** (my reading of H8-15b and H8-13):
- `kh` is `k` after `h`.
- The 2-cells of both bases are automorphisms, with both compositions by addition ("horizontal additive").
- **Fixture 1:**
  - the base 1-group is C2, the fibre is the pair groupoid on `{a, b}`, the swap acts, and the 2-action is trivial;
  - there are ten coordinates (`c` ×2, `b_s` ×2, `t(s,s,·)` ×2, `z_1` ×4);
  - `z_2` is derived by the vertical law, as §d says. A variant makes `z_2` four further coordinates, giving 14.
- **Fixture 2:** `Γ = B²C3`, `A = BC3`, `E(θ) = θ`, with six coordinates (`c` ×4, `z` ×2).

## Results, against H8-15d

| Quantity | H8-15d reported | This reproduction |
|---|---|---|
| Fixture 1: candidates; admitted | 59,049; 81 | 59,049; 81 |
| Fixture 1: local law instances | 196 | 196 (16, 16, 24, 36, 16, 16, 72 by family) |
| Fixture 1: forbidden cylinders + reserve guards | 228 + 10 | 228 + 10; they reject exactly the invalid records |
| Fixture 1: at most 4 non-constant slots per law | yes | largest scope 4 |
| Fixture 1: total-system instances; same admitted set | 488; yes | 488 (128, 72, 288); yes |
| Fixture 1 variant (`z_2` free, 14 coordinates) | — | 81 admitted by each system, the same set |
| Variable endpoints: cylinders + reserve guards | 24 + 4 | 24 + 4 |
| Variable endpoints: candidates; admitted | 1,944; 648 | 1,944; 648, and the cylinders agree with `q = b_u(h)` everywhere |
| Restriction: valid target records; lifts each | 9; 9 | 9; 9, and every restricted record is valid |
| Fixture 2: candidates; admitted | 729; 9 | 729; 9 |
| Fixture 2: local instances | 45 | 67 over all seven families (27, 9, 9, 9, 3, 1, 9) |
| Fixture 2: total-system instances; same admitted set | 135; yes | 135 (27, 27, 81); yes |
| Rigidity | — | 552 patterns; no nonsingleton instance set without a reserved leaf |

**Every reported count is reproduced except one.** Fixture 2's "45 local instances" is reached only by counting three families (cocycle 27, naturality 9 and vertical 9). Counting all seven gives 67. The admitted sets, and the agreement of the two systems, reproduce exactly.

## What this does and does not show
- **It shows** that on these two fixtures, H8-15b's local laws and the normal-pseudofunctor laws of H8-13b's evaluation admit the same records, and that the compiled cylinders are exact. [computed]
- **The total system is independent in its laws, not in every convention.** It uses H8-15b's `κ = (id, −t)`.
- **The rigidity check is bounded:** patterns over right-comb sums with 2–4 leaves and three products of them. It is evidence, not a proof.
- **Nothing here runs stellar execution or Lean.** The negative-guard lemma of H8-14, on which the compiler's stellar reading rests, is untouched.

## A fix before this commit
The first run's variable-endpoint check compared the wrong way round. It reported 1,944 disagreements, which under the correct test is 0. It was fixed before committing; `reproduce.out` is the fixed script's output.

## Addendum (2026-12-02): ranks, classes, and the groupoid of structures
Three more scripts. Each runs as `python3 -I evidence/h8-15/<name>.py > evidence/h8-15/<name>.out`, with the standard library only, and loads `reproduce.py` from its own folder.

### `ranks.py`: both systems are linear over F₃
Every law of both systems is a homogeneous linear form over F₃: no form has a constant term. So each count is `3^(n − rank)`.

| Fixture | Coordinates | Rank, local | Rank, total | Rank, both stacked | Solutions |
|---|---|---|---|---|---|
| 1 | 10 | 6 | 6 | 6 | 3⁴ = 81 |
| 1, with `z_2` free | 14 | 10 | 10 | 10 | 3⁴ = 81 |
| 2 | 6 | 4 | 4 | 4 | 3² = 9 |

- **The stacked rank equals each rank,** so the two systems have the same row space. That certifies that their solution sets are equal, where `reproduce.py` enumerated them and compared.
- **The restriction** is a coordinate projection. Fixture 1's solution space has dimension 4, its image has dimension 2, which is all of the valid Δ-records, and the fibres have dimension 2: nine lifts each.
- **Fixture 1's solution space is four independent lines,** one for each kind of datum (`c`, `b`, `t`, `z`). No solution couples two kinds. Fixture 2's two solutions couple `c` with `z`.

### `classes.py`: the records up to equivalence
The counts above are of records. Up to equivalence there are fewer.
- **The structures:** a valid record gives a normal pseudofunctor from the fixture's total 2-groupoid to B²C3, by `reproduce.py`'s `C` and `L`.
- **The equivalences are icons.** The target has one object and one 1-cell, so a pseudonatural transformation has identity components at objects. It is one 2-cell `φ(f)` for each 1-cell `f`, acting by
  `C′(g, f) = C(g, f) + φ(g) + φ(f) − φ(gf)` and `L′(f, θ) = L(f, θ) − (φ(f′) − φ(f))` for `θ : f ⇒ f′`.
  Law P3 forces the second sign, and the script checks it.
- **Normalisation is preserved** exactly when `φ` vanishes on identity 1-cells. Only such `φ` are used.
- **The icon need not keep a record in H8-13's record format.** In fixture 1 the records span 4 of the 6 dimensions of the normalised cocycles.

| Fixture | Normalised cocycles | Coboundaries | Classes | Classes the records reach |
|---|---|---|---|---|
| 1 | dimension 6 | dimension 5 | 3 | all 3 |
| 2 | dimension 2 | dimension 2 | 1 | 1 |

- **Fixture 1:** the `c`, `b` and `t` lines are coboundaries, and the `z` line is not. The one invariant is a homomorphism C3 → C3 on the 2-cells.
- **Fixture 2:** every valid record is a coboundary.

### `groupoid.py`: automorphisms, and what each family of laws contributes
The structures form a 2-groupoid: icons between them, and modifications between icons.

| Fixture | Icons fixing a structure (Z¹) | Of them, trivial up to a modification (B¹) | H¹ = Z¹/B¹ | H⁰ |
|---|---|---|---|---|
| 1 | 3 | 3 | trivial | C3 |
| 2 | 1 | 1 | trivial | C3 |

- **`H¹` trivial does not mean no automorphisms.** In fixture 1 each structure has three icon automorphisms, `φ(f) = λ(target) − λ(source)` for a function `λ` on its two objects. Each is trivial up to a modification.
- **So the class count loses nothing in the homotopy 1-type,** and does lose these automorphisms in the groupoid whose morphisms are the icons themselves.

The laws that couple two kinds of datum do act as constraints:

| Fixture | Rank of the laws touching one kind | Added by the laws that couple kinds | Total |
|---|---|---|---|
| 1 | 5 | 1 | 6 |
| 2 | 2 | 2 | 4 |

In fixture 1 the coupled terms cancel in every solution, which is why its solution space splits by kind.

### What the addendum shows, and what it does not
- **It shows** that the reproduced counts are counts of presentations. Up to equivalence the two fixtures hold three structures and one. [computed]
- **It shows** that the coupling laws reject candidates on both fixtures. It does not show that the compiler handles a valid structure whose coherence data are non-trivially coupled: neither fixture has one.
- **Why, by hand:** fixture 1 has C2 acting with C3 coefficients, so group cohomology vanishes in positive degrees; fixture 2's total 2-groupoid is contractible.
- **Nothing here runs stellar execution or Lean.**
