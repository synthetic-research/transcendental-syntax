# Gate A4 — Eng–Seiller 2022 Example 2.9 (addition) source calibration

20 October 2026. Source: Boris Eng and Thomas Seiller, *Multiplicative Linear Logic from a Resolution-Based Tile System* (arXiv:2207.08465v1), Example 2.9 and Figures 11, 14. Research tracker: #58 Gate A4. Stacked draft: #113, after A3 #107 and A2 #68.

## What the paper prints

The source has three stellar templates with a single *uncoloured* result ray in the query:

```text
φ₁ = [+add(0, Y, Y)]
φ₂ = [-add(X, Y, Z), +add(s(X), Y, s(Z))]
φ₃ = [-add(2, 2, R), R]
```

The successful 2+2 derivation requires **two distinct occurrences** of the recursive template `φ₂`, not two distinct source templates. The four actual diagram vertices are laid out as

```text
base φ₁ -- rule occurrence φ₂₍₁₎ -- rule occurrence φ₂₍₂₎ -- query φ₃
```

with three edge occurrences. **Figure attribution confirmed:** Figure 14's caption correctly cites Figure 11(b), which depicts two recursive-rule occurrences and three links. In the paper's counting, this is **one recursive call**; Figure 11(c) contains three recursive-rule occurrences and four links (two recursive calls). The earlier alleged discrepancy was a mistaken conflation of rule occurrences with recursive calls and is withdrawn.

The three local equation unifications, with separate occurrence-local variables, are:

1. `add(0,Y₀,Y₀) = add(X₁,Y₁,Z₁)` entails `X₁=0; Y₁=Z₁=Y₀`.
2. `add(s(X₁),Y₁,s(Z₁)) = add(X₂,Y₂,Z₂)` entails `X₂=s(0); Y₂=Y₁; Z₂=s(Y₀)`.
3. `add(s(X₂),Y₂,s(Z₂)) = add(2,2,R₃)` entails `Y₀=2; R₃=4`.

The paper explicitly gives the result `R ↦ 4`. The intermediate `Y₀=2` is a derived consequence of its query equation, not an extra printed lemma.

## Independent verified encoding (first checkpoint)

`Calibration/Paper2022Addition.lean` constructs the original `SourceStellar` syntax directly:

- `Signature` with signed arity-three `add`, plain unary successor, and plain nullary zero.
- The **exact three original star templates** in one `RawConstellation`.
- Distinct indexed rays for the base fact, recursive input/output, and query input.
- Three `DependencyEdge` source links with **explicit proof of duality** using the source calculus's independent-variable even/odd renaming.
- An actual connected `DiagramOver` with four graph vertices and three indexed edges. Both recursion vertices map to the **same** source-template index.
- Lean theorems `three_links`, `four_occurrences`, `two_distinct_recursion_occurrences`.
- New follow-up: `literal_template_simple` proves the paper's template-indexed simple-link condition, and occurrence-simple follows from `templateSimple_implies_occurrenceSimple`. **This follow-up has been committed but is awaiting independent Lean CI.**

The diagram is not a hand-coded arithmetic output, `FiniteModel` substitution, or a duplicated recursion template in the source constellation. This verifies *well-formedness and identity of the source diagram*, but does not yet compute its three intermediate actual fusion residuals.

## Next independent Lean proof obligations

**Unfinished — not asserted as theorems on the verified branch:**

1. Prove that one concrete four-scope substitution satisfies the **three actual indexed underlying equations** simultaneously. Candidate values, using vertex order base/rule₁/rule₂/query:
   - `(0,Y) ↦ 2`
   - `(1,X) ↦ 0`, `(1,Y) ↦ 2`, `(1,Z) ↦ 2`
   - `(2,X) ↦ 1`, `(2,Y) ↦ 2`, `(2,Z) ↦ 3`
   - `(3,R) ↦ 4`.
2. Use a **genuine free-ray witness at (query vertex 3, ray position 1)** to prove its actualised value is `4`. Beware: `freeRayTerm` chooses a witness and does not definitionally reduce merely by writing the port.
3. Construct principal unifiers, prove universal factorization or retain an explicit MGU assumption, and check each `contractEdge` intermediate source stage against Figure 14.
4. Check the final zero-edge source star under the actual nondeleting `Φ+φ` source policy, with no illicit deletion of repeated source templates.
5. Add a contrasting unsolvable Figure 11(a) case (one rule occurrence and no recursive calls). Continue Gate A5 ring/loop/parallel-edge boundary tests separately.

The attempted concrete solution proof is preserved on branch `research/track-a4-arithmetic-witness-wip`. It is NOT CI verified: remaining Lean obligations are congruence of nullary/unary constructors and their finite-indexed arguments after colour erasure and substitution. The verified branch deliberately excludes those unproved claims. No `sorry`, postulated equality, extra axiom, or fabricated MGU was added to the checked fixture.

## Source fidelity and research limits

This is calibration for the already qualified A2/A3 theorem: nondeleting ES2022 `Φ+φ` contraction; locally ray-injective, objective-prefix diagrams; indexed edge and ray occurrences. It does **not** establish the literal unrestricted paper theorem, an execution-output multiplicity quotient, source-MGU existence for arbitrary grammars, or an adequate foundation for Synthetic. The crucial test remains whether the literal computation and its failures are reflected by the repaired source calculus under transparent restrictions.
