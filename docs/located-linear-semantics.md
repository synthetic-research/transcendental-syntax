# The located linear semantics: a reconstruction, named

*Dated 20 November 2026, after #306. Declaration names and statuses may change; the [blueprint](module-ownership-blueprint.md) has the current ones.*

Since #287, #58's C3 programme has repaired ES2022's §§5–6 one obstruction at a time. Taken together, the repairs are no longer a reading of the source but a semantics of their own. This note names that semantics, lists each choice in it, says how it departs from Eng–Seiller 2022 (ES2022) and Eng's thesis, and cites the result that forced it. Its purpose is to keep two questions apart: what the source proves, and what this semantics proves. A theorem here is evidence about the reconstruction (#58's evidence label 6), not about the printed definitions.

## The three tracks

- **A. The source, reconstructed faithfully.** The printed definitions and their failures: Lemma 6.6 false as printed (#286); Def 5.18's well-definedness gap and Thm 6.7's MIX case (#298); the printed Def 6.1 with no instance among indexed behaviours (#302).
- **B. The located linear semantics,** this note: #287–#306.
- **C. The switching-test semantics.** Def 5.4's tests are built from syntax and a switching alone; Def 6.13's strict interpretations, `⟪⊢Γ⟫ = Tests(⊢Γ)^⊥`, use no basis on their right-hand side. Lemma 6.8 (`Tests(⊢Γ) ⊆ ⟦⊢Γ⟧_Ω^{⊥fin}`) relates C to A.

A result in B does not validate A, and a defect in A does not refute B.

## The choices, and what forced them

| Choice | Departure from the source | Forced by |
| --- | --- | --- |
| Behaviours relative to a universe: orthogonals taken inside `𝒰` | ES2022 Defs 5.10–5.11 take orthogonals among all constellations | Lemmas 6.5–6.6 fail as printed, and hold relative to `𝒰_SN` (#286, #287) |
| A pole: orthogonality is membership of the union in `𝒰` (`IsPole`) | ES2022 Def 5.1 reads orthogonality through `Ex` | Prop 5.23 and associativity by currying (#288) |
| Located universes: constellations at the sites of a formula's addresses | §6's localised formulas are informal | Unrestricted orthogonals pick up members at other locations (#290); Cor 5.22 fails even with no competition for a ray (#290) |
| The linear pole: finite support, at most one partner for each ray, acyclic, counting classes (`linearBase`) | ES2022's `⊥^fin` allows several partners | Lemmas 5.2 and 5.12 fail on the reconstruction (#291's stuck star; #194's competition for a ray); associativity is proved here by contracting foreign links (#301), and fails for a general pole (#300) |
| Stable sites, addresses `(k, π)` with variable payloads | ES2022 Def 4.9's terms `t.p_A(t)` | A colouring that bridges tests and vehicles (#293, #294) |
| Local orthogonals: each operand's negation at its own sites (`negAt`, `parAt`) | ES2022 Def 5.18 takes them in one universe | MIX fails for the global par in the linear and in the normalising universe (#297, #298); Def 5.18's right-hand side is not justified by its hypotheses (#298) |
| Indexed behaviours, with apart sites for ⊗ and ⅋ | Def 5.14's disjointness is by shared variables | The partial-tensor reading of Def 5.16 (#299) |
| A located basis: one behaviour per atom and address, related by relocation | ES2022 Def 6.1's adapter adds a star; the thesis executes | The printed condition has no instance among indexed behaviours (#302) |
| Connector adequacy for the axiom | Def 6.1 as a realiser, as Thm 6.7's axiom case uses it | Relocation alone does not realise the axiom (#302's review, #303) |
| Atom matching in the typing layer, not the semantics | The source does not say | No located basis of the linear base enforces it through the vehicle (#304, #306) |

## What is proved in it

All in the linear base, counting classes, on the library's ray-injective execution, which ES2022 Def 2.16 does not ask for.

- **Laws of the indexed connectives:** involution, De Morgan, duality, commutativity, MIX, and an empty-site neutral object that is neither of the source's units (#299, #300).
- **Associativity of ⊗ and ⅋**, unconditionally (#301).
- **Distributivity:** `(A ⅋ B) ⊗ C ⊆ A ⅋ (B ⊗ C)`, and the four-operand shape of Lemma 6.4 (#305).
- **Formulas and sequents:** interpreted over a located basis; their value does not depend on bracketing or on order with indices kept (#302).
- **The atomic axiom:** its vehicle is in `⟦⊢ Xᵢ, Xᵢ^⊥⟧` exactly when the basis is connector-adequate (#303). Adequate bases exist, but the one known (`posBasis`) has no selected interaction.
- **η-expansion:** the raw vehicle `ξ_A` is in `⟦⊢ A, A^⊥⟧` for every `A` exactly when every atomic axiom is realised (#305, #306), relative to the basis axioms.
- **The no-go:** mismatched sequents of the same shape are accepted too (#304, #306).

## What it does not have yet

- **An independent correctness check.** The located Lemma 6.8, combined with #293's switching-acyclicity bridge, would say that a proof-like constellation in the interpretation is a correct linking. In progress.
- **Cut and execution.** Whether cut on located behaviours agrees with execution, and whether the pole's orthogonality is the source's `⊥^fin` restricted to the located linear universe. In progress.
- **The typed identity rule:** a well-typed η-expanded proof structure whose stable vehicle is `ξ_A`, proved for `X₀ ⊗ X₁` only. In progress.
- **Expressiveness.** Whether bases that realise the axiom and pass the switching tests can be rich enough to interpret anything of interest: the one adequate basis known has no interaction.
- **The normalising bases.** Associativity is open there (#301), and the linear pole stays provisional.
- **Thm 6.7, Thm 6.11, and the units.** The source's two units collapse into one neutral object at no site (#299, #300).

## How to read a result

Before a result in this semantics is cited as being about transcendental syntax, check two things. Does it test the semantics against something defined independently of it (execution, the switching tests, typed syntax)? And which row of the table above does it depend on? A law proved only from the choices in the table is a fact about this semantics.
