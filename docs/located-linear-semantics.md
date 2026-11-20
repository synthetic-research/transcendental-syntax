# The located linear semantics: a reconstruction, named

*A maintained reference: first written on 20 November 2026 after #306, and updated as C3 proceeds (last for #310). Declaration names may change; the [blueprint](module-ownership-blueprint.md) has the current ones.*

Since #287, #58's C3 programme has repaired ES2022's §§5–6 one obstruction at a time. Taken together, the repairs are no longer a reading of the source but a semantics of their own. This note names that semantics, lists each choice in it, says how it departs from Eng–Seiller 2022 (ES2022) and Eng's thesis, and cites the result that motivated it. A motivating result usually shows that an earlier set of choices fails a property we want; it rarely shows that the repair chosen is the only one. So each row also says what kind of support it has: a proved obstruction (an impossibility under stated hypotheses), a proved positive law for the choice made, or a design decision. Its purpose is to keep two questions apart: what the source proves, and what this semantics proves. A theorem here is evidence about the reconstruction (#58's evidence label 6), not about the printed definitions.

## The three tracks

- **A. The source, reconstructed faithfully.** The printed definitions and their failures: Lemma 6.6 false as printed (#286); Def 5.18's well-definedness gap and Thm 6.7's MIX case (#298); the printed Def 6.1 with no instance among indexed behaviours (#302).
- **B. The located linear semantics,** this note: #287–#310.
- **C. The switching-test semantics.** Def 5.4's tests are built from syntax and a switching alone; Def 6.13's strict interpretations, `⟪⊢Γ⟫ = Tests(⊢Γ)^⊥`, use no basis on their right-hand side. Lemma 6.8 (`Tests(⊢Γ) ⊆ ⟦⊢Γ⟧_Ω^{⊥fin}`) relates C to A.

A result in B does not validate A, and a defect in A does not refute B.

## The choices, and what motivated them

| Choice | Departure from the source | Motivating result | Kind |
| --- | --- | --- | --- |
| Behaviours relative to a universe: orthogonals taken inside `𝒰` | ES2022 Defs 5.10–5.11 take orthogonals among all constellations | Lemmas 6.5–6.6 fail as printed, and hold relative to `𝒰_SN` (#286, #287) | obstruction, then a positive law |
| A pole: orthogonality is membership of the union in `𝒰` (`IsPole`) | ES2022 Def 5.1 reads orthogonality through `Ex` | Prop 5.23 and associativity by currying (#288); a defined observation; by hand it is strictly finer than `⊥^fin` on `𝒰_L` and is not a property of `Ex(X ⊎ Y)` (#309) | design decision with positive laws |
| Located universes: constellations at the sites of a formula's addresses | §6's localised formulas are informal | Unrestricted orthogonals pick up members at other locations (#290); Cor 5.22 fails even with no competition for a ray (#290) | obstruction |
| The linear pole: finite support, at most one partner for each ray, acyclic, counting classes (`linearBase`) | ES2022's `⊥^fin` allows several partners | Lemmas 5.2 and 5.12 fail on the reconstruction (#291's stuck star; #194's competition for a ray); associativity is proved here by contracting foreign links (#301), and fails for a general pole (#300); other poles and execution disciplines are not ruled out | obstructions, then one domain where associativity holds |
| Stable sites, addresses `(k, π)` with variable payloads | ES2022 Def 4.9's terms `t.p_A(t)` | A colouring that bridges tests and vehicles (#293, #294); variable-only payloads are not shown to be unavoidable | design decision |
| Local orthogonals: each operand's negation at its own sites (`negAt`, `parAt`) | ES2022 Def 5.18 takes them in one universe | MIX fails for the global par in the linear and in the normalising universe (#297, #298); Def 5.18's right-hand side is not justified by its hypotheses (#298) | obstruction for the global par; local par a design decision |
| Indexed behaviours, with apart sites for ⊗ and ⅋ | Def 5.14's disjointness is by shared variables | The partial-tensor reading of Def 5.16 (#299) | design decision |
| A located basis: one behaviour per atom and address, related by relocation | ES2022 Def 6.1's adapter adds a star; the thesis executes | The printed condition has no instance among indexed behaviours (#302), not every source-faithful interpretation | obstruction in this model; relocation a design decision |
| Connector adequacy for the axiom | Def 6.1 as a realiser, as Thm 6.7's axiom case uses it | Relocation alone does not realise the axiom (#302's review, #303) | obstruction, then an exact characterisation |
| Atom matching in the typing layer, not the semantics | The source does not say | Membership of the fixed vehicle cannot enforce it in this model (#304, #306) | design decision (#58), with alternatives recorded there |

## What is proved in it

All in the linear base, counting classes, on the library's ray-injective execution, which ES2022 Def 2.16 does not ask for.

- **Laws of the indexed connectives:** involution, De Morgan, duality, commutativity, MIX, and an empty-site neutral object that is neither of the source's units (#299, #300).
- **Associativity of ⊗ and ⅋** of the indexed connectives, at pairwise apart sites, in this pole, with no further hypothesis (#301).
- **Distributivity:** `(A ⅋ B) ⊗ C ⊆ A ⅋ (B ⊗ C)`, and the four-operand shape of Lemma 6.4 (#305).
- **Formulas and sequents:** interpreted over a located basis; their value does not depend on bracketing or on order with indices kept (#302).
- **The atomic axiom:** its vehicle is in `⟦⊢ Xᵢ, Xᵢ^⊥⟧` exactly when the basis is connector-adequate (#303). Adequate bases exist, but the one known (`posBasis`) has no selected interaction.
- **η-expansion:** the raw vehicle `ξ_A` is in `⟦⊢ A, A^⊥⟧` for every `A` exactly when every atomic axiom is realised (#305, #306), relative to the basis axioms.
- **The no-go:** if every atomic axiom is realised, the η-expanded vehicle `ξ_A` lies in `⟦⊢ A, B^⊥⟧` for every `B` of the same shape, whatever its atoms (#304, #306's `etaVehicle_mem_mismatched_of_root`). This is about membership of that vehicle, not equality of interpretations.
- **Switching tests in the orthogonal, conditionally** (#307's `switchingTest_mem`). A reconstructed switching test `locatedTest` lies in `⟦⊢Γ⟧^⊥`, for every sequent and switching, when the basis meets an atomic test condition: `[−s]` in `(Ω i v)^⊥` at a leaf `Xᵢ`, in `Ω i v` at `Xᵢ^⊥`. The condition is necessary at one literal. It is independent of axiom adequacy: #303's `posBasis` realises every axiom and fails it at both polarities, and #307's `negBasis` meets it and fails the axiom. The tests ignore atom labels.
- **One basis with both properties, with real interaction** (#310's `oneRayBasis`, `{∅, [+s], [−s]}^⊥⊥` at every address). It is connector-adequate, so it realises every atomic axiom and every η-expansion, and it meets #307's atomic test condition, so the switching tests lie in the orthogonal for every sequent (`oneRayBasis_both`). Unlike `posBasis`, a member and a test interact through a selected link (`oneRay_interaction`). It is atom-insensitive by construction; #304 does not require that, but shows that even atom-dependent bases cannot use membership of the fixed connector to reject cross-indexed axioms.
- **Test-soundness and one wrong-link rejection** (#310). A one-way necessary condition, not Thm 6.11. Over a basis meeting the atomic test condition, every member of `⟦⊢Γ⟧` is acyclic with every located switching test (`vehicle_switchingTest_acyclic_of_condition`), so a vehicle cyclic with some test is in no interpretation (`not_mem_of_cyclic`). Example 6.10's wrong linking is rejected; its correct linking's η-expanded raw vehicle is accepted over `oneRayBasis` (that this is presentation-equivalent to the structure's computed stable vehicle is by hand). This is MLL+MIX acyclicity against #307's located tests, blind to labels.

## What it does not have yet

- **An independent correctness check.** #307 and #310 give a conditional switching-test inclusion, test-soundness against #307's tests, and one explicit wrong-link rejection. What remains is the bridge to the library's switching correctness (`ProofStructure.CorrectMIX`, #240's `correctMIX_iff_orthogonalFinClasses`): acyclicity is the same for #307's fused test and the unfused `stableTest? ⊎ stableVehicle?` (contracting each switched tree to one star), with the structure's pars matched to address switchings and its conclusions to `Γ`. ES2022 §4.3's Thm 4.31 is not formalised in the library, and Thm 6.11 as printed is not proved. Typed atom matching remains a separate syntactic obligation.
- **Composition by execution.** The semantics has no cut operation yet: none that wires dual occurrences, relocates the two contexts apart and discharges the interface sites. #309 refutes, in Lean, a naive cut reading (disjoint union, then execution) for arbitrary members of behaviours, which are not proof-net translations: a member with an unlinked site ray, against `∅` in the orthogonal, executes to a constellation that keeps the ray at the cut site, so it is not in `⟦⊢⟧` (`IndexedBehaviour.not_cut_of_unlinked`; over `posBasis`, `LocatedCutExamples.cut_fails`). It also refutes the left-to-right direction of a located Prop 5.23 (`not_limp_of_unlinked`), although #288's condition (L) holds for the pair. Execution invariance for linear pairs is not the obstacle; location is: execution does not consume unpartnered rays at the cut sites. This does not refute Thm 6.12's cut case, which concerns translated proof-net vehicles; that case is open. The next step is to define cut from typed proof-structure wiring (ES2022 Lemma 4.18, Thm 4.19, Thm 6.12) and test it on a typed pair of proof-net translations with a cut, not to erase unconsumed rays, which would force membership without showing that a linear cut was computed.
- **The typed identity rule:** a well-typed η-expanded proof structure whose stable vehicle is `ξ_A`, proved for `X₀ ⊗ X₁` only. In progress.
- **Expressiveness.** Whether bases that realise the axiom and pass the switching tests can be rich enough to interpret anything of interest. `posBasis` has no selected interaction and fails the switching tests (#307); `oneRayBasis` has interaction and passes them (#310), but is the behaviour of one-ray stars at a single site, so whether richer bases keep both properties is open.
- **The normalising bases.** Associativity is open there (#301), and the linear pole stays provisional.
- **Thm 6.7, Thm 6.11, and the units.** The source's two units collapse into one neutral object at no site (#299, #300).

## How to read a result

Before a result in this semantics is cited as being about transcendental syntax, check two things. Does it test the semantics against something defined independently of it (execution, the switching tests, typed syntax)? And which row of the table above does it depend on? A law proved only from the choices in the table is a fact about this semantics.
