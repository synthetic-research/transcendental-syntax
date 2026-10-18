# Source-first stellar formalisation — Eng–Seiller 2022

**Status: INITIAL mathematical foundations, not a complete source calculus and NOT yet a merge-ready semantic API.**

Source: Boris Eng and Thomas Seiller, *Multiplicative Linear Logic from a Resolution-Based Tile System*, [arXiv:2207.08465v1](https://arxiv.org/pdf/2207.08465). Girard's preliminary sketch and later Eng thesis are distinct research sources.

The original mathematics determines the Lean declarations. No new module imports the old occurrence model or finite execution solver, and new source Lean files stay directly under TranscendentalSyntax, while the pre-existing operational modules live in TranscendentalSyntax/FiniteModel.

| Source anchor | Lean definitions | Fidelity and limits |
| --- | --- | --- |
| Def. 2.1 | SourceStellar.Signature, Head | Countable Nat-coded variables and symbols, arity, plain/positive/negative symbols, selected colourable bases |
| Def. 2.2 | Term, Term.opposite, Term.underlying | Arbitrary arity; colours may occur internally, not only at the root |
| Def. 2.3 | Star, RawStar | Finite indexed ray family, retaining duplicate values at distinct positions |
| Notation 2.4; Convention 2.5 | Term.rename, VariablePermutation, AlphaEq, AlphaStar | Bijective α-renaming, proved equivalence relation and quotient; clarify the source's potentially looser phrase 'there exists a renaming' |
| Def. 2.6 | RawConstellation, Constellation | Subset of Nat indexes, possibly infinite, repeated stars retained; quotient-valued constellation represented separately from raw representatives |
| Def. 2.11 | HasSelectedColour, Dual | Dual rays defined semantically with signed selected colours and existential unification after disjoint even/odd variable renaming |
| Def. 2.14 | DependencyEdge | Indexed ray endpoints, their duality witness and independent edge identities; representative independence not established |
| Def. 2.16 | FiniteMultigraph, GraphHomomorphism, DiagramPresentation, SimpleRayLinks, PresentedDiagram | Nonempty connected multigraph with labelled homomorphism; simple ray-link graph, explicitly NOT ray-degree injectivity; fixed-raw graph-isomorphism quotient is now constructed separately |
| Defs. 2.4–2.16, representative transport | SourceStellarAlphaInvariance, SourceStellarDualInvariance, SourceStellarDiagramInvariance | Quotient-level constellation invariance and a **proof of source diagram presentation transport under arbitrary independent bijective renamings of each star**, including selected colours, duality, edge labels and connectivity. This is relative to the explicitly chosen bijective α-convention. |
| Def. 2.16, graph renaming convention | SourceStellarDiagramIsomorphism, SourceStellarDiagramClassRenaming | Diagram isomorphisms are bijections of graph vertices and edges preserving source-star labels and the unordered ray-port pair of every edge (including orientation flips); reflexivity/symmetry/transitivity are proved and yield a `DiagramClass` quotient **for a fixed raw presentation**. Renaming the raw stars induces a well-defined function between those quotient types. |
| Def. 2.6 and Convention 2.5, quotient presentations | SourceStellarQuotientPresentations, SourceStellarPresentationEquivalence | Every indexed quotient-constellation admits a raw presentation (classically); equality of two quotient-level constellations is **equivalent** to a family of independent bijective source-star variable renamings between their raw presentations. This is conditional on the bijective α-choice. |
| Example 2.13, Def. 2.16 | SourceStellarExamples | Independent positive and negative dual-colour fixtures, a one-vertex diagram, and a connected two-edge fan: the source ray-link graph is simple yet one ray is reused. This formally falsifies the identification of source simplicity with ray-injectivity. |

## Source-α ambiguity (new checked counterexample)

The paper's Notation 2.4 defines a renaming as a variable-to-variable
substitution and then calls stars α-equivalent when *there exists*
a renaming from one star to another. The definition does not explicitly
say "bijective". Under the literal unrestricted-function interpretation,
this **is not a symmetric relation**, as the Lean theorem
`SourceStellarAlphaAudit.oneWayRenaming_not_symmetric` proves:

- `[X₀,X₁]` can be renamed to `[X₀,X₀]`;
- `[X₀,X₀]` cannot be renamed to `[X₀,X₁]`.

Therefore the paper's wording requires an interpretation or correction
before its Convention 2.5 can literally define a quotient by an
equivalence relation. `VariablePermutation` currently encodes the
**bijective interpretation** and has a proven equivalence relation,
but this choice must be marked as an explicit source reconciliation,
not silently asserted to follow from Notation 2.4.

## Missing obligations — do not hide them behind wrappers

1. Combine the **proved fixed-presentation graph-isomorphism quotient**, the **proved arbitrary bijective presentation equivalence theorem**, and the **proved diagram-class renaming map** into a single diagram identity defined over an actual quotient-level constellation. This requires explicitly specifying the equivariant quotient / groupoid structure rather than choosing an arbitrary representative and calling it canonical. The paper's broader renaming ambiguity remains unresolved.
2. Specify the source extension preorder, free rays and maximality/saturation (Definitions 2.18–2.20); prove it is a preorder and test genuine cyclic/non-injective diagrams.
3. Define source equations, scoped substitutions, fusion and actualisation (Definitions 2.21–2.25) and their nontrivial correspondence.
4. Define execution from correct saturated source diagrams and quantify its output/witness identity and multiplicities (Definitions 2.26–2.29).
5. Independently define MLL proof structures, vehicles and cut reduction and establish source-to-implementation simulation.
6. Reconcile later Eng/Girard alternatives, notably the meaning of ray links and variable α-equivalence.

## Merge gate

Do not present a green Lean build as adequacy. Before a stable API: complete the **combined** canonical source-diagram identity across graph isomorphism and arbitrary representatives of the chosen α-quotient (each ingredient separately now has certified lemmas); reconcile the paper's renaming convention; prove the source extension/saturation and fusion/actualisation theorems; reproduce nontrivial published diagram/execution examples; and establish a genuine source-to-executable correspondence theorem for an explicitly restricted fragment. The bijective representative-transport lemma is **proved**, but none of those broader gates follows from it. Existing Lean results are potential implementation lemmas, not the definitions of mathematical execution.
