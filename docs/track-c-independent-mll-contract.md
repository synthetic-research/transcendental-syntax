# Track C — Independent MLL reference and translation contract

**Authority:** [#58](https://github.com/synthetic-research/transcendental-syntax/issues/58) Gate C1–C2; [#63](https://github.com/synthetic-research/transcendental-syntax/issues/63).  
**Primary source:** Eng–Seiller, *Multiplicative Linear Logic from a Resolution-Based Tile System*, arXiv:2207.08465v1, §§4.1–4.3.

This is a source-separated research contract, not a claim that the translations below already exist in Lean.

## C1: what is defined independently

- `IndependentMLL.lean` specifies formula constructors, involutive De Morgan duality, one-sided sequents and MLL/MIX derivations.
- `IndependentMLLProofNet.lean` specifies occurrence-indexed labelled proof structures, link well-formedness, external conclusion occurrences and the finite switching graph.
- The model checks MLL switchings as connected trees and MLL+MIX switchings as forests. These criteria reflect ES2022 Theorems 4.25–4.26 and Definition 4.23; our `WellFormed` includes an explicit selected labelling rather than proving existence of some labelling for an arbitrary unlabelled structure.
- `CutStep` represents local reductions. Its atomic case currently covers *two axiom conclusions joined by a cut*, a strict subcase of ES2022 §4.2's general ax/cut relocation (which can connect an axiom conclusion to a vertex introduced by another link). Its multiplicative case rewires a principal tensor/par cut to the paired premise cuts.
- A verified C1 fixture is not an unrestricted correctness-preservation theorem. No stellar modules are imported.

**C1 calibration requirements:**
1. MLL and MIX should both accept a well-formed connected tensor net.
2. MIX should accept disconnected independent axioms and MLL should reject them.
3. An atomic cut and its reduction should have an explicit reduction witness and equal external conclusions.
4. A well-formed cyclic switching should be rejected by both criteria.
5. A genuine tensor/par cut should reduce to two premise cuts, preserving the ordered external conclusion occurrences and formulas.
6. All reduction constructors should require an independently well-formed source proof structure.

These are **test obligations**, not a new general cut-preservation theorem. Track current verification and commits in #63 / PR #65 rather than maintaining a competing status ledger here.

## C2 has *two* distinct source translation targets

These must not be silently folded into one generic `Translate` function.

### C2a. Computational content — ES2022 Definition 4.17, Lemma 4.18, Theorem 4.19

For a well-labelled MLL+MIX **proof net** `R` with a cut-free normal form `S`, ES2022 Theorem 4.19 states:

`Ex(Φ_comp(R)) = Φ_ax(S)`.

Here the *vehicle* `Φ_ax` comes from axiom links and the cut constellation comes from cut links; addresses (Definitions 4.9–4.11) must distinguish atom occurrences and their left/right paths. The theorem is about **execution of the computational constellation**, not syntactic equality between two translations and not merely equality of cut-free conclusion sequents.

**First source-shaped bridge:** `IndependentMLLAddress.lean` computes the cut-free conclusion and left/right route of each live atomic occurrence, using a finite fuel budget derived solely from the intrinsic heights of all formula labels. `IndependentMLLAddressRank.lean` proves `atomAddress_exists_of_wellFormed` for every live atom of any structure satisfying the existing source-side `WellFormed` check: no topological ordering on occurrence indices and no Danos–Regnier correctness assumption is needed. The source-side address is unique as a result of the deterministic traversal, and the abstract `p_c(path(X))` encoding is reversible. `IndependentMLLVehicle.lean` constructs an indexed list of +c axiom stars and -c cut stars, matching the outer shape of Definition 4.17. The Lean theorems `axiomVehicle_exists_of_wellFormed` and `computationalContent_complete_of_wellFormed` now prove that these symbolic lists are total for independently well-formed structures and retain exactly one star position per axiom or cut link, including repeated equal-valued stars. `IndependentMLLSourceBridge.lean` now constructs **actual arity-correct `SourceStellar.Term` rays, `RawStar` binary stars and `RawConstellation` source occurrences**. The independent grammar is retained as an auditably separate intermediate representation, not substituted for the target.

**Required Lean obligations** (separately stated before proof):
- **Established:** existence of a single computed address for every live atom in an independently `WellFormed` labelled structure, without any index-ordering assumption; cut-insensitivity and injectivity of the abstract address encoding. **Established:** totality of the full axiom vehicle and of the combined symbolic computational content, with exact axiom-plus-cut link occurrence counts. **Established:** typed computational source reification, existence for every `WellFormed` labelled structure, and exact source-star support: `SourceStellar.Occurs Φ k` iff `k < |Axioms| + |Cuts|`. **Open:** presentation invariance under renumbering/graph isomorphism, injectivity/naturality of the concrete location/path encoding beyond its symbol-allocation convention, and genuine execution/normal-form simulation.
- **Source-typed bridge established:** `SourceStellar.Signature` gives unary signed c, unary location p_v, binary path-composition, and nullary l/r. `PathTerm.toSource` turns a route into l · (r · X), `ComputationalStar.toSource` makes genuine binary indexed source stars, and `sourceComputationalConstellation` retains repeated equal-valued stars at separate Nat indices. Theorem `sourceComputational_support_of_wellFormed` proves the exact contiguous source support. **Open:** the objective *execution contract*, especially source matchability/unification and the ray-injective admissibility or explicit repair/restriction from #30/#58.
- **C2 matching calibration (submitted for Lean verification):** `IndependentMLLSourceMatching.lean` tests the true `SourceStellar.Dual` relation, including independent even/odd variable freshening: positive axiom paths match negative root cuts at the same location, whereas different rigid location symbols cannot be unified under a common substitution. The proposed iff theorem classifies one-ray path/root-cut matching by equality of the formula-occurrence location. **Crucial non-uniqueness:** both `p_v(l · X)` and `p_v(r · X)` can separately match `p_v(X)`. This is expected for a tensor/par principal but prevents us from inferring a deterministic or admissible *joint* diagram just from individual `Dual` judgments. The earlier root-only matching and distinct occurrence scoping lemmas are Lean-checked at `443a0c9e`; the arbitrary path, mismatch and branching lemmas are not yet certified while newer CI jobs remain queued.
- Prove a one-step simulation for independently specified `CutStep` (begin with tensor/par and atomic redexes) under explicit source well-formedness and certified-diagram assumptions. Matching witnesses alone are inadequate: show simultaneous equation satisfiability, ray-port incidence injectivity and correct residual multiplicity.
- Only then seek the normal-form simulation theorem, preserving the chosen execution-output carrier from Track B (#62). Do **not** identify equal-valued residual stars with equal execution occurrences by fiat.

**Boundary tests:** the positive cut examples in this PR; ES2022 Example 4.20; ES2022 Example 4.21 as a negative source witness. Our current axiom-only reduction is not yet enough for the general §4.2 simulation.

**C2 joint-diagram calibration (implementation submitted, not yet Lean verified):** `IndependentMLLJointDiagram.lean` now constructs two explicit computational source stars, two indexed parallel dependency edges, a connected graph and distinct positive/negative ray ports. Its `rayInjective` goal establishes the stronger 2020-style port-use uniqueness, and `jointEquationsSolvable` supplies *one common scoped substitution* for both edge equations, implying `correct2022` for the displayed diagram. The fixture is **not** asserted to be the translation of a full well-formed MLL proof net; no global proof-net adequacy, reduction or source execution follows merely from this positive calibration. The existing matching proof `a9c1558d` also awaits queued CI. Once the diagram itself checks, next require a map from a specific `CutStep` redex to a concrete labelled diagram in its actual `sourceComputational?` constellation and prove a residual step relation in Track B's objective execution carrier.

**Switching-correct atomic-cut source gate:** `Calibration/IndependentMLLValidCutDiagram.lean` now supplies a separate *positive* control over `Examples.axiomCut`, which is independently `CorrectMLL`, unlike the cyclic two-edge calibration. Its source translation is exactly two indexed +c axiom stars and one -c cut star; a connected three-vertex, two-edge source diagram joins the cut's two distinct ray ports to their corresponding axiom occurrences. `jointEquationsSolvable` provides one shared scoped substitution for both source equations, establishing `correct2022`. `independentAtomicCutSourceGate` packages source MLL correctness, an actual `CutStep`, exact input and reduct reification, this source diagram's correctness, and equality of the two remaining raw ray values with the independently translated axiom reduct. **Unproved:** saturation/maximality, principal MGU, source fusion/actualisation, the execution output (including multiplicity/witness identity), and ES2022 Theorem 4.19. These raw-ray equalities must not be substituted for the execution-equality claim.

**C2 atomic source interface and saturation boundary (2026-10-20).** The valid-cut fixture now also proves `rayInjective` under the stronger source incidence contract; `firstFreePort` and `secondFreePort` certify that the two surviving axioms are *distinct free port occurrences*, not merely equal-valued terms. `firstWitness`/`secondWitness` package indexed raw-ray lookups and incident-port exclusion. For any source whole-diagram principal solution `u`, `actualisationFirst` and `actualisationSecond` identify the corresponding witness-indexed actualisations with `u` applied to the matching rays of the **independently translated** reduct, retaining distinct diagram-vertex scopes. `witnessedPrincipalResiduals` gives one common principal solution for both under the explicitly supplied `ScopedEquation.SingleEquationMGUExists` contract. Importantly, `Calibration` cannot import the separately certified `BinaryUnifierCorrespondence` bridge; eliminating that hypothesis belongs at an architecturally authorized bridge layer rather than silently breaking import boundaries.

**Negative source-selection result.** `notPermissivelySaturated` proves that this correct, connected 2-edge source diagram is *not* `StructurallySaturated` in the unrestricted permissive extension class, by the previously verified fresh-target-copy construction. `atomicCutSourceBoundary` records the simultaneous facts: correct source equations, ray-injective incidence, two free witnesses, and failure of permissive structural maximality. This is **not** a contradiction of cut simulation under an appropriately specified *restricted* saturated-execution semantics; it shows that permissive structural maximality cannot be inserted unqualified into the proof. Outstanding: an exhaustive classification of free ray occurrences, an admissible selected saturated diagram, principal actualisation without an external MGU assumption at this calibration boundary, and equality of execution outputs/witness multiplicity with the reduct translation.

**Exhaustive free-port and principal-actualisation census (verified 2026-10-20).** The theorem `freePort_iff` in `Calibration/IndependentMLLValidCutDiagram.lean` proves over **all** `RayPort graph` positions (not just those listed by the two examples): `FreePort δ p ↔ p = ⟨0,1⟩ ∨ p = ⟨1,1⟩`. The proof first bounds available positions to the binary arity of all three translated source stars, then eliminates every other occurrence by its indexed dependency-edge incidence. Together with `residualPortsDistinct`, the source diagram has **exactly two free ray-occurrence identities**. The stronger `actualisationCensus` establishes that, for every principal whole-diagram solution `u` and **every** free-port subtype index, the resulting indexed actualisation equals `u` applied to the corresponding ray of the independently translated atomic-cut reduct; one common `u` handles both sides. This is genuine exhaustivity of the **free-ray actualisation family of the displayed diagram**, not a proof that full source execution selects this diagram, excludes other diagrams, or produces a single residual star with multiplicity one. Source-principal solution existence in this calibration remains explicitly conditional on `SingleEquationMGUExists`; the separately certified bridge may discharge it only in an authorized layer. The concurrent upstream contraction/ownership simplification was subsequently integrated without restoring removed operational modules.

**Joint-variable coherence (Lean checked):** `allSolutionsShareRoot` proves that *every* substitution satisfying both indexed underlying equations of the valid atomic cut has the same image for local root variable `X₀` of the first axiom and `X₁` of the second axiom (each equated through the cut vertex `X₂`). Together with `actualisationCensus`, this is stronger than mere coincidence of two raw residual rays: the entire displayed principal-actualisation family has precisely the two reduct-ray occurrence origins **and a shared instantiated root variable**. It is still not a theorem equating source execution outputs with the independently translated one-star normal form; that requires an admissible saturated-selection theorem, actual fusion/output formation, and multiplicity/witness equivalence in the chosen execution carrier.

**Restricted-saturation frontier: polarity, orientation and independent α-renaming (2026-10-20).** The source matching module now proves `positive_positive_not_dual` for arbitrary addresses (the opposite operation in `Dual` leaves incompatible rigid signed heads) and `mismatched_locations_not_dual_reversed` for a negative ray on the left and positive ray on the right. Combined with the existing forward rigid-location obstruction, `freeCannotMatchCanonicalCatalog` exhaustively rules out **both edge orientations** between either free axiom ray at location 1/3 and every one of the **six indexed rays** of the three-star input catalogue. `freeCannotMatchRenamedCatalog` transports these non-Dual facts along arbitrary *independent bijective variable permutations* of the two involved star terms, using `dual_rename_iff`. `renamedCatalogRayInventory` checks that the full ray inventory of each renamed source star has precisely the expected two renamed terms and unchanged occurrence indices. These are necessary source-semantic grounds for sealing the two free ports, not just graph-count tests. **Remaining before `RayInjectiveSaturated`:** connect arbitrary quotient-level raw representatives and arbitrary `DiagramEmbedding` extension edges to the renamed catalogue by witnessed indexed-ray transport; then prove the `RayInjectiveIncidenceSealed` premise and invoke `rayInjective_sealed_implies_saturated`. No maximality or full execution-output theorem is claimed in this calibration.

### C2b. Correctness test — ES2022 Definition 4.27 and Theorem 4.31

For a proof structure `S` with conclusion occurrences `v₁,…,vₙ`, the source criterion says `S` is MLL-certifiable iff, **for every switching** `φ`,

`Ex(+t.Φ_ax(S) ⊎ Φ_test(S,φ)) = [p_v₁(X), …, p_vₙ(X)]`.

This requires a *different constellation*: a testing component selected by the switching and a colour shift of the vehicle. The right-hand side is **one star** with the individual conclusion positions, not an unordered set of output values.

**Required Lean obligations:**
- Construct the switch-selected test constellation from our independent graph, preserving par choice and conclusion occurrences.
- Prove a correspondence between the switching hypergraph and the stellar dependency graph (source Lemma 4.28, suitably restricted), without defining independent MLL correctness through stellar tests.
- Show equivalence between the independent tree test and the **full execution observation**, not merely the presence of an admissible finite diagram.
- Negative calibration must distinguish nonconnected MIX-but-not-MLL switchings from cyclic ones, including possible extra output occurrences/infinite execution.

### What must remain separate

1. `WellFormed` with a chosen formula labelling vs ES2022 `MLL-certifiable`, which existentially quantifies labellings for an unlabelled proof structure.
2. MLL connected-tree correctness vs MLL+MIX acyclic-forest correctness.
3. Graph switching correctness vs successful stellar execution under its chosen source contract.
4. Cut-reduction witnesses vs arbitrary derivation schedules and execution witness equivalence.
5. Objective MLL correspondence vs subjective-colour/hyperexecution, which is explicitly outside this gate.

## C1 acceptance and CI discipline

C1 exit requires independent Lean-checked proof structures, switchings, a genuine nontrivial cut fixture, an invalid switching, and a separate translation obligation. This note specifies the latter.

A passing Lean build validates the *actual statements in the code*; it does not certify source equality, completeness of the reduction relation, a general cut-correctness preservation theorem, or any C2 correspondence.

This document is a shared gate contract. Apply the #58 PR review and CI gates before treating the independently defined reference as a completed calibration. C2 implementation must not change Track A's operational calculus or Track B's witness equivalence in parallel.
