import TranscendentalSyntax.ExecutionLinkPaths
import TranscendentalSyntax.LocatedSwitchingConnectivity
import TranscendentalSyntax.LocatedSwitchingTests

/-!
# The localised stellar model: rays, the universe and relative orthogonality

The localised stellar model ((V0) in #58, C3) interprets MLL formulas by behaviours taken relative
to the location of each formula. This module carries its rays, its universe at a location, its
orthogonality and its negation, and the universe-level half of its independence from the selection
of colours. `LocalisedStellar.Interpretation` builds the basis, the connectives and the sequents on
them, `LocalisedStellar.Representation` fixes the vehicles of proof nets and relocates the model,
`LocalisedStellar.Atoms` recovers atomic typing at the axiom, `LocalisedStellar.TestFrames` holds
the frames of the soundness proof, `LocalisedStellar.Interface` gives the interfaces of the
soundness proof, `LocalisedStellar.FormulaInterfaces` gives the `⅋` step and the interfaces of every
formula, `LocalisedStellar.StarPartitions` gives the star partitions of the soundness proof,
`LocalisedStellar.Soundness` proves cut-free soundness, with identity as a corollary in
`LocalisedStellar.Identity`, `LocalisedStellar.Completeness` proves completeness for polarised
linking vehicles, `LocalisedStellar.TestNormalForms` gives the normal forms of tests and the tree of
a member–test union, `LocalisedStellar.BalancedCompleteness` proves completeness on balanced
sequents, with its counterexample on an unbalanced one, `LocalisedStellar.Associativity` gives the
associativity boundary, `LocalisedStellar.Cut` gives cut for proof vehicles, its boundary and the
axiom–cut step as two wire fusions, `LocalisedStellar.SourceUniverse` checks Def 5.14 in the model
and shows where its constructions fail outside its universe, `LocalisedStellar.Placements` gives the
order of a placement and a placement of one formula, `LocalisedStellar.SequentMembers` and
`LocalisedStellar.SequentStarPartitions` give the rays, the links with tests and the star partitions
of the members of sequents, `LocalisedStellar.SignedSides` gives the acyclicity of unions without
duality, `LocalisedStellar.Coverage` proves that the members of a cut cover its leaves,
`LocalisedStellar.OneClassTrees` gives one-class trees, `LocalisedStellar.SiteColours` gives the
colours of a set of sites, `LocalisedStellar.ForestContraction` and
`LocalisedStellar.UnionContraction` contract a solvable forest, alone and beside a context,
`LocalisedStellar.ForestExecution` proves that this keeps one class and brings it back,
`LocalisedStellar.Freezing` gives the freezing of the rays at a set of sites,
`LocalisedStellar.ConnectivityLifting`, `LocalisedStellar.SelectionIndependence` and
`LocalisedStellar.ContractionStages` give connectivity, the choice of the selection and stages along
a contraction, `LocalisedStellar.FrozenContraction` gives members and tests across a frozen
contraction, `LocalisedStellar.PartitionGluing` and `LocalisedStellar.PartitionRelocation` glue and
move partitions, `LocalisedStellar.Bracketings` gives the bracketings of a placement and their
iterated pars, `LocalisedStellar.SubtreeExchange` and `LocalisedStellar.BracketingRelocation`
relocate a formula onto a bracketing, `LocalisedStellar.IteratedPars` gives the tests of iterated
pars, `LocalisedStellar.PlacementTrees` the tree of a member and a test of a sequent,
`LocalisedStellar.BlockDecomposition` proves that a placement is the iterated par of every
bracketing of it, `LocalisedStellar.FormulaAssociativity` proves that the connectives are
associative on formulas, `LocalisedStellar.CutPartitions` composes the partitions of a cut,
`LocalisedStellar.CutTrees` gives the tree of two members cut against each other and a test,
`LocalisedStellar.CutLinks` the links of a cut, `LocalisedStellar.FrozenCut` proves that the frozen
cut of two members is a member, `LocalisedStellar.ContractionLocality` and
`LocalisedStellar.CutCoherence` give the locality of the contraction and the coherence of two frozen
cuts, `LocalisedStellar.TwoCutTrees` gives the tree of two cuts and a test,
`LocalisedStellar.TwoCuts` the closure and the coherence of two cuts of members,
`LocalisedStellar.PlacementRelocation` relocates a placement, `LocalisedStellar.CutWirings` proves
that the wiring of a cut is a member, `LocalisedStellar.WiredCut` gives the cut through the wiring,
its closure and its associativity, `LocalisedStellar.ContractionNaturality` and
`LocalisedStellar.ContractionRelocation` the contraction under maps of the rays and relocations,
`LocalisedStellar.PlainSiteEquivalence` the equality up to the sites of plain rays,
`LocalisedStellar.CutRelocation` and `LocalisedStellar.AddressIndependence` what a relocation does
to the cuts and their independence of the addresses, `LocalisedStellar.SemicategoryLaws` the laws of
the composition of two-formula members, `LocalisedStellar.EmptySequent` the members of the empty
sequent, `LocalisedStellar.FrozenWires` what the equivalences keep and the frozen cuts of lists of
wires, `LocalisedStellar.IdentityFailures`, `LocalisedStellar.AddressDependence` and
`LocalisedStellar.ContractionCounterexamples` the boundary of these: the identity laws that fail,
the dependence on the addresses up to presentation, and the hypotheses of the contraction theorems
that cannot be dropped, `LocalisedStellar.CanonicalIdentity` the canonical identity,
`LocalisedStellar.CutArrows` arrows and the commutativity of the cut,
`LocalisedStellar.ExternalCoverage` the rays that a cut keeps and the coverage of a composite,
`LocalisedStellar.Admissibility` the admissible morphisms and arrows, closed under composition,
`LocalisedStellar.WiringRelocation` the cut of an admissible member with the wiring,
`LocalisedStellar.UnitLaws` the unit laws, exactly at the admissible entries,
`LocalisedStellar.IdentityCriterion` which objects have identities, `LocalisedStellar.LawRecords`
the records of the laws of a category, of a duality, of a retraction and of a map of arrows,
`LocalisedStellar.AdmissibleCategory` the category of the admissible morphisms,
`LocalisedStellar.MorphismDuality` the duality of morphisms, `LocalisedStellar.ParRule` the par
rule, `LocalisedStellar.TensorRule` the tensor rule, `LocalisedStellar.EtaExpandedCut` the
η-expanded cut at a tensor, `LocalisedStellar.TensorParStep` the tensor/par step and the cuts of
unions, `LocalisedStellar.CyclicOperadLaws` the records of the laws of a coloured cyclic operad,
`LocalisedStellar.ArrowLaws` the laws of the cut for arrows in contexts,
`LocalisedStellar.ArrowOperad` the arrows as a coloured cyclic operad,
`LocalisedStellar.ArrowTensor` the tensor and the cotensor of arrows,
`LocalisedStellar.StarPolycategoryLaws` the records of Shulman's Definition 7.2 for right-sided
sequents, `LocalisedStellar.CutNamings` the namings of a composite's entries,
`LocalisedStellar.ArrowStarPolycategory` the arrows as Shulman's `∗`-polycategory,
`LocalisedStellar.ArrowNormalisation` the normalisation of arrows,
`LocalisedStellar.StructuralNormalisation` its structural form at an entry, without execution,
`LocalisedStellar.NormalisationLaws` its laws on the connectives and its kernel,
`LocalisedStellar.PendantStars` the contraction beside pendant stars, `LocalisedStellar.RawCut` the
raw cut as the wired cut, for all members,
`LocalisedStellar.MorphismRetraction` the retraction of morphisms, `LocalisedStellar.CutDerivations`
the derivations with cut as members, `LocalisedStellar.CutDerivationVehicles` their vehicles,
`LocalisedStellar.CutReductions` the cut reductions, `LocalisedStellar.CutDerivationImage` which
members are interpretations of derivations, `LocalisedStellar.DefinableConditions` the three
conditions of definability, `LocalisedStellar.DefinableArrows` the definable arrows,
`LocalisedStellar.CorrectLinkings` and `LocalisedStellar.DefinableArrowClasses` the correct linkings
and the definable arrows up to the equality, `LocalisedStellar.PlainRayErasure` the erasure of plain
rays, `LocalisedStellar.ErasureCongruence` the equality up to them and its congruences,
`LocalisedStellar.PaddedVehicle` and `LocalisedStellar.UnsharedVehicle` admissible members that
are not definable, `LocalisedStellar.FusedWires` another, `LocalisedStellar.MemberCount` the count
of the stars of a member, `LocalisedStellar.VariablePairing` the definable arrows by that count,
`LocalisedStellar.ColourTests` the tests with coloured leaves, `LocalisedStellar.SignTest` one test
for definability up to erasure, `LocalisedStellar.DefinabilityBehaviour` its members and their
biorthogonal, `LocalisedStellar.AdmissibilityTests` the admissible arrows that no tests cut out,
`LocalisedStellar.SignTestedCut` the closure of the sign-tested members under cut,
`LocalisedStellar.DefectGrading` the defect and the sign-tested members by degree,
`LocalisedStellar.GradedStarPolycategory` the sign-tested arrows as a graded `∗`-polycategory,
`LocalisedStellar.VariableMembers` the sign-tested members by their variables,
`LocalisedStellar.ErasedArrowClasses` the sign-tested arrows up to `~E` and degree `0`,
`LocalisedStellar.Recognition` a recogniser of definability up to erasure,
`LocalisedStellar.RecognitionAt` the recogniser at every apart placement,
`LocalisedStellar.NormalisationKernel` the kernel of the normalisation,
`LocalisedStellar.KernelRepresentability` the tensor and the cotensor up to that kernel,
`LocalisedStellar.KernelStarPolycategory` all arrows up to it as a `∗`-polycategory,
`LocalisedStellar.GeneralisedAxiomSyntax` the syntax of the calculus G of generalised axioms,
`LocalisedStellar.GeneralisedAxioms` its degree, MLL in it and its stellar interpretation,
`LocalisedStellar.GeneralisedAxiomProvability` what G proves,
`LocalisedStellar.GExchangeWords` G's exchanges at any position, their words and the cut-form,
`LocalisedStellar.GCutReductions` the atomic merge and G's thirteen cut reductions,
`LocalisedStellar.GCutElimination` weak normalisation of G,
`LocalisedStellar.GNets` correct G-nets and the representation theorem,
`LocalisedStellar.GNetStarPolycategory` the G-nets up to `~E` as a `∗`-polycategory,
`LocalisedStellar.BlockFusion` the fused blocks of the wired cut, `LocalisedStellar.GNetFusion`
those of the composite of two G-nets, `LocalisedStellar.GDerivationBlocks` the net of a
G-derivation, `LocalisedStellar.StaticFusion` static fusion of blocks,
`LocalisedStellar.StaticFusionLaws` its laws, `LocalisedStellar.GStaticNetsWithCuts` the static
net of a G-derivation with cuts, preserved by the cut reductions, `LocalisedStellar.AxiomStars` the
stars of a G-derivation's axioms and the interpretation, `LocalisedStellar.DerivationNets` the
stars presenting the net and the interpretation as the net, `LocalisedStellar.GCellDerivations`
G's cells and G-derivations as cell derivations, `LocalisedStellar.GNetCells` G-shaped
constellations and their cell nets, `LocalisedStellar.SwitchingWitnesses` condition (e) against
the switchings of a placement, `LocalisedStellar.SwitchingComponents` switching partitions as
layer 2's components,
`LocalisedStellar.GSequentialisation` every correct G-net as the net of a cut-free G-derivation,
`LocalisedStellar.GProofIdentity` A2's kernel for G, by the generic moves and G's decoration
moves, `LocalisedStellar.GNetConditions` the conditions of a G-net up to presentation and
condition (e), `LocalisedStellar.GStaticCorrectness` the static correctness of G-nets,
`LocalisedStellar.GNetStaticComposition` static composition of G-nets,
`LocalisedStellar.GNetCompositionLaws` its laws, the G-nets up to presentation as a
`∗`-polycategory with units, `LocalisedStellar.GDerivationComposition` composition on
G-derivations by cut elimination, isomorphic to it, `LocalisedStellar.CompositionExecution` static
fusion presenting the execution of the cut, `LocalisedStellar.CompositionAgreement` the agreement
of static composition with execution, `LocalisedStellar.LinearSector` the linear members,
`LocalisedStellar.LinearTests` the colour trees and the linear members cut out by tests,
`LocalisedStellar.LinearCut` the closure of the linear members under the wired cut,
`LocalisedStellar.LinearComposition` composition on the linear G-nets,
`LocalisedStellar.LinearPairings` the pairings of linear members and the fibres of the forgetful
map, `LocalisedStellar.LinearCalculus` the calculus G_lin of linear generalised axioms,
`LocalisedStellar.ErasedSeparation` the completeness of `~E` on the sign-tested sector,
`LocalisedStellar.NegParArrows` Lemma S, the shape of the admissible arrows between negative
`⅋`-products, `LocalisedStellar.CarrableTransfer` the transfer of universal properties along
fully faithful functors, `LocalisedStellar.ComonoidCategory` the commutative `⅋`-comonoids of an
abstract `∗`-polycategory and their morphisms, `LocalisedStellar.FoxTheorem` Fox's theorem and
Theorem T there, with a cotensor, `LocalisedStellar.TermCategory`,
`LocalisedStellar.TermCategoryCarrable` and `LocalisedStellar.TermCategoryZero` R00's term
category Fam_×(M), its carrable maps and its formal empty object,
`LocalisedStellar.AdmissibleSeparation` Theorem D2, the pass/fail separation of admissible-shaped
constellations, with its terms, its shape and its hub tests in `LocalisedStellar.InstanceTerms`,
`LocalisedStellar.AdmissibleShape` and `LocalisedStellar.HubTests`,
`LocalisedStellar.ReusableObjects` the reusable objects, D4's forward direction: the canonical
copy and discard make a negative `⅋`-product a commutative `⅋`-comonoid,
`LocalisedStellar.ReusableUniqueness` Theorem D4: a formula carries one counit law and
cocommutativity up to `~E`, or a commutative `⅋`-comonoid in 𝐀 up to `~ps`, exactly when it is a
negative `⅋`-product, the structure being then the canonical one, up to `~E` in the first case and
up to `~ps` in the second, with D4's converse in `LocalisedStellar.ReusableShape` and
`LocalisedStellar.ReusablePayloads`,
`LocalisedStellar.ComonoidCategoryData` the category `C` of commutative `⅋`-comonoids of an
abstract `∗`-polycategory as `CategoryData`, with Fox's theorem as a product there,
`LocalisedStellar.AdmissibleCotensor` R00's admissible arrows as a `∗`-polycategory with a cotensor,
and Fox's theorem in R00's `C`, `LocalisedStellar.NoTerminal` Theorem T in R00: the full
subcategory of R00's `C` on any class of its objects closed under Fox's `⅋` has no terminal object,
`LocalisedStellar.ReusableComonoids` the reusable objects of R00's `C`, with Fox's products and
Theorem T on them, and every object on a negative `⅋`-product the canonical one, by D4,
`LocalisedStellar.TypedTerms` K3's term level, the typed unary terms `M(i, i′)` and Lemma M, as
K3's names for R00's term category, `LocalisedStellar.TermCategoryLists` K3's list view `FamHom` of
that term category, identified with its canonical presentation, `LocalisedStellar.TypedArrows`
K3's unary arrows `h_t`: Lemma M in the model, their classes `F(t)`, and Lemma S at the literals,
`LocalisedStellar.OneStarCut` the one-star composite, the wired cut at a negative literal of two
one-star members with one link, `LocalisedStellar.UnaryComposites` K3 on the literals: the comonoid
morphisms `Yᵢ → Yᵢ′` of R00's `C` are the classes of the typed unary terms, by a bijection on each
hom-set that preserves identities and composition,
`LocalisedStellar.MultiCut` the multi-link composite, the wired cut at a negative `⅋`-product, one
link per leaf, of two constellations whose stars hold at most one cut ray each,
`LocalisedStellar.FamilyProducts` the products of literals in R00's `C` and K3 for one input: the
comonoid morphisms `Yᵢ → famObj (j :: l)` are the tuples of typed unary terms, by a bijection on
each hom-set, pointwise, for nonempty families,
`LocalisedStellar.Decomposition` K3's decomposition: every comonoid morphism `famObj (i :: l) → Y_γ`
is `F(t) ∘ π_j` for exactly one input `j` and one typed unary term `t`, by a bijection on each
hom-set, pointwise, `LocalisedStellar.FamilyFunctor` K3 for every nonempty family: `famF` is a
bijection on each hom-set between nonempty families that preserves identities and composition, a
fully faithful functor into R00's `C`, not an equivalence,
`LocalisedStellar.GeneralMultiCut` the multi-link composite with several cut rays per star, the
stars of the first constellation holding the cut rays of any number of leaves,
`LocalisedStellar.ExplicitRepresentative` K3's explicit representative: `famF f` is the class of
one constellation, one star for each input leaf carrying its outputs, proved admissible and
identified, not assumed,
`LocalisedStellar.TermCategoryBridge` the bridge from R00's term category to `C`: F3.4, F3.7 and
F3.6 without the formal `0`, carried to `C` through K3, and K3 as one equivalence theorem: `famF`,
with `(i, l) ↦ famObj (i :: l)` on the nonempty families, is fully faithful and essentially
surjective onto R00's `C`, given as a conjunction,
`LocalisedStellar.NoBinaryProducts` Q's Theorem 1, no self-products in the sign-tested sector, hence
no category-wide binary products, `LocalisedStellar.UniformDuplicator` Theorem N2: a duplicator
with at most one site ray at each site duplicates separately at most one admissible member up to
`~E`, and in general, if it has bounded support and duplicates separately one admissible member
`a` with at most one partner in its union with `a`, every admissible member it duplicates
separately is `~E` to `a`; with its tools in `LocalisedStellar.ErasedMatching`,
`LocalisedStellar.ErasedStarSites` and `LocalisedStellar.DuplicatorLinks`, and
`LocalisedStellar.CutDerivationExamples`,
`LocalisedStellar.Examples`, `LocalisedStellar.AtomsExamples`, `LocalisedStellar.SoundnessExamples`,
`LocalisedStellar.CompletenessExamples`, `LocalisedStellar.BalancedCompletenessExamples`,
`LocalisedStellar.AssociativityExamples`, `LocalisedStellar.CutExamples` and
`LocalisedStellar.SourceUniverseExamples` exercise them.

**An experimental alternative.** The model is an experimental alternative in the blueprint's
sense (role X): it introduces semantics that the sources do not define, under the hypotheses
H1–H4 below, and its results are stated in terms of it. The role records its relationship to
the sources, not its maturity: a formally proved experimental alternative is still a mathematical
result. (c), the located one-class reconstruction of `LocatedOneClass*`, stays the established
reconstruction in the main library.

**Its contract here.**
- Item 1 [H3]. Constellations at stable sites, executed by the library's ray-injective execution
  (ES2022 Def 2.27, reconstructed) and observed by counting correct saturated classes
  (`RawConstellation.SingleClass`, the `⊥^1` reading of thesis §69.4, `OrthogonalOneClasses`).
- Item 2 [H4]. A ray is a site ray `±ℓ(t)` (`siteRay`), `ℓ` a stable site and `t` plain (any
  first-order payload, no colour), or plain padding (`LocatedRay`, `Located`). Two site rays are
  linked exactly when their signs are opposite, their sites agree and their payloads unify with
  their variables kept apart (`dual_siteRay_iff`, `Unifiable`).
- Item 3, its universe-level half. The selection is immaterial: on located constellations every
  selection of the site colours in both polarities (`SelectsSites`), all colours among them
  (ES2022's default, p. 45), gives the links of `selectStable` (`sameLinks_of_selectsSites`), so
  the same universe, orthogonality and negation (`universeFor_eq`, `orthogonalFor_eq`,
  `negFor_eq`). `LocalisedStellar.Interpretation` carries the rest of the model.
- Item 4 [H3, H4]. The universe `𝒰ᵒ_L` (`Universe L`): #292's linear base (`linearBase`: bounded
  support, at most one partner for each ray, finitely many classes), with every ray located at
  `L`.
- Item 5 [H3]. Orthogonality (`Orthogonal L X Y`): `X ⊎ Y` lies in `𝒰ᵒ_L` and has exactly one
  correct saturated class.
- Item 6 [H1]. Negation is relative (`neg L A`): the orthogonal of `A` inside `𝒰ᵒ_L`, with `L` the
  location of the formula negated. It lies inside Def 5.1's `⊥^1` orthogonal among all
  constellations, for every selection of the site colours (`neg_subset_orthogonal`); the converse
  is not claimed.

The basic laws. Invariance under presentation, and monotonicity in `L` (`Universe.of_equiv`,
`Orthogonal.of_equiv`, `neg_of_equiv`); symmetry (`Orthogonal.symm`); closure (`mem_neg_neg`, and
`neg_neg_neg`: `A^⊥⊥⊥ = A^⊥` for `A` inside `𝒰ᵒ_L`); members are objective in the library's sense
(`Universe.objective`, thesis §48.7); one-ray constellations and `∅` lie in the universe
(`oneRay_universe`, `empty_universe`), and so do unions of members at apart sites
(`Universe.union`); two one-ray constellations of opposite signs at one site, with unifiable plain
payloads, are orthogonal (`orthogonal_pair`). Def 5.14 holds at apart sites
(`noLinkAcross_of_apart`, `disjoint_of_apart`) in the library's reading `PreBehaviour.Disjoint`,
no link across, which is stronger than the printed shared-variable condition of Def 3.15.

**The hypotheses and their support.**
- H1, relative orthogonality per formula location, here: motivated by Seiller, *Interaction
  graphs: multiplicatives* (APAL 163(12), 2012; ES2022's [98]), Defs 20–26, which ES2022 §6
  cites. A precedent, not a correspondence: its projects and conducts are not constellations with
  ES2022's execution and class counting. For the model's basis it cannot be dropped in the two
  larger universes tried: with the negations taken in ES2022's universe of all constellations, or
  in the joint universe of the axiom's two sites, Def 5.14 fails at the axiom, and in the joint
  universe the axiom's vehicle is not in the par (`LocalisedStellar.SourceUniverse`). This is not a
  no-go result for other semantics, nor a uniqueness result for relative orthogonality.
- H2, a relocation basis (`LocalisedStellar.Interpretation`, `LocalisedStellar.Representation`):
  supported by the locative tradition, [98] Def 52; it replaces Def 6.1's printed adapter, which
  has no instance in the model's basis (`printed_adapter_fails`, `LocalisedStellar.SourceUniverse`).
- H3, the linear base and one-class counting on ray-injective diagrams, here: new semantic
  restrictions, needing their own justification.
- H4, the site-ray representation, here: an encoding choice; its generalisation to
  address-disciplined colours is open.

**Scope.** A localised, restricted reconstruction of ES2022's multiplicative connective formulas
(Defs 5.15–5.18 and 6.2), with relative orthogonality, a relocation basis and a restricted
execution domain: counting classes, on the library's ray-injective execution, #292's linear base
and stable sites. Not ES2022 as printed, and no equivalence with ES2022's semantics is claimed:
ES2022 takes orthogonals among all constellations (Defs 5.10–5.11), with all colours. Nor is it
(c): the universe of `LocatedOneClass` admits only variable payloads at stable sites, and no
padding.

**Not here.** Soundness and identity, which are in `LocalisedStellar.Soundness` and
`LocalisedStellar.Identity`; completeness for polarised linking vehicles, which is in
`LocalisedStellar.Completeness`; cut for proof vehicles and the counterexample of unrestricted cut,
which are in `LocalisedStellar.Cut`, and the frozen cut of arbitrary members, which is in
`LocalisedStellar.FrozenCut`, and through the wiring in `LocalisedStellar.WiredCut`, the two being
one up to the sites of plain rays (`LocalisedStellar.RawCut`, with `LocalisedStellar.PendantStars`);
the equality of composites and their independence of the addresses, which are in
`LocalisedStellar.PlainSiteEquivalence` and `LocalisedStellar.AddressIndependence`; the boundary of
the frozen cut and its composition, which is in `LocalisedStellar.EmptySequent`,
`LocalisedStellar.IdentityFailures`, `LocalisedStellar.AddressDependence` and
`LocalisedStellar.ContractionCounterexamples`; the canonical identity, the commutativity of the cut,
external coverage, admissibility and the unit laws, which are in
`LocalisedStellar.CanonicalIdentity`, `LocalisedStellar.CutArrows`,
`LocalisedStellar.ExternalCoverage`, `LocalisedStellar.Admissibility`,
`LocalisedStellar.WiringRelocation`, `LocalisedStellar.UnitLaws` and
`LocalisedStellar.IdentityCriterion`; the category of the admissible morphisms and the duality,
which are in `LocalisedStellar.AdmissibleCategory` and `LocalisedStellar.MorphismDuality`, with
their records of laws in `LocalisedStellar.LawRecords`; the multiplicative rules, which are in
`LocalisedStellar.ParRule`, `LocalisedStellar.TensorRule`, `LocalisedStellar.EtaExpandedCut` and
`LocalisedStellar.TensorParStep`; the arrows as a coloured cyclic operad, with the tensor and the
cotensor, which are in `LocalisedStellar.ArrowLaws`, `LocalisedStellar.ArrowOperad` and
`LocalisedStellar.ArrowTensor`, with their records of laws in `LocalisedStellar.CyclicOperadLaws`;
the arrows as Shulman's `∗`-polycategory, for right-sided sequents, which are in
`LocalisedStellar.ArrowStarPolycategory`, with their records in
`LocalisedStellar.StarPolycategoryLaws` and the namings of a composite's entries in
`LocalisedStellar.CutNamings`; the normalisation of arrows, its structural form and the
retraction of morphisms, which are in `LocalisedStellar.ArrowNormalisation`,
`LocalisedStellar.StructuralNormalisation`, `LocalisedStellar.NormalisationLaws` and
`LocalisedStellar.MorphismRetraction`, with the records of a retraction and of a map of arrows in
`LocalisedStellar.LawRecords`; the derivations with cut, their interpretation and the cut
reductions, which are in `LocalisedStellar.CutDerivations`,
`LocalisedStellar.CutDerivationVehicles`, `LocalisedStellar.CutReductions` and
`LocalisedStellar.CutDerivationExamples`; definability and the definable arrows, which are in
`LocalisedStellar.CutDerivationImage`, `LocalisedStellar.DefinableConditions`,
`LocalisedStellar.DefinableArrows`, `LocalisedStellar.CorrectLinkings` and
`LocalisedStellar.DefinableArrowClasses`; the erasure of plain rays, the equality up to them and its
congruences, and admissible members that are not definable, which are in
`LocalisedStellar.PlainRayErasure`, `LocalisedStellar.ErasureCongruence`,
`LocalisedStellar.PaddedVehicle` and `LocalisedStellar.UnsharedVehicle`; the fused-wires star, the
count of the stars of a member and the definable arrows by that count, which are in
`LocalisedStellar.FusedWires`, `LocalisedStellar.MemberCount` and
`LocalisedStellar.VariablePairing`; the colour tests, the sign test and the two behaviour results,
which are in `LocalisedStellar.ColourTests`, `LocalisedStellar.SignTest`,
`LocalisedStellar.DefinabilityBehaviour` and `LocalisedStellar.AdmissibilityTests`; the sign-tested
members, their closure under cut, the defect grading, the graded `∗`-polycategory and the variable
members, which are in `LocalisedStellar.SignTestedCut`, `LocalisedStellar.DefectGrading`,
`LocalisedStellar.GradedStarPolycategory` and `LocalisedStellar.VariableMembers`; the sign-tested
arrows up to `~E`, degree `0` and the correct linkings, which are in
`LocalisedStellar.ErasedArrowClasses`; the recogniser of definability up to erasure, at the root
placement and at every apart placement, which are in `LocalisedStellar.Recognition` and
`LocalisedStellar.RecognitionAt`; the kernel of the normalisation, representability up to it and
all arrows up to it as a `∗`-polycategory, which are in `LocalisedStellar.NormalisationKernel`,
`LocalisedStellar.KernelRepresentability` and `LocalisedStellar.KernelStarPolycategory`; the
calculus G of generalised axioms, its syntax, its stellar interpretation and what it proves, which
are in `LocalisedStellar.GeneralisedAxiomSyntax`, `LocalisedStellar.GeneralisedAxioms` and
`LocalisedStellar.GeneralisedAxiomProvability`; G's exchange words, its cut reductions and its weak
normalisation, which are in `LocalisedStellar.GExchangeWords`, `LocalisedStellar.GCutReductions`
and `LocalisedStellar.GCutElimination`;
correct G-nets, the representation theorem, the G-nets up to `~E` as a `∗`-polycategory, and the
fused blocks of the wired cut and of the composite of two G-nets, which are in
`LocalisedStellar.GNets`, `LocalisedStellar.GNetStarPolycategory`, `LocalisedStellar.BlockFusion`
and `LocalisedStellar.GNetFusion`; the stars of a G-derivation's axioms, the net of a
G-derivation, and the interpretation as both, which are in `LocalisedStellar.GDerivationBlocks`,
`LocalisedStellar.AxiomStars` and `LocalisedStellar.DerivationNets`; static fusion of blocks and its
laws, which are in `LocalisedStellar.StaticFusion` and `LocalisedStellar.StaticFusionLaws`; the
static net of a G-derivation with cuts, its preservation by the cut reductions, and S = C, which are
in `LocalisedStellar.GStaticNetsWithCuts`; G's
cells, G-shaped constellations and their cell nets, the switchings of a placement and layer 2's
components, and the sequentialisation of correct G-nets,
which are in `LocalisedStellar.GCellDerivations`, `LocalisedStellar.GNetCells`,
`LocalisedStellar.SwitchingWitnesses`, `LocalisedStellar.SwitchingComponents` and
`LocalisedStellar.GSequentialisation`; A2's kernel for G, by the generic moves and G's decoration
moves, which is in `LocalisedStellar.GProofIdentity`; the conditions of a G-net up to presentation,
condition (e), and the static correctness of G-nets, with Theorem W, which are in
`LocalisedStellar.GNetConditions` and `LocalisedStellar.GStaticCorrectness`; static composition of
G-nets, with the closure of fusion and relocation and the operations on `NetP`, which are in
`LocalisedStellar.GNetStaticComposition`; the laws of static composition, `NetP` as a
`∗`-polycategory with units, which are in `LocalisedStellar.GNetCompositionLaws`; composition on
G-derivations by cut elimination, the normal forms, and the static isomorphism with `NetP`, which
are in `LocalisedStellar.GDerivationComposition`; static fusion presenting the execution of the cut
(C = E), which is in `LocalisedStellar.CompositionExecution`; the agreement of static composition
with execution, the interpretation of derivations with cuts, `NetP` as `NetE` and composition three
ways, which are in `LocalisedStellar.CompositionAgreement`; the linear sector, with the colour
tests that cut out the linear members, their closure under the wired cut, composition on the
linear G-nets, their pairings and the fibres of the forgetful map, and the calculus G_lin, which
are in `LocalisedStellar.LinearSector`, `LocalisedStellar.LinearTests`,
`LocalisedStellar.LinearCut`, `LocalisedStellar.LinearComposition`,
`LocalisedStellar.LinearPairings` and `LocalisedStellar.LinearCalculus`; the completeness of `~E`
on the sign-tested sector, which is in `LocalisedStellar.ErasedSeparation`; Lemma S, the shape of
the admissible arrows between negative `⅋`-products, which is in `LocalisedStellar.NegParArrows`;
the transfer of universal properties along fully faithful functors, which is in
`LocalisedStellar.CarrableTransfer`; the commutative `⅋`-comonoids of an abstract
`∗`-polycategory, their morphisms and the medial law, and Fox's theorem and Theorem T there, with a
cotensor, which are in `LocalisedStellar.ComonoidCategory` and `LocalisedStellar.FoxTheorem`;
R00's term category Fam_×(M), its carrable maps (F3.4), its formal empty object, the sections of
its maps and the encoding of its arrows by term tuples (F3.6–F3.8), which are in
`LocalisedStellar.TermCategory`, `LocalisedStellar.TermCategoryCarrable` and
`LocalisedStellar.TermCategoryZero`; Theorem D2, the pass/fail separation of admissible-shaped
constellations up to `~E`, which is in `LocalisedStellar.AdmissibleSeparation`, with its terms,
its shape and its hub tests, which are in `LocalisedStellar.InstanceTerms`,
`LocalisedStellar.AdmissibleShape` and `LocalisedStellar.HubTests`; the reusable objects, D4's
forward direction, the canonical copy and discard of a negative `⅋`-product as a commutative
`⅋`-comonoid in 𝐀 up to `~ps`, which are in `LocalisedStellar.ReusableObjects`; Theorem D4, that
a formula carries one counit law and cocommutativity up to `~E`, or a commutative `⅋`-comonoid in
𝐀 up to `~ps`, exactly when it is a negative `⅋`-product, with the structure then unique, up to
`~E` in the first case and up to `~ps` in the second, which is in
`LocalisedStellar.ReusableUniqueness`, with D4's converse, the shape, the payloads and the signs, in
`LocalisedStellar.ReusableShape` and `LocalisedStellar.ReusablePayloads`; the category `C` of
commutative `⅋`-comonoids of an abstract `∗`-polycategory as `CategoryData`, with Fox's theorem as a
product there, which are in `LocalisedStellar.ComonoidCategoryData`; R00's admissible arrows as a
`∗`-polycategory with a cotensor, Fox's theorem in R00's `C`, Theorem T there, that the full
subcategory of `C` on a class of its objects closed under Fox's `⅋` has no terminal object, and the
reusable objects of R00's `C`, which are in `LocalisedStellar.AdmissibleCotensor`,
`LocalisedStellar.NoTerminal` and `LocalisedStellar.ReusableComonoids`; K3's term level, the typed
unary terms `M(i, i′)` with Lemma M, as K3's names for R00's term category, and K3's list view of
that category, identified with its canonical presentation, which are in
`LocalisedStellar.TypedTerms` and `LocalisedStellar.TermCategoryLists`; K3's unary arrows, with
Lemma M in the model and Lemma S at the literals, the one-star composite, and K3 on the literals,
that the comonoid morphisms between literals of R00's `C` are the classes of the typed unary terms,
by a bijection on each hom-set that preserves identities and composition, which are in
`LocalisedStellar.TypedArrows`, `LocalisedStellar.OneStarCut` and
`LocalisedStellar.UnaryComposites`; the multi-link composite, the wired cut at a negative
`⅋`-product, one link per leaf, of two constellations whose stars hold at most one cut ray each,
which is in `LocalisedStellar.MultiCut`; the products of literals in R00's `C` and K3 for one input,
that the comonoid morphisms from a literal to a nonempty family are the tuples of typed unary terms,
by a bijection on each hom-set, pointwise, which are in `LocalisedStellar.FamilyProducts`; K3's
decomposition, that every comonoid morphism from a nonempty family into a literal is `F(t) ∘ π_j`
for exactly one input `j` and one typed unary term `t`, by a bijection on each hom-set, pointwise,
and K3 for every nonempty family, that `famF` is a bijection on each hom-set between nonempty
families that preserves identities and composition, a fully faithful functor into R00's `C`, not
an equivalence, which are in `LocalisedStellar.Decomposition` and `LocalisedStellar.FamilyFunctor`;
the multi-link composite with several cut rays per star, the wired cut at a negative `⅋`-product,
one link per leaf, of two constellations, the stars of the first holding the cut rays of any number
of leaves, which is in `LocalisedStellar.GeneralMultiCut`; K3's explicit representative, that
`famF f` is the class of one constellation with one star for each input leaf, which carries that
leaf's outputs, shown admissible and identified, not assumed, which is in
`LocalisedStellar.ExplicitRepresentative`;
the bridge from R00's term category to `C`, which carries F3.4, F3.7 and F3.6 without the formal
`0` to `C` through K3, and K3 as one equivalence theorem, that `famF`, with
`(i, l) ↦ famObj (i :: l)` on the nonempty families, is a fully faithful and essentially surjective
functor onto R00's `C`, given as a conjunction, which are in `LocalisedStellar.TermCategoryBridge`;
Q's Theorem 1, no
self-products in the sign-tested sector up to `~E`, hence no category-wide binary products, with
its counts, which is in `LocalisedStellar.NoBinaryProducts`; Theorem N2, that a duplicator with at
most one site ray at each site duplicates separately at most one admissible member up to `~E`, and
its general form, relative to one duplicated member with at most one partner in its union, which
are in `LocalisedStellar.UniformDuplicator`, with its tools, `~E` star by star, the sites of stars
up to `~E` and the links of the cut's union, which are in `LocalisedStellar.ErasedMatching`,
`LocalisedStellar.ErasedStarSites` and `LocalisedStellar.DuplicatorLinks`;
completeness on balanced sequents and the unbalanced
completeness failure, which are in
`LocalisedStellar.BalancedCompleteness`; the counterexamples of
associativity on arbitrary behaviours, which are in `LocalisedStellar.Associativity`, and its proof
on formulas, which is in `LocalisedStellar.FormulaAssociativity`; ES2022's own universe, with the
joint universe of the axiom's two sites and Def 5.14 in both readings, which are in
`LocalisedStellar.SourceUniverse`; Def 3.15's readings, which are in the main library's
`SharedVariables`. Statements of the research probes of branch `research/c3-v0-completeness`
(`Probe/V0Objective.lean`, `Probe/V0Experiment.lean`, `Probe/V0ColourSelection.lean`), promoted
under the names here; the probes stay unchanged.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar

open SourceStellar

/-! ## The index numerals of the basis -/

section Index

/-- **The index `i` as a ground numeral**: `r`, `l·r`, `l·(l·r)`, … The basis of
`LocalisedStellar.Interpretation` types the atom `Xᵢ` by the payload `i·X`. -/
def indexTerm : Nat → Term signature
  | 0 => branchTerm .right
  | i + 1 => dot (branchTerm .left) (indexTerm i)

theorem plainTerm_indexTerm : ∀ i, PlainTerm (indexTerm i)
  | 0 => plainTerm_branchTerm _
  | i + 1 => plainTerm_dot (plainTerm_branchTerm _) (plainTerm_indexTerm i)

/-- **The payload `i·X` is plain.** -/
theorem plainTerm_indexX (i : Nat) : PlainTerm (dot (indexTerm i) X) :=
  plainTerm_dot (plainTerm_indexTerm i) plainTerm_X

theorem subst_indexTerm (θ : Nat → Term signature) : ∀ i, Term.subst θ (indexTerm i) = indexTerm i
  | 0 => subst_branchTerm θ _
  | i + 1 => by
      show Term.subst θ (dot _ _) = dot _ _
      rw [subst_dot, subst_branchTerm, subst_indexTerm θ i]

private theorem dot_ne_branchTerm (t u : Term signature) (b : Branch) : dot t u ≠ branchTerm b := by
  intro h
  cases b <;> (unfold dot branchTerm at h; injection h with hh; injection hh with hf; omega)

theorem indexTerm_injective : ∀ {i j : Nat}, indexTerm i = indexTerm j → i = j
  | 0, 0, _ => rfl
  | 0, _ + 1, h => absurd h.symm (dot_ne_branchTerm _ _ _)
  | _ + 1, 0, h => absurd h (dot_ne_branchTerm _ _ _)
  | _ + 1, _ + 1, h => congrArg (· + 1) (indexTerm_injective (dot_inj h).2)

end Index

/-! ## Site rays and their links (item 2, H4) -/

section Rays

/-- **The site ray `±ℓ(t)`**: the colour of the stable site `ℓ`, with the sign `b`, over the payload
`t`. The library's `stableRay b ℓ` is `siteRay b ℓ X` (`stableRay_eq_siteRay`). -/
def siteRay (b : Bool) (ℓ : StableSite) (t : Term signature) : Term signature :=
  colouredBy ℓ.colour ℓ.colour_colourable b t

theorem stableRay_eq_siteRay (b : Bool) (ℓ : StableSite) : stableRay b ℓ = siteRay b ℓ X := rfl

/-- **A site's colour is unary.** -/
theorem arity_site (ℓ : StableSite) : 0 < signature.arity ℓ.colour := by
  rw [arity_of_colourable ℓ.colour_colourable]; exact Nat.one_pos

theorem siteRay_inj {b b' : Bool} {ℓ ℓ' : StableSite} {t t' : Term signature}
    (h : siteRay b ℓ t = siteRay b' ℓ' t') : b = b' ∧ ℓ = ℓ' ∧ t = t' := by
  unfold siteRay colouredBy at h
  injection h with hh ha
  injection hh with hb hc
  have hℓ := StableSite.colour_injective hc
  subst hℓ hb
  exact ⟨rfl, rfl, congrFun (eq_of_heq ha) ⟨0, arity_site ℓ⟩⟩

theorem siteRay_not_plain {b : Bool} {ℓ : StableSite} {t : Term signature} :
    ¬ PlainTerm (siteRay b ℓ t) :=
  fun h => by unfold siteRay colouredBy at h; cases h

/-- **Two payloads unify**, with their variables kept apart: two substitutions, one for each
payload, make them equal. This is the unification that `Dual` asks of two rays, which renames
their variables apart (`dual_siteRay_iff`), not unification by one substitution. -/
def Unifiable (t s : Term signature) : Prop :=
  ∃ α β : Nat → Term signature, Term.subst α t = Term.subst β s

theorem Unifiable.symm {t s : Term signature} (h : Unifiable t s) : Unifiable s t :=
  let ⟨α, β, e⟩ := h; ⟨β, α, e.symm⟩

/-- **The variable unifies with every payload.** -/
theorem unifiable_X (s : Term signature) : Unifiable X s :=
  ⟨fun _ => s, fun x => .var x, by rw [Term.subst_var]; rfl⟩

/-- **`i·X` and `j·X` unify exactly when `i = j`.** -/
theorem unifiable_index_iff (i j : Nat) :
    Unifiable (dot (indexTerm i) X) (dot (indexTerm j) X) ↔ i = j := by
  constructor
  · rintro ⟨α, β, e⟩
    rw [subst_dot, subst_dot, subst_indexTerm, subst_indexTerm] at e
    exact indexTerm_injective (dot_inj e).1
  · rintro rfl
    exact ⟨fun x => .var x, fun x => .var x, rfl⟩

theorem subst_underlying_siteRay (θ : Nat → Term signature) (b : Bool) (ℓ : StableSite)
    {t : Term signature} (ht : PlainTerm t) :
    Term.subst θ (Term.underlying (siteRay b ℓ t)) =
      .app (.plain ℓ.colour) (fun _ => Term.subst θ t) := by
  show Term.app (.plain ℓ.colour) (fun _ => Term.subst θ (Term.underlying t)) = _
  rw [PlainTerm.underlying_eq ht]

theorem subst_siteRay (θ : Nat → Term signature) (b : Bool) (ℓ : StableSite) (t : Term signature) :
    Term.subst θ (siteRay b ℓ t) = siteRay b ℓ (Term.subst θ t) := rfl

/-- **`±ℓ(t)` and `∓ℓ'(s)` are linked exactly when `ℓ = ℓ'`, the signs are opposite and the
payloads unify.** -/
theorem dual_siteRay_iff {b b' : Bool} {ℓ ℓ' : StableSite} {t s : Term signature}
    (ht : PlainTerm t) (hs : PlainTerm s) :
    Dual selectStable (siteRay b ℓ t) (siteRay b' ℓ' s) ↔ b = !b' ∧ ℓ = ℓ' ∧ Unifiable t s := by
  unfold siteRay
  rw [dual_colouredBy_iff ht hs, PlainTerm.opposite_eq (PlainTerm.rename _ hs)]
  constructor
  · rintro ⟨-, -, hb, hc, θ, hθ⟩
    refine ⟨hb, StableSite.colour_injective hc, fun x => θ (2 * x), fun x => θ (2 * x + 1), ?_⟩
    rw [Term.subst_rename, Term.subst_rename] at hθ
    exact hθ
  · rintro ⟨hb, rfl, α, β, e⟩
    refine ⟨⟨ℓ, rfl⟩, ⟨ℓ, rfl⟩, hb, rfl, fun x => if x % 2 = 0 then α (x / 2) else β (x / 2), ?_⟩
    rw [Term.subst_rename, Term.subst_rename]
    have h1 : (fun x => (fun x => if x % 2 = 0 then α (x / 2) else β (x / 2)) (2 * x)) = α :=
      funext fun x => by
        show (if 2 * x % 2 = 0 then α (2 * x / 2) else β (2 * x / 2)) = α x
        simp only [show 2 * x % 2 = 0 by omega, ↓reduceIte, show 2 * x / 2 = x by omega]
    have h2 : (fun x => (fun x => if x % 2 = 0 then α (x / 2) else β (x / 2)) (2 * x + 1)) = β :=
      funext fun x => by
        show (if (2 * x + 1) % 2 = 0 then α ((2 * x + 1) / 2) else β ((2 * x + 1) / 2)) = β x
        simp only [show ¬ (2 * x + 1) % 2 = 0 by omega, ↓reduceIte,
          show (2 * x + 1) / 2 = x by omega]
    rw [h1, h2]
    exact e

/-- **A located ray at `L`**: a site ray `±ℓ(t)` with `ℓ` in `L` and `t` plain (any first-order
structure, any variables, no colour), or plain padding, which has no colour and so is never
linked. Such a ray is objective (`ObjectiveRay`), with a site's colour; the library's
`stableLocations.LocatedAt` asks instead for variable payloads. -/
def LocatedRay (L : StableSite → Prop) (x : Term signature) : Prop :=
  (∃ (b : Bool) (ℓ : StableSite) (t : Term signature), L ℓ ∧ PlainTerm t ∧ x = siteRay b ℓ t) ∨
    PlainTerm x

/-- **Every ray of `Φ` is located at `L`.** -/
def Located (L : StableSite → Prop) (Φ : RawConstellation signature) : Prop :=
  ∀ (k p : Nat) (x : Term signature), Φ.rayRef k p = some x → LocatedRay L x

theorem not_dual_plain_left {B : Bool → Nat → Prop} {x y : Term signature} (h : PlainTerm x) :
    ¬ Dual B x y := fun hd => PlainTerm.not_hasSelectedColour h hd.1

theorem not_dual_plain_right {B : Bool → Nat → Prop} {x y : Term signature} (h : PlainTerm y) :
    ¬ Dual B x y := fun hd => PlainTerm.not_hasSelectedColour h hd.2.1

/-- **Links of located rays**: opposite signs, one site in both locations, unifiable payloads. -/
theorem dual_located {L L' : StableSite → Prop} {x y : Term signature} (hx : LocatedRay L x)
    (hy : LocatedRay L' y) (hd : Dual selectStable x y) :
    ∃ (c : Bool) (ℓ : StableSite) (t s : Term signature), L ℓ ∧ L' ℓ ∧ PlainTerm t ∧
      PlainTerm s ∧ x = siteRay c ℓ t ∧ y = siteRay (!c) ℓ s ∧ Unifiable t s := by
  rcases hx with ⟨b, ℓ, t, hℓ, ht, rfl⟩ | hx
  · rcases hy with ⟨b', ℓ', s, hℓ', hs, rfl⟩ | hy
    · obtain ⟨hb, rfl, hu⟩ := (dual_siteRay_iff ht hs).mp hd
      refine ⟨b, ℓ, t, s, hℓ, hℓ', ht, hs, rfl, ?_, hu⟩
      rw [hb, Bool.not_not]
    · exact absurd hd (not_dual_plain_right hy)
  · exact absurd hd (not_dual_plain_left hx)

theorem LocatedRay.mono {L L' : StableSite → Prop} (hL : ∀ ℓ, L ℓ → L' ℓ) {x : Term signature}
    (h : LocatedRay L x) : LocatedRay L' x := by
  rcases h with ⟨b, ℓ, t, hℓ, ht, rfl⟩ | h
  · exact .inl ⟨b, ℓ, t, hL ℓ hℓ, ht, rfl⟩
  · exact .inr h

theorem LocatedRay.rename {L : StableSite → Prop} (ρ : Nat → Nat) {x : Term signature}
    (h : LocatedRay L x) : LocatedRay L (Term.rename ρ x) := by
  rcases h with ⟨b, ℓ, t, hℓ, ht, rfl⟩ | h
  · exact .inl ⟨b, ℓ, Term.rename ρ t, hℓ, PlainTerm.rename ρ ht, rfl⟩
  · exact .inr (PlainTerm.rename ρ h)

theorem Located.mono {L L' : StableSite → Prop} (hL : ∀ ℓ, L ℓ → L' ℓ)
    {Φ : RawConstellation signature} (h : Located L Φ) : Located L' Φ :=
  fun k p x hx => (h k p x hx).mono hL

theorem Located.of_presentationEquiv {L : StableSite → Prop} {Φ Φ' : RawConstellation signature}
    (e : Φ.PresentationEquiv Φ') (h : Located L Φ) : Located L Φ' := by
  intro k p x hx
  obtain ⟨r, -, rfl⟩ := RawConstellation.exists_ray_of_rayRef hx
  have hv := e.symm.ray_value r
  have h1 := h _ _ _ (e.symm.ray r).rayRef_eq
  rw [hv] at h1
  have h2 := h1.rename (e.symm.star r.occurrence).permutation.backward
  rwa [Term.rename_backward_forward] at h2

/-- **A located constellation is objective** in the library's sense (`RawConstellation.Objective`,
thesis §48.7): a site ray has a colour at its head and a plain argument, and padding is plain. -/
theorem Located.objective {L : StableSite → Prop} {Φ : RawConstellation signature}
    (h : Located L Φ) : Φ.Objective := fun r => by
  rcases h _ _ _ r.rayRef_eq with ⟨b, ℓ, t, -, ht, he⟩ | hp
  · exact .inr ⟨b, ℓ.colour, ℓ.colour_colourable, fun _ => t, he, fun _ => ht⟩
  · exact .inl hp

end Rays

/-! ## Presentation equivalence -/

section Presentation

theorem presentationEquivalent_refl (Φ : RawConstellation signature) : Φ.PresentationEquivalent Φ :=
  ⟨RawConstellation.PresentationEquiv.refl Φ⟩

theorem presentationEquivalent_symm {Φ Φ' : RawConstellation signature}
    (h : Φ.PresentationEquivalent Φ') : Φ'.PresentationEquivalent Φ :=
  let ⟨e⟩ := h
  ⟨e.symm⟩

theorem presentationEquivalent_trans {Φ Φ' Φ'' : RawConstellation signature}
    (h : Φ.PresentationEquivalent Φ') (h' : Φ'.PresentationEquivalent Φ'') :
    Φ.PresentationEquivalent Φ'' :=
  let ⟨e⟩ := h; let ⟨e'⟩ := h'; ⟨e.trans e'⟩

end Presentation

/-! ## One-ray constellations -/

section OneRay

/-- **`[±ℓ(t)]`**: one star with the one site ray `±ℓ(t)`. The generators and the one-ray tests of
the basis are of this form; the library's `siteStar b ℓ` is `oneRay b ℓ X`. -/
abbrev oneRay (b : Bool) (ℓ : StableSite) (t : Term signature) : RawConstellation signature :=
  RawConstellation.ofList [unaryStar (siteRay b ℓ t)]

/-- **The ray of a one-ray constellation.** -/
theorem oneRay_rayRef {b : Bool} {ℓ : StableSite} {t v : Term signature} {k p : Nat}
    (h : (oneRay b ℓ t).rayRef k p = some v) : k = 0 ∧ p = 0 ∧ v = siteRay b ℓ t := by
  rw [oneRay, ← listStar_singleton, rayRef_ofList_listStar] at h
  split at h
  · rename_i hk
    rcases p with _ | p
    · exact ⟨hk, rfl, (Option.some.inj h).symm⟩
    · simp at h
  · cases h

/-- **The rays of `[±ℓ(s)] ⊎ Φ`**: the one of `[±ℓ(s)]` at `(0, 0)`, those of `Φ` at odd stars. -/
theorem rayRef_oneRay_union {c : Bool} {ℓ : StableSite} {s : Term signature}
    {Φ : RawConstellation signature} {n p : Nat} {x : Term signature}
    (h : ((oneRay c ℓ s).disjointUnion Φ).rayRef n p = some x) :
    (n = 0 ∧ p = 0 ∧ x = siteRay c ℓ s) ∨ (n % 2 = 1 ∧ Φ.rayRef (n / 2) p = some x) := by
  rw [RawConstellation.rayRef_disjointUnion] at h
  by_cases hn : n % 2 = 0
  · simp only [hn, ↓reduceIte] at h
    obtain ⟨h0, rfl, rfl⟩ := oneRay_rayRef h
    exact .inl ⟨by omega, rfl, rfl⟩
  · simp only [hn, ↓reduceIte] at h
    exact .inr ⟨by omega, h⟩

theorem rayRef_oneRay_union_zero {c : Bool} {ℓ : StableSite} {s : Term signature}
    {Φ : RawConstellation signature} :
    ((oneRay c ℓ s).disjointUnion Φ).rayRef 0 0 = some (siteRay c ℓ s) := by
  rw [RawConstellation.rayRef_disjointUnion]; rfl

theorem rayRef_oneRay_union_odd {c : Bool} {ℓ : StableSite} {s : Term signature}
    {Φ : RawConstellation signature} (k p : Nat) :
    ((oneRay c ℓ s).disjointUnion Φ).rayRef (2 * k + 1) p = Φ.rayRef k p := by
  rw [RawConstellation.rayRef_disjointUnion]
  simp only [show (2 * k + 1) % 2 = 1 by omega, show (2 * k + 1) / 2 = k by omega]
  rfl

theorem isSome_oneRay_union {c : Bool} {ℓ : StableSite} {s : Term signature}
    {Φ : RawConstellation signature} {n : Nat} (h : (((oneRay c ℓ s).disjointUnion Φ) n).isSome) :
    n = 0 ∨ (n % 2 = 1 ∧ (Φ (n / 2)).isSome) := by
  unfold RawConstellation.disjointUnion at h
  by_cases hn : n % 2 = 0
  · simp only [hn, ↓reduceIte] at h
    have := RawConstellation.ofList_isSome_iff.mp h
    simp at this
    omega
  · simp only [hn, ↓reduceIte] at h
    exact .inr ⟨by omega, h⟩

theorem isSome_oneRay_union_odd {c : Bool} {ℓ : StableSite} {s : Term signature}
    {Φ : RawConstellation signature} {k : Nat} (h : (Φ k).isSome) :
    (((oneRay c ℓ s).disjointUnion Φ) (2 * k + 1)).isSome := by
  unfold RawConstellation.disjointUnion
  simp only [show (2 * k + 1) % 2 = 1 by omega, show (2 * k + 1) / 2 = k by omega]
  exact h

theorem Located.oneRay_union {c : Bool} {ℓ : StableSite} {s : Term signature} (hs : PlainTerm s)
    {Φ : RawConstellation signature} (h : Located (· = ℓ) Φ) :
    Located (· = ℓ) ((oneRay c ℓ s).disjointUnion Φ) := fun _ _ _ hx => by
  rcases rayRef_oneRay_union hx with ⟨-, -, rfl⟩ | ⟨-, hx⟩
  · exact .inl ⟨c, ℓ, s, rfl, hs, rfl⟩
  · exact h _ _ _ hx

/-- **The rays of `[±ℓ(s)] ⊎ [∓ℓ(t)]`.** -/
theorem rayRef_oneRay_pair {c : Bool} {ℓ : StableSite} {s t : Term signature} {n p : Nat}
    {x : Term signature} (h : ((oneRay c ℓ s).disjointUnion (oneRay (!c) ℓ t)).rayRef n p = some x) :
    (n = 0 ∧ p = 0 ∧ x = siteRay c ℓ s) ∨ (n = 1 ∧ p = 0 ∧ x = siteRay (!c) ℓ t) := by
  rcases rayRef_oneRay_union h with h0 | ⟨hn, h⟩
  · exact .inl h0
  · obtain ⟨h0, rfl, rfl⟩ := oneRay_rayRef h
    exact .inr ⟨by omega, rfl, rfl⟩

/-- **A ray's value is read off at its reference.** -/
theorem value_of_rayRef {P : RawConstellation signature} {i : Nat} (q : IndexedRay P i)
    {a : Nat × Nat} {x : Term signature} (hq : (i, q.index.val) = a)
    (ha : P.rayRef a.1 a.2 = some x) : q.value = x := by
  subst hq
  exact Option.some.inj (q.rayRef_eq.symm.trans ha)

end OneRay

/-! ## The universe, orthogonality and negation (items 1, 4–6; H1, H3) -/

section Universe

/-- **The universe `𝒰ᵒ_L` at the location `L`** (item 4): #292's linear base, and every ray
located at `L`. -/
def Universe (L : StableSite → Prop) : PreBehaviour signature :=
  fun Φ => linearBase Φ ∧ Located L Φ

/-- **Relative orthogonality** (items 1, 5): `X ⊎ Y` lies in `𝒰ᵒ_L` and has exactly one correct
saturated class of the library's ray-injective execution, for the site colours. Its second half
is `OrthogonalOneClasses selectStable X Y`. -/
def Orthogonal (L : StableSite → Prop) (X Y : RawConstellation signature) : Prop :=
  Universe L (X.disjointUnion Y) ∧ (X.disjointUnion Y).SingleClass selectStable

/-- **Relative negation** (item 6): the orthogonal of `A` inside `𝒰ᵒ_L`. -/
def neg (L : StableSite → Prop) (A : PreBehaviour signature) : PreBehaviour signature :=
  PreBehaviour.orthogonalIn (Universe L) (Orthogonal L) A

theorem Universe.of_equiv {L L' : StableSite → Prop} (hL : ∀ ℓ, L ℓ → L' ℓ)
    {Φ Φ' : RawConstellation signature} (e : Φ.PresentationEquiv Φ') (h : Universe L Φ) :
    Universe L' Φ' :=
  ⟨((baseUniverse_linearConstellations selectStable).congr e).mp h.1,
    (h.2.of_presentationEquiv e).mono hL⟩

theorem Orthogonal.of_equiv {L L' : StableSite → Prop} {X Y X' Y' : RawConstellation signature}
    (e : (X.disjointUnion Y).PresentationEquiv (X'.disjointUnion Y')) (hL : ∀ ℓ, L ℓ → L' ℓ)
    (h : Orthogonal L X Y) : Orthogonal L' X' Y' :=
  ⟨h.1.of_equiv hL e, RawConstellation.SingleClass.of_presentationEquiv e h.2⟩

theorem Orthogonal.symm {L : StableSite → Prop} {X Y : RawConstellation signature}
    (h : Orthogonal L X Y) : Orthogonal L Y X :=
  h.of_equiv (RawConstellation.disjointUnion_comm X Y) fun _ h => h

/-- **Membership of a negation does not see the presentation.** -/
theorem neg_of_equiv {L : StableSite → Prop} {A : PreBehaviour signature}
    {Φ Φ' : RawConstellation signature} (h : neg L A Φ) (e : Φ.PresentationEquiv Φ') :
    neg L A Φ' :=
  ⟨h.1.of_equiv (fun _ h => h) e, fun T hT =>
    (h.2 T hT).of_equiv ((RawConstellation.PresentationEquiv.refl T).disjointUnion e) fun _ h => h⟩

/-- **`A ⊆ ¬¬A`**, for the members of `A` in the universe. -/
theorem mem_neg_neg {L : StableSite → Prop} {A : PreBehaviour signature}
    {Φ : RawConstellation signature} (hU : Universe L Φ) (hA : A Φ) : neg L (neg L A) Φ :=
  ⟨hU, fun _ hy => (hy.2 Φ hA).symm⟩

/-- **`A^⊥⊥⊥ = A^⊥`** in `𝒰ᵒ_L`, for `A` inside it (`PreBehaviour.triorthogonalIn`). -/
theorem neg_neg_neg (L : StableSite → Prop) (A : PreBehaviour signature)
    (hA : ∀ Φ, A Φ → Universe L Φ) : neg L (neg L (neg L A)) = neg L A :=
  PreBehaviour.triorthogonalIn (fun _ _ h => Orthogonal.symm h) hA

/-- **The members of the universe are objective** (`RawConstellation.Objective`, thesis §48.7). -/
theorem Universe.objective {L : StableSite → Prop} {Φ : RawConstellation signature}
    (h : Universe L Φ) : Φ.Objective :=
  h.2.objective

/-- **A one-ray constellation lies in `𝒰ᵒ` at its site.** -/
theorem oneRay_universe {c : Bool} {ℓ : StableSite} {t : Term signature} (ht : PlainTerm t) :
    Universe (· = ℓ) (oneRay c ℓ t) := by
  have hN : (oneRay c ℓ t).SupportBelow 1 := fun n hn => by
    have := RawConstellation.ofList_isSome_iff.mp hn; simp at this; omega
  refine ⟨RawConstellation.linearConstellations_of_noLink (fun a b x y hx hy => ?_) hN,
    fun k p x hx => ?_⟩
  · obtain ⟨-, -, rfl⟩ := oneRay_rayRef hx
    obtain ⟨-, -, rfl⟩ := oneRay_rayRef hy
    exact fun hd => by simpa using ((dual_siteRay_iff ht ht).mp hd).1
  · obtain ⟨-, -, rfl⟩ := oneRay_rayRef hx
    exact .inl ⟨_, _, _, rfl, ht, rfl⟩

/-- **A one-ray constellation is exactly one class**: its star, with no link. -/
theorem oneRay_singleClass {c : Bool} {ℓ : StableSite} {t : Term signature} (ht : PlainTerm t) :
    (oneRay c ℓ t).SingleClass selectStable := by
  have hN : (oneRay c ℓ t).SupportBelow 1 := fun n hn => by
    have := RawConstellation.ofList_isSome_iff.mp hn; simp at this; omega
  refine (RawConstellation.singleClass_iff_of_noLink (fun a b x y hx hy => ?_) hN).mpr
    ⟨⟨⟨0, rfl⟩⟩, fun o o' => ?_⟩
  · obtain ⟨-, -, rfl⟩ := oneRay_rayRef hx
    obtain ⟨-, -, rfl⟩ := oneRay_rayRef hy
    exact fun hd => by simpa using ((dual_siteRay_iff ht ht).mp hd).1
  · have h := RawConstellation.ofList_isSome_iff.mp o.property
    have h' := RawConstellation.ofList_isSome_iff.mp o'.property
    simp only [List.length_singleton, Nat.lt_one_iff] at h h'
    rw [h, h']

/-- **`∅` lies in `𝒰ᵒ_L`, at every location.** -/
theorem empty_universe (L : StableSite → Prop) : Universe L (emptyConstellation signature) := by
  have hN : (emptyConstellation signature).SupportBelow 0 := fun n hn => by
    simp [emptyConstellation] at hn
  have occ : ∀ {k p : Nat} {x : Term signature},
      (emptyConstellation signature).rayRef k p = some x → False := fun h => by
    have := RawConstellation.isSome_of_rayRef h
    simp [emptyConstellation] at this
  exact ⟨RawConstellation.linearConstellations_of_noLink (fun _ _ _ _ hx _ => (occ hx).elim) hN,
    fun _ _ _ hx => (occ hx).elim⟩

/-- **Constellations located at apart sites have no link across**, for every selection. -/
theorem noLinkAcross_of_apart {L₁ L₂ : StableSite → Prop} (hap : Apart L₁ L₂)
    {Φ₁ Φ₂ : RawConstellation signature} (h₁ : Located L₁ Φ₁) (h₂ : Located L₂ Φ₂)
    (S : Bool → Nat → Prop) : Φ₁.NoLinkAcross Φ₂ S := fun r s => by
  have site_eq : ∀ {b b' : Bool} {ℓ ℓ' : StableSite} {t t' : Term signature}, PlainTerm t →
      PlainTerm t' → Dual S (siteRay b ℓ t) (siteRay b' ℓ' t') → ℓ = ℓ' := fun ht ht' hd => by
    unfold siteRay at hd
    exact StableSite.colour_injective ((dual_colouredBy_iff ht ht').mp hd).2.2.2.1
  have key : ∀ {x y : Term signature}, LocatedRay L₁ x → LocatedRay L₂ y →
      ¬ Dual S x y ∧ ¬ Dual S y x := by
    intro x y hx hy
    rcases hx with ⟨b, ℓ, t, hℓ, ht, rfl⟩ | hx
    · rcases hy with ⟨b', ℓ', t', hℓ', ht', rfl⟩ | hy
      · exact ⟨fun hd => hap ℓ hℓ ((site_eq ht ht' hd) ▸ hℓ'),
          fun hd => hap ℓ hℓ ((site_eq ht' ht hd).symm ▸ hℓ')⟩
      · exact ⟨not_dual_plain_right hy, not_dual_plain_left hy⟩
    · exact ⟨not_dual_plain_left hx, not_dual_plain_right hx⟩
  exact key (h₁ _ _ _ r.rayRef_eq) (h₂ _ _ _ s.rayRef_eq)

/-- **Def 5.14 at apart sites**, in the library's reading (`PreBehaviour.Disjoint`: no ray of a
member of one is dual to a ray of a member of the other), for every selection. This is stronger
than ES2022's printed condition, through Def 3.15's shared variables, which is not formalised
here. -/
theorem disjoint_of_apart {L₁ L₂ : StableSite → Prop} (hap : Apart L₁ L₂)
    {A B : PreBehaviour signature} (hA : ∀ Φ, A Φ → Located L₁ Φ)
    (hB : ∀ Φ, B Φ → Located L₂ Φ) (S : Bool → Nat → Prop) : PreBehaviour.Disjoint S A B :=
  fun _ _ h₁ h₂ => noLinkAcross_of_apart hap (hA _ h₁) (hB _ h₂) S

/-- **A union of members of `𝒰ᵒ` at apart sites is in `𝒰ᵒ` at the union.** -/
theorem Universe.union {L₁ L₂ : StableSite → Prop} (hap : Apart L₁ L₂)
    {Φ Ψ : RawConstellation signature} (hΦ : Universe L₁ Φ) (hΨ : Universe L₂ Ψ) :
    Universe (sitesUnion L₁ L₂) (Φ.disjointUnion Ψ) := by
  refine ⟨(baseUniverse_linearConstellations selectStable).disjointUnion
    (noLinkAcross_of_apart hap hΦ.2 hΨ.2 selectStable) hΦ.1 hΨ.1, fun n p x hx => ?_⟩
  rw [RawConstellation.rayRef_disjointUnion] at hx
  by_cases hn : n % 2 = 0
  · simp only [hn, ↓reduceIte] at hx
    exact (hΦ.2 _ _ _ hx).mono fun _ h => .inl h
  · simp only [hn, ↓reduceIte] at hx
    exact (hΨ.2 _ _ _ hx).mono fun _ h => .inr h

/-- **`[±ℓ(s)]` and `[∓ℓ(t)]` are orthogonal at `ℓ` when `s` and `t` unify**, for any plain
payloads, several variables allowed: one substitution per star solves the one link. -/
theorem orthogonal_pair {c : Bool} {ℓ : StableSite} {s t : Term signature} (hs : PlainTerm s)
    (ht : PlainTerm t) (hu : Unifiable s t) : Orthogonal (· = ℓ) (oneRay c ℓ s) (oneRay (!c) ℓ t) := by
  let P := (oneRay c ℓ s).disjointUnion (oneRay (!c) ℓ t)
  have v0 : P.rayRef 0 0 = some (siteRay c ℓ s) := rayRef_oneRay_union_zero
  have v1 : P.rayRef 1 0 = some (siteRay (!c) ℓ t) :=
    (rayRef_oneRay_union_odd (c := c) (ℓ := ℓ) (s := s) (Φ := oneRay (!c) ℓ t) 0 0).trans rfl
  have hd : Dual selectStable (siteRay c ℓ s) (siteRay (!c) ℓ t) :=
    (dual_siteRay_iff hs ht).mpr ⟨by simp, rfl, hu⟩
  have links : ∀ a b, P.LinkedRefs selectStable a b →
      (a = (0, 0) ∧ b = (1, 0)) ∨ (a = (1, 0) ∧ b = (0, 0)) := by
    rintro a b ⟨x, y, hx, hy, hd⟩
    rcases rayRef_oneRay_pair hx with ⟨h1, h2, rfl⟩ | ⟨h1, h2, rfl⟩ <;>
      rcases rayRef_oneRay_pair hy with ⟨h1', h2', rfl⟩ | ⟨h1', h2', rfl⟩
    · simpa using ((dual_siteRay_iff hs hs).mp hd).1
    · exact .inl ⟨Prod.ext h1 h2, Prod.ext h1' h2'⟩
    · exact .inr ⟨Prod.ext h1 h2, Prod.ext h1' h2'⟩
    · simpa using ((dual_siteRay_iff ht ht).mp hd).1
  have hN : P.SupportBelow 2 := fun n hn => by
    rcases isSome_oneRay_union hn with h | ⟨h1, h2⟩
    · omega
    · have := RawConstellation.ofList_isSome_iff.mp h2; simp at this; omega
  have hone : P.AtMostOnePartner selectStable :=
    RawConstellation.atMostOnePartner_iff_refs.mpr fun a b c' v w w' ha hb hc hd hd' => by
      rcases links a b ⟨_, _, ha, hb, hd⟩ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        rcases links a c' ⟨_, _, ha, hc, hd'⟩ with ⟨h1', h2'⟩ | ⟨h1', h2'⟩ <;>
        rw [h2, h2'] <;> rw [h1] at h1' <;> simp only [Prod.mk.injEq] at h1' ⊢ <;> omega
  obtain ⟨α, β, e⟩ := hu
  have hκ : P.LinksSolvedBySubstitutions selectStable (fun n => if n = 0 then α else β) := by
    intro i j q q' hd
    have e' : Term.subst α (Term.underlying (siteRay c ℓ s)) =
        Term.subst β (Term.underlying (siteRay (!c) ℓ t)) := by
      rw [subst_underlying_siteRay _ _ _ hs, subst_underlying_siteRay _ _ _ ht, e]
    rcases links (i, q.index.val) (j, q'.index.val) ⟨_, _, q.rayRef_eq, q'.rayRef_eq, hd⟩ with
      ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [value_of_rayRef q h1 v0, value_of_rayRef q' h2 v1]
      obtain ⟨rfl, -⟩ := Prod.mk.inj h1
      obtain ⟨rfl, -⟩ := Prod.mk.inj h2
      exact e'
    · rw [value_of_rayRef q h1 v1, value_of_rayRef q' h2 v0]
      obtain ⟨rfl, -⟩ := Prod.mk.inj h1
      obtain ⟨rfl, -⟩ := Prod.mk.inj h2
      exact e'.symm
  have hac : DependencyAcyclic P selectStable := by
    refine DependencyAcyclic.of_grading hone (fun n => n % 2) (fun i p j q h => ?_)
      (fun i p q j p' k q' h h' _ _ => ?_) (fun i p q j p' k q' h h' _ _ => ?_)
    · rcases links _ _ h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        simp only [Prod.mk.injEq] at h1 h2 <;> omega
    all_goals
      rcases links _ _ h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        rcases links _ _ h' with ⟨h1', h2'⟩ | ⟨h1', h2'⟩ <;>
        simp only [Prod.mk.injEq] at h1 h2 h1' h2' <;> omega
  have reach0 : ∀ o : P.Occurrence, P.LinkReach selectStable 0 o.val := fun o => by
    rcases isSome_oneRay_union o.property with h | ⟨h1, h2⟩
    · rw [h]; exact .refl
    · have := RawConstellation.ofList_isSome_iff.mp h2
      simp at this
      rw [show o.val = 1 by omega]
      exact .single (RawConstellation.linked_of_rayRef (a := (0, 0)) (b := (1, 0)) v0 v1 hd)
  refine ⟨⟨⟨⟨_, hN⟩, hone, hone.finiteClasses_of_linksSolvedBySubstitutions hN hκ hac⟩,
    fun n p x hx => ?_⟩, (hone.singleClass_iff_of_linksSolvedBySubstitutions hN hκ hac).mpr
      ⟨⟨⟨0, rfl⟩⟩, fun o o' => (reach0 o).symm.trans (reach0 o')⟩⟩
  rcases rayRef_oneRay_pair hx with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩
  · exact .inl ⟨_, _, _, rfl, hs, rfl⟩
  · exact .inl ⟨_, _, _, rfl, ht, rfl⟩

end Universe

/-! ## The selection is immaterial: the universe level (item 3) -/

section Selection

/-- **A selection of every site colour, in both polarities.** `selectStable` is one
(`selectsSites_selectStable`), and so is the selection of all colours, ES2022's default (p. 45,
after Def 5.1; `selectsSites_all`). -/
def SelectsSites (S : Bool → Nat → Prop) : Prop := ∀ (b : Bool) (ℓ : StableSite), S b ℓ.colour

theorem selectsSites_selectStable : SelectsSites selectStable := fun _ ℓ => ⟨ℓ, rfl⟩

theorem selectsSites_all : SelectsSites fun _ _ => True := fun _ _ => trivial

/-- **On a located ray, a site colour is selected exactly when a colour of `S` is**: a site ray
carries its site's colour and no other, and padding carries none. -/
theorem hasSelectedColour_iff {S : Bool → Nat → Prop} (hS : SelectsSites S)
    {L : StableSite → Prop} {x : Term signature} (h : LocatedRay L x) :
    HasSelectedColour selectStable x ↔ HasSelectedColour S x := by
  rcases h with ⟨b, ℓ, t, -, ht, rfl⟩ | hp
  · unfold siteRay
    rw [hasSelectedColour_colouredBy_iff ht, hasSelectedColour_colouredBy_iff ht]
    exact ⟨fun _ => hS b ℓ, fun _ => ⟨ℓ, rfl⟩⟩
  · exact ⟨fun h => absurd h (PlainTerm.not_hasSelectedColour hp),
      fun h => absurd h (PlainTerm.not_hasSelectedColour hp)⟩

/-- **The same links.** On a located constellation, the site colours and any selection of them
make the same pairs of rays dual. -/
theorem sameLinks_of_selectsSites {S : Bool → Nat → Prop} (hS : SelectsSites S)
    {L : StableSite → Prop} {Φ : RawConstellation signature} (h : Located L Φ) :
    Φ.SameLinks selectStable S := fun r s => by
  have hr := hasSelectedColour_iff hS (h _ _ _ r.rayRef_eq)
  have hs := hasSelectedColour_iff hS (h _ _ _ s.rayRef_eq)
  exact ⟨fun ⟨h1, h2, h3⟩ => ⟨hr.mp h1, hs.mp h2, h3⟩,
    fun ⟨h1, h2, h3⟩ => ⟨hr.mpr h1, hs.mpr h2, h3⟩⟩

/-- **`𝒰ᵒ_L` for the selection `S`**: the linear base for `S`, every ray located at `L`. -/
def UniverseFor (S : Bool → Nat → Prop) (L : StableSite → Prop) : PreBehaviour signature :=
  fun Φ => LinearConstellations S Φ ∧ Located L Φ

/-- **Orthogonality for the selection `S`.** -/
def OrthogonalFor (S : Bool → Nat → Prop) (L : StableSite → Prop)
    (X Y : RawConstellation signature) : Prop :=
  UniverseFor S L (X.disjointUnion Y) ∧ (X.disjointUnion Y).SingleClass S

/-- **Negation for the selection `S`.** -/
def negFor (S : Bool → Nat → Prop) (L : StableSite → Prop) (A : PreBehaviour signature) :
    PreBehaviour signature :=
  PreBehaviour.orthogonalIn (UniverseFor S L) (OrthogonalFor S L) A

/-- **Item 3: the universe is the same** for every selection of the site colours. -/
theorem universeFor_eq {S : Bool → Nat → Prop} (hS : SelectsSites S) (L : StableSite → Prop) :
    UniverseFor S L = Universe L :=
  funext fun _ => propext ⟨fun h => ⟨linearConstellations_of_sameLinks
      (RawConstellation.SameLinks.symm (sameLinks_of_selectsSites hS h.2)) h.1, h.2⟩,
    fun h => ⟨linearConstellations_of_sameLinks (sameLinks_of_selectsSites hS h.2) h.1, h.2⟩⟩

/-- **Item 3: orthogonality is the same.** -/
theorem orthogonalFor_eq {S : Bool → Nat → Prop} (hS : SelectsSites S) (L : StableSite → Prop) :
    OrthogonalFor S L = Orthogonal L := by
  funext X Y
  apply propext
  unfold OrthogonalFor Orthogonal
  rw [universeFor_eq hS]
  exact and_congr_right fun h =>
    ⟨RawConstellation.SingleClass.of_sameLinks
        (RawConstellation.SameLinks.symm (sameLinks_of_selectsSites hS h.2)),
      RawConstellation.SingleClass.of_sameLinks (sameLinks_of_selectsSites hS h.2)⟩

/-- **Item 3: the negation is the same.** -/
theorem negFor_eq {S : Bool → Nat → Prop} (hS : SelectsSites S) (L : StableSite → Prop) :
    negFor S L = neg L := by
  funext A
  unfold negFor neg
  rw [universeFor_eq hS, orthogonalFor_eq hS]

/-- **H1: the relative negation lies inside Def 5.1's orthogonal** among all constellations, for
`⊥^1` counting classes (`OrthogonalOneClasses`), for every selection of the site colours, all
colours among them: a test of `A` in `𝒰ᵒ_L` has exactly one class against every member of `A`.
The converse is not claimed. -/
theorem neg_subset_orthogonal {S : Bool → Nat → Prop} (hS : SelectsSites S)
    {L : StableSite → Prop} {A : PreBehaviour signature} {τ : RawConstellation signature}
    (h : neg L A τ) : PreBehaviour.orthogonal (OrthogonalOneClasses S) A τ := fun ψ hψ =>
  RawConstellation.SingleClass.of_sameLinks (sameLinks_of_selectsSites hS (h.2 ψ hψ).1.2)
    (h.2 ψ hψ).2

end Selection

end TranscendentalSyntax.MLL.LocalisedStellar
