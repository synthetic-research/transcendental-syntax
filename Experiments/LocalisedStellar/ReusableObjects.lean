import Experiments.LocalisedStellar.NegParArrows
import Experiments.LocalisedStellar.PendantStars
import Experiments.LocalisedStellar.Recognition
import Experiments.LocalisedStellar.VariableMembers

/-!
# The localised stellar model: the reusable objects, D4's forward direction

**D4, (iii) ⇒ (ii), with the canonical structure** (`commParComonoid_copyArrow`). Let `A` be a
negative `⅋`-product: a `⅋` of negative literals `Xᵢ^⊥`, with any bracketing and any atoms
(`IsNegPar A`, the one inductive of `LocalisedStellar.NegParArrows`). Its canonical copy and
discard, `δ_A = ⊎_π [+π@0(X), −π@1(X), −π@2(X)]` and `ε_A = ⊎_π [+π@0(X)]`, with one star for
each leaf route `π` of `A` (`copyArrow`, `discardArrow`), are admissible arrows over `⊢ A^⊥, A, A`
at the roots `0, 1, 2` and over `⊢ A^⊥` at the root `0`, and they make `A` a commutative
`⅋`-comonoid in 𝐀, every law up to `~ps` (`CommParComonoid`). This is the forward half of agent
D's Theorem D4 on the reusable objects; the converse and the uniqueness of the structure are in
`LocalisedStellar.ReusableShape`, `LocalisedStellar.ReusablePayloads` and
`LocalisedStellar.ReusableUniqueness` (E4).

In the localised stellar model ((V0) in #58, C3), in its regime R00. Like the rest of the model,
this is an experimental alternative in the blueprint's sense (role X), not ES2022 as printed; (c)
stays the established reconstruction in the main library.

**The headline**, in the namespace `TranscendentalSyntax.MLL.LocalisedStellar`, with its exact
hypotheses.
- `commParComonoid_copyArrow`, stated as `∀ (hMGU : ∀ n : Nat,
  ScopedEquation.SingleEquationMGUExists signature (Fin n)) (A : Formula), IsNegPar A →
  CommParComonoid hMGU A (copyArrow A) (discardArrow A)`. Two hypotheses: `hMGU`, the library's
  assumption that every solvable single equation over `Fin n` admits a principal unifier, which
  every composite needs (the first explicit argument; it is never discharged here); and
  `IsNegPar A`.
  Its conclusion is six laws, each a theorem of the module with the binders
  `{A : Formula} (hA : IsNegPar A)`, preceded by `hMGU` in the three that compose (3–5):
  1. `copyArrow_isAdmissibleArrow`: `δ_A ∈ 𝐀(A; A, A)`, that is
     `IsAdmissibleArrow (rootPlacement [A.dual, A, A] 0) (copyArrow A)`;
  2. `discardArrow_isAdmissibleArrow`: `ε_A ∈ 𝐀(A; )`, that is
     `IsAdmissibleArrow (rootPlacement [A.dual] 0) (discardArrow A)`;
  3. `copyArrow_counit_a`: the counit law at the first output, `ε ∘_a δ = id_A` up to `~ps`, that
     is `PlainSiteEquivalent (repComp hMGU A [] [] [A.dual] [A] (discardArrow A) (copyArrow A))
     (rootIdent A)`;
  4. `copyArrow_counit_b`: the counit law at the second output, `ε ∘_b δ = id_A` up to `~ps`, the
     same with the lists `[A.dual, A] []` for `[A.dual] [A]`;
  5. `copyArrow_coassoc`: coassociativity up to `~ps`: `δ ∘_a δ`, its entries `A•, b₁, a₂, b₂` put
     in the order `A•, a₂, b₂, b₁` (`named (ListIso.swap [A.dual] [A] [A, A] []).pos`), against
     `δ ∘_b δ`;
  6. `copyArrow_cocomm`: cocommutativity up to `~ps`, `σ·δ_A = δ_A`, with `σ` the exchange of the
     two outputs (`named (ListIso.swap [A.dual] [A] [A] []).pos`).

**The notions, exactly.**
- `copyStar π` is the star `[+π@0(X), −π@1(X), −π@2(X)]`, where `+π@k(X)` is the site ray
  `siteRay true (.address (k, π)) X` and `X` is the variable `0`. `copyArrow A` and
  `discardArrow A` are `RawConstellation.ofList` of the stars `copyStar π` and `[+π@0(X)]`, in the
  order of `A.leafRoutes`.
- `CommParComonoid hMGU A δ ε` is D4 (ii): `δ` and `ε` are admissible arrows over
  `rootPlacement [A.dual, A, A] 0` and `rootPlacement [A.dual] 0`, with the four laws 3–6 above,
  each up to `PlainSiteEquivalent` (`~ps`, the equality of 𝐀, from
  `LocalisedStellar.PlainSiteEquivalence`). Composites are Shulman's `g ∘^r_A f` on
  representatives (`repComp`, from `LocalisedStellar.ArrowStarPolycategory`), the exchange acts by
  naming (`named σ.pos`), and the identity is the canonical identity at the roots (`rootIdent`).
  The name says what these laws are, on the given representatives; no category of comonoids, no
  comonoid morphism and no uniqueness is stated here.
- `CounitCocomm hMGU A δ ε` is D4 (i): `δ` and `ε` admissible as above, with the counit law at the
  second output and cocommutativity, both up to `ErasedEquivalent` (`~E`). It is defined here with
  D4's other notions, and the converse uses it (`LocalisedStellar.ReusableShape`, E4); nothing
  here is proved about it.

**The proofs.**
- *Membership and admissibility* (`copyArrow_isAdmissibleArrow`, `discardArrow_isAdmissibleArrow`).
  Both constellations satisfy conditions (a), (b), (d) and (e) (`VariableSide`) and (c)
  (`VariableClasses`), so the model's sufficiency theorem `placed_of_variableSide_noPlain` makes
  them members, and `VariableSide.isAdmissibleArrow` admissible. For (e) the witness partitions are
  computed: every witness partition of a negative `⅋`-product is one block (`IsNegPar.wit_oneBlock`)
  and every one of its dual, a `⊗` of atoms, is discrete (`IsNegPar.wit_dual_discrete`); so every
  member of the dual witness family of `⊢ A^⊥, A, A` is one partition (`copy_dualWitFamily`), and
  the star partition of `δ_A`, one block `{(0, π), (1, π), (2, π)}` per route, is a tree with it by
  the main library's composition lemma `SitePartition.tree_of_compose`, the singletons at the roots
  `1` and `2` contracted away (`copyArrow_tree`).
- *Cocommutativity* (`copyArrow_cocomm`). Naming by the exchange is a relocation
  (`MovesPlacement.relocate_eq`), which permutes the rays of each star of `δ_A`; so it holds up to
  presentation (`copyArrow_cocomm_equivalent`).
- *The counit law at the second output* (`copyArrow_counit_b`). The wired cut is the frozen cut at
  one address (the model's `wiredCut_of_admissible_left`) of `δ₃` (`δ_A` with its second output at
  the root `3`, `copyArrow3`) and `ε₃` (`ε_A` at `3`, `discardAt A 3`). With a plain residue in
  front of its ray, each star of `ε₃` is a pendant star of `δ₃` (`counitPendantsData`), and
  `δ₃ ⊎ P` is a solvable forest (`counitPendants_solvableForest`), so the model's
  `Pendants.frozenContraction_equivalent` makes its frozen contraction that of `δ₃` alone, which
  has no link (`frozenContraction_of_noDual`): `δ₃` frozen. Erasing the plain rays
  (`erasePlain_frozenContraction`) turns the pendants back into `ε₃` and the frozen second outputs
  into nothing, and the frozen cut of `δ₃` and `ε₃` has no plain ray to erase
  (`erasePlain_counitCut`). What is left is the wires `[+π@0(X), −π@1(X)]` (`counitTarget`), up to
  presentation (`counit_frozenCut`), and they are `rootIdent A`, an equality of constellations
  (`IsNegPar.rootIdent_eq`).
- *The counit law at the first output* (`copyArrow_counit_a`). The composite names `δ_A`'s outputs
  the other way round, which is `δ_A` up to `~ps` (cocommutativity), and the wired cut respects
  `~ps` (`PlainSiteEquivalent.wiredCut`).
- *Coassociativity* (`copyArrow_coassoc`). `δ ∘_b δ` is the triple copy `⊎_π [+π@0(X), −π@1(X),
  −π@2(X), −π@3(X)]` (`coT`) up to presentation (`copyArrow_comp_b`). Its wired cut is again a
  frozen cut at one address, of `δ₁` (its cut output at the root `5`, `coF`) and `δ₂` (named at
  `5, 2, 3`, `coG`), a solvable forest (the model's `cut_solvableForest`) whose classes are the
  routes, each the star of `δ₁` with the star of `δ₂` of its route
  (`ReusableObjects.coassoc_contracted_equivalent`). Each class contracts to the triple copy of its
  route, up to a variant (`ReusableObjects.coassoc_star_variant`, the argument of the model's
  `Attached.star_variant`): under the principal solution its free rays are mutual instances of
  the triple copy's, since the identity solves every link. `δ ∘_a δ` is `δ ∘_b δ` up to `~ps`
  (`copyArrow_comp_a_b`, the naming argument of the counit law), and the permutation of the
  outputs in the law keeps the triple copy up to presentation.

**Also proved, on `δ_A` as a G-net's stars.** Every star of `δ_A` has a polar pair, `+π@0(X)` and
`−π@1(X)` (`copyArrow_polar`, `PolarConflict`). With `copyArrow_variableSide` and
`copyArrow_classes`, that is three of the four conditions that `LocalisedStellar.GNet` asks of its
stars. The fourth, no plain ray, holds since every ray of `δ_A` is a site ray
(`copyArrow_rayRef`), but no lemma here states it, and no `GNet` is constructed.

**Source contract.** The localised stellar model of `LocalisedStellar.Core`, whose header states
its contract in full, in the regime R00: intrinsic polarity, the one-class pole, H3 and static
saturation, under the hypotheses H1–H4. It works on the library's ray-injective execution (ES2022
Def 2.27 read through ES2020 Def 18 and thesis §49.16), with ES2022's correctness, counting correct
saturated classes. D4's contract, as agent PP's package (§5) states it: `hMGU` is taken, wherever a
composite occurs; composites are `repComp`; formulas are MLL formulas without units; (i) is up to
`~E` and (ii) up to `~ps`. The theorems of the model used, through the proofs: its sufficiency
theorem (`LocalisedStellar.VariableMembers`), the wired cut and its frozen form
(`LocalisedStellar.WiredCut`, `LocalisedStellar.UnitLaws`), the pendant stars
(`LocalisedStellar.PendantStars`), the erasure of plain rays (`LocalisedStellar.ErasureCongruence`)
and the contraction of solvable forests (`LocalisedStellar.ForestContraction`); and the main
library's composition lemma of partition trees (`PartitionOrthogonality`). The module does not
use Theorem D2 (`LocalisedStellar.AdmissibleSeparation`).

**What is not claimed.**
- D4's converse, (i) ⇒ (iii) and (ii) ⇒ (iii), and the uniqueness of the structure: not here, but
  in `LocalisedStellar.ReusableShape`, `LocalisedStellar.ReusablePayloads` and
  `LocalisedStellar.ReusableUniqueness` (E4).
- Closure under isomorphism: agent D's consequence that the class of formulas carrying the
  structure is closed under isomorphism is not formalised; nor is uniqueness up to `~ps` under (i)
  alone.
- Anything about formulas with units, about other copy and discard arrows than `δ_A` and `ε_A`
  (until E4's uniqueness), or about composites other than `repComp`.
- Anything about other regimes: R00 is one of the regimes investigated (R00, R10, R01 and R11;
  `docs/phase-report-foundational.md`, §2.4). Nothing here claims that R00 is the correct
  interpretation of stellar resolution, or that these results hold for Eng–Seiller's calculus
  without qualification.
- A result of the sources: D4 is agent D's theorem in #58's research, not a statement of ES2022 or
  the thesis; no priority is claimed for it.

**The public surface.** All 137 declarations are public, and none is private, as the promotion's
map keeps them:
- the headline `commParComonoid_copyArrow` and its six laws above;
- the notions `copyStar`, `copyArrow`, `discardArrow`, `CounitCocomm` and `CommParComonoid`;
- on negative `⅋`-products: `IsNegPar.route_negative`, `IsNegPar.dual_route_positive`,
  `IsNegPar.wit_oneBlock`, `IsNegPar.wit_dual_discrete`, `IsNegPar.literalAt`, `IsNegPar.wires_eq`
  and `IsNegPar.rootIdent_eq`;
- membership and admissibility: `copyArrow_rayRef`, `discardArrow_rayRef`, `copyArrow_isSome`,
  `discardArrow_isSome`, `copyPlacement_sites`, `discardPlacement_sites`, `copyPlacement_sign`,
  `discardPlacement_sign`, `copyArrow_rayRef'`, `copyArrow_rayRef_of`, `copyArrow_sign`,
  `copyArrow_vehicleSide`, `copyArrow_cover`, `copyArrow_vars`, `copyArrow_holds`,
  `discardArrow_rayRef'`, `discardArrow_vehicleSide`, `discardArrow_cover`, `discardArrow_vars`,
  `discardArrow_holds`, `copyX`, `copyY`, `copy_dualWitFamily`, `discard_dualWitFamily`,
  `copyArrow_holds_iff`, `copyArrow_starPartition_iff`, `copyArrow_tree`,
  `discardArrow_holds_iff`, `discardArrow_tree`, `copyPlacement_atom`, `copyArrow_classes`,
  `copyArrow_polar`, `copyArrow_variableSide`, `copyArrow_mem`, `discardArrow_classes`,
  `discardArrow_variableSide` and `discardArrow_mem`;
- cocommutativity: `swap_pos_eq`, `copyStar_swap_variant` and `copyArrow_cocomm_equivalent`;
- the counit laws: `copyStar3`, `discardAt`, `counitTarget`, `relocate_copyArrow_23`,
  `relocate_discardArrow_03`, `copyArrow3`, `counitPendants`, `copyArrow3_rayRef`,
  `counitPendants_rayRef`, `discardAt_rayRef`, `formulaSites_root3_address`,
  `counitPendants_union_selected`, `counitPendants_union_dual`, `counitPendants_solved`,
  `counitPendants_solvableForest`, `counitPendantsData`, `copyArrow3_noDual`,
  `erasePlain_freeze_copyArrow3`, `erasePlain_counitPendants`, `erasePlain_copyArrow3`,
  `erasePlain_counitUnion`, `counitUnion_free`, `erasePlain_counitCut`, `copyArrow_mem_cutFirst`
  and `counit_frozenCut`;
- coassociativity: `coStarF`, `coStarG`, `coStarT`, `coF`, `coG`, `coT`, `coF_rayRef`,
  `coG_rayRef`, `formulaSites_root5_address`, `coTPlacement`, `coT_located`, `coF4`, `coF4a`,
  `relocate_copyArrow_24`, `relocate_coF4_45`, `relocate_copyArrow_523`, `relocate_copyArrow_041`,
  `relocate_coT_0312`, `copyArrow_located`, `copyArrow_comp_b` and `copyArrow_comp_a_b`;
- in the module's own namespace `ReusableObjects`, the proof steps and local helpers:
  `rayRef_ofList`, `formulaSites_root`, `route_index_inj`, `routeOf`, `routeOf_address`,
  `ofList_equivalent`, `swap12`, `swap12_involutive`, `swap12_injective`, `swap12Reloc`,
  `swap12Reloc_map`, `swap12Reloc_moves`, `transp`, `transp_involutive`, `transp_injective`,
  `transpReloc`, `transpReloc_map`, `transpReloc_23_moves`, `transpReloc_03_moves`,
  `address_root_eq`, `rayRef_routes`, `getElem?_three`, `getElem?_four`, `relocate_routes`,
  `tableReloc_map`, and the steps of coassociativity, `coassoc_selected`, `coassoc_dual`,
  `coassoc_solved`, `coassoc_linked_half`, `coassoc_star_variant`,
  `coassoc_contracted_equivalent` and `coassoc_frozenCut`.

**Its place.** An experimental alternative (role X), in `Experiments`, as the rest of the model.
Later modules build on it: D4's converse and uniqueness (`LocalisedStellar.ReusableUniqueness`,
E4), and R00's comonoid objects (`LocalisedStellar.ReusableComonoids`, E6).

**The records** (#58). Theorem D4 is agent D's, by hand (issuecomment-7224838632, §1); its
forward half is the comonoid N9 (the same record, §4). Agent L1 proved the forward half in Lean in
its
phase 1 (issuecomment-7227598704), and D4 in full in its phase 2 (issuecomment-7228101774). Review
32 (issuecomment-7235747978) decided to promote the R00 results; agent PP's package
(issuecomment-7236523004), review 33 (issuecomment-7236752909) and PP's addendum
(issuecomment-7237456343) set their names and contracts.

**Changes from the research proofs.** The declarations come from two probes of branch
`research/c3-r00-products` at 408998d, with their statements and proofs unchanged but for the
names: the probes' namespace `MLL.ProbeR00` is the model's, `MLL.LocalisedStellar`.
- From `Probe/R00Statements.lean` (blob 867daef, unchanged since its one commit, e289021), the
  part of Theorem D4: `copyStar`, `copyArrow`, `discardArrow`, `CounitCocomm` and
  `CommParComonoid`. Its copy of `IsNegPar` is not ported: the one inductive of
  `LocalisedStellar.NegParArrows` (PR E1), with the same constructors, takes its place. Its
  statement proposition `D4ForwardStatement` is not ported: `commParComonoid_copyArrow` states it,
  as its type. Its other statement of D4, `D4Statement`, comes with the converse (E4,
  `comonoid_classification`); its part on D2 is in `LocalisedStellar.AdmissibleShape` and
  `LocalisedStellar.AdmissibleSeparation`.
- From `Probe/ReusableObjects.lean` (blob af2ffbf; its declarations unchanged since d78c257, and
  its header changed in 7d5beff), every declaration but one. `d4_forward` is
  `commParComonoid_copyArrow`; the probe's prefixes `d4_`, `d4…` and `coR_` become the module's
  namespace, `ReusableObjects.` and `ReusableObjects.coassoc_`, with `d4SwapReloc` as
  `ReusableObjects.swap12Reloc`, `d4Swap12` as `ReusableObjects.swap12`, `d4Transp` as
  `ReusableObjects.transp` and `d4RouteOf` as `ReusableObjects.routeOf`. Its
  `d4_subst_siteRay` is not ported: it was a copy of the model's `subst_siteRay`, which the proof
  uses instead (now in `LocalisedStellar.Core`; see the imports below).

The module header is new. Eight docstrings are made exact, with no change to any statement:
`copyArrow_cover` states (a)'s coverage, not "(a), (b), (d) and the support";
`copyArrow_variableSide` and `discardArrow_variableSide` state (a), (b), (d) and (e), not
"(a)–(e)", since (c) is `VariableClasses`; `copy_dualWitFamily` and `discard_dualWitFamily` say that
every member of the family is the partition given, not that the family has one member;
`copyArrow_polar` says what it proves, a polar pair in every star, not that `δ_A` is a G-net's star
set; and `copyArrow_counit_b` and `copyArrow_coassoc` no longer state, as if proved, presentation
equivalences that only their proofs pass through. The headline's docstring names `hMGU`. Lines
longer than 100 characters, most of them made so by the new names, are broken, with no other
change.

**Imports.** The module imports the four modules that own what it uses and that no other of them
imports, minimised by the build and CheckImports:
- `LocalisedStellar.NegParArrows`, which owns `IsNegPar` (PR E1);
- `LocalisedStellar.PendantStars`, which owns `Pendants` and
  `Pendants.frozenContraction_equivalent`, through which the counit law contracts;
- `LocalisedStellar.Recognition`, which owns `erasePlain_eq_self_of_not_plain`;
- `LocalisedStellar.VariableMembers`, which owns `VariableSide`, `VariableClasses`, the
  sufficiency theorem `placed_of_variableSide_noPlain` and `VariableSide.isAdmissibleArrow`.

Every other module that owns a declaration the proofs use is in their closure: in the model,
`ArrowStarPolycategory` (`repComp`, `named`), `AdmissibleCategory` (`rootIdent`, `tableReloc`),
`CanonicalIdentity`, `UnitLaws`, `WiredCut`, `FrozenCut`, `FrozenWires`, `ForestContraction`,
`ErasureCongruence`, `PlainRayErasure`, `PlainSiteEquivalence`, `SignTestedCut`,
`ExternalCoverage`, `StarPartitions`, `TestFrames` and `Core`, among others; in the main library,
`PartitionOrthogonality` and the constellations, placements, sites and terms below them. Three
generic lemmas that the proofs use, `presentationEquivalent_trans`, `presentationEquivalent_symm`
and `subst_siteRay`, were in G-net modules outside that closure (`GNetStaticComposition`,
`GNetConditions` and `GNetFusion`), which would have added 50 modules of G-net theory. PR E3
moves them, with `presentationEquivalent_refl`, unchanged to `LocalisedStellar.Core`, which
defines `siteRay` and already reasons about presentations. The probes reached them through
`LocalisedStellar.ErasedSeparation`, which the statements of D2 imported and which this module
does not use.

**Scope.** The localised, restricted reconstruction of `LocalisedStellar.Core`: counting classes,
on the library's ray-injective execution, #292's linear base and stable sites. Not ES2022 as
printed, and no equivalence with ES2022's semantics is claimed. MLL without units.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar

open SourceStellar

/-! ## The canonical structure and D4's two conditions -/

section D4Definitions

/-- **The star of `δ_A` at the leaf route `π`**: `[+π@0(X), −π@1(X), −π@2(X)]`. -/
def copyStar (π : List Branch) : RawStar signature :=
  listStar [siteRay true (.address (0, π)) X, siteRay false (.address (1, π)) X,
    siteRay false (.address (2, π)) X]

/-- **`δ_A`** over `A^⊥, A, A` at the roots `0, 1, 2`: one copy star per leaf route of `A`. -/
def copyArrow (A : Formula) : RawConstellation signature :=
  RawConstellation.ofList (A.leafRoutes.map copyStar)

/-- **`ε_A`** over `A^⊥` at the root `0`: the generic point `[+π@0(X)]` at each leaf route. -/
def discardArrow (A : Formula) : RawConstellation signature :=
  RawConstellation.ofList (A.leafRoutes.map fun π => unaryStar (siteRay true (.address (0, π)) X))

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **D4 (i)**: admissible `δ ∈ 𝐀(A; A, A)` and `ε ∈ 𝐀(A; )`, with one counit law, `ε ∘_b δ = id_A`
(the cut at the last entry of `δ`), and cocommutativity, `σ·δ = δ` (the exchange of the two
outputs), both up to `~E`. -/
def CounitCocomm (A : Formula) (δ ε : RawConstellation signature) : Prop :=
  IsAdmissibleArrow (rootPlacement [A.dual, A, A] 0) δ ∧
    IsAdmissibleArrow (rootPlacement [A.dual] 0) ε ∧
    ErasedEquivalent (repComp hMGU A [] [] [A.dual, A] [] ε δ) (rootIdent A) ∧
    ErasedEquivalent (named (ListIso.swap [A.dual] [A] [A] []).pos δ) δ

/-- **D4 (ii)**: a commutative `⅋`-comonoid in 𝐀, every law up to `~ps`: the two counit laws
(`ε ∘_a δ`, `ε ∘_b δ`), coassociativity (`δ ∘_a δ`, its entries `A•, b₁, a₂, b₂` put in the order
`A•, a₂, b₂, b₁`, against `δ ∘_b δ`, with the entries `A•, a₁, a₂, b₂`) and cocommutativity. -/
def CommParComonoid (A : Formula) (δ ε : RawConstellation signature) : Prop :=
  IsAdmissibleArrow (rootPlacement [A.dual, A, A] 0) δ ∧
    IsAdmissibleArrow (rootPlacement [A.dual] 0) ε ∧
    PlainSiteEquivalent (repComp hMGU A [] [] [A.dual] [A] ε δ) (rootIdent A) ∧
    PlainSiteEquivalent (repComp hMGU A [] [] [A.dual, A] [] ε δ) (rootIdent A) ∧
    PlainSiteEquivalent
      (named (ListIso.swap [A.dual] [A] [A, A] []).pos (repComp hMGU A [] [A, A] [A.dual] [A] δ δ))
      (repComp hMGU A [] [A, A] [A.dual, A] [] δ δ) ∧
    PlainSiteEquivalent (named (ListIso.swap [A.dual] [A] [A] []).pos δ) δ

end D4Definitions

/-! ## The rays of the canonical structure -/

section Rays

/-- **The rays of a constellation given by a list of stars.** -/
theorem ReusableObjects.rayRef_ofList {L : List (RawStar signature)} {k p : Nat}
    {x : Term signature} :
    (RawConstellation.ofList L).rayRef k p = some x ↔
      ∃ s, L[k]? = some s ∧ ∃ h : p < s.1, s.2 ⟨p, h⟩ = x := by
  unfold RawConstellation.rayRef RawConstellation.ofList
  cases hk : L[k]? with
  | none => simp
  | some s =>
      simp only [Option.some.injEq, exists_eq_left']
      constructor
      · intro h
        by_cases hp : p < s.1
        · rw [dite_eq_left hp] at h
          exact ⟨hp, Option.some.inj h⟩
        · rw [dite_eq_right hp] at h
          cases h
      · rintro ⟨hp, rfl⟩
        rw [dite_eq_left hp]

/-- **The rays of `δ_A`**: the star numbered by a leaf route `π` of `A` has `+π@0(X)`, `−π@1(X)`
and `−π@2(X)` at the positions `0`, `1`, `2`. -/
theorem copyArrow_rayRef {A : Formula} {k p : Nat} {x : Term signature} :
    (copyArrow A).rayRef k p = some x ↔ ∃ π, A.leafRoutes[k]? = some π ∧
      ((p = 0 ∧ x = siteRay true (.address (0, π)) X) ∨
        (p = 1 ∧ x = siteRay false (.address (1, π)) X) ∨
        (p = 2 ∧ x = siteRay false (.address (2, π)) X)) := by
  unfold copyArrow
  rw [ReusableObjects.rayRef_ofList]
  constructor
  · rintro ⟨s, hs, hp, rfl⟩
    rw [List.getElem?_map] at hs
    obtain ⟨π, hπ, rfl⟩ := Option.map_eq_some_iff.mp hs
    refine ⟨π, hπ, ?_⟩
    have hp' : p < 3 := hp
    rcases (show p = 0 ∨ p = 1 ∨ p = 2 by omega) with rfl | rfl | rfl
    · exact .inl ⟨rfl, rfl⟩
    · exact .inr (.inl ⟨rfl, rfl⟩)
    · exact .inr (.inr ⟨rfl, rfl⟩)
  · rintro ⟨π, hπ, h⟩
    refine ⟨copyStar π, by rw [List.getElem?_map, hπ]; rfl, ?_⟩
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨show 0 < 3 by decide, rfl⟩
    · exact ⟨show 1 < 3 by decide, rfl⟩
    · exact ⟨show 2 < 3 by decide, rfl⟩

/-- **The rays of `ε_A`**: the star numbered by a leaf route `π` of `A` has `+π@0(X)` alone. -/
theorem discardArrow_rayRef {A : Formula} {k p : Nat} {x : Term signature} :
    (discardArrow A).rayRef k p = some x ↔ ∃ π, A.leafRoutes[k]? = some π ∧
      p = 0 ∧ x = siteRay true (.address (0, π)) X := by
  unfold discardArrow
  rw [ReusableObjects.rayRef_ofList]
  constructor
  · rintro ⟨s, hs, hp, rfl⟩
    rw [List.getElem?_map] at hs
    obtain ⟨π, hπ, rfl⟩ := Option.map_eq_some_iff.mp hs
    have hp' : p < 1 := hp
    obtain rfl : p = 0 := by omega
    exact ⟨π, hπ, rfl, rfl⟩
  · rintro ⟨π, hπ, rfl, rfl⟩
    exact ⟨_, by rw [List.getElem?_map, hπ]; rfl, show 0 < 1 by decide, rfl⟩

theorem copyArrow_isSome {A : Formula} {k : Nat} :
    (copyArrow A k).isSome ↔ k < A.leafRoutes.length := by
  unfold copyArrow
  rw [RawConstellation.ofList_isSome_iff, List.length_map]

theorem discardArrow_isSome {A : Formula} {k : Nat} :
    (discardArrow A k).isSome ↔ k < A.leafRoutes.length := by
  unfold discardArrow
  rw [RawConstellation.ofList_isSome_iff, List.length_map]

end Rays

/-! ## A `⅋` of negative literals -/

section NegPar

/-- **Every leaf of a `⅋` of negative literals is negative.** -/
theorem IsNegPar.route_negative : ∀ {A : Formula}, IsNegPar A → ∀ {π : List Branch},
    π ∈ A.leafRoutes → LocalisedStellar.isNegativeRoute A π = true
  | _, .negAtom _, π, h => by
      simp only [Formula.leafRoutes, List.mem_singleton] at h
      subst h
      rfl
  | _, .par hB hC, π, h => by
      simp only [Formula.leafRoutes, List.mem_append, List.mem_map] at h
      rcases h with ⟨π', hπ', rfl⟩ | ⟨π', hπ', rfl⟩
      · exact hB.route_negative hπ'
      · exact hC.route_negative hπ'

/-- **Every leaf of its dual is positive.** -/
theorem IsNegPar.dual_route_positive {A : Formula} (hA : IsNegPar A) {π : List Branch}
    (h : π ∈ A.leafRoutes) : LocalisedStellar.isNegativeRoute A.dual π = false := by
  rw [isNegativeRoute_dual A h, hA.route_negative h]
  rfl

end NegPar

/-! ## The placements of the canonical structure -/

section Placements

/-- **The leaf sites of a formula at a root**, by their routes. -/
theorem ReusableObjects.formulaSites_root {C : Formula} {k : Nat} {ℓ : StableSite} :
    formulaSites C (k, []) ℓ ↔ ∃ π ∈ C.leafRoutes, ℓ = .address (k, π) := by
  rw [formulaSites_iff_route]
  simp only [List.nil_append]

/-- **The sites of `⊢ A^⊥, A, A` at the roots `0, 1, 2`.** -/
theorem copyPlacement_sites {A : Formula} {ℓ : StableSite} :
    placedSites (rootPlacement [A.dual, A, A] 0) ℓ ↔ ∃ π ∈ A.leafRoutes,
      ℓ = .address (0, π) ∨ ℓ = .address (1, π) ∨ ℓ = .address (2, π) := by
  show placedSites [(A.dual, (0, [])), (A, (1, [])), (A, (2, []))] ℓ ↔ _
  rw [placedSites_cons, placedSites_cons, placedSites_cons]
  simp only [sitesUnion, ReusableObjects.formulaSites_root, Formula.leafRoutes_dual]
  constructor
  · rintro (⟨π, hπ, rfl⟩ | ⟨π, hπ, rfl⟩ | ⟨π, hπ, rfl⟩ | ⟨c, hc, -⟩)
    · exact ⟨π, hπ, .inl rfl⟩
    · exact ⟨π, hπ, .inr (.inl rfl)⟩
    · exact ⟨π, hπ, .inr (.inr rfl)⟩
    · cases hc
  · rintro ⟨π, hπ, rfl | rfl | rfl⟩
    · exact .inl ⟨π, hπ, rfl⟩
    · exact .inr (.inl ⟨π, hπ, rfl⟩)
    · exact .inr (.inr (.inl ⟨π, hπ, rfl⟩))

/-- **The sites of `⊢ A^⊥` at the root `0`.** -/
theorem discardPlacement_sites {A : Formula} {ℓ : StableSite} :
    placedSites (rootPlacement [A.dual] 0) ℓ ↔ ∃ π ∈ A.leafRoutes, ℓ = .address (0, π) := by
  show placedSites [(A.dual, (0, []))] ℓ ↔ _
  rw [placedSites_cons]
  simp only [sitesUnion, ReusableObjects.formulaSites_root, Formula.leafRoutes_dual]
  constructor
  · rintro (h | ⟨c, hc, -⟩)
    · exact h
    · cases hc
  · exact .inl

variable {A : Formula} (hA : IsNegPar A)
include hA

/-- **The members' signs of `⊢ A^⊥, A, A`**: positive at the root `0`, negative at `1` and `2`. -/
theorem copyPlacement_sign {π : List Branch} (hπ : π ∈ A.leafRoutes) :
    placedSign (rootPlacement [A.dual, A, A] 0) (.address (0, π)) = true ∧
      placedSign (rootPlacement [A.dual, A, A] 0) (.address (1, π)) = false ∧
      placedSign (rootPlacement [A.dual, A, A] 0) (.address (2, π)) = false := by
  have hΘ := rootPlacement_apart [A.dual, A, A] 0
  have hπ' : π ∈ A.dual.leafRoutes := by rw [Formula.leafRoutes_dual]; exact hπ
  have h0 := placedSign_eq_leafSign hΘ (c := (A.dual, (0, []))) (List.mem_cons_self)
    (formulaSites_of_route A.dual (0, []) hπ')
  have h1 := placedSign_eq_leafSign hΘ (c := (A, (1, [])))
    (List.mem_cons_of_mem _ List.mem_cons_self) (formulaSites_of_route A (1, []) hπ)
  have h2 := placedSign_eq_leafSign hΘ (c := (A, (2, [])))
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    (formulaSites_of_route A (2, []) hπ)
  have l0 := leafSign_route A.dual (0, []) hπ'
  have l1 := leafSign_route A (1, []) hπ
  have l2 := leafSign_route A (2, []) hπ
  simp only [List.nil_append] at h0 h1 h2 l0 l1 l2
  rw [h0, h1, h2, l0, l1, l2, hA.dual_route_positive hπ, hA.route_negative hπ]
  exact ⟨rfl, rfl, rfl⟩

/-- **The members' sign of `⊢ A^⊥`**: positive. -/
theorem discardPlacement_sign {π : List Branch} (hπ : π ∈ A.leafRoutes) :
    placedSign (rootPlacement [A.dual] 0) (.address (0, π)) = true := by
  have hΘ := rootPlacement_apart [A.dual] 0
  have hπ' : π ∈ A.dual.leafRoutes := by rw [Formula.leafRoutes_dual]; exact hπ
  have h0 := placedSign_eq_leafSign hΘ (c := (A.dual, (0, []))) (List.mem_cons_self)
    (formulaSites_of_route A.dual (0, []) hπ')
  have l0 := leafSign_route A.dual (0, []) hπ'
  simp only [List.nil_append] at h0 l0
  rw [h0, l0, hA.dual_route_positive hπ]
  rfl

end Placements

/-! ## Conditions (a), (b) and (d) -/

section Sides

variable {A : Formula}

/-- **The rays of `δ_A`, in one form**: at the position `p < 3` of the star of the route `π`, the
ray at the leaf `(p, π)`, positive at `0` and negative at `1` and `2`. -/
theorem copyArrow_rayRef' {k p : Nat} {x : Term signature} (h : (copyArrow A).rayRef k p = some x) :
    ∃ π, A.leafRoutes[k]? = some π ∧ p < 3 ∧
      x = siteRay (decide (p = 0)) (.address (p, π)) X := by
  obtain ⟨π, hπ, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := copyArrow_rayRef.mp h
  · exact ⟨π, hπ, by decide, rfl⟩
  · exact ⟨π, hπ, by decide, rfl⟩
  · exact ⟨π, hπ, by decide, rfl⟩

theorem copyArrow_rayRef_of {k p : Nat} {π : List Branch} (hπ : A.leafRoutes[k]? = some π)
    (hp : p < 3) :
    (copyArrow A).rayRef k p = some (siteRay (decide (p = 0)) (.address (p, π)) X) := by
  refine copyArrow_rayRef.mpr ⟨π, hπ, ?_⟩
  rcases (show p = 0 ∨ p = 1 ∨ p = 2 by omega) with rfl | rfl | rfl
  · exact .inl ⟨rfl, rfl⟩
  · exact .inr (.inl ⟨rfl, rfl⟩)
  · exact .inr (.inr ⟨rfl, rfl⟩)

/-- **One route per star**: two stars numbered by one route are one star. -/
theorem ReusableObjects.route_index_inj {k k' : Nat} {π : List Branch}
    (h : A.leafRoutes[k]? = some π)
    (h' : A.leafRoutes[k']? = some π) : k = k' :=
  (List.Nodup.getElem?_inj (List.getElem?_eq_some_iff.mp h).1 (Formula.leafRoutes_nodup A)).mp
    (h.trans h'.symm)

variable (hA : IsNegPar A)
include hA

/-- **The sign of a ray of `δ_A` is the members' sign of its leaf.** -/
theorem copyArrow_sign {p : Nat} {π : List Branch} (hπ : π ∈ A.leafRoutes) (hp : p < 3) :
    decide (p = 0) = placedSign (rootPlacement [A.dual, A, A] 0) (.address (p, π)) := by
  obtain ⟨h0, h1, h2⟩ := copyPlacement_sign hA hπ
  rcases (show p = 0 ∨ p = 1 ∨ p = 2 by omega) with rfl | rfl | rfl
  · rw [h0]; rfl
  · rw [h1]; rfl
  · rw [h2]; rfl

/-- **(a) for `δ_A`**: a vehicle side of `⊢ A^⊥, A, A`. -/
theorem copyArrow_vehicleSide :
    VehicleSide (copyArrow A) (placedSites (rootPlacement [A.dual, A, A] 0))
      (placedSign (rootPlacement [A.dual, A, A] 0)) where
  isSiteRay {k p x} h := by
    obtain ⟨π, hπ, hp, rfl⟩ := copyArrow_rayRef' h
    have hmem := List.mem_of_getElem? hπ
    refine ⟨.address (p, π), X, copyPlacement_sites.mpr ⟨π, hmem, ?_⟩, plainTerm_X, ?_⟩
    · rcases (show p = 0 ∨ p = 1 ∨ p = 2 by omega) with rfl | rfl | rfl
      · exact .inl rfl
      · exact .inr (.inl rfl)
      · exact .inr (.inr rfl)
    · rw [← copyArrow_sign hA hmem hp]
  uniq {ℓ k p k' p' w w'} h h' := by
    obtain ⟨π, hπ, hp, e⟩ := copyArrow_rayRef' h
    obtain ⟨π', hπ', hp', e'⟩ := copyArrow_rayRef' h'
    obtain ⟨-, rfl, -⟩ := siteRay_inj e
    obtain ⟨-, he, -⟩ := siteRay_inj e'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (StableSite.address.inj he)
    rw [ReusableObjects.route_index_inj hπ hπ']

/-- **(a) for `δ_A`, its coverage**: every leaf of `⊢ A^⊥, A, A` is held by a star. -/
theorem copyArrow_cover {ℓ : StableSite} (hℓ : placedSites (rootPlacement [A.dual, A, A] 0) ℓ) :
    ∃ k, HoldsSite (copyArrow A) (placedSign (rootPlacement [A.dual, A, A] 0)) k ℓ := by
  obtain ⟨π, hπ, hℓ⟩ := copyPlacement_sites.mp hℓ
  obtain ⟨k, hk⟩ := List.getElem?_of_mem hπ
  obtain ⟨p, hp, rfl⟩ : ∃ p, p < 3 ∧ ℓ = .address (p, π) := by
    rcases hℓ with rfl | rfl | rfl
    · exact ⟨0, by decide, rfl⟩
    · exact ⟨1, by decide, rfl⟩
    · exact ⟨2, by decide, rfl⟩
  refine ⟨k, p, X, ?_⟩
  rw [← copyArrow_sign hA hπ hp]
  exact copyArrow_rayRef_of hk hp

omit hA in
theorem copyArrow_vars : VariablePayloads (copyArrow A) := by
  intro k p b ℓ t h
  obtain ⟨π, -, -, e⟩ := copyArrow_rayRef' h
  obtain ⟨-, -, rfl⟩ := siteRay_inj e
  exact ⟨0, rfl⟩

theorem copyArrow_holds {k : Nat} (hk : (copyArrow A k).isSome) :
    ∃ ℓ, HoldsSite (copyArrow A) (placedSign (rootPlacement [A.dual, A, A] 0)) k ℓ := by
  have hlt := copyArrow_isSome.mp hk
  have hπ : A.leafRoutes[k]? = some A.leafRoutes[k] := List.getElem?_eq_getElem hlt
  refine ⟨.address (0, A.leafRoutes[k]), 0, X, ?_⟩
  rw [← copyArrow_sign hA (List.getElem_mem hlt) (by decide)]
  exact copyArrow_rayRef_of hπ (by decide)

end Sides

section DiscardSides

variable {A : Formula}

theorem discardArrow_rayRef' {k p : Nat} {x : Term signature}
    (h : (discardArrow A).rayRef k p = some x) :
    ∃ π, A.leafRoutes[k]? = some π ∧ p = 0 ∧ x = siteRay true (.address (0, π)) X :=
  discardArrow_rayRef.mp h

variable (hA : IsNegPar A)
include hA

/-- **(a) for `ε_A`**: a vehicle side of `⊢ A^⊥`. -/
theorem discardArrow_vehicleSide :
    VehicleSide (discardArrow A) (placedSites (rootPlacement [A.dual] 0))
      (placedSign (rootPlacement [A.dual] 0)) where
  isSiteRay {k p x} h := by
    obtain ⟨π, hπ, rfl, rfl⟩ := discardArrow_rayRef' h
    have hmem := List.mem_of_getElem? hπ
    exact ⟨.address (0, π), X, discardPlacement_sites.mpr ⟨π, hmem, rfl⟩, plainTerm_X,
      by rw [discardPlacement_sign hA hmem]⟩
  uniq {ℓ k p k' p' w w'} h h' := by
    obtain ⟨π, hπ, rfl, e⟩ := discardArrow_rayRef' h
    obtain ⟨π', hπ', rfl, e'⟩ := discardArrow_rayRef' h'
    obtain ⟨-, rfl, -⟩ := siteRay_inj e
    obtain ⟨-, he, -⟩ := siteRay_inj e'
    obtain ⟨-, rfl⟩ := Prod.mk.inj (StableSite.address.inj he)
    rw [ReusableObjects.route_index_inj hπ hπ']

theorem discardArrow_cover {ℓ : StableSite} (hℓ : placedSites (rootPlacement [A.dual] 0) ℓ) :
    ∃ k, HoldsSite (discardArrow A) (placedSign (rootPlacement [A.dual] 0)) k ℓ := by
  obtain ⟨π, hπ, rfl⟩ := discardPlacement_sites.mp hℓ
  obtain ⟨k, hk⟩ := List.getElem?_of_mem hπ
  refine ⟨k, 0, X, ?_⟩
  rw [discardPlacement_sign hA hπ]
  exact discardArrow_rayRef.mpr ⟨π, hk, rfl, rfl⟩

omit hA in
theorem discardArrow_vars : VariablePayloads (discardArrow A) := by
  intro k p b ℓ t h
  obtain ⟨π, -, -, e⟩ := discardArrow_rayRef' h
  obtain ⟨-, -, rfl⟩ := siteRay_inj e
  exact ⟨0, rfl⟩

theorem discardArrow_holds {k : Nat} (hk : (discardArrow A k).isSome) :
    ∃ ℓ, HoldsSite (discardArrow A) (placedSign (rootPlacement [A.dual] 0)) k ℓ := by
  have hlt := discardArrow_isSome.mp hk
  have hπ : A.leafRoutes[k]? = some A.leafRoutes[k] := List.getElem?_eq_getElem hlt
  refine ⟨.address (0, A.leafRoutes[k]), 0, X, ?_⟩
  rw [discardPlacement_sign hA (List.getElem_mem hlt)]
  exact discardArrow_rayRef.mpr ⟨_, hπ, rfl, rfl⟩

end DiscardSides

/-! ## Condition (e): the witness partitions of the duals -/

section Witnesses

open SitePartition (Part IsPart Tree Forest BlockPath Dom DualWitFamily Wit single union fuse empty
  Orth comp NoEmpty Setting tree_of_compose forest_of_singletons forest_symm)

/-- **The witness partitions of a `⅋` of negative literals are one block**: its sites. -/
theorem IsNegPar.wit_oneBlock : ∀ {A : Formula}, IsNegPar A → ∀ {w : SequentVertex} {W : Part},
    Wit A w W → ∀ x y, W x y ↔ formulaSites A w x ∧ formulaSites A w y
  | _, .negAtom _, w, W, h, x, y => by
      change W = single (.address w) at h
      subst h
      exact Iff.rfl
  | _, .par (A := B) (B := C) hB hC, w, W, ⟨W₁, W₂, a, b, h₁, h₂, ha, hb, e⟩, x, y => by
      subst e
      have e₁ := hB.wit_oneBlock h₁
      have e₂ := hC.wit_oneBlock h₂
      have ha' := ((e₁ a a).mp ha).1
      have hb' := ((e₂ b b).mp hb).1
      show W₁ x y ∨ W₂ x y ∨ (W₁ x a ∧ W₂ y b) ∨ (W₂ x b ∧ W₁ y a) ↔
        (formulaSites B (child w .left) x ∨ formulaSites C (child w .right) x) ∧
          (formulaSites B (child w .left) y ∨ formulaSites C (child w .right) y)
      rw [e₁, e₂, e₁, e₂, e₂, e₁]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨⟨h1, -⟩, ⟨h2, -⟩⟩ | ⟨⟨h1, -⟩, ⟨h2, -⟩⟩)
        · exact ⟨.inl h1, .inl h2⟩
        · exact ⟨.inr h1, .inr h2⟩
        · exact ⟨.inl h1, .inr h2⟩
        · exact ⟨.inr h1, .inl h2⟩
      · rintro ⟨hx | hx, hy | hy⟩
        · exact .inl ⟨hx, hy⟩
        · exact .inr (.inr (.inl ⟨⟨hx, ha'⟩, ⟨hy, hb'⟩⟩))
        · exact .inr (.inr (.inr ⟨⟨hx, hb'⟩, ⟨hy, ha'⟩⟩))
        · exact .inr (.inl ⟨hx, hy⟩)

/-- **The witness partitions of its dual, a `⊗` of atoms, are discrete**: one block per site. -/
theorem IsNegPar.wit_dual_discrete : ∀ {A : Formula}, IsNegPar A → ∀ {w : SequentVertex}
    {W : Part}, Wit A.dual w W → ∀ x y, W x y ↔ x = y ∧ formulaSites A w x
  | _, .negAtom _, w, W, h, x, y => by
      change W = single (.address w) at h
      subst h
      show x = .address w ∧ y = .address w ↔ x = y ∧ x = .address w
      constructor
      · rintro ⟨rfl, rfl⟩
        exact ⟨rfl, rfl⟩
      · rintro ⟨rfl, rfl⟩
        exact ⟨rfl, rfl⟩
  | _, .par (A := B) (B := C) hB hC, w, W, ⟨W₁, W₂, h₁, h₂, e⟩, x, y => by
      subst e
      have e₁ := hB.wit_dual_discrete h₁
      have e₂ := hC.wit_dual_discrete h₂
      show W₁ x y ∨ W₂ x y ↔
        x = y ∧ (formulaSites B (child w .left) x ∨ formulaSites C (child w .right) x)
      rw [e₁, e₂]
      constructor
      · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩)
        · exact ⟨rfl, .inl h⟩
        · exact ⟨rfl, .inr h⟩
      · rintro ⟨rfl, h | h⟩
        · exact .inl ⟨rfl, h⟩
        · exact .inr ⟨rfl, h⟩

variable {A : Formula}

/-- **The one block of the leaves at the root `0`.** -/
def copyX (A : Formula) : Part := fun x y => formulaSites A (0, []) x ∧ formulaSites A (0, []) y

/-- **The singletons of the leaves at the roots `1` and `2`.** -/
def copyY (A : Formula) : Part :=
  fun x y => x = y ∧ (formulaSites A (1, []) x ∨ formulaSites A (2, []) x)

/-- **Every member of the dual witness family of `⊢ A^⊥, A, A`** is the block of the leaves at `0`
with the singletons at `1` and `2`. -/
theorem copy_dualWitFamily (hA : IsNegPar A) {W : Part}
    (hW : DualWitFamily (rootPlacement [A.dual, A, A] 0) W) : W = union (copyX A) (copyY A) := by
  obtain ⟨W₁, W', h₁, ⟨W₂, W'', h₂, ⟨W₃, W₄, h₃, h₄, rfl⟩, rfl⟩, rfl⟩ := hW
  change W₄ = empty at h₄
  subst h₄
  rw [Formula.dual_dual] at h₁
  have e₁ := hA.wit_oneBlock h₁
  have e₂ := hA.wit_dual_discrete h₂
  have e₃ := hA.wit_dual_discrete h₃
  funext x y
  apply propext
  show W₁ x y ∨ W₂ x y ∨ W₃ x y ∨ False ↔ copyX A x y ∨ copyY A x y
  rw [e₁, e₂, e₃]
  unfold copyX copyY
  constructor
  · rintro (h | ⟨rfl, h⟩ | ⟨rfl, h⟩ | h)
    · exact .inl h
    · exact .inr ⟨rfl, .inl h⟩
    · exact .inr ⟨rfl, .inr h⟩
    · exact h.elim
  · rintro (h | ⟨rfl, h | h⟩)
    · exact .inl h
    · exact .inr (.inl ⟨rfl, h⟩)
    · exact .inr (.inr (.inl ⟨rfl, h⟩))

/-- **Every member of the dual witness family of `⊢ A^⊥`** is the block of the leaves at `0`. -/
theorem discard_dualWitFamily (hA : IsNegPar A) {W : Part}
    (hW : DualWitFamily (rootPlacement [A.dual] 0) W) : W = union (copyX A) empty := by
  obtain ⟨W₁, W', h₁, h', rfl⟩ := hW
  change W' = empty at h'
  subst h'
  rw [Formula.dual_dual] at h₁
  have e₁ := hA.wit_oneBlock h₁
  funext x y
  apply propext
  show W₁ x y ∨ False ↔ copyX A x y ∨ False
  rw [e₁]
  rfl

end Witnesses

section Trees

open SitePartition (Part IsPart Tree Forest BlockPath Dom DualWitFamily Wit single union fuse empty
  Orth comp NoEmpty Setting tree_of_compose forest_of_singletons forest_symm)

variable {A : Formula} (hA : IsNegPar A)
include hA

/-- **The leaves held by a star of `δ_A`**: those of its route. -/
theorem copyArrow_holds_iff {k : Nat} {ℓ : StableSite} :
    HoldsSite (copyArrow A) (placedSign (rootPlacement [A.dual, A, A] 0)) k ℓ ↔
      ∃ π p, A.leafRoutes[k]? = some π ∧ p < 3 ∧ ℓ = .address (p, π) := by
  constructor
  · rintro ⟨p, t, h⟩
    obtain ⟨π, hπ, hp, e⟩ := copyArrow_rayRef' h
    obtain ⟨-, rfl, -⟩ := siteRay_inj e
    exact ⟨π, p, hπ, hp, rfl⟩
  · rintro ⟨π, p, hπ, hp, rfl⟩
    refine ⟨p, X, ?_⟩
    rw [← copyArrow_sign hA (List.mem_of_getElem? hπ) hp]
    exact copyArrow_rayRef_of hπ hp

/-- **The star partition of `δ_A`**: one block `{(0, π), (1, π), (2, π)}` per route. -/
theorem copyArrow_starPartition_iff {x y : StableSite} :
    starPartition (copyArrow A) (placedSign (rootPlacement [A.dual, A, A] 0)) x y ↔
      ∃ π ∈ A.leafRoutes, ∃ p q, p < 3 ∧ q < 3 ∧ x = .address (p, π) ∧ y = .address (q, π) := by
  constructor
  · rintro ⟨k, hx, hy⟩
    obtain ⟨π, p, hπ, hp, rfl⟩ := (copyArrow_holds_iff hA).mp hx
    obtain ⟨π', q, hπ', hq, rfl⟩ := (copyArrow_holds_iff hA).mp hy
    obtain rfl : π = π' := Option.some.inj (hπ.symm.trans hπ')
    exact ⟨π, List.mem_of_getElem? hπ, p, q, hp, hq, rfl, rfl⟩
  · rintro ⟨π, hπ, p, q, hp, hq, rfl, rfl⟩
    obtain ⟨k, hk⟩ := List.getElem?_of_mem hπ
    exact ⟨k, (copyArrow_holds_iff hA).mpr ⟨π, p, hk, hp, rfl⟩,
      (copyArrow_holds_iff hA).mpr ⟨π, q, hk, hq, rfl⟩⟩

/-- **The route of a site.** -/
def ReusableObjects.routeOf (ℓ : StableSite) : List Branch := ℓ.vertex.2

omit hA in
theorem ReusableObjects.routeOf_address (k : Nat) (π : List Branch) :
    ReusableObjects.routeOf (.address (k, π)) = π := rfl

/-- **(e) for `δ_A`**: its star partition is a tree with every union of witness partitions of the
duals, by the composition lemma: contract the singletons at the roots `1` and `2`, and the
partition left at the root `0` is discrete, a tree with the one block there. -/
theorem copyArrow_tree {N : Nat}
    (hN : ∀ ℓ, placedSites (rootPlacement [A.dual, A, A] 0) ℓ → ℓ.key < N) :
    Orth N (DualWitFamily (rootPlacement [A.dual, A, A] 0))
      (starPartition (copyArrow A) (placedSign (rootPlacement [A.dual, A, A] 0))) := by
  intro W hW
  rw [copy_dualWitFamily hA hW]
  let Q := starPartition (copyArrow A) (placedSign (rootPlacement [A.dual, A, A] 0))
  let L₁ : StableSite → Prop := formulaSites A (0, [])
  have hQ : ∀ x y, Q x y ↔ ∃ π ∈ A.leafRoutes, ∃ p q, p < 3 ∧ q < 3 ∧ x = .address (p, π) ∧
      y = .address (q, π) := fun x y => copyArrow_starPartition_iff hA
  have hL₁ : ∀ x, L₁ x ↔ ∃ π ∈ A.leafRoutes, x = .address (0, π) :=
    fun x => ReusableObjects.formulaSites_root
  have S : Setting L₁ Q (copyX A) (copyY A) :=
    ⟨isPart_starPartition ⟨(copyArrow_vehicleSide hA).uniq⟩,
      ⟨fun h => ⟨h.2, h.1⟩, fun h h' => ⟨h.1, h'.2⟩⟩,
      ⟨fun ⟨e, h⟩ => ⟨e.symm, e ▸ h⟩, fun ⟨e, h⟩ ⟨e', _⟩ => ⟨e.trans e', h⟩⟩,
      fun _ h => h.1, fun ℓ h hl => by
        obtain ⟨π, -, rfl⟩ := (hL₁ ℓ).mp hl
        rcases h.2 with h | h
        · obtain ⟨π', -, e⟩ := ReusableObjects.formulaSites_root.mp h
          cases Prod.mk.inj (StableSite.address.inj e) |>.1
        · obtain ⟨π', -, e⟩ := ReusableObjects.formulaSites_root.mp h
          cases Prod.mk.inj (StableSite.address.inj e) |>.1⟩
  -- the bound on the domain
  have hNd : ∀ ℓ, Dom Q (copyY A) ℓ → ℓ.key < N := by
    intro ℓ h
    apply hN
    rcases h with h | ⟨-, h | h⟩
    · obtain ⟨π, hπ, p, -, hp, -, rfl, -⟩ := (hQ ℓ ℓ).mp h
      refine copyPlacement_sites.mpr ⟨π, hπ, ?_⟩
      rcases (show p = 0 ∨ p = 1 ∨ p = 2 by omega) with rfl | rfl | rfl
      · exact .inl rfl
      · exact .inr (.inl rfl)
      · exact .inr (.inr rfl)
    · obtain ⟨π, hπ, rfl⟩ := ReusableObjects.formulaSites_root.mp h
      exact copyPlacement_sites.mpr ⟨π, hπ, .inr (.inl rfl)⟩
    · obtain ⟨π, hπ, rfl⟩ := ReusableObjects.formulaSites_root.mp h
      exact copyPlacement_sites.mpr ⟨π, hπ, .inr (.inr rfl)⟩
  have hf : Forest N Q (copyY A) := forest_of_singletons fun _ _ h => h.1
  -- every component meets the root `0`
  have hne : NoEmpty Q (copyY A) L₁ := by
    intro z hz
    obtain ⟨π, hπ, p, hp, rfl⟩ : ∃ π ∈ A.leafRoutes, ∃ p, p < 3 ∧ z = .address (p, π) := by
      rcases hz with h | ⟨-, h | h⟩
      · obtain ⟨π, hπ, p, -, hp, -, rfl, -⟩ := (hQ z z).mp h
        exact ⟨π, hπ, p, hp, rfl⟩
      · obtain ⟨π, hπ, rfl⟩ := ReusableObjects.formulaSites_root.mp h
        exact ⟨π, hπ, 1, by decide, rfl⟩
      · obtain ⟨π, hπ, rfl⟩ := ReusableObjects.formulaSites_root.mp h
        exact ⟨π, hπ, 2, by decide, rfl⟩
    exact ⟨.address (0, π), (hL₁ _).mpr ⟨π, hπ, rfl⟩,
      (hQ _ _).mpr ⟨π, hπ, 0, 0, by decide, by decide, rfl, rfl⟩,
      .left ((hQ _ _).mpr ⟨π, hπ, 0, p, by decide, hp, rfl, rfl⟩)⟩
  -- a block path keeps the route
  have hroute : ∀ {x y}, BlockPath Q (copyY A) x y →
      ReusableObjects.routeOf x = ReusableObjects.routeOf y := by
    intro x y h
    induction h with
    | left h =>
        obtain ⟨π, -, p, q, -, -, rfl, rfl⟩ := (hQ _ _).mp h
        rfl
    | right h => rw [h.1]
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  have hc : ∀ x y, comp Q (copyY A) L₁ x y → x = y := by
    rintro x y ⟨hx, -, hy, -, hp⟩
    obtain ⟨π, -, rfl⟩ := (hL₁ x).mp hx
    obtain ⟨π', -, rfl⟩ := (hL₁ y).mp hy
    have := hroute hp
    rw [ReusableObjects.routeOf_address, ReusableObjects.routeOf_address] at this
    rw [this]
  have ht : Tree N (comp Q (copyY A) L₁) (copyX A) := by
    refine ⟨forest_symm (forest_of_singletons hc), fun x y hx hy => .right ⟨?_, ?_⟩, ?_⟩
    · exact hx.elim (fun h => h.1) (fun h => h.1)
    · exact hy.elim (fun h => h.1) (fun h => h.1)
    · obtain ⟨ℓ, hℓ⟩ := SitePartition.formulaSites_nonempty A (0, [])
      exact ⟨ℓ, .inr ⟨hℓ, hℓ⟩⟩
  exact (tree_of_compose S hNd hf hne ht).symm

end Trees

section DiscardTree

open SitePartition (Part IsPart Tree Forest BlockPath Dom DualWitFamily Wit single union fuse empty
  Orth comp NoEmpty Setting tree_of_compose forest_of_singletons forest_symm)

variable {A : Formula} (hA : IsNegPar A)
include hA

theorem discardArrow_holds_iff {k : Nat} {ℓ : StableSite} :
    HoldsSite (discardArrow A) (placedSign (rootPlacement [A.dual] 0)) k ℓ ↔
      ∃ π, A.leafRoutes[k]? = some π ∧ ℓ = .address (0, π) := by
  constructor
  · rintro ⟨p, t, h⟩
    obtain ⟨π, hπ, -, e⟩ := discardArrow_rayRef' h
    obtain ⟨-, rfl, -⟩ := siteRay_inj e
    exact ⟨π, hπ, rfl⟩
  · rintro ⟨π, hπ, rfl⟩
    refine ⟨0, X, ?_⟩
    rw [discardPlacement_sign hA (List.mem_of_getElem? hπ)]
    exact discardArrow_rayRef.mpr ⟨π, hπ, rfl, rfl⟩

/-- **(e) for `ε_A`**: its star partition, the singletons of the leaves, is a tree with the one
block of the leaves, the only union of witness partitions of the duals. -/
theorem discardArrow_tree {N : Nat} :
    Orth N (DualWitFamily (rootPlacement [A.dual] 0))
      (starPartition (discardArrow A) (placedSign (rootPlacement [A.dual] 0))) := by
  intro W hW
  rw [discard_dualWitFamily hA hW]
  have hQ : ∀ x y, starPartition (discardArrow A) (placedSign (rootPlacement [A.dual] 0)) x y →
      x = y ∧ formulaSites A (0, []) x := by
    rintro x y ⟨k, hx, hy⟩
    obtain ⟨π, hπ, rfl⟩ := (discardArrow_holds_iff hA).mp hx
    obtain ⟨π', hπ', rfl⟩ := (discardArrow_holds_iff hA).mp hy
    obtain rfl : π = π' := Option.some.inj (hπ.symm.trans hπ')
    exact ⟨rfl, ReusableObjects.formulaSites_root.mpr ⟨π, List.mem_of_getElem? hπ, rfl⟩⟩
  have hdom : ∀ x, Dom (union (copyX A) empty)
      (starPartition (discardArrow A) (placedSign (rootPlacement [A.dual] 0))) x →
        formulaSites A (0, []) x := by
    rintro x (h | h)
    · rcases h with h | h
      · exact h.1
      · exact h.elim
    · exact (hQ x x h).2
  refine ⟨forest_of_singletons fun x y h => (hQ x y h).1, fun x y hx hy => .left (.inl ⟨hdom x hx,
    hdom y hy⟩), ?_⟩
  obtain ⟨ℓ, hℓ⟩ := SitePartition.formulaSites_nonempty A (0, [])
  exact ⟨ℓ, .inl (.inl ⟨hℓ, hℓ⟩)⟩

end DiscardTree

/-! ## Condition (c), and the memberships -/

section Members

/-- **The literals at a route of a `⅋` of negative literals**: `Xᵢ^⊥` in `A`, `Xᵢ` in `A^⊥`, for
one atom index `i`, at every address. -/
theorem IsNegPar.literalAt : ∀ {A : Formula}, IsNegPar A → ∀ {π : List Branch},
    π ∈ A.leafRoutes → ∃ i, ∀ w : SequentVertex,
      LiteralAt A w (.address (w.1, w.2 ++ π)) (.negAtom i) (w.1, w.2 ++ π) ∧
        LiteralAt A.dual w (.address (w.1, w.2 ++ π)) (.atom i) (w.1, w.2 ++ π)
  | _, .negAtom i, π, h => by
      simp only [Formula.leafRoutes, List.mem_singleton] at h
      subst h
      refine ⟨i, fun w => ?_⟩
      simp only [List.append_nil]
      exact ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩⟩
  | _, .par hB hC, π, h => by
      simp only [Formula.leafRoutes, List.mem_append, List.mem_map] at h
      rcases h with ⟨π', hπ', rfl⟩ | ⟨π', hπ', rfl⟩
      · obtain ⟨i, hi⟩ := hB.literalAt hπ'
        refine ⟨i, fun w => ?_⟩
        have h := hi (child w .left)
        simp only [child, List.append_assoc, List.singleton_append] at h
        exact ⟨.inl h.1, .inl h.2⟩
      · obtain ⟨i, hi⟩ := hC.literalAt hπ'
        refine ⟨i, fun w => ?_⟩
        have h := hi (child w .right)
        simp only [child, List.append_assoc, List.singleton_append] at h
        exact ⟨.inr h.1, .inr h.2⟩

variable {A : Formula} (hA : IsNegPar A)
include hA

/-- **The atom at a leaf of `⊢ A^⊥, A, A`**, the same at the three roots. -/
theorem copyPlacement_atom {π : List Branch} (hπ : π ∈ A.leafRoutes) :
    ∃ i, ∀ q, q < 3 → PlacedAtom (rootPlacement [A.dual, A, A] 0) (.address (q, π)) i := by
  obtain ⟨i, hi⟩ := hA.literalAt hπ
  refine ⟨i, fun q hq => ?_⟩
  rcases (show q = 0 ∨ q = 1 ∨ q = 2 by omega) with rfl | rfl | rfl
  · have h := (hi (0, [])).2
    simp only [List.nil_append] at h
    exact .inl ⟨(A.dual, (0, [])), List.mem_cons_self, _, h⟩
  · have h := (hi (1, [])).1
    simp only [List.nil_append] at h
    exact .inr ⟨(A, (1, [])), List.mem_cons_of_mem _ List.mem_cons_self, _, h⟩
  · have h := (hi (2, [])).1
    simp only [List.nil_append] at h
    exact .inr ⟨(A, (2, [])), List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),
      _, h⟩

/-- **(c) for `δ_A`**: a star's variable sits at leaves of one atom, positive once. -/
theorem copyArrow_classes : VariableClasses (rootPlacement [A.dual, A, A] 0) (copyArrow A) := by
  intro k p p' b b' ℓ ℓ' z h h'
  obtain ⟨π, hπ, hp, e⟩ := copyArrow_rayRef' h
  obtain ⟨π', hπ', hp', e'⟩ := copyArrow_rayRef' h'
  obtain rfl : π = π' := Option.some.inj (hπ.symm.trans hπ')
  obtain ⟨rfl, rfl, -⟩ := siteRay_inj e
  obtain ⟨rfl, rfl, -⟩ := siteRay_inj e'
  obtain ⟨i, hi⟩ := copyPlacement_atom hA (List.mem_of_getElem? hπ)
  refine ⟨⟨i, hi p hp, hi p' hp'⟩, fun hb hb' => ?_⟩
  have h₁ := of_decide_eq_true hb
  have h₂ := of_decide_eq_true hb'
  omega

omit hA in
/-- **Every star of `δ_A` has a polar pair**, `+π@0(X)` and `−π@1(X)`: one of the conditions that
`GNet` asks of its stars, with (a), (b), (d) and (e) (`copyArrow_variableSide`) and (c)
(`copyArrow_classes`). -/
theorem copyArrow_polar : PolarConflict (copyArrow A) := by
  intro k hk
  have hlt := copyArrow_isSome.mp hk
  have hπ : A.leafRoutes[k]? = some A.leafRoutes[k] := List.getElem?_eq_getElem hlt
  exact ⟨0, 1, true, .address (0, A.leafRoutes[k]), .address (1, A.leafRoutes[k]), 0,
    copyArrow_rayRef_of hπ (by decide), copyArrow_rayRef_of hπ (by decide)⟩

/-- **(a), (b), (d) and (e) for `δ_A`** (`VariableSide`). -/
theorem copyArrow_variableSide : VariableSide (rootPlacement [A.dual, A, A] 0) (copyArrow A) :=
  ⟨⟨A.leafRoutes.length, fun _ hi => copyArrow_isSome.mp hi⟩, copyArrow_vehicleSide hA,
    fun _ hℓ => copyArrow_cover hA hℓ, copyArrow_vars, fun _ hk => copyArrow_holds hA hk,
    fun _ hN => copyArrow_tree hA hN⟩

/-- **`δ_A` is a member of `⊢ A^⊥, A, A`.** -/
theorem copyArrow_mem : placed (rootPlacement [A.dual, A, A] 0) (copyArrow A) :=
  placed_of_variableSide_noPlain (rootPlacement_apart _ 0) (copyArrow_variableSide hA)
    (copyArrow_classes hA)

/-- **`δ_A ∈ 𝐀(A; A, A)`**: an admissible arrow. -/
theorem copyArrow_isAdmissibleArrow :
    IsAdmissibleArrow (rootPlacement [A.dual, A, A] 0) (copyArrow A) :=
  (copyArrow_variableSide hA).isAdmissibleArrow (rootPlacement_apart _ 0) (copyArrow_mem hA)

/-- **(c) for `ε_A`**: one ray per star. -/
theorem discardArrow_classes : VariableClasses (rootPlacement [A.dual] 0) (discardArrow A) := by
  intro k p p' b b' ℓ ℓ' z h h'
  obtain ⟨π, hπ, rfl, e⟩ := discardArrow_rayRef' h
  obtain ⟨π', hπ', rfl, e'⟩ := discardArrow_rayRef' h'
  obtain rfl : π = π' := Option.some.inj (hπ.symm.trans hπ')
  obtain ⟨-, rfl, -⟩ := siteRay_inj e
  obtain ⟨-, rfl, -⟩ := siteRay_inj e'
  obtain ⟨i, hi⟩ := hA.literalAt (List.mem_of_getElem? hπ)
  have h₀ := (hi (0, [])).2
  simp only [List.nil_append] at h₀
  have ha : PlacedAtom (rootPlacement [A.dual] 0) (.address (0, π)) i :=
    .inl ⟨(A.dual, (0, [])), List.mem_cons_self, _, h₀⟩
  exact ⟨⟨i, ha, ha⟩, fun _ _ => rfl⟩

/-- **(a), (b), (d) and (e) for `ε_A`** (`VariableSide`). -/
theorem discardArrow_variableSide : VariableSide (rootPlacement [A.dual] 0) (discardArrow A) :=
  ⟨⟨A.leafRoutes.length, fun _ hi => discardArrow_isSome.mp hi⟩, discardArrow_vehicleSide hA,
    fun _ hℓ => discardArrow_cover hA hℓ, discardArrow_vars, fun _ hk => discardArrow_holds hA hk,
    fun _ _ => discardArrow_tree hA⟩

/-- **`ε_A` is a member of `⊢ A^⊥`.** -/
theorem discardArrow_mem : placed (rootPlacement [A.dual] 0) (discardArrow A) :=
  placed_of_variableSide_noPlain (rootPlacement_apart _ 0) (discardArrow_variableSide hA)
    (discardArrow_classes hA)

/-- **`ε_A ∈ 𝐀(A; )`**: an admissible arrow. -/
theorem discardArrow_isAdmissibleArrow :
    IsAdmissibleArrow (rootPlacement [A.dual] 0) (discardArrow A) :=
  (discardArrow_variableSide hA).isAdmissibleArrow (rootPlacement_apart _ 0)
    (discardArrow_mem hA)

end Members

/-! ## Cocommutativity -/

section Cocomm

/-- **Two lists of stars, pointwise variants, present one constellation.** -/
theorem ReusableObjects.ofList_equivalent {L L' : List (RawStar signature)}
    (hl : L.length = L'.length)
    (hv : ∀ i (h : i < L.length), (L[i]).Variant (L'[i]'(hl ▸ h))) :
    (RawConstellation.ofList L).PresentationEquivalent (RawConstellation.ofList L') := by
  let occ : IndexBijection (RawConstellation.ofList L).Occurrence
      (RawConstellation.ofList L').Occurrence :=
    { forward := fun o => ⟨o.val, RawConstellation.ofList_isSome_iff.mpr
        (hl ▸ RawConstellation.ofList_isSome_iff.mp o.property)⟩
      backward := fun o => ⟨o.val, RawConstellation.ofList_isSome_iff.mpr
        (hl.symm ▸ RawConstellation.ofList_isSome_iff.mp o.property)⟩
      leftInv := fun _ => rfl
      rightInv := fun _ => rfl }
  refine ⟨⟨occ, fun o => ?_⟩⟩
  have h := RawConstellation.ofList_isSome_iff.mp o.property
  refine (RawStar.VariantMap.ofEq (RawConstellation.ofList_starAt o)).trans
    ((hv o.val h).toVariantMap.trans (RawStar.VariantMap.ofEq ?_))
  exact (RawConstellation.ofList_starAt (occ.forward o)).symm

/-- **The exchange of the roots `1` and `2`.** -/
def ReusableObjects.swap12 (k : Nat) : Nat := if k = 1 then 2 else if k = 2 then 1 else k

theorem ReusableObjects.swap12_involutive (k : Nat) :
    ReusableObjects.swap12 (ReusableObjects.swap12 k) = k := by
  rcases (show k = 1 ∨ k = 2 ∨ (k ≠ 1 ∧ k ≠ 2) by omega) with rfl | rfl | ⟨h1, h2⟩
  · rfl
  · rfl
  · simp [ReusableObjects.swap12, h1, h2]

theorem ReusableObjects.swap12_injective {i j : Nat}
    (h : ReusableObjects.swap12 i = ReusableObjects.swap12 j) : i = j := by
  rw [← ReusableObjects.swap12_involutive i, h, ReusableObjects.swap12_involutive]

/-- **The relocation exchanging the roots `1` and `2`.** -/
def ReusableObjects.swap12Reloc : SiteRelocation :=
  SiteRelocation.reindex ReusableObjects.swap12 ReusableObjects.swap12_injective

theorem ReusableObjects.swap12Reloc_map (k : Nat) (π : List Branch) :
    ReusableObjects.swap12Reloc.map (.address (k, π)) =
      .address (ReusableObjects.swap12 k, π) := rfl

theorem ReusableObjects.swap12Reloc_moves (A : Formula) :
    MovesPlacement ReusableObjects.swap12Reloc (rootsAt [(A.dual, 0), (A, 1), (A, 2)])
      (rootsAt [(A.dual, 0), (A, 2), (A, 1)]) :=
  .cons _ (fun _ => rfl) (.cons _ (fun _ => rfl) (.cons _ (fun _ => rfl) .nil))

/-- **The exchange permutation of the two outputs of `δ_A`.** -/
theorem swap_pos_eq (A : Formula) :
    (ListIso.swap [A.dual] [A] [A] []).pos = [(A.dual, 0), (A, 2), (A, 1)] := rfl

/-- **The star of `δ_A` at a route, its outputs exchanged, is a variant of it.** -/
theorem copyStar_swap_variant (π : List Branch) :
    (RawStar.mapRays ReusableObjects.swap12Reloc.ray (copyStar π)).Variant (copyStar π) := by
  unfold copyStar
  rw [mapRays_listStar]
  simp only [List.map_cons, List.map_nil, relocate_siteRay, ReusableObjects.swap12Reloc_map]
  exact RawStar.variant_of_perm (List.Perm.cons _ (List.Perm.swap _ _ _))

variable {A : Formula} (hA : IsNegPar A)
include hA

/-- **Cocommutativity of `δ_A`**, up to presentation: exchanging its outputs permutes the rays of
each star. -/
theorem copyArrow_cocomm_equivalent :
    (named (ListIso.swap [A.dual] [A] [A] []).pos (copyArrow A)).PresentationEquivalent
      (copyArrow A) := by
  have hloc : Located (placedSites (rootsAt [(A.dual, 0), (A, 1), (A, 2)])) (copyArrow A) :=
    (copyArrow_mem hA).1.2
  have hmove := moveRel_moves ⟨_, ReusableObjects.swap12Reloc_moves A⟩
  have e : named (ListIso.swap [A.dual] [A] [A] []).pos (copyArrow A) =
      ReusableObjects.swap12Reloc.relocate (copyArrow A) := by
    unfold named
    rw [swap_pos_eq]
    exact MovesPlacement.relocate_eq hmove (ReusableObjects.swap12Reloc_moves A) hloc
  rw [e]
  show ((RawConstellation.ofList (A.leafRoutes.map copyStar)).mapRays
      ReusableObjects.swap12Reloc.ray).PresentationEquivalent
    (RawConstellation.ofList (A.leafRoutes.map copyStar))
  rw [RawConstellation.mapRays_ofList, List.map_map]
  refine ReusableObjects.ofList_equivalent (by simp) fun i h => ?_
  simp only [List.getElem_map, Function.comp]
  exact copyStar_swap_variant _

/-- **Cocommutativity of `δ_A` in 𝐀**: `σ·δ_A = δ_A`, up to `~ps`. -/
theorem copyArrow_cocomm :
    PlainSiteEquivalent (named (ListIso.swap [A.dual] [A] [A] []).pos (copyArrow A))
      (copyArrow A) :=
  PlainSiteEquivalent.of_equivalent (copyArrow_cocomm_equivalent hA)

end Cocomm

/-! ## The counit laws: the relocations and the target -/

section CounitSetup

/-- **The transposition of two roots.** -/
def ReusableObjects.transp (a b k : Nat) : Nat := if k = a then b else if k = b then a else k

theorem ReusableObjects.transp_involutive (a b k : Nat) :
    ReusableObjects.transp a b (ReusableObjects.transp a b k) = k := by
  unfold ReusableObjects.transp
  by_cases h1 : k = a
  · subst h1
    by_cases h2 : b = k
    · subst h2; simp
    · simp
  · by_cases h2 : k = b
    · subst h2; simp [h1]
    · simp [h1, h2]

theorem ReusableObjects.transp_injective (a b : Nat) {i j : Nat}
    (h : ReusableObjects.transp a b i = ReusableObjects.transp a b j) : i = j := by
  rw [← ReusableObjects.transp_involutive a b i, h, ReusableObjects.transp_involutive]

/-- **The relocation exchanging the roots `a` and `b`.** -/
def ReusableObjects.transpReloc (a b : Nat) : SiteRelocation :=
  SiteRelocation.reindex (ReusableObjects.transp a b) (ReusableObjects.transp_injective a b)

theorem ReusableObjects.transpReloc_map (a b k : Nat) (π : List Branch) :
    (ReusableObjects.transpReloc a b).map (.address (k, π)) =
      .address (ReusableObjects.transp a b k, π) := rfl

/-- **`δ_A` with its second output at the root `3`**: `[+π@0(X), −π@1(X), −π@3(X)]`. -/
def copyStar3 (π : List Branch) : RawStar signature :=
  listStar [siteRay true (.address (0, π)) X, siteRay false (.address (1, π)) X,
    siteRay false (.address (3, π)) X]

/-- **`ε_A` at the root `k`.** -/
def discardAt (A : Formula) (k : Nat) : RawConstellation signature :=
  RawConstellation.ofList (A.leafRoutes.map fun π => unaryStar (siteRay true (.address (k, π)) X))

/-- **The expected composite**: the wires `[+π@0(X), −π@1(X)]`, one per route. -/
def counitTarget (A : Formula) : RawConstellation signature :=
  RawConstellation.ofList (A.leafRoutes.map fun π =>
    listStar [siteRay true (.address (0, π)) X, siteRay false (.address (1, π)) X])

theorem relocate_copyArrow_23 (A : Formula) :
    (ReusableObjects.transpReloc 2 3).relocate (copyArrow A) =
      RawConstellation.ofList (A.leafRoutes.map copyStar3) := by
  show (RawConstellation.ofList (A.leafRoutes.map copyStar)).mapRays
    (ReusableObjects.transpReloc 2 3).ray = _
  rw [RawConstellation.mapRays_ofList, List.map_map]
  congr 1
  refine List.map_congr_left fun π _ => ?_
  show RawStar.mapRays _ (copyStar π) = copyStar3 π
  unfold copyStar copyStar3
  rw [mapRays_listStar]
  simp only [List.map_cons, List.map_nil, relocate_siteRay, ReusableObjects.transpReloc_map]
  rfl

theorem relocate_discardArrow_03 (A : Formula) :
    (ReusableObjects.transpReloc 0 3).relocate (discardArrow A) = discardAt A 3 := by
  show (RawConstellation.ofList (A.leafRoutes.map fun π =>
    unaryStar (siteRay true (.address (0, π)) X))).mapRays (ReusableObjects.transpReloc 0 3).ray = _
  rw [RawConstellation.mapRays_ofList, List.map_map]
  congr 1
  refine List.map_congr_left fun π _ => ?_
  show RawStar.mapRays _ (unaryStar _) = unaryStar _
  rw [← listStar_singleton, ← listStar_singleton, mapRays_listStar]
  simp only [List.map_cons, List.map_nil, relocate_siteRay, ReusableObjects.transpReloc_map]
  rfl

/-- **The wires of a `⅋` of negative literals**: from the leaf below `w'` to the one below `w`. -/
theorem IsNegPar.wires_eq : ∀ {A : Formula}, IsNegPar A → ∀ w w' : SequentVertex,
    LocalisedStellar.wires A w w' = A.leafRoutes.map fun π => ((w'.1, w'.2 ++ π), (w.1, w.2 ++ π))
  | _, .negAtom _, w, w' => by
      simp only [Formula.leafRoutes, List.map_cons, List.map_nil, List.append_nil]
      rfl
  | _, .par hB hC, w, w' => by
      show LocalisedStellar.wires _ (child w .left) (child w' .left) ++
        LocalisedStellar.wires _ (child w .right) (child w' .right) = _
      rw [hB.wires_eq, hC.wires_eq]
      simp only [Formula.leafRoutes, List.map_append, List.map_map, child, List.append_assoc,
        List.singleton_append]
      rfl

/-- **The identity at the roots is the target**, for a `⅋` of negative literals: an equality of
constellations. -/
theorem IsNegPar.rootIdent_eq {A : Formula} (hA : IsNegPar A) : rootIdent A = counitTarget A := by
  unfold rootIdent etaWires counitTarget oneLinkingVehicle
  rw [wires_dual, hA.wires_eq, List.map_map]
  congr 1
  refine List.map_congr_left fun π _ => ?_
  simp only [Function.comp, oneLinkStar, List.nil_append]
  rw [← listStar_pair]
  rfl

end CounitSetup

/-! ## The counit law at the second output: the frozen cut -/

section CounitCut

variable {A : Formula}

/-- **`δ_A` with its second output at the root `3`.** -/
abbrev copyArrow3 (A : Formula) : RawConstellation signature :=
  RawConstellation.ofList (A.leafRoutes.map copyStar3)

/-- **The pendants of the counit**: `ε_A` at the root `3`, each star with a plain residue in front
of its ray. -/
def counitPendants (A : Formula) : RawConstellation signature :=
  RawConstellation.ofList (A.leafRoutes.map fun π =>
    listStar [Term.underlying (siteRay true (.address (3, π)) X), siteRay true (.address (3, π)) X])

theorem copyArrow3_rayRef {k p : Nat} {x : Term signature} :
    (copyArrow3 A).rayRef k p = some x ↔ ∃ π, A.leafRoutes[k]? = some π ∧
      ((p = 0 ∧ x = siteRay true (.address (0, π)) X) ∨
        (p = 1 ∧ x = siteRay false (.address (1, π)) X) ∨
        (p = 2 ∧ x = siteRay false (.address (3, π)) X)) := by
  rw [ReusableObjects.rayRef_ofList]
  constructor
  · rintro ⟨s, hs, hp, rfl⟩
    rw [List.getElem?_map] at hs
    obtain ⟨π, hπ, rfl⟩ := Option.map_eq_some_iff.mp hs
    refine ⟨π, hπ, ?_⟩
    have hp' : p < 3 := hp
    rcases (show p = 0 ∨ p = 1 ∨ p = 2 by omega) with rfl | rfl | rfl
    · exact .inl ⟨rfl, rfl⟩
    · exact .inr (.inl ⟨rfl, rfl⟩)
    · exact .inr (.inr ⟨rfl, rfl⟩)
  · rintro ⟨π, hπ, h⟩
    refine ⟨copyStar3 π, by rw [List.getElem?_map, hπ]; rfl, ?_⟩
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨show 0 < 3 by decide, rfl⟩
    · exact ⟨show 1 < 3 by decide, rfl⟩
    · exact ⟨show 2 < 3 by decide, rfl⟩

theorem counitPendants_rayRef {q p : Nat} {x : Term signature} :
    (counitPendants A).rayRef q p = some x ↔ ∃ π, A.leafRoutes[q]? = some π ∧
      ((p = 0 ∧ x = Term.underlying (siteRay true (.address (3, π)) X)) ∨
        (p = 1 ∧ x = siteRay true (.address (3, π)) X)) := by
  unfold counitPendants
  rw [ReusableObjects.rayRef_ofList]
  constructor
  · rintro ⟨s, hs, hp, rfl⟩
    rw [List.getElem?_map] at hs
    obtain ⟨π, hπ, rfl⟩ := Option.map_eq_some_iff.mp hs
    refine ⟨π, hπ, ?_⟩
    have hp' : p < 2 := hp
    rcases (show p = 0 ∨ p = 1 by omega) with rfl | rfl
    · exact .inl ⟨rfl, rfl⟩
    · exact .inr ⟨rfl, rfl⟩
  · rintro ⟨π, hπ, h⟩
    refine ⟨_, by rw [List.getElem?_map, hπ]; rfl, ?_⟩
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨show 0 < 2 by decide, rfl⟩
    · exact ⟨show 1 < 2 by decide, rfl⟩

theorem discardAt_rayRef {k q p : Nat} {x : Term signature} :
    (discardAt A k).rayRef q p = some x ↔ ∃ π, A.leafRoutes[q]? = some π ∧ p = 0 ∧
      x = siteRay true (.address (k, π)) X := by
  unfold discardAt
  rw [ReusableObjects.rayRef_ofList]
  constructor
  · rintro ⟨s, hs, hp, rfl⟩
    rw [List.getElem?_map] at hs
    obtain ⟨π, hπ, rfl⟩ := Option.map_eq_some_iff.mp hs
    have hp' : p < 1 := hp
    obtain rfl : p = 0 := by omega
    exact ⟨π, hπ, rfl, rfl⟩
  · rintro ⟨π, hπ, rfl, rfl⟩
    exact ⟨_, by rw [List.getElem?_map, hπ]; rfl, show 0 < 1 by decide, rfl⟩

/-- **The leaves of `A` at the root `3`.** -/
theorem formulaSites_root3_address {r : Nat} {π : List Branch}
    (h : formulaSites A (3, []) (.address (r, π))) : r = 3 := by
  obtain ⟨π', -, e⟩ := ReusableObjects.formulaSites_root.mp h
  exact (Prod.mk.inj (StableSite.address.inj e)).1

/-- **The rays of `δ₃ ⊎ P` with a colour of the leaves at `3`**: the second outputs of `δ₃` and the
active rays of the pendants. -/
theorem counitPendants_union_selected {a : Nat × Nat} {v : Term signature}
    (hv : ((copyArrow3 A).disjointUnion (counitPendants A)).rayRef a.1 a.2 = some v)
    (hs : HasSelectedColour (siteColours (formulaSites A (3, []))) v) :
    ∃ k π, A.leafRoutes[k]? = some π ∧
      ((a = (2 * k, 2) ∧ v = siteRay false (.address (3, π)) X) ∨
        (a = (2 * k + 1, 1) ∧ v = siteRay true (.address (3, π)) X)) := by
  rcases Nat.mod_two_eq_zero_or_one a.1 with e | e
  · rw [rayRef_disjointUnion_of_even e] at hv
    obtain ⟨π, hπ, ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨hp, rfl⟩⟩ := copyArrow3_rayRef.mp hv
    · exact absurd (formulaSites_root3_address
        ((hasSelectedColour_siteRay_iff plainTerm_X).mp hs)) (by decide)
    · exact absurd (formulaSites_root3_address
        ((hasSelectedColour_siteRay_iff plainTerm_X).mp hs)) (by decide)
    · exact ⟨a.1 / 2, π, hπ, .inl ⟨Prod.ext (by simp only; omega) hp, rfl⟩⟩
  · rw [rayRef_disjointUnion_of_odd e] at hv
    obtain ⟨π, hπ, ⟨-, rfl⟩ | ⟨hp, rfl⟩⟩ := counitPendants_rayRef.mp hv
    · exact absurd hs (PlainTerm.not_hasSelectedColour (PlainTerm.underlying_is_plain _))
    · exact ⟨a.1 / 2, π, hπ, .inr ⟨Prod.ext (by simp only; omega) hp, rfl⟩⟩

/-- **The links of `δ₃ ⊎ P`**: each pendant with the second output of its route. -/
theorem counitPendants_union_dual {a b : Nat × Nat} {v w : Term signature}
    (hv : ((copyArrow3 A).disjointUnion (counitPendants A)).rayRef a.1 a.2 = some v)
    (hw : ((copyArrow3 A).disjointUnion (counitPendants A)).rayRef b.1 b.2 = some w)
    (hd : Dual (siteColours (formulaSites A (3, []))) v w) :
    ∃ k π, A.leafRoutes[k]? = some π ∧
      ((a = (2 * k, 2) ∧ b = (2 * k + 1, 1) ∧ v = siteRay false (.address (3, π)) X ∧
          w = siteRay true (.address (3, π)) X) ∨
        (a = (2 * k + 1, 1) ∧ b = (2 * k, 2) ∧ v = siteRay true (.address (3, π)) X ∧
          w = siteRay false (.address (3, π)) X)) := by
  obtain ⟨k, π, hπ, ⟨ha, rfl⟩ | ⟨ha, rfl⟩⟩ := counitPendants_union_selected hv hd.1 <;>
    obtain ⟨k', π', hπ', ⟨hb, rfl⟩ | ⟨hb, rfl⟩⟩ := counitPendants_union_selected hw hd.2.1
  · exact absurd ((dual_siteColours_iff plainTerm_X plainTerm_X).mp hd).2.1 (by decide)
  · obtain ⟨-, -, he, -⟩ := (dual_siteColours_iff plainTerm_X plainTerm_X).mp hd
    obtain rfl : π = π' := (Prod.mk.inj (StableSite.address.inj he)).2
    obtain rfl := ReusableObjects.route_index_inj hπ hπ'
    exact ⟨k, π, hπ, .inl ⟨ha, hb, rfl, rfl⟩⟩
  · obtain ⟨-, -, he, -⟩ := (dual_siteColours_iff plainTerm_X plainTerm_X).mp hd
    obtain rfl : π = π' := (Prod.mk.inj (StableSite.address.inj he)).2
    obtain rfl := ReusableObjects.route_index_inj hπ hπ'
    exact ⟨k, π, hπ, .inr ⟨ha, hb, rfl, rfl⟩⟩
  · exact absurd ((dual_siteColours_iff plainTerm_X plainTerm_X).mp hd).2.1 (by decide)

/-- **The identity solves the links of `δ₃ ⊎ P`**: both ends of a link carry `X`. -/
theorem counitPendants_solved :
    ((copyArrow3 A).disjointUnion (counitPendants A)).LinksSolvedBySubstitutions
      (siteColours (formulaSites A (3, []))) (fun _ => Term.var) := by
  intro i j s s' hd
  obtain ⟨k, π, -, ⟨-, -, e₁, e₂⟩ | ⟨-, -, e₁, e₂⟩⟩ :=
    counitPendants_union_dual (a := (i, s.index.val)) (b := (j, s'.index.val)) s.rayRef_eq
      s'.rayRef_eq hd
  · rw [e₁, e₂, subst_underlying_siteRay _ _ _ plainTerm_X,
      subst_underlying_siteRay _ _ _ plainTerm_X]
  · rw [e₁, e₂, subst_underlying_siteRay _ _ _ plainTerm_X,
      subst_underlying_siteRay _ _ _ plainTerm_X]

/-- **`δ₃ ⊎ P` is a solvable forest** for the colours of the leaves at `3`: each pendant hangs on
the second output of its route, and the identity solves every link. -/
theorem counitPendants_solvableForest :
    SolvableForest ((copyArrow3 A).disjointUnion (counitPendants A))
      (siteColours (formulaSites A (3, []))) (2 * A.leafRoutes.length) := by
  have hone : ((copyArrow3 A).disjointUnion (counitPendants A)).AtMostOnePartner
      (siteColours (formulaSites A (3, []))) :=
    RawConstellation.atMostOnePartner_iff_refs.mpr fun a b c v w w' ha hb hc hd hd' => by
      obtain ⟨k, π, -, ⟨h₁, h₂, -⟩ | ⟨h₁, h₂, -⟩⟩ := counitPendants_union_dual ha hb hd <;>
        obtain ⟨k', π', -, ⟨h₁', h₂', -⟩ | ⟨h₁', h₂', -⟩⟩ := counitPendants_union_dual ha hc hd'
      · rw [h₂, h₂']
        have := congrArg Prod.fst (h₁.symm.trans h₁')
        simp only at this
        rw [show k = k' by omega]
      · have := congrArg Prod.fst (h₁.symm.trans h₁')
        simp only at this
        omega
      · have := congrArg Prod.fst (h₁.symm.trans h₁')
        simp only at this
        omega
      · rw [h₂, h₂']
        have := congrArg Prod.fst (h₁.symm.trans h₁')
        simp only at this
        rw [show k = k' by omega]
  refine ⟨fun i hi => ?_, hone, ?_, ⟨fun _ => Term.var, counitPendants_solved⟩⟩
  · rcases Nat.mod_two_eq_zero_or_one i with e | e
    · rw [isSome_disjointUnion_of_even e] at hi
      have := RawConstellation.ofList_isSome_iff.mp hi
      simp only [List.length_map] at this
      omega
    · rw [isSome_disjointUnion_of_odd e] at hi
      have := RawConstellation.ofList_isSome_iff.mp hi
      simp only [List.length_map] at this
      omega
  · refine DependencyAcyclic.of_rank hone (fun i => i % 2) (fun i p j q h => ?_)
      (fun i p q j p' k q' h h' hl hl' => ?_)
    · obtain ⟨v, w, hv, hw, hd⟩ := h
      obtain ⟨k, π, -, ⟨h₁, h₂, -⟩ | ⟨h₁, h₂, -⟩⟩ := counitPendants_union_dual hv hw hd
      · obtain ⟨rfl, -⟩ := Prod.mk.inj h₁
        obtain ⟨rfl, -⟩ := Prod.mk.inj h₂
        left
        omega
      · obtain ⟨rfl, -⟩ := Prod.mk.inj h₁
        obtain ⟨rfl, -⟩ := Prod.mk.inj h₂
        right
        omega
    · obtain ⟨v, w, hv, hw, hd⟩ := h
      obtain ⟨v', w', hv', hw', hd'⟩ := h'
      obtain ⟨k₁, π₁, -, ⟨h₁, h₂, -⟩ | ⟨h₁, -, -⟩⟩ := counitPendants_union_dual hv hw hd
      · obtain ⟨rfl, -⟩ := Prod.mk.inj h₁
        obtain ⟨rfl, -⟩ := Prod.mk.inj h₂
        have hl'' : (2 * k₁ + 1) % 2 < (2 * k₁) % 2 := hl
        omega
      · obtain ⟨k₂, π₂, -, ⟨h₃, -, -⟩ | ⟨h₃, -, -⟩⟩ := counitPendants_union_dual hv' hw' hd'
        · obtain ⟨e₁, -⟩ := Prod.mk.inj h₁
          obtain ⟨e₃, -⟩ := Prod.mk.inj h₃
          omega
        · exact (Prod.mk.inj h₁).2.trans (Prod.mk.inj h₃).2.symm

/-- **The pendants of the counit**: each one's active ray is linked with the second output of `δ₃`
at its route. -/
noncomputable def counitPendantsData :
    Pendants (formulaSites A (3, [])) (copyArrow3 A) (counitPendants A) where
  ref q := (q, 2)
  site q := .address (3, A.leafRoutes.getD q [])
  sign _ := true
  val _ := X
  site_mem {q} hq := by
    have hlt := RawConstellation.ofList_isSome_iff.mp hq
    simp only [List.length_map] at hlt
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    have h := formulaSites_of_route A (3, []) (List.getElem_mem hlt)
    simpa only [List.nil_append] using h
  val_plain _ := plainTerm_X
  residue {q} hq := by
    have hlt := RawConstellation.ofList_isSome_iff.mp hq
    simp only [List.length_map] at hlt
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    exact counitPendants_rayRef.mpr ⟨_, List.getElem?_eq_getElem hlt, .inl ⟨rfl, rfl⟩⟩
  active {q} hq := by
    have hlt := RawConstellation.ofList_isSome_iff.mp hq
    simp only [List.length_map] at hlt
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    exact counitPendants_rayRef.mpr ⟨_, List.getElem?_eq_getElem hlt, .inr ⟨rfl, rfl⟩⟩
  pos {q p x} h := by
    obtain ⟨π, -, ⟨rfl, -⟩ | ⟨rfl, -⟩⟩ := counitPendants_rayRef.mp h
    · exact .inl rfl
    · exact .inr rfl
  ray {q} hq := by
    have hlt := RawConstellation.ofList_isSome_iff.mp hq
    simp only [List.length_map] at hlt
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    exact copyArrow3_rayRef.mpr ⟨_, List.getElem?_eq_getElem hlt, .inr (.inr ⟨rfl, rfl⟩)⟩

end CounitCut

section CounitChain

variable {A : Formula}

theorem ReusableObjects.address_root_eq {r r' : Nat} {π π' : List Branch}
    (h : StableSite.address (r, π) = .address (r', π')) : r = r' :=
  (Prod.mk.inj (StableSite.address.inj h)).1

/-- **No two rays of `δ₃` are linked**: the one positive ray of a star is at the root `0`, where no
negative ray is. -/
theorem copyArrow3_noDual {k p k' p' : Nat} {x y : Term signature}
    (hx : (copyArrow3 A).rayRef k p = some x) (hy : (copyArrow3 A).rayRef k' p' = some y) :
    ¬ Dual selectStable x y := by
  intro hd
  obtain ⟨π, -, h⟩ := copyArrow3_rayRef.mp hx
  obtain ⟨π', -, h'⟩ := copyArrow3_rayRef.mp hy
  rcases h with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> rcases h' with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;>
    obtain ⟨hb, hℓ, -⟩ := (dual_siteRay_iff plainTerm_X plainTerm_X).mp hd
  all_goals first
    | exact absurd hb (by decide)
    | exact absurd (ReusableObjects.address_root_eq hℓ) (by decide)

/-- **Erasing `δ₃` frozen at the root `3`**: the wires `[+π@0(X), −π@1(X)]`. -/
theorem erasePlain_freeze_copyArrow3 :
    erasePlain (freeze (formulaSites A (3, [])) (copyArrow3 A)) = counitTarget A := by
  funext k
  show keepRays _ ((copyArrow3 A).mapRays (freezeRay (formulaSites A (3, [])))) k = _
  rw [keepRays_apply, RawConstellation.mapRays_ofList, List.map_map]
  simp only [counitTarget, RawConstellation.ofList, List.getElem?_map]
  cases h : A.leafRoutes[k]? with
  | none => rfl
  | some π =>
      simp only [Option.map_some, Function.comp, Option.some.injEq]
      have hnot : ∀ {r : Nat} {b : Bool}, r ≠ 3 →
          freezeRay (formulaSites A (3, [])) (siteRay b (.address (r, π)) X) =
            siteRay b (.address (r, π)) X := fun hr =>
        freezeRay_of_not_selected fun hs =>
          hr (formulaSites_root3_address ((hasSelectedColour_siteRay_iff plainTerm_X).mp hs))
      have hsel : HasSelectedColour (siteColours (formulaSites A (3, [])))
          (siteRay false (.address (3, π)) X) :=
        (hasSelectedColour_siteRay_iff plainTerm_X).mpr (ReusableObjects.formulaSites_root.mpr
          ⟨π, List.mem_of_getElem? h, rfl⟩)
      unfold starKeep copyStar3
      rw [mapRays_listStar, ofFn_listStar]
      simp only [List.map_cons, List.map_nil]
      rw [hnot (by decide), hnot (by decide), freezeRay_of_selected hsel]
      have p₀ : ¬ PlainTerm (siteRay true (.address (0, π)) X) := siteRay_not_plain
      have p₁ : ¬ PlainTerm (siteRay false (.address (1, π)) X) := siteRay_not_plain
      have p₃ := PlainTerm.underlying_is_plain (siteRay false (.address (3, π)) X)
      simp [p₀, p₁, p₃]

/-- **Erasing the residues of the pendants gives `ε_A` at the root `3`.** -/
theorem erasePlain_counitPendants : erasePlain (counitPendants A) = discardAt A 3 := by
  funext k
  show keepRays _ (counitPendants A) k = _
  rw [keepRays_apply]
  simp only [counitPendants, discardAt, RawConstellation.ofList, List.getElem?_map]
  cases A.leafRoutes[k]? with
  | none => rfl
  | some π =>
      simp only [Option.map_some, Option.some.injEq]
      unfold starKeep
      rw [ofFn_listStar, ← listStar_singleton]
      have p₀ := PlainTerm.underlying_is_plain (siteRay true (.address (3, π)) X)
      have p₁ : ¬ PlainTerm (siteRay true (.address (3, π)) X) := siteRay_not_plain
      simp [p₀, p₁]

/-- **`δ₃` has no plain ray.** -/
theorem erasePlain_copyArrow3 : erasePlain (copyArrow3 A) = copyArrow3 A :=
  erasePlain_eq_self_of_not_plain fun k p x hx => by
    obtain ⟨π, -, ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ := copyArrow3_rayRef.mp hx <;>
      exact siteRay_not_plain

/-- **Erasing the residues of `δ₃ ⊎ P`.** -/
theorem erasePlain_counitUnion :
    erasePlain ((copyArrow3 A).disjointUnion (counitPendants A)) =
      (copyArrow3 A).disjointUnion (discardAt A 3) := by
  show keepRays _ _ = _
  rw [keepRays_disjointUnion]
  show (erasePlain (copyArrow3 A)).disjointUnion (erasePlain (counitPendants A)) = _
  rw [erasePlain_copyArrow3, erasePlain_counitPendants]

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **The rays of `δ₃ ⊎ ε₃` with no partner** are the two outer ones of a star of `δ₃`. -/
theorem counitUnion_free {a : Nat × Nat} {x : Term signature}
    (hx : ((copyArrow3 A).disjointUnion (discardAt A 3)).rayRef a.1 a.2 = some x)
    (hfree : ∀ (b : Nat × Nat) (z : Term signature),
      ((copyArrow3 A).disjointUnion (discardAt A 3)).rayRef b.1 b.2 = some z →
        ¬ Dual (siteColours (formulaSites A (3, []))) x z) :
    ∃ (r : Nat) (b : Bool) (π : List Branch), r ≠ 3 ∧ x = siteRay b (.address (r, π)) X := by
  rcases Nat.mod_two_eq_zero_or_one a.1 with e | e
  · rw [rayRef_disjointUnion_of_even e] at hx
    obtain ⟨π, hπ, ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ := copyArrow3_rayRef.mp hx
    · exact ⟨0, true, π, by decide, rfl⟩
    · exact ⟨1, false, π, by decide, rfl⟩
    · exfalso
      refine hfree (2 * (a.1 / 2) + 1, 0) (siteRay true (.address (3, π)) X) ?_
        ((dual_siteColours_iff plainTerm_X plainTerm_X).mpr
          ⟨ReusableObjects.formulaSites_root.mpr ⟨π, List.mem_of_getElem? hπ, rfl⟩, rfl, rfl,
            unifiable_X _⟩)
      rw [rayRef_disjointUnion_odd]
      exact discardAt_rayRef.mpr ⟨π, hπ, rfl, rfl⟩
  · rw [rayRef_disjointUnion_of_odd e] at hx
    obtain ⟨π, hπ, -, rfl⟩ := discardAt_rayRef.mp hx
    exfalso
    refine hfree (2 * (a.1 / 2), 2) (siteRay false (.address (3, π)) X) ?_
      ((dual_siteColours_iff plainTerm_X plainTerm_X).mpr
        ⟨ReusableObjects.formulaSites_root.mpr ⟨π, List.mem_of_getElem? hπ, rfl⟩, rfl, rfl,
          unifiable_X _⟩)
    rw [rayRef_disjointUnion_even]
    exact copyArrow3_rayRef.mpr ⟨π, hπ, .inr (.inr ⟨rfl, rfl⟩)⟩

include hMGU in
/-- **The frozen cut of `δ₃` and `ε₃` has no plain ray**: its rays are the outer rays of the stars
of `δ₃`, instantiated, and none is at the root `3`, so freezing keeps them. -/
theorem erasePlain_counitCut {N : Nat}
    (H : SolvableForest ((copyArrow3 A).disjointUnion (discardAt A 3))
      (siteColours (formulaSites A (3, []))) N) :
    erasePlain (frozenCut hMGU (formulaSites A (3, [])) (copyArrow3 A) (discardAt A 3)) =
      frozenCut hMGU (formulaSites A (3, [])) (copyArrow3 A) (discardAt A 3) := by
  refine erasePlain_eq_self_of_not_plain fun k p y hy => ?_
  change (RawConstellation.mapRays (freezeRay (formulaSites A (3, [])))
    (contracted hMGU _ _)).rayRef k p = some y at hy
  rw [RawConstellation.rayRef_mapRays] at hy
  obtain ⟨y₀, hy₀, rfl⟩ := Option.map_eq_some_iff.mp hy
  obtain ⟨d, q, x, -, -, hx, rfl, hfree⟩ := exists_freeRayRef_of_contracted_rayRef hMGU H hy₀
  obtain ⟨r, b, π, hr, rfl⟩ := counitUnion_free hx hfree
  have hpl : PlainTerm (Term.subst (principalSubst hMGU H (freeRayRef d q).1) X) :=
    plainTerm_principalSubst hMGU H _ 0
  show ¬ PlainTerm (freezeRay _ (siteRay b (.address (r, π))
    (Term.subst (principalSubst hMGU H (freeRayRef d q).1) X)))
  rw [freezeRay_of_not_selected fun hs => hr (formulaSites_root3_address
    ((hasSelectedColour_siteRay_iff hpl).mp hs))]
  exact siteRay_not_plain

end CounitChain

/-! ## The counit laws -/

section Counit

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {A : Formula} (hA : IsNegPar A)

/-- **`δ_A` with its second output first.** -/
theorem copyArrow_mem_cutFirst (hA : IsNegPar A) :
    placed [(A, (2, [])), (A.dual, (0, [])), (A, (1, []))] (copyArrow A) :=
  placed_perm (List.perm_middle (l₁ := [(A.dual, ((0 : Nat), ([] : List Branch))),
    (A, ((1 : Nat), ([] : List Branch)))]) (l₂ := [])) (copyArrow_mem hA)

/-- **The relocation of the second output from `2` to `3`.** -/
theorem ReusableObjects.transpReloc_23_moves (A : Formula) :
    MovesPlacement (ReusableObjects.transpReloc 2 3) [(A, (2, [])), (A.dual, (0, [])), (A, (1, []))]
      [(A, (3, [])), (A.dual, (0, [])), (A, (1, []))] :=
  .cons _ (fun _ => rfl) (.cons _ (fun _ => rfl) (.cons _ (fun _ => rfl) .nil))

theorem ReusableObjects.transpReloc_03_moves (A : Formula) :
    MovesPlacement (ReusableObjects.transpReloc 0 3) [(A.dual, (0, []))] [(A.dual, (3, []))] :=
  .cons _ (fun _ => rfl) .nil

include hMGU hA in
/-- **The frozen cut of `δ₃` and `ε₃` at the root `3` is the identity's wires**, up to
presentation. The pendants of `ε₃` (each star with a plain residue) contract to nothing new
(`Pendants.frozenContraction_equivalent`), `δ₃` alone has no link, and erasing the plain rays
turns the pendants back into `ε₃` (`erasePlain_frozenContraction`); the frozen cut itself has no
plain ray. -/
theorem counit_frozenCut :
    (frozenCut hMGU (formulaSites A (3, [])) (copyArrow3 A) (discardAt A 3)).PresentationEquivalent
      (counitTarget A) := by
  have hap : PlacedApart ((A, ((3 : Nat), ([] : List Branch))) ::
      ([(A.dual, (0, [])), (A, (1, []))] ++ [])) :=
    placedApart_roots [(A, 3), (A.dual, 0), (A, 1)] (show ([3, 0, 1] : List Nat).Nodup by decide)
  have hΦ : placed ((A, (3, [])) :: [(A.dual, (0, [])), (A, (1, []))]) (copyArrow3 A) := by
    rw [show copyArrow3 A = (ReusableObjects.transpReloc 2 3).relocate (copyArrow A) from
      (relocate_copyArrow_23 A).symm]
    exact (ReusableObjects.transpReloc_23_moves A).placed_iff.mpr (copyArrow_mem_cutFirst hA)
  have hΨ : placed ((A.dual, (3, [])) :: []) (discardAt A 3) := by
    rw [← relocate_discardArrow_03]
    exact (ReusableObjects.transpReloc_03_moves A).placed_iff.mpr (discardArrow_mem hA)
  obtain ⟨N, H⟩ := cut_solvableForest hMGU hap hΦ hΨ
  have h₁ := erasePlain_frozenContraction hMGU (formulaSites A (3, []))
    ((copyArrow3 A).disjointUnion (counitPendants A))
  rw [erasePlain_counitUnion] at h₁
  change (erasePlain (frozenContraction hMGU (formulaSites A (3, []))
    ((copyArrow3 A).disjointUnion (counitPendants A)))).PresentationEquivalent
      (erasePlain (frozenCut hMGU (formulaSites A (3, [])) (copyArrow3 A) (discardAt A 3))) at h₁
  rw [erasePlain_counitCut hMGU H] at h₁
  have h₂ := Pendants.frozenContraction_equivalent hMGU (counitPendantsData (A := A))
    (counitPendants_solvableForest (A := A))
  have h₃ := frozenContraction_of_noDual hMGU (formulaSites A (3, []))
    (R := copyArrow3 A) copyArrow3_noDual
  have h₄ : (erasePlain (frozenContraction hMGU (formulaSites A (3, []))
      ((copyArrow3 A).disjointUnion (counitPendants A)))).PresentationEquivalent
        (erasePlain (freeze (formulaSites A (3, [])) (copyArrow3 A))) :=
    keepRays_presentationEquivalent (P := fun t => ¬ PlainTerm t)
      (fun ρ t => not_congr (plainTerm_rename_iff ρ t)) (presentationEquivalent_trans h₂ h₃)
  rw [erasePlain_freeze_copyArrow3] at h₄
  exact presentationEquivalent_trans (presentationEquivalent_symm h₁) h₄

include hMGU hA in
/-- **The counit law at the second output, `ε ∘_b δ = id_A`**, for `δ_A` and `ε_A`, up to `~ps`.
The proof passes through a presentation equivalence (`counit_frozenCut`). -/
theorem copyArrow_counit_b :
    PlainSiteEquivalent (repComp hMGU A [] [] [A.dual, A] [] (discardArrow A) (copyArrow A))
      (rootIdent A) := by
  rw [repComp_eq]
  have hf : IsArrow (rootsAt [A.dual, A, A].zipIdx) (copyArrow A) :=
    (copyArrow_isAdmissibleArrow hA).arrow
  have e₁ : named (leftNames A [] [] [A.dual, A] []) (copyArrow A) = copyArrow A :=
    named_zipIdx (Γ' := [A.dual, A, A]) hf rfl
  have hmove := moveRel_moves ⟨_, ReusableObjects.transpReloc_03_moves A⟩
  have e₂ : named (rightNames A [] [] [A.dual, A] []) (discardArrow A) = discardAt A 3 := by
    rw [← relocate_discardArrow_03]
    exact MovesPlacement.relocate_eq hmove (ReusableObjects.transpReloc_03_moves A)
      (discardArrow_mem hA).1.2
  rw [e₁, e₂]
  have hap : PlacedApart ((A, ((2 : Nat), ([] : List Branch))) ::
      (A, ((3 : Nat), ([] : List Branch))) :: [(A.dual, (0, [])), (A, (1, []))]) :=
    placedApart_roots [(A, 2), (A, 3), (A.dual, 0), (A, 1)]
      (show ([2, 3, 0, 1] : List Nat).Nodup by decide)
  have hadm : AdmissibleAt A (2, []) (copyArrow A) :=
    (copyArrow_isAdmissibleArrow hA).admissible (A, (2, []))
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have h := wiredCut_of_admissible_left hMGU hap (copyArrow_mem_cutFirst hA) hadm
    (ReusableObjects.transpReloc_23_moves A) (discardAt A 3)
  rw [relocate_copyArrow_23] at h
  rw [hA.rootIdent_eq]
  exact PlainSiteEquivalent.of_equivalent
    (presentationEquivalent_trans h (counit_frozenCut hMGU hA))

include hMGU hA in
/-- **The counit law at the first output, `ε ∘_a δ = id_A`**, up to `~ps`: the composite names
`δ_A`'s outputs in the other order, which is `δ_A` up to `~ps` (cocommutativity), and the wired
cut respects `~ps` (`PlainSiteEquivalent.wiredCut`). -/
theorem copyArrow_counit_a :
    PlainSiteEquivalent (repComp hMGU A [] [] [A.dual] [A] (discardArrow A) (copyArrow A))
      (rootIdent A) := by
  have hb := copyArrow_counit_b hMGU hA
  rw [repComp_eq] at hb ⊢
  have hf : IsArrow (rootsAt [A.dual, A, A].zipIdx) (copyArrow A) :=
    (copyArrow_isAdmissibleArrow hA).arrow
  have e₁ : named (leftNames A [] [] [A.dual, A] []) (copyArrow A) = copyArrow A :=
    named_zipIdx (Γ' := [A.dual, A, A]) hf rfl
  have h₁ : PlainSiteEquivalent (named (leftNames A [] [] [A.dual] [A]) (copyArrow A))
      (named (leftNames A [] [] [A.dual, A] []) (copyArrow A)) := by
    rw [e₁]
    exact copyArrow_cocomm hA
  exact (PlainSiteEquivalent.wiredCut hMGU h₁ (PlainSiteEquivalent.refl _)).trans hb

end Counit

/-! ## Coassociativity: the composite `δ ∘_b δ` -/

section CoassocRays

variable {A : Formula}

/-- **The rays of a constellation of one star per route, given by its list of rays.** -/
theorem ReusableObjects.rayRef_routes {rs : List Branch → List (Term signature)} {k p : Nat}
    {x : Term signature} :
    (RawConstellation.ofList (A.leafRoutes.map fun π => listStar (rs π))).rayRef k p = some x ↔
      ∃ π, A.leafRoutes[k]? = some π ∧ (rs π)[p]? = some x := by
  rw [ReusableObjects.rayRef_ofList]
  constructor
  · rintro ⟨s, hs, hp, rfl⟩
    rw [List.getElem?_map] at hs
    obtain ⟨π, hπ, rfl⟩ := Option.map_eq_some_iff.mp hs
    exact ⟨π, hπ, List.getElem?_eq_getElem hp⟩
  · rintro ⟨π, hπ, h⟩
    obtain ⟨hp, rfl⟩ := List.getElem?_eq_some_iff.mp h
    exact ⟨_, by rw [List.getElem?_map, hπ]; rfl, hp, rfl⟩

theorem ReusableObjects.getElem?_three {a b c x : Term signature} {p : Nat} :
    [a, b, c][p]? = some x ↔ (p = 0 ∧ x = a) ∨ (p = 1 ∧ x = b) ∨ (p = 2 ∧ x = c) := by
  match p with
  | 0 => simp [eq_comm]
  | 1 => simp [eq_comm]
  | 2 => simp [eq_comm]
  | n + 3 => simp

theorem ReusableObjects.getElem?_four {a b c d x : Term signature} {p : Nat} :
    [a, b, c, d][p]? = some x ↔
      (p = 0 ∧ x = a) ∨ (p = 1 ∧ x = b) ∨ (p = 2 ∧ x = c) ∨ (p = 3 ∧ x = d) := by
  match p with
  | 0 => simp [eq_comm]
  | 1 => simp [eq_comm]
  | 2 => simp [eq_comm]
  | 3 => simp [eq_comm]
  | n + 4 => simp

/-- **`δ₁`, its cut output at the root `5`**: `[+π@0(X), −π@1(X), −π@5(X)]`. -/
def coStarF (π : List Branch) : List (Term signature) :=
  [siteRay true (.address (0, π)) X, siteRay false (.address (1, π)) X,
    siteRay false (.address (5, π)) X]

/-- **`δ₂`, named for the composite**: `[+π@5(X), −π@2(X), −π@3(X)]`. -/
def coStarG (π : List Branch) : List (Term signature) :=
  [siteRay true (.address (5, π)) X, siteRay false (.address (2, π)) X,
    siteRay false (.address (3, π)) X]

/-- **The triple copy**: `[+π@0(X), −π@1(X), −π@2(X), −π@3(X)]`. -/
def coStarT (π : List Branch) : List (Term signature) :=
  [siteRay true (.address (0, π)) X, siteRay false (.address (1, π)) X,
    siteRay false (.address (2, π)) X, siteRay false (.address (3, π)) X]

abbrev coF (A : Formula) : RawConstellation signature :=
  RawConstellation.ofList (A.leafRoutes.map fun π => listStar (coStarF π))

abbrev coG (A : Formula) : RawConstellation signature :=
  RawConstellation.ofList (A.leafRoutes.map fun π => listStar (coStarG π))

/-- **`δ³_A`**: the triple copy at the roots `0, 1, 2, 3`. -/
abbrev coT (A : Formula) : RawConstellation signature :=
  RawConstellation.ofList (A.leafRoutes.map fun π => listStar (coStarT π))

theorem coF_rayRef {k p : Nat} {x : Term signature} :
    (coF A).rayRef k p = some x ↔ ∃ π, A.leafRoutes[k]? = some π ∧
      ((p = 0 ∧ x = siteRay true (.address (0, π)) X) ∨
        (p = 1 ∧ x = siteRay false (.address (1, π)) X) ∨
        (p = 2 ∧ x = siteRay false (.address (5, π)) X)) := by
  rw [ReusableObjects.rayRef_routes]
  simp only [coStarF, ReusableObjects.getElem?_three]

theorem coG_rayRef {k p : Nat} {x : Term signature} :
    (coG A).rayRef k p = some x ↔ ∃ π, A.leafRoutes[k]? = some π ∧
      ((p = 0 ∧ x = siteRay true (.address (5, π)) X) ∨
        (p = 1 ∧ x = siteRay false (.address (2, π)) X) ∨
        (p = 2 ∧ x = siteRay false (.address (3, π)) X)) := by
  rw [ReusableObjects.rayRef_routes]
  simp only [coStarG, ReusableObjects.getElem?_three]

theorem formulaSites_root5_address {r : Nat} {π : List Branch}
    (h : formulaSites A (5, []) (.address (r, π))) : r = 5 := by
  obtain ⟨π', -, e⟩ := ReusableObjects.formulaSites_root.mp h
  exact (Prod.mk.inj (StableSite.address.inj e)).1

/-- **The rays of `δ₁ ⊎ δ₂` with a colour of the cut**: the cut output of `δ₁` and the input of
`δ₂`. -/
theorem ReusableObjects.coassoc_selected {a : Nat × Nat} {v : Term signature}
    (hv : ((coF A).disjointUnion (coG A)).rayRef a.1 a.2 = some v)
    (hs : HasSelectedColour (siteColours (formulaSites A (5, []))) v) :
    ∃ k π, A.leafRoutes[k]? = some π ∧
      ((a = (2 * k, 2) ∧ v = siteRay false (.address (5, π)) X) ∨
        (a = (2 * k + 1, 0) ∧ v = siteRay true (.address (5, π)) X)) := by
  have hsel : ∀ {b : Bool} {r : Nat} {π : List Branch},
      HasSelectedColour (siteColours (formulaSites A (5, []))) (siteRay b (.address (r, π)) X) →
        r = 5 := fun h =>
    formulaSites_root5_address ((hasSelectedColour_siteRay_iff plainTerm_X).mp h)
  rcases Nat.mod_two_eq_zero_or_one a.1 with e | e
  · rw [rayRef_disjointUnion_of_even e] at hv
    obtain ⟨π, hπ, ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨hp, rfl⟩⟩ := coF_rayRef.mp hv
    · exact absurd (hsel hs) (by decide)
    · exact absurd (hsel hs) (by decide)
    · exact ⟨a.1 / 2, π, hπ, .inl ⟨Prod.ext (by simp only; omega) hp, rfl⟩⟩
  · rw [rayRef_disjointUnion_of_odd e] at hv
    obtain ⟨π, hπ, ⟨hp, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ := coG_rayRef.mp hv
    · exact ⟨a.1 / 2, π, hπ, .inr ⟨Prod.ext (by simp only; omega) hp, rfl⟩⟩
    · exact absurd (hsel hs) (by decide)
    · exact absurd (hsel hs) (by decide)

/-- **The links of `δ₁ ⊎ δ₂`**: the cut output of each star of `δ₁` with the input of the star of
`δ₂` of its route. -/
theorem ReusableObjects.coassoc_dual {a b : Nat × Nat} {v w : Term signature}
    (hv : ((coF A).disjointUnion (coG A)).rayRef a.1 a.2 = some v)
    (hw : ((coF A).disjointUnion (coG A)).rayRef b.1 b.2 = some w)
    (hd : Dual (siteColours (formulaSites A (5, []))) v w) :
    ∃ k π, A.leafRoutes[k]? = some π ∧
      ((a = (2 * k, 2) ∧ b = (2 * k + 1, 0) ∧ v = siteRay false (.address (5, π)) X ∧
          w = siteRay true (.address (5, π)) X) ∨
        (a = (2 * k + 1, 0) ∧ b = (2 * k, 2) ∧ v = siteRay true (.address (5, π)) X ∧
          w = siteRay false (.address (5, π)) X)) := by
  obtain ⟨k, π, hπ, ⟨ha, rfl⟩ | ⟨ha, rfl⟩⟩ := ReusableObjects.coassoc_selected hv hd.1 <;>
    obtain ⟨k', π', hπ', ⟨hb, rfl⟩ | ⟨hb, rfl⟩⟩ := ReusableObjects.coassoc_selected hw hd.2.1
  · exact absurd ((dual_siteColours_iff plainTerm_X plainTerm_X).mp hd).2.1 (by decide)
  · obtain ⟨-, -, he, -⟩ := (dual_siteColours_iff plainTerm_X plainTerm_X).mp hd
    obtain rfl : π = π' := (Prod.mk.inj (StableSite.address.inj he)).2
    obtain rfl := ReusableObjects.route_index_inj hπ hπ'
    exact ⟨k, π, hπ, .inl ⟨ha, hb, rfl, rfl⟩⟩
  · obtain ⟨-, -, he, -⟩ := (dual_siteColours_iff plainTerm_X plainTerm_X).mp hd
    obtain rfl : π = π' := (Prod.mk.inj (StableSite.address.inj he)).2
    obtain rfl := ReusableObjects.route_index_inj hπ hπ'
    exact ⟨k, π, hπ, .inr ⟨ha, hb, rfl, rfl⟩⟩
  · exact absurd ((dual_siteColours_iff plainTerm_X plainTerm_X).mp hd).2.1 (by decide)

/-- **The identity solves the links of `δ₁ ⊎ δ₂`.** -/
theorem ReusableObjects.coassoc_solved :
    ((coF A).disjointUnion (coG A)).LinksSolvedBySubstitutions
      (siteColours (formulaSites A (5, []))) (fun _ => Term.var) := by
  intro i j s s' hd
  obtain ⟨k, π, -, ⟨-, -, e₁, e₂⟩ | ⟨-, -, e₁, e₂⟩⟩ :=
    ReusableObjects.coassoc_dual (a := (i, s.index.val)) (b := (j, s'.index.val)) s.rayRef_eq
      s'.rayRef_eq hd
  · rw [e₁, e₂, subst_underlying_siteRay _ _ _ plainTerm_X,
      subst_underlying_siteRay _ _ _ plainTerm_X]
  · rw [e₁, e₂, subst_underlying_siteRay _ _ _ plainTerm_X,
      subst_underlying_siteRay _ _ _ plainTerm_X]

/-- **A link joins two stars of one route**: halving the index keeps it. -/
theorem ReusableObjects.coassoc_linked_half {i j : Nat}
    (h : ((coF A).disjointUnion (coG A)).Linked (siteColours (formulaSites A (5, []))) i j) :
    i / 2 = j / 2 := by
  obtain ⟨r, s, hd⟩ := h
  obtain ⟨k, π, -, ⟨h₁, h₂, -⟩ | ⟨h₁, h₂, -⟩⟩ :=
    ReusableObjects.coassoc_dual (a := (i, r.index.val)) (b := (j, s.index.val)) r.rayRef_eq
      s.rayRef_eq hd
  · rw [(Prod.mk.inj h₁).1, (Prod.mk.inj h₂).1]
    omega
  · rw [(Prod.mk.inj h₁).1, (Prod.mk.inj h₂).1]
    omega

end CoassocRays

section CoassocContract

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {A : Formula} {N : Nat}

/-- **The class of a star of `δ₁` contracts to the triple copy of its route.** Its stars are the
star `2k` of `δ₁` and the star `2k + 1` of `δ₂`, linked at the cut; its free rays are the two outer
rays of the first and the two outputs of the second. Under the principal solution they are the rays
of the triple copy under one substitution, since the link identifies the two stars' `X`; and the
identity, which solves every link, gives a substitution back. -/
theorem ReusableObjects.coassoc_star_variant
    (H : SolvableForest ((coF A).disjointUnion (coG A)) (siteColours (formulaSites A (5, []))) N)
    {k : Nat} {π : List Branch} (hπ : A.leafRoutes[k]? = some π)
    (hi : (((coF A).disjointUnion (coG A)) (2 * k)).isSome) :
    (contractedStar hMGU (forestClass H ⟨2 * k, hi⟩)).Variant (listStar (coStarT π)) := by
  let R := (coF A).disjointUnion (coG A)
  let d := forestClass H ⟨2 * k, hi⟩
  let θ := principalSubst hMGU H (2 * k)
  -- the four rays of the two stars of the class, and the link
  have r₀ : R.rayRef (2 * k) 0 = some (siteRay true (.address (0, π)) X) := by
    rw [rayRef_disjointUnion_even]; exact coF_rayRef.mpr ⟨π, hπ, .inl ⟨rfl, rfl⟩⟩
  have r₁ : R.rayRef (2 * k) 1 = some (siteRay false (.address (1, π)) X) := by
    rw [rayRef_disjointUnion_even]; exact coF_rayRef.mpr ⟨π, hπ, .inr (.inl ⟨rfl, rfl⟩)⟩
  have r₂ : R.rayRef (2 * k) 2 = some (siteRay false (.address (5, π)) X) := by
    rw [rayRef_disjointUnion_even]; exact coF_rayRef.mpr ⟨π, hπ, .inr (.inr ⟨rfl, rfl⟩)⟩
  have s₀ : R.rayRef (2 * k + 1) 0 = some (siteRay true (.address (5, π)) X) := by
    rw [rayRef_disjointUnion_odd]; exact coG_rayRef.mpr ⟨π, hπ, .inl ⟨rfl, rfl⟩⟩
  have s₁ : R.rayRef (2 * k + 1) 1 = some (siteRay false (.address (2, π)) X) := by
    rw [rayRef_disjointUnion_odd]; exact coG_rayRef.mpr ⟨π, hπ, .inr (.inl ⟨rfl, rfl⟩)⟩
  have s₂ : R.rayRef (2 * k + 1) 2 = some (siteRay false (.address (3, π)) X) := by
    rw [rayRef_disjointUnion_odd]; exact coG_rayRef.mpr ⟨π, hπ, .inr (.inr ⟨rfl, rfl⟩)⟩
  have hπmem := List.mem_of_getElem? hπ
  have hlink : Dual (siteColours (formulaSites A (5, [])))
      (siteRay false (.address (5, π)) X) (siteRay true (.address (5, π)) X) :=
    (dual_siteColours_iff plainTerm_X plainTerm_X).mpr
      ⟨ReusableObjects.formulaSites_root.mpr ⟨π, hπmem, rfl⟩, rfl, rfl, unifiable_X _⟩
  have hθ : Term.subst θ X = Term.subst (principalSubst hMGU H (2 * k + 1)) X :=
    subst_underlying_siteRay_inj plainTerm_X plainTerm_X
      (principalSubst_solves hMGU H (a := (2 * k, 2)) (b := (2 * k + 1, 0)) r₂ s₀ hlink)
  have hocc₁ : (R (2 * k + 1)).isSome := RawConstellation.isSome_of_rayRef s₀
  have hcl₁ : forestClass H ⟨2 * k + 1, hocc₁⟩ = d :=
    (forestClass_eq_iff H _ _).mpr (RawConstellation.LinkReach.single
      (RawConstellation.linked_of_rayRef (a := (2 * k + 1, 0)) (b := (2 * k, 2)) s₀ r₂
        hlink.symm))
  -- a ray with no colour of the cut has no partner
  have hnone : ∀ {x : Term signature},
      ¬ HasSelectedColour (siteColours (formulaSites A (5, []))) x →
      ∀ (b : Nat × Nat) (y : Term signature), R.rayRef b.1 b.2 = some y →
        ¬ Dual (siteColours (formulaSites A (5, []))) x y := fun h _ _ _ hd => h hd.1
  have hns : ∀ {b : Bool} {r : Nat}, r ≠ 5 →
      ¬ HasSelectedColour (siteColours (formulaSites A (5, []))) (siteRay b (.address (r, π)) X) :=
    fun hr hs => hr (formulaSites_root5_address ((hasSelectedColour_siteRay_iff plainTerm_X).mp hs))
  -- a free port is one of the four outer rays
  have hport : ∀ g : Fin (freePortCount d), freeRayRef d g = (2 * k, 0) ∨
      freeRayRef d g = (2 * k, 1) ∨ freeRayRef d g = (2 * k + 1, 1) ∨
        freeRayRef d g = (2 * k + 1, 2) := by
    intro g
    have hocc : (R (freeRayRef d g).1).isSome := d.onRaw.presentation.map.vertexDefined _
    have hcl : forestClass H ⟨(freeRayRef d g).1, hocc⟩ = d :=
      (eq_forestClass H (d := d) (o := ⟨(freeRayRef d g).1, hocc⟩)
        ⟨presentedDiagramOver d.onRaw, d.onRaw_class, (freePortAt d g).val.vertex, rfl⟩).symm
    have hhalf : (freeRayRef d g).1 / 2 = k := by
      have := RawConstellation.LinkReach.img_eq (img := fun i => i / 2)
        (fun i j hl => ReusableObjects.coassoc_linked_half hl) ((forestClass_eq_iff H _ _).mp hcl)
      simp only at this
      omega
    have hx := rayRef_freeRayRef d g
    rcases Nat.mod_two_eq_zero_or_one (freeRayRef d g).1 with e | e
    · have he : (freeRayRef d g).1 = 2 * k := by omega
      rw [rayRef_disjointUnion_of_even e, hhalf] at hx
      obtain ⟨π', hπ', h⟩ := coF_rayRef.mp hx
      obtain rfl : π = π' := Option.some.inj (hπ.symm.trans hπ')
      rcases h with ⟨hp, -⟩ | ⟨hp, -⟩ | ⟨hp, hv⟩
      · exact .inl (Prod.ext he hp)
      · exact .inr (.inl (Prod.ext he hp))
      · exfalso
        have hx' := rayRef_freeRayRef d g
        rw [show freeRayRef d g = (2 * k, 2) from Prod.ext he hp, r₂] at hx'
        exact not_dual_freeRayRef d g (b := (2 * k + 1, 0))
          (by rw [show freeRayRef d g = (2 * k, 2) from Prod.ext he hp]; exact r₂) s₀ hlink
    · have he : (freeRayRef d g).1 = 2 * k + 1 := by omega
      rw [rayRef_disjointUnion_of_odd e, hhalf] at hx
      obtain ⟨π', hπ', h⟩ := coG_rayRef.mp hx
      obtain rfl : π = π' := Option.some.inj (hπ.symm.trans hπ')
      rcases h with ⟨hp, -⟩ | ⟨hp, -⟩ | ⟨hp, -⟩
      · exfalso
        exact not_dual_freeRayRef d g (b := (2 * k, 2))
          (by rw [show freeRayRef d g = (2 * k + 1, 0) from Prod.ext he hp]; exact s₀) r₂
          hlink.symm
      · exact .inr (.inr (.inl (Prod.ext he hp)))
      · exact .inr (.inr (.inr (Prod.ext he hp)))
  -- the position of the triple copy a free port stands for
  let G : Fin (freePortCount d) → Nat := fun g =>
    if (freeRayRef d g).1 % 2 = 0 then (freeRayRef d g).2 else (freeRayRef d g).2 + 1
  have hGval : ∀ g, (freeRayRef d g = (2 * k, 0) ∧ G g = 0) ∨
      (freeRayRef d g = (2 * k, 1) ∧ G g = 1) ∨ (freeRayRef d g = (2 * k + 1, 1) ∧ G g = 2) ∨
      (freeRayRef d g = (2 * k + 1, 2) ∧ G g = 3) := by
    intro g
    rcases hport g with h | h | h | h <;> simp only [G, h] <;> simp
  have hGlt : ∀ g, G g < 4 := fun g => by
    rcases hGval g with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ <;> omega
  -- the ray of the class there
  have hG : ∀ g, (contractedStar hMGU d).2 g = Term.subst θ ((coStarT π)[G g]'(hGlt g)) := by
    intro g
    rcases hGval g with ⟨h, hg⟩ | ⟨h, hg⟩ | ⟨h, hg⟩ | ⟨h, hg⟩
    · have hx : R.rayRef (freeRayRef d g).1 (freeRayRef d g).2 =
          some (siteRay true (.address (0, π)) X) := by rw [h]; exact r₀
      rw [contractedStar_freeRayRef hMGU H d g hx]
      simp only [hg, coStarT, h]
      rfl
    · have hx : R.rayRef (freeRayRef d g).1 (freeRayRef d g).2 =
          some (siteRay false (.address (1, π)) X) := by rw [h]; exact r₁
      rw [contractedStar_freeRayRef hMGU H d g hx]
      simp only [hg, coStarT, h]
      rfl
    · have hx : R.rayRef (freeRayRef d g).1 (freeRayRef d g).2 =
          some (siteRay false (.address (2, π)) X) := by rw [h]; exact s₁
      rw [contractedStar_freeRayRef hMGU H d g hx]
      simp only [hg, coStarT, h, List.getElem_cons_succ, List.getElem_cons_zero, subst_siteRay]
      rw [hθ]
    · have hx : R.rayRef (freeRayRef d g).1 (freeRayRef d g).2 =
          some (siteRay false (.address (3, π)) X) := by rw [h]; exact s₂
      rw [contractedStar_freeRayRef hMGU H d g hx]
      simp only [hg, coStarT, h, List.getElem_cons_succ, List.getElem_cons_zero, subst_siteRay]
      rw [hθ]
  -- the correspondence of the rays
  let F : Fin (freePortCount d) → Fin (listStar (coStarT π)).1 := fun g => ⟨G g, hGlt g⟩
  have hinj : Function.Injective F := by
    intro g g' e
    have e' : G g = G g' := congrArg Fin.val e
    have href : freeRayRef d g = freeRayRef d g' := by
      rcases hGval g with ⟨h, hg⟩ | ⟨h, hg⟩ | ⟨h, hg⟩ | ⟨h, hg⟩ <;>
        rcases hGval g' with ⟨h', hg'⟩ | ⟨h', hg'⟩ | ⟨h', hg'⟩ | ⟨h', hg'⟩ <;>
        first | omega | rw [h, h']
    exact Fin.ext (freeRayRef_inj H href).2
  have hv₀ : d.HasVertexAt (2 * k) := forestClass_hasVertexAt H ⟨2 * k, hi⟩
  have hv₁ : d.HasVertexAt (2 * k + 1) := hcl₁ ▸ forestClass_hasVertexAt H ⟨2 * k + 1, hocc₁⟩
  have hsurj : ∀ p : Fin (listStar (coStarT π)).1, ∃ g, F g = p := by
    intro ⟨p, hp⟩
    have hp' : p < 4 := hp
    rcases (show p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 by omega) with rfl | rfl | rfl | rfl
    · obtain ⟨g, hg⟩ := exists_freeRayRef_of_hasVertexAt H (a := (2 * k, 0)) r₀ hv₀
        (hnone (hns (by decide)))
      refine ⟨g, Fin.ext ?_⟩
      rcases hGval g with ⟨h, h'⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> rw [hg] at h <;>
        first | exact h' | simp at h
    · obtain ⟨g, hg⟩ := exists_freeRayRef_of_hasVertexAt H (a := (2 * k, 1)) r₁ hv₀
        (hnone (hns (by decide)))
      refine ⟨g, Fin.ext ?_⟩
      rcases hGval g with ⟨h, _⟩ | ⟨h, h'⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> rw [hg] at h <;>
        first | exact h' | simp at h
    · obtain ⟨g, hg⟩ := exists_freeRayRef_of_hasVertexAt H (a := (2 * k + 1, 1)) s₁ hv₁
        (hnone (hns (by decide)))
      refine ⟨g, Fin.ext ?_⟩
      rcases hGval g with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, h'⟩ | ⟨h, _⟩ <;> rw [hg] at h <;>
        first | exact h' | simp at h
    · obtain ⟨g, hg⟩ := exists_freeRayRef_of_hasVertexAt H (a := (2 * k + 1, 2)) s₂ hv₁
        (hnone (hns (by decide)))
      refine ⟨g, Fin.ext ?_⟩
      rcases hGval g with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, h'⟩ <;> rw [hg] at h <;>
        first | exact h' | simp at h
  let πb : IndexBijection (Fin (freePortCount d)) (Fin (listStar (coStarT π)).1) :=
    IndexBijection.ofBijective F hinj hsurj
  -- the substitution back
  obtain ⟨τ, hτ⟩ := exists_factor_principalSubst hMGU H ReusableObjects.coassoc_solved ⟨2 * k, hi⟩
  have h : ∀ g, Term.subst τ ((contractedStar hMGU d).2 g) =
      (listStar (coStarT π)).2 (πb.forward g) := by
    intro g
    rw [hG g, SourceDualDescent.subst_subst]
    have hid : (fun z => Term.subst τ (θ z)) = Term.var := funext fun z => hτ ⟨2 * k, hi⟩ rfl z
    rw [hid, Term.subst_var]
    rfl
  have h' : ∀ p, Term.subst θ ((listStar (coStarT π)).2 p) =
      (contractedStar hMGU d).2 (πb.backward p) := by
    intro p
    rw [hG (πb.backward p)]
    show _ = Term.subst θ ((listStar (coStarT π)).2 (πb.forward (πb.backward p)))
    rw [πb.rightInv p]
  exact rawStar_variant_of_mutual_instances
    (a := fun g : Fin (freePortCount d) => (contractedStar hMGU d).2 g)
    (b := (listStar (coStarT π)).2) πb h h'

/-- **The contraction of `δ₁ ⊎ δ₂` at the cut is the triple copy**, up to presentation: its classes
are the routes, each the star of `δ₁` with the star of `δ₂` of its route. -/
theorem ReusableObjects.coassoc_contracted_equivalent
    (H : SolvableForest ((coF A).disjointUnion (coG A)) (siteColours (formulaSites A (5, []))) N) :
    (contracted hMGU ((coF A).disjointUnion (coG A))
      (siteColours (formulaSites A (5, [])))).PresentationEquivalent (coT A) := by
  let R := (coF A).disjointUnion (coG A)
  have hlen : ∀ {o : Nat}, ((coT A) o).isSome → o < A.leafRoutes.length := fun h => by
    have := RawConstellation.ofList_isSome_iff.mp h
    simpa only [List.length_map] using this
  have hocc : ∀ o : (coT A).Occurrence, (R (2 * o.val)).isSome := fun o => by
    rw [isSome_disjointUnion_of_even (by omega), show 2 * o.val / 2 = o.val by omega]
    exact RawConstellation.ofList_isSome_iff.mpr
      (by simpa only [List.length_map] using hlen o.property)
  let f : (coT A).Occurrence → RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R)
      (siteColours (formulaSites A (5, []))) := fun o => forestClass H ⟨2 * o.val, hocc o⟩
  have hinj : Function.Injective f := fun o o' e => Subtype.ext (by
    have := RawConstellation.LinkReach.img_eq (img := fun i => i / 2)
      (fun i j hl => ReusableObjects.coassoc_linked_half hl) ((forestClass_eq_iff H _ _).mp e)
    simp only at this
    omega)
  have hsurj : ∀ d, ∃ o, f o = d := by
    intro d
    obtain ⟨o, rfl⟩ := exists_eq_forestClass H d
    have hlt : o.val / 2 < A.leafRoutes.length := by
      have h := o.property
      rcases Nat.mod_two_eq_zero_or_one o.val with e | e
      · rw [isSome_disjointUnion_of_even e] at h
        have := RawConstellation.ofList_isSome_iff.mp h
        simpa only [List.length_map] using this
      · rw [isSome_disjointUnion_of_odd e] at h
        have := RawConstellation.ofList_isSome_iff.mp h
        simpa only [List.length_map] using this
    have ho : ((coT A) (o.val / 2)).isSome :=
      RawConstellation.ofList_isSome_iff.mpr (by simpa only [List.length_map] using hlt)
    refine ⟨⟨o.val / 2, ho⟩, (forestClass_eq_iff H _ _).mpr ?_⟩
    show R.LinkReach (siteColours (formulaSites A (5, []))) (2 * (o.val / 2)) o.val
    rcases Nat.mod_two_eq_zero_or_one o.val with e | e
    · rw [show 2 * (o.val / 2) = o.val by omega]
      exact .refl
    · obtain ⟨k, hk⟩ : ∃ k, o.val = 2 * k + 1 := ⟨o.val / 2, by omega⟩
      have e1 : o.val / 2 = k := by omega
      have hlt' : k < A.leafRoutes.length := e1 ▸ hlt
      rw [e1, hk]
      have hπ : A.leafRoutes[k]? = some A.leafRoutes[k] := List.getElem?_eq_getElem hlt'
      have r₂ : R.rayRef (2 * k) 2 = some (siteRay false (.address (5, A.leafRoutes[k])) X) := by
        rw [rayRef_disjointUnion_even]
        exact coF_rayRef.mpr ⟨_, hπ, .inr (.inr ⟨rfl, rfl⟩)⟩
      have s₀ : R.rayRef (2 * k + 1) 0 =
          some (siteRay true (.address (5, A.leafRoutes[k])) X) := by
        rw [rayRef_disjointUnion_odd]
        exact coG_rayRef.mpr ⟨_, hπ, .inl ⟨rfl, rfl⟩⟩
      have hd : Dual (siteColours (formulaSites A (5, [])))
          (siteRay false (.address (5, A.leafRoutes[k])) X)
          (siteRay true (.address (5, A.leafRoutes[k])) X) :=
        (dual_siteColours_iff plainTerm_X plainTerm_X).mpr
          ⟨ReusableObjects.formulaSites_root.mpr ⟨_, List.getElem_mem hlt', rfl⟩, rfl, rfl,
            unifiable_X _⟩
      exact RawConstellation.LinkReach.single (RawConstellation.linked_of_rayRef
        (a := (2 * k, 2)) (b := (2 * k + 1, 0)) r₂ s₀ hd)
  let b := IndexBijection.ofBijective f hinj hsurj
  have e : (contracted hMGU R (siteColours (formulaSites A (5, [])))).PresentationEquivalent
      (RawConstellation.ofFamily (fun o : (coT A).Occurrence => o.val) (coT A).starAt) := by
    refine ⟨RawConstellation.ofFamilyEquiv RayInjectiveCorrectSaturatedDiagram.natCode_injective
      (fun _ _ h => Subtype.ext h) b.symm fun d => ?_⟩
    have hlt := hlen (b.backward d).property
    have hπ : A.leafRoutes[(b.backward d).val]? = some A.leafRoutes[(b.backward d).val] :=
      List.getElem?_eq_getElem hlt
    have hv := ReusableObjects.coassoc_star_variant hMGU H hπ (hocc (b.backward d))
    have hd : forestClass H ⟨2 * (b.backward d).val, hocc (b.backward d)⟩ = d := b.rightInv d
    rw [hd] at hv
    have hst : (coT A).starAt (b.backward d) =
        listStar (coStarT A.leafRoutes[(b.backward d).val]) := by
      rw [RawConstellation.ofList_starAt]
      simp only [List.getElem_map]
    show (contractedStar hMGU d).Variant ((coT A).starAt (b.symm.forward d))
    rw [show b.symm.forward d = b.backward d from rfl, hst]
    exact hv
  obtain ⟨e⟩ := e
  exact ⟨e.trans (RawConstellation.ofFamilyStarAt _)⟩

/-- **The sites of the triple copy**: its four roots. -/
abbrev coTPlacement (A : Formula) : Placement :=
  [(A.dual, (0, [])), (A, (1, [])), (A, (2, [])), (A, (3, []))]

omit hMGU in
theorem coT_located : Located (placedSites (coTPlacement A)) (coT A) := by
  intro k p x hx
  obtain ⟨π, hπ, h⟩ := ReusableObjects.rayRef_routes.mp hx
  have hπm := List.mem_of_getElem? hπ
  have hπd : π ∈ A.dual.leafRoutes := by rw [Formula.leafRoutes_dual]; exact hπm
  simp only [coStarT, ReusableObjects.getElem?_four] at h
  have site : ∀ {C : Formula} (r : Nat), (C, ((r : Nat), ([] : List Branch))) ∈ coTPlacement A →
      π ∈ C.leafRoutes → placedSites (coTPlacement A) (.address (r, π)) := fun r hc hm =>
    ⟨_, hc, by simpa only [List.nil_append] using formulaSites_of_route _ (r, []) hm⟩
  refine .inl ?_
  rcases h with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩
  · exact ⟨_, _, _, site 0 (by simp) hπd, plainTerm_X, rfl⟩
  · exact ⟨_, _, _, site 1 (by simp) hπm, plainTerm_X, rfl⟩
  · exact ⟨_, _, _, site 2 (by simp) hπm, plainTerm_X, rfl⟩
  · exact ⟨_, _, _, site 3 (by simp) hπm, plainTerm_X, rfl⟩

/-- **The frozen cut of `δ₁` and `δ₂` is the triple copy**, up to presentation: nothing is left at
the cut to freeze. -/
theorem ReusableObjects.coassoc_frozenCut
    (H : SolvableForest ((coF A).disjointUnion (coG A)) (siteColours (formulaSites A (5, []))) N) :
    (frozenCut hMGU (formulaSites A (5, [])) (coF A) (coG A)).PresentationEquivalent (coT A) := by
  obtain ⟨e⟩ := ReusableObjects.coassoc_contracted_equivalent hMGU H
  have e' := freeze_presentationEquiv (formulaSites A (5, [])) e
  have hap : Apart (formulaSites A (5, [])) (placedSites (coTPlacement A)) :=
    formulaSites_apart_placed fun c hc => by
      simp only [coTPlacement, List.mem_cons, List.mem_nil_iff, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl <;> exact apart_of_index (by simp)
  rw [freeze_eq_self hap coT_located] at e'
  exact ⟨e'⟩

end CoassocContract

/-! ## Coassociativity -/

section Coassoc

/-- **A relocation of a constellation of one star per route**, ray by ray. -/
theorem ReusableObjects.relocate_routes (ρ : SiteRelocation) (A : Formula)
    (rs : List Branch → List (Term signature)) :
    ρ.relocate (RawConstellation.ofList (A.leafRoutes.map fun π => listStar (rs π))) =
      RawConstellation.ofList (A.leafRoutes.map fun π => listStar ((rs π).map ρ.ray)) := by
  show (RawConstellation.ofList _).mapRays ρ.ray = _
  rw [RawConstellation.mapRays_ofList, List.map_map]
  congr 1
  refine List.map_congr_left fun π _ => ?_
  exact mapRays_listStar ρ.ray (rs π)

theorem ReusableObjects.tableReloc_map {l : List Nat} {hl : l.Nodup} {n x : Nat}
    (h : l[n]? = some x) (π : List Branch) :
    (tableReloc l hl).map (.address (n, π)) = .address (x, π) := by
  show StableSite.address (tableIndex l n, π) = _
  rw [tableIndex_of_getElem? h]

/-- **`δ_A` named with its second output at the root `4`**. -/
abbrev coF4 (A : Formula) : RawConstellation signature :=
  RawConstellation.ofList (A.leafRoutes.map fun π => listStar
    [siteRay true (.address (0, π)) X, siteRay false (.address (1, π)) X,
      siteRay false (.address (4, π)) X])

/-- **`δ_A` named with its first output at the root `4` and its second at `1`**. -/
abbrev coF4a (A : Formula) : RawConstellation signature :=
  RawConstellation.ofList (A.leafRoutes.map fun π => listStar
    [siteRay true (.address (0, π)) X, siteRay false (.address (4, π)) X,
      siteRay false (.address (1, π)) X])

theorem relocate_copyArrow_24 (A : Formula) :
    (ReusableObjects.transpReloc 2 4).relocate (copyArrow A) = coF4 A := by
  show (ReusableObjects.transpReloc 2 4).relocate
    (RawConstellation.ofList (A.leafRoutes.map fun π => listStar
      [siteRay true (.address (0, π)) X, siteRay false (.address (1, π)) X,
        siteRay false (.address (2, π)) X])) = _
  rw [ReusableObjects.relocate_routes]
  simp only [List.map_cons, List.map_nil, relocate_siteRay, ReusableObjects.transpReloc_map]
  rfl

theorem relocate_coF4_45 (A : Formula) :
    (ReusableObjects.transpReloc 4 5).relocate (coF4 A) = coF A := by
  rw [ReusableObjects.relocate_routes]
  simp only [List.map_cons, List.map_nil, relocate_siteRay, ReusableObjects.transpReloc_map]
  rfl

theorem relocate_copyArrow_523 (A : Formula) :
    (tableReloc [5, 2, 3] (by decide)).relocate (copyArrow A) = coG A := by
  show (tableReloc [5, 2, 3] _).relocate (RawConstellation.ofList (A.leafRoutes.map fun π =>
    listStar [siteRay true (.address (0, π)) X, siteRay false (.address (1, π)) X,
      siteRay false (.address (2, π)) X])) = _
  rw [ReusableObjects.relocate_routes]
  simp only [List.map_cons, List.map_nil, relocate_siteRay]
  rfl

theorem relocate_copyArrow_041 (A : Formula) :
    (tableReloc [0, 4, 1] (by decide)).relocate (copyArrow A) = coF4a A := by
  show (tableReloc [0, 4, 1] _).relocate (RawConstellation.ofList (A.leafRoutes.map fun π =>
    listStar [siteRay true (.address (0, π)) X, siteRay false (.address (1, π)) X,
      siteRay false (.address (2, π)) X])) = _
  rw [ReusableObjects.relocate_routes]
  simp only [List.map_cons, List.map_nil, relocate_siteRay]
  rfl

theorem relocate_coT_0312 (A : Formula) :
    (tableReloc [0, 3, 1, 2] (by decide)).relocate (coT A) =
      RawConstellation.ofList (A.leafRoutes.map fun π => listStar
        [siteRay true (.address (0, π)) X, siteRay false (.address (3, π)) X,
          siteRay false (.address (1, π)) X, siteRay false (.address (2, π)) X]) := by
  rw [ReusableObjects.relocate_routes]
  simp only [coStarT, List.map_cons, List.map_nil, relocate_siteRay]
  rfl

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {A : Formula} (hA : IsNegPar A)

include hA in
theorem copyArrow_located :
    Located (placedSites (rootsAt [(A.dual, 0), (A, 1), (A, 2)])) (copyArrow A) :=
  (copyArrow_mem hA).1.2

include hMGU hA in
/-- **`δ ∘_b δ` is the triple copy**, up to presentation: its second output, cut against the input
of a second copy, is replaced by the second copy's two outputs. -/
theorem copyArrow_comp_b :
    (repComp hMGU A [] [A, A] [A.dual, A] [] (copyArrow A) (copyArrow A)).PresentationEquivalent
      (coT A) := by
  rw [repComp_eq]
  have hm₁ : MovesPlacement (ReusableObjects.transpReloc 2 4)
      (rootsAt [(A.dual, 0), (A, 1), (A, 2)]) (rootsAt [(A.dual, 0), (A, 1), (A, 4)]) :=
    .cons _ (fun _ => rfl) (.cons _ (fun _ => rfl) (.cons _ (fun _ => rfl) .nil))
  have hm₂ : MovesPlacement (tableReloc [5, 2, 3] (by decide))
      (rootsAt [(A.dual, 0), (A, 1), (A, 2)]) (rootsAt [(A.dual, 5), (A, 2), (A, 3)]) :=
    .cons _ (fun π => ReusableObjects.tableReloc_map rfl π)
      (.cons _ (fun π => ReusableObjects.tableReloc_map rfl π)
        (.cons _ (fun π => ReusableObjects.tableReloc_map rfl π) .nil))
  have e₁ : named (leftNames A [] [A, A] [A.dual, A] []) (copyArrow A) = coF4 A := by
    rw [← relocate_copyArrow_24]
    exact MovesPlacement.relocate_eq (moveRel_moves ⟨_, hm₁⟩) hm₁ (copyArrow_located hA)
  have e₂ : named (rightNames A [] [A, A] [A.dual, A] []) (copyArrow A) = coG A := by
    rw [← relocate_copyArrow_523]
    exact MovesPlacement.relocate_eq (moveRel_moves ⟨_, hm₂⟩) hm₂ (copyArrow_located hA)
  rw [e₁, e₂]
  show (wiredCut hMGU A (4, []) (5, []) (coF4 A) (coG A)).PresentationEquivalent (coT A)
  have hap : PlacedApart ((A, ((4 : Nat), ([] : List Branch))) ::
      (A, ((5 : Nat), ([] : List Branch))) :: [(A.dual, (0, [])), (A, (1, []))]) :=
    placedApart_roots [(A, 4), (A, 5), (A.dual, 0), (A, 1)]
      (show ([4, 5, 0, 1] : List Nat).Nodup by decide)
  have hm₃ : MovesPlacement (ReusableObjects.transpReloc 2 4)
      [(A, (2, [])), (A.dual, (0, [])), (A, (1, []))]
      [(A, (4, [])), (A.dual, (0, [])), (A, (1, []))] :=
    .cons _ (fun _ => rfl) (.cons _ (fun _ => rfl) (.cons _ (fun _ => rfl) .nil))
  have hΦ : placed [(A, (4, [])), (A.dual, (0, [])), (A, (1, []))] (coF4 A) := by
    rw [← relocate_copyArrow_24]
    exact hm₃.placed_iff.mpr (copyArrow_mem_cutFirst hA)
  have hadm₂ : AdmissibleAt A (2, []) (copyArrow A) :=
    (copyArrow_isAdmissibleArrow hA).admissible (A, (2, []))
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have hadm : AdmissibleAt A (4, []) (coF4 A) := by
    rw [← relocate_copyArrow_24]
    exact (admissibleAt_relocate (copyArrow_mem hA).1.2 (fun _ => rfl)).mpr hadm₂
  have hρ : MovesPlacement (ReusableObjects.transpReloc 4 5)
      [(A, (4, [])), (A.dual, (0, [])), (A, (1, []))]
      [(A, (5, [])), (A.dual, (0, [])), (A, (1, []))] :=
    .cons _ (fun _ => rfl) (.cons _ (fun _ => rfl) (.cons _ (fun _ => rfl) .nil))
  have h := wiredCut_of_admissible_left hMGU hap hΦ hadm hρ (coG A)
  rw [relocate_coF4_45] at h
  have hap' : PlacedApart ((A, ((5 : Nat), ([] : List Branch))) ::
      ([(A.dual, (0, [])), (A, (1, []))] ++ [(A, (2, [])), (A, (3, []))])) :=
    placedApart_roots [(A, 5), (A.dual, 0), (A, 1), (A, 2), (A, 3)]
      (show ([5, 0, 1, 2, 3] : List Nat).Nodup by decide)
  have hF : placed ((A, (5, [])) :: [(A.dual, (0, [])), (A, (1, []))]) (coF A) := by
    rw [← relocate_coF4_45]
    exact hρ.placed_iff.mpr hΦ
  have hG : placed ((A.dual, (5, [])) :: [(A, (2, [])), (A, (3, []))]) (coG A) := by
    rw [← relocate_copyArrow_523]
    exact hm₂.placed_iff.mpr (copyArrow_mem hA)
  obtain ⟨N, H⟩ := cut_solvableForest hMGU hap' hF hG
  exact presentationEquivalent_trans h (ReusableObjects.coassoc_frozenCut hMGU H)

include hMGU hA in
/-- **`δ ∘_a δ` is `δ ∘_b δ`**, up to `~ps`: the composite at the first output names `δ_A`'s
outputs the other way round, which is the same arrow up to presentation (cocommutativity, at
the composite's roots), and the wired cut respects `~ps`. -/
theorem copyArrow_comp_a_b :
    PlainSiteEquivalent (repComp hMGU A [] [A, A] [A.dual] [A] (copyArrow A) (copyArrow A))
      (repComp hMGU A [] [A, A] [A.dual, A] [] (copyArrow A) (copyArrow A)) := by
  rw [repComp_eq, repComp_eq]
  have hm₁ : MovesPlacement (ReusableObjects.transpReloc 2 4)
      (rootsAt [(A.dual, 0), (A, 1), (A, 2)]) (rootsAt [(A.dual, 0), (A, 1), (A, 4)]) :=
    .cons _ (fun _ => rfl) (.cons _ (fun _ => rfl) (.cons _ (fun _ => rfl) .nil))
  have hm₂ : MovesPlacement (tableReloc [0, 4, 1] (by decide))
      (rootsAt [(A.dual, 0), (A, 1), (A, 2)]) (rootsAt [(A.dual, 0), (A, 4), (A, 1)]) :=
    .cons _ (fun π => ReusableObjects.tableReloc_map rfl π)
      (.cons _ (fun π => ReusableObjects.tableReloc_map rfl π)
        (.cons _ (fun π => ReusableObjects.tableReloc_map rfl π) .nil))
  have e₁ : named (leftNames A [] [A, A] [A.dual, A] []) (copyArrow A) = coF4 A := by
    rw [← relocate_copyArrow_24]
    exact MovesPlacement.relocate_eq (moveRel_moves ⟨_, hm₁⟩) hm₁ (copyArrow_located hA)
  have e₂ : named (leftNames A [] [A, A] [A.dual] [A]) (copyArrow A) = coF4a A := by
    rw [← relocate_copyArrow_041]
    exact MovesPlacement.relocate_eq (moveRel_moves ⟨_, hm₂⟩) hm₂ (copyArrow_located hA)
  rw [e₁, e₂]
  have hv : (coF4a A).PresentationEquivalent (coF4 A) :=
    ReusableObjects.ofList_equivalent (by simp) fun i h => by
      simp only [List.getElem_map]
      exact RawStar.variant_of_perm (List.Perm.cons _ (List.Perm.swap _ _ _))
  exact PlainSiteEquivalent.wiredCut hMGU (PlainSiteEquivalent.of_equivalent hv)
    (PlainSiteEquivalent.refl _)

include hMGU hA in
/-- **Coassociativity of `δ_A` in 𝐀**, up to `~ps`: `δ ∘_a δ`, its entries put in the order
`A•, a₂, b₂, b₁`, is `δ ∘_b δ`. The latter is the triple copy up to presentation
(`copyArrow_comp_b`), the former is the latter up to `~ps` (`copyArrow_comp_a_b`), and this
permutation of its outputs keeps the triple copy, up to presentation. -/
theorem copyArrow_coassoc :
    PlainSiteEquivalent
      (named (ListIso.swap [A.dual] [A] [A, A] []).pos
        (repComp hMGU A [] [A, A] [A.dual] [A] (copyArrow A) (copyArrow A)))
      (repComp hMGU A [] [A, A] [A.dual, A] [] (copyArrow A) (copyArrow A)) := by
  have hb := copyArrow_comp_b hMGU hA
  have hab := copyArrow_comp_a_b hMGU hA
  have hm : MovesPlacement (tableReloc [0, 3, 1, 2] (by decide))
      (rootsAt [(A.dual, 0), (A, 1), (A, 2), (A, 3)])
      (rootsAt [(A.dual, 0), (A, 3), (A, 1), (A, 2)]) :=
    .cons _ (fun π => ReusableObjects.tableReloc_map rfl π)
      (.cons _ (fun π => ReusableObjects.tableReloc_map rfl π)
        (.cons _ (fun π => ReusableObjects.tableReloc_map rfl π)
          (.cons _ (fun π => ReusableObjects.tableReloc_map rfl π) .nil)))
  have hT : (named (ListIso.swap [A.dual] [A] [A, A] []).pos (coT A)).PresentationEquivalent
      (coT A) := by
    have e : named (ListIso.swap [A.dual] [A] [A, A] []).pos (coT A) =
        (tableReloc [0, 3, 1, 2] (by decide)).relocate (coT A) :=
      MovesPlacement.relocate_eq (moveRel_moves ⟨_, hm⟩) hm coT_located
    rw [e, relocate_coT_0312]
    refine ReusableObjects.ofList_equivalent (by simp) fun i h => ?_
    simp only [List.getElem_map, coStarT]
    exact RawStar.variant_of_perm
      (List.Perm.cons _ (List.perm_append_comm (l₁ := [_]) (l₂ := [_, _])))
  have h₁ : PlainSiteEquivalent
      (named (ListIso.swap [A.dual] [A] [A, A] []).pos
        (repComp hMGU A [] [A, A] [A.dual] [A] (copyArrow A) (copyArrow A)))
      (named (ListIso.swap [A.dual] [A] [A, A] []).pos
        (repComp hMGU A [] [A, A] [A.dual, A] [] (copyArrow A) (copyArrow A))) :=
    PlainSiteEquivalent.relocate _ hab
  have h₂ : PlainSiteEquivalent
      (named (ListIso.swap [A.dual] [A] [A, A] []).pos
        (repComp hMGU A [] [A, A] [A.dual, A] [] (copyArrow A) (copyArrow A)))
      (named (ListIso.swap [A.dual] [A] [A, A] []).pos (coT A)) :=
    PlainSiteEquivalent.relocate _ (PlainSiteEquivalent.of_equivalent hb)
  exact ((h₁.trans h₂).trans (PlainSiteEquivalent.of_equivalent hT)).trans
    (PlainSiteEquivalent.of_equivalent (presentationEquivalent_symm hb))

end Coassoc

/-! ## The forward half of D4 -/

/-- **D4, (iii) ⇒ (ii), with the canonical structure**: for a `⅋` of negative literals `A`,
`δ_A` and `ε_A` are admissible arrows making `A` a commutative `⅋`-comonoid in 𝐀, every law up to
`~ps`, under the library's assumption on unification (`hMGU`), which every composite needs. -/
theorem commParComonoid_copyArrow :
    ∀ (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n)) (A : Formula),
      IsNegPar A → CommParComonoid hMGU A (copyArrow A) (discardArrow A) := fun hMGU _ hA =>
  ⟨copyArrow_isAdmissibleArrow hA, discardArrow_isAdmissibleArrow hA, copyArrow_counit_a hMGU hA,
    copyArrow_counit_b hMGU hA, copyArrow_coassoc hMGU hA, copyArrow_cocomm hA⟩

end TranscendentalSyntax.MLL.LocalisedStellar
