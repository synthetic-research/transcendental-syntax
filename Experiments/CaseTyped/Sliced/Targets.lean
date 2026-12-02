import Experiments.CaseTyped.Sliced.Execution
import Experiments.CaseTyped.Targets

/-!
# E-sl: P1b's target statements and the sources' computed cases

The sliced extension E-sl of R_c⁺ (P1b of #58, C3) is an experimental alternative in the
blueprint's sense (role X): semantics that the sources do not define, not ES2022 as printed; (c)
stays the established reconstruction in the main library. This module states P1b's results, for
review before any proof, in the plan's order (issuecomment-7284732686, §3, "P1b"): conservativity,
R7 (composition), R9 (points), R11 (`Rel_tot`, with D4), R8 (the closure principle) and R12 (with
VGC's hypothesis). The R-numbers are GC's (reports/GC-final-report.md). Every target and every
fixture is a `def … : Prop`: **nothing is proved here, and nothing here is a hypothesis of any
definition.**

**The targets**, each with its ledger item; the synthesis's §4 bullet it matches is in its row.
1. *Conservativity on the overlap with the base* (GC's R10, C3 (d), report ll. 228–239; VGC report
   §1.6, ll. 230–238): `slicedConservativeVerdicts` (G1.eqc), `slicedConservativeEquivC` (G1.eqc),
   `slicedConservativeMembers` (G1.rel), `slicedConservativeExecution` and its converse
   `slicedExecutionLifting` (G1.comp), the invariance of verdicts under relabelling at case-typed
   locations, `slicedRelabellingInvariance` (G1.eqc), and `D = D_c` on the executed cuts,
   `slicedCutLinkAgreement` (G0.DDc).
2. *R7, composition* (GC's Theorem A, report ll. 174–190; VGC report §1.3, ll. 131–151), with R4,
   the classification it rests on (report ll. 111–116): `slicedEquivIffRel` (G1.eqc),
   `slicedCompositionExecutions`, `slicedCompositionRelation`, `slicedCompositionMembers`,
   `slicedCompositionCongr`, `slicedCompositionUnits` and `slicedCompositionAssoc` (G1.comp).
3. *R9, points* (GC's Theorem C, report ll. 211–226; VGC report §1.5, ll. 190–210):
   `slicedTypeMembers`, `slicedPointsRealised`, `slicedCoPointsCovers` and
   `slicedBiorthogonalFormula` (G1.rel), `slicedPointsEquiv` (G1.eqc), `slicedPointImage`,
   `slicedPointApplicationExecutions`, the non-vacuity of point application, and
   `slicedPointApplicationClosure` (G1.comp).
4. *R11, `Rel_tot`, with D4* (GC's Theorem E, report ll. 241–258; VGC report §1.5, ll. 212–228):
   `slicedArrowMembersSingleLeaf` and its converse `slicedTotalCandidatesAreMembers` (G1.rel),
   `slicedArrowCategoryEquivRelTot`, `slicedTerminalCoproduct`, `slicedHomFromOneCount`,
   `slicedNoProductTwoTwo` and `slicedTensorRelation` (G1.comp), `slicedCopyLaw`,
   `slicedCopyLawExecutions` and `slicedComonoidMorphisms` (G1.cmor).
5. *R8, the closure principle* (GC's Theorem B, report ll. 192–209; VGC report §1.4,
   ll. 153–188): `slicedClosureAtPoints`, `slicedClosureForArrows`, for the tests compatible with
   the cut's regroupings, and `polarTestsCompatible` (G1.comp).
6. *R12, with VGC's hypothesis* (GC's Proposition P, report ll. 260–268; VGC report §1.1,
   ll. 49–97, repair 1, l. 316): `locatedCompositesObstruction` and `nonLocatedCompositeClosure`,
   for the same compatible tests (G1.comp).

**The fixtures** (`Fixtures`): GC's K1, K1′, K2 and K3 (report ll. 130–143), VGC's (B*)(i), the
counterexample that makes singletons labelled (report ll. 175–181), VGC's two demonic computations
(report ll. 110–118), the hom-set counts that refute `×` as a product (report l. 250; VGC
l. 220), the correlated points against `[+ℓ(pair(a, b))]` (report l. 221), the labelled unit (VGC
report l. 147), and the boundary (Q) of associativity with its mirror (GC report l. 273; VGC report
l. 264). After the review of #508: its two counterexamples to the closure principle for every test
(P1), VH's A2 against relabelling at an R00 site (item 3), and the H-track's HD3d intermediate and
HD4a's repeated guards, with their multiplicities (decision 5).

**Where a target departs from the source's wording** (each recorded in its docstring).
- *R7's associativity* is stated where neither intermediate composite is empty. GC states it for all
  single-leaf candidates (report l. 179), but its own (Q) (report ll. 42–43, 270–273), which VGC
  verifies by hand (report l. 264), breaks it there, and so does its mirror:
  `Fixtures.fixtureAssociativityNeedsNonemptyIntermediates`.
- *R8 (B2) and R12's non-located escape* are stated for the tests compatible with the cut's
  regroupings (`ClosureCompatible`, `KeepsInferredSplits`), where GC and VGC state them for every
  test: regrouping a test with a factor can join their inferred splits
  (`Fixtures.fixtureClosureRegrouping`, `Fixtures.fixtureNonLocatedRegrouping`; the review of #508,
  P1, its option (i)).
- *R12* carries VGC's hypothesis, located composites (VGC report l. 316); the non-located
  realisation is a target of its own.
- *R8's general form*, (B\*), is not stated: deferred, below.

**Deferred, and why.**
- *(B\*)*, GC's general closure principle (report l. 201) in VGC's repaired form (report
  ll. 319–321): it needs the components of a sliced skeleton that a test links, and GC's ground
  realisations of a component (Lemma I, report ll. 100–109), which no definition here or in the base
  provides for bundles; its proof needs the coverings of cyclic components, C1, not on main. Its two
  counterexamples are calibrated: (i) by `Fixtures.fixtureSingletonLabels`; (ii) is not stated,
  since VGC gives its component C₂ only as "a realisable component whose output is always b"
  (l. 186). Deferred until C1, under the compatible-partition contract `KeepsInferredSplits` (the
  review of #508, decision 4: "defer B* pending C1/component-realization proof, with explicit
  compatible partition contract").
- *The proofs of `slicedClosureForArrows` and `nonLocatedCompositeClosure`* need C1: the first for
  cyclic tests ("The path lifts to disjoint copies in every covering", GC report l. 199), the second
  through Lemma I's cyclic case. Their statements use the pole alone, so they are stated. C1 does
  not bear on their compatibility hypotheses: the review's counterexamples are acyclic.
- *The closure principle beyond the compatible tests*, the review's option (ii): "a
  block/partition-preserving notion of cut context/orthogonality, with explicit conservativity and
  coherence requirements" (the review of #508, P1). It would change the pole on regrouped sides.
- *The symmetric monoidal structure of `×`* (GC report l. 251): only `f ⊗ g`'s relation and
  membership are stated (`slicedTensorRelation`); the associator and the symmetry would be new
  syntax.
- *The bundled category and its equivalence with `Rel_tot^{fin,≠∅}`*, through #498's category
  interface (`LocalisedStellar.CategoryData`): `slicedArrowCategoryEquivRelTot` is the unbundled
  package (the review of #508, item 4).
- *`D = D_c` on the copy laws' and the tensor's cuts*: `slicedCutLinkAgreement` covers the
  composites and point application.
- *GC's dead constellation* (R13, report ll. 270–284), which needs an internal site and is not in
  P1b's order, kept apart from the repaired R7 (the review of #508, decision 1: "keep repaired R7
  and separate R13"); and GC's decorrelation clause of R9 (report l. 214), an instance-set fact with
  no sliced content.

**Reading choices.**
- *Sites.* Arrows sit at R00's root placement of `⊢ A^⊥, B`, `(0, [])` and `(1, [])`, as in the
  base; composites move `f`'s output to `(2, [])` and `g`'s input to `(3, [])`
  (`CompositeRelocations`); a point applied to an arrow sits at `(2, [])`, cut against the arrow's
  input. The cut's atom is immaterial (R00's wiring reads the leaf), and is `0`.
- *Locations of cut unions* (`siteLocation`, `cutLocation`) list every site of the union with its
  sort: `Ex_sl` infers R_c's splits there, and needs their sites case-typed.
- *Members* are the members of `⊢ A^⊥, B` in `𝒰_c^nd` (`slicedArrowSequent`); *candidates* are GC's
  single-leaf candidates (`SlicedCandidate`). GC's R7 and R8 (B1) are about candidates, its R11 and
  R8 (B2) about members.
- *"a meets a guard"* (GC's (B1), report l. 194) is read as VGC reads it: "R_f[U(a)] ≠ ∅, by Lemma
  G" (report l. 159).
- *Compatible tests* (`ClosureCompatible`) are those whose regroupings with the cut's factors keep
  every side's inferred splits, TFb's step 6 of G4.1 made a hypothesis (TFb report l. 219). For
  members `f` and `g`, single-leaf candidates, that says [hand]: unless `f` is labelled, `T` has no
  unlabelled `+` ray at `A`'s site `(0, [])`, the only site where a test's `+` ray can meet a
  factor's or the wire's. It holds for the tests of the sources' polarity (`polarTestsCompatible`).
- *Fixtures* take the sources' sites as `(0, [])`, `(1, [])`, …, in the order the sources name them,
  and the sources' variables as `X`, `Y` (`varY`) and `Z`, each with its site's sort.

**The review of #508's six decisions**, where they bear (issuecomment-7342673992): (1) R7 stays
repaired and R13 apart (`slicedCompositionAssoc`); (2) new ledger ids, `G1.closure` and
`G1.obstr`, come later (Ledger, below); (3) the link relation stays a parameter of `Ex_sl`, with
`D = D_c` on the executed cuts (`slicedCutLinkAgreement`); (4) (B\*) waits for C1, under the
compatible-partition contract (`KeepsInferredSplits`); (5) the H-track's regressions are fixtures
here; (6) the angelic count and the tree domain stay (`CaseTyped.Sliced.Universe`,
`CaseTyped.Sliced.Execution`).

**Source contract.** GC's report (reports/GC-final-report.md) and VGC's
(reports/VGC-final-report.md), read-only in the Gate 0 notes folder, with their line numbers; the
DT/GC record 7236434619 §2 (ll. 57–88), VGC's record 7237143897, the P1–P4 synthesis 7240184179
(l. 13, l. 27, §4 ll. 70–79), the review 7242246783, TFb's report (R7, ll. 165–183; R9–R12,
ll. 201–256; l. 5, the interface tests' signs) and record 7230026267, and VTb's record 7230968090
(§1 (d), the located universe). The review of #508 (issuecomment-7342673992). The H-track's
records HD3 (7327598315) and HD4 (7327782545), through the base modules that check them, and VH's
A2 through the base's `Fixtures.fixtureA2`.

**What is not claimed here.** That any target or fixture holds: they are statements for review.
That E-sl is generated: its ingredients are supplied (`CaseTyped.Sliced.Universe`,
`CaseTyped.Sliced.Execution`). Nothing beyond GC's all-typed single-leaf fragment (GC report
l. 6): generated finite types, every site case-typed, single leaves.

**Choice.** The statements that mention `Ex_sl` (`IsSlicedExecution`), the base's
`WiredCutExecution` or `CompositeExecution`, or a relocation, use `Classical.choice`; the others,
and the fixtures' constellations, use none.

**Ledger** (plan §4). Scope: sliced. Targets (kind target, lean target): items 1–6 above, under
G0.DDc, G1.rel, G1.eqc, G1.comp and G1.cmor, each given S0.*, S1.sl, and S1.syntax, S1.wire and
L.hMGU where it reads them. Calibrations: the fixtures and their constellations. Support:
`siteLocation`, `cutLocation`, `SlicedCompositeExecution` (S1.sl), `PointValues`, `ProducerStar`,
`IsSlicedPoint`, `ConsumerStar`, `SlicedCover`, `SlicedAdmitsInput`, `slicedArrowRel` (G1.rel),
`TotalRelation`, `SlicedArrow`, `ClosureCompatible`, `RespectsPolarity` (G1.comp), and R12's
constellations and locations (G1.comp). R8 and R12 keep G1.comp until the ledger's ids
`G1.closure` and `G1.obstr` are added, in a follow-up (the review of #508, item 6 and decision 2).
Supplied here: nothing. Generated here: nothing.

**Imports.** `CaseTyped.Sliced.Execution`, and `CaseTyped.Targets`, the base's statements, for
`rootSite`, `leafSite`, `CompositeRelocations`, `CompositeExecution`, `arrowTyping` and
`EnumeratesValues`, and its fixtures' `stars`, `plusRay`, `minusRay`, `varY`, `two`, `locIO`,
`idArrow`, `pointDiscardTest`, `locBR00`, `a2Star` and `a2Test`.
-/

namespace TranscendentalSyntax.MLL.CaseTyped.Sliced

open SourceStellar

/-! ## Helpers for the statements -/

section Helpers

variable {S : SortSignature}

/-- **The location of a list of case-typed sites** (support; ledger S1.sl): each site with its sort,
the first listed first. The targets give every cut union its sites this way, so that `Ex_sl` infers
R_c's splits there. -/
def siteLocation : List (StableSite × CaseSort S.Base) → Location S
  | [] => Location.empty
  | (ℓ, τ) :: rest => (Location.single ℓ τ).union (siteLocation rest)

/-- **The location of a composite's cut** (support; ledger S1.sl): `f : A → B` relocated to
`(0, [])` and `(2, [])`, `g : B → C` to `(3, [])` and `(1, [])` (`CompositeRelocations`). -/
def cutLocation (A B C : CaseSort S.Base) : Location S :=
  siteLocation [(rootSite 0, A), (rootSite 2, B), (rootSite 3, B), (rootSite 1, C)]

/-- **`E` is a composite `g ∘ f` by `Ex_sl`** (support; ledger S1.sl; GC report l. 177; the base's
`CompositeExecution`, with `Ex_sl`): for some relocations of the composite (`CompositeRelocations`),
`E` is an `Ex_sl` of the sliced wired cut of `f`, relocated by `ρ₀`, against `g`, relocated by `ρ₁`,
cut at `(2, [])` against `(3, [])`, at the cut's location. -/
def SlicedCompositeExecution (A B C : CaseSort S.Base) (f g E : SlicedConstellation) : Prop :=
  ∃ ρ₀ ρ₁ : SiteRelocation, CompositeRelocations ρ₀ ρ₁ ∧
    SlicedWiredCutExecution (cutLocation A B C) (.negAtom 0) (2, []) (3, []) (f.relocate ρ₀)
      (g.relocate ρ₁) E

variable (S) in
/-- **`v ∈ U(a)`, the values of a point** at `ℓ` (support; ledger G1.rel; GC report l. 8: "For a
point a, U(a) = ⋃ inst"): a closed instance, under the context that types its star at `L`, of the
payload of some `−ℓ` ray of `a`. For a labelled bundle of points it is the union of their instance
sets. It is no definition of membership: that a type's members, up to `≃`, are their values is a
target (`slicedPointsEquiv`, `slicedTypeMembers`), to be justified by the tests (the review of
#508, item 5). -/
def PointValues (L : Location S) (ℓ : StableSite) (a : SlicedConstellation)
    (v : Term signature) : Prop :=
  ∃ k s Γ, a.stars k = some s ∧ (∀ j, RayTyped S L Γ (s.2 j)) ∧
    ∃ p t, s.2 p = LocalisedStellar.siteRay false ℓ t ∧ InstanceSet S Γ t v

/-- **`s` is the producer `[−ℓ(t)]`, up to pads** (support; ledger G1.rel; VGC report l. 206,
"single point stars and labelled bundles of one-ray producers"): one `−` ray at `ℓ` with the payload
`t`, and every other ray plain. -/
def ProducerStar (ℓ : StableSite) (s : RawStar signature) (t : Term signature) : Prop :=
  ∃ p, s.2 p = LocalisedStellar.siteRay false ℓ t ∧ ∀ j, j ≠ p → PlainTerm (s.2 j)

/-- **`a` is a point of `𝒰_c^nd` at `ℓ`, in shape** (support; ledger G1.rel; VGC report l. 206: "The
members of τ are single point stars and labelled bundles of one-ray producers"; GC report l. 193, "a
typed point a (a star or a labelled bundle)"): a star, every star a producer at `ℓ` up to pads, and
one skeleton vertex: one unlabelled star, or all of one label. -/
def IsSlicedPoint (ℓ : StableSite) (a : SlicedConstellation) : Prop :=
  (∃ k, (a.stars k).isSome) ∧
    (∀ k : a.stars.Occurrence, ∃ t, ProducerStar ℓ (a.stars.starAt k) t) ∧
    (((∀ k k' : a.stars.Occurrence, k = k') ∧ ∀ k : a.stars.Occurrence, a.label k.val = none) ∨
      ∃ lab, ∀ k : a.stars.Occurrence, a.label k.val = some lab)

/-- **`s` is the consumer `[+ℓ(g)]`, up to pads** (support; ledger G1.rel): one `+` ray at `ℓ` with
the guard `g`, and every other ray plain. -/
def ConsumerStar (ℓ : StableSite) (s : RawStar signature) (g : Term signature) : Prop :=
  ∃ p, s.2 p = LocalisedStellar.siteRay true ℓ g ∧ ∀ j, j ≠ p → PlainTerm (s.2 j)

variable (S) in
/-- **`T` is a cover of `τ` at `ℓ`** (support; ledger G1.rel; GC report l. 216, "the co-points are
exactly ∅ and the covers, with no blank stars"; VGC report l. 194, a test against a point "is one +ℓ
vertex X (one port, no −ℓ rays)"): a star, every star a consumer at `ℓ` up to pads, one skeleton
vertex (one consumer, R_c's split, or one labelled bundle, whose guards may overlap), and every
closed value of `τ` an instance of a guard. -/
structure SlicedCover (τ : CaseSort S.Base) (ℓ : StableSite) (T : SlicedConstellation) : Prop where
  /-- A star. -/
  nonempty : ∃ k, (T.stars k).isSome
  /-- Every star a consumer at `ℓ`, up to pads. -/
  consumers : ∀ k : T.stars.Occurrence, ∃ g, ConsumerStar ℓ (T.stars.starAt k) g
  /-- One skeleton vertex. -/
  oneVertex : ((∀ k : T.stars.Occurrence, T.label k.val = none) ∧
      SplitsWellShaped (Location.single ℓ τ) T.stars) ∨
    ∃ lab, ∀ k : T.stars.Occurrence, T.label k.val = some lab
  /-- The guards cover `V_τ`. -/
  covers : ∀ v, IsValue S τ v → ∃ k s Γ g, T.stars k = some s ∧
    (∀ j, RayTyped S (Location.single ℓ τ) Γ (s.2 j)) ∧ ConsumerStar ℓ s g ∧ InstanceSet S Γ g v

variable (S) in
/-- **Star `k` of `Φ` admits the closed input `x` at `i`** (support; ledger G1.rel; HD4b's
`K_M(x)`, #58 comment 7327782545, as the base's `AdmitsInput` reads it): the star holds a `+` ray at
`i` whose payload, under a sort context typing the whole star, has `x` as a closed sorted instance;
its label is not read. A duplicate, in content, of `AdmitsInput` (`CaseTyped.AnchoredProbes`), on a
sliced constellation: that module is a proof module, which this one does not import. The stars
that admit an input are its multiplicity there, which `≃` and the relation forget (the review of
#508, item 5). -/
def SlicedAdmitsInput (L : Location S) (i : StableSite) (Φ : SlicedConstellation)
    (x : Term signature) (k : Nat) : Prop :=
  ∃ s Γ p π, Φ.stars k = some s ∧ (∀ j, RayTyped S L Γ (s.2 j)) ∧
    s.2 p = LocalisedStellar.siteRay true i π ∧ InstanceSet S Γ π x

end Helpers

/-- **`R` is a total relation from `V_A` to `V_B`, given by its graph** (support; ledger G1.comp;
GC report l. 242, "Rel_tot^{fin,≠∅} … Kl(P⁺) on nonempty finite sets"): it relates closed values of
`A` to closed values of `B`, and every value of `A` to some value of `B`. These are the arrows of
`Kl(P⁺)`, the comparison's oracle: they compose as relations, and the identity of `V_A` is the
diagonal. -/
def TotalRelation (A B : CaseSort genSignature.Base) (R : Term signature → Term signature → Prop) :
    Prop :=
  (∀ x y, R x y → IsValue genSignature A x ∧ IsValue genSignature B y) ∧
    ∀ x, IsValue genSignature A x → ∃ y, R x y

/-! ## 1. Conservativity on the overlap with the base (GC's R10) -/

/-- **Unlabelled unions keep their verdicts** (target; ledger G1.eqc, the synthesis's "≃_c as graph
equality", whose verdicts this keeps; GC's R10, report l. 230: "Unlabelled unions keep their
verdicts, by definition"; C3 (d), l. 32; VGC report l. 231, "unchanged by definition"; DT/GC record
7236434619 §2, l. 82): at every location of every sort signature, for unlabelled `M` and `T`, H3_c
over the bundles is the base's H3_c, the shadow classes are counted alike, and so the pole of
`𝒰_c^nd` is `P_sh`. The pair verdicts are compared on the common fragment, the unlabelled
constellations; the larger test class is compared separately (`slicedConservativeEquivC`). "By
definition" in the sources; in Lean the two definitions differ, a bundle `(side, inferred d)` in
place of the base's split `.alt side d`. -/
def slicedConservativeVerdicts : Prop :=
  ∀ (S : SortSignature) (L : Location S) (M T : RawConstellation signature),
    (SlicedH3c L (.unlabelled M) (.unlabelled T) ↔ H3c L M T) ∧
    (∀ n, SlicedPairClassCount L (.unlabelled M) (.unlabelled T) n ↔ ShadowClassCount L M T n) ∧
    (SlicedPSh L (.unlabelled M) (.unlabelled T) ↔ PSh L M T)

/-- **`≃` restricted to R_c-shaped arrows is `≃_c`** (target; ledger G1.eqc; GC's R10, report
l. 232: "≃ restricted to R_c-shaped arrows equals ≃_c (R4 in both regimes)"; VGC report
ll. 236–237): two non-empty R_c-shaped candidates between generated types, unlabelled, pass the same
tests of `𝒰_c^nd` exactly when they pass the same tests of R_c⁺. Both are equality of the relations
`R_f`, by `slicedEquivIffRel` here and `equivCIffRel` in the base. -/
def slicedConservativeEquivC : Prop :=
  ∀ (κ : Nat → Option (CaseSort genSignature.Base)) (a b : Nat) (A B : CaseSort genSignature.Base),
    κ a = some A → κ b = some B → ∀ f g, RcShaped κ (arrowPlacement a b) f →
      RcShaped κ (arrowPlacement a b) g → (∃ k, (f k).isSome) → (∃ k, (g k).isSome) →
      (SlicedEquiv (arrowLocation κ a b) (.unlabelled f) (.unlabelled g) ↔
        EquivC (arrowLocation κ a b) f g)

/-- **Membership of R_c-shaped candidates is still "member iff exhaustive"** (target; ledger G1.rel,
the synthesis's "members as total relations with realisable fibres"; GC's R10, report l. 233; VGC
report §1.6): an R_c-shaped arrow between generated types, unlabelled, is a member of `⊢ A^⊥, B` in
`𝒰_c^nd`, against the larger test class, exactly when it is exhaustive. With the base's IC6 on
R_c-shaped arrows (`arrowSequent_iff_exhaustiveAt`, proved), its members are the same in both
regimes; with `slicedConservativeEquivC`, so are their classes, and `M_c^gen` and
`M_c^gen ≃ FinSet_{≠∅}` are unchanged (GC report l. 232). -/
def slicedConservativeMembers : Prop :=
  ∀ (κ : Nat → Option (CaseSort genSignature.Base)) (a b : Nat) (A B : CaseSort genSignature.Base),
    κ a = some A → κ b = some B → ∀ f, RcShaped κ (arrowPlacement a b) f →
      (slicedArrowSequent κ a b (.unlabelled f) ↔
        ExhaustiveAt genSignature (arrowLocation κ a b) (rootSite 0) A f)

/-- **`Ex_sl = Ex` on determinate arrows, up to relabelling** (target; ledger G1.comp, the
synthesis's "composition into Rel_tot^{fin,≠∅}", whose restriction to `M_c^gen` this is; GC's R10,
report l. 231: "For f determinate and g admissible, Ex_sl's single bundle is R_c's inferred split of
Ex (T3(b))"; VGC report l. 234 and repair 4, l. 324: "up to relabelling"): for case-defined
`f : A → B` and `g : B → C`, every composite by `Ex_sl` of the unlabelled arrows is, its labels
forgotten, a composite by the base's execution (`CompositeExecution`), and is `~ps` up to
relabelling to its unlabelled stars: its one labelled bundle is R_c's inferred split, or its one
star. One direction of `Ex_sl = Ex`; the converse, every execution lifted, is
`slicedExecutionLifting` (the review of #508, item 3). -/
def slicedConservativeExecution : Prop :=
  ∀ (κ : Nat → Option (CaseSort genSignature.Base)) (a b c : Nat)
    (A B C : CaseSort genSignature.Base), κ a = some A → κ b = some B → κ c = some C →
    ∀ f g, CaseArrow κ a b f → CaseArrow κ b c g →
      ∀ E, SlicedCompositeExecution A B C (.unlabelled f) (.unlabelled g) E →
        CompositeExecution 0 f g E.stars ∧
          PresentationUpToRelabelling (arrowLocation κ a c) E (.unlabelled E.stars)

/-- **`Ex = Ex_sl` on determinate arrows: every execution lifts** (target; ledger G1.comp; the
review of #508, item 3: "Add the converse lifting of EVERY ordinary execution on this determinate
domain to a sliced execution, preserving its actual stars and inferred partition; existence alone
does not establish presentation-level equality of execution relations"; GC's R10, report l. 231;
VGC report l. 234 and repair 4, l. 324): on `slicedConservativeExecution`'s domain, case-defined
`f : A → B` and `g : B → C`, every composite `E₀` by the base's execution (`CompositeExecution`) is
the stars of a composite `E` by `Ex_sl` of the unlabelled arrows, whose label classes are exactly
`E₀`'s inferred splits at `⊢ A^⊥, C`: two stars share a skeleton vertex in `E` exactly when they do
in `E₀` unlabelled. With `slicedConservativeExecution`, the two executions are one relation on this
domain, up to relabelling. -/
def slicedExecutionLifting : Prop :=
  ∀ (κ : Nat → Option (CaseSort genSignature.Base)) (a b c : Nat)
    (A B C : CaseSort genSignature.Base), κ a = some A → κ b = some B → κ c = some C →
    ∀ f g, CaseArrow κ a b f → CaseArrow κ b c g →
      ∀ E₀, CompositeExecution 0 f g E₀ →
        ∃ E, SlicedCompositeExecution A B C (.unlabelled f) (.unlabelled g) E ∧ E.stars = E₀ ∧
          ∀ k k', SameVertex (arrowLocation κ a c) E k k' ↔
            SameVertex (arrowLocation κ a c) (.unlabelled E₀) k k'

/-- **Verdicts are invariant under `~ps` up to relabelling, where every site is case-typed**
(target; ledger G1.eqc; the review of #508, item 3: "Expose invariance under
PresentationUpToRelabelling on the appropriate shaped domain; do not assume it globally"; VGC's
repair 4, l. 324; GC report l. 7, "equal sliced presentations up to renaming and order"): at a
location whose sites are all case-typed, two shaped constellations that are `~ps` up to relabelling
pass the same tests of `𝒰_c^nd`. Relabelling turns an inferred split into a labelled bundle with the
same stars, and a free star into a labelled singleton, whose rays share a key per `(site, sign)`.
At an R00 site that changes H3_c's clause (ii) (`Fixtures.fixtureRelabellingAtR00Site`, VH's A2);
at a case-typed site, two rays of one star at one `(site, sign)` have no partner without breaking
clause (iii), `D_c` linking them alike [hand]. So the domain is the case-typed locations. -/
def slicedRelabellingInvariance : Prop :=
  ∀ (S : SortSignature) (L : Location S), (∀ ℓ, L.sites ℓ → L.IsCaseTyped ℓ) →
    ∀ Φ Ψ, SlicedShape L Φ → SlicedShape L Ψ → PresentationUpToRelabelling L Φ Ψ →
      SlicedEquiv L Φ Ψ

/-- **`D = D_c` on the cuts that the targets execute** (target; ledger G0.DDc; the review of #508,
item 2: "SlicedSkeletonForest and the D versus Dc link choice need explicit typed cut
link-agreement lemma on the intended domain (not global dEqualsDc)", and decision 3: "keep link
relation parameter and prove restricted cut agreement"; H report l. 189 and VH report §1.2 (a),
"the wiring's payloads are variables"; the base's `dEqualsDc`, for R_c-admissible factors):
- *composites*: for single-leaf candidates `f : A → B` and `g : B → C`, relocated as a composite,
  any two rays of the sliced cut union `f ⊎ K ⊎ g` are linked by ES2022's `D` exactly when they are
  linked by `D_c` at the cut's location;
- *point application*: for a member `pt` of `⟦A⟧` at `(2, [])` and a single-leaf candidate
  `f : A → B`, the same for the cut union `pt ⊎ K ⊎ f`, at `{(2, []) : A, i : A, o : B}`.
`Ex_sl` runs under `D` there (`SlicedWiredCutExecution`), and the pole under `D_c`; so on these cuts
the skeleton over bundles, and its forests, are the same under both. Candidates with overlapping
guards are not R_c-admissible, so `dEqualsDc` does not apply to them. Not stated for the copy laws'
and the tensor's cuts. Every link of these unions is to a wire ray, whose payload is a variable,
when no two rays of the factors are opposite at one site [hand]: candidates have `+` rays at their
input and `−` rays at their output only, and the point arm reads the members of `⟦A⟧` as
`slicedTypeMembers` describes them, producers with `−` rays only. -/
def slicedCutLinkAgreement : Prop :=
  (∀ (κ : Nat → Option (CaseSort genSignature.Base)) (a b c : Nat)
    (A B C : CaseSort genSignature.Base), κ a = some A → κ b = some B → κ c = some C →
    ∀ f g, SlicedCandidate (arrowLocation κ a b) (rootSite 0) (rootSite 1) f →
      SlicedCandidate (arrowLocation κ b c) (rootSite 0) (rootSite 1) g →
      ∀ ρ₀ ρ₁ : SiteRelocation, CompositeRelocations ρ₀ ρ₁ →
      ∀ k p j q x y,
        (slicedCutUnion (.negAtom 0) (2, []) (3, []) (f.relocate ρ₀) (g.relocate ρ₁)).stars.rayRef
          k p = some x →
        (slicedCutUnion (.negAtom 0) (2, []) (3, []) (f.relocate ρ₀) (g.relocate ρ₁)).stars.rayRef
          j q = some y →
        (DualD x y ↔ DualC (cutLocation A B C) x y)) ∧
  ∀ (κ : Nat → Option (CaseSort genSignature.Base)) (a b : Nat) (A B : CaseSort genSignature.Base),
    κ a = some A → κ b = some B → ∀ pt f, slicedCaseType A (rootSite 2) pt →
      SlicedCandidate (arrowLocation κ a b) (rootSite 0) (rootSite 1) f →
      ∀ k p j q x y, (slicedCutUnion (.negAtom a) (2, []) (0, []) pt f).stars.rayRef k p = some x →
        (slicedCutUnion (.negAtom a) (2, []) (0, []) pt f).stars.rayRef j q = some y →
        (DualD x y ↔ DualC (siteLocation [(rootSite 2, A), (rootSite 0, A), (rootSite 1, B)]) x y)

/-! ## 2. R7, composition (GC's Theorem A), with R4 -/

/-- **R4, the classification: `≃` is equality of the relations on single-leaf candidates** (target;
ledger G1.eqc, the synthesis's "≃_c as graph equality"; GC's R4, report ll. 111–116: "Single-leaf
candidates … satisfy f ≃ g iff R_f = R_g. (⇐) by R3. (⇒) the closed probe [−p(c)] ⊎ [+q(d)]";
VGC report l. 40 and l. 244): two single-leaf candidates between generated types, free stars,
inferred splits or labelled bundles, are `≃` exactly when their closed-point relations are equal.
R7's congruence and R11's faithfulness rest on it; so does `slicedConservativeEquivC`. -/
def slicedEquivIffRel : Prop :=
  ∀ (κ : Nat → Option (CaseSort genSignature.Base)) (a b : Nat) (A B : CaseSort genSignature.Base),
    κ a = some A → κ b = some B → ∀ f g,
      SlicedCandidate (arrowLocation κ a b) (rootSite 0) (rootSite 1) f →
      SlicedCandidate (arrowLocation κ a b) (rootSite 0) (rootSite 1) g →
      (SlicedEquiv (arrowLocation κ a b) f g ↔
        ∀ x y, ArrowRel genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) f.stars x y ↔
          ArrowRel genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) g.stars x y)

/-- **R7, non-vacuity: the composites of single-leaf candidates exist by `Ex_sl`, and lie in the
universe** (target; ledger G1.comp; the review of #474's rule that a law over executions be paired
with their existence; GC report l. 176, "f⊎K⊎g has the path f–K–g as skeleton", a tree, so `Ex_sl`
is defined on it): with principal unifiers, for single-leaf candidates `f : A → B` and
`g : B → C` between generated types, relocations of the composite exist, for every choice of them
the sliced wired cut has an `Ex_sl`, and every composite is in the members' universe at
`⊢ A^⊥, C`. So the composition targets, which quantify over every composite, cannot hold by
vacuity. -/
def slicedCompositionExecutions : Prop :=
  HMGU → ∀ (κ : Nat → Option (CaseSort genSignature.Base)) (a b c : Nat)
    (A B C : CaseSort genSignature.Base), κ a = some A → κ b = some B → κ c = some C →
    ∀ f g, SlicedCandidate (arrowLocation κ a b) (rootSite 0) (rootSite 1) f →
      SlicedCandidate (arrowLocation κ b c) (rootSite 0) (rootSite 1) g →
      (∃ ρ₀ ρ₁ : SiteRelocation, CompositeRelocations ρ₀ ρ₁) ∧
      (∀ ρ₀ ρ₁ : SiteRelocation, CompositeRelocations ρ₀ ρ₁ → ∃ E,
        SlicedWiredCutExecution (cutLocation A B C) (.negAtom 0) (2, []) (3, []) (f.relocate ρ₀)
          (g.relocate ρ₁) E) ∧
      ∀ E, SlicedCompositeExecution A B C f g E → SlicedMemberUniverse (arrowLocation κ a c) E

/-- **R7, the composite: one bundle, with relation `R_g ∘ R_f`** (target; ledger G1.comp, the
synthesis's "composition into Rel_tot^{fin,≠∅}"; GC's Theorem A, report ll. 175–178: "Ex_sl is one
bundle {[+p(π_kψ), −q(u_jψ)] : the chain (k, j) is correct}; R_{g∘f} = R_g∘R_f (mgu argument, with f
and g renamed apart)"; VGC report ll. 134–143, "[verified: you]"; VGC record 7237143897 §1): for
single-leaf candidates `f : A → B` and `g : B → C` between generated types, every composite by
`Ex_sl` has arrow stars `[+i(π), −o(t)]` at `⊢ A^⊥, C`, all of one label, and relates `x` to `z`
exactly when `R_f` relates `x` to some `y` that `R_g` relates to `z`. Its guards may overlap: it
need not be R_c-shaped (GC's K1, `Fixtures.fixtureK1`). It is empty when `R_g ∘ R_f` is. -/
def slicedCompositionRelation : Prop :=
  ∀ (κ : Nat → Option (CaseSort genSignature.Base)) (a b c : Nat)
    (A B C : CaseSort genSignature.Base), κ a = some A → κ b = some B → κ c = some C →
    ∀ f g, SlicedCandidate (arrowLocation κ a b) (rootSite 0) (rootSite 1) f →
      SlicedCandidate (arrowLocation κ b c) (rootSite 0) (rootSite 1) g →
      ∀ E, SlicedCompositeExecution A B C f g E →
        (∀ o : E.stars.Occurrence,
          ∃ π t, IsArrowStar (rootSite 0) (rootSite 1) (E.stars.starAt o) π t) ∧
        (∃ lab, ∀ o : E.stars.Occurrence, E.label o.val = some lab) ∧
        ∀ x z, ArrowRel genSignature (arrowLocation κ a c) (rootSite 0) (rootSite 1) E.stars x z ↔
          ∃ y, ArrowRel genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) f.stars x y ∧
            ArrowRel genSignature (arrowLocation κ b c) (rootSite 0) (rootSite 1) g.stars y z

/-- **R7, members compose to members** (target; ledger G1.comp; GC report l. 180; VGC report l. 151,
"Total relations; 480/480 tests"; VGC record 7237143897 §1, "Members compose to members"): for
members `f : A → B` and `g : B → C` of the arrows' sequents in `𝒰_c^nd`, between generated types,
every composite by `Ex_sl` is a member of `⊢ A^⊥, C` in `𝒰_c^nd`. -/
def slicedCompositionMembers : Prop :=
  ∀ (κ : Nat → Option (CaseSort genSignature.Base)) (a b c : Nat)
    (A B C : CaseSort genSignature.Base), κ a = some A → κ b = some B → κ c = some C →
    ∀ f g, slicedArrowSequent κ a b f → slicedArrowSequent κ b c g →
      ∀ E, SlicedCompositeExecution A B C f g E → slicedArrowSequent κ a c E

/-- **R7, `≃` is a congruence** (target; ledger G1.comp; GC report l. 181, "≃ is a congruence (R4)";
VGC report l. 149): for single-leaf candidates with `f ≃ f'` and `g ≃ g'`, every composite of `f`
and `g` is `≃` to every composite of `f'` and `g'`, at `⊢ A^⊥, C`. With `f = f'` and `g = g'`, any
two composites are `≃`. -/
def slicedCompositionCongr : Prop :=
  ∀ (κ : Nat → Option (CaseSort genSignature.Base)) (a b c : Nat)
    (A B C : CaseSort genSignature.Base), κ a = some A → κ b = some B → κ c = some C →
    ∀ f f' g g', SlicedCandidate (arrowLocation κ a b) (rootSite 0) (rootSite 1) f →
      SlicedCandidate (arrowLocation κ a b) (rootSite 0) (rootSite 1) f' →
      SlicedCandidate (arrowLocation κ b c) (rootSite 0) (rootSite 1) g →
      SlicedCandidate (arrowLocation κ b c) (rootSite 0) (rootSite 1) g' →
      SlicedEquiv (arrowLocation κ a b) f f' → SlicedEquiv (arrowLocation κ b c) g g' →
      ∀ E E', SlicedCompositeExecution A B C f g E → SlicedCompositeExecution A B C f' g' E' →
        SlicedEquiv (arrowLocation κ a c) E E'

/-- **R7, units up to relabelling** (target; ledger G1.comp; GC report l. 179, "unital up to ~ps";
VGC report l. 147 and repair 4, l. 324: "If f is an inferred split, f∘id returns it labelled … So
units hold on the nose only under GC's ~ps, and strictly only up to relabelling"): the identity
`ι = [+i(x), −o(x)]`, unlabelled and written out, and for a single-leaf candidate `f : A → B` every
composite `f ∘ ι` and every composite `ι ∘ f` is `~ps` to `f` up to relabelling. Strict `~ps` fails
(`Fixtures.fixtureUnitRelabelled`). -/
def slicedCompositionUnits : Prop :=
  ∀ (κ : Nat → Option (CaseSort genSignature.Base)) (a b : Nat)
    (A B : CaseSort genSignature.Base), κ a = some A → κ b = some B →
    ∀ ι : RawConstellation signature,
      ι = RawConstellation.ofList [listStar [LocalisedStellar.siteRay true (rootSite 0) X,
        LocalisedStellar.siteRay false (rootSite 1) X]] →
      ∀ f, SlicedCandidate (arrowLocation κ a b) (rootSite 0) (rootSite 1) f →
        (∀ E, SlicedCompositeExecution A A B (.unlabelled ι) f E →
          PresentationUpToRelabelling (arrowLocation κ a b) E f) ∧
        ∀ E, SlicedCompositeExecution A B B f (.unlabelled ι) E →
          PresentationUpToRelabelling (arrowLocation κ a b) E f

/-- **R7, associativity up to relabelling, where no intermediate composite is empty** (target,
repaired; ledger G1.comp; GC report l. 179, "composition is associative … up to ~ps (alternatives
correspond to correct triples)"; VGC report l. 145, "Both sides are indexed by the correct triples",
strict on 60/60): for single-leaf candidates `f : A → B`, `g : B → C` and `h : C → D` such that
`R_g ∘ R_f` and `R_h ∘ R_g` are nonempty, every `h ∘ (g ∘ f)` is `~ps` up to relabelling to every
`(h ∘ g) ∘ f`, at `⊢ A^⊥, D`.

*Repaired.* GC states associativity for all single-leaf candidates (l. 179). Its own obstruction (Q)
breaks it when an intermediate composite is empty: "if R_g∘R_f = ∅, then (h∘g)∘f = ∅, while h∘(g∘f)
= h∘∅ ≄ ∅" (VGC report l. 264, verified by hand; GC report ll. 42–43, 270–273). The cut against an
empty constellation leaves the wire's cut ray, frozen, so `h ∘ ∅` has a star; symmetrically, when
`R_h ∘ R_g` is empty, `(h ∘ g) ∘ f = ∅ ∘ f` has a star and `h ∘ (g ∘ f)` none.
`Fixtures.fixtureAssociativityNeedsNonemptyIntermediates` holds both counterexamples, at
`1 → 2 → 1 → 1` and at `1 → 1 → 2 → 1`. Members, whose relations are total at inhabited types, meet
the hypothesis; totality is sufficient, not necessary.

*Kept after the review of #508* (decision 1: "keep repaired R7 and separate R13"): the associative
category of members stays apart from partial candidates, and GC's dead constellation (R13), which
would restore associativity for partial candidates, is not supplied here; nor is #504's cut
discharge, an alternative to compare only once it is shown compatible with labels and closure. -/
def slicedCompositionAssoc : Prop :=
  ∀ (κ : Nat → Option (CaseSort genSignature.Base)) (a b c d : Nat)
    (A B C D : CaseSort genSignature.Base), κ a = some A → κ b = some B → κ c = some C →
    κ d = some D → ∀ f g h, SlicedCandidate (arrowLocation κ a b) (rootSite 0) (rootSite 1) f →
      SlicedCandidate (arrowLocation κ b c) (rootSite 0) (rootSite 1) g →
      SlicedCandidate (arrowLocation κ c d) (rootSite 0) (rootSite 1) h →
      (∃ x y z, ArrowRel genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) f.stars x y ∧
        ArrowRel genSignature (arrowLocation κ b c) (rootSite 0) (rootSite 1) g.stars y z) →
      (∃ y z w, ArrowRel genSignature (arrowLocation κ b c) (rootSite 0) (rootSite 1) g.stars y z ∧
        ArrowRel genSignature (arrowLocation κ c d) (rootSite 0) (rootSite 1) h.stars z w) →
      ∀ E₁ E₂ E₃ E₄, SlicedCompositeExecution A B C f g E₁ →
        SlicedCompositeExecution A C D E₁ h E₂ → SlicedCompositeExecution B C D g h E₃ →
        SlicedCompositeExecution A B D f E₃ E₄ →
        PresentationUpToRelabelling (arrowLocation κ a d) E₂ E₄

/-! ## 3. R9, points (GC's Theorem C) -/

/-- **R9, the members of a type in `𝒰_c^nd`** (target; ledger G1.rel; VGC report l. 206: "The
members of τ are single point stars and labelled bundles of one-ray producers"; GC report l. 225,
"Members: 8 of 8 single points and 84 of 84 bundles; none of the 57 other candidates (two unlabelled
points, two-ray stars, point plus blank star)"; GC report l. 170, "the IC5 form becomes 'one typed
point or a labelled bundle of typed points'"): at a generated type `τ` at its own site `ℓ`, the
members of `⟦τ⟧` in `𝒰_c^nd` are exactly the typed constellations that are one point star, or a
labelled bundle of points, up to pads. -/
def slicedTypeMembers : Prop :=
  ∀ (τ : CaseSort genSignature.Base) (ℓ : StableSite) (a : SlicedConstellation),
    slicedCaseType τ ℓ a ↔ UniverseOne (Location.single ℓ τ) a.stars ∧ IsSlicedPoint ℓ a

/-- **R9, points up to `≃` are their values** (target; ledger G1.eqc, the synthesis's "≃_c as graph
equality", at points; GC's Theorem C, report l. 213: "At {ℓ}, a ≃ b iff U(a) = U(b)"; VGC report
ll. 193–197, "[verified: you]"): two members of `⟦τ⟧` in `𝒰_c^nd` are `≃` at `{ℓ : τ}` exactly when
they have the same values. So `pair(v, v) ≄ pair(v, w)` when `v`'s sort has two values
(`Fixtures.fixturePairVV`). -/
def slicedPointsEquiv : Prop :=
  ∀ (τ : CaseSort genSignature.Base) (ℓ : StableSite) (a b : SlicedConstellation),
    slicedCaseType τ ℓ a → slicedCaseType τ ℓ b →
      (SlicedEquiv (Location.single ℓ τ) a b ↔
        ∀ v, PointValues genSignature (Location.single ℓ τ) ℓ a v ↔
          PointValues genSignature (Location.single ℓ τ) ℓ b v)

/-- **R9, points up to `≃` are the nonempty sets of values, `P⁺(V_τ)`** (target; ledger G1.rel;
GC report l. 216, "Points up to ≃ are exactly P⁺(CP(τ))"; VGC report l. 206: "Labelled bundles of
closed points realise every nonempty subset, so points up to ≃ are P⁺(V_τ)"): every member of
`⟦τ⟧` in `𝒰_c^nd` has a value, and every nonempty set of closed values of `τ`, presented by a
nonempty list, is the set of values of a member. With `slicedPointsEquiv`, the classes correspond
one to one to the nonempty sets, where R_c⁺'s points give only instance sets
(`Fixtures.fixtureAntiDiagonal`, in the base). -/
def slicedPointsRealised : Prop :=
  ∀ (τ : CaseSort genSignature.Base) (ℓ : StableSite),
    (∀ a, slicedCaseType τ ℓ a → ∃ v, PointValues genSignature (Location.single ℓ τ) ℓ a v) ∧
    ∀ vs : List (Term signature), vs ≠ [] → (∀ v ∈ vs, IsValue genSignature τ v) →
      ∃ a, slicedCaseType τ ℓ a ∧
        ∀ v, PointValues genSignature (Location.single ℓ τ) ℓ a v ↔ v ∈ vs

/-- **R9, the co-points: `∅` and the covers** (target; ledger G1.rel; GC report l. 216: "In
𝒰_c^nd the co-points are exactly ∅ and the covers, with no blank stars"; VGC report l. 205,
"[verified: you, by hand]"): at a generated type `τ` at `ℓ`, the tests that every member of `⟦τ⟧`
passes are exactly the tests of `𝒰_c^nd` that have no star, or are covers: one consumer vertex,
whose guards cover `V_τ` and may overlap when labelled. -/
def slicedCoPointsCovers : Prop :=
  ∀ (τ : CaseSort genSignature.Base) (ℓ : StableSite) (T : SlicedConstellation),
    slicedCoPoints τ ℓ T ↔ SlicedTestUniverse (Location.single ℓ τ) T ∧
      ((∀ k, T.stars k = none) ∨ SlicedCover genSignature τ ℓ T)

/-- **R9, the biorthogonal formula** (target; ledger G1.rel; GC report l. 217: "X^⊥⊥ = {b : inst(x)
⊆ U(b) ⊆ ⋃ inst(X) for some x}"; VGC report l. 210, "Biorthogonal formula: 360/360"): for every set
`X` of members of `⟦τ⟧` in `𝒰_c^nd`, a member `b` of `⟦τ⟧` is in `X^⊥⊥` exactly when its values
contain those of some `x ∈ X` and lie within the values of `X`. It is the base's
`theorem2Formula`, read with values in place of instance sets. -/
def slicedBiorthogonalFormula : Prop :=
  ∀ (τ : CaseSort genSignature.Base) (ℓ : StableSite) (Ξ : SlicedConstellation → Prop),
    (∀ x, Ξ x → slicedCaseType τ ℓ x) → ∀ b, slicedCaseType τ ℓ b →
      (slicedMembersOf (Location.single ℓ τ) (slicedTestsOf (Location.single ℓ τ) Ξ) b ↔
        (∃ x, Ξ x ∧ ∀ v, PointValues genSignature (Location.single ℓ τ) ℓ x v →
          PointValues genSignature (Location.single ℓ τ) ℓ b v) ∧
        ∀ v, PointValues genSignature (Location.single ℓ τ) ℓ b v →
          ∃ x, Ξ x ∧ PointValues genSignature (Location.single ℓ τ) ℓ x v)

/-- **R9, the image formula: `U(Ex_sl(a ⊎ K ⊎ f)) = R_f[U(a)]`** (target; ledger G1.comp; GC report
l. 215; VGC report l. 201, "[verified: you] [computed: 150/150]", and l. 202: "What holds is the
image formula, which makes point application a congruence"): for a member `a` of `⟦A⟧` in `𝒰_c^nd`
at `(2, [])` and a single-leaf candidate `f : A → B`, every `Ex_sl` of the cut of `a` against `f`'s
input has as values at `(1, [])` exactly the images under `R_f` of `a`'s values. -/
def slicedPointImage : Prop :=
  ∀ (κ : Nat → Option (CaseSort genSignature.Base)) (a b : Nat) (A B : CaseSort genSignature.Base),
    κ a = some A → κ b = some B → ∀ pt f, slicedCaseType A (rootSite 2) pt →
      SlicedCandidate (arrowLocation κ a b) (rootSite 0) (rootSite 1) f →
      ∀ E, SlicedWiredCutExecution
          (siteLocation [(rootSite 2, A), (rootSite 0, A), (rootSite 1, B)])
          (.negAtom a) (2, []) (0, []) pt f E →
        ∀ v, PointValues genSignature (Location.single (rootSite 1) B) (rootSite 1) E v ↔
          ∃ x, PointValues genSignature (Location.single (rootSite 2) A) (rootSite 2) pt x ∧
            ArrowRel genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) f.stars x v

/-- **Non-vacuity of point application: a point cut against a candidate has an `Ex_sl`, in the
universe** (target; ledger G1.comp; the review of #474's rule that a law over executions be paired
with their existence; GC report l. 197, "contract the tree a–K–f", a path, so `Ex_sl` is defined on
it): with principal unifiers, for a member `pt` of `⟦A⟧` in `𝒰_c^nd` at `(2, [])` and a single-leaf
candidate `f : A → B`, the cut of `pt` against `f`'s input has an `Ex_sl`, and every one lies in the
members' universe at `{(1, []) : B}`, nothing frozen. So `slicedPointImage` and
`slicedClosureAtPoints`, which quantify over every `Ex_sl`, cannot hold by vacuity. -/
def slicedPointApplicationExecutions : Prop :=
  HMGU → ∀ (κ : Nat → Option (CaseSort genSignature.Base)) (a b : Nat)
    (A B : CaseSort genSignature.Base), κ a = some A → κ b = some B →
    ∀ pt f, slicedCaseType A (rootSite 2) pt →
      SlicedCandidate (arrowLocation κ a b) (rootSite 0) (rootSite 1) f →
      (∃ E, SlicedWiredCutExecution
        (siteLocation [(rootSite 2, A), (rootSite 0, A), (rootSite 1, B)])
        (.negAtom a) (2, []) (0, []) pt f E) ∧
      ∀ E, SlicedWiredCutExecution
          (siteLocation [(rootSite 2, A), (rootSite 0, A), (rootSite 1, B)])
          (.negAtom a) (2, []) (0, []) pt f E →
        SlicedMemberUniverse (Location.single (rootSite 1) B) E

/-- **Point application is closed: a nonempty image is a point of `B`, an empty one no star**
(target; ledger G1.comp; the review of #508, item 5: "Add a named point-application closure
theorem: nonempty relational image yields slicedCaseType (or prove it from B1 plus the co-point
classification); empty image handled separately"; GC report l. 215 and l. 197; VGC report l. 202,
"the image formula, which makes point application a congruence"): for a member `pt` of `⟦A⟧` in
`𝒰_c^nd` at `(2, [])` and a single-leaf candidate `f : A → B`, every `Ex_sl` of the cut of `pt`
against `f`'s input is a member of `⟦B⟧` at `(1, [])` when `R_f` relates some value of `pt`, and
has no star when it relates none. -/
def slicedPointApplicationClosure : Prop :=
  ∀ (κ : Nat → Option (CaseSort genSignature.Base)) (a b : Nat) (A B : CaseSort genSignature.Base),
    κ a = some A → κ b = some B → ∀ pt f, slicedCaseType A (rootSite 2) pt →
      SlicedCandidate (arrowLocation κ a b) (rootSite 0) (rootSite 1) f →
      ∀ E, SlicedWiredCutExecution
          (siteLocation [(rootSite 2, A), (rootSite 0, A), (rootSite 1, B)])
          (.negAtom a) (2, []) (0, []) pt f E →
        ((∃ x y, PointValues genSignature (Location.single (rootSite 2) A) (rootSite 2) pt x ∧
            ArrowRel genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) f.stars x y) →
          slicedCaseType B (rootSite 1) E) ∧
        ((¬ ∃ x y, PointValues genSignature (Location.single (rootSite 2) A) (rootSite 2) pt x ∧
            ArrowRel genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) f.stars x y) →
          ∀ k, E.stars k = none)

/-! ## 4. R11, `M^sl ≃ Rel_tot^{fin,≠∅}`, with D4 (GC's Theorem E)

`M^sl` has the generated types as objects, and as arrows `A → B` the `≃`-classes of the members of
`⊢ A^⊥, B` in `𝒰_c^nd`, at the typing `arrowTyping A B` (the base's, which `M_c^gen` fixes too);
composition is by `Ex_sl`, and the identities are `[+i(x), −o(x)]`. -/

/-- **`f` is an arrow `A → B` of `M^sl`** (support; ledger G1.comp): a member of `⊢ A^⊥, B` in
`𝒰_c^nd`, at the typing `arrowTyping A B`. -/
def SlicedArrow (A B : CaseSort genSignature.Base) (f : SlicedConstellation) : Prop :=
  slicedArrowSequent (arrowTyping A B) 0 1 f

/-- **The relation `R_f` of an arrow `A → B`** (support; ledger G1.rel): its closed-point graph at
the interface `{(0, []) : A, (1, []) : B}`, the base's `ArrowRel`, labels forgotten. -/
def slicedArrowRel (A B : CaseSort genSignature.Base) (f : SlicedConstellation)
    (x y : Term signature) : Prop :=
  ArrowRel genSignature (arrowLocation (arrowTyping A B) 0 1) (rootSite 0) (rootSite 1) f.stars x y

/-- **R11's lemma: every member of `⊢ A^⊥, B` in `𝒰_c^nd` is a single-leaf candidate with a total
relation** (target; ledger G1.rel, the synthesis's "members as total relations with realisable
fibres", here with all nonempty fibres; VGC report l. 213: "Gap filled: GC defines composition only
for single-leaf candidates. I re-derived that every member of ⊢ A^⊥, B in 𝒰_c^nd is a single-leaf
candidate with total relation: DT's D1-a with 'vertex' in place of 'split'"; VGC's repair 6,
l. 326): between generated types, every member is one vertex of arrow stars, free star, inferred
split or labelled bundle, and relates every closed value of `A` to some closed value of `B`. -/
def slicedArrowMembersSingleLeaf : Prop :=
  ∀ (κ : Nat → Option (CaseSort genSignature.Base)) (a b : Nat) (A B : CaseSort genSignature.Base),
    κ a = some A → κ b = some B → ∀ f, slicedArrowSequent κ a b f →
      SlicedCandidate (arrowLocation κ a b) (rootSite 0) (rootSite 1) f ∧
        ∀ x, IsValue genSignature A x →
          ∃ y, ArrowRel genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) f.stars x y

/-- **R11's lemma, its converse: every single-leaf candidate with a total relation is a member**
(target; ledger G1.rel, the synthesis's "members as total relations with realisable fibres"; the
review of #508, item 4: "Add SlicedCandidate + total relation ⇒ SlicedArrow as an explicit converse
to slicedArrowMembersSingleLeaf (the full classification, not only necessary conditions and
existential ground realization)"; GC report l. 242, "Full: the ground labelled bundle realises any
total relation"; VGC report l. 213): between generated types, a single-leaf candidate whose
relation relates every closed value of `A` to some closed value of `B` is a member of `⊢ A^⊥, B` in
`𝒰_c^nd`. With `slicedArrowMembersSingleLeaf`, the members are exactly these candidates. -/
def slicedTotalCandidatesAreMembers : Prop :=
  ∀ (κ : Nat → Option (CaseSort genSignature.Base)) (a b : Nat) (A B : CaseSort genSignature.Base),
    κ a = some A → κ b = some B → ∀ f,
      SlicedCandidate (arrowLocation κ a b) (rootSite 0) (rootSite 1) f →
      (∀ x, IsValue genSignature A x →
        ∃ y, ArrowRel genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) f.stars x y) →
      slicedArrowSequent κ a b f

/-- **R11, `M^sl ≃ Rel_tot^{fin,≠∅}`: the category of members under `Ex_sl`, and its comparison with
the finite nonempty sets and total relations** (target; ledger G1.comp, the synthesis's "composition
into Rel_tot^{fin,≠∅}"; GC's Theorem E, report l. 242: "[f] ↦ R_f is an equivalence M^sl ≃
Rel_tot^{fin,≠∅}, which is Kl(P⁺) on nonempty finite sets. Faithful by R4, functorial by R7. Full:
the ground labelled bundle realises any total relation. Essentially surjective: every size n ≥ 1 is
|CP(1+…+1)|"; VGC report ll. 212–215, "[verified: you]"; VGC record 7237143897 §1; DT/GC record
7236434619 §2, l. 83), between generated types, single leaves. Its clauses mirror the base's
`arrowCategoryEquivFinSet`:
1. *composites exist*, with principal unifiers (`HMGU`, which enters this clause only);
2. *every composite of members is a member*;
3. *`≃` is a congruence* for composition;
4. *the identity* is a member, and a unit on both sides, up to `≃`;
5. *composition is associative*, up to `≃`;
6. *objects*: each `V_A` is a finite nonempty set;
7. *arrows*: each `R_f` is a total relation `V_A → V_B`, an arrow of `Kl(P⁺)`;
8. *well defined and faithful*: two members are `≃` exactly when their relations are equal;
9. *identities*: the identity's relation is the diagonal;
10. *composition*: every composite's relation is the relational composite, `Kl(P⁺)`'s;
11. *full*: every total relation `V_A → V_B` is a member's ("the ground labelled bundle");
12. *essentially surjective*: every size `n > 0` is generated.
`Rel_tot^{fin,≠∅}` is supplied as an oracle, through `EnumeratesValues` and `TotalRelation`, as
FinSet is in the base. Nothing unconditional, and no isomorphism of categories, is claimed. It is
the unbundled package of existence, laws and comparison, not a bundled equivalence (the review of
#508, item 4): the quotient category, the functor and the equivalence under `HMGU` are a later
step, through #498's category interface (`LocalisedStellar.CategoryData`). -/
def slicedArrowCategoryEquivRelTot : Prop :=
  (HMGU → ∀ (A B C : CaseSort genSignature.Base) (f g : SlicedConstellation), SlicedArrow A B f →
    SlicedArrow B C g → ∃ E, SlicedCompositeExecution A B C f g E) ∧
  (∀ (A B C : CaseSort genSignature.Base) (f g E : SlicedConstellation), SlicedArrow A B f →
    SlicedArrow B C g → SlicedCompositeExecution A B C f g E → SlicedArrow A C E) ∧
  (∀ (A B C : CaseSort genSignature.Base) (f f' g g' E E' : SlicedConstellation),
    SlicedArrow A B f → SlicedArrow A B f' → SlicedArrow B C g → SlicedArrow B C g' →
    SlicedEquiv (arrowLocation (arrowTyping A B) 0 1) f f' →
    SlicedEquiv (arrowLocation (arrowTyping B C) 0 1) g g' →
    SlicedCompositeExecution A B C f g E → SlicedCompositeExecution A B C f' g' E' →
      SlicedEquiv (arrowLocation (arrowTyping A C) 0 1) E E') ∧
  (∀ ι : RawConstellation signature,
    ι = RawConstellation.ofList [listStar [LocalisedStellar.siteRay true (rootSite 0) X,
      LocalisedStellar.siteRay false (rootSite 1) X]] →
    ∀ A : CaseSort genSignature.Base, SlicedArrow A A (.unlabelled ι) ∧
      ∀ (B : CaseSort genSignature.Base) (f : SlicedConstellation), SlicedArrow A B f →
        (∀ E, SlicedCompositeExecution A A B (.unlabelled ι) f E →
          SlicedEquiv (arrowLocation (arrowTyping A B) 0 1) E f) ∧
        ∀ E, SlicedCompositeExecution A B B f (.unlabelled ι) E →
          SlicedEquiv (arrowLocation (arrowTyping A B) 0 1) E f) ∧
  (∀ (A B C D : CaseSort genSignature.Base) (f g h E₁ E₂ E₃ E₄ : SlicedConstellation),
    SlicedArrow A B f → SlicedArrow B C g → SlicedArrow C D h →
    SlicedCompositeExecution A B C f g E₁ → SlicedCompositeExecution A C D E₁ h E₂ →
    SlicedCompositeExecution B C D g h E₃ → SlicedCompositeExecution A B D f E₃ E₄ →
      SlicedEquiv (arrowLocation (arrowTyping A D) 0 1) E₂ E₄) ∧
  (∀ A : CaseSort genSignature.Base,
    ∃ (n : Nat) (e : Fin n → Term signature), 0 < n ∧ EnumeratesValues A e) ∧
  (∀ (A B : CaseSort genSignature.Base) (f : SlicedConstellation), SlicedArrow A B f →
    TotalRelation A B (slicedArrowRel A B f)) ∧
  (∀ (A B : CaseSort genSignature.Base) (f g : SlicedConstellation), SlicedArrow A B f →
    SlicedArrow A B g → (SlicedEquiv (arrowLocation (arrowTyping A B) 0 1) f g ↔
      ∀ x y, slicedArrowRel A B f x y ↔ slicedArrowRel A B g x y)) ∧
  (∀ ι : RawConstellation signature,
    ι = RawConstellation.ofList [listStar [LocalisedStellar.siteRay true (rootSite 0) X,
      LocalisedStellar.siteRay false (rootSite 1) X]] →
    ∀ (A : CaseSort genSignature.Base) (x y : Term signature),
      slicedArrowRel A A (.unlabelled ι) x y ↔ x = y ∧ IsValue genSignature A x) ∧
  (∀ (A B C : CaseSort genSignature.Base) (f g E : SlicedConstellation), SlicedArrow A B f →
    SlicedArrow B C g → SlicedCompositeExecution A B C f g E → ∀ x z,
      slicedArrowRel A C E x z ↔ ∃ y, slicedArrowRel A B f x y ∧ slicedArrowRel B C g y z) ∧
  (∀ (A B : CaseSort genSignature.Base) (R : Term signature → Term signature → Prop),
    TotalRelation A B R → ∃ f, SlicedArrow A B f ∧ ∀ x y, slicedArrowRel A B f x y ↔ R x y) ∧
  ∀ n : Nat, 0 < n →
    ∃ (A : CaseSort genSignature.Base) (e : Fin n → Term signature), EnumeratesValues A e

/-- **R11, `1` is terminal and `+` is a coproduct** (target; ledger G1.comp; GC's Theorem E,
report ll. 248–249: "1 is terminal. + is a coproduct"; VGC report l. 217, "40/40 each, including β
and η"):
- *terminal*: `!_A = [+i(x), −o(⋆)]`, unlabelled and written out, is an arrow `A → 1`, and every
  arrow `A → 1` is `≃` to it;
- *coproduct*, with principal unifiers: the injections `[+i(x), −o(inl x)]` and `[+i(x), −o(inr x)]`
  are arrows, and for arrows `f : A → C` and `g : B → C` some arrow `h : A + B → C` has every
  composite `h ∘ ι₁` `≃` to `f` and every `h ∘ ι₂` `≃` to `g`, and any two such `h` are `≃`.
Copairing is not syntax of the base, so the mediating arrow is quantified, as in P3's specification.
`HMGU` makes the composites exist, so that the uniqueness clause is not vacuous. -/
def slicedTerminalCoproduct : Prop :=
  (∀ (A : CaseSort genSignature.Base) (bang : RawConstellation signature),
    bang = RawConstellation.ofList [listStar [LocalisedStellar.siteRay true (rootSite 0) X,
      LocalisedStellar.siteRay false (rootSite 1) unitTerm]] →
    SlicedArrow A .one (.unlabelled bang) ∧ ∀ f, SlicedArrow A .one f →
      SlicedEquiv (arrowLocation (arrowTyping A .one) 0 1) f (.unlabelled bang)) ∧
  (HMGU → ∀ (A B C : CaseSort genSignature.Base) (ι₁ ι₂ : RawConstellation signature),
    ι₁ = RawConstellation.ofList [listStar [LocalisedStellar.siteRay true (rootSite 0) X,
      LocalisedStellar.siteRay false (rootSite 1) (inlTerm X)]] →
    ι₂ = RawConstellation.ofList [listStar [LocalisedStellar.siteRay true (rootSite 0) X,
      LocalisedStellar.siteRay false (rootSite 1) (inrTerm X)]] →
    SlicedArrow A (.sum A B) (.unlabelled ι₁) ∧ SlicedArrow B (.sum A B) (.unlabelled ι₂) ∧
    ∀ f g, SlicedArrow A C f → SlicedArrow B C g →
      (∃ h, SlicedArrow (.sum A B) C h ∧
        (∀ E, SlicedCompositeExecution A (.sum A B) C (.unlabelled ι₁) h E →
          SlicedEquiv (arrowLocation (arrowTyping A C) 0 1) E f) ∧
        ∀ E, SlicedCompositeExecution B (.sum A B) C (.unlabelled ι₂) h E →
          SlicedEquiv (arrowLocation (arrowTyping B C) 0 1) E g) ∧
      ∀ h h', SlicedArrow (.sum A B) C h → SlicedArrow (.sum A B) C h' →
        (∀ E, SlicedCompositeExecution A (.sum A B) C (.unlabelled ι₁) h E →
          SlicedEquiv (arrowLocation (arrowTyping A C) 0 1) E f) →
        (∀ E, SlicedCompositeExecution B (.sum A B) C (.unlabelled ι₂) h E →
          SlicedEquiv (arrowLocation (arrowTyping B C) 0 1) E g) →
        (∀ E, SlicedCompositeExecution A (.sum A B) C (.unlabelled ι₁) h' E →
          SlicedEquiv (arrowLocation (arrowTyping A C) 0 1) E f) →
        (∀ E, SlicedCompositeExecution B (.sum A B) C (.unlabelled ι₂) h' E →
          SlicedEquiv (arrowLocation (arrowTyping B C) 0 1) E g) →
        SlicedEquiv (arrowLocation (arrowTyping (.sum A B) C) 0 1) h h')

/-- **R11, the arrows out of `1`: `|Hom(1, P)| = 2ⁿ − 1`** (target; ledger G1.comp; GC report
l. 256, hom-set sizes "equal to (2^|B|−1)^|A|"; VGC report l. 220, "2^|P| − 1"; the review of #508,
item 4: "The stronger no-product theorem follows from 2^|P|−1=9 having no natural solution, not
just 15≠9 for the supplied object"): for every generated type `P` whose closed values are
enumerated by `n` terms, the members of `⊢ 1^⊥, P` in `𝒰_c^nd` fall into exactly `2ⁿ − 1` classes
under `≃`, one for each nonempty set of values. -/
def slicedHomFromOneCount : Prop :=
  ∀ (P : CaseSort genSignature.Base) (n : Nat) (e : Fin n → Term signature),
    EnumeratesValues P e →
      ClassCount (SlicedArrow .one P) (SlicedEquiv (arrowLocation (arrowTyping .one P) 0 1))
        (2 ^ n - 1)

/-- **R11, `×` is not a product: no object is a product of `2` and `2`** (target; ledger G1.comp;
GC's Theorem E, report l. 250: "× is not a product: |Hom(1, 2×2)| = 15, while |Hom(1, 2)|² = 9 and
2ⁿ−1 = 9 has no solution"; VGC report ll. 219–221: "2^|P| − 1 = 9 has no solution, so there is no
product object of 2 and 2 at all"): with principal unifiers, no generated type `P` with arrows
`p₁ p₂ : P → 2` has the universal property of a product of `2 = 1 + 1` with itself in `M^sl`: for
every generated type `Y` and arrows `f₁ f₂ : Y → 2`, an arrow `h : Y → P` with `p₁ ∘ h ≃ f₁` and
`p₂ ∘ h ≃ f₂`, unique up to `≃`. `HMGU` makes the composites exist, so that the property is not
satisfied vacuously. The statement is for every `P`, the stronger form (the review of #508, item 4):
at `Y = 1` the property gives `|Hom(1, P)| = |Hom(1, 2)|² = 9`, and `|Hom(1, P)| = 2ⁿ − 1`
(`slicedHomFromOneCount`), while `2ⁿ − 1 = 9` has no natural solution. `15 ≠ 9`, at `P = 2 × 2`
(`Fixtures.fixtureHomCounts`), is its instance. -/
def slicedNoProductTwoTwo : Prop :=
  HMGU → ¬ ∃ (P : CaseSort genSignature.Base) (p₁ p₂ : SlicedConstellation),
    SlicedArrow P (.sum .one .one) p₁ ∧ SlicedArrow P (.sum .one .one) p₂ ∧
    ∀ (Y : CaseSort genSignature.Base) (f₁ f₂ : SlicedConstellation),
      SlicedArrow Y (.sum .one .one) f₁ → SlicedArrow Y (.sum .one .one) f₂ →
      (∃ h, SlicedArrow Y P h ∧
        (∀ E, SlicedCompositeExecution Y P (.sum .one .one) h p₁ E →
          SlicedEquiv (arrowLocation (arrowTyping Y (.sum .one .one)) 0 1) E f₁) ∧
        ∀ E, SlicedCompositeExecution Y P (.sum .one .one) h p₂ E →
          SlicedEquiv (arrowLocation (arrowTyping Y (.sum .one .one)) 0 1) E f₂) ∧
      ∀ h h', SlicedArrow Y P h → SlicedArrow Y P h' →
        (∀ E, SlicedCompositeExecution Y P (.sum .one .one) h p₁ E →
          SlicedEquiv (arrowLocation (arrowTyping Y (.sum .one .one)) 0 1) E f₁) →
        (∀ E, SlicedCompositeExecution Y P (.sum .one .one) h p₂ E →
          SlicedEquiv (arrowLocation (arrowTyping Y (.sum .one .one)) 0 1) E f₂) →
        (∀ E, SlicedCompositeExecution Y P (.sum .one .one) h' p₁ E →
          SlicedEquiv (arrowLocation (arrowTyping Y (.sum .one .one)) 0 1) E f₁) →
        (∀ E, SlicedCompositeExecution Y P (.sum .one .one) h' p₂ E →
          SlicedEquiv (arrowLocation (arrowTyping Y (.sum .one .one)) 0 1) E f₂) →
        SlicedEquiv (arrowLocation (arrowTyping Y P) 0 1) h h'

/-- **R11, `f ⊗ g` by joint refinement has the relation `R_f × R_g`** (target; ledger G1.comp; GC's
Theorem E, report l. 251: "× is symmetric monoidal (f⊗g by joint refinement)"; VGC report l. 228:
"f⊗g has relation R_f × R_g and is bifunctorial: 60/60 [computed: v8 (2)]"; the review of #508,
item 4: "Tensor target should expose that every admitted F, relocated to canonical interface, is a
member, as well as relation/existence"): with principal unifiers, for arrows `f : A → B` and
`g : C → D`, some `f ⊗ g` exists (`SlicedTensor`, from `(5, [])` to `(3, [])`, the projections'
outputs at `(6, [])`); every one relates `pair(x₁, x₂)` to `pair(y₁, y₂)` exactly when `R_f`
relates `x₁` to `y₁` and `R_g` relates `x₂` to `y₂`; and every one, relocated from `(5, [])` and
`(3, [])` to the arrows' sites `(0, [])` and `(1, [])`, is an arrow `A × C → B × D`. The symmetric
monoidal structure itself, its associator, symmetry and coherence, is not stated, and `×` is not a
categorical product (`slicedNoProductTwoTwo`). -/
def slicedTensorRelation : Prop :=
  HMGU → ∀ (A B C D : CaseSort genSignature.Base) (f g : SlicedConstellation),
    SlicedArrow A B f → SlicedArrow C D g →
    (∃ F, SlicedTensor
      (siteLocation [(rootSite 5, .prod A C), (rootSite 6, A), (rootSite 0, A), (rootSite 1, B)])
      (siteLocation [(rootSite 5, .prod A C), (rootSite 6, C), (rootSite 0, C), (rootSite 1, D)])
      (.negAtom 0) (rootSite 5) (6, []) (0, []) (rootSite 1) (rootSite 3) f g F) ∧
    ∀ F, SlicedTensor
      (siteLocation [(rootSite 5, .prod A C), (rootSite 6, A), (rootSite 0, A), (rootSite 1, B)])
      (siteLocation [(rootSite 5, .prod A C), (rootSite 6, C), (rootSite 0, C), (rootSite 1, D)])
      (.negAtom 0) (rootSite 5) (6, []) (0, []) (rootSite 1) (rootSite 3) f g F →
      (∀ x y, ArrowRel genSignature
          (siteLocation [(rootSite 5, .prod A C), (rootSite 3, .prod B D)])
          (rootSite 5) (rootSite 3) F.stars x y ↔
        ∃ x₁ x₂ y₁ y₂, x = pairTerm x₁ x₂ ∧ y = pairTerm y₁ y₂ ∧ slicedArrowRel A B f x₁ y₁ ∧
          slicedArrowRel C D g x₂ y₂) ∧
      ∀ ρ : SiteRelocation, ρ.map (rootSite 5) = rootSite 0 → ρ.map (rootSite 3) = rootSite 1 →
        SlicedArrow (.prod A C) (.prod B D) (F.relocate ρ)

/-- **R11 with D4: the copy law in `𝒰_c^nd` selects the functions, and discard always holds**
(target; ledger G1.cmor, the synthesis's "the comonoid morphisms as the functions"; GC's Theorem E,
report l. 252: "Diag∘f ≃ (f×f)∘Diag iff R_f is a function; !∘f ≃ ! always. So the comonoid
morphisms are exactly M_c^gen. The same holds for C_c's δ at {p, q0, q1}"; VGC report l. 225: "Of
120 members (R_c⁺ and labelled), the Diag- and δ-natural ones are exactly the 75 functions. All 120
are !-natural"; the base's `copyLaw` and `copyLawProduct`, read in `𝒰_c^nd`): with principal
unifiers, for a member `f : A → B` of `⊢ A^⊥, B` in `𝒰_c^nd`, at the base's sites and relocations,
- *copy in `⅋` form*: every `Ex_sl` of `δ_B ∘ f` is `≃` to every one of `(f ⅋ f) ∘ δ_A`, at
  `{i : A, (3, [l]) : B, (3, [r]) : B}`, iff every fibre of `R_f` has at most one element;
- *copy in `×` form*: every `Ex_sl` of `Diag_B ∘ f` is `≃` to every one of `(f × f) ∘ Diag_A`, for
  every `f × f` (`SlicedTensor … f f`), at `{i : A, (3, []) : B × B}`, iff the same;
- *discard*: every `Ex_sl` of `ε_B ∘ f` is `≃` to `ε_A` at `{i : A}`.
A member's relation is total (`slicedArrowMembersSingleLeaf`), so "at most one" makes it a function.
D4 on main is the base's (`copyLaw`, proved); this is its reading in the extension. Each cut union's
location lists its sites, so that `Ex_sl` infers `f`'s split. -/
def slicedCopyLaw : Prop :=
  HMGU → ∀ (κ : Nat → Option (CaseSort genSignature.Base)) (a b : Nat)
    (A B : CaseSort genSignature.Base), κ a = some A → κ b = some B →
    ∀ f, slicedArrowSequent κ a b f →
    ∀ ρ₀ ρ₁ : SiteRelocation, ρ₀.map (rootSite 0) = leafSite 5 .left →
      ρ₀.map (rootSite 1) = leafSite 3 .left → ρ₁.map (rootSite 0) = leafSite 5 .right →
      ρ₁.map (rootSite 1) = leafSite 3 .right →
      ((∀ E₁ E₂, SlicedWiredCutExecution (siteLocation [(rootSite 0, A), (rootSite 1, B),
            (rootSite 2, B), (leafSite 3 .left, B), (leafSite 3 .right, B)])
            (.negAtom b) (1, []) (2, []) f
            (.unlabelled (copyStar (rootSite 2) (leafSite 3 .left) (leafSite 3 .right))) E₁ →
          SlicedWiredCutExecution (siteLocation [(rootSite 0, A), (leafSite 4 .left, A),
            (leafSite 4 .right, A), (leafSite 5 .left, A), (leafSite 3 .left, B),
            (leafSite 5 .right, A), (leafSite 3 .right, B)])
            (.par (.negAtom a) (.negAtom a)) (4, []) (5, [])
            (.unlabelled (copyStar (rootSite 0) (leafSite 4 .left) (leafSite 4 .right)))
            (slicedParTwice ρ₀ ρ₁ f) E₂ →
          SlicedEquiv (siteLocation [(rootSite 0, A), (leafSite 3 .left, B),
            (leafSite 3 .right, B)]) E₁ E₂) ↔
        ∀ x y y',
          ArrowRel genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) f.stars x y →
          ArrowRel genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) f.stars x y' →
          y = y') ∧
      ((∀ E₁ F E₂, SlicedWiredCutExecution (siteLocation [(rootSite 0, A), (rootSite 1, B),
            (rootSite 2, B), (rootSite 3, .prod B B)])
            (.negAtom b) (1, []) (2, []) f (.unlabelled (diagStar (rootSite 2) (rootSite 3))) E₁ →
          SlicedTensor
            (siteLocation [(rootSite 5, .prod A A), (rootSite 6, A), (rootSite 0, A),
              (rootSite 1, B)])
            (siteLocation [(rootSite 5, .prod A A), (rootSite 6, A), (rootSite 0, A),
              (rootSite 1, B)])
            (.negAtom a) (rootSite 5) (6, []) (0, []) (rootSite 1) (rootSite 3) f f F →
          SlicedWiredCutExecution (siteLocation [(rootSite 0, A), (rootSite 4, .prod A A),
            (rootSite 5, .prod A A), (rootSite 3, .prod B B)])
            (.negAtom a) (4, []) (5, []) (.unlabelled (diagStar (rootSite 0) (rootSite 4))) F E₂ →
          SlicedEquiv (siteLocation [(rootSite 0, A), (rootSite 3, .prod B B)]) E₁ E₂) ↔
        ∀ x y y',
          ArrowRel genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) f.stars x y →
          ArrowRel genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) f.stars x y' →
          y = y') ∧
      ∀ E, SlicedWiredCutExecution
          (siteLocation [(rootSite 0, A), (rootSite 1, B), (rootSite 2, B)])
          (.negAtom b) (1, []) (2, []) f (.unlabelled (discardStar (rootSite 2))) E →
        SlicedEquiv (Location.single (rootSite 0) A) E (.unlabelled (discardStar (rootSite 0)))

/-- **The copy law's executions exist and are adequate, in `𝒰_c^nd`** (target; ledger G1.cmor; the
review of #474's rule, as the base's `copyLawExecutions` and `copyLawProductExecutions` pair the
base's laws with their existence; the review of #508, item 4: "add for-every-F diagonal execution
existence as in #499, not only existence of one F,E2"): with principal unifiers, on
`slicedCopyLaw`'s domain, each of its cuts has an `Ex_sl`, `f × f` exists, for every `f × f` the
cut `(f × f) ∘ Diag_A` has an `Ex_sl`, and every `Ex_sl` of each cut lies in the members' universe
where `slicedCopyLaw` compares it. So the law cannot hold by vacuity. -/
def slicedCopyLawExecutions : Prop :=
  HMGU → ∀ (κ : Nat → Option (CaseSort genSignature.Base)) (a b : Nat)
    (A B : CaseSort genSignature.Base), κ a = some A → κ b = some B →
    ∀ f, slicedArrowSequent κ a b f →
    ∀ ρ₀ ρ₁ : SiteRelocation, ρ₀.map (rootSite 0) = leafSite 5 .left →
      ρ₀.map (rootSite 1) = leafSite 3 .left → ρ₁.map (rootSite 0) = leafSite 5 .right →
      ρ₁.map (rootSite 1) = leafSite 3 .right →
      (∃ E₁, SlicedWiredCutExecution (siteLocation [(rootSite 0, A), (rootSite 1, B),
          (rootSite 2, B), (leafSite 3 .left, B), (leafSite 3 .right, B)])
          (.negAtom b) (1, []) (2, []) f
          (.unlabelled (copyStar (rootSite 2) (leafSite 3 .left) (leafSite 3 .right))) E₁) ∧
      (∃ E₂, SlicedWiredCutExecution (siteLocation [(rootSite 0, A), (leafSite 4 .left, A),
          (leafSite 4 .right, A), (leafSite 5 .left, A), (leafSite 3 .left, B),
          (leafSite 5 .right, A), (leafSite 3 .right, B)])
          (.par (.negAtom a) (.negAtom a)) (4, []) (5, [])
          (.unlabelled (copyStar (rootSite 0) (leafSite 4 .left) (leafSite 4 .right)))
          (slicedParTwice ρ₀ ρ₁ f) E₂) ∧
      (∃ E₁, SlicedWiredCutExecution (siteLocation [(rootSite 0, A), (rootSite 1, B),
          (rootSite 2, B), (rootSite 3, .prod B B)])
          (.negAtom b) (1, []) (2, []) f (.unlabelled (diagStar (rootSite 2) (rootSite 3))) E₁) ∧
      (∃ F, SlicedTensor
          (siteLocation [(rootSite 5, .prod A A), (rootSite 6, A), (rootSite 0, A),
            (rootSite 1, B)])
          (siteLocation [(rootSite 5, .prod A A), (rootSite 6, A), (rootSite 0, A),
            (rootSite 1, B)])
          (.negAtom a) (rootSite 5) (6, []) (0, []) (rootSite 1) (rootSite 3) f f F) ∧
      (∀ F, SlicedTensor
          (siteLocation [(rootSite 5, .prod A A), (rootSite 6, A), (rootSite 0, A),
            (rootSite 1, B)])
          (siteLocation [(rootSite 5, .prod A A), (rootSite 6, A), (rootSite 0, A),
            (rootSite 1, B)])
          (.negAtom a) (rootSite 5) (6, []) (0, []) (rootSite 1) (rootSite 3) f f F →
        ∃ E₂, SlicedWiredCutExecution (siteLocation [(rootSite 0, A), (rootSite 4, .prod A A),
          (rootSite 5, .prod A A), (rootSite 3, .prod B B)])
          (.negAtom a) (4, []) (5, []) (.unlabelled (diagStar (rootSite 0) (rootSite 4))) F E₂) ∧
      (∃ E, SlicedWiredCutExecution
          (siteLocation [(rootSite 0, A), (rootSite 1, B), (rootSite 2, B)])
          (.negAtom b) (1, []) (2, []) f (.unlabelled (discardStar (rootSite 2))) E) ∧
      (∀ E₁, SlicedWiredCutExecution (siteLocation [(rootSite 0, A), (rootSite 1, B),
          (rootSite 2, B), (leafSite 3 .left, B), (leafSite 3 .right, B)])
          (.negAtom b) (1, []) (2, []) f
          (.unlabelled (copyStar (rootSite 2) (leafSite 3 .left) (leafSite 3 .right))) E₁ →
        SlicedMemberUniverse (siteLocation [(rootSite 0, A), (leafSite 3 .left, B),
          (leafSite 3 .right, B)]) E₁) ∧
      (∀ E₂, SlicedWiredCutExecution (siteLocation [(rootSite 0, A), (leafSite 4 .left, A),
          (leafSite 4 .right, A), (leafSite 5 .left, A), (leafSite 3 .left, B),
          (leafSite 5 .right, A), (leafSite 3 .right, B)])
          (.par (.negAtom a) (.negAtom a)) (4, []) (5, [])
          (.unlabelled (copyStar (rootSite 0) (leafSite 4 .left) (leafSite 4 .right)))
          (slicedParTwice ρ₀ ρ₁ f) E₂ →
        SlicedMemberUniverse (siteLocation [(rootSite 0, A), (leafSite 3 .left, B),
          (leafSite 3 .right, B)]) E₂) ∧
      (∀ E₁, SlicedWiredCutExecution (siteLocation [(rootSite 0, A), (rootSite 1, B),
          (rootSite 2, B), (rootSite 3, .prod B B)])
          (.negAtom b) (1, []) (2, []) f (.unlabelled (diagStar (rootSite 2) (rootSite 3))) E₁ →
        SlicedMemberUniverse (siteLocation [(rootSite 0, A), (rootSite 3, .prod B B)]) E₁) ∧
      (∀ F E₂, SlicedTensor
          (siteLocation [(rootSite 5, .prod A A), (rootSite 6, A), (rootSite 0, A),
            (rootSite 1, B)])
          (siteLocation [(rootSite 5, .prod A A), (rootSite 6, A), (rootSite 0, A),
            (rootSite 1, B)])
          (.negAtom a) (rootSite 5) (6, []) (0, []) (rootSite 1) (rootSite 3) f f F →
        SlicedWiredCutExecution (siteLocation [(rootSite 0, A), (rootSite 4, .prod A A),
          (rootSite 5, .prod A A), (rootSite 3, .prod B B)])
          (.negAtom a) (4, []) (5, []) (.unlabelled (diagStar (rootSite 0) (rootSite 4))) F E₂ →
        SlicedMemberUniverse (siteLocation [(rootSite 0, A), (rootSite 3, .prod B B)]) E₂) ∧
      ∀ E, SlicedWiredCutExecution
          (siteLocation [(rootSite 0, A), (rootSite 1, B), (rootSite 2, B)])
          (.negAtom b) (1, []) (2, []) f (.unlabelled (discardStar (rootSite 2))) E →
        SlicedMemberUniverse (Location.single (rootSite 0) A) E

/-- **R11: the comonoid morphisms are exactly `M_c^gen`'s arrows** (target; ledger G1.cmor, the
synthesis's "the comonoid morphisms as the functions"; GC report l. 252, "So the comonoid morphisms
are exactly M_c^gen"; C3 (e), l. 37: "The comonoid morphisms are exactly the functions, and they
form M_c^gen"; DT/GC record 7236434619 §2, l. 86): a member `f : A → B` of `⊢ A^⊥, B` in `𝒰_c^nd`
has a functional relation exactly when it is `≃` to a case-defined arrow, unlabelled. With
`slicedCopyLaw`, the members satisfying the copy law are, up to `≃`, `M_c^gen`'s arrows. -/
def slicedComonoidMorphisms : Prop :=
  ∀ (κ : Nat → Option (CaseSort genSignature.Base)) (a b : Nat) (A B : CaseSort genSignature.Base),
    κ a = some A → κ b = some B → ∀ f, slicedArrowSequent κ a b f →
      ((∀ x y y',
          ArrowRel genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) f.stars x y →
          ArrowRel genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) f.stars x y' →
          y = y') ↔
        ∃ g, CaseArrow κ a b g ∧ SlicedEquiv (arrowLocation κ a b) f (.unlabelled g))

/-! ## 5. R8, the closure principle (GC's Theorem B) -/

/-- **R8 (B1): the closure principle at a point, iff the point meets a guard** (target; ledger
G1.comp; GC's Theorem B, report ll. 193–197: "For a single-leaf candidate f, a typed point a (a star
or a labelled bundle) and a typed interface test T at {q}: f ⊥ (a⊎K⊎T) ⇔ Ex_sl(a⊎K⊎f) ⊥ T for all T,
iff a meets at least one guard; under Ex the condition is 'exactly one'"; VGC report ll. 154–159,
"[verified: you]", and l. 159, "'a meets a guard' means R_f[U(a)] ≠ ∅, by Lemma G"; VGC record
7237143897 §1): for a single-leaf candidate `f : A → B` and a member `pt` of `⟦A⟧` in `𝒰_c^nd` at
`(2, [])`, cut against `f`'s input, the verdicts of `f` against `pt ⊎ K ⊎ T` and of every `Ex_sl`
of `pt ⊎ K ⊎ f` against `T` agree for every test `T` of `𝒰_c^nd` at `{(1, []) : B}`, exactly when
`R_f` relates some value of `pt`. So at members, which are total, it holds at every point:
closed, generic, partial, correlated, and labelled bundles of points (GC report l. 30). The
comparison under plain `Ex`, "exactly one correct diagram" (VGC's repair 5, l. 325), is TFb's R10,
a base follow-up. -/
def slicedClosureAtPoints : Prop :=
  ∀ (κ : Nat → Option (CaseSort genSignature.Base)) (a b : Nat) (A B : CaseSort genSignature.Base),
    κ a = some A → κ b = some B → ∀ f pt,
      SlicedCandidate (arrowLocation κ a b) (rootSite 0) (rootSite 1) f →
      slicedCaseType A (rootSite 2) pt →
      ((∀ T, SlicedTestUniverse (Location.single (rootSite 1) B) T →
        ∀ E, SlicedWiredCutExecution (siteLocation [(rootSite 2, A), (rootSite 0, A),
            (rootSite 1, B)]) (.negAtom a) (2, []) (0, []) pt f E →
          (SlicedPSh (siteLocation [(rootSite 2, A), (rootSite 0, A), (rootSite 1, B)]) f
              ((pt.union (.unlabelled (ofPairs (LocalisedStellar.cutWirePairs (.negAtom a) (2, [])
                (0, []))))).union T) ↔
            SlicedPSh (Location.single (rootSite 1) B) E T)) ↔
        ∃ x y, PointValues genSignature (Location.single (rootSite 2) A) (rootSite 2) pt x ∧
          ArrowRel genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) f.stars x y)

/-- **A test compatible with a cut's regroupings** (support; ledger G1.comp; the review of #508, P1,
option (i); TFb report l. 219, G4.1's step 6: "The two side assignments give the same splits"):
the sides that the closure principle's equivalences form by regrouping, `f ⊎ K ⊎ T` and
`K ⊎ g ⊎ T`, keep their constituents' inferred splits (`KeepsInferredSplits`), as do the cut's own
unions `f ⊎ K` and `K ⊎ g`. The members' sides are single constituents, and the third verdict,
`g ∘ f` against `T`, puts `T` on a side of its own. -/
def ClosureCompatible {S : SortSignature} (L : Location S) (f g K T : SlicedConstellation) :
    Prop :=
  KeepsInferredSplits L f K ∧ KeepsInferredSplits L K g ∧ KeepsInferredSplits L (f.union K) T ∧
    KeepsInferredSplits L (K.union g) T

/-- **`T`'s site rays carry the sign opposite to the members' at each site of `Θ`** (support;
ledger G1.comp; TFb report l. 5: "Interface-located tests: every ray of a test sits at a site of the
location and carries the sign opposite to the member's there"; TFb's R9, l. 205: "T is any typed
interface test at {p (−), q′ (+)}"): the sources' interface tests, a sufficient condition for
`ClosureCompatible` (`polarTestsCompatible`). `placedSign` is the members' sign, `true` for `+`. -/
def RespectsPolarity (Θ : Placement) (T : SlicedConstellation) : Prop :=
  ∀ k p b ℓ t, T.stars.rayRef k p = some (LocalisedStellar.siteRay b ℓ t) → b = !(placedSign Θ ℓ)

/-- **R8 (B2): the closure principle for arrows, against every compatible test** (target,
repaired; ledger G1.comp; GC's Theorem B, report l. 199: "For members f and g and any test T at
{p, q}, cyclic tests included: f ⊥ (K⊎g⊎T) ⇔ g ⊥ (f⊎K⊎T) ⇔ (g∘f) ⊥ T. The path lifts to disjoint
copies in every covering"; VGC report ll. 167–171, "[verified: you]", 1,860 tests, 531 cyclic; VGC
record 7237143897 §1; TFb's R9, report ll. 201–219, its base form under plain execution): for
members `f : A → B` and `g : B → C` in `𝒰_c^nd`, relocated as a composite, and every test `T` of
`𝒰_c^nd` at `⊢ A^⊥, C` compatible with the cut's regroupings (`ClosureCompatible`), `f` passes
`K ⊎ g ⊎ T` iff `g` passes `f ⊎ K ⊎ T`, iff every composite by `Ex_sl` passes `T`.

*Repaired after the review of #508* (P1). Stated as GC states it, for every test of `𝒰_c^nd`, it is
false: `Fixtures.fixtureClosureRegrouping`, at `1 → 1 → 1` with `f = g` the identity and the
one-star test `[+p(⋆), +q(⋆)]`, gives true, false and true. The second verdict puts `T` on `f`'s
side, where R_c infers a split at `p` from `f`'s and `T`'s unlabelled `+p` rays, with unifiable
guards; that is acyclic, so C1 does not bear on it. The equivalences regroup the test with `f` or
with `g`, and splits are inferred per side, so TFb's G4.1 needs its step 6, "The two side
assignments give the same splits" (report l. 219). `ClosureCompatible` makes that step a hypothesis
on the test: the strongest domain the sources' argument justifies. It contains the sources' own
interface tests, whose signs are opposite to the members' (TFb report l. 5 and l. 205;
`polarTestsCompatible`), and it is not every interface test. Outside it the second verdict is
false whatever else the test holds [hand]: for members, an incompatible test has an unlabelled `+`
ray at `(0, [])` and `f` is unlabelled, so on `f ⊎ K ⊎ T` the test's star joins `f`'s inferred
split there, and its profile, at `(0, [])` and `(1, [])` only, lacks the `−` ray at `(2, [])` that
every star of `f` has: the split is not even. So there the equivalences would say that `f` and
every `g ∘ f` fail the test, which the review's counterexample refutes.

Stated with the pole alone; its proof needs the coverings of cyclic components (C1), for the cyclic
tests, as GC's argument does ("The path lifts to disjoint copies in every covering"). -/
def slicedClosureForArrows : Prop :=
  ∀ (κ : Nat → Option (CaseSort genSignature.Base)) (a b c : Nat)
    (A B C : CaseSort genSignature.Base), κ a = some A → κ b = some B → κ c = some C →
    ∀ f g, slicedArrowSequent κ a b f → slicedArrowSequent κ b c g →
      ∀ ρ₀ ρ₁ : SiteRelocation, CompositeRelocations ρ₀ ρ₁ →
      ∀ T, SlicedTestUniverse (arrowLocation κ a c) T →
      ClosureCompatible (cutLocation A B C) (f.relocate ρ₀) (g.relocate ρ₁)
        (.unlabelled (ofPairs (LocalisedStellar.cutWirePairs (.negAtom 0) (2, []) (3, [])))) T →
      ∀ E, SlicedWiredCutExecution (cutLocation A B C) (.negAtom 0) (2, []) (3, [])
          (f.relocate ρ₀) (g.relocate ρ₁) E →
        (SlicedPSh (cutLocation A B C) (f.relocate ρ₀)
            (((SlicedConstellation.unlabelled
              (ofPairs (LocalisedStellar.cutWirePairs (.negAtom 0) (2, []) (3, [])))).union
              (g.relocate ρ₁)).union T) ↔
          SlicedPSh (cutLocation A B C) (g.relocate ρ₁)
            (((f.relocate ρ₀).union (SlicedConstellation.unlabelled
              (ofPairs (LocalisedStellar.cutWirePairs (.negAtom 0) (2, []) (3, []))))).union T)) ∧
        (SlicedPSh (cutLocation A B C) (g.relocate ρ₁)
            (((f.relocate ρ₀).union (SlicedConstellation.unlabelled
              (ofPairs (LocalisedStellar.cutWirePairs (.negAtom 0) (2, []) (3, []))))).union T) ↔
          SlicedPSh (arrowLocation κ a c) E T)

/-- **The sources' interface tests are compatible** (target; ledger G1.comp; TFb report l. 5 and
R9's l. 205, "T is any typed interface test at {p (−), q′ (+)}"; the review of #508, P1: "prove the
strongest domain actually justified"): for single-leaf candidates `f : A → B` and `g : B → C`
relocated as a composite, every test of `𝒰_c^nd` at `⊢ A^⊥, C` whose site rays carry the sign
opposite to the members' (`RespectsPolarity`) is compatible with the cut's regroupings. Its
unlabelled `+` rays are at the output `(1, [])`, where neither factor nor the wire has one. So the
domain of `slicedClosureForArrows` contains the domain of TFb's G4.1. -/
def polarTestsCompatible : Prop :=
  ∀ (κ : Nat → Option (CaseSort genSignature.Base)) (a b c : Nat)
    (A B C : CaseSort genSignature.Base), κ a = some A → κ b = some B → κ c = some C →
    ∀ f g, SlicedCandidate (arrowLocation κ a b) (rootSite 0) (rootSite 1) f →
      SlicedCandidate (arrowLocation κ b c) (rootSite 0) (rootSite 1) g →
      ∀ ρ₀ ρ₁ : SiteRelocation, CompositeRelocations ρ₀ ρ₁ →
      ∀ T, SlicedTestUniverse (arrowLocation κ a c) T → RespectsPolarity (arrowPlacement a c) T →
        ClosureCompatible (cutLocation A B C) (f.relocate ρ₀) (g.relocate ρ₁)
          (.unlabelled (ofPairs (LocalisedStellar.cutWirePairs (.negAtom 0) (2, []) (3, [])))) T

/-! ## 6. R12, with VGC's hypothesis (GC's Proposition P)

R12's constellations, at the sites of the composite's cut: `f = [+p(u : 1), −c(v : 2)]` and
`g′ = [+d(a), −q(pair(a, b))] ⊎ [+d(b), −q(pair(b, a))]`, with `p = (0, [])`, `c = (2, [])`,
`d = (3, [])` and `q = (1, [])`, wired from `c` to `d`; `a = inl ⋆` and `b = inr ⋆`. Both are R_c⁺
members (GC report l. 265), at their own placements. -/

/-- **R12's first arrow `f = [+p(u : 1), −c(v : 2)]`** (support; ledger G1.comp; GC report l. 265;
GC report l. 131, K1's `f`, the same arrow), at `p = (0, [])` and `c = (2, [])`: a member of
`⊢ 1^⊥, 2` with a fresh output, so not determinate. -/
def obstructionFirst : RawConstellation signature :=
  RawConstellation.ofList [listStar [LocalisedStellar.siteRay true (rootSite 0) X,
    LocalisedStellar.siteRay false (rootSite 2) (.var 1)]]

/-- **R12's second arrow `g′ = [+d(a), −q(pair(a, b))] ⊎ [+d(b), −q(pair(b, a))]`** (support; ledger
G1.comp; GC report l. 135, K1′: "g′ = [a ↦ pair(a,b), b ↦ pair(b,a)]"), at `d = (3, [])` and
`q = (1, [])`: a case-defined arrow `2 → 2 × 2`. -/
def obstructionSecond : RawConstellation signature :=
  RawConstellation.ofList
    [listStar [LocalisedStellar.siteRay true (rootSite 3) (inlTerm unitTerm),
      LocalisedStellar.siteRay false (rootSite 1) (pairTerm (inlTerm unitTerm) (inrTerm unitTerm))],
    listStar [LocalisedStellar.siteRay true (rootSite 3) (inrTerm unitTerm),
      LocalisedStellar.siteRay false (rootSite 1) (pairTerm (inrTerm unitTerm) (inlTerm unitTerm))]]

/-- **R12's wire `K`, from `c = (2, [])` to `d = (3, [])`** (support; ledger G1.comp): R00's wiring
of the cut, `[+c(z), −d(z)]`. -/
def obstructionWire : RawConstellation signature :=
  ofPairs (LocalisedStellar.cutWirePairs (.negAtom 0) (2, []) (3, []))

/-- **R12's tests, `P ⊎ (Q ⊎ ∅)`, `P = [−p(⋆)]`** (support; ledger G1.comp; VGC report ll. 55–57:
the closed probes `[−p(c)]⊎[+q(e)]`, `P⊎∅` and `P⊎ε`), in B18's shape. -/
def obstructionProbe (Q : RawConstellation signature) : RawConstellation signature :=
  (point (rootSite 0) unitTerm).disjointUnion (Q.disjointUnion (emptyConstellation signature))

/-- **R12's interface `{p : 1, q : 2 × 2}`** (support; ledger G1.comp; VGC report l. 50), where a
located composite of `f` and `g′` would sit. -/
def obstructionInterface : Location genSignature :=
  siteLocation [(rootSite 0, .one), (rootSite 1, .prod (.sum .one .one) (.sum .one .one))]

/-- **R12's cut location `{p : 1, c : 2, d : 2, q : 2 × 2}`** (support; ledger G1.comp): the sites
of `f ⊎ K ⊎ g′`, the composite's cut (`cutLocation`). -/
def obstructionCut : Location genSignature :=
  cutLocation .one (.sum .one .one) (.prod (.sum .one .one) (.sum .one .one))

/-- **R12 with VGC's hypothesis: no execution with located composites satisfies the closure
principle, even at closed points** (target; ledger G1.comp; the synthesis's §2, l. 27, "P1b: located
composites cannot satisfy the closure principle inside 𝒰_c (R12; locatedness is essential, VGC)";
GC's Proposition P, report ll. 261–268; VGC report §1.1, ll. 49–97, and its repair 1, l. 316: "No
execution whose composites are typed and located at the interface satisfies the closure principle
for the members f, g′, even at closed points"; VGC record 7237143897 §2; DT/GC record 7236434619 §2,
l. 65): no constellation `h` typed, located and of finite support at `{p : 1, q : 2 × 2}` has,
against the six tests `P ⊎ ∅`, `P ⊎ ε` and `P ⊎ [+q(e)]` (`e` a closed value of `2 × 2`), the
verdicts of the unexecuted composite, `g′` against `f ⊎ K ⊎ T`. An R_c⁺ statement: the regime is the
base's, and the obstruction is what makes E-sl necessary "relative to the located convention" (VGC
report l. 96). Its three steps are, in VGC's order: the principle forces the relation `R_g′ ∘ R_f`,
whose fibre at `⋆` is `{ab, ba}`; `{ab, ba}` is no instance set (the base's
`Fixtures.fixtureAntiDiagonal`, proved); and a member `1 → 2 × 2` is one star (the base's
`arrowMembersRcShaped`, proved). -/
def locatedCompositesObstruction : Prop :=
  ¬ ∃ h : RawConstellation signature, UniverseOne obstructionInterface h ∧
    ∀ Q, (Q = emptyConstellation signature ∨ Q = discardStar (rootSite 1) ∨
        ∃ e, IsValue genSignature (.prod (.sum .one .one) (.sum .one .one)) e ∧
          Q = consumer (rootSite 1) e) →
      (PSh obstructionInterface h (obstructionProbe Q) ↔
        PSh obstructionCut obstructionSecond
          ((obstructionFirst.disjointUnion obstructionWire).disjointUnion (obstructionProbe Q)))

/-- **VGC's non-located composite `h`** (support; ledger G1.comp; VGC report l. 85, "h =
[+p(u:1), −q(pair(y,z)), −k(pair(y,z))] + [+k(pair(a,b))] + [+k(pair(b,a))], with k : 2×2
internal"; VGC record 7237143897 §2, l. 27), with the internal site `k = (4, [])`. -/
def nonLocatedComposite : RawConstellation signature :=
  RawConstellation.ofList
    [listStar [LocalisedStellar.siteRay true (rootSite 0) X,
      LocalisedStellar.siteRay false (rootSite 1) (pairTerm (.var 1) (.var 2)),
      LocalisedStellar.siteRay false (rootSite 4) (pairTerm (.var 1) (.var 2))],
    listStar [LocalisedStellar.siteRay true (rootSite 4)
      (pairTerm (inlTerm unitTerm) (inrTerm unitTerm))],
    listStar [LocalisedStellar.siteRay true (rootSite 4)
      (pairTerm (inrTerm unitTerm) (inlTerm unitTerm))]]

/-- **The location of VGC's `h`, `{p : 1, q : 2 × 2, k : 2 × 2}`** (support; ledger G1.comp; VGC
report l. 85): the interface and the internal case-typed site `k = (4, [])`. -/
def nonLocatedLocation : Location genSignature :=
  siteLocation [(rootSite 0, .one), (rootSite 1, .prod (.sum .one .one) (.sum .one .one)),
    (rootSite 4, .prod (.sum .one .one) (.sum .one .one))]

/-- **R12's hidden hypothesis: with an internal case-typed site, a non-located composite satisfies
the closure principle for every compatible interface test** (target, repaired; ledger G1.comp; VGC
report §1.1 (d), ll. 82–97: "h is typed. The k-split is a valid R_c split, so h⊎T ∈ 𝒰_c for every
interface test T. Contracting the pendant split (Lemma I) gives h ⊥ T ⇔ g′ ⊥ (f⊎K⊎T) for every
interface test at {p, q}"; [computed] 400 tests on three executors; VGC record 7237143897 §2): `h`
is typed at `{p : 1, q : 2 × 2, k : 2 × 2}` with finite support, its split at `k` is well-shaped,
and against every interface test at `{p, q}` whose regrouping with `f ⊎ K` keeps the inferred
splits (`KeepsInferredSplits`, the contract of `slicedClosureForArrows`), it has the verdict of `g′`
against `f ⊎ K ⊎ T`. An R_c⁺ statement, with no label: "The internal-split route needs no labels and
no relaxed shape. Its costs are non-located hom-sets that grow under composition" (l. 97). Its proof
contracts a pendant split (GC's Lemma I), whose cyclic case needs C1.

*Repaired after the review of #508* (P1, "Same issue in R12's nonlocated escape"): for every
interface test it is false, `Fixtures.fixtureNonLocatedRegrouping`, the one-star test
`[+p(⋆), +q(pair(a, b))]`, which `h` passes and which on `f`'s side forms with `f` an inferred split
at `p` with unifiable guards. The compatible tests are those with no `+` ray at `p`, `f`'s input;
they include the polarity-correct ones, `−` at `p` and `+` at `q`. Against any other, `g′` fails
`f ⊎ K ⊎ T` [hand]: the test's star with a `+p` ray, at `{p, q}` only, joins `f`'s star, which has
a `−c` ray, in an inferred split at `p` that is not even. `locatedCompositesObstruction` is
unchanged: its six probes have no `+` ray at `p`, and the review finds it not refuted. -/
def nonLocatedCompositeClosure : Prop :=
  UniverseOne nonLocatedLocation nonLocatedComposite ∧
  SplitsWellShaped nonLocatedLocation nonLocatedComposite ∧
  ∀ T, TestUniverse obstructionInterface T →
    KeepsInferredSplits obstructionCut (.unlabelled obstructionFirst)
      (.unlabelled obstructionWire) →
    KeepsInferredSplits obstructionCut
      ((SlicedConstellation.unlabelled obstructionFirst).union (.unlabelled obstructionWire))
      (.unlabelled T) →
    (PSh nonLocatedLocation nonLocatedComposite T ↔
      PSh obstructionCut obstructionSecond
        ((obstructionFirst.disjointUnion obstructionWire).disjointUnion T))

/-! ## The fixtures

Each fixture is a `Prop` that restates a computed or hand-checked case of GC's or VGC's, of the
review of #508, or of the H-track's records; its constellations are calibration data (ledger kind
calibration). Sites are numbered in the order the source names them, and variables are `X`, `Y`
and `Z` with their sites' sorts. -/

namespace Fixtures

open TranscendentalSyntax.MLL.CaseTyped.Fixtures (stars plusRay minusRay varY two locIO idArrow
  pointDiscardTest locBR00 a2Star a2Test)

/-- **`η₂ = [+i(a), −o(a)] ⊎ [+i(b), −o(b)]`**, the split of `id₂`, at `i = (0, [])` and
`o = (1, [])` (calibration; ledger G1.comp; GC report l. 131; `a = inl ⋆`, `b = inr ⋆`). A
duplicate, in content, of `CaseTyped.calEtaTwo` (`CaseTyped.CompositionCalibration`),
written star by star: that module is a calibration module, which this one does not import. -/
def eta2 : RawConstellation signature :=
  stars [[plusRay (rootSite 0) (inlTerm unitTerm), minusRay (rootSite 1) (inlTerm unitTerm)],
    [plusRay (rootSite 0) (inrTerm unitTerm), minusRay (rootSite 1) (inrTerm unitTerm)]]

/-- **`η₂` at `{d : 2, q : 2}`, `d = (3, [])` and `q = (1, [])`** (calibration; ledger G1.comp; GC
report l. 131, K1's `g`): `eta2` with its input at the composite's cut. -/
def eta2Cut : RawConstellation signature :=
  stars [[plusRay (rootSite 3) (inlTerm unitTerm), minusRay (rootSite 1) (inlTerm unitTerm)],
    [plusRay (rootSite 3) (inrTerm unitTerm), minusRay (rootSite 1) (inrTerm unitTerm)]]

/-- **`f = [+p(u : 1), −q(v : 2)]` at the arrows' interface** (calibration; ledger G1.comp; GC
report l. 131): R12's first arrow `obstructionFirst`, its output at `q = (1, [])`. -/
def freshUnitToTwo : RawConstellation signature :=
  stars [[plusRay (rootSite 0) X, minusRay (rootSite 1) varY]]

/-- **The generic point `[−c(v)]` of `2`, at `c = (2, [])`** (calibration; ledger G1.comp; GC report
l. 136, K2: "The generic point against η₂"). -/
def genericPointTwo : RawConstellation signature := point (rootSite 2) X

/-- **The wire from a point at `(2, [])` to an arrow's input `(0, [])`** (calibration; ledger
G1.comp): R00's wiring, `[+(2, [])(z), −(0, [])(z)]`. -/
def pointWire : RawConstellation signature :=
  ofPairs (LocalisedStellar.cutWirePairs (.negAtom 0) (2, []) (0, []))

/-- **The location of a point of `2` cut against an arrow `2 → 2`** (calibration; ledger G1.comp):
`{(2, []) : 2, (0, []) : 2, (1, []) : 2}`. -/
def pointCutLocation : Location genSignature :=
  siteLocation [(rootSite 2, two), (rootSite 0, two), (rootSite 1, two)]

/-! ### GC's K1, K1′, K2 and K3 (GC report ll. 130–143; VGC report l. 250, "recomputed on vgx,
are identical to GC's") -/

/-- **K1** (fixture; ledger G1.comp; GC report ll. 131–134: "f = [+p(u:1), −c(v:2)] and g = η₂ at
{d, q}. The cut has 2 correct diagrams in 1 shadow class. Ex = [+p(w),−q(a)] + [+p(w),−q(b)], which
leaves 𝒰_c with unifiable guards. So R9's left side passes [−p(⋆)]⊎ε while the right side fails.
Ex_sl gives one bundle, ≃ f"): at `{p : 1, c : 2, d : 2, q : 2}`,
- every plain execution of `η₂ ∘ f` fails every test at `{p : 1, q : 2}`: R_c infers a split at `p`
  with unifiable guards;
- the unexecuted left side passes `[−p(⋆)] ⊎ ε`: `f` against `K ⊎ η₂ ⊎ ([−p(⋆)] ⊎ ε)`;
- with principal unifiers `Ex_sl` exists, and every `Ex_sl` has two stars in one labelled bundle and
  is `≃` to `f` at `{p : 1, q : 2}`.
"R9" is TFb's (report ll. 201–219), the closure principle for arrows under plain execution. -/
def fixtureK1 : Prop :=
  (∀ E₀, WiredCutExecution (.negAtom 0) (2, []) (3, []) obstructionFirst eta2Cut E₀ →
      ∀ T, ¬ PSh (locIO .one two) E₀ T) ∧
    PSh (cutLocation .one two two) obstructionFirst
      ((obstructionWire.disjointUnion eta2Cut).disjointUnion pointDiscardTest) ∧
    (HMGU → ∃ E, SlicedWiredCutExecution (cutLocation .one two two) (.negAtom 0) (2, []) (3, [])
      (.unlabelled obstructionFirst) (.unlabelled eta2Cut) E) ∧
    ∀ E, SlicedWiredCutExecution (cutLocation .one two two) (.negAtom 0) (2, []) (3, [])
        (.unlabelled obstructionFirst) (.unlabelled eta2Cut) E →
      (∃ o₁ o₂ : E.stars.Occurrence, o₁ ≠ o₂ ∧ ∀ o, o = o₁ ∨ o = o₂) ∧
      (∃ lab, ∀ o : E.stars.Occurrence, E.label o.val = some lab) ∧
      SlicedEquiv (locIO .one two) E (.unlabelled freshUnitToTwo)

/-- **K1′** (fixture; ledger G1.comp; GC report l. 135: "g′ = [a ↦ pair(a,b), b ↦ pair(b,a)]. The
composite fibre is {ab, ba}, which is not among the 10 instance sets of T_{2×2}, all enumerated";
VGC report ll. 59–66): with principal unifiers `Ex_sl` of `g′ ∘ f` exists, and every one relates `⋆`
to exactly `pair(a, b)` and `pair(b, a)`, and is an arrow `1 → 2 × 2` of `M^sl`. No R_c⁺ member
has that relation: its fibre is the anti-diagonal, the instance set of no term (the base's
`Fixtures.fixtureAntiDiagonal`, proved), and a member `1 → 2 × 2` of R_c⁺ is one star. -/
def fixtureK1Prime : Prop :=
  (HMGU → ∃ E, SlicedWiredCutExecution obstructionCut (.negAtom 0) (2, []) (3, [])
      (.unlabelled obstructionFirst) (.unlabelled obstructionSecond) E) ∧
    ∀ E, SlicedWiredCutExecution obstructionCut (.negAtom 0) (2, []) (3, [])
        (.unlabelled obstructionFirst) (.unlabelled obstructionSecond) E →
      (∀ x v, ArrowRel genSignature obstructionInterface (rootSite 0) (rootSite 1) E.stars x v ↔
        x = unitTerm ∧ (v = pairTerm (inlTerm unitTerm) (inrTerm unitTerm) ∨
          v = pairTerm (inrTerm unitTerm) (inlTerm unitTerm))) ∧
      SlicedArrow .one (.prod two two) E

/-- **K2's tests at `{q : 2}`** (calibration; ledger G1.comp; GC report l. 137): `∅`, `ε`,
`[+q(a)]`, `[+q(b)]` and the split `[+q(a)] ⊎ [+q(b)]`, `q = (1, [])`. -/
def k2Tests : List (RawConstellation signature) :=
  [emptyConstellation signature, discardStar (rootSite 1), consumer (rootSite 1) (inlTerm unitTerm),
    consumer (rootSite 1) (inrTerm unitTerm),
    consumers (rootSite 1) [inlTerm unitTerm, inrTerm unitTerm]]

/-- **K2** (fixture; ledger G1.comp; GC report ll. 136–139: "(K2), at {q: 2}. The generic point
against η₂. Ex = [−q(a)] + [−q(b)]: 2 classes against ∅, and outside 𝒰_c against ε, [+q(a)] or a
split. The unexecuted side passes all of these. Ex_sl agrees with it on all 5 tests"):
- the unexecuted side, `η₂` against `[−c(v)] ⊎ K ⊎ T`, passes each of the five tests;
- every plain execution has two classes against `∅` and fails the other four;
- with principal unifiers `Ex_sl` exists, and every `Ex_sl` passes all five. -/
def fixtureK2 : Prop :=
  (∀ T ∈ k2Tests, PSh pointCutLocation eta2 ((genericPointTwo.disjointUnion pointWire).disjointUnion
      T)) ∧
    (∀ E₀, WiredCutExecution (.negAtom 0) (2, []) (0, []) genericPointTwo eta2 E₀ →
      ShadowClassCount (Location.single (rootSite 1) two) E₀ (emptyConstellation signature) 2 ∧
      ∀ T ∈ k2Tests.tail, ¬ PSh (Location.single (rootSite 1) two) E₀ T) ∧
    (HMGU → ∃ E, SlicedWiredCutExecution pointCutLocation (.negAtom 0) (2, []) (0, [])
      (.unlabelled genericPointTwo) (.unlabelled eta2) E) ∧
    ∀ E, SlicedWiredCutExecution pointCutLocation (.negAtom 0) (2, []) (0, [])
        (.unlabelled genericPointTwo) (.unlabelled eta2) E →
      ∀ T ∈ k2Tests, SlicedPSh (Location.single (rootSite 1) two) E (.unlabelled T)

/-- **K3, its smallest instance: `id₂` against `η₂` at the generic point** (fixture; ledger G1.comp;
GC report ll. 140–143: "π₁ ≃_c its ground split … At pair(v,v), Ex gives [−q(w)] (1 class against ∅)
and [−q(a)] + [−q(b)] (2 classes). Ex_sl gives U = {a, b} for both, with identical verdicts. The
smallest instance is id₂ against η₂ at v:2"): `id₂ ≃_c η₂`, yet their plain executions at the
generic point have one class against `∅` and two; with principal unifiers their `Ex_sl`s exist, and
every two are `≃`, each with the values `{a, b}`. GC's `π₁` at `pair(v, v)` is not stated. -/
def fixtureK3 : Prop :=
  EquivC (locIO two two) idArrow eta2 ∧
    (∀ E₀ E₀', WiredCutExecution (.negAtom 0) (2, []) (0, []) genericPointTwo idArrow E₀ →
      WiredCutExecution (.negAtom 0) (2, []) (0, []) genericPointTwo eta2 E₀' →
      ShadowClassCount (Location.single (rootSite 1) two) E₀ (emptyConstellation signature) 1 ∧
      ShadowClassCount (Location.single (rootSite 1) two) E₀' (emptyConstellation signature) 2) ∧
    (HMGU → (∃ E, SlicedWiredCutExecution pointCutLocation (.negAtom 0) (2, []) (0, [])
        (.unlabelled genericPointTwo) (.unlabelled idArrow) E) ∧
      ∃ E', SlicedWiredCutExecution pointCutLocation (.negAtom 0) (2, []) (0, [])
        (.unlabelled genericPointTwo) (.unlabelled eta2) E') ∧
    ∀ E E', SlicedWiredCutExecution pointCutLocation (.negAtom 0) (2, []) (0, [])
        (.unlabelled genericPointTwo) (.unlabelled idArrow) E →
      SlicedWiredCutExecution pointCutLocation (.negAtom 0) (2, []) (0, [])
        (.unlabelled genericPointTwo) (.unlabelled eta2) E' →
      SlicedEquiv (Location.single (rootSite 1) two) E E' ∧
      (∀ v, PointValues genSignature (Location.single (rootSite 1) two) (rootSite 1) E v ↔
        IsValue genSignature two v) ∧
      ∀ v, PointValues genSignature (Location.single (rootSite 1) two) (rootSite 1) E' v ↔
        IsValue genSignature two v

/-! ### VGC's (B*)(i): singletons must be labelled (VGC report ll. 175–181) -/

/-- **VGC's `Φ`** (calibration; ledger S1.sl; VGC report l. 177: "Φ = {[+d(u), −e(a), −g(a)],
[+d(u), −e(b), −g(b)]}_L + [+g(a)] + [+d(w), −f(w)]"), at `d = (0, [])`, `e = (1, [])`,
`f = (2, [])` and `g = (3, [])`, all of sort `2`: a labelled bundle (label `0`) and two unlabelled
stars. -/
def singletonsPhi : SlicedConstellation where
  stars := stars [[plusRay (rootSite 0) X, minusRay (rootSite 1) (inlTerm unitTerm),
      minusRay (rootSite 3) (inlTerm unitTerm)],
    [plusRay (rootSite 0) X, minusRay (rootSite 1) (inrTerm unitTerm),
      minusRay (rootSite 3) (inrTerm unitTerm)],
    [plusRay (rootSite 3) (inlTerm unitTerm)],
    [plusRay (rootSite 0) X, minusRay (rootSite 2) X]]
  label k := if k < 2 then some 0 else none

/-- **VGC's test `T = [+e(x), +f(y)]`** (calibration; ledger S1.sl; VGC report l. 177). -/
def singletonsTest : RawConstellation signature :=
  stars [[plusRay (rootSite 1) X, plusRay (rootSite 2) varY]]

/-- **`{d, e, f, g : 2}`** (calibration; ledger S1.sl; VGC report l. 176). -/
def singletonsLocation : Location genSignature :=
  siteLocation [(rootSite 0, two), (rootSite 1, two), (rootSite 2, two), (rootSite 3, two)]

/-- **`{d, e, f : 2}`**, the sites of `Ex_sl(Φ)` and `T` (calibration; ledger S1.sl). -/
def singletonsResultLocation : Location genSignature :=
  siteLocation [(rootSite 0, two), (rootSite 1, two), (rootSite 2, two)]

/-- **`Ex_sl(Φ)`'s stars, `[+d(w), −e(a)] + [+d(w), −f(w)]`** (calibration; ledger S1.sl; VGC report
l. 179). -/
def singletonsResult : RawConstellation signature :=
  stars [[plusRay (rootSite 0) X, minusRay (rootSite 1) (inlTerm unitTerm)],
    [plusRay (rootSite 0) X, minusRay (rootSite 2) X]]

/-- **(B\*)(i): singleton classes must be labelled** (fixture; ledger S1.sl; VGC report ll. 175–181:
"Φ⊎T is in 𝒰_c^nd and has one realisable tree component, so 1 class: it passes. Ex_sl(Φ) = [+d(w),
−e(a)] + [+d(w), −f(w)]: two singleton classes, both unlabelled. R_c infers a split at d with
unifiable guards, so Ex_sl(Φ)⊎T ∉ 𝒰_c^nd and it fails … Labelling every class repairs it: then 1
class"; VGC's repair 2, l. 319; VGC record 7237143897 §3, l. 36):
- `Φ` passes `T` in `𝒰_c^nd`;
- with principal unifiers `Ex_sl(Φ)` exists, under `D_c` at `{d, e, f, g}`, nothing frozen;
- every one has the two stars above, each in its own label, and passes `T`;
- the same two stars, unlabelled as GC's grouping leaves singletons, fail `T`.
The execution is under `D_c`, as VGC's counter runs it (report l. 338): under `D`,
`[+d(u), −e(b), −g(b)]`, whose `−g(b)` does not unify with `+g(a)`, would be a third class. -/
def fixtureSingletonLabels : Prop :=
  SlicedPSh singletonsLocation singletonsPhi (.unlabelled singletonsTest) ∧
    (HMGU → ∃ E, IsSlicedExecution (DualC singletonsLocation) (fun _ => False) singletonsLocation
      singletonsPhi E) ∧
    (∀ E, IsSlicedExecution (DualC singletonsLocation) (fun _ => False) singletonsLocation
        singletonsPhi E →
      E.stars.PresentationEquivalent singletonsResult ∧
      (∀ o o' : E.stars.Occurrence, E.label o.val = E.label o'.val → o = o') ∧
      SlicedPSh singletonsResultLocation E (.unlabelled singletonsTest)) ∧
    ¬ PSh singletonsResultLocation singletonsResult singletonsTest

/-! ### VGC's demonic computations: the angelic reading (VGC report ll. 110–118) -/

/-- **The test `[−p(v)] ⊎ [+q(a)]`** at `p = (0, [])` and `q = (1, [])` (calibration; ledger S1.sl;
VGC report l. 111). -/
def angelicTest : RawConstellation signature :=
  stars [[minusRay (rootSite 0) X], [plusRay (rootSite 1) (inlTerm unitTerm)]]

/-- **The angelic reading is forced by conservativity together with (B1)** (fixture; ledger S1.sl;
VGC report ll. 110–118, and repair 3, l. 323; GC report l. 172; DT/GC record 7236434619 §2, l. 76):
- *a global demonic pole changes an R_c⁺ verdict*: `η₂` and `id₂` both pass `[−p(v)] ⊎ [+q(a)]`
  under `P_sh`, but `η₂`'s one class also holds a saturated diagram that is not correct (alternative
  `b`), while every saturated diagram of `id₂`'s is correct; so a pole that asks every active
  alternative to succeed fails `η₂` and passes `id₂`, which `≃_c` identifies (VGC l. 114: "So η₂ ≄
  id₂, which breaks the η-id law");
- *a demonic reading of labelled bundles alone breaks (B1)*: with principal unifiers an `Ex_sl` of
  `[−c(v)] ⊎ K ⊎ η₂` exists, and every one, the labelled bundle `{[−q(a)], [−q(b)]}`, passes
  `[+q(a)]`, its one class holding an incorrect saturated diagram through the labelled bundle; the
  unexecuted union passes `[+q(a)]` too, and its incorrect diagram goes through `η₂`'s inferred
  split, which such a reading leaves angelic (VGC l. 116: "Ex_sl(v⊎K⊎η₂) = {[−q(a)], [−q(b)]}_L
  fails [+q(a)] demonically; the unexecuted union passes it").
The demonic readings themselves are not defined: the fixture states the facts that decide them. The
existence clause is direct (the review of #508, item 5), as `slicedPointApplicationExecutions`
states it in general. -/
def fixtureAngelicReading : Prop :=
  (PSh (locIO two two) eta2 angelicTest ∧ PSh (locIO two two) idArrow angelicTest ∧
      (∃ δ ε : PairDiagram (locIO two two) eta2 angelicTest, δ.Saturated ∧ ¬ δ.Correct ∧
        ε.CorrectSaturated ∧ ShadowEquiv (locIO two two) eta2 angelicTest δ ε) ∧
      ∀ δ : PairDiagram (locIO two two) idArrow angelicTest, δ.Saturated → δ.Correct) ∧
    (HMGU → ∃ E, SlicedWiredCutExecution pointCutLocation (.negAtom 0) (2, []) (0, [])
      (.unlabelled genericPointTwo) (.unlabelled eta2) E) ∧
    (∀ E, SlicedWiredCutExecution pointCutLocation (.negAtom 0) (2, []) (0, [])
        (.unlabelled genericPointTwo) (.unlabelled eta2) E →
      SlicedPSh (Location.single (rootSite 1) two) E
        (.unlabelled (consumer (rootSite 1) (inlTerm unitTerm))) ∧
      ∃ δ ε : LinkDiagram (pairUnion E.stars (consumer (rootSite 1) (inlTerm unitTerm)))
          (DualC (Location.single (rootSite 1) two)),
        δ.Saturated ∧ ¬ δ.Correct ∧ ε.CorrectSaturated ∧
        SlicedShadowEquiv (pairUnion E.stars (consumer (rootSite 1) (inlTerm unitTerm)))
          (DualC (Location.single (rootSite 1) two))
          (PairBundle (Location.single (rootSite 1) two) E
            (.unlabelled (consumer (rootSite 1) (inlTerm unitTerm)))) δ ε) ∧
    PSh pointCutLocation eta2 ((genericPointTwo.disjointUnion pointWire).disjointUnion
      (consumer (rootSite 1) (inlTerm unitTerm)))

/-! ### R11's counts, R9's correlated points, R7's labelled unit and the boundary (Q) -/

/-- **`|Hom(1, 2)| = 3` and `|Hom(1, 2 × 2)| = 15` in `M^sl`** (fixture; ledger G1.comp; GC report
l. 250: "|Hom(1, 2×2)| = 15, while |Hom(1, 2)|² = 9"; VGC report l. 220, "15 ≠ 3² = 9"; GC report
l. 256, hom-set sizes "equal to (2^|B|−1)^|A|"): the members of `⊢ 1^⊥, 2` in `𝒰_c^nd` fall into
exactly `3` classes under `≃`, and those of `⊢ 1^⊥, 2 × 2` into exactly `15`, the instances `n = 2`
and `n = 4` of `slicedHomFromOneCount`. So `2 × 2` is no product of `2` and `2` in `M^sl`, since
`15 ≠ 3²`; that no object at all is one rests on the general count, `2ⁿ − 1 = 9` having no natural
solution (`slicedNoProductTwoTwo`; the review of #508, item 4). -/
def fixtureHomCounts : Prop :=
  ClassCount (SlicedArrow .one two) (SlicedEquiv (arrowLocation (arrowTyping .one two) 0 1)) 3 ∧
    ClassCount (SlicedArrow .one (.prod two two))
      (SlicedEquiv (arrowLocation (arrowTyping .one (.prod two two)) 0 1)) 15

/-- **The labelled bundle `{[−ℓ(pair(a, a))], [−ℓ(pair(b, b))]}`** at `ℓ = (1, [])` (calibration;
ledger G1.rel; GC report l. 221, "the bundle {aa, bb}"). -/
def diagonalBundle : SlicedConstellation where
  stars := stars [[minusRay (rootSite 1) (pairTerm (inlTerm unitTerm) (inlTerm unitTerm))],
    [minusRay (rootSite 1) (pairTerm (inrTerm unitTerm) (inrTerm unitTerm))]]
  label _ := some 0

/-- **Correlated points** (fixture; ledger G1.rel; GC report l. 221: "[+ℓ(pair(a,b))]: pair(v,v)
fails, pair(v,w) passes, the bundle {aa, bb} fails"; GC report l. 220, "3,000 tests on equal unions:
0 separations"): at `{ℓ : 2 × 2}`, against `[+ℓ(pair(a, b))]`, `pair(v, v)` fails, `pair(v, w)`
passes and the bundle `{aa, bb}` fails; and `pair(v, v)` is `≃` to that bundle, both with the values
`{aa, bb}`. -/
def fixturePairVV : Prop :=
  ¬ SlicedPSh (Location.single (rootSite 1) (.prod two two))
      (.unlabelled (point (rootSite 1) (pairTerm X X)))
      (.unlabelled (consumer (rootSite 1) (pairTerm (inlTerm unitTerm) (inrTerm unitTerm)))) ∧
    SlicedPSh (Location.single (rootSite 1) (.prod two two))
      (.unlabelled (point (rootSite 1) (pairTerm X varY)))
      (.unlabelled (consumer (rootSite 1) (pairTerm (inlTerm unitTerm) (inrTerm unitTerm)))) ∧
    ¬ SlicedPSh (Location.single (rootSite 1) (.prod two two)) diagonalBundle
      (.unlabelled (consumer (rootSite 1) (pairTerm (inlTerm unitTerm) (inrTerm unitTerm)))) ∧
    SlicedEquiv (Location.single (rootSite 1) (.prod two two))
      (.unlabelled (point (rootSite 1) (pairTerm X X))) diagonalBundle

/-- **`η₂ ∘ id` is the labelled `η₂`** (fixture; ledger G1.comp; VGC report l. 147: "If f is an
inferred split, f∘id returns it labelled; for example η₂∘id is the labelled η₂. So units hold on the
nose only under GC's ~ps, and strictly only up to relabelling"): with principal unifiers the
composite exists, and every one has `η₂`'s stars in one labelled bundle, `~ps` to `η₂` up to
relabelling, where `η₂` is an inferred split. -/
def fixtureUnitRelabelled : Prop :=
  (HMGU → ∃ E, SlicedCompositeExecution two two two (.unlabelled idArrow) (.unlabelled eta2) E) ∧
    ∀ E, SlicedCompositeExecution two two two (.unlabelled idArrow) (.unlabelled eta2) E →
      E.stars.PresentationEquivalent eta2 ∧
      (∃ lab, ∀ o : E.stars.Occurrence, E.label o.val = some lab) ∧
      PresentationUpToRelabelling (locIO two two) E (.unlabelled eta2)

/-- **The constant `[+p(⋆), −q(a)] : 1 → 2`** (calibration; ledger G1.comp): (Q)'s `f`, its mirror's
`g`, and HD3d's `f`. A duplicate, in content, of `CaseTyped.calConstInl`
(`CaseTyped.ProvenanceCalibration`), written star by star. -/
def assocFirst : RawConstellation signature :=
  stars [[plusRay (rootSite 0) unitTerm, minusRay (rootSite 1) (inlTerm unitTerm)]]

/-- **The partial `[+p(b), −q(⋆)] : 2 → 1`**, defined at `b` only (calibration; ledger G1.comp):
(Q)'s `g` and its mirror's `h`. -/
def assocSecond : RawConstellation signature :=
  stars [[plusRay (rootSite 0) (inrTerm unitTerm), minusRay (rootSite 1) unitTerm]]

/-- **`!₁ = [+p(x), −q(⋆)] : 1 → 1`** (calibration; ledger G1.comp): (Q)'s `h` and its mirror's
`f`. -/
def assocThird : RawConstellation signature :=
  stars [[plusRay (rootSite 0) X, minusRay (rootSite 1) unitTerm]]

/-- **(Q) and its mirror: associativity needs both intermediate composites nonempty** (fixture;
ledger G1.comp; VGC report l. 264: "(Q), associativity breaking without a dead object [verified:
you, by hand only]: if R_g∘R_f = ∅, then (h∘g)∘f = ∅, while h∘(g∘f) = h∘∅ ≄ ∅ (TFa's G7)"; GC report
ll. 42–43, 273; the review of #508, item 1: "keep both intermediate relations nonempty, and add the
symmetric empty-right-intermediate counterexample"), at their smallest, with single-leaf candidates.
- *Empty left intermediate*: `f = [+p(⋆), −q(a)] : 1 → 2`, `g = [+p(b), −q(⋆)] : 2 → 1` and
  `h = !₁`. `g ∘ f` is empty, so is `(h ∘ g) ∘ f`, while `h ∘ (g ∘ f) = h ∘ ∅` has a star, the
  wire's cut ray frozen.
- *Empty right intermediate*: `f = !₁`, `g = [+p(⋆), −q(a)] : 1 → 2` and `h = [+p(b), −q(⋆)]`.
  `h ∘ g` is empty, and so is `h ∘ (g ∘ f)`, while `(h ∘ g) ∘ f = ∅ ∘ f` has a star, again a frozen
  cut ray.
With principal unifiers the composites exist, and for every choice of them the two bracketings are
not `~ps` up to relabelling. So GC's associativity for all single-leaf candidates (report l. 179) is
false, and `slicedCompositionAssoc` asks both `R_g ∘ R_f` and `R_h ∘ R_g` nonempty: totality is
sufficient, not necessary. The instances are this specification's; the case is VGC's. Renamed after
the review of #508 (item 1) from `fixtureAssociativityNeedsTotality`. -/
def fixtureAssociativityNeedsNonemptyIntermediates : Prop :=
  ((HMGU → ∃ E₁ E₂ E₃ E₄,
      SlicedCompositeExecution .one two .one (.unlabelled assocFirst) (.unlabelled assocSecond) E₁ ∧
      SlicedCompositeExecution (S := genSignature) .one .one .one E₁ (.unlabelled assocThird) E₂ ∧
      SlicedCompositeExecution two .one .one (.unlabelled assocSecond) (.unlabelled assocThird) E₃ ∧
      SlicedCompositeExecution .one two .one (.unlabelled assocFirst) E₃ E₄) ∧
    ∀ E₁ E₂ E₃ E₄,
      SlicedCompositeExecution .one two .one (.unlabelled assocFirst) (.unlabelled assocSecond) E₁ →
      SlicedCompositeExecution (S := genSignature) .one .one .one E₁ (.unlabelled assocThird) E₂ →
      SlicedCompositeExecution two .one .one (.unlabelled assocSecond) (.unlabelled assocThird) E₃ →
      SlicedCompositeExecution .one two .one (.unlabelled assocFirst) E₃ E₄ →
      (∀ k, E₁.stars k = none) ∧ (∃ k, (E₂.stars k).isSome) ∧ (∀ k, E₄.stars k = none) ∧
      ¬ PresentationUpToRelabelling (locIO (S := genSignature) .one .one) E₂ E₄) ∧
  ((HMGU → ∃ E₁ E₂ E₃ E₄,
      SlicedCompositeExecution .one .one two (.unlabelled assocThird) (.unlabelled assocFirst) E₁ ∧
      SlicedCompositeExecution .one two .one E₁ (.unlabelled assocSecond) E₂ ∧
      SlicedCompositeExecution .one two .one (.unlabelled assocFirst) (.unlabelled assocSecond) E₃ ∧
      SlicedCompositeExecution (S := genSignature) .one .one .one (.unlabelled assocThird) E₃ E₄) ∧
    ∀ E₁ E₂ E₃ E₄,
      SlicedCompositeExecution .one .one two (.unlabelled assocThird) (.unlabelled assocFirst) E₁ →
      SlicedCompositeExecution .one two .one E₁ (.unlabelled assocSecond) E₂ →
      SlicedCompositeExecution .one two .one (.unlabelled assocFirst) (.unlabelled assocSecond) E₃ →
      SlicedCompositeExecution (S := genSignature) .one .one .one (.unlabelled assocThird) E₃ E₄ →
      (∃ k, (E₁.stars k).isSome) ∧ (∀ k, E₃.stars k = none) ∧ (∀ k, E₂.stars k = none) ∧
      (∃ k, (E₄.stars k).isSome) ∧
      ¬ PresentationUpToRelabelling (locIO (S := genSignature) .one .one) E₂ E₄)

/-! ### The closure principle regroups a test with a factor (the review of #508, P1) -/

/-- **Every atom of sort `1`** (calibration; ledger G1.comp): the typing of the review's
counterexample, `A = B = C = 1`, at the atoms `a = 0`, `b = 1` and `c = 2`. -/
def unitTyping : Nat → Option (CaseSort genSignature.Base) := fun _ => some .one

/-- **The one-star test `[+p(⋆), +q(⋆)]`** at `p = (0, [])` and `q = (1, [])` (calibration; ledger
G1.comp; the review of #508, P1: "Let the unlabelled interface test T be ONE star
[+p(⋆),+q(⋆)]"). -/
def regroupingTest : RawConstellation signature :=
  stars [[plusRay (rootSite 0) unitTerm, plusRay (rootSite 1) unitTerm]]

/-- **The closure principle for arrows fails at a test that joins a factor's inferred split**
(fixture; ledger G1.comp; the review of #508, P1, a hand counterexample from the definitions), the
instance of GC's (B2) at `A = B = C = 1` with `f = g` the unlabelled identity `[+p(x), −q(x)]`
(`idArrow`) and the one-star test `T = [+p(⋆), +q(⋆)]`:
- the identity is a member of `⊢ 1^⊥, 1` in `𝒰_c^nd` at both atom pairs; `T` is a test of `𝒰_c^nd`
  at `{p : 1, q : 1}`, typed, finite and with no internal link, both its rays being `+`; and with
  principal unifiers the identity's composite with itself exists;
- for every choice of relocations of the composite, `f` passes `K ⊎ g ⊎ T`, one correct saturated
  path, `f`'s and `T`'s `+p` rays having no partner; `g` fails `f ⊎ K ⊎ T`, where `f` and `T` are
  unlabelled with a `+p` ray on one side, so that R_c infers a split at `p` whose guards `x` and `⋆`
  unify; so `T` is not compatible with the cut (`ClosureCompatible`); and every composite by
  `Ex_sl`, one labelled arrow star, passes `T`.
So the equivalences of GC's (B2), for every test of `𝒰_c^nd`, give true ↔ false ↔ true. The
obstruction is acyclic and all typed, with no pad and no empty object, so C1 does not bear on it;
`slicedClosureForArrows` is stated for the compatible tests. -/
def fixtureClosureRegrouping : Prop :=
  slicedArrowSequent unitTyping 0 1 (.unlabelled idArrow) ∧
    slicedArrowSequent unitTyping 1 2 (.unlabelled idArrow) ∧
    SlicedTestUniverse (arrowLocation unitTyping 0 2) (.unlabelled regroupingTest) ∧
    (HMGU → ∃ E, SlicedCompositeExecution (S := genSignature) .one .one .one
      (.unlabelled idArrow) (.unlabelled idArrow) E) ∧
    ∀ ρ₀ ρ₁ : SiteRelocation, CompositeRelocations ρ₀ ρ₁ →
      SlicedPSh (cutLocation (S := genSignature) .one .one .one)
          ((SlicedConstellation.unlabelled idArrow).relocate ρ₀)
          (((SlicedConstellation.unlabelled obstructionWire).union
            ((SlicedConstellation.unlabelled idArrow).relocate ρ₁)).union
            (.unlabelled regroupingTest)) ∧
        ¬ SlicedPSh (cutLocation (S := genSignature) .one .one .one)
          ((SlicedConstellation.unlabelled idArrow).relocate ρ₁)
          ((((SlicedConstellation.unlabelled idArrow).relocate ρ₀).union
            (.unlabelled obstructionWire)).union (.unlabelled regroupingTest)) ∧
        ¬ ClosureCompatible (cutLocation (S := genSignature) .one .one .one)
          ((SlicedConstellation.unlabelled idArrow).relocate ρ₀)
          ((SlicedConstellation.unlabelled idArrow).relocate ρ₁)
          (.unlabelled obstructionWire) (.unlabelled regroupingTest) ∧
        ∀ E, SlicedWiredCutExecution (cutLocation (S := genSignature) .one .one .one)
            (.negAtom 0) (2, []) (3, []) ((SlicedConstellation.unlabelled idArrow).relocate ρ₀)
            ((SlicedConstellation.unlabelled idArrow).relocate ρ₁) E →
          SlicedPSh (arrowLocation unitTyping 0 2) E (.unlabelled regroupingTest)

/-- **The one-star test `[+p(⋆), +q(pair(a, b))]`** at `{p : 1, q : 2 × 2}` (calibration; ledger
G1.comp; the review of #508, P1: "use the single unlabelled T=[+p(⋆),+q(pair(a,b))] at
obstructionInterface"). -/
def nonLocatedRegroupingTest : RawConstellation signature :=
  stars [[plusRay (rootSite 0) unitTerm,
    plusRay (rootSite 1) (pairTerm (inlTerm unitTerm) (inrTerm unitTerm))]]

/-- **R12's non-located escape fails at a test that joins `f`'s inferred split** (fixture; ledger
G1.comp; the review of #508, P1, a hand counterexample from the definitions: "On h vs T, the
internal k-split has the disjoint … alternatives ab and ba as written in h; the q test selects ab,
the extra +p port is free; one correct shadow class. On g′ vs f⊎K⊎T, f and T share the side and
form an invalid inferred split at p (unifiable guards, unequal profiles)"):
- `T = [+p(⋆), +q(pair(a, b))]` is an interface test at `{p : 1, q : 2 × 2}`;
- VGC's `h` passes `T`;
- `g′` fails `f ⊎ K ⊎ T`;
- the regrouping of `T` with `f ⊎ K` does not keep the inferred splits.
So `nonLocatedCompositeClosure` for every interface test is false; it is stated for the tests that
keep them. -/
def fixtureNonLocatedRegrouping : Prop :=
  TestUniverse obstructionInterface nonLocatedRegroupingTest ∧
    PSh nonLocatedLocation nonLocatedComposite nonLocatedRegroupingTest ∧
    ¬ PSh obstructionCut obstructionSecond
      ((obstructionFirst.disjointUnion obstructionWire).disjointUnion nonLocatedRegroupingTest) ∧
    ¬ KeepsInferredSplits obstructionCut
      ((SlicedConstellation.unlabelled obstructionFirst).union (.unlabelled obstructionWire))
      (.unlabelled nonLocatedRegroupingTest)

/-! ### Relabelling at an R00 site (the review of #508, item 3) -/

/-- **A2's star, all in one label** (calibration; ledger G1.eqc): the base's `a2Star`
`[+i(u), −y(l), −y(r)]`, `i = (0, [])` of sort `B` and `y = (1, [])` an R00 site, as a labelled
singleton. -/
def a2Labelled : SlicedConstellation where
  stars := a2Star
  label _ := some 0

/-- **At an R00 site, relabelling changes a verdict** (fixture; ledger G1.eqc; VH's A2, VH report
ll. 64–66, the base's `Fixtures.fixtureA2`: "in the refinement both `−y` rays fall into one bundle
with two skeleton partners, so H3_c fails"; the review of #508, item 3: "do not assume it
globally"): A2's star, unlabelled and as a labelled singleton, are both shaped and `~ps` up to
relabelling at `{i : B, y}`; the unlabelled star passes A2's test `[−i(â)] ⊎ [+y(l)] ⊎ [+y(r)]`,
a test of `𝒰_c^nd`, and the labelled one fails it. Labelled, its two `−y` rays share the key
`(bundle, y, −)`, and their partners `+y(l)` and `+y(r)` lie in two stars, against H3_c's clause
(ii); `D_c` links `−y(l)` to `+y(l)` alone, `y` being an R00 site. So
`slicedRelabellingInvariance` is stated where every site is case-typed. -/
def fixtureRelabellingAtR00Site : Prop :=
  SlicedShape locBR00 (.unlabelled a2Star) ∧ SlicedShape locBR00 a2Labelled ∧
    PresentationUpToRelabelling locBR00 (.unlabelled a2Star) a2Labelled ∧
    SlicedTestUniverse locBR00 (.unlabelled a2Test) ∧
    SlicedPSh locBR00 (.unlabelled a2Star) (.unlabelled a2Test) ∧
    ¬ SlicedPSh locBR00 a2Labelled (.unlabelled a2Test)

/-! ### The H-track's regressions, with labelled multiplicities (the review of #508, decision 5)

HD3d's intermediate and HD4a's repeated guards (#58 comments 7327598315 and 7327782545), checked in
R_c⁺ by `CaseTyped.ProvenanceCalibration` (#501) and `CaseTyped.ContextCalibration` (#502), read in
E-sl. The review of #508, item 5: "HD3d and ctxRepeat should compare labelled multiplicities, not
infer occurrence uniqueness from the relational quotient. E-sl deliberately admits overlapping
guards; don't use ContextOK as a requirement on all members." So the stars that admit an input are
counted by their occurrences (`SlicedAdmitsInput`), never through `≃` or a relation. -/

/-- **HD3d's `g = [+i(a), −o(a)] ⊎ [+i(b), −o(v)]` at `2 → 2`, `v : 2` fresh** (calibration; ledger
G1.comp; HD3d, #58 comment 7327598315: "g:2→2 has stars [ +i(a), −o(a) ] and [ +i(b), −o(v) ] for
fresh v:2"). A duplicate, in content, of `CaseTyped.calSplitFresh`
(`CaseTyped.ProvenanceCalibration`), written star by star: that module is a calibration module,
which this one does not import. -/
def hd3dSplitFresh : RawConstellation signature :=
  stars [[plusRay (rootSite 0) (inlTerm unitTerm), minusRay (rootSite 1) (inlTerm unitTerm)],
    [plusRay (rootSite 0) (inrTerm unitTerm), minusRay (rootSite 1) varY]]

/-- **HD3d's `h = [+i(a), −o(⋆)] ⊎ [+i(b), −o(⋆)]` at `2 → 1`, its guards closed** (calibration;
ledger G1.comp; HD3d: "h:2→1 has two CLOSED guard stars [ +i(a), −o(⋆) ], [ +i(b), −o(⋆) ]"). A
duplicate, in content, of `CaseTyped.calCollapseSplit` (`CaseTyped.ProvenanceCalibration`), written
star by star. -/
def hd3dCollapseSplit : RawConstellation signature :=
  stars [[plusRay (rootSite 0) (inlTerm unitTerm), minusRay (rootSite 1) unitTerm],
    [plusRay (rootSite 0) (inrTerm unitTerm), minusRay (rootSite 1) unitTerm]]

/-- **HD3d's intermediate `h ∘ g` is an arrow of `M^sl`, with its multiplicities** (fixture; ledger
G1.comp; HD3d, #58 comment 7327598315, l. 33: "This is failure of closure of an intermediate domain,
NOT a proof that raw execution cannot continue"; R_c⁺'s case in `CaseTyped.ProvenanceCalibration`
(#501): three occurrences, through `(g_a, h_a)`, `(g_b, h_a)` and `(g_b, h_b)`, two of them with
the guard `b`, neither R_c-shaped nor a member). With principal unifiers an `Ex_sl` of `g` then
`h` exists, and every one
- has exactly three stars, each admitting `a` or `b`: exactly one admits `a` and exactly two admit
  `b`, all in one label;
- is an arrow `2 → 1` of `M^sl`, `≃` to `h`, whose stars admit each value once: `≃` forgets the
  multiplicities, which the first clause keeps;
- has, after `f = [+i(⋆), −o(a)]`, an `Ex_sl` under principal unifiers, and every one has one star
  and the relation `{(⋆, ⋆)}`: HD3d's raw continuation, which R_c⁺ does not reach (its composition
  lemmas need an R_c-shaped second factor), lies in E-sl's domain.
`f` is `assocFirst`. -/
def fixtureHD3dIntermediate : Prop :=
  (HMGU → ∃ E, SlicedCompositeExecution two two .one (.unlabelled hd3dSplitFresh)
      (.unlabelled hd3dCollapseSplit) E) ∧
    ∀ E, SlicedCompositeExecution two two .one (.unlabelled hd3dSplitFresh)
        (.unlabelled hd3dCollapseSplit) E →
      (∃ o₁ o₂ o₃ : E.stars.Occurrence, o₁ ≠ o₂ ∧ o₁ ≠ o₃ ∧ o₂ ≠ o₃ ∧
        ∀ o, o = o₁ ∨ o = o₂ ∨ o = o₃) ∧
      (∀ o : E.stars.Occurrence,
        SlicedAdmitsInput genSignature (locIO two .one) (rootSite 0) E (inlTerm unitTerm) o.val ∨
          SlicedAdmitsInput genSignature (locIO two .one) (rootSite 0) E (inrTerm unitTerm) o.val) ∧
      (∃ o : E.stars.Occurrence, ∀ o',
        SlicedAdmitsInput genSignature (locIO two .one) (rootSite 0) E (inlTerm unitTerm) o'.val ↔
          o' = o) ∧
      (∃ o₁ o₂ : E.stars.Occurrence, o₁ ≠ o₂ ∧ ∀ o,
        SlicedAdmitsInput genSignature (locIO two .one) (rootSite 0) E (inrTerm unitTerm) o.val ↔
          o = o₁ ∨ o = o₂) ∧
      (∃ lab, ∀ o : E.stars.Occurrence, E.label o.val = some lab) ∧
      SlicedArrow two .one E ∧ SlicedEquiv (locIO two .one) E (.unlabelled hd3dCollapseSplit) ∧
      (HMGU → ∃ E₂, SlicedCompositeExecution .one two .one (.unlabelled assocFirst) E E₂) ∧
      ∀ E₂, SlicedCompositeExecution .one two .one (.unlabelled assocFirst) E E₂ →
        (∃ o : E₂.stars.Occurrence, ∀ o', o' = o) ∧
        ∀ x y, ArrowRel genSignature (locIO (S := genSignature) .one .one) (rootSite 0)
          (rootSite 1) E₂.stars x y ↔ x = unitTerm ∧ y = unitTerm

/-- **HD4a's `M_b = {a → ⋆, b → ⋆, b → ⋆}` at `2 → 1`** (calibration; ledger G1.eqc; HD4a, #58
comment 7327782545; HD3d's intermediate, 7327598315): the guard `b = inr ⋆` repeated. A duplicate,
in content, of `CaseTyped.ctxRepeatB` (`CaseTyped.ContextCalibration`), written star by star. -/
def repeatB : RawConstellation signature :=
  stars [[plusRay (rootSite 0) (inlTerm unitTerm), minusRay (rootSite 1) unitTerm],
    [plusRay (rootSite 0) (inrTerm unitTerm), minusRay (rootSite 1) unitTerm],
    [plusRay (rootSite 0) (inrTerm unitTerm), minusRay (rootSite 1) unitTerm]]

/-- **HD4a's `M_a = {a → ⋆, a → ⋆, b → ⋆}` at `2 → 1`** (calibration; ledger G1.eqc; HD4a): the
guard `a = inl ⋆` repeated. A duplicate, in content, of `CaseTyped.ctxRepeatA`
(`CaseTyped.ContextCalibration`), written star by star. -/
def repeatA : RawConstellation signature :=
  stars [[plusRay (rootSite 0) (inlTerm unitTerm), minusRay (rootSite 1) unitTerm],
    [plusRay (rootSite 0) (inlTerm unitTerm), minusRay (rootSite 1) unitTerm],
    [plusRay (rootSite 0) (inrTerm unitTerm), minusRay (rootSite 1) unitTerm]]

/-- **`M_b` in one label** (calibration; ledger G1.eqc). -/
def repeatBLabelled : SlicedConstellation where
  stars := repeatB
  label _ := some 0

/-- **`M_a` in one label** (calibration; ledger G1.eqc). -/
def repeatALabelled : SlicedConstellation where
  stars := repeatA
  label _ := some 0

/-- **HD4a's repeated guards in E-sl: `≃` identifies what the multiplicities tell apart** (fixture;
ledger G1.eqc; HD4a, #58 comment 7327782545, l. 7: "Both are EquivC at the original location (both
fail every test), but their behavior at a differs in multiplicity"; R_c⁺'s case in
`CaseTyped.ContextCalibration` (#502), `ctxRepeat_equivC` and `ctxRepeat_admits`), at `2 → 1`:
- *unlabelled*, `M_b` and `M_a` fail every test of `𝒰_c^nd`, as in R_c⁺: their inferred splits
  repeat a guard;
- *each in one label*, they are arrows of `M^sl`, and `≃`, both with the relation `V_2 × {⋆}`;
- yet the stars that admit each value differ: at `a`, star `0` of `M_b`, and stars `0` and `1` of
  `M_a`; at `b`, stars `1` and `2` of `M_b`, and star `2` of `M_a`.
So in E-sl, as in R_c⁺, a notion that tells the multiplicities apart does not descend to `≃`; in
E-sl the two are members. -/
def fixtureRepeatMultiplicities : Prop :=
  (∀ T, ¬ SlicedPSh (locIO two .one) (.unlabelled repeatB) T) ∧
    (∀ T, ¬ SlicedPSh (locIO two .one) (.unlabelled repeatA) T) ∧
    SlicedArrow two .one repeatBLabelled ∧ SlicedArrow two .one repeatALabelled ∧
    SlicedEquiv (locIO two .one) repeatBLabelled repeatALabelled ∧
    ∀ k,
      (SlicedAdmitsInput genSignature (locIO two .one) (rootSite 0) repeatBLabelled
          (inlTerm unitTerm) k ↔ k = 0) ∧
      (SlicedAdmitsInput genSignature (locIO two .one) (rootSite 0) repeatALabelled
          (inlTerm unitTerm) k ↔ k = 0 ∨ k = 1) ∧
      (SlicedAdmitsInput genSignature (locIO two .one) (rootSite 0) repeatBLabelled
          (inrTerm unitTerm) k ↔ k = 1 ∨ k = 2) ∧
      (SlicedAdmitsInput genSignature (locIO two .one) (rootSite 0) repeatALabelled
          (inrTerm unitTerm) k ↔ k = 2)

end Fixtures

end TranscendentalSyntax.MLL.CaseTyped.Sliced
