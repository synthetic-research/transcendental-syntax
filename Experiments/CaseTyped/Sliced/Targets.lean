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
   `slicedConservativeMembers` (G1.rel) and `slicedConservativeExecution` (G1.comp).
2. *R7, composition* (GC's Theorem A, report ll. 174–190; VGC report §1.3, ll. 131–151), with R4,
   the classification it rests on (report ll. 111–116): `slicedEquivIffRel` (G1.eqc),
   `slicedCompositionExecutions`, `slicedCompositionRelation`, `slicedCompositionMembers`,
   `slicedCompositionCongr`, `slicedCompositionUnits` and `slicedCompositionAssoc` (G1.comp).
3. *R9, points* (GC's Theorem C, report ll. 211–226; VGC report §1.5, ll. 190–210):
   `slicedTypeMembers`, `slicedPointsRealised`, `slicedCoPointsCovers` and
   `slicedBiorthogonalFormula` (G1.rel), `slicedPointsEquiv` (G1.eqc), `slicedPointImage` (G1.comp).
4. *R11, `Rel_tot`, with D4* (GC's Theorem E, report ll. 241–258; VGC report §1.5, ll. 212–228):
   `slicedArrowMembersSingleLeaf` (G1.rel), `slicedArrowCategoryEquivRelTot`,
   `slicedTerminalCoproduct`, `slicedNoProductTwoTwo` and `slicedTensorRelation` (G1.comp),
   `slicedCopyLaw`, `slicedCopyLawExecutions` and `slicedComonoidMorphisms` (G1.cmor).
5. *R8, the closure principle* (GC's Theorem B, report ll. 192–209; VGC report §1.4,
   ll. 153–188): `slicedClosureAtPoints` and `slicedClosureForArrows` (G1.comp).
6. *R12, with VGC's hypothesis* (GC's Proposition P, report ll. 260–268; VGC report §1.1,
   ll. 49–97, repair 1, l. 316): `locatedCompositesObstruction` and `nonLocatedCompositeClosure`
   (G1.comp).

**The fixtures** (`Fixtures`): GC's K1, K1′, K2 and K3 (report ll. 130–143), VGC's (B*)(i), the
counterexample that makes singletons labelled (report ll. 175–181), VGC's two demonic computations
(report ll. 110–118), the hom-set counts that refute `×` as a product (report l. 250; VGC
l. 220), the correlated points against `[+ℓ(pair(a, b))]` (report l. 221), the labelled unit (VGC
report l. 147), and the boundary (Q) of associativity (GC report l. 273; VGC report l. 264).

**Where a target departs from the source's wording** (each recorded in its docstring).
- *R7's associativity* is stated where neither intermediate composite is empty. GC states it for
  all single-leaf candidates (report l. 179), but its own (Q) (report ll. 42–43, 270–273), which
  VGC verifies by hand (report l. 264), breaks it there: `Fixtures.fixtureAssociativityNeedsTotality`.
- *R12* carries VGC's hypothesis, located composites (VGC report l. 316); the non-located
  realisation is a target of its own.
- *R8's general form (B*)* is not stated: deferred, below.

**Deferred, and why.**
- *(B\*)*, GC's general closure principle (report l. 201) in VGC's repaired form (report
  ll. 319–321): it needs the components of a sliced skeleton that a test links, and GC's ground
  realisations of a component (Lemma I, report ll. 100–109), which no definition here or in the base
  provides for bundles; its proof needs the coverings of cyclic components, C1, not on main. Its two
  counterexamples are calibrated: (i) by `Fixtures.fixtureSingletonLabels`; (ii) is not stated, since
  VGC gives its component C₂ only as "a realisable component whose output is always b" (l. 186).
- *The proofs of `slicedClosureForArrows` and `nonLocatedCompositeClosure`* need C1: the first for
  cyclic tests ("The path lifts to disjoint copies in every covering", GC report l. 199), the second
  through Lemma I's cyclic case. Their statements use the pole alone, so they are stated.
- *The symmetric monoidal structure of `×`* (GC report l. 251): only `f ⊗ g`'s relation is stated
  (`slicedTensorRelation`); the associator and the symmetry would be new syntax.
- *GC's dead constellation* (R13, report ll. 270–284), which needs an internal site and is not in
  P1b's order; and GC's decorrelation clause of R9 (report l. 214), an instance-set fact with no
  sliced content.
- *The H-track's overlapping-guard constellations* (#501's HD3d intermediate, #502's ctxRepeat):
  GC and VGC do not treat them, and their constellations are in those PRs, not in the sources this
  specification reads. GC's R7 covers the shape of HD3d's intermediate, a composite with
  overlapping guards, as one labelled bundle; GC's K1 is the sources' own case of it.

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
- *Fixtures* take the sources' sites as `(0, [])`, `(1, [])`, …, in the order the sources name them,
  and the sources' variables as `X`, `Y` (`varY`) and `Z`, each with its site's sort.

**Source contract.** GC's report (reports/GC-final-report.md) and VGC's
(reports/VGC-final-report.md), read-only in the Gate 0 notes folder, with their line numbers; the
DT/GC record 7236434619 §2 (ll. 57–88), VGC's record 7237143897, the P1–P4 synthesis 7240184179
(l. 13, l. 27, §4 ll. 70–79), the review 7242246783, TFb's report (R7, ll. 165–183; R9–R12,
ll. 201–256) and record 7230026267, and VTb's record 7230968090 (§1 (d), the located universe).

**What is not claimed here.** That any target or fixture holds: they are statements for review.
That E-sl is generated: its ingredients are supplied (`CaseTyped.Sliced.Universe`,
`CaseTyped.Sliced.Execution`). Nothing beyond GC's all-typed single-leaf fragment (GC report
l. 6): generated finite types, every site case-typed, single leaves.

**Choice.** The statements that mention `Ex_sl` (`IsSlicedExecution`), the base's
`WiredCutExecution` or `CompositeExecution`, or a relocation, use `Classical.choice`; the others,
and the fixtures' constellations, use none.

**Ledger** (plan §4). Scope: sliced. Targets (kind target, lean target): items 1–6 above, under
G1.rel, G1.eqc, G1.comp and G1.cmor, each given S0.*, S1.sl, and S1.syntax, S1.wire and L.hMGU where
it reads them. Calibrations: the fixtures and their constellations. Support: `siteLocation`,
`cutLocation`, `SlicedCompositeExecution` (S1.sl), `PointValues`, `ProducerStar`,
`IsSlicedPoint`, `ConsumerStar`, `SlicedCover` (G1.rel), `TotalRelation` (G1.comp), and R12's
constellations (G1.comp). Supplied here: nothing. Generated here: nothing.

**Imports.** `CaseTyped.Sliced.Execution`, and `CaseTyped.Targets`, the base's statements, for
`rootSite`, `leafSite`, `CompositeRelocations`, `CompositeExecution`, `arrowTyping` and
`EnumeratesValues`, and its fixtures' `stars`, `plusRay`, `minusRay`, `varY`, `two`, `locIO` and
`idArrow`.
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

/-- **The location of a composite's cut** (support; ledger S1.sl): `f : A → B` relocated to `(0, [])`
and `(2, [])`, `g : B → C` to `(3, [])` and `(1, [])` (`CompositeRelocations`). -/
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
sets. -/
def PointValues (L : Location S) (ℓ : StableSite) (a : SlicedConstellation)
    (v : Term signature) : Prop :=
  ∃ k s Γ, a.stars k = some s ∧ (∀ j, RayTyped S L Γ (s.2 j)) ∧
    ∃ p t, s.2 p = LocalisedStellar.siteRay false ℓ t ∧ InstanceSet S Γ t v

/-- **`s` is the producer `[−ℓ(t)]`, up to pads** (support; ledger G1.rel; VGC report l. 206, "single
point stars and labelled bundles of one-ray producers"): one `−` ray at `ℓ` with the payload `t`,
and every other ray plain. -/
def ProducerStar (ℓ : StableSite) (s : RawStar signature) (t : Term signature) : Prop :=
  ∃ p, s.2 p = LocalisedStellar.siteRay false ℓ t ∧ ∀ j, j ≠ p → PlainTerm (s.2 j)

/-- **`a` is a point of `𝒰_c^nd` at `ℓ`, in shape** (support; ledger G1.rel; VGC report l. 206: "The
members of τ are single point stars and labelled bundles of one-ray producers"; GC report l. 193, "a
typed point a (a star or a labelled bundle)"): a star, every star a producer at `ℓ` up to pads, and
one skeleton vertex: one unlabelled star, or all of one label. -/
def IsSlicedPoint (ℓ : StableSite) (a : SlicedConstellation) : Prop :=
  (∃ k, (a.stars k).isSome) ∧ (∀ k : a.stars.Occurrence, ∃ t, ProducerStar ℓ (a.stars.starAt k) t) ∧
    (((∀ k k' : a.stars.Occurrence, k = k') ∧ ∀ k, a.label k = none) ∨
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
  oneVertex : ((∀ k, T.label k = none) ∧ SplitsWellShaped (Location.single ℓ τ) T.stars) ∨
    ∃ lab, ∀ k : T.stars.Occurrence, T.label k.val = some lab
  /-- The guards cover `V_τ`. -/
  covers : ∀ v, IsValue S τ v → ∃ k s Γ g, T.stars k = some s ∧
    (∀ j, RayTyped S (Location.single ℓ τ) Γ (s.2 j)) ∧ ConsumerStar ℓ s g ∧ InstanceSet S Γ g v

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
l. 232: "≃ restricted to R_c-shaped arrows equals ≃_c (R4 in both regimes)"; VGC report ll. 236–237):
two non-empty R_c-shaped candidates between generated types, unlabelled, pass the same tests of
`𝒰_c^nd` exactly when they pass the same tests of R_c⁺. Both are equality of the relations `R_f`, by
`slicedEquivIffRel` here and `equivCIffRel` in the base. -/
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
regimes; with `slicedConservativeEquivC`, so are their classes, and `M_c^gen` and `M_c^gen ≃
FinSet_{≠∅}` are unchanged (GC report l. 232). -/
def slicedConservativeMembers : Prop :=
  ∀ (κ : Nat → Option (CaseSort genSignature.Base)) (a b : Nat) (A B : CaseSort genSignature.Base),
    κ a = some A → κ b = some B → ∀ f, RcShaped κ (arrowPlacement a b) f →
      (slicedArrowSequent κ a b (.unlabelled f) ↔
        ExhaustiveAt genSignature (arrowLocation κ a b) (rootSite 0) A f)

/-- **`Ex_sl = Ex` on determinate arrows, up to relabelling** (target; ledger G1.comp, the synthesis's
"composition into Rel_tot^{fin,≠∅}", whose restriction to `M_c^gen` this is; GC's R10, report l. 231:
"For f determinate and g admissible, Ex_sl's single bundle is R_c's inferred split of Ex (T3(b))";
VGC report l. 234 and repair 4, l. 324: "up to relabelling"): for case-defined `f : A → B` and
`g : B → C`, every composite by `Ex_sl` of the unlabelled arrows is, its labels forgotten, a
composite by the base's execution (`CompositeExecution`), and is `~ps` up to relabelling to its
unlabelled stars: its one labelled bundle is R_c's inferred split, or its one star. -/
def slicedConservativeExecution : Prop :=
  ∀ (κ : Nat → Option (CaseSort genSignature.Base)) (a b c : Nat)
    (A B C : CaseSort genSignature.Base), κ a = some A → κ b = some B → κ c = some C →
    ∀ f g, CaseArrow κ a b f → CaseArrow κ b c g →
      ∀ E, SlicedCompositeExecution A B C (.unlabelled f) (.unlabelled g) E →
        CompositeExecution 0 f g E.stars ∧
          PresentationUpToRelabelling (arrowLocation κ a c) E (.unlabelled E.stars)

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
        (∀ o : E.stars.Occurrence, ∃ π t, IsArrowStar (rootSite 0) (rootSite 1) (E.stars.starAt o) π t) ∧
        (∃ lab, ∀ o : E.stars.Occurrence, E.label o.val = some lab) ∧
        ∀ x z, ArrowRel genSignature (arrowLocation κ a c) (rootSite 0) (rootSite 1) E.stars x z ↔
          ∃ y, ArrowRel genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) f.stars x y ∧
            ArrowRel genSignature (arrowLocation κ b c) (rootSite 0) (rootSite 1) g.stars y z

/-- **R7, members compose to members** (target; ledger G1.comp; GC report l. 180; VGC report
l. 151, "Total relations; 480/480 tests"; VGC record 7237143897 §1, "Members compose to members"):
for members `f : A → B` and `g : B → C` of the arrows' sequents in `𝒰_c^nd`, between generated types,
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
empty constellation leaves the wire's cut ray, frozen, so `h ∘ ∅` has a star.
`Fixtures.fixtureAssociativityNeedsTotality` is that counterexample at `1 → 2 → 1 → 1`. Members,
whose relations are total at inhabited types, meet the hypothesis. -/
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
      ∀ E, SlicedWiredCutExecution (siteLocation [(rootSite 2, A), (rootSite 0, A), (rootSite 1, B)])
          (.negAtom a) (2, []) (0, []) pt f E →
        ∀ v, PointValues genSignature (Location.single (rootSite 1) B) (rootSite 1) E v ↔
          ∃ x, PointValues genSignature (Location.single (rootSite 2) A) (rootSite 2) pt x ∧
            ArrowRel genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) f.stars x v

end TranscendentalSyntax.MLL.CaseTyped.Sliced
