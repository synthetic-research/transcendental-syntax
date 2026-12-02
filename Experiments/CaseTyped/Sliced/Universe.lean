import Experiments.CaseTyped.Execution

/-!
# E-sl: sliced constellations, labelled bundles, the universe `𝒰_c^nd` and its pole

The sliced extension E-sl of R_c⁺ (P1b of #58, C3) is an experimental alternative in the
blueprint's sense (role X): semantics that the sources do not define, not ES2022 as printed; (c)
stays the established reconstruction in the main library. It is GC's construction C2, as VGC
repairs it, supplied and stated as such (DT/GC record 7236434619 §2, "The construction (C2),
supplied and stated as such"; the plan, issuecomment-7284732686, §1.3, the row E-sl). This module
carries its universe; `CaseTyped.Sliced.Execution` carries `Ex_sl` and `~ps` up to relabelling.
Definitions only: nothing is proved here.

**What it defines.**
- *Sliced constellations* (`SlicedConstellation`): stars with a partial labelling, "A label class
  is a bundle" (GC report l. 157). An unlabelled constellation is one of R_c⁺'s
  (`SlicedConstellation.unlabelled`).
- *Label hygiene* (`SlicedConstellation.union`): "Labels are local names, so they must be renamed
  apart when constellations are combined on one side. This is supplied and not stated; gcx uses a
  global counter" (VGC report l. 103). The union renames them apart by parity, as `⊎` interleaves
  the stars.
- *The bundles of one side* (`SliceBundle`, `SlicedConstellation.InBundle`): a label class, or one
  of R_c's inferred splits, which "Unlabelled stars keep … with all of R_c's conditions" (GC
  report l. 160): a split is inferred among the side's unlabelled stars only.
- *The relaxed shape* (`SlicedShape`): "A labelled bundle needs only a uniform multiset of (site,
  sign). Its guards may overlap ("nondeterministic splits"), and it may hold producers" (GC report
  l. 159); the inferred splits keep B10's shape.
- *Unions that keep their constituents' inferred splits* (`KeepsInferredSplits`), the
  compatible-partition contract of the review of #508 (P1, option (i)): label hygiene keeps label
  classes apart, but a union, being one side, can form or merge inferred splits.
- *Shadows over bundles*, for any constellation, link relation and bundle relation, so that the
  pole and `Ex_sl`'s grouping read one definition: the skeleton keys (`SlicedKey`, `SlicedKeyOf`),
  the vertex and end labels (`SlicedVertex`, `SlicedVertexOf`, `SlicedEndOf`), the isomorphisms of
  trace shadows (`SlicedShadowIso`, `SlicedShadowEquiv`) and their classes
  (`SlicedShadowClassCount`). With no label they are the base's (plan §1.2), a bundle `(side, d)`
  for the base's `.alt side d`; that this changes no verdict is the target
  `slicedConservativeVerdicts`.
- *`𝒰_c^nd` and its pole*: the bundles of a pair, per side (`PairBundle`); H3_c "applied on the
  skeleton of labelled and inferred bundles" (GC report l. 161; `SlicedH3c`); the pair's universe
  (`SlicedPairUniverseCore`, `SlicedPairUniverse`); and the pole, "P_sh, unchanged" (GC report
  l. 162; VGC report l. 22: "Same definition; shadows now also come from labelled bundles"):
  `SlicedPSh`.
- *The larger test class behind `≃`* (VGC report l. 125; GC report l. 7): the interface tests of
  `𝒰_c^nd`, labelled bundles allowed (`SlicedTestUniverse`), the members' universe
  (`SlicedMemberUniverse`), and `≃`, verdict equality against them (`SlicedEquiv`).
- *Types and the arrows' sequent in `𝒰_c^nd`* ("types and sequents gain labelled bundles of points
  and nondeterministic splits", GC report l. 169; VGC report l. 125: "the larger test class behind
  ≃, hence S^nd and membership in 𝒰_c^nd"): the negations by role (`slicedTestsOf`,
  `slicedMembersOf`), the types (`slicedCaseType`, `slicedCoPoints`), R00's sequent convention
  transported at a literal (`slicedPosLiteral`, `slicedNegLiteral`), and the members of
  `⊢ A^⊥, B` (`slicedArrowTests`, `slicedArrowSequent`).
- *Single-leaf candidates* (`SlicedCandidate`): "one vertex with ports (p,+), (q,−): a free star,
  an inferred split, or a labelled bundle" (GC report l. 112), the domain of GC's R4, R7 and R8.

**Source contract.** GC's report (reports/GC-final-report.md: §0, ll. 22–27; R6, ll. 149–172;
R4, ll. 111–116; §2, ll. 298–316) and VGC's (reports/VGC-final-report.md: scope, ll. 3–9; §1.2,
ll. 99–129; §2, ll. 315–334), read-only in the Gate 0 notes folder, with the DT/GC record
7236434619 §2 (ll. 57–88, C2 at ll. 72–76), VGC's record 7237143897 (§3, ll. 35–53), the P1–P4
synthesis 7240184179 (l. 13; §4, l. 79: "Ex_sl and the labelled bundles", supplied), the review
7242246783, and the plan's §1.3. Where GC and VGC differ, VGC's corrected reading is taken and the
difference recorded (below and in `CaseTyped.Sliced.Execution`).

**What is not claimed.** That the labels, the relaxed shape, the grouping rule or the angelic
reading are generated: they are supplied (GC report ll. 165–170, 312; VGC report ll. 120–129).
That E-sl is conservative over R_c⁺ (`slicedConservativeVerdicts` and the other conservativity
targets), that its members compose (R7) or that its points are unions of instance sets (R9): those
are targets, in `CaseTyped.Sliced.Targets`. Nothing outside GC's all-typed single-leaf fragment
(GC report l. 6; VGC report l. 5): the definitions are general, the targets are not.

**Choices made here, where the sources leave them open.**
- *Labels are natural numbers*, local names (VGC report l. 103), and the union renames them apart
  by parity (`2 * lab` on the left, `2 * lab + 1` on the right), as `RawConstellation.disjointUnion`
  interleaves the stars. Any renaming apart would do; no target reads a label's value.
- *Inferred splits among unlabelled stars only*: a labelled star is in its label's bundle and in no
  inferred split (GC report l. 160 keeps R_c's splits for the unlabelled stars).
- *A labelled singleton is a bundle* (VGC's repair, report ll. 319–322: "Label every shadow class,
  singletons included"): its rays get bundle keys and its vertex the bundle's label, as a split's
  do.
- *"Uniform" is B10's even profile*, the same multiset of `(site, sign)` over the site rays, pads
  excluded (`EvenProfiles`). GC's fragment has no pads (VGC report l. 5).
- *The angelic reading* is the pole's own count: a shadow class counts when it holds one correct
  saturated diagram (plan §1.2 (d)). GC says it is forced by conservativity (report l. 172); VGC
  repairs the reason: "angelic is forced by conservativity and (B1) together" (report l. 118, and
  l. 323). Its calibration is `Fixtures.fixtureAngelicReading`. Kept after the review of #508
  (decision 6: "retain angelic count and supplied tree domain").
- *Members and tests* are typed, located and of finite support, as in R_c⁺ (`UniverseOne`); tests
  have no internal links (B17). H3_c (i), the shape, stays a pair condition, as in the base.
- *The arrows' sequent* transports R00's convention at the arrows' placement only, as the targets
  need it: its tests are a test of `A^⊥`'s literal united, labels apart, with one of `B`'s and the
  empty constellation, the base's `placedTestsC` at `arrowPlacement`.

**Choice.** No definition here uses `Classical.choice`.

**Ledger** (plan §4). Scope: sliced. Supplied here: S1.sl (the synthesis's §4, l. 79: "Ex_sl and
the labelled bundles"; DT/GC record 7236434619 §2, ll. 72–76; GC report ll. 149–172; VGC report
ll. 99–129): the sliced constellations, label hygiene, the labelled bundles and the relaxed shape,
the shadows over bundles, `𝒰_c^nd` with its pole, the larger test class and `≃`, the types and the
arrows' sequent in `𝒰_c^nd`, and the single-leaf candidates. Support: `KeepsInferredSplits`
(G1.comp), the contract of the closure targets (the review of #508, P1). Generated here: nothing.

**Imports.** `CaseTyped.Execution`, for `IsArrowStar`, the arrow stars of the single-leaf
candidates; through it `CaseTyped.Behaviours` and the base's `Location`, `IsAlternative`,
`SplitsWellShaped`, `EvenProfiles`, `UniverseOne`, `NoInternalLinks`, `PartnerC`, `pairUnion`,
`sideOf`, `LinkDiagram`, `ClassCount`, `EndLabel`, `literalLocation`, `formulaLocation`,
`arrowPlacement` and `arrowLocation`, and R00's `generators`.
-/

namespace TranscendentalSyntax.MLL.CaseTyped.Sliced

open SourceStellar

/-! ## Sliced constellations and label hygiene -/

/-- **A sliced constellation** (ledger S1.sl; GC report l. 157: "Sliced constellations: stars with a
partial labelling. A label class is a bundle"): a raw constellation, and the label of each star, if
any. -/
structure SlicedConstellation where
  /-- The stars. -/
  stars : RawConstellation signature
  /-- The label of the star at each index, if any. -/
  label : Nat → Option Nat

namespace SlicedConstellation

/-- **An unlabelled constellation**, R_c⁺'s (ledger S1.sl; GC report l. 230: "Unlabelled unions keep
their verdicts"). -/
def unlabelled (Φ : RawConstellation signature) : SlicedConstellation := ⟨Φ, fun _ => none⟩

/-- **The empty sliced constellation** (ledger S1.sl). -/
def empty : SlicedConstellation := unlabelled (emptyConstellation signature)

/-- **The unlabelled stars of `Φ`** (ledger S1.sl), among which R_c's splits are inferred (GC report
l. 160: "Unlabelled stars keep R_c's inferred splits with all of R_c's conditions"). -/
def unlabelledStars (Φ : SlicedConstellation) : RawConstellation signature :=
  fun k => match Φ.label k with
    | none => Φ.stars k
    | some _ => none

/-- **Label hygiene: the union `Φ ⊎ Ψ`, labels renamed apart** (ledger S1.sl; VGC report l. 103:
"Labels are local names, so they must be renamed apart when constellations are combined on one side.
This is supplied and not stated; gcx uses a global counter"; VGC report l. 124, among the supplied
items that GC did not list). The stars are `RawConstellation.disjointUnion`'s, `Φ`'s at even indices
and `Ψ`'s at odd ones; a label `lab` of `Φ` becomes `2 * lab` and one of `Ψ` becomes `2 * lab + 1`,
so no label class of `Φ ⊎ Ψ` meets both. -/
def union (Φ Ψ : SlicedConstellation) : SlicedConstellation where
  stars := Φ.stars.disjointUnion Ψ.stars
  label k := if k % 2 = 0 then (Φ.label (k / 2)).map (2 * ·) else (Ψ.label (k / 2)).map (2 * · + 1)

end SlicedConstellation

/-! ## The bundles of one side and the relaxed shape -/

/-- **A bundle of one side** (ledger S1.sl; GC report ll. 157–161): one of R_c's inferred splits, at
the site `d` of its guards, or the class of a label. -/
inductive SliceBundle where
  /-- R_c's split, inferred among the side's unlabelled stars, at `d`. -/
  | inferred (d : StableSite)
  /-- The class of the label `lab`. -/
  | labelled (lab : Nat)
  deriving DecidableEq

variable {S : SortSignature}

/-- **Star `k` of `Φ` lies in the bundle `β`** (ledger S1.sl; GC report ll. 157, 160): it carries
the label of `β`, or, unlabelled, it is an alternative of R_c's split at `d` among `Φ`'s unlabelled
stars (B10, `IsAlternative`). A labelled singleton is a bundle (VGC's repair, report l. 320). -/
def SlicedConstellation.InBundle (L : Location S) (Φ : SlicedConstellation) (k : Nat) :
    SliceBundle → Prop
  | .inferred d => IsAlternative L Φ.unlabelledStars k d
  | .labelled lab => Φ.label k = some lab ∧ Occurs Φ.stars k

/-- **The relaxed shape of one side** (ledger S1.sl; GC report ll. 158–160): R_c's inferred splits,
among the unlabelled stars, keep B10's shape (`SplitsWellShaped`: one guard each, disjoint guards,
one split per star, even profiles); a labelled bundle needs only "a uniform multiset of (site,
sign)" (l. 159), read as B10's even profile, pads excluded. Its guards may overlap and it may hold
producers: no other condition. -/
structure SlicedShape (L : Location S) (Φ : SlicedConstellation) : Prop where
  /-- R_c's inferred splits keep their shape. -/
  inferred : SplitsWellShaped L Φ.unlabelledStars
  /-- The stars of one label have one multiset of `(site, sign)`. -/
  uniform : ∀ k k' lab s s', Φ.label k = some lab → Φ.label k' = some lab → Φ.stars k = some s →
    Φ.stars k' = some s' → EvenProfiles s s'

/-- **The union `Φ ⊎ Ψ` keeps its constituents' inferred splits** (support; ledger G1.comp; the
review of #508, P1, its option (i), "A compatibility hypothesis that preserves inferred bundles
across regrouping"; TFb report l. 219, G4.1's step 6: "The two side assignments give the same
splits"): a star of the
union is an alternative of the union's inferred split at `d` exactly when it is one of its own
constituent's split at `d`; and no site carries an inferred split of each constituent, which the
union would merge into one bundle, a side having one inferred bundle per site. So the union's
inferred splits are exactly its constituents', none merged. Its labelled bundles are its
constituents' already: label hygiene renames them apart (`SlicedConstellation.union`).

Label hygiene does not give this. The union is one side, and R_c infers its splits among all its
unlabelled stars, so two constituents with unlabelled `+` rays at one case-typed site form a split
there that neither had, or merge two (the review of #508, P1: "Union renames explicit labels apart
but does not preserve the partition of unlabelled stars"). Equivalently [hand]: no case-typed site
of `L` carries an unlabelled `+` ray of each constituent. This is the compatible-partition contract
under which the closure principle is stated (`ClosureCompatible`, in `CaseTyped.Sliced.Targets`),
and under which GC's general form (B\*) is deferred (the review of #508, decision 4). -/
def KeepsInferredSplits (L : Location S) (Φ Ψ : SlicedConstellation) : Prop :=
  (∀ k d, (Φ.union Ψ).InBundle L k (.inferred d) ↔
      (k % 2 = 0 ∧ Φ.InBundle L (k / 2) (.inferred d)) ∨
        (k % 2 = 1 ∧ Ψ.InBundle L (k / 2) (.inferred d))) ∧
    ∀ d k k', Φ.InBundle L k (.inferred d) → Ψ.InBundle L k' (.inferred d) → False

/-! ## Shadows over bundles

The trace shadow of the plan's §1.2, read over any bundle relation `B`: a star in a bundle is
labelled by the bundle, and its rays by their `(site, sign)`; any other star keeps its identity, and
its rays their positions. The bundle carries its side, so that the bundles of a pair are per side
(`PairBundle`) and those of one constellation all on one side (`SideBundle`). -/

/-- **The skeleton key of a ray** over bundles (ledger S1.sl; plan §1.2, step 2; GC report l. 161:
"H3_c is applied on the skeleton of labelled and inferred bundles"): its bundle `(side, β)` and its
`(site, sign)`, or the ray itself. -/
inductive SlicedKey where
  /-- A bundle's rays at one signed site. -/
  | bundle (β : Bool × SliceBundle) (ℓ : StableSite) (b : Bool)
  /-- A ray of a star in no bundle. -/
  | ray (k p : Nat)
  deriving DecidableEq

/-- **The key of the ray at `(k, p)` of `X`** over the bundle relation `B` (ledger S1.sl; plan §1.2,
step 2): its bundle and `(site, sign)` when star `k` is in a bundle, the ray itself otherwise. A pad
of a bundle's star has no key, as in the base (`SkelOf`). -/
def SlicedKeyOf (X : RawConstellation signature) (B : Nat → Bool × SliceBundle → Prop)
    (k p : Nat) (K : SlicedKey) : Prop :=
  (∃ β, B k β ∧ ∃ (b : Bool) (ℓ : StableSite) (t : Term signature),
      X.rayRef k p = some (LocalisedStellar.siteRay b ℓ t) ∧ K = .bundle β ℓ b) ∨
    ((¬ ∃ β, B k β) ∧ K = .ray k p)

/-- **A vertex label of a trace shadow** over bundles (ledger S1.sl; plan §1.2, step 3): a bundle,
or a star. -/
inductive SlicedVertex where
  /-- A bundle, with its side. -/
  | bundle (β : Bool × SliceBundle)
  /-- A star in no bundle, by its index. -/
  | star (k : Nat)
  deriving DecidableEq

/-- **The vertex label of star `k`** over `B` (ledger S1.sl; plan §1.2, step 3): its bundle when it
is in one, itself otherwise. -/
def SlicedVertexOf (B : Nat → Bool × SliceBundle → Prop) (k : Nat) (V : SlicedVertex) : Prop :=
  (∃ β, B k β ∧ V = .bundle β) ∨ ((¬ ∃ β, B k β) ∧ V = .star k)

/-- **The label of the ray at `(k, p)` as an edge end** over `B` (ledger S1.sl; plan §1.2, step 3; H
report l. 183, "Shadows are by bundles: (split, site, sign)"): its `(site, sign)` for a ray of a
bundle's star, its position otherwise. -/
def SlicedEndOf (X : RawConstellation signature) (B : Nat → Bool × SliceBundle → Prop)
    (k p : Nat) (lab : EndLabel) : Prop :=
  ((∃ β, B k β) ∧ ∃ (b : Bool) (ℓ : StableSite) (t : Term signature),
      X.rayRef k p = some (LocalisedStellar.siteRay b ℓ t) ∧ lab = .bundle ℓ b) ∨
    ((¬ ∃ β, B k β) ∧ lab = .position p)

/-- **An isomorphism of trace shadows** over bundles (ledger S1.sl; plan §1.2, step 4; the base's
`ShadowIso`, read over `B`): a vertex bijection keeping the vertex labels, and an edge bijection
carrying each edge's two ends to the image edge's, in one orientation `c`, keeping the vertices and
the end labels. Edges are matched one to one, so multiplicity is kept. -/
structure SlicedShadowIso (X : RawConstellation signature) (R : LinkRelation)
    (B : Nat → Bool × SliceBundle → Prop) (δ ε : LinkDiagram X R) where
  /-- The vertex bijection. -/
  vertex : IndexBijection (Fin δ.graph.vertexCount) (Fin ε.graph.vertexCount)
  /-- The edge bijection. -/
  edge : IndexBijection (Fin δ.graph.edgeCount) (Fin ε.graph.edgeCount)
  /-- Vertex labels are kept. -/
  vertexLabel : ∀ v V, SlicedVertexOf B (δ.map.vertex v) V ↔
    SlicedVertexOf B (ε.map.vertex (vertex.forward v)) V
  /-- Each edge's ends go to the image edge's ends, in one orientation, with their labels. -/
  edgeEnds : ∀ e, ∃ c : Bool, ∀ b : Bool,
    vertex.forward (δ.map.endPort e b).vertex = (ε.map.endPort (edge.forward e) (b ^^ c)).vertex ∧
      ∀ lab, SlicedEndOf X B (δ.map.vertex (δ.map.endPort e b).vertex)
          (δ.map.endPort e b).position lab ↔
        SlicedEndOf X B (ε.map.vertex (ε.map.endPort (edge.forward e) (b ^^ c)).vertex)
          (ε.map.endPort (edge.forward e) (b ^^ c)).position lab

/-- **Two diagrams with one trace shadow** over bundles (ledger S1.sl; plan §1.2, step 4). -/
def SlicedShadowEquiv (X : RawConstellation signature) (R : LinkRelation)
    (B : Nat → Bool × SliceBundle → Prop) (δ ε : LinkDiagram X R) : Prop :=
  Nonempty (SlicedShadowIso X R B δ ε)

/-- **The number of shadow classes** over bundles (ledger S1.sl; plan §1.2, step 5): the correct
saturated `R`-diagrams of `X`, by trace shadows over `B`. The count is angelic: a class counts when
it holds one correct saturated diagram (plan §1.2 (d)). -/
def SlicedShadowClassCount (X : RawConstellation signature) (R : LinkRelation)
    (B : Nat → Bool × SliceBundle → Prop) (n : Nat) : Prop :=
  ClassCount (fun δ : LinkDiagram X R => δ.CorrectSaturated) (SlicedShadowEquiv X R B) n

/-! ## The universe `𝒰_c^nd` and its pole -/

/-- **The bundles of a sliced pair `(M, T)`, per side** (ledger S1.sl; B10, "Splits are per side",
H report l. 154; VH report l. 255): star `k` of `M ⊎ T` is in the bundle `(side, β)` when it lies in
`β` on its own side, `M`'s at even indices and `T`'s at odd ones (`pairUnion`, `sideOf`). -/
def PairBundle (L : Location S) (M T : SlicedConstellation) (k : Nat)
    (β : Bool × SliceBundle) : Prop :=
  β.1 = sideOf k ∧
    ((k % 2 = 0 ∧ M.InBundle L (k / 2) β.2) ∨ (k % 2 = 1 ∧ T.InBundle L (k / 2) β.2))

/-- **H3_c on the skeleton of labelled and inferred bundles** (ledger S1.sl; GC report l. 161; B11,
H report ll. 175–180): (i) each side has the relaxed shape (`SlicedShape`); (ii) AtMostOnePartner on
the skeleton over the pair's bundles; (iii) no two partners of one ray lie in one star. Clauses (ii)
and (iii) are the base's `H3c`, read over `PairBundle`. -/
structure SlicedH3c (L : Location S) (M T : SlicedConstellation) : Prop where
  /-- (i) The member's shape. -/
  shapeMember : SlicedShape L M
  /-- (i) The test's shape. -/
  shapeTest : SlicedShape L T
  /-- (ii) AtMostOnePartner on the skeleton. -/
  skeleton : ∀ k p k' p' j q j' q' K K₁ K₂,
    SlicedKeyOf (pairUnion M.stars T.stars) (PairBundle L M T) k p K →
    SlicedKeyOf (pairUnion M.stars T.stars) (PairBundle L M T) k' p' K →
    PartnerC L (pairUnion M.stars T.stars) k p j q →
    PartnerC L (pairUnion M.stars T.stars) k' p' j' q' →
    SlicedKeyOf (pairUnion M.stars T.stars) (PairBundle L M T) j q K₁ →
    SlicedKeyOf (pairUnion M.stars T.stars) (PairBundle L M T) j' q' K₂ → K₁ = K₂
  /-- (iii) No two partners of one ray in one star. -/
  oneRayPerStar : ∀ k p j q q', PartnerC L (pairUnion M.stars T.stars) k p j q →
    PartnerC L (pairUnion M.stars T.stars) k p j q' → q = q'

/-- **The pair `(M, T)` in `𝒰_c^nd`, without the finiteness clause** (ledger S1.sl; GC report
l. 158: "Typing as in 𝒰_c"): both typed with finite support, and H3_c over the pair's bundles. -/
structure SlicedPairUniverseCore (L : Location S) (M T : SlicedConstellation) : Prop where
  /-- The member, typed and finite. -/
  member : UniverseOne L M.stars
  /-- The test, typed and finite. -/
  test : UniverseOne L T.stars
  /-- H3_c over the bundles. -/
  h3c : SlicedH3c L M T

/-- **The number of shadow classes of a sliced pair** (ledger S1.sl; B15, plan §1.2): the correct
saturated `D_c`-diagrams of `M ⊎ T`, by trace shadows over the pair's bundles. -/
def SlicedPairClassCount (L : Location S) (M T : SlicedConstellation) (n : Nat) : Prop :=
  SlicedShadowClassCount (pairUnion M.stars T.stars) (DualC L) (PairBundle L M T) n

/-- **The pair `(M, T)` in `𝒰_c^nd`** (ledger S1.sl; GC report ll. 158–161; B12): typing, H3_c over
the bundles, and finitely many shadow classes. -/
structure SlicedPairUniverse (L : Location S) (M T : SlicedConstellation) : Prop where
  /-- Typing and H3_c. -/
  core : SlicedPairUniverseCore L M T
  /-- Finitely many classes. -/
  finite : ∃ n, SlicedPairClassCount L M T n

/-- **The pole of `𝒰_c^nd`, `P_sh` unchanged** (ledger S1.sl; GC report l. 162: "Pole: P_sh,
unchanged"; VGC report l. 22, "Same definition; shadows now also come from labelled bundles"; B15,
plan §1.2, step 5): the pair is in `𝒰_c^nd`, and its correct saturated `D_c`-diagrams form exactly
one shadow class. The reading is angelic, the pole's: one correct saturated diagram suffices for a
class, whatever alternative of a labelled bundle it goes through (GC report l. 172; VGC report
ll. 110–118). -/
def SlicedPSh (L : Location S) (M T : SlicedConstellation) : Prop :=
  SlicedPairUniverse L M T ∧ SlicedPairClassCount L M T 1

/-! ## The larger test class, and `≃` -/

/-- **The members' universe at `L`** (ledger S1.sl; plan §1.4, universes by role): typed, located,
with finite support; labels are free. -/
def SlicedMemberUniverse (L : Location S) (Φ : SlicedConstellation) : Prop := UniverseOne L Φ.stars

/-- **The tests of `𝒰_c^nd` at `L`, the larger test class behind `≃`** (ledger S1.sl; VGC report
l. 125, "the larger test class behind ≃, hence S^nd and membership in 𝒰_c^nd", among the supplied
items GC did not list; GC report l. 7: "≃ (the same in my extension 𝒰_c^nd, whose test class is
larger)"): R_c⁺'s interface tests (B17), labelled bundles allowed. -/
def SlicedTestUniverse (L : Location S) (T : SlicedConstellation) : Prop :=
  UniverseOne L T.stars ∧ NoInternalLinks L T.stars

/-- **`f ≃ g` at `L`** (ledger S1.sl; GC report l. 7; VGC report l. 9: "≃ is verdict equality
against 𝒰_c^nd tests"): the same verdict under the pole against every test of `𝒰_c^nd` at `L`. -/
def SlicedEquiv (L : Location S) (f g : SlicedConstellation) : Prop :=
  ∀ T, SlicedTestUniverse L T → (SlicedPSh L f T ↔ SlicedPSh L g T)

/-! ## Types and the arrows' sequent in `𝒰_c^nd` -/

/-- **The tests of a set of members** in `𝒰_c^nd` (ledger S1.sl; plan §1.4, the negations by role):
the tests at `L` orthogonal to each of them, the base's `testsOf` read in `𝒰_c^nd`. -/
def slicedTestsOf (L : Location S) (A : SlicedConstellation → Prop) :
    SlicedConstellation → Prop :=
  fun T => SlicedTestUniverse L T ∧ ∀ M, A M → SlicedPSh L M T

/-- **The members of a set of tests** in `𝒰_c^nd` (ledger S1.sl; plan §1.4): the members at `L`
orthogonal to each of them, the base's `membersOf` read in `𝒰_c^nd`. -/
def slicedMembersOf (L : Location S) (B : SlicedConstellation → Prop) :
    SlicedConstellation → Prop :=
  fun M => SlicedMemberUniverse L M ∧ ∀ T, B T → SlicedPSh L M T

variable (S) in
/-- **The basis `Bas_τ` at `ℓ`, unlabelled** (ledger S1.sl; B8, B16): the closed points `[−ℓ(v)]`,
`v ∈ V_τ`, R_c⁺'s. -/
def slicedBasis (τ : CaseSort S.Base) (ℓ : StableSite) : SlicedConstellation → Prop :=
  fun Φ => ∃ v, IsValue S τ v ∧ Φ = SlicedConstellation.unlabelled (point ℓ v)

/-- **The type `⟦τ⟧` at `ℓ` in `𝒰_c^nd`** (ledger S1.sl; B16, read in the extension; GC report
l. 169: "types and sequents gain labelled bundles of points"): the members of `Bas_τ^⊥⊥` at
`{ℓ : τ}`, the biorthogonal taken against the larger test class. That its members are the single
points and the labelled bundles of points is the target `slicedTypeMembers`. -/
def slicedCaseType (τ : CaseSort S.Base) (ℓ : StableSite) : SlicedConstellation → Prop :=
  slicedMembersOf (Location.single ℓ τ) (slicedTestsOf (Location.single ℓ τ) (slicedBasis S τ ℓ))

/-- **The co-points of `τ` at `ℓ` in `𝒰_c^nd`** (ledger S1.sl; GC report l. 216: "In 𝒰_c^nd the
co-points are exactly ∅ and the covers"): the tests that every member of `⟦τ⟧` passes. Their
classification is the target `slicedCoPointsCovers`. -/
def slicedCoPoints (τ : CaseSort S.Base) (ℓ : StableSite) : SlicedConstellation → Prop :=
  slicedTestsOf (Location.single ℓ τ) (slicedCaseType τ ℓ)

section Sequent

variable (κ : Nat → Option (CaseSort S.Base))

/-- **The positive literal `Xᵢ` at `ℓ`** in `𝒰_c^nd` (ledger S1.sl; B18, the base's `posLiteral`
read in the extension): for a case-typed index, the members orthogonal to `⟦τ⟧`; for an R00 index,
R00's basis `{[+ℓ(X)], [+ℓ(i·Y)]}^⊥⊥`, its generators unlabelled. -/
def slicedPosLiteral (i : Nat) (ℓ : StableSite) : SlicedConstellation → Prop :=
  match κ i with
  | some τ => slicedMembersOf (literalLocation κ i ℓ) (slicedCaseType τ ℓ)
  | none => slicedMembersOf (literalLocation κ i ℓ) (slicedTestsOf (literalLocation κ i ℓ)
      fun Φ => ∃ g, LocalisedStellar.generators i ℓ g ∧ Φ = SlicedConstellation.unlabelled g)

/-- **The negative literal `Xᵢ^⊥` at `ℓ`** in `𝒰_c^nd` (ledger S1.sl; B18, the base's `negLiteral`
read in the extension): for a case-typed index the type `⟦τ⟧`; for an R00 index, the members
orthogonal to the positive literal. -/
def slicedNegLiteral (i : Nat) (ℓ : StableSite) : SlicedConstellation → Prop :=
  match κ i with
  | some τ => slicedCaseType τ ℓ
  | none => slicedMembersOf (literalLocation κ i ℓ) (slicedPosLiteral κ i ℓ)

/-- **The tests of `⊢ A^⊥, B`** in `𝒰_c^nd` (ledger S1.sl; B18, the base's `placedTestsC` at
`arrowPlacement a b`, read in the extension): `P ⊎ (Q ⊎ ∅)`, labels renamed apart, with `P` a test
of `A^⊥` at `(0, [])` and `Q` one of `B` at `(1, [])`: points ⊙ co-points, labelled bundles of
points and covers included. -/
def slicedArrowTests (a b : Nat) : SlicedConstellation → Prop :=
  fun T => ∃ P Q, slicedTestsOf (formulaLocation κ (.atom a) (0, []))
      (slicedPosLiteral κ a (.address (0, []))) P ∧
    slicedTestsOf (formulaLocation κ (.negAtom b) (1, [])) (slicedNegLiteral κ b (.address (1, [])))
      Q ∧ T = P.union (Q.union SlicedConstellation.empty)

/-- **The members of `⊢ A^⊥, B`** in `𝒰_c^nd` (ledger S1.sl; B18, B23 read in the extension; VGC
report l. 125, "membership in 𝒰_c^nd"): the members at the arrows' location orthogonal to every test
of the sequent. That they are single-leaf candidates with total relations is the target
`slicedArrowMembersSingleLeaf` (VGC report l. 213, repair 6). -/
def slicedArrowSequent (a b : Nat) : SlicedConstellation → Prop :=
  slicedMembersOf (arrowLocation κ a b) (slicedArrowTests κ a b)

end Sequent

/-! ## Single-leaf candidates -/

/-- **A single-leaf candidate from `i` to `o`** in `𝒰_c^nd` (ledger S1.sl; GC report l. 112:
"Single-leaf candidates (one vertex with ports (p,+), (q,−): a free star, an inferred split, or a
labelled bundle)"; VGC report l. 213): typed at `L`, with finite support and a star; each star an
arrow star `[+i(π), −o(t)]`, pads allowed (`IsArrowStar`, as `RcShaped` allows pads in its stars);
and all its stars one skeleton vertex: unlabelled, with R_c's split shape at `L` (one star, or a
valid split), or all of one label. The guards of a labelled one may overlap. -/
structure SlicedCandidate (L : Location S) (i o : StableSite) (f : SlicedConstellation) : Prop where
  /-- Typed at `L`, with finite support. -/
  typed : UniverseOne L f.stars
  /-- A star. -/
  nonempty : ∃ k, (f.stars k).isSome
  /-- Every star an arrow star `[+i(π), −o(t)]`, up to pads. -/
  arrowStars : ∀ k : f.stars.Occurrence, ∃ π t, IsArrowStar i o (f.stars.starAt k) π t
  /-- One skeleton vertex: R_c's free star or split, or one labelled bundle. -/
  oneVertex : ((∀ k : f.stars.Occurrence, f.label k.val = none) ∧ SplitsWellShaped L f.stars) ∨
    ∃ lab, ∀ k : f.stars.Occurrence, f.label k.val = some lab

end TranscendentalSyntax.MLL.CaseTyped.Sliced
