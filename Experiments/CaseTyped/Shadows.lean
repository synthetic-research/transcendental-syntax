import Experiments.CaseTyped.Diagrams
import TranscendentalSyntax.RelativeBehaviours

/-!
# R_c⁺: trace shadows, the pole `P_sh`, orthogonality and negation

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module carries B14, B15 and B12's finiteness clause of the
plan (issuecomment-7284732686, §1.1), with the trace shadow made explicit in §1.2, and the negations
by role of §1.4. Definitions, and two lemmas on class counts.

**The trace shadow** (§1.2). For a pair `(M, T)`, the shadow of a diagram of `M ⊎ T` under `D_c` is
its graph, labelled thus:
- each vertex by its star's split `(side, d)` when the star is an alternative, and by the star
  itself otherwise (`VertexLabelOf`; vh `verdict`, `('S',) + alt[i]` or `('X', i)`, ll. 454–455);
- each edge end by its ray's port in the skeleton: `(site, sign)`, the bundle, for a ray of an
  alternative, and the ray's position otherwise (`EndLabelOf`; H report l. 183; TFa brief l. 84; VH
  report l. 282, repair 7).

Two diagrams are equivalent when their shadows are isomorphic as labelled multigraphs (`ShadowIso`,
`ShadowEquiv`): a vertex bijection keeping vertex labels, and an edge bijection keeping incidence
and end labels, up to the orientation of each edge.

**What the user's requirements make of it** (decision of 30 November 2026, requirement 3).
- *Multiplicity is kept*: the edge bijection is between edges, so every ray is its own edge end, and
  two parallel edges with the same labels count twice (fixture
  `Fixtures.fixtureTwoRaysCountTwice`, in `CaseTyped.Targets`).
- *Occurrences are kept only up to presentation*: an alternative's ray is labelled by its bundle
  `(site, sign)`, not by its position or its rank among the rays of one `(site, sign)`, so the
  verdict does not depend on ray order (plan §1.5, item 1: the text over the code; VH's t7 (c2),
  `Fixtures.fixtureT7c2`). A star that is no alternative keeps its identity, and its rays their
  positions (§1.2 (c)): two blank stars give two classes.

**What it defines.**
- `ClassCount P r n`: exactly `n` classes of `r` among the `P`s, through representatives (the plan's
  "classes up to an equivalence", §1.2, "Lean shape"); `ExactlyOneClass`, `FinitelyManyClasses`.
- *Two named notions of class* (requirement 4): `DiagramClassCount`, by diagram isomorphism, which
  execution uses (B21), and `ShadowClassCount`, by trace shadows, which the pole uses (B15).
- `PairUniverse` (B12 with its finiteness clause: H report l. 294), `PSh` (B15, §1.2 5: in `𝒰_c`,
  the correct saturated `D_c`-diagrams of `M ⊎ T` form exactly one shadow class, with finitely many
  classes; H report ll. 182–185; VH report ll. 254–255; vh `verdict`, ll. 432–460; rc `pole_sh`,
  ll. 427–438), `OrthogonalC`.
- Negations by role (§1.4): `testsOf L A`, the interface tests orthogonal to every member of `A`,
  and `membersOf L B`, the members orthogonal to every test of `B`, with the library's
  `PreBehaviour.orthogonalIn`.

**What it proves.** Class counts carry over along a correspondence: along maps both ways
(`ClassCount.transfer`) and along a relation total both ways (`ClassCount.transferRel`), neither
assuming that the relations are equivalences. They were proved where they were first used, the
first for the swap of sides (`CaseTyped.Symmetry`), the second for RIT
(`CaseTyped.RelationalInvariance`, where it was also named `ClassCount.transfer`); with two
consumers, they live here, next to `ClassCount`.

**Choices made here.**
- The count is angelic (§1.2 (d)): a shadow class counts when it holds a correct saturated diagram.
- Finiteness is kept for fidelity (§1.2 (e)), though one trace shadow holds finitely many diagrams.
- `PSh L M T` keeps `M` in the member position and `T` in the test position, as vh `verdict`
  (`side`, l. 436); its symmetry is the target `pshSymm` (VH report l. 255), proved in
  `CaseTyped.Symmetry`.

**Source contract.** The regime's sources, on the evidence branch
`research/c3-judgment-evidence` at 934b2761, cited by the plan's labels (§0): TFa's brief, H's
brief and report, VH's report, and the executors `vh`, `tfsorts`, `gvh` and `rc`, with their
line numbers; the #58 records by comment id. Where the text and the scripts differ, the text
is followed, with the plan's choices (§§1.4–1.5).

**What is not claimed.** That shadow equivalence is an equivalence relation, or that `P_sh` is
conservative over R00 (§1.2 (f)): theorems to come. That `P_sh` is symmetric (VH report l. 255) is
the target `pshSymm`, proved in `CaseTyped.Symmetry`, not here. Conservativity is to be stated on
the fragment common to R00 and R_c⁺, the payloads with no reserved constructor symbol
(`NoGenCtor`), and nothing is claimed from the numbering of the symbols: R00's universe admits plain
payloads with any symbol. The pole counts shadow classes; no definition here identifies them with
diagram classes. The negations by role have different codomains, so the symmetry does not identify
them either.

**Ledger** (plan §4). Scope: base. Supplied here: S0.psh (B14, B15 and §1.2; H report ll. 182–185;
TFa brief ll. 71, 84; VH report ll. 254–255, 282; vh ll. 418–460; rc ll. 395–438), S0.universe
(B12's finiteness clause; H report l. 294; TFa brief l. 71) and S0.interface (the negations by role,
plan §1.4). Support, proved: `ClassCount.transfer` and `ClassCount.transferRel` (S0.psh). Generated
here: nothing.

**Imports.** `CaseTyped.Diagrams`, and through it `exists_fin_family` (`CaseTyped.Sorts`), which
`ClassCount.transferRel` uses; `TranscendentalSyntax.RelativeBehaviours`, for
`PreBehaviour.orthogonalIn`.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

variable {S : SortSignature}

/-! ## Classes up to an equivalence -/

/-- **Exactly `n` classes of `r` among the `P`s** (§1.2, "Lean shape"; ledger S0.psh): `n`
representatives, pairwise unrelated, every `P` related to one of them. It is meant for an
equivalence `r`; that shadow equivalence and diagram isomorphism are equivalences is a theorem to
come, and no definition assumes it. -/
def ClassCount {α : Type} (P : α → Prop) (r : α → α → Prop) (n : Nat) : Prop :=
  ∃ rep : Fin n → α, (∀ i, P (rep i)) ∧ (∀ i j, r (rep i) (rep j) → i = j) ∧
    ∀ a, P a → ∃ i, r a (rep i)

/-- **Exactly one class** (B15; ledger S0.psh): "one shadow, with at least one correct saturated
diagram" (VH report l. 254). -/
def ExactlyOneClass {α : Type} (P : α → Prop) (r : α → α → Prop) : Prop := ClassCount P r 1

/-- **Finitely many classes** (B12, B15; ledger S0.psh). -/
def FinitelyManyClasses {α : Type} (P : α → Prop) (r : α → α → Prop) : Prop :=
  ∃ n, ClassCount P r n

/-! ## Class counts along a correspondence -/

/-- **A class count carries over along a correspondence** (support; ledger S0.psh): maps `F` and `G`
both ways that keep the predicate, with `F` reflecting the relation and carrying `r (G b) a` to
`s b (F a)`. A bijection `F` with inverse `G` that keeps the relation both ways is one; the swap of
sides is one whose two maps are inverse only up to shadow isomorphism. Moved here from
`CaseTyped.Symmetry`, beside the relational form `ClassCount.transferRel`. -/
theorem ClassCount.transfer {α β : Type} {P : α → Prop} {Q : β → Prop} {r : α → α → Prop}
    {s : β → β → Prop} (F : α → β) (G : β → α) (hF : ∀ a, P a → Q (F a))
    (hG : ∀ b, Q b → P (G b)) (hs : ∀ a a', s (F a) (F a') → r a a')
    (hr : ∀ b a, r (G b) a → s b (F a)) {n : Nat} (h : ClassCount P r n) : ClassCount Q s n := by
  obtain ⟨rep, hP, hinj, hcov⟩ := h
  refine ⟨fun i => F (rep i), fun i => hF _ (hP i), fun i j hij => hinj i j (hs _ _ hij),
    fun b hb => ?_⟩
  obtain ⟨i, hi⟩ := hcov (G b) (hG b hb)
  exact ⟨i, hr b _ hi⟩

/-- **Class counts transfer along a relation** (support; ledger S0.psh): if every `P` is related to
a `Q` and every `Q` to a `P`, and related elements are equivalent together, then the `P`s and the
`Q`s have the same number of classes. No choice: the representatives are a finite family
(`exists_fin_family`). Moved here from `CaseTyped.RelationalInvariance`, where it was named
`ClassCount.transfer`, beside the form along maps. -/
theorem ClassCount.transferRel {α β : Type} {P : α → Prop} {Q : β → Prop} {r : α → α → Prop}
    {r' : β → β → Prop} (rel : α → β → Prop) (forth : ∀ a, P a → ∃ b, Q b ∧ rel a b)
    (back : ∀ b, Q b → ∃ a, P a ∧ rel a b)
    (compat : ∀ a b a' b', rel a b → rel a' b' → r a a' → r' b b')
    (compat' : ∀ a b a' b', rel a b → rel a' b' → r' b b' → r a a') {n : Nat}
    (h : ClassCount P r n) : ClassCount Q r' n := by
  obtain ⟨rep, hP, hdist, hcov⟩ := h
  obtain ⟨rep', hrep'⟩ := exists_fin_family fun i => forth (rep i) (hP i)
  refine ⟨rep', fun i => (hrep' i).1, fun i j hij =>
    hdist i j (compat' _ _ _ _ (hrep' i).2 (hrep' j).2 hij), fun b hb => ?_⟩
  obtain ⟨a, ha, hab⟩ := back b hb
  obtain ⟨i, hi⟩ := hcov a ha
  exact ⟨i, compat _ _ _ _ hab (hrep' i).2 hi⟩

/-! ## Trace shadows (§1.2) -/

/-- **A vertex label of a trace shadow** (ledger S0.psh; §1.2 step 3): a split `(side, d)`, or a
star. -/
inductive VertexLabel where
  /-- The split of a side at the site `d`. -/
  | alt (side : Bool) (d : StableSite)
  /-- A star that is no alternative, by its index in `M ⊎ T`. -/
  | star (k : Nat)
  deriving DecidableEq

/-- **An edge-end label of a trace shadow** (ledger S0.psh; §1.2 step 3): a bundle's signed site, or
a position. -/
inductive EndLabel where
  /-- The bundle `(site, sign)` of a ray of an alternative. -/
  | bundle (ℓ : StableSite) (b : Bool)
  /-- The position of a ray of a star that is no alternative. -/
  | position (p : Nat)
  deriving DecidableEq

/-- **The label of star `k` of `M ⊎ T`** (§1.2 step 3; ledger S0.psh): its split when it is an
alternative, itself otherwise (vh `verdict`, ll. 454–455). -/
def VertexLabelOf (L : Location S) (M T : RawConstellation signature) (k : Nat)
    (lab : VertexLabel) : Prop :=
  (∃ d, AltIn L M T k d ∧ lab = .alt (sideOf k) d) ∨ ((¬ ∃ d, AltIn L M T k d) ∧ lab = .star k)

/-- **The label of the ray at `(k, p)` as an edge end** (§1.2 step 3; ledger S0.psh): its bundle's
`(site, sign)` for a ray of an alternative, its position otherwise (H report l. 183; VH report
l. 282). -/
def EndLabelOf (L : Location S) (M T : RawConstellation signature) (k p : Nat)
    (lab : EndLabel) : Prop :=
  ((∃ d, AltIn L M T k d) ∧ ∃ (b : Bool) (ℓ : StableSite) (t : Term signature),
      (pairUnion M T).rayRef k p = some (LocalisedStellar.siteRay b ℓ t) ∧ lab = .bundle ℓ b) ∨
    ((¬ ∃ d, AltIn L M T k d) ∧ lab = .position p)

/-- **An isomorphism of trace shadows** (§1.2 step 4; ledger S0.psh): a vertex bijection keeping the
vertex labels, and an edge bijection carrying each edge's two ends to the image edge's, in one
orientation `c`, keeping the vertices and the end labels. Edges are matched one to one, so
multiplicity is kept. -/
structure ShadowIso (L : Location S) (M T : RawConstellation signature)
    (δ ε : PairDiagram L M T) where
  /-- The vertex bijection. -/
  vertex : IndexBijection (Fin δ.graph.vertexCount) (Fin ε.graph.vertexCount)
  /-- The edge bijection. -/
  edge : IndexBijection (Fin δ.graph.edgeCount) (Fin ε.graph.edgeCount)
  /-- Vertex labels are kept. -/
  vertexLabel : ∀ v lab, VertexLabelOf L M T (δ.map.vertex v) lab ↔
    VertexLabelOf L M T (ε.map.vertex (vertex.forward v)) lab
  /-- Each edge's ends go to the image edge's ends, in one orientation, with their labels. -/
  edgeEnds : ∀ e, ∃ c : Bool, ∀ b : Bool,
    vertex.forward (δ.map.endPort e b).vertex = (ε.map.endPort (edge.forward e) (b ^^ c)).vertex ∧
      ∀ lab, EndLabelOf L M T (δ.map.vertex (δ.map.endPort e b).vertex)
          (δ.map.endPort e b).position lab ↔
        EndLabelOf L M T (ε.map.vertex (ε.map.endPort (edge.forward e) (b ^^ c)).vertex)
          (ε.map.endPort (edge.forward e) (b ^^ c)).position lab

/-- **Two diagrams with one trace shadow** (§1.2 step 4; ledger S0.psh): `δ ~ ε`. -/
def ShadowEquiv (L : Location S) (M T : RawConstellation signature)
    (δ ε : PairDiagram L M T) : Prop :=
  Nonempty (ShadowIso L M T δ ε)

/-! ## The two counts (requirement 4) -/

/-- **The number of diagram classes** of the correct saturated diagrams of `X` under `R` (B13, B21;
ledger S0.psh): classes by diagram isomorphism, the classes of execution. -/
def DiagramClassCount (X : RawConstellation signature) (R : LinkRelation) (n : Nat) : Prop :=
  ClassCount (fun δ : LinkDiagram X R => δ.CorrectSaturated) LinkDiagram.IsoRel n

/-- **The number of shadow classes** of the pair `(M, T)` (B15, §1.2; ledger S0.psh): the correct
saturated `D_c`-diagrams of `M ⊎ T`, by trace shadows, the classes of the pole. -/
def ShadowClassCount (L : Location S) (M T : RawConstellation signature) (n : Nat) : Prop :=
  ClassCount (fun δ : PairDiagram L M T => δ.CorrectSaturated) (ShadowEquiv L M T) n

/-! ## The universe, the pole and orthogonality (B12, B15) -/

/-- **The pair `(M, T)` in `𝒰_c`** (B12; ledger S0.universe): typing and H3_c on the pair, and
finitely many shadow classes (H report ll. 170–173, 183, 294; VH report l. 255). -/
structure PairUniverse (L : Location S) (M T : RawConstellation signature) : Prop where
  /-- Typing and H3_c. -/
  core : PairUniverseCore L M T
  /-- Finitely many classes. -/
  finite : ∃ n, ShadowClassCount L M T n

/-- **The pole `P_sh`** (B15, §1.2 step 5; ledger S0.psh): the pair is in `𝒰_c`, and the correct
saturated `D_c`-diagrams of `M ⊎ T` form exactly one shadow class (H report ll. 182–185; VH report
ll. 254–255; vh `verdict`, ll. 432–460; rc `pole_sh`, ll. 427–438). -/
def PSh (L : Location S) (M T : RawConstellation signature) : Prop :=
  PairUniverse L M T ∧ ShadowClassCount L M T 1

/-- **Orthogonality** `M ⊥_c T` (B15; ledger S0.psh): the pole. -/
abbrev OrthogonalC (L : Location S) (M T : RawConstellation signature) : Prop := PSh L M T

/-- **The tests of a set of members** (B15, B17, §1.4; ledger S0.interface): the interface tests at
`L` orthogonal to each of them. Its codomain is `TestUniverse L`, tests with no internal links, not
`membersOf`'s; the two form a Galois connection (`polarGalois`). -/
def testsOf (L : Location S) (A : PreBehaviour signature) : PreBehaviour signature :=
  PreBehaviour.orthogonalIn (TestUniverse L) (fun M T => PSh L M T) A

/-- **The members of a set of tests** (B15, §1.4; ledger S0.interface): the members of the universe
at `L` orthogonal to each of them. Its codomain is `MemberUniverse L`, whose members may have
internal links. -/
def membersOf (L : Location S) (B : PreBehaviour signature) : PreBehaviour signature :=
  PreBehaviour.orthogonalIn (MemberUniverse L) (fun T M => PSh L M T) B

end TranscendentalSyntax.MLL.CaseTyped
