import Experiments.CaseTyped.JointRelations

/-!
# R_c⁺: anchored input probes (HD4a's no-go, HD4b's correspondence)

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module checks in Lean two hand results of the H-track's
HD4 record (issuecomment-7327782545), which works toward context-relative admissibility: HD4a's
no-go, that no restriction of the existing tests repairs a member with malformed splits, and HD4b's
anchored probes, whose diagram classes are counted by the stars whose typed guard admits the input
(input probes) or that realise an input-output pair (graph probes), for a raw member typed star by
star, with no `H3_c` and no split disjointness. Its fixtures are in `CaseTyped.ContextCalibration`.

**What it proves.**
- *HD4a's no-go* (`not_psh_of_not_splitsWellShaped`): a member whose splits are not well-shaped
  fails every test, since `P_sh` asks `H3_c` of the pair and its clause (i) is on the member alone.
  So it passes every test of a family exactly when the family is empty
  (`forall_psh_iff_of_not_splitsWellShaped`), and two such members are `≃_c`
  (`equivC_of_not_splitsWellShaped`).
- *The stars that admit an input* (`AdmitsInput S L i M x k`, HD4b's `K_M(x)`): star `k` holds a
  `+` ray at `i` whose payload, under a sort context typing the star, has the closed `x` as an
  instance. Exhaustiveness is admission at every closed input (`exhaustiveAt_iff_admitsInput`),
  and a pair of the relation is admitted at its input (`exists_admitsInput_of_arrowRel`).
- *The anchoring clause* (`LinkDiagram.AnchoredAt δ i k`): an edge of a diagram of `M ⊎ [−i(x)]`
  joins the point's vertex to a vertex of the star `k` of `M`, at its input ray.
  `AnchoredClassCount L i M x n`: the correct saturated anchored diagrams form exactly `n`
  isomorphism classes, HD4b's `A_M(x)`, counted as `DiagramClassCount` counts.
- *The diagrams of `M ⊎ [−i(x)]`*, for `M` with the arrow shape star by star (`ArrowShape`) from `i`
  to `o ≠ i`: every link joins the point's ray to an input ray (`partnerC_probeUnion`), so each
  vertex meets at most one edge (`LinkDiagram.uniqueIncidentEdge_probe`), and an anchored diagram
  is one edge between the point and its star, two vertices and one edge
  (`LinkDiagram.AnchoredAt.exists_edge`, `LinkDiagram.AnchoredAt.shape`).
- *HD4b's hand theorem, `A_M(x) ≅ K_M(x)`* (`anchoredInputProbe`), at a closed value `x` of the
  sort of `i`: (1) a star that admits `x` anchors a correct saturated diagram of two vertices, the
  point and the star (`exists_anchoredAt_of_admitsInput`); (2) the star of a correct anchored
  diagram admits `x` (`admitsInput_of_anchoredAt`, through F1's sorted ground solutions), and every
  diagram anchored at that star is isomorphic to it (`isoRel_of_anchoredAt`); (3) diagrams anchored
  at distinct stars are not isomorphic (`eq_of_isoRel_anchoredAt`). As a count
  (`anchoredInputProbe_count`, `classCount_anchored_iff`): for a list of the admitting stars, each
  once, there are `n` anchored classes iff `n` is its length.
- *The anchoring clause matters exactly at the empty member.* With a star, every saturated diagram
  is anchored (`LinkDiagram.exists_anchoredAt_of_saturated`), so all the diagram classes are
  counted by the admitting stars (`diagramClassCount_probe_iff`). With none, the point alone is the
  one diagram class, while no star admits the input and no diagram is anchored (`probe_empty`):
  HD4b's "actual raw class count is 1 but matched member count is 0".
- *HD4b's graph probes, `G_M(x, y) ≅ {k | StarJointRel … k x y}`* (`anchoredGraphProbe`,
  `anchoredGraphProbe_count`), at closed values `x` and `y` of the sorts of `i` and `o`, both
  case-typed, against `graphProbe i o x y = [−i(x)] ⊎ [+o(y)]`, the point at `1` and the consumer at
  `3` of the union. Anchored at both probes (`LinkDiagram.GraphAnchoredAt δ i o k`) means two edges
  through one vertex of the star `k`, from the point to its input ray and from the consumer to its
  output ray; such a diagram is the path point – star – consumer, three vertices and two edges
  (`LinkDiagram.GraphAnchoredAt.exists_edges`, `LinkDiagram.GraphAnchoredAt.shape`). (1) A star
  that realises `(x, y)` (`StarJointRel` with `pairValues x y`) anchors a correct saturated path
  (`exists_graphAnchoredAt_of_starJointRel`); (2) the star of a correct anchored path realises
  `(x, y)` (`starJointRel_of_graphAnchoredAt`, by F1), and paths anchored at one star are
  isomorphic (`isoRel_of_graphAnchoredAt`); (3) at distinct stars they are not
  (`eq_of_isoRel_graphAnchoredAt`). With a star in `M`, every saturated diagram is anchored at both
  probes (`LinkDiagram.exists_graphAnchoredAt_of_saturated`, `diagramClassCount_graphProbe_iff`).
  These are not D-1's `psh_graphProbe_iff`, whose domain is the R_c-shaped arrows.
- *HD4a's remark, that duplicate matches collapse into one shadow class*
  (`shadowEquiv_of_anchoredAt`, `shadowClassCount_probe_one`): any two anchored diagrams have one
  trace shadow, the stars of `M` sharing one vertex label and their input rays one end label, so
  when some star admits `x` the correct saturated diagrams form one shadow class, however many
  stars admit it.
- *The count API* that the review of #502 asks for (item 4), with no enumeration list and no
  decidability, at closed values: no anchored class iff no star admits `x`
  (`anchoredClassCount_zero_iff`), one iff exactly one does
  (`exactlyOne_admitsInput_iff_anchoredClassCount`, moved here from
  `CaseTyped.ContextSpecialization`), and `n` iff exactly `n` star indices do
  (`anchoredClassCount_iff_classCount`, `ClassCount` with equality on indices); for graph probes,
  none iff `(x, y)` is not in `R_M` (`graphAnchoredClassCount_zero_iff`), one iff exactly one star
  realises it (`exactlyOne_starJointRel_iff_graphAnchoredClassCount`), and `n` iff exactly `n` stars
  do (`graphAnchoredClassCount_iff_classCount`); the bridge from a graph probe's anchored diagram to
  `ArrowRel` (`exists_graphAnchoredAt_iff_arrowRel`, through `jointRel_singleton_iff`); and an
  admitting star's realised output (`exists_starJointRel_of_admitsInput`). Their fixtures where
  nothing matches on a member with a star are in `CaseTyped.ContextCompositionCalibration`.
- *The empty member against a graph probe* (`graphProbe_empty`), the review of #502's optional
  calibration (item 2): at apart sites the union has no link (`noLink_graphProbe_of_empty`), so its
  correct saturated diagrams form two raw classes, the point alone and the consumer alone, and none
  is anchored at both probes.

**Source contract.**
- The HD4 record, issuecomment-7327782545 (its body, line by line). HD4a, l. 7: "For any M failing
  SplitsWellShaped at its original case-typed interface L, every PSh L M T is false: PSh requires
  PairUniverse, which requires PairUniverseCore, whose H3c includes splitsMember independently of
  T … Restricting to any nonempty subset of existing tests still rejects M; the empty family
  accepts everything vacuously … the alternatives at a common input have identical shadow
  vertex/port profiles, so duplicate matches can collapse into one shadow class". HD4b, l. 11:
  "Let K_M(x) be the set of occurrence indices k whose typed input guard admits the closed input
  x. For raw per-star typed M define A_M(x) as the set of LinkDiagram.Iso classes of correct
  saturated DualC diagrams over M ⊎ point(i,x) that contain BOTH the distinguished point vertex and
  a member vertex, connected by their input ports. … Do not count shadow classes"; l. 13: "Hand
  theorem: A_M(x) ≅ K_M(x) … at the case-typed input all guards statically partner with the point
  by DualC, independently of unifiability … Ray-injectivity, connectivity, one input per member and
  one point port force one edge and two vertices … F1 sorted grounding of each typed diagram
  identifies correctness with guard matching … In empty M case input probe is an isolated correct
  saturated singleton, so the anchoring clause is essential: actual raw class count is 1 but
  matched member count is 0. No use of H3c or the shaped graph-probe iff theorem outside their
  domain"; and, for the graph probes, "G_M(x,y) ≅ {k | R_{M,k}(x,y)} (StarJointRel) … In graph test
  both member site ports must be used, giving exactly three vertices and two edges". The record's
  setting, l. 3: "generated finite nonempty sorts, apart single-leaf sites,
  finite per-star typed two-ray shape plus optional plain R00 pads; do not assume global split
  disjointness on the candidate M".
- The H-track record, issuecomment-7326503626, and the review of #497 (its "Next": "prioritize
  H3c/HD3–HD4 operational context and empty-fibre counterexamples").
- For the count API, the review of #502, item 4: "expose direct equivalences AnchoredClassCount ...
  0 iff no admitting k, ... 1 iff exists unique admitting k, and GraphAnchoredClassCount analogues
  (derive singleton using [k], necessity via representative coverage and Iso label uniqueness, no
  assumed list enumeration). Also bridge graph existence to ArrowRel via jointRel_singleton_iff;
  ideally state that every admitting star has some realized output"; and item 2: "Empty graph probe
  raw count is two disconnected singleton classes, zero anchored, at apart sites; useful optional
  calibration, not required by HD4". The record does not discuss the empty member against a graph
  probe.

**What is not claimed.**
- HD4c's `ContextOK` and HD4e's specialization (`CaseTyped.ContextSpecialization`), the per-star
  generalisation of `CaseTyped.Composition`, and HD4e's cut theorem
  (`CaseTyped.ContextComposition`) are elsewhere; HD4f's comparison with labelled bundles is not
  made.
- That the anchored count is a test, a pole or a typing judgment: it counts diagram classes of one
  probe, and is not shown to be generated by tests. No definition of Gate 0 (`P_sh`, `RcShaped`,
  `H3_c`, `≃_c`, `IsExecution`) is changed, and no execution rule is added.
- Anything at an R00 input site, where links need unifiable payloads, or for a member without the
  arrow shape. Nothing about HoTT.

**Choices made here.**
- *The probe* is `M ⊎ [−i(x)]` with `[−i(x)]` R00's one-ray constellation (`point i x`), the point
  at index `1` of the union; IC6's `pointConsumers i o x []` is the same constellation, written with
  an empty family of consumers. The graph probe is D-1's `graphProbe i o x y`, IC6's
  `pointConsumers` with one consumer, whose arrow-pair lemmas it reuses.
- *Admission* is `ExhaustiveAt`'s clause at one star and one input, with a sort context typing the
  whole star (`exhaustiveAt_iff_admitsInput` is `Iff.rfl`).
- *The anchoring clause* is stated as the record words it, an edge between the point's vertex and a
  member vertex at its input ray, and proved to be implied by saturation when the member has a star.
- *Counts* are of distinct star indices, by a list without repetition, as `calIdEtaTwo_two_pairs`
  counts occurrences, and of isomorphism classes, by `ClassCount`, as `DiagramClassCount` counts;
  never of shadows. The count API counts star indices with no list, by `ClassCount` with equality,
  and carries counts along the relation "anchored at" (`ClassCount.transferRel`).
- *Hypotheses*: typing star by star (`Typed`), the arrow shape star by star (`ArrowShape`), `i ≠ o`,
  and `i` case-typed at the sort of `x`; no `H3_c`, no split condition, no finite support. F1 takes
  a sort oracle; `SortOracle.gen` is choice-free.

**Choice.** No declaration here uses `Classical.choice`: the representatives of the classes are a
finite family (`exists_fin_family`, also inside `ClassCount.transferRel`), counts are compared by
injections (`fin_le_of_injective`), and `omega` closes no goal that is not arithmetic, since it
would argue classically.

**Ledger** (plan §4). Scope: base. Generated here: `equivC_of_not_splitsWellShaped` (G1.eqc) and
`anchoredInputProbe`, `anchoredInputProbe_count`, `anchoredGraphProbe`, `anchoredGraphProbe_count`,
`anchoredClassCount_iff_classCount`, `graphAnchoredClassCount_iff_classCount` (G1.rel), given S0.*,
with the HD4 record. Support:
the no-go and its restriction (S0.H3c), admission and an admitting star's output (S0.sequent), the
probe's rays and stars (S0.pres), its links (S0.duality), the point's typing (S0.universe), and the
diagrams, counts, the count API's zero and one cases, the bridge to `ArrowRel` and the shadows
(S0.psh). Supplied here: nothing.

**Imports.** `CaseTyped.JointRelations`, for `StarJointRel`, `pairValues` and
`jointRel_singleton_iff`; through it `CaseTyped.Shadows` (`ClassCount`, `ClassCount.transferRel`),
`CaseTyped.ArrowRelations` (`graphProbe`, `LinkDiagram.subst_eq_of_endPort`,
`sameVertexLabel_arrow`, `sameEndLabel_arrow_iff`), `CaseTyped.InternalCompleteness`
(`hasPartner_of_linkable`, `occurs_pairUnion_cases`, `occurs_pairUnion_odd`,
`plainTerm_of_typed_rayRef`, `Typed.mono`, `single_sortAt_self`, and the arrow-pair lemmas that the
graph probes read their rays and partners with: `rayRef_arrowPair`, `partnerC_arrowPair`,
`occurs_arrowPair`, `rayRef_arrowPair_point`, `rayRef_arrowPair_consumer`), `CaseTyped.CoPoints`
(`typed_familyConsumers`), `CaseTyped.ArrowPlacement`
(`ArrowShape`), `CaseTyped.Grounding` (F1: `LinkDiagram.groundCorrect_of_correct`,
`SortOracle`), `CaseTyped.TreeComponents` (`LinkDiagram.partnerC_endPort`,
`LinkDiagram.linkable_of_hasPartner`, `rayPort_ext`, `rayRef_pairUnion`),
`CaseTyped.RelationalInvariance` (`rayRef_eq_rayAt`, `exists_of_starRayAt`, `pairUnion_member`),
`CaseTyped.Roles` (`typed_point`, `rayRef_pairUnion_even`, `rayRef_pairUnion_odd`) and the library's
`FiniteMultigraph.UniqueIncidentEdge` with its lemmas on connected graphs,
`FiniteMultigraph.Connected.forall_of_closed`, `IndexBijection.ofTwo`, `IndexBijection.ofThree`,
`IndexBijection.eq_of_fin` and `fin_le_of_injective`. It imports no calibration module;
`CaseTyped.ContextCalibration`, `CaseTyped.ContextSpecialization` and
`CaseTyped.ContextComposition` import it.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

variable {S : SortSignature}

/-! ## HD4a: a malformed member split fails every test -/

section NoGo

variable {L : Location S}

/-- **A member whose splits are not well-shaped fails every test** (support; ledger S0.H3c; HD4a,
issuecomment-7327782545: "every PSh L M T is false: PSh requires PairUniverse, which requires
PairUniverseCore, whose H3c includes splitsMember independently of T"). The one line of
`Fixtures.not_psh_of_not_splits`, proved again here, since that one is in a calibration module
(`CaseTyped.RefinementCounterexamples`), which no theorem module imports. -/
theorem not_psh_of_not_splitsWellShaped {M T : RawConstellation signature}
    (h : ¬ SplitsWellShaped L M) : ¬ PSh L M T :=
  fun hp => h hp.1.core.h3c.splitsMember

/-- **Restricting the tests does not help** (support; ledger S0.H3c; HD4a: "Restricting to any
nonempty subset of existing tests still rejects M; the empty family accepts everything
vacuously"): such a member passes every test of a family exactly when the family is empty. -/
theorem forall_psh_iff_of_not_splitsWellShaped {M : RawConstellation signature}
    (h : ¬ SplitsWellShaped L M) (P : PreBehaviour signature) :
    (∀ T, P T → PSh L M T) ↔ ∀ T, ¬ P T :=
  ⟨fun hall T hT => not_psh_of_not_splitsWellShaped h (hall T hT), fun hno T hT => (hno T hT).elim⟩

/-- **Two members with malformed splits are `≃_c`** (generated; ledger G1.eqc, given S0.*; HD4a:
"Both are EquivC at the original location (both fail every test)"): no test tells them apart, so a
verdict that does is no function of their `≃_c`-class. -/
theorem equivC_of_not_splitsWellShaped {f g : RawConstellation signature}
    (hf : ¬ SplitsWellShaped L f) (hg : ¬ SplitsWellShaped L g) : EquivC L f g :=
  fun _ _ => iff_of_false (not_psh_of_not_splitsWellShaped hf) (not_psh_of_not_splitsWellShaped hg)

end NoGo

/-! ## HD4b: the stars whose guard admits an input, and the anchoring clause -/

variable (S) in
/-- **Star `k` of `M` admits the closed input `x` at `i`** (support; ledger S0.sequent; HD4b's
`K_M(x)`: "the set of occurrence indices k whose typed input guard admits the closed input x"): the
star holds a `+` ray at `i` whose payload, under a sort context typing the whole star, has `x` as a
closed sorted instance. `ExhaustiveAt`'s clause at one star and one input. -/
def AdmitsInput (L : Location S) (i : StableSite) (M : RawConstellation signature)
    (x : Term signature) (k : Nat) : Prop :=
  ∃ s Γ p π, M k = some s ∧ (∀ j, RayTyped S L Γ (s.2 j)) ∧
    s.2 p = LocalisedStellar.siteRay true i π ∧ InstanceSet S Γ π x

/-- **A pair of the relation is admitted at its input** (support; ledger S0.sequent): the star that
realises the pair admits its input. -/
theorem exists_admitsInput_of_arrowRel {L : Location S} {i o : StableSite}
    {M : RawConstellation signature} {x y : Term signature} (h : ArrowRel S L i o M x y) :
    ∃ k, AdmitsInput S L i M x k :=
  let ⟨k, s, Γ, hs, hΓ, p, _, π, _, hp, _, σ, hσ, hπ, _⟩ := h
  ⟨k, s, Γ, p, π, hs, hΓ, hp, σ, hσ, hπ⟩

/-- **Exhaustiveness is admission at every closed input** (support; ledger S0.sequent):
`ExhaustiveAt` unfolds to it. -/
theorem exhaustiveAt_iff_admitsInput {L : Location S} {i : StableSite} {τ : CaseSort S.Base}
    {M : RawConstellation signature} :
    ExhaustiveAt S L i τ M ↔ ∀ a, IsValue S τ a → ∃ k, AdmitsInput S L i M a k :=
  Iff.rfl

/-- **A diagram of `M ⊎ T` anchored at the star `k` of `M`** (support; ledger S0.psh; HD4b's
anchoring clause: "contain BOTH the distinguished point vertex and a member vertex, connected by
their input ports"): one edge has an end at a vertex of the test's star `0`, at `1` in `M ⊎ T` (the
point, when `T = [−i(x)]`), and its other end at a vertex of the member's star `k`, at a `+` ray at
`i`. It reads the diagram only. -/
def LinkDiagram.AnchoredAt {M T : RawConstellation signature} {R : LinkRelation}
    (δ : LinkDiagram (pairUnion M T) R) (i : StableSite) (k : Nat) : Prop :=
  ∃ (e : Fin δ.graph.edgeCount) (b : Bool) (π : Term signature),
    δ.map.vertex (δ.map.endPort e b).vertex = 1 ∧
      δ.map.vertex (δ.map.endPort e (!b)).vertex = 2 * k ∧
      M.rayRef k (δ.map.endPort e (!b)).position = some (LocalisedStellar.siteRay true i π)

/-- **`|A_M(x)| = n`** (support; ledger S0.psh; HD4b's `A_M(x)`): exactly `n` isomorphism classes of
correct saturated `D_c`-diagrams of `M ⊎ [−i(x)]` anchored at a star of `M`, counted by `ClassCount`
as `DiagramClassCount` counts all diagram classes. -/
def AnchoredClassCount (L : Location S) (i : StableSite) (M : RawConstellation signature)
    (x : Term signature) (n : Nat) : Prop :=
  ClassCount (fun δ : PairDiagram L M (point i x) => δ.CorrectSaturated ∧ ∃ k, δ.AnchoredAt i k)
    LinkDiagram.IsoRel n

section Probe

variable {L : Location S} {i o : StableSite} {M : RawConstellation signature}
  {x : Term signature}

/-- **The rays of `M ⊎ [−i(x)]`** (support; ledger S0.pres): the member's at the even stars, the
point's at `(1, 0)`. -/
theorem rayRef_probeUnion {n p : Nat} {r : Term signature}
    (h : (pairUnion M (point i x)).rayRef n p = some r) :
    (n % 2 = 0 ∧ M.rayRef (n / 2) p = some r) ∨
      (n = 1 ∧ p = 0 ∧ r = LocalisedStellar.siteRay false i x) := by
  rw [rayRef_pairUnion] at h
  by_cases hn : n % 2 = 0
  · rw [ite_eq_left hn] at h
    exact .inl ⟨hn, h⟩
  · rw [ite_eq_right hn] at h
    obtain ⟨h0, rfl, rfl⟩ := LocalisedStellar.oneRay_rayRef h
    exact .inr ⟨by omega, rfl, rfl⟩

/-- **The point's ray, at `(1, 0)`** (support; ledger S0.pres). -/
theorem rayRef_probeUnion_point :
    (pairUnion M (point i x)).rayRef 1 0 = some (LocalisedStellar.siteRay false i x) :=
  (rayRef_pairUnion_odd M _ 0 0).trans rfl

/-- **The stars of `M ⊎ [−i(x)]`** (support; ledger S0.pres): the member's, and the point at `1`. -/
theorem occurs_probeUnion {n : Nat} (h : Occurs (pairUnion M (point i x)) n) :
    (n % 2 = 0 ∧ Occurs M (n / 2)) ∨ n = 1 := by
  rcases occurs_pairUnion_cases h with h0 | ⟨hn, h1⟩
  · exact .inl h0
  · have := RawConstellation.ofList_isSome_iff.mp h1
    simp only [List.length_singleton] at this
    exact .inr (by omega)

/-- **The partners of `M ⊎ [−i(x)]`** (support; ledger S0.duality), for a member with the arrow
shape from `i` to `o ≠ i`: the point's ray and an input ray, each way round. An output ray has no
partner, since nothing holds a `+` ray at `o`, and a pad none, being no site ray. -/
theorem partnerC_probeUnion (hio : i ≠ o) (hM : ArrowShape i o M) {n p m q : Nat}
    (h : PartnerC L (pairUnion M (point i x)) n p m q) :
    (n = 1 ∧ p = 0 ∧ m % 2 = 0 ∧
        ∃ π, M.rayRef (m / 2) q = some (LocalisedStellar.siteRay true i π)) ∨
      (m = 1 ∧ q = 0 ∧ n % 2 = 0 ∧
        ∃ π, M.rayRef (n / 2) p = some (LocalisedStellar.siteRay true i π)) := by
  obtain ⟨xr, yr, hx, hy, c, ℓ, t, u, rfl, rfl, -, -, -⟩ := h
  rcases rayRef_probeUnion hx with ⟨hn, hx'⟩ | ⟨rfl, rfl, he⟩ <;>
    rcases rayRef_probeUnion hy with ⟨hm, hy'⟩ | ⟨rfl, rfl, he'⟩
  · exfalso
    rcases hM.sign hx' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hM.sign hy' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · cases h1
    · exact hio h2
    · exact hio h2.symm
    · cases h1
  · obtain ⟨h1, rfl, -⟩ := LocalisedStellar.siteRay_inj he'
    have hc : c = true := by cases c <;> first | rfl | cases h1
    subst hc
    exact .inr ⟨rfl, rfl, hn, t, hx'⟩
  · obtain ⟨rfl, rfl, -⟩ := LocalisedStellar.siteRay_inj he
    exact .inl ⟨rfl, rfl, hm, u, hy'⟩
  · obtain ⟨h1, -, -⟩ := LocalisedStellar.siteRay_inj he
    obtain ⟨h2, -, -⟩ := LocalisedStellar.siteRay_inj he'
    subst h1
    cases h2

/-- **The point's ray is a partner of every input ray** (support; ledger S0.duality; HD4b: "at the
case-typed input all guards statically partner with the point by DualC, independently of
unifiability"). -/
theorem partnerC_probeUnion_input (hct : L.IsCaseTyped i) (hx : PlainTerm x) {k p : Nat}
    {π : Term signature} (h : M.rayRef k p = some (LocalisedStellar.siteRay true i π))
    (hπ : PlainTerm π) : PartnerC L (pairUnion M (point i x)) (2 * k) p 1 0 :=
  ⟨_, _, (rayRef_pairUnion_even M _ k p).trans h, rayRef_probeUnion_point, true, i, π, x, rfl, rfl,
    hπ, hx, .inl hct⟩

/-- **An edge end of a diagram of `M ⊎ [−i(x)]`** (support; ledger S0.psh): the point's one ray, or
an input ray of a star of `M`. -/
theorem LinkDiagram.probe_end (hio : i ≠ o) (hM : ArrowShape i o M)
    (δ : PairDiagram L M (point i x)) (e : Fin δ.graph.edgeCount) (b : Bool) :
    (δ.map.vertex (δ.map.endPort e b).vertex = 1 ∧ (δ.map.endPort e b).position = 0) ∨
      (δ.map.vertex (δ.map.endPort e b).vertex % 2 = 0 ∧
        ∃ π, M.rayRef (δ.map.vertex (δ.map.endPort e b).vertex / 2) (δ.map.endPort e b).position =
          some (LocalisedStellar.siteRay true i π)) := by
  rcases partnerC_probeUnion hio hM (δ.partnerC_endPort e b) with ⟨h1, h0, -⟩ | ⟨-, -, hn, hπ⟩
  · exact .inl ⟨h1, h0⟩
  · exact .inr ⟨hn, hπ⟩

/-- **Each vertex of a diagram of `M ⊎ [−i(x)]` meets at most one edge** (support; ledger S0.psh;
HD4b: "Ray-injectivity, connectivity, one input per member and one point port force one edge and two
vertices"): an edge end at a vertex is at the point's one ray or at the star's one input ray
(`ArrowShape.uniq`), and no two edge ends share a port. -/
theorem LinkDiagram.uniqueIncidentEdge_probe (hio : i ≠ o) (hM : ArrowShape i o M)
    (δ : PairDiagram L M (point i x)) : δ.graph.UniqueIncidentEdge := by
  intro v e f he hf
  have hend : ∀ g : Fin δ.graph.edgeCount, (δ.graph.source g = v ∨ δ.graph.target g = v) →
      ∃ c, (δ.map.endPort g c).vertex = v := by
    rintro g (h | h)
    · exact ⟨false, h⟩
    · exact ⟨true, h⟩
  obtain ⟨b, hb⟩ := hend e he
  obtain ⟨c, hc⟩ := hend f hf
  have hpos : (δ.map.endPort e b).position = (δ.map.endPort f c).position := by
    rcases δ.probe_end hio hM e b with ⟨h1, h0⟩ | ⟨h1, π, hπ⟩ <;>
      rcases δ.probe_end hio hM f c with ⟨h1', h0'⟩ | ⟨h1', π', hπ'⟩
    · rw [h0, h0']
    · rw [hb] at h1
      rw [hc] at h1'
      omega
    · rw [hb] at h1
      rw [hc] at h1'
      omega
    · rw [hb] at hπ
      rw [hc] at hπ'
      exact hM.uniq hπ hπ'
  exact (δ.rayInjective e f b c (rayPort_ext (hb.trans hc.symm) hpos)).1

/-- **The anchoring edge of an anchored diagram, and what it fixes** (support; ledger S0.psh): it is
the
diagram's only edge, its two ends are the diagram's only vertices, the point's end is at the point's
one ray, and the star's end at its input ray. -/
theorem LinkDiagram.AnchoredAt.exists_edge (hio : i ≠ o) (hM : ArrowShape i o M)
    {δ : PairDiagram L M (point i x)} {k : Nat} (h : δ.AnchoredAt i k) :
    ∃ (e : Fin δ.graph.edgeCount) (b : Bool) (π : Term signature), (∀ f, f = e) ∧
      (∀ v, v = (δ.map.endPort e b).vertex ∨ v = (δ.map.endPort e (!b)).vertex) ∧
      δ.map.vertex (δ.map.endPort e b).vertex = 1 ∧ (δ.map.endPort e b).position = 0 ∧
      δ.map.vertex (δ.map.endPort e (!b)).vertex = 2 * k ∧
      M.rayRef k (δ.map.endPort e (!b)).position = some (LocalisedStellar.siteRay true i π) := by
  obtain ⟨e, b, π, h1, h2, hπ⟩ := h
  have hu := δ.uniqueIncidentEdge_probe hio hM
  refine ⟨e, b, π, fun f => δ.connected.edge_eq_of_uniqueIncidentEdge hu e f, fun v => ?_, h1, ?_,
    h2, hπ⟩
  · rcases δ.connected.vertex_endpoint_of_uniqueIncidentEdge hu e v with h | h <;> cases b
    · exact .inl h
    · exact .inr h
    · exact .inr h
    · exact .inl h
  · rcases δ.probe_end hio hM e b with ⟨-, h0⟩ | ⟨hev, -⟩
    · exact h0
    · rw [h1] at hev
      exact absurd hev (by decide)

/-- **An anchored diagram is one edge between the point and its star** (support; ledger S0.psh;
HD4b): two
vertices, one edge, and every vertex at the point or at the star. -/
theorem LinkDiagram.AnchoredAt.shape (hio : i ≠ o) (hM : ArrowShape i o M)
    {δ : PairDiagram L M (point i x)} {k : Nat} (h : δ.AnchoredAt i k) :
    δ.graph.vertexCount = 2 ∧ δ.graph.edgeCount = 1 ∧
      ∀ v, δ.map.vertex v = 1 ∨ δ.map.vertex v = 2 * k := by
  obtain ⟨e, b, π, he, hends, h1, -, h2, -⟩ := h.exists_edge hio hM
  have hne : (δ.map.endPort e b).vertex ≠ (δ.map.endPort e (!b)).vertex := fun h => by
    rw [h, h2] at h1
    omega
  refine ⟨(IndexBijection.ofTwo _ _ hne hends).eq_of_fin.symm, ?_, fun v => ?_⟩
  · have hpos : 0 < δ.graph.edgeCount := e.pos
    rcases Nat.lt_or_ge δ.graph.edgeCount 2 with hlt | hge
    · omega
    · exact absurd (congrArg Fin.val ((he ⟨0, by omega⟩).trans (he ⟨1, by omega⟩).symm))
        (by simp)
  · rcases hends v with rfl | rfl
    · exact .inl h1
    · exact .inr h2

/-- **HD4b (1): a star that admits the input anchors a correct saturated diagram of two vertices**
(support; ledger S0.psh): the point and the star, linked at the star's input ray, solved by the
closed sorted substitution that sends the guard to `x`, and saturated since the point's ray and the
star's input ray are the only rays with a partner. -/
theorem exists_anchoredAt_of_admitsInput (hio : i ≠ o) (hcti : L.IsCaseTyped i)
    (hM : ArrowShape i o M) (hx : PlainTerm x) (hxg : Term.Ground x) {k : Nat}
    (h : AdmitsInput S L i M x k) :
    ∃ δ : PairDiagram L M (point i x), δ.CorrectSaturated ∧ δ.AnchoredAt i k ∧
      δ.graph.vertexCount = 2 ∧ δ.graph.edgeCount = 1 := by
  obtain ⟨s, Γ, p, π, hs, hΓ, hp, σ, -, hσπ⟩ := h
  have hπp : PlainTerm π := by
    have hr := hΓ p
    rw [hp] at hr
    rcases payload_of_rayTyped hr with ⟨τ, -, hin⟩ | ⟨-, hr00⟩
    · exact InTWith.plainTerm hin
    · exact hr00.1
  have hpk : M.rayRef k p.val = some (LocalisedStellar.siteRay true i π) := by
    rw [rayRef_eq_rayAt hs, starRayAt_val, hp]
  obtain ⟨r₁, hr₁i, hr₁v⟩ := RawConstellation.exists_ray_of_rayRef
    (rayRef_probeUnion_point (M := M) (i := i) (x := x))
  obtain ⟨r₂, hr₂i, hr₂v⟩ := RawConstellation.exists_ray_of_rayRef
    ((rayRef_pairUnion_even M (point i x) k p.val).trans hpk)
  have hlink : DualC L r₁.value r₂.value := by
    rw [hr₁v, hr₂v]
    exact ⟨false, i, x, π, rfl, rfl, hx, hπp, .inl hcti⟩
  let δ := LinkDiagram.ofLink r₁ r₂ hlink
  refine ⟨δ, ⟨?_, ?_⟩, ⟨⟨0, Nat.one_pos⟩, false, π, rfl, rfl, ?_⟩, rfl, rfl⟩
  · refine δ.correct_of_solves (ξ := fun _ => σ) fun e => ?_
    refine (δ.edgeHolds_iff_payloads (e := e) hr₁v hr₂v hx hπp).mpr ?_
    rw [LocalisedStellar.subst_eq_self_of_ground hxg, hσπ]
  · rintro ⟨v, pos⟩ hl
    obtain ⟨j, q, hP⟩ := hasPartner_of_linkable hl
    rcases fin_two_eq_zero_or_one v with rfl | rfl
    · change PartnerC L _ 1 pos j q at hP
      rcases partnerC_probeUnion hio hM hP with ⟨-, rfl, -⟩ | ⟨-, -, h0, -⟩
      · exact ⟨⟨0, Nat.one_pos⟩, false, rayPort_ext rfl hr₁i⟩
      · exact absurd h0 (by decide)
    · change PartnerC L _ (2 * k) pos j q at hP
      rcases partnerC_probeUnion hio hM hP with ⟨h1, -⟩ | ⟨-, -, -, π', hπ'⟩
      · exfalso
        omega
      · rw [show 2 * k / 2 = k by omega] at hπ'
        exact ⟨⟨0, Nat.one_pos⟩, true, rayPort_ext rfl (hr₂i.trans (hM.uniq hpk hπ'))⟩
  · show M.rayRef k r₂.index.val = _
    rw [hr₂i]
    exact hpk

/-- **HD4b (2), the guard: the star of a correct anchored diagram admits the input** (support;
ledger S0.psh; F1): a sorted ground solution (`groundCorrect_of_correct`) sends the star's input
payload to the point's closed payload, with a sort context typing the star. -/
theorem admitsInput_of_anchoredAt (O : SortOracle S) (hMT : Typed S L M)
    (hpT : Typed S L (point i x)) (hx : PlainTerm x) (hxg : Term.Ground x)
    {δ : PairDiagram L M (point i x)} (hδ : δ.Correct) {k : Nat} (h : δ.AnchoredAt i k) :
    AdmitsInput S L i M x k := by
  obtain ⟨e, b, π, h1, h2, hπ⟩ := h
  obtain ⟨ξ, hξ⟩ := δ.groundCorrect_of_correct O (δ.starTyped_of_typed (typed_pairUnion hMT hpT))
    (LinkDiagram.siteEdges_of_dualC δ) hδ
  obtain ⟨Γ, hΓ, hcl, -⟩ := hξ.sorted (δ.map.endPort e (!b)).vertex
  have hs : M k = some (δ.starAt (δ.map.endPort e (!b)).vertex) := by
    have e' : pairUnion M (point i x) (δ.map.vertex (δ.map.endPort e (!b)).vertex) = M k := by
      rw [h2, pairUnion_member]
    exact e'.symm.trans (Option.some_get _).symm
  have hX₀ : (pairUnion M (point i x)).rayRef (δ.map.vertex (δ.map.endPort e (!b)).vertex)
      (δ.map.endPort e (!b)).position = some (LocalisedStellar.siteRay true i π) := by
    rw [h2, rayRef_pairUnion_even]
    exact hπ
  have hX₁ : (pairUnion M (point i x)).rayRef (δ.map.vertex (δ.map.endPort e (!!b)).vertex)
      (δ.map.endPort e (!!b)).position = some (LocalisedStellar.siteRay false i x) := by
    have hr := δ.rayRef_endPort e (!!b)
    rw [Bool.not_not] at hr ⊢
    rcases rayRef_probeUnion hr with ⟨hev, -⟩ | ⟨-, -, he⟩
    · rw [h1] at hev
      exact absurd hev (by decide)
    · rw [hr, he]
  have heq := LinkDiagram.subst_eq_of_endPort hξ.solves (e := e) (b := !b)
    (v := (δ.map.endPort e (!b)).vertex) (p := (δ.map.endPort e (!b)).position) rfl hX₀
    (plainTerm_of_typed_rayRef hMT hπ) hX₁ hx
  rw [LocalisedStellar.subst_eq_self_of_ground hxg] at heq
  obtain ⟨p', hp', -⟩ := exists_of_starRayAt ((rayRef_eq_rayAt hs _).symm.trans hπ)
  exact ⟨_, Γ, p', π, hs, hΓ, hp', _, hcl, heq⟩

/-- **HD4b (2), the class: two diagrams anchored at one star are isomorphic** (support; ledger
S0.psh): each
is one edge between the point and the star, at the point's one ray and the star's one input ray
(`ArrowShape.uniq`), so the vertex bijection that keeps the point and the star, and the bijection of
the two edges, keep star labels and ports. No correctness is used. -/
theorem isoRel_of_anchoredAt (hio : i ≠ o) (hM : ArrowShape i o M)
    {δ ε : PairDiagram L M (point i x)} {k : Nat} (hδ : δ.AnchoredAt i k)
    (hε : ε.AnchoredAt i k) : δ.IsoRel ε := by
  obtain ⟨e, b, π, hedge, hcov, h1, h0, h2, hπ⟩ := hδ.exists_edge hio hM
  obtain ⟨e', b', π', hedge', hcov', h1', h0', h2', hπ'⟩ := hε.exists_edge hio hM
  have hpos := hM.uniq hπ hπ'
  have h21 : ¬ δ.map.vertex (δ.map.endPort e (!b)).vertex = 1 := by rw [h2]; omega
  have h21' : ¬ ε.map.vertex (ε.map.endPort e' (!b')).vertex = 1 := by rw [h2']; omega
  have hlab : ∀ v, δ.map.vertex v = 1 → v = (δ.map.endPort e b).vertex := fun v hv => by
    rcases hcov v with h | h
    · exact h
    · rw [h] at hv
      exact absurd hv h21
  have hnot : ∀ v, ¬ δ.map.vertex v = 1 → v = (δ.map.endPort e (!b)).vertex := fun v hv => by
    rcases hcov v with h | h
    · rw [h] at hv
      exact absurd h1 hv
    · exact h
  have hlab' : ∀ v, ε.map.vertex v = 1 → v = (ε.map.endPort e' b').vertex := fun v hv => by
    rcases hcov' v with h | h
    · exact h
    · rw [h] at hv
      exact absurd hv h21'
  have hnot' : ∀ v, ¬ ε.map.vertex v = 1 → v = (ε.map.endPort e' (!b')).vertex := fun v hv => by
    rcases hcov' v with h | h
    · rw [h] at hv
      exact absurd h1' hv
    · exact h
  let V : IndexBijection (Fin δ.graph.vertexCount) (Fin ε.graph.vertexCount) :=
    { forward := fun v => if δ.map.vertex v = 1 then (ε.map.endPort e' b').vertex
        else (ε.map.endPort e' (!b')).vertex
      backward := fun v => if ε.map.vertex v = 1 then (δ.map.endPort e b).vertex
        else (δ.map.endPort e (!b)).vertex
      leftInv := fun v => by
        by_cases hv : δ.map.vertex v = 1
        · rw [ite_eq_left hv, ite_eq_left h1']
          exact (hlab v hv).symm
        · rw [ite_eq_right hv, ite_eq_right h21']
          exact (hnot v hv).symm
      rightInv := fun v => by
        by_cases hv : ε.map.vertex v = 1
        · rw [ite_eq_left hv, ite_eq_left h1]
          exact (hlab' v hv).symm
        · rw [ite_eq_right hv, ite_eq_right h21]
          exact (hnot' v hv).symm }
  let E : IndexBijection (Fin δ.graph.edgeCount) (Fin ε.graph.edgeCount) :=
    { forward := fun _ => e'
      backward := fun _ => e
      leftInv := fun f => (hedge f).symm
      rightInv := fun f => (hedge' f).symm }
  have hVu : V.forward (δ.map.endPort e b).vertex = (ε.map.endPort e' b').vertex :=
    ite_eq_left h1
  have hVw : V.forward (δ.map.endPort e (!b)).vertex = (ε.map.endPort e' (!b')).vertex :=
    ite_eq_right h21
  have hbm : mapRayPort V (δ.map.endPort e b) = ε.map.endPort e' b' :=
    rayPort_ext hVu (h0.trans h0'.symm)
  have hnbm : mapRayPort V (δ.map.endPort e (!b)) = ε.map.endPort e' (!b') :=
    rayPort_ext hVw hpos
  refine ⟨{ vertex := V, edge := E, starLabel := fun v => ?_, rayLink := fun f => ?_ }⟩
  · by_cases hv : δ.map.vertex v = 1
    · rw [hv]
      show 1 = ε.map.vertex (if δ.map.vertex v = 1 then _ else _)
      rw [ite_eq_left hv, h1']
    · rw [hnot v hv, hVw, h2, h2']
  · obtain rfl := hedge f
    show SameUndirectedLink (mapRayPort V (δ.map.endPort f false))
      (mapRayPort V (δ.map.endPort f true)) (ε.map.endPort e' false) (ε.map.endPort e' true)
    cases b <;> cases b'
    · exact .inl ⟨hbm, hnbm⟩
    · exact .inr ⟨hbm, hnbm⟩
    · exact .inr ⟨hnbm, hbm⟩
    · exact .inl ⟨hnbm, hbm⟩

/-- **HD4b (3): diagrams anchored at distinct stars are not isomorphic** (support; ledger S0.psh):
an
isomorphism keeps star labels, and the vertices of an anchored diagram are at the point, `1`, and
at its star. -/
theorem eq_of_isoRel_anchoredAt (hio : i ≠ o) (hM : ArrowShape i o M)
    {δ ε : PairDiagram L M (point i x)} {k k' : Nat} (hδ : δ.AnchoredAt i k)
    (hε : ε.AnchoredAt i k') (h : δ.IsoRel ε) : k = k' := by
  obtain ⟨iso⟩ := h
  obtain ⟨e, b, π, -, -, -, -, h2, -⟩ := hδ.exists_edge hio hM
  have hl := iso.starLabel (δ.map.endPort e (!b)).vertex
  rw [h2] at hl
  rcases (hε.shape hio hM).2.2 (iso.vertex.forward (δ.map.endPort e (!b)).vertex) with h | h <;>
    rw [h] at hl <;> omega

/-- **Every edge anchors its diagram** (support; ledger S0.psh): its one end is at the point, its
other at a star's input ray. -/
theorem LinkDiagram.exists_anchoredAt_of_edge (hio : i ≠ o) (hM : ArrowShape i o M)
    (δ : PairDiagram L M (point i x)) (e : Fin δ.graph.edgeCount) : ∃ k, δ.AnchoredAt i k := by
  rcases partnerC_probeUnion hio hM (δ.partnerC_endPort e false) with
    ⟨h1, -, hm, π, hπ⟩ | ⟨h1, -, hn, π, hπ⟩
  · exact ⟨δ.map.vertex (δ.map.endPort e true).vertex / 2, e, false, π, h1,
      show δ.map.vertex (δ.map.endPort e true).vertex =
        2 * (δ.map.vertex (δ.map.endPort e true).vertex / 2) by
          change δ.map.vertex (δ.map.endPort e true).vertex % 2 = 0 at hm
          omega, hπ⟩
  · exact ⟨δ.map.vertex (δ.map.endPort e false).vertex / 2, e, true, π, h1,
      show δ.map.vertex (δ.map.endPort e false).vertex =
        2 * (δ.map.vertex (δ.map.endPort e false).vertex / 2) by omega, hπ⟩

/-- **Against a member with a star, a saturated diagram has an edge** (support; ledger S0.psh): the
vertex `0` holds a ray with a partner, the point's or a star's input ray. -/
theorem LinkDiagram.edgeCount_pos_probe (hcti : L.IsCaseTyped i) (hM : ArrowShape i o M)
    (hMT : Typed S L M) (hx : PlainTerm x) {k₀ : Nat} (hk₀ : Occurs M k₀)
    {δ : PairDiagram L M (point i x)} (hδ : δ.Saturated) : 0 < δ.graph.edgeCount := by
  have v₀ : Fin δ.graph.vertexCount := ⟨0, δ.connected.1⟩
  obtain ⟨p, hp⟩ : ∃ p, HasPartner L (pairUnion M (point i x)) (δ.map.vertex v₀) p := by
    rcases occurs_probeUnion (δ.map.vertexDefined v₀) with ⟨hev, hocc⟩ | h1
    · obtain ⟨p, π, hp⟩ := hM.input _ hocc
      refine ⟨p, 1, 0, ?_⟩
      rw [show δ.map.vertex v₀ = 2 * (δ.map.vertex v₀ / 2) by omega]
      exact partnerC_probeUnion_input hcti hx hp (plainTerm_of_typed_rayRef hMT hp)
    · obtain ⟨p, π, hp⟩ := hM.input k₀ hk₀
      refine ⟨0, 2 * k₀, p, ?_⟩
      rw [h1]
      exact (partnerC_probeUnion_input hcti hx hp (plainTerm_of_typed_rayRef hMT hp)).symm
  obtain ⟨e, -, -⟩ := hδ ⟨v₀, p⟩ (LinkDiagram.linkable_of_hasPartner hp)
  exact e.pos

/-- **Against a member with a star, every saturated diagram is anchored** (support; ledger S0.psh):
so the anchoring clause excludes nothing there. -/
theorem LinkDiagram.exists_anchoredAt_of_saturated (hio : i ≠ o) (hcti : L.IsCaseTyped i)
    (hM : ArrowShape i o M) (hMT : Typed S L M) (hx : PlainTerm x) {k₀ : Nat} (hk₀ : Occurs M k₀)
    {δ : PairDiagram L M (point i x)} (hδ : δ.Saturated) : ∃ k, δ.AnchoredAt i k :=
  δ.exists_anchoredAt_of_edge hio hM ⟨0, δ.edgeCount_pos_probe hcti hM hMT hx hk₀ hδ⟩

/-- **Against a member with no star, `M ⊎ [−i(x)]` has no link** (support; ledger S0.duality): its
one ray is the point's. -/
theorem noLink_probe_of_empty (hM₀ : ∀ k, ¬ Occurs M k) :
    LinkEdge (pairUnion M (point i x)) (DualC L) → False := by
  intro d
  obtain ⟨c, ℓ, t, u, hx', hy', -⟩ := d.link
  have hr₁ := d.left.rayRef_eq
  have hr₂ := d.right.rayRef_eq
  rw [hx'] at hr₁
  rw [hy'] at hr₂
  rcases rayRef_probeUnion hr₁ with ⟨-, hm⟩ | ⟨-, -, he⟩
  · exact hM₀ _ (RawConstellation.isSome_of_rayRef hm)
  · rcases rayRef_probeUnion hr₂ with ⟨-, hm⟩ | ⟨-, -, he'⟩
    · exact hM₀ _ (RawConstellation.isSome_of_rayRef hm)
    · have h1 := (LocalisedStellar.siteRay_inj he).1
      have h2 := (LocalisedStellar.siteRay_inj he').1
      subst h1
      cases h2

/-- **The empty member: the point alone is the one diagram class, and nothing is anchored**
(support; ledger S0.psh; HD4b, l. 13: "In empty M case input probe is an isolated correct saturated
singleton, so the anchoring clause is essential: actual raw class count is 1 but matched member
count is 0"): no star admits the input, no diagram is anchored, the one-vertex diagram of the point
is correct and saturated, and every correct saturated diagram is isomorphic to it. -/
theorem probe_empty (hM₀ : ∀ k, ¬ Occurs M k) :
    (∀ k, ¬ AdmitsInput S L i M x k) ∧
      (∀ (δ : PairDiagram L M (point i x)) k, ¬ δ.AnchoredAt i k) ∧
      (∃ h1 : Occurs (pairUnion M (point i x)) 1,
        (LinkDiagram.single (pairUnion M (point i x)) (DualC L) 1 h1).CorrectSaturated) ∧
      DiagramClassCount (pairUnion M (point i x)) (DualC L) 1 := by
  have hR := noLink_probe_of_empty (L := L) (i := i) (x := x) hM₀
  have h1 : Occurs (pairUnion M (point i x)) 1 := occurs_pairUnion_odd (k := 0) rfl
  refine ⟨fun k ⟨s, _, _, _, hs, _⟩ => hM₀ k (by rw [Occurs, hs]; rfl),
    fun δ k ⟨_, _, _, _, _, hπ⟩ => hM₀ k (RawConstellation.isSome_of_rayRef hπ),
    ⟨h1, LinkDiagram.single_correctSaturated hR 1 h1⟩,
    fun _ => LinkDiagram.single _ _ 1 h1, fun _ => LinkDiagram.single_correctSaturated hR 1 h1,
    fun a b _ => Fin.ext (by have := a.isLt; have := b.isLt; omega), fun δ _ => ⟨0, ?_⟩⟩
  have hedge : Fin δ.graph.edgeCount → False := fun e => hR (δ.map.edge e)
  have hz : δ.graph.edgeCount = 0 := by
    rcases Nat.eq_zero_or_pos δ.graph.edgeCount with h | h
    · exact h
    · exact (hedge ⟨0, h⟩).elim
  have hv : ∀ u v : Fin δ.graph.vertexCount, u = v := δ.connected.vertex_eq_of_edgeless hz
  have hlab : ∀ v, δ.map.vertex v = 1 := fun v => by
    rcases occurs_probeUnion (δ.map.vertexDefined v) with ⟨-, hocc⟩ | h
    · exact (hM₀ _ hocc).elim
    · exact h
  exact ⟨{ vertex := { forward := fun _ => ⟨0, Nat.one_pos⟩,
                       backward := fun _ => ⟨0, δ.connected.1⟩,
                       leftInv := fun _ => hv _ _,
                       rightInv := fun v => Fin.ext (by
                         have h : v.val < 1 := v.isLt
                         show 0 = v.val
                         omega) },
           edge := { forward := fun e => (hedge e).elim, backward := fun e => e.elim0,
                     leftInv := fun e => (hedge e).elim, rightInv := fun e => e.elim0 },
           starLabel := hlab,
           rayLink := fun e => (hedge e).elim }⟩

/-- **The anchored classes are counted by the admitting stars** (support; ledger S0.psh): for a
list `ks`
of the stars that admit `x`, each once, the correct saturated anchored diagrams have exactly `n`
isomorphism classes iff `n` is its length. Both ways without choice: the representatives are a
finite family (`exists_fin_family`), and injections both ways compare the counts
(`fin_le_of_injective`). -/
theorem classCount_anchored_iff (O : SortOracle S) (hio : i ≠ o) (hcti : L.IsCaseTyped i)
    (hM : ArrowShape i o M) (hMT : Typed S L M) (hpT : Typed S L (point i x)) (hx : PlainTerm x)
    (hxg : Term.Ground x) {ks : List Nat} (hks : ks.Nodup)
    (hmem : ∀ k, k ∈ ks ↔ AdmitsInput S L i M x k) (n : Nat) :
    AnchoredClassCount L i M x n ↔ n = ks.length := by
  -- every star of the list anchors a correct saturated diagram
  have hex : ∀ m : Fin ks.length, ∃ δ : PairDiagram L M (point i x),
      δ.CorrectSaturated ∧ δ.AnchoredAt i ks[m] := fun m => by
    obtain ⟨δ, hδ, hδk, -⟩ := exists_anchoredAt_of_admitsInput hio hcti hM hx hxg
      ((hmem _).mp (List.getElem_mem m.isLt))
    exact ⟨δ, hδ, hδk⟩
  -- the star of a correct anchored diagram is in the list
  have hin : ∀ δ : PairDiagram L M (point i x), δ.Correct → ∀ k, δ.AnchoredAt i k →
      ∃ m : Fin ks.length, ks[m] = k := fun δ hδ k hk => by
    obtain ⟨m, hm, he⟩ := List.mem_iff_getElem.mp
      ((hmem k).mpr (admitsInput_of_anchoredAt O hMT hpT hx hxg hδ hk))
    exact ⟨⟨m, hm⟩, he⟩
  constructor
  · rintro ⟨rep, hP, hdist, hcov⟩
    obtain ⟨g, hg⟩ := exists_fin_family
        (P := fun (j : Fin n) (m : Fin ks.length) => (rep j).AnchoredAt i ks[m]) fun j => by
      obtain ⟨k, hk⟩ := (hP j).2
      obtain ⟨m, rfl⟩ := hin _ (hP j).1.1 k hk
      exact ⟨m, hk⟩
    obtain ⟨h, hh⟩ := exists_fin_family
        (P := fun (m : Fin ks.length) (j : Fin n) => (rep j).AnchoredAt i ks[m]) fun m => by
      obtain ⟨δ, hδ, hδk⟩ := hex m
      obtain ⟨j, hj⟩ := hcov δ ⟨hδ, _, hδk⟩
      obtain ⟨k', hk'⟩ := (hP j).2
      rw [eq_of_isoRel_anchoredAt hio hM hδk hk' hj]
      exact ⟨j, hk'⟩
    have hginj : Function.Injective g := fun j j' hjj' =>
      hdist j j' (isoRel_of_anchoredAt hio hM (hg j) (by rw [hjj']; exact hg j'))
    have hhinj : Function.Injective h := fun m m' hmm' => by
      have hk := eq_of_isoRel_anchoredAt hio hM (hh m) (by rw [hmm']; exact hh m')
        ⟨LinkDiagram.Iso.refl _⟩
      exact Fin.ext ((List.Nodup.getElem_inj hks).mp hk)
    have := fin_le_of_injective g hginj
    have := fin_le_of_injective h hhinj
    omega
  · rintro rfl
    obtain ⟨rep, hrep⟩ := exists_fin_family hex
    refine ⟨rep, fun m => ⟨(hrep m).1, _, (hrep m).2⟩, fun m m' hmm' => ?_,
      fun δ ⟨hδ, k, hk⟩ => ?_⟩
    · exact Fin.ext ((List.Nodup.getElem_inj hks).mp
        (eq_of_isoRel_anchoredAt hio hM (hrep m).2 (hrep m').2 hmm'))
    · obtain ⟨m, rfl⟩ := hin δ hδ.1 k hk
      exact ⟨m, isoRel_of_anchoredAt hio hM hk (hrep m).2⟩

/-- **Against a member with a star, every diagram class is anchored, and counted by the admitting
stars** (support; ledger S0.psh): the raw diagram classes of `M ⊎ [−i(x)]` are the anchored ones
(`LinkDiagram.exists_anchoredAt_of_saturated`). -/
theorem diagramClassCount_probe_iff (O : SortOracle S) (hio : i ≠ o) (hcti : L.IsCaseTyped i)
    (hM : ArrowShape i o M) (hMT : Typed S L M) (hpT : Typed S L (point i x)) (hx : PlainTerm x)
    (hxg : Term.Ground x) {k₀ : Nat} (hk₀ : Occurs M k₀) {ks : List Nat} (hks : ks.Nodup)
    (hmem : ∀ k, k ∈ ks ↔ AdmitsInput S L i M x k) (n : Nat) :
    DiagramClassCount (pairUnion M (point i x)) (DualC L) n ↔ n = ks.length := by
  have hP : (fun δ : PairDiagram L M (point i x) => δ.CorrectSaturated) =
      fun δ => δ.CorrectSaturated ∧ ∃ k, δ.AnchoredAt i k :=
    funext fun δ => propext ⟨fun h => ⟨h, δ.exists_anchoredAt_of_saturated hio hcti hM hMT hx hk₀
      h.2⟩, fun h => h.1⟩
  show ClassCount (fun δ : PairDiagram L M (point i x) => δ.CorrectSaturated)
    LinkDiagram.IsoRel n ↔ _
  rw [hP]
  exact classCount_anchored_iff O hio hcti hM hMT hpT hx hxg hks hmem n

/-- **HD4a's remark: anchored diagrams have one trace shadow** (support; ledger S0.psh; HD4a: "the
alternatives at a common input have identical shadow vertex/port profiles, so duplicate matches can
collapse into one shadow class"): two diagrams anchored at any two stars of an arrow-shaped `M` are
shadow-equivalent, since the stars of `M` share one vertex label (`sameVertexLabel_arrow`) and their
input rays one end label (`sameEndLabel_arrow_iff`). So the shadow count does not see how many stars
admit the input, where the diagram classes do. -/
theorem shadowEquiv_of_anchoredAt (hio : i ≠ o) (hcti : L.IsCaseTyped i) (hM : ArrowShape i o M)
    {δ ε : PairDiagram L M (point i x)} {k k' : Nat} (hδ : δ.AnchoredAt i k)
    (hε : ε.AnchoredAt i k') : ShadowEquiv L M (point i x) δ ε := by
  obtain ⟨e, b, π, hedge, hcov, h1, h0, h2, hπ⟩ := hδ.exists_edge hio hM
  obtain ⟨e', b', π', hedge', hcov', h1', h0', h2', hπ'⟩ := hε.exists_edge hio hM
  have hk : Occurs M k := RawConstellation.isSome_of_rayRef hπ
  have hk' : Occurs M k' := RawConstellation.isSome_of_rayRef hπ'
  have h21 : ¬ δ.map.vertex (δ.map.endPort e (!b)).vertex = 1 := by rw [h2]; omega
  have h21' : ¬ ε.map.vertex (ε.map.endPort e' (!b')).vertex = 1 := by rw [h2']; omega
  have hlab : ∀ v, δ.map.vertex v = 1 → v = (δ.map.endPort e b).vertex := fun v hv => by
    rcases hcov v with h | h
    · exact h
    · rw [h] at hv
      exact absurd hv h21
  have hnot : ∀ v, ¬ δ.map.vertex v = 1 → v = (δ.map.endPort e (!b)).vertex := fun v hv => by
    rcases hcov v with h | h
    · rw [h] at hv
      exact absurd h1 hv
    · exact h
  have hlab' : ∀ v, ε.map.vertex v = 1 → v = (ε.map.endPort e' b').vertex := fun v hv => by
    rcases hcov' v with h | h
    · exact h
    · rw [h] at hv
      exact absurd hv h21'
  have hnot' : ∀ v, ¬ ε.map.vertex v = 1 → v = (ε.map.endPort e' (!b')).vertex := fun v hv => by
    rcases hcov' v with h | h
    · rw [h] at hv
      exact absurd h1' hv
    · exact h
  let V : IndexBijection (Fin δ.graph.vertexCount) (Fin ε.graph.vertexCount) :=
    { forward := fun v => if δ.map.vertex v = 1 then (ε.map.endPort e' b').vertex
        else (ε.map.endPort e' (!b')).vertex
      backward := fun v => if ε.map.vertex v = 1 then (δ.map.endPort e b).vertex
        else (δ.map.endPort e (!b)).vertex
      leftInv := fun v => by
        by_cases hv : δ.map.vertex v = 1
        · rw [ite_eq_left hv, ite_eq_left h1']
          exact (hlab v hv).symm
        · rw [ite_eq_right hv, ite_eq_right h21']
          exact (hnot v hv).symm
      rightInv := fun v => by
        by_cases hv : ε.map.vertex v = 1
        · rw [ite_eq_left hv, ite_eq_left h1]
          exact (hlab' v hv).symm
        · rw [ite_eq_right hv, ite_eq_right h21]
          exact (hnot' v hv).symm }
  let E : IndexBijection (Fin δ.graph.edgeCount) (Fin ε.graph.edgeCount) :=
    { forward := fun _ => e'
      backward := fun _ => e
      leftInv := fun f => (hedge f).symm
      rightInv := fun f => (hedge' f).symm }
  have hVu : V.forward (δ.map.endPort e b).vertex = (ε.map.endPort e' b').vertex :=
    ite_eq_left h1
  have hVw : V.forward (δ.map.endPort e (!b)).vertex = (ε.map.endPort e' (!b')).vertex :=
    ite_eq_right h21
  refine ⟨{ vertex := V, edge := E, vertexLabel := fun v lab => ?_, edgeEnds := fun f => ?_ }⟩
  · by_cases hv : δ.map.vertex v = 1
    · rw [hv]
      show _ ↔ VertexLabelOf L M (point i x)
        (ε.map.vertex (if δ.map.vertex v = 1 then _ else _)) lab
      rw [ite_eq_left hv, h1']
    · rw [hnot v hv, hVw, h2, h2']
      exact sameVertexLabel_arrow hcti hM hk hk' lab
  · obtain rfl := hedge f
    refine ⟨b ^^ b', fun c => ?_⟩
    have hc : c = b ∨ c = !b := by cases c <;> cases b <;> simp
    rcases hc with rfl | rfl
    · rw [show (c ^^ (c ^^ b')) = b' by cases c <;> cases b' <;> rfl]
      refine ⟨hVu, fun lab => ?_⟩
      rw [h1, h0, h1', h0']
    · rw [show ((!b) ^^ (b ^^ b')) = !b' by cases b <;> cases b' <;> rfl]
      refine ⟨hVw, fun lab => ?_⟩
      rw [h2, h2']
      exact (sameEndLabel_arrow_iff hcti hM hk hk' hπ hπ').mpr ⟨rfl, rfl⟩ lab

/-- **One trace shadow, however many stars admit the input** (support; ledger S0.psh; HD4a): when
some star admits `x`, the correct saturated diagrams of `M ⊎ [−i(x)]` form exactly one shadow class.
They are all anchored (`LinkDiagram.exists_anchoredAt_of_saturated`), and anchored diagrams are
shadow-equivalent (`shadowEquiv_of_anchoredAt`). This is the shadow count alone, not `P_sh`, which
also asks the pair to be in `𝒰_c`. -/
theorem shadowClassCount_probe_one (hio : i ≠ o) (hcti : L.IsCaseTyped i)
    (hM : ArrowShape i o M) (hMT : Typed S L M) (hx : PlainTerm x) (hxg : Term.Ground x) {k : Nat}
    (hk : AdmitsInput S L i M x k) : ShadowClassCount L M (point i x) 1 := by
  obtain ⟨δ₀, hδ₀, hδ₀k, -⟩ := exists_anchoredAt_of_admitsInput hio hcti hM hx hxg hk
  have hk₀ : Occurs M k := let ⟨_, _, _, _, hs, _⟩ := hk; by rw [Occurs, hs]; rfl
  refine ⟨fun _ => δ₀, fun _ => hδ₀,
    fun a b _ => Fin.ext (by have := a.isLt; have := b.isLt; omega),
    fun δ hδ => ⟨⟨0, Nat.one_pos⟩, ?_⟩⟩
  obtain ⟨k', hk'⟩ := δ.exists_anchoredAt_of_saturated hio hcti hM hMT hx hk₀ hδ.2
  exact shadowEquiv_of_anchoredAt hio hcti hM hk' hδ₀k

end Probe

/-! ## HD4b's graph probes: `G_M(x, y)` -/

/-- **A diagram of `M ⊎ T` anchored at both probes through the star `k` of `M`** (support; ledger
S0.psh; HD4b, l. 11: "Analogous G_M(x,y) uses graphProbe and requires both probe vertices plus a
member vertex"): an edge joins the test's star `0`, at `1` in `M ⊎ T` (the point `[−i(x)]` of the
graph probe), to a vertex of the star `k` of `M` at a `+` ray at `i`, and an edge joins the test's
star `1`, at `3` (the consumer `[+o(y)]`), to the same vertex at a `−` ray at `o`. -/
def LinkDiagram.GraphAnchoredAt {M T : RawConstellation signature} {R : LinkRelation}
    (δ : LinkDiagram (pairUnion M T) R) (i o : StableSite) (k : Nat) : Prop :=
  ∃ (e₁ e₂ : Fin δ.graph.edgeCount) (b₁ b₂ : Bool) (π t : Term signature),
    δ.map.vertex (δ.map.endPort e₁ b₁).vertex = 1 ∧ δ.map.vertex (δ.map.endPort e₂ b₂).vertex = 3 ∧
      (δ.map.endPort e₁ (!b₁)).vertex = (δ.map.endPort e₂ (!b₂)).vertex ∧
      δ.map.vertex (δ.map.endPort e₁ (!b₁)).vertex = 2 * k ∧
      M.rayRef k (δ.map.endPort e₁ (!b₁)).position = some (LocalisedStellar.siteRay true i π) ∧
      M.rayRef k (δ.map.endPort e₂ (!b₂)).position = some (LocalisedStellar.siteRay false o t)

/-- **`|G_M(x, y)| = n`** (support; ledger S0.psh; HD4b's `G_M(x, y)`): exactly `n` isomorphism
classes of correct saturated `D_c`-diagrams of `M ⊎ ([−i(x)] ⊎ [+o(y)])` anchored at both probes
through a star of `M`. -/
def GraphAnchoredClassCount (L : Location S) (i o : StableSite) (M : RawConstellation signature)
    (x y : Term signature) (n : Nat) : Prop :=
  ClassCount (fun δ : PairDiagram L M (graphProbe i o x y) =>
    δ.CorrectSaturated ∧ ∃ k, δ.GraphAnchoredAt i o k) LinkDiagram.IsoRel n

section GraphProbe

variable {L : Location S} {i o : StableSite} {M : RawConstellation signature}
  {x y : Term signature}

/-- **The rays of `M ⊎ ([−i(x)] ⊎ [+o(y)])`** (support; ledger S0.pres): the member's at the even
stars, the point's at `(1, 0)` and the consumer's at `(3, 0)`. -/
theorem rayRef_graphProbeUnion {n p : Nat} {r : Term signature}
    (h : (pairUnion M (graphProbe i o x y)).rayRef n p = some r) :
    (n % 2 = 0 ∧ M.rayRef (n / 2) p = some r) ∨
      (n = 1 ∧ p = 0 ∧ r = LocalisedStellar.siteRay false i x) ∨
      (n = 3 ∧ p = 0 ∧ r = LocalisedStellar.siteRay true o y) := by
  rcases rayRef_arrowPair (G := [((fun _ => none : SortCtx genSignature), y)]) h with h0 | h1 |
      ⟨j, rfl, rfl, hj, rfl⟩
  · exact .inl h0
  · exact .inr (.inl h1)
  · obtain rfl : j = 0 := by simp only [List.length_singleton] at hj; omega
    exact .inr (.inr ⟨rfl, rfl, rfl⟩)

/-- **The partners of `M ⊎ ([−i(x)] ⊎ [+o(y)])`** (support; ledger S0.duality), for a member with
the arrow shape from `i` to `o ≠ i`: an input ray and the point's ray, or an output ray and the
consumer's ray, each way round. -/
theorem partnerC_graphProbeUnion (hio : i ≠ o) (hM : ArrowShape i o M) {n p m q : Nat}
    (h : PartnerC L (pairUnion M (graphProbe i o x y)) n p m q) :
    (n % 2 = 0 ∧ (∃ π, M.rayRef (n / 2) p = some (LocalisedStellar.siteRay true i π)) ∧
        m = 1 ∧ q = 0) ∨
      (n = 1 ∧ p = 0 ∧ m % 2 = 0 ∧
        ∃ π, M.rayRef (m / 2) q = some (LocalisedStellar.siteRay true i π)) ∨
      (n % 2 = 0 ∧ (∃ t, M.rayRef (n / 2) p = some (LocalisedStellar.siteRay false o t)) ∧
        m = 3 ∧ q = 0) ∨
      (n = 3 ∧ p = 0 ∧ m % 2 = 0 ∧
        ∃ t, M.rayRef (m / 2) q = some (LocalisedStellar.siteRay false o t)) := by
  rcases partnerC_arrowPair (G := [((fun _ => none : SortCtx S), y)]) hio hM h with h1 | h2 |
      ⟨hn, ht, j, hm, hq, hj⟩ | ⟨⟨j, hn, hp, hj⟩, hm, ht⟩
  · exact .inl h1
  · exact .inr (.inl h2)
  · obtain rfl : j = 0 := by simp only [List.length_singleton] at hj; omega
    exact .inr (.inr (.inl ⟨hn, ht, hm, hq⟩))
  · obtain rfl : j = 0 := by simp only [List.length_singleton] at hj; omega
    exact .inr (.inr (.inr ⟨hn, hp, hm, ht⟩))

/-- **The consumer's ray, at `(3, 0)`** (support; ledger S0.pres). -/
theorem rayRef_graphProbeUnion_consumer :
    (pairUnion M (graphProbe i o x y)).rayRef 3 0 = some (LocalisedStellar.siteRay true o y) :=
  rayRef_arrowPair_consumer (G := [((fun _ => none : SortCtx genSignature), y)]) (j := 0)
    Nat.one_pos

/-- **An edge end of a diagram of `M ⊎ ([−i(x)] ⊎ [+o(y)])`** (support; ledger S0.psh): the point's
one ray, the consumer's one ray, or an input or an output ray of a star of `M`. -/
theorem LinkDiagram.graphProbe_end (hio : i ≠ o) (hM : ArrowShape i o M)
    (δ : PairDiagram L M (graphProbe i o x y)) (e : Fin δ.graph.edgeCount) (b : Bool) :
    (δ.map.vertex (δ.map.endPort e b).vertex = 1 ∧ (δ.map.endPort e b).position = 0) ∨
      (δ.map.vertex (δ.map.endPort e b).vertex = 3 ∧ (δ.map.endPort e b).position = 0) ∨
      (δ.map.vertex (δ.map.endPort e b).vertex % 2 = 0 ∧
        ((∃ π, M.rayRef (δ.map.vertex (δ.map.endPort e b).vertex / 2) (δ.map.endPort e b).position =
          some (LocalisedStellar.siteRay true i π)) ∨
        ∃ t, M.rayRef (δ.map.vertex (δ.map.endPort e b).vertex / 2) (δ.map.endPort e b).position =
          some (LocalisedStellar.siteRay false o t))) := by
  rcases partnerC_graphProbeUnion hio hM (δ.partnerC_endPort e b) with ⟨hn, hπ, -⟩ |
      ⟨h1, h0, -⟩ | ⟨hn, ht, -⟩ | ⟨h3, h0, -⟩
  · exact .inr (.inr ⟨hn, .inl hπ⟩)
  · exact .inl ⟨h1, h0⟩
  · exact .inr (.inr ⟨hn, .inr ht⟩)
  · exact .inr (.inl ⟨h3, h0⟩)

/-- **The two anchoring edges of a diagram anchored at both probes, and what they fix** (support;
ledger S0.psh; HD4b: "In graph test both member site ports must be used, giving exactly three
vertices and two edges"): they are the diagram's only edges, and their ends, the point, the star
and the consumer, its only vertices. An edge end at the point or the consumer is at its one ray,
and one at the star is at its one input or its one output ray (`ArrowShape.uniq`), so ray
injectivity leaves only the two edges there; connectivity does the rest. -/
theorem LinkDiagram.GraphAnchoredAt.exists_edges (hio : i ≠ o) (hM : ArrowShape i o M)
    {δ : PairDiagram L M (graphProbe i o x y)} {k : Nat} (h : δ.GraphAnchoredAt i o k) :
    ∃ (e₁ e₂ : Fin δ.graph.edgeCount) (b₁ b₂ : Bool) (π t : Term signature), e₁ ≠ e₂ ∧
      (∀ f, f = e₁ ∨ f = e₂) ∧
      (∀ v, v = (δ.map.endPort e₁ b₁).vertex ∨ v = (δ.map.endPort e₁ (!b₁)).vertex ∨
        v = (δ.map.endPort e₂ b₂).vertex) ∧
      δ.map.vertex (δ.map.endPort e₁ b₁).vertex = 1 ∧ (δ.map.endPort e₁ b₁).position = 0 ∧
      δ.map.vertex (δ.map.endPort e₂ b₂).vertex = 3 ∧ (δ.map.endPort e₂ b₂).position = 0 ∧
      (δ.map.endPort e₁ (!b₁)).vertex = (δ.map.endPort e₂ (!b₂)).vertex ∧
      δ.map.vertex (δ.map.endPort e₁ (!b₁)).vertex = 2 * k ∧
      M.rayRef k (δ.map.endPort e₁ (!b₁)).position = some (LocalisedStellar.siteRay true i π) ∧
      M.rayRef k (δ.map.endPort e₂ (!b₂)).position = some (LocalisedStellar.siteRay false o t) := by
  obtain ⟨e₁, e₂, b₁, b₂, π, t, h1, h3, hw, h2, hπ, ht⟩ := h
  have h10 : (δ.map.endPort e₁ b₁).position = 0 := by
    rcases δ.graphProbe_end hio hM e₁ b₁ with ⟨-, h0⟩ | ⟨h3', -⟩ | ⟨hev, -⟩
    · exact h0
    · rw [h1] at h3'
      exact absurd h3' (by decide)
    · rw [h1] at hev
      exact absurd hev (by decide)
  have h30 : (δ.map.endPort e₂ b₂).position = 0 := by
    rcases δ.graphProbe_end hio hM e₂ b₂ with ⟨h1', -⟩ | ⟨-, h0⟩ | ⟨hev, -⟩
    · rw [h3] at h1'
      exact absurd h1' (by decide)
    · exact h0
    · rw [h3] at hev
      exact absurd hev (by decide)
  -- an edge with an end at the point is `e₁`, at the consumer `e₂`, at the star `e₁` or `e₂`
  have hat : ∀ (f : Fin δ.graph.edgeCount) (c : Bool),
      ((δ.map.endPort f c).vertex = (δ.map.endPort e₁ b₁).vertex → f = e₁) ∧
      ((δ.map.endPort f c).vertex = (δ.map.endPort e₂ b₂).vertex → f = e₂) ∧
      ((δ.map.endPort f c).vertex = (δ.map.endPort e₁ (!b₁)).vertex → f = e₁ ∨ f = e₂) := by
    intro f c
    refine ⟨fun hv => ?_, fun hv => ?_, fun hv => ?_⟩
    · rcases δ.graphProbe_end hio hM f c with ⟨-, h0⟩ | ⟨h3', -⟩ | ⟨hev, -⟩
      · exact (δ.rayInjective f e₁ c b₁ (rayPort_ext hv (h0.trans h10.symm))).1
      · rw [hv, h1] at h3'
        exact absurd h3' (by decide)
      · rw [hv, h1] at hev
        exact absurd hev (by decide)
    · rcases δ.graphProbe_end hio hM f c with ⟨h1', -⟩ | ⟨-, h0⟩ | ⟨hev, -⟩
      · rw [hv, h3] at h1'
        exact absurd h1' (by decide)
      · exact (δ.rayInjective f e₂ c b₂ (rayPort_ext hv (h0.trans h30.symm))).1
      · rw [hv, h3] at hev
        exact absurd hev (by decide)
    · rcases δ.graphProbe_end hio hM f c with ⟨h1', -⟩ | ⟨h3', -⟩ | ⟨-, ⟨π', hπ'⟩ | ⟨t', ht'⟩⟩
      · rw [hv, h2] at h1'
        exfalso
        omega
      · rw [hv, h2] at h3'
        exfalso
        omega
      · rw [hv, h2, show 2 * k / 2 = k by omega] at hπ'
        exact .inl (δ.rayInjective f e₁ c (!b₁) (rayPort_ext hv (hM.uniq hπ' hπ))).1
      · rw [hv, h2, show 2 * k / 2 = k by omega] at ht'
        exact .inr (δ.rayInjective f e₂ c (!b₂) (rayPort_ext (hv.trans hw) (hM.uniq ht' ht))).1
  -- the ends of the two edges
  have hend₁ : ∀ c, (δ.map.endPort e₁ c).vertex = (δ.map.endPort e₁ b₁).vertex ∨
      (δ.map.endPort e₁ c).vertex = (δ.map.endPort e₁ (!b₁)).vertex := by
    intro c
    cases c <;> cases b₁
    · exact .inl rfl
    · exact .inr rfl
    · exact .inr rfl
    · exact .inl rfl
  have hend₂ : ∀ c, (δ.map.endPort e₂ c).vertex = (δ.map.endPort e₂ b₂).vertex ∨
      (δ.map.endPort e₂ c).vertex = (δ.map.endPort e₁ (!b₁)).vertex := by
    intro c
    rw [hw]
    cases c <;> cases b₂
    · exact .inl rfl
    · exact .inr rfl
    · exact .inr rfl
    · exact .inl rfl
  let P : Fin δ.graph.vertexCount → Prop := fun v => v = (δ.map.endPort e₁ b₁).vertex ∨
    v = (δ.map.endPort e₁ (!b₁)).vertex ∨ v = (δ.map.endPort e₂ b₂).vertex
  have hedge : ∀ f c, P (δ.map.endPort f c).vertex → f = e₁ ∨ f = e₂ := by
    rintro f c (hv | hv | hv)
    · exact .inl ((hat f c).1 hv)
    · exact (hat f c).2.2 hv
    · exact .inr ((hat f c).2.1 hv)
  have hP : ∀ f c, f = e₁ ∨ f = e₂ → P (δ.map.endPort f c).vertex := by
    rintro f c (rfl | rfl)
    · rcases hend₁ c with hv | hv
      · exact .inl hv
      · exact .inr (.inl hv)
    · rcases hend₂ c with hv | hv
      · exact .inr (.inr hv)
      · exact .inr (.inl hv)
  have hall : ∀ v, P v := δ.connected.forall_of_closed P _ (.inl rfl) fun f =>
    ⟨fun hs => hP f true (hedge f false hs), fun ht => hP f false (hedge f true ht)⟩
  have hne : e₁ ≠ e₂ := by
    rintro rfl
    cases b₁ <;> cases b₂
    · rw [h1] at h3
      exact absurd h3 (by decide)
    · exact absurd (h3.symm.trans h2) (by omega)
    · exact absurd (h3.symm.trans h2) (by omega)
    · rw [h1] at h3
      exact absurd h3 (by decide)
  exact ⟨e₁, e₂, b₁, b₂, π, t, hne, fun f => hedge f false (hall _), hall, h1, h10, h3, h30, hw, h2,
    hπ, ht⟩

/-- **A diagram anchored at both probes is a path of three vertices, the point, the star and the
consumer, and two edges** (support; ledger S0.psh; HD4b: "giving exactly three vertices and two
edges"). -/
theorem LinkDiagram.GraphAnchoredAt.shape (hio : i ≠ o) (hM : ArrowShape i o M)
    {δ : PairDiagram L M (graphProbe i o x y)} {k : Nat} (h : δ.GraphAnchoredAt i o k) :
    δ.graph.vertexCount = 3 ∧ δ.graph.edgeCount = 2 ∧
      ∀ v, δ.map.vertex v = 1 ∨ δ.map.vertex v = 2 * k ∨ δ.map.vertex v = 3 := by
  obtain ⟨e₁, e₂, b₁, b₂, π, t, hne, hedge, hcov, h1, -, h3, -, -, h2, -, -⟩ :=
    h.exists_edges hio hM
  have hlab : ∀ {v v'}, v = v' → δ.map.vertex v = δ.map.vertex v' := fun h => by rw [h]
  have huw : (δ.map.endPort e₁ b₁).vertex ≠ (δ.map.endPort e₁ (!b₁)).vertex := fun h => by
    have := hlab h
    rw [h1, h2] at this
    omega
  have huc : (δ.map.endPort e₁ b₁).vertex ≠ (δ.map.endPort e₂ b₂).vertex := fun h => by
    have := hlab h
    rw [h1, h3] at this
    exact absurd this (by decide)
  have hwc : (δ.map.endPort e₁ (!b₁)).vertex ≠ (δ.map.endPort e₂ b₂).vertex := fun h => by
    have := hlab h
    rw [h2, h3] at this
    omega
  refine ⟨(IndexBijection.ofThree _ _ _ huw huc hwc hcov).eq_of_fin.symm,
    (IndexBijection.ofTwo _ _ hne hedge).eq_of_fin.symm, fun v => ?_⟩
  rcases hcov v with rfl | rfl | rfl
  · exact .inl h1
  · exact .inr (.inl h2)
  · exact .inr (.inr h3)

/-- **The point's ray in the graph probe's union, at `(1, 0)`** (support; ledger S0.pres). -/
theorem rayRef_graphProbeUnion_point :
    (pairUnion M (graphProbe i o x y)).rayRef 1 0 = some (LocalisedStellar.siteRay false i x) :=
  rayRef_arrowPair_point (G := [((fun _ => none : SortCtx genSignature), y)])

/-- **The payloads of a star's site rays, in its own terms** (support; ledger S0.sequent): with
the arrow shape, a `+` ray at `i` or a `−` ray at `o` of the star `s = M k` has the payload of the
star's one such ray. -/
theorem payload_eq_of_star (hM : ArrowShape i o M) {k : Nat} {s : RawStar signature}
    (hs : M k = some s) {j : Fin s.1} {c : Bool} {ℓ : StableSite} {u u' : Term signature}
    (hj : s.2 j = LocalisedStellar.siteRay c ℓ u) {p : Nat}
    (hp : M.rayRef k p = some (LocalisedStellar.siteRay c ℓ u')) : u = u' :=
  hM.payload_eq (by rw [rayRef_eq_rayAt hs, starRayAt_val, hj]) hp

/-- **HD4b's graph probes (1): a star that realises `(x, y)` anchors a correct saturated path
point – star – consumer** (support; ledger S0.psh): the closed sorted substitution of
`StarJointRel` solves both edges, and the path uses the only rays with a partner. -/
theorem exists_graphAnchoredAt_of_starJointRel (hio : i ≠ o) (hcti : L.IsCaseTyped i)
    (hcto : L.IsCaseTyped o) (hM : ArrowShape i o M) (hx : PlainTerm x) (hxg : Term.Ground x)
    (hy : PlainTerm y) (hyg : Term.Ground y) {k : Nat} {s : RawStar signature} (hs : M k = some s)
    (h : StarJointRel S L i [o] s (pairValues x y)) :
    ∃ δ : PairDiagram L M (graphProbe i o x y), δ.CorrectSaturated ∧ δ.GraphAnchoredAt i o k ∧
      δ.graph.vertexCount = 3 ∧ δ.graph.edgeCount = 2 := by
  obtain ⟨Γ, hΓ, σ, -, hin, hout⟩ := h
  have hk : Occurs M k := by rw [Occurs, hs]; rfl
  obtain ⟨p, π, hp⟩ := hM.input k hk
  obtain ⟨q, t, hq⟩ := hM.output k hk
  obtain ⟨p', hp', -⟩ := exists_of_starRayAt ((rayRef_eq_rayAt hs p).symm.trans hp)
  obtain ⟨q', hq', -⟩ := exists_of_starRayAt ((rayRef_eq_rayAt hs q).symm.trans hq)
  have hσπ : Term.subst σ π = x := hin p' π hp'
  have hσt : Term.subst σ t = y := hout 0 Nat.one_pos q' t hq'
  have hplain : ∀ {j : Fin s.1} {c : Bool} {ℓ : StableSite} {u : Term signature},
      s.2 j = LocalisedStellar.siteRay c ℓ u → PlainTerm u := fun {j c ℓ u} hj => by
    have hr := hΓ j
    rw [hj] at hr
    rcases payload_of_rayTyped hr with ⟨τ, -, hin⟩ | ⟨-, hr00⟩
    · exact InTWith.plainTerm hin
    · exact hr00.1
  obtain ⟨r₁, hr₁i, hr₁v⟩ := RawConstellation.exists_ray_of_rayRef
    (rayRef_graphProbeUnion_point (M := M) (i := i) (o := o) (x := x) (y := y))
  obtain ⟨r₂, hr₂i, hr₂v⟩ := RawConstellation.exists_ray_of_rayRef
    ((rayRef_pairUnion_even M (graphProbe i o x y) k p).trans hp)
  obtain ⟨s₂, hs₂i, hs₂v⟩ := RawConstellation.exists_ray_of_rayRef
    ((rayRef_pairUnion_even M (graphProbe i o x y) k q).trans hq)
  obtain ⟨r₃, hr₃i, hr₃v⟩ := RawConstellation.exists_ray_of_rayRef
    (rayRef_graphProbeUnion_consumer (M := M) (i := i) (o := o) (x := x) (y := y))
  have hlink₁ : DualC L r₁.value r₂.value := by
    rw [hr₁v, hr₂v]
    exact ⟨false, i, x, π, rfl, rfl, hx, hplain hp', .inl hcti⟩
  have hlink₂ : DualC L s₂.value r₃.value := by
    rw [hs₂v, hr₃v]
    exact ⟨false, o, t, y, rfl, rfl, hplain hq', hy, .inl hcto⟩
  have hne : r₂.index.val ≠ s₂.index.val := by
    rw [hr₂i, hs₂i]
    intro e
    subst e
    rw [hp] at hq
    cases (LocalisedStellar.siteRay_inj (Option.some.inj hq)).1
  let δ := LinkDiagram.ofPath r₁ r₂ s₂ r₃ hlink₁ hlink₂ hne
  refine ⟨δ, ⟨?_, ?_⟩, ⟨⟨0, Nat.zero_lt_two⟩, ⟨1, Nat.one_lt_two⟩, false, true, π, t, rfl, rfl, rfl,
    rfl, ?_, ?_⟩, rfl, rfl⟩
  · refine δ.correct_of_solves (ξ := fun _ => σ) fun e => ?_
    rcases fin_two_eq_zero_or_one e with rfl | rfl
    · refine (δ.edgeHolds_iff_payloads (e := ⟨0, Nat.zero_lt_two⟩) hr₁v hr₂v hx
        (hplain hp')).mpr ?_
      rw [LocalisedStellar.subst_eq_self_of_ground hxg, hσπ]
    · refine (δ.edgeHolds_iff_payloads (e := ⟨1, Nat.one_lt_two⟩) hs₂v hr₃v (hplain hq')
        hy).mpr ?_
      rw [LocalisedStellar.subst_eq_self_of_ground hyg, hσt]
  · rintro ⟨v, pos⟩ hl
    obtain ⟨j, q₀, hP⟩ := hasPartner_of_linkable hl
    rcases LinkDiagram.fin_three_cases v with rfl | rfl | rfl
    · change PartnerC L _ 1 pos j q₀ at hP
      rcases partnerC_graphProbeUnion hio hM hP with ⟨h, -⟩ | ⟨-, rfl, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
      · exact absurd h (by decide)
      · exact ⟨⟨0, Nat.zero_lt_two⟩, false, rayPort_ext rfl hr₁i⟩
      · exact absurd h (by decide)
      · exact absurd h (by decide)
    · change PartnerC L _ (2 * k) pos j q₀ at hP
      rcases partnerC_graphProbeUnion hio hM hP with ⟨-, ⟨π', hπ'⟩, -⟩ | ⟨h, -⟩ |
          ⟨-, ⟨t', ht'⟩, -⟩ | ⟨h, -⟩
      · rw [show 2 * k / 2 = k by omega] at hπ'
        exact ⟨⟨0, Nat.zero_lt_two⟩, true, rayPort_ext rfl (hr₂i.trans (hM.uniq hp hπ'))⟩
      · exfalso
        omega
      · rw [show 2 * k / 2 = k by omega] at ht'
        exact ⟨⟨1, Nat.one_lt_two⟩, false, rayPort_ext rfl (hs₂i.trans (hM.uniq hq ht'))⟩
      · exfalso
        omega
    · change PartnerC L _ 3 pos j q₀ at hP
      rcases partnerC_graphProbeUnion hio hM hP with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, rfl, -⟩
      · exact absurd h (by decide)
      · exact absurd h (by decide)
      · exact absurd h (by decide)
      · exact ⟨⟨1, Nat.one_lt_two⟩, true, rayPort_ext rfl hr₃i⟩
  · show M.rayRef k r₂.index.val = _
    rw [hr₂i]
    exact hp
  · show M.rayRef k s₂.index.val = _
    rw [hs₂i]
    exact hq

/-- **HD4b's graph probes (2), the star: the star of a correct diagram anchored at both probes
realises `(x, y)`** (support; ledger S0.psh; F1): a sorted ground solution sends the star's input
payload to `x` and its output payload to `y`, with a sort context typing the star. -/
theorem starJointRel_of_graphAnchoredAt (O : SortOracle S) (hio : i ≠ o) (hM : ArrowShape i o M)
    (hMT : Typed S L M) (hpT : Typed S L (graphProbe i o x y)) (hx : PlainTerm x)
    (hxg : Term.Ground x) (hy : PlainTerm y) (hyg : Term.Ground y)
    {δ : PairDiagram L M (graphProbe i o x y)} (hδ : δ.Correct) {k : Nat}
    (h : δ.GraphAnchoredAt i o k) :
    ∃ s, M k = some s ∧ StarJointRel S L i [o] s (pairValues x y) := by
  obtain ⟨e₁, e₂, b₁, b₂, π, t, -, -, -, h1, -, h3, -, hw, h2, hπ, ht⟩ := h.exists_edges hio hM
  obtain ⟨ξ, hξ⟩ := δ.groundCorrect_of_correct O (δ.starTyped_of_typed (typed_pairUnion hMT hpT))
    (LinkDiagram.siteEdges_of_dualC δ) hδ
  obtain ⟨Γ, hΓ, hcl, -⟩ := hξ.sorted (δ.map.endPort e₁ (!b₁)).vertex
  have hs : M k = some (δ.starAt (δ.map.endPort e₁ (!b₁)).vertex) := by
    have e' : pairUnion M (graphProbe i o x y) (δ.map.vertex (δ.map.endPort e₁ (!b₁)).vertex) =
        M k := by
      rw [h2, pairUnion_member]
    exact e'.symm.trans (Option.some_get _).symm
  have hX₀ : (pairUnion M (graphProbe i o x y)).rayRef
      (δ.map.vertex (δ.map.endPort e₁ (!b₁)).vertex) (δ.map.endPort e₁ (!b₁)).position =
        some (LocalisedStellar.siteRay true i π) := by
    rw [h2, rayRef_pairUnion_even]
    exact hπ
  have hX₁ : (pairUnion M (graphProbe i o x y)).rayRef
      (δ.map.vertex (δ.map.endPort e₁ (!!b₁)).vertex) (δ.map.endPort e₁ (!!b₁)).position =
        some (LocalisedStellar.siteRay false i x) := by
    have hr := δ.rayRef_endPort e₁ (!!b₁)
    rw [Bool.not_not] at hr ⊢
    rcases rayRef_graphProbeUnion hr with ⟨hev, -⟩ | ⟨-, -, he⟩ | ⟨h3', -⟩
    · rw [h1] at hev
      exact absurd hev (by decide)
    · rw [hr, he]
    · rw [h1] at h3'
      exact absurd h3' (by decide)
  have heq₁ := LinkDiagram.subst_eq_of_endPort hξ.solves (e := e₁) (b := !b₁)
    (v := (δ.map.endPort e₁ (!b₁)).vertex) (p := (δ.map.endPort e₁ (!b₁)).position) rfl hX₀
    (plainTerm_of_typed_rayRef hMT hπ) hX₁ hx
  rw [LocalisedStellar.subst_eq_self_of_ground hxg] at heq₁
  have hY₀ : (pairUnion M (graphProbe i o x y)).rayRef
      (δ.map.vertex (δ.map.endPort e₂ (!b₂)).vertex) (δ.map.endPort e₂ (!b₂)).position =
        some (LocalisedStellar.siteRay false o t) := by
    rw [← hw, h2, rayRef_pairUnion_even]
    exact ht
  have hY₁ : (pairUnion M (graphProbe i o x y)).rayRef
      (δ.map.vertex (δ.map.endPort e₂ (!!b₂)).vertex) (δ.map.endPort e₂ (!!b₂)).position =
        some (LocalisedStellar.siteRay true o y) := by
    have hr := δ.rayRef_endPort e₂ (!!b₂)
    rw [Bool.not_not] at hr ⊢
    rcases rayRef_graphProbeUnion hr with ⟨hev, -⟩ | ⟨h1', -⟩ | ⟨-, -, he⟩
    · rw [h3] at hev
      exact absurd hev (by decide)
    · rw [h3] at h1'
      exact absurd h1' (by decide)
    · rw [hr, he]
  have heq₂ := LinkDiagram.subst_eq_of_endPort hξ.solves (e := e₂) (b := !b₂)
    (v := (δ.map.endPort e₂ (!b₂)).vertex) (p := (δ.map.endPort e₂ (!b₂)).position) rfl hY₀
    (plainTerm_of_typed_rayRef hMT ht) hY₁ hy
  rw [LocalisedStellar.subst_eq_self_of_ground hyg, ← hw] at heq₂
  refine ⟨_, hs, Γ, hΓ, _, hcl, fun j π' hj => ?_, fun n hn j t' hj => ?_⟩
  · rw [payload_eq_of_star hM hs hj hπ]
    exact heq₁
  · obtain rfl : n = 0 := by simp only [List.length_singleton] at hn; omega
    rw [payload_eq_of_star hM hs hj ht]
    exact heq₂

/-- **HD4b's graph probes (2), the class: two diagrams anchored at both probes through one star are
isomorphic** (support; ledger S0.psh): each is the path point – star – consumer, at the probes' one
rays and the star's one input and one output ray, so the vertex bijection that keeps the point, the
star and the consumer, and the edge bijection that keeps the input and the output edge, keep star
labels and ports. No correctness is used. -/
theorem isoRel_of_graphAnchoredAt (hio : i ≠ o) (hM : ArrowShape i o M)
    {δ ε : PairDiagram L M (graphProbe i o x y)} {k : Nat} (hδ : δ.GraphAnchoredAt i o k)
    (hε : ε.GraphAnchoredAt i o k) : δ.IsoRel ε := by
  obtain ⟨e₁, e₂, b₁, b₂, π, t, hne, hedge, hcov, h1, h10, h3, h30, hw, h2, hπ, ht⟩ :=
    hδ.exists_edges hio hM
  obtain ⟨e₁', e₂', b₁', b₂', π', t', hne', hedge', hcov', h1', h10', h3', h30', hw', h2', hπ',
    ht'⟩ := hε.exists_edges hio hM
  have hw1 : ¬ δ.map.vertex (δ.map.endPort e₁ (!b₁)).vertex = 1 := by rw [h2]; omega
  have hw3 : ¬ δ.map.vertex (δ.map.endPort e₁ (!b₁)).vertex = 3 := by rw [h2]; omega
  have hw1' : ¬ ε.map.vertex (ε.map.endPort e₁' (!b₁')).vertex = 1 := by rw [h2']; omega
  have hw3' : ¬ ε.map.vertex (ε.map.endPort e₁' (!b₁')).vertex = 3 := by rw [h2']; omega
  have h31 : ¬ (3 : Nat) = 1 := by decide
  -- a vertex is fixed by its label
  have hlab : ∀ v, (δ.map.vertex v = 1 → v = (δ.map.endPort e₁ b₁).vertex) ∧
      (δ.map.vertex v = 3 → v = (δ.map.endPort e₂ b₂).vertex) ∧
      (¬ δ.map.vertex v = 1 → ¬ δ.map.vertex v = 3 → v = (δ.map.endPort e₁ (!b₁)).vertex) := by
    intro v
    rcases hcov v with rfl | rfl | rfl
    · exact ⟨fun _ => rfl, fun h => absurd (h1.symm.trans h) (by decide),
        fun h _ => absurd h1 h⟩
    · exact ⟨fun h => absurd h hw1, fun h => absurd h hw3, fun _ _ => rfl⟩
    · exact ⟨fun h => absurd (h3.symm.trans h) h31, fun _ => rfl, fun _ h => absurd h3 h⟩
  have hlab' : ∀ v, (ε.map.vertex v = 1 → v = (ε.map.endPort e₁' b₁').vertex) ∧
      (ε.map.vertex v = 3 → v = (ε.map.endPort e₂' b₂').vertex) ∧
      (¬ ε.map.vertex v = 1 → ¬ ε.map.vertex v = 3 → v = (ε.map.endPort e₁' (!b₁')).vertex) := by
    intro v
    rcases hcov' v with rfl | rfl | rfl
    · exact ⟨fun _ => rfl, fun h => absurd (h1'.symm.trans h) (by decide),
        fun h _ => absurd h1' h⟩
    · exact ⟨fun h => absurd h hw1', fun h => absurd h hw3', fun _ _ => rfl⟩
    · exact ⟨fun h => absurd (h3'.symm.trans h) h31, fun _ => rfl,
        fun _ h => absurd h3' h⟩
  let V : IndexBijection (Fin δ.graph.vertexCount) (Fin ε.graph.vertexCount) :=
    { forward := fun v => if δ.map.vertex v = 1 then (ε.map.endPort e₁' b₁').vertex
        else if δ.map.vertex v = 3 then (ε.map.endPort e₂' b₂').vertex
        else (ε.map.endPort e₁' (!b₁')).vertex
      backward := fun v => if ε.map.vertex v = 1 then (δ.map.endPort e₁ b₁).vertex
        else if ε.map.vertex v = 3 then (δ.map.endPort e₂ b₂).vertex
        else (δ.map.endPort e₁ (!b₁)).vertex
      leftInv := fun v => by
        by_cases hv1 : δ.map.vertex v = 1
        · rw [ite_eq_left hv1, ite_eq_left h1']
          exact ((hlab v).1 hv1).symm
        · rw [ite_eq_right hv1]
          by_cases hv3 : δ.map.vertex v = 3
          · rw [ite_eq_left hv3, ite_eq_right (by rw [h3']; exact h31), ite_eq_left h3']
            exact ((hlab v).2.1 hv3).symm
          · rw [ite_eq_right hv3, ite_eq_right hw1', ite_eq_right hw3']
            exact ((hlab v).2.2 hv1 hv3).symm
      rightInv := fun v => by
        by_cases hv1 : ε.map.vertex v = 1
        · rw [ite_eq_left hv1, ite_eq_left h1]
          exact ((hlab' v).1 hv1).symm
        · rw [ite_eq_right hv1]
          by_cases hv3 : ε.map.vertex v = 3
          · rw [ite_eq_left hv3, ite_eq_right (by rw [h3]; exact h31), ite_eq_left h3]
            exact ((hlab' v).2.1 hv3).symm
          · rw [ite_eq_right hv3, ite_eq_right hw1, ite_eq_right hw3]
            exact ((hlab' v).2.2 hv1 hv3).symm }
  let E : IndexBijection (Fin δ.graph.edgeCount) (Fin ε.graph.edgeCount) :=
    { forward := fun f => if f = e₁ then e₁' else e₂'
      backward := fun f => if f = e₁' then e₁ else e₂
      leftInv := fun f => by
        by_cases hf : f = e₁
        · rw [ite_eq_left hf, ite_eq_left rfl, hf]
        · rw [ite_eq_right hf, ite_eq_right (Ne.symm hne')]
          exact ((hedge f).resolve_left hf).symm
      rightInv := fun f => by
        by_cases hf : f = e₁'
        · rw [ite_eq_left hf, ite_eq_left rfl, hf]
        · rw [ite_eq_right hf, ite_eq_right (Ne.symm hne)]
          exact ((hedge' f).resolve_left hf).symm }
  have hVu : V.forward (δ.map.endPort e₁ b₁).vertex = (ε.map.endPort e₁' b₁').vertex :=
    ite_eq_left h1
  have hVc : V.forward (δ.map.endPort e₂ b₂).vertex = (ε.map.endPort e₂' b₂').vertex := by
    show (if _ then _ else _) = _
    rw [ite_eq_right (by rw [h3]; exact h31), ite_eq_left h3]
  have hVw : V.forward (δ.map.endPort e₁ (!b₁)).vertex = (ε.map.endPort e₁' (!b₁')).vertex := by
    show (if _ then _ else _) = _
    rw [ite_eq_right hw1, ite_eq_right hw3]
  have hm₁ : mapRayPort V (δ.map.endPort e₁ b₁) = ε.map.endPort e₁' b₁' :=
    rayPort_ext hVu (h10.trans h10'.symm)
  have hm₁' : mapRayPort V (δ.map.endPort e₁ (!b₁)) = ε.map.endPort e₁' (!b₁') :=
    rayPort_ext hVw (hM.uniq hπ hπ')
  have hm₂ : mapRayPort V (δ.map.endPort e₂ b₂) = ε.map.endPort e₂' b₂' :=
    rayPort_ext hVc (h30.trans h30'.symm)
  have hm₂' : mapRayPort V (δ.map.endPort e₂ (!b₂)) = ε.map.endPort e₂' (!b₂') := by
    refine rayPort_ext ?_ (hM.uniq ht ht')
    show V.forward (δ.map.endPort e₂ (!b₂)).vertex = (ε.map.endPort e₂' (!b₂')).vertex
    rw [← hw, ← hw']
    exact hVw
  refine ⟨{ vertex := V, edge := E, starLabel := fun v => ?_, rayLink := fun f => ?_ }⟩
  · by_cases hv1 : δ.map.vertex v = 1
    · rw [hv1]
      show 1 = ε.map.vertex (if δ.map.vertex v = 1 then _ else _)
      rw [ite_eq_left hv1, h1']
    · by_cases hv3 : δ.map.vertex v = 3
      · rw [hv3]
        show 3 = ε.map.vertex (if δ.map.vertex v = 1 then _ else if δ.map.vertex v = 3 then _
          else _)
        rw [ite_eq_right hv1, ite_eq_left hv3, h3']
      · rw [(hlab v).2.2 hv1 hv3, hVw, h2, h2']
  · rcases hedge f with rfl | rfl
    · show SameUndirectedLink (mapRayPort V (δ.map.endPort f false))
        (mapRayPort V (δ.map.endPort f true)) (ε.map.endPort (if f = f then e₁' else e₂') false)
        (ε.map.endPort (if f = f then e₁' else e₂') true)
      rw [ite_eq_left rfl]
      cases b₁ <;> cases b₁'
      · exact .inl ⟨hm₁, hm₁'⟩
      · exact .inr ⟨hm₁, hm₁'⟩
      · exact .inr ⟨hm₁', hm₁⟩
      · exact .inl ⟨hm₁', hm₁⟩
    · show SameUndirectedLink (mapRayPort V (δ.map.endPort f false))
        (mapRayPort V (δ.map.endPort f true)) (ε.map.endPort (if f = e₁ then e₁' else e₂') false)
        (ε.map.endPort (if f = e₁ then e₁' else e₂') true)
      rw [ite_eq_right (Ne.symm hne)]
      cases b₂ <;> cases b₂'
      · exact .inl ⟨hm₂, hm₂'⟩
      · exact .inr ⟨hm₂, hm₂'⟩
      · exact .inr ⟨hm₂', hm₂⟩
      · exact .inl ⟨hm₂', hm₂⟩

/-- **HD4b's graph probes (3): diagrams anchored at both probes through distinct stars are not
isomorphic** (support; ledger S0.psh): an isomorphism keeps star labels, and the vertices of such a
diagram are at the point, `1`, at the consumer, `3`, and at its star. -/
theorem eq_of_isoRel_graphAnchoredAt (hio : i ≠ o) (hM : ArrowShape i o M)
    {δ ε : PairDiagram L M (graphProbe i o x y)} {k k' : Nat} (hδ : δ.GraphAnchoredAt i o k)
    (hε : ε.GraphAnchoredAt i o k') (h : δ.IsoRel ε) : k = k' := by
  obtain ⟨iso⟩ := h
  obtain ⟨e₁, e₂, b₁, b₂, π, t, -, -, -, -, -, -, -, -, h2, -, -⟩ := hδ.exists_edges hio hM
  have hl := iso.starLabel (δ.map.endPort e₁ (!b₁)).vertex
  rw [h2] at hl
  rcases (hε.shape hio hM).2.2 (iso.vertex.forward (δ.map.endPort e₁ (!b₁)).vertex) with
    h | h | h <;> rw [h] at hl <;> omega

/-- **Against a member with a star, every saturated diagram is anchored at both probes** (support;
ledger S0.psh): a vertex sits at a star of `M`, the other vertices' rays having partners only there,
and saturation links that star's input ray to the point and its output ray to the consumer. -/
theorem LinkDiagram.exists_graphAnchoredAt_of_saturated (hio : i ≠ o) (hcti : L.IsCaseTyped i)
    (hcto : L.IsCaseTyped o) (hM : ArrowShape i o M) (hMT : Typed S L M) (hx : PlainTerm x)
    (hy : PlainTerm y) {k₀ : Nat} (hk₀ : Occurs M k₀) {δ : PairDiagram L M (graphProbe i o x y)}
    (hδ : δ.Saturated) : ∃ k, δ.GraphAnchoredAt i o k := by
  have hin : ∀ {k p π}, M.rayRef k p = some (LocalisedStellar.siteRay true i π) →
      PartnerC L (pairUnion M (graphProbe i o x y)) (2 * k) p 1 0 := fun {k p π} h =>
    ⟨_, _, (rayRef_pairUnion_even M _ k p).trans h, rayRef_graphProbeUnion_point, true, i, π, x,
      rfl, rfl, plainTerm_of_typed_rayRef hMT h, hx, .inl hcti⟩
  have hout : ∀ {k q t}, M.rayRef k q = some (LocalisedStellar.siteRay false o t) →
      PartnerC L (pairUnion M (graphProbe i o x y)) (2 * k) q 3 0 := fun {k q t} h =>
    ⟨_, _, (rayRef_pairUnion_even M _ k q).trans h, rayRef_graphProbeUnion_consumer, false, o, t,
      y, rfl, rfl, plainTerm_of_typed_rayRef hMT h, hy, .inl hcto⟩
  -- a vertex at a star of `M`
  obtain ⟨w, hw⟩ : ∃ w : Fin δ.graph.vertexCount, δ.map.vertex w % 2 = 0 := by
    have v₀ : Fin δ.graph.vertexCount := ⟨0, δ.connected.1⟩
    obtain ⟨p, hp⟩ : ∃ p, HasPartner L (pairUnion M (graphProbe i o x y)) (δ.map.vertex v₀) p := by
      rcases occurs_arrowPair (G := [((fun _ => none : SortCtx genSignature), y)])
          (δ.map.vertexDefined v₀) with ⟨hev, hocc⟩ | h1 | ⟨j, hj, hjl⟩
      · obtain ⟨p, π, hp⟩ := hM.input _ hocc
        refine ⟨p, 1, 0, ?_⟩
        rw [show δ.map.vertex v₀ = 2 * (δ.map.vertex v₀ / 2) by omega]
        exact hin hp
      · obtain ⟨p, π, hp⟩ := hM.input k₀ hk₀
        exact ⟨0, 2 * k₀, p, h1 ▸ (hin hp).symm⟩
      · obtain ⟨q, t, hq⟩ := hM.output k₀ hk₀
        have h3 : δ.map.vertex v₀ = 3 := by
          simp only [List.length_singleton] at hjl
          omega
        refine ⟨0, 2 * k₀, q, ?_⟩
        rw [h3]
        exact (hout hq).symm
    obtain ⟨e, b, -⟩ := hδ ⟨v₀, p⟩ (LinkDiagram.linkable_of_hasPartner hp)
    rcases partnerC_graphProbeUnion hio hM (δ.partnerC_endPort e b) with ⟨hn, -⟩ |
        ⟨-, -, hm, -⟩ | ⟨hn, -⟩ | ⟨-, -, hm, -⟩
    · exact ⟨_, hn⟩
    · exact ⟨_, hm⟩
    · exact ⟨_, hn⟩
    · exact ⟨_, hm⟩
  obtain ⟨k, hk⟩ : ∃ k, δ.map.vertex w = 2 * k := ⟨δ.map.vertex w / 2, by omega⟩
  have hocc : Occurs M k := by
    have h' := δ.map.vertexDefined w
    unfold Occurs at h' ⊢
    rw [hk, pairUnion_member] at h'
    exact h'
  obtain ⟨p, π, hp⟩ := hM.input k hocc
  obtain ⟨q, t, hq⟩ := hM.output k hocc
  obtain ⟨e₁, c₁, he₁⟩ := hδ ⟨w, p⟩ (LinkDiagram.linkable_of_hasPartner
    ⟨1, 0, by rw [hk]; exact hin hp⟩)
  obtain ⟨e₂, c₂, he₂⟩ := hδ ⟨w, q⟩ (LinkDiagram.linkable_of_hasPartner
    ⟨3, 0, by rw [hk]; exact hout hq⟩)
  have hO₁ := δ.partnerC_endPort e₁ c₁
  rw [he₁] at hO₁
  have hO₂ := δ.partnerC_endPort e₂ c₂
  rw [he₂] at hO₂
  have hk2 : δ.map.vertex w / 2 = k := by omega
  have h1 : δ.map.vertex (δ.map.endPort e₁ (!c₁)).vertex = 1 := by
    rcases partnerC_graphProbeUnion hio hM hO₁ with ⟨-, -, hm, -⟩ | ⟨h, -⟩ | ⟨-, ⟨t', ht'⟩, -⟩ |
        ⟨h, -⟩
    · exact hm
    · rw [hk] at h
      exfalso
      omega
    · rw [hk2] at ht'
      rw [hp] at ht'
      cases (LocalisedStellar.siteRay_inj (Option.some.inj ht')).1
    · rw [hk] at h
      exfalso
      omega
  have h3 : δ.map.vertex (δ.map.endPort e₂ (!c₂)).vertex = 3 := by
    rcases partnerC_graphProbeUnion hio hM hO₂ with ⟨-, ⟨π', hπ'⟩, -⟩ | ⟨h, -⟩ | ⟨-, -, hm, -⟩ |
        ⟨h, -⟩
    · rw [hk2] at hπ'
      rw [hq] at hπ'
      cases (LocalisedStellar.siteRay_inj (Option.some.inj hπ')).1
    · rw [hk] at h
      exfalso
      omega
    · exact hm
    · rw [hk] at h
      exfalso
      omega
  refine ⟨k, e₁, e₂, !c₁, !c₂, π, t, h1, h3, ?_, ?_, ?_, ?_⟩
  · rw [Bool.not_not, Bool.not_not, he₁, he₂]
  · rw [Bool.not_not, he₁]
    exact hk
  · rw [Bool.not_not, he₁]
    exact hp
  · rw [Bool.not_not, he₂]
    exact hq

/-- **The anchored classes of graph probes are counted by the stars that realise the pair**
(support; ledger S0.psh): for a list `ks` of the stars that realise `(x, y)`, each once, the correct
saturated diagrams anchored at both probes have exactly `n` isomorphism classes iff `n` is its
length. Without choice, as `classCount_anchored_iff`. -/
theorem classCount_graphAnchored_iff (O : SortOracle S) (hio : i ≠ o) (hcti : L.IsCaseTyped i)
    (hcto : L.IsCaseTyped o) (hM : ArrowShape i o M) (hMT : Typed S L M)
    (hpT : Typed S L (graphProbe i o x y)) (hx : PlainTerm x) (hxg : Term.Ground x)
    (hy : PlainTerm y) (hyg : Term.Ground y) {ks : List Nat} (hks : ks.Nodup)
    (hmem : ∀ k, k ∈ ks ↔ ∃ s, M k = some s ∧ StarJointRel S L i [o] s (pairValues x y))
    (n : Nat) : GraphAnchoredClassCount L i o M x y n ↔ n = ks.length := by
  have hex : ∀ m : Fin ks.length, ∃ δ : PairDiagram L M (graphProbe i o x y),
      δ.CorrectSaturated ∧ δ.GraphAnchoredAt i o ks[m] := fun m => by
    obtain ⟨s, hs, hsj⟩ := (hmem _).mp (List.getElem_mem m.isLt)
    obtain ⟨δ, hδ, hδk, -⟩ := exists_graphAnchoredAt_of_starJointRel hio hcti hcto hM hx hxg hy
      hyg hs hsj
    exact ⟨δ, hδ, hδk⟩
  have hin : ∀ δ : PairDiagram L M (graphProbe i o x y), δ.Correct → ∀ k,
      δ.GraphAnchoredAt i o k → ∃ m : Fin ks.length, ks[m] = k := fun δ hδ k hk => by
    obtain ⟨m, hm, he⟩ := List.mem_iff_getElem.mp
      ((hmem k).mpr (starJointRel_of_graphAnchoredAt O hio hM hMT hpT hx hxg hy hyg hδ hk))
    exact ⟨⟨m, hm⟩, he⟩
  constructor
  · rintro ⟨rep, hP, hdist, hcov⟩
    obtain ⟨g, hg⟩ := exists_fin_family
        (P := fun (j : Fin n) (m : Fin ks.length) => (rep j).GraphAnchoredAt i o ks[m]) fun j => by
      obtain ⟨k, hk⟩ := (hP j).2
      obtain ⟨m, rfl⟩ := hin _ (hP j).1.1 k hk
      exact ⟨m, hk⟩
    obtain ⟨h, hh⟩ := exists_fin_family
        (P := fun (m : Fin ks.length) (j : Fin n) => (rep j).GraphAnchoredAt i o ks[m]) fun m => by
      obtain ⟨δ, hδ, hδk⟩ := hex m
      obtain ⟨j, hj⟩ := hcov δ ⟨hδ, _, hδk⟩
      obtain ⟨k', hk'⟩ := (hP j).2
      rw [eq_of_isoRel_graphAnchoredAt hio hM hδk hk' hj]
      exact ⟨j, hk'⟩
    have hginj : Function.Injective g := fun j j' hjj' =>
      hdist j j' (isoRel_of_graphAnchoredAt hio hM (hg j) (by rw [hjj']; exact hg j'))
    have hhinj : Function.Injective h := fun m m' hmm' => by
      have hk := eq_of_isoRel_graphAnchoredAt hio hM (hh m) (by rw [hmm']; exact hh m')
        ⟨LinkDiagram.Iso.refl _⟩
      exact Fin.ext ((List.Nodup.getElem_inj hks).mp hk)
    have := fin_le_of_injective g hginj
    have := fin_le_of_injective h hhinj
    omega
  · rintro rfl
    obtain ⟨rep, hrep⟩ := exists_fin_family hex
    refine ⟨rep, fun m => ⟨(hrep m).1, _, (hrep m).2⟩, fun m m' hmm' => ?_,
      fun δ ⟨hδ, k, hk⟩ => ?_⟩
    · exact Fin.ext ((List.Nodup.getElem_inj hks).mp
        (eq_of_isoRel_graphAnchoredAt hio hM (hrep m).2 (hrep m').2 hmm'))
    · obtain ⟨m, rfl⟩ := hin δ hδ.1 k hk
      exact ⟨m, isoRel_of_graphAnchoredAt hio hM hk (hrep m).2⟩

/-- **Against a member with a star, every diagram class of a graph probe is anchored, and counted by
the stars that realise the pair** (support; ledger S0.psh). -/
theorem diagramClassCount_graphProbe_iff (O : SortOracle S) (hio : i ≠ o) (hcti : L.IsCaseTyped i)
    (hcto : L.IsCaseTyped o) (hM : ArrowShape i o M) (hMT : Typed S L M)
    (hpT : Typed S L (graphProbe i o x y)) (hx : PlainTerm x) (hxg : Term.Ground x)
    (hy : PlainTerm y) (hyg : Term.Ground y) {k₀ : Nat} (hk₀ : Occurs M k₀) {ks : List Nat}
    (hks : ks.Nodup)
    (hmem : ∀ k, k ∈ ks ↔ ∃ s, M k = some s ∧ StarJointRel S L i [o] s (pairValues x y))
    (n : Nat) :
    DiagramClassCount (pairUnion M (graphProbe i o x y)) (DualC L) n ↔ n = ks.length := by
  have hP : (fun δ : PairDiagram L M (graphProbe i o x y) => δ.CorrectSaturated) =
      fun δ => δ.CorrectSaturated ∧ ∃ k, δ.GraphAnchoredAt i o k :=
    funext fun δ => propext ⟨fun h => ⟨h, δ.exists_graphAnchoredAt_of_saturated hio hcti hcto hM
      hMT hx hy hk₀ h.2⟩, fun h => h.1⟩
  show ClassCount (fun δ : PairDiagram L M (graphProbe i o x y) => δ.CorrectSaturated)
    LinkDiagram.IsoRel n ↔ _
  rw [hP]
  exact classCount_graphAnchored_iff O hio hcti hcto hM hMT hpT hx hxg hy hyg hks hmem n

/-- **Against a member with no star, the graph probe's union has no link** (support; ledger
S0.duality), at apart sites: its only rays are the point's `−i(x)` and the consumer's `+o(y)`, and
a link joins rays of opposite signs at one site. -/
theorem noLink_graphProbe_of_empty (hio : i ≠ o) (hM₀ : ∀ k, ¬ Occurs M k) :
    LinkEdge (pairUnion M (graphProbe i o x y)) (DualC L) → False := by
  intro d
  obtain ⟨c, ℓ, t, u, hx', hy', -⟩ := d.link
  have hr₁ := d.left.rayRef_eq
  have hr₂ := d.right.rayRef_eq
  rw [hx'] at hr₁
  rw [hy'] at hr₂
  rcases rayRef_graphProbeUnion hr₁ with ⟨-, hm⟩ | ⟨-, -, he⟩ | ⟨-, -, he⟩
  · exact hM₀ _ (RawConstellation.isSome_of_rayRef hm)
  · obtain ⟨rfl, rfl, -⟩ := LocalisedStellar.siteRay_inj he
    rcases rayRef_graphProbeUnion hr₂ with ⟨-, hm⟩ | ⟨-, -, he'⟩ | ⟨-, -, he'⟩
    · exact hM₀ _ (RawConstellation.isSome_of_rayRef hm)
    · exact absurd (LocalisedStellar.siteRay_inj he').1 (by decide)
    · exact hio (LocalisedStellar.siteRay_inj he').2.1
  · obtain ⟨rfl, rfl, -⟩ := LocalisedStellar.siteRay_inj he
    rcases rayRef_graphProbeUnion hr₂ with ⟨-, hm⟩ | ⟨-, -, he'⟩ | ⟨-, -, he'⟩
    · exact hM₀ _ (RawConstellation.isSome_of_rayRef hm)
    · exact hio (LocalisedStellar.siteRay_inj he').2.1.symm
    · exact absurd (LocalisedStellar.siteRay_inj he').1 (by decide)

/-- **The empty member against a graph probe: two raw classes, none anchored** (support; ledger
S0.psh; the review of #502, item 2: "Empty graph probe raw count is two disconnected singleton
classes, zero anchored, at apart sites"): with no star in `M` and `i ≠ o`, no diagram of
`M ⊎ ([−i(x)] ⊎ [+o(y)])` is anchored at both probes, so `|G_M(x, y)| = 0`, while its correct
saturated diagrams form exactly two isomorphism classes, the point alone and the consumer alone:
the union has no link (`noLink_graphProbe_of_empty`), so a diagram is one vertex, at star `1` or
`3`. The graph probes' form of `probe_empty`. -/
theorem graphProbe_empty (hio : i ≠ o) (hM₀ : ∀ k, ¬ Occurs M k) :
    (∀ (δ : PairDiagram L M (graphProbe i o x y)) k, ¬ δ.GraphAnchoredAt i o k) ∧
      GraphAnchoredClassCount L i o M x y 0 ∧
      DiagramClassCount (pairUnion M (graphProbe i o x y)) (DualC L) 2 := by
  have hR := noLink_graphProbe_of_empty (L := L) (x := x) (y := y) hio hM₀
  have hnone : ∀ (δ : PairDiagram L M (graphProbe i o x y)) k, ¬ δ.GraphAnchoredAt i o k :=
    fun δ _ ⟨e₁, _, _, _, _, _, _, _, _, _, _, _⟩ => hR (δ.map.edge e₁)
  -- the stars `1` and `3`, the point and the consumer
  have hocc : ∀ j : Fin 2, Occurs (pairUnion M (graphProbe i o x y)) (2 * j.val + 1) := fun j => by
    match j with
    | ⟨0, _⟩ => exact RawConstellation.isSome_of_rayRef rayRef_graphProbeUnion_point
    | ⟨1, _⟩ => exact RawConstellation.isSome_of_rayRef rayRef_graphProbeUnion_consumer
  let rep : Fin 2 → PairDiagram L M (graphProbe i o x y) := fun j =>
    LinkDiagram.single _ _ (2 * j.val + 1) (hocc j)
  refine ⟨hnone, ⟨Fin.elim0, fun j => j.elim0, fun j => j.elim0,
    fun δ ⟨_, k, hk⟩ => (hnone δ k hk).elim⟩, rep,
    fun j => LinkDiagram.single_correctSaturated hR _ (hocc j), fun j j' h => ?_, fun δ _ => ?_⟩
  · obtain ⟨iso⟩ := h
    have hl := iso.starLabel ⟨0, Nat.one_pos⟩
    exact Fin.ext (by change 2 * j.val + 1 = 2 * j'.val + 1 at hl; omega)
  · -- a diagram is one vertex, at the point or at the consumer
    have hedge : Fin δ.graph.edgeCount → False := fun e => hR (δ.map.edge e)
    have hz : δ.graph.edgeCount = 0 := by
      rcases Nat.eq_zero_or_pos δ.graph.edgeCount with h | h
      · exact h
      · exact (hedge ⟨0, h⟩).elim
    have hv : ∀ u v : Fin δ.graph.vertexCount, u = v := δ.connected.vertex_eq_of_edgeless hz
    let v₀ : Fin δ.graph.vertexCount := ⟨0, δ.connected.1⟩
    obtain ⟨j, hj⟩ : ∃ j : Fin 2, δ.map.vertex v₀ = 2 * j.val + 1 := by
      rcases occurs_arrowPair (G := [((fun _ => none : SortCtx genSignature), y)])
          (δ.map.vertexDefined v₀) with ⟨-, hm⟩ | h1 | ⟨j, h3, hj⟩
      · exact (hM₀ _ hm).elim
      · exact ⟨⟨0, Nat.zero_lt_two⟩, h1⟩
      · obtain rfl : j = 0 := by simp only [List.length_singleton] at hj; omega
        exact ⟨⟨1, Nat.one_lt_two⟩, h3⟩
    have hlab : ∀ v, δ.map.vertex v = 2 * j.val + 1 := fun v => by rw [hv v v₀]; exact hj
    exact ⟨j, ⟨{ vertex := { forward := fun _ => ⟨0, Nat.one_pos⟩,
                             backward := fun _ => v₀,
                             leftInv := fun _ => hv _ _,
                             rightInv := fun v => Fin.ext (by
                               have h : v.val < 1 := v.isLt
                               show 0 = v.val
                               omega) },
                 edge := { forward := fun e => (hedge e).elim, backward := fun e => e.elim0,
                           leftInv := fun e => (hedge e).elim, rightInv := fun e => e.elim0 },
                 starLabel := hlab,
                 rayLink := fun e => (hedge e).elim }⟩⟩

end GraphProbe


/-! ## HD4b at a location: `A_M(x) ≅ K_M(x)` -/

section Location

variable {L : Location S} {i o : StableSite} {M : RawConstellation signature}
  {x : Term signature} {A : CaseSort S.Base}

/-- **The point of a term of `T_A` is typed at a location where `i` has the sort `A`** (support;
ledger S0.universe). -/
theorem typed_point_of_caseTypedAt (hi : L.CaseTypedAt i A) {Γ : SortCtx S} (hx : InT S Γ A x) :
    Typed S L (point i x) :=
  (typed_point hx).mono fun ℓ hℓ => by
    have hℓ' : ℓ = i := hℓ
    subst hℓ'
    exact ⟨hi.1, hi.2.trans (single_sortAt_self _ _).symm⟩

/-- **HD4b's hand theorem, `A_M(x) ≅ K_M(x)`, for a raw per-star typed `M`** (generated; ledger
G1.rel, given S0.*; HD4b, issuecomment-7327782545, l. 13): with no `H3c`, no split disjointness and
no finiteness, at a closed value `x` of the input's sort. (1) A star that admits `x` anchors a
correct saturated diagram of two vertices, the point and the star. (2) The star of a correct
saturated anchored diagram admits `x`, and every diagram anchored at that star is isomorphic to it.
(3) Diagrams anchored at distinct stars are not isomorphic. -/
theorem anchoredInputProbe (O : SortOracle S) (hio : i ≠ o) (hi : L.CaseTypedAt i A)
    (hM : ArrowShape i o M) (hMT : Typed S L M) (hx : IsValue S A x) :
    (∀ k, AdmitsInput S L i M x k → ∃ δ : PairDiagram L M (point i x),
        δ.CorrectSaturated ∧ δ.AnchoredAt i k ∧ δ.graph.vertexCount = 2 ∧
          δ.graph.edgeCount = 1) ∧
      (∀ δ : PairDiagram L M (point i x), δ.CorrectSaturated → ∀ k, δ.AnchoredAt i k →
        AdmitsInput S L i M x k ∧ ∀ ε : PairDiagram L M (point i x), ε.AnchoredAt i k →
          δ.IsoRel ε) ∧
      ∀ (δ ε : PairDiagram L M (point i x)) (k k' : Nat), δ.AnchoredAt i k → ε.AnchoredAt i k' →
        δ.IsoRel ε → k = k' := by
  have hcti : L.IsCaseTyped i := ⟨A, hi⟩
  have hpT := typed_point_of_caseTypedAt hi (isValue_iff_inT_none.mp hx)
  have hxp := InTWith.plainTerm hx
  have hxg := ground_of_isValue hx
  exact ⟨fun k hk => exists_anchoredAt_of_admitsInput hio hcti hM hxp hxg hk,
    fun δ hδ k hk => ⟨admitsInput_of_anchoredAt O hMT hpT hxp hxg hδ.1 hk,
      fun ε hε => isoRel_of_anchoredAt hio hM hk hε⟩,
    fun δ ε k k' hk hk' h => eq_of_isoRel_anchoredAt hio hM hk hk' h⟩

/-- **The count: the anchored classes are as many as the admitting stars** (generated; ledger
G1.rel, given S0.*; HD4b): for a list of the stars that admit `x`, each once, `n` anchored diagram
classes iff `n` is its length (`classCount_anchored_iff`). -/
theorem anchoredInputProbe_count (O : SortOracle S) (hio : i ≠ o) (hi : L.CaseTypedAt i A)
    (hM : ArrowShape i o M) (hMT : Typed S L M) (hx : IsValue S A x) {ks : List Nat}
    (hks : ks.Nodup) (hmem : ∀ k, k ∈ ks ↔ AdmitsInput S L i M x k) (n : Nat) :
    AnchoredClassCount L i M x n ↔ n = ks.length :=
  classCount_anchored_iff O hio ⟨A, hi⟩ hM hMT
    (typed_point_of_caseTypedAt hi (isValue_iff_inT_none.mp hx)) (InTWith.plainTerm hx)
    (ground_of_isValue hx) hks hmem n

/-- **The graph probe of two values is typed at a location where `i` and `o` have their sorts**
(support; ledger S0.universe). -/
theorem typed_graphProbe_of_caseTypedAt {B : CaseSort S.Base} {y : Term signature}
    (hi : L.CaseTypedAt i A) (ho : L.CaseTypedAt o B) (hx : IsValue S A x) (hy : IsValue S B y) :
    Typed S L (graphProbe i o x y) := by
  have hws : WellSortedFamily S B [((fun _ => none : SortCtx S), y)] := by
    intro g hg
    rw [List.mem_singleton] at hg
    rw [hg]
    exact isValue_iff_inT_none.mp hy
  refine typed_pairUnion (typed_point_of_caseTypedAt hi (isValue_iff_inT_none.mp hx))
    ((typed_familyConsumers (o := o) hws).mono fun ℓ hℓ => ?_)
  have hℓ' : ℓ = o := hℓ
  subst hℓ'
  exact ⟨ho.1, ho.2.trans (single_sortAt_self _ _).symm⟩

/-- **HD4b's graph probes, `G_M(x, y) ≅ {k | StarJointRel … k x y}`, for a raw per-star typed `M`**
(generated; ledger G1.rel, given S0.*; HD4b, issuecomment-7327782545, l. 13: "G_M(x,y) ≅
{k | R_{M,k}(x,y)} (StarJointRel) … In graph test both member site ports must be used, giving
exactly three vertices and two edges"): with no `H3c`, no split disjointness and no finiteness, at
closed values `x` and `y` of the sorts of `i` and `o`. (1) A star that realises `(x, y)` anchors a
correct saturated path of three vertices, the point, the star and the consumer. (2) The star of a
correct saturated diagram anchored at both probes realises `(x, y)`, and every diagram anchored at
that star is isomorphic to it. (3) Diagrams anchored at distinct stars are not isomorphic. Not
`psh_graphProbe_iff`, whose domain is the R_c-shaped arrows. -/
theorem anchoredGraphProbe (O : SortOracle S) (hio : i ≠ o) {B : CaseSort S.Base}
    {y : Term signature} (hi : L.CaseTypedAt i A) (ho : L.CaseTypedAt o B) (hM : ArrowShape i o M)
    (hMT : Typed S L M) (hx : IsValue S A x) (hy : IsValue S B y) :
    (∀ k s, M k = some s → StarJointRel S L i [o] s (pairValues x y) →
        ∃ δ : PairDiagram L M (graphProbe i o x y), δ.CorrectSaturated ∧ δ.GraphAnchoredAt i o k ∧
          δ.graph.vertexCount = 3 ∧ δ.graph.edgeCount = 2) ∧
      (∀ δ : PairDiagram L M (graphProbe i o x y), δ.CorrectSaturated → ∀ k,
        δ.GraphAnchoredAt i o k → (∃ s, M k = some s ∧ StarJointRel S L i [o] s (pairValues x y)) ∧
          ∀ ε : PairDiagram L M (graphProbe i o x y), ε.GraphAnchoredAt i o k → δ.IsoRel ε) ∧
      ∀ (δ ε : PairDiagram L M (graphProbe i o x y)) (k k' : Nat), δ.GraphAnchoredAt i o k →
        ε.GraphAnchoredAt i o k' → δ.IsoRel ε → k = k' := by
  have hcti : L.IsCaseTyped i := ⟨A, hi⟩
  have hcto : L.IsCaseTyped o := ⟨B, ho⟩
  have hpT := typed_graphProbe_of_caseTypedAt hi ho hx hy
  have hxp := InTWith.plainTerm hx
  have hxg := ground_of_isValue hx
  have hyp := InTWith.plainTerm hy
  have hyg := ground_of_isValue hy
  exact ⟨fun k s hs h =>
      exists_graphAnchoredAt_of_starJointRel hio hcti hcto hM hxp hxg hyp hyg hs h,
    fun δ hδ k hk => ⟨starJointRel_of_graphAnchoredAt O hio hM hMT hpT hxp hxg hyp hyg hδ.1 hk,
      fun ε hε => isoRel_of_graphAnchoredAt hio hM hk hε⟩,
    fun δ ε k k' hk hk' h => eq_of_isoRel_graphAnchoredAt hio hM hk hk' h⟩

/-- **The count for graph probes: the anchored classes are as many as the stars that realise the
pair** (generated; ledger G1.rel, given S0.*; HD4b): for a list of those stars, each once, `n`
classes iff `n` is its length (`classCount_graphAnchored_iff`). -/
theorem anchoredGraphProbe_count (O : SortOracle S) (hio : i ≠ o) {B : CaseSort S.Base}
    {y : Term signature} (hi : L.CaseTypedAt i A) (ho : L.CaseTypedAt o B) (hM : ArrowShape i o M)
    (hMT : Typed S L M) (hx : IsValue S A x) (hy : IsValue S B y) {ks : List Nat} (hks : ks.Nodup)
    (hmem : ∀ k, k ∈ ks ↔ ∃ s, M k = some s ∧ StarJointRel S L i [o] s (pairValues x y))
    (n : Nat) : GraphAnchoredClassCount L i o M x y n ↔ n = ks.length :=
  classCount_graphAnchored_iff O hio ⟨A, hi⟩ ⟨B, ho⟩ hM hMT
    (typed_graphProbe_of_caseTypedAt hi ho hx hy) (InTWith.plainTerm hx) (ground_of_isValue hx)
    (InTWith.plainTerm hy) (ground_of_isValue hy) hks hmem n

end Location

/-! ## The count API

The review of #502 (item 4) asks for direct equivalences, with no enumeration list and no
decidability: `A_M(x)` is empty iff no star admits `x`, and a singleton iff exactly one does, with
the analogues for graph probes; the bridge from a graph probe's anchored diagram to `ArrowRel`; and
an admitting star's realised output. Each is read off `anchoredInputProbe` or `anchoredGraphProbe`:
an admitting (or realising) star anchors a correct saturated diagram, and the representatives'
coverage with the uniqueness of the anchoring star up to isomorphism (`eq_of_isoRel_anchoredAt`,
`eq_of_isoRel_graphAnchoredAt`) gives the rest. The counts of any size, `ClassCount` with equality
on star indices, are the list-free forms of `anchoredInputProbe_count` and
`anchoredGraphProbe_count`. -/

/-- **"Exactly one star admits `y`" in its two readings: one star index, or one anchored class**
(support; ledger S0.psh; HD4c's "A_M(y) singleton", through HD4b's `A_M(y) ≅ K_M(y)`): for a member
typed and arrow-shaped star by star, at a closed value `y` of the input's sort, exactly one star of
`M` admits `y` iff the correct saturated diagrams of `M ⊎ [−i(y)]` anchored at a star of `M` form
exactly one isomorphism class. (⇒) by `anchoredInputProbe_count` with the list `[k]`; (⇐) by
`anchoredInputProbe`: the representative's star admits `y`, and an anchored diagram at any star
that admits `y` is isomorphic to the representative, so anchored at the same star. Moved here from
`CaseTyped.ContextSpecialization`, its name and statement unchanged, beside the other counts. -/
theorem exactlyOne_admitsInput_iff_anchoredClassCount (O : SortOracle S) {L : Location S}
    {i o : StableSite} {M : RawConstellation signature} {A : CaseSort S.Base} {y : Term signature}
    (hio : i ≠ o) (hi : L.CaseTypedAt i A) (hM : ArrowShape i o M) (hMT : Typed S L M)
    (hy : IsValue S A y) :
    (∃ k, AdmitsInput S L i M y k ∧ ∀ k', AdmitsInput S L i M y k' → k' = k) ↔
      AnchoredClassCount L i M y 1 := by
  constructor
  · rintro ⟨k, hk, huniq⟩
    refine (anchoredInputProbe_count O hio hi hM hMT hy (ks := [k])
      (List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩)
      (fun k' => ⟨fun h => ?_, fun h => List.mem_singleton.mpr (huniq k' h)⟩) 1).mpr rfl
    rw [List.mem_singleton.mp h]
    exact hk
  · rintro ⟨rep, hP, -, hcov⟩
    obtain ⟨h₁, h₂, h₃⟩ := anchoredInputProbe O hio hi hM hMT hy
    obtain ⟨hcs, k, hk⟩ := hP 0
    refine ⟨k, (h₂ _ hcs k hk).1, fun k' hk' => ?_⟩
    obtain ⟨δ, hδ, hδk, -⟩ := h₁ k' hk'
    obtain ⟨j, hj⟩ := hcov δ ⟨hδ, k', hδk⟩
    obtain rfl : j = 0 := Fin.ext (by have := j.isLt; omega)
    exact h₃ δ (rep 0) k' k hδk hk hj

section Counts

variable {L : Location S} {i o : StableSite} {M : RawConstellation signature}
  {x : Term signature} {A B : CaseSort S.Base} {y : Term signature}

/-- **An admitting star has a realised output** (support; ledger S0.sequent; the review of #502,
item 4: "every admitting star has some realized output"): with the arrow shape, the closed sorted
substitution that sends the star's guard to `x` sends its output payload to some `z`, so the star
realises `(x, z)`. The converse of `admitsInput_of_starJointRel`
(`CaseTyped.ContextSpecialization`). No sort is asked: admission already types the whole star under
its context. -/
theorem exists_starJointRel_of_admitsInput (hM : ArrowShape i o M) {k : Nat}
    (h : AdmitsInput S L i M x k) :
    ∃ s z, M k = some s ∧ StarJointRel S L i [o] s (pairValues x z) := by
  obtain ⟨s, Γ, p, π, hs, hΓ, hp, σ, hσ, hπ⟩ := h
  have hk : Occurs M k := by
    unfold Occurs
    rw [hs]
    rfl
  obtain ⟨q, t, hq⟩ := hM.output k hk
  have hk₀ : M.rayRef k p.val = some (LocalisedStellar.siteRay true i π) := by
    rw [rayRef_eq_rayAt hs, starRayAt_val, hp]
  refine ⟨s, Term.subst σ t, hs, Γ, hΓ, σ, hσ, fun j π' hj => ?_, fun n hn j t' hj => ?_⟩
  · rw [payload_eq_of_star hM hs hj hk₀]
    exact hπ
  · obtain rfl : n = 0 := by simp only [List.length_singleton] at hn; omega
    rw [payload_eq_of_star hM hs hj hq]
    rfl

/-- **No anchored class iff no star admits the input** (support; ledger S0.psh; the review of #502,
item 4): at a closed value `x` of the input's sort, `|A_M(x)| = 0` iff `K_M(x)` is empty. (⇒) an
admitting star anchors a correct saturated diagram (`anchoredInputProbe`), which no representative
of an empty family covers; (⇐) the star of a correct anchored diagram admits `x`, so nothing is left
to cover. -/
theorem anchoredClassCount_zero_iff (O : SortOracle S) (hio : i ≠ o) (hi : L.CaseTypedAt i A)
    (hM : ArrowShape i o M) (hMT : Typed S L M) (hx : IsValue S A x) :
    AnchoredClassCount L i M x 0 ↔ ∀ k, ¬ AdmitsInput S L i M x k := by
  obtain ⟨h₁, h₂, -⟩ := anchoredInputProbe O hio hi hM hMT hx
  constructor
  · rintro ⟨_rep, -, -, hcov⟩ k hk
    obtain ⟨δ, hδ, hδk, -⟩ := h₁ k hk
    obtain ⟨j, -⟩ := hcov δ ⟨hδ, k, hδk⟩
    exact j.elim0
  · intro h
    exact ⟨Fin.elim0, fun j => j.elim0, fun j => j.elim0,
      fun δ ⟨hδ, k, hk⟩ => (h k (h₂ δ hδ k hk).1).elim⟩

/-- **`|A_M(x)| = |K_M(x)|` at every size, with no list** (generated; ledger G1.rel, given S0.*;
HD4b's hand theorem as a count, issuecomment-7327782545, l. 13): at a closed value `x` of the
input's sort, the anchored classes number `n` iff exactly `n` star indices admit `x` (`ClassCount`
with equality: `n` distinct admitting indices, every admitting index among them). Along the relation
"`δ` is anchored at `k`", both ways (`ClassCount.transferRel`), by `anchoredInputProbe`: an anchored
class has an admitting star and an admitting star an anchored class, isomorphic diagrams are
anchored at one star, and diagrams anchored at one star are isomorphic. `anchoredInputProbe_count`
is the form with a list of the admitting stars; this one assumes none. -/
theorem anchoredClassCount_iff_classCount (O : SortOracle S) (hio : i ≠ o)
    (hi : L.CaseTypedAt i A) (hM : ArrowShape i o M) (hMT : Typed S L M) (hx : IsValue S A x)
    (n : Nat) : AnchoredClassCount L i M x n ↔ ClassCount (AdmitsInput S L i M x) Eq n := by
  obtain ⟨h₁, h₂, h₃⟩ := anchoredInputProbe O hio hi hM hMT hx
  have forth : ∀ δ : PairDiagram L M (point i x), (δ.CorrectSaturated ∧ ∃ k, δ.AnchoredAt i k) →
      ∃ k, AdmitsInput S L i M x k ∧ δ.AnchoredAt i k :=
    fun δ ⟨hδ, k, hk⟩ => ⟨k, (h₂ δ hδ k hk).1, hk⟩
  have back : ∀ k, AdmitsInput S L i M x k → ∃ δ : PairDiagram L M (point i x),
      (δ.CorrectSaturated ∧ ∃ k, δ.AnchoredAt i k) ∧ δ.AnchoredAt i k := fun k hk => by
    obtain ⟨δ, hδ, hδk, -⟩ := h₁ k hk
    exact ⟨δ, ⟨hδ, k, hδk⟩, hδk⟩
  have hiso : ∀ (δ : PairDiagram L M (point i x)) k (δ' : PairDiagram L M (point i x)) k',
      δ.AnchoredAt i k → δ'.AnchoredAt i k' → k = k' → δ.IsoRel δ' := by
    rintro δ k δ' k' hk hk' rfl
    exact isoRel_of_anchoredAt hio hM hk hk'
  unfold AnchoredClassCount
  exact ⟨ClassCount.transferRel (fun δ k => δ.AnchoredAt i k) forth back
      (fun δ k δ' k' hk hk' h => h₃ δ δ' k k' hk hk' h) hiso,
    ClassCount.transferRel (fun k δ => δ.AnchoredAt i k) back forth
      (fun k δ k' δ' hk hk' h => hiso δ k δ' k' hk hk' h)
      (fun k δ k' δ' hk hk' h => h₃ δ δ' k k' hk hk' h)⟩

/-- **The bridge from graph probes to `ArrowRel`** (support; ledger S0.psh; the review of #502,
item 4: "bridge graph existence to ArrowRel via jointRel_singleton_iff"): at closed values `x` and
`y` of the input's and the output's sorts, a correct saturated diagram of
`M ⊎ ([−i(x)] ⊎ [+o(y)])` anchored at both probes exists iff `(x, y)` is in `R_M`: its star realises
the pair (`anchoredGraphProbe`), and `R_M` is the joint relation with one output
(`jointRel_singleton_iff`). -/
theorem exists_graphAnchoredAt_iff_arrowRel (O : SortOracle S) (hio : i ≠ o)
    (hi : L.CaseTypedAt i A) (ho : L.CaseTypedAt o B) (hM : ArrowShape i o M) (hMT : Typed S L M)
    (hx : IsValue S A x) (hy : IsValue S B y) :
    (∃ δ : PairDiagram L M (graphProbe i o x y),
        δ.CorrectSaturated ∧ ∃ k, δ.GraphAnchoredAt i o k) ↔
      ArrowRel S L i o M x y := by
  obtain ⟨h₁, h₂, -⟩ := anchoredGraphProbe O hio hi ho hM hMT hx hy
  constructor
  · rintro ⟨δ, hδ, k, hk⟩
    obtain ⟨s, hs, hsj⟩ := (h₂ δ hδ k hk).1
    exact (jointRel_singleton_iff hM (pairValues x y)).mp ⟨k, s, hs, hsj⟩
  · intro h
    obtain ⟨k, s, hs, hsj⟩ := (jointRel_singleton_iff hM (pairValues x y)).mpr h
    obtain ⟨δ, hδ, hδk, -⟩ := h₁ k s hs hsj
    exact ⟨δ, hδ, k, hδk⟩

/-- **No anchored class of a graph probe iff the pair is not in `R_M`** (support; ledger S0.psh; the
review of #502, item 4): at closed values `x` and `y` of the input's and the output's sorts,
`|G_M(x, y)| = 0` iff no star realises `(x, y)`, iff `(x, y)` is not in `R_M`
(`exists_graphAnchoredAt_iff_arrowRel`): an anchored diagram would be covered by a representative
of an empty family, and with none there is nothing to cover. -/
theorem graphAnchoredClassCount_zero_iff (O : SortOracle S) (hio : i ≠ o)
    (hi : L.CaseTypedAt i A) (ho : L.CaseTypedAt o B) (hM : ArrowShape i o M) (hMT : Typed S L M)
    (hx : IsValue S A x) (hy : IsValue S B y) :
    GraphAnchoredClassCount L i o M x y 0 ↔ ¬ ArrowRel S L i o M x y := by
  have hbr := exists_graphAnchoredAt_iff_arrowRel O hio hi ho hM hMT hx hy
  constructor
  · rintro ⟨_rep, -, -, hcov⟩ hxy
    obtain ⟨δ, hδ, hk⟩ := hbr.mpr hxy
    obtain ⟨j, -⟩ := hcov δ ⟨hδ, hk⟩
    exact j.elim0
  · intro h
    exact ⟨Fin.elim0, fun j => j.elim0, fun j => j.elim0,
      fun δ hδ => (h (hbr.mp ⟨δ, hδ⟩)).elim⟩

/-- **Exactly one star realises the pair iff its graph probe has one anchored class** (support;
ledger S0.psh; the review of #502, item 4): at closed values `x` and `y` of the input's and the
output's sorts. (⇒) by `anchoredGraphProbe_count` with the list `[k]`; (⇐) by `anchoredGraphProbe`:
the representative's star realises `(x, y)`, and a diagram anchored at any star that realises it is
isomorphic to the representative, so anchored at the same star. -/
theorem exactlyOne_starJointRel_iff_graphAnchoredClassCount (O : SortOracle S) (hio : i ≠ o)
    (hi : L.CaseTypedAt i A) (ho : L.CaseTypedAt o B) (hM : ArrowShape i o M) (hMT : Typed S L M)
    (hx : IsValue S A x) (hy : IsValue S B y) :
    (∃ k, (∃ s, M k = some s ∧ StarJointRel S L i [o] s (pairValues x y)) ∧
        ∀ k', (∃ s, M k' = some s ∧ StarJointRel S L i [o] s (pairValues x y)) → k' = k) ↔
      GraphAnchoredClassCount L i o M x y 1 := by
  constructor
  · rintro ⟨k, hk, huniq⟩
    refine (anchoredGraphProbe_count O hio hi ho hM hMT hx hy (ks := [k])
      (List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩)
      (fun k' => ⟨fun h => ?_, fun h => List.mem_singleton.mpr (huniq k' h)⟩) 1).mpr rfl
    rw [List.mem_singleton.mp h]
    exact hk
  · rintro ⟨rep, hP, -, hcov⟩
    obtain ⟨h₁, h₂, h₃⟩ := anchoredGraphProbe O hio hi ho hM hMT hx hy
    obtain ⟨hcs, k, hk⟩ := hP 0
    refine ⟨k, (h₂ _ hcs k hk).1, fun k' ⟨s, hs, hsj⟩ => ?_⟩
    obtain ⟨δ, hδ, hδk, -⟩ := h₁ k' s hs hsj
    obtain ⟨j, hj⟩ := hcov δ ⟨hδ, k', hδk⟩
    obtain rfl : j = 0 := Fin.ext (by have := j.isLt; omega)
    exact h₃ δ (rep 0) k' k hδk hk hj

/-- **`|G_M(x, y)|` at every size, with no list** (generated; ledger G1.rel, given S0.*; HD4b's
graph probes as a count, issuecomment-7327782545, l. 13): at closed values `x` and `y` of the
input's and the output's sorts, the anchored classes of the graph probe number `n` iff exactly `n`
star indices realise `(x, y)`. As `anchoredClassCount_iff_classCount`, along the relation "`δ` is
anchored at `k`", by `anchoredGraphProbe`; `anchoredGraphProbe_count` is the form with a list. -/
theorem graphAnchoredClassCount_iff_classCount (O : SortOracle S) (hio : i ≠ o)
    (hi : L.CaseTypedAt i A) (ho : L.CaseTypedAt o B) (hM : ArrowShape i o M) (hMT : Typed S L M)
    (hx : IsValue S A x) (hy : IsValue S B y) (n : Nat) :
    GraphAnchoredClassCount L i o M x y n ↔
      ClassCount (fun k => ∃ s, M k = some s ∧ StarJointRel S L i [o] s (pairValues x y)) Eq n := by
  obtain ⟨h₁, h₂, h₃⟩ := anchoredGraphProbe O hio hi ho hM hMT hx hy
  have forth : ∀ δ : PairDiagram L M (graphProbe i o x y),
      (δ.CorrectSaturated ∧ ∃ k, δ.GraphAnchoredAt i o k) →
      ∃ k, (∃ s, M k = some s ∧ StarJointRel S L i [o] s (pairValues x y)) ∧
        δ.GraphAnchoredAt i o k :=
    fun δ ⟨hδ, k, hk⟩ => ⟨k, (h₂ δ hδ k hk).1, hk⟩
  have back : ∀ k, (∃ s, M k = some s ∧ StarJointRel S L i [o] s (pairValues x y)) →
      ∃ δ : PairDiagram L M (graphProbe i o x y),
        (δ.CorrectSaturated ∧ ∃ k, δ.GraphAnchoredAt i o k) ∧ δ.GraphAnchoredAt i o k :=
    fun k ⟨s, hs, hsj⟩ => by
      obtain ⟨δ, hδ, hδk, -⟩ := h₁ k s hs hsj
      exact ⟨δ, ⟨hδ, k, hδk⟩, hδk⟩
  have hiso : ∀ (δ : PairDiagram L M (graphProbe i o x y)) k
      (δ' : PairDiagram L M (graphProbe i o x y)) k',
      δ.GraphAnchoredAt i o k → δ'.GraphAnchoredAt i o k' → k = k' → δ.IsoRel δ' := by
    rintro δ k δ' k' hk hk' rfl
    exact isoRel_of_graphAnchoredAt hio hM hk hk'
  unfold GraphAnchoredClassCount
  exact ⟨ClassCount.transferRel (fun δ k => δ.GraphAnchoredAt i o k) forth back
      (fun δ k δ' k' hk hk' h => h₃ δ δ' k k' hk hk' h) hiso,
    ClassCount.transferRel (fun k δ => δ.GraphAnchoredAt i o k) back forth
      (fun k δ k' δ' hk hk' h => hiso δ k δ' k' hk hk' h)
      (fun k δ k' δ' hk hk' h => h₃ δ δ' k k' hk hk' h)⟩

end Counts

end TranscendentalSyntax.MLL.CaseTyped
