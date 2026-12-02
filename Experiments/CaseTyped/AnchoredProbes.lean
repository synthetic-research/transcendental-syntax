import Experiments.CaseTyped.ArrowRelations

/-!
# R_c⁺: anchored input probes (HD4a's no-go, HD4b's correspondence)

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module checks in Lean two hand results of the H-track's
HD4 record (issuecomment-7327782545), which works toward context-relative admissibility: HD4a's
no-go, that no restriction of the existing tests repairs a member with malformed splits, and HD4b's
anchored input probes, whose diagram classes are counted by the stars whose typed guard admits the
input, for a raw member typed star by star, with no `H3_c` and no split disjointness. Its fixtures
are in `CaseTyped.ContextCalibration`.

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
- *HD4a's remark, that duplicate matches collapse into one shadow class*
  (`shadowEquiv_of_anchoredAt`, `shadowClassCount_probe_one`): any two anchored diagrams have one
  trace shadow, the stars of `M` sharing one vertex label and their input rays one end label, so
  when some star admits `x` the correct saturated diagrams form one shadow class, however many
  stars admit it.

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
  domain". The record's setting, l. 3: "generated finite nonempty sorts, apart single-leaf sites,
  finite per-star typed two-ray shape plus optional plain R00 pads; do not assume global split
  disjointness on the candidate M".
- The H-track record, issuecomment-7326503626, and the review of #497 (its "Next": "prioritize
  H3c/HD3–HD4 operational context and empty-fibre counterexamples").

**What is not claimed.**
- HD4b's graph probes `G_M(x, y)`, HD4c's `ContextOK`, HD4e's specialization, the per-star
  generalisation of `CaseTyped.Composition`, HD4f's comparison with labelled bundles: later steps.
- That the anchored count is a test, a pole or a typing judgment: it counts diagram classes of one
  probe, and is not shown to be generated by tests. No definition of Gate 0 (`P_sh`, `RcShaped`,
  `H3_c`, `≃_c`, `IsExecution`) is changed, and no execution rule is added.
- Anything at an R00 input site, where links need unifiable payloads, or for a member without the
  arrow shape. Nothing about HoTT.

**Choices made here.**
- *The probe* is `M ⊎ [−i(x)]` with `[−i(x)]` R00's one-ray constellation (`point i x`), the point at
  index `1` of the union; IC6's `pointConsumers i o x []` is the same constellation, written with an
  empty family of consumers.
- *Admission* is `ExhaustiveAt`'s clause at one star and one input, with a sort context typing the
  whole star (`exhaustiveAt_iff_admitsInput` is `Iff.rfl`).
- *The anchoring clause* is stated as the record words it, an edge between the point's vertex and a
  member vertex at its input ray, and proved to be implied by saturation when the member has a star.
- *Counts* are of distinct star indices, by a list without repetition, as `calIdEtaTwo_two_pairs`
  counts occurrences, and of isomorphism classes, by `ClassCount`, as `DiagramClassCount` counts;
  never of shadows.
- *Hypotheses*: typing star by star (`Typed`), the arrow shape star by star (`ArrowShape`), `i ≠ o`,
  and `i` case-typed at the sort of `x`; no `H3_c`, no split condition, no finite support. F1 takes
  a sort oracle; `SortOracle.gen` is choice-free.

**Choice.** No declaration here uses `Classical.choice`: the representatives of the classes are a
finite family (`exists_fin_family`), counts are compared by injections (`fin_le_of_injective`), and
`omega` closes no goal that is not arithmetic, since it would argue classically.

**Ledger** (plan §4). Scope: base. Generated here: `equivC_of_not_splitsWellShaped` (G1.eqc) and
`anchoredInputProbe`, `anchoredInputProbe_count` (G1.rel), given S0.*, with the HD4 record. Support:
the no-go and its restriction (S0.H3c), admission (S0.sequent), the probe's rays and stars
(S0.pres), its links (S0.duality), the point's typing (S0.universe), and the diagrams, counts and
shadows (S0.psh). Supplied here: nothing.

**Imports.** `CaseTyped.ArrowRelations`, for `LinkDiagram.subst_eq_of_endPort`,
`sameVertexLabel_arrow` and `sameEndLabel_arrow_iff`; through it `CaseTyped.InternalCompleteness`
(`hasPartner_of_linkable`, `occurs_pairUnion_cases`, `occurs_pairUnion_odd`,
`plainTerm_of_typed_rayRef`, `Typed.mono`, `single_sortAt_self`), `CaseTyped.ArrowPlacement`
(`ArrowShape`), `CaseTyped.Grounding` (F1: `LinkDiagram.groundCorrect_of_correct`,
`SortOracle`), `CaseTyped.TreeComponents` (`LinkDiagram.partnerC_endPort`,
`LinkDiagram.linkable_of_hasPartner`, `rayPort_ext`, `rayRef_pairUnion`),
`CaseTyped.RelationalInvariance` (`rayRef_eq_rayAt`, `exists_of_starRayAt`, `pairUnion_member`),
`CaseTyped.Roles` (`typed_point`, `rayRef_pairUnion_even`, `rayRef_pairUnion_odd`) and the library's
`FiniteMultigraph.UniqueIncidentEdge` with its lemmas on connected graphs,
`IndexBijection.ofTwo` and `fin_le_of_injective`. It imports no calibration module;
`CaseTyped.ContextCalibration` imports it, and no other module does.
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

/-- **The partners of `M ⊎ [−i(x)]`** (support; ledger S0.duality), for a member with the arrow shape
from `i` to `o ≠ i`: the point's ray and an input ray, each way round. An output ray has no partner,
since nothing holds a `+` ray at `o`, and a pad none, being no site ray. -/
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

/-- **Two distinct indices that exhaust `Fin n`** (support; no ledger item): then `n = 2`. -/
theorem eq_two_of_exhaust {n : Nat} {u w : Fin n} (huw : u ≠ w) (h : ∀ v, v = u ∨ v = w) :
    n = 2 := by
  let e := IndexBijection.ofTwo u w huw h
  have h₁ := fin_le_of_injective e.forward fun a b hab => by
    rw [← e.leftInv a, ← e.leftInv b, hab]
  have h₂ := fin_le_of_injective e.backward fun a b hab => by
    rw [← e.rightInv a, ← e.rightInv b, hab]
  omega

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
  refine ⟨eq_two_of_exhaust hne hends, ?_, fun v => ?_⟩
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
ledger S0.psh; F1): a sorted ground solution (`groundCorrect_of_correct`) sends the star's input payload to
the point's closed payload, with a sort context typing the star. -/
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
(support; ledger S0.psh; HD4b, l. 13: "In empty M case input probe is an isolated correct saturated singleton, so the
anchoring clause is essential: actual raw class count is 1 but matched member count is 0"): no
star admits the input, no diagram is anchored, the one-vertex diagram of the point is correct and
saturated, and every correct saturated diagram is isomorphic to it. -/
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
  exact ⟨{ vertex := { forward := fun _ => ⟨0, Nat.one_pos⟩, backward := fun _ => ⟨0, δ.connected.1⟩,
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
  show ClassCount (fun δ : PairDiagram L M (point i x) => δ.CorrectSaturated) LinkDiagram.IsoRel n ↔ _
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
  refine ⟨fun _ => δ₀, fun _ => hδ₀, fun a b _ => Fin.ext (by have := a.isLt; have := b.isLt; omega),
    fun δ hδ => ⟨⟨0, Nat.one_pos⟩, ?_⟩⟩
  obtain ⟨k', hk'⟩ := δ.exists_anchoredAt_of_saturated hio hcti hM hMT hx hk₀ hδ.2
  exact shadowEquiv_of_anchoredAt hio hcti hM hk' hδ₀k

end Probe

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
G1.rel, given S0.*; HD4b, issuecomment-7327782545, l. 13): with no `H3c`, no split disjointness and no finiteness, at a closed
value `x` of the input's sort. (1) A star that admits `x` anchors a correct saturated diagram of two
vertices, the point and the star. (2) The star of a correct saturated anchored diagram admits `x`,
and every diagram anchored at that star is isomorphic to it. (3) Diagrams anchored at distinct
stars are not isomorphic. -/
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
G1.rel, given S0.*; HD4b): for a list of the stars that admit `x`, each once, `n` anchored diagram classes iff
`n` is its length (`classCount_anchored_iff`). -/
theorem anchoredInputProbe_count (O : SortOracle S) (hio : i ≠ o) (hi : L.CaseTypedAt i A)
    (hM : ArrowShape i o M) (hMT : Typed S L M) (hx : IsValue S A x) {ks : List Nat}
    (hks : ks.Nodup) (hmem : ∀ k, k ∈ ks ↔ AdmitsInput S L i M x k) (n : Nat) :
    AnchoredClassCount L i M x n ↔ n = ks.length :=
  classCount_anchored_iff O hio ⟨A, hi⟩ hM hMT
    (typed_point_of_caseTypedAt hi (isValue_iff_inT_none.mp hx)) (InTWith.plainTerm hx)
    (ground_of_isValue hx) hks hmem n

end Location

end TranscendentalSyntax.MLL.CaseTyped
