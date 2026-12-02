import Experiments.CaseTyped.ContextComposition

/-!
# R_c⁺: HD4c's single flat contextual probe, and `ContextOK` through it

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module checks in Lean HD4c's "single flat contextual
probe" of the H-track's HD4 record (issuecomment-7327782545, l. 21), the P0 of the review of #510
and the P1 of the review of #505: one interaction of a closed input `γ`, a case-defined `p`, the
cut's wire and a candidate `M`, whose diagram classes count the stars of `M` that admit `p(γ)`; and
`ContextOK` read off it. Its fixture is in `CaseTyped.ContextNaturalityCalibration`.

**What it defines.**
- *The flat probe* is `(p ⊎ K ⊎ M) ⊎ [−i(γ)]`: the cut union of a composite of `p` then `M`
  (`compositeUnion`, from `CaseTyped.Composition`: `p` relocated by `ρ₀`, its output moved to
  `(2, [])`; the wire `[+(2)(X), −(3)(X)]`; `M` relocated by `ρ₁`, its input moved to `(3, [])`),
  apart from the closed input point `[−i(γ)]` at the composite's input `(0, [])`, its output
  `(1, [])` free. Its diagrams are under `D_c` at the composite's interface `⊢ Γ^⊥, B`.
- *A complete path* (`LinkDiagram.FlatAnchoredAt δ k j`): a diagram with a vertex in every slot,
  the point, `p`'s star `k`, the wire and `M`'s star `j`; and `FlatAnchoredClassCount`, the number
  of isomorphism classes of its correct saturated complete paths, before any shadow. Neither
  mentions `ContextOK`.

**What it proves.** For a case-defined `p : Γ → A`, a per-star arrow `M : A → B` (typed, of the
arrow shape star by star, with finite support) and any relocations that `CompositeRelocations`
admits, between generated types:
- *Exact relocation* (`rayRef_flatProbe`, `siteRay_flatProbe`, `rayRef_flatProbe_first` and its
  kin): the probe's rays star by star and site by site. *Its links* (`partnerC_flatProbe`), at any
  location: the point and `p`'s inputs at `(0, [])`, `p`'s outputs and the wire's `+` port at
  `(2, [])`, the wire's `−` port and `M`'s inputs at `(3, [])`; `M`'s outputs have no partner.
- *Typing* (`typed_flatProbe`): the probe is typed at `{(0, []) : Γ, (1, []) : B, (2, []) : A,
  (3, []) : A}` (`flatProbeLocation`).
- *Coverage* (`LinkDiagram.flatPath_of_saturated`): a saturated diagram with a star of `M` is the
  complete path point – `p`'s star – wire – `M`'s star, four vertices and three edges. *What a
  correct one admits* (`LinkDiagram.flatPath_admits`): its star of `p` admits `γ`, so is `p`'s one
  star that does, and its star of `M` admits `p(γ)`, by typed unifiability
  (`unifiable_iff_exists_instanceSet`) and `p`'s determinacy. *Every star of `M` admitting `p(γ)`*
  lies on a correct saturated complete path (`exists_flatPath`, built with
  `LinkDiagram.ofChain3`).
- *Occurrence identity* (`isoRel_of_flatPath`, `eq_of_isoRel_flatPath`): two correct saturated
  complete paths are isomorphic iff they pass the same star of `M`.
- *HD4c's count* (`flatAnchoredClassCount_iff_classCount`): at `(γ, y)` in `R_p`, for every `n`,
  the complete paths form `n` classes iff exactly `n` stars of `M` admit `y`, `|K_M(p(γ))| = n`;
  so iff `M ⊎ [−i(y)]` has `n` anchored classes, HD4b's `A_M(p(γ))`
  (`flatAnchoredClassCount_iff_anchoredClassCount`), and, for `M` with a star, iff every composite
  of `p` then `M` has `n` occurrences admitting `γ` (`flatAnchoredClassCount_iff_composite`, with
  #510's `composite_admitsInput_count`).
- *`ContextOK` through the probe* (`contextOK_iff_flatAnchoredClassCount`): `ContextOK p M` iff at
  every closed `γ` the complete paths form exactly one class. All of it packaged:
  `flatContextualProbe`.

**Source contract.**
- The HD4 record, issuecomment-7327782545 (its body, line by line). HD4c, l. 21: "Single flat
  contextual probe formulation: build an apart union with a distinguished closed input point
  −iΓ(γ), p, its usual wire, and M, output free. Use a relation equal to DualC at the external
  input, DualD on cut sites (or DualC throughout the typed chain; correctness then filters
  incompatibilities), restrict to complete paths containing every required slot. For nonempty p,M
  the per-star shape and static linkability force one vertex per slot; for empty M anchoring
  rejects incomplete paths. F1 gives exactly one class per compatible pair (p-star,M-star) at γ.
  Since p is shaped/functional/total, its matching occurrence and intermediate value are unique;
  count is exactly |K_M(p(γ))|. Conversely every matching M star yields the closed solution by
  combining assignments with the wire variable. This is a direct contextual interaction criterion,
  not a precomputed reachability table. Exact relocation, type context and coverage proofs remain
  Lean targets. Distinguish from PSh and from a new unification rule." HD4b, l. 11, `K_M(x)` and
  `A_M(x)`; HD4c, l. 19, `ContextOK`.
- The review of #510 (its P0): "Define independently a complete anchored path containing the closed
  input γ, p, wire and M, with output free. Prove that its diagram-class count is |K_M(p(γ))|,
  including exact relocation, typing, coverage and occurrence identity; then derive ContextOK
  through this interaction. Do not define the probe using ContextOK or claim it is already PSh."
- The review of #505 (its P1): "formalize HD4c's single flat anchored contextual probe over point,
  p, wire, M, counting complete paths before shadowing."

**What is not claimed.**
- That the flat probe is a test, a pole or `P_sh`: it is a count of diagram classes of one
  constellation, as HD4b's anchored count is; nor that its verdict is a typing judgement, an
  internal contextual judgement, comprehension or dependent formation. `ContextOK` stays the
  external predicate of `CaseTyped.ContextSpecialization`; this module reads it off an interaction
  and does not redefine it. No new unification or execution rule.
- Anything for a candidate that is not a per-star arrow (an ill-typed branch, invisible to
  admission, is seen by HD4b's anchored probe and by the cut, as
  `CaseTyped.ContextNaturalityCalibration` shows), for an empty `p`, or for H3c's empty factors
  (#504).
- No definition of Gate 0 (`P_sh`, `RcShaped`, `H3_c`, `≃_c`, `IsExecution`, `CompositeExecution`)
  or of `ContextOK` is changed, and no target is.

**Choices made here.**
- *The link relation, site by site*: `D_c` at the composite's interface `arrowLocation κ g b`. Its
  case-typed sites are the external input `(0, [])` and output `(1, [])`, where links are static,
  as HD4b's anchored input probe links the point to every guard; the cut sites `(2, [])` and
  `(3, [])` are not sites of that location, so a link there asks unifiable payloads, which is `D`,
  the relation of the cut's execution (`WiredCutExecution`). So static linkability at the input
  forces the point onto a complete path, correctness selects `p`'s matching guard, and the paths
  through the cut are the composite's. On the probe the choice at the cut sites does not matter:
  the wire's payloads are a variable, which unifies with every plain payload, so `D_c` with the cut
  sites typed (`flatProbeLocation`), HD4c's alternative, links the same pairs; the links are
  classified at any location (`partnerC_flatProbe`).
- *The layout*: `C ⊎ [−i(γ)]` as a pair union, the point at `1`, so that `p`'s star `k` is at
  `8k`, the wire at `4` and `M`'s star `j` at `4j + 2` (`compositeUnion`'s `4k`, `2`, `2j + 1`).
- *Complete* is a vertex in each of the four slots; with `p` and `M` having stars, saturation then
  forces the whole path. *Counts* are `ClassCount` with `LinkDiagram.IsoRel`, as
  `AnchoredClassCount` counts, compared with star indices by `ClassCount.transferRel`.
- *The relocations* are any that `CompositeRelocations` admits, so the count holds at every
  composite's relocations. *Hypotheses*: `p` case-defined (R_c-shaped for its one admitting star,
  determinate for its output, total and functional) and `M` a per-star arrow (typed).

**Choice.** `Classical.choice` is used by every declaration whose statement mentions the probe,
through `compositeUnion`'s relocations (`SiteRelocation.relocate`, which chooses):
`FlatAnchoredClassCount`, `rayRef_flatProbe`, `siteRay_flatProbe`, `partnerC_flatProbe`,
`rayRef_flatProbe_point`, `rayRef_flatProbe_first`, `rayRef_flatProbe_wire_zero`,
`rayRef_flatProbe_wire_one`, `rayRef_flatProbe_second`, `occurs_flatProbe_second`,
`typed_flatProbe`, `LinkDiagram.flatProbe_end`, `LinkDiagram.flatPath_of_saturated`,
`LinkDiagram.flatPath_admits`, `exists_flatPath`, `isoRel_of_flatPath`, `eq_of_isoRel_flatPath`,
`flatAnchoredClassCount_iff_classCount`, `flatAnchoredClassCount_iff_anchoredClassCount`,
`flatAnchoredClassCount_iff_composite`, `contextOK_iff_flatAnchoredClassCount` and
`flatContextualProbe`. Their proofs choose nothing else: the edge and vertex bijections are defined
by cases, the counts are carried by `ClassCount.transferRel`. `LinkDiagram.FlatAnchoredAt`,
`flatProbeLocation`, `flatProbeLocation_caseTypedAt`, `LinkDiagram.chainGraph3`,
`LinkDiagram.chainGraph3_connected` and `LinkDiagram.ofChain3` use none.

**Ledger** (plan §4). Scope: base. Generated here: `flatAnchoredClassCount_iff_classCount`,
`flatAnchoredClassCount_iff_anchoredClassCount`, `contextOK_iff_flatAnchoredClassCount` and
`flatContextualProbe` (G1.rel, given S0.*, S1.wire), and `flatAnchoredClassCount_iff_composite`
(G1.comp, given S0.*, S1.wire), with the HD4 record. Support: the probe's definitions, its diagrams,
the path constructor and the coverage and identity lemmas (S0.psh), its rays (S0.pres), its links
(S0.duality), its location (S0.interface), its typing (S0.universe), and what a complete path
admits (S0.sequent). Supplied here: nothing.

**Imports.** `CaseTyped.ContextComposition`, for #510's count (`composite_admitsInput_count`) and
`admitsInput_unique_of_rcShaped`; through it `CaseTyped.ContextSpecialization` (`ContextOK`),
`CaseTyped.AnchoredProbes` (`AdmitsInput`, `AnchoredClassCount`,
`anchoredClassCount_iff_classCount`,
`exactlyOne_admitsInput_iff_anchoredClassCount`, `payload_eq_of_star`, `rayRef_probeUnion_point`),
`CaseTyped.Composition` (`compositeUnion`, `CompositeRelocations`,
`compositeUnion_rayRef_cases_perStar`, `compositeUnion_rayRef_first` and its kin,
`compositeUnion_isSome`, `PerStarArrow.rays`, `PerStarArrow.star_typed`),
`CaseTyped.ArrowPlacement` (`PerStarArrow`, `perStarArrow_of_rcShaped`, `inputSite_arrow_iff`),
`CaseTyped.PointBiorthogonals` (`unifiable_iff_exists_instanceSet`), `CaseTyped.Grounding`
(`LinkDiagram.solves_of_correct`, `LinkDiagram.correct_of_solves`, `edgeHolds_iff_payloads`,
`ground_of_isValue`, `hasVar_siteRay`), `CaseTyped.ArrowRelations`
(`LinkDiagram.subst_eq_of_endPort`, `isValue_of_arrowRel`, `exhaustiveAt_iff_arrowRel`),
`CaseTyped.InternalCompleteness` (`hasPartner_of_linkable`, `exists_occurs_of_rcShaped`,
`LinkDiagram.fin_three_cases`), `CaseTyped.TreeComponents` (`LinkDiagram.partnerC_endPort`,
`LinkDiagram.linkable_of_hasPartner`, `rayRef_pairUnion`, `rayPort_ext`),
`CaseTyped.RelationalInvariance`
(`rayRef_eq_rayAt`, `exists_of_starRayAt`, `eq_of_subst_eq_of_hasVar`, `pairUnion_member`),
`CaseTyped.Diagrams` (`LinkDiagram`, `occurs_of_indexedRay`), `CaseTyped.DeterminacyCriterion`
(`caseArrow_functional`, `arrowSequent_iff_exhaustiveAt`) and the library's
`FiniteMultigraph.Connected.forall_of_closed` and `LocalisedStellar.unifiable_X`. It imports no
calibration module; `CaseTyped.ContextNaturalityCalibration` imports it, and no other module does.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

/-! ## The flat probe and its complete paths -/

/-- **A diagram of the flat probe holds every slot, through `p`'s star `k` and `M`'s star `j`**
(support; ledger S0.psh; HD4c, issuecomment-7327782545, l. 21: "restrict to complete paths
containing every required slot"): a vertex at the point `[−i(γ)]`, at `1` in `C ⊎ [−i(γ)]`, one at
`p`'s star `k`, at `8k`, one at the wire, at `4`, and one at `M`'s star `j`, at `4j + 2`, `C` being
the cut union `p ⊎ K ⊎ M` of `CaseTyped.Composition` (`compositeUnion`). It reads the diagram's
vertex labels only. -/
def LinkDiagram.FlatAnchoredAt {C T : RawConstellation signature} {R : LinkRelation}
    (δ : LinkDiagram (pairUnion C T) R) (k j : Nat) : Prop :=
  (∃ v, δ.map.vertex v = 1) ∧ (∃ v, δ.map.vertex v = 8 * k) ∧ (∃ v, δ.map.vertex v = 4) ∧
    ∃ v, δ.map.vertex v = 4 * j + 2

/-- **`|F_{p,M}(γ)| = n`: the complete paths of the flat probe form `n` classes** (support; ledger
S0.psh; HD4c, l. 21): exactly `n` isomorphism classes of correct saturated `D_c`-diagrams at `L` of
`(p ⊎ K ⊎ M) ⊎ [−i(γ)]` holding every slot (`LinkDiagram.FlatAnchoredAt`), counted by `ClassCount`
as `AnchoredClassCount` counts, before any shadow. It is defined without `ContextOK`. -/
def FlatAnchoredClassCount {S : SortSignature} (L : Location S) (a : Nat) (ρ₀ ρ₁ : SiteRelocation)
    (p M : RawConstellation signature) (γ : Term signature) (n : Nat) : Prop :=
  ClassCount (fun δ : PairDiagram L (compositeUnion a ρ₀ ρ₁ p M) (point (rootSite 0) γ) =>
    δ.CorrectSaturated ∧ ∃ k j, δ.FlatAnchoredAt k j) LinkDiagram.IsoRel n

/-! ## The rays and the partners of the flat probe -/

section Rays

variable {κ : Nat → Option (CaseSort genSignature.Base)} {g a b : Nat}
  {p M : RawConstellation signature} {ρ₀ ρ₁ : SiteRelocation} {γ : Term signature}

/-- **The rays of the flat probe** (support; ledger S0.pres): the point's `−i(γ)` at `(1, 0)`; at
`8k`, `p`'s star `k` relocated by `ρ₀`, its input at `(0, [])`, its output moved to `(2, [])`, and
its pads; at `4`, the wire `[+(2)(X), −(3)(X)]`; at `4j + 2`, `M`'s star `j` relocated by `ρ₁`, its
input moved to `(3, [])`, its output at `(1, [])`, and its pads. -/
theorem rayRef_flatProbe (hρ : CompositeRelocations ρ₀ ρ₁) (hp : PerStarArrow κ g a p)
    (hM : PerStarArrow κ a b M) {n q : Nat} {r : Term signature}
    (h : (pairUnion (compositeUnion a ρ₀ ρ₁ p M) (point (rootSite 0) γ)).rayRef n q = some r) :
    (n = 1 ∧ q = 0 ∧ r = LocalisedStellar.siteRay false (rootSite 0) γ) ∨
      (n % 8 = 0 ∧ ((∃ π, r = LocalisedStellar.siteRay true (rootSite 0) π ∧
            p.rayRef (n / 8) q = some (LocalisedStellar.siteRay true (rootSite 0) π)) ∨
          (∃ t, r = LocalisedStellar.siteRay false (rootSite 2) t ∧
            p.rayRef (n / 8) q = some (LocalisedStellar.siteRay false (rootSite 1) t)) ∨
          (PlainTerm r ∧ p.rayRef (n / 8) q = some r))) ∨
      (n = 4 ∧ ((q = 0 ∧ r = LocalisedStellar.siteRay true (rootSite 2) X) ∨
        (q = 1 ∧ r = LocalisedStellar.siteRay false (rootSite 3) X))) ∨
      (n % 4 = 2 ∧ ((∃ u, r = LocalisedStellar.siteRay true (rootSite 3) u ∧
            M.rayRef (n / 4) q = some (LocalisedStellar.siteRay true (rootSite 0) u)) ∨
          (∃ s, r = LocalisedStellar.siteRay false (rootSite 1) s ∧
            M.rayRef (n / 4) q = some (LocalisedStellar.siteRay false (rootSite 1) s)) ∨
          (PlainTerm r ∧ M.rayRef (n / 4) q = some r))) := by
  rw [rayRef_pairUnion] at h
  by_cases hn : n % 2 = 0
  · rw [ite_eq_left hn] at h
    rcases compositeUnion_rayRef_cases_perStar hρ hp hM h with ⟨h4, hcase⟩ | ⟨h2, hcase⟩ |
        ⟨h1, hcase⟩
    · have hd : n / 2 / 4 = n / 8 := by omega
      rw [hd] at hcase
      refine .inr (.inl ⟨by omega, ?_⟩)
      rcases hcase with ⟨π, rfl, hπ, -⟩ | ⟨t, rfl, ht, -⟩ | ⟨hpl, hr⟩
      · exact .inl ⟨π, rfl, hπ⟩
      · exact .inr (.inl ⟨t, rfl, ht⟩)
      · exact .inr (.inr ⟨hpl, hr⟩)
    · exact .inr (.inr (.inl ⟨by omega, hcase⟩))
    · have hd : n / 2 / 2 = n / 4 := by omega
      rw [hd] at hcase
      refine .inr (.inr (.inr ⟨by omega, ?_⟩))
      rcases hcase with ⟨u, rfl, hu, -⟩ | ⟨s, rfl, hs, -⟩ | ⟨hpl, hr⟩
      · exact .inl ⟨u, rfl, hu⟩
      · exact .inr (.inl ⟨s, rfl, hs⟩)
      · exact .inr (.inr ⟨hpl, hr⟩)
  · rw [ite_eq_right hn] at h
    obtain ⟨h0, rfl, rfl⟩ := LocalisedStellar.oneRay_rayRef h
    exact .inl ⟨by omega, rfl, rfl⟩

/-- **The site rays of the flat probe, by site and sign** (support; ledger S0.pres): at `(0, [])`
the point's `−` ray and `p`'s inputs; at `(2, [])` `p`'s outputs and the wire's `+` ray; at
`(3, [])` the wire's `−` ray and `M`'s inputs; at `(1, [])` `M`'s outputs, all `−`. -/
theorem siteRay_flatProbe (hρ : CompositeRelocations ρ₀ ρ₁) (hp : PerStarArrow κ g a p)
    (hM : PerStarArrow κ a b M) {n q : Nat} {c : Bool} {ℓ : StableSite} {t : Term signature}
    (h : (pairUnion (compositeUnion a ρ₀ ρ₁ p M) (point (rootSite 0) γ)).rayRef n q =
      some (LocalisedStellar.siteRay c ℓ t)) :
    (ℓ = rootSite 0 ∧ c = false ∧ n = 1 ∧ q = 0) ∨
      (ℓ = rootSite 0 ∧ c = true ∧ n % 8 = 0 ∧
        p.rayRef (n / 8) q = some (LocalisedStellar.siteRay true (rootSite 0) t)) ∨
      (ℓ = rootSite 2 ∧ c = false ∧ n % 8 = 0 ∧
        p.rayRef (n / 8) q = some (LocalisedStellar.siteRay false (rootSite 1) t)) ∨
      (ℓ = rootSite 2 ∧ c = true ∧ n = 4 ∧ q = 0) ∨
      (ℓ = rootSite 3 ∧ c = false ∧ n = 4 ∧ q = 1) ∨
      (ℓ = rootSite 3 ∧ c = true ∧ n % 4 = 2 ∧
        M.rayRef (n / 4) q = some (LocalisedStellar.siteRay true (rootSite 0) t)) ∨
      (ℓ = rootSite 1 ∧ c = false ∧ n % 4 = 2) := by
  rcases rayRef_flatProbe hρ hp hM h with ⟨hn, hq, he⟩ |
      ⟨h8, ⟨π, he, hπ⟩ | ⟨t', he, ht'⟩ | ⟨hpl, -⟩⟩ | ⟨hn, ⟨hq, he⟩ | ⟨hq, he⟩⟩ |
      ⟨h2, ⟨u, he, hu⟩ | ⟨s, he, -⟩ | ⟨hpl, -⟩⟩
  · obtain ⟨rfl, rfl, -⟩ := LocalisedStellar.siteRay_inj he
    exact .inl ⟨rfl, rfl, hn, hq⟩
  · obtain ⟨rfl, rfl, rfl⟩ := LocalisedStellar.siteRay_inj he
    exact .inr (.inl ⟨rfl, rfl, h8, hπ⟩)
  · obtain ⟨rfl, rfl, rfl⟩ := LocalisedStellar.siteRay_inj he
    exact .inr (.inr (.inl ⟨rfl, rfl, h8, ht'⟩))
  · exact absurd hpl LocalisedStellar.siteRay_not_plain
  · obtain ⟨rfl, rfl, -⟩ := LocalisedStellar.siteRay_inj he
    exact .inr (.inr (.inr (.inl ⟨rfl, rfl, hn, hq⟩)))
  · obtain ⟨rfl, rfl, -⟩ := LocalisedStellar.siteRay_inj he
    exact .inr (.inr (.inr (.inr (.inl ⟨rfl, rfl, hn, hq⟩))))
  · obtain ⟨rfl, rfl, rfl⟩ := LocalisedStellar.siteRay_inj he
    exact .inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, rfl, h2, hu⟩)))))
  · obtain ⟨rfl, rfl, -⟩ := LocalisedStellar.siteRay_inj he
    exact .inr (.inr (.inr (.inr (.inr (.inr ⟨rfl, rfl, h2⟩)))))
  · exact absurd hpl LocalisedStellar.siteRay_not_plain

/-- **The partners of the flat probe** (support; ledger S0.duality), under `D_c` at any location:
the point's ray and an input of `p`, at `(0, [])`; an output of `p` and the wire's port `0`, at
`(2, [])`; the wire's port `1` and an input of `M`, at `(3, [])`; each way round. `M`'s outputs have
no partner: nothing holds a `+` ray at `(1, [])`; and a pad none, being no site ray. -/
theorem partnerC_flatProbe (hρ : CompositeRelocations ρ₀ ρ₁) (hp : PerStarArrow κ g a p)
    (hM : PerStarArrow κ a b M) {L : Location genSignature} {n q m q' : Nat}
    (h : PartnerC L (pairUnion (compositeUnion a ρ₀ ρ₁ p M) (point (rootSite 0) γ)) n q m q') :
    (n = 1 ∧ q = 0 ∧ m % 8 = 0 ∧
        ∃ π, p.rayRef (m / 8) q' = some (LocalisedStellar.siteRay true (rootSite 0) π)) ∨
      (n % 8 = 0 ∧ (∃ π, p.rayRef (n / 8) q = some (LocalisedStellar.siteRay true (rootSite 0) π)) ∧
        m = 1 ∧ q' = 0) ∨
      (n % 8 = 0 ∧
        (∃ t, p.rayRef (n / 8) q = some (LocalisedStellar.siteRay false (rootSite 1) t)) ∧
        m = 4 ∧ q' = 0) ∨
      (n = 4 ∧ q = 0 ∧ m % 8 = 0 ∧
        ∃ t, p.rayRef (m / 8) q' = some (LocalisedStellar.siteRay false (rootSite 1) t)) ∨
      (n = 4 ∧ q = 1 ∧ m % 4 = 2 ∧
        ∃ u, M.rayRef (m / 4) q' = some (LocalisedStellar.siteRay true (rootSite 0) u)) ∨
      (n % 4 = 2 ∧ (∃ u, M.rayRef (n / 4) q = some (LocalisedStellar.siteRay true (rootSite 0) u)) ∧
        m = 4 ∧ q' = 1) := by
  obtain ⟨x, y, hx, hy, c, ℓ, t, u, rfl, rfl, -, -, -⟩ := h
  rcases siteRay_flatProbe hρ hp hM hx with ⟨rfl, rfl, hn, hq⟩ | ⟨rfl, rfl, hn, hπ⟩ |
      ⟨rfl, rfl, hn, ht⟩ | ⟨rfl, rfl, hn, hq⟩ | ⟨rfl, rfl, hn, hq⟩ | ⟨rfl, rfl, hn, hu⟩ |
      ⟨rfl, rfl, hn⟩ <;>
    rcases siteRay_flatProbe hρ hp hM hy with ⟨hℓ, hc, hm, hq'⟩ | ⟨hℓ, hc, hm, hπ'⟩ |
      ⟨hℓ, hc, hm, ht'⟩ | ⟨hℓ, hc, hm, hq'⟩ | ⟨hℓ, hc, hm, hq'⟩ | ⟨hℓ, hc, hm, hu'⟩ |
      ⟨hℓ, hc, hm⟩ <;>
    first
      | exact absurd hℓ (by decide)
      | exact absurd hc (by decide)
      | exact .inl ⟨hn, hq, hm, _, hπ'⟩
      | exact .inr (.inl ⟨hn, ⟨_, hπ⟩, hm, hq'⟩)
      | exact .inr (.inr (.inl ⟨hn, ⟨_, ht⟩, hm, hq'⟩))
      | exact .inr (.inr (.inr (.inl ⟨hn, hq, hm, _, ht'⟩)))
      | exact .inr (.inr (.inr (.inr (.inl ⟨hn, hq, hm, _, hu'⟩))))
      | exact .inr (.inr (.inr (.inr (.inr ⟨hn, ⟨_, hu⟩, hm, hq'⟩))))

/-- **The point's ray in the flat probe, at `(1, 0)`** (support; ledger S0.pres). -/
theorem rayRef_flatProbe_point :
    (pairUnion (compositeUnion a ρ₀ ρ₁ p M) (point (rootSite 0) γ)).rayRef 1 0 =
      some (LocalisedStellar.siteRay false (rootSite 0) γ) :=
  rayRef_probeUnion_point

/-- **`p`'s star `k` in the flat probe, at `8k`, relocated by `ρ₀`** (support; ledger S0.pres). -/
theorem rayRef_flatProbe_first (k q : Nat) :
    (pairUnion (compositeUnion a ρ₀ ρ₁ p M) (point (rootSite 0) γ)).rayRef (8 * k) q =
      (p.rayRef k q).map ρ₀.ray := by
  rw [show 8 * k = 2 * (4 * k) by omega, rayRef_pairUnion_even, compositeUnion_rayRef_first]
  exact RawConstellation.rayRef_mapRays _ _ _ _

/-- **The wire in the flat probe, at `4`** (support; ledger S0.pres): `+(2)(X)` at `0`. -/
theorem rayRef_flatProbe_wire_zero :
    (pairUnion (compositeUnion a ρ₀ ρ₁ p M) (point (rootSite 0) γ)).rayRef 4 0 =
      some (LocalisedStellar.siteRay true (rootSite 2) X) := by
  rw [show (4 : Nat) = 2 * 2 by rfl, rayRef_pairUnion_even]
  exact compositeUnion_rayRef_wire_zero

/-- **The wire in the flat probe, at `4`** (support; ledger S0.pres): `−(3)(X)` at `1`. -/
theorem rayRef_flatProbe_wire_one :
    (pairUnion (compositeUnion a ρ₀ ρ₁ p M) (point (rootSite 0) γ)).rayRef 4 1 =
      some (LocalisedStellar.siteRay false (rootSite 3) X) := by
  rw [show (4 : Nat) = 2 * 2 by rfl, rayRef_pairUnion_even]
  exact compositeUnion_rayRef_wire_one

/-- **`M`'s star `j` in the flat probe, at `4j + 2`, relocated by `ρ₁`** (support; ledger S0.pres).
-/
theorem rayRef_flatProbe_second (j q : Nat) :
    (pairUnion (compositeUnion a ρ₀ ρ₁ p M) (point (rootSite 0) γ)).rayRef (4 * j + 2) q =
      (M.rayRef j q).map ρ₁.ray := by
  rw [show 4 * j + 2 = 2 * (2 * j + 1) by omega, rayRef_pairUnion_even,
    compositeUnion_rayRef_second]
  exact RawConstellation.rayRef_mapRays _ _ _ _

/-- **`M`'s star `j` is in the flat probe when it occurs** (support; ledger S0.pres): the star at
`4j + 2` is `M`'s star `j`, relocated. -/
theorem occurs_flatProbe_second {j : Nat}
    (h : Occurs (pairUnion (compositeUnion a ρ₀ ρ₁ p M) (point (rootSite 0) γ)) (4 * j + 2)) :
    (M j).isSome = true := by
  unfold Occurs at h
  rw [show 4 * j + 2 = 2 * (2 * j + 1) by omega, pairUnion_member] at h
  rcases compositeUnion_isSome h with ⟨h₁, -⟩ | h₂ | ⟨-, h₃⟩
  · omega
  · omega
  · rwa [show (2 * j + 1) / 2 = j by omega] at h₃

end Rays

/-! ## The flat probe is typed -/

section Typing

/-- **The location of the flat probe** (support; ledger S0.interface; HD4c, l. 21: "Exact
relocation,
type context and coverage proofs remain Lean targets"): the composite's input `(0, [])` of sort `Γ`,
its output `(1, [])` of sort `B`, and the cut's two sites `(2, [])` and `(3, [])`, each of the cut's
sort `A`. -/
def flatProbeLocation {S : SortSignature} (G A B : CaseSort S.Base) : Location S :=
  ((Location.single (rootSite 0) G).union (Location.single (rootSite 1) B)).union
    ((Location.single (rootSite 2) A).union (Location.single (rootSite 3) A))

/-- **The sites and sorts of the flat probe's location** (support; ledger S0.interface). -/
theorem flatProbeLocation_caseTypedAt {S : SortSignature} {G A B : CaseSort S.Base} :
    (flatProbeLocation G A B).CaseTypedAt (rootSite 0) G ∧
      (flatProbeLocation G A B).CaseTypedAt (rootSite 1) B ∧
      (flatProbeLocation G A B).CaseTypedAt (rootSite 2) A ∧
      (flatProbeLocation G A B).CaseTypedAt (rootSite 3) A := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    simp [flatProbeLocation, Location.union, Location.single, rootSite]

variable {κ : Nat → Option (CaseSort genSignature.Base)} {g a b : Nat}
  {G A B : CaseSort genSignature.Base} {p M : RawConstellation signature}
  {ρ₀ ρ₁ : SiteRelocation} {γ : Term signature}

/-- **The flat probe is typed at its location** (support; ledger S0.universe; HD4c, l. 21: "type
context"; the review of #510, P0: "including exact relocation, typing"): for `p` and `M` per-star
arrows at `Γ → A` and `A → B` and `γ` a closed value of `Γ`, every star of
`(p ⊎ K ⊎ M) ⊎ [−i(γ)]` is typed at `{(0, []) : Γ, (1, []) : B, (2, []) : A, (3, []) : A}`: the
point
under the empty context; a star of `p`, relocated, under its own context, its output now at
`(2, [])` of sort `A`; the wire under the context giving its variable the sort `A`; a star of `M`,
relocated, under its own context, its input now at `(3, [])`. -/
theorem typed_flatProbe (hg : κ g = some G) (ha : κ a = some A) (hb : κ b = some B)
    (hρ : CompositeRelocations ρ₀ ρ₁) (hp : PerStarArrow κ g a p) (hM : PerStarArrow κ a b M)
    (hγ : IsValue genSignature G γ) :
    Typed genSignature (flatProbeLocation G A B)
      (pairUnion (compositeUnion a ρ₀ ρ₁ p M) (point (rootSite 0) γ)) := by
  obtain ⟨⟨h0s, h0⟩, ⟨h1s, h1⟩, ⟨h2s, h2⟩, ⟨h3s, h3⟩⟩ :=
    flatProbeLocation_caseTypedAt (S := genSignature) (G := G) (A := A) (B := B)
  -- a pad stays a pad
  have pad : ∀ {Γ : SortCtx genSignature} {L : Location genSignature} {r : Term signature},
      PlainTerm r → RayTyped genSignature L Γ r →
        RayTyped genSignature (flatProbeLocation G A B) Γ r := by
    intro Γ L r hpl hr
    rcases hr with ⟨_, _, _, rfl, -⟩ | hpad
    · exact absurd hpl LocalisedStellar.siteRay_not_plain
    · exact .inr hpad
  -- one context types all the rays at each index of the probe
  have key : ∀ n, ∃ Γ : SortCtx genSignature, ∀ q r,
      (pairUnion (compositeUnion a ρ₀ ρ₁ p M) (point (rootSite 0) γ)).rayRef n q = some r →
        RayTyped genSignature (flatProbeLocation G A B) Γ r := by
    intro n
    by_cases hn1 : n = 1
    · refine ⟨fun _ => none, fun q r h => ?_⟩
      rcases rayRef_flatProbe hρ hp hM h with ⟨-, -, rfl⟩ | ⟨h8, -⟩ | ⟨h4, -⟩ | ⟨h2', -⟩
      · exact .inl ⟨false, rootSite 0, γ, rfl, h0s, .inl ⟨G, h0, isValue_iff_inT_none.mp hγ⟩⟩
      all_goals omega
    by_cases hn4 : n = 4
    · refine ⟨fun x => if x = 0 then some A else none, fun q r h => ?_⟩
      have hX : InT genSignature (fun x => if x = 0 then some A else none) A X :=
        .var ⟨rfl, sortInhabited_gen A⟩
      rcases rayRef_flatProbe hρ hp hM h with ⟨h1', -⟩ | ⟨h8, -⟩ |
          ⟨-, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ | ⟨h2', -⟩
      · omega
      · omega
      · exact .inl ⟨true, rootSite 2, X, rfl, h2s, .inl ⟨A, h2, hX⟩⟩
      · exact .inl ⟨false, rootSite 3, X, rfl, h3s, .inl ⟨A, h3, hX⟩⟩
      · omega
    by_cases hn8 : n % 8 = 0
    · by_cases hpk : (p (n / 8)).isSome = true
      · obtain ⟨Γ, hΓ⟩ := hp.star_typed hpk
        refine ⟨Γ, fun q r h => ?_⟩
        rcases rayRef_flatProbe hρ hp hM h with ⟨h1', -⟩ |
            ⟨-, ⟨π, rfl, hπ⟩ | ⟨t, rfl, ht⟩ | ⟨hpl, hr⟩⟩ | ⟨h4, -⟩ | ⟨h2', -⟩
        · omega
        · exact .inl ⟨true, rootSite 0, π, rfl, h0s, .inl ⟨G, h0,
            inT_of_rayTyped (arrowLocation_sortAt_input.trans hg) (hΓ q _ hπ)⟩⟩
        · exact .inl ⟨false, rootSite 2, t, rfl, h2s, .inl ⟨A, h2,
            inT_of_rayTyped (arrowLocation_sortAt_output.trans ha) (hΓ q _ ht)⟩⟩
        · exact pad hpl (hΓ q _ hr)
        · omega
        · omega
      · refine ⟨fun _ => none, fun q r h => ?_⟩
        rcases rayRef_flatProbe hρ hp hM h with ⟨h1', -⟩ |
            ⟨-, ⟨π, -, hπ⟩ | ⟨t, -, ht⟩ | ⟨-, hr⟩⟩ | ⟨h4, -⟩ | ⟨h2', -⟩
        · omega
        · exact absurd (RawConstellation.isSome_of_rayRef hπ) hpk
        · exact absurd (RawConstellation.isSome_of_rayRef ht) hpk
        · exact absurd (RawConstellation.isSome_of_rayRef hr) hpk
        · omega
        · omega
    by_cases hn2 : n % 4 = 2
    · by_cases hMj : (M (n / 4)).isSome = true
      · obtain ⟨Γ, hΓ⟩ := hM.star_typed hMj
        refine ⟨Γ, fun q r h => ?_⟩
        rcases rayRef_flatProbe hρ hp hM h with ⟨h1', -⟩ | ⟨h8, -⟩ | ⟨h4, -⟩ |
            ⟨-, ⟨u, rfl, hu⟩ | ⟨s, rfl, hs⟩ | ⟨hpl, hr⟩⟩
        · omega
        · omega
        · omega
        · exact .inl ⟨true, rootSite 3, u, rfl, h3s, .inl ⟨A, h3,
            inT_of_rayTyped (arrowLocation_sortAt_input.trans ha) (hΓ q _ hu)⟩⟩
        · exact .inl ⟨false, rootSite 1, s, rfl, h1s, .inl ⟨B, h1,
            inT_of_rayTyped (arrowLocation_sortAt_output.trans hb) (hΓ q _ hs)⟩⟩
        · exact pad hpl (hΓ q _ hr)
      · refine ⟨fun _ => none, fun q r h => ?_⟩
        rcases rayRef_flatProbe hρ hp hM h with ⟨h1', -⟩ | ⟨h8, -⟩ | ⟨h4, -⟩ |
            ⟨-, ⟨u, -, hu⟩ | ⟨s, -, hs⟩ | ⟨-, hr⟩⟩
        · omega
        · omega
        · omega
        · exact absurd (RawConstellation.isSome_of_rayRef hu) hMj
        · exact absurd (RawConstellation.isSome_of_rayRef hs) hMj
        · exact absurd (RawConstellation.isSome_of_rayRef hr) hMj
    · refine ⟨fun _ => none, fun q r h => ?_⟩
      rcases rayRef_flatProbe hρ hp hM h with ⟨h1', -⟩ | ⟨h8, -⟩ | ⟨h4, -⟩ | ⟨h2', -⟩
      all_goals omega
  intro n s hs
  obtain ⟨Γ, hΓ⟩ := key n
  exact ⟨Γ, fun j => hΓ j.val _ (by rw [rayRef_eq_rayAt hs, starRayAt_val])⟩

end Typing

/-! ## The diagram of three links in a row -/

namespace LinkDiagram

variable {X : RawConstellation signature} {R : LinkRelation}

/-- **The graph of three edges in a row** (support; ledger S0.psh): `0 – 1 – 2 – 3`, the edge `e`
from `e` to `e + 1`. -/
def chainGraph3 : FiniteMultigraph :=
  ⟨4, 3, fun e => ⟨e.val, by have := e.isLt; omega⟩, fun e => ⟨e.val + 1, by have := e.isLt; omega⟩⟩

/-- **It is connected** (support; ledger S0.psh). -/
theorem chainGraph3_connected : chainGraph3.Connected := by
  have to0 : ∀ w : Fin 4, FiniteMultigraph.Walk chainGraph3 w ⟨0, by decide⟩ := by
    intro w
    match w with
    | ⟨0, _⟩ => exact .refl _
    | ⟨1, _⟩ => exact .step ⟨0, by decide⟩ (.inr ⟨rfl, rfl⟩) (.refl _)
    | ⟨2, _⟩ =>
        exact .step ⟨1, by decide⟩ (.inr ⟨rfl, rfl⟩) (.step ⟨0, by decide⟩ (.inr ⟨rfl, rfl⟩)
          (.refl _))
    | ⟨3, _⟩ =>
        exact .step ⟨2, by decide⟩ (.inr ⟨rfl, rfl⟩) (.step ⟨1, by decide⟩ (.inr ⟨rfl, rfl⟩)
          (.step ⟨0, by decide⟩ (.inr ⟨rfl, rfl⟩) (.refl _)))
  exact ⟨by decide, fun u v => (to0 u).trans (to0 v).symm⟩

/-- **The diagram of three links in a row** (support; ledger S0.psh): the stars `k₁` to `k₄` at the
vertices `0` to `3`; `r₁` linked to `r₂`, `s₂` to `r₃` and `s₃` to `r₄`, with `r₂`, `s₂` two rays of
the second star and `r₃`, `s₃` two of the third. -/
def ofChain3 {k₁ k₂ k₃ k₄ : Nat} (r₁ : IndexedRay X k₁) (r₂ s₂ : IndexedRay X k₂)
    (r₃ s₃ : IndexedRay X k₃) (r₄ : IndexedRay X k₄) (h₁ : R r₁.value r₂.value)
    (h₂ : R s₂.value r₃.value) (h₃ : R s₃.value r₄.value) (hne₂ : r₂.index.val ≠ s₂.index.val)
    (hne₃ : r₃.index.val ≠ s₃.index.val) : LinkDiagram X R where
  graph := chainGraph3
  map :=
    { vertex := fun v => if v.val = 0 then k₁ else if v.val = 1 then k₂ else if v.val = 2 then k₃
        else k₄
      vertexDefined := fun v => by
        by_cases h0 : v.val = 0
        · rw [ite_eq_left h0]
          exact occurs_of_indexedRay r₁
        · rw [ite_eq_right h0]
          by_cases h1 : v.val = 1
          · rw [ite_eq_left h1]
            exact occurs_of_indexedRay r₂
          · rw [ite_eq_right h1]
            by_cases h2 : v.val = 2
            · rw [ite_eq_left h2]
              exact occurs_of_indexedRay r₃
            · rw [ite_eq_right h2]
              exact occurs_of_indexedRay r₄
      edge := fun e => if e.val = 0 then ⟨k₁, k₂, r₁, r₂, h₁⟩ else if e.val = 1 then
        ⟨k₂, k₃, s₂, r₃, h₂⟩ else ⟨k₃, k₄, s₃, r₄, h₃⟩
      preservesSource := fun e => by
        rcases fin_three_cases e with rfl | rfl | rfl <;> rfl
      preservesTarget := fun e => by
        rcases fin_three_cases e with rfl | rfl | rfl <;> rfl }
  connected := chainGraph3_connected
  rayInjective := fun e f b c h => by
    have hv := congrArg (fun r => r.vertex.val) h
    have hp := congrArg RayPort.position h
    rcases fin_three_cases e with rfl | rfl | rfl <;>
      rcases fin_three_cases f with rfl | rfl | rfl <;> cases b <;> cases c <;>
      simp [LinkHom.endPort, chainGraph3] at hv hp <;>
      first
        | exact ⟨rfl, rfl⟩
        | exact absurd hv (by decide)
        | exact absurd hp hne₂
        | exact absurd hp.symm hne₂
        | exact absurd hp hne₃
        | exact absurd hp.symm hne₃

end LinkDiagram

/-! ## A saturated diagram of the flat probe with a star of `M` is a complete path -/

section Structure

variable {κ : Nat → Option (CaseSort genSignature.Base)} {g a b : Nat}
  {p M : RawConstellation signature} {ρ₀ ρ₁ : SiteRelocation} {γ : Term signature}
  {L : Location genSignature}

/-- **An edge end of a diagram of the flat probe** (support; ledger S0.psh): the point's one ray, an
input or an output of a star of `p`, either port of the wire, or an input of a star of `M`. -/
theorem LinkDiagram.flatProbe_end (hρ : CompositeRelocations ρ₀ ρ₁) (hp : PerStarArrow κ g a p)
    (hM : PerStarArrow κ a b M)
    (δ : PairDiagram L (compositeUnion a ρ₀ ρ₁ p M) (point (rootSite 0) γ))
    (e : Fin δ.graph.edgeCount) (c : Bool) :
    (δ.map.vertex (δ.map.endPort e c).vertex = 1 ∧ (δ.map.endPort e c).position = 0) ∨
      (δ.map.vertex (δ.map.endPort e c).vertex % 8 = 0 ∧
        ∃ π, p.rayRef (δ.map.vertex (δ.map.endPort e c).vertex / 8) (δ.map.endPort e c).position =
          some (LocalisedStellar.siteRay true (rootSite 0) π)) ∨
      (δ.map.vertex (δ.map.endPort e c).vertex % 8 = 0 ∧
        ∃ t, p.rayRef (δ.map.vertex (δ.map.endPort e c).vertex / 8) (δ.map.endPort e c).position =
          some (LocalisedStellar.siteRay false (rootSite 1) t)) ∨
      (δ.map.vertex (δ.map.endPort e c).vertex = 4 ∧ (δ.map.endPort e c).position = 0) ∨
      (δ.map.vertex (δ.map.endPort e c).vertex = 4 ∧ (δ.map.endPort e c).position = 1) ∨
      (δ.map.vertex (δ.map.endPort e c).vertex % 4 = 2 ∧
        ∃ u, M.rayRef (δ.map.vertex (δ.map.endPort e c).vertex / 4) (δ.map.endPort e c).position =
          some (LocalisedStellar.siteRay true (rootSite 0) u)) := by
  rcases partnerC_flatProbe hρ hp hM (δ.partnerC_endPort e c) with ⟨hn, hq, -⟩ |
      ⟨hn, hπ, -⟩ | ⟨hn, ht, -⟩ | ⟨hn, hq, -⟩ | ⟨hn, hq, -⟩ | ⟨hn, hu, -⟩
  · exact .inl ⟨hn, hq⟩
  · exact .inr (.inl ⟨hn, hπ⟩)
  · exact .inr (.inr (.inl ⟨hn, ht⟩))
  · exact .inr (.inr (.inr (.inl ⟨hn, hq⟩)))
  · exact .inr (.inr (.inr (.inr (.inl ⟨hn, hq⟩))))
  · exact .inr (.inr (.inr (.inr (.inr ⟨hn, hu⟩))))

/-- **A saturated diagram of the flat probe through a star of `M` is the complete path point – `p`'s
star – wire – `M`'s star** (support; ledger S0.psh; HD4c, l. 21: "For nonempty p,M the per-star
shape and static linkability force one vertex per slot"): for `p` with a star, `M`'s star `j` at a
vertex `v₄`, and `(0, [])` case-typed at `L`: its input port has the wire's port `1` as its only
partner, which saturation links; that vertex's port `0` faces the outputs of `p`, one of which
saturation links; that star's input faces the point, linked too. Each vertex's linkable ports are
then used by these three edges alone (ray injectivity, `ArrowShape.uniq`), so by connectivity the
diagram has these four vertices and three edges. No correctness is used. -/
theorem LinkDiagram.flatPath_of_saturated (hρ : CompositeRelocations ρ₀ ρ₁)
    (hp : PerStarArrow κ g a p) (hpne : ∃ k, (p k).isSome = true) (hM : PerStarArrow κ a b M)
    (hL : L.IsCaseTyped (rootSite 0)) (hγ : PlainTerm γ)
    {δ : PairDiagram L (compositeUnion a ρ₀ ρ₁ p M) (point (rootSite 0) γ)} (hsat : δ.Saturated)
    {v₄ : Fin δ.graph.vertexCount} {j : Nat} (hv₄ : δ.map.vertex v₄ = 4 * j + 2) :
    ∃ (w₁ w₂ w₃ : Fin δ.graph.vertexCount) (e₁ e₂ e₃ : Fin δ.graph.edgeCount) (b₁ b₂ b₃ : Bool)
      (k qi qo qm : Nat) (π t u : Term signature),
      δ.map.vertex w₁ = 1 ∧ δ.map.vertex w₂ = 8 * k ∧ δ.map.vertex w₃ = 4 ∧
      p.rayRef k qi = some (LocalisedStellar.siteRay true (rootSite 0) π) ∧
      p.rayRef k qo = some (LocalisedStellar.siteRay false (rootSite 1) t) ∧
      M.rayRef j qm = some (LocalisedStellar.siteRay true (rootSite 0) u) ∧
      δ.map.endPort e₁ b₁ = ⟨w₁, 0⟩ ∧ δ.map.endPort e₁ (!b₁) = ⟨w₂, qi⟩ ∧
      δ.map.endPort e₂ b₂ = ⟨w₂, qo⟩ ∧ δ.map.endPort e₂ (!b₂) = ⟨w₃, 0⟩ ∧
      δ.map.endPort e₃ b₃ = ⟨w₃, 1⟩ ∧ δ.map.endPort e₃ (!b₃) = ⟨v₄, qm⟩ ∧
      (∀ v, v = w₁ ∨ v = w₂ ∨ v = w₃ ∨ v = v₄) ∧ ∀ f, f = e₁ ∨ f = e₂ ∨ f = e₃ := by
  have hρ₀₀ := hρ.1
  have hρ₀₁ := hρ.2.1
  have hρ₁₀ := hρ.2.2.1
  -- `M`'s star `j`, and its input, whose only partner is the wire's port `1`
  have hMj : (M j).isSome = true :=
    occurs_flatProbe_second (ρ₀ := ρ₀) (ρ₁ := ρ₁) (p := p) (γ := γ) (by
      rw [← hv₄]; exact δ.map.vertexDefined v₄)
  obtain ⟨qm, u, hqm⟩ := hM.shape.input j hMj
  have hu : PlainTerm u := by
    rcases hM.rays hqm with ⟨π, he, hπ⟩ | ⟨s, he, -⟩ | hpl
    · rw [(LocalisedStellar.siteRay_inj he).2.2]; exact hπ
    · exact absurd (LocalisedStellar.siteRay_inj he).1 (by decide)
    · exact absurd hpl LocalisedStellar.siteRay_not_plain
  have hXm : (pairUnion (compositeUnion a ρ₀ ρ₁ p M) (point (rootSite 0) γ)).rayRef
      (δ.map.vertex v₄) qm = some (LocalisedStellar.siteRay true (rootSite 3) u) := by
    rw [hv₄, rayRef_flatProbe_second, hqm]
    show some (ρ₁.ray _) = _
    rw [LocalisedStellar.relocate_siteRay, hρ₁₀]
  obtain ⟨e₃, c₃, he₃⟩ := hsat ⟨v₄, qm⟩ (linkable_of_hasPartner ⟨4, 1, _, _, hXm,
    rayRef_flatProbe_wire_one, true, rootSite 3, u, X, rfl, rfl, hu, .var 0,
    .inr (LocalisedStellar.unifiable_X u).symm⟩)
  have he₃' : δ.map.endPort e₃ c₃ = ⟨v₄, qm⟩ := he₃
  -- the other end of that edge is the wire's port `1`
  have hp₃ : PartnerC L (pairUnion (compositeUnion a ρ₀ ρ₁ p M) (point (rootSite 0) γ))
      (δ.map.vertex v₄) qm (δ.map.vertex (δ.map.endPort e₃ (!c₃)).vertex)
      (δ.map.endPort e₃ (!c₃)).position := by
    have h := δ.partnerC_endPort e₃ c₃
    rw [he₃'] at h
    exact h
  obtain ⟨w₃, hw₃e⟩ : ∃ w, (δ.map.endPort e₃ (!c₃)).vertex = w := ⟨_, rfl⟩
  rw [hw₃e] at hp₃
  obtain ⟨hw₃, hq₃⟩ : δ.map.vertex w₃ = 4 ∧ (δ.map.endPort e₃ (!c₃)).position = 1 := by
    rcases partnerC_flatProbe hρ hp hM hp₃ with ⟨hn, -⟩ | ⟨hn, -⟩ | ⟨hn, -⟩ | ⟨hn, -⟩ |
        ⟨hn, -⟩ | ⟨-, -, hm, hq⟩
    · rw [hv₄] at hn; omega
    · rw [hv₄] at hn; omega
    · rw [hv₄] at hn; omega
    · rw [hv₄] at hn; omega
    · rw [hv₄] at hn; omega
    · exact ⟨hm, hq⟩
  have hE₃ : δ.map.endPort e₃ (!c₃) = ⟨w₃, 1⟩ := rayPort_ext hw₃e hq₃
  -- the wire's port `0` faces the outputs of `p`, and is linked to one
  obtain ⟨k₀, hk₀⟩ := hpne
  obtain ⟨q₀, t₀, hq₀⟩ := hp.shape.output k₀ hk₀
  have ht₀ : PlainTerm t₀ := by
    rcases hp.rays hq₀ with ⟨π, he, -⟩ | ⟨s, he, hs⟩ | hpl
    · exact absurd (LocalisedStellar.siteRay_inj he).1 (by decide)
    · rw [(LocalisedStellar.siteRay_inj he).2.2]; exact hs
    · exact absurd hpl LocalisedStellar.siteRay_not_plain
  have hX₀ : (pairUnion (compositeUnion a ρ₀ ρ₁ p M) (point (rootSite 0) γ)).rayRef (8 * k₀) q₀ =
      some (LocalisedStellar.siteRay false (rootSite 2) t₀) := by
    rw [rayRef_flatProbe_first, hq₀]
    show some (ρ₀.ray _) = _
    rw [LocalisedStellar.relocate_siteRay, hρ₀₁]
  have hW₀ : (pairUnion (compositeUnion a ρ₀ ρ₁ p M) (point (rootSite 0) γ)).rayRef
      (δ.map.vertex w₃) 0 = some (LocalisedStellar.siteRay true (rootSite 2) X) := by
    rw [hw₃]
    exact rayRef_flatProbe_wire_zero
  obtain ⟨e₂, c₂, he₂⟩ := hsat ⟨w₃, 0⟩ (linkable_of_hasPartner ⟨8 * k₀, q₀, _, _, hW₀, hX₀, true,
    rootSite 2, X, t₀, rfl, rfl, .var 0, ht₀, .inr (LocalisedStellar.unifiable_X t₀)⟩)
  have he₂' : δ.map.endPort e₂ c₂ = ⟨w₃, 0⟩ := he₂
  -- the other end is an output of a star `k` of `p`
  have hp₂ : PartnerC L (pairUnion (compositeUnion a ρ₀ ρ₁ p M) (point (rootSite 0) γ))
      (δ.map.vertex w₃) 0 (δ.map.vertex (δ.map.endPort e₂ (!c₂)).vertex)
      (δ.map.endPort e₂ (!c₂)).position := by
    have h := δ.partnerC_endPort e₂ c₂
    rw [he₂'] at h
    exact h
  obtain ⟨w₂, hw₂e⟩ : ∃ w, (δ.map.endPort e₂ (!c₂)).vertex = w := ⟨_, rfl⟩
  obtain ⟨qo, hqoe⟩ : ∃ q, (δ.map.endPort e₂ (!c₂)).position = q := ⟨_, rfl⟩
  rw [hw₂e, hqoe] at hp₂
  obtain ⟨hw₂8, t, ht⟩ : δ.map.vertex w₂ % 8 = 0 ∧
      ∃ t, p.rayRef (δ.map.vertex w₂ / 8) qo =
        some (LocalisedStellar.siteRay false (rootSite 1) t) := by
    rcases partnerC_flatProbe hρ hp hM hp₂ with ⟨hn, -⟩ | ⟨hn, -⟩ | ⟨hn, -⟩ |
        ⟨-, -, hm, ht⟩ | ⟨-, hq, -⟩ | ⟨hn, -⟩
    · rw [hw₃] at hn; omega
    · rw [hw₃] at hn; omega
    · rw [hw₃] at hn; omega
    · exact ⟨hm, ht⟩
    · exact absurd hq (by decide)
    · rw [hw₃] at hn; omega
  obtain ⟨k, hk⟩ : ∃ k, δ.map.vertex w₂ = 8 * k := ⟨δ.map.vertex w₂ / 8, by omega⟩
  rw [hk, show 8 * k / 8 = k by omega] at ht
  have hE₂ : δ.map.endPort e₂ (!c₂) = ⟨w₂, qo⟩ := rayPort_ext hw₂e hqoe
  -- that star's input faces the point, and is linked to it
  obtain ⟨qi, π, hqi⟩ := hp.shape.input k (RawConstellation.isSome_of_rayRef ht)
  have hπ : PlainTerm π := by
    rcases hp.rays hqi with ⟨π', he, hπ'⟩ | ⟨s, he, -⟩ | hpl
    · rw [(LocalisedStellar.siteRay_inj he).2.2]; exact hπ'
    · exact absurd (LocalisedStellar.siteRay_inj he).1 (by decide)
    · exact absurd hpl LocalisedStellar.siteRay_not_plain
  have hXi : (pairUnion (compositeUnion a ρ₀ ρ₁ p M) (point (rootSite 0) γ)).rayRef
      (δ.map.vertex w₂) qi = some (LocalisedStellar.siteRay true (rootSite 0) π) := by
    rw [hk, rayRef_flatProbe_first, hqi]
    show some (ρ₀.ray _) = _
    rw [LocalisedStellar.relocate_siteRay, hρ₀₀]
  obtain ⟨e₁, c₁, he₁⟩ := hsat ⟨w₂, qi⟩ (linkable_of_hasPartner ⟨1, 0, _, _, hXi,
    rayRef_flatProbe_point, true, rootSite 0, π, γ, rfl, rfl, hπ, hγ, .inl hL⟩)
  have he₁' : δ.map.endPort e₁ c₁ = ⟨w₂, qi⟩ := he₁
  -- the other end is the point
  have hp₁ : PartnerC L (pairUnion (compositeUnion a ρ₀ ρ₁ p M) (point (rootSite 0) γ))
      (δ.map.vertex w₂) qi (δ.map.vertex (δ.map.endPort e₁ (!c₁)).vertex)
      (δ.map.endPort e₁ (!c₁)).position := by
    have h := δ.partnerC_endPort e₁ c₁
    rw [he₁'] at h
    exact h
  obtain ⟨w₁, hw₁e⟩ : ∃ w, (δ.map.endPort e₁ (!c₁)).vertex = w := ⟨_, rfl⟩
  rw [hw₁e] at hp₁
  obtain ⟨hw₁, hq₁⟩ : δ.map.vertex w₁ = 1 ∧ (δ.map.endPort e₁ (!c₁)).position = 0 := by
    rcases partnerC_flatProbe hρ hp hM hp₁ with ⟨hn, -⟩ | ⟨-, -, hm, hq⟩ | ⟨-, ⟨t', ht'⟩, -⟩ |
        ⟨hn, -⟩ | ⟨hn, -⟩ | ⟨hn, -⟩
    · rw [hk] at hn; omega
    · exact ⟨hm, hq⟩
    · rw [hk, show 8 * k / 8 = k by omega, hqi] at ht'
      exact absurd (LocalisedStellar.siteRay_inj (Option.some.inj ht')).1 (by decide)
    · rw [hk] at hn; omega
    · rw [hk] at hn; omega
    · rw [hk] at hn; omega
  have hE₁ : δ.map.endPort e₁ (!c₁) = ⟨w₁, 0⟩ := rayPort_ext hw₁e hq₁
  -- an edge with an end at one of the four vertices is one of the three edges
  have hat₁ : ∀ f c, (δ.map.endPort f c).vertex = w₁ → f = e₁ := by
    intro f c hv
    have hn : δ.map.vertex (δ.map.endPort f c).vertex = 1 := by rw [hv, hw₁]
    rcases δ.flatProbe_end hρ hp hM f c with ⟨-, hq⟩ | ⟨h8, -⟩ | ⟨h8, -⟩ | ⟨h4, -⟩ | ⟨h4, -⟩ |
        ⟨h2, -⟩
    · exact (δ.rayInjective f e₁ c (!c₁) ((rayPort_ext hv hq).trans hE₁.symm)).1
    all_goals omega
  have hat₂ : ∀ f c, (δ.map.endPort f c).vertex = w₂ → f = e₁ ∨ f = e₂ := by
    intro f c hv
    have hn : δ.map.vertex (δ.map.endPort f c).vertex = 8 * k := by rw [hv, hk]
    have hk8 : δ.map.vertex (δ.map.endPort f c).vertex / 8 = k := by omega
    rcases δ.flatProbe_end hρ hp hM f c with ⟨h1, -⟩ | ⟨-, π', hπ'⟩ | ⟨-, t', ht'⟩ |
        ⟨h4, -⟩ | ⟨h4, -⟩ | ⟨h2, -⟩
    · omega
    · rw [hk8] at hπ'
      exact .inl (δ.rayInjective f e₁ c c₁
        ((rayPort_ext hv (hp.shape.uniq hπ' hqi)).trans he₁'.symm)).1
    · rw [hk8] at ht'
      exact .inr (δ.rayInjective f e₂ c (!c₂)
        ((rayPort_ext hv (hp.shape.uniq ht' ht)).trans hE₂.symm)).1
    · omega
    · omega
    · omega
  have hat₃ : ∀ f c, (δ.map.endPort f c).vertex = w₃ → f = e₂ ∨ f = e₃ := by
    intro f c hv
    have hn : δ.map.vertex (δ.map.endPort f c).vertex = 4 := by rw [hv, hw₃]
    rcases δ.flatProbe_end hρ hp hM f c with ⟨h1, -⟩ | ⟨h8, -⟩ | ⟨h8, -⟩ | ⟨-, hq⟩ | ⟨-, hq⟩ |
        ⟨h2, -⟩
    · omega
    · omega
    · omega
    · exact .inl (δ.rayInjective f e₂ c c₂ ((rayPort_ext hv hq).trans he₂'.symm)).1
    · exact .inr (δ.rayInjective f e₃ c (!c₃) ((rayPort_ext hv hq).trans hE₃.symm)).1
    · omega
  have hat₄ : ∀ f c, (δ.map.endPort f c).vertex = v₄ → f = e₃ := by
    intro f c hv
    have hn : δ.map.vertex (δ.map.endPort f c).vertex = 4 * j + 2 := by rw [hv, hv₄]
    have hj4 : δ.map.vertex (δ.map.endPort f c).vertex / 4 = j := by omega
    rcases δ.flatProbe_end hρ hp hM f c with ⟨h1, -⟩ | ⟨h8, -⟩ | ⟨h8, -⟩ | ⟨h4, -⟩ | ⟨h4, -⟩ |
        ⟨-, u', hu'⟩
    · omega
    · omega
    · omega
    · omega
    · omega
    · rw [hj4] at hu'
      exact (δ.rayInjective f e₃ c c₃
        ((rayPort_ext hv (hM.shape.uniq hu' hqm)).trans he₃'.symm)).1
  -- the four vertices are closed along every edge, so they are all
  let P : Fin δ.graph.vertexCount → Prop := fun v => v = w₁ ∨ v = w₂ ∨ v = w₃ ∨ v = v₄
  have hedge : ∀ f c, P (δ.map.endPort f c).vertex → f = e₁ ∨ f = e₂ ∨ f = e₃ := by
    rintro f c (hv | hv | hv | hv)
    · exact .inl (hat₁ f c hv)
    · rcases hat₂ f c hv with h | h
      · exact .inl h
      · exact .inr (.inl h)
    · rcases hat₃ f c hv with h | h
      · exact .inr (.inl h)
      · exact .inr (.inr h)
    · exact .inr (.inr (hat₄ f c hv))
  have hends : ∀ f c, f = e₁ ∨ f = e₂ ∨ f = e₃ → P (δ.map.endPort f c).vertex := by
    rintro f c (rfl | rfl | rfl)
    · cases c <;> cases c₁
      · exact .inr (.inl (congrArg RayPort.vertex he₁'))
      · exact .inl (congrArg RayPort.vertex hE₁)
      · exact .inl (congrArg RayPort.vertex hE₁)
      · exact .inr (.inl (congrArg RayPort.vertex he₁'))
    · cases c <;> cases c₂
      · exact .inr (.inr (.inl (congrArg RayPort.vertex he₂')))
      · exact .inr (.inl (congrArg RayPort.vertex hE₂))
      · exact .inr (.inl (congrArg RayPort.vertex hE₂))
      · exact .inr (.inr (.inl (congrArg RayPort.vertex he₂')))
    · cases c <;> cases c₃
      · exact .inr (.inr (.inr (congrArg RayPort.vertex he₃')))
      · exact .inr (.inr (.inl (congrArg RayPort.vertex hE₃)))
      · exact .inr (.inr (.inl (congrArg RayPort.vertex hE₃)))
      · exact .inr (.inr (.inr (congrArg RayPort.vertex he₃')))
  have hall : ∀ v, P v := δ.connected.forall_of_closed P v₄ (.inr (.inr (.inr rfl))) fun f =>
    ⟨fun hs => hends f true (hedge f false hs), fun ht => hends f false (hedge f true ht)⟩
  exact ⟨w₁, w₂, w₃, e₁, e₂, e₃, !c₁, !c₂, !c₃, k, qi, qo, qm, π, t, u, hw₁, hk, hw₃, hqi, ht,
    hqm, hE₁, by rw [Bool.not_not]; exact he₁', hE₂, by rw [Bool.not_not]; exact he₂', hE₃,
    by rw [Bool.not_not]; exact he₃', hall, fun f => hedge f false (hall _)⟩

end Structure

/-! ## What a correct complete path admits -/

section Admission

variable {κ : Nat → Option (CaseSort genSignature.Base)} {g a b : Nat}
  {G A B : CaseSort genSignature.Base} {p M : RawConstellation signature}
  {ρ₀ ρ₁ : SiteRelocation} {γ y : Term signature} {L : Location genSignature}

/-- **A correct complete path admits: its star of `p` admits `γ`, and its star of `M` admits
`p(γ)`** (support; ledger S0.sequent; HD4c, l. 21: "F1 gives exactly one class per compatible pair
(p-star,M-star) at γ"): for a case-defined `p : Γ → A`, a per-star arrow `M : A → B`, `(γ, y)` in
`R_p`, and a correct diagram whose three edges join the point to `p`'s star `k` at its input, that
star's output to the wire's port `0`, and the wire's port `1` to `M`'s star `j` at its input. A
solution of the diagram sends `p`'s guard to `γ` along the first edge, so the guard and `γ` unify,
and, both being typed at `Γ`, `γ` is a sorted instance of the guard
(`unifiable_iff_exists_instanceSet`):
star `k` admits `γ`. `p` is determinate, so the solution agrees with that sorted instance on the
output's variables, and the output's value is the one `y` that `p` relates `γ` to. Along the wire
`M`'s guard meets `y`, so star `j` admits `y` likewise. -/
theorem LinkDiagram.flatPath_admits (hg : κ g = some G) (ha : κ a = some A)
    (hρ : CompositeRelocations ρ₀ ρ₁) (hp : CaseArrow κ g a p) (hM : PerStarArrow κ a b M)
    (hpy : ArrowRel genSignature (arrowLocation κ g a) (rootSite 0) (rootSite 1) p γ y)
    {δ : PairDiagram L (compositeUnion a ρ₀ ρ₁ p M) (point (rootSite 0) γ)} (hδ : δ.Correct)
    {w₁ w₂ w₃ v₄ : Fin δ.graph.vertexCount} {e₁ e₂ e₃ : Fin δ.graph.edgeCount} {b₁ b₂ b₃ : Bool}
    {k qi qo qm j : Nat} {π t u : Term signature}
    (hw₁ : δ.map.vertex w₁ = 1) (hw₂ : δ.map.vertex w₂ = 8 * k) (hw₃ : δ.map.vertex w₃ = 4)
    (hv₄ : δ.map.vertex v₄ = 4 * j + 2)
    (hqi : p.rayRef k qi = some (LocalisedStellar.siteRay true (rootSite 0) π))
    (hqo : p.rayRef k qo = some (LocalisedStellar.siteRay false (rootSite 1) t))
    (hqm : M.rayRef j qm = some (LocalisedStellar.siteRay true (rootSite 0) u))
    (hE₁ : δ.map.endPort e₁ b₁ = ⟨w₁, 0⟩) (hE₁' : δ.map.endPort e₁ (!b₁) = ⟨w₂, qi⟩)
    (hE₂ : δ.map.endPort e₂ b₂ = ⟨w₂, qo⟩) (hE₂' : δ.map.endPort e₂ (!b₂) = ⟨w₃, 0⟩)
    (hE₃ : δ.map.endPort e₃ b₃ = ⟨w₃, 1⟩) (hE₃' : δ.map.endPort e₃ (!b₃) = ⟨v₄, qm⟩) :
    AdmitsInput genSignature (arrowLocation κ g a) (rootSite 0) p γ k ∧
      AdmitsInput genSignature (arrowLocation κ a b) (rootSite 0) M y j := by
  have hpP := perStarArrow_of_rcShaped hg hp.1.toRcShaped
  obtain ⟨hγv, hyv⟩ := isValue_of_arrowRel (arrowLocation_sortAt_input.trans hg)
    (arrowLocation_sortAt_output.trans ha) hpy
  have hγg : Term.Ground γ := ground_of_isValue hγv
  have hyg : Term.Ground y := ground_of_isValue hyv
  have plain_of : ∀ {f : RawConstellation signature} {a' b' : Nat} (_ : PerStarArrow κ a' b' f)
      {k' q : Nat} {c : Bool} {ℓ : StableSite} {w : Term signature},
      f.rayRef k' q = some (LocalisedStellar.siteRay c ℓ w) → PlainTerm w := by
    intro f a' b' hf k' q c ℓ w h
    rcases hf.rays h with ⟨π', he, hπ'⟩ | ⟨s, he, hs⟩ | hpl
    · rw [(LocalisedStellar.siteRay_inj he).2.2]; exact hπ'
    · rw [(LocalisedStellar.siteRay_inj he).2.2]; exact hs
    · exact absurd hpl LocalisedStellar.siteRay_not_plain
  -- the rays at the six ports
  have hX₁ : (pairUnion (compositeUnion a ρ₀ ρ₁ p M) (point (rootSite 0) γ)).rayRef
      (δ.map.vertex w₁) 0 = some (LocalisedStellar.siteRay false (rootSite 0) γ) := by
    rw [hw₁]; exact rayRef_flatProbe_point
  have hX₂ : (pairUnion (compositeUnion a ρ₀ ρ₁ p M) (point (rootSite 0) γ)).rayRef
      (δ.map.vertex w₂) qi = some (LocalisedStellar.siteRay true (rootSite 0) π) := by
    rw [hw₂, rayRef_flatProbe_first, hqi]
    show some (ρ₀.ray _) = _
    rw [LocalisedStellar.relocate_siteRay, hρ.1]
  have hX₂' : (pairUnion (compositeUnion a ρ₀ ρ₁ p M) (point (rootSite 0) γ)).rayRef
      (δ.map.vertex w₂) qo = some (LocalisedStellar.siteRay false (rootSite 2) t) := by
    rw [hw₂, rayRef_flatProbe_first, hqo]
    show some (ρ₀.ray _) = _
    rw [LocalisedStellar.relocate_siteRay, hρ.2.1]
  have hX₃ : (pairUnion (compositeUnion a ρ₀ ρ₁ p M) (point (rootSite 0) γ)).rayRef
      (δ.map.vertex w₃) 0 = some (LocalisedStellar.siteRay true (rootSite 2) X) := by
    rw [hw₃]; exact rayRef_flatProbe_wire_zero
  have hX₃' : (pairUnion (compositeUnion a ρ₀ ρ₁ p M) (point (rootSite 0) γ)).rayRef
      (δ.map.vertex w₃) 1 = some (LocalisedStellar.siteRay false (rootSite 3) X) := by
    rw [hw₃]; exact rayRef_flatProbe_wire_one
  have hX₄ : (pairUnion (compositeUnion a ρ₀ ρ₁ p M) (point (rootSite 0) γ)).rayRef
      (δ.map.vertex v₄) qm = some (LocalisedStellar.siteRay true (rootSite 3) u) := by
    rw [hv₄, rayRef_flatProbe_second, hqm]
    show some (ρ₁.ray _) = _
    rw [LocalisedStellar.relocate_siteRay, hρ.2.2.1]
  -- the three edge equations under a solution
  obtain ⟨ξ, hξ⟩ := δ.solves_of_correct hδ
  have eq₁ : Term.subst (ξ w₁) γ = Term.subst (ξ w₂) π := by
    have h := LinkDiagram.subst_eq_of_endPort hξ hE₁ hX₁ (hγv.plainTerm)
      (by rw [hE₁']; exact hX₂) (plain_of hpP hqi)
    rw [hE₁'] at h
    exact h
  have eq₂ : Term.subst (ξ w₂) t = Term.subst (ξ w₃) X := by
    have h := LinkDiagram.subst_eq_of_endPort hξ hE₂ hX₂' (plain_of hpP hqo)
      (by rw [hE₂']; exact hX₃) (.var 0)
    rw [hE₂'] at h
    exact h
  have eq₃ : Term.subst (ξ w₃) X = Term.subst (ξ v₄) u := by
    have h := LinkDiagram.subst_eq_of_endPort hξ hE₃ hX₃' (.var 0) (by rw [hE₃']; exact hX₄)
      (plain_of hM hqm)
    rw [hE₃'] at h
    exact h
  rw [LocalisedStellar.subst_eq_self_of_ground hγg] at eq₁
  -- star `k` of `p` admits `γ`, at a sorted instance `σ`
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp (RawConstellation.isSome_of_rayRef hqi)
  obtain ⟨Γ, hΓ⟩ := hp.1.toRcShaped.typed k s hs
  obtain ⟨qi', hqi', -⟩ := exists_of_starRayAt ((rayRef_eq_rayAt hs qi).symm.trans hqi)
  obtain ⟨qo', hqo', -⟩ := exists_of_starRayAt ((rayRef_eq_rayAt hs qo).symm.trans hqo)
  have hπT : InT genSignature Γ G π :=
    inT_of_rayTyped (arrowLocation_sortAt_input.trans hg) (hqi' ▸ hΓ qi')
  have htT : InT genSignature Γ A t :=
    inT_of_rayTyped (arrowLocation_sortAt_output.trans ha) (hqo' ▸ hΓ qo')
  obtain ⟨v, ⟨σ, hσ, hσπ⟩, ⟨θ, -, hθγ⟩⟩ := (unifiable_iff_exists_instanceSet hπT
    (isValue_iff_inT_none.mp hγv)).mp ⟨ξ w₂, ξ w₁, eq₁.symm.trans
      (LocalisedStellar.subst_eq_self_of_ground hγg _).symm⟩
  rw [LocalisedStellar.subst_eq_self_of_ground hγg] at hθγ
  subst hθγ
  refine ⟨⟨s, Γ, qi', π, hs, hΓ, hqi', σ, hσ, hσπ⟩, ?_⟩
  -- `p` is determinate: the solution agrees with `σ` on the output's variables
  have hout : Term.subst (ξ w₂) t = Term.subst σ t := by
    refine Term.subst_congr_hasVar _ _ fun x hx => ?_
    obtain ⟨τ, hτ, -⟩ := InTWith.exists_of_hasVar htT hx
    obtain ⟨p', ℓ, t', hℓ, hp', hx'⟩ := hp.1.determinate k s hs Γ hΓ x τ qo' hτ
      (by rw [hqo']; exact hasVar_siteRay hx)
    obtain rfl := inputSite_arrow_iff.mp hℓ
    rw [payload_eq_of_star hpP.shape hs hp' hqi] at hx'
    exact eq_of_subst_eq_of_hasVar (eq₁.symm.trans hσπ.symm) hx'
  have hy : Term.subst σ t = y := (caseArrow_functional hg ha hp).2.2 γ _ _
    ⟨k, s, Γ, hs, hΓ, qi', qo', π, t, hqi', hqo', σ, hσ, hσπ, rfl⟩ hpy
  -- along the wire, `M`'s guard meets `y`
  have huy : Term.subst (ξ v₄) u = y := by
    rw [← eq₃, ← eq₂, hout, hy]
  obtain ⟨sM, hsM⟩ := Option.isSome_iff_exists.mp (RawConstellation.isSome_of_rayRef hqm)
  obtain ⟨ΓM, hΓM⟩ := hM.typed j sM hsM
  obtain ⟨qm', hqm', -⟩ := exists_of_starRayAt ((rayRef_eq_rayAt hsM qm).symm.trans hqm)
  have huT : InT genSignature ΓM A u :=
    inT_of_rayTyped (arrowLocation_sortAt_input.trans ha) (hqm' ▸ hΓM qm')
  obtain ⟨v', ⟨σM, hσM, hσMu⟩, ⟨θ', -, hθ'y⟩⟩ := (unifiable_iff_exists_instanceSet huT
    (isValue_iff_inT_none.mp hyv)).mp ⟨ξ v₄, ξ v₄, huy.trans
      (LocalisedStellar.subst_eq_self_of_ground hyg _).symm⟩
  rw [LocalisedStellar.subst_eq_self_of_ground hyg] at hθ'y
  subst hθ'y
  exact ⟨sM, ΓM, qm', u, hsM, hΓM, hqm', σM, hσM, hσMu⟩

/-- **A star of `M` that admits `p(γ)` lies on a correct saturated complete path** (support; ledger
S0.psh; HD4c, l. 21: "Conversely every matching M star yields the closed solution by combining
assignments with the wire variable"): for a case-defined `p : Γ → A`, a per-star arrow `M : A → B`,
`(γ, y)` in `R_p` and star `j` of `M` admitting `y`, the path point – star `k` of `p` realising
`(γ, y)` – wire – star `j` of `M`, under `D_c` at the composite's interface. It is correct: `p`'s
sorted substitution on its star, the wire's variable sent to `y`, and `M`'s sorted substitution on
its star solve its three edges; and saturated: the only partners of its rays are its other ends
(`partnerC_flatProbe`, `ArrowShape.uniq`). -/
theorem exists_flatPath (hg : κ g = some G) (ha : κ a = some A) (hb : κ b = some B)
    (hρ : CompositeRelocations ρ₀ ρ₁) (hp : CaseArrow κ g a p) (hM : PerStarArrow κ a b M)
    (hpy : ArrowRel genSignature (arrowLocation κ g a) (rootSite 0) (rootSite 1) p γ y) {j : Nat}
    (hj : AdmitsInput genSignature (arrowLocation κ a b) (rootSite 0) M y j) :
    ∃ δ : PairDiagram (arrowLocation κ g b) (compositeUnion a ρ₀ ρ₁ p M) (point (rootSite 0) γ),
      δ.CorrectSaturated ∧ ∃ k, δ.FlatAnchoredAt k j := by
  have hpP := perStarArrow_of_rcShaped hg hp.1.toRcShaped
  obtain ⟨hγv, -⟩ := isValue_of_arrowRel (arrowLocation_sortAt_input.trans hg)
    (arrowLocation_sortAt_output.trans ha) hpy
  have hγg : Term.Ground γ := ground_of_isValue hγv
  obtain ⟨k₀, s, Γ, hs, hΓ, pi, qo, π, t, hpi, hqo, σ, -, hσπ, hσt⟩ := hpy
  obtain ⟨sM, ΓM, qm, u, hsM, hΓM, hqm, θ, -, hθu⟩ := hj
  have hpi' : p.rayRef k₀ pi.val = some (LocalisedStellar.siteRay true (rootSite 0) π) := by
    rw [rayRef_eq_rayAt hs, starRayAt_val, hpi]
  have hqo' : p.rayRef k₀ qo.val = some (LocalisedStellar.siteRay false (rootSite 1) t) := by
    rw [rayRef_eq_rayAt hs, starRayAt_val, hqo]
  have hqm' : M.rayRef j qm.val = some (LocalisedStellar.siteRay true (rootSite 0) u) := by
    rw [rayRef_eq_rayAt hsM, starRayAt_val, hqm]
  have plain_of : ∀ {f : RawConstellation signature} {a' b' : Nat} (_ : PerStarArrow κ a' b' f)
      {k' q : Nat} {c : Bool} {ℓ : StableSite} {w : Term signature},
      f.rayRef k' q = some (LocalisedStellar.siteRay c ℓ w) → PlainTerm w := by
    intro f a' b' hf k' q c ℓ w h
    rcases hf.rays h with ⟨π', he, hπ'⟩ | ⟨s', he, hs'⟩ | hpl
    · rw [(LocalisedStellar.siteRay_inj he).2.2]; exact hπ'
    · rw [(LocalisedStellar.siteRay_inj he).2.2]; exact hs'
    · exact absurd hpl LocalisedStellar.siteRay_not_plain
  -- the six rays of the path
  obtain ⟨r₁, hr₁i, hr₁v⟩ := RawConstellation.exists_ray_of_rayRef
    (rayRef_flatProbe_point (a := a) (ρ₀ := ρ₀) (ρ₁ := ρ₁) (p := p) (M := M) (γ := γ))
  have hX₂ : (pairUnion (compositeUnion a ρ₀ ρ₁ p M) (point (rootSite 0) γ)).rayRef (8 * k₀)
      pi.val = some (LocalisedStellar.siteRay true (rootSite 0) π) := by
    rw [rayRef_flatProbe_first, hpi']
    show some (ρ₀.ray _) = _
    rw [LocalisedStellar.relocate_siteRay, hρ.1]
  have hX₂' : (pairUnion (compositeUnion a ρ₀ ρ₁ p M) (point (rootSite 0) γ)).rayRef (8 * k₀)
      qo.val = some (LocalisedStellar.siteRay false (rootSite 2) t) := by
    rw [rayRef_flatProbe_first, hqo']
    show some (ρ₀.ray _) = _
    rw [LocalisedStellar.relocate_siteRay, hρ.2.1]
  have hX₄ : (pairUnion (compositeUnion a ρ₀ ρ₁ p M) (point (rootSite 0) γ)).rayRef (4 * j + 2)
      qm.val = some (LocalisedStellar.siteRay true (rootSite 3) u) := by
    rw [rayRef_flatProbe_second, hqm']
    show some (ρ₁.ray _) = _
    rw [LocalisedStellar.relocate_siteRay, hρ.2.2.1]
  obtain ⟨r₂, hr₂i, hr₂v⟩ := RawConstellation.exists_ray_of_rayRef hX₂
  obtain ⟨s₂, hs₂i, hs₂v⟩ := RawConstellation.exists_ray_of_rayRef hX₂'
  obtain ⟨r₃, hr₃i, hr₃v⟩ := RawConstellation.exists_ray_of_rayRef
    (rayRef_flatProbe_wire_zero (a := a) (ρ₀ := ρ₀) (ρ₁ := ρ₁) (p := p) (M := M) (γ := γ))
  obtain ⟨s₃, hs₃i, hs₃v⟩ := RawConstellation.exists_ray_of_rayRef
    (rayRef_flatProbe_wire_one (a := a) (ρ₀ := ρ₀) (ρ₁ := ρ₁) (p := p) (M := M) (γ := γ))
  obtain ⟨r₄, hr₄i, hr₄v⟩ := RawConstellation.exists_ray_of_rayRef hX₄
  -- its three links under `D_c` at the composite's interface
  have hL := (arrowLocation_isCaseTyped hg hb).1
  have h₁ : DualC (arrowLocation κ g b) r₁.value r₂.value := by
    rw [hr₁v, hr₂v]
    exact ⟨false, rootSite 0, γ, π, rfl, rfl, hγv.plainTerm, plain_of hpP hpi', .inl hL⟩
  have h₂ : DualC (arrowLocation κ g b) s₂.value r₃.value := by
    rw [hs₂v, hr₃v]
    exact ⟨false, rootSite 2, t, X, rfl, rfl, plain_of hpP hqo', .var 0,
      .inr (LocalisedStellar.unifiable_X t).symm⟩
  have h₃ : DualC (arrowLocation κ g b) s₃.value r₄.value := by
    rw [hs₃v, hr₄v]
    exact ⟨false, rootSite 3, X, u, rfl, rfl, .var 0, plain_of hM hqm',
      .inr (LocalisedStellar.unifiable_X u)⟩
  have hne₂ : r₂.index.val ≠ s₂.index.val := by
    rw [hr₂i, hs₂i]
    intro e
    rw [e, hqo'] at hpi'
    exact absurd (LocalisedStellar.siteRay_inj (Option.some.inj hpi')).1 (by decide)
  have hne₃ : r₃.index.val ≠ s₃.index.val := by
    rw [hr₃i, hs₃i]
    decide
  let δ := LinkDiagram.ofChain3 r₁ r₂ s₂ r₃ s₃ r₄ h₁ h₂ h₃ hne₂ hne₃
  refine ⟨δ, ⟨?_, ?_⟩, k₀, ⟨⟨0, by show _ < 4; decide⟩, rfl⟩, ⟨⟨1, by show _ < 4; decide⟩, rfl⟩,
    ⟨⟨2, by show _ < 4; decide⟩, rfl⟩, ⟨⟨3, by show _ < 4; decide⟩, rfl⟩⟩
  · -- correct: `σ` at the point and at `p`'s star, `y` for the wire's variable, `θ` at `M`'s star
    refine δ.correct_of_solves (ξ := fun v => if v.val = 2 then (fun _ => y) else
      if v.val = 3 then θ else σ) fun e => ?_
    rcases LinkDiagram.fin_three_cases e with rfl | rfl | rfl
    · refine (δ.edgeHolds_iff_payloads (e := ⟨0, by show _ < 3; decide⟩) hr₁v hr₂v hγv.plainTerm
        (plain_of hpP hpi')).mpr ?_
      show Term.subst σ γ = Term.subst σ π
      rw [LocalisedStellar.subst_eq_self_of_ground hγg, hσπ]
    · refine (δ.edgeHolds_iff_payloads (e := ⟨1, by show _ < 3; decide⟩) hs₂v hr₃v
        (plain_of hpP hqo') (.var 0)).mpr ?_
      show Term.subst σ t = Term.subst (fun _ => y) X
      rw [hσt]
      rfl
    · refine (δ.edgeHolds_iff_payloads (e := ⟨2, by show _ < 3; decide⟩) hs₃v hr₄v (.var 0)
        (plain_of hM hqm')).mpr ?_
      show Term.subst (fun _ => y) X = Term.subst θ u
      rw [hθu]
      rfl
  · -- saturated: each linkable port is one of the path's six
    rintro ⟨v, q⟩ hl
    obtain ⟨m, q', hP⟩ := hasPartner_of_linkable hl
    obtain ⟨_ | _ | _ | _ | n, hv⟩ := v
    · change PartnerC _ _ 1 q m q' at hP
      rcases partnerC_flatProbe hρ hpP hM hP with ⟨-, hq, -⟩ | ⟨h8, -⟩ | ⟨h8, -⟩ | ⟨h4, -⟩ |
          ⟨h4, -⟩ | ⟨h2, -⟩
      · exact ⟨⟨0, by show _ < 3; decide⟩, false, rayPort_ext rfl (hr₁i.trans hq.symm)⟩
      all_goals omega
    · change PartnerC _ _ (8 * k₀) q m q' at hP
      rcases partnerC_flatProbe hρ hpP hM hP with ⟨h1, -⟩ | ⟨-, ⟨π', hπ'⟩, -⟩ |
          ⟨-, ⟨t', ht'⟩, -⟩ | ⟨h4, -⟩ | ⟨h4, -⟩ | ⟨h2, -⟩
      · omega
      · rw [show 8 * k₀ / 8 = k₀ by omega] at hπ'
        exact ⟨⟨0, by show _ < 3; decide⟩, true,
          rayPort_ext rfl (hr₂i.trans (hpP.shape.uniq hpi' hπ'))⟩
      · rw [show 8 * k₀ / 8 = k₀ by omega] at ht'
        exact ⟨⟨1, by show _ < 3; decide⟩, false,
          rayPort_ext rfl (hs₂i.trans (hpP.shape.uniq hqo' ht'))⟩
      · omega
      · omega
      · omega
    · change PartnerC _ _ 4 q m q' at hP
      rcases partnerC_flatProbe hρ hpP hM hP with ⟨h1, -⟩ | ⟨h8, -⟩ | ⟨h8, -⟩ | ⟨-, hq, -⟩ |
          ⟨-, hq, -⟩ | ⟨h2, -⟩
      · omega
      · omega
      · omega
      · exact ⟨⟨1, by show _ < 3; decide⟩, true, rayPort_ext rfl (hr₃i.trans hq.symm)⟩
      · exact ⟨⟨2, by show _ < 3; decide⟩, false, rayPort_ext rfl (hs₃i.trans hq.symm)⟩
      · omega
    · change PartnerC _ _ (4 * j + 2) q m q' at hP
      rcases partnerC_flatProbe hρ hpP hM hP with ⟨h1, -⟩ | ⟨h8, -⟩ | ⟨h8, -⟩ | ⟨h4, -⟩ |
          ⟨h4, -⟩ | ⟨-, ⟨u', hu'⟩, -⟩
      · omega
      · omega
      · omega
      · omega
      · omega
      · rw [show (4 * j + 2) / 4 = j by omega] at hu'
        exact ⟨⟨2, by show _ < 3; decide⟩, true,
          rayPort_ext rfl (hr₄i.trans (hM.shape.uniq hqm' hu'))⟩
    · exact absurd (show _ < 4 from hv) (by omega)

end Admission

/-! ## Occurrence identity: complete paths are isomorphic iff they pass one star of `M` -/

section Identity

variable {κ : Nat → Option (CaseSort genSignature.Base)} {g a b : Nat}
  {G A : CaseSort genSignature.Base} {p M : RawConstellation signature}
  {ρ₀ ρ₁ : SiteRelocation} {γ y : Term signature} {L : Location genSignature}

/-- **Two correct saturated complete paths through one star of `M` are isomorphic** (support; ledger
S0.psh; HD4c, l. 21: "Since p is shaped/functional/total, its matching occurrence and intermediate
value are unique"): each is the path point – `p`'s star – wire – `M`'s star
(`LinkDiagram.flatPath_of_saturated`); its star of `p` admits `γ` (`LinkDiagram.flatPath_admits`),
so it is `p`'s one star that does (`admitsInput_unique_of_rcShaped`); each star holds one input and
one output (`ArrowShape.uniq`), so the two paths use the same ports, and the bijection of their
four vertices and of their three edges keeps stars and ports. -/
theorem isoRel_of_flatPath (hg : κ g = some G) (ha : κ a = some A)
    (hρ : CompositeRelocations ρ₀ ρ₁) (hp : CaseArrow κ g a p) (hM : PerStarArrow κ a b M)
    (hpy : ArrowRel genSignature (arrowLocation κ g a) (rootSite 0) (rootSite 1) p γ y)
    (hL : L.IsCaseTyped (rootSite 0))
    {δ δ' : PairDiagram L (compositeUnion a ρ₀ ρ₁ p M) (point (rootSite 0) γ)}
    (hδ : δ.CorrectSaturated) (hδ' : δ'.CorrectSaturated) {j : Nat}
    {v₄ : Fin δ.graph.vertexCount} {v₄' : Fin δ'.graph.vertexCount}
    (hv₄ : δ.map.vertex v₄ = 4 * j + 2) (hv₄' : δ'.map.vertex v₄' = 4 * j + 2) : δ.IsoRel δ' := by
  have hpP := perStarArrow_of_rcShaped hg hp.1.toRcShaped
  have hpne := exists_occurs_of_rcShaped hp.1.toRcShaped
  have hγp : PlainTerm γ := (isValue_of_arrowRel (arrowLocation_sortAt_input.trans hg)
    (arrowLocation_sortAt_output.trans ha) hpy).1.plainTerm
  obtain ⟨w₁, w₂, w₃, e₁, e₂, e₃, b₁, b₂, b₃, k, qi, qo, qm, π, t, u, hw₁, hw₂, hw₃, hqi, hqo, hqm,
    hE₁, hE₁', hE₂, hE₂', hE₃, hE₃', hcov, hecov⟩ :=
    δ.flatPath_of_saturated hρ hpP hpne hM hL hγp hδ.2 hv₄
  obtain ⟨x₁, x₂, x₃, f₁, f₂, f₃, c₁, c₂, c₃, k', qi', qo', qm', π', t', u', hx₁, hx₂, hx₃, hqi',
    hqo', hqm', hF₁, hF₁', hF₂, hF₂', hF₃, hF₃', hcov', hecov'⟩ :=
    δ'.flatPath_of_saturated hρ hpP hpne hM hL hγp hδ'.2 hv₄'
  have hk := (δ.flatPath_admits hg ha hρ hp hM hpy hδ.1 hw₁ hw₂ hw₃ hv₄ hqi hqo hqm hE₁ hE₁' hE₂
    hE₂' hE₃ hE₃').1
  have hk' := (δ'.flatPath_admits hg ha hρ hp hM hpy hδ'.1 hx₁ hx₂ hx₃ hv₄' hqi' hqo' hqm' hF₁ hF₁'
    hF₂ hF₂' hF₃ hF₃').1
  obtain rfl : k = k' := admitsInput_unique_of_rcShaped hg hp.1.toRcShaped hk hk'
  obtain rfl : qi = qi' := hpP.shape.uniq hqi hqi'
  obtain rfl : qo = qo' := hpP.shape.uniq hqo hqo'
  obtain rfl : qm = qm' := hM.shape.uniq hqm hqm'
  -- the four vertices of each are distinct, by their stars
  have d₁₂ : w₁ ≠ w₂ := fun e => by rw [e] at hw₁; omega
  have d₁₃ : w₁ ≠ w₃ := fun e => by rw [e] at hw₁; omega
  have d₁₄ : w₁ ≠ v₄ := fun e => by rw [e] at hw₁; omega
  have d₂₃ : w₂ ≠ w₃ := fun e => by rw [e] at hw₂; omega
  have d₂₄ : w₂ ≠ v₄ := fun e => by rw [e] at hw₂; omega
  have d₃₄ : w₃ ≠ v₄ := fun e => by rw [e] at hw₃; omega
  have d₁₂' : x₁ ≠ x₂ := fun e => by rw [e] at hx₁; omega
  have d₁₃' : x₁ ≠ x₃ := fun e => by rw [e] at hx₁; omega
  have d₁₄' : x₁ ≠ v₄' := fun e => by rw [e] at hx₁; omega
  have d₂₃' : x₂ ≠ x₃ := fun e => by rw [e] at hx₂; omega
  have d₂₄' : x₂ ≠ v₄' := fun e => by rw [e] at hx₂; omega
  have d₃₄' : x₃ ≠ v₄' := fun e => by rw [e] at hx₃; omega
  -- the vertex bijection
  let fw : Fin δ.graph.vertexCount → Fin δ'.graph.vertexCount := fun v =>
    if v = w₁ then x₁ else if v = w₂ then x₂ else if v = w₃ then x₃ else v₄'
  let bw : Fin δ'.graph.vertexCount → Fin δ.graph.vertexCount := fun v =>
    if v = x₁ then w₁ else if v = x₂ then w₂ else if v = x₃ then w₃ else v₄
  have fw₁ : fw w₁ = x₁ := ite_eq_left rfl
  have fw₂ : fw w₂ = x₂ := by
    show (if _ then _ else _) = _
    rw [ite_eq_right d₁₂.symm, ite_eq_left rfl]
  have fw₃ : fw w₃ = x₃ := by
    show (if _ then _ else _) = _
    rw [ite_eq_right d₁₃.symm, ite_eq_right d₂₃.symm, ite_eq_left rfl]
  have fw₄ : fw v₄ = v₄' := by
    show (if _ then _ else _) = _
    rw [ite_eq_right d₁₄.symm, ite_eq_right d₂₄.symm, ite_eq_right d₃₄.symm]
  have bw₁ : bw x₁ = w₁ := ite_eq_left rfl
  have bw₂ : bw x₂ = w₂ := by
    show (if _ then _ else _) = _
    rw [ite_eq_right d₁₂'.symm, ite_eq_left rfl]
  have bw₃ : bw x₃ = w₃ := by
    show (if _ then _ else _) = _
    rw [ite_eq_right d₁₃'.symm, ite_eq_right d₂₃'.symm, ite_eq_left rfl]
  have bw₄ : bw v₄' = v₄ := by
    show (if _ then _ else _) = _
    rw [ite_eq_right d₁₄'.symm, ite_eq_right d₂₄'.symm, ite_eq_right d₃₄'.symm]
  let V : IndexBijection (Fin δ.graph.vertexCount) (Fin δ'.graph.vertexCount) :=
    { forward := fw
      backward := bw
      leftInv := fun v => by
        rcases hcov v with rfl | rfl | rfl | rfl
        · rw [fw₁, bw₁]
        · rw [fw₂, bw₂]
        · rw [fw₃, bw₃]
        · rw [fw₄, bw₄]
      rightInv := fun v => by
        rcases hcov' v with rfl | rfl | rfl | rfl
        · rw [bw₁, fw₁]
        · rw [bw₂, fw₂]
        · rw [bw₃, fw₃]
        · rw [bw₄, fw₄] }
  -- the three edges of each are distinct, by their ends
  have hends : ∀ {δ₀ : PairDiagram L (compositeUnion a ρ₀ ρ₁ p M) (point (rootSite 0) γ)}
      {e : Fin δ₀.graph.edgeCount} {c : Bool} {P Q : RayPort δ₀.graph},
      δ₀.map.endPort e c = P → δ₀.map.endPort e (!c) = Q → ∀ c', δ₀.map.endPort e c' = P ∨
        δ₀.map.endPort e c' = Q := by
    intro δ₀ e c P Q hP hQ c'
    cases c <;> cases c'
    · exact .inl hP
    · exact .inr hQ
    · exact .inr hQ
    · exact .inl hP
  have vne : ∀ {v v' : Fin δ.graph.vertexCount} {q q' : Nat},
      v ≠ v' → (⟨v, q⟩ : RayPort δ.graph) ≠ ⟨v', q'⟩ := fun h e => h (congrArg RayPort.vertex e)
  have vne' : ∀ {v v' : Fin δ'.graph.vertexCount} {q q' : Nat},
      v ≠ v' → (⟨v, q⟩ : RayPort δ'.graph) ≠ ⟨v', q'⟩ := fun h e => h (congrArg RayPort.vertex e)
  have de₁₂ : e₁ ≠ e₂ := by
    rintro rfl
    rcases hends hE₂ hE₂' b₁ with h | h <;> rw [hE₁] at h
    · exact vne d₁₂ h
    · exact vne d₁₃ h
  have de₁₃ : e₁ ≠ e₃ := by
    rintro rfl
    rcases hends hE₃ hE₃' b₁ with h | h <;> rw [hE₁] at h
    · exact vne d₁₃ h
    · exact vne d₁₄ h
  have de₂₃ : e₂ ≠ e₃ := by
    rintro rfl
    rcases hends hE₃ hE₃' b₂ with h | h <;> rw [hE₂] at h
    · exact vne d₂₃ h
    · exact vne d₂₄ h
  have de₁₂' : f₁ ≠ f₂ := by
    rintro rfl
    rcases hends hF₂ hF₂' c₁ with h | h <;> rw [hF₁] at h
    · exact vne' d₁₂' h
    · exact vne' d₁₃' h
  have de₁₃' : f₁ ≠ f₃ := by
    rintro rfl
    rcases hends hF₃ hF₃' c₁ with h | h <;> rw [hF₁] at h
    · exact vne' d₁₃' h
    · exact vne' d₁₄' h
  have de₂₃' : f₂ ≠ f₃ := by
    rintro rfl
    rcases hends hF₃ hF₃' c₂ with h | h <;> rw [hF₂] at h
    · exact vne' d₂₃' h
    · exact vne' d₂₄' h
  -- the edge bijection
  let fe : Fin δ.graph.edgeCount → Fin δ'.graph.edgeCount := fun e =>
    if e = e₁ then f₁ else if e = e₂ then f₂ else f₃
  let be : Fin δ'.graph.edgeCount → Fin δ.graph.edgeCount := fun e =>
    if e = f₁ then e₁ else if e = f₂ then e₂ else e₃
  have fe₁ : fe e₁ = f₁ := ite_eq_left rfl
  have fe₂ : fe e₂ = f₂ := by
    show (if _ then _ else _) = _
    rw [ite_eq_right de₁₂.symm, ite_eq_left rfl]
  have fe₃ : fe e₃ = f₃ := by
    show (if _ then _ else _) = _
    rw [ite_eq_right de₁₃.symm, ite_eq_right de₂₃.symm]
  have be₁ : be f₁ = e₁ := ite_eq_left rfl
  have be₂ : be f₂ = e₂ := by
    show (if _ then _ else _) = _
    rw [ite_eq_right de₁₂'.symm, ite_eq_left rfl]
  have be₃ : be f₃ = e₃ := by
    show (if _ then _ else _) = _
    rw [ite_eq_right de₁₃'.symm, ite_eq_right de₂₃'.symm]
  let E : IndexBijection (Fin δ.graph.edgeCount) (Fin δ'.graph.edgeCount) :=
    { forward := fe
      backward := be
      leftInv := fun e => by
        rcases hecov e with rfl | rfl | rfl
        · rw [fe₁, be₁]
        · rw [fe₂, be₂]
        · rw [fe₃, be₃]
      rightInv := fun e => by
        rcases hecov' e with rfl | rfl | rfl
        · rw [be₁, fe₁]
        · rw [be₂, fe₂]
        · rw [be₃, fe₃] }
  -- two ends carried onto two ends give one undirected link
  have link : ∀ {e : Fin δ.graph.edgeCount} {e' : Fin δ'.graph.edgeCount} {c c' : Bool},
      mapRayPort V (δ.map.endPort e c) = δ'.map.endPort e' c' →
      mapRayPort V (δ.map.endPort e (!c)) = δ'.map.endPort e' (!c') →
      SameUndirectedLink (mapRayPort V (δ.map.endPort e false))
        (mapRayPort V (δ.map.endPort e true)) (δ'.map.endPort e' false)
        (δ'.map.endPort e' true) := by
    intro e e' c c' h₁ h₂
    cases c <;> cases c'
    · exact .inl ⟨h₁, h₂⟩
    · exact .inr ⟨h₁, h₂⟩
    · exact .inr ⟨h₂, h₁⟩
    · exact .inl ⟨h₂, h₁⟩
  have mp : ∀ (v : Fin δ.graph.vertexCount) (q : Nat),
      mapRayPort V (⟨v, q⟩ : RayPort δ.graph) = ⟨fw v, q⟩ := fun _ _ => rfl
  refine ⟨{ vertex := V, edge := E, starLabel := fun v => ?_, rayLink := fun e => ?_ }⟩
  · show δ.map.vertex v = δ'.map.vertex (fw v)
    rcases hcov v with rfl | rfl | rfl | rfl
    · rw [fw₁, hw₁, hx₁]
    · rw [fw₂, hw₂, hx₂]
    · rw [fw₃, hw₃, hx₃]
    · rw [fw₄, hv₄, hv₄']
  · show SameUndirectedLink (mapRayPort V (δ.map.endPort e false))
      (mapRayPort V (δ.map.endPort e true)) (δ'.map.endPort (fe e) false)
      (δ'.map.endPort (fe e) true)
    rcases hecov e with rfl | rfl | rfl
    · rw [fe₁]
      exact link (c := b₁) (c' := c₁) (by rw [hE₁, mp, fw₁, hF₁]) (by rw [hE₁', mp, fw₂, hF₁'])
    · rw [fe₂]
      exact link (c := b₂) (c' := c₂) (by rw [hE₂, mp, fw₂, hF₂]) (by rw [hE₂', mp, fw₃, hF₂'])
    · rw [fe₃]
      exact link (c := b₃) (c' := c₃) (by rw [hE₃, mp, fw₃, hF₃]) (by rw [hE₃', mp, fw₄, hF₃'])

/-- **Isomorphic complete paths pass one star of `M`** (support; ledger S0.psh): an isomorphism
keeps the star at each vertex, and the stars of a saturated complete path are the point, a star of
`p`, the wire and its one star of `M` (`LinkDiagram.flatPath_of_saturated`). -/
theorem eq_of_isoRel_flatPath (hg : κ g = some G) (hρ : CompositeRelocations ρ₀ ρ₁)
    (hp : CaseArrow κ g a p) (hM : PerStarArrow κ a b M) (hL : L.IsCaseTyped (rootSite 0))
    (hγp : PlainTerm γ) {δ δ' : PairDiagram L (compositeUnion a ρ₀ ρ₁ p M) (point (rootSite 0) γ)}
    (hδ' : δ'.Saturated) {j j' : Nat} {v₄ : Fin δ.graph.vertexCount}
    {v₄' : Fin δ'.graph.vertexCount} (hv₄ : δ.map.vertex v₄ = 4 * j + 2)
    (hv₄' : δ'.map.vertex v₄' = 4 * j' + 2) (h : δ.IsoRel δ') : j = j' := by
  obtain ⟨iso⟩ := h
  obtain ⟨x₁, x₂, x₃, -, -, -, -, -, -, k', -, -, -, -, -, -, hx₁, hx₂, hx₃, -, -, -, -, -, -, -, -,
    -, hcov', -⟩ := δ'.flatPath_of_saturated hρ (perStarArrow_of_rcShaped hg hp.1.toRcShaped)
      (exists_occurs_of_rcShaped hp.1.toRcShaped) hM hL hγp hδ' hv₄'
  have hl := iso.starLabel v₄
  rw [hv₄] at hl
  rcases hcov' (iso.vertex.forward v₄) with h | h | h | h <;> rw [h] at hl
  · rw [hx₁] at hl; omega
  · rw [hx₂] at hl; omega
  · rw [hx₃] at hl; omega
  · rw [hv₄'] at hl; omega

end Identity

/-! ## HD4c's count, and `ContextOK` through the flat probe -/

section Count

variable {κ : Nat → Option (CaseSort genSignature.Base)} {g a b : Nat}
  {G A B : CaseSort genSignature.Base} {p M : RawConstellation signature}
  {ρ₀ ρ₁ : SiteRelocation}

/-- **HD4c's count: the complete paths of the flat probe at `γ` form `|K_M(p(γ))|` classes**
(generated; ledger G1.rel, given S0.*, S1.wire; HD4c, issuecomment-7327782545, l. 21: "F1 gives
exactly one class per compatible pair (p-star,M-star) at γ. Since p is shaped/functional/total, its
matching occurrence and intermediate value are unique; count is exactly |K_M(p(γ))|"; the review of
#505, P1, and of #510, P0): for a case-defined `p : Γ → A`, a per-star arrow `M : A → B`, any
relocations of the composite, and `(γ, y)` in `R_p`, for every `n`, the correct saturated `D_c`-
diagrams of `(p ⊎ K ⊎ M) ⊎ [−i(γ)]` holding every slot form `n` isomorphism classes iff exactly `n`
stars of `M` admit `y` (`ClassCount` with equality on indices). The class of a complete path is
fixed by the occurrence of `M` it passes (`isoRel_of_flatPath`, `eq_of_isoRel_flatPath`): coverage
by `LinkDiagram.flatPath_of_saturated` and `LinkDiagram.flatPath_admits`, every admitting star by
`exists_flatPath`; the counts are carried along `ClassCount.transferRel`. Diagram classes are
counted before any shadow. -/
theorem flatAnchoredClassCount_iff_classCount (hg : κ g = some G) (ha : κ a = some A)
    (hb : κ b = some B) (hρ : CompositeRelocations ρ₀ ρ₁) (hp : CaseArrow κ g a p)
    (hM : PerStarArrow κ a b M) {γ y : Term signature}
    (hpy : ArrowRel genSignature (arrowLocation κ g a) (rootSite 0) (rootSite 1) p γ y) (n : Nat) :
    FlatAnchoredClassCount (arrowLocation κ g b) a ρ₀ ρ₁ p M γ n ↔
      ClassCount (AdmitsInput genSignature (arrowLocation κ a b) (rootSite 0) M y) Eq n := by
  have hpP := perStarArrow_of_rcShaped hg hp.1.toRcShaped
  have hpne := exists_occurs_of_rcShaped hp.1.toRcShaped
  have hL := (arrowLocation_isCaseTyped hg hb).1
  have hγp : PlainTerm γ := (isValue_of_arrowRel (arrowLocation_sortAt_input.trans hg)
    (arrowLocation_sortAt_output.trans ha) hpy).1.plainTerm
  -- a correct saturated diagram and a star of `M` it passes
  let rel : PairDiagram (arrowLocation κ g b) (compositeUnion a ρ₀ ρ₁ p M) (point (rootSite 0) γ) →
      Nat → Prop := fun δ j => δ.CorrectSaturated ∧ ∃ v, δ.map.vertex v = 4 * j + 2
  have forth : ∀ δ : PairDiagram (arrowLocation κ g b) (compositeUnion a ρ₀ ρ₁ p M)
      (point (rootSite 0) γ), (δ.CorrectSaturated ∧ ∃ k j, δ.FlatAnchoredAt k j) →
      ∃ j, AdmitsInput genSignature (arrowLocation κ a b) (rootSite 0) M y j ∧ rel δ j := by
    rintro δ ⟨hδ, k, j, -, -, -, v₄, hv₄⟩
    obtain ⟨w₁, w₂, w₃, e₁, e₂, e₃, b₁, b₂, b₃, k', qi, qo, qm, π, t, u, hw₁, hw₂, hw₃, hqi, hqo,
      hqm, hE₁, hE₁', hE₂, hE₂', hE₃, hE₃', -, -⟩ :=
      δ.flatPath_of_saturated hρ hpP hpne hM hL hγp hδ.2 hv₄
    exact ⟨j, (δ.flatPath_admits hg ha hρ hp hM hpy hδ.1 hw₁ hw₂ hw₃ hv₄ hqi hqo hqm hE₁ hE₁' hE₂
      hE₂' hE₃ hE₃').2, hδ, v₄, hv₄⟩
  have back : ∀ j, AdmitsInput genSignature (arrowLocation κ a b) (rootSite 0) M y j →
      ∃ δ : PairDiagram (arrowLocation κ g b) (compositeUnion a ρ₀ ρ₁ p M) (point (rootSite 0) γ),
        (δ.CorrectSaturated ∧ ∃ k j, δ.FlatAnchoredAt k j) ∧ rel δ j := by
    intro j hj
    obtain ⟨δ, hδ, k, hk⟩ := exists_flatPath hg ha hb hρ hp hM hpy hj
    exact ⟨δ, ⟨hδ, k, j, hk⟩, hδ, hk.2.2.2⟩
  have compat : ∀ δ j δ' j', rel δ j → rel δ' j' → δ.IsoRel δ' → j = j' :=
    fun _ _ _ _ ⟨_, _, hv⟩ ⟨hδ', _, hv'⟩ h =>
      eq_of_isoRel_flatPath hg hρ hp hM hL hγp hδ'.2 hv hv' h
  have compat' : ∀ δ j δ' j', rel δ j → rel δ' j' → j = j' → δ.IsoRel δ' := by
    rintro δ j δ' j' ⟨hδ, v, hv⟩ ⟨hδ', v', hv'⟩ rfl
    exact isoRel_of_flatPath hg ha hρ hp hM hpy hL hδ hδ' hv hv'
  exact ⟨ClassCount.transferRel rel forth back compat compat',
    ClassCount.transferRel (fun j δ => rel δ j) back forth
      (fun j δ j' δ' h h' e => compat' δ j δ' j' h h' e)
      (fun j δ j' δ' h h' e => compat δ j δ' j' h h' e)⟩

/-- **The flat probe counts what the anchored input probe counts** (generated; ledger G1.rel, given
S0.*, S1.wire; HD4b, HD4c): at `(γ, y)` in `R_p`, the classes of complete paths at `γ` number `n`
iff
`M ⊎ [−i(y)]` has `n` anchored diagram classes, HD4b's `A_M(p(γ))`
(`anchoredClassCount_iff_classCount`). -/
theorem flatAnchoredClassCount_iff_anchoredClassCount (hg : κ g = some G) (ha : κ a = some A)
    (hb : κ b = some B) (hρ : CompositeRelocations ρ₀ ρ₁) (hp : CaseArrow κ g a p)
    (hM : PerStarArrow κ a b M) {γ y : Term signature}
    (hpy : ArrowRel genSignature (arrowLocation κ g a) (rootSite 0) (rootSite 1) p γ y) (n : Nat) :
    FlatAnchoredClassCount (arrowLocation κ g b) a ρ₀ ρ₁ p M γ n ↔
      AnchoredClassCount (arrowLocation κ a b) (rootSite 0) M y n :=
  (flatAnchoredClassCount_iff_classCount hg ha hb hρ hp hM hpy n).trans
    (anchoredClassCount_iff_classCount SortOracle.gen rootSite_zero_ne_one
      ⟨arrowLocation_sites.mpr (.inl rfl), arrowLocation_sortAt_input.trans ha⟩ hM.shape hM.typed
      (isValue_of_arrowRel (arrowLocation_sortAt_input.trans hg)
        (arrowLocation_sortAt_output.trans ha) hpy).2 n).symm

/-- **The flat probe counts what every composite's admitting occurrences count** (generated; ledger
G1.comp, given S0.*, S1.wire; HD4e, l. 33, and HD4c, l. 21; the brief's link to
`composite_admitsInput_count`): for `M` with a star, every composite `E` of `p` then `M` and
`(γ, y)` in `R_p`, the classes of complete paths at `γ` number `n` iff exactly `n` occurrences of
`E` admit `γ`. The flat probe is an interaction of `γ`, `p`, the wire and `M` in one diagram; the
composite is an execution of the cut, its occurrences read afterwards. -/
theorem flatAnchoredClassCount_iff_composite (hg : κ g = some G) (ha : κ a = some A)
    (hb : κ b = some B) (hρ : CompositeRelocations ρ₀ ρ₁) (hp : CaseArrow κ g a p)
    (hM : PerStarArrow κ a b M) (hMne : ∃ j, (M j).isSome = true) {E : RawConstellation signature}
    (hE : CompositeExecution a p M E) {γ y : Term signature}
    (hpy : ArrowRel genSignature (arrowLocation κ g a) (rootSite 0) (rootSite 1) p γ y) (n : Nat) :
    FlatAnchoredClassCount (arrowLocation κ g b) a ρ₀ ρ₁ p M γ n ↔
      ClassCount (AdmitsInput genSignature (arrowLocation κ g b) (rootSite 0) E γ) Eq n :=
  (flatAnchoredClassCount_iff_classCount hg ha hb hρ hp hM hpy n).trans
    (composite_admitsInput_count hg ha hb hp hM hMne hE hpy n).1.symm

/-- **`ContextOK` through the flat probe: one class of complete paths at every closed input**
(generated; ledger G1.rel, given S0.*, S1.wire; the review of #510, P0: "then derive ContextOK
through this interaction"; HD4c, l. 21: "This is a direct contextual interaction criterion, not a
precomputed reachability table"): for a case-defined `p : Γ → A` and a per-star arrow `M : A → B`,
`ContextOK p M` iff at every closed value `γ` of `Γ` the flat probe's complete paths form exactly
one

class. `p` is total (IC6), so each closed `γ` has its `y = p(γ)`, and one class is one admitting
star of `M` (`flatAnchoredClassCount_iff_classCount`, with
`exactlyOne_admitsInput_iff_anchoredClassCount`). The probe is defined without `ContextOK`; neither
is shown to be `P_sh` or a test. -/
theorem contextOK_iff_flatAnchoredClassCount (hg : κ g = some G) (ha : κ a = some A)
    (hb : κ b = some B) (hρ : CompositeRelocations ρ₀ ρ₁) (hp : CaseArrow κ g a p)
    (hM : PerStarArrow κ a b M) :
    ContextOK κ g a b p M ↔ ∀ γ, IsValue genSignature G γ →
      FlatAnchoredClassCount (arrowLocation κ g b) a ρ₀ ρ₁ p M γ 1 := by
  have hrc := hp.1.toRcShaped
  have hi : (arrowLocation κ a b).CaseTypedAt (rootSite 0) A :=
    ⟨arrowLocation_sites.mpr (.inl rfl), arrowLocation_sortAt_input.trans ha⟩
  -- one class of complete paths at `γ` is one star of `M` admitting `p(γ)`
  have one : ∀ γ y, ArrowRel genSignature (arrowLocation κ g a) (rootSite 0) (rootSite 1) p γ y →
      (FlatAnchoredClassCount (arrowLocation κ g b) a ρ₀ ρ₁ p M γ 1 ↔
        ∃ k, AdmitsInput genSignature (arrowLocation κ a b) (rootSite 0) M y k ∧
          ∀ k', AdmitsInput genSignature (arrowLocation κ a b) (rootSite 0) M y k' → k' = k) :=
    fun γ y hpy => (flatAnchoredClassCount_iff_anchoredClassCount hg ha hb hρ hp hM hpy 1).trans
      (exactlyOne_admitsInput_iff_anchoredClassCount SortOracle.gen rootSite_zero_ne_one hi hM.shape
        hM.typed (isValue_of_arrowRel (arrowLocation_sortAt_input.trans hg)
          (arrowLocation_sortAt_output.trans ha) hpy).2).symm
  constructor
  · intro hok γ hγ
    obtain ⟨y, hpy⟩ := (exhaustiveAt_iff_arrowRel (arrowShape_of_rcShaped hg ha hrc)).mp
      ((arrowSequent_iff_exhaustiveAt hg ha hrc).mp hp.2) γ hγ
    exact (one γ y hpy).mpr (hok γ y hpy)
  · intro h γ y hpy
    exact (one γ y hpy).mp (h γ (isValue_of_arrowRel (arrowLocation_sortAt_input.trans hg)
      (arrowLocation_sortAt_output.trans ha) hpy).1)

/-- **HD4c's single flat contextual probe** (generated; ledger G1.rel, given S0.*, S1.wire; HD4c,
issuecomment-7327782545, l. 21; the review of #505, P1, and of #510, P0: "Define independently a
complete anchored path containing the closed input γ, p, wire and M, with output free. Prove that
its diagram-class count is |K_M(p(γ))|, including exact relocation, typing, coverage and occurrence
identity; then derive ContextOK through this interaction"): for a case-defined `p : Γ → A`, a
per-star arrow `M : A → B` and any relocations of the composite, between generated types,
- *typing*: at every closed value `γ` of `Γ`, the flat probe `(p ⊎ K ⊎ M) ⊎ [−i(γ)]` is typed at
  `{(0, []) : Γ, (1, []) : B, (2, []) : A, (3, []) : A}` (`typed_flatProbe`);
- *occurrence identity*: at every `(γ, y)` in `R_p`, two correct saturated diagrams of the probe
  through stars `j` and `j'` of `M` are isomorphic iff `j = j'`;
- *the count*: at every `(γ, y)` in `R_p`, for every `n`, the complete paths form `n` classes iff
  exactly `n` stars of `M` admit `y`, `|K_M(p(γ))| = n`, iff `M ⊎ [−i(y)]` has `n` anchored classes;
- *`ContextOK` through the probe*: `ContextOK p M` iff at every closed `γ` the complete paths form
  exactly one class.

The probe is defined without `ContextOK`, and it is not shown to be `P_sh` or a test. -/
theorem flatContextualProbe (hg : κ g = some G) (ha : κ a = some A) (hb : κ b = some B)
    (hρ : CompositeRelocations ρ₀ ρ₁) (hp : CaseArrow κ g a p) (hM : PerStarArrow κ a b M) :
    (∀ γ, IsValue genSignature G γ → Typed genSignature (flatProbeLocation G A B)
      (pairUnion (compositeUnion a ρ₀ ρ₁ p M) (point (rootSite 0) γ))) ∧
    (∀ γ y, ArrowRel genSignature (arrowLocation κ g a) (rootSite 0) (rootSite 1) p γ y →
      ∀ δ δ' : PairDiagram (arrowLocation κ g b) (compositeUnion a ρ₀ ρ₁ p M)
          (point (rootSite 0) γ), δ.CorrectSaturated → δ'.CorrectSaturated →
        ∀ (j j' : Nat) (v : Fin δ.graph.vertexCount) (v' : Fin δ'.graph.vertexCount),
          δ.map.vertex v = 4 * j + 2 → δ'.map.vertex v' = 4 * j' + 2 → (δ.IsoRel δ' ↔ j = j')) ∧
    (∀ γ y, ArrowRel genSignature (arrowLocation κ g a) (rootSite 0) (rootSite 1) p γ y → ∀ n,
      (FlatAnchoredClassCount (arrowLocation κ g b) a ρ₀ ρ₁ p M γ n ↔
        ClassCount (AdmitsInput genSignature (arrowLocation κ a b) (rootSite 0) M y) Eq n) ∧
      (FlatAnchoredClassCount (arrowLocation κ g b) a ρ₀ ρ₁ p M γ n ↔
        AnchoredClassCount (arrowLocation κ a b) (rootSite 0) M y n)) ∧
    (ContextOK κ g a b p M ↔ ∀ γ, IsValue genSignature G γ →
      FlatAnchoredClassCount (arrowLocation κ g b) a ρ₀ ρ₁ p M γ 1) := by
  have hpP := perStarArrow_of_rcShaped hg hp.1.toRcShaped
  have hL := (arrowLocation_isCaseTyped hg hb).1
  refine ⟨fun γ hγ => typed_flatProbe hg ha hb hρ hpP hM hγ,
    fun γ y hpy δ δ' hδ hδ' j j' v v' hv hv' => ⟨fun h => ?_, fun e => ?_⟩,
    fun γ y hpy n => ⟨flatAnchoredClassCount_iff_classCount hg ha hb hρ hp hM hpy n,
      flatAnchoredClassCount_iff_anchoredClassCount hg ha hb hρ hp hM hpy n⟩,
    contextOK_iff_flatAnchoredClassCount hg ha hb hρ hp hM⟩
  · exact eq_of_isoRel_flatPath hg hρ hp hM hL (isValue_of_arrowRel
      (arrowLocation_sortAt_input.trans hg) (arrowLocation_sortAt_output.trans ha) hpy).1.plainTerm
      hδ'.2 hv hv' h
  · subst e
    exact isoRel_of_flatPath hg ha hρ hp hM hpy hL hδ hδ' hv hv'

end Count

end TranscendentalSyntax.MLL.CaseTyped
