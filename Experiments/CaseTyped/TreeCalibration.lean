import Experiments.CaseTyped.Roles
import Experiments.CaseTyped.RefinementCounterexamples
import Experiments.CaseTyped.TreeComponents
import Experiments.CaseTyped.RelationalInvariance

/-!
# R_c⁺: F3's counterexamples and fixtures, calibrated

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module is a calibration of F3, the tree lemma
(`CaseTyped.TreeComponents`; plan issuecomment-7284732686, §3), as the review of #481 asks (§3,
"P2 calibration/record follow-up"): F3's two counterexamples to the sources' statements at R00 sites
(record issuecomment-7295017810), as Lean fixtures, with everything the record asserts of them; the
fixtures of `CaseTyped.Targets` whose verdicts the tree lemma decides; and, as the review of #482
asks (P2), the correspondence that `CaseTyped.RelationalInvariance` reports for VH's A1, checked
against the label definitions.

**What it defines.**
- *Concrete pairs by their ray tables* (`Fixtures.pairTable`, with `Fixtures.rayRef_pair_iff`): the
  rays of `M ⊎ T`, for `M` and `T` given by their stars' lists of rays, as a list of
  `(star, position, ray)`; so the partners, the alternatives and the keys of a concrete pair are
  computed by cases on a finite list.
- *Star diagrams* (`LinkDiagram.starOf`): a star with links from its rays to other stars, one edge
  each, as a diagram; with its correctness, saturation (`LinkDiagram.starOf_saturated`) and, for a
  diagram laid out like it, a shadow isomorphism (`shadowEquiv_starOf`).
- *CE1* (`Fixtures.ce1Member`, `Fixtures.ce1Test`, at `locMult = {d : B, d′ : B, y}`): the member
  `[+d(â), −y(l), −y(r)] ⊎ [+d(b̂), −y(l), −y(r)]` against `[+d′(â), +y(l)] ⊎ [+d′(b̂), +y(r)]`;
  its two diagrams `Fixtures.ce1Diagram`.
- *CE2* (`Fixtures.ce2Member`, `Fixtures.ce2Test`, at `locBR00 = {d : B, y}`): the member
  `[+d(â), −y(l)] ⊎ [+d(b̂), −y(r)]` against `[+y(l)]`; its two diagrams
  `Fixtures.ce2DiagramAlone` and `Fixtures.ce2DiagramLinked`.
- *A1's correspondence* (`Fixtures.a1Correspondence`): from `σ = [+d1(u), +d2(u)]` against
  `[−d1(â)] ⊎ [−d2(â)]` to its refinement `{[+d1(â), +d2(â)], [+d1(b̂), +d2(b̂)]}` against the
  same test; `σ` stands for both refined stars, each test star for itself, positions kept.
- *Fixture statements*, as `CaseTyped.Targets` states its fixtures, for the claims proved here that
  it does not state: `Fixtures.fixtureCE1`, `Fixtures.fixtureCE2` and
  `Fixtures.fixtureA1Correspondence`.

**What it proves.**
- *CE1* (`Fixtures.fixtureCE1_holds`): the pair is typed, of finite support and in H3_c; its
  skeleton is a tree, one edge between the two splits (`Fixtures.ce1_skeletonTree`, through
  `skeletonTree_of_star`); `BundleRaysApart` fails; its two diagrams are correct and saturated;
  every saturated diagram is laid out as one of them (`Fixtures.ce1_saturated_shape`), so every
  correct saturated diagram replicates (`Fixtures.ce1_replicating`); there is one shadow class and
  the pair passes `P_sh` (`Fixtures.ce1_psh`). So H's T2, without `BundleRaysApart`, is false at R00
  sites.
- *CE2* (`Fixtures.fixtureCE2_holds`): the pair is typed, of finite support and in H3_c; its
  skeleton is a tree, one edge; `BundleRaysReached` fails; its two diagrams are correct and
  saturated, every saturated diagram is laid out as one of them, they lie in two shadow classes
  (`Fixtures.ce2_shadowClassCount_two`), and the pair fails `P_sh` (`Fixtures.ce2_not_psh`). So the
  single shadow over a tree, without `BundleRaysReached`, is false at R00 sites.
- *Two rays at one `(site, sign)` count as two* (`Fixtures.fixtureTwoRaysCountTwice_holds`, the
  fixture of `CaseTyped.Targets`, as the review of #481 asks, §3): H3_c holds; the diagram with the
  double link (`Fixtures.multDiagramDouble`, four edges) and the one with a single link
  (`Fixtures.multDiagramSingle`, three) are correct and saturated, not shadow-equivalent (a shadow
  isomorphism is a bijection of edges), and the pair fails `P_sh`, since one class would hold both.
  The skeleton is a path; the double link is in the diagram, two parallel edges over one link of
  the skeleton, outside the tree lemma's hypotheses by `BundleRaysApart`.
- *The positive halves of VH's A1, A2 and A3* (`Fixtures.fixtureA1_holds`,
  `Fixtures.fixtureA2_holds`, `Fixtures.fixtureA3_holds`, the fixtures of `CaseTyped.Targets`, with
  the negative halves of `CaseTyped.RefinementCounterexamples`), each through the tree lemma
  (`pSh_of_tree_of_labelled`): A1's `σ = [+d1(u), +d2(u)]` and A2's `σ = [+i(u), −y(l), −y(r)]`
  pass their tests (no alternative, so the bundle hypotheses hold vacuously, and a star-shaped
  skeleton: `h3c_of_noAlt`), and A3's refinement `{[+i(â), −y(â)], [+i(b̂), −y(b̂)]}` passes
  `[−i(â)] ⊎ [+y(q)]` (one split, each alternative with one ray per bundle).
- *A1's correspondence exists* (`Fixtures.fixtureA1Correspondence_holds`): every clause of
  `RelationalCorrespondence` holds for `Fixtures.a1Correspondence`, checked against the label
  definitions. Each refined star is an alternative of both splits, at `d1` and at `d2`
  (`Fixtures.a1r_altIn`), so carries the two vertex labels `alt false d1` and `alt false d2`;
  `SameVertexLabel` compares sets of labels, so the two refined stars share theirs
  (`Fixtures.a1r_sameVertexLabel_iff`), as `σ` shares its own; their rays carry the bundles
  `(d1, +)` and `(d2, +)`, apart exactly when the positions are (`Fixtures.a1r_sameEndLabel`). The
  source pair passes, the refined one fails and is outside `𝒰_c`: so the hypothesis of
  `RelationalCorrespondence.psh_of` that the target pair is in `𝒰_c` cannot be dropped. The
  "malformed split labels" do not break the correspondence; they break H3_c (i) in the target.
- *Label lemmas* (support): stars with no alternative share a vertex label iff they are one star
  (`Fixtures.sameVertexLabel_iff_of_not_altIn`), and their rays an end label iff they hold one
  position (`Fixtures.sameEndLabel_iff_of_not_altIn`); alternatives of one side and of the same
  splits share their vertex labels (`Fixtures.sameVertexLabel_of_altIn_iff`), and their rays an end
  label iff they lie at one signed site (`Fixtures.sameEndLabel_iff_of_altIn`).

**Source contract.** The F3 record, issuecomment-7295017810, §§1–2, and its executor check
(`ce_check.py` against the sources' `vh`, TFa's copy); the review of #481, §3; VH report ll. 59–70
(A1–A3); the review of #482, P2 ("The reported A1 correspondence despite malformed split labels
deserves a separate explicit witness check against the actual SameVertexLabel definition").

**What is not claimed.** Anything beyond these pairs. The multiplicity fixture's failure is
shown by counting edges, not through H's (P1) (a cycle of a correct saturated diagram gives covers
of every size), which is not formalised. A1's correspondence is one witness, not a classification
of the correspondences between the two pairs. The fixtures are about the definitions of
`CaseTyped.Targets` and the foundations, unchanged.

**Axioms.** No `Classical.choice`.

**Ledger** (plan §4). Scope: base. Calibration: the fixtures and A1's correspondence (S0.H3c,
S0.psh, S0.universe, S0.duality, S0.pres). Support: the tables, the star diagrams and the label
lemmas. Supplied here: nothing. Generated here: nothing.

**Imports.** `CaseTyped.TreeComponents`, for the skeleton, H3_c's hypotheses and the tree lemma;
`CaseTyped.RefinementCounterexamples`, for the negative halves of A1–A3; `CaseTyped.Roles`, for
the rays of the two sides of a union (`rayRef_pairUnion_even`, `rayRef_pairUnion_odd`) and
`splitsWellShaped_of_noAlt`; `CaseTyped.RelationalInvariance`, for the alternatives of each side
(`altIn_member`, `altIn_test`), `LinkDiagram.linkable_iff_hasPartner` and relational
correspondences; through them `CaseTyped.Targets`, for the fixtures' data.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

variable {S : SortSignature}

/-! ## Site rays, read off their sign, site and payload -/

section SiteRays

/-- **Two site rays are equal iff their signs, sites and payloads are** (support; ledger
S0.duality). -/
theorem siteRay_eq_iff {b b' : Bool} {ℓ ℓ' : StableSite} {t t' : Term signature} :
    LocalisedStellar.siteRay b ℓ t = LocalisedStellar.siteRay b' ℓ' t' ↔ b = b' ∧ ℓ = ℓ' ∧ t = t' :=
  ⟨LocalisedStellar.siteRay_inj, fun ⟨h₁, h₂, h₃⟩ => h₁ ▸ h₂ ▸ h₃ ▸ rfl⟩

/-- **`D_c` between two site rays** (support; ledger S0.duality): opposite signs at one site, plain
payloads, and the site case-typed or the payloads unifiable. -/
theorem dualC_siteRay_iff {L : Location S} {b b' : Bool} {ℓ ℓ' : StableSite}
    {t u : Term signature} :
    DualC L (LocalisedStellar.siteRay b ℓ t) (LocalisedStellar.siteRay b' ℓ' u) ↔
      b' = !b ∧ ℓ' = ℓ ∧ PlainTerm t ∧ PlainTerm u ∧
        (L.IsCaseTyped ℓ ∨ LocalisedStellar.Unifiable t u) := by
  constructor
  · rintro ⟨b₀, ℓ₀, t₀, u₀, hx, hy, ht, hu, hc⟩
    obtain ⟨rfl, rfl, rfl⟩ := LocalisedStellar.siteRay_inj hx
    obtain ⟨rfl, rfl, rfl⟩ := LocalisedStellar.siteRay_inj hy
    exact ⟨rfl, rfl, ht, hu, hc⟩
  · rintro ⟨rfl, rfl, ht, hu, hc⟩
    exact ⟨_, _, _, _, rfl, rfl, ht, hu, hc⟩

/-- **Ground payloads unify iff they are equal** (support; ledger S0.duality). -/
theorem unifiable_iff_eq_of_ground {t u : Term signature} (ht : Term.Ground t)
    (hu : Term.Ground u) : LocalisedStellar.Unifiable t u ↔ t = u := by
  constructor
  · rintro ⟨α, β, e⟩
    rwa [Term.subst_of_ground ht, Term.subst_of_ground hu] at e
  · rintro rfl
    exact ⟨fun x => .var x, fun x => .var x, rfl⟩

/-- **A payload unifies with itself** (support; ledger S0.duality). -/
theorem unifiable_refl (t : Term signature) : LocalisedStellar.Unifiable t t :=
  ⟨fun x => .var x, fun x => .var x, rfl⟩

end SiteRays

/-! ## Star-shaped skeletons -/

section StarSkeletons

variable {L : Location S} {M T : RawConstellation signature}

/-- **A walk that does not go back starts with a link** (support; ledger S0.H3c). -/
theorem SkelNonBacktracking.head {V W : VertexLabel} {d : SkelKey × SkelKey}
    {ds : List (SkelKey × SkelKey)} (h : SkelNonBacktracking L M T V W (d :: ds)) :
    SkelLink L M T d.1 d.2 ∧ d.1.vertex = V := by
  cases ds with
  | nil => exact ⟨h.1, h.2.1⟩
  | cons _ _ => exact ⟨h.1, h.2.1⟩

/-- **A star-shaped skeleton is a forest** (support; ledger S0.H3c): if every link has exactly one
end on a centre `C`, and each other vertex has one link at most, no closed walk avoids going back.
Such a walk would turn at a leaf, or come back to its start through the leaf's one link. -/
theorem skeletonForest_of_star (C : VertexLabel)
    (hC : ∀ K K', SkelLink L M T K K' →
      (K.vertex = C ∧ K'.vertex ≠ C) ∨ (K.vertex ≠ C ∧ K'.vertex = C))
    (hleaf : ∀ K₁ K₁' K₂ K₂', SkelLink L M T K₁ K₁' → SkelLink L M T K₂ K₂' →
      K₁.vertex = K₂.vertex → K₁.vertex ≠ C → K₁ = K₂ ∧ K₁' = K₂') :
    SkeletonForest L M T := by
  intro V ds h
  match ds, h with
  | [d], h =>
      rcases hC _ _ h.1 with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · exact h₂ (h.2.2.trans (h.2.1.symm.trans h₁))
      · exact h₁ (h.2.1.trans (h.2.2.symm.trans h₂))
  | d :: d' :: rest, h =>
      obtain ⟨hl, hv, hv', hne, htail⟩ := h
      obtain ⟨hl', -⟩ := htail.head
      by_cases hc : d.2.vertex = C
      · have hd1 : d.1.vertex ≠ C := by
          rcases hC _ _ hl with ⟨-, h₂⟩ | ⟨h₁, -⟩
          · exact absurd hc h₂
          · exact h₁
        have hd'2 : d'.2.vertex ≠ C := by
          rcases hC _ _ hl' with ⟨-, h₂⟩ | ⟨h₁, -⟩
          · exact h₂
          · exact absurd (hv'.trans hc) h₁
        cases rest with
        | nil =>
            have hend : d'.2.vertex = V := htail.2.2
            obtain ⟨e₁, e₂⟩ := hleaf _ _ _ _ hl'.symm hl (hend.trans hv.symm) hd'2
            exact hne (Prod.ext e₂ e₁)
        | cons d'' rest =>
            obtain ⟨-, -, hv'', hne', htail'⟩ := htail
            obtain ⟨hl'', -⟩ := htail'.head
            obtain ⟨e₁, e₂⟩ := hleaf _ _ _ _ hl'' hl'.symm hv'' (fun e => hd'2 (hv''.symm.trans e))
            exact hne' (Prod.ext e₁ e₂)
      · obtain ⟨e₁, e₂⟩ := hleaf _ _ _ _ hl' hl.symm hv' (fun e => hc (hv'.symm.trans e))
        exact hne (Prod.ext e₁ e₂)

/-- **A star-shaped skeleton is a tree** (support; ledger S0.H3c): a forest, by
`skeletonForest_of_star`, in which every vertex is the centre or next to it. -/
theorem skeletonTree_of_star (C : VertexLabel)
    (hC : ∀ K K', SkelLink L M T K K' →
      (K.vertex = C ∧ K'.vertex ≠ C) ∨ (K.vertex ≠ C ∧ K'.vertex = C))
    (hleaf : ∀ K₁ K₁' K₂ K₂', SkelLink L M T K₁ K₁' → SkelLink L M T K₂ K₂' →
      K₁.vertex = K₂.vertex → K₁.vertex ≠ C → K₁ = K₂ ∧ K₁' = K₂')
    (hV : ∀ V, SkelVertex L M T V → V = C ∨ SkelAdj L M T C V) : SkeletonTree L M T := by
  refine ⟨skeletonForest_of_star C hC hleaf, fun V W hV' hW' => ?_⟩
  have toC : ∀ V, SkelVertex L M T V → SkelJoined L M T C V := fun V hV' => by
    rcases hV V hV' with rfl | hadj
    · exact .refl _
    · exact .step hadj (.refl _)
  exact (toC V hV').symm.trans (toC W hW')

end StarSkeletons

/-! ## Labels of alternatives and of stars that are none -/

section Labels

variable {L : Location S} {M T : RawConstellation signature}

/-- **The key of a ray of an alternative of one split** (support; ledger S0.H3c). -/
theorem skelOf_iff_of_altIn {k p : Nat} {d : StableSite} (hd : AltIn L M T k d)
    (hu : ∀ d', AltIn L M T k d' → d' = d) {b : Bool} {ℓ : StableSite} {t : Term signature}
    (hr : (pairUnion M T).rayRef k p = some (LocalisedStellar.siteRay b ℓ t)) (K : SkelKey) :
    SkelOf L M T k p K ↔ K = .bundle (sideOf k) d ℓ b := by
  constructor
  · rintro (⟨d', hd', b', ℓ', t', hr', rfl⟩ | ⟨hn, -⟩)
    · rw [hr] at hr'
      obtain ⟨rfl, rfl, -⟩ := LocalisedStellar.siteRay_inj (Option.some.inj hr')
      rw [hu d' hd']
    · exact (hn ⟨d, hd⟩).elim
  · rintro rfl
    exact .inl ⟨d, hd, b, ℓ, t, hr, rfl⟩

/-- **The key of a ray of a star that is no alternative is the ray** (support; ledger S0.H3c). -/
theorem skelOf_iff_of_not_altIn {k p : Nat} (hn : ∀ d, ¬ AltIn L M T k d) (K : SkelKey) :
    SkelOf L M T k p K ↔ K = .ray k p := by
  constructor
  · rintro (⟨d, hd, -⟩ | ⟨-, rfl⟩)
    · exact (hn d hd).elim
    · rfl
  · rintro rfl
    exact .inr ⟨fun ⟨d, hd⟩ => hn d hd, rfl⟩

/-- **The label of an alternative of one split is its split** (support; ledger S0.psh). -/
theorem vertexLabelOf_iff_of_altIn {k : Nat} {d : StableSite} (hd : AltIn L M T k d)
    (hu : ∀ d', AltIn L M T k d' → d' = d) (lab : VertexLabel) :
    VertexLabelOf L M T k lab ↔ lab = .alt (sideOf k) d := by
  constructor
  · rintro (⟨d', hd', rfl⟩ | ⟨hn, -⟩)
    · rw [hu d' hd']
    · exact (hn ⟨d, hd⟩).elim
  · rintro rfl
    exact .inl ⟨d, hd, rfl⟩

/-- **The end label of a ray of a star that is no alternative is its position** (support; ledger
S0.psh). -/
theorem endLabelOf_iff_of_not_altIn {k p : Nat} (hn : ∀ d, ¬ AltIn L M T k d) (lab : EndLabel) :
    EndLabelOf L M T k p lab ↔ lab = .position p := by
  constructor
  · rintro (⟨⟨d, hd⟩, -⟩ | ⟨-, rfl⟩)
    · exact (hn d hd).elim
    · rfl
  · rintro rfl
    exact .inr ⟨fun ⟨d, hd⟩ => hn d hd, rfl⟩

end Labels

/-! ## Star-shaped diagrams -/

namespace LinkDiagram

variable {X : RawConstellation signature} {R : LinkRelation}

/-- **The diagram of a star with its links** (support; ledger S0.psh): the star `c` at vertex `0`,
and for each link `i`, from a ray of `c` to a ray of another star, that star at vertex `i + 1`, the
link its edge `i`. The links leave `c` by distinct rays. -/
def starOf (c : Nat) (hc : Occurs X c) {n : Nat} (link : Fin n → LinkEdge X R)
    (hs : ∀ i, (link i).source = c)
    (hinj : ∀ i j, (link i).left.index.val = (link j).left.index.val → i = j) :
    LinkDiagram X R where
  graph := ⟨n + 1, n, fun _ => ⟨0, Nat.succ_pos n⟩, fun i => ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩⟩
  map :=
    { vertex := fun v => if h : v.val = 0 then c else
        (link ⟨v.val - 1, by have : v.val < n + 1 := v.isLt; omega⟩).target
      vertexDefined := fun v => by
        split
        · exact hc
        · show (X _).isSome
          rw [(link _).right.found]
          rfl
      edge := link
      preservesSource := fun i => by
        show (link i).source = (if h : (0 : Nat) = 0 then c else _)
        rw [dite_eq_left rfl]
        exact hs i
      preservesTarget := fun i => by
        show (link i).target = (if h : i.val + 1 = 0 then c else _)
        rw [dite_eq_right (Nat.succ_ne_zero _)]
        rfl }
  connected := by
    refine ⟨Nat.succ_pos n, fun u v => ?_⟩
    have toZero : ∀ u : Fin (n + 1), FiniteMultigraph.Walk ⟨n + 1, n, fun _ => ⟨0, Nat.succ_pos n⟩,
        fun i => ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩⟩ u ⟨0, Nat.succ_pos n⟩ := fun u => by
      by_cases hu : u.val = 0
      · have : u = ⟨0, Nat.succ_pos n⟩ := Fin.ext hu
        subst this
        exact .refl _
      · exact .step ⟨u.val - 1, by have : u.val < n + 1 := u.isLt; show u.val - 1 < n; omega⟩
          (.inr ⟨Fin.ext (show u.val = u.val - 1 + 1 by omega), rfl⟩) (.refl _)
    exact (toZero u).trans (toZero v).symm
  rayInjective := fun e f b c h => by
    have hv := congrArg (fun p => p.vertex.val) h
    have hp := congrArg RayPort.position h
    cases b <;> cases c
    · exact ⟨hinj e f hp, rfl⟩
    · exact absurd hv (Nat.succ_ne_zero _).symm
    · exact absurd hv (Nat.succ_ne_zero _)
    · exact ⟨Fin.ext (Nat.succ.inj hv), rfl⟩

variable {c : Nat} {hc : Occurs X c} {n : Nat} {link : Fin n → LinkEdge X R}
  {hs : ∀ i, (link i).source = c}
  {hinj : ∀ i j, (link i).left.index.val = (link j).left.index.val → i = j}

/-- **The star's vertex** (support; ledger S0.psh). -/
theorem starOf_vertex_zero :
    (starOf c hc link hs hinj).map.vertex ⟨0, Nat.succ_pos n⟩ = c := rfl

/-- **The vertex of a link's far end** (support; ledger S0.psh). -/
theorem starOf_vertex_succ (i : Fin n) :
    (starOf c hc link hs hinj).map.vertex ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ =
      (link i).target := by
  show (if h : i.val + 1 = 0 then c else _) = _
  rw [dite_eq_right (Nat.succ_ne_zero _)]
  rfl

/-- **The near end of edge `i`**, at the star's vertex (support; ledger S0.psh). -/
theorem starOf_endPort_false (i : Fin n) :
    (starOf c hc link hs hinj).map.endPort i false =
      ⟨⟨0, Nat.succ_pos n⟩, (link i).left.index.val⟩ := rfl

/-- **The far end of edge `i`** (support; ledger S0.psh). -/
theorem starOf_endPort_true (i : Fin n) :
    (starOf c hc link hs hinj).map.endPort i true =
      ⟨⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩, (link i).right.index.val⟩ := rfl

/-- **A star diagram is correct when each link's equation holds** under a substitution for the
star and one for each far end (support; ledger S0.psh). -/
theorem starOf_correct (ξc : Nat → Term signature) (ξl : Fin n → Nat → Term signature)
    (h : ∀ i, Term.subst ξc (Term.underlying (link i).left.value) =
      Term.subst (ξl i) (Term.underlying (link i).right.value)) :
    (starOf c hc link hs hinj).Correct := by
  refine (starOf c hc link hs hinj).correct_of_solves
    (ξ := fun v => if hv : v.val = 0 then ξc else
      ξl ⟨v.val - 1, by have : v.val < n + 1 := v.isLt; omega⟩)
    fun i => ?_
  show Term.subst (if hv : (0 : Nat) = 0 then ξc else _) _ =
    Term.subst (if hv : i.val + 1 = 0 then ξc else _) _
  rw [dite_eq_left rfl, dite_eq_right (Nat.succ_ne_zero _)]
  exact h i

end LinkDiagram

/-- **A star diagram under `D_c` is saturated** (support; ledger S0.psh): every ray of the star with
a partner leaves by a link, and every ray with a partner of a far end is that link's. -/
theorem LinkDiagram.starOf_saturated {L : Location S} {X : RawConstellation signature} {c : Nat}
    {hc : Occurs X c} {n : Nat} {link : Fin n → LinkEdge X (DualC L)}
    {hs : ∀ i, (link i).source = c}
    {hinj : ∀ i j, (link i).left.index.val = (link j).left.index.val → i = j}
    (hcen : ∀ p, HasPartner L X c p → ∃ i, (link i).left.index.val = p)
    (hleaf : ∀ i p, HasPartner L X (link i).target p → p = (link i).right.index.val) :
    (starOf c hc link hs hinj).Saturated := by
  rintro ⟨v, pos⟩ hl
  rw [LinkDiagram.linkable_iff_hasPartner] at hl
  by_cases hv : v.val = 0
  · have hv' : v = ⟨0, Nat.succ_pos n⟩ := Fin.ext hv
    subst hv'
    obtain ⟨i, hi⟩ := hcen pos hl
    exact ⟨i, false, by rw [LinkDiagram.starOf_endPort_false, hi]⟩
  · have hv' : v = ⟨(v.val - 1) + 1, by have : v.val < n + 1 := v.isLt; omega⟩ :=
      Fin.ext (show v.val = v.val - 1 + 1 by omega)
    let i : Fin n := ⟨v.val - 1, by have : v.val < n + 1 := v.isLt; omega⟩
    have hvi : (starOf c hc link hs hinj).map.vertex v = (link i).target := by
      rw [hv']
      exact LinkDiagram.starOf_vertex_succ i
    rw [hvi] at hl
    refine ⟨i, true, ?_⟩
    rw [LinkDiagram.starOf_endPort_true, hleaf i pos hl, hv']

/-! ## Saturated diagrams, port by port -/

section Ports

variable {L : Location S} {X : RawConstellation signature}

/-- **In a saturated diagram, a ray with a partner ends an edge** (support; ledger S0.psh). -/
theorem LinkDiagram.used_of_hasPartner {δ : LinkDiagram X (DualC L)} (hsat : δ.Saturated)
    {v : Fin δ.graph.vertexCount} {p : Nat} (h : HasPartner L X (δ.map.vertex v) p) :
    ∃ e b, δ.map.endPort e b = ⟨v, p⟩ :=
  hsat ⟨v, p⟩ ((δ.linkable_iff_hasPartner ⟨v, p⟩).mpr h)

/-- **An edge end's ray is a partner of the edge's other end** (support; ledger S0.duality). -/
theorem LinkDiagram.partnerC_far {M T : RawConstellation signature}
    (δ : PairDiagram L M T) {e : Fin δ.graph.edgeCount} {b : Bool}
    {v : Fin δ.graph.vertexCount} {p : Nat} (h : δ.map.endPort e b = ⟨v, p⟩) :
    PartnerC L (pairUnion M T) (δ.map.vertex v) p
      (δ.map.vertex (δ.map.endPort e (!b)).vertex) (δ.map.endPort e (!b)).position := by
  have := δ.partnerC_endPort e b
  rw [h] at this
  exact this

end Ports

private theorem eq_not_of_xor_true {a c : Bool} (h : (a ^^ c) = true) : a = !c := by
  revert h
  cases a <;> cases c <;> decide

private theorem eq_of_xor_false {a c : Bool} (h : (a ^^ c) = false) : a = c := by
  revert h
  cases a <;> cases c <;> decide

private theorem eq_not_of_ne {a c : Bool} (h : ¬ a = c) : a = !c := by
  revert h
  cases a <;> cases c <;> decide

/-- **A diagram laid out as a star diagram has its trace shadow** (support; ledger S0.psh): if the
diagram has a vertex `m` and, for each link `i` of the star diagram, an edge `e i` from `m`, by the
link's ray, to a vertex `t i`, by the link's far ray, and nothing else, with the labels of `m` the
star's and those of `t i` the far star's, then the two are shadow-isomorphic. The bijections come
from the layout, with no choice (`exists_indexBijection`). -/
theorem shadowEquiv_starOf {L : Location S} {M T : RawConstellation signature} {c : Nat}
    {hc : Occurs (pairUnion M T) c} {n : Nat} {link : Fin n → LinkEdge (pairUnion M T) (DualC L)}
    {hs : ∀ i, (link i).source = c}
    {hinj : ∀ i j, (link i).left.index.val = (link j).left.index.val → i = j}
    (δ : PairDiagram L M T) (m : Fin δ.graph.vertexCount) (t : Fin n → Fin δ.graph.vertexCount)
    (e : Fin n → Fin δ.graph.edgeCount) (b : Fin n → Bool)
    (hnear : ∀ i, δ.map.endPort (e i) (b i) = ⟨m, (link i).left.index.val⟩)
    (hfar : ∀ i, δ.map.endPort (e i) (!b i) = ⟨t i, (link i).right.index.val⟩)
    (hv : ∀ v, v = m ∨ ∃ i, v = t i) (he : ∀ f, ∃ i, f = e i)
    (hmt : ∀ i, m ≠ t i) (ht : ∀ i j, t i = t j → i = j)
    (hlabm : ∀ lab, VertexLabelOf L M T (δ.map.vertex m) lab ↔ VertexLabelOf L M T c lab)
    (hlabt : ∀ i lab, VertexLabelOf L M T (δ.map.vertex (t i)) lab ↔
      VertexLabelOf L M T (link i).target lab)
    (hendm : ∀ i lab, EndLabelOf L M T (δ.map.vertex m) (link i).left.index.val lab ↔
      EndLabelOf L M T c (link i).left.index.val lab)
    (hendt : ∀ i lab, EndLabelOf L M T (δ.map.vertex (t i)) (link i).right.index.val lab ↔
      EndLabelOf L M T (link i).target (link i).right.index.val lab) :
    ShadowEquiv L M T δ (LinkDiagram.starOf c hc link hs hinj) := by
  have he_inj : ∀ i j, e i = e j → i = j := by
    intro i j hij
    by_cases hb : b i = b j
    · have h₁ := hnear i
      rw [hij, hb, hnear j] at h₁
      exact hinj i j (congrArg RayPort.position h₁).symm
    · have h₁ := hnear i
      rw [hij, eq_not_of_ne hb, hfar j] at h₁
      exact absurd (congrArg RayPort.vertex h₁) (hmt j).symm
  obtain ⟨ev, hev⟩ := exists_indexBijection
    (R := fun (v : Fin δ.graph.vertexCount)
      (w : Fin (LinkDiagram.starOf c hc link hs hinj).graph.vertexCount) =>
      (v = m ∧ w.val = 0) ∨ ∃ i : Fin n, v = t i ∧ w.val = i.val + 1)
    (fun v => by
      rcases hv v with rfl | ⟨i, rfl⟩
      · exact ⟨⟨0, Nat.succ_pos n⟩, .inl ⟨rfl, rfl⟩⟩
      · exact ⟨⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩, .inr ⟨i, rfl, rfl⟩⟩)
    (fun w => by
      by_cases hw : w.val = 0
      · exact ⟨m, .inl ⟨rfl, hw⟩⟩
      · exact ⟨t ⟨w.val - 1, by have : w.val < n + 1 := w.isLt; omega⟩,
          .inr ⟨_, rfl, show w.val = w.val - 1 + 1 by omega⟩⟩)
    (fun v w w' h h' => by
      rcases h with ⟨rfl, hw⟩ | ⟨i, rfl, hw⟩ <;> rcases h' with ⟨h₁, hw'⟩ | ⟨j, h₁, hw'⟩
      · exact Fin.ext (hw.trans hw'.symm)
      · exact absurd h₁ (hmt j)
      · exact absurd h₁.symm (hmt i)
      · cases ht i j h₁
        exact Fin.ext (hw.trans hw'.symm))
    (fun v v' w h h' => by
      rcases h with ⟨rfl, hw⟩ | ⟨i, rfl, hw⟩ <;> rcases h' with ⟨rfl, hw'⟩ | ⟨j, rfl, hw'⟩
      · rfl
      · exfalso; omega
      · exfalso; omega
      · have : i = j := Fin.ext (by omega)
        rw [this])
  obtain ⟨ee, hee⟩ := exists_indexBijection
    (R := fun (f : Fin δ.graph.edgeCount)
      (i : Fin (LinkDiagram.starOf c hc link hs hinj).graph.edgeCount) => f = e i)
    (fun f => let ⟨i, hi⟩ := he f; ⟨i, hi⟩) (fun i => ⟨e i, rfl⟩)
    (fun _ i j h h' => he_inj i j (h.symm.trans h'))
    (fun _ _ _ h h' => h.trans h'.symm)
  have hvm : ev.forward m = ⟨0, Nat.succ_pos n⟩ := by
    rcases hev m with ⟨-, hw⟩ | ⟨i, hi, -⟩
    · exact Fin.ext hw
    · exact absurd hi (hmt i)
  have hvt : ∀ i : Fin n, ev.forward (t i) =
      (⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ :
        Fin (LinkDiagram.starOf c hc link hs hinj).graph.vertexCount) := fun i => by
    rcases hev (t i) with ⟨hm, -⟩ | ⟨j, hj, hw⟩
    · exact absurd hm.symm (hmt i)
    · cases ht i j hj
      exact Fin.ext hw
  refine ⟨{ vertex := ev, edge := ee, vertexLabel := fun v lab => ?_, edgeEnds := fun f => ?_ }⟩
  · rcases hv v with rfl | ⟨i, rfl⟩
    · rw [hvm]
      exact hlabm lab
    · rw [hvt i, LinkDiagram.starOf_vertex_succ]
      exact hlabt i lab
  · obtain ⟨i, rfl⟩ := he f
    have hfi : ee.forward (e i) =
        (i : Fin (LinkDiagram.starOf c hc link hs hinj).graph.edgeCount) :=
      he_inj _ _ (hee (e i)).symm
    refine ⟨b i, fun b' => ?_⟩
    rw [hfi]
    rcases Bool.eq_false_or_eq_true (b' ^^ b i) with h | h
    · have hb' : b' = !b i := eq_not_of_xor_true h
      rw [h, hb', hfar i, LinkDiagram.starOf_endPort_true]
      refine ⟨hvt i, fun lab => ?_⟩
      show EndLabelOf L M T (δ.map.vertex (t i)) _ lab ↔
        EndLabelOf L M T ((LinkDiagram.starOf c hc link hs hinj).map.vertex
          ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) _ lab
      rw [LinkDiagram.starOf_vertex_succ]
      exact hendt i lab
    · have hb' : b' = b i := eq_of_xor_false h
      rw [h, hb', hnear i, LinkDiagram.starOf_endPort_false]
      exact ⟨hvm, fun lab => hendm i lab⟩

/-! ## Concrete pairs, by their ray tables -/

namespace Fixtures

/-- **The rays of one star, as `(star, position, ray)`** (support; ledger S0.psh), from position
`p`. -/
def rowTable (k : Nat) : Nat → List (Term signature) → List (Nat × Nat × Term signature)
  | _, [] => []
  | p, r :: rs => (k, p, r) :: rowTable k (p + 1) rs

/-- **The rays of one side of a pair, as `(star, position, ray)`** (support; ledger S0.psh): its
stars at `k`, `k + 2`, …, as in `M ⊎ T`. -/
def sideTable : Nat → List (List (Term signature)) → List (Nat × Nat × Term signature)
  | _, [] => []
  | k, s :: ss => rowTable k 0 s ++ sideTable (k + 2) ss

/-- **The ray table of `M ⊎ T`** (support; ledger S0.psh): the member's stars at even indices, the
test's at odd ones. -/
def pairTable (lM lT : List (List (Term signature))) : List (Nat × Nat × Term signature) :=
  sideTable 0 lM ++ sideTable 1 lT

theorem mem_rowTable {k p k' p' : Nat} {x : Term signature} :
    ∀ {l : List (Term signature)}, (k', p', x) ∈ rowTable k p l ↔
      k' = k ∧ p ≤ p' ∧ l[p' - p]? = some x
  | [] => by simp [rowTable]
  | r :: rs => by
      rw [rowTable, List.mem_cons, mem_rowTable]
      constructor
      · rintro (h | ⟨rfl, h₁, h₂⟩)
        · simp only [Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          simp
        · refine ⟨rfl, by omega, ?_⟩
          rw [show p' - p = (p' - (p + 1)) + 1 by omega]
          simpa using h₂
      · rintro ⟨rfl, h₁, h₂⟩
        rcases Nat.lt_or_ge p p' with h | h
        · refine .inr ⟨rfl, h, ?_⟩
          rw [show p' - p = (p' - (p + 1)) + 1 by omega] at h₂
          simpa using h₂
        · have : p' = p := by omega
          subst this
          simp at h₂
          exact .inl (by rw [h₂])

theorem mem_sideTable {k' p' : Nat} {x : Term signature} :
    ∀ {k : Nat} {ls : List (List (Term signature))}, (k', p', x) ∈ sideTable k ls ↔
      ∃ i, k' = k + 2 * i ∧ ∃ s, ls[i]? = some s ∧ s[p']? = some x
  | _, [] => by simp [sideTable]
  | k, s :: ss => by
      rw [sideTable, List.mem_append, mem_rowTable, mem_sideTable]
      constructor
      · rintro (⟨rfl, -, h⟩ | ⟨i, rfl, s', hs, hx⟩)
        · exact ⟨0, rfl, s, rfl, by simpa using h⟩
        · exact ⟨i + 1, by omega, s', by simpa using hs, hx⟩
      · rintro ⟨i, rfl, s', hs, hx⟩
        cases i with
        | zero =>
            simp at hs
            subst hs
            exact .inl ⟨rfl, Nat.zero_le _, by simpa using hx⟩
        | succ i => exact .inr ⟨i, by omega, s', by simpa using hs, hx⟩

/-- **The rays of a constellation given by its stars' lists** (support; ledger S0.psh). -/
theorem rayRef_stars (l : List (List (Term signature))) (k p : Nat) :
    (stars l).rayRef k p = (l[k]?).bind fun s => s[p]? := by
  unfold stars RawConstellation.rayRef RawConstellation.ofList
  rw [List.getElem?_map]
  cases l[k]? with
  | none => rfl
  | some s =>
      simp only [Option.map_some, Option.bind_some, listStar]
      by_cases h : p < s.length
      · simp [h]
      · simp [h]

/-- **The rays of `M ⊎ T` are its table's** (support; ledger S0.psh). -/
theorem rayRef_pair_iff {lM lT : List (List (Term signature))} {k p : Nat} {x : Term signature} :
    (pairUnion (stars lM) (stars lT)).rayRef k p = some x ↔ (k, p, x) ∈ pairTable lM lT := by
  rw [rayRef_pairUnion, pairTable, List.mem_append, mem_sideTable, mem_sideTable]
  by_cases hk : k % 2 = 0
  · rw [ite_eq_left hk, rayRef_stars, Option.bind_eq_some_iff]
    constructor
    · rintro ⟨s, hs, hx⟩
      exact .inl ⟨k / 2, by omega, s, hs, hx⟩
    · rintro (⟨i, rfl, s, hs, hx⟩ | ⟨i, h, -⟩)
      · exact ⟨s, by simpa using hs, hx⟩
      · exfalso; omega
  · rw [ite_eq_right hk, rayRef_stars, Option.bind_eq_some_iff]
    constructor
    · rintro ⟨s, hs, hx⟩
      exact .inr ⟨k / 2, by omega, s, hs, hx⟩
    · rintro (⟨i, h, -⟩ | ⟨i, rfl, s, hs, hx⟩)
      · exfalso; omega
      · exact ⟨s, by rw [show (1 + 2 * i) / 2 = i by omega]; exact hs, hx⟩

/-- **The stars of `M ⊎ T`** (support; ledger S0.psh). -/
theorem occurs_pair_iff {lM lT : List (List (Term signature))} {k : Nat} :
    Occurs (pairUnion (stars lM) (stars lT)) k ↔
      (k % 2 = 0 ∧ k / 2 < lM.length) ∨ (k % 2 = 1 ∧ k / 2 < lT.length) := by
  unfold Occurs pairUnion RawConstellation.disjointUnion stars
  by_cases hk : k % 2 = 0
  · rw [ite_eq_left hk, RawConstellation.ofList_isSome_iff, List.length_map]
    constructor
    · exact fun h => .inl ⟨hk, h⟩
    · rintro (⟨-, h⟩ | ⟨h, -⟩)
      · exact h
      · exfalso; omega
  · rw [ite_eq_right hk, RawConstellation.ofList_isSome_iff, List.length_map]
    constructor
    · exact fun h => .inr ⟨by omega, h⟩
    · rintro (⟨h, -⟩ | ⟨-, h⟩)
      · exfalso; omega
      · exact h

/-- **The alternatives of `M ⊎ T`, read off its table** (support; ledger S0.H3c): a star holding a
`+` ray at a case-typed site, which another star of its side holds too. -/
theorem altIn_pair_iff {L : Location S} {lM lT : List (List (Term signature))} {k : Nat}
    {d : StableSite} :
    AltIn L (stars lM) (stars lT) k d ↔ L.IsCaseTyped d ∧
      (∃ p t, (k, p, LocalisedStellar.siteRay true d t) ∈ pairTable lM lT) ∧
      ∃ k' p t, k' ≠ k ∧ k' % 2 = k % 2 ∧
        (k', p, LocalisedStellar.siteRay true d t) ∈ pairTable lM lT := by
  simp only [← rayRef_pair_iff]
  unfold AltIn IsAlternative HoldsPlusAt
  constructor
  · rintro (⟨h0, hc, ⟨p, t, hp⟩, i', hi', p', t', hp'⟩ |
      ⟨h1, hc, ⟨p, t, hp⟩, i', hi', p', t', hp'⟩)
    · refine ⟨hc, ⟨p, t, ?_⟩, 2 * i', p', t', by omega, by omega, ?_⟩
      · rw [rayRef_pairUnion, ite_eq_left h0]
        exact hp
      · rw [rayRef_pairUnion, ite_eq_left (by omega), show 2 * i' / 2 = i' by omega]
        exact hp'
    · refine ⟨hc, ⟨p, t, ?_⟩, 2 * i' + 1, p', t', by omega, by omega, ?_⟩
      · rw [rayRef_pairUnion, ite_eq_right (by omega)]
        exact hp
      · rw [rayRef_pairUnion, ite_eq_right (by omega), show (2 * i' + 1) / 2 = i' by omega]
        exact hp'
  · rintro ⟨hc, ⟨p, t, hp⟩, k', p', t', hne, hmod, hp'⟩
    rw [rayRef_pairUnion] at hp hp'
    rcases Nat.mod_two_eq_zero_or_one k with h0 | h1
    · rw [ite_eq_left h0] at hp
      rw [ite_eq_left (by omega)] at hp'
      exact .inl ⟨h0, hc, ⟨p, t, hp⟩, k' / 2, by omega, p', t', hp'⟩
    · rw [ite_eq_right (by omega)] at hp
      rw [ite_eq_right (by omega)] at hp'
      exact .inr ⟨h1, hc, ⟨p, t, hp⟩, k' / 2, by omega, p', t', hp'⟩

/-- **A constellation given by its stars' lists has finite support** (support; ledger
S0.universe). -/
theorem supportBelow_stars (l : List (List (Term signature))) :
    (stars l).SupportBelow l.length := fun i hi => by
  have := RawConstellation.ofList_isSome_iff.mp hi
  simpa using this

/-- **A constellation given by its stars' lists is typed when each star is** (support; ledger
S0.universe). -/
theorem typed_stars {L : Location S} {l : List (List (Term signature))}
    (h : ∀ s ∈ l, ∃ Γ : SortCtx S, ∀ r ∈ s, RayTyped S L Γ r) : Typed S L (stars l) := by
  intro k s hs
  change (l.map listStar)[k]? = some s at hs
  rw [List.getElem?_map, Option.map_eq_some_iff] at hs
  obtain ⟨s₀, hs₀, rfl⟩ := hs
  obtain ⟨Γ, hΓ⟩ := h s₀ (List.mem_of_getElem? hs₀)
  exact ⟨Γ, fun i => hΓ _ (List.getElem_mem _)⟩

/-- **The stars of a constellation given by lists are list stars** (support; ledger S0.psh). -/
theorem stars_eq_some {l : List (List (Term signature))} {k : Nat} {s : RawStar signature}
    (h : stars l k = some s) : ∃ r, l[k]? = some r ∧ s = listStar r := by
  change (l.map listStar)[k]? = some s at h
  rw [List.getElem?_map, Option.map_eq_some_iff] at h
  obtain ⟨r, hr, rfl⟩ := h
  exact ⟨r, hr, rfl⟩

/-- **Two rays with the same signed site, or both not site rays** (support; ledger S0.H3c): what the
even split compares, position by position. -/
def SameSignedSite (r r' : Term signature) : Prop :=
  ∀ b ℓ, (∃ t, r = LocalisedStellar.siteRay b ℓ t) ↔ (∃ t, r' = LocalisedStellar.siteRay b ℓ t)

/-- **Two site rays at one signed site have the same signed site** (support; ledger S0.H3c). -/
theorem sameSignedSite_siteRay {b : Bool} {ℓ : StableSite} {t t' : Term signature} :
    SameSignedSite (LocalisedStellar.siteRay b ℓ t) (LocalisedStellar.siteRay b ℓ t') :=
  fun _ _ => ⟨fun ⟨_, h⟩ => ⟨t', by rw [← (LocalisedStellar.siteRay_inj h).1,
      ← (LocalisedStellar.siteRay_inj h).2.1]⟩,
    fun ⟨_, h⟩ => ⟨t, by rw [← (LocalisedStellar.siteRay_inj h).1,
      ← (LocalisedStellar.siteRay_inj h).2.1]⟩⟩

/-- **Two lists of rays with the same signed sites, position by position** (support; ledger
S0.H3c). -/
def SameSignedSites : List (Term signature) → List (Term signature) → Prop
  | [], [] => True
  | r :: l, r' :: l' => SameSignedSite r r' ∧ SameSignedSites l l'
  | _, _ => False

private theorem sameSignedSites_length :
    ∀ {l l' : List (Term signature)}, SameSignedSites l l' → l'.length = l.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => congrArg (· + 1) (sameSignedSites_length h.2)

private theorem sameSignedSites_getElem? :
    ∀ {l l' : List (Term signature)}, SameSignedSites l l' → ∀ (p : Nat) (r r' : Term signature),
      l[p]? = some r → l'[p]? = some r' → SameSignedSite r r'
  | [], _, _, _, _, _, h, _ => by simp at h
  | _ :: _, [], h, _, _, _, _, _ => h.elim
  | _ :: _, _ :: _, h, 0, _, _, hr, hr' => by
      obtain rfl := (Option.some.inj hr)
      obtain rfl := (Option.some.inj hr')
      exact h.1
  | _ :: _, _ :: _, h, p + 1, _, _, hr, hr' => sameSignedSites_getElem? h.2 p _ _ hr hr'

/-- **Two list stars with the same signed sites, position by position, have even profiles**
(support; ledger S0.H3c): the identity of positions is the bijection of their site rays. -/
theorem evenProfiles_listStar {l l' : List (Term signature)}
    (h : SameSignedSites l l') : EvenProfiles (listStar l) (listStar l') := by
  have hlen := sameSignedSites_length h
  have key : ∀ (p : Fin (listStar l).1) (p' : Fin (listStar l').1), p.val = p'.val → ∀ b ℓ,
      SiteRayAt (listStar l) p b ℓ ↔ SiteRayAt (listStar l') p' b ℓ := by
    intro p p' hp b ℓ
    exact sameSignedSites_getElem? h p.val _ _ (List.getElem?_eq_getElem p.isLt)
      (hp ▸ List.getElem?_eq_getElem p'.isLt) b ℓ
  refine ⟨⟨fun q => ⟨⟨q.1.val, Nat.lt_of_lt_of_eq q.1.isLt hlen.symm⟩, ?_⟩,
    fun q => ⟨⟨q.1.val, Nat.lt_of_lt_of_eq q.1.isLt hlen⟩, ?_⟩,
    fun q => rfl, fun q => rfl⟩, fun q b ℓ => key _ _ rfl b ℓ⟩
  · obtain ⟨b, ℓ, h'⟩ := q.2
    exact ⟨b, ℓ, (key _ _ rfl b ℓ).mp h'⟩
  · obtain ⟨b, ℓ, h'⟩ := q.2
    exact ⟨b, ℓ, (key _ _ rfl b ℓ).mpr h'⟩

/-- **A site ray at a case-typed site, its payload of the site's sort, is typed** (support; ledger
S0.universe). -/
theorem rayTyped_siteRay_of_sort {L : Location S} {Γ : SortCtx S} {b : Bool} {ℓ : StableSite}
    {τ : CaseSort S.Base} {t : Term signature} (hs : L.sites ℓ) (hτ : L.sortAt ℓ = some τ)
    (ht : InT S Γ τ t) : RayTyped S L Γ (LocalisedStellar.siteRay b ℓ t) :=
  .inl ⟨b, ℓ, t, rfl, hs, .inl ⟨τ, hτ, ht⟩⟩

/-- **A site ray at an R00 site, its payload an R00 payload, is typed** (support; ledger
S0.universe). -/
theorem rayTyped_siteRay_of_r00 {L : Location S} {Γ : SortCtx S} {b : Bool} {ℓ : StableSite}
    {t : Term signature} (hs : L.sites ℓ) (hn : L.sortAt ℓ = none) (ht : R00Payload S Γ t) :
    RayTyped S L Γ (LocalisedStellar.siteRay b ℓ t) :=
  .inl ⟨b, ℓ, t, rfl, hs, .inr ⟨hn, ht⟩⟩

/-- **A ground plain payload with no generated constructor is an R00 payload** (support; ledger
S0.universe). -/
theorem r00Payload_of_ground {Γ : SortCtx S} {t : Term signature} (hp : PlainTerm t)
    (hg : Term.Ground t) (hn : NoGenCtor t) : R00Payload S Γ t :=
  ⟨hp, fun x hx => absurd hx (Term.ground_iff_forall_not_hasVar.mp hg x), hn⟩

/-! ### Payloads -/

theorem ground_hatA : Term.Ground hatA := fun _ => ground_branchTerm _
theorem ground_hatB : Term.Ground hatB := fun _ => ground_branchTerm _
theorem ground_hatU : Term.Ground hatU := fun _ => ground_branchTerm _
theorem plainTerm_hatA : PlainTerm hatA := plainTerm_ctorTerm (plainTerm_branchTerm _)
theorem plainTerm_hatB : PlainTerm hatB := plainTerm_ctorTerm (plainTerm_branchTerm _)
theorem plainTerm_hatU : PlainTerm hatU := plainTerm_ctorTerm (plainTerm_branchTerm _)
theorem noGenCtor_hatA : NoGenCtor hatA :=
  ⟨fun ⟨g, hg⟩ => GenCtor.symbol_ne_baseSymbol g _ hg, fun _ => noGenCtor_branchTerm _⟩
theorem noGenCtor_hatB : NoGenCtor hatB :=
  ⟨fun ⟨g, hg⟩ => GenCtor.symbol_ne_baseSymbol g _ hg, fun _ => noGenCtor_branchTerm _⟩

/-- **`â` and `b̂` are distinct** (calibration; ledger L.encoding). -/
theorem hatA_ne_hatB : hatA ≠ hatB := by
  intro h
  unfold hatA hatB baseTerm ctorTerm at h
  injection h with h₁
  injection h₁ with h₂
  exact absurd h₂ (by decide)

/-- **`l` and `r` are distinct** (calibration; ledger S0.duality). -/
theorem lTerm_ne_rTerm : lTerm ≠ rTerm := by
  intro h
  unfold lTerm rTerm branchTerm at h
  injection h with h₁
  injection h₁ with h₂
  exact absurd h₂ (by decide)

/-- **`â` and `b̂` do not unify** (calibration; ledger S0.H3c). -/
theorem not_unifiable_hatA_hatB : ¬ LocalisedStellar.Unifiable hatA hatB := fun h =>
  hatA_ne_hatB ((unifiable_iff_eq_of_ground ground_hatA ground_hatB).mp h)

/-- **`b̂` and `â` do not unify** (calibration; ledger S0.H3c). -/
theorem not_unifiable_hatB_hatA : ¬ LocalisedStellar.Unifiable hatB hatA := fun h =>
  not_unifiable_hatA_hatB h.symm

/-- **`l` and `r` do not unify** (calibration; ledger S0.duality). -/
theorem not_unifiable_l_r : ¬ LocalisedStellar.Unifiable lTerm rTerm := fun h =>
  lTerm_ne_rTerm ((unifiable_iff_eq_of_ground (ground_branchTerm _) (ground_branchTerm _)).mp h)

/-- **`r` and `l` do not unify** (calibration; ledger S0.duality). -/
theorem not_unifiable_r_l : ¬ LocalisedStellar.Unifiable rTerm lTerm := fun h =>
  not_unifiable_l_r h.symm

/-- **`(n, [])` is `(m, [])` iff `n = m`** (calibration; ledger S0.interface). -/
theorem rootSite_eq_iff {m n : Nat} : rootSite m = rootSite n ↔ m = n := by
  unfold rootSite
  simp

/-! ### `locMult`, the location `{(0, []) : B, (1, []) : B, (2, [])}` -/

theorem locMult_sites_zero : locMult.sites (rootSite 0) := .inl rfl
theorem locMult_sites_one : locMult.sites (rootSite 1) := .inr (.inl rfl)
theorem locMult_sites_two : locMult.sites (rootSite 2) := .inr (.inr rfl)
theorem locMult_caseTyped_zero : locMult.IsCaseTyped (rootSite 0) := ⟨sortB, .inl rfl, rfl⟩
theorem locMult_caseTyped_one : locMult.IsCaseTyped (rootSite 1) := ⟨sortB, .inr (.inl rfl), rfl⟩
theorem locMult_not_caseTyped_two : ¬ locMult.IsCaseTyped (rootSite 2) := by
  rintro ⟨τ, -, hτ⟩
  cases hτ

/-! ## CE1: replication over a tree skeleton (record 7295017810 §1) -/

/-- **CE1's member's rays**: `[+d(â), −y(l), −y(r)] ⊎ [+d(b̂), −y(l), −y(r)]` (calibration; ledger
S0.H3c; record 7295017810 §1), with `d = (0, [])` and `y = (2, [])`. -/
def ce1MemberRays : List (List (Term signature)) :=
  [[plusRay (rootSite 0) hatA, minusRay (rootSite 2) lTerm, minusRay (rootSite 2) rTerm],
    [plusRay (rootSite 0) hatB, minusRay (rootSite 2) lTerm, minusRay (rootSite 2) rTerm]]

/-- **CE1's test's rays**: `[+d′(â), +y(l)] ⊎ [+d′(b̂), +y(r)]` (calibration; ledger S0.H3c; record
7295017810 §1), with `d′ = (1, [])`. -/
def ce1TestRays : List (List (Term signature)) :=
  [[plusRay (rootSite 1) hatA, plusRay (rootSite 2) lTerm],
    [plusRay (rootSite 1) hatB, plusRay (rootSite 2) rTerm]]

/-- **CE1's member** (calibration; ledger S0.H3c; record 7295017810 §1): a split at `d`, each
alternative with two rays at `(y, −)`. -/
def ce1Member : RawConstellation signature := stars ce1MemberRays

/-- **CE1's test** (calibration; ledger S0.H3c; record 7295017810 §1): a split at `d′`, whose
alternatives face the member's two `−y` rays one each. -/
def ce1Test : RawConstellation signature := stars ce1TestRays

/-- **The rays of CE1's union** (calibration; ledger S0.psh). -/
theorem ce1_rayRef {k p : Nat} {x : Term signature}
    (h : (pairUnion ce1Member ce1Test).rayRef k p = some x) :
    (k = 0 ∧ p = 0 ∧ x = plusRay (rootSite 0) hatA) ∨
    (k = 0 ∧ p = 1 ∧ x = minusRay (rootSite 2) lTerm) ∨
    (k = 0 ∧ p = 2 ∧ x = minusRay (rootSite 2) rTerm) ∨
    (k = 2 ∧ p = 0 ∧ x = plusRay (rootSite 0) hatB) ∨
    (k = 2 ∧ p = 1 ∧ x = minusRay (rootSite 2) lTerm) ∨
    (k = 2 ∧ p = 2 ∧ x = minusRay (rootSite 2) rTerm) ∨
    (k = 1 ∧ p = 0 ∧ x = plusRay (rootSite 1) hatA) ∨
    (k = 1 ∧ p = 1 ∧ x = plusRay (rootSite 2) lTerm) ∨
    (k = 3 ∧ p = 0 ∧ x = plusRay (rootSite 1) hatB) ∨
    (k = 3 ∧ p = 1 ∧ x = plusRay (rootSite 2) rTerm) := by
  rw [ce1Member, ce1Test, rayRef_pair_iff] at h
  simpa only [ce1MemberRays, ce1TestRays, pairTable, sideTable, rowTable, List.cons_append,
    List.nil_append, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false, Nat.reduceAdd]
    using h

/-- **The partners of CE1's union** (calibration; ledger S0.duality): each `−y` ray of a member
alternative and the test's `+y` ray with its payload. -/
theorem ce1_partnerC {k p j q : Nat}
    (h : PartnerC locMult (pairUnion ce1Member ce1Test) k p j q) :
    (k = 0 ∧ p = 1 ∧ j = 1 ∧ q = 1) ∨ (k = 2 ∧ p = 1 ∧ j = 1 ∧ q = 1) ∨
    (k = 0 ∧ p = 2 ∧ j = 3 ∧ q = 1) ∨ (k = 2 ∧ p = 2 ∧ j = 3 ∧ q = 1) ∨
    (k = 1 ∧ p = 1 ∧ j = 0 ∧ q = 1) ∨ (k = 1 ∧ p = 1 ∧ j = 2 ∧ q = 1) ∨
    (k = 3 ∧ p = 1 ∧ j = 0 ∧ q = 2) ∨ (k = 3 ∧ p = 1 ∧ j = 2 ∧ q = 2) := by
  obtain ⟨x, y, hx, hy, hd⟩ := h
  rcases ce1_rayRef hx with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ <;>
  rcases ce1_rayRef hy with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ <;>
  simp_all [dualC_siteRay_iff, rootSite_eq_iff, locMult_not_caseTyped_two, not_unifiable_l_r,
    not_unifiable_r_l]

/-- **A partner of CE1** (calibration; ledger S0.duality): `−y(l)` of an alternative and `+y(l)`. -/
theorem ce1_partnerC_l {k : Nat} (hk : k = 0 ∨ k = 2) :
    PartnerC locMult (pairUnion ce1Member ce1Test) k 1 1 1 := by
  rcases hk with rfl | rfl <;>
  exact ⟨_, _, rfl, rfl, dualC_siteRay_iff.mpr ⟨rfl, rfl, plainTerm_branchTerm _,
    plainTerm_branchTerm _, .inr (unifiable_refl _)⟩⟩

/-- **A partner of CE1** (calibration; ledger S0.duality): `−y(r)` of an alternative and `+y(r)`. -/
theorem ce1_partnerC_r {k : Nat} (hk : k = 0 ∨ k = 2) :
    PartnerC locMult (pairUnion ce1Member ce1Test) k 2 3 1 := by
  rcases hk with rfl | rfl <;>
  exact ⟨_, _, rfl, rfl, dualC_siteRay_iff.mpr ⟨rfl, rfl, plainTerm_branchTerm _,
    plainTerm_branchTerm _, .inr (unifiable_refl _)⟩⟩

/-- **The alternatives of CE1** (calibration; ledger S0.H3c): the member's stars, of its split at
`d`, and the test's, of its split at `d′`. -/
theorem ce1_altIn {k : Nat} {d : StableSite} :
    AltIn locMult ce1Member ce1Test k d ↔
      ((k = 0 ∨ k = 2) ∧ d = rootSite 0) ∨ ((k = 1 ∨ k = 3) ∧ d = rootSite 1) := by
  rw [ce1Member, ce1Test, altIn_pair_iff]
  constructor
  · rintro ⟨hc, ⟨p, t, h⟩, -⟩
    rcases ce1_rayRef (rayRef_pair_iff.mpr h) with ⟨rfl, -, he⟩ | ⟨rfl, -, he⟩ | ⟨rfl, -, he⟩ |
      ⟨rfl, -, he⟩ | ⟨rfl, -, he⟩ | ⟨rfl, -, he⟩ | ⟨rfl, -, he⟩ | ⟨rfl, -, he⟩ | ⟨rfl, -, he⟩ |
      ⟨rfl, -, he⟩ <;>
    obtain ⟨hb, rfl, -⟩ := LocalisedStellar.siteRay_inj he <;>
    first | exact absurd hb (by decide) | exact absurd hc locMult_not_caseTyped_two | simp
  · rintro (⟨hk, rfl⟩ | ⟨hk, rfl⟩)
    · refine ⟨locMult_caseTyped_zero, ?_, ?_⟩ <;> rcases hk with rfl | rfl
      · exact ⟨0, hatA, rayRef_pair_iff.mp rfl⟩
      · exact ⟨0, hatB, rayRef_pair_iff.mp rfl⟩
      · exact ⟨2, 0, hatB, by decide, by decide, rayRef_pair_iff.mp rfl⟩
      · exact ⟨0, 0, hatA, by decide, by decide, rayRef_pair_iff.mp rfl⟩
    · refine ⟨locMult_caseTyped_one, ?_, ?_⟩ <;> rcases hk with rfl | rfl
      · exact ⟨0, hatA, rayRef_pair_iff.mp rfl⟩
      · exact ⟨0, hatB, rayRef_pair_iff.mp rfl⟩
      · exact ⟨3, 0, hatB, by decide, by decide, rayRef_pair_iff.mp rfl⟩
      · exact ⟨1, 0, hatA, by decide, by decide, rayRef_pair_iff.mp rfl⟩

/-- **Each star of CE1 is an alternative of one split** (calibration; ledger S0.H3c). -/
theorem ce1_altIn_unique {k : Nat} {d d' : StableSite} (h : AltIn locMult ce1Member ce1Test k d)
    (h' : AltIn locMult ce1Member ce1Test k d') : d' = d := by
  rcases ce1_altIn.mp h with ⟨hk, rfl⟩ | ⟨hk, rfl⟩ <;>
    rcases ce1_altIn.mp h' with ⟨hk', rfl⟩ | ⟨hk', rfl⟩ <;> first | rfl | (exfalso; omega)

/-- **The key of a `−y` ray of CE1's member: the bundle `(member, d, y, −)`** (calibration; ledger
S0.H3c). -/
theorem ce1_skelOf_member {k p : Nat} (hk : k = 0 ∨ k = 2) (hp : p = 1 ∨ p = 2) (K : SkelKey) :
    SkelOf locMult ce1Member ce1Test k p K ↔
      K = .bundle false (rootSite 0) (rootSite 2) false := by
  have hd : AltIn locMult ce1Member ce1Test k (rootSite 0) := ce1_altIn.mpr (.inl ⟨hk, rfl⟩)
  have hside : sideOf k = false := by rcases hk with rfl | rfl <;> rfl
  obtain ⟨t, hr⟩ : ∃ t, (pairUnion ce1Member ce1Test).rayRef k p =
      some (LocalisedStellar.siteRay false (rootSite 2) t) := by
    rcases hk with rfl | rfl <;> rcases hp with rfl | rfl <;> exact ⟨_, rfl⟩
  rw [skelOf_iff_of_altIn hd (fun d' h' => ce1_altIn_unique hd h') hr, hside]

/-- **The key of a `+y` ray of CE1's test: the bundle `(test, d′, y, +)`** (calibration; ledger
S0.H3c). -/
theorem ce1_skelOf_test {k : Nat} (hk : k = 1 ∨ k = 3) (K : SkelKey) :
    SkelOf locMult ce1Member ce1Test k 1 K ↔ K = .bundle true (rootSite 1) (rootSite 2) true := by
  have hd : AltIn locMult ce1Member ce1Test k (rootSite 1) := ce1_altIn.mpr (.inr ⟨hk, rfl⟩)
  have hside : sideOf k = true := by rcases hk with rfl | rfl <;> rfl
  obtain ⟨t, hr⟩ : ∃ t, (pairUnion ce1Member ce1Test).rayRef k 1 =
      some (LocalisedStellar.siteRay true (rootSite 2) t) := by
    rcases hk with rfl | rfl <;> exact ⟨_, rfl⟩
  rw [skelOf_iff_of_altIn hd (fun d' h' => ce1_altIn_unique hd h') hr, hside]

/-- **Each partner pair of CE1 joins its two bundles** (calibration; ledger S0.H3c). -/
theorem ce1_skelOf_partner {k p j q : Nat} {K K₁ : SkelKey}
    (hp : PartnerC locMult (pairUnion ce1Member ce1Test) k p j q)
    (hk : SkelOf locMult ce1Member ce1Test k p K) (hj : SkelOf locMult ce1Member ce1Test j q K₁) :
    (K = .bundle false (rootSite 0) (rootSite 2) false ∧
        K₁ = .bundle true (rootSite 1) (rootSite 2) true) ∨
      (K = .bundle true (rootSite 1) (rootSite 2) true ∧
        K₁ = .bundle false (rootSite 0) (rootSite 2) false) := by
  rcases ce1_partnerC hp with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl⟩ <;>
  first
  | exact .inl ⟨(ce1_skelOf_member (by decide) (by decide) K).mp hk,
      (ce1_skelOf_test (by decide) K₁).mp hj⟩
  | exact .inr ⟨(ce1_skelOf_test (by decide) K).mp hk,
      (ce1_skelOf_member (by decide) (by decide) K₁).mp hj⟩

/-- **The links of CE1's skeleton: one edge, between its two bundles** (calibration; ledger
S0.H3c). -/
theorem ce1_skelLink {K K' : SkelKey} (h : SkelLink locMult ce1Member ce1Test K K') :
    (K = .bundle false (rootSite 0) (rootSite 2) false ∧
        K' = .bundle true (rootSite 1) (rootSite 2) true) ∨
      (K = .bundle true (rootSite 1) (rootSite 2) true ∧
        K' = .bundle false (rootSite 0) (rootSite 2) false) :=
  let ⟨_, _, _, _, hk, hj, hp⟩ := h
  ce1_skelOf_partner hp hk hj

/-- **A `+` ray of one of CE1's member's stars, read off the union** (calibration; ledger
S0.H3c). -/
theorem ce1_guardAt_member {i p : Nat} {d : StableSite} {g : Term signature}
    (h : GuardAt ce1Member i d p g) : p = 0 ∧ ((i = 0 ∧ g = hatA) ∨ (i = 1 ∧ g = hatB)) := by
  have h' : (pairUnion ce1Member ce1Test).rayRef (2 * i) p =
      some (LocalisedStellar.siteRay true d g) := by
    rw [rayRef_pairUnion_even]
    exact h
  rcases ce1_rayRef h' with ⟨hk, rfl, he⟩ | ⟨hk, rfl, he⟩ | ⟨hk, rfl, he⟩ | ⟨hk, rfl, he⟩ |
    ⟨hk, rfl, he⟩ | ⟨hk, rfl, he⟩ | ⟨hk, rfl, he⟩ | ⟨hk, rfl, he⟩ | ⟨hk, rfl, he⟩ |
    ⟨hk, rfl, he⟩ <;>
  obtain ⟨hb, -, hg⟩ := LocalisedStellar.siteRay_inj he <;>
  first
  | exact absurd hb (by decide)
  | (exfalso; omega)
  | exact ⟨rfl, .inl ⟨by omega, hg⟩⟩
  | exact ⟨rfl, .inr ⟨by omega, hg⟩⟩

/-- **A `+` ray of one of CE1's test's stars, read off the union** (calibration; ledger S0.H3c). -/
theorem ce1_guardAt_test {i p : Nat} {d : StableSite} {g : Term signature}
    (h : GuardAt ce1Test i d p g) :
    (p = 0 ∧ ((i = 0 ∧ g = hatA) ∨ (i = 1 ∧ g = hatB))) ∨ (p = 1 ∧ d = rootSite 2) := by
  have h' : (pairUnion ce1Member ce1Test).rayRef (2 * i + 1) p =
      some (LocalisedStellar.siteRay true d g) := by
    rw [rayRef_pairUnion_odd]
    exact h
  rcases ce1_rayRef h' with ⟨hk, rfl, he⟩ | ⟨hk, rfl, he⟩ | ⟨hk, rfl, he⟩ | ⟨hk, rfl, he⟩ |
    ⟨hk, rfl, he⟩ | ⟨hk, rfl, he⟩ | ⟨hk, rfl, he⟩ | ⟨hk, rfl, he⟩ | ⟨hk, rfl, he⟩ |
    ⟨hk, rfl, he⟩ <;>
  obtain ⟨hb, hd, hg⟩ := LocalisedStellar.siteRay_inj he <;>
  first
  | exact absurd hb (by decide)
  | (exfalso; omega)
  | exact .inr ⟨rfl, hd⟩
  | exact .inl ⟨rfl, .inl ⟨by omega, hg⟩⟩
  | exact .inl ⟨rfl, .inr ⟨by omega, hg⟩⟩

/-- **The position-wise signed sites of two list stars** (support; ledger S0.H3c): a ray `±ℓ(t)` is
`±ℓ(u)` up to its payload. -/
theorem exists_siteRay_eq_iff {b₀ b : Bool} {ℓ₀ ℓ : StableSite} {t₀ : Term signature} :
    (∃ t, LocalisedStellar.siteRay b₀ ℓ₀ t₀ = LocalisedStellar.siteRay b ℓ t) ↔
      b₀ = b ∧ ℓ₀ = ℓ :=
  ⟨fun ⟨_, h⟩ => let ⟨h₁, h₂, _⟩ := LocalisedStellar.siteRay_inj h; ⟨h₁, h₂⟩,
    fun ⟨h₁, h₂⟩ => ⟨t₀, h₁ ▸ h₂ ▸ rfl⟩⟩

/-- **H3_c (i) on CE1's member: one well-shaped split at `d`** (calibration; ledger S0.H3c). -/
theorem ce1_splits_member : SplitsWellShaped locMult ce1Member where
  oneGuard _ _ _ _ _ _ _ h h' := (ce1_guardAt_member h).1.trans (ce1_guardAt_member h').1.symm
  disjoint _ _ _ _ _ hne _ _ _ _ h h' := by
    rcases (ce1_guardAt_member h).2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases (ce1_guardAt_member h').2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd rfl hne
    · exact not_unifiable_hatA_hatB
    · exact not_unifiable_hatB_hatA
    · exact absurd rfl hne
  oneSplit i d d' hi hi' := by
    have h₁ := ce1_altIn.mp (altIn_member (T := ce1Test) |>.mpr hi)
    have h₂ := ce1_altIn.mp (altIn_member (T := ce1Test) |>.mpr hi')
    rcases h₁ with ⟨-, rfl⟩ | ⟨hk, -⟩ <;> rcases h₂ with ⟨-, rfl⟩ | ⟨hk', -⟩ <;>
      first | rfl | (exfalso; omega)
  even i i' d s s' hi hi' hs hs' := by
    have h₁ := ce1_altIn.mp (altIn_member (T := ce1Test) |>.mpr hi)
    have h₂ := ce1_altIn.mp (altIn_member (T := ce1Test) |>.mpr hi')
    obtain ⟨r, hr, rfl⟩ := stars_eq_some hs
    obtain ⟨r', hr', rfl⟩ := stars_eq_some hs'
    have hi0 : i = 0 ∨ i = 1 := by
      rcases h₁ with ⟨hk | hk, -⟩ | ⟨hk, -⟩
      · exact .inl (by omega)
      · exact .inr (by omega)
      · exfalso; omega
    have hi0' : i' = 0 ∨ i' = 1 := by
      rcases h₂ with ⟨hk | hk, -⟩ | ⟨hk, -⟩
      · exact .inl (by omega)
      · exact .inr (by omega)
      · exfalso; omega
    rcases hi0 with rfl | rfl <;> rcases hi0' with rfl | rfl <;>
    obtain rfl := (Option.some.inj hr).symm <;> obtain rfl := (Option.some.inj hr').symm <;>
    exact evenProfiles_listStar
      ⟨sameSignedSite_siteRay, sameSignedSite_siteRay, sameSignedSite_siteRay, trivial⟩

/-- **H3_c (i) on CE1's test: one well-shaped split at `d′`** (calibration; ledger S0.H3c). -/
theorem ce1_splits_test : SplitsWellShaped locMult ce1Test where
  oneGuard i d hi p p' g g' h h' := by
    have h₁ := ce1_altIn.mp (altIn_test (M := ce1Member) |>.mpr hi)
    rcases h₁ with ⟨hk, -⟩ | ⟨-, rfl⟩
    · exfalso; omega
    · rcases ce1_guardAt_test h with ⟨hp, -⟩ | ⟨-, hd⟩
      · rcases ce1_guardAt_test h' with ⟨hp', -⟩ | ⟨-, hd'⟩
        · exact hp.trans hp'.symm
        · exact absurd (rootSite_eq_iff.mp hd') (by decide)
      · exact absurd (rootSite_eq_iff.mp hd) (by decide)
  disjoint i i' d hi hi' hne p p' g g' h h' := by
    have h₁ := ce1_altIn.mp (altIn_test (M := ce1Member) |>.mpr hi)
    rcases h₁ with ⟨hk, -⟩ | ⟨-, rfl⟩
    · exfalso; omega
    · rcases ce1_guardAt_test h with ⟨-, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨-, hd⟩ <;>
        rcases ce1_guardAt_test h' with ⟨-, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨-, hd'⟩ <;>
        first
        | exact absurd rfl hne
        | exact not_unifiable_hatA_hatB
        | exact not_unifiable_hatB_hatA
        | exact absurd (rootSite_eq_iff.mp hd) (by decide)
        | exact absurd (rootSite_eq_iff.mp hd') (by decide)
  oneSplit i d d' hi hi' := by
    have h₁ := ce1_altIn.mp (altIn_test (M := ce1Member) |>.mpr hi)
    have h₂ := ce1_altIn.mp (altIn_test (M := ce1Member) |>.mpr hi')
    rcases h₁ with ⟨hk, -⟩ | ⟨-, rfl⟩ <;> rcases h₂ with ⟨hk', -⟩ | ⟨-, rfl⟩ <;>
      first | rfl | (exfalso; omega)
  even i i' d s s' hi hi' hs hs' := by
    have h₁ := ce1_altIn.mp (altIn_test (M := ce1Member) |>.mpr hi)
    have h₂ := ce1_altIn.mp (altIn_test (M := ce1Member) |>.mpr hi')
    obtain ⟨r, hr, rfl⟩ := stars_eq_some hs
    obtain ⟨r', hr', rfl⟩ := stars_eq_some hs'
    have hi0 : i = 0 ∨ i = 1 := by
      rcases h₁ with ⟨hk, -⟩ | ⟨hk | hk, -⟩
      · exfalso; omega
      · exact .inl (by omega)
      · exact .inr (by omega)
    have hi0' : i' = 0 ∨ i' = 1 := by
      rcases h₂ with ⟨hk, -⟩ | ⟨hk | hk, -⟩
      · exfalso; omega
      · exact .inl (by omega)
      · exact .inr (by omega)
    rcases hi0 with rfl | rfl <;> rcases hi0' with rfl | rfl <;>
    obtain rfl := (Option.some.inj hr).symm <;> obtain rfl := (Option.some.inj hr').symm <;>
    exact evenProfiles_listStar ⟨sameSignedSite_siteRay, sameSignedSite_siteRay, trivial⟩

/-- **H3_c on CE1** (calibration; ledger S0.H3c; record 7295017810 §1): both splits are well-shaped;
each bundle's partners lie in the other bundle (ii); and no ray meets one star twice (iii), since
`+y(l)` meets `−y(l)` of each alternative and `+y(r)` meets `−y(r)` of each. -/
theorem ce1_h3c : H3c locMult ce1Member ce1Test where
  splitsMember := ce1_splits_member
  splitsTest := ce1_splits_test
  skeleton k p k' p' j q j' q' K K₁ K₂ hk hk' hp hp' hj hj' := by
    rcases ce1_skelOf_partner hp hk hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases ce1_skelOf_partner hp' hk' hj' with ⟨h, rfl⟩ | ⟨h, rfl⟩ <;>
      first | rfl | cases h
  oneRayPerStar k p j q q' hp hp' := by
    have h₁ := ce1_partnerC hp
    have h₂ := ce1_partnerC hp'
    omega

/-- **CE1's skeleton is a tree: one edge, between its two splits** (calibration; ledger S0.H3c;
record 7295017810 §1). -/
theorem ce1_skeletonTree : SkeletonTree locMult ce1Member ce1Test := by
  refine skeletonTree_of_star (.alt false (rootSite 0)) (fun K K' h => ?_)
    (fun K₁ K₁' K₂ K₂' h₁ h₂ hv hC => ?_) (fun V ⟨k, hk, hV⟩ => ?_)
  · rcases ce1_skelLink h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .inl ⟨rfl, by decide⟩
    · exact .inr ⟨by decide, rfl⟩
  · rcases ce1_skelLink h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd rfl hC
    · rcases ce1_skelLink h₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact absurd hv (by decide)
      · exact ⟨rfl, rfl⟩
  · have hk' := occurs_pair_iff.mp hk
    have hcases : k = 0 ∨ k = 2 ∨ k = 1 ∨ k = 3 := by
      rcases hk' with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · have : k / 2 = 0 ∨ k / 2 = 1 := by
          have : k / 2 < 2 := h1
          omega
        rcases this with h | h
        · exact .inl (by omega)
        · exact .inr (.inl (by omega))
      · have : k / 2 = 0 ∨ k / 2 = 1 := by
          have : k / 2 < 2 := h1
          omega
        rcases this with h | h
        · exact .inr (.inr (.inl (by omega)))
        · exact .inr (.inr (.inr (by omega)))
    rcases hcases with rfl | rfl | rfl | rfl
    · exact .inl ((vertexLabelOf_iff_of_altIn (ce1_altIn.mpr (.inl ⟨.inl rfl, rfl⟩))
        (fun _ h => ce1_altIn_unique (ce1_altIn.mpr (.inl ⟨.inl rfl, rfl⟩)) h) V).mp hV)
    · exact .inl ((vertexLabelOf_iff_of_altIn (ce1_altIn.mpr (.inl ⟨.inr rfl, rfl⟩))
        (fun _ h => ce1_altIn_unique (ce1_altIn.mpr (.inl ⟨.inr rfl, rfl⟩)) h) V).mp hV)
    all_goals
      first
      | have hV' := (vertexLabelOf_iff_of_altIn (ce1_altIn.mpr (.inr ⟨.inl rfl, rfl⟩))
          (fun _ h => ce1_altIn_unique (ce1_altIn.mpr (.inr ⟨.inl rfl, rfl⟩)) h) V).mp hV
        exact hV' ▸ .inr ⟨_, _, ⟨0, 1, 1, 1, (ce1_skelOf_member (.inl rfl) (.inl rfl) _).mpr rfl,
          (ce1_skelOf_test (.inl rfl) _).mpr rfl, ce1_partnerC_l (.inl rfl)⟩, rfl, rfl⟩
      | have hV' := (vertexLabelOf_iff_of_altIn (ce1_altIn.mpr (.inr ⟨.inr rfl, rfl⟩))
          (fun _ h => ce1_altIn_unique (ce1_altIn.mpr (.inr ⟨.inr rfl, rfl⟩)) h) V).mp hV
        exact hV' ▸ .inr ⟨_, _, ⟨0, 1, 1, 1, (ce1_skelOf_member (.inl rfl) (.inl rfl) _).mpr rfl,
          (ce1_skelOf_test (.inl rfl) _).mpr rfl, ce1_partnerC_l (.inl rfl)⟩, rfl, rfl⟩

/-- **CE1 breaks `BundleRaysApart`** (calibration; ledger S0.H3c; record 7295017810 §1): the
member's first alternative meets its bundle `(y, −)` at the R00 site `y` in two rays with partners,
`−y(l)` and `−y(r)`. -/
theorem ce1_not_bundleRaysApart : ¬ BundleRaysApart locMult ce1Member ce1Test := fun h => by
  rcases h 0 (rootSite 0) 1 2 false (rootSite 2) lTerm rTerm
      (ce1_altIn.mpr (.inl ⟨.inl rfl, rfl⟩)) rfl rfl ⟨1, 1, ce1_partnerC_l (.inl rfl)⟩
      ⟨3, 1, ce1_partnerC_r (.inl rfl)⟩ with h | h
  · exact absurd h (by decide)
  · exact locMult_not_caseTyped_two h

/-- **`â` is a value of `B`, under any context** (calibration; ledger S0.sorts). -/
theorem inT_hatA {Γ : SortCtx b4Signature} : InT b4Signature Γ sortB hatA :=
  InTWith.base (S := b4Signature) (c := B4Ctor.a) (us := Fin.elim0) fun i => i.elim0

/-- **`b̂` is a value of `B`, under any context** (calibration; ledger S0.sorts). -/
theorem inT_hatB {Γ : SortCtx b4Signature} : InT b4Signature Γ sortB hatB :=
  InTWith.base (S := b4Signature) (c := B4Ctor.b) (us := Fin.elim0) fun i => i.elim0

/-- **`â` is a value of `B`** (calibration; ledger S0.pres). -/
theorem isValue_hatA : IsValue b4Signature sortB hatA :=
  InTWith.base (S := b4Signature) (c := B4Ctor.a) (us := Fin.elim0) fun i => i.elim0

/-- **`l` and `r` are R00 payloads** (calibration; ledger S0.universe). -/
theorem r00Payload_branch {Γ : SortCtx b4Signature} (b : Branch) :
    R00Payload b4Signature Γ (branchTerm b) :=
  r00Payload_of_ground (plainTerm_branchTerm _) (ground_branchTerm _) (noGenCtor_branchTerm _)

/-- **CE1's member is typed at `locMult`** (calibration; ledger S0.universe): `â` and `b̂` at the
case-typed `d`, `l` and `r` at the R00 site `y`. -/
theorem ce1_typed_member : Typed b4Signature locMult ce1Member :=
  typed_stars fun s hs => ⟨fun _ => none, fun r hr => by
    simp only [ce1MemberRays, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hr <;>
      rcases hr with rfl | rfl | rfl
    all_goals first
      | exact rayTyped_siteRay_of_sort locMult_sites_zero rfl inT_hatA
      | exact rayTyped_siteRay_of_sort locMult_sites_zero rfl inT_hatB
      | exact rayTyped_siteRay_of_r00 locMult_sites_two rfl (r00Payload_branch _)⟩

/-- **CE1's test is typed at `locMult`** (calibration; ledger S0.universe). -/
theorem ce1_typed_test : Typed b4Signature locMult ce1Test :=
  typed_stars fun s hs => ⟨fun _ => none, fun r hr => by
    simp only [ce1TestRays, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hr <;>
      rcases hr with rfl | rfl
    all_goals first
      | exact rayTyped_siteRay_of_sort locMult_sites_one rfl inT_hatA
      | exact rayTyped_siteRay_of_sort locMult_sites_one rfl inT_hatB
      | exact rayTyped_siteRay_of_r00 locMult_sites_two rfl (r00Payload_branch _)⟩

/-- **CE1 is in `𝒰_c` without its finiteness clause** (calibration; ledger S0.universe; record
7295017810 §1, "The pair is typed and H3_c holds"). -/
theorem ce1_pairUniverseCore : PairUniverseCore locMult ce1Member ce1Test :=
  ⟨⟨ce1_typed_member, _, supportBelow_stars _⟩, ⟨ce1_typed_test, _, supportBelow_stars _⟩, ce1_h3c⟩

/-- **The stars of CE1's union** (calibration; ledger S0.psh). -/
theorem ce1_occurs {k : Nat} (h : Occurs (pairUnion ce1Member ce1Test) k) :
    k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by
  have h' := occurs_pair_iff.mp h
  have e₁ : ce1MemberRays.length = 2 := rfl
  have e₂ : ce1TestRays.length = 2 := rfl
  rw [e₁, e₂] at h'
  rcases h' with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩
  · rcases Nat.lt_or_ge (k / 2) 1 with h | h
    · exact .inl (by omega)
    · exact .inr (.inr (.inl (by omega)))
  · rcases Nat.lt_or_ge (k / 2) 1 with h | h
    · exact .inr (.inl (by omega))
    · exact .inr (.inr (.inr (by omega)))

/-- **The link from an alternative `c` of CE1's member, by its `−y(l)`, to the test's `+y(l)`**
(calibration; ledger S0.psh). -/
def ce1LinkL : Bool → LinkEdge (pairUnion ce1Member ce1Test) (DualC locMult)
  | false =>
    { source := 0, target := 1, left := ⟨_, _, rfl, ⟨1, by decide⟩⟩,
      right := ⟨_, _, rfl, ⟨1, by decide⟩⟩,
      link := dualC_siteRay_iff.mpr ⟨rfl, rfl, plainTerm_branchTerm _, plainTerm_branchTerm _,
        .inr (unifiable_refl _)⟩ }
  | true =>
    { source := 2, target := 1, left := ⟨_, _, rfl, ⟨1, by decide⟩⟩,
      right := ⟨_, _, rfl, ⟨1, by decide⟩⟩,
      link := dualC_siteRay_iff.mpr ⟨rfl, rfl, plainTerm_branchTerm _, plainTerm_branchTerm _,
        .inr (unifiable_refl _)⟩ }

/-- **The link from an alternative of CE1's member, by its `−y(r)`, to the test's `+y(r)`**
(calibration; ledger S0.psh). -/
def ce1LinkR : Bool → LinkEdge (pairUnion ce1Member ce1Test) (DualC locMult)
  | false =>
    { source := 0, target := 3, left := ⟨_, _, rfl, ⟨2, by decide⟩⟩,
      right := ⟨_, _, rfl, ⟨1, by decide⟩⟩,
      link := dualC_siteRay_iff.mpr ⟨rfl, rfl, plainTerm_branchTerm _, plainTerm_branchTerm _,
        .inr (unifiable_refl _)⟩ }
  | true =>
    { source := 2, target := 3, left := ⟨_, _, rfl, ⟨2, by decide⟩⟩,
      right := ⟨_, _, rfl, ⟨1, by decide⟩⟩,
      link := dualC_siteRay_iff.mpr ⟨rfl, rfl, plainTerm_branchTerm _, plainTerm_branchTerm _,
        .inr (unifiable_refl _)⟩ }

/-- **The two links of CE1's diagram on an alternative of the member** (calibration; ledger
S0.psh). -/
def ce1Link (c : Bool) : Fin 2 → LinkEdge (pairUnion ce1Member ce1Test) (DualC locMult)
  | ⟨0, _⟩ => ce1LinkL c
  | ⟨_ + 1, _⟩ => ce1LinkR c

/-- **The member's star of a CE1 diagram**: `0` or `2` (calibration; ledger S0.psh). -/
def ce1Centre (c : Bool) : Nat := if c then 2 else 0

theorem ce1Link_source (c : Bool) (i : Fin 2) : (ce1Link c i).source = ce1Centre c := by
  rcases i with ⟨_ | _, _⟩ <;> cases c <;> rfl

theorem ce1Link_left (c : Bool) (i : Fin 2) : (ce1Link c i).left.index.val = i.val + 1 := by
  rcases i with ⟨_ | k, hk⟩
  · cases c <;> rfl
  · obtain rfl : k = 0 := by omega
    cases c <;> rfl

theorem ce1Centre_occurs (c : Bool) : Occurs (pairUnion ce1Member ce1Test) (ce1Centre c) := by
  cases c <;> rfl

/-- **CE1's diagrams**: one alternative of the member, `c = false` for `[+d(â), −y(l), −y(r)]` and
`c = true` for `[+d(b̂), −y(l), −y(r)]`, its `−y(l)` linked to `[+d′(â), +y(l)]` and its `−y(r)` to
`[+d′(b̂), +y(r)]` (calibration; ledger S0.psh; record 7295017810 §1). -/
def ce1Diagram (c : Bool) : PairDiagram locMult ce1Member ce1Test :=
  LinkDiagram.starOf (ce1Centre c) (ce1Centre_occurs c) (ce1Link c) (ce1Link_source c)
    (fun i j h => Fin.ext (by rw [ce1Link_left, ce1Link_left] at h; omega))

/-- **The ports of CE1 with partners** (calibration; ledger S0.duality). -/
theorem ce1_hasPartner {k p : Nat} (h : HasPartner locMult (pairUnion ce1Member ce1Test) k p) :
    ((k = 0 ∨ k = 2) ∧ (p = 1 ∨ p = 2)) ∨ ((k = 1 ∨ k = 3) ∧ p = 1) := by
  obtain ⟨j, q, hp⟩ := h
  rcases ce1_partnerC hp with ⟨rfl, rfl, -, -⟩ | ⟨rfl, rfl, -, -⟩ | ⟨rfl, rfl, -, -⟩ |
    ⟨rfl, rfl, -, -⟩ | ⟨rfl, rfl, -, -⟩ | ⟨rfl, rfl, -, -⟩ | ⟨rfl, rfl, -, -⟩ | ⟨rfl, rfl, -, -⟩
  · exact .inl ⟨.inl rfl, .inl rfl⟩
  · exact .inl ⟨.inr rfl, .inl rfl⟩
  · exact .inl ⟨.inl rfl, .inr rfl⟩
  · exact .inl ⟨.inr rfl, .inr rfl⟩
  · exact .inr ⟨.inl rfl, rfl⟩
  · exact .inr ⟨.inl rfl, rfl⟩
  · exact .inr ⟨.inr rfl, rfl⟩
  · exact .inr ⟨.inr rfl, rfl⟩

/-- **CE1's diagrams are correct and saturated** (calibration; ledger S0.psh; record 7295017810 §1):
their equations are `l = l` and `r = r`, and every ray with a partner is linked. -/
theorem ce1Diagram_correctSaturated (c : Bool) : (ce1Diagram c).CorrectSaturated := by
  refine ⟨LinkDiagram.starOf_correct (fun x => .var x) (fun _ x => .var x) fun i => ?_,
    LinkDiagram.starOf_saturated (fun p hp => ?_) (fun i p hp => ?_)⟩
  · rcases i with ⟨_ | _, _⟩ <;> cases c <;> rfl
  · have h := ce1_hasPartner hp
    have hc : ce1Centre c = 0 ∨ ce1Centre c = 2 := by cases c <;> decide
    rcases h with ⟨-, hp1 | hp2⟩ | ⟨hk, -⟩
    · exact ⟨⟨0, by decide⟩, by rw [ce1Link_left, hp1]⟩
    · exact ⟨⟨1, by decide⟩, by rw [ce1Link_left, hp2]⟩
    · exfalso; omega
  · have hi : i.val = 0 ∨ i.val = 1 := by have := i.isLt; omega
    have ht : (ce1Link c i).target = 1 ∨ (ce1Link c i).target = 3 := by
      rcases i with ⟨_ | _, _⟩ <;> cases c
      all_goals first | exact .inl rfl | exact .inr rfl
    have hr : (ce1Link c i).right.index.val = 1 := by
      rcases i with ⟨_ | _, _⟩ <;> cases c <;> rfl
    rw [hr]
    rcases ce1_hasPartner hp with ⟨hk, -⟩ | ⟨-, hp1⟩
    · exfalso; omega
    · exact hp1

/-- **CE1's diagrams replicate** (calibration; ledger S0.H3c; record 7295017810 §1): the test's two
alternatives, at vertices `1` and `2`, lie on one skeleton vertex, the test's split at `d′`. -/
theorem ce1Diagram_replicating (c : Bool) : (ce1Diagram c).Replicating := by
  refine ⟨⟨1, Nat.succ_lt_succ (Nat.succ_pos 1)⟩, ⟨2, Nat.lt_succ_self 2⟩, .alt true (rootSite 1),
    fun h => absurd (congrArg Fin.val h) (Nat.succ_ne_self 1).symm, ?_, ?_⟩
  · have h : (ce1Diagram c).map.vertex ⟨1, Nat.succ_lt_succ (Nat.succ_pos 1)⟩ = 1 := by
      show (ce1Link c ⟨0, Nat.succ_pos 1⟩).target = 1
      cases c <;> rfl
    rw [h]
    exact .inl ⟨rootSite 1, ce1_altIn.mpr (.inr ⟨.inl rfl, rfl⟩), rfl⟩
  · have h : (ce1Diagram c).map.vertex ⟨2, Nat.lt_succ_self 2⟩ = 3 := by
      show (ce1Link c ⟨1, Nat.lt_succ_self 1⟩).target = 3
      cases c <;> rfl
    rw [h]
    exact .inl ⟨rootSite 1, ce1_altIn.mpr (.inr ⟨.inr rfl, rfl⟩), rfl⟩

/-- **Every saturated diagram of CE1 is laid out as `ce1Diagram`** (calibration; ledger S0.psh;
record 7295017810 §1): one alternative `m` of the member, its `−y(l)` linked to an alternative `t₀`
of the test by its `+y(l)`, its `−y(r)` to an alternative `t₁` by its `+y(r)`, and nothing else.
A test alternative has one ray with a partner, so it ends one edge, at a member alternative; a
member alternative has two, each with its partners in one test alternative; ray-injectivity and
connectedness do the rest. Correctness is not needed. -/
theorem ce1_saturated_shape (δ : PairDiagram locMult ce1Member ce1Test) (hsat : δ.Saturated) :
    ∃ (m t₀ t₁ : Fin δ.graph.vertexCount) (e₁ e₂ : Fin δ.graph.edgeCount) (b₁ b₂ : Bool),
      (δ.map.vertex m = 0 ∨ δ.map.vertex m = 2) ∧ δ.map.vertex t₀ = 1 ∧ δ.map.vertex t₁ = 3 ∧
      δ.map.endPort e₁ b₁ = ⟨m, 1⟩ ∧ δ.map.endPort e₁ (!b₁) = ⟨t₀, 1⟩ ∧
      δ.map.endPort e₂ b₂ = ⟨m, 2⟩ ∧ δ.map.endPort e₂ (!b₂) = ⟨t₁, 1⟩ ∧
      (∀ v, v = m ∨ v = t₀ ∨ v = t₁) ∧ (∀ e, e = e₁ ∨ e = e₂) := by
  have hX : ∀ v, δ.map.vertex v = 0 ∨ δ.map.vertex v = 1 ∨ δ.map.vertex v = 2 ∨
      δ.map.vertex v = 3 := fun v => ce1_occurs (δ.map.vertexDefined v)
  -- A vertex on an alternative of the member.
  obtain ⟨m, hm⟩ : ∃ m, δ.map.vertex m = 0 ∨ δ.map.vertex m = 2 := by
    let v₀ : Fin δ.graph.vertexCount := ⟨0, δ.connected.1⟩
    rcases hX v₀ with h | h | h | h
    · exact ⟨v₀, .inl h⟩
    · obtain ⟨e, b, he⟩ := δ.used_of_hasPartner hsat (v := v₀) (p := 1)
        (by rw [h]; exact ⟨0, 1, (ce1_partnerC_l (.inl rfl)).symm⟩)
      have hp := ce1_partnerC (δ.partnerC_far he)
      rw [h] at hp
      refine ⟨(δ.map.endPort e (!b)).vertex, ?_⟩
      rcases hp with h' | h' | h' | h' | h' | h' | h' | h'
      all_goals first | (exfalso; omega) | exact .inl h'.2.2.1 | exact .inr h'.2.2.1
    · exact ⟨v₀, .inr h⟩
    · obtain ⟨e, b, he⟩ := δ.used_of_hasPartner hsat (v := v₀) (p := 1)
        (by rw [h]; exact ⟨0, 2, (ce1_partnerC_r (.inl rfl)).symm⟩)
      have hp := ce1_partnerC (δ.partnerC_far he)
      rw [h] at hp
      refine ⟨(δ.map.endPort e (!b)).vertex, ?_⟩
      rcases hp with h' | h' | h' | h' | h' | h' | h' | h'
      all_goals first | (exfalso; omega) | exact .inl h'.2.2.1 | exact .inr h'.2.2.1
  -- Its two rays with partners end two edges, at the test's two alternatives.
  obtain ⟨e₁, b₁, he₁⟩ := δ.used_of_hasPartner hsat (v := m) (p := 1)
    (by rcases hm with h | h <;> rw [h] <;> exact ⟨1, 1, ce1_partnerC_l (by decide)⟩)
  obtain ⟨e₂, b₂, he₂⟩ := δ.used_of_hasPartner hsat (v := m) (p := 2)
    (by rcases hm with h | h <;> rw [h] <;> exact ⟨3, 1, ce1_partnerC_r (by decide)⟩)
  have hp₁ := ce1_partnerC (δ.partnerC_far he₁)
  have hp₂ := ce1_partnerC (δ.partnerC_far he₂)
  have ht₀ : δ.map.vertex (δ.map.endPort e₁ (!b₁)).vertex = 1 ∧
      (δ.map.endPort e₁ (!b₁)).position = 1 := by
    constructor <;> rcases hp₁ with h' | h' | h' | h' | h' | h' | h' | h' <;>
      first | (exfalso; omega) | exact h'.2.2.1 | exact h'.2.2.2
  have ht₁ : δ.map.vertex (δ.map.endPort e₂ (!b₂)).vertex = 3 ∧
      (δ.map.endPort e₂ (!b₂)).position = 1 := by
    constructor <;> rcases hp₂ with h' | h' | h' | h' | h' | h' | h' | h' <;>
      first | (exfalso; omega) | exact h'.2.2.1 | exact h'.2.2.2
  have hf₁ : δ.map.endPort e₁ (!b₁) = ⟨(δ.map.endPort e₁ (!b₁)).vertex, 1⟩ :=
    rayPort_ext rfl ht₀.2
  have hf₂ : δ.map.endPort e₂ (!b₂) = ⟨(δ.map.endPort e₂ (!b₂)).vertex, 1⟩ :=
    rayPort_ext rfl ht₁.2
  refine ⟨m, _, _, e₁, e₂, b₁, b₂, hm, ht₀.1, ht₁.1, he₁, hf₁, he₂, hf₂, ?_⟩
  -- Every edge end lies at one of the three vertices' rays with a partner.
  have key : ∀ e b,
      ((δ.map.endPort e b).vertex = m → (e = e₁ ∧ b = b₁) ∨ (e = e₂ ∧ b = b₂)) ∧
      ((δ.map.endPort e b).vertex = (δ.map.endPort e₁ (!b₁)).vertex → e = e₁ ∧ b = !b₁) ∧
      ((δ.map.endPort e b).vertex = (δ.map.endPort e₂ (!b₂)).vertex → e = e₂ ∧ b = !b₂) := by
    intro e b
    have hpe := ce1_hasPartner (δ.hasPartner_endPort e b)
    refine ⟨fun hv => ?_, fun hv => ?_, fun hv => ?_⟩
    · rw [hv] at hpe
      rcases hpe with ⟨-, hq | hq⟩ | ⟨hk, -⟩
      · exact .inl (δ.rayInjective e e₁ b b₁ ((rayPort_ext hv hq).trans he₁.symm))
      · exact .inr (δ.rayInjective e e₂ b b₂ ((rayPort_ext hv hq).trans he₂.symm))
      · exfalso; omega
    · rw [hv, ht₀.1] at hpe
      rcases hpe with ⟨hk, -⟩ | ⟨-, hq⟩
      · exfalso; omega
      · exact δ.rayInjective e e₁ b (!b₁) (rayPort_ext hv (hq.trans ht₀.2.symm))
    · rw [hv, ht₁.1] at hpe
      rcases hpe with ⟨hk, -⟩ | ⟨-, hq⟩
      · exfalso; omega
      · exact δ.rayInjective e e₂ b (!b₂) (rayPort_ext hv (hq.trans ht₁.2.symm))
  let A : Fin δ.graph.vertexCount → Prop := fun v =>
    v = m ∨ v = (δ.map.endPort e₁ (!b₁)).vertex ∨ v = (δ.map.endPort e₂ (!b₂)).vertex
  have step : ∀ e b, A (δ.map.endPort e b).vertex → A (δ.map.endPort e (!b)).vertex := by
    intro e b h
    rcases h with h | h | h
    · rcases (key e b).1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact .inr (.inl rfl)
      · exact .inr (.inr rfl)
    · obtain ⟨rfl, rfl⟩ := (key e b).2.1 h
      rw [Bool.not_not, he₁]
      exact .inl rfl
    · obtain ⟨rfl, rfl⟩ := (key e b).2.2 h
      rw [Bool.not_not, he₂]
      exact .inl rfl
  have hall : ∀ v, A v := δ.connected.forall_of_closed A m (.inl rfl)
    (fun e => ⟨fun h => step e false h, fun h => step e true h⟩)
  refine ⟨hall, fun e => ?_⟩
  rcases hall (δ.map.endPort e false).vertex with h | h | h
  · rcases (key e false).1 h with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact .inl rfl
    · exact .inr rfl
  · exact .inl ((key e false).2.1 h).1
  · exact .inr ((key e false).2.2 h).1

/-- **Every saturated diagram of CE1 replicates** (calibration; ledger S0.H3c; record 7295017810 §1,
"Both correct saturated diagrams replicate: each holds both alternatives of the split at d′"). -/
theorem ce1_replicating (δ : PairDiagram locMult ce1Member ce1Test) (hsat : δ.Saturated) :
    δ.Replicating := by
  obtain ⟨-, t₀, t₁, -, -, -, -, -, h₀, h₁, -, -, -, -, -, -⟩ := ce1_saturated_shape δ hsat
  refine ⟨t₀, t₁, .alt true (rootSite 1), fun h => ?_, ?_, ?_⟩
  · rw [h, h₁] at h₀
    exact absurd h₀ (by decide)
  · rw [h₀]
    exact .inl ⟨rootSite 1, ce1_altIn.mpr (.inr ⟨.inl rfl, rfl⟩), rfl⟩
  · rw [h₁]
    exact .inl ⟨rootSite 1, ce1_altIn.mpr (.inr ⟨.inr rfl, rfl⟩), rfl⟩

/-- **The labels of CE1's member alternatives** (calibration; ledger S0.psh). -/
theorem ce1_vertexLabelOf_member {k : Nat} (hk : k = 0 ∨ k = 2) (lab : VertexLabel) :
    VertexLabelOf locMult ce1Member ce1Test k lab ↔ lab = .alt false (rootSite 0) := by
  have hd := ce1_altIn.mpr (.inl ⟨hk, rfl⟩)
  rw [vertexLabelOf_iff_of_altIn hd (fun _ h => ce1_altIn_unique hd h)]
  rcases hk with rfl | rfl <;> rfl

/-- **The end labels of CE1's member alternatives' `−y` rays** (calibration; ledger S0.psh). -/
theorem ce1_endLabelOf_member {k p : Nat} (hk : k = 0 ∨ k = 2) (hp : p = 1 ∨ p = 2)
    (lab : EndLabel) :
    EndLabelOf locMult ce1Member ce1Test k p lab ↔ lab = .bundle (rootSite 2) false := by
  have hd := ce1_altIn.mpr (.inl ⟨hk, rfl⟩)
  obtain ⟨t, hr⟩ : ∃ t, (pairUnion ce1Member ce1Test).rayRef k p =
      some (LocalisedStellar.siteRay false (rootSite 2) t) := by
    rcases hk with rfl | rfl <;> rcases hp with rfl | rfl <;> exact ⟨_, rfl⟩
  exact endLabelOf_iff_bundle hd hr lab

/-- **An index of `Fin 2` is `0` or `1`** (support; no ledger item). -/
theorem fin_two_eq (i : Fin 2) : i = ⟨0, Nat.succ_pos 1⟩ ∨ i = ⟨1, Nat.lt_succ_self 1⟩ := by
  rcases i with ⟨_ | _ | k, hk⟩
  · exact .inl rfl
  · exact .inr rfl
  · exfalso; omega

/-- **Every saturated diagram of CE1 has `ce1Diagram false`'s trace shadow** (calibration; ledger
S0.psh; record 7295017810 §1): the two alternatives of the member have one label, the split at `d`,
and their `−y` rays one end label, the bundle `(y, −)`. -/
theorem ce1_shadowEquiv (δ : PairDiagram locMult ce1Member ce1Test) (hsat : δ.Saturated) :
    ShadowEquiv locMult ce1Member ce1Test δ (ce1Diagram false) := by
  obtain ⟨m, t₀, t₁, e₁, e₂, b₁, b₂, hm, h₀, h₁, he₁, hf₁, he₂, hf₂, hv, he⟩ :=
    ce1_saturated_shape δ hsat
  have hne : ∀ {u w : Fin δ.graph.vertexCount}, δ.map.vertex u ≠ δ.map.vertex w → u ≠ w :=
    fun h e => h (congrArg δ.map.vertex e)
  have hm₀ : δ.map.vertex m ≠ 1 := by rcases hm with h | h <;> rw [h] <;> decide
  have hm₁ : δ.map.vertex m ≠ 3 := by rcases hm with h | h <;> rw [h] <;> decide
  refine shadowEquiv_starOf δ m (fun i => if i.val = 0 then t₀ else t₁)
    (fun i => if i.val = 0 then e₁ else e₂) (fun i => if i.val = 0 then b₁ else b₂)
    ?near ?far ?hv ?he ?hmt ?ht ?labm ?labt ?endm ?endt
  case near =>
    intro i
    rcases fin_two_eq i with rfl | rfl
    · exact he₁
    · exact he₂
  case far =>
    intro i
    rcases fin_two_eq i with rfl | rfl
    · exact hf₁
    · exact hf₂
  case hv =>
    intro v
    rcases hv v with h | h | h
    · exact .inl h
    · exact .inr ⟨⟨0, Nat.succ_pos 1⟩, h⟩
    · exact .inr ⟨⟨1, Nat.lt_succ_self 1⟩, h⟩
  case he =>
    intro f
    rcases he f with h | h
    · exact ⟨⟨0, Nat.succ_pos 1⟩, h⟩
    · exact ⟨⟨1, Nat.lt_succ_self 1⟩, h⟩
  case hmt =>
    intro i
    rcases fin_two_eq i with rfl | rfl
    · show m ≠ t₀
      exact hne (by rw [h₀]; exact hm₀)
    · show m ≠ t₁
      exact hne (by rw [h₁]; exact hm₁)
  case ht =>
    intro i j hij
    rcases fin_two_eq i with rfl | rfl <;> rcases fin_two_eq j with rfl | rfl
    · rfl
    · exact absurd hij (hne (show δ.map.vertex t₀ ≠ δ.map.vertex t₁ by rw [h₀, h₁]; decide))
    · exact absurd hij (hne (show δ.map.vertex t₁ ≠ δ.map.vertex t₀ by rw [h₀, h₁]; decide))
    · rfl
  case labm =>
    intro lab
    exact (ce1_vertexLabelOf_member hm lab).trans (ce1_vertexLabelOf_member (.inl rfl) lab).symm
  case labt =>
    intro i lab
    rcases fin_two_eq i with rfl | rfl
    · show VertexLabelOf _ _ _ (δ.map.vertex t₀) lab ↔ VertexLabelOf _ _ _ 1 lab
      rw [h₀]
    · show VertexLabelOf _ _ _ (δ.map.vertex t₁) lab ↔ VertexLabelOf _ _ _ 3 lab
      rw [h₁]
  case endm =>
    intro i lab
    rcases fin_two_eq i with rfl | rfl
    · exact (ce1_endLabelOf_member hm (.inl rfl) lab).trans
        (ce1_endLabelOf_member (.inl rfl) (.inl rfl) lab).symm
    · exact (ce1_endLabelOf_member hm (.inr rfl) lab).trans
        (ce1_endLabelOf_member (.inl rfl) (.inr rfl) lab).symm
  case endt =>
    intro i lab
    rcases fin_two_eq i with rfl | rfl
    · show EndLabelOf _ _ _ (δ.map.vertex t₀) 1 lab ↔ EndLabelOf _ _ _ 1 1 lab
      rw [h₀]
    · show EndLabelOf _ _ _ (δ.map.vertex t₁) 1 lab ↔ EndLabelOf _ _ _ 3 1 lab
      rw [h₁]

/-- **CE1 has one shadow class** (calibration; ledger S0.psh; record 7295017810 §1, "2 diagrams in
1 class"): `ce1Diagram false`'s, which every saturated diagram has. -/
theorem ce1_shadowClassCount_one : ShadowClassCount locMult ce1Member ce1Test 1 :=
  ⟨fun _ => ce1Diagram false, fun _ => ce1Diagram_correctSaturated false,
    fun i j _ => Fin.ext (by have := i.isLt; have := j.isLt; omega),
    fun δ hδ => ⟨⟨0, Nat.one_pos⟩, ce1_shadowEquiv δ hδ.2⟩⟩

/-- **CE1 passes `P_sh`** (calibration; ledger S0.psh; record 7295017810 §1: "Yet the pair passes
`P_sh`"). -/
theorem ce1_psh : PSh locMult ce1Member ce1Test :=
  ⟨⟨ce1_pairUniverseCore, 1, ce1_shadowClassCount_one⟩, ce1_shadowClassCount_one⟩

/-- **CE1, F3's counterexample to T2 at an R00 site** (fixture; ledger S0.H3c;
record 7295017810 §1; review of #481, §3): the pair is in `𝒰_c` without its finiteness clause
(typed, H3_c), its skeleton is a tree (one edge), `BundleRaysApart` fails, its two diagrams on the
member's alternatives are correct and saturated, every correct saturated diagram replicates, there
is one shadow class, and the pair passes. So T2 without `BundleRaysApart` is false at R00 sites. -/
def fixtureCE1 : Prop :=
  PairUniverseCore locMult ce1Member ce1Test ∧ SkeletonTree locMult ce1Member ce1Test ∧
    ¬ BundleRaysApart locMult ce1Member ce1Test ∧
    (ce1Diagram false).CorrectSaturated ∧ (ce1Diagram true).CorrectSaturated ∧
    (∀ δ : PairDiagram locMult ce1Member ce1Test, δ.CorrectSaturated → δ.Replicating) ∧
    ShadowClassCount locMult ce1Member ce1Test 1 ∧ PSh locMult ce1Member ce1Test

/-- **CE1, proved** (calibration; ledger S0.H3c; record 7295017810 §1). -/
theorem fixtureCE1_holds : fixtureCE1 :=
  ⟨ce1_pairUniverseCore, ce1_skeletonTree, ce1_not_bundleRaysApart,
    ce1Diagram_correctSaturated false, ce1Diagram_correctSaturated true,
    fun δ hδ => ce1_replicating δ hδ.2, ce1_shadowClassCount_one, ce1_psh⟩

/-! ### `locBR00`, the location `{(0, []) : B, (1, [])}` -/

theorem locBR00_sites_zero : locBR00.sites (rootSite 0) := .inl rfl
theorem locBR00_sites_one : locBR00.sites (rootSite 1) := .inr rfl
theorem locBR00_caseTyped_zero : locBR00.IsCaseTyped (rootSite 0) := ⟨sortB, .inl rfl, rfl⟩
theorem locBR00_not_caseTyped_one : ¬ locBR00.IsCaseTyped (rootSite 1) := by
  rintro ⟨τ, -, hτ⟩
  cases hτ

/-! ## CE2: two shadow classes over a tree skeleton (record 7295017810 §2) -/

/-- **CE2's member's rays**: `[+d(â), −y(l)] ⊎ [+d(b̂), −y(r)]` (calibration; ledger S0.H3c; record
7295017810 §2), with `d = (0, [])` and `y = (1, [])`. -/
def ce2MemberRays : List (List (Term signature)) :=
  [[plusRay (rootSite 0) hatA, minusRay (rootSite 1) lTerm],
    [plusRay (rootSite 0) hatB, minusRay (rootSite 1) rTerm]]

/-- **CE2's test's rays**: `[+y(l)]` (calibration; ledger S0.H3c; record 7295017810 §2). -/
def ce2TestRays : List (List (Term signature)) := [[plusRay (rootSite 1) lTerm]]

/-- **CE2's member** (calibration; ledger S0.H3c; record 7295017810 §2): a split at `d` whose second
alternative's `−y(r)` has no partner. -/
def ce2Member : RawConstellation signature := stars ce2MemberRays

/-- **CE2's test** (calibration; ledger S0.H3c; record 7295017810 §2). -/
def ce2Test : RawConstellation signature := stars ce2TestRays

/-- **The rays of CE2's union** (calibration; ledger S0.psh). -/
theorem ce2_rayRef {k p : Nat} {x : Term signature}
    (h : (pairUnion ce2Member ce2Test).rayRef k p = some x) :
    (k = 0 ∧ p = 0 ∧ x = plusRay (rootSite 0) hatA) ∨
    (k = 0 ∧ p = 1 ∧ x = minusRay (rootSite 1) lTerm) ∨
    (k = 2 ∧ p = 0 ∧ x = plusRay (rootSite 0) hatB) ∨
    (k = 2 ∧ p = 1 ∧ x = minusRay (rootSite 1) rTerm) ∨
    (k = 1 ∧ p = 0 ∧ x = plusRay (rootSite 1) lTerm) := by
  rw [ce2Member, ce2Test, rayRef_pair_iff] at h
  simpa only [ce2MemberRays, ce2TestRays, pairTable, sideTable, rowTable, List.cons_append,
    List.nil_append, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false, Nat.reduceAdd]
    using h

/-- **The partners of CE2's union** (calibration; ledger S0.duality): `−y(l)` and `+y(l)` only. -/
theorem ce2_partnerC {k p j q : Nat}
    (h : PartnerC locBR00 (pairUnion ce2Member ce2Test) k p j q) :
    (k = 0 ∧ p = 1 ∧ j = 1 ∧ q = 0) ∨ (k = 1 ∧ p = 0 ∧ j = 0 ∧ q = 1) := by
  obtain ⟨x, y, hx, hy, hd⟩ := h
  rcases ce2_rayRef hx with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
  rcases ce2_rayRef hy with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
  simp_all [dualC_siteRay_iff, rootSite_eq_iff, locBR00_not_caseTyped_one, not_unifiable_l_r,
    not_unifiable_r_l]

/-- **CE2's one partner pair** (calibration; ledger S0.duality). -/
theorem ce2_partnerC_l : PartnerC locBR00 (pairUnion ce2Member ce2Test) 0 1 1 0 :=
  ⟨_, _, rfl, rfl, dualC_siteRay_iff.mpr ⟨rfl, rfl, plainTerm_branchTerm _,
    plainTerm_branchTerm _, .inr (unifiable_refl _)⟩⟩

/-- **The alternatives of CE2**: the member's two stars, of its split at `d`; the test's one star
is none (calibration; ledger S0.H3c). -/
theorem ce2_altIn {k : Nat} {d : StableSite} :
    AltIn locBR00 ce2Member ce2Test k d ↔ (k = 0 ∨ k = 2) ∧ d = rootSite 0 := by
  rw [ce2Member, ce2Test, altIn_pair_iff]
  constructor
  · rintro ⟨hc, ⟨p, t, h⟩, k', p', t', hne, hmod, h'⟩
    rcases ce2_rayRef (rayRef_pair_iff.mpr h) with ⟨rfl, -, he⟩ | ⟨rfl, -, he⟩ | ⟨rfl, -, he⟩ |
      ⟨rfl, -, he⟩ | ⟨rfl, -, he⟩ <;>
    obtain ⟨hb, rfl, -⟩ := LocalisedStellar.siteRay_inj he <;>
    first
    | exact absurd hb (by decide)
    | exact ⟨.inl rfl, rfl⟩
    | exact ⟨.inr rfl, rfl⟩
    | exact absurd hc locBR00_not_caseTyped_one
  · rintro ⟨hk | hk, rfl⟩ <;> subst hk
    · exact ⟨locBR00_caseTyped_zero, ⟨0, hatA, rayRef_pair_iff.mp rfl⟩, 2, 0, hatB, by decide,
        by decide, rayRef_pair_iff.mp rfl⟩
    · exact ⟨locBR00_caseTyped_zero, ⟨0, hatB, rayRef_pair_iff.mp rfl⟩, 0, 0, hatA, by decide,
        by decide, rayRef_pair_iff.mp rfl⟩

theorem ce2_altIn_unique {k : Nat} {d d' : StableSite} (h : AltIn locBR00 ce2Member ce2Test k d)
    (h' : AltIn locBR00 ce2Member ce2Test k d') : d' = d :=
  (ce2_altIn.mp h').2.trans (ce2_altIn.mp h).2.symm

/-- **CE2's test's star is no alternative** (calibration; ledger S0.H3c). -/
theorem ce2_not_altIn_test (d : StableSite) : ¬ AltIn locBR00 ce2Member ce2Test 1 d := fun h => by
  rcases (ce2_altIn.mp h).1 with h | h <;> exact absurd h (by decide)

/-- **The keys of CE2's partners** (calibration; ledger S0.H3c): the member's bundle `(d, y, −)`
and the test's ray. -/
theorem ce2_skelOf_partner {k p j q : Nat} {K K₁ : SkelKey}
    (hp : PartnerC locBR00 (pairUnion ce2Member ce2Test) k p j q)
    (hk : SkelOf locBR00 ce2Member ce2Test k p K) (hj : SkelOf locBR00 ce2Member ce2Test j q K₁) :
    (K = .bundle false (rootSite 0) (rootSite 1) false ∧ K₁ = .ray 1 0) ∨
      (K = .ray 1 0 ∧ K₁ = .bundle false (rootSite 0) (rootSite 1) false) := by
  have hd : AltIn locBR00 ce2Member ce2Test 0 (rootSite 0) := ce2_altIn.mpr ⟨.inl rfl, rfl⟩
  have hm : ∀ K, SkelOf locBR00 ce2Member ce2Test 0 1 K ↔
      K = .bundle false (rootSite 0) (rootSite 1) false := fun K =>
    skelOf_iff_of_altIn (t := lTerm) hd (fun _ h => ce2_altIn_unique hd h) rfl K
  have ht : ∀ K, SkelOf locBR00 ce2Member ce2Test 1 0 K ↔ K = .ray 1 0 := fun K =>
    skelOf_iff_of_not_altIn ce2_not_altIn_test K
  rcases ce2_partnerC hp with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  · exact .inl ⟨(hm K).mp hk, (ht K₁).mp hj⟩
  · exact .inr ⟨(ht K).mp hk, (hm K₁).mp hj⟩

/-- **A `+` ray of one of CE2's member's stars** (calibration; ledger S0.H3c). -/
theorem ce2_guardAt_member {i p : Nat} {d : StableSite} {g : Term signature}
    (h : GuardAt ce2Member i d p g) : p = 0 ∧ ((i = 0 ∧ g = hatA) ∨ (i = 1 ∧ g = hatB)) := by
  have h' : (pairUnion ce2Member ce2Test).rayRef (2 * i) p =
      some (LocalisedStellar.siteRay true d g) := by
    rw [rayRef_pairUnion_even]
    exact h
  rcases ce2_rayRef h' with ⟨hk, rfl, he⟩ | ⟨hk, rfl, he⟩ | ⟨hk, rfl, he⟩ | ⟨hk, rfl, he⟩ |
    ⟨hk, rfl, he⟩ <;>
  obtain ⟨hb, -, hg⟩ := LocalisedStellar.siteRay_inj he <;>
  first
  | exact absurd hb (by decide)
  | (exfalso; omega)
  | exact ⟨rfl, .inl ⟨by omega, hg⟩⟩
  | exact ⟨rfl, .inr ⟨by omega, hg⟩⟩

/-- **H3_c on CE2** (calibration; ledger S0.H3c; record 7295017810 §2): the member's split is
well-shaped, the test has none, and the one partner pair satisfies (ii) and (iii). -/
theorem ce2_h3c : H3c locBR00 ce2Member ce2Test where
  splitsMember :=
    { oneGuard := fun _ _ _ _ _ _ _ h h' =>
        (ce2_guardAt_member h).1.trans (ce2_guardAt_member h').1.symm
      disjoint := fun _ _ _ _ _ hne _ _ _ _ h h' => by
        rcases (ce2_guardAt_member h).2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          rcases (ce2_guardAt_member h').2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact absurd rfl hne
        · exact not_unifiable_hatA_hatB
        · exact not_unifiable_hatB_hatA
        · exact absurd rfl hne
      oneSplit := fun i d d' hi hi' =>
        (ce2_altIn.mp (altIn_member (T := ce2Test) |>.mpr hi)).2.trans
          (ce2_altIn.mp (altIn_member (T := ce2Test) |>.mpr hi')).2.symm
      even := fun i i' d s s' hi hi' hs hs' => by
        have h₁ := (ce2_altIn.mp (altIn_member (T := ce2Test) |>.mpr hi)).1
        have h₂ := (ce2_altIn.mp (altIn_member (T := ce2Test) |>.mpr hi')).1
        obtain ⟨r, hr, rfl⟩ := stars_eq_some hs
        obtain ⟨r', hr', rfl⟩ := stars_eq_some hs'
        have hi0 : i = 0 ∨ i = 1 := by
          rcases h₁ with hk | hk
          · exact .inl (by omega)
          · exact .inr (by omega)
        have hi0' : i' = 0 ∨ i' = 1 := by
          rcases h₂ with hk | hk
          · exact .inl (by omega)
          · exact .inr (by omega)
        rcases hi0 with rfl | rfl <;> rcases hi0' with rfl | rfl <;>
        obtain rfl := (Option.some.inj hr).symm <;> obtain rfl := (Option.some.inj hr').symm <;>
        exact evenProfiles_listStar ⟨sameSignedSite_siteRay, sameSignedSite_siteRay, trivial⟩ }
  splitsTest := splitsWellShaped_of_noAlt fun i d hi =>
    ce2_not_altIn_test d (by
      have := altIn_test (M := ce2Member) (T := ce2Test) (L := locBR00) (j := i) (d := d) |>.mpr hi
      have hi0 := (ce2_altIn.mp this).1
      exfalso
      rcases hi0 with h | h <;> omega)
  skeleton k p k' p' j q j' q' K K₁ K₂ hk hk' hp hp' hj hj' := by
    rcases ce2_skelOf_partner hp hk hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases ce2_skelOf_partner hp' hk' hj' with ⟨h, rfl⟩ | ⟨h, rfl⟩ <;>
      first | rfl | cases h
  oneRayPerStar k p j q q' hp hp' := by
    have h₁ := ce2_partnerC hp
    have h₂ := ce2_partnerC hp'
    omega

/-- **The stars of CE2's union** (calibration; ledger S0.psh). -/
theorem ce2_occurs {k : Nat} (h : Occurs (pairUnion ce2Member ce2Test) k) :
    k = 0 ∨ k = 1 ∨ k = 2 := by
  have h' := occurs_pair_iff.mp h
  have e₁ : ce2MemberRays.length = 2 := rfl
  have e₂ : ce2TestRays.length = 1 := rfl
  rw [e₁, e₂] at h'
  rcases h' with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩
  · rcases Nat.lt_or_ge (k / 2) 1 with h | h
    · exact .inl (by omega)
    · exact .inr (.inr (by omega))
  · exact .inr (.inl (by omega))

/-- **CE2's skeleton is a tree: one edge, from the member's split to the test's star**
(calibration; ledger S0.H3c; record 7295017810 §2). -/
theorem ce2_skeletonTree : SkeletonTree locBR00 ce2Member ce2Test := by
  have hlink : ∀ {K K'}, SkelLink locBR00 ce2Member ce2Test K K' →
      (K = .bundle false (rootSite 0) (rootSite 1) false ∧ K' = .ray 1 0) ∨
        (K = .ray 1 0 ∧ K' = .bundle false (rootSite 0) (rootSite 1) false) :=
    fun ⟨_, _, _, _, hk, hj, hp⟩ => ce2_skelOf_partner hp hk hj
  refine skeletonTree_of_star (.alt false (rootSite 0)) (fun K K' h => ?_)
    (fun K₁ K₁' K₂ K₂' h₁ h₂ hv hC => ?_) (fun V ⟨k, hk, hV⟩ => ?_)
  · rcases hlink h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .inl ⟨rfl, by decide⟩
    · exact .inr ⟨by decide, rfl⟩
  · rcases hlink h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd rfl hC
    · rcases hlink h₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact absurd hv (by decide)
      · exact ⟨rfl, rfl⟩
  · rcases ce2_occurs hk with rfl | rfl | rfl
    · have hd := ce2_altIn.mpr ⟨.inl rfl, rfl⟩
      exact .inl ((vertexLabelOf_iff_of_altIn hd (fun _ h => ce2_altIn_unique hd h) V).mp hV)
    · have hV' := (vertexLabelOf_iff_of_noAlt ce2_not_altIn_test V).mp hV
      subst hV'
      have hd := ce2_altIn.mpr ⟨.inl rfl, rfl⟩
      exact .inr ⟨_, _, ⟨0, 1, 1, 0,
        (skelOf_iff_of_altIn (t := lTerm) hd (fun _ h => ce2_altIn_unique hd h) rfl _).mpr rfl,
        (skelOf_iff_of_not_altIn ce2_not_altIn_test _).mpr rfl, ce2_partnerC_l⟩, rfl, rfl⟩
    · have hd := ce2_altIn.mpr ⟨.inr rfl, rfl⟩
      exact .inl ((vertexLabelOf_iff_of_altIn hd (fun _ h => ce2_altIn_unique hd h) V).mp hV)

/-- **CE2 breaks `BundleRaysReached`** (calibration; ledger S0.H3c; record 7295017810 §2): the
member's first alternative meets the bundle `(y, −)` in `−y(l)`, which has a partner, and its second
alternative's ray there, `−y(r)`, has none. -/
theorem ce2_not_bundleRaysReached : ¬ BundleRaysReached locBR00 ce2Member ce2Test := fun h => by
  rcases h 0 2 (rootSite 0) 1 false (rootSite 1) lTerm (ce2_altIn.mpr ⟨.inl rfl, rfl⟩)
      (ce2_altIn.mpr ⟨.inr rfl, rfl⟩) rfl rfl ⟨1, 0, ce2_partnerC_l⟩ with h | ⟨p', t', hr, j, q, hp⟩
  · exact locBR00_not_caseTyped_one h
  · rcases ce2_partnerC hp with ⟨h₁, -⟩ | ⟨h₁, -⟩ <;> exact absurd h₁ (by decide)

/-- **CE2's member is typed at `locBR00`** (calibration; ledger S0.universe). -/
theorem ce2_typed_member : Typed b4Signature locBR00 ce2Member :=
  typed_stars fun s hs => ⟨fun _ => none, fun r hr => by
    simp only [ce2MemberRays, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hr <;>
      rcases hr with rfl | rfl
    all_goals first
      | exact rayTyped_siteRay_of_sort locBR00_sites_zero rfl inT_hatA
      | exact rayTyped_siteRay_of_sort locBR00_sites_zero rfl inT_hatB
      | exact rayTyped_siteRay_of_r00 locBR00_sites_one rfl (r00Payload_branch _)⟩

/-- **CE2's test is typed at `locBR00`** (calibration; ledger S0.universe). -/
theorem ce2_typed_test : Typed b4Signature locBR00 ce2Test :=
  typed_stars fun s hs => ⟨fun _ => none, fun r hr => by
    simp only [ce2TestRays, List.mem_cons, List.not_mem_nil, or_false] at hs
    subst hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    subst hr
    exact rayTyped_siteRay_of_r00 locBR00_sites_one rfl (r00Payload_branch _)⟩

/-- **CE2 is in `𝒰_c` without its finiteness clause** (calibration; ledger S0.universe; record
7295017810 §2, "The pair is typed, H3_c holds"). -/
theorem ce2_pairUniverseCore : PairUniverseCore locBR00 ce2Member ce2Test :=
  ⟨⟨ce2_typed_member, _, supportBelow_stars _⟩, ⟨ce2_typed_test, _, supportBelow_stars _⟩, ce2_h3c⟩

/-- **The link of CE2: `−y(l)` of the member's first alternative, `+y(l)` of the test**
(calibration; ledger S0.psh). -/
def ce2Link : LinkEdge (pairUnion ce2Member ce2Test) (DualC locBR00) where
  source := 0
  target := 1
  left := ⟨_, _, rfl, ⟨1, by decide⟩⟩
  right := ⟨_, _, rfl, ⟨0, by decide⟩⟩
  link := dualC_siteRay_iff.mpr ⟨rfl, rfl, plainTerm_branchTerm _, plainTerm_branchTerm _,
    .inr (unifiable_refl _)⟩

/-- **CE2's first diagram: its second alternative `[+d(b̂), −y(r)]` alone** (calibration; ledger
S0.psh; record 7295017810 §2): its `−y(r)` has no partner, so it is saturated alone. -/
def ce2DiagramAlone : PairDiagram locBR00 ce2Member ce2Test :=
  LinkDiagram.starOf 2 rfl (n := 0) Fin.elim0 (fun i => i.elim0) (fun i => i.elim0)

/-- **CE2's second diagram: its first alternative `[+d(â), −y(l)]` linked to the test**
(calibration; ledger S0.psh; record 7295017810 §2). -/
def ce2DiagramLinked : PairDiagram locBR00 ce2Member ce2Test :=
  LinkDiagram.starOf 0 rfl (n := 1) (fun _ => ce2Link) (fun _ => rfl)
    (fun i j _ => Fin.ext (by have := i.isLt; have := j.isLt; omega))

/-- **No link of CE2 ends at its member's second alternative** (calibration; ledger S0.duality). -/
theorem ce2_noLinkAt_two (d : LinkEdge (pairUnion ce2Member ce2Test) (DualC locBR00)) :
    d.source ≠ 2 ∧ d.target ≠ 2 := by
  have h := ce2_partnerC ⟨_, _, d.left.rayRef_eq, d.right.rayRef_eq, d.link⟩
  constructor <;> intro he <;> omega

/-- **CE2's two diagrams are correct and saturated** (calibration; ledger S0.psh; record 7295017810
§2). -/
theorem ce2Diagrams_correctSaturated :
    ce2DiagramAlone.CorrectSaturated ∧ ce2DiagramLinked.CorrectSaturated := by
  refine ⟨⟨LinkDiagram.starOf_correct (fun x => .var x) (fun i => i.elim0) (fun i => i.elim0),
    LinkDiagram.starOf_saturated (fun p hp => ?_) (fun i => i.elim0)⟩,
    ⟨LinkDiagram.starOf_correct (fun x => .var x) (fun _ x => .var x) (fun _ => rfl),
    LinkDiagram.starOf_saturated (fun p hp => ?_) (fun i p hp => ?_)⟩⟩
  · obtain ⟨j, q, hp⟩ := hp
    have := ce2_partnerC hp
    exfalso; omega
  · obtain ⟨j, q, hp⟩ := hp
    have h := ce2_partnerC hp
    exact ⟨⟨0, Nat.one_pos⟩, show 1 = p by omega⟩
  · obtain ⟨j, q, hp⟩ := hp
    have h := ce2_partnerC (show PartnerC locBR00 (pairUnion ce2Member ce2Test) 1 p j q from hp)
    show p = 0
    omega

/-- **A saturated diagram of CE2 with a vertex on its member's first alternative is that
alternative linked to the test** (calibration; ledger S0.psh). -/
theorem ce2_saturated_shape_linked (δ : PairDiagram locBR00 ce2Member ce2Test)
    (hsat : δ.Saturated) (m : Fin δ.graph.vertexCount) (hm : δ.map.vertex m = 0) :
    ∃ (t : Fin δ.graph.vertexCount) (e : Fin δ.graph.edgeCount) (b : Bool),
      δ.map.vertex t = 1 ∧ δ.map.endPort e b = ⟨m, 1⟩ ∧ δ.map.endPort e (!b) = ⟨t, 0⟩ ∧
        (∀ v, v = m ∨ v = t) ∧ ∀ f, f = e := by
  obtain ⟨e₁, b₁, he₁⟩ := δ.used_of_hasPartner hsat (v := m) (p := 1)
    (by rw [hm]; exact ⟨1, 0, ce2_partnerC_l⟩)
  have hp₁ := ce2_partnerC (δ.partnerC_far he₁)
  rw [hm] at hp₁
  have ht : δ.map.vertex (δ.map.endPort e₁ (!b₁)).vertex = 1 ∧
      (δ.map.endPort e₁ (!b₁)).position = 0 := by
    constructor <;> rcases hp₁ with h | h <;> first | (exfalso; omega) | exact h.2.2.1 |
      exact h.2.2.2
  have hf₁ : δ.map.endPort e₁ (!b₁) = ⟨(δ.map.endPort e₁ (!b₁)).vertex, 0⟩ :=
    rayPort_ext rfl ht.2
  refine ⟨_, e₁, b₁, ht.1, he₁, hf₁, ?_⟩
  have key : ∀ e b, ((δ.map.endPort e b).vertex = m → e = e₁ ∧ b = b₁) ∧
      ((δ.map.endPort e b).vertex = (δ.map.endPort e₁ (!b₁)).vertex → e = e₁ ∧ b = !b₁) := by
    intro e b
    obtain ⟨j, q, hpe⟩ := δ.hasPartner_endPort e b
    have hpe' := ce2_partnerC hpe
    refine ⟨fun hv => ?_, fun hv => ?_⟩
    · rw [hv, hm] at hpe'
      have hq : (δ.map.endPort e b).position = 1 := by
        rcases hpe' with h | h <;> first | (exfalso; omega) | exact h.2.1
      exact δ.rayInjective e e₁ b b₁ ((rayPort_ext hv hq).trans he₁.symm)
    · rw [hv, ht.1] at hpe'
      have hq : (δ.map.endPort e b).position = 0 := by
        rcases hpe' with h | h <;> first | (exfalso; omega) | exact h.2.1
      exact δ.rayInjective e e₁ b (!b₁) (rayPort_ext hv (hq.trans ht.2.symm))
  let A : Fin δ.graph.vertexCount → Prop := fun v => v = m ∨ v = (δ.map.endPort e₁ (!b₁)).vertex
  have step : ∀ e b, A (δ.map.endPort e b).vertex → A (δ.map.endPort e (!b)).vertex := by
    intro e b h
    rcases h with h | h
    · obtain ⟨rfl, rfl⟩ := (key e b).1 h
      exact .inr rfl
    · obtain ⟨rfl, rfl⟩ := (key e b).2 h
      rw [Bool.not_not, he₁]
      exact .inl rfl
  have hall : ∀ v, A v := δ.connected.forall_of_closed A m (.inl rfl)
    (fun e => ⟨fun h => step e false h, fun h => step e true h⟩)
  refine ⟨hall, fun f => ?_⟩
  rcases hall (δ.map.endPort f false).vertex with h | h
  · exact ((key f false).1 h).1
  · exact ((key f false).2 h).1

/-- **Every saturated diagram of CE2 is laid out as one of its two diagrams** (calibration; ledger
S0.psh; record 7295017810 §2): the second alternative alone, or the first linked to the test. -/
theorem ce2_saturated_shape (δ : PairDiagram locBR00 ce2Member ce2Test) (hsat : δ.Saturated) :
    (∃ m, δ.map.vertex m = 2 ∧ (∀ v, v = m) ∧ δ.graph.edgeCount = 0) ∨
      ∃ (m t : Fin δ.graph.vertexCount) (e : Fin δ.graph.edgeCount) (b : Bool),
        δ.map.vertex m = 0 ∧ δ.map.vertex t = 1 ∧ δ.map.endPort e b = ⟨m, 1⟩ ∧
          δ.map.endPort e (!b) = ⟨t, 0⟩ ∧ (∀ v, v = m ∨ v = t) ∧ ∀ f, f = e := by
  let v₀ : Fin δ.graph.vertexCount := ⟨0, δ.connected.1⟩
  rcases ce2_occurs (δ.map.vertexDefined v₀) with h₀ | h₀ | h₀
  · obtain ⟨t, e, b, h₁, h₂, h₃, h₄, h₅⟩ := ce2_saturated_shape_linked δ hsat v₀ h₀
    exact .inr ⟨v₀, t, e, b, h₀, h₁, h₂, h₃, h₄, h₅⟩
  · obtain ⟨e, b, he⟩ := δ.used_of_hasPartner hsat (v := v₀) (p := 0)
      (by rw [h₀]; exact ⟨0, 1, ce2_partnerC_l.symm⟩)
    have hp := ce2_partnerC (δ.partnerC_far he)
    rw [h₀] at hp
    have hm : δ.map.vertex (δ.map.endPort e (!b)).vertex = 0 := by
      rcases hp with h | h <;> first | (exfalso; omega) | exact h.2.2.1
    obtain ⟨t, e', b', h₁, h₂, h₃, h₄, h₅⟩ := ce2_saturated_shape_linked δ hsat _ hm
    exact .inr ⟨_, t, e', b', hm, h₁, h₂, h₃, h₄, h₅⟩
  · exact .inl ⟨v₀, h₀, δ.eq_of_noLinkAt v₀ (fun d => h₀ ▸ ce2_noLinkAt_two d)⟩

/-- **Every correct saturated diagram of CE2 has one of its two diagrams' trace shadows**
(calibration; ledger S0.psh; record 7295017810 §2). -/
theorem ce2_shadowEquiv (δ : PairDiagram locBR00 ce2Member ce2Test) (hsat : δ.Saturated) :
    ShadowEquiv locBR00 ce2Member ce2Test δ ce2DiagramAlone ∨
      ShadowEquiv locBR00 ce2Member ce2Test δ ce2DiagramLinked := by
  rcases ce2_saturated_shape δ hsat with ⟨m, hm, hall, hz⟩ | ⟨m, t, e, b, hm, ht, he, hf, hv, hef⟩
  · refine .inl (shadowEquiv_starOf δ m Fin.elim0 Fin.elim0 Fin.elim0 (fun i => i.elim0)
      (fun i => i.elim0) (fun v => .inl (hall v)) (fun f => ?_) (fun i => i.elim0)
      (fun i => i.elim0) (fun lab => by rw [hm]) (fun i => i.elim0) (fun i => i.elim0)
      (fun i => i.elim0))
    exact (Nat.not_lt_zero _ (Nat.lt_of_lt_of_eq f.isLt hz)).elim
  · have hmt : m ≠ t := fun h => by rw [h, ht] at hm; exact absurd hm (by decide)
    refine .inr (shadowEquiv_starOf δ m (fun _ => t) (fun _ => e) (fun _ => b) (fun _ => he)
      (fun _ => hf) (fun v => (hv v).imp id fun h => ⟨⟨0, Nat.one_pos⟩, h⟩)
      (fun f => ⟨⟨0, Nat.one_pos⟩, hef f⟩) (fun _ => hmt)
      (fun i j _ => Fin.ext (by have := i.isLt; have := j.isLt; omega))
      (fun lab => by rw [hm]) (fun _ lab => by rw [ht]; rfl) (fun _ lab => by rw [hm])
      (fun _ lab => by rw [ht]; rfl))

/-- **CE2's two diagrams are in two shadow classes** (calibration; ledger S0.psh): they have one
vertex and two. -/
theorem ce2_not_shadowEquiv :
    ¬ ShadowEquiv locBR00 ce2Member ce2Test ce2DiagramAlone ce2DiagramLinked ∧
      ¬ ShadowEquiv locBR00 ce2Member ce2Test ce2DiagramLinked ce2DiagramAlone :=
  ⟨fun ⟨i⟩ => absurd (IndexBijection.eq_of_fin i.vertex) (by decide),
    fun ⟨i⟩ => absurd (IndexBijection.eq_of_fin i.vertex) (by decide)⟩

/-- **CE2 has two shadow classes** (calibration; ledger S0.psh; record 7295017810 §2, "2 diagrams in
2 classes"). -/
theorem ce2_shadowClassCount_two : ShadowClassCount locBR00 ce2Member ce2Test 2 := by
  refine ⟨fun i => if i.val = 0 then ce2DiagramAlone else ce2DiagramLinked, fun i => ?_,
    fun i j h => ?_, fun δ hδ => ?_⟩
  · rcases fin_two_eq i with rfl | rfl
    · exact ce2Diagrams_correctSaturated.1
    · exact ce2Diagrams_correctSaturated.2
  · rcases fin_two_eq i with rfl | rfl <;> rcases fin_two_eq j with rfl | rfl
    · rfl
    · exact absurd h ce2_not_shadowEquiv.1
    · exact absurd h ce2_not_shadowEquiv.2
    · rfl
  · rcases ce2_shadowEquiv δ hδ.2 with h | h
    · exact ⟨⟨0, Nat.succ_pos 1⟩, h⟩
    · exact ⟨⟨1, Nat.lt_succ_self 1⟩, h⟩

/-- **CE2 fails `P_sh`** (calibration; ledger S0.psh; record 7295017810 §2): its two correct
saturated diagrams have one vertex and two, so no one shadow class holds both. -/
theorem ce2_not_psh : ¬ PSh locBR00 ce2Member ce2Test := by
  rintro ⟨-, rep, -, -, hcov⟩
  obtain ⟨i, ⟨e₁⟩⟩ := hcov _ ce2Diagrams_correctSaturated.1
  obtain ⟨j, ⟨e₂⟩⟩ := hcov _ ce2Diagrams_correctSaturated.2
  have hij : i = j := Fin.ext (by have := i.isLt; have := j.isLt; omega)
  subst hij
  have h₁ := IndexBijection.eq_of_fin e₁.vertex
  have h₂ := IndexBijection.eq_of_fin e₂.vertex
  exact absurd (h₁.trans h₂.symm) (by decide)

/-- **CE2, F3's counterexample to the single shadow at an R00 site** (fixture;
ledger S0.H3c; record 7295017810 §2; review of #481, §3): the pair is in `𝒰_c` without its
finiteness clause (typed, H3_c), its skeleton is a tree (one edge), `BundleRaysReached` fails, its
two diagrams are correct and saturated, there are two shadow classes, and the pair fails. So the
single shadow over a tree without `BundleRaysReached` is false at R00 sites. -/
def fixtureCE2 : Prop :=
  PairUniverseCore locBR00 ce2Member ce2Test ∧ SkeletonTree locBR00 ce2Member ce2Test ∧
    ¬ BundleRaysReached locBR00 ce2Member ce2Test ∧
    ce2DiagramAlone.CorrectSaturated ∧ ce2DiagramLinked.CorrectSaturated ∧
    ShadowClassCount locBR00 ce2Member ce2Test 2 ∧ ¬ PSh locBR00 ce2Member ce2Test

/-- **CE2, proved** (calibration; ledger S0.H3c; record 7295017810 §2). -/
theorem fixtureCE2_holds : fixtureCE2 :=
  ⟨ce2_pairUniverseCore, ce2_skeletonTree, ce2_not_bundleRaysReached,
    ce2Diagrams_correctSaturated.1, ce2Diagrams_correctSaturated.2, ce2_shadowClassCount_two,
    ce2_not_psh⟩

/-! ## Two rays at one `(site, sign)` count as two (`fixtureTwoRaysCountTwice`) -/

/-- **A ground pair** (support; ledger S0.duality). -/
theorem ground_dot {t u : Term signature} (ht : Term.Ground t) (hu : Term.Ground u) :
    Term.Ground (dot t u) := fun i => by
  show Term.Ground (if i.val = 0 then t else u)
  split
  · exact ht
  · exact hu

/-- **Pairs are equal iff their components are** (support; ledger S0.duality). -/
theorem dot_eq_dot_iff {t u t' u' : Term signature} : dot t u = dot t' u' ↔ t = t' ∧ u = u' :=
  ⟨dot_inj, fun ⟨h₁, h₂⟩ => h₁ ▸ h₂ ▸ rfl⟩

/-- **No pair is `l` or `r`** (support; ledger S0.duality). -/
theorem dot_ne_branchTerm' (t u : Term signature) (b : Branch) : dot t u ≠ branchTerm b := by
  intro h
  cases b <;> (unfold dot branchTerm at h; injection h with h₁; injection h₁ with h₂; omega)

theorem ground_lTerm : Term.Ground lTerm := ground_branchTerm _
theorem ground_rTerm : Term.Ground rTerm := ground_branchTerm _
theorem plainTerm_lTerm : PlainTerm lTerm := plainTerm_branchTerm _
theorem plainTerm_rTerm : PlainTerm rTerm := plainTerm_branchTerm _
theorem dot_ne_lTerm (t u : Term signature) : dot t u ≠ lTerm := dot_ne_branchTerm' t u _
theorem dot_ne_rTerm (t u : Term signature) : dot t u ≠ rTerm := dot_ne_branchTerm' t u _
theorem lTerm_ne_dot (t u : Term signature) : lTerm ≠ dot t u := (dot_ne_lTerm t u).symm
theorem rTerm_ne_dot (t u : Term signature) : rTerm ≠ dot t u := (dot_ne_rTerm t u).symm
theorem rTerm_ne_lTerm : rTerm ≠ lTerm := lTerm_ne_rTerm.symm

/-- **The rays of the multiplicity fixture's union** (calibration; ledger S0.psh). -/
theorem mult_rayRef {k p : Nat} {x : Term signature}
    (h : (pairUnion multMember multTest).rayRef k p = some x) :
    (k = 0 ∧ p = 0 ∧ x = plusRay (rootSite 0) hatA) ∨
    (k = 0 ∧ p = 1 ∧ x = minusRay (rootSite 2) lTerm) ∨
    (k = 0 ∧ p = 2 ∧ x = minusRay (rootSite 2) rTerm) ∨
    (k = 2 ∧ p = 0 ∧ x = plusRay (rootSite 0) hatB) ∨
    (k = 2 ∧ p = 1 ∧ x = minusRay (rootSite 2) (dot lTerm lTerm)) ∨
    (k = 2 ∧ p = 2 ∧ x = minusRay (rootSite 2) (dot rTerm rTerm)) ∨
    (k = 4 ∧ p = 0 ∧ x = minusRay (rootSite 1) X) ∨
    (k = 1 ∧ p = 0 ∧ x = minusRay (rootSite 0) X) ∨
    (k = 3 ∧ p = 0 ∧ x = plusRay (rootSite 1) hatA) ∨
    (k = 3 ∧ p = 1 ∧ x = plusRay (rootSite 2) lTerm) ∨
    (k = 3 ∧ p = 2 ∧ x = plusRay (rootSite 2) rTerm) ∨
    (k = 5 ∧ p = 0 ∧ x = plusRay (rootSite 1) hatB) ∨
    (k = 5 ∧ p = 1 ∧ x = plusRay (rootSite 2) (dot lTerm lTerm)) ∨
    (k = 5 ∧ p = 2 ∧ x = plusRay (rootSite 2) (dot lTerm rTerm)) := by
  rw [multMember, multTest, rayRef_pair_iff] at h
  simpa only [pairTable, sideTable, rowTable, List.cons_append, List.nil_append, List.mem_cons,
    Prod.mk.injEq, List.not_mem_nil, or_false, Nat.reduceAdd] using h

/-- **The partners of the multiplicity fixture's union** (calibration; ledger S0.duality): `+i` of
each member alternative and the test's `−i(v)`; `−y(l)`, `−y(r)` and `−y(l·l)` and the test's `+y`
ray with their payload; and the member's `−d(w)` and each test alternative's `+d`. The member's
`−y(r·r)` and the test's `+y(l·r)` have none. -/
theorem mult_partnerC {k p j q : Nat}
    (h : PartnerC locMult (pairUnion multMember multTest) k p j q) :
    (k = 0 ∧ p = 0 ∧ j = 1 ∧ q = 0) ∨ (k = 2 ∧ p = 0 ∧ j = 1 ∧ q = 0) ∨
    (k = 0 ∧ p = 1 ∧ j = 3 ∧ q = 1) ∨ (k = 0 ∧ p = 2 ∧ j = 3 ∧ q = 2) ∨
    (k = 2 ∧ p = 1 ∧ j = 5 ∧ q = 1) ∨ (k = 4 ∧ p = 0 ∧ j = 3 ∧ q = 0) ∨
    (k = 4 ∧ p = 0 ∧ j = 5 ∧ q = 0) ∨
    (k = 1 ∧ p = 0 ∧ j = 0 ∧ q = 0) ∨ (k = 1 ∧ p = 0 ∧ j = 2 ∧ q = 0) ∨
    (k = 3 ∧ p = 1 ∧ j = 0 ∧ q = 1) ∨ (k = 3 ∧ p = 2 ∧ j = 0 ∧ q = 2) ∨
    (k = 5 ∧ p = 1 ∧ j = 2 ∧ q = 1) ∨ (k = 3 ∧ p = 0 ∧ j = 4 ∧ q = 0) ∨
    (k = 5 ∧ p = 0 ∧ j = 4 ∧ q = 0) := by
  obtain ⟨x, y, hx, hy, hd⟩ := h
  rcases mult_rayRef hx with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ <;>
  rcases mult_rayRef hy with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ <;>
  simp_all [dualC_siteRay_iff, rootSite_eq_iff, locMult_not_caseTyped_two,
    unifiable_iff_eq_of_ground, ground_lTerm, ground_rTerm, ground_dot, dot_eq_dot_iff,
    lTerm_ne_rTerm, rTerm_ne_lTerm, dot_ne_lTerm, dot_ne_rTerm, lTerm_ne_dot, rTerm_ne_dot]

/-- **The alternatives of the multiplicity fixture** (calibration; ledger S0.H3c): the member's
first two stars, of its split at `i`, and the test's last two, of its split at `d`. -/
theorem mult_altIn {k : Nat} {d : StableSite} :
    AltIn locMult multMember multTest k d ↔
      ((k = 0 ∨ k = 2) ∧ d = rootSite 0) ∨ ((k = 3 ∨ k = 5) ∧ d = rootSite 1) := by
  rw [multMember, multTest, altIn_pair_iff]
  constructor
  · rintro ⟨hc, ⟨p, t, h⟩, -⟩
    rcases mult_rayRef (rayRef_pair_iff.mpr h) with ⟨rfl, -, he⟩ | ⟨rfl, -, he⟩ | ⟨rfl, -, he⟩ |
      ⟨rfl, -, he⟩ | ⟨rfl, -, he⟩ | ⟨rfl, -, he⟩ | ⟨rfl, -, he⟩ | ⟨rfl, -, he⟩ | ⟨rfl, -, he⟩ |
      ⟨rfl, -, he⟩ | ⟨rfl, -, he⟩ | ⟨rfl, -, he⟩ | ⟨rfl, -, he⟩ | ⟨rfl, -, he⟩ <;>
    obtain ⟨hb, rfl, -⟩ := LocalisedStellar.siteRay_inj he <;>
    first
    | exact absurd hb (by decide)
    | exact absurd hc locMult_not_caseTyped_two
    | exact .inl ⟨.inl rfl, rfl⟩
    | exact .inl ⟨.inr rfl, rfl⟩
    | exact .inr ⟨.inl rfl, rfl⟩
    | exact .inr ⟨.inr rfl, rfl⟩
  · rintro (⟨hk | hk, rfl⟩ | ⟨hk | hk, rfl⟩) <;> subst hk
    · exact ⟨locMult_caseTyped_zero, ⟨0, hatA, rayRef_pair_iff.mp rfl⟩, 2, 0, hatB, by decide,
        by decide, rayRef_pair_iff.mp rfl⟩
    · exact ⟨locMult_caseTyped_zero, ⟨0, hatB, rayRef_pair_iff.mp rfl⟩, 0, 0, hatA, by decide,
        by decide, rayRef_pair_iff.mp rfl⟩
    · exact ⟨locMult_caseTyped_one, ⟨0, hatA, rayRef_pair_iff.mp rfl⟩, 5, 0, hatB, by decide,
        by decide, rayRef_pair_iff.mp rfl⟩
    · exact ⟨locMult_caseTyped_one, ⟨0, hatB, rayRef_pair_iff.mp rfl⟩, 3, 0, hatA, by decide,
        by decide, rayRef_pair_iff.mp rfl⟩

theorem mult_altIn_unique {k : Nat} {d d' : StableSite} (h : AltIn locMult multMember multTest k d)
    (h' : AltIn locMult multMember multTest k d') : d' = d := by
  rcases mult_altIn.mp h with ⟨hk, rfl⟩ | ⟨hk, rfl⟩ <;>
    rcases mult_altIn.mp h' with ⟨hk', rfl⟩ | ⟨hk', rfl⟩ <;> first | rfl | (exfalso; omega)

/-- **The keys of the multiplicity fixture's rays with partners** (calibration; ledger S0.H3c). -/
theorem mult_skelOf {k p : Nat} {K : SkelKey}
    (hp : ∃ j q, PartnerC locMult (pairUnion multMember multTest) k p j q)
    (hk : SkelOf locMult multMember multTest k p K) :
    ((k = 0 ∨ k = 2) ∧ p = 0 ∧ K = .bundle false (rootSite 0) (rootSite 0) true) ∨
    ((k = 0 ∨ k = 2) ∧ (p = 1 ∨ p = 2) ∧ K = .bundle false (rootSite 0) (rootSite 2) false) ∨
    ((k = 3 ∨ k = 5) ∧ p = 0 ∧ K = .bundle true (rootSite 1) (rootSite 1) true) ∨
    ((k = 3 ∨ k = 5) ∧ (p = 1 ∨ p = 2) ∧ K = .bundle true (rootSite 1) (rootSite 2) true) ∨
    ((k = 1 ∨ k = 4) ∧ K = .ray k p) := by
  have alt : ∀ {d}, AltIn locMult multMember multTest k d → ∀ {b ℓ t},
      (pairUnion multMember multTest).rayRef k p = some (LocalisedStellar.siteRay b ℓ t) →
      K = .bundle (sideOf k) d ℓ b := fun hd _ _ _ hr' =>
    (skelOf_iff_of_altIn hd (fun _ h => mult_altIn_unique hd h) hr' K).mp hk
  have noalt : (∀ d, ¬ AltIn locMult multMember multTest k d) → K = .ray k p := fun hn =>
    (skelOf_iff_of_not_altIn hn K).mp hk
  obtain ⟨j, q, hpq⟩ := hp
  rcases mult_partnerC hpq with ⟨rfl, rfl, -, -⟩ | ⟨rfl, rfl, -, -⟩ | ⟨rfl, rfl, -, -⟩ |
    ⟨rfl, rfl, -, -⟩ | ⟨rfl, rfl, -, -⟩ | ⟨rfl, rfl, -, -⟩ | ⟨rfl, rfl, -, -⟩ | ⟨rfl, rfl, -, -⟩ |
    ⟨rfl, rfl, -, -⟩ | ⟨rfl, rfl, -, -⟩ | ⟨rfl, rfl, -, -⟩ | ⟨rfl, rfl, -, -⟩ | ⟨rfl, rfl, -, -⟩ |
    ⟨rfl, rfl, -, -⟩
  · exact .inl ⟨.inl rfl, rfl, alt (mult_altIn.mpr (.inl ⟨.inl rfl, rfl⟩)) rfl⟩
  · exact .inl ⟨.inr rfl, rfl, alt (mult_altIn.mpr (.inl ⟨.inr rfl, rfl⟩)) rfl⟩
  · exact .inr (.inl ⟨.inl rfl, .inl rfl, alt (mult_altIn.mpr (.inl ⟨.inl rfl, rfl⟩)) rfl⟩)
  · exact .inr (.inl ⟨.inl rfl, .inr rfl, alt (mult_altIn.mpr (.inl ⟨.inl rfl, rfl⟩)) rfl⟩)
  · exact .inr (.inl ⟨.inr rfl, .inl rfl, alt (mult_altIn.mpr (.inl ⟨.inr rfl, rfl⟩)) rfl⟩)
  · refine .inr (.inr (.inr (.inr ⟨.inr rfl, noalt fun d h => ?_⟩)))
    rcases mult_altIn.mp h with ⟨hk, -⟩ | ⟨hk, -⟩ <;> omega
  · refine .inr (.inr (.inr (.inr ⟨.inr rfl, noalt fun d h => ?_⟩)))
    rcases mult_altIn.mp h with ⟨hk, -⟩ | ⟨hk, -⟩ <;> omega
  · refine .inr (.inr (.inr (.inr ⟨.inl rfl, noalt fun d h => ?_⟩)))
    rcases mult_altIn.mp h with ⟨hk, -⟩ | ⟨hk, -⟩ <;> omega
  · refine .inr (.inr (.inr (.inr ⟨.inl rfl, noalt fun d h => ?_⟩)))
    rcases mult_altIn.mp h with ⟨hk, -⟩ | ⟨hk, -⟩ <;> omega
  · exact .inr (.inr (.inr (.inl ⟨.inl rfl, .inl rfl,
      alt (mult_altIn.mpr (.inr ⟨.inl rfl, rfl⟩)) rfl⟩)))
  · exact .inr (.inr (.inr (.inl ⟨.inl rfl, .inr rfl,
      alt (mult_altIn.mpr (.inr ⟨.inl rfl, rfl⟩)) rfl⟩)))
  · exact .inr (.inr (.inr (.inl ⟨.inr rfl, .inl rfl,
      alt (mult_altIn.mpr (.inr ⟨.inr rfl, rfl⟩)) rfl⟩)))
  · exact .inr (.inr (.inl ⟨.inl rfl, rfl, alt (mult_altIn.mpr (.inr ⟨.inl rfl, rfl⟩)) rfl⟩))
  · exact .inr (.inr (.inl ⟨.inr rfl, rfl, alt (mult_altIn.mpr (.inr ⟨.inr rfl, rfl⟩)) rfl⟩))

/-- **Each partner pair of the multiplicity fixture joins two keys, one of three links**
(calibration; ledger S0.H3c): the member's `(i, +)` bundle and the test's `−i(v)`; the member's
`(y, −)` bundle and the test's `(y, +)` bundle; the member's `−d(w)` and the test's `(d, +)`
bundle. -/
theorem mult_skelOf_partner {k p j q : Nat} {K K₁ : SkelKey}
    (hp : PartnerC locMult (pairUnion multMember multTest) k p j q)
    (hk : SkelOf locMult multMember multTest k p K)
    (hj : SkelOf locMult multMember multTest j q K₁) :
    (K = .bundle false (rootSite 0) (rootSite 0) true ∧ K₁ = .ray 1 0) ∨
    (K = .ray 1 0 ∧ K₁ = .bundle false (rootSite 0) (rootSite 0) true) ∨
    (K = .bundle false (rootSite 0) (rootSite 2) false ∧
      K₁ = .bundle true (rootSite 1) (rootSite 2) true) ∨
    (K = .bundle true (rootSite 1) (rootSite 2) true ∧
      K₁ = .bundle false (rootSite 0) (rootSite 2) false) ∨
    (K = .ray 4 0 ∧ K₁ = .bundle true (rootSite 1) (rootSite 1) true) ∨
    (K = .bundle true (rootSite 1) (rootSite 1) true ∧ K₁ = .ray 4 0) := by
  have h₁ := mult_skelOf ⟨j, q, hp⟩ hk
  have h₂ := mult_skelOf ⟨k, p, hp.symm⟩ hj
  rcases mult_partnerC hp with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
  rcases h₁ with ⟨hk₁, hp₁, rfl⟩ | ⟨hk₁, hp₁, rfl⟩ | ⟨hk₁, hp₁, rfl⟩ | ⟨hk₁, hp₁, rfl⟩ |
    ⟨hk₁, rfl⟩ <;>
  rcases h₂ with ⟨hk₂, hp₂, rfl⟩ | ⟨hk₂, hp₂, rfl⟩ | ⟨hk₂, hp₂, rfl⟩ | ⟨hk₂, hp₂, rfl⟩ |
    ⟨hk₂, rfl⟩ <;>
  first | (exfalso; omega) | decide

/-- **A `+` ray of one of the multiplicity fixture's member's stars** (calibration; ledger S0.H3c).
-/
theorem mult_guardAt_member {i p : Nat} {d : StableSite} {g : Term signature}
    (h : GuardAt multMember i d p g) : p = 0 ∧ ((i = 0 ∧ g = hatA) ∨ (i = 1 ∧ g = hatB)) := by
  have h' : (pairUnion multMember multTest).rayRef (2 * i) p =
      some (LocalisedStellar.siteRay true d g) := by
    rw [rayRef_pairUnion_even]
    exact h
  rcases mult_rayRef h' with ⟨hk, rfl, he⟩ | ⟨hk, rfl, he⟩ | ⟨hk, rfl, he⟩ | ⟨hk, rfl, he⟩ |
    ⟨hk, rfl, he⟩ | ⟨hk, rfl, he⟩ | ⟨hk, rfl, he⟩ | ⟨hk, rfl, he⟩ | ⟨hk, rfl, he⟩ |
    ⟨hk, rfl, he⟩ | ⟨hk, rfl, he⟩ | ⟨hk, rfl, he⟩ | ⟨hk, rfl, he⟩ | ⟨hk, rfl, he⟩ <;>
  obtain ⟨hb, -, hg⟩ := LocalisedStellar.siteRay_inj he <;>
  first
  | exact absurd hb (by decide)
  | (exfalso; omega)
  | exact ⟨rfl, .inl ⟨by omega, hg⟩⟩
  | exact ⟨rfl, .inr ⟨by omega, hg⟩⟩

/-- **A `+` ray at `d` of one of the multiplicity fixture's test's stars** (calibration; ledger
S0.H3c). -/
theorem mult_guardAt_test {i p : Nat} {g : Term signature}
    (h : GuardAt multTest i (rootSite 1) p g) :
    p = 0 ∧ ((i = 1 ∧ g = hatA) ∨ (i = 2 ∧ g = hatB)) := by
  have h' : (pairUnion multMember multTest).rayRef (2 * i + 1) p =
      some (LocalisedStellar.siteRay true (rootSite 1) g) := by
    rw [rayRef_pairUnion_odd]
    exact h
  rcases mult_rayRef h' with ⟨hk, rfl, he⟩ | ⟨hk, rfl, he⟩ | ⟨hk, rfl, he⟩ | ⟨hk, rfl, he⟩ |
    ⟨hk, rfl, he⟩ | ⟨hk, rfl, he⟩ | ⟨hk, rfl, he⟩ | ⟨hk, rfl, he⟩ | ⟨hk, rfl, he⟩ |
    ⟨hk, rfl, he⟩ | ⟨hk, rfl, he⟩ | ⟨hk, rfl, he⟩ | ⟨hk, rfl, he⟩ | ⟨hk, rfl, he⟩ <;>
  obtain ⟨hb, hd, hg⟩ := LocalisedStellar.siteRay_inj he <;>
  first
  | exact absurd hb (by decide)
  | exact absurd (rootSite_eq_iff.mp hd) (by decide)
  | (exfalso; omega)
  | exact ⟨rfl, .inl ⟨by omega, hg⟩⟩
  | exact ⟨rfl, .inr ⟨by omega, hg⟩⟩

/-- **H3_c on the multiplicity fixture** (calibration; ledger S0.H3c; `fixtureTwoRaysCountTwice`'s
first clause): the splits at `i` and at `d` are well-shaped, each key's partners lie in one key, and
no ray meets one star twice. -/
theorem mult_h3c : H3c locMult multMember multTest where
  splitsMember :=
    { oneGuard := fun _ _ _ _ _ _ _ h h' =>
        (mult_guardAt_member h).1.trans (mult_guardAt_member h').1.symm
      disjoint := fun _ _ _ _ _ hne _ _ _ _ h h' => by
        rcases (mult_guardAt_member h).2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          rcases (mult_guardAt_member h').2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact absurd rfl hne
        · exact not_unifiable_hatA_hatB
        · exact not_unifiable_hatB_hatA
        · exact absurd rfl hne
      oneSplit := fun i d d' hi hi' => by
        have h₁ := mult_altIn.mp (altIn_member (T := multTest) |>.mpr hi)
        have h₂ := mult_altIn.mp (altIn_member (T := multTest) |>.mpr hi')
        rcases h₁ with ⟨-, rfl⟩ | ⟨hk, -⟩ <;> rcases h₂ with ⟨-, rfl⟩ | ⟨hk', -⟩ <;>
          first | rfl | (exfalso; omega)
      even := fun i i' d s s' hi hi' hs hs' => by
        have h₁ := mult_altIn.mp (altIn_member (T := multTest) |>.mpr hi)
        have h₂ := mult_altIn.mp (altIn_member (T := multTest) |>.mpr hi')
        obtain ⟨r, hr, rfl⟩ := stars_eq_some hs
        obtain ⟨r', hr', rfl⟩ := stars_eq_some hs'
        have hi0 : i = 0 ∨ i = 1 := by
          rcases h₁ with ⟨hk | hk, -⟩ | ⟨hk, -⟩
          · exact .inl (by omega)
          · exact .inr (by omega)
          · exfalso; omega
        have hi0' : i' = 0 ∨ i' = 1 := by
          rcases h₂ with ⟨hk | hk, -⟩ | ⟨hk, -⟩
          · exact .inl (by omega)
          · exact .inr (by omega)
          · exfalso; omega
        rcases hi0 with rfl | rfl <;> rcases hi0' with rfl | rfl <;>
        obtain rfl := (Option.some.inj hr).symm <;> obtain rfl := (Option.some.inj hr').symm <;>
        exact evenProfiles_listStar
          ⟨sameSignedSite_siteRay, sameSignedSite_siteRay, sameSignedSite_siteRay, trivial⟩ }
  splitsTest :=
    { oneGuard := fun i d hi p p' g g' h h' => by
        have h₁ := mult_altIn.mp (altIn_test (M := multMember) |>.mpr hi)
        rcases h₁ with ⟨hk, -⟩ | ⟨-, rfl⟩
        · exfalso; omega
        · exact (mult_guardAt_test h).1.trans (mult_guardAt_test h').1.symm
      disjoint := fun i i' d hi hi' hne p p' g g' h h' => by
        have h₁ := mult_altIn.mp (altIn_test (M := multMember) |>.mpr hi)
        rcases h₁ with ⟨hk, -⟩ | ⟨-, rfl⟩
        · exfalso; omega
        · rcases (mult_guardAt_test h).2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            rcases (mult_guardAt_test h').2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact absurd rfl hne
          · exact not_unifiable_hatA_hatB
          · exact not_unifiable_hatB_hatA
          · exact absurd rfl hne
      oneSplit := fun i d d' hi hi' => by
        have h₁ := mult_altIn.mp (altIn_test (M := multMember) |>.mpr hi)
        have h₂ := mult_altIn.mp (altIn_test (M := multMember) |>.mpr hi')
        rcases h₁ with ⟨hk, -⟩ | ⟨-, rfl⟩ <;> rcases h₂ with ⟨hk', -⟩ | ⟨-, rfl⟩ <;>
          first | rfl | (exfalso; omega)
      even := fun i i' d s s' hi hi' hs hs' => by
        have h₁ := mult_altIn.mp (altIn_test (M := multMember) |>.mpr hi)
        have h₂ := mult_altIn.mp (altIn_test (M := multMember) |>.mpr hi')
        obtain ⟨r, hr, rfl⟩ := stars_eq_some hs
        obtain ⟨r', hr', rfl⟩ := stars_eq_some hs'
        have hi0 : i = 1 ∨ i = 2 := by
          rcases h₁ with ⟨hk, -⟩ | ⟨hk | hk, -⟩
          · exfalso; omega
          · exact .inl (by omega)
          · exact .inr (by omega)
        have hi0' : i' = 1 ∨ i' = 2 := by
          rcases h₂ with ⟨hk, -⟩ | ⟨hk | hk, -⟩
          · exfalso; omega
          · exact .inl (by omega)
          · exact .inr (by omega)
        rcases hi0 with rfl | rfl <;> rcases hi0' with rfl | rfl <;>
        obtain rfl := (Option.some.inj hr).symm <;> obtain rfl := (Option.some.inj hr').symm <;>
        exact evenProfiles_listStar
          ⟨sameSignedSite_siteRay, sameSignedSite_siteRay, sameSignedSite_siteRay, trivial⟩ }
  skeleton k p k' p' j q j' q' K K₁ K₂ hk hk' hp hp' hj hj' := by
    rcases mult_skelOf_partner hp hk hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases mult_skelOf_partner hp' hk' hj' with ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ |
      ⟨h, rfl⟩ | ⟨h, rfl⟩ <;>
    first | rfl | exact absurd h (by decide)
  oneRayPerStar k p j q q' hp hp' := by
    have h₁ := mult_partnerC hp
    have h₂ := mult_partnerC hp'
    omega

/-- **The rays with partners of the multiplicity fixture** (calibration; ledger S0.duality). -/
theorem mult_hasPartner {k p : Nat}
    (h : HasPartner locMult (pairUnion multMember multTest) k p) :
    (k = 0 ∧ (p = 0 ∨ p = 1 ∨ p = 2)) ∨ (k = 2 ∧ (p = 0 ∨ p = 1)) ∨ (k = 4 ∧ p = 0) ∨
      (k = 1 ∧ p = 0) ∨ (k = 3 ∧ (p = 0 ∨ p = 1 ∨ p = 2)) ∨ (k = 5 ∧ (p = 0 ∨ p = 1)) := by
  obtain ⟨j, q, hp⟩ := h
  rcases mult_partnerC hp with ⟨rfl, rfl, -, -⟩ | ⟨rfl, rfl, -, -⟩ | ⟨rfl, rfl, -, -⟩ |
    ⟨rfl, rfl, -, -⟩ | ⟨rfl, rfl, -, -⟩ | ⟨rfl, rfl, -, -⟩ | ⟨rfl, rfl, -, -⟩ | ⟨rfl, rfl, -, -⟩ |
    ⟨rfl, rfl, -, -⟩ | ⟨rfl, rfl, -, -⟩ | ⟨rfl, rfl, -, -⟩ | ⟨rfl, rfl, -, -⟩ | ⟨rfl, rfl, -, -⟩ |
    ⟨rfl, rfl, -, -⟩
  · exact .inl ⟨rfl, .inl rfl⟩
  · exact .inr (.inl ⟨rfl, .inl rfl⟩)
  · exact .inl ⟨rfl, .inr (.inl rfl)⟩
  · exact .inl ⟨rfl, .inr (.inr rfl)⟩
  · exact .inr (.inl ⟨rfl, .inr rfl⟩)
  · exact .inr (.inr (.inl ⟨rfl, rfl⟩))
  · exact .inr (.inr (.inl ⟨rfl, rfl⟩))
  · exact .inr (.inr (.inr (.inl ⟨rfl, rfl⟩)))
  · exact .inr (.inr (.inr (.inl ⟨rfl, rfl⟩)))
  · exact .inr (.inr (.inr (.inr (.inl ⟨rfl, .inr (.inl rfl)⟩))))
  · exact .inr (.inr (.inr (.inr (.inl ⟨rfl, .inr (.inr rfl)⟩))))
  · exact .inr (.inr (.inr (.inr (.inr ⟨rfl, .inr rfl⟩))))
  · exact .inr (.inr (.inr (.inr (.inl ⟨rfl, .inl rfl⟩))))
  · exact .inr (.inr (.inr (.inr (.inr ⟨rfl, .inl rfl⟩))))

/-- **The `i`-link of an alternative of the multiplicity fixture's member** (calibration; ledger
S0.psh): its `+i` guard and the test's `−i(v)`; `false` for `â` (star `0`), `true` for `b̂` (star
`2`). -/
def multLinkI : Bool → LinkEdge (pairUnion multMember multTest) (DualC locMult)
  | false =>
    { source := 0, target := 1, left := ⟨_, _, rfl, ⟨0, by decide⟩⟩,
      right := ⟨_, _, rfl, ⟨0, by decide⟩⟩,
      link := dualC_siteRay_iff.mpr ⟨rfl, rfl, plainTerm_hatA, plainTerm_X,
        .inl locMult_caseTyped_zero⟩ }
  | true =>
    { source := 2, target := 1, left := ⟨_, _, rfl, ⟨0, by decide⟩⟩,
      right := ⟨_, _, rfl, ⟨0, by decide⟩⟩,
      link := dualC_siteRay_iff.mpr ⟨rfl, rfl, plainTerm_hatB, plainTerm_X,
        .inl locMult_caseTyped_zero⟩ }

/-- **The `d`-link of the multiplicity fixture's `[−d(w)]` to an alternative of the test**
(calibration; ledger S0.psh): `false` for `[+d(â), …]` (star `3`), `true` for `[+d(b̂), …]` (star
`5`). -/
def multLinkD : Bool → LinkEdge (pairUnion multMember multTest) (DualC locMult)
  | false =>
    { source := 4, target := 3, left := ⟨_, _, rfl, ⟨0, by decide⟩⟩,
      right := ⟨_, _, rfl, ⟨0, by decide⟩⟩,
      link := dualC_siteRay_iff.mpr ⟨rfl, rfl, plainTerm_X, plainTerm_hatA,
        .inl locMult_caseTyped_one⟩ }
  | true =>
    { source := 4, target := 5, left := ⟨_, _, rfl, ⟨0, by decide⟩⟩,
      right := ⟨_, _, rfl, ⟨0, by decide⟩⟩,
      link := dualC_siteRay_iff.mpr ⟨rfl, rfl, plainTerm_X, plainTerm_hatB,
        .inl locMult_caseTyped_one⟩ }

/-- **The `y`-links of the multiplicity fixture** (calibration; ledger S0.psh): `−y(l)` and `−y(r)`
of the member's first alternative to `+y(l)` and `+y(r)` of the test's first (`0` and `1`), and
`−y(l·l)` of the member's second to `+y(l·l)` of the test's second (`2`). -/
def multLinkY : Fin 3 → LinkEdge (pairUnion multMember multTest) (DualC locMult)
  | ⟨0, _⟩ =>
    { source := 0, target := 3, left := ⟨_, _, rfl, ⟨1, by decide⟩⟩,
      right := ⟨_, _, rfl, ⟨1, by decide⟩⟩,
      link := dualC_siteRay_iff.mpr ⟨rfl, rfl, plainTerm_lTerm, plainTerm_lTerm,
        .inr (unifiable_refl _)⟩ }
  | ⟨1, _⟩ =>
    { source := 0, target := 3, left := ⟨_, _, rfl, ⟨2, by decide⟩⟩,
      right := ⟨_, _, rfl, ⟨2, by decide⟩⟩,
      link := dualC_siteRay_iff.mpr ⟨rfl, rfl, plainTerm_rTerm, plainTerm_rTerm,
        .inr (unifiable_refl _)⟩ }
  | ⟨_ + 2, _⟩ =>
    { source := 2, target := 5, left := ⟨_, _, rfl, ⟨1, by decide⟩⟩,
      right := ⟨_, _, rfl, ⟨1, by decide⟩⟩,
      link := dualC_siteRay_iff.mpr ⟨rfl, rfl, plainTerm_dot plainTerm_lTerm plainTerm_lTerm,
        plainTerm_dot plainTerm_lTerm plainTerm_lTerm, .inr (unifiable_refl _)⟩ }

/-- **The diagram with the double link** `[−i(v)]`–`A`–`B`–`[−d(w)]` (calibration; ledger S0.psh;
`fixtureTwoRaysCountTwice`): `A = [+i(â), −y(l), −y(r)]` at vertex `0`, `[−i(v)]` at `1`,
`B = [+d(â), +y(l), +y(r)]` at `2` and `[−d(w)]` at `3`; edges `0`, the `i`-link, `1` and `2`, the
two `y`-links from `A` to `B`, parallel, and `3`, the `d`-link. -/
def multDiagramDouble : PairDiagram locMult multMember multTest where
  graph := ⟨4, 4, fun e => if e.val = 3 then ⟨3, by decide⟩ else ⟨0, by decide⟩,
    fun e => if e.val = 0 then ⟨1, by decide⟩ else ⟨2, by decide⟩⟩
  map :=
    { vertex := fun v => match v.val with
        | 0 => 0
        | 1 => 1
        | 2 => 3
        | _ => 4
      vertexDefined := fun v => by
        rcases v with ⟨_ | _ | _ | _ | k, hk⟩
        · show Occurs _ 0
          exact rfl
        · show Occurs _ 1
          exact rfl
        · show Occurs _ 3
          exact rfl
        · show Occurs _ 4
          exact rfl
        · exact absurd hk (by show ¬ (_ < 4); omega)
      edge := fun e => match e.val with
        | 0 => multLinkI false
        | 1 => multLinkY ⟨0, by decide⟩
        | 2 => multLinkY ⟨1, by decide⟩
        | _ => multLinkD false
      preservesSource := fun e => by
        rcases e with ⟨_ | _ | _ | _ | k, hk⟩ <;>
          first | rfl | exact absurd hk (by show ¬ (_ < 4); omega)
      preservesTarget := fun e => by
        rcases e with ⟨_ | _ | _ | _ | k, -⟩ <;> rfl }
  connected := by
    refine ⟨by decide, fun u v => ?_⟩
    have toZero : ∀ u : Fin 4, FiniteMultigraph.Walk ⟨4, 4,
        fun e => if e.val = 3 then ⟨3, by decide⟩ else ⟨0, by decide⟩,
        fun e => if e.val = 0 then ⟨1, by decide⟩ else ⟨2, by decide⟩⟩ u ⟨0, by decide⟩ := by
      intro u
      rcases u with ⟨_ | _ | _ | _ | k, hk⟩
      · exact .refl _
      · exact .step ⟨0, by decide⟩ (.inr ⟨rfl, rfl⟩) (.refl _)
      · exact .step ⟨1, by decide⟩ (.inr ⟨rfl, rfl⟩) (.refl _)
      · exact .step ⟨3, by decide⟩ (.inl ⟨rfl, rfl⟩)
          (.step ⟨1, by decide⟩ (.inr ⟨rfl, rfl⟩) (.refl _))
      · exact absurd hk (by omega)
    exact (toZero u).trans (toZero v).symm
  rayInjective := fun e f b c h => by
    rcases e with ⟨_ | _ | _ | _ | k, hk⟩ <;> rcases f with ⟨_ | _ | _ | _ | k', hk'⟩ <;>
      cases b <;> cases c <;>
      first
      | exact ⟨rfl, rfl⟩
      | exact absurd hk (by show ¬ (_ < 4); omega)
      | exact absurd hk' (by show ¬ (_ < 4); omega)
      | (simp [LinkHom.endPort] at h <;> exact absurd h (by decide))

/-- **The diagram with the single link** `[−i(v)]`–`A′`–`B′`–`[−d(w)]` (calibration; ledger S0.psh;
`fixtureTwoRaysCountTwice`): `A′ = [+i(b̂), −y(l·l), −y(r·r)]` at vertex `0`, `[−i(v)]` at `1`,
`B′ = [+d(b̂), +y(l·l), +y(l·r)]` at `2` and `[−d(w)]` at `3`; edges `0`, the `i`-link, `1`, the one
`y`-link from `A′` to `B′`, and `2`, the `d`-link. -/
def multDiagramSingle : PairDiagram locMult multMember multTest where
  graph := ⟨4, 3, fun e => if e.val = 2 then ⟨3, by decide⟩ else ⟨0, by decide⟩,
    fun e => if e.val = 0 then ⟨1, by decide⟩ else ⟨2, by decide⟩⟩
  map :=
    { vertex := fun v => match v.val with
        | 0 => 2
        | 1 => 1
        | 2 => 5
        | _ => 4
      vertexDefined := fun v => by
        rcases v with ⟨_ | _ | _ | _ | k, hk⟩
        · show Occurs _ 2
          exact rfl
        · show Occurs _ 1
          exact rfl
        · show Occurs _ 5
          exact rfl
        · show Occurs _ 4
          exact rfl
        · exact absurd hk (by show ¬ (_ < 4); omega)
      edge := fun e => match e.val with
        | 0 => multLinkI true
        | 1 => multLinkY ⟨2, by decide⟩
        | _ => multLinkD true
      preservesSource := fun e => by
        rcases e with ⟨_ | _ | _ | k, hk⟩ <;>
          first | rfl | exact absurd hk (by show ¬ (_ < 3); omega)
      preservesTarget := fun e => by
        rcases e with ⟨_ | _ | _ | k, -⟩ <;> rfl }
  connected := by
    refine ⟨by decide, fun u v => ?_⟩
    have toZero : ∀ u : Fin 4, FiniteMultigraph.Walk ⟨4, 3,
        fun e => if e.val = 2 then ⟨3, by decide⟩ else ⟨0, by decide⟩,
        fun e => if e.val = 0 then ⟨1, by decide⟩ else ⟨2, by decide⟩⟩ u ⟨0, by decide⟩ := by
      intro u
      rcases u with ⟨_ | _ | _ | _ | k, hk⟩
      · exact .refl _
      · exact .step ⟨0, by decide⟩ (.inr ⟨rfl, rfl⟩) (.refl _)
      · exact .step ⟨1, by decide⟩ (.inr ⟨rfl, rfl⟩) (.refl _)
      · exact .step ⟨2, by decide⟩ (.inl ⟨rfl, rfl⟩)
          (.step ⟨1, by decide⟩ (.inr ⟨rfl, rfl⟩) (.refl _))
      · exact absurd hk (by omega)
    exact (toZero u).trans (toZero v).symm
  rayInjective := fun e f b c h => by
    rcases e with ⟨_ | _ | _ | k, hk⟩ <;> rcases f with ⟨_ | _ | _ | k', hk'⟩ <;>
      cases b <;> cases c <;>
      first
      | exact ⟨rfl, rfl⟩
      | exact absurd hk (by show ¬ (_ < 3); omega)
      | exact absurd hk' (by show ¬ (_ < 3); omega)
      | (simp [LinkHom.endPort] at h <;> exact absurd h (by decide))

/-- **The diagram with the double link is correct and saturated** (calibration; ledger S0.psh): its
equations are `v = â`, `l = l`, `r = r` and `w = â`, and every ray with a partner of its four stars
ends an edge. -/
theorem multDiagramDouble_correctSaturated : multDiagramDouble.CorrectSaturated := by
  constructor
  · refine multDiagramDouble.correct_of_solves
      (ξ := fun v => if v.val = 1 ∨ v.val = 3 then fun _ => hatA else fun x => .var x)
      fun e => ?_
    rcases e with ⟨_ | _ | _ | _ | k, hk⟩
    · refine (multDiagramDouble.edgeHolds_iff_payloads rfl rfl plainTerm_hatA plainTerm_X).mpr ?_
      exact Term.subst_var _
    · exact (multDiagramDouble.edgeHolds_iff_payloads rfl rfl plainTerm_lTerm plainTerm_lTerm).mpr
        rfl
    · exact (multDiagramDouble.edgeHolds_iff_payloads rfl rfl plainTerm_rTerm plainTerm_rTerm).mpr
        rfl
    · refine (multDiagramDouble.edgeHolds_iff_payloads rfl rfl plainTerm_X plainTerm_hatA).mpr ?_
      exact (Term.subst_var _).symm
    · exact absurd hk (by show ¬ (_ < 4); omega)
  · rintro ⟨v, pos⟩ hl
    rw [LinkDiagram.linkable_iff_hasPartner] at hl
    rcases v with ⟨_ | _ | _ | _ | k, hk⟩
    · rcases mult_hasPartner (show HasPartner locMult _ 0 pos from hl) with
        ⟨-, rfl | rfl | rfl⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
      · exact ⟨⟨0, by decide⟩, false, rfl⟩
      · exact ⟨⟨1, by decide⟩, false, rfl⟩
      · exact ⟨⟨2, by decide⟩, false, rfl⟩
      all_goals exact absurd h (by decide)
    · rcases mult_hasPartner (show HasPartner locMult _ 1 pos from hl) with
        ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, rfl⟩ | ⟨h, -⟩ | ⟨h, -⟩
      · exact absurd h (by decide)
      · exact absurd h (by decide)
      · exact absurd h (by decide)
      · exact ⟨⟨0, by decide⟩, true, rfl⟩
      all_goals exact absurd h (by decide)
    · rcases mult_hasPartner (show HasPartner locMult _ 3 pos from hl) with
        ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, rfl | rfl | rfl⟩ | ⟨h, -⟩
      · exact absurd h (by decide)
      · exact absurd h (by decide)
      · exact absurd h (by decide)
      · exact absurd h (by decide)
      · exact ⟨⟨3, by decide⟩, true, rfl⟩
      · exact ⟨⟨1, by decide⟩, true, rfl⟩
      · exact ⟨⟨2, by decide⟩, true, rfl⟩
      · exact absurd h (by decide)
    · rcases mult_hasPartner (show HasPartner locMult _ 4 pos from hl) with
        ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, rfl⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
      · exact absurd h (by decide)
      · exact absurd h (by decide)
      · exact ⟨⟨3, by decide⟩, false, rfl⟩
      all_goals exact absurd h (by decide)
    · exact absurd hk (by show ¬ (_ < 4); omega)

/-- **The diagram with the single link is correct and saturated** (calibration; ledger S0.psh): its
equations are `v = b̂`, `l·l = l·l` and `w = b̂`; `−y(r·r)` and `+y(l·r)` have no partner. -/
theorem multDiagramSingle_correctSaturated : multDiagramSingle.CorrectSaturated := by
  constructor
  · refine multDiagramSingle.correct_of_solves
      (ξ := fun v => if v.val = 1 ∨ v.val = 3 then fun _ => hatB else fun x => .var x)
      fun e => ?_
    rcases e with ⟨_ | _ | _ | k, hk⟩
    · refine (multDiagramSingle.edgeHolds_iff_payloads rfl rfl plainTerm_hatB plainTerm_X).mpr ?_
      exact Term.subst_var _
    · exact (multDiagramSingle.edgeHolds_iff_payloads rfl rfl
        (plainTerm_dot plainTerm_lTerm plainTerm_lTerm)
        (plainTerm_dot plainTerm_lTerm plainTerm_lTerm)).mpr rfl
    · refine (multDiagramSingle.edgeHolds_iff_payloads rfl rfl plainTerm_X plainTerm_hatB).mpr ?_
      exact (Term.subst_var _).symm
    · exact absurd hk (by show ¬ (_ < 3); omega)
  · rintro ⟨v, pos⟩ hl
    rw [LinkDiagram.linkable_iff_hasPartner] at hl
    rcases v with ⟨_ | _ | _ | _ | k, hk⟩
    · rcases mult_hasPartner (show HasPartner locMult _ 2 pos from hl) with
        ⟨h, -⟩ | ⟨-, rfl | rfl⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
      · exact absurd h (by decide)
      · exact ⟨⟨0, by decide⟩, false, rfl⟩
      · exact ⟨⟨1, by decide⟩, false, rfl⟩
      all_goals exact absurd h (by decide)
    · rcases mult_hasPartner (show HasPartner locMult _ 1 pos from hl) with
        ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, rfl⟩ | ⟨h, -⟩ | ⟨h, -⟩
      · exact absurd h (by decide)
      · exact absurd h (by decide)
      · exact absurd h (by decide)
      · exact ⟨⟨0, by decide⟩, true, rfl⟩
      all_goals exact absurd h (by decide)
    · rcases mult_hasPartner (show HasPartner locMult _ 5 pos from hl) with
        ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, rfl | rfl⟩
      all_goals first | exact absurd h (by decide) | skip
      · exact ⟨⟨2, by decide⟩, true, rfl⟩
      · exact ⟨⟨1, by decide⟩, true, rfl⟩
    · rcases mult_hasPartner (show HasPartner locMult _ 4 pos from hl) with
        ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, rfl⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
      · exact absurd h (by decide)
      · exact absurd h (by decide)
      · exact ⟨⟨2, by decide⟩, false, rfl⟩
      all_goals exact absurd h (by decide)
    · exact absurd hk (by show ¬ (_ < 4); omega)

/-- **The two diagrams lie in different shadow classes** (calibration; ledger S0.psh): a shadow
isomorphism is a bijection of edges, and they have four and three; every ray is its own edge end,
so the double link counts twice. -/
theorem mult_not_shadowEquiv :
    ¬ ShadowEquiv locMult multMember multTest multDiagramDouble multDiagramSingle :=
  fun ⟨i⟩ => absurd (IndexBijection.eq_of_fin i.edge) (by decide)

/-- **The multiplicity fixture fails `P_sh`** (calibration; ledger S0.psh): one shadow class would
hold both correct saturated diagrams, whose edge counts differ. -/
theorem mult_not_psh : ¬ PSh locMult multMember multTest := by
  rintro ⟨-, rep, -, -, hcov⟩
  obtain ⟨i, ⟨e₁⟩⟩ := hcov _ multDiagramDouble_correctSaturated
  obtain ⟨j, ⟨e₂⟩⟩ := hcov _ multDiagramSingle_correctSaturated
  have hij : i = j := Fin.ext (by have := i.isLt; have := j.isLt; omega)
  subst hij
  exact absurd ((IndexBijection.eq_of_fin e₁.edge).trans (IndexBijection.eq_of_fin e₂.edge).symm)
    (by decide)

/-- **Two rays at one `(site, sign)` count as two, proved** (calibration; ledger S0.psh;
`fixtureTwoRaysCountTwice`; the review of #481, §3): H3_c holds; the diagram with the double link
`[−i(v)]`–`A`–`B`–`[−d(w)]` and the one with a single link `[−i(v)]`–`A′`–`B′`–`[−d(w)]` are correct
and saturated, with four vertices each and four and three edges; they are not shadow-equivalent;
and the pair fails. The skeleton is a path, and the double link is in the diagram: two parallel
edges over one link of the skeleton. The failure is shown by the count of edges, not through H's
(P1), which is not formalised. -/
theorem fixtureTwoRaysCountTwice_holds : fixtureTwoRaysCountTwice :=
  ⟨mult_h3c, ⟨_, _, multDiagramDouble_correctSaturated, multDiagramSingle_correctSaturated, rfl,
    rfl, rfl, rfl, mult_not_shadowEquiv⟩, mult_not_psh⟩

/-! ## Pairs with no alternative -/

/-- **With no alternative and functional partners, H3_c holds** (support; ledger S0.H3c): every
key is a ray, so (ii) and (iii) say that a ray has at most one partner. -/
theorem h3c_of_noAlt {L : Location S} {M T : RawConstellation signature}
    (hM : ∀ k d, ¬ IsAlternative L M k d) (hT : ∀ k d, ¬ IsAlternative L T k d)
    (hfun : ∀ k p j q j' q', PartnerC L (pairUnion M T) k p j q →
      PartnerC L (pairUnion M T) k p j' q' → j = j' ∧ q = q') : H3c L M T := by
  have hn : ∀ k d, ¬ AltIn L M T k d := by
    rintro k d (⟨-, h⟩ | ⟨-, h⟩)
    · exact hM _ _ h
    · exact hT _ _ h
  refine ⟨splitsWellShaped_of_noAlt hM, splitsWellShaped_of_noAlt hT,
    fun k p k' p' j q j' q' K K₁ K₂ hk hk' hp hp' hj hj' => ?_,
    fun k p j q q' hp hp' => (hfun _ _ _ _ _ _ hp hp').2⟩
  rw [skelOf_iff_of_not_altIn (hn k)] at hk
  rw [skelOf_iff_of_not_altIn (hn k'), hk] at hk'
  injection hk' with h₁ h₂
  subst h₁ h₂
  obtain ⟨rfl, rfl⟩ := hfun _ _ _ _ _ _ hp hp'
  rw [(skelOf_iff_of_not_altIn (hn j) K₁).mp hj, (skelOf_iff_of_not_altIn (hn j) K₂).mp hj']

/-- **With no alternative, every star is labelled by itself** (support; ledger S0.H3c). -/
theorem labelled_of_noAlt {L : Location S} {M T : RawConstellation signature}
    (hn : ∀ k d, ¬ AltIn L M T k d) : Labelled L M T :=
  fun k _ => ⟨.star k, .inr ⟨fun ⟨d, h⟩ => hn k d h, rfl⟩⟩

/-- **With no alternative, the bundle hypotheses hold vacuously** (support; ledger S0.H3c). -/
theorem bundleRays_of_noAlt {L : Location S} {M T : RawConstellation signature}
    (hn : ∀ k d, ¬ AltIn L M T k d) : BundleRaysApart L M T ∧ BundleRaysReached L M T :=
  ⟨fun k d _ _ _ _ _ _ hd => (hn k d hd).elim, fun k _ d _ _ _ _ hd => (hn k d hd).elim⟩

/-! ## A1's positive half (VH report ll. 60–62) -/

/-- **The rays of A1's union** (calibration; ledger S0.psh). -/
theorem a1_rayRef {k p : Nat} {x : Term signature}
    (h : (pairUnion a1Star a1Test).rayRef k p = some x) :
    (k = 0 ∧ p = 0 ∧ x = plusRay (rootSite 0) X) ∨ (k = 0 ∧ p = 1 ∧ x = plusRay (rootSite 1) X) ∨
    (k = 1 ∧ p = 0 ∧ x = minusRay (rootSite 0) hatA) ∨
    (k = 3 ∧ p = 0 ∧ x = minusRay (rootSite 1) hatA) := by
  rw [a1Star, a1Test, rayRef_pair_iff] at h
  simpa only [pairTable, sideTable, rowTable, List.cons_append, List.nil_append, List.mem_cons,
    Prod.mk.injEq, List.not_mem_nil, or_false, Nat.reduceAdd] using h

theorem locIO_caseTyped_zero :
    (locIO sortB sortB : Location b4Signature).IsCaseTyped (rootSite 0) :=
  ⟨sortB, .inl rfl, rfl⟩
theorem locIO_caseTyped_one : (locIO sortB sortB : Location b4Signature).IsCaseTyped (rootSite 1) :=
  ⟨sortB, .inr rfl, rfl⟩

/-- **The partners of A1's union** (calibration; ledger S0.duality): each ray of `σ` and the test's
ray at its site. -/
theorem a1_partnerC {k p j q : Nat}
    (h : PartnerC (locIO sortB sortB) (pairUnion a1Star a1Test) k p j q) :
    (k = 0 ∧ p = 0 ∧ j = 1 ∧ q = 0) ∨ (k = 0 ∧ p = 1 ∧ j = 3 ∧ q = 0) ∨
    (k = 1 ∧ p = 0 ∧ j = 0 ∧ q = 0) ∨ (k = 3 ∧ p = 0 ∧ j = 0 ∧ q = 1) := by
  obtain ⟨x, y, hx, hy, hd⟩ := h
  rcases a1_rayRef hx with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
  rcases a1_rayRef hy with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
  simp_all [dualC_siteRay_iff, rootSite_eq_iff]

/-- **A1's pair has no alternative** (calibration; ledger S0.H3c): `σ` is one star, and the test
holds no `+` ray. -/
theorem a1_noAlt (k : Nat) (d : StableSite) : ¬ AltIn (locIO sortB sortB) a1Star a1Test k d := by
  rw [a1Star, a1Test, altIn_pair_iff]
  rintro ⟨-, ⟨p, t, h⟩, k', p', t', hne, hmod, h'⟩
  rcases a1_rayRef (rayRef_pair_iff.mpr h) with ⟨rfl, -, he⟩ | ⟨rfl, -, he⟩ | ⟨rfl, -, he⟩ |
    ⟨rfl, -, he⟩ <;>
  rcases a1_rayRef (rayRef_pair_iff.mpr h') with ⟨rfl, -, he'⟩ | ⟨rfl, -, he'⟩ | ⟨rfl, -, he'⟩ |
    ⟨rfl, -, he'⟩ <;>
  first
  | (exfalso; omega)
  | exact absurd (LocalisedStellar.siteRay_inj he).1 (by decide)

/-- **A1's links from `σ`** (calibration; ledger S0.psh): `+d1(u)` to `−d1(â)`, `+d2(u)` to
`−d2(â)`. -/
def a1Link : Fin 2 → LinkEdge (pairUnion a1Star a1Test) (DualC (locIO sortB sortB))
  | ⟨0, _⟩ =>
    { source := 0, target := 1, left := ⟨_, _, rfl, ⟨0, by decide⟩⟩,
      right := ⟨_, _, rfl, ⟨0, by decide⟩⟩,
      link := dualC_siteRay_iff.mpr ⟨rfl, rfl, plainTerm_X, plainTerm_hatA,
        .inl locIO_caseTyped_zero⟩ }
  | ⟨_ + 1, _⟩ =>
    { source := 0, target := 3, left := ⟨_, _, rfl, ⟨1, by decide⟩⟩,
      right := ⟨_, _, rfl, ⟨0, by decide⟩⟩,
      link := dualC_siteRay_iff.mpr ⟨rfl, rfl, plainTerm_X, plainTerm_hatA,
        .inl locIO_caseTyped_one⟩ }

/-- **A1's diagram** `[−d1(â)]`–`σ`–`[−d2(â)]` (calibration; ledger S0.psh). -/
def a1Diagram : PairDiagram (locIO sortB sortB) a1Star a1Test :=
  LinkDiagram.starOf 0 rfl a1Link (fun i => by rcases i with ⟨_ | _, _⟩ <;> rfl)
    (fun i j h => by
      rcases i with ⟨_ | _ | i, hi⟩ <;> rcases j with ⟨_ | _ | j, hj⟩
      · rfl
      · exact absurd h (show ¬ ((0 : Nat) = 1) by decide)
      · exfalso; omega
      · exact absurd h (show ¬ ((1 : Nat) = 0) by decide)
      · rfl
      all_goals exfalso; omega)

/-- **A1's positive half, proved** (calibration; ledger S0.H3c; VH report ll. 60–62: "`σ` passes
`T`, with one class"): the pair is in the universe (`u` of sort `B`), it has no alternative, its
skeleton is a tree with `σ` at the centre, and `a1Diagram` (`u = â`) is correct and saturated; so
`pSh_of_tree_of_labelled` applies. -/
theorem psh_a1Star : PSh (locIO sortB sortB) a1Star a1Test := by
  have hn := a1_noAlt
  have hfun : ∀ k p j q j' q', PartnerC (locIO sortB sortB) (pairUnion a1Star a1Test) k p j q →
      PartnerC (locIO sortB sortB) (pairUnion a1Star a1Test) k p j' q' → j = j' ∧ q = q' :=
    fun _ _ _ _ _ _ h h' => by
      have := a1_partnerC h
      have := a1_partnerC h'
      constructor <;> omega
  have hU : PairUniverseCore (locIO sortB sortB) a1Star a1Test :=
    ⟨⟨typed_stars fun s hs => ⟨fun x => if x = 0 then some sortB else none, fun r hr => by
        rw [List.mem_singleton.mp hs] at hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact rayTyped_siteRay_of_sort (.inl rfl) rfl (InTWith.var ⟨rfl, ⟨hatA, isValue_hatA⟩⟩)
        · exact rayTyped_siteRay_of_sort (.inr rfl) rfl (InTWith.var ⟨rfl, ⟨hatA, isValue_hatA⟩⟩)⟩,
        _, supportBelow_stars _⟩,
      ⟨typed_stars fun s hs => ⟨fun _ => none, fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl <;> rw [List.mem_singleton.mp hr]
        · exact rayTyped_siteRay_of_sort (.inl rfl) rfl inT_hatA
        · exact rayTyped_siteRay_of_sort (.inr rfl) rfl inT_hatA⟩, _, supportBelow_stars _⟩,
      h3c_of_noAlt (fun k d h => hn (2 * k) d (altIn_member.mpr h))
        (fun k d h => hn (2 * k + 1) d (altIn_test.mpr h)) hfun⟩
  have hskel : ∀ {K K'}, SkelLink (locIO sortB sortB) a1Star a1Test K K' →
      (K = .ray 0 0 ∧ K' = .ray 1 0) ∨ (K = .ray 0 1 ∧ K' = .ray 3 0) ∨
      (K = .ray 1 0 ∧ K' = .ray 0 0) ∨ (K = .ray 3 0 ∧ K' = .ray 0 1) := by
    rintro K K' ⟨k, p, j, q, hk, hj, hp⟩
    rw [skelOf_iff_of_not_altIn (hn k)] at hk
    rw [skelOf_iff_of_not_altIn (hn j)] at hj
    subst hk hj
    rcases a1_partnerC hp with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩
    · exact .inl ⟨rfl, rfl⟩
    · exact .inr (.inl ⟨rfl, rfl⟩)
    · exact .inr (.inr (.inl ⟨rfl, rfl⟩))
    · exact .inr (.inr (.inr ⟨rfl, rfl⟩))
  have hT : SkeletonTree (locIO sortB sortB) a1Star a1Test := by
    refine skeletonTree_of_star (.star 0) (fun K K' h => ?_) (fun K₁ K₁' K₂ K₂' h₁ h₂ hv hC => ?_)
      (fun V ⟨k, hk, hV⟩ => ?_)
    · rcases hskel h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact .inl ⟨rfl, by decide⟩
      · exact .inl ⟨rfl, by decide⟩
      · exact .inr ⟨by decide, rfl⟩
      · exact .inr ⟨by decide, rfl⟩
    · rcases hskel h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        first
        | exact absurd rfl hC
        | (rcases hskel h₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            first | exact ⟨rfl, rfl⟩ | exact absurd hv (by decide))
    · rw [(vertexLabelOf_iff_of_noAlt (hn k) V).mp hV]
      have hk' := occurs_pair_iff.mp (show Occurs (pairUnion (stars
        [[plusRay (rootSite 0) X, plusRay (rootSite 1) X]])
        (stars [[minusRay (rootSite 0) hatA], [minusRay (rootSite 1) hatA]])) k from hk)
      simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd] at hk'
      have hk3 : k = 0 ∨ k = 1 ∨ k = 3 := by
        rcases hk' with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩
        · exact .inl (by omega)
        · rcases Nat.lt_or_ge (k / 2) 1 with h | h
          · exact .inr (.inl (by omega))
          · exact .inr (.inr (by omega))
      rcases hk3 with rfl | rfl | rfl
      · exact .inl rfl
      · exact .inr ⟨_, _, ⟨0, 0, 1, 0, (skelOf_iff_of_not_altIn (hn 0) _).mpr rfl,
          (skelOf_iff_of_not_altIn (hn 1) _).mpr rfl,
          ⟨_, _, rfl, rfl, (a1Link ⟨0, by decide⟩).link⟩⟩, rfl, rfl⟩
      · exact .inr ⟨_, _, ⟨0, 1, 3, 0, (skelOf_iff_of_not_altIn (hn 0) _).mpr rfl,
          (skelOf_iff_of_not_altIn (hn 3) _).mpr rfl,
          ⟨_, _, rfl, rfl, (a1Link ⟨1, by decide⟩).link⟩⟩, rfl, rfl⟩
  have hδ : a1Diagram.CorrectSaturated := by
    refine ⟨LinkDiagram.starOf_correct (fun _ => hatA) (fun _ x => .var x) fun i => ?_,
      LinkDiagram.starOf_saturated (fun p ⟨j, q, hp⟩ => ?_) (fun i p ⟨j, q, hp⟩ => ?_)⟩
    · rcases i with ⟨_ | _ | i, hi⟩
      · show Term.subst _ (Term.underlying (plusRay (rootSite 0) X)) =
          Term.subst _ (Term.underlying (minusRay (rootSite 0) hatA))
        rw [LocalisedStellar.subst_underlying_siteRay _ _ _ plainTerm_X,
          LocalisedStellar.subst_underlying_siteRay _ _ _ plainTerm_hatA, Term.subst_var]
        rfl
      · show Term.subst _ (Term.underlying (plusRay (rootSite 1) X)) =
          Term.subst _ (Term.underlying (minusRay (rootSite 1) hatA))
        rw [LocalisedStellar.subst_underlying_siteRay _ _ _ plainTerm_X,
          LocalisedStellar.subst_underlying_siteRay _ _ _ plainTerm_hatA, Term.subst_var]
        rfl
      · exfalso; omega
    · rcases a1_partnerC hp with ⟨-, rfl, -, -⟩ | ⟨-, rfl, -, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
      · exact ⟨⟨0, by decide⟩, rfl⟩
      · exact ⟨⟨1, by decide⟩, rfl⟩
      · exfalso; omega
      · exfalso; omega
    · rcases i with ⟨_ | _ | i, hi⟩
      · have := a1_partnerC (show PartnerC (locIO sortB sortB) _ 1 p j q from hp)
        show p = 0
        omega
      · have := a1_partnerC (show PartnerC (locIO sortB sortB) _ 3 p j q from hp)
        show p = 0
        omega
      · exfalso; omega
  exact pSh_of_tree_of_labelled hU (labelled_of_noAlt hn) (bundleRays_of_noAlt hn).1
    (bundleRays_of_noAlt hn).2 hT ⟨_, hδ⟩

/-- **A1, proved** (calibration; ledger S0.H3c; `fixtureA1`; VH report ll. 60–62): `σ` passes `T`,
and its refinement fails it (`not_psh_a1Refined`). -/
theorem fixtureA1_holds : fixtureA1 := ⟨psh_a1Star, not_psh_a1Refined⟩

/-! ## A2's positive half (VH report ll. 64–66) -/

/-- **The rays of A2's union** (calibration; ledger S0.psh). -/
theorem a2_rayRef {k p : Nat} {x : Term signature}
    (h : (pairUnion a2Star a2Test).rayRef k p = some x) :
    (k = 0 ∧ p = 0 ∧ x = plusRay (rootSite 0) X) ∨
    (k = 0 ∧ p = 1 ∧ x = minusRay (rootSite 1) lTerm) ∨
    (k = 0 ∧ p = 2 ∧ x = minusRay (rootSite 1) rTerm) ∨
    (k = 1 ∧ p = 0 ∧ x = minusRay (rootSite 0) hatA) ∨
    (k = 3 ∧ p = 0 ∧ x = plusRay (rootSite 1) lTerm) ∨
    (k = 5 ∧ p = 0 ∧ x = plusRay (rootSite 1) rTerm) := by
  rw [a2Star, a2Test, rayRef_pair_iff] at h
  simpa only [pairTable, sideTable, rowTable, List.cons_append, List.nil_append, List.mem_cons,
    Prod.mk.injEq, List.not_mem_nil, or_false, Nat.reduceAdd] using h

/-- **The partners of A2's union** (calibration; ledger S0.duality): each ray of `σ` and the test's
star with its site and payload. -/
theorem a2_partnerC {k p j q : Nat}
    (h : PartnerC locBR00 (pairUnion a2Star a2Test) k p j q) :
    (k = 0 ∧ p = 0 ∧ j = 1 ∧ q = 0) ∨ (k = 0 ∧ p = 1 ∧ j = 3 ∧ q = 0) ∨
    (k = 0 ∧ p = 2 ∧ j = 5 ∧ q = 0) ∨ (k = 1 ∧ p = 0 ∧ j = 0 ∧ q = 0) ∨
    (k = 3 ∧ p = 0 ∧ j = 0 ∧ q = 1) ∨ (k = 5 ∧ p = 0 ∧ j = 0 ∧ q = 2) := by
  obtain ⟨x, y, hx, hy, hd⟩ := h
  rcases a2_rayRef hx with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
  rcases a2_rayRef hy with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
  simp_all [dualC_siteRay_iff, rootSite_eq_iff, locBR00_not_caseTyped_one, not_unifiable_l_r,
    not_unifiable_r_l]

/-- **A2's pair has no alternative** (calibration; ledger S0.H3c): `σ` is one star, and the test's
`+` rays are at the R00 site `y`. -/
theorem a2_noAlt (k : Nat) (d : StableSite) : ¬ AltIn locBR00 a2Star a2Test k d := by
  rw [a2Star, a2Test, altIn_pair_iff]
  rintro ⟨hc, ⟨p, t, h⟩, k', p', t', hne, hmod, h'⟩
  rcases a2_rayRef (rayRef_pair_iff.mpr h) with ⟨rfl, -, he⟩ | ⟨rfl, -, he⟩ | ⟨rfl, -, he⟩ |
    ⟨rfl, -, he⟩ | ⟨rfl, -, he⟩ | ⟨rfl, -, he⟩ <;>
  obtain ⟨hb, rfl, -⟩ := LocalisedStellar.siteRay_inj he <;>
  first
  | exact absurd hb (by decide)
  | exact locBR00_not_caseTyped_one hc
  | (rcases a2_rayRef (rayRef_pair_iff.mpr h') with ⟨rfl, -, he'⟩ | ⟨rfl, -, he'⟩ |
      ⟨rfl, -, he'⟩ | ⟨rfl, -, he'⟩ | ⟨rfl, -, he'⟩ | ⟨rfl, -, he'⟩ <;>
     (exfalso; omega))

/-- **A2's links from `σ`** (calibration; ledger S0.psh): `+i(u)` to `−i(â)`, `−y(l)` to `+y(l)`,
`−y(r)` to `+y(r)`. -/
def a2Link : Fin 3 → LinkEdge (pairUnion a2Star a2Test) (DualC locBR00)
  | ⟨0, _⟩ =>
    { source := 0, target := 1, left := ⟨_, _, rfl, ⟨0, by decide⟩⟩,
      right := ⟨_, _, rfl, ⟨0, by decide⟩⟩,
      link := dualC_siteRay_iff.mpr ⟨rfl, rfl, plainTerm_X, plainTerm_hatA,
        .inl locBR00_caseTyped_zero⟩ }
  | ⟨1, _⟩ =>
    { source := 0, target := 3, left := ⟨_, _, rfl, ⟨1, by decide⟩⟩,
      right := ⟨_, _, rfl, ⟨0, by decide⟩⟩,
      link := dualC_siteRay_iff.mpr ⟨rfl, rfl, plainTerm_branchTerm _, plainTerm_branchTerm _,
        .inr (unifiable_refl _)⟩ }
  | ⟨_ + 2, _⟩ =>
    { source := 0, target := 5, left := ⟨_, _, rfl, ⟨2, by decide⟩⟩,
      right := ⟨_, _, rfl, ⟨0, by decide⟩⟩,
      link := dualC_siteRay_iff.mpr ⟨rfl, rfl, plainTerm_branchTerm _, plainTerm_branchTerm _,
        .inr (unifiable_refl _)⟩ }

/-- **A2's diagram**, `σ` with the test's three stars (calibration; ledger S0.psh). -/
def a2Diagram : PairDiagram locBR00 a2Star a2Test :=
  LinkDiagram.starOf 0 rfl a2Link (fun i => by rcases i with ⟨_ | _ | _, _⟩ <;> rfl)
    (fun i j h => by
      have h' : (a2Link i).left.index.val = i.val ∧ (a2Link j).left.index.val = j.val := by
        constructor
        · rcases i with ⟨_ | _ | _ | i, hi⟩ <;> first | rfl | (exfalso; omega)
        · rcases j with ⟨_ | _ | _ | j, hj⟩ <;> first | rfl | (exfalso; omega)
      exact Fin.ext (h'.1.symm.trans (h.trans h'.2)))

/-- **A2's positive half, proved** (calibration; ledger S0.H3c; VH report ll. 64–66: "`σ` passes
`T`"): the pair is in the universe, it has no alternative, its skeleton is a tree with `σ` at the
centre, and `a2Diagram` (`u = â`) is correct and saturated. -/
theorem psh_a2Star : PSh locBR00 a2Star a2Test := by
  have hn := a2_noAlt
  have hfun : ∀ k p j q j' q', PartnerC locBR00 (pairUnion a2Star a2Test) k p j q →
      PartnerC locBR00 (pairUnion a2Star a2Test) k p j' q' → j = j' ∧ q = q' :=
    fun _ _ _ _ _ _ h h' => by
      have := a2_partnerC h
      have := a2_partnerC h'
      constructor <;> omega
  have hU : PairUniverseCore locBR00 a2Star a2Test :=
    ⟨⟨typed_stars fun s hs => ⟨fun x => if x = 0 then some sortB else none, fun r hr => by
        rw [List.mem_singleton.mp hs] at hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl
        · exact rayTyped_siteRay_of_sort locBR00_sites_zero rfl
            (InTWith.var ⟨rfl, ⟨hatA, isValue_hatA⟩⟩)
        · exact rayTyped_siteRay_of_r00 locBR00_sites_one rfl (r00Payload_branch _)
        · exact rayTyped_siteRay_of_r00 locBR00_sites_one rfl (r00Payload_branch _)⟩,
        _, supportBelow_stars _⟩,
      ⟨typed_stars fun s hs => ⟨fun _ => none, fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl | rfl <;> rw [List.mem_singleton.mp hr]
        · exact rayTyped_siteRay_of_sort locBR00_sites_zero rfl inT_hatA
        · exact rayTyped_siteRay_of_r00 locBR00_sites_one rfl (r00Payload_branch _)
        · exact rayTyped_siteRay_of_r00 locBR00_sites_one rfl (r00Payload_branch _)⟩,
        _, supportBelow_stars _⟩,
      h3c_of_noAlt (fun k d h => hn (2 * k) d (altIn_member.mpr h))
        (fun k d h => hn (2 * k + 1) d (altIn_test.mpr h)) hfun⟩
  have hskel : ∀ {K K'}, SkelLink locBR00 a2Star a2Test K K' →
      (K = .ray 0 0 ∧ K' = .ray 1 0) ∨ (K = .ray 0 1 ∧ K' = .ray 3 0) ∨
      (K = .ray 0 2 ∧ K' = .ray 5 0) ∨ (K = .ray 1 0 ∧ K' = .ray 0 0) ∨
      (K = .ray 3 0 ∧ K' = .ray 0 1) ∨ (K = .ray 5 0 ∧ K' = .ray 0 2) := by
    rintro K K' ⟨k, p, j, q, hk, hj, hp⟩
    rw [skelOf_iff_of_not_altIn (hn k)] at hk
    rw [skelOf_iff_of_not_altIn (hn j)] at hj
    subst hk hj
    rcases a2_partnerC hp with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · exact .inl ⟨rfl, rfl⟩
    · exact .inr (.inl ⟨rfl, rfl⟩)
    · exact .inr (.inr (.inl ⟨rfl, rfl⟩))
    · exact .inr (.inr (.inr (.inl ⟨rfl, rfl⟩)))
    · exact .inr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩))))
    · exact .inr (.inr (.inr (.inr (.inr ⟨rfl, rfl⟩))))
  have hT : SkeletonTree locBR00 a2Star a2Test := by
    refine skeletonTree_of_star (.star 0) (fun K K' h => ?_) (fun K₁ K₁' K₂ K₂' h₁ h₂ hv hC => ?_)
      (fun V ⟨k, hk, hV⟩ => ?_)
    · rcases hskel h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩
      · exact .inl ⟨rfl, by decide⟩
      · exact .inl ⟨rfl, by decide⟩
      · exact .inl ⟨rfl, by decide⟩
      · exact .inr ⟨by decide, rfl⟩
      · exact .inr ⟨by decide, rfl⟩
      · exact .inr ⟨by decide, rfl⟩
    · rcases hskel h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ <;>
        first
        | exact absurd rfl hC
        | (rcases hskel h₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
            ⟨rfl, rfl⟩ <;> first | exact ⟨rfl, rfl⟩ | exact absurd hv (by decide))
    · rw [(vertexLabelOf_iff_of_noAlt (hn k) V).mp hV]
      have hk' := occurs_pair_iff.mp (show Occurs (pairUnion (stars
        [[plusRay (rootSite 0) X, minusRay (rootSite 1) lTerm, minusRay (rootSite 1) rTerm]])
        (stars [[minusRay (rootSite 0) hatA], [plusRay (rootSite 1) lTerm],
          [plusRay (rootSite 1) rTerm]])) k from hk)
      simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd] at hk'
      have hk3 : k = 0 ∨ k = 1 ∨ k = 3 ∨ k = 5 := by
        rcases hk' with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩
        · exact .inl (by omega)
        · rcases Nat.lt_or_ge (k / 2) 1 with h | h
          · exact .inr (.inl (by omega))
          · rcases Nat.lt_or_ge (k / 2) 2 with h' | h'
            · exact .inr (.inr (.inl (by omega)))
            · exact .inr (.inr (.inr (by omega)))
      rcases hk3 with rfl | rfl | rfl | rfl
      · exact .inl rfl
      · exact .inr ⟨_, _, ⟨0, 0, 1, 0, (skelOf_iff_of_not_altIn (hn 0) _).mpr rfl,
          (skelOf_iff_of_not_altIn (hn 1) _).mpr rfl,
          ⟨_, _, rfl, rfl, (a2Link ⟨0, by decide⟩).link⟩⟩, rfl, rfl⟩
      · exact .inr ⟨_, _, ⟨0, 1, 3, 0, (skelOf_iff_of_not_altIn (hn 0) _).mpr rfl,
          (skelOf_iff_of_not_altIn (hn 3) _).mpr rfl,
          ⟨_, _, rfl, rfl, (a2Link ⟨1, by decide⟩).link⟩⟩, rfl, rfl⟩
      · exact .inr ⟨_, _, ⟨0, 2, 5, 0, (skelOf_iff_of_not_altIn (hn 0) _).mpr rfl,
          (skelOf_iff_of_not_altIn (hn 5) _).mpr rfl,
          ⟨_, _, rfl, rfl, (a2Link ⟨2, by decide⟩).link⟩⟩, rfl, rfl⟩
  have hδ : a2Diagram.CorrectSaturated := by
    refine ⟨LinkDiagram.starOf_correct (fun _ => hatA) (fun _ x => .var x) fun i => ?_,
      LinkDiagram.starOf_saturated (fun p ⟨j, q, hp⟩ => ?_) (fun i p ⟨j, q, hp⟩ => ?_)⟩
    · rcases i with ⟨_ | _ | _ | i, hi⟩
      · show Term.subst _ (Term.underlying (plusRay (rootSite 0) X)) =
          Term.subst _ (Term.underlying (minusRay (rootSite 0) hatA))
        rw [LocalisedStellar.subst_underlying_siteRay _ _ _ plainTerm_X,
          LocalisedStellar.subst_underlying_siteRay _ _ _ plainTerm_hatA, Term.subst_var]
        rfl
      · show Term.subst _ (Term.underlying (minusRay (rootSite 1) lTerm)) =
          Term.subst _ (Term.underlying (plusRay (rootSite 1) lTerm))
        rw [LocalisedStellar.subst_underlying_siteRay _ _ _ plainTerm_lTerm,
          LocalisedStellar.subst_underlying_siteRay _ _ _ plainTerm_lTerm,
          Term.subst_of_ground ground_lTerm, Term.subst_of_ground ground_lTerm]
      · show Term.subst _ (Term.underlying (minusRay (rootSite 1) rTerm)) =
          Term.subst _ (Term.underlying (plusRay (rootSite 1) rTerm))
        rw [LocalisedStellar.subst_underlying_siteRay _ _ _ plainTerm_rTerm,
          LocalisedStellar.subst_underlying_siteRay _ _ _ plainTerm_rTerm,
          Term.subst_of_ground ground_rTerm, Term.subst_of_ground ground_rTerm]
      · exfalso; omega
    · rcases a2_partnerC hp with ⟨-, rfl, -, -⟩ | ⟨-, rfl, -, -⟩ | ⟨-, rfl, -, -⟩ | ⟨h, -⟩ |
        ⟨h, -⟩ | ⟨h, -⟩
      · exact ⟨⟨0, by decide⟩, rfl⟩
      · exact ⟨⟨1, by decide⟩, rfl⟩
      · exact ⟨⟨2, by decide⟩, rfl⟩
      all_goals exfalso; omega
    · rcases i with ⟨_ | _ | _ | i, hi⟩
      · have := a2_partnerC (show PartnerC locBR00 _ 1 p j q from hp)
        show p = 0
        omega
      · have := a2_partnerC (show PartnerC locBR00 _ 3 p j q from hp)
        show p = 0
        omega
      · have := a2_partnerC (show PartnerC locBR00 _ 5 p j q from hp)
        show p = 0
        omega
      · exfalso; omega
  exact pSh_of_tree_of_labelled hU (labelled_of_noAlt hn) (bundleRays_of_noAlt hn).1
    (bundleRays_of_noAlt hn).2 hT ⟨_, hδ⟩

/-- **A2, proved** (calibration; ledger S0.H3c; `fixtureA2`; VH report ll. 64–66): `σ` passes `T`,
and its refinement fails it (`not_psh_a2Refined`). -/
theorem fixtureA2_holds : fixtureA2 := ⟨psh_a2Star, not_psh_a2Refined⟩

/-! ## A3's positive half (VH report ll. 67–70) -/

/-- **The rays of A3's union** (calibration; ledger S0.psh). -/
theorem a3_rayRef {k p : Nat} {x : Term signature}
    (h : (pairUnion a3Refined a3Test).rayRef k p = some x) :
    (k = 0 ∧ p = 0 ∧ x = plusRay (rootSite 0) hatA) ∨
    (k = 0 ∧ p = 1 ∧ x = minusRay (rootSite 1) hatA) ∨
    (k = 2 ∧ p = 0 ∧ x = plusRay (rootSite 0) hatB) ∨
    (k = 2 ∧ p = 1 ∧ x = minusRay (rootSite 1) hatB) ∨
    (k = 1 ∧ p = 0 ∧ x = minusRay (rootSite 0) hatA) ∨
    (k = 3 ∧ p = 0 ∧ x = plusRay (rootSite 1) X) := by
  rw [a3Refined, a3Test, rayRef_pair_iff] at h
  simpa only [pairTable, sideTable, rowTable, List.cons_append, List.nil_append, List.mem_cons,
    Prod.mk.injEq, List.not_mem_nil, or_false, Nat.reduceAdd] using h

/-- **The partners of A3's union** (calibration; ledger S0.duality): `+i` of each alternative and
`−i(â)`, at the case-typed `i`, and `−y` of each alternative and `+y(q)`. -/
theorem a3_partnerC {k p j q : Nat}
    (h : PartnerC locBR00 (pairUnion a3Refined a3Test) k p j q) :
    (k = 0 ∧ p = 0 ∧ j = 1 ∧ q = 0) ∨ (k = 2 ∧ p = 0 ∧ j = 1 ∧ q = 0) ∨
    (k = 0 ∧ p = 1 ∧ j = 3 ∧ q = 0) ∨ (k = 2 ∧ p = 1 ∧ j = 3 ∧ q = 0) ∨
    (k = 1 ∧ p = 0 ∧ j = 0 ∧ q = 0) ∨ (k = 1 ∧ p = 0 ∧ j = 2 ∧ q = 0) ∨
    (k = 3 ∧ p = 0 ∧ j = 0 ∧ q = 1) ∨ (k = 3 ∧ p = 0 ∧ j = 2 ∧ q = 1) := by
  obtain ⟨x, y, hx, hy, hd⟩ := h
  rcases a3_rayRef hx with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
  rcases a3_rayRef hy with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
  simp_all [dualC_siteRay_iff, rootSite_eq_iff]

/-- **A3's partners, as `D_c` links** (calibration; ledger S0.duality). -/
theorem a3_partnerC_y {k : Nat} (hk : k = 0 ∨ k = 2) :
    PartnerC locBR00 (pairUnion a3Refined a3Test) k 1 3 0 := by
  rcases hk with rfl | rfl
  · exact ⟨_, _, rfl, rfl, dualC_siteRay_iff.mpr ⟨rfl, rfl, plainTerm_hatA, plainTerm_X,
      .inr (LocalisedStellar.unifiable_X _).symm⟩⟩
  · exact ⟨_, _, rfl, rfl, dualC_siteRay_iff.mpr ⟨rfl, rfl, plainTerm_hatB, plainTerm_X,
      .inr (LocalisedStellar.unifiable_X _).symm⟩⟩

/-- **The alternatives of A3**: the refinement's two stars, of its split at `i` (calibration;
ledger S0.H3c). -/
theorem a3_altIn {k : Nat} {d : StableSite} :
    AltIn locBR00 a3Refined a3Test k d ↔ (k = 0 ∨ k = 2) ∧ d = rootSite 0 := by
  rw [a3Refined, a3Test, altIn_pair_iff]
  constructor
  · rintro ⟨hc, ⟨p, t, h⟩, -⟩
    rcases a3_rayRef (rayRef_pair_iff.mpr h) with ⟨rfl, -, he⟩ | ⟨rfl, -, he⟩ | ⟨rfl, -, he⟩ |
      ⟨rfl, -, he⟩ | ⟨rfl, -, he⟩ | ⟨rfl, -, he⟩ <;>
    obtain ⟨hb, rfl, -⟩ := LocalisedStellar.siteRay_inj he <;>
    first
    | exact absurd hb (by decide)
    | exact absurd hc locBR00_not_caseTyped_one
    | exact ⟨.inl rfl, rfl⟩
    | exact ⟨.inr rfl, rfl⟩
  · rintro ⟨hk | hk, rfl⟩ <;> subst hk
    · exact ⟨locBR00_caseTyped_zero, ⟨0, hatA, rayRef_pair_iff.mp rfl⟩, 2, 0, hatB, by decide,
        by decide, rayRef_pair_iff.mp rfl⟩
    · exact ⟨locBR00_caseTyped_zero, ⟨0, hatB, rayRef_pair_iff.mp rfl⟩, 0, 0, hatA, by decide,
        by decide, rayRef_pair_iff.mp rfl⟩

theorem a3_altIn_unique {k : Nat} {d d' : StableSite} (h : AltIn locBR00 a3Refined a3Test k d)
    (h' : AltIn locBR00 a3Refined a3Test k d') : d' = d :=
  (a3_altIn.mp h').2.trans (a3_altIn.mp h).2.symm

theorem a3_not_altIn_test {k : Nat} (hk : k = 1 ∨ k = 3) (d : StableSite) :
    ¬ AltIn locBR00 a3Refined a3Test k d := fun h => by
  have := (a3_altIn.mp h).1
  exfalso
  omega

/-- **The keys of A3's partners** (calibration; ledger S0.H3c). -/
theorem a3_skelOf_partner {k p j q : Nat} {K K₁ : SkelKey}
    (hp : PartnerC locBR00 (pairUnion a3Refined a3Test) k p j q)
    (hk : SkelOf locBR00 a3Refined a3Test k p K) (hj : SkelOf locBR00 a3Refined a3Test j q K₁) :
    (K = .bundle false (rootSite 0) (rootSite 0) true ∧ K₁ = .ray 1 0) ∨
    (K = .ray 1 0 ∧ K₁ = .bundle false (rootSite 0) (rootSite 0) true) ∨
    (K = .bundle false (rootSite 0) (rootSite 1) false ∧ K₁ = .ray 3 0) ∨
    (K = .ray 3 0 ∧ K₁ = .bundle false (rootSite 0) (rootSite 1) false) := by
  have mem : ∀ {k p K b ℓ t}, (k = 0 ∨ k = 2) →
      (pairUnion a3Refined a3Test).rayRef k p = some (LocalisedStellar.siteRay b ℓ t) →
      SkelOf locBR00 a3Refined a3Test k p K → K = .bundle false (rootSite 0) ℓ b :=
    fun {k p K b ℓ t} hk hr h => by
      have hd := a3_altIn.mpr ⟨hk, rfl⟩
      have := (skelOf_iff_of_altIn hd (fun _ h => a3_altIn_unique hd h) hr K).mp h
      rw [this, show sideOf k = false by rcases hk with rfl | rfl <;> rfl]
  have tst : ∀ {k p K}, (k = 1 ∨ k = 3) → SkelOf locBR00 a3Refined a3Test k p K → K = .ray k p :=
    fun hk h => (skelOf_iff_of_not_altIn (a3_not_altIn_test hk) _).mp h
  rcases a3_partnerC hp with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl⟩
  · exact .inl ⟨mem (.inl rfl) rfl hk, tst (.inl rfl) hj⟩
  · exact .inl ⟨mem (.inr rfl) rfl hk, tst (.inl rfl) hj⟩
  · exact .inr (.inr (.inl ⟨mem (.inl rfl) rfl hk, tst (.inr rfl) hj⟩))
  · exact .inr (.inr (.inl ⟨mem (.inr rfl) rfl hk, tst (.inr rfl) hj⟩))
  · exact .inr (.inl ⟨tst (.inl rfl) hk, mem (.inl rfl) rfl hj⟩)
  · exact .inr (.inl ⟨tst (.inl rfl) hk, mem (.inr rfl) rfl hj⟩)
  · exact .inr (.inr (.inr ⟨tst (.inr rfl) hk, mem (.inl rfl) rfl hj⟩))
  · exact .inr (.inr (.inr ⟨tst (.inr rfl) hk, mem (.inr rfl) rfl hj⟩))

/-- **A `+` ray of one of A3's refinement's stars** (calibration; ledger S0.H3c). -/
theorem a3_guardAt_member {i p : Nat} {d : StableSite} {g : Term signature}
    (h : GuardAt a3Refined i d p g) : p = 0 ∧ ((i = 0 ∧ g = hatA) ∨ (i = 1 ∧ g = hatB)) := by
  have h' : (pairUnion a3Refined a3Test).rayRef (2 * i) p =
      some (LocalisedStellar.siteRay true d g) := by
    rw [rayRef_pairUnion_even]
    exact h
  rcases a3_rayRef h' with ⟨hk, rfl, he⟩ | ⟨hk, rfl, he⟩ | ⟨hk, rfl, he⟩ | ⟨hk, rfl, he⟩ |
    ⟨hk, rfl, he⟩ | ⟨hk, rfl, he⟩ <;>
  obtain ⟨hb, -, hg⟩ := LocalisedStellar.siteRay_inj he <;>
  first
  | exact absurd hb (by decide)
  | (exfalso; omega)
  | exact ⟨rfl, .inl ⟨by omega, hg⟩⟩
  | exact ⟨rfl, .inr ⟨by omega, hg⟩⟩

/-- **H3_c on A3's refined pair** (calibration; ledger S0.H3c). -/
theorem a3_h3c : H3c locBR00 a3Refined a3Test where
  splitsMember :=
    { oneGuard := fun _ _ _ _ _ _ _ h h' =>
        (a3_guardAt_member h).1.trans (a3_guardAt_member h').1.symm
      disjoint := fun _ _ _ _ _ hne _ _ _ _ h h' => by
        rcases (a3_guardAt_member h).2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          rcases (a3_guardAt_member h').2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact absurd rfl hne
        · exact not_unifiable_hatA_hatB
        · exact not_unifiable_hatB_hatA
        · exact absurd rfl hne
      oneSplit := fun i d d' hi hi' =>
        (a3_altIn.mp (altIn_member (T := a3Test) |>.mpr hi)).2.trans
          (a3_altIn.mp (altIn_member (T := a3Test) |>.mpr hi')).2.symm
      even := fun i i' d s s' hi hi' hs hs' => by
        have h₁ := (a3_altIn.mp (altIn_member (T := a3Test) |>.mpr hi)).1
        have h₂ := (a3_altIn.mp (altIn_member (T := a3Test) |>.mpr hi')).1
        obtain ⟨r, hr, rfl⟩ := stars_eq_some hs
        obtain ⟨r', hr', rfl⟩ := stars_eq_some hs'
        have hi0 : i = 0 ∨ i = 1 := by
          rcases h₁ with hk | hk
          · exact .inl (by omega)
          · exact .inr (by omega)
        have hi0' : i' = 0 ∨ i' = 1 := by
          rcases h₂ with hk | hk
          · exact .inl (by omega)
          · exact .inr (by omega)
        rcases hi0 with rfl | rfl <;> rcases hi0' with rfl | rfl <;>
        obtain rfl := (Option.some.inj hr).symm <;> obtain rfl := (Option.some.inj hr').symm <;>
        exact evenProfiles_listStar ⟨sameSignedSite_siteRay, sameSignedSite_siteRay, trivial⟩ }
  splitsTest := splitsWellShaped_of_noAlt fun i d hi => by
    have := (a3_altIn.mp (altIn_test (M := a3Refined) |>.mpr hi)).1
    exfalso
    omega
  skeleton k p k' p' j q j' q' K K₁ K₂ hk hk' hp hp' hj hj' := by
    rcases a3_skelOf_partner hp hk hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases a3_skelOf_partner hp' hk' hj' with ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ <;>
    first | rfl | exact absurd h (by decide)
  oneRayPerStar k p j q q' hp hp' := by
    have h₁ := a3_partnerC hp
    have h₂ := a3_partnerC hp'
    omega

/-- **The links of A3's diagram on its first alternative** (calibration; ledger S0.psh): `+i(â)` to
`−i(â)`, and `−y(â)` to `+y(q)`. -/
def a3Link : Fin 2 → LinkEdge (pairUnion a3Refined a3Test) (DualC locBR00)
  | ⟨0, _⟩ =>
    { source := 0, target := 1, left := ⟨_, _, rfl, ⟨0, by decide⟩⟩,
      right := ⟨_, _, rfl, ⟨0, by decide⟩⟩,
      link := dualC_siteRay_iff.mpr ⟨rfl, rfl, plainTerm_hatA, plainTerm_hatA,
        .inl locBR00_caseTyped_zero⟩ }
  | ⟨_ + 1, _⟩ =>
    { source := 0, target := 3, left := ⟨_, _, rfl, ⟨1, by decide⟩⟩,
      right := ⟨_, _, rfl, ⟨0, by decide⟩⟩,
      link := dualC_siteRay_iff.mpr ⟨rfl, rfl, plainTerm_hatA, plainTerm_X,
        .inr (LocalisedStellar.unifiable_X _).symm⟩ }

/-- **A3's diagram** `[−i(â)]`–`[+i(â), −y(â)]`–`[+y(q)]` (calibration; ledger S0.psh). -/
def a3Diagram : PairDiagram locBR00 a3Refined a3Test :=
  LinkDiagram.starOf 0 rfl a3Link (fun i => by rcases i with ⟨_ | _, _⟩ <;> rfl)
    (fun i j h => by
      rcases i with ⟨_ | _ | i, hi⟩ <;> rcases j with ⟨_ | _ | j, hj⟩
      · rfl
      · exact absurd h (show ¬ ((0 : Nat) = 1) by decide)
      · exfalso; omega
      · exact absurd h (show ¬ ((1 : Nat) = 0) by decide)
      · rfl
      all_goals exfalso; omega)

/-- **A3's positive half, proved** (calibration; ledger S0.universe; VH report ll. 67–70: the
refinement "passes `[−i(â)] ⊎ [+y(q)]`"): the refined pair is in the universe (`â` and `b̂` at the
R00 site `y` are R00 payloads: base constructors, not generated ones), its skeleton is a tree, each
alternative has one ray per bundle and each meets the bundle `(y, −)`, and `a3Diagram` (`â = â`,
`q = â`) is correct and saturated. -/
theorem psh_a3Refined : PSh locBR00 a3Refined a3Test := by
  have hd : AltIn locBR00 a3Refined a3Test 0 (rootSite 0) := a3_altIn.mpr ⟨.inl rfl, rfl⟩
  have hoccurs : ∀ k, Occurs (pairUnion a3Refined a3Test) k → k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by
    intro k hk
    have hk' := occurs_pair_iff.mp (show Occurs (pairUnion (stars
      [[plusRay (rootSite 0) hatA, minusRay (rootSite 1) hatA],
        [plusRay (rootSite 0) hatB, minusRay (rootSite 1) hatB]])
      (stars [[minusRay (rootSite 0) hatA], [plusRay (rootSite 1) X]])) k from hk)
    simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd] at hk'
    rcases hk' with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩
    · rcases Nat.lt_or_ge (k / 2) 1 with h | h
      · exact .inl (by omega)
      · exact .inr (.inr (.inl (by omega)))
    · rcases Nat.lt_or_ge (k / 2) 1 with h | h
      · exact .inr (.inl (by omega))
      · exact .inr (.inr (.inr (by omega)))
  have hU : PairUniverseCore locBR00 a3Refined a3Test :=
    ⟨⟨typed_stars fun s hs => ⟨fun _ => none, fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hr <;>
          rcases hr with rfl | rfl
        · exact rayTyped_siteRay_of_sort locBR00_sites_zero rfl inT_hatA
        · exact rayTyped_siteRay_of_r00 locBR00_sites_one rfl
            (r00Payload_of_ground plainTerm_hatA ground_hatA noGenCtor_hatA)
        · exact rayTyped_siteRay_of_sort locBR00_sites_zero rfl inT_hatB
        · exact rayTyped_siteRay_of_r00 locBR00_sites_one rfl
            (r00Payload_of_ground plainTerm_hatB ground_hatB noGenCtor_hatB)⟩,
        _, supportBelow_stars _⟩,
      ⟨typed_stars fun s hs => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl
        · refine ⟨fun _ => none, fun r hr => ?_⟩
          rw [List.mem_singleton.mp hr]
          exact rayTyped_siteRay_of_sort locBR00_sites_zero rfl inT_hatA
        · refine ⟨fun _ => none, fun r hr => ?_⟩
          rw [List.mem_singleton.mp hr]
          exact rayTyped_siteRay_of_r00 locBR00_sites_one rfl
            ⟨plainTerm_X, fun _ _ => rfl, trivial⟩, _, supportBelow_stars _⟩,
      a3_h3c⟩
  have hlink : ∀ {K K'}, SkelLink locBR00 a3Refined a3Test K K' →
      (K = .bundle false (rootSite 0) (rootSite 0) true ∧ K' = .ray 1 0) ∨
      (K = .ray 1 0 ∧ K' = .bundle false (rootSite 0) (rootSite 0) true) ∨
      (K = .bundle false (rootSite 0) (rootSite 1) false ∧ K' = .ray 3 0) ∨
      (K = .ray 3 0 ∧ K' = .bundle false (rootSite 0) (rootSite 1) false) :=
    fun ⟨_, _, _, _, hk, hj, hp⟩ => a3_skelOf_partner hp hk hj
  have hT : SkeletonTree locBR00 a3Refined a3Test := by
    refine skeletonTree_of_star (.alt false (rootSite 0)) (fun K K' h => ?_)
      (fun K₁ K₁' K₂ K₂' h₁ h₂ hv hC => ?_) (fun V ⟨k, hk, hV⟩ => ?_)
    · rcases hlink h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact .inl ⟨rfl, by decide⟩
      · exact .inr ⟨by decide, rfl⟩
      · exact .inl ⟨rfl, by decide⟩
      · exact .inr ⟨by decide, rfl⟩
    · rcases hlink h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      first
      | exact absurd rfl hC
      | (rcases hlink h₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          first | exact ⟨rfl, rfl⟩ | exact absurd hv (by decide))
    · rcases hoccurs k hk with rfl | rfl | rfl | rfl
      · exact .inl ((vertexLabelOf_iff_of_altIn hd (fun _ h => a3_altIn_unique hd h) V).mp hV)
      · have hV' := (vertexLabelOf_iff_of_noAlt (a3_not_altIn_test (.inl rfl)) V).mp hV
        subst hV'
        exact .inr ⟨_, _, ⟨0, 0, 1, 0,
          (skelOf_iff_of_altIn (t := hatA) hd (fun _ h => a3_altIn_unique hd h) rfl _).mpr rfl,
          (skelOf_iff_of_not_altIn (a3_not_altIn_test (.inl rfl)) _).mpr rfl,
          ⟨_, _, rfl, rfl, (a3Link ⟨0, by decide⟩).link⟩⟩, rfl, rfl⟩
      · have hd' := a3_altIn.mpr ⟨.inr rfl, rfl⟩
        exact .inl ((vertexLabelOf_iff_of_altIn hd' (fun _ h => a3_altIn_unique hd' h) V).mp hV)
      · have hV' := (vertexLabelOf_iff_of_noAlt (a3_not_altIn_test (.inr rfl)) V).mp hV
        subst hV'
        exact .inr ⟨_, _, ⟨0, 1, 3, 0,
          (skelOf_iff_of_altIn (t := hatA) hd (fun _ h => a3_altIn_unique hd h) rfl _).mpr rfl,
          (skelOf_iff_of_not_altIn (a3_not_altIn_test (.inr rfl)) _).mpr rfl,
          a3_partnerC_y (.inl rfl)⟩, rfl, rfl⟩
  have hapart : BundleRaysApart locBR00 a3Refined a3Test :=
    bundleRaysApart_of_oneRay fun k d p p' b ℓ t t' hk hr hr' => by
      have hk' := (a3_altIn.mp hk).1
      rcases a3_rayRef hr with ⟨h₁, rfl, he⟩ | ⟨h₁, rfl, he⟩ | ⟨h₁, rfl, he⟩ | ⟨h₁, rfl, he⟩ |
        ⟨h₁, rfl, he⟩ | ⟨h₁, rfl, he⟩ <;>
      rcases a3_rayRef hr' with ⟨h₂, rfl, he'⟩ | ⟨h₂, rfl, he'⟩ | ⟨h₂, rfl, he'⟩ |
        ⟨h₂, rfl, he'⟩ | ⟨h₂, rfl, he'⟩ | ⟨h₂, rfl, he'⟩ <;>
      first
      | rfl
      | (exfalso; omega)
      | (obtain ⟨rfl, rfl, -⟩ := LocalisedStellar.siteRay_inj he
         exact absurd (LocalisedStellar.siteRay_inj he').1 (by decide))
  have hreach : BundleRaysReached locBR00 a3Refined a3Test := by
    intro k k' d p b ℓ t hk hk' _ hr hp
    have h₁ := (a3_altIn.mp hk).1
    have h₂ := (a3_altIn.mp hk').1
    rcases a3_rayRef hr with ⟨hk₀, rfl, he⟩ | ⟨hk₀, rfl, he⟩ | ⟨hk₀, rfl, he⟩ | ⟨hk₀, rfl, he⟩ |
      ⟨hk₀, rfl, he⟩ | ⟨hk₀, rfl, he⟩ <;>
    first
    | (exfalso; omega)
    | (obtain ⟨-, rfl, -⟩ := LocalisedStellar.siteRay_inj he
       exact .inl locBR00_caseTyped_zero)
    | (obtain ⟨rfl, rfl, -⟩ := LocalisedStellar.siteRay_inj he
       rcases h₂ with rfl | rfl
       · exact .inr ⟨1, hatA, rfl, 3, 0, a3_partnerC_y (.inl rfl)⟩
       · exact .inr ⟨1, hatB, rfl, 3, 0, a3_partnerC_y (.inr rfl)⟩)
  have hl : Labelled locBR00 a3Refined a3Test := fun k hk => by
    rcases hoccurs k hk with rfl | rfl | rfl | rfl
    · exact ⟨_, .inl ⟨_, a3_altIn.mpr ⟨.inl rfl, rfl⟩, rfl⟩⟩
    · exact ⟨_, .inr ⟨fun ⟨d, h⟩ => a3_not_altIn_test (.inl rfl) d h, rfl⟩⟩
    · exact ⟨_, .inl ⟨_, a3_altIn.mpr ⟨.inr rfl, rfl⟩, rfl⟩⟩
    · exact ⟨_, .inr ⟨fun ⟨d, h⟩ => a3_not_altIn_test (.inr rfl) d h, rfl⟩⟩
  have hδ : a3Diagram.CorrectSaturated := by
    refine ⟨LinkDiagram.starOf_correct (fun x => .var x) (fun _ _ => hatA) fun i => ?_,
      LinkDiagram.starOf_saturated (fun p ⟨j, q, hp⟩ => ?_) (fun i p ⟨j, q, hp⟩ => ?_)⟩
    · rcases i with ⟨_ | _ | i, hi⟩
      · show Term.subst _ (Term.underlying (plusRay (rootSite 0) hatA)) =
          Term.subst _ (Term.underlying (minusRay (rootSite 0) hatA))
        rw [LocalisedStellar.subst_underlying_siteRay _ _ _ plainTerm_hatA,
          LocalisedStellar.subst_underlying_siteRay _ _ _ plainTerm_hatA,
          Term.subst_of_ground ground_hatA, Term.subst_of_ground ground_hatA]
      · show Term.subst _ (Term.underlying (minusRay (rootSite 1) hatA)) =
          Term.subst _ (Term.underlying (plusRay (rootSite 1) X))
        rw [LocalisedStellar.subst_underlying_siteRay _ _ _ plainTerm_hatA,
          LocalisedStellar.subst_underlying_siteRay _ _ _ plainTerm_X, Term.subst_var]
        rfl
      · exfalso; omega
    · rcases a3_partnerC hp with ⟨-, rfl, -, -⟩ | ⟨h, -⟩ | ⟨-, rfl, -, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ |
        ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
      · exact ⟨⟨0, by decide⟩, rfl⟩
      · exfalso; omega
      · exact ⟨⟨1, by decide⟩, rfl⟩
      all_goals exfalso; omega
    · rcases i with ⟨_ | _ | i, hi⟩
      · have := a3_partnerC (show PartnerC locBR00 _ 1 p j q from hp)
        show p = 0
        omega
      · have := a3_partnerC (show PartnerC locBR00 _ 3 p j q from hp)
        show p = 0
        omega
      · exfalso; omega
  exact pSh_of_tree_of_labelled hU hl hapart hreach hT ⟨_, hδ⟩

/-- **A3, proved** (calibration; ledger S0.universe; `fixtureA3`; VH report ll. 67–70): the
ill-sorted `σ` fails every test (`not_psh_a3Star`), and its refinement passes
`[−i(â)] ⊎ [+y(q)]`; so `≃_c` needs `Φ` typed. -/
theorem fixtureA3_holds : fixtureA3 := ⟨not_psh_a3Star, psh_a3Refined⟩

/-! ## A1's correspondence, checked against the label definitions (the review of #482, P2) -/

/-- **Stars with no alternative share a vertex label iff they are one star** (support; ledger
S0.psh). -/
theorem sameVertexLabel_iff_of_not_altIn {L : Location S} {M T : RawConstellation signature}
    {k j : Nat} (hk : ¬ ∃ d, AltIn L M T k d) (hj : ¬ ∃ d, AltIn L M T j d) :
    SameVertexLabel L M T k j ↔ k = j := by
  constructor
  · intro h
    rcases (h (.star k)).mp (.inr ⟨hk, rfl⟩) with ⟨d, hd, -⟩ | ⟨-, he⟩
    · exact (hj ⟨d, hd⟩).elim
    · exact VertexLabel.star.inj he
  · rintro rfl
    exact fun _ => Iff.rfl

/-- **An alternative and a star with none share no vertex label** (support; ledger S0.psh). -/
theorem not_sameVertexLabel_of_altIn {L : Location S} {M T : RawConstellation signature}
    {k j : Nat} {d : StableSite} (hk : AltIn L M T k d) (hj : ¬ ∃ d, AltIn L M T j d) :
    ¬ SameVertexLabel L M T k j := fun h => by
  rcases (h (.alt (sideOf k) d)).mp (.inl ⟨d, hk, rfl⟩) with ⟨d', hd', -⟩ | ⟨-, he⟩
  · exact hj ⟨d', hd'⟩
  · cases he

/-- **Alternatives of one side and of the same splits share their vertex labels** (support; ledger
S0.psh): a star that is an alternative of several splits carries one label for each, and
`SameVertexLabel` compares the sets of labels. -/
theorem sameVertexLabel_of_altIn_iff {L : Location S} {M T : RawConstellation signature}
    {k j : Nat} {d₀ : StableSite} (hk : AltIn L M T k d₀) (hs : sideOf k = sideOf j)
    (h : ∀ d, AltIn L M T k d ↔ AltIn L M T j d) : SameVertexLabel L M T k j := by
  intro lab
  constructor
  · rintro (⟨d, hd, rfl⟩ | ⟨hn, -⟩)
    · exact .inl ⟨d, (h d).mp hd, by rw [hs]⟩
    · exact (hn ⟨d₀, hk⟩).elim
  · rintro (⟨d, hd, rfl⟩ | ⟨hn, -⟩)
    · exact .inl ⟨d, (h d).mpr hd, by rw [hs]⟩
    · exact (hn ⟨d₀, (h d₀).mp hk⟩).elim

/-- **Rays of stars with no alternative share an end label iff they hold one position** (support;
ledger S0.psh). -/
theorem sameEndLabel_iff_of_not_altIn {L : Location S} {M T : RawConstellation signature}
    {k j p q : Nat} (hk : ¬ ∃ d, AltIn L M T k d) (hj : ¬ ∃ d, AltIn L M T j d) :
    SameEndLabel L M T k p j q ↔ p = q := by
  have lab : ∀ {k p : Nat}, (¬ ∃ d, AltIn L M T k d) →
      ∀ x, EndLabelOf L M T k p x ↔ x = .position p := by
    intro k p hk x
    constructor
    · rintro (⟨hd, -⟩ | ⟨-, rfl⟩)
      · exact (hk hd).elim
      · rfl
    · rintro rfl
      exact .inr ⟨hk, rfl⟩
  constructor
  · intro h
    exact EndLabel.position.inj ((lab hj _).mp ((h _).mp ((lab hk _).mpr rfl)))
  · rintro rfl x
    rw [lab hk, lab hj]

/-- **Rays of alternatives share an end label iff they lie at one signed site** (support; ledger
S0.psh): a ray of an alternative is labelled by its bundle. -/
theorem sameEndLabel_iff_of_altIn {L : Location S} {M T : RawConstellation signature}
    {k j p q : Nat} {dk dj : StableSite} (hk : AltIn L M T k dk) (hj : AltIn L M T j dj)
    {b b' : Bool} {ℓ ℓ' : StableSite} {t t' : Term signature}
    (hp : (pairUnion M T).rayRef k p = some (LocalisedStellar.siteRay b ℓ t))
    (hq : (pairUnion M T).rayRef j q = some (LocalisedStellar.siteRay b' ℓ' t')) :
    SameEndLabel L M T k p j q ↔ ℓ = ℓ' ∧ b = b' := by
  have lab : ∀ {k p : Nat} {d : StableSite} {b : Bool} {ℓ : StableSite} {t : Term signature},
      AltIn L M T k d → (pairUnion M T).rayRef k p = some (LocalisedStellar.siteRay b ℓ t) →
        ∀ x, EndLabelOf L M T k p x ↔ x = .bundle ℓ b := by
    intro k p d b ℓ t hk hp x
    constructor
    · rintro (⟨-, b₁, ℓ₁, t₁, h₁, rfl⟩ | ⟨hn, -⟩)
      · obtain ⟨rfl, rfl, -⟩ := LocalisedStellar.siteRay_inj (Option.some.inj (hp.symm.trans h₁))
        rfl
      · exact (hn ⟨d, hk⟩).elim
    · rintro rfl
      exact .inl ⟨⟨d, hk⟩, b, ℓ, t, hp, rfl⟩
  constructor
  · intro h
    have he := (lab hj hq _).mp ((h _).mp ((lab hk hp _).mpr rfl))
    injection he with h₁ h₂
    exact ⟨h₁, h₂⟩
  · rintro ⟨rfl, rfl⟩ x
    rw [lab hk hp, lab hj hq]

/-- **`b̂` is a value of `B`** (calibration; ledger S0.pres). -/
theorem isValue_hatB : IsValue b4Signature sortB hatB :=
  InTWith.base (S := b4Signature) (c := B4Ctor.b) (us := Fin.elim0) fun i => i.elim0

/-- **The values of `B` are `â` and `b̂`** (calibration; ledger S0.pres). -/
theorem eq_hatA_or_hatB_of_isValue {w : Term signature} (h : IsValue b4Signature sortB w) :
    w = hatA ∨ w = hatB := by
  generalize hs : sortB = s at h
  cases h with
  | var hv => exact hv.elim
  | unit => cases hs
  | inl _ => cases hs
  | inr _ => cases hs
  | pair _ _ => cases hs
  | @base c us _ =>
      cases c <;> try cases hs
      · left
        unfold hatA
        congr 1
        funext i
        exact i.elim0
      · right
        unfold hatB
        congr 1
        funext i
        exact i.elim0

/-- **An uncoloured site ray on `x`, against one on a ground payload** (calibration; ledger
S0.pres): equal when `ζ` sends `x` to that payload, whatever the signs. -/
theorem subst_underlying_siteRay_X_eq {ζ ζ' : Nat → Term signature} {b b' : Bool}
    {ℓ : StableSite} {w : Term signature} (hw : PlainTerm w) (hg : Term.Ground w) (h : ζ 0 = w) :
    Term.subst ζ (Term.underlying (LocalisedStellar.siteRay b ℓ X)) =
      Term.subst ζ' (Term.underlying (LocalisedStellar.siteRay b' ℓ w)) := by
  rw [LocalisedStellar.subst_underlying_siteRay _ _ _ plainTerm_X,
    LocalisedStellar.subst_underlying_siteRay _ _ _ hw, Term.subst_of_ground hg, ← h]
  rfl

/-- **The stars of A1's union** (calibration; ledger S0.psh). -/
theorem a1_occurs {k : Nat} (h : Occurs (pairUnion a1Star a1Test) k) : k = 0 ∨ k = 1 ∨ k = 3 := by
  have h' := occurs_pair_iff.mp h
  simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd] at h'
  rcases h' with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩
  · exact .inl (by omega)
  · rcases Nat.lt_or_ge (k / 2) 1 with h | h
    · exact .inr (.inl (by omega))
    · exact .inr (.inr (by omega))

/-- **`σ`'s rays are at positions `0` and `1`** (calibration; ledger S0.psh). -/
theorem a1_pos {p : Nat} {x : Term signature}
    (h : (pairUnion a1Star a1Test).rayRef 0 p = some x) : p < 2 := by
  rcases a1_rayRef h with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
  · decide
  · decide
  all_goals exact absurd h (by decide)

theorem a1_not_altIn (k : Nat) : ¬ ∃ d, AltIn (locIO sortB sortB) a1Star a1Test k d :=
  fun ⟨d, h⟩ => a1_noAlt k d h

/-- **Every ray of A1's union has a partner** (calibration; ledger S0.duality). -/
theorem a1_hasPartner {k p : Nat} {x : Term signature}
    (h : (pairUnion a1Star a1Test).rayRef k p = some x) :
    HasPartner (locIO sortB sortB) (pairUnion a1Star a1Test) k p := by
  rcases a1_rayRef h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact ⟨1, 0, _, _, rfl, rfl, dualC_siteRay_iff.mpr ⟨rfl, rfl, plainTerm_X, plainTerm_hatA,
      .inl locIO_caseTyped_zero⟩⟩
  · exact ⟨3, 0, _, _, rfl, rfl, dualC_siteRay_iff.mpr ⟨rfl, rfl, plainTerm_X, plainTerm_hatA,
      .inl locIO_caseTyped_one⟩⟩
  · exact ⟨0, 0, _, _, rfl, rfl, dualC_siteRay_iff.mpr ⟨rfl, rfl, plainTerm_hatA, plainTerm_X,
      .inl locIO_caseTyped_zero⟩⟩
  · exact ⟨0, 1, _, _, rfl, rfl, dualC_siteRay_iff.mpr ⟨rfl, rfl, plainTerm_hatA, plainTerm_X,
      .inl locIO_caseTyped_one⟩⟩

/-- **The rays of A1's refined union** (calibration; ledger S0.psh). -/
theorem a1r_rayRef {k p : Nat} {x : Term signature}
    (h : (pairUnion a1Refined a1Test).rayRef k p = some x) :
    (k = 0 ∧ p = 0 ∧ x = plusRay (rootSite 0) hatA) ∨
    (k = 0 ∧ p = 1 ∧ x = plusRay (rootSite 1) hatA) ∨
    (k = 2 ∧ p = 0 ∧ x = plusRay (rootSite 0) hatB) ∨
    (k = 2 ∧ p = 1 ∧ x = plusRay (rootSite 1) hatB) ∨
    (k = 1 ∧ p = 0 ∧ x = minusRay (rootSite 0) hatA) ∨
    (k = 3 ∧ p = 0 ∧ x = minusRay (rootSite 1) hatA) := by
  rw [a1Refined, a1Test, rayRef_pair_iff] at h
  simpa only [pairTable, sideTable, rowTable, List.cons_append, List.nil_append, List.mem_cons,
    Prod.mk.injEq, List.not_mem_nil, or_false, Nat.reduceAdd] using h

/-- **The stars of A1's refined union** (calibration; ledger S0.psh). -/
theorem a1r_occurs {k : Nat} (h : Occurs (pairUnion a1Refined a1Test) k) :
    k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by
  have h' := occurs_pair_iff.mp h
  simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd] at h'
  rcases h' with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩
  · rcases Nat.lt_or_ge (k / 2) 1 with h | h
    · exact .inl (by omega)
    · exact .inr (.inr (.inl (by omega)))
  · rcases Nat.lt_or_ge (k / 2) 1 with h | h
    · exact .inr (.inl (by omega))
    · exact .inr (.inr (.inr (by omega)))

/-- **The rays of A1's refined stars** (calibration; ledger S0.psh): `+d1` at `0`, `+d2` at `1`. -/
theorem a1r_rayRef_member {k p : Nat} (hk : k = 0 ∨ k = 2) (hp : p < 2) :
    ∃ t, (pairUnion a1Refined a1Test).rayRef k p =
      some (LocalisedStellar.siteRay true (rootSite p) t) := by
  rcases hk with rfl | rfl <;> rcases p with _ | _ | p
  · exact ⟨hatA, rfl⟩
  · exact ⟨hatA, rfl⟩
  · exfalso; omega
  · exact ⟨hatB, rfl⟩
  · exact ⟨hatB, rfl⟩
  · exfalso; omega

/-- **Every ray of A1's refined union has a partner** (calibration; ledger S0.duality): `d1` and
`d2` are case-typed. -/
theorem a1r_hasPartner {k p : Nat} {x : Term signature}
    (h : (pairUnion a1Refined a1Test).rayRef k p = some x) :
    HasPartner (locIO sortB sortB) (pairUnion a1Refined a1Test) k p := by
  rcases a1r_rayRef h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact ⟨1, 0, _, _, rfl, rfl, dualC_siteRay_iff.mpr ⟨rfl, rfl, plainTerm_hatA, plainTerm_hatA,
      .inl locIO_caseTyped_zero⟩⟩
  · exact ⟨3, 0, _, _, rfl, rfl, dualC_siteRay_iff.mpr ⟨rfl, rfl, plainTerm_hatA, plainTerm_hatA,
      .inl locIO_caseTyped_one⟩⟩
  · exact ⟨1, 0, _, _, rfl, rfl, dualC_siteRay_iff.mpr ⟨rfl, rfl, plainTerm_hatB, plainTerm_hatA,
      .inl locIO_caseTyped_zero⟩⟩
  · exact ⟨3, 0, _, _, rfl, rfl, dualC_siteRay_iff.mpr ⟨rfl, rfl, plainTerm_hatB, plainTerm_hatA,
      .inl locIO_caseTyped_one⟩⟩
  · exact ⟨0, 0, _, _, rfl, rfl, dualC_siteRay_iff.mpr ⟨rfl, rfl, plainTerm_hatA, plainTerm_hatA,
      .inl locIO_caseTyped_zero⟩⟩
  · exact ⟨0, 1, _, _, rfl, rfl, dualC_siteRay_iff.mpr ⟨rfl, rfl, plainTerm_hatA, plainTerm_hatA,
      .inl locIO_caseTyped_one⟩⟩

/-- **The alternatives of A1's refinement: both stars, each in both splits**, at `d1` and at `d2`
(calibration; ledger S0.H3c; the review of #482, P2: the "malformed split labels"). -/
theorem a1r_altIn {k : Nat} {d : StableSite} :
    AltIn (locIO sortB sortB) a1Refined a1Test k d ↔
      (k = 0 ∨ k = 2) ∧ (d = rootSite 0 ∨ d = rootSite 1) := by
  rw [a1Refined, a1Test, altIn_pair_iff]
  constructor
  · rintro ⟨-, ⟨p, t, h⟩, -⟩
    rcases a1r_rayRef (rayRef_pair_iff.mpr h) with ⟨rfl, -, he⟩ | ⟨rfl, -, he⟩ | ⟨rfl, -, he⟩ |
      ⟨rfl, -, he⟩ | ⟨rfl, -, he⟩ | ⟨rfl, -, he⟩ <;>
    obtain ⟨hb, rfl, -⟩ := LocalisedStellar.siteRay_inj he <;>
    first
    | exact absurd hb (by decide)
    | exact ⟨.inl rfl, .inl rfl⟩
    | exact ⟨.inl rfl, .inr rfl⟩
    | exact ⟨.inr rfl, .inl rfl⟩
    | exact ⟨.inr rfl, .inr rfl⟩
  · rintro ⟨hk | hk, rfl | rfl⟩ <;> subst hk
    · exact ⟨locIO_caseTyped_zero, ⟨0, hatA, rayRef_pair_iff.mp rfl⟩, 2, 0, hatB, by decide,
        by decide, rayRef_pair_iff.mp rfl⟩
    · exact ⟨locIO_caseTyped_one, ⟨1, hatA, rayRef_pair_iff.mp rfl⟩, 2, 1, hatB, by decide,
        by decide, rayRef_pair_iff.mp rfl⟩
    · exact ⟨locIO_caseTyped_zero, ⟨0, hatB, rayRef_pair_iff.mp rfl⟩, 0, 0, hatA, by decide,
        by decide, rayRef_pair_iff.mp rfl⟩
    · exact ⟨locIO_caseTyped_one, ⟨1, hatB, rayRef_pair_iff.mp rfl⟩, 0, 1, hatA, by decide,
        by decide, rayRef_pair_iff.mp rfl⟩

theorem a1r_not_altIn {k : Nat} (hk : k = 1 ∨ k = 3) :
    ¬ ∃ d, AltIn (locIO sortB sortB) a1Refined a1Test k d := fun ⟨_, h⟩ => by
  have := (a1r_altIn.mp h).1
  omega

/-- **The vertex labels of A1's refined pair** (calibration; ledger S0.psh; the review of #482, P2):
two stars share one iff both are refined stars, or they are one star. Each refined star is an
alternative of both splits, so carries the two labels `alt false d1` and `alt false d2`, and
`SameVertexLabel`, which compares sets of labels, relates the two refined stars. -/
theorem a1r_sameVertexLabel_iff {k j : Nat} :
    SameVertexLabel (locIO sortB sortB) a1Refined a1Test k j ↔
      ((k = 0 ∨ k = 2) ∧ (j = 0 ∨ j = 2)) ∨ k = j := by
  have hside : ∀ {k : Nat}, (k = 0 ∨ k = 2) → sideOf k = false := by
    rintro k (rfl | rfl) <;> rfl
  have hnot : ∀ {k : Nat}, ¬ (k = 0 ∨ k = 2) →
      ¬ ∃ d, AltIn (locIO sortB sortB) a1Refined a1Test k d :=
    fun hk ⟨_, hd⟩ => hk (a1r_altIn.mp hd).1
  constructor
  · intro h
    by_cases hk : k = 0 ∨ k = 2
    · by_cases hj : j = 0 ∨ j = 2
      · exact .inl ⟨hk, hj⟩
      · exact (not_sameVertexLabel_of_altIn (a1r_altIn.mpr ⟨hk, .inl rfl⟩) (hnot hj) h).elim
    · by_cases hj : j = 0 ∨ j = 2
      · exact (not_sameVertexLabel_of_altIn (a1r_altIn.mpr ⟨hj, .inl rfl⟩) (hnot hk)
          fun lab => (h lab).symm).elim
      · exact .inr ((sameVertexLabel_iff_of_not_altIn (hnot hk) (hnot hj)).mp h)
  · rintro (⟨hk, hj⟩ | rfl)
    · exact sameVertexLabel_of_altIn_iff (a1r_altIn.mpr ⟨hk, .inl rfl⟩)
        ((hside hk).trans (hside hj).symm) fun _ =>
          ⟨fun h => a1r_altIn.mpr ⟨hj, (a1r_altIn.mp h).2⟩,
            fun h => a1r_altIn.mpr ⟨hk, (a1r_altIn.mp h).2⟩⟩
    · exact fun _ => Iff.rfl

/-- **The end labels of A1's refined stars** (calibration; ledger S0.psh): their rays are labelled
by the bundles `(d1, +)` and `(d2, +)`, so two of them share a label iff they hold one position. -/
theorem a1r_sameEndLabel {k j p q : Nat} (hk : k = 0 ∨ k = 2) (hj : j = 0 ∨ j = 2) (hp : p < 2)
    (hq : q < 2) : SameEndLabel (locIO sortB sortB) a1Refined a1Test k p j q ↔ p = q := by
  obtain ⟨t, ht⟩ := a1r_rayRef_member hk hp
  obtain ⟨t', ht'⟩ := a1r_rayRef_member hj hq
  rw [sameEndLabel_iff_of_altIn (a1r_altIn.mpr ⟨hk, .inl rfl⟩) (a1r_altIn.mpr ⟨hj, .inl rfl⟩) ht
    ht', rootSite_eq_iff]
  exact ⟨fun h => h.1, fun h => ⟨h, rfl⟩⟩

private def ctxB : SortCtx b4Signature
  | 0 => some sortB
  | _ + 1 => none

/-- **`σ` under a constant substitution by a value of `B`** (calibration; ledger S0.pres). -/
theorem a1_starGround {w : Term signature} (hw : IsValue b4Signature sortB w) (hp : PlainTerm w)
    (hg : Term.Ground w) (hn : NoGenCtor w) :
    StarGround (locIO sortB sortB) (listStar [plusRay (rootSite 0) X, plusRay (rootSite 1) X])
      (fun _ => w) := by
  refine ⟨ctxB, fun i => ?_, fun x s h => ?_, fun _ _ => ⟨hg, r00Payload_of_ground hp hg hn⟩⟩
  · rcases i with ⟨_ | _ | i, hi⟩
    · exact rayTyped_siteRay_of_sort (.inl rfl) rfl (InTWith.var ⟨rfl, ⟨hatA, isValue_hatA⟩⟩)
    · exact rayTyped_siteRay_of_sort (.inr rfl) rfl (InTWith.var ⟨rfl, ⟨hatA, isValue_hatA⟩⟩)
    · exact absurd hi (by show ¬ (_ < 2); omega)
  · rcases x with _ | x
    · cases h
      exact hw
    · cases h

/-- **A refined star of A1 under a constant substitution** (calibration; ledger S0.pres): its rays
are ground. -/
theorem a1r_starGround {w : Term signature}
    (hw : ∀ {Γ : SortCtx b4Signature}, InT b4Signature Γ sortB w) (hp : PlainTerm w)
    (hg : Term.Ground w) (hn : NoGenCtor w) :
    StarGround (locIO sortB sortB) (listStar [plusRay (rootSite 0) w, plusRay (rootSite 1) w])
      (fun _ => w) := by
  refine ⟨fun _ => none, fun i => ?_, fun _ _ h => (by cases h),
    fun _ _ => ⟨hg, r00Payload_of_ground hp hg hn⟩⟩
  rcases i with ⟨_ | _ | i, hi⟩
  · exact rayTyped_siteRay_of_sort (.inl rfl) rfl hw
  · exact rayTyped_siteRay_of_sort (.inr rfl) rfl hw
  · exact absurd hi (by show ¬ (_ < 2); omega)

/-- **A1's correspondence** (calibration; ledger S0.psh; the review of #482, P2, and of
`CaseTyped.RelationalInvariance`'s claim "A1: `σ` and its refinement at `u` correspond"): `σ`
(star `0`) stands for both refined stars (`0` and `2`), each test star for itself, positions
kept. The clauses are checked against the label definitions: in the source no star is an
alternative, so labels are stars and positions; in the target each refined star is an
alternative of both splits, with the two labels `alt false d1` and `alt false d2`, so the two
refined stars share their vertex labels (`a1r_sameVertexLabel_iff`), as the source's one star
shares its own; and their rays carry the bundles `(d1, +)`, `(d2, +)`, apart as the positions
`0`, `1` are (`a1r_sameEndLabel`). The ground tuples of `σ` are `(d1(w), d2(w))` for the two
values `w` of `B` (`eq_hatA_or_hatB_of_isValue`), one for each refined star. -/
def a1Correspondence :
    RelationalCorrespondence (locIO sortB sortB) a1Star a1Test a1Refined a1Test where
  star k k' := (k = 0 ∧ (k' = 0 ∨ k' = 2)) ∨ ((k = 1 ∨ k = 3) ∧ k' = k)
  port k _ p p' := p' = p ∧ ∃ x, (pairUnion a1Star a1Test).rayRef k p = some x
  port_siteRay := by
    rintro k k' p p' hk ⟨rfl, x, hx⟩
    rcases a1_rayRef hx with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ <;>
    rcases hk with ⟨h, rfl | rfl⟩ | ⟨h, rfl⟩ <;>
    first
    | (exfalso; omega)
    | exact ⟨_, _, _, _, rfl, rfl⟩
  port_functional := by
    rintro k k' p p₁ p₂ - ⟨rfl, -⟩ ⟨rfl, -⟩
    rfl
  port_injective := by
    rintro k k' p₁ p₂ p' - ⟨rfl, -⟩ ⟨h, -⟩
    exact h
  port_total := by
    rintro k k' p - ⟨j, q, x, y, hx, -, -⟩
    exact ⟨p, rfl, x, hx⟩
  port_total' := by
    rintro k k' p' hk ⟨j, q, x, y, hx, -, -⟩
    refine ⟨p', rfl, ?_⟩
    rcases a1r_rayRef hx with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ |
      ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;>
    rcases hk with ⟨rfl, h⟩ | ⟨h, rfl⟩ <;>
    first
    | (exfalso; omega)
    | exact ⟨_, rfl⟩
  partners := by
    rintro k k' p p' hk ⟨rfl, x, hx⟩
    refine ⟨fun _ => ?_, fun _ => a1_hasPartner hx⟩
    rcases a1_rayRef hx with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;>
    rcases hk with ⟨h, rfl | rfl⟩ | ⟨h, rfl⟩ <;>
    first
    | (exfalso; omega)
    | exact a1r_hasPartner rfl
  ground_forth := by
    rintro k g ⟨s, ζ, hs, hζ, hg⟩
    rcases a1_occurs (Option.isSome_iff_exists.mpr ⟨s, hs⟩) with rfl | rfl | rfl
    · obtain ⟨Γ, hΓ, hcl, -⟩ := hζ
      have hs' : some (listStar [plusRay (rootSite 0) X, plusRay (rootSite 1) X]) = some s := hs
      cases hs'
      have hΓ0 : Γ 0 = some sortB := by
        have h0 : RayTyped b4Signature (locIO sortB sortB) Γ (plusRay (rootSite 0) X) :=
          hΓ ⟨0, by decide⟩
        rcases payload_of_rayTyped h0 with ⟨τ, hτ, hin⟩ | ⟨hτ, -⟩
        · have hτ' : some sortB = some τ := hτ
          cases hτ'
          exact (InTWith.inv_var hin).1
        · have hτ' : some sortB = none := hτ
          cases hτ'
      rcases eq_hatA_or_hatB_of_isValue (hcl 0 sortB hΓ0) with hw | hw
      · refine ⟨0, g, .inl ⟨rfl, .inl rfl⟩, ⟨_, fun _ => hatA, rfl,
          a1r_starGround inT_hatA plainTerm_hatA ground_hatA noGenCtor_hatA, fun p r hr => ?_⟩,
          fun p p' ⟨hp, _⟩ => by rw [hp]⟩
        rcases a1r_rayRef hr with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ |
          ⟨h, -⟩
        · exact (hg 0 (plusRay (rootSite 0) X) rfl).trans
            (subst_underlying_siteRay_X_eq plainTerm_hatA ground_hatA hw)
        · exact (hg 1 (plusRay (rootSite 1) X) rfl).trans
            (subst_underlying_siteRay_X_eq plainTerm_hatA ground_hatA hw)
        all_goals exact absurd h (by decide)
      · refine ⟨2, g, .inl ⟨rfl, .inr rfl⟩, ⟨_, fun _ => hatB, rfl,
          a1r_starGround inT_hatB plainTerm_hatB ground_hatB noGenCtor_hatB, fun p r hr => ?_⟩,
          fun p p' ⟨hp, _⟩ => by rw [hp]⟩
        rcases a1r_rayRef hr with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨h, -⟩ |
          ⟨h, -⟩
        · exact absurd h (by decide)
        · exact absurd h (by decide)
        · exact (hg 0 (plusRay (rootSite 0) X) rfl).trans
            (subst_underlying_siteRay_X_eq plainTerm_hatB ground_hatB hw)
        · exact (hg 1 (plusRay (rootSite 1) X) rfl).trans
            (subst_underlying_siteRay_X_eq plainTerm_hatB ground_hatB hw)
        all_goals exact absurd h (by decide)
    · exact ⟨1, g, .inr ⟨.inl rfl, rfl⟩, ⟨s, ζ, hs, hζ, hg⟩, fun p p' ⟨hp, _⟩ => by rw [hp]⟩
    · exact ⟨3, g, .inr ⟨.inr rfl, rfl⟩, ⟨s, ζ, hs, hζ, hg⟩, fun p p' ⟨hp, _⟩ => by rw [hp]⟩
  ground_back := by
    rintro k' g' ⟨s, ζ, hs, hζ, hg⟩
    rcases a1r_occurs (Option.isSome_iff_exists.mpr ⟨s, hs⟩) with rfl | rfl | rfl | rfl
    · refine ⟨0, g', .inl ⟨rfl, .inl rfl⟩, ⟨_, fun _ => hatA, rfl,
        a1_starGround isValue_hatA plainTerm_hatA ground_hatA noGenCtor_hatA, fun p r hr => ?_⟩,
        fun p p' ⟨hp, _⟩ => by rw [hp]⟩
      rcases a1_rayRef hr with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨h, -⟩ | ⟨h, -⟩
      · exact (hg 0 (plusRay (rootSite 0) hatA) rfl).trans
          (subst_underlying_siteRay_X_eq plainTerm_hatA ground_hatA rfl).symm
      · exact (hg 1 (plusRay (rootSite 1) hatA) rfl).trans
          (subst_underlying_siteRay_X_eq plainTerm_hatA ground_hatA rfl).symm
      all_goals exact absurd h (by decide)
    · exact ⟨1, g', .inr ⟨.inl rfl, rfl⟩, ⟨s, ζ, hs, hζ, hg⟩, fun p p' ⟨hp, _⟩ => by rw [hp]⟩
    · refine ⟨0, g', .inl ⟨rfl, .inr rfl⟩, ⟨_, fun _ => hatB, rfl,
        a1_starGround isValue_hatB plainTerm_hatB ground_hatB noGenCtor_hatB, fun p r hr => ?_⟩,
        fun p p' ⟨hp, _⟩ => by rw [hp]⟩
      rcases a1_rayRef hr with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨h, -⟩ | ⟨h, -⟩
      · exact (hg 0 (plusRay (rootSite 0) hatB) rfl).trans
          (subst_underlying_siteRay_X_eq plainTerm_hatB ground_hatB rfl).symm
      · exact (hg 1 (plusRay (rootSite 1) hatB) rfl).trans
          (subst_underlying_siteRay_X_eq plainTerm_hatB ground_hatB rfl).symm
      all_goals exact absurd h (by decide)
    · exact ⟨3, g', .inr ⟨.inr rfl, rfl⟩, ⟨s, ζ, hs, hζ, hg⟩, fun p p' ⟨hp, _⟩ => by rw [hp]⟩
  vertexLabel := by
    intro k k' j j' hk hj
    rw [sameVertexLabel_iff_of_not_altIn (a1_not_altIn k) (a1_not_altIn j),
      a1r_sameVertexLabel_iff]
    rcases hk with ⟨rfl, rfl | rfl⟩ | ⟨rfl | rfl, rfl⟩ <;>
    rcases hj with ⟨rfl, rfl | rfl⟩ | ⟨rfl | rfl, rfl⟩ <;>
    decide
  endLabel := by
    intro k k' j j' p p' q q' hk hj hv hp hq
    obtain rfl := (sameVertexLabel_iff_of_not_altIn (a1_not_altIn k) (a1_not_altIn j)).mp hv
    obtain ⟨rfl, x, hx⟩ := hp
    obtain ⟨rfl, y, hy⟩ := hq
    rw [sameEndLabel_iff_of_not_altIn (a1_not_altIn k) (a1_not_altIn k)]
    rcases hk with ⟨rfl, hk⟩ | ⟨hk, rfl⟩
    · rcases hj with ⟨-, hj⟩ | ⟨hj, -⟩
      · exact (a1r_sameEndLabel hk hj (a1_pos hx) (a1_pos hy)).symm
      · exfalso
        omega
    · rcases hj with ⟨hj, -⟩ | ⟨-, rfl⟩
      · exfalso
        omega
      · rw [sameEndLabel_iff_of_not_altIn (a1r_not_altIn hk) (a1r_not_altIn hk)]

/-- **A1's correspondence** (fixture; ledger S0.psh; the review of #482, P2;
VH report ll. 60–62): a relational correspondence from A1's pair to its refined pair exists
(`a1Correspondence`), the source pair passes and the refined one fails, and the refined pair is
outside `𝒰_c` (H3_c (i) fails). So `RelationalCorrespondence.psh_of` needs its hypothesis that the
target pair is in `𝒰_c`: A1 is a correspondence without it. -/
def fixtureA1Correspondence : Prop :=
  Nonempty (RelationalCorrespondence (locIO sortB sortB) a1Star a1Test a1Refined a1Test) ∧
    PSh (locIO sortB sortB) a1Star a1Test ∧ ¬ PSh (locIO sortB sortB) a1Refined a1Test ∧
    ¬ PairUniverseCore (locIO sortB sortB) a1Refined a1Test

/-- **A1's correspondence, proved** (calibration; ledger S0.psh; the review of #482, P2). -/
theorem fixtureA1Correspondence_holds : fixtureA1Correspondence :=
  ⟨⟨a1Correspondence⟩, psh_a1Star, not_psh_a1Refined,
    fun h => not_splitsWellShaped_a1Refined h.h3c.splitsMember⟩

end Fixtures

end TranscendentalSyntax.MLL.CaseTyped
