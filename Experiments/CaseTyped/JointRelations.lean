import Experiments.CaseTyped.ArrowRelations

/-!
# R_c⁺: constellations with one input and several outputs, and their joint relations (D1-d)

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module is the D1-d step of D-4 in the R_c⁺ Lean plan
(issuecomment-7284732686, §3, "D4: DT, with VDT": "D-4: copy ⟺ fibres with at most one element"),
as the review of #488 sets it (issuecomment-7316707339: "D4 must compare one input with two output
sites"; "Prefer the analogous RIT correspondence on signed-site profiles and joint ground tuples,
with probes at all three sites"): #488's D-1 and D-2 (`CaseTyped.ArrowRelations`) carried from one
output to a list `os` of outputs. It proves DT's D1-d at every location where the input and the
outputs are case-typed: two constellations of the shape are `≃_c` iff their joint relations are
equal. `CaseTyped.CopyLaw` applies it to the copy law's executions.

**What it proves.**
- *The shape and the joint relation* (`JointShape`, its star form `StarShape`; `StarJointRel`,
  `JointRel`): every site ray of a star is a `+` ray at the input `i` or a `−` ray at an output of
  `os`, and each star holds one ray of each signed site, once. The joint relation holds the tuples
  `v` of closed values, `v 0` at the input and `v (n + 1)` at the `n`-th output, that one star
  realises under one closed sorted substitution; so it keeps the outputs' correlations, not only
  their marginals (DT report l. 50, l. 238). With one output it is `ArrowRel`
  (`ArrowShape.jointShape`, `jointRel_singleton_iff`). Both are kept by variants
  (`StarShape.variant`, `StarJointRel.variant`), which is how `CaseTyped.CopyLaw` reads the
  executions' stars, variants of output stars.
- *D1-d, (⇐), by RIT* (`psh_iff_of_jointRel`, `equivC_of_jointRel`): two typed, non-empty
  constellations of the shape, with well-shaped splits and one joint relation, have the same
  verdict against every test, interface test or not. F2's RIT
  (`RelationalCorrespondence.psh_of_oracle`) runs along `jointCorrespondence`: every star of `f`
  stands for every star of `g`, every star of the test for itself, and rays for each other when
  they have one sign and one site (D-2's `arrowStarRel` and `arrowPortRel`, unchanged). Partners
  correspond, the rays being at case-typed sites (`partnerC_jointCorr_iff`,
  `hasPartner_jointCorr_iff`); skeleton labels correspond (`sameVertexLabel_jointCorr_iff`,
  `sameEndLabel_jointCorr_iff`); ground port relations correspond, a ground tuple of a star being
  a tuple of the joint relation, which a star of the other constellation realises
  (`starJointRel_of_starGround`, `exists_starGround_of_starJointRel`,
  `groundPortRel_joint_transfer`); and H3_c moves along the correspondence (`h3c_of_jointRel`). As
  in D-2, cyclic diagrams need no analysis of their own.
- *D1-d, (⇒), by joint probes* (`psh_jointProbe_iff`, `jointRel_of_equivC`): the joint probe
  `jointProbe i os v` is the point `[−i(v 0)]` with a consumer `[+os[n](v (n + 1))]` at each
  output (`outputConsumers`). For a tuple of values at pairwise distinct sites, with one sort at the
  input and one at the outputs, it is a typed interface test (`testUniverse_jointProbe`). A
  constellation of the shape passes it iff `v` is in its joint relation: forwards through the star
  diagram of the realising star (`LinkDiagram.ofStar`, correct and saturated,
  `exists_correctSaturated_jointPair`), whose skeleton is a tree (`skeletonTree_jointPair`, by
  F3's `skeletonForest_of_star`), and F3's tree lemma (`psh_jointProbe_of_jointRel`); backwards
  because a correct saturated diagram has a vertex at a star of the constellation, whose site rays
  saturation links to the point and to the consumers, and a sorted ground solution (F1) sends
  their payloads to the tuple (`jointRel_of_psh_jointProbe`). The tuples of a joint relation are
  values (`isValue_of_jointRel`).
- *The joint characterisation* (`equivC_iff_jointRel`): `≃_c` at `{i} ∪ os` is equality of the
  joint relations. With one output it is D1-b's `equivC_iff_arrowRel`, through
  `jointRel_singleton_iff`; with none, the relation is the closed sorted instances of the stars'
  input payloads.

**Source contract.**
- DT's final report: §0, ll. 47–50 (D1 at the `⅋`-codomain: "≃_c is equality of the joint relation
  c ↦ ⟦(tρ, uρ)⟧ ⊆ V_B×V_B"; "this sees correlations between the two outputs, beyond the
  marginals"); §1.6, ll. 235–247 (D1-d: location `{i, o0, o1}`, equality `≃_c`, "equality of the
  joint relation", "more than the marginals: shared versus independent"); §1.5, ll. 193–219 (D1-b's
  five steps, here with several outputs); §1.8 (c), ll. 284–286 (the copy law "by D1-d, D1-b").
- VDT's final report, claim 3, ll. 176–182 (D1-d confirmed: "verdicts read the joint graph").
- The DT/GC record 7236434619 §1, and the VDT record 7238091634.
- The plan, §3, D-1, D-2 and D-4; the review of #488 (issuecomment-7316707339).

**What is not claimed.**
- D1-d's members (DT report l. 237: the members of `⊢ A^⊥, B ⅋ B` are the exhaustive splits
  `[+i(π), −o0(t), −o1(u)]`), its realisable joint sets (l. 239) and the `B × B` form
  (ll. 240–241);
  D1-a, D1-e, and `⅋`-stages: the outputs here are a list of sites, not a formula's leaves.
- Outputs of distinct sorts: the probes (`psh_jointProbe_iff`, `jointRel_of_equivC`,
  `equivC_iff_jointRel`) ask one sort at every output, as the copy law's `B` at `(3, [l])` and
  `(3, [r])`; the RIT direction asks only that the sites be case-typed.
- Anything for constellations not of the shape (bystander stars, two rays at one signed site), or
  for the empty constellation, which the hypotheses `Occurs f k₀` exclude.

**Choices made here.**
- *The correspondence relates every star of `f` to every star of `g`*, as D-2's does, and keeps
  D-2's star and port relations: rays by sign and site.
- *The tuple is a function `Nat → Term`*, read at `0` and at `1, …, os.length`; `pairValues x y`
  is the one-output tuple.
- *The probe's consumers are unary stars, one per output, in the outputs' order*
  (`outputConsumers`), each with a closed payload and the empty sort context.
- *The realising star's diagram is star-shaped* (`LinkDiagram.ofStar`: the star at the centre,
  linked to the point and to each consumer), not a path, since with several outputs the probe is no
  chain.

**Choice.** The shape, the joint relation, the correspondence and its lemmas, the ground transfer,
the probes' syntax, partners, splits and universe, the star diagrams, and the probes' backward
direction (`jointRel_of_psh_jointProbe`) use no choice. `StarShape.evenProfiles` matches rays by
`Classical.choose`. `RelationalCorrespondence.h3c` decides by excluded middle whether a star is an
alternative, so `h3c_of_jointRel`, and with it `psh_of_jointRel`, `psh_iff_of_jointRel` and
`equivC_of_jointRel`, use `Classical.choice`; so does `skeletonTree_jointPair`, through IC6's
`exists_skelOf_of_siteRay`, and with it `psh_jointProbe_of_jointRel` (also through F3's
`pSh_of_tree`), `psh_jointProbe_iff`, `jointRel_of_equivC` and `equivC_iff_jointRel`.

**Ledger** (plan §4). Scope: base. Generated here: `equivC_iff_jointRel`, `equivC_of_jointRel`,
`psh_iff_of_jointRel`, `jointRel_of_equivC` and `psh_jointProbe_iff` (G1.eqc, given S0.*). Support:
the shape and the joint relation (S0.sequent, S0.pres), the correspondence and its lemmas (S0.psh,
S0.duality, S0.H3c), the joint probes (S0.interface, S0.pres, S0.duality, S0.H3c, S0.universe) and
the star diagrams (S0.psh). Supplied here: nothing.

**Imports.** `CaseTyped.ArrowRelations`, for what carries over from D-1 and D-2 unchanged: the star
and port relations (`arrowStarRel`, `arrowPortRel`, `arrowStarRel_exists`), the congruences of
partners, labels and ground port relations (`pairUnion_odd_congr`, `dualC_siteRay_congr_iff`,
`partnerC_iff_dualC`, `vertexLabelOf_odd_congr`, `endLabelOf_odd_congr`,
`not_sameVertexLabel_of_mod`, `endLabelOf_of_altIn`, `groundPortRel_congr`),
`exists_starGround_of_closedSorted` and `LinkDiagram.subst_eq_of_endPort`; through it IC6's
`CaseTyped.InternalCompleteness` (the pair unions, `exists_skelOf_of_siteRay`,
`plainTerm_of_typed_rayRef`), `CaseTyped.ArrowPlacement` (`ArrowShape` and
`ArrowShape.payload_eq`, both there since the layering follow-up after D4),
`CaseTyped.Constellations` (`inT_of_rayTyped`, likewise), F2's `CaseTyped.RelationalInvariance`
(`RelationalCorrespondence`, `StarGround`, `GroundPortRel`), F3's `CaseTyped.TreeComponents`
(`pSh_of_tree`, and `skeletonForest_of_star`, moved there from `CaseTyped.TreeCalibration`, which
this module may not import, when this module became its second consumer) and F1's
`CaseTyped.Grounding` (`groundCorrect_of_correct`).
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

variable {S : SortSignature}

/-! ## The shape and the joint relation -/

/-- **The shape of a constellation with one input `i` and the outputs `os`** (support; ledger
S0.sequent; DT report §0, ll. 55–57, the composites' stars `[+i(π_k), −o₀(t_k), −o₁(t_k)]`): every
site ray is a `+` ray at `i` or a `−` ray at a site of `os`, every star holds one of each, and no
star holds two rays of one sign at one site. Its other rays are pads. `ArrowShape i o` is the shape
with the one output `o` (`ArrowShape.jointShape`). -/
structure JointShape (i : StableSite) (os : List StableSite) (Φ : RawConstellation signature) :
    Prop where
  /-- The site rays: `+` at the input, `−` at an output. -/
  sign : ∀ {k p : Nat} {c : Bool} {ℓ : StableSite} {u : Term signature},
    Φ.rayRef k p = some (LocalisedStellar.siteRay c ℓ u) → (c = true ∧ ℓ = i) ∨ (c = false ∧ ℓ ∈ os)
  /-- An input ray in every star. -/
  input : ∀ k, Occurs Φ k → ∃ p π, Φ.rayRef k p = some (LocalisedStellar.siteRay true i π)
  /-- A ray at every output in every star. -/
  output : ∀ k, Occurs Φ k → ∀ o ∈ os, ∃ p t,
    Φ.rayRef k p = some (LocalisedStellar.siteRay false o t)
  /-- One ray of each signed site in each star. -/
  uniq : ∀ {k p p' : Nat} {c : Bool} {ℓ : StableSite} {u u' : Term signature},
    Φ.rayRef k p = some (LocalisedStellar.siteRay c ℓ u) →
    Φ.rayRef k p' = some (LocalisedStellar.siteRay c ℓ u') → p = p'

/-- **A single-leaf arrow has the shape with one output** (support; ledger S0.sequent). -/
theorem ArrowShape.jointShape {i o : StableSite} {f : RawConstellation signature}
    (hf : ArrowShape i o f) : JointShape i [o] f where
  sign h := (hf.sign h).imp id fun ⟨hc, hℓ⟩ => ⟨hc, List.mem_singleton.mpr hℓ⟩
  input := hf.input
  output k hk o' ho' := by
    rw [List.mem_singleton] at ho'
    subst ho'
    exact hf.output k hk
  uniq := hf.uniq

variable (S) in
/-- **A sorted closed instance of a star at its signed sites** (support; ledger S0.sequent): a sort
context typing the star, and a closed sorted substitution sending its input payload to `v 0` and
its payload at the `n`-th output to `v (n + 1)`. -/
def StarJointRel (L : Location S) (i : StableSite) (os : List StableSite) (s : RawStar signature)
    (v : Nat → Term signature) : Prop :=
  ∃ Γ : SortCtx S, (∀ j, RayTyped S L Γ (s.2 j)) ∧ ∃ σ, ClosedSorted S Γ σ ∧
    (∀ j π, s.2 j = LocalisedStellar.siteRay true i π → Term.subst σ π = v 0) ∧
    ∀ (n : Nat) (hn : n < os.length) j t,
      s.2 j = LocalisedStellar.siteRay false (os[n]'hn) t → Term.subst σ t = v (n + 1)

variable (S) in
/-- **The joint relation of a constellation with one input and several outputs** (support; ledger
S0.sequent; DT report §1.8 (b), l. 282: `R_{δ∘f}(c) = Δ(R_f(c))`, `R_{(f⅋f)∘δ}(c) = R_f(c)²`;
DT/GC record 7236434619 §1, D1-d): the tuples `v` of closed values, `v 0` at the input and
`v (n + 1)` at the `n`-th output, that a star realises under a closed sorted substitution. With one
output it is `ArrowRel` (`jointRel_singleton_iff`). -/
def JointRel (L : Location S) (i : StableSite) (os : List StableSite)
    (Φ : RawConstellation signature) (v : Nat → Term signature) : Prop :=
  ∃ k s, Φ k = some s ∧ StarJointRel S L i os s v

/-- **The values `x` at the input and `y` at every output** (support; ledger S0.sequent): a tuple
of `R_f` as a tuple of the joint relation with one output. -/
def pairValues (x y : Term signature) : Nat → Term signature
  | 0 => x
  | _ + 1 => y

/-- **A closed sorted substitution sends a term of `T_τ` to a value of `τ`** (support; ledger
S0.pres). -/
theorem isValue_subst_of_closedSorted {Γ : SortCtx S} {σ : Nat → Term signature}
    (hσ : ClosedSorted S Γ σ) {τ : CaseSort S.Base} {t : Term signature} (ht : InT S Γ τ t) :
    IsValue S τ (Term.subst σ t) :=
  InTWith.subst ht fun z s' hz => hσ z s' hz.1

section Relation

variable {L : Location S} {i : StableSite} {os : List StableSite} {Φ : RawConstellation signature}

/-- **The payload of a ray of a constellation of the shape is fixed by its sign and its site**
(support; ledger S0.sequent): one star holds one ray of each signed site. -/
theorem JointShape.payload_eq (hf : JointShape i os Φ) {k p p' : Nat} {b : Bool}
    {ℓ : StableSite} {u u' : Term signature}
    (h : Φ.rayRef k p = some (LocalisedStellar.siteRay b ℓ u))
    (h' : Φ.rayRef k p' = some (LocalisedStellar.siteRay b ℓ u')) : u = u' := by
  have e : Φ.rayRef k p = some (LocalisedStellar.siteRay b ℓ u') := by
    rw [hf.uniq h h']
    exact h'
  exact (LocalisedStellar.siteRay_inj (Option.some.inj (h.symm.trans e))).2.2

/-- **With one output, the joint relation is the arrow's relation** (support; ledger S0.sequent):
D1-d's relation generalises D1-b's. -/
theorem jointRel_singleton_iff {o : StableSite} (hf : ArrowShape i o Φ) (v : Nat → Term signature) :
    JointRel S L i [o] Φ v ↔ ArrowRel S L i o Φ (v 0) (v 1) := by
  constructor
  · rintro ⟨k, s, hs, Γ, hΓ, σ, hσ, hin, hout⟩
    have hk : Occurs Φ k := by
      unfold Occurs
      rw [hs]
      rfl
    obtain ⟨p, π, hp⟩ := hf.input k hk
    obtain ⟨q, t, hq⟩ := hf.output k hk
    obtain ⟨p', hp', -⟩ := exists_of_starRayAt ((rayRef_eq_rayAt hs p).symm.trans hp)
    obtain ⟨q', hq', -⟩ := exists_of_starRayAt ((rayRef_eq_rayAt hs q).symm.trans hq)
    exact ⟨k, s, Γ, hs, hΓ, p', q', π, t, hp', hq', σ, hσ, hin p' π hp',
      hout 0 (by simp) q' t hq'⟩
  · rintro ⟨k, s, Γ, hs, hΓ, p, q, π, t, hp, hq, σ, hσ, hπ, ht⟩
    have hk₀ : Φ.rayRef k p.val = some (LocalisedStellar.siteRay true i π) := by
      rw [rayRef_eq_rayAt hs, starRayAt_val, hp]
    have hk₁ : Φ.rayRef k q.val = some (LocalisedStellar.siteRay false o t) := by
      rw [rayRef_eq_rayAt hs, starRayAt_val, hq]
    refine ⟨k, s, hs, Γ, hΓ, σ, hσ, fun j π' hj => ?_, fun n hn j t' hj => ?_⟩
    · have h' : Φ.rayRef k j.val = some (LocalisedStellar.siteRay true i π') := by
        rw [rayRef_eq_rayAt hs, starRayAt_val, hj]
      rw [hf.payload_eq h' hk₀, hπ]
    · have hn0 : n = 0 := by simp at hn; exact hn
      subst hn0
      have h' : Φ.rayRef k j.val = some (LocalisedStellar.siteRay false o t') := by
        rw [rayRef_eq_rayAt hs, starRayAt_val, hj]
        rfl
      rw [hf.payload_eq h' hk₁, ht]

/-- **The shape, star by star** (support; ledger S0.sequent): every site ray of the star is a `+`
ray at `i` or a `−` ray at a site of `os`, the star holds one of each, and one ray of each signed
site. -/
structure StarShape (i : StableSite) (os : List StableSite) (s : RawStar signature) : Prop where
  /-- The site rays: `+` at the input, `−` at an output. -/
  sign : ∀ {j : Fin s.1} {c : Bool} {ℓ : StableSite} {u : Term signature},
    s.2 j = LocalisedStellar.siteRay c ℓ u → (c = true ∧ ℓ = i) ∨ (c = false ∧ ℓ ∈ os)
  /-- An input ray. -/
  input : ∃ (j : Fin s.1) (π : Term signature), s.2 j = LocalisedStellar.siteRay true i π
  /-- A ray at every output. -/
  output : ∀ o ∈ os, ∃ (j : Fin s.1) (t : Term signature),
    s.2 j = LocalisedStellar.siteRay false o t
  /-- One ray of each signed site. -/
  uniq : ∀ {j j' : Fin s.1} {c : Bool} {ℓ : StableSite} {u u' : Term signature},
    s.2 j = LocalisedStellar.siteRay c ℓ u → s.2 j' = LocalisedStellar.siteRay c ℓ u' → j = j'

/-- **A constellation whose stars have the shape has it** (support; ledger S0.sequent). -/
theorem JointShape.of_starShape (h : ∀ k s, Φ k = some s → StarShape i os s) :
    JointShape i os Φ where
  sign {k p c ℓ u} hr := by
    cases hk : Φ k with
    | none =>
        unfold RawConstellation.rayRef at hr
        rw [hk] at hr
        cases hr
    | some s =>
        rw [rayRef_eq_rayAt hk] at hr
        obtain ⟨j, hj, -⟩ := exists_of_starRayAt hr
        exact (h k s hk).sign hj
  input k hk := by
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hk
    obtain ⟨j, π, hj⟩ := (h k s hs).input
    exact ⟨j.val, π, by rw [rayRef_eq_rayAt hs, starRayAt_val, hj]⟩
  output k hk o ho := by
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hk
    obtain ⟨j, t, hj⟩ := (h k s hs).output o ho
    exact ⟨j.val, t, by rw [rayRef_eq_rayAt hs, starRayAt_val, hj]⟩
  uniq {k p p' c ℓ u u'} hr hr' := by
    cases hk : Φ k with
    | none =>
        unfold RawConstellation.rayRef at hr
        rw [hk] at hr
        cases hr
    | some s =>
        rw [rayRef_eq_rayAt hk] at hr hr'
        obtain ⟨j, hj, rfl⟩ := exists_of_starRayAt hr
        obtain ⟨j', hj', rfl⟩ := exists_of_starRayAt hr'
        rw [(h k s hk).uniq hj hj']

/-- **The shape is kept by variants** (support; ledger S0.sequent): a reindexing of the rays and a
permutation of the variables keep each ray's sign and site. -/
theorem StarShape.variant {s s' : RawStar signature} (h : StarShape i os s) (hv : s.Variant s') :
    StarShape i os s' := by
  obtain ⟨π, ρ, hρ⟩ := hv
  have back : ∀ j', s'.2 j' = Term.rename ρ.forward (s.2 (π.backward j')) := fun j' => by
    rw [hρ, π.rightInv]
  refine ⟨fun {j' c ℓ u} hj' => ?_, ?_, fun o ho => ?_, fun {j₁ j₂ c ℓ u₁ u₂} h₁ h₂ => ?_⟩
  · rw [back] at hj'
    exact h.sign (eq_siteRay_of_rename hj')
  · obtain ⟨j, π₀, hj⟩ := h.input
    refine ⟨π.forward j, Term.rename ρ.forward π₀, ?_⟩
    rw [← hρ, hj, LocalisedStellar.rename_siteRay]
  · obtain ⟨j, t, hj⟩ := h.output o ho
    refine ⟨π.forward j, Term.rename ρ.forward t, ?_⟩
    rw [← hρ, hj, LocalisedStellar.rename_siteRay]
  · rw [back] at h₁ h₂
    have e := h.uniq (eq_siteRay_of_rename h₁) (eq_siteRay_of_rename h₂)
    rw [← π.rightInv j₁, ← π.rightInv j₂, e]

variable (S) in
/-- **A star's joint tuples are kept by variants** (support; ledger S0.sequent): the sort context
and the closed substitution are renamed with the variables. -/
theorem StarJointRel.variant {s s' : RawStar signature} (hv : s.Variant s')
    {v : Nat → Term signature} (h : StarJointRel S L i os s v) : StarJointRel S L i os s' v := by
  obtain ⟨π, ρ, hρ⟩ := hv
  obtain ⟨Γ, hΓ, σ, hσ, hin, hout⟩ := h
  have back : ∀ j', s'.2 j' = Term.rename ρ.forward (s.2 (π.backward j')) := fun j' => by
    rw [hρ, π.rightInv]
  have hsub' : ∀ u : Term signature,
      Term.subst (fun z => σ (ρ.backward z)) u = Term.subst σ (Term.rename ρ.backward u) :=
    fun u => (Term.subst_rename u ρ.backward σ).symm
  refine ⟨fun z => Γ (ρ.backward z), fun j' => ?_, fun z => σ (ρ.backward z),
    fun z s₀ hz => hσ _ s₀ hz, fun j' π' hj' => ?_, fun n hn j' t hj' => ?_⟩
  · rw [back]
    exact (hΓ _).rename ρ
  · rw [back] at hj'
    rw [hsub']
    exact hin _ _ (eq_siteRay_of_rename hj')
  · rw [back] at hj'
    rw [hsub']
    exact hout n hn _ _ (eq_siteRay_of_rename hj')

/-- **Two stars of the shape have even profiles** (support; ledger S0.H3c; B10's even split): each
holds one ray at each signed site of the shape, so matching rays by their signed site is a
bijection of their site rays. The matching ray is taken by `Classical.choose`. -/
theorem StarShape.evenProfiles {s s' : RawStar signature} (h : StarShape i os s)
    (h' : StarShape i os s') : EvenProfiles s s' := by
  have key : ∀ {s s' : RawStar signature}, StarShape i os s → StarShape i os s' →
      ∀ q : {p : Fin s.1 // IsSiteRayPos s p}, ∃ q' : {p' : Fin s'.1 // IsSiteRayPos s' p'},
        ∀ b ℓ, SiteRayAt s q.1 b ℓ ↔ SiteRayAt s' q'.1 b ℓ := by
    intro s s' h h' q
    obtain ⟨b, ℓ, t, ht⟩ := q.2
    have match_of : ∀ (j' : Fin s'.1) (t' : Term signature),
        s'.2 j' = LocalisedStellar.siteRay b ℓ t' →
          ∃ q' : {p' : Fin s'.1 // IsSiteRayPos s' p'},
            ∀ b' ℓ', SiteRayAt s q.1 b' ℓ' ↔ SiteRayAt s' q'.1 b' ℓ' := by
      intro j' t' hj'
      refine ⟨⟨j', b, ℓ, t', hj'⟩, fun b' ℓ' => ⟨fun ⟨u, hu⟩ => ?_, fun ⟨u, hu⟩ => ?_⟩⟩
      · rw [ht] at hu
        obtain ⟨rfl, rfl, -⟩ := LocalisedStellar.siteRay_inj hu
        exact ⟨t', hj'⟩
      · rw [hj'] at hu
        obtain ⟨rfl, rfl, -⟩ := LocalisedStellar.siteRay_inj hu
        exact ⟨t, ht⟩
    rcases h.sign ht with ⟨rfl, rfl⟩ | ⟨rfl, hℓ⟩
    · obtain ⟨j', π', hj'⟩ := h'.input
      exact match_of j' π' hj'
    · obtain ⟨j', t', hj'⟩ := h'.output ℓ hℓ
      exact match_of j' t' hj'
  have back : ∀ {s s' : RawStar signature}, StarShape i os s →
      ∀ (q : {p : Fin s.1 // IsSiteRayPos s p}) (q' : {p' : Fin s'.1 // IsSiteRayPos s' p'})
        (q'' : {p : Fin s.1 // IsSiteRayPos s p}),
        (∀ b ℓ, SiteRayAt s q.1 b ℓ ↔ SiteRayAt s' q'.1 b ℓ) →
        (∀ b ℓ, SiteRayAt s' q'.1 b ℓ ↔ SiteRayAt s q''.1 b ℓ) → q'' = q := by
    intro s s' h q q' q'' h₁ h₂
    obtain ⟨b, ℓ, t, ht⟩ := q.2
    obtain ⟨u, hu⟩ := (h₂ b ℓ).mp ((h₁ b ℓ).mp ⟨t, ht⟩)
    exact Subtype.ext (h.uniq hu ht)
  refine ⟨⟨fun q => Classical.choose (key h h' q), fun q' => Classical.choose (key h' h q'),
    fun q => back h q _ _ (Classical.choose_spec (key h h' q)) (Classical.choose_spec (key h' h _)),
    fun q' => back h' q' _ _ (Classical.choose_spec (key h' h q'))
      (Classical.choose_spec (key h h' _))⟩, fun q b ℓ => Classical.choose_spec (key h h' q) b ℓ⟩

variable (S) in
/-- **A closed sorted substitution of a star of the shape gives a tuple of its joint relation**
(support; ledger S0.sequent): its images of the input payload and of the outputs' payloads. -/
theorem StarShape.exists_starJointRel {s : RawStar signature} (h : StarShape i os s)
    {Γ : SortCtx S} (hΓ : ∀ j, RayTyped S L Γ (s.2 j)) {σ : Nat → Term signature}
    (hσ : ClosedSorted S Γ σ) :
    ∃ v : Nat → Term signature, StarJointRel S L i os s v ∧
      ∀ j π, s.2 j = LocalisedStellar.siteRay true i π → Term.subst σ π = v 0 := by
  obtain ⟨j₀, π₀, hj₀⟩ := h.input
  obtain ⟨tf, htf⟩ := exists_fin_family (P := fun (n : Fin os.length) (t : Term signature) =>
      ∃ j, s.2 j = LocalisedStellar.siteRay false (os.get n) t)
    fun n => let ⟨j, t, hj⟩ := h.output _ (List.get_mem os n); ⟨t, j, hj⟩
  let v : Nat → Term signature := fun n => match n with
    | 0 => Term.subst σ π₀
    | n + 1 => if hn : n < os.length then Term.subst σ (tf ⟨n, hn⟩) else .var 0
  have hin : ∀ j π, s.2 j = LocalisedStellar.siteRay true i π → Term.subst σ π = v 0 :=
    fun j π hj => by
      obtain rfl := h.uniq hj hj₀
      rw [hj] at hj₀
      rw [(LocalisedStellar.siteRay_inj hj₀).2.2]
  refine ⟨v, ⟨Γ, hΓ, σ, hσ, hin, fun n hn j t hj => ?_⟩, hin⟩
  show Term.subst σ t = if hn' : n < os.length then Term.subst σ (tf ⟨n, hn'⟩) else .var 0
  rw [dite_eq_left hn]
  obtain ⟨j', hj'⟩ := htf ⟨n, hn⟩
  obtain rfl := h.uniq hj hj'
  rw [hj] at hj'
  rw [(LocalisedStellar.siteRay_inj hj').2.2]

end Relation

/-! ## Two constellations of the shape against one test: the correspondence of their tuples -/

section Correspondence

variable {L : Location S} {i : StableSite} {os : List StableSite}
  {f g T : RawConstellation signature}

/-- **A ray of the correspondence, with its two payloads** (support; ledger S0.duality): on the
members' side two plain payloads at a case-typed site, on the test's side one payload. -/
theorem jointPortRel_payload (hcti : L.IsCaseTyped i) (hcto : ∀ o ∈ os, L.IsCaseTyped o)
    (hf : JointShape i os f) (hfT : Typed S L f) (hgT : Typed S L g) {n n' p p' : Nat}
    (hs : arrowStarRel f g n n') (hp : arrowPortRel f g T n n' p p') :
    ∃ (b : Bool) (ℓ : StableSite) (t t' : Term signature),
      (pairUnion f T).rayRef n p = some (LocalisedStellar.siteRay b ℓ t) ∧
      (pairUnion g T).rayRef n' p' = some (LocalisedStellar.siteRay b ℓ t') ∧
      (t' = t ∨ (PlainTerm t ∧ PlainTerm t' ∧ L.IsCaseTyped ℓ)) := by
  obtain ⟨b, ℓ, t, t', h, h', hodd⟩ := hp
  refine ⟨b, ℓ, t, t', h, h', ?_⟩
  rcases hs with ⟨hn, hn', -, -⟩ | ⟨hn, rfl⟩
  · rw [rayRef_pairUnion, ite_eq_left hn] at h
    rw [rayRef_pairUnion, ite_eq_left hn'] at h'
    refine .inr ⟨plainTerm_of_typed_rayRef hfT h, plainTerm_of_typed_rayRef hgT h', ?_⟩
    rcases hf.sign h with ⟨-, rfl⟩ | ⟨-, hℓ⟩
    · exact hcti
    · exact hcto ℓ hℓ
  · obtain rfl := hodd hn
    rw [rayRef_congr (pairUnion_odd_congr (M' := f) hn), h] at h'
    exact .inl (LocalisedStellar.siteRay_inj (Option.some.inj h')).2.2.symm

/-- **Partners correspond** (support; ledger S0.duality): the rays of the shape are at case-typed
sites, where partners depend on signs and sites only. -/
theorem partnerC_jointCorr_iff (hcti : L.IsCaseTyped i) (hcto : ∀ o ∈ os, L.IsCaseTyped o)
    (hf : JointShape i os f) (hfT : Typed S L f) (hgT : Typed S L g)
    {k k' j j' p p' q q' : Nat} (hk : arrowStarRel f g k k') (hj : arrowStarRel f g j j')
    (hp : arrowPortRel f g T k k' p p') (hq : arrowPortRel f g T j j' q q') :
    PartnerC L (pairUnion f T) k p j q ↔ PartnerC L (pairUnion g T) k' p' j' q' := by
  obtain ⟨b, ℓ, t, t', h₁, h₁', ht⟩ := jointPortRel_payload hcti hcto hf hfT hgT hk hp
  obtain ⟨c, m, u, u', h₂, h₂', hu⟩ := jointPortRel_payload hcti hcto hf hfT hgT hj hq
  rw [partnerC_iff_dualC h₁ h₂, partnerC_iff_dualC h₁' h₂']
  exact dualC_siteRay_congr_iff ht hu

/-- **At most one ray stands for a ray** (support; ledger S0.sequent). -/
theorem jointPortRel_functional (hg : JointShape i os g) {n n' p p₁ p₂ : Nat}
    (hs : arrowStarRel f g n n') (h₁ : arrowPortRel f g T n n' p p₁)
    (h₂ : arrowPortRel f g T n n' p p₂) : p₁ = p₂ := by
  obtain ⟨b, ℓ, t, t₁, hr, hr₁, ho₁⟩ := h₁
  obtain ⟨b', ℓ', t', t₂, hr', hr₂, ho₂⟩ := h₂
  rcases hs with ⟨-, hn', -, -⟩ | ⟨hn, -⟩
  · rw [hr] at hr'
    obtain ⟨rfl, rfl, -⟩ := LocalisedStellar.siteRay_inj (Option.some.inj hr')
    rw [rayRef_pairUnion, ite_eq_left hn'] at hr₁ hr₂
    exact hg.uniq hr₁ hr₂
  · exact (ho₁ hn).trans (ho₂ hn).symm

/-- **A ray stands for at most one ray** (support; ledger S0.sequent). -/
theorem jointPortRel_injective (hf : JointShape i os f) {n n' p₁ p₂ p' : Nat}
    (hs : arrowStarRel f g n n') (h₁ : arrowPortRel f g T n n' p₁ p')
    (h₂ : arrowPortRel f g T n n' p₂ p') : p₁ = p₂ := by
  obtain ⟨b, ℓ, t₁, t, hr₁, hr, ho₁⟩ := h₁
  obtain ⟨b', ℓ', t₂, t', hr₂, hr', ho₂⟩ := h₂
  rcases hs with ⟨hn, -, -, -⟩ | ⟨hn, -⟩
  · rw [hr] at hr'
    obtain ⟨rfl, rfl, -⟩ := LocalisedStellar.siteRay_inj (Option.some.inj hr')
    rw [rayRef_pairUnion, ite_eq_left hn] at hr₁ hr₂
    exact hf.uniq hr₁ hr₂
  · exact (ho₁ hn).symm.trans (ho₂ hn)

/-- **A star of the shape holds a ray at each signed site that another one does** (support; ledger
S0.sequent). -/
theorem JointShape.exists_siteRay (hf : JointShape i os f) (hg : JointShape i os g) {k k' p : Nat}
    (hk' : Occurs g k') {b : Bool} {ℓ : StableSite} {t : Term signature}
    (h : f.rayRef k p = some (LocalisedStellar.siteRay b ℓ t)) :
    ∃ p' t', g.rayRef k' p' = some (LocalisedStellar.siteRay b ℓ t') := by
  rcases hf.sign h with ⟨rfl, rfl⟩ | ⟨rfl, hℓ⟩
  · exact hg.input k' hk'
  · exact hg.output k' hk' ℓ hℓ

/-- **Every site ray has a ray standing for it** (support; ledger S0.sequent). -/
theorem jointPortRel_total (hf : JointShape i os f) (hg : JointShape i os g) {n n' p : Nat}
    (hs : arrowStarRel f g n n') {b : Bool} {ℓ : StableSite} {t : Term signature}
    (hr : (pairUnion f T).rayRef n p = some (LocalisedStellar.siteRay b ℓ t)) :
    ∃ p', arrowPortRel f g T n n' p p' := by
  rcases hs with ⟨hn, hn', -, hocc⟩ | ⟨hn, rfl⟩
  · have hr₀ := hr
    rw [rayRef_pairUnion, ite_eq_left hn] at hr₀
    obtain ⟨p', t', hp'⟩ := hf.exists_siteRay hg hocc hr₀
    refine ⟨p', b, ℓ, t, t', hr, ?_, fun h => absurd h (by omega)⟩
    rw [rayRef_pairUnion, ite_eq_left hn']
    exact hp'
  · refine ⟨p, b, ℓ, t, t, hr, ?_, fun _ => rfl⟩
    rw [rayRef_congr (pairUnion_odd_congr (M' := f) hn)]
    exact hr

/-- **Every site ray stands for a ray** (support; ledger S0.sequent). -/
theorem jointPortRel_total' (hf : JointShape i os f) (hg : JointShape i os g) {n n' p' : Nat}
    (hs : arrowStarRel f g n n') {b : Bool} {ℓ : StableSite} {t' : Term signature}
    (hr : (pairUnion g T).rayRef n' p' = some (LocalisedStellar.siteRay b ℓ t')) :
    ∃ p, arrowPortRel f g T n n' p p' := by
  rcases hs with ⟨hn, hn', hocc, -⟩ | ⟨hn, rfl⟩
  · have hr₀ := hr
    rw [rayRef_pairUnion, ite_eq_left hn'] at hr₀
    obtain ⟨p, t, hp⟩ := hg.exists_siteRay hf hocc hr₀
    refine ⟨p, b, ℓ, t, t', ?_, hr, fun h => absurd h (by omega)⟩
    rw [rayRef_pairUnion, ite_eq_left hn]
    exact hp
  · refine ⟨p', b, ℓ, t', t', ?_, hr, fun _ => rfl⟩
    rw [rayRef_congr (pairUnion_odd_congr (M' := g) hn)]
    exact hr

/-- **A ray has a partner iff the ray standing for it has one** (support; ledger S0.duality). -/
theorem hasPartner_jointCorr_iff (hcti : L.IsCaseTyped i) (hcto : ∀ o ∈ os, L.IsCaseTyped o)
    (hf : JointShape i os f) (hg : JointShape i os g) (hfT : Typed S L f) (hgT : Typed S L g)
    {k₀ k₀' : Nat} (hf₀ : Occurs f k₀) (hg₀ : Occurs g k₀') {k k' p p' : Nat}
    (hk : arrowStarRel f g k k') (hp : arrowPortRel f g T k k' p p') :
    HasPartner L (pairUnion f T) k p ↔ HasPartner L (pairUnion g T) k' p' := by
  constructor
  · rintro ⟨j, q, hP⟩
    obtain ⟨b, ℓ, u, hy⟩ := hP.symm.siteRay
    obtain ⟨j', hj⟩ := arrowStarRel_exists hg₀ (RawConstellation.isSome_of_rayRef hy)
    obtain ⟨q', hq⟩ := jointPortRel_total hf hg hj hy
    exact ⟨j', q', (partnerC_jointCorr_iff hcti hcto hf hfT hgT hk hj hp hq).mp hP⟩
  · rintro ⟨j', q', hP⟩
    obtain ⟨b, ℓ, u, hy⟩ := hP.symm.siteRay
    obtain ⟨j, hj⟩ := arrowStarRel_exists' hf₀ (RawConstellation.isSome_of_rayRef hy)
    obtain ⟨q, hq⟩ := jointPortRel_total' hf hg hj hy
    exact ⟨j, q, (partnerC_jointCorr_iff hcti hcto hf hfT hgT hk hj hp hq).mpr hP⟩

/-! ### The skeleton's labels -/

/-- **The alternatives of a constellation of the shape are at its input** (support; ledger
S0.H3c): its only `+` rays are there. -/
theorem eq_of_isAlternative_joint (hf : JointShape i os f) {k : Nat} {d : StableSite}
    (h : IsAlternative L f k d) : d = i := by
  obtain ⟨-, ⟨p, u, hp⟩, -⟩ := h
  rcases hf.sign hp with ⟨-, rfl⟩ | ⟨h1, -⟩
  · rfl
  · cases h1

/-- **With a second star, a star of the shape is an alternative at its input** (support; ledger
S0.H3c), against any test. -/
theorem altIn_joint_of_ne (hcti : L.IsCaseTyped i) (hf : JointShape i os f) {k k' : Nat}
    (hk : Occurs f k) (hk' : Occurs f k') (hne : k' ≠ k) : AltIn L f T (2 * k) i := by
  obtain ⟨p, π, hp⟩ := hf.input k hk
  obtain ⟨p', π', hp'⟩ := hf.input k' hk'
  exact altIn_member.mpr ⟨hcti, ⟨p, π, hp⟩, k', hne, ⟨p', π', hp'⟩⟩

/-- **With a second star, a star of the shape has its split's label** (support; ledger S0.psh). -/
theorem vertexLabelOf_joint_of_ne (hcti : L.IsCaseTyped i) (hf : JointShape i os f) {k k' : Nat}
    (hk : Occurs f k) (hk' : Occurs f k') (hne : k' ≠ k) {lab : VertexLabel} :
    VertexLabelOf L f T (2 * k) lab ↔ lab = .alt false i := by
  have halt := altIn_joint_of_ne (T := T) hcti hf hk hk' hne
  constructor
  · rintro (⟨d, hd, rfl⟩ | ⟨hn, rfl⟩)
    · rw [sideOf_two_mul, eq_of_isAlternative_joint hf (altIn_member.mp hd)]
    · exact absurd ⟨i, halt⟩ hn
  · rintro rfl
    exact .inl ⟨i, halt, by rw [sideOf_two_mul]⟩

/-- **The stars of the shape share one label** (support; ledger S0.psh): its split at the input, or
its one star. -/
theorem sameVertexLabel_joint (hcti : L.IsCaseTyped i) (hf : JointShape i os f) {k₁ k₂ : Nat}
    (h₁ : Occurs f k₁) (h₂ : Occurs f k₂) : SameVertexLabel L f T (2 * k₁) (2 * k₂) := by
  intro lab
  by_cases h : k₁ = k₂
  · subst h
    exact Iff.rfl
  · rw [vertexLabelOf_joint_of_ne hcti hf h₁ h₂ (Ne.symm h),
      vertexLabelOf_joint_of_ne hcti hf h₂ h₁ h]

/-- **Two rays of the shape share an end label iff they have one sign and one site** (support;
ledger S0.psh): bundles when there are two stars or more, positions when there is one, and one
star has one ray of each signed site. -/
theorem sameEndLabel_joint_iff (hcti : L.IsCaseTyped i) (hf : JointShape i os f)
    {k₁ k₂ p q : Nat} (h₁ : Occurs f k₁) (h₂ : Occurs f k₂) {b c : Bool} {ℓ m : StableSite}
    {t u : Term signature} (hp : f.rayRef k₁ p = some (LocalisedStellar.siteRay b ℓ t))
    (hq : f.rayRef k₂ q = some (LocalisedStellar.siteRay c m u)) :
    SameEndLabel L f T (2 * k₁) p (2 * k₂) q ↔ b = c ∧ ℓ = m := by
  have hp' : (pairUnion f T).rayRef (2 * k₁) p = some (LocalisedStellar.siteRay b ℓ t) :=
    (rayRef_pairUnion_even f T k₁ p).trans hp
  have hq' : (pairUnion f T).rayRef (2 * k₂) q = some (LocalisedStellar.siteRay c m u) :=
    (rayRef_pairUnion_even f T k₂ q).trans hq
  by_cases h : k₁ = k₂
  · subst h
    constructor
    · intro hs
      by_cases hbl : b = c ∧ ℓ = m
      · exact hbl
      · exfalso
        have hpq : p ≠ q := by
          rintro rfl
          rw [hp] at hq
          obtain ⟨h1, h2, -⟩ := LocalisedStellar.siteRay_inj (Option.some.inj hq)
          exact hbl ⟨h1, h2⟩
        have hnalt : ¬ ∃ d, AltIn L f T (2 * k₁) d := by
          rintro ⟨d, hd⟩
          have he := (endLabelOf_of_altIn hd hq').mp
            ((hs _).mp ((endLabelOf_of_altIn hd hp').mpr rfl))
          injection he with hℓ hb
          exact hbl ⟨hb, hℓ⟩
        rcases (hs _).mp (.inr ⟨hnalt, rfl⟩) with ⟨hd, -⟩ | ⟨-, he⟩
        · exact hnalt hd
        · injection he with he
          exact hpq he
    · rintro ⟨rfl, rfl⟩
      obtain rfl := hf.uniq hp hq
      exact fun _ => Iff.rfl
  · have ha₁ := altIn_joint_of_ne (T := T) hcti hf h₁ h₂ (Ne.symm h)
    have ha₂ := altIn_joint_of_ne (T := T) hcti hf h₂ h₁ h
    constructor
    · intro hs
      have he := (endLabelOf_of_altIn ha₂ hq').mp
        ((hs _).mp ((endLabelOf_of_altIn ha₁ hp').mpr rfl))
      injection he with hℓ hb
      exact ⟨hb, hℓ⟩
    · rintro ⟨rfl, rfl⟩ lab
      rw [endLabelOf_of_altIn ha₁ hp', endLabelOf_of_altIn ha₂ hq']

/-- **Skeleton vertices correspond** (support; ledger S0.psh): the stars of the shape share one
label on both sides, a test's star keeps its own, and the two sides never meet. -/
theorem sameVertexLabel_jointCorr_iff (hcti : L.IsCaseTyped i) (hf : JointShape i os f)
    (hg : JointShape i os g) {k k' j j' : Nat} (hk : arrowStarRel f g k k')
    (hj : arrowStarRel f g j j') :
    SameVertexLabel L f T k j ↔ SameVertexLabel L g T k' j' := by
  rcases hk with ⟨hk0, hk0', hkf, hkg⟩ | ⟨hk1, rfl⟩ <;>
    rcases hj with ⟨hj0, hj0', hjf, hjg⟩ | ⟨hj1, rfl⟩
  · rw [show k = 2 * (k / 2) by omega, show j = 2 * (j / 2) by omega,
      show k' = 2 * (k' / 2) by omega, show j' = 2 * (j' / 2) by omega]
    exact iff_of_true (sameVertexLabel_joint hcti hf hkf hjf)
      (sameVertexLabel_joint hcti hg hkg hjg)
  · exact iff_of_false (not_sameVertexLabel_of_mod hk0 hj1) (not_sameVertexLabel_of_mod hk0' hj1)
  · exact iff_of_false (fun h => not_sameVertexLabel_of_mod hj0 hk1 fun lab => (h lab).symm)
      (fun h => not_sameVertexLabel_of_mod hj0' hk1 fun lab => (h lab).symm)
  · exact forall_congr' fun _ =>
      iff_congr (vertexLabelOf_odd_congr hk1) (vertexLabelOf_odd_congr hj1)

/-- **Within one skeleton vertex, keys correspond** (support; ledger S0.psh): the rays standing for
each other have one sign and one site, which is all the shape's end labels record. -/
theorem sameEndLabel_jointCorr_iff (hcti : L.IsCaseTyped i) (hf : JointShape i os f)
    (hg : JointShape i os g) {k k' j j' p p' q q' : Nat} (hk : arrowStarRel f g k k')
    (hj : arrowStarRel f g j j') (hkj : SameVertexLabel L f T k j)
    (hp : arrowPortRel f g T k k' p p') (hq : arrowPortRel f g T j j' q q') :
    SameEndLabel L f T k p j q ↔ SameEndLabel L g T k' p' j' q' := by
  obtain ⟨b, ℓ, t, t', h₁, h₁', hp₁⟩ := hp
  obtain ⟨c, m, u, u', h₂, h₂', hq₁⟩ := hq
  rcases hk with ⟨hk0, hk0', hkf, hkg⟩ | ⟨hk1, rfl⟩ <;>
    rcases hj with ⟨hj0, hj0', hjf, hjg⟩ | ⟨hj1, rfl⟩
  · rw [rayRef_pairUnion, ite_eq_left hk0] at h₁
    rw [rayRef_pairUnion, ite_eq_left hj0] at h₂
    rw [rayRef_pairUnion, ite_eq_left hk0'] at h₁'
    rw [rayRef_pairUnion, ite_eq_left hj0'] at h₂'
    rw [show k = 2 * (k / 2) by omega, show j = 2 * (j / 2) by omega,
      show k' = 2 * (k' / 2) by omega, show j' = 2 * (j' / 2) by omega,
      sameEndLabel_joint_iff hcti hf hkf hjf h₁ h₂, sameEndLabel_joint_iff hcti hg hkg hjg h₁' h₂']
  · exact absurd hkj (not_sameVertexLabel_of_mod hk0 hj1)
  · exact absurd (fun lab => (hkj lab).symm) (not_sameVertexLabel_of_mod hj0 hk1)
  · obtain rfl := hp₁ hk1
    obtain rfl := hq₁ hj1
    exact forall_congr' fun _ => iff_congr (endLabelOf_odd_congr hk1) (endLabelOf_odd_congr hj1)

/-! ### Ground port relations -/

/-- **A sorted ground instance of a star gives a tuple of its joint relation** (support; ledger
S0.sequent): the instance's payloads at the input and at each output. -/
theorem starJointRel_of_starGround {Φ : RawConstellation signature} (hf : JointShape i os Φ)
    {k : Nat} {s : RawStar signature} (hs : Φ k = some s) {ζ : Nat → Term signature}
    (hz : StarGround L s ζ) :
    ∃ v : Nat → Term signature, StarJointRel S L i os s v ∧
      (∀ p π, Φ.rayRef k p = some (LocalisedStellar.siteRay true i π) → Term.subst ζ π = v 0) ∧
      ∀ (n : Nat) (hn : n < os.length) p t,
        Φ.rayRef k p = some (LocalisedStellar.siteRay false (os[n]'hn) t) →
          Term.subst ζ t = v (n + 1) := by
  have hk : Occurs Φ k := by
    unfold Occurs
    rw [hs]
    rfl
  obtain ⟨p₀, π₀, hp₀⟩ := hf.input k hk
  obtain ⟨tf, htf⟩ := exists_fin_family (P := fun (n : Fin os.length) (t : Term signature) =>
      ∃ p, Φ.rayRef k p = some (LocalisedStellar.siteRay false (os.get n) t))
    fun n => let ⟨p, t, hp⟩ := hf.output k hk _ (List.get_mem os n); ⟨t, p, hp⟩
  let v : Nat → Term signature := fun n => match n with
    | 0 => Term.subst ζ π₀
    | n + 1 => if hn : n < os.length then Term.subst ζ (tf ⟨n, hn⟩) else .var 0
  have hin : ∀ p π, Φ.rayRef k p = some (LocalisedStellar.siteRay true i π) →
      Term.subst ζ π = v 0 := fun p π hp => by
    show Term.subst ζ π = Term.subst ζ π₀
    rw [hf.payload_eq hp hp₀]
  have hout : ∀ (n : Nat) (hn : n < os.length) p t,
      Φ.rayRef k p = some (LocalisedStellar.siteRay false (os[n]'hn) t) →
        Term.subst ζ t = v (n + 1) := fun n hn p t hp => by
    show Term.subst ζ t = if hn' : n < os.length then Term.subst ζ (tf ⟨n, hn'⟩) else .var 0
    rw [dite_eq_left hn]
    obtain ⟨p', hp'⟩ := htf ⟨n, hn⟩
    rw [hf.payload_eq hp hp']
  obtain ⟨Γ, hΓ, hcl, -⟩ := hz
  refine ⟨v, ⟨Γ, hΓ, ζ, hcl, fun j π hj => hin j.val π ?_, fun n hn j t hj => hout n hn j.val t ?_⟩,
    hin, hout⟩
  · rw [rayRef_eq_rayAt hs, starRayAt_val, hj]
  · rw [rayRef_eq_rayAt hs, starRayAt_val, hj]

/-- **A tuple of a star's joint relation is a sorted ground instance of it** (support; ledger
S0.sequent): the closed sorted substitution, extended to the R00 variables, which the payloads at
the case-typed input and outputs do not have. -/
theorem exists_starGround_of_starJointRel (hcti : L.IsCaseTyped i)
    (hcto : ∀ o ∈ os, L.IsCaseTyped o) {s : RawStar signature} {v : Nat → Term signature}
    (h : StarJointRel S L i os s v) :
    ∃ ζ, StarGround L s ζ ∧
      (∀ j π, s.2 j = LocalisedStellar.siteRay true i π → Term.subst ζ π = v 0) ∧
      ∀ (n : Nat) (hn : n < os.length) j t,
        s.2 j = LocalisedStellar.siteRay false (os[n]'hn) t → Term.subst ζ t = v (n + 1) := by
  obtain ⟨Γ, hΓ, σ, hσ, hin, hout⟩ := h
  obtain ⟨ζ, hζ, hag⟩ := exists_starGround_of_closedSorted hΓ hσ
  have hsorted : ∀ {ℓ : StableSite} {b : Bool} {u : Term signature}, L.IsCaseTyped ℓ →
      RayTyped S L Γ (LocalisedStellar.siteRay b ℓ u) → Term.subst ζ u = Term.subst σ u := by
    intro ℓ b u hct hr
    obtain ⟨τ, -, hτ⟩ := hct
    rcases payload_of_rayTyped hr with ⟨τ', -, hu⟩ | ⟨hn, -⟩
    · refine Term.subst_congr_hasVar _ _ fun z hz => hag z ?_
      obtain ⟨s', hs', -⟩ := InTWith.exists_of_hasVar hu hz
      rw [hs']
      rfl
    · rw [hτ] at hn
      cases hn
  refine ⟨ζ, hζ, fun j π hj => ?_, fun n hn j t hj => ?_⟩
  · rw [hsorted hcti (hj ▸ hΓ j), hin j π hj]
  · rw [hsorted (hcto _ (List.getElem_mem hn)) (hj ▸ hΓ j), hout n hn j t hj]

/-- **A ground tuple of a star is one of a star of a constellation with a larger joint relation**
(support; ledger S0.psh; DT report §1.5, step 4, "the count depends on f only through Graph(f)",
with several outputs): the tuple's payloads at the input and the outputs are a tuple of the first
constellation's joint relation (`starJointRel_of_starGround`), so of the second's, which some star
of it realises (`exists_starGround_of_starJointRel`), with the same ground site rays. -/
theorem groundPortRel_joint_transfer (hcti : L.IsCaseTyped i) (hcto : ∀ o ∈ os, L.IsCaseTyped o)
    {Φ Ψ : RawConstellation signature} (hΦ : JointShape i os Φ) (hΨ : JointShape i os Ψ)
    (hΦT : Typed S L Φ) (hΨT : Typed S L Ψ)
    (hR : ∀ v, JointRel S L i os Φ v → JointRel S L i os Ψ v) {k : Nat}
    {gt : Nat → Term signature} (h : GroundPortRel L (pairUnion Φ T) (2 * k) gt) :
    ∃ k' gt', Occurs Ψ k' ∧ GroundPortRel L (pairUnion Ψ T) (2 * k') gt' ∧
      ∀ p p' b ℓ u u', Φ.rayRef k p = some (LocalisedStellar.siteRay b ℓ u) →
        Ψ.rayRef k' p' = some (LocalisedStellar.siteRay b ℓ u') → gt' p' = gt p := by
  obtain ⟨s, ζ, hs, hz, hgt⟩ := h
  rw [pairUnion_member] at hs
  obtain ⟨v, hv, hin, hout⟩ := starJointRel_of_starGround hΦ hs hz
  obtain ⟨k', s', hs', hv'⟩ := hR v ⟨k, s, hs, hv⟩
  obtain ⟨ζ', hz', hin', hout'⟩ := exists_starGround_of_starJointRel hcti hcto hv'
  have hk' : Occurs Ψ k' := by
    unfold Occurs
    rw [hs']
    rfl
  have rayOf : ∀ {p' r'}, Ψ.rayRef k' p' = some r' → ∃ j, s'.2 j = r' := fun hr => by
    rw [rayRef_eq_rayAt hs'] at hr
    obtain ⟨j, hj, -⟩ := exists_of_starRayAt hr
    exact ⟨j, hj⟩
  refine ⟨k', groundRays (pairUnion Ψ T) (2 * k') ζ', hk',
    ⟨s', ζ', (pairUnion_member Ψ T k').trans hs', hz', fun p r hr => groundRays_of_rayRef hr⟩, ?_⟩
  intro p p' b ℓ u u' hp hp'
  rw [groundRays_of_rayRef ((rayRef_pairUnion_even Ψ T k' p').trans hp'),
    hgt p _ ((rayRef_pairUnion_even Φ T k p).trans hp),
    LocalisedStellar.subst_underlying_siteRay _ _ _ (plainTerm_of_typed_rayRef hΨT hp'),
    LocalisedStellar.subst_underlying_siteRay _ _ _ (plainTerm_of_typed_rayRef hΦT hp)]
  have key : Term.subst ζ' u' = Term.subst ζ u := by
    obtain ⟨j', hj'⟩ := rayOf hp'
    rcases hΦ.sign hp with ⟨rfl, rfl⟩ | ⟨rfl, hℓ⟩
    · rw [hin' j' u' hj', hin p u hp]
    · obtain ⟨n, hn, rfl⟩ := List.mem_iff_getElem.mp hℓ
      rw [hout' n hn j' u' hj', hout n hn p u hp]
  rw [key]

end Correspondence

/-! ## RIT for two constellations of the shape with one joint relation (D1-d, (⇐)) -/

section SameRelation

variable {L : Location S} {i : StableSite} {os : List StableSite} {f g : RawConstellation signature}

/-- **The relational correspondence between `f ⊎ T` and `g ⊎ T`** (support; ledger S0.psh; plan
§3, D-2's route with several outputs; DT report §1.5, steps 1–4): for two constellations of the
shape with one joint relation, every star of `f` stands for every star of `g`, every star of the
test `T` for itself, and rays stand for each other when they have one sign and one site
(`arrowStarRel`, `arrowPortRel`). The ground port relations correspond because the joint relations
are equal (`groundPortRel_joint_transfer`). Nothing is asked of `T`. -/
def jointCorrespondence (hcti : L.IsCaseTyped i) (hcto : ∀ o ∈ os, L.IsCaseTyped o)
    (hf : JointShape i os f) (hg : JointShape i os g) (hfT : Typed S L f) (hgT : Typed S L g)
    {k₀ k₀' : Nat} (hf₀ : Occurs f k₀) (hg₀ : Occurs g k₀')
    (hfg : ∀ v, JointRel S L i os f v → JointRel S L i os g v)
    (hgf : ∀ v, JointRel S L i os g v → JointRel S L i os f v)
    (T : RawConstellation signature) : RelationalCorrespondence L f T g T where
  star := arrowStarRel f g
  port := arrowPortRel f g T
  port_siteRay _ := fun ⟨b, ℓ, t, t', h, h', _⟩ => ⟨b, ℓ, t, t', h, h'⟩
  port_functional := jointPortRel_functional hg
  port_injective := jointPortRel_injective hf
  port_total hs := fun ⟨_, _, hP⟩ =>
    let ⟨_, _, _, hr⟩ := hP.siteRay
    jointPortRel_total hf hg hs hr
  port_total' hs := fun ⟨_, _, hP⟩ =>
    let ⟨_, _, _, hr⟩ := hP.siteRay
    jointPortRel_total' hf hg hs hr
  partners := hasPartner_jointCorr_iff hcti hcto hf hg hfT hgT hf₀ hg₀
  ground_forth n gt h := by
    rcases Nat.mod_two_eq_zero_or_one n with hn | hn
    · have h' : GroundPortRel L (pairUnion f T) (2 * (n / 2)) gt := by
        rwa [show 2 * (n / 2) = n by omega]
      obtain ⟨k', gt', hk', hgr, hm⟩ :=
        groundPortRel_joint_transfer hcti hcto hf hg hfT hgT hfg h'
      have hocc : Occurs f (n / 2) := by
        obtain ⟨s, -, hs, -⟩ := h
        have ho : Occurs (pairUnion f T) n := by
          unfold Occurs
          rw [hs]
          rfl
        rcases occurs_pairUnion_cases ho with ⟨-, h0⟩ | ⟨h1, -⟩
        · exact h0
        · exact absurd h1 (by omega)
      refine ⟨2 * k', gt', .inl ⟨hn, by omega, hocc, by rwa [show 2 * k' / 2 = k' by omega]⟩,
        hgr, fun p p' hp => ?_⟩
      obtain ⟨b, ℓ, u, u', h₁, h₂, -⟩ := hp
      rw [rayRef_pairUnion, ite_eq_left hn] at h₁
      rw [rayRef_pairUnion_even] at h₂
      exact hm p p' b ℓ u u' h₁ h₂
    · refine ⟨n, gt, .inr ⟨hn, rfl⟩, (groundPortRel_congr (pairUnion_odd_congr hn)).mp h,
        fun p p' hp => ?_⟩
      obtain ⟨-, -, -, -, -, -, he⟩ := hp
      rw [he hn]
  ground_back n' gt' h := by
    rcases Nat.mod_two_eq_zero_or_one n' with hn | hn
    · have h' : GroundPortRel L (pairUnion g T) (2 * (n' / 2)) gt' := by
        rwa [show 2 * (n' / 2) = n' by omega]
      obtain ⟨k, gt, hk, hfr, hm⟩ := groundPortRel_joint_transfer hcti hcto hg hf hgT hfT hgf h'
      have hocc : Occurs g (n' / 2) := by
        obtain ⟨s, -, hs, -⟩ := h
        have ho : Occurs (pairUnion g T) n' := by
          unfold Occurs
          rw [hs]
          rfl
        rcases occurs_pairUnion_cases ho with ⟨-, h0⟩ | ⟨h1, -⟩
        · exact h0
        · exact absurd h1 (by omega)
      refine ⟨2 * k, gt, .inl ⟨by omega, hn, by rwa [show 2 * k / 2 = k by omega], hocc⟩,
        hfr, fun p p' hp => ?_⟩
      obtain ⟨b, ℓ, u, u', h₁, h₂, -⟩ := hp
      rw [rayRef_pairUnion_even] at h₁
      rw [rayRef_pairUnion, ite_eq_left hn] at h₂
      exact (hm p' p b ℓ u' u h₂ h₁).symm
    · refine ⟨n', gt', .inr ⟨hn, rfl⟩, (groundPortRel_congr (pairUnion_odd_congr hn)).mp h,
        fun p p' hp => ?_⟩
      obtain ⟨-, -, -, -, -, -, he⟩ := hp
      rw [he hn]
  vertexLabel := sameVertexLabel_jointCorr_iff hcti hf hg
  endLabel hk hj hkj hp hq := sameEndLabel_jointCorr_iff hcti hf hg hk hj hkj hp hq

/-- **H3_c against a test does not depend on the joint relation's constellation** (support; ledger
S0.H3c; DT report §1.5, step 1, with several outputs): H3_c transfers along the correspondence
(`RelationalCorrespondence.h3c`), whose target's splits are `g`'s, well-shaped, and the test's. -/
theorem h3c_of_jointRel (hcti : L.IsCaseTyped i) (hcto : ∀ o ∈ os, L.IsCaseTyped o)
    (hf : JointShape i os f) (hg : JointShape i os g) (hfT : Typed S L f) (hgT : Typed S L g)
    (hgs : SplitsWellShaped L g) {k₀ k₀' : Nat} (hf₀ : Occurs f k₀) (hg₀ : Occurs g k₀')
    (hfg : ∀ v, JointRel S L i os f v → JointRel S L i os g v)
    (hgf : ∀ v, JointRel S L i os g v → JointRel S L i os f v)
    {T : RawConstellation signature} (h : H3c L f T) : H3c L g T :=
  (jointCorrespondence hcti hcto hf hg hfT hgT hf₀ hg₀ hfg hgf T).h3c
    (fun _ hn' => arrowStarRel_exists' hf₀ hn')
    (fun hk hj hp hq => partnerC_jointCorr_iff hcti hcto hf hfT hgT hk hj hp hq) h hgs
    h.splitsTest

/-- **Two constellations of the shape with one joint relation pass the same tests, forwards, with a
sort oracle** (support; ledger S0.psh): RIT along the correspondence
(`RelationalCorrespondence.psh_of_oracle`), the target pair in `𝒰_c` by `h3c_of_jointRel`. Every
correct saturated diagram moves over its own graph, cyclic ones included. -/
theorem psh_of_jointRel (O : SortOracle S) (hcti : L.IsCaseTyped i)
    (hcto : ∀ o ∈ os, L.IsCaseTyped o) (hf : JointShape i os f) (hg : JointShape i os g)
    (hfT : Typed S L f) (hgU : UniverseOne L g) (hgs : SplitsWellShaped L g) {k₀ k₀' : Nat}
    (hf₀ : Occurs f k₀) (hg₀ : Occurs g k₀')
    (hfg : ∀ v, JointRel S L i os f v → JointRel S L i os g v)
    (hgf : ∀ v, JointRel S L i os g v → JointRel S L i os f v)
    {T : RawConstellation signature} (h : PSh L f T) : PSh L g T := by
  have hU := h.1.core
  exact (jointCorrespondence hcti hcto hf hg hfT hgU.1 hf₀ hg₀ hfg hgf T).psh_of_oracle O
    ⟨hgU, hU.test, h3c_of_jointRel hcti hcto hf hg hfT hgU.1 hgs hf₀ hg₀ hfg hgf hU.h3c⟩ h

/-- **D1-d, (⇐): two constellations of the shape with one joint relation pass the same tests**
(generated; ledger G1.eqc, given S0.*; DT report §1.5, step 4, with several outputs; plan §3,
D-2's route): against every test, interface or not, at every location where the input and the
outputs are case-typed. -/
theorem psh_iff_of_jointRel (O : SortOracle S) (hcti : L.IsCaseTyped i)
    (hcto : ∀ o ∈ os, L.IsCaseTyped o) (hf : JointShape i os f) (hg : JointShape i os g)
    (hfU : UniverseOne L f) (hgU : UniverseOne L g) (hfs : SplitsWellShaped L f)
    (hgs : SplitsWellShaped L g) {k₀ k₀' : Nat} (hf₀ : Occurs f k₀) (hg₀ : Occurs g k₀')
    (hR : ∀ v, JointRel S L i os f v ↔ JointRel S L i os g v)
    (T : RawConstellation signature) : PSh L f T ↔ PSh L g T :=
  ⟨psh_of_jointRel O hcti hcto hf hg hfU.1 hgU hgs hf₀ hg₀ (fun v => (hR v).mp)
      (fun v => (hR v).mpr),
    psh_of_jointRel O hcti hcto hg hf hgU.1 hfU hfs hg₀ hf₀ (fun v => (hR v).mpr)
      (fun v => (hR v).mp)⟩

/-- **D1-d, (⇐), as `≃_c`** (generated; ledger G1.eqc, given S0.*): two constellations of the shape
with one joint relation are `≃_c` at any location where the input and the outputs are case-typed. -/
theorem equivC_of_jointRel (O : SortOracle S) (hcti : L.IsCaseTyped i)
    (hcto : ∀ o ∈ os, L.IsCaseTyped o) (hf : JointShape i os f) (hg : JointShape i os g)
    (hfU : UniverseOne L f) (hgU : UniverseOne L g) (hfs : SplitsWellShaped L f)
    (hgs : SplitsWellShaped L g) {k₀ k₀' : Nat} (hf₀ : Occurs f k₀) (hg₀ : Occurs g k₀')
    (hR : ∀ v, JointRel S L i os f v ↔ JointRel S L i os g v) : EquivC L f g :=
  fun T _ => psh_iff_of_jointRel O hcti hcto hf hg hfU hgU hfs hgs hf₀ hg₀ hR T

end SameRelation

/-! ## Joint probes: a point at the input and a consumer at each output -/

/-- **The consumers at the outputs** (support; ledger S0.interface): `[+os[n](w n)]`, one star for
each output. -/
def outputConsumers (os : List StableSite) (w : Nat → Term signature) :
    RawConstellation signature :=
  RawConstellation.ofList (List.ofFn fun n : Fin os.length =>
    unaryStar (LocalisedStellar.siteRay true (os.get n) (w n.val)))

/-- **The joint probe of a tuple** (support; ledger S0.interface; DT report §1.5, step 5, the graph
probes, with several outputs; the review of #488: "probes at all three sites"): the point
`[−i(v 0)]` at the input and one consumer `[+os[n](v (n + 1))]` at each output. In
`Φ ⊎ jointProbe i os v` the point is at `1` and the `n`-th consumer at `4n + 3`. -/
def jointProbe (i : StableSite) (os : List StableSite) (v : Nat → Term signature) :
    RawConstellation signature :=
  (point i (v 0)).disjointUnion (outputConsumers os fun n => v (n + 1))

section Probes

variable {L : Location S} {i : StableSite} {os : List StableSite} {Φ : RawConstellation signature}
  {v : Nat → Term signature}

/-- **The `m`-th consumer at the outputs** (support; ledger S0.pres). -/
theorem outputConsumers_apply (os : List StableSite) (w : Nat → Term signature) (m : Nat) :
    outputConsumers os w m = if hm : m < os.length then
      some (unaryStar (LocalisedStellar.siteRay true (os[m]'hm) (w m))) else none := by
  unfold outputConsumers RawConstellation.ofList
  by_cases hm : m < os.length
  · rw [dite_eq_left hm, List.getElem?_eq_getElem (by simpa using hm), List.getElem_ofFn]
    rfl
  · rw [dite_eq_right hm, List.getElem?_eq_none (by simp; omega)]

/-- **The stars of the consumers at the outputs** (support; ledger S0.pres). -/
theorem occurs_outputConsumers {w : Nat → Term signature} {m : Nat} :
    Occurs (outputConsumers os w) m ↔ m < os.length := by
  unfold Occurs
  rw [outputConsumers_apply]
  by_cases hm : m < os.length
  · rw [dite_eq_left hm]
    exact iff_of_true rfl hm
  · rw [dite_eq_right hm]
    exact iff_of_false (by simp) hm

/-- **The rays of the consumers at the outputs** (support; ledger S0.pres). -/
theorem rayRef_outputConsumers {w : Nat → Term signature} {m p : Nat} {r : Term signature}
    (h : (outputConsumers os w).rayRef m p = some r) :
    p = 0 ∧ ∃ hm : m < os.length, r = LocalisedStellar.siteRay true (os[m]'hm) (w m) := by
  have hm : m < os.length := occurs_outputConsumers.mp (RawConstellation.isSome_of_rayRef h)
  have hs : outputConsumers os w m =
      some (unaryStar (LocalisedStellar.siteRay true (os[m]'hm) (w m))) := by
    rw [outputConsumers_apply, dite_eq_left hm]
  rw [LocalisedStellar.rayRef_of_some hs] at h
  split at h
  · rename_i hp
    have hp' : p = 0 := by
      have : p < 1 := hp
      omega
    exact ⟨hp', hm, (Option.some.inj h).symm⟩
  · cases h

/-- **The ray of the `m`-th consumer** (support; ledger S0.pres). -/
theorem rayRef_outputConsumers_of_lt {w : Nat → Term signature} {m : Nat} (hm : m < os.length) :
    (outputConsumers os w).rayRef m 0 =
      some (LocalisedStellar.siteRay true (os[m]'hm) (w m)) := by
  have hs : outputConsumers os w m =
      some (unaryStar (LocalisedStellar.siteRay true (os[m]'hm) (w m))) := by
    rw [outputConsumers_apply, dite_eq_left hm]
  rw [LocalisedStellar.rayRef_of_some hs]
  rfl

/-- **The rays of `Φ ⊎ jointProbe i os v`** (support; ledger S0.pres): `Φ`'s at the even stars,
the point's at `(1, 0)`, and the `m`-th consumer's at `(4m + 3, 0)`. -/
theorem rayRef_jointPair {n p : Nat} {r : Term signature}
    (h : (pairUnion Φ (jointProbe i os v)).rayRef n p = some r) :
    (n % 2 = 0 ∧ Φ.rayRef (n / 2) p = some r) ∨
      (n = 1 ∧ p = 0 ∧ r = LocalisedStellar.siteRay false i (v 0)) ∨
      ∃ m, n = 4 * m + 3 ∧ p = 0 ∧ ∃ hm : m < os.length,
        r = LocalisedStellar.siteRay true (os[m]'hm) (v (m + 1)) := by
  rw [rayRef_pairUnion] at h
  by_cases hn : n % 2 = 0
  · rw [ite_eq_left hn] at h
    exact .inl ⟨hn, h⟩
  · rw [ite_eq_right hn] at h
    rcases LocalisedStellar.rayRef_oneRay_union h with ⟨h0, rfl, rfl⟩ | ⟨hm, h1⟩
    · exact .inr (.inl ⟨by omega, rfl, rfl⟩)
    · obtain ⟨rfl, hm', rfl⟩ := rayRef_outputConsumers h1
      exact .inr (.inr ⟨n / 2 / 2, by omega, rfl, hm', rfl⟩)

/-- **The point's ray, at `(1, 0)`** (support; ledger S0.pres). -/
theorem rayRef_jointPair_point :
    (pairUnion Φ (jointProbe i os v)).rayRef 1 0 =
      some (LocalisedStellar.siteRay false i (v 0)) :=
  (rayRef_pairUnion_odd Φ _ 0 0).trans LocalisedStellar.rayRef_oneRay_union_zero

/-- **The `m`-th consumer's ray, at `(4m + 3, 0)`** (support; ledger S0.pres). -/
theorem rayRef_jointPair_consumer {m : Nat} (hm : m < os.length) :
    (pairUnion Φ (jointProbe i os v)).rayRef (4 * m + 3) 0 =
      some (LocalisedStellar.siteRay true (os[m]'hm) (v (m + 1))) := by
  rw [show 4 * m + 3 = 2 * (2 * m + 1) + 1 by omega, rayRef_pairUnion_odd, jointProbe,
    LocalisedStellar.rayRef_oneRay_union_odd]
  exact rayRef_outputConsumers_of_lt hm

/-- **The stars of `Φ ⊎ jointProbe i os v`** (support; ledger S0.pres). -/
theorem occurs_jointPair {n : Nat} (h : Occurs (pairUnion Φ (jointProbe i os v)) n) :
    (n % 2 = 0 ∧ Occurs Φ (n / 2)) ∨ n = 1 ∨ ∃ m, n = 4 * m + 3 ∧ m < os.length := by
  rcases occurs_pairUnion_cases h with h0 | ⟨hn, h1⟩
  · exact .inl h0
  · rcases occurs_pairUnion_cases h1 with ⟨hm, h2⟩ | ⟨hm, h2⟩
    · have := RawConstellation.ofList_isSome_iff.mp h2
      simp only [List.length_singleton] at this
      exact .inr (.inl (by omega))
    · exact .inr (.inr ⟨n / 2 / 2, by omega, occurs_outputConsumers.mp h2⟩)

/-- **The partners of `Φ ⊎ jointProbe i os v`** (support; ledger S0.duality), for `Φ` of the shape
at pairwise distinct sites: an input ray of `Φ` and the point's ray, or a ray of `Φ` at the `m`-th
output and the `m`-th consumer's ray, each way round. -/
theorem partnerC_jointPair (hsites : (i :: os).Nodup) (hf : JointShape i os Φ) {n p n' q : Nat}
    (h : PartnerC L (pairUnion Φ (jointProbe i os v)) n p n' q) :
    (n % 2 = 0 ∧ (∃ π, Φ.rayRef (n / 2) p = some (LocalisedStellar.siteRay true i π)) ∧
        n' = 1 ∧ q = 0) ∨
      (n = 1 ∧ p = 0 ∧ n' % 2 = 0 ∧
        ∃ π, Φ.rayRef (n' / 2) q = some (LocalisedStellar.siteRay true i π)) ∨
      (n % 2 = 0 ∧ ∃ m, ∃ hm : m < os.length,
        (∃ t, Φ.rayRef (n / 2) p = some (LocalisedStellar.siteRay false (os[m]'hm) t)) ∧
          n' = 4 * m + 3 ∧ q = 0) ∨
      (∃ m, ∃ hm : m < os.length, n = 4 * m + 3 ∧ p = 0 ∧ n' % 2 = 0 ∧
        ∃ t, Φ.rayRef (n' / 2) q = some (LocalisedStellar.siteRay false (os[m]'hm) t)) := by
  have hio : i ∉ os := (List.nodup_cons.mp hsites).1
  have hnd : os.Nodup := (List.nodup_cons.mp hsites).2
  obtain ⟨xr, yr, hx, hy, c, ℓ, t, u, rfl, rfl, -, -, -⟩ := h
  rcases rayRef_jointPair hx with ⟨hn, hx'⟩ | ⟨rfl, rfl, he⟩ | ⟨m, rfl, rfl, hm, he⟩ <;>
    rcases rayRef_jointPair hy with ⟨hn', hy'⟩ | ⟨rfl, rfl, he'⟩ | ⟨m', rfl, rfl, hm', he'⟩
  · exfalso
    rcases hf.sign hx' with ⟨rfl, rfl⟩ | ⟨rfl, hℓ⟩ <;>
      rcases hf.sign hy' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · cases h1
    · exact hio h2
    · exact hio (h2 ▸ hℓ)
    · cases h1
  · obtain ⟨h1, rfl, -⟩ := LocalisedStellar.siteRay_inj he'
    have hc : c = true := by cases c <;> first | rfl | cases h1
    subst hc
    exact .inl ⟨hn, ⟨t, hx'⟩, rfl, rfl⟩
  · obtain ⟨h1, rfl, -⟩ := LocalisedStellar.siteRay_inj he'
    have hc : c = false := by cases c <;> first | rfl | cases h1
    subst hc
    exact .inr (.inr (.inl ⟨hn, m', hm', ⟨t, hx'⟩, rfl, rfl⟩))
  · obtain ⟨rfl, rfl, -⟩ := LocalisedStellar.siteRay_inj he
    exact .inr (.inl ⟨rfl, rfl, hn', u, hy'⟩)
  · obtain ⟨h1, -, -⟩ := LocalisedStellar.siteRay_inj he
    obtain ⟨h2, -, -⟩ := LocalisedStellar.siteRay_inj he'
    subst h1
    cases h2
  · obtain ⟨-, h1, -⟩ := LocalisedStellar.siteRay_inj he
    obtain ⟨-, h2, -⟩ := LocalisedStellar.siteRay_inj he'
    exact absurd (h1 ▸ h2 ▸ List.getElem_mem hm') hio
  · obtain ⟨rfl, rfl, -⟩ := LocalisedStellar.siteRay_inj he
    exact .inr (.inr (.inr ⟨m, hm, rfl, rfl, hn', u, hy'⟩))
  · obtain ⟨-, h1, -⟩ := LocalisedStellar.siteRay_inj he
    obtain ⟨-, h2, -⟩ := LocalisedStellar.siteRay_inj he'
    exact absurd (h2 ▸ h1 ▸ List.getElem_mem hm) hio
  · obtain ⟨h1, -, -⟩ := LocalisedStellar.siteRay_inj he
    obtain ⟨h2, -, -⟩ := LocalisedStellar.siteRay_inj he'
    subst h1
    cases h2

/-- **The input ray of a star of `Φ` and the point's ray are partners** (support; ledger
S0.duality). -/
theorem partnerC_jointPair_input (hct : L.IsCaseTyped i) (hv0 : PlainTerm (v 0)) {k p : Nat}
    {π : Term signature} (h : Φ.rayRef k p = some (LocalisedStellar.siteRay true i π))
    (hπ : PlainTerm π) : PartnerC L (pairUnion Φ (jointProbe i os v)) (2 * k) p 1 0 :=
  ⟨_, _, (rayRef_pairUnion_even Φ _ k p).trans h, rayRef_jointPair_point, true, i, π, v 0, rfl, rfl,
    hπ, hv0, .inl hct⟩

/-- **A ray of a star of `Φ` at the `m`-th output and the `m`-th consumer's ray are partners**
(support; ledger S0.duality). -/
theorem partnerC_jointPair_output {m : Nat} (hm : m < os.length) (hct : L.IsCaseTyped (os[m]'hm))
    (hvm : PlainTerm (v (m + 1))) {k p : Nat} {t : Term signature}
    (h : Φ.rayRef k p = some (LocalisedStellar.siteRay false (os[m]'hm) t)) (ht : PlainTerm t) :
    PartnerC L (pairUnion Φ (jointProbe i os v)) (2 * k) p (4 * m + 3) 0 :=
  ⟨_, _, (rayRef_pairUnion_even Φ _ k p).trans h, rayRef_jointPair_consumer hm, false, _, t, _, rfl,
    rfl, ht, hvm, .inl hct⟩

/-- **The rays of the probe** (support; ledger S0.pres): the point's at `0`, the consumers' at the
odd stars. -/
theorem rayRef_jointProbe {m p : Nat} {r : Term signature}
    (h : (jointProbe i os v).rayRef m p = some r) :
    (m = 0 ∧ p = 0 ∧ r = LocalisedStellar.siteRay false i (v 0)) ∨
      (m % 2 = 1 ∧ p = 0 ∧ ∃ hm : m / 2 < os.length,
        r = LocalisedStellar.siteRay true (os[m / 2]'hm) (v (m / 2 + 1))) := by
  rcases LocalisedStellar.rayRef_oneRay_union h with h0 | ⟨hm, h1⟩
  · exact .inl h0
  · obtain ⟨rfl, hlt, rfl⟩ := rayRef_outputConsumers h1
    exact .inr ⟨hm, rfl, hlt, rfl⟩

/-- **The probe's `+` rays are its consumers'** (support; ledger S0.H3c). -/
theorem holdsPlusAt_jointProbe {m : Nat} {d : StableSite} :
    HoldsPlusAt (jointProbe i os v) m d ↔
      m % 2 = 1 ∧ ∃ hm : m / 2 < os.length, d = os[m / 2]'hm := by
  constructor
  · rintro ⟨p, u, h⟩
    rcases rayRef_jointProbe h with ⟨-, -, he⟩ | ⟨hm, -, hlt, he⟩
    · cases (LocalisedStellar.siteRay_inj he).1
    · exact ⟨hm, hlt, (LocalisedStellar.siteRay_inj he).2.1⟩
  · rintro ⟨hm, hlt, rfl⟩
    have e : 2 * (m / 2) + 1 = m := by omega
    have h := LocalisedStellar.rayRef_oneRay_union_odd (c := false) (ℓ := i) (s := v 0)
      (Φ := outputConsumers os fun n => v (n + 1)) (m / 2) 0
    rw [e] at h
    exact ⟨0, _, h.trans (rayRef_outputConsumers_of_lt hlt)⟩

/-- **The probe has no split** (support; ledger S0.H3c): its consumers are at distinct sites. -/
theorem not_isAlternative_jointProbe (hnd : os.Nodup) {m : Nat} {d : StableSite} :
    ¬ IsAlternative L (jointProbe i os v) m d := by
  rintro ⟨-, hm, m', hne, hm'⟩
  obtain ⟨h1, hlt, rfl⟩ := holdsPlusAt_jointProbe.mp hm
  obtain ⟨h1', hlt', he⟩ := holdsPlusAt_jointProbe.mp hm'
  have := (List.Nodup.getElem_inj hnd).mp he
  omega

/-- **The probe's splits are well-shaped** (support; ledger S0.H3c): it has none. -/
theorem splitsWellShaped_jointProbe (hnd : os.Nodup) :
    SplitsWellShaped L (jointProbe i os v) where
  oneGuard _ _ h := absurd h (not_isAlternative_jointProbe hnd)
  disjoint _ _ _ h := absurd h (not_isAlternative_jointProbe hnd)
  oneSplit _ _ _ h := absurd h (not_isAlternative_jointProbe hnd)
  even _ _ _ _ _ h := absurd h (not_isAlternative_jointProbe hnd)

/-- **A star of the probe is no alternative** (support; ledger S0.H3c). -/
theorem not_altIn_jointPair_odd (hnd : os.Nodup) {n : Nat} (hn : n % 2 = 1) (d : StableSite) :
    ¬ AltIn L Φ (jointProbe i os v) n d := by
  rintro (⟨h0, -⟩ | ⟨-, h⟩)
  · omega
  · exact not_isAlternative_jointProbe hnd h

/-- **One split per star of the pair** (support; ledger S0.H3c). -/
theorem oneSplit_jointPair (hnd : os.Nodup) (hfs : SplitsWellShaped L Φ) :
    OneSplit L Φ (jointProbe i os v) := by
  rintro k d d' (⟨-, hd⟩ | ⟨-, hd⟩) (⟨-, hd'⟩ | ⟨-, hd'⟩)
  · exact hfs.oneSplit _ _ _ hd hd'
  · exact absurd hd' (not_isAlternative_jointProbe hnd)
  · exact absurd hd (not_isAlternative_jointProbe hnd)
  · exact absurd hd (not_isAlternative_jointProbe hnd)

/-- **H3_c holds on the pair** (support; ledger S0.H3c): `Φ`'s splits and the probe's (none) are
well-shaped; the partners of the rays of one key are one probe ray, or rays of `Φ` at one signed
site, which share their labels; and no ray has two partners in one star. -/
theorem h3c_jointPair (hsites : (i :: os).Nodup) (hcti : L.IsCaseTyped i)
    (hf : JointShape i os Φ) (hfs : SplitsWellShaped L Φ) : H3c L Φ (jointProbe i os v) := by
  have hio : i ∉ os := (List.nodup_cons.mp hsites).1
  have hnd : os.Nodup := (List.nodup_cons.mp hsites).2
  have hs := oneSplit_jointPair (L := L) (i := i) (Φ := Φ) (v := v) hnd hfs
  refine ⟨hfs, splitsWellShaped_jointProbe hnd, ?_, ?_⟩
  · intro k p k' p' j q j' q' K K₁ K₂ hK hK' hP hP' hK₁ hK₂
    suffices hl : SameVertexLabel L Φ (jointProbe i os v) j j' ∧
        SameEndLabel L Φ (jointProbe i os v) j q j' q' from
      skelOf_unique hs (skelOf_of_sameLabels hK₁ hl.1 hl.2) hK₂
    obtain ⟨x, y, hx, hy, b, ℓ, t, u, rfl, rfl, -, -, -⟩ := hP
    obtain ⟨x', y', hx', hy', b', ℓ', t', u', rfl, rfl, -, -, -⟩ := hP'
    obtain ⟨rfl, rfl⟩ := sign_site_eq_of_skelOf hK hK' hx hx'
    rcases rayRef_jointPair hy with ⟨hj, hy₁⟩ | ⟨rfl, rfl, he⟩ | ⟨m, rfl, rfl, hm, he⟩ <;>
      rcases rayRef_jointPair hy' with ⟨hj', hy₁'⟩ | ⟨rfl, rfl, he'⟩ | ⟨m', rfl, rfl, hm', he'⟩
    · have hjo : Occurs Φ (j / 2) := RawConstellation.isSome_of_rayRef hy₁
      have hjo' : Occurs Φ (j' / 2) := RawConstellation.isSome_of_rayRef hy₁'
      rw [show j = 2 * (j / 2) by omega, show j' = 2 * (j' / 2) by omega]
      exact ⟨sameVertexLabel_joint hcti hf hjo hjo',
        (sameEndLabel_joint_iff hcti hf hjo hjo' hy₁ hy₁').mpr ⟨rfl, rfl⟩⟩
    · exfalso
      obtain ⟨hb, hℓ, -⟩ := LocalisedStellar.siteRay_inj he'
      rw [hb, hℓ] at hy₁
      rcases hf.sign hy₁ with ⟨h1, -⟩ | ⟨-, h2⟩
      · cases h1
      · exact hio h2
    · exfalso
      obtain ⟨hb, hℓ, -⟩ := LocalisedStellar.siteRay_inj he'
      rw [hb, hℓ] at hy₁
      rcases hf.sign hy₁ with ⟨-, h2⟩ | ⟨h1, -⟩
      · exact hio (h2 ▸ List.getElem_mem hm')
      · cases h1
    · exfalso
      obtain ⟨hb, hℓ, -⟩ := LocalisedStellar.siteRay_inj he
      rw [hb, hℓ] at hy₁'
      rcases hf.sign hy₁' with ⟨h1, -⟩ | ⟨-, h2⟩
      · cases h1
      · exact hio h2
    · exact ⟨fun _ => Iff.rfl, fun _ => Iff.rfl⟩
    · exfalso
      obtain ⟨hb, -, -⟩ := LocalisedStellar.siteRay_inj he
      obtain ⟨hb', -, -⟩ := LocalisedStellar.siteRay_inj he'
      rw [hb] at hb'
      cases hb'
    · exfalso
      obtain ⟨hb, hℓ, -⟩ := LocalisedStellar.siteRay_inj he
      rw [hb, hℓ] at hy₁'
      rcases hf.sign hy₁' with ⟨-, h2⟩ | ⟨h1, -⟩
      · exact hio (h2 ▸ List.getElem_mem hm)
      · cases h1
    · exfalso
      obtain ⟨hb, -, -⟩ := LocalisedStellar.siteRay_inj he
      obtain ⟨hb', -, -⟩ := LocalisedStellar.siteRay_inj he'
      rw [hb] at hb'
      cases hb'
    · obtain ⟨-, hℓ, -⟩ := LocalisedStellar.siteRay_inj he
      obtain ⟨-, hℓ', -⟩ := LocalisedStellar.siteRay_inj he'
      have hmm : m = m' := (List.Nodup.getElem_inj hnd).mp (hℓ.symm.trans hℓ')
      subst hmm
      exact ⟨fun _ => Iff.rfl, fun _ => Iff.rfl⟩
  · intro k p j q q' h h'
    obtain ⟨x, y, hx, hy, b, ℓ, t, u, rfl, rfl, -, -, -⟩ := h
    obtain ⟨x', y', hx', hy', hxy'⟩ := h'
    rw [hx] at hx'
    obtain rfl := Option.some.inj hx'
    obtain ⟨u', rfl, -, -, -⟩ := hxy'.of_siteRay rfl
    rcases rayRef_jointPair hy with ⟨hj, hy₁⟩ | ⟨hj, hq, -⟩ | ⟨m, hj, hq, -⟩ <;>
      rcases rayRef_jointPair hy' with ⟨hj', hy₁'⟩ | ⟨hj', hq', -⟩ | ⟨m', hj', hq', -⟩
    · exact hf.uniq hy₁ hy₁'
    all_goals omega

end Probes

section ProbeTree

variable {L : Location S} {i : StableSite} {os : List StableSite} {Φ : RawConstellation signature}
  {v : Nat → Term signature}

/-- **The key of a ray of the probe is the ray itself** (support; ledger S0.H3c). -/
theorem skelOf_jointPair_odd (hnd : os.Nodup) {n p : Nat} (hn : n % 2 = 1) {K : SkelKey}
    (h : SkelOf L Φ (jointProbe i os v) n p K) : K = .ray n p := by
  rcases h with ⟨d, hd, -⟩ | ⟨-, rfl⟩
  · exact absurd hd (not_altIn_jointPair_odd hnd hn d)
  · rfl

/-- **The skeleton of the pair is a tree** (support; ledger S0.H3c): every link joins a key of
`Φ`'s one skeleton vertex to a probe star's one ray, and every probe star is linked to it. -/
theorem skeletonTree_jointPair (hsites : (i :: os).Nodup) (hcti : L.IsCaseTyped i)
    (hcto : ∀ o ∈ os, L.IsCaseTyped o) (hf : JointShape i os Φ) (hfs : SplitsWellShaped L Φ)
    (hfT : Typed S L Φ) (hvp : ∀ n, n < os.length + 1 → PlainTerm (v n)) {k₀ : Nat}
    (hk₀ : Occurs Φ k₀) : SkeletonTree L Φ (jointProbe i os v) := by
  have hnd : os.Nodup := (List.nodup_cons.mp hsites).2
  have hs := oneSplit_jointPair (L := L) (i := i) (Φ := Φ) (v := v) hnd hfs
  have hH := h3c_jointPair (L := L) (v := v) hsites hcti hf hfs
  obtain ⟨p₀, π₀, hp₀⟩ := hf.input k₀ hk₀
  obtain ⟨K₀, hK₀⟩ := exists_skelOf_of_siteRay (L := L)
    ((rayRef_pairUnion_even Φ (jointProbe i os v) k₀ p₀).trans hp₀)
  have hV₀ := hK₀.vertexLabelOf
  -- the label of a star of `Φ` is `V₀`, a probe star's is itself
  have labelΦ : ∀ n, n % 2 = 0 → Occurs Φ (n / 2) → ∀ V,
      VertexLabelOf L Φ (jointProbe i os v) n V → V = K₀.vertex := by
    intro n hn hocc V hV
    rw [show n = 2 * (n / 2) by omega] at hV
    exact vertexLabelOf_unique hs ((sameVertexLabel_joint hcti hf hocc hk₀ V).mp hV) hV₀
  have labelOdd : ∀ n, n % 2 = 1 → ∀ V, VertexLabelOf L Φ (jointProbe i os v) n V → V = .star n :=
    fun n hn V hV => (vertexLabelOf_iff_of_noAlt (not_altIn_jointPair_odd hnd hn) V).mp hV
  have hne₀ : ∀ n, n % 2 = 1 → (VertexLabel.star n) ≠ K₀.vertex := by
    intro n hn he
    rw [← he] at hV₀
    rcases hV₀ with ⟨d, -, hd⟩ | ⟨-, hd⟩
    · cases hd
    · injection hd with hd
      omega
  -- the vertex of a key, by the parity of its star
  have vertexOf : ∀ {n p K}, SkelOf L Φ (jointProbe i os v) n p K →
      Occurs (pairUnion Φ (jointProbe i os v)) n →
        (n % 2 = 0 ∧ K.vertex = K₀.vertex) ∨ (n % 2 = 1 ∧ K = .ray n p) := by
    intro n p K hK hocc
    rcases Nat.mod_two_eq_zero_or_one n with hn | hn
    · rcases occurs_pairUnion_cases hocc with ⟨-, h0⟩ | ⟨h1, -⟩
      · exact .inl ⟨hn, labelΦ n hn h0 _ hK.vertexLabelOf⟩
      · omega
    · exact .inr ⟨hn, skelOf_jointPair_odd hnd hn hK⟩
  have occ_of_partner : ∀ {n p j q}, PartnerC L (pairUnion Φ (jointProbe i os v)) n p j q →
      Occurs (pairUnion Φ (jointProbe i os v)) n ∧ Occurs (pairUnion Φ (jointProbe i os v)) j :=
    fun ⟨_, _, hx, hy, _⟩ =>
      ⟨RawConstellation.isSome_of_rayRef hx, RawConstellation.isSome_of_rayRef hy⟩
  have parity : ∀ {n p j q}, PartnerC L (pairUnion Φ (jointProbe i os v)) n p j q →
      (n % 2 = 0 ∧ j % 2 = 1) ∨ (n % 2 = 1 ∧ j % 2 = 0) := by
    intro n p j q h
    rcases partnerC_jointPair hsites hf h with ⟨hn, -, rfl, -⟩ | ⟨rfl, -, hj, -⟩ |
        ⟨hn, m, -, -, rfl, -⟩ | ⟨m, -, rfl, -, hj, -⟩
    · exact .inl ⟨hn, rfl⟩
    · exact .inr ⟨rfl, hj⟩
    · exact .inl ⟨hn, by omega⟩
    · exact .inr ⟨by omega, hj⟩
  have hcenter : ∀ K K', SkelLink L Φ (jointProbe i os v) K K' →
      (K.vertex = K₀.vertex ∧ K'.vertex ≠ K₀.vertex) ∨
        (K.vertex ≠ K₀.vertex ∧ K'.vertex = K₀.vertex) := by
    rintro K K' ⟨n, p, j, q, hK, hK', hP⟩
    obtain ⟨hon, hoj⟩ := occ_of_partner hP
    rcases parity hP with ⟨hn, hj⟩ | ⟨hn, hj⟩
    · rcases vertexOf hK hon with ⟨-, hv⟩ | ⟨h, -⟩
      · rcases vertexOf hK' hoj with ⟨h', -⟩ | ⟨-, rfl⟩
        · omega
        · exact .inl ⟨hv, hne₀ j hj⟩
      · omega
    · rcases vertexOf hK' hoj with ⟨-, hv'⟩ | ⟨h', -⟩
      · rcases vertexOf hK hon with ⟨h, -⟩ | ⟨-, rfl⟩
        · omega
        · exact .inr ⟨hne₀ n hn, hv'⟩
      · omega
  have hleaf : ∀ K K' K'' K''', SkelLink L Φ (jointProbe i os v) K K' →
      SkelLink L Φ (jointProbe i os v) K'' K''' → K.vertex ≠ K₀.vertex →
        K''.vertex = K.vertex → K'' = K ∧ K''' = K' := by
    rintro K K' K'' K''' ⟨n, p, j, q, hK, hK', hP⟩ hl₂ hKv hK''v
    obtain ⟨n'', p'', j'', q'', hK'', -, hP''⟩ := id hl₂
    obtain ⟨hon, -⟩ := occ_of_partner hP
    obtain ⟨hon'', -⟩ := occ_of_partner hP''
    have hp0 : ∀ {n p j q}, n % 2 = 1 → PartnerC L (pairUnion Φ (jointProbe i os v)) n p j q →
        p = 0 := fun hn ⟨_, _, hx, _, _⟩ => by
      rcases rayRef_jointPair hx with ⟨h, -⟩ | ⟨-, rfl, -⟩ | ⟨-, -, rfl, -⟩
      · omega
      · rfl
      · rfl
    rcases vertexOf hK hon with ⟨-, hv⟩ | ⟨hn, rfl⟩
    · exact absurd hv hKv
    · rcases vertexOf hK'' hon'' with ⟨-, hv''⟩ | ⟨hn'', rfl⟩
      · exact absurd (hv''.symm.trans hK''v) (hne₀ n hn).symm
      · injection hK''v with hnn
        subst hnn
        have e₁ := hp0 hn hP
        have e₂ := hp0 hn'' hP''
        subst e₁ e₂
        exact ⟨rfl, hH.skelLink_unique hl₂ ⟨n'', 0, j, q, hK, hK', hP⟩⟩
  refine ⟨skeletonForest_of_star K₀.vertex hcenter fun K₁ K₁' K₂ K₂' h₁ h₂ e n => by
    obtain ⟨a, b⟩ := hleaf K₁ K₁' K₂ K₂' h₁ h₂ n e.symm
    exact ⟨a.symm, b.symm⟩, ?_⟩
  -- every skeleton vertex is joined to `V₀`
  have toV₀ : ∀ V, SkelVertex L Φ (jointProbe i os v) V →
      SkelJoined L Φ (jointProbe i os v) V K₀.vertex := by
    rintro V ⟨n, hn, hV⟩
    rcases occurs_jointPair hn with ⟨hev, hocc⟩ | rfl | ⟨m, rfl, hm⟩
    · rw [labelΦ n hev hocc V hV]
      exact .refl _
    · have hP := (partnerC_jointPair_input (os := os) (v := v) hcti (hvp 0 (by omega)) hp₀
        (plainTerm_of_typed_rayRef hfT hp₀)).symm
      rw [labelOdd 1 rfl V hV]
      refine .step ⟨.ray 1 0, K₀, ⟨_, _, _, _, .inr ⟨fun ⟨d, hd⟩ =>
        not_altIn_jointPair_odd hnd rfl d hd, rfl⟩, hK₀, hP⟩, rfl, rfl⟩ (.refl _)
    · obtain ⟨p₁, t₁, hp₁⟩ := hf.output k₀ hk₀ _ (List.getElem_mem hm)
      have hP := (partnerC_jointPair_output (i := i) (v := v) hm (hcto _ (List.getElem_mem hm))
        (hvp (m + 1) (by omega)) hp₁ (plainTerm_of_typed_rayRef hfT hp₁)).symm
      obtain ⟨K₁, hK₁⟩ := exists_skelOf_of_siteRay (L := L)
        ((rayRef_pairUnion_even Φ (jointProbe i os v) k₀ p₁).trans hp₁)
      have hK₁v : K₁.vertex = K₀.vertex :=
        labelΦ (2 * k₀) (by omega) (by rwa [show 2 * k₀ / 2 = k₀ by omega]) _ hK₁.vertexLabelOf
      rw [labelOdd (4 * m + 3) (by omega) V hV]
      refine .step ⟨.ray (4 * m + 3) 0, K₁, ⟨_, _, _, _, .inr ⟨fun ⟨d, hd⟩ =>
        not_altIn_jointPair_odd hnd (by omega) d hd, rfl⟩, hK₁, hP⟩, rfl, hK₁v⟩ (.refl _)
  exact fun V W hV hW => (toV₀ V hV).trans (toV₀ W hW).symm

/-- **Every site of a site ray of the pair is case-typed** (support; ledger S0.universe): the input
or an output. -/
theorem isCaseTyped_of_rayRef_jointPair (hcti : L.IsCaseTyped i)
    (hcto : ∀ o ∈ os, L.IsCaseTyped o) (hf : JointShape i os Φ) {n p : Nat} {b : Bool}
    {ℓ : StableSite} {t : Term signature}
    (h : (pairUnion Φ (jointProbe i os v)).rayRef n p = some (LocalisedStellar.siteRay b ℓ t)) :
    L.IsCaseTyped ℓ := by
  rcases rayRef_jointPair h with ⟨-, h'⟩ | ⟨-, -, he⟩ | ⟨m, -, -, hm, he⟩
  · rcases hf.sign h' with ⟨-, rfl⟩ | ⟨-, hℓ⟩
    · exact hcti
    · exact hcto ℓ hℓ
  · rw [(LocalisedStellar.siteRay_inj he).2.1]
    exact hcti
  · rw [(LocalisedStellar.siteRay_inj he).2.1]
    exact hcto _ (List.getElem_mem hm)

/-- **`BundleRaysApart` holds on the pair** (support; ledger S0.H3c): every site is case-typed. -/
theorem bundleRaysApart_jointPair (hcti : L.IsCaseTyped i) (hcto : ∀ o ∈ os, L.IsCaseTyped o)
    (hf : JointShape i os Φ) : BundleRaysApart L Φ (jointProbe i os v) :=
  fun _ _ _ _ _ _ _ _ _ hr _ _ _ => .inr (isCaseTyped_of_rayRef_jointPair hcti hcto hf hr)

/-- **`BundleRaysReached` holds on the pair** (support; ledger S0.H3c), likewise. -/
theorem bundleRaysReached_jointPair (hcti : L.IsCaseTyped i) (hcto : ∀ o ∈ os, L.IsCaseTyped o)
    (hf : JointShape i os Φ) : BundleRaysReached L Φ (jointProbe i os v) :=
  fun _ _ _ _ _ _ _ _ _ _ hr _ => .inl (isCaseTyped_of_rayRef_jointPair hcti hcto hf hr)

/-- **The probe of a tuple of values is typed** (support; ledger S0.universe): the point's payload
is a value of the input's sort, each consumer's one of the outputs'. -/
theorem typed_jointProbe {τi τo : CaseSort S.Base} (hi : L.sites i ∧ L.sortAt i = some τi)
    (ho : ∀ o ∈ os, L.sites o ∧ L.sortAt o = some τo) (hv0 : IsValue S τi (v 0))
    (hvo : ∀ n, n < os.length → IsValue S τo (v (n + 1))) : Typed S L (jointProbe i os v) := by
  refine typed_pairUnion (Typed.mono (fun ℓ hℓ => ?_) (typed_point (isValue_iff_inT_none.mp hv0)))
    fun k s hs => ?_
  · have hℓ' : ℓ = i := hℓ
    subst hℓ'
    exact ⟨hi.1, hi.2.trans (single_sortAt_self ℓ τi).symm⟩
  · rw [outputConsumers_apply] at hs
    split at hs
    · rename_i hk
      cases hs
      exact ⟨fun _ => none, fun _ => .inl ⟨true, _, _, rfl, (ho _ (List.getElem_mem hk)).1,
        .inl ⟨τo, (ho _ (List.getElem_mem hk)).2, isValue_iff_inT_none.mp (hvo k hk)⟩⟩⟩
    · cases hs

/-- **The probe has finite support** (support; ledger S0.universe). -/
theorem supportBelow_jointProbe : (jointProbe i os v).SupportBelow (2 * os.length + 2) := by
  intro m hm
  rcases occurs_pairUnion_cases (M := point i (v 0)) (T := outputConsumers os fun n => v (n + 1))
    hm with ⟨h2, h0⟩ | ⟨h2, h1⟩
  · have := RawConstellation.ofList_isSome_iff.mp h0
    simp only [List.length_singleton] at this
    omega
  · have := occurs_outputConsumers.mp h1
    omega

/-- **The probe has no internal link** (support; ledger S0.interface): its rays are a `−` ray at
the input and `+` rays at the outputs, all at distinct sites. -/
theorem noInternalLinks_jointProbe (hsites : (i :: os).Nodup) :
    NoInternalLinks L (jointProbe i os v) := by
  have hio : i ∉ os := (List.nodup_cons.mp hsites).1
  intro k p j q r r' hr hr' hd
  rcases rayRef_jointProbe hr with ⟨-, -, rfl⟩ | ⟨-, -, hm, rfl⟩ <;>
    rcases rayRef_jointProbe hr' with ⟨-, -, rfl⟩ | ⟨-, -, hm', rfl⟩ <;>
    obtain ⟨w, hw, -⟩ := hd.of_siteRay rfl <;>
    obtain ⟨hb, hℓ, -⟩ := LocalisedStellar.siteRay_inj hw
  · exact absurd hb (by decide)
  · exact hio (hℓ ▸ List.getElem_mem hm')
  · exact hio (hℓ.symm ▸ List.getElem_mem hm)
  · exact absurd hb (by decide)

/-- **The probe of a tuple of values is an interface test** (support; ledger S0.interface). -/
theorem testUniverse_jointProbe (hsites : (i :: os).Nodup) {τi τo : CaseSort S.Base}
    (hi : L.sites i ∧ L.sortAt i = some τi) (ho : ∀ o ∈ os, L.sites o ∧ L.sortAt o = some τo)
    (hv0 : IsValue S τi (v 0)) (hvo : ∀ n, n < os.length → IsValue S τo (v (n + 1))) :
    TestUniverse L (jointProbe i os v) :=
  ⟨⟨typed_jointProbe hi ho hv0 hvo, _, supportBelow_jointProbe⟩, noInternalLinks_jointProbe hsites⟩

end ProbeTree

/-! ## The diagram of a star with leaves -/

namespace LinkDiagram

variable {X : RawConstellation signature} {R : LinkRelation}

/-- **The star graph with `m` leaves** (support; ledger S0.psh): the centre `0`, the leaves
`1, …, m`, and the edge `e` from the centre to the leaf `e + 1`. -/
def starGraph (m : Nat) : FiniteMultigraph :=
  ⟨m + 1, m, fun _ => ⟨0, Nat.succ_pos m⟩, fun e => ⟨e.val + 1, Nat.succ_lt_succ e.isLt⟩⟩

/-- **It is connected** (support; ledger S0.psh). -/
theorem starGraph_connected (m : Nat) : (starGraph m).Connected := by
  have to0 : ∀ w : Fin (m + 1), FiniteMultigraph.Walk (starGraph m) w ⟨0, Nat.succ_pos m⟩ := by
    intro w
    obtain ⟨w, hw⟩ := w
    cases w with
    | zero => exact .refl _
    | succ w => exact .step (⟨w, by omega⟩ : Fin m) (.inr ⟨rfl, rfl⟩) (.refl _)
  exact ⟨Nat.succ_pos m, fun u v => (to0 u).trans (to0 v).symm⟩

/-- **The diagram of a star with leaves** (support; ledger S0.psh): the star `k₀` at the centre,
its rays `r e` linked to the rays of the stars at the leaves, `s e`. -/
def ofStar {k₀ m : Nat} (hk₀ : Occurs X k₀) (r : Fin m → IndexedRay X k₀)
    (s : Fin m → Σ n, IndexedRay X n) (h : ∀ e, R (r e).value (s e).2.value)
    (hinj : ∀ e e', (r e).index.val = (r e').index.val → e = e') : LinkDiagram X R where
  graph := starGraph m
  map :=
    { vertex := fun w => if hw : w.val = 0 then k₀ else
        (s ⟨w.val - 1, by have : w.val < m + 1 := w.isLt; omega⟩).1
      vertexDefined := fun w => by
        by_cases hw : w.val = 0
        · rw [dite_eq_left hw]
          exact hk₀
        · rw [dite_eq_right hw]
          exact occurs_of_indexedRay (s _).2
      edge := fun e => ⟨k₀, (s e).1, r e, (s e).2, h e⟩
      preservesSource := fun e => by
        rw [dite_eq_left (show ((starGraph m).source e).val = 0 from rfl)]
      preservesTarget := fun e => by
        rw [dite_eq_right (show ¬ ((starGraph m).target e).val = 0 from Nat.succ_ne_zero _)]
        exact congrArg (fun e' : Fin m => (s e').1)
          (Fin.ext (show e.val = e.val + 1 - 1 by omega)) }
  connected := starGraph_connected m
  rayInjective := fun e f b c h => by
    cases b <;> cases c
    · exact ⟨hinj e f (congrArg RayPort.position h), rfl⟩
    · exact absurd (congrArg (fun r => r.vertex.val) h) (by show ¬ (0 = f.val + 1); omega)
    · exact absurd (congrArg (fun r => r.vertex.val) h) (by show ¬ (e.val + 1 = 0); omega)
    · have hv : e.val + 1 = f.val + 1 := congrArg (fun r => r.vertex.val) h
      exact ⟨Fin.ext (by omega), rfl⟩

/-- **The diagram of a star is correct when the centre's substitution meets the leaves' rays**
(support; ledger S0.psh): every edge holds, the leaves taking the identity. -/
theorem ofStar_correct {k₀ m : Nat} (hk₀ : Occurs X k₀) (r : Fin m → IndexedRay X k₀)
    (s : Fin m → Σ n, IndexedRay X n) (h : ∀ e, R (r e).value (s e).2.value)
    (hinj : ∀ e e', (r e).index.val = (r e').index.val → e = e') {σ : Nat → Term signature}
    (hσ : ∀ e, Term.subst σ (Term.underlying (r e).value) =
      Term.subst Term.var (Term.underlying (s e).2.value)) :
    (ofStar hk₀ r s h hinj).Correct := by
  refine (ofStar hk₀ r s h hinj).correct_of_solves
    (ξ := fun w => if w.val = 0 then σ else Term.var) fun e => ?_
  show Term.subst (if (0 : Nat) = 0 then σ else Term.var) _ =
    Term.subst (if e.val + 1 = 0 then σ else Term.var) _
  rw [ite_eq_left rfl, ite_eq_right (Nat.succ_ne_zero _)]
  exact hσ e

/-- **The diagram of a star is saturated when every linkable port is an edge's end** (support;
ledger S0.psh): a linkable ray of the centre is some `r e`, and a linkable ray of a leaf is its
`s e`. -/
theorem ofStar_saturated {k₀ m : Nat} (hk₀ : Occurs X k₀) (r : Fin m → IndexedRay X k₀)
    (s : Fin m → Σ n, IndexedRay X n) (h : ∀ e, R (r e).value (s e).2.value)
    (hinj : ∀ e e', (r e).index.val = (r e').index.val → e = e')
    (hc : ∀ p, (ofStar hk₀ r s h hinj).Linkable ⟨⟨0, Nat.succ_pos m⟩, p⟩ →
      ∃ e, (r e).index.val = p)
    (hl : ∀ (e : Fin m) p,
      (ofStar hk₀ r s h hinj).Linkable ⟨⟨e.val + 1, Nat.succ_lt_succ e.isLt⟩, p⟩ →
        p = (s e).2.index.val) :
    (ofStar hk₀ r s h hinj).Saturated := by
  rintro ⟨⟨w, hw⟩, pos⟩ hlk
  cases w with
  | zero =>
      obtain ⟨e, he⟩ := hc pos hlk
      exact ⟨e, false, rayPort_ext rfl he⟩
  | succ w =>
      have hwm : w < m := by
        have : w + 1 < m + 1 := hw
        omega
      have he := hl ⟨w, hwm⟩ pos hlk
      exact ⟨⟨w, hwm⟩, true, rayPort_ext rfl he.symm⟩

end LinkDiagram

/-! ## The verdicts of a constellation of the shape against a joint probe -/

section ProbeVerdicts

variable {L : Location S} {i : StableSite} {os : List StableSite} {Φ : RawConstellation signature}
  {v : Nat → Term signature}

/-- **A correct saturated diagram, from a star whose input and outputs a substitution sends to the
probe's values** (support; ledger S0.psh): the star at the centre, linked to the point and to each
consumer, which uses every ray with a partner. -/
theorem exists_correctSaturated_jointPair (hsites : (i :: os).Nodup) (hcti : L.IsCaseTyped i)
    (hcto : ∀ o ∈ os, L.IsCaseTyped o) (hf : JointShape i os Φ) (hfT : Typed S L Φ)
    (hvp : ∀ n, n < os.length + 1 → PlainTerm (v n))
    {k : Nat} (hk : Occurs Φ k)
    {σ : Nat → Term signature}
    (hin : ∀ p π, Φ.rayRef k p = some (LocalisedStellar.siteRay true i π) →
      Term.subst σ π = v 0)
    (hout : ∀ (n : Nat) (hn : n < os.length) p t,
      Φ.rayRef k p = some (LocalisedStellar.siteRay false (os[n]'hn) t) →
        Term.subst σ t = v (n + 1)) :
    ∃ δ : PairDiagram L Φ (jointProbe i os v), δ.CorrectSaturated := by
  have hio : i ∉ os := (List.nodup_cons.mp hsites).1
  let site : Fin (os.length + 1) → StableSite := fun e =>
    (i :: os)[e.val]'(by rw [List.length_cons]; exact e.isLt)
  let leaf : Nat → Nat := fun e => if e = 0 then 1 else 4 * (e - 1) + 3
  have hfam : ∀ e : Fin (os.length + 1),
      ∃ a : (IndexedRay (pairUnion Φ (jointProbe i os v)) (2 * k) × Term signature) ×
          (Σ n, IndexedRay (pairUnion Φ (jointProbe i os v)) n),
        a.1.1.value = LocalisedStellar.siteRay (decide (e.val = 0)) (site e) a.1.2 ∧
        Term.subst σ a.1.2 = v e.val ∧ a.2.1 = leaf e.val ∧ a.2.2.index.val = 0 ∧
        a.2.2.value = LocalisedStellar.siteRay (!decide (e.val = 0)) (site e) (v e.val) := by
    intro e
    obtain ⟨e, he⟩ := e
    cases e with
    | zero =>
        obtain ⟨p, π, hp⟩ := hf.input k hk
        obtain ⟨r, -, hrv⟩ := RawConstellation.exists_ray_of_rayRef
          ((rayRef_pairUnion_even Φ (jointProbe i os v) k p).trans hp)
        obtain ⟨r', hr'i, hr'v⟩ := RawConstellation.exists_ray_of_rayRef
          (rayRef_jointPair_point (Φ := Φ) (i := i) (os := os) (v := v))
        exact ⟨⟨⟨r, π⟩, ⟨1, r'⟩⟩, hrv, hin p π hp, rfl, hr'i, hr'v⟩
    | succ n =>
        have hn : n < os.length := by omega
        obtain ⟨p, t, hp⟩ := hf.output k hk _ (List.getElem_mem hn)
        obtain ⟨r, -, hrv⟩ := RawConstellation.exists_ray_of_rayRef
          ((rayRef_pairUnion_even Φ (jointProbe i os v) k p).trans hp)
        obtain ⟨r', hr'i, hr'v⟩ := RawConstellation.exists_ray_of_rayRef
          (rayRef_jointPair_consumer (Φ := Φ) (i := i) (v := v) hn)
        exact ⟨⟨⟨r, t⟩, ⟨4 * n + 3, r'⟩⟩, hrv, hout n hn p t hp, rfl, hr'i, hr'v⟩
  obtain ⟨F, hF⟩ := exists_fin_family hfam
  have hsite : ∀ e : Fin (os.length + 1), L.IsCaseTyped (site e) := by
    intro e
    obtain ⟨e, he⟩ := e
    cases e with
    | zero => exact hcti
    | succ n => exact hcto _ (List.getElem_mem (by omega))
  have hpay : ∀ e, PlainTerm (F e).1.2 := by
    intro e
    have h := (F e).1.1.rayRef_eq
    rw [(hF e).1, rayRef_pairUnion_even] at h
    exact plainTerm_of_typed_rayRef hfT h
  have hlink : ∀ e, DualC L (F e).1.1.value (F e).2.2.value := by
    intro e
    rw [(hF e).1, (hF e).2.2.2.2]
    exact ⟨_, site e, _, v e.val, rfl, rfl, hpay e, hvp e.val e.isLt, .inl (hsite e)⟩
  have hinj : ∀ e e', (F e).1.1.index.val = (F e').1.1.index.val → e = e' := by
    intro e e' h
    have h₁ := (F e).1.1.rayRef_eq
    have h₂ := (F e').1.1.rayRef_eq
    rw [h, h₂] at h₁
    have hv := Option.some.inj h₁
    rw [(hF e).1, (hF e').1] at hv
    have hs := (LocalisedStellar.siteRay_inj hv).2.1
    exact Fin.ext ((List.Nodup.getElem_inj hsites).mp hs.symm)
  refine ⟨LinkDiagram.ofStar (occurs_pairUnion_even hk) (fun e => (F e).1.1) (fun e => (F e).2)
    hlink hinj, LinkDiagram.ofStar_correct _ _ _ _ _ (σ := σ) fun e => ?_,
    LinkDiagram.ofStar_saturated _ _ _ _ _ (fun p hlk => ?_) (fun e p hlk => ?_)⟩
  · rw [(hF e).1, (hF e).2.2.2.2, LocalisedStellar.subst_underlying_siteRay _ _ _ (hpay e),
      LocalisedStellar.subst_underlying_siteRay _ _ _ (hvp e.val e.isLt), Term.subst_var,
      (hF e).2.1]
  · obtain ⟨j, q, hPj⟩ := (LinkDiagram.linkable_iff_hasPartner _ _).mp hlk
    change PartnerC L _ (2 * k) p j q at hPj
    rcases partnerC_jointPair hsites hf hPj with ⟨-, ⟨π, hπ⟩, -, -⟩ | ⟨h1, -⟩ |
        ⟨-, n, hn, ⟨t, ht⟩, -, -⟩ | ⟨n, hn, h1, -⟩
    · refine ⟨⟨0, Nat.succ_pos _⟩, ?_⟩
      have h₀ := (F ⟨0, Nat.succ_pos _⟩).1.1.rayRef_eq
      rw [(hF _).1, rayRef_pairUnion_even] at h₀
      exact hf.uniq h₀ (by rwa [show 2 * k / 2 = k by omega] at hπ)
    · exact absurd h1 (by show ¬ (2 * k = 1); omega)
    · refine ⟨⟨n + 1, by omega⟩, ?_⟩
      have h₀ := (F ⟨n + 1, by omega⟩).1.1.rayRef_eq
      rw [(hF _).1, rayRef_pairUnion_even] at h₀
      exact hf.uniq h₀ (by rwa [show 2 * k / 2 = k by omega] at ht)
    · exact absurd h1 (by show ¬ (2 * k = 4 * n + 3); omega)
  · obtain ⟨j, q, x, y, hx, -, -⟩ := (LinkDiagram.linkable_iff_hasPartner _ _).mp hlk
    change (pairUnion Φ (jointProbe i os v)).rayRef (F e).2.1 p = some x at hx
    rw [(hF e).2.2.1] at hx
    rw [(hF e).2.2.2.1]
    rcases rayRef_jointPair hx with ⟨h0, -⟩ | ⟨-, rfl, -⟩ | ⟨-, -, rfl, -⟩
    · exfalso
      by_cases hz : e.val = 0
      · simp only [leaf, hz, ite_true] at h0
        omega
      · simp only [leaf, hz, ite_false] at h0
        omega
    · rfl
    · rfl

/-- **The tuples of the joint relation are values** (support; ledger S0.pres): the input's of its
sort, the outputs' of theirs. -/
theorem isValue_of_jointRel {τi τo : CaseSort S.Base} (hi : L.sortAt i = some τi)
    (ho : ∀ o ∈ os, L.sortAt o = some τo) (hf : JointShape i os Φ)
    (h : JointRel S L i os Φ v) :
    IsValue S τi (v 0) ∧ ∀ n, n < os.length → IsValue S τo (v (n + 1)) := by
  obtain ⟨k, s, hs, Γ, hΓ, σ, hσ, hin, hout⟩ := h
  have hk : Occurs Φ k := by
    unfold Occurs
    rw [hs]
    rfl
  obtain ⟨p, π, hp⟩ := hf.input k hk
  obtain ⟨j, hj, -⟩ := exists_of_starRayAt ((rayRef_eq_rayAt hs p).symm.trans hp)
  refine ⟨?_, fun n hn => ?_⟩
  · rw [← hin j π hj]
    exact isValue_subst_of_closedSorted hσ (inT_of_rayTyped hi (hj ▸ hΓ j))
  · obtain ⟨q, t, hq⟩ := hf.output k hk _ (List.getElem_mem hn)
    obtain ⟨j', hj', -⟩ := exists_of_starRayAt ((rayRef_eq_rayAt hs q).symm.trans hq)
    rw [← hout n hn j' t hj']
    exact isValue_subst_of_closedSorted hσ
      (inT_of_rayTyped (ho _ (List.getElem_mem hn)) (hj' ▸ hΓ j'))

/-- **A constellation of the shape passes the joint probe of a tuple of its joint relation**
(support; ledger S0.psh; DT report §1.5, step 5, (⇐), with several outputs): the star realising
the tuple links the point and every consumer, a correct saturated star diagram
(`exists_correctSaturated_jointPair`), and the skeleton is a tree, so it is the one class (F3,
`pSh_of_tree`). -/
theorem psh_jointProbe_of_jointRel (hsites : (i :: os).Nodup) {τi τo : CaseSort S.Base}
    (hi : L.sites i ∧ L.sortAt i = some τi) (ho : ∀ o ∈ os, L.sites o ∧ L.sortAt o = some τo)
    (hf : JointShape i os Φ) (hfU : UniverseOne L Φ) (hfs : SplitsWellShaped L Φ)
    (h : JointRel S L i os Φ v) : PSh L Φ (jointProbe i os v) := by
  have hcti : L.IsCaseTyped i := ⟨τi, hi.1, hi.2⟩
  have hcto : ∀ o ∈ os, L.IsCaseTyped o := fun o ho' => ⟨τo, (ho o ho').1, (ho o ho').2⟩
  obtain ⟨hv0, hvo⟩ := isValue_of_jointRel hi.2 (fun o h' => (ho o h').2) hf h
  have hvp : ∀ n, n < os.length + 1 → PlainTerm (v n) := by
    intro n hn
    cases n with
    | zero => exact InTWith.plainTerm hv0
    | succ n => exact InTWith.plainTerm (hvo n (by omega))
  obtain ⟨k, s, hs, Γ, hΓ, σ, hσ, hin, hout⟩ := h
  have hk : Occurs Φ k := by
    unfold Occurs
    rw [hs]
    rfl
  refine pSh_of_tree ⟨hfU, ⟨typed_jointProbe hi ho hv0 hvo, _, supportBelow_jointProbe⟩,
      h3c_jointPair hsites hcti hf hfs⟩ (bundleRaysApart_jointPair hcti hcto hf)
    (bundleRaysReached_jointPair hcti hcto hf)
    (skeletonTree_jointPair hsites hcti hcto hf hfs hfU.1 hvp hk)
    (exists_correctSaturated_jointPair hsites hcti hcto hf hfU.1 hvp hk (σ := σ)
      (fun p π hp => ?_) (fun n hn p t hp => ?_))
  · obtain ⟨j, hj, -⟩ := exists_of_starRayAt ((rayRef_eq_rayAt hs p).symm.trans hp)
    exact hin j π hj
  · obtain ⟨j, hj, -⟩ := exists_of_starRayAt ((rayRef_eq_rayAt hs p).symm.trans hp)
    exact hout n hn j t hj

/-- **A constellation of the shape passing the joint probe of a tuple realises it** (support; ledger
S0.psh; DT report §1.5, step 5, (⇒), with several outputs): a correct saturated diagram has a
vertex at a star of `Φ`, every edge having an end there; saturation links that star's input ray
to the point and each output ray to its consumer; and a sorted ground solution (F1) sends their
payloads to the probe's values. With a sort oracle. -/
theorem jointRel_of_psh_jointProbe (O : SortOracle S) (hsites : (i :: os).Nodup)
    (hcti : L.IsCaseTyped i) (hcto : ∀ o ∈ os, L.IsCaseTyped o) (hf : JointShape i os Φ)
    (hfT : Typed S L Φ) {k₀ : Nat} (hk₀ : Occurs Φ k₀)
    (hvp : ∀ n, n < os.length + 1 → PlainTerm (v n))
    (hvg : ∀ n, n < os.length + 1 → Term.Ground (v n)) (h : PSh L Φ (jointProbe i os v)) :
    JointRel S L i os Φ v := by
  have hnd : os.Nodup := (List.nodup_cons.mp hsites).2
  obtain ⟨⟨hU, -⟩, rep, hrep, -, -⟩ := h
  have hδ := hrep ⟨0, Nat.one_pos⟩
  generalize rep ⟨0, Nat.one_pos⟩ = δ at hδ
  obtain ⟨ξ, hξ⟩ := δ.groundCorrect_of_correct O
    (δ.starTyped_of_typed (typed_pairUnion hfT hU.test.1)) (LinkDiagram.siteEdges_of_dualC δ) hδ.1
  -- a vertex at a star of `Φ`
  obtain ⟨w, hw⟩ : ∃ w : Fin δ.graph.vertexCount, δ.map.vertex w % 2 = 0 := by
    let v₀ : Fin δ.graph.vertexCount := ⟨0, δ.connected.1⟩
    obtain ⟨p, hp⟩ : ∃ p, HasPartner L (pairUnion Φ (jointProbe i os v)) (δ.map.vertex v₀) p := by
      rcases occurs_jointPair (δ.map.vertexDefined v₀) with ⟨hev, hocc⟩ | h1 | ⟨m, hm, hmlt⟩
      · obtain ⟨p, π, hp⟩ := hf.input _ hocc
        refine ⟨p, 1, 0, ?_⟩
        rw [show δ.map.vertex v₀ = 2 * (δ.map.vertex v₀ / 2) by omega]
        exact partnerC_jointPair_input hcti (hvp 0 (by omega)) hp (plainTerm_of_typed_rayRef hfT hp)
      · obtain ⟨p, π, hp⟩ := hf.input k₀ hk₀
        refine ⟨0, 2 * k₀, p, ?_⟩
        rw [h1]
        exact (partnerC_jointPair_input hcti (hvp 0 (by omega)) hp
          (plainTerm_of_typed_rayRef hfT hp)).symm
      · obtain ⟨p, t, hp⟩ := hf.output k₀ hk₀ _ (List.getElem_mem hmlt)
        refine ⟨0, 2 * k₀, p, ?_⟩
        rw [hm]
        exact (partnerC_jointPair_output hmlt (hcto _ (List.getElem_mem hmlt))
          (hvp (m + 1) (by omega)) hp (plainTerm_of_typed_rayRef hfT hp)).symm
    obtain ⟨e, b, -⟩ := hδ.2 ⟨v₀, p⟩ (LinkDiagram.linkable_of_hasPartner hp)
    rcases partnerC_jointPair hsites hf (δ.partnerC_endPort e b) with ⟨hn, -⟩ | ⟨-, -, hm, -⟩ |
        ⟨hn, -⟩ | ⟨-, -, -, -, hm, -⟩
    · exact ⟨_, hn⟩
    · exact ⟨_, hm⟩
    · exact ⟨_, hn⟩
    · exact ⟨_, hm⟩
  obtain ⟨k, hk⟩ : ∃ k, δ.map.vertex w = 2 * k := ⟨δ.map.vertex w / 2, by omega⟩
  have hs : Φ k = some (δ.starAt w) := by
    have e : pairUnion Φ (jointProbe i os v) (δ.map.vertex w) = Φ k := by
      rw [hk, pairUnion_member]
    exact e.symm.trans (Option.some_get (δ.map.vertexDefined w)).symm
  have hocc : Occurs Φ k := by
    unfold Occurs
    rw [hs]
    rfl
  -- each ray of the star at `w` is linked to the probe star of its signed site
  have linked : ∀ (j : Fin (δ.starAt w).1) (b₀ : Bool) (ℓ₀ : StableSite) (u : Term signature),
      (δ.starAt w).2 j = LocalisedStellar.siteRay b₀ ℓ₀ u →
      HasPartner L (pairUnion Φ (jointProbe i os v)) (δ.map.vertex w) j.val →
      ∃ (e : Fin δ.graph.edgeCount) (b : Bool), δ.map.endPort e b = ⟨w, j.val⟩ ∧
        PartnerC L (pairUnion Φ (jointProbe i os v)) (2 * k) j.val
          (δ.map.vertex (δ.map.endPort e (!b)).vertex) (δ.map.endPort e (!b)).position := by
    intro j b₀ ℓ₀ u _ hP
    obtain ⟨e, b, he⟩ := hδ.2 ⟨w, j.val⟩ (LinkDiagram.linkable_of_hasPartner hP)
    have hO := δ.partnerC_endPort e b
    rw [he] at hO
    change PartnerC L _ (δ.map.vertex w) j.val _ _ at hO
    rw [hk] at hO
    exact ⟨e, b, he, hO⟩
  have hX : ∀ (j : Fin (δ.starAt w).1),
      (pairUnion Φ (jointProbe i os v)).rayRef (δ.map.vertex w) j.val = some ((δ.starAt w).2 j) :=
    fun j => by
      rw [rayRef_eq_rayAt (Option.some_get (δ.map.vertexDefined w)).symm]
      exact starRayAt_val (δ.starAt w) j
  have hXk : ∀ (j : Fin (δ.starAt w).1), Φ.rayRef k j.val = some ((δ.starAt w).2 j) := by
    intro j
    have h' := hX j
    rwa [hk, rayRef_pairUnion_even] at h'
  obtain ⟨Γ, hΓ, hcl, -⟩ := hξ.sorted w
  refine ⟨k, δ.starAt w, hs, Γ, hΓ, ξ w, hcl, fun j π hj => ?_, fun n hn j t hj => ?_⟩
  · have hπ : Φ.rayRef k j.val = some (LocalisedStellar.siteRay true i π) := by rw [hXk j, hj]
    have hπp := plainTerm_of_typed_rayRef hfT hπ
    obtain ⟨e, b, he, hO⟩ := linked j _ _ _ hj (by
      rw [hk]
      exact ⟨1, 0, partnerC_jointPair_input hcti (hvp 0 (by omega)) hπ hπp⟩)
    rcases partnerC_jointPair hsites hf hO with ⟨-, -, hm, hq⟩ | ⟨h1, -⟩ |
        ⟨-, m, hm', ⟨t', ht'⟩, -, -⟩ | ⟨m, hm', h1, -⟩
    · have hval := LinkDiagram.subst_eq_of_endPort hξ.solves he (by rw [hX j, hj]) hπp
        (by rw [hm, hq]; exact rayRef_jointPair_point) (hvp 0 (by omega))
      rw [hval, LocalisedStellar.subst_eq_self_of_ground (hvg 0 (by omega))]
    · exact absurd h1 (by omega)
    · rw [show 2 * k / 2 = k by omega, hπ] at ht'
      cases (LocalisedStellar.siteRay_inj (Option.some.inj ht')).1
    · exact absurd h1 (by omega)
  · have ht : Φ.rayRef k j.val = some (LocalisedStellar.siteRay false (os[n]'hn) t) := by
      rw [hXk j, hj]
    have htp := plainTerm_of_typed_rayRef hfT ht
    obtain ⟨e, b, he, hO⟩ := linked j _ _ _ hj (by
      rw [hk]
      exact ⟨_, 0, partnerC_jointPair_output hn (hcto _ (List.getElem_mem hn))
        (hvp (n + 1) (by omega)) ht htp⟩)
    rcases partnerC_jointPair hsites hf hO with ⟨-, ⟨π', hπ'⟩, -, -⟩ | ⟨h1, -⟩ |
        ⟨-, m, hm', ⟨t', ht'⟩, hm, hq⟩ | ⟨m, hm', h1, -⟩
    · rw [show 2 * k / 2 = k by omega, ht] at hπ'
      cases (LocalisedStellar.siteRay_inj (Option.some.inj hπ')).1
    · exact absurd h1 (by omega)
    · rw [show 2 * k / 2 = k by omega, ht] at ht'
      have hmn : m = n :=
        (List.Nodup.getElem_inj hnd).mp
          (LocalisedStellar.siteRay_inj (Option.some.inj ht')).2.1.symm
      subst hmn
      have hval := LinkDiagram.subst_eq_of_endPort hξ.solves he (by rw [hX j, hj]) htp
        (by rw [hm, hq]; exact rayRef_jointPair_consumer hm') (hvp (m + 1) (by omega))
      rw [hval, LocalisedStellar.subst_eq_self_of_ground (hvg (m + 1) (by omega))]
    · exact absurd h1 (by omega)

/-- **D1-d's probes: a constellation of the shape passes the joint probe of a tuple of values iff
the tuple is in its joint relation** (generated; ledger G1.eqc, given S0.*; DT report §1.5,
step 5, with several outputs; the review of #488: "probes at all three sites"): for a
non-empty constellation of the shape at pairwise distinct case-typed sites, in the universe and
with well-shaped splits. -/
theorem psh_jointProbe_iff (O : SortOracle S) (hsites : (i :: os).Nodup)
    {τi τo : CaseSort S.Base} (hi : L.sites i ∧ L.sortAt i = some τi)
    (ho : ∀ o ∈ os, L.sites o ∧ L.sortAt o = some τo) (hf : JointShape i os Φ)
    (hfU : UniverseOne L Φ) (hfs : SplitsWellShaped L Φ) {k₀ : Nat} (hk₀ : Occurs Φ k₀)
    (hv0 : IsValue S τi (v 0)) (hvo : ∀ n, n < os.length → IsValue S τo (v (n + 1))) :
    PSh L Φ (jointProbe i os v) ↔ JointRel S L i os Φ v := by
  have hvp : ∀ n, n < os.length + 1 → PlainTerm (v n) := by
    intro n hn
    cases n with
    | zero => exact InTWith.plainTerm hv0
    | succ n => exact InTWith.plainTerm (hvo n (by omega))
  have hvg : ∀ n, n < os.length + 1 → Term.Ground (v n) := by
    intro n hn
    cases n with
    | zero => exact ground_of_isValue hv0
    | succ n => exact ground_of_isValue (hvo n (by omega))
  exact ⟨jointRel_of_psh_jointProbe O hsites ⟨τi, hi.1, hi.2⟩
      (fun o ho' => ⟨τo, (ho o ho').1, (ho o ho').2⟩) hf hfU.1 hk₀ hvp hvg,
    psh_jointProbe_of_jointRel hsites hi ho hf hfU hfs⟩

/-- **D1-d's probes, one way: `≃_c` keeps the joint relation** (generated; ledger G1.eqc, given
S0.*): a tuple of the first constellation's joint relation is a tuple of values, whose joint probe
the first passes, so the second passes it, so the tuple is in the second's joint relation. -/
theorem jointRel_of_equivC (O : SortOracle S) (hsites : (i :: os).Nodup)
    {τi τo : CaseSort S.Base} (hi : L.sites i ∧ L.sortAt i = some τi)
    (ho : ∀ o ∈ os, L.sites o ∧ L.sortAt o = some τo) {f g : RawConstellation signature}
    (hf : JointShape i os f) (hg : JointShape i os g) (hfU : UniverseOne L f)
    (hgU : UniverseOne L g) (hfs : SplitsWellShaped L f) (hgs : SplitsWellShaped L g)
    {k₀ k₀' : Nat} (hf₀ : Occurs f k₀) (hg₀ : Occurs g k₀') (h : EquivC L f g)
    {v : Nat → Term signature} (hv : JointRel S L i os f v) : JointRel S L i os g v := by
  obtain ⟨hv0, hvo⟩ := isValue_of_jointRel hi.2 (fun o h' => (ho o h').2) hf hv
  exact (psh_jointProbe_iff O hsites hi ho hg hgU hgs hg₀ hv0 hvo).mp
    ((h _ (testUniverse_jointProbe hsites hi ho hv0 hvo)).mp
      ((psh_jointProbe_iff O hsites hi ho hf hfU hfs hf₀ hv0 hvo).mpr hv))

/-- **The joint characterisation: `≃_c` at the input and the outputs is equality of the joint
relations** (generated; ledger G1.eqc, given S0.*; the review of #488: "the analogous RIT
correspondence on signed-site profiles and joint ground tuples, with probes at all three sites"):
for two non-empty constellations of the shape at pairwise distinct case-typed sites, in the
universe and with well-shaped splits; the probes give (⇒) (`jointRel_of_equivC`), RIT gives (⇐)
(`equivC_of_jointRel`). With one output this is D1-b's `equivC_iff_arrowRel`, through
`jointRel_singleton_iff`. -/
theorem equivC_iff_jointRel (O : SortOracle S) (hsites : (i :: os).Nodup)
    {τi τo : CaseSort S.Base} (hi : L.sites i ∧ L.sortAt i = some τi)
    (ho : ∀ o ∈ os, L.sites o ∧ L.sortAt o = some τo) {f g : RawConstellation signature}
    (hf : JointShape i os f) (hg : JointShape i os g) (hfU : UniverseOne L f)
    (hgU : UniverseOne L g) (hfs : SplitsWellShaped L f) (hgs : SplitsWellShaped L g)
    {k₀ k₀' : Nat} (hf₀ : Occurs f k₀) (hg₀ : Occurs g k₀') :
    EquivC L f g ↔ ∀ v, JointRel S L i os f v ↔ JointRel S L i os g v :=
  ⟨fun h _ => ⟨jointRel_of_equivC O hsites hi ho hf hg hfU hgU hfs hgs hf₀ hg₀ h,
      jointRel_of_equivC O hsites hi ho hg hf hgU hfU hgs hfs hg₀ hf₀ fun T hT => (h T hT).symm⟩,
    equivC_of_jointRel O ⟨τi, hi.1, hi.2⟩ (fun o ho' => ⟨τo, (ho o ho').1, (ho o ho').2⟩) hf hg
      hfU hgU hfs hgs hf₀ hg₀⟩

end ProbeVerdicts

end TranscendentalSyntax.MLL.CaseTyped
