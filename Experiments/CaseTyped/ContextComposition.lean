import Experiments.CaseTyped.AnchoredProbes
import Experiments.CaseTyped.Composition
import Experiments.CaseTyped.ContextSpecialization

/-!
# R_c⁺: the composites of a context with a candidate, and `ContextOK` (HD4e's cut target)

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module checks in Lean HD4e's "stronger operational cut
target" of the H-track's HD4 record (issuecomment-7327782545, l. 33), on the per-star composition of
`CaseTyped.Composition` (#503), the anchored probes of `CaseTyped.AnchoredProbes` (#502) and
`ContextOK` of `CaseTyped.ContextSpecialization` (#505), as the reviews of #502, #503 and #505 ask.
Its fixtures are in `CaseTyped.ContextCompositionCalibration`.

**What it proves.** For a case-defined `p : Γ → A` and a per-star arrow `M` at `A → B`
(`PerStarArrow`: finite, typed, of the arrow shape star by star, no split condition) with a star,
between generated types, every composite `E` of `p` then `M` (`CompositeExecution`, the cut at `A`),
for every representative and principal solution that `IsExecution` admits:
- *Admission along the cut* (`composite_admitsInput_iff_perStar`, for any per-star `p` with a
  star): an occurrence of `E` admits a closed input `x` iff its star of `p` relates `x` to some `y`
  that its star of `M` admits, through #503's pair bijection and per-occurrence join.
- *HD4e's count* (`composite_admitsInput_correspondence`, `composite_admitsInput_count`): at each
  pair `(γ, y)` of `R_p`, the occurrences of `E` that admit `γ` correspond one to one to the stars
  of `M` that admit `y`, HD4e's `K_M(p(γ))`; so for every `n`, exactly `n` occurrences admit `γ`
  iff exactly `n` stars of `M` admit `y` (`ClassCount` with equality), iff `M ⊎ [−i(y)]` has `n`
  anchored diagram classes, HD4b's `A_M(y)` (`anchoredClassCount_iff_classCount`). Actual
  occurrences are counted, not shadows or distinct residual terms. `p`'s functionality and totality
  fix `y`, and its disjoint guards fix its star (`admitsInput_unique_of_rcShaped`).
- *The characterisation* (`composite_rcShaped_exhaustive_iff_contextOK`): `E` is R_c-shaped and
  exhaustive at its source iff `ContextOK p M`. (⇒) exhaustiveness gives an occurrence at each
  reachable `γ`, so a star of `M` at `y`, and disjointness leaves one occurrence, so one star.
  (⇐) one star of `M` at each reachable `y` gives exactly one occurrence at each `γ`: so `E` is
  exhaustive, and two of its guards that unify, sharing a closed value
  (`exists_admitsInput_of_unifiable`, sorted grounding), are one (`rcShaped_of_arrowShape`).
- *Against #505's ground split* (`composite_contextSpecialization_equivC`): under `ContextOK`, every
  composite is an R_c-shaped member (IC6) with the relation of the specialization's ground split,
  `R_M ∘ R_p`, and is `≃_c` to it (D1-b, `equivC_iff_arrowRel`, both being R_c-shaped with a star).
  The two stay distinct objects: the ground split is a construction indexed by `V_Γ`, the composite
  an execution of the cut.
- *The theorem, packaged* (`contextComposition`): with principal unifiers a composite exists; and
  every composite has HD4e's count at every pair of `R_p` and is R_c-shaped and exhaustive iff
  `ContextOK`. `HMGU` is a hypothesis of existence only.
- *The nonempty restriction* (the review of #503: "Make explicit the nonempty-factor restriction;
  the output can be empty"): `M` is asked a star, and `p` has one as a case-defined arrow. Even so
  the output can be empty: a composite has a star iff some pair is solvable
  (`composite_occurs_iff_solvablePair`; the calibration's regression has none). With no star in
  `M`, `ContextOK` fails (`not_contextOK_of_forall_not_occurs`); the composites of an empty factor
  are #504's (`CaseTyped.CutDischarge`), not this module's.

**Source contract.**
- The HD4 record, issuecomment-7327782545 (its body, line by line). HD4e, l. 33: "Stronger
  operational cut target: extend #496's per-star geometry/grounding/actualisation lemmas from
  RcShaped factors to merely finite typed per-star ArrowShape (plain payloads/pads), with no split
  disjointness on M … For any such execution p;M, per-output-star joint relation is the existential
  join of its factor-star relations, and each compatible pair occurs once. Then the number of
  residual occurrences whose input admits γ equals |K_M(p(γ))|, using functionality and
  disjointness of p. Therefore the residual is globally RcShaped/exhaustive iff ContextOK (use
  sorted ground common-instance iff unifiability at typed guards; per-star typing and shape, finite
  support, shape converse). Necessity also uses output inhabitance for each matching guard … H3c
  empty factors require the separate cut-discharge extension". HD4b, l. 11, `K_M(x)` and `A_M(x)`;
  HD4c, l. 19, `ContextOK`; the setting, l. 3.
- The review of #505 (its P1): "integrate #503 and prove the count of residual admitting occurrences
  at γ equals |K_M(p(γ))|, then ContextOK iff the actual residual is RcShaped and exhaustive, under
  the appropriate typed/support assumptions. Compare its relation and EquivC with the ground split.
  Use #504 for empty-factor cases."
- The review of #502, item 6: "prove shaped AND exhaustive iff ContextOK on the stated nonempty
  fragment (not merely shape), no CaseArrow/determinacy claim without additional condition; empty
  factors handled by H3c separately. Keep specialized groundSplit construction and raw execution
  theorem distinct"; and item 4, the count API, in `CaseTyped.AnchoredProbes`.
- The review of #503: "With #502/#505, derive the exact ContextOK characterization of raw composite
  shape and exhaustiveness; use the per-output join and pair bijection", and "Make explicit the
  nonempty-factor restriction; the output can be empty".

**What is not claimed.**
- Determinacy, or that a composite is a case-defined arrow (`CaseArrow`): under `ContextOK` it is an
  R_c-shaped member, `≃_c` to the specialization; whether it is determinate is not asked here.
- Empty factors: H3c's cut discharge (#504). HD4c's single flat contextual probe, HD4e's extensional
  repair, HD4f's comparison with labelled bundles, and the naturality of the specialization.
- That `ContextOK` is a test, a pole or a typing judgement. No definition of Gate 0 (`P_sh`,
  `RcShaped`, `H3_c`, `≃_c`, `IsExecution`, `CompositeExecution`) or of `ContextOK` is changed, and
  no target is.

**Choices made here.**
- *The arrows' placement*: `p` at `arrowLocation κ g a`, `M` at `arrowLocation κ a b`, the composite
  at `arrowLocation κ g b`, as `ContextOK` and `CaseTyped.Composition` state them; "exhaustive" is
  `ExhaustiveAt` at the source `(0, [])` and the sort `Γ`.
- *The correspondence* is the occurrence's star of `M`, the second component of #503's pair, which
  `composite_execution_pairs_perStar` chooses; it is a bijection for each representative, as
  `IsExecution` admits several.
- *Counts* are `ClassCount` with equality on indices: `n` distinct indices, every admitting index
  among them. No enumeration list and no decidability are assumed.
- *Sorted ground common instances*: two unifiable guards of a typed per-star arrow at the generated
  types share a closed value (`unifiable_iff_exists_instanceSet`), which both stars admit.

**Choice.** `Classical.choice` is used by every statement about a composite, through
`CaseTyped.Composition` (the cut union's relocations, `freezeRay`, the executions' generic lemmas
and the choice of each occurrence's pair): `composite_admitsInput_iff_perStar`,
`composite_admitsInput_correspondence`, `composite_admitsInput_count`,
`composite_rcShaped_exhaustive_iff_contextOK`, `composite_contextSpecialization_equivC`,
`contextComposition` and `composite_occurs_iff_solvablePair`; and through IC6 by
`not_contextOK_of_forall_not_occurs`. `admitsInput_unique_of_rcShaped` and
`exists_admitsInput_of_unifiable` use none.

**Ledger** (plan §4). Scope: base. Generated here: `composite_admitsInput_count` and
`composite_rcShaped_exhaustive_iff_contextOK` (G1.comp, given S0.*, S1.wire), `contextComposition`
(G1.comp, given S0.*, S1.wire, L.hMGU), and `composite_contextSpecialization_equivC` (G1.eqc, given
S0.*, S1.wire), with the HD4 record. Support: `composite_admitsInput_iff_perStar`,
`composite_admitsInput_correspondence` and `composite_occurs_iff_solvablePair` (S0.exec),
`admitsInput_unique_of_rcShaped` and `not_contextOK_of_forall_not_occurs` (S0.sequent), and
`exists_admitsInput_of_unifiable` (S0.pres). Supplied here: nothing.

**Imports.** `CaseTyped.AnchoredProbes`, for HD4b (`AdmitsInput`, `AnchoredClassCount`,
`anchoredClassCount_iff_classCount`, `exists_starJointRel_of_admitsInput`,
`exhaustiveAt_iff_admitsInput`); `CaseTyped.Composition`, for #503's per-star composition
(`composite_perStarArrows`, `SolvablePair`, `compositeRelocations_root`); and
`CaseTyped.ContextSpecialization`, for #505 (`ContextOK`, `admitsInput_of_starJointRel`,
`IsContextSpecialization`, `rcShaped_contextSpecialization`,
`arrowRel_contextSpecialization_iff`). Through them `CaseTyped.ArrowPlacement` (`PerStarArrow`,
`perStarArrow_of_rcShaped`, `rcShaped_of_arrowShape`, `arrowShape_of_rcShaped`),
`CaseTyped.CopyLawExecutions` (`arrow_guards_apart`), `CaseTyped.DeterminacyCriterion`
(`caseArrow_functional`, `arrowSequent_iff_exhaustiveAt`), `CaseTyped.ArrowRelations` (D1-b,
`isValue_of_arrowRel`, `exhaustiveAt_iff_arrowRel`), `CaseTyped.JointRelations`
(`jointRel_singleton_iff`), `CaseTyped.PointBiorthogonals` (`unifiable_iff_exists_instanceSet`),
`CaseTyped.Grounding` (`isValue_subst_of_closedSorted`), `CaseTyped.InternalCompleteness`
(`exists_occurs_of_rcShaped`), `CaseTyped.Shadows` (`ClassCount.transferRel`) and
`CaseTyped.Sorts` (`sortInhabited_gen`). It imports no calibration module;
`CaseTyped.ContextCompositionCalibration` imports it, and no other module does.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

/-! ## Guards: one admitting star in an R_c-shaped arrow, and a common value of unifiable guards -/

section Guards

/-- **An R_c-shaped arrow has at most one star that admits each input** (support; ledger
S0.sequent; HD4e, l. 33: "using functionality and disjointness of p"): two stars that admit `x` have
guards with the common instance `x`, so unifiable, and the guards of an R_c-shaped arrow's distinct
stars do not unify (`arrow_guards_apart`). No choice: index equality is decidable. -/
theorem admitsInput_unique_of_rcShaped {S : SortSignature} {κ : Nat → Option (CaseSort S.Base)}
    {a b : Nat} {A : CaseSort S.Base} (ha : κ a = some A) {f : RawConstellation signature}
    (hf : RcShaped κ (arrowPlacement a b) f) {x : Term signature} {k k' : Nat}
    (h : AdmitsInput S (arrowLocation κ a b) (rootSite 0) f x k)
    (h' : AdmitsInput S (arrowLocation κ a b) (rootSite 0) f x k') : k = k' := by
  obtain ⟨s, Γ, p, π, hs, -, hp, σ, -, hπ⟩ := h
  obtain ⟨s', Γ', p', π', hs', -, hp', σ', -, hπ'⟩ := h'
  have hk : f.rayRef k p.val = some (LocalisedStellar.siteRay true (rootSite 0) π) := by
    rw [rayRef_eq_rayAt hs, starRayAt_val, hp]
  have hk' : f.rayRef k' p'.val = some (LocalisedStellar.siteRay true (rootSite 0) π') := by
    rw [rayRef_eq_rayAt hs', starRayAt_val, hp']
  exact Decidable.byContradiction fun hne =>
    arrow_guards_apart ha hf hne hk hk' ⟨σ, σ', hπ.trans hπ'.symm⟩

/-- **Two guards of a typed per-star arrow that unify share a closed value, which both stars admit**
(support; ledger S0.pres; HD4e, l. 33: "use sorted ground common-instance iff unifiability at typed
guards"): at the generated types, the guards are terms of `T_A` under contexts typing their stars,
so they unify iff they have a common closed instance (`unifiable_iff_exists_instanceSet`), a closed
value of `A` (`isValue_subst_of_closedSorted`). No choice. -/
theorem exists_admitsInput_of_unifiable {κ : Nat → Option (CaseSort genSignature.Base)}
    {a b : Nat} {A : CaseSort genSignature.Base} (ha : κ a = some A)
    {f : RawConstellation signature} (hT : Typed genSignature (arrowLocation κ a b) f)
    {k k' q q' : Nat} {π π' : Term signature}
    (h : f.rayRef k q = some (LocalisedStellar.siteRay true (rootSite 0) π))
    (h' : f.rayRef k' q' = some (LocalisedStellar.siteRay true (rootSite 0) π'))
    (hu : LocalisedStellar.Unifiable π π') :
    ∃ x, IsValue genSignature A x ∧
      AdmitsInput genSignature (arrowLocation κ a b) (rootSite 0) f x k ∧
      AdmitsInput genSignature (arrowLocation κ a b) (rootSite 0) f x k' := by
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp (RawConstellation.isSome_of_rayRef h)
  obtain ⟨s', hs'⟩ := Option.isSome_iff_exists.mp (RawConstellation.isSome_of_rayRef h')
  obtain ⟨Γ, hΓ⟩ := hT k s hs
  obtain ⟨Γ', hΓ'⟩ := hT k' s' hs'
  rw [rayRef_eq_rayAt hs] at h
  rw [rayRef_eq_rayAt hs'] at h'
  obtain ⟨j, hj, -⟩ := exists_of_starRayAt h
  obtain ⟨j', hj', -⟩ := exists_of_starRayAt h'
  have hπ : InT genSignature Γ A π :=
    inT_of_rayTyped (arrowLocation_sortAt_input.trans ha) (hj ▸ hΓ j)
  have hπ' : InT genSignature Γ' A π' :=
    inT_of_rayTyped (arrowLocation_sortAt_input.trans ha) (hj' ▸ hΓ' j')
  obtain ⟨x, hx, hx'⟩ := (unifiable_iff_exists_instanceSet hπ hπ').mp hu
  obtain ⟨θ, hθ, rfl⟩ := id hx
  exact ⟨_, isValue_subst_of_closedSorted hθ hπ, ⟨s, Γ, j, π, hs, hΓ, hj, hx⟩,
    ⟨s', Γ', j', π', hs', hΓ', hj', hx'⟩⟩

end Guards

/-! ## Admission along the cut, and HD4e's count

Every composite `E` of `p` then `M`, for every representative and principal solution that
`IsExecution` admits, through #503's bijection of its occurrences with the solvable pairs and the
existential join of each occurrence's relation (`composite_perStarArrows`). -/

section Count

variable {κ : Nat → Option (CaseSort genSignature.Base)} {g a b : Nat}
  {G A B : CaseSort genSignature.Base} {p M : RawConstellation signature}

/-- **An occurrence of the composite admits an input iff its star of `p` relates it to a value that
its star of `M` admits** (support; ledger S0.exec; HD4e, l. 33: "per-output-star joint relation is
the existential join of its factor-star relations, and each compatible pair occurs once"): for
per-star arrows `p : Γ → A` and `M : A → B` with a star each, and every composite `E`, with #503's
pair of each occurrence (a bijection onto the solvable pairs), occurrence `o` admits `x` iff its
star of `p` realises `(x, y)` for some `y` that its star of `M` admits. Both ways through the join
(`composite_perStarArrows`): an admitting star realises some output
(`exists_starJointRel_of_admitsInput`, "output inhabitance for each matching guard"), and a star
that realises a pair admits its input (`admitsInput_of_starJointRel`). No split condition and no
functionality. -/
theorem composite_admitsInput_iff_perStar (hg : κ g = some G) (ha : κ a = some A)
    (hb : κ b = some B) (hp : PerStarArrow κ g a p) (hpne : ∃ k, (p k).isSome = true)
    (hM : PerStarArrow κ a b M) (hMne : ∃ j, (M j).isSome = true)
    {E : RawConstellation signature} (hE : CompositeExecution a p M E) :
    PerStarArrow κ g b E ∧
      ∃ pair : E.Occurrence → Nat × Nat, (∀ o o', pair o = pair o' → o = o') ∧
        (∀ k j, SolvablePair p M k j ↔ ∃ o, pair o = (k, j)) ∧
        ∀ o x, AdmitsInput genSignature (arrowLocation κ g b) (rootSite 0) E x o.val ↔
          ∃ y, (∃ s, p (pair o).1 = some s ∧ StarJointRel genSignature (arrowLocation κ g a)
              (rootSite 0) [rootSite 1] s (pairValues x y)) ∧
            AdmitsInput genSignature (arrowLocation κ a b) (rootSite 0) M y (pair o).2 := by
  obtain ⟨hEp, -, pair, hinj, hsolv, hrels⟩ :=
    (composite_perStarArrows hg ha hb hp hpne hM hMne).2 E hE
  refine ⟨hEp, pair, hinj, hsolv, fun o x => ?_⟩
  obtain ⟨sf, sg, hsf, hsg, hrel⟩ := hrels o
  have hEo : E o.val = some (E.starAt o) := (Option.some_get o.property).symm
  constructor
  · intro h
    obtain ⟨s, z, hs, hsj⟩ := exists_starJointRel_of_admitsInput hEp.shape h
    obtain rfl : s = E.starAt o := Option.some.inj (hs.symm.trans hEo)
    obtain ⟨y, hxy, hyz⟩ := (hrel (pairValues x z)).mp hsj
    exact ⟨y, ⟨sf, hsf, hxy⟩, admitsInput_of_starJointRel hM.shape hsg hyz⟩
  · rintro ⟨y, ⟨s, hs, hxy⟩, hy⟩
    obtain rfl : s = sf := Option.some.inj (hs.symm.trans hsf)
    obtain ⟨s', z, hs', hyz⟩ := exists_starJointRel_of_admitsInput hM.shape hy
    obtain rfl : s' = sg := Option.some.inj (hs'.symm.trans hsg)
    exact admitsInput_of_starJointRel hEp.shape hEo ((hrel (pairValues x z)).mpr ⟨y, hxy, hyz⟩)

/-- **HD4e's correspondence: at `(γ, y)` in `R_p`, the occurrences that admit `γ` are the stars of
`M` that admit `y`** (support; ledger S0.exec; HD4e, l. 33: "the number of residual occurrences
whose input admits γ equals |K_M(p(γ))|, using functionality and disjointness of p"): for a
case-defined `p : Γ → A`, a per-star arrow `M : A → B` with a star, and every composite `E`, an
occurrence's star of `M` (`jOf`) maps the occurrences of `E` that admit `γ` one to one onto the
stars of `M` that admit `y`, HD4e's `K_M(p(γ))`. Into: an admitting occurrence's star of `p`
relates `γ` to a value that its star of `M` admits, and that value is `y`, `R_p` being functional
(`caseArrow_functional`). One to one: its star of `p` admits `γ`, so it is `p`'s one star that does
(`admitsInput_unique_of_rcShaped`), and #503's pair is injective. Onto: a star `j` of `M` that
admits `y` forms a solvable pair with the star of `p` that realises `(γ, y)`, both payloads meeting
`y`, so an occurrence passes through it. -/
theorem composite_admitsInput_correspondence (hg : κ g = some G) (ha : κ a = some A)
    (hb : κ b = some B) (hp : CaseArrow κ g a p) (hM : PerStarArrow κ a b M)
    (hMne : ∃ j, (M j).isSome = true) {E : RawConstellation signature}
    (hE : CompositeExecution a p M E) :
    ∃ jOf : E.Occurrence → Nat, ∀ γ y,
      ArrowRel genSignature (arrowLocation κ g a) (rootSite 0) (rootSite 1) p γ y →
      (∀ o, AdmitsInput genSignature (arrowLocation κ g b) (rootSite 0) E γ o.val →
        AdmitsInput genSignature (arrowLocation κ a b) (rootSite 0) M y (jOf o)) ∧
      (∀ o o', AdmitsInput genSignature (arrowLocation κ g b) (rootSite 0) E γ o.val →
        AdmitsInput genSignature (arrowLocation κ g b) (rootSite 0) E γ o'.val → jOf o = jOf o' →
          o = o') ∧
      ∀ j, AdmitsInput genSignature (arrowLocation κ a b) (rootSite 0) M y j →
        ∃ o, AdmitsInput genSignature (arrowLocation κ g b) (rootSite 0) E γ o.val ∧ jOf o = j := by
  have hrc := hp.1.toRcShaped
  have hpP := perStarArrow_of_rcShaped hg hrc
  obtain ⟨-, pair, hinj, hsolv, hadm⟩ :=
    composite_admitsInput_iff_perStar hg ha hb hpP (exists_occurs_of_rcShaped hrc) hM hMne hE
  have hfun := (caseArrow_functional hg ha hp).2.2
  -- an admitting occurrence passes through a star of `p` that admits `γ`, and one of `M` at `y`
  have key : ∀ γ y, ArrowRel genSignature (arrowLocation κ g a) (rootSite 0) (rootSite 1) p γ y →
      ∀ o, AdmitsInput genSignature (arrowLocation κ g b) (rootSite 0) E γ o.val →
        AdmitsInput genSignature (arrowLocation κ g a) (rootSite 0) p γ (pair o).1 ∧
          AdmitsInput genSignature (arrowLocation κ a b) (rootSite 0) M y (pair o).2 := by
    intro γ y hpy o h
    obtain ⟨y', ⟨s, hs, hxy⟩, hy'⟩ := (hadm o γ).mp h
    have hpy' : ArrowRel genSignature (arrowLocation κ g a) (rootSite 0) (rootSite 1) p γ y' :=
      (jointRel_singleton_iff hpP.shape (pairValues γ y')).mp ⟨_, s, hs, hxy⟩
    obtain rfl := hfun γ y' y hpy' hpy
    exact ⟨admitsInput_of_starJointRel hpP.shape hs hxy, hy'⟩
  refine ⟨fun o => (pair o).2, fun γ y hpy =>
    ⟨fun o h => (key γ y hpy o h).2, fun o o' h h' hj => ?_, fun j hj => ?_⟩⟩
  · exact hinj o o' (Prod.ext
      (admitsInput_unique_of_rcShaped hg hrc (key γ y hpy o h).1 (key γ y hpy o' h').1) hj)
  · -- the star of `p` that realises `(γ, y)`
    obtain ⟨k, s, hs, hγy⟩ := (jointRel_singleton_iff hpP.shape (pairValues γ y)).mpr hpy
    -- with `j`, a solvable pair: `p`'s output payload and `M`'s guard both meet `y`
    have hsol : SolvablePair p M k j := by
      obtain ⟨-, -, σ, -, -, hout⟩ := id hγy
      have hk : Occurs p k := by
        unfold Occurs
        rw [hs]
        rfl
      obtain ⟨q, t, hq⟩ := hpP.shape.output k hk
      obtain ⟨q₁, hq₁, -⟩ := exists_of_starRayAt ((rayRef_eq_rayAt hs q).symm.trans hq)
      obtain ⟨sM, -, q', u, hsM, -, hq', σ', -, hu⟩ := id hj
      exact ⟨q, t, q'.val, u, hq, by rw [rayRef_eq_rayAt hsM, starRayAt_val, hq'],
        σ, σ', (hout 0 (by simp) q₁ t hq₁).trans hu.symm⟩
    obtain ⟨o, ho⟩ := (hsolv k j).mp hsol
    refine ⟨o, (hadm o γ).mpr ⟨y, ⟨s, by rw [ho]; exact hs, hγy⟩, by rw [ho]; exact hj⟩, ?_⟩
    show (pair o).2 = j
    rw [ho]

/-- **HD4e's count: the occurrences that admit `γ` number `|K_M(p(γ))|`** (generated; ledger
G1.comp, given S0.*, S1.wire; HD4e, l. 33: "Then the number of residual occurrences whose input
admits γ equals |K_M(p(γ))|"; the review of #505, P1): for a case-defined `p : Γ → A`, a per-star
arrow `M : A → B` with a star, every composite `E`, and `(γ, y)` in `R_p` (so `y = p(γ)`), for
every `n`, exactly `n` occurrences of `E` admit `γ` iff exactly `n` stars of `M` admit `y`
(`composite_admitsInput_correspondence`, through `ClassCount.transferRel`), iff `M ⊎ [−i(y)]` has
exactly `n` anchored diagram classes, HD4b's `A_M(y)` (`anchoredClassCount_iff_classCount`).
Counts are `ClassCount` with equality on indices: actual occurrences, not shadows or distinct
residual terms. -/
theorem composite_admitsInput_count (hg : κ g = some G) (ha : κ a = some A) (hb : κ b = some B)
    (hp : CaseArrow κ g a p) (hM : PerStarArrow κ a b M) (hMne : ∃ j, (M j).isSome = true)
    {E : RawConstellation signature} (hE : CompositeExecution a p M E) {γ y : Term signature}
    (hpy : ArrowRel genSignature (arrowLocation κ g a) (rootSite 0) (rootSite 1) p γ y)
    (n : Nat) :
    (ClassCount (AdmitsInput genSignature (arrowLocation κ g b) (rootSite 0) E γ) Eq n ↔
        ClassCount (AdmitsInput genSignature (arrowLocation κ a b) (rootSite 0) M y) Eq n) ∧
      (ClassCount (AdmitsInput genSignature (arrowLocation κ g b) (rootSite 0) E γ) Eq n ↔
        AnchoredClassCount (arrowLocation κ a b) (rootSite 0) M y n) := by
  obtain ⟨jOf, hcorr⟩ := composite_admitsInput_correspondence hg ha hb hp hM hMne hE
  obtain ⟨hin, hinj, hsurj⟩ := hcorr γ y hpy
  -- an admitting index of `E` and its star of `M`
  let rel : Nat → Nat → Prop := fun k j => ∃ o : E.Occurrence, o.val = k ∧
    AdmitsInput genSignature (arrowLocation κ g b) (rootSite 0) E γ k ∧ jOf o = j
  have forth : ∀ k, AdmitsInput genSignature (arrowLocation κ g b) (rootSite 0) E γ k →
      ∃ j, AdmitsInput genSignature (arrowLocation κ a b) (rootSite 0) M y j ∧ rel k j :=
    fun k hk => by
      have hks : (E k).isSome = true := by
        obtain ⟨s, -, -, -, hs, -⟩ := id hk
        rw [hs]
        rfl
      exact ⟨jOf ⟨k, hks⟩, hin ⟨k, hks⟩ hk, ⟨k, hks⟩, rfl, hk, rfl⟩
  have back : ∀ j, AdmitsInput genSignature (arrowLocation κ a b) (rootSite 0) M y j →
      ∃ k, AdmitsInput genSignature (arrowLocation κ g b) (rootSite 0) E γ k ∧ rel k j :=
    fun j hj => by
      obtain ⟨o, ho, hoj⟩ := hsurj j hj
      exact ⟨o.val, ho, o, rfl, ho, hoj⟩
  have compat : ∀ k j k' j', rel k j → rel k' j' → k = k' → j = j' := by
    rintro k j k' j' ⟨o, rfl, -, rfl⟩ ⟨o', rfl, -, rfl⟩ h
    exact congrArg jOf (Subtype.ext h)
  have compat' : ∀ k j k' j', rel k j → rel k' j' → j = j' → k = k' := by
    rintro k j k' j' ⟨o, rfl, ho, rfl⟩ ⟨o', rfl, ho', rfl⟩ h
    exact congrArg Subtype.val (hinj o o' ho ho' h)
  have hcount : ClassCount (AdmitsInput genSignature (arrowLocation κ g b) (rootSite 0) E γ) Eq n ↔
      ClassCount (AdmitsInput genSignature (arrowLocation κ a b) (rootSite 0) M y) Eq n :=
    ⟨ClassCount.transferRel rel forth back compat compat',
      ClassCount.transferRel (fun j k => rel k j) back forth
        (fun j k j' k' h h' e => compat' k j k' j' h h' e)
        (fun j k j' k' h h' e => compat k j k' j' h h' e)⟩
  have hy : IsValue genSignature A y := (isValue_of_arrowRel (arrowLocation_sortAt_input.trans hg)
    (arrowLocation_sortAt_output.trans ha) hpy).2
  exact ⟨hcount, hcount.trans (anchoredClassCount_iff_classCount SortOracle.gen
    rootSite_zero_ne_one ⟨arrowLocation_sites.mpr (.inl rfl), arrowLocation_sortAt_input.trans ha⟩
    hM.shape hM.typed hy n).symm⟩

end Count

/-! ## The characterisation: R_c-shaped and exhaustive iff `ContextOK` -/

section Characterisation

variable {κ : Nat → Option (CaseSort genSignature.Base)} {g a b : Nat}
  {G A B : CaseSort genSignature.Base} {p M : RawConstellation signature}

/-- **Every composite of `p` then `M` is R_c-shaped and exhaustive iff `ContextOK p M`** (generated;
ledger G1.comp, given S0.*, S1.wire; HD4e, l. 33: "Therefore the residual is globally
RcShaped/exhaustive iff ContextOK"; the review of #502, item 6: "shaped AND exhaustive iff ContextOK
on the stated nonempty fragment (not merely shape)"; the review of #505, P1), for a case-defined
`p : Γ → A`, a per-star arrow `M : A → B` with a star, and every composite `E` (the cut at `A`), at
the generated types. "Exhaustive" is `ExhaustiveAt` at the source. (⇒) at `(γ, y)` in `R_p`, `E` is
exhaustive at the closed value `γ`, so an occurrence admits it and its star of `M` admits `y`; any
star of `M` that admits `y` comes from an occurrence that admits `γ`
(`composite_admitsInput_correspondence`), which `E`'s disjoint guards make the same one
(`admitsInput_unique_of_rcShaped`). (⇐) `p` is total (IC6 on R_c-shaped arrows), so at each closed
`γ` the star of `M` at `p(γ)` gives an occurrence that admits `γ`: `E` is exhaustive, so it has a
star; and two of its guards that unify share a closed value (`exists_admitsInput_of_unifiable`),
whose two occurrences go to the one star of `M` there, so they are one. With the per-star shape,
typing and finite support of `E` (#503), it is R_c-shaped (`rcShaped_of_arrowShape`). Nothing about
determinacy: `E` need not be a case-defined arrow. -/
theorem composite_rcShaped_exhaustive_iff_contextOK (hg : κ g = some G) (ha : κ a = some A)
    (hb : κ b = some B) (hp : CaseArrow κ g a p) (hM : PerStarArrow κ a b M)
    (hMne : ∃ j, (M j).isSome = true) {E : RawConstellation signature}
    (hE : CompositeExecution a p M E) :
    RcShaped κ (arrowPlacement g b) E ∧
        ExhaustiveAt genSignature (arrowLocation κ g b) (rootSite 0) G E ↔
      ContextOK κ g a b p M := by
  have hrc := hp.1.toRcShaped
  have hpP := perStarArrow_of_rcShaped hg hrc
  obtain ⟨hEp, -⟩ :=
    composite_admitsInput_iff_perStar hg ha hb hpP (exists_occurs_of_rcShaped hrc) hM hMne hE
  obtain ⟨jOf, hcorr⟩ := composite_admitsInput_correspondence hg ha hb hp hM hMne hE
  -- `p` is total, and its pairs are closed values
  have htot : ∀ γ, IsValue genSignature G γ →
      ∃ y, ArrowRel genSignature (arrowLocation κ g a) (rootSite 0) (rootSite 1) p γ y :=
    (exhaustiveAt_iff_arrowRel hpP.shape).mp ((arrowSequent_iff_exhaustiveAt hg ha hrc).mp hp.2)
  have hocc : ∀ {x : Term signature} {k : Nat},
      AdmitsInput genSignature (arrowLocation κ g b) (rootSite 0) E x k → (E k).isSome = true := by
    rintro x k ⟨s, -, -, -, hs, -⟩
    rw [hs]
    rfl
  constructor
  · rintro ⟨hErc, hEex⟩ γ y hpy
    obtain ⟨hin, -, hsurj⟩ := hcorr γ y hpy
    obtain ⟨k, hk⟩ := exhaustiveAt_iff_admitsInput.mp hEex γ (isValue_of_arrowRel
      (arrowLocation_sortAt_input.trans hg) (arrowLocation_sortAt_output.trans ha) hpy).1
    refine ⟨jOf ⟨k, hocc hk⟩, hin ⟨k, hocc hk⟩ hk, fun j hj => ?_⟩
    obtain ⟨o, ho, rfl⟩ := hsurj j hj
    exact congrArg jOf (Subtype.ext (admitsInput_unique_of_rcShaped hg hErc ho hk))
  · intro hok
    -- exhaustive: the star of `M` at `p(γ)` gives an occurrence that admits `γ`
    have hex : ExhaustiveAt genSignature (arrowLocation κ g b) (rootSite 0) G E :=
      exhaustiveAt_iff_admitsInput.mpr fun γ hγ => by
        obtain ⟨y, hpy⟩ := htot γ hγ
        obtain ⟨j, hj, -⟩ := hok γ y hpy
        obtain ⟨o, ho, -⟩ := (hcorr γ y hpy).2.2 j hj
        exact ⟨o.val, ho⟩
    -- a star
    have hEne : ∃ k, Occurs E k := by
      obtain ⟨γ, hγ⟩ := sortInhabited_gen G
      obtain ⟨k, hk⟩ := exhaustiveAt_iff_admitsInput.mp hex γ hγ
      exact ⟨k, hocc hk⟩
    -- disjoint guards: unifiable guards share a closed value, whose one star of `M` they reach
    have hdisj : ∀ {k k' q q' : Nat} {π π' : Term signature}, k ≠ k' →
        E.rayRef k q = some (LocalisedStellar.siteRay true (rootSite 0) π) →
        E.rayRef k' q' = some (LocalisedStellar.siteRay true (rootSite 0) π') →
        ¬ LocalisedStellar.Unifiable π π' := by
      intro k k' q q' π π' hne h h' hu
      obtain ⟨γ, hγ, hk, hk'⟩ := exists_admitsInput_of_unifiable hg hEp.typed h h' hu
      obtain ⟨y, hpy⟩ := htot γ hγ
      obtain ⟨hin, hinj, -⟩ := hcorr γ y hpy
      obtain ⟨j₀, -, huniq⟩ := hok γ y hpy
      have e := hinj ⟨k, hocc hk⟩ ⟨k', hocc hk'⟩ hk hk'
        ((huniq _ (hin ⟨k, hocc hk⟩ hk)).trans (huniq _ (hin ⟨k', hocc hk'⟩ hk')).symm)
      exact hne (congrArg Subtype.val e)
    exact ⟨rcShaped_of_arrowShape hg hb hEp.shape hEp.typed hEp.support hEne hdisj, hex⟩

/-- **Under `ContextOK`, every composite is `≃_c` to #505's ground split, with its relation**
(generated; ledger G1.eqc, given S0.*, S1.wire; the review of #505, P1: "Compare its relation and
EquivC with the ground split"; the review of #502, item 6: "Keep specialized groundSplit
construction and raw execution theorem distinct"): for a case-defined `p : Γ → A`, a per-star arrow
`M : A → B` with a star, `ContextOK p M`, any outputs `u` of HD4e's specialization
(`IsContextSpecialization`), and every composite `E`: `E` is R_c-shaped
(`composite_rcShaped_exhaustive_iff_contextOK`) and a member of `⊢ Γ^⊥, B` (IC6,
`arrowSequent_iff_exhaustiveAt`); its relation, `R_M ∘ R_p` (#503), is the ground split's
(`arrowRel_contextSpecialization_iff`); and so, both being R_c-shaped with a star, they are `≃_c`
(D1-b, `equivC_iff_arrowRel`). The ground split is a construction indexed by `V_Γ`, `E` an
execution of the cut: they are compared, not identified. -/
theorem composite_contextSpecialization_equivC (hg : κ g = some G) (ha : κ a = some A)
    (hb : κ b = some B) (hp : CaseArrow κ g a p) (hM : PerStarArrow κ a b M)
    (hMne : ∃ j, (M j).isSome = true) (hok : ContextOK κ g a b p M)
    {Δ : Term signature → SortCtx genSignature} {u : Term signature → Term signature}
    (hu : IsContextSpecialization κ g a b G p M Δ u) {E : RawConstellation signature}
    (hE : CompositeExecution a p M E) :
    RcShaped κ (arrowPlacement g b) E ∧ arrowSequent κ g b E ∧
      (∀ γ z, ArrowRel genSignature (arrowLocation κ g b) (rootSite 0) (rootSite 1) E γ z ↔
        ArrowRel genSignature (arrowLocation κ g b) (rootSite 0) (rootSite 1)
          (groundSplit (genValues G) u) γ z) ∧
      EquivC (arrowLocation κ g b) E (groundSplit (genValues G) u) := by
  obtain ⟨hErc, hEex⟩ :=
    (composite_rcShaped_exhaustive_iff_contextOK hg ha hb hp hM hMne hE).mpr hok
  have hrc := hp.1.toRcShaped
  obtain ⟨-, hErel, -⟩ := (composite_perStarArrows hg ha hb (perStarArrow_of_rcShaped hg hrc)
    (exists_occurs_of_rcShaped hrc) hM hMne).2 E hE
  have hrel : ∀ γ z, ArrowRel genSignature (arrowLocation κ g b) (rootSite 0) (rootSite 1) E γ z ↔
      ArrowRel genSignature (arrowLocation κ g b) (rootSite 0) (rootSite 1)
        (groundSplit (genValues G) u) γ z := fun γ z =>
    (hErel γ z).trans (arrowRel_contextSpecialization_iff hg ha hb hp hM.shape hok hu γ z).symm
  have hGS := rcShaped_contextSpecialization hg ha hb hM.shape hu
  exact ⟨hErc, (arrowSequent_iff_exhaustiveAt hg hb hErc).mpr hEex, hrel,
    (equivC_iff_arrowRel SortOracle.gen hg hb hErc hGS (exists_occurs_of_rcShaped hErc)
      (exists_occurs_of_rcShaped hGS)).mpr hrel⟩

/-- **HD4e's cut target, for every composite** (generated; ledger G1.comp, given S0.*, S1.wire,
L.hMGU; HD4e, l. 33; the reviews of #502 (item 6), #503 and #505 (P1)): for a case-defined
`p : Γ → A` and a per-star arrow `M : A → B` with a star, between generated types,
- *existence*: with principal unifiers, a composite of `p` then `M` exists (#503's
  `composite_perStarArrows`, at R00's relocations);
- for *every* composite `E`:
  - *the count*: at each pair `(γ, y)` of `R_p`, the occurrences of `E` that admit `γ` number `n`
    iff `M ⊎ [−i(y)]` has `n` anchored diagram classes, `|A_M(p(γ))| = |K_M(p(γ))|`
    (`composite_admitsInput_count`);
  - *the characterisation*: `E` is R_c-shaped and exhaustive iff `ContextOK p M`
    (`composite_rcShaped_exhaustive_iff_contextOK`).

`HMGU` is a hypothesis of existence only, kept apart, so that nothing holds by vacuity. The
comparison with #505's specialization is `composite_contextSpecialization_equivC`, a separate
theorem. Empty factors are #504's. -/
theorem contextComposition (hg : κ g = some G) (ha : κ a = some A) (hb : κ b = some B)
    (hp : CaseArrow κ g a p) (hM : PerStarArrow κ a b M) (hMne : ∃ j, (M j).isSome = true) :
    (HMGU → ∃ E, CompositeExecution a p M E) ∧
      ∀ E, CompositeExecution a p M E →
        (∀ γ y, ArrowRel genSignature (arrowLocation κ g a) (rootSite 0) (rootSite 1) p γ y →
          ∀ n, ClassCount (AdmitsInput genSignature (arrowLocation κ g b) (rootSite 0) E γ) Eq n ↔
            AnchoredClassCount (arrowLocation κ a b) (rootSite 0) M y n) ∧
        (RcShaped κ (arrowPlacement g b) E ∧
            ExhaustiveAt genSignature (arrowLocation κ g b) (rootSite 0) G E ↔
          ContextOK κ g a b p M) := by
  have hrc := hp.1.toRcShaped
  refine ⟨fun hMGU => ?_, fun E hE => ⟨fun γ y hpy n =>
      (composite_admitsInput_count hg ha hb hp hM hMne hE hpy n).2,
    composite_rcShaped_exhaustive_iff_contextOK hg ha hb hp hM hMne hE⟩⟩
  obtain ⟨E, hE⟩ := (composite_perStarArrows hg ha hb (perStarArrow_of_rcShaped hg hrc)
    (exists_occurs_of_rcShaped hrc) hM hMne).1 hMGU _ _ compositeRelocations_root
  exact ⟨E, _, _, compositeRelocations_root, hE⟩

end Characterisation

/-! ## The nonempty restriction

The review of #503: "Make explicit the nonempty-factor restriction; the output can be empty".
`M` is asked a star above: the per-star composition reads the cut union as a site chain, which has
no empty slot. Even so the composite can be empty, exactly when no pair is solvable; and with no
star in `M`, `ContextOK` fails. The composites of an empty factor are #504's. -/

section Nonempty

variable {κ : Nat → Option (CaseSort genSignature.Base)} {g a b : Nat}
  {G A B : CaseSort genSignature.Base} {p M : RawConstellation signature}

/-- **A composite of two per-star arrows with a star each has a star iff some pair is solvable**
(support; ledger S0.exec; the review of #503: "the output can be empty"): its occurrences correspond
to the solvable pairs (#503's bijection, `composite_perStarArrows`), for every composite. So the
factors' stars do not give the composite one: when no output of `p` meets a guard of `M`, every
composite is empty. -/
theorem composite_occurs_iff_solvablePair (hg : κ g = some G) (ha : κ a = some A)
    (hb : κ b = some B) (hp : PerStarArrow κ g a p) (hpne : ∃ k, (p k).isSome = true)
    (hM : PerStarArrow κ a b M) (hMne : ∃ j, (M j).isSome = true)
    {E : RawConstellation signature} (hE : CompositeExecution a p M E) :
    (∃ k, Occurs E k) ↔ ∃ k j, SolvablePair p M k j := by
  obtain ⟨-, -, pair, -, hsolv, -⟩ := (composite_perStarArrows hg ha hb hp hpne hM hMne).2 E hE
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨(pair ⟨k, hk⟩).1, (pair ⟨k, hk⟩).2, (hsolv _ _).mpr ⟨⟨k, hk⟩, rfl⟩⟩
  · rintro ⟨k, j, h⟩
    obtain ⟨o, -⟩ := (hsolv k j).mp h
    exact ⟨o.val, o.property⟩

/-- **With no star in `M`, `ContextOK p M` fails** (support; ledger S0.sequent; the review of #505:
"Use #504 for empty-factor cases"): a case-defined `p` relates some closed value of the inhabited
`Γ` to something (IC6: a member is exhaustive), and no star of an empty `M` admits it. So the
characterisation's restriction to an `M` with a star loses no case where `ContextOK` holds; the
composites of an empty factor are #504's cut discharge, not claimed here. -/
theorem not_contextOK_of_forall_not_occurs (hg : κ g = some G) (ha : κ a = some A)
    (hp : CaseArrow κ g a p) (hM₀ : ∀ j, ¬ Occurs M j) : ¬ ContextOK κ g a b p M := by
  intro hok
  have hrc := hp.1.toRcShaped
  obtain ⟨γ, hγ⟩ := sortInhabited_gen G
  obtain ⟨y, hpy⟩ := (exhaustiveAt_iff_arrowRel (arrowShape_of_rcShaped hg ha hrc)).mp
    ((arrowSequent_iff_exhaustiveAt hg ha hrc).mp hp.2) γ hγ
  obtain ⟨j, ⟨s, -, -, -, hs, -⟩, -⟩ := hok γ y hpy
  exact hM₀ j (by unfold Occurs; rw [hs]; rfl)

end Nonempty

end TranscendentalSyntax.MLL.CaseTyped
