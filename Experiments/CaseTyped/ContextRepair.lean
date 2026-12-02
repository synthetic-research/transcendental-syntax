import Experiments.CaseTyped.ArrowCategory
import Experiments.CaseTyped.ContextDeterminacy
import Experiments.CaseTyped.ContextProbe

/-!
# R_c⁺: the extensional repair of a context, apart from branch uniqueness

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module carries item 6 of the review of #516, "separate the
two repairs (HD4e/f, #510 P3)", on relative determinacy (`CaseTyped.ContextDeterminacy`, #516) and
the cut-level `ContextOK` theorem (`CaseTyped.ContextComposition`, #510). Its fixtures are in
`CaseTyped.ContextRepairCalibration`.

**What it defines.** *Reachable totality* (`ReachablyTotal p M`): for `p` at `Γ → A` and a candidate
`M` at `A → B`, every closed value `γ` of `Γ` has a reachable candidate output, some `y` and `z`
with `(γ, y)` in `R_p` and `(y, z)` in `R_M`. It reads the relations `R_p` and `R_M` only, as
`ReachablyFunctional` does, and it is defined apart from branch uniqueness: `ContextOK`, which
counts the stars of `M` that admit each reached input, implies it and is not implied by it.

**What it proves.** Between generated types, for a case-defined `p : Γ → A` unless said otherwise:
- *Reachable totality at the inputs that `p` reaches* (`reachablyTotal_iff_forall_reached`):
  `ReachablyTotal p M` iff `R_M` relates every `y` with `(γ, y)` in `R_p` to some output, `R_p`
  being total (IC6) and functional (`caseArrow_functional`). This is `ReachablyFunctional`'s
  formula with "at least one" for "at most one".
- *`ContextOK` gives it* (`reachablyTotal_of_contextOK`), for `M` with the arrow shape star by star:
  the one star that admits a reached input realises some output
  (`exists_starJointRel_of_admitsInput`). The converse fails: two stars admitting a reached input
  break `ContextOK` and keep reachable totality (the calibration's `M_a`).
- *It is the exhaustiveness of every composite* (`composite_exhaustiveAt_iff_reachablyTotal`): for
  a per-star arrow `M` at `A → B` with a star and every composite `E` of `p` then `M`
  (`CompositeExecution`, the cut at `A`), for every representative and principal solution that
  `IsExecution` admits, `E` is exhaustive at its source iff `ReachablyTotal p M`, `E` being a
  per-star arrow with relation `R_M ∘ R_p` (#503, `composite_perStarArrows`). No `ContextOK`: an
  exhaustive composite need not be R_c-shaped, so it need not be a member.
- *With reachable functionality, the composite's relation is a total function*
  (`composite_totalFunction_iff_reachable`): `R_E` is a total function on `V_Γ`
  (`ArrowRelTotalFunction`) iff `ReachablyTotal p M` and `ReachablyFunctional p M`
  (`composite_functional_iff_reachablyFunctional`, #516).
- *The extensional repair* (`exists_caseArrow_compositeRel_iff`): some case-defined arrow
  `f : Γ → B` has `R_f = R_M ∘ R_p` iff `ReachablyTotal p M` and `ReachablyFunctional p M`. This is
  an equality of relations. `ContextOK` is not a hypothesis, and nothing is asked of `M` but its
  relation.
- *By explicit ground-table realisation* (`caseArrow_groundSplit_reachable`,
  `exists_caseArrow_groundSplit_reachable`): for any map `u` of terms that sends each closed value
  of `Γ` to an output it reaches, #495's ground split over `V_Γ`, `groundSplit (genValues Γ) u`, is
  a case-defined arrow with relation `R_M ∘ R_p`, by #498's realisation of a function as a ground
  table (`caseArrow_groundSplit_values`); such a map exists by #498's finite choice
  (`exists_fun_of_forall_mem`). No second realisation is added.
- *The repaired arrow against the composites* (`composite_equivC_repair_iff_contextOK`): for a
  per-star arrow `M` with a star, every composite `E` and every case-defined `f` with
  `R_f = R_M ∘ R_p`, `R_E = R_f`, an equality of relations, whether or not `ContextOK` holds; and
  `E ≃_c f` iff `ContextOK p M`, by #516 (`composite_equivC_caseArrow_iff`) one way and #510 with
  D1-b the other. So where `ContextOK` fails the repaired arrow has the composites' relation and is
  `≃_c` to none of them.
- *The theorem, packaged* (`extensionalRepair`): with principal unifiers a composite exists; the
  repair's iff; and for every composite, exhaustiveness, functionality, and the comparison with
  every repaired arrow. `HMGU` is a hypothesis of the composite's existence only.
- *Without functionality, fibre by fibre* (`exists_member_compositeRel_iff`), for any `p` at
  `Γ → A` and any candidate `M`: some member of `⊢ Γ^⊥, B`, which is then R_c-shaped (D1-a), has
  `R_f = R_M ∘ R_p` iff at every closed value of `Γ` the fibre of `R_M ∘ R_p` is the instance set
  of one term of `T_B`, an element of DT's `Real⁺(B)`: D1-c for the members
  (`memberClasses_correspond`) read at the composite relation. So a total relation of a context
  need not have an R_c-shaped representative: a single pattern must realise each fibre. The
  calibration decides two contexts with a total, non-functional relation: one whose fibre is
  #495's anti-diagonal, which no R_c-shaped arrow realises, and one whose fibre a variable
  realises.
- *The observational readings* (`reachablyFunctional_iff_graphAnchored`,
  `reachablyTotal_iff_graphAnchored`, `contextObservations`), for a per-star arrow `M`:
  `ReachablyFunctional p M` iff at each closed value of `Γ` at most one distinct output has an
  anchored witness in HD4b's graph probes of `M` at the input that `p` reaches, and
  `ReachablyTotal p M` iff some output has one, through #510's bridge from an anchored graph
  diagram to `R_M` (`exists_graphAnchoredAt_iff_arrowRel`). The first counts distinct outputs, not
  witnesses: duplicates at one output are allowed. The second asks nothing of `p`. Stated beside
  #514's count of complete flat paths, which reads `ContextOK`; the criteria stay separate.

**Source contract.**
- The review of #516, item 6: "Next: separate the two repairs (HD4e/f, #510 P3). Define reachable
  totality (every closed source input has a reachable candidate output) independently of branch
  uniqueness, and prove that totality + ReachablyFunctional iff existence of a CaseArrow with the
  same composite RELATION, by explicit ground-table realization. This is an extensional repair, not
  EquivC to the raw composite when ContextOK fails (#516 now proves that impossible)"; "For
  nondeterministic fibres, separately test single-pattern realizability (anti-diagonal #495), and
  do not assume arbitrary total relations admit shaped representatives"; and "A further observation
  theorem could read reachable functionality via at-most-one distinct output z with an anchored
  graph witness (not at-most-one graph class: duplicates at the same z are allowed); combine with
  #514's flat input-path count. Keep both observational criteria separate, not PSh or a new pole".
- The review of #510, its P3: "extensional repair and HD4f. Failure of ContextOK does not preclude a
  shaped extensional representative. Characterize when the union of reachable fibres is realizable,
  and compare specialization/extensional repair with labelled bundles that retain histories. Do not
  conflate the two."
- The HD4 record, issuecomment-7327782545 (its body, line by line). HD4e, l. 31: "If context only
  covers reachable values with multiple occurrences that nevertheless give equal/realizable fibres,
  a separate extensional repair can exist even though ContextOK fails". HD4f, l. 37: "Relative
  branch uniqueness is stricter than extensional functionality … Do not conflate the two repairs".

**What is not claimed.**
- That an exhaustive composite is a member, R_c-shaped, or `≃_c` to anything: membership is
  `ContextOK` (#516, `composite_arrowSequent_iff_contextOK`).
- That the repaired arrow is `≃_c` or literally equal to a composite, or that a composite is a
  case-defined arrow: the repair is by relation. Nor that the repaired arrow is unique as a
  constellation: any two are `≃_c` (D1-b), and the ground table depends on the chosen map only
  through its values on `V_Γ`.
- That the repair is an operation on arrows that composes, a functor, or a quotient of the
  composites: it keeps no occurrence of the composite (the calibration).
- For nondeterministic fibres, a criterion on the stars of `M`: when the union of the instance sets
  of the stars that admit a reached input is itself one instance set is left open.
  `exists_member_compositeRel_iff` states the condition on the relation, and the calibration tests
  two fixtures. Nor that the members it gives compose: total relations with realisable fibres need
  not be closed under relational composition (`memberClasses_correspond`'s remark).
- That `ReachablyTotal` or `ReachablyFunctional` is a test, a pole, a typing judgement or an
  internal contextual judgement; dependent formation, comprehension, or descent of dependent types.
  No closure of C3 or B1.5.
- That an observational reading is `P_sh`, a test or a new pole: each is a statement about which
  diagrams of an existing probe exist. Nor a single flat probe for the outputs: the witnesses are
  graph probes of `M` at the reached input, and #514's flat probe with an output point added is
  not built.
- No definition of Gate 0 (`P_sh`, `RcShaped`, `H3_c`, `≃_c`, `IsExecution`, `CompositeExecution`),
  no `CaseArrow`, no `ContextOK`, no `ReachablyFunctional`, no target and no existing statement is
  changed.

**Choices made here.**
- *Reachable totality quantifies the closed values of `Γ`*, so it takes the sort `Γ` as an
  argument, as `ExhaustiveAt` and `ArrowRelTotalFunction` take theirs; `ReachablyFunctional`, which
  quantifies the pairs of `R_p`, takes none. For a case-defined `p` the two readings agree
  (`reachablyTotal_iff_forall_reached`).
- *Per execution*: each statement about a composite is about one composite, with every
  representative behind it, and the existence of a composite is a separate clause, under `HMGU`.
- *Hypotheses*: the setting is #516's, a case-defined `p` and a per-star arrow `M` with a star;
  a statement that reads the relations only asks nothing of `M`.
- *"A case-defined arrow with the composite relation"* is
  `∃ f, CaseArrow κ g b f ∧ ∀ γ z, R_f γ z ↔ ∃ y, R_p γ y ∧ R_M y z`, the relation `R_M ∘ R_p`
  written out, as #516 writes a composite's.
- *The ground table* is `CaseTyped.Realisation`'s `groundSplit` over `genValues Γ`, with a map of
  terms for its outputs, as `CaseTyped.ArrowCategory` realises a function (#498): `Γ`'s closed
  values in `genValues`' order, one closed star each.
- *"An anchored graph witness"* at `(y, z)` is a correct saturated diagram of
  `M ⊎ ([−i(y)] ⊎ [+o(z)])` anchored at both probes through a star of `M`
  (`LinkDiagram.GraphAnchoredAt`), the review's "anchored graph witness". The input `y` is one
  that `p` relates to `γ`, read off `R_p`, as `ContextOK` reads it.

**Choice.** `Classical.choice` is used by `reachablyTotal_iff_forall_reached` and
`reachablyTotal_of_contextOK`, through IC6 (the totality of `R_p`); by
`composite_exhaustiveAt_iff_reachablyTotal`, `composite_totalFunction_iff_reachable`,
`composite_equivC_repair_iff_contextOK` and `extensionalRepair`, through `CaseTyped.Composition`
(`composite_perStarArrows`), #510, #516 and D1-b; and by `caseArrow_groundSplit_reachable`,
`exists_caseArrow_groundSplit_reachable` and `exists_caseArrow_compositeRel_iff`, through IC6 (the
ground table's membership, and `R_f`'s totality) and #498's finite choice of the table's outputs;
by `exists_member_compositeRel_iff`, through D1-a, IC6 and D1-c's realisation
(`memberClasses_correspond`); and by `contextObservations`, through #514's flat probe. The rest use
none: `ReachablyTotal`, and the two readings by graph probes,
`reachablyFunctional_iff_graphAnchored` and `reachablyTotal_iff_graphAnchored`.

**Ledger** (plan §4). Scope: base. Generated here: `composite_exhaustiveAt_iff_reachablyTotal` and
`composite_totalFunction_iff_reachable` (G1.comp, given S0.*, S1.wire);
`caseArrow_groundSplit_reachable`, `exists_caseArrow_groundSplit_reachable` and
`exists_caseArrow_compositeRel_iff` (G1.cmor, given S0.*); `composite_equivC_repair_iff_contextOK`
(G1.D4, given S0.*, S1.wire); `extensionalRepair` (G1.D4, given S0.*, S1.wire, L.hMGU);
`exists_member_compositeRel_iff`, `reachablyFunctional_iff_graphAnchored` and
`reachablyTotal_iff_graphAnchored` (G1.rel, given S0.*); and `contextObservations` (G1.rel, given
S0.*, S1.wire); with the HD4 record. Support: `ReachablyTotal`,
`reachablyTotal_iff_forall_reached` and `reachablyTotal_of_contextOK` (S0.sequent, with the HD4
record). Supplied here: nothing.

**Imports.** `CaseTyped.ContextDeterminacy`, for #516 (`ReachablyFunctional`,
`composite_functional_iff_reachablyFunctional`, `composite_equivC_caseArrow_iff`);
`CaseTyped.ArrowCategory`, for #498's realisation of a function as a ground table
(`caseArrow_groundSplit_values`, `exists_fun_of_forall_mem`, `caseArrow_arrowTyping_iff`,
`arrowLocation_arrowTyping`); `CaseTyped.ContextProbe`, for #514's flat probe
(`FlatAnchoredClassCount`, `contextOK_iff_flatAnchoredClassCount`). Through them
`CaseTyped.ContextComposition` (#510: `composite_rcShaped_exhaustive_iff_contextOK`,
`contextComposition`), `CaseTyped.ContextSpecialization` (`ContextOK`), `CaseTyped.AnchoredProbes`
(`exists_starJointRel_of_admitsInput`, `LinkDiagram.GraphAnchoredAt`,
`exists_graphAnchoredAt_iff_arrowRel`), `CaseTyped.Composition` (`composite_perStarArrows`),
`CaseTyped.Members` (`memberClasses_correspond`, `rcShaped_of_arrowSequent`),
`CaseTyped.Realisation` (`groundSplit`, `RealPlusPartialMap`), `CaseTyped.CoPoints` (`genValue`,
`isValue_genValue`), `CaseTyped.DeterminacyCriterion` (`caseArrow_functional`,
`arrowSequent_iff_exhaustiveAt`, `ArrowRelTotalFunction`), `CaseTyped.JointRelations`
(`jointRel_singleton_iff`), `CaseTyped.ArrowRelations` (D1-b's `equivC_iff_arrowRel`,
`isValue_of_arrowRel`, `exhaustiveAt_iff_arrowRel`), `CaseTyped.PointBiorthogonals` (`genValues`,
`mem_genValues_iff`), `CaseTyped.InternalCompleteness` (`exists_occurs_of_rcShaped`) and
`CaseTyped.ArrowPlacement` (`perStarArrow_of_rcShaped`, `arrowShape_of_rcShaped`). It imports no
calibration module; `CaseTyped.ContextRepairCalibration` imports it, and no other module does.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

/-! ## Reachable totality -/

section Reach

variable {S : SortSignature}

/-- **Every closed input of `Γ` has a reachable candidate output** (support; ledger S0.sequent; the
review of #516, item 6: "Define reachable totality (every closed source input has a reachable
candidate output) independently of branch uniqueness"; HD4e, issuecomment-7327782545, l. 31). For
`p` at `Γ → A`, at the arrows' placement `arrowLocation κ g a`, and a candidate `M` at `A → B`, at
`arrowLocation κ a b`: every closed value `γ` of `Γ` has some `y` and `z` with `(γ, y)` in `R_p` and
`(y, z)` in `R_M` (`ArrowRel`). It reads the relations only, as `ReachablyFunctional` does, and not
the stars of `M`: whether one star or several admit `y` is `ContextOK`'s count, which it does not
make. Alone it permits several outputs, and `ReachablyFunctional` alone permits none. For a
case-defined `p` it is `ReachablyFunctional`'s formula with "at least one" for "at most one"
(`reachablyTotal_iff_forall_reached`), and the two together say that `R_M ∘ R_p` is a total
function on `V_Γ`. -/
def ReachablyTotal (κ : Nat → Option (CaseSort S.Base)) (g a b : Nat) (G : CaseSort S.Base)
    (p M : RawConstellation signature) : Prop :=
  ∀ γ, IsValue S G γ → ∃ y z, ArrowRel S (arrowLocation κ g a) (rootSite 0) (rootSite 1) p γ y ∧
    ArrowRel S (arrowLocation κ a b) (rootSite 0) (rootSite 1) M y z

end Reach

section Totality

variable {κ : Nat → Option (CaseSort genSignature.Base)} {g a b : Nat}
  {G A B : CaseSort genSignature.Base} {p M : RawConstellation signature}

/-- **Reachable totality, at the inputs that `p` reaches** (support; ledger S0.sequent): for a
case-defined `p : Γ → A`, `ReachablyTotal p M` iff at every pair `(γ, y)` of `R_p`, `R_M` relates
`y` to at least one output. (⇒) the `y'` that a closed `γ` reaches is `y`, `R_p` being functional
(`caseArrow_functional`). (⇐) every closed `γ` reaches some `y`, `R_p` being total (a member is
exhaustive, IC6). So it is `ReachablyFunctional`'s formula with "at least one" for "at most one",
and both read `M` at `p`'s image only. -/
theorem reachablyTotal_iff_forall_reached (hg : κ g = some G) (ha : κ a = some A)
    (hp : CaseArrow κ g a p) :
    ReachablyTotal κ g a b G p M ↔
      ∀ γ y, ArrowRel genSignature (arrowLocation κ g a) (rootSite 0) (rootSite 1) p γ y →
        ∃ z, ArrowRel genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) M y z := by
  have hrc := hp.1.toRcShaped
  have hfun := (caseArrow_functional hg ha hp).2.2
  constructor
  · intro h γ y hpy
    obtain ⟨y', z, hpy', hz⟩ := h γ (isValue_of_arrowRel (arrowLocation_sortAt_input.trans hg)
      (arrowLocation_sortAt_output.trans ha) hpy).1
    rw [hfun γ y' y hpy' hpy] at hz
    exact ⟨z, hz⟩
  · intro h γ hγ
    obtain ⟨y, hpy⟩ := (exhaustiveAt_iff_arrowRel (arrowShape_of_rcShaped hg ha hrc)).mp
      ((arrowSequent_iff_exhaustiveAt hg ha hrc).mp hp.2) γ hγ
    obtain ⟨z, hz⟩ := h γ y hpy
    exact ⟨y, z, hpy, hz⟩

/-- **`ContextOK` gives reachable totality** (support; ledger S0.sequent; HD4f,
issuecomment-7327782545, l. 37: "Relative branch uniqueness is stricter than extensional
functionality"): for a case-defined `p : Γ → A` and a candidate `M` with the arrow shape star by
star, the one star of `M` that admits a reached input `y` realises some output there
(`exists_starJointRel_of_admitsInput`), a pair of `R_M` (`jointRel_singleton_iff`). The converse
fails: with two stars admitting a reached input, `ContextOK` fails and reachable totality holds
(the calibration's `M_a`). -/
theorem reachablyTotal_of_contextOK (hg : κ g = some G) (ha : κ a = some A)
    (hp : CaseArrow κ g a p) (hM : ArrowShape (rootSite 0) (rootSite 1) M)
    (hok : ContextOK κ g a b p M) : ReachablyTotal κ g a b G p M := by
  refine (reachablyTotal_iff_forall_reached hg ha hp).mpr fun γ y hpy => ?_
  obtain ⟨k, hk, -⟩ := hok γ y hpy
  obtain ⟨s, z, hs, hsj⟩ := exists_starJointRel_of_admitsInput hM hk
  exact ⟨z, (jointRel_singleton_iff hM (pairValues y z)).mp ⟨k, s, hs, hsj⟩⟩

/-- **A composite is exhaustive iff the context is reachably total** (generated; ledger G1.comp,
given S0.*, S1.wire; the review of #516, item 6: "every closed source input has a reachable
candidate output"): for a case-defined `p : Γ → A`, a per-star arrow `M : A → B` with a star, and
every composite `E` (the cut at `A`), `E` is exhaustive at its source `Γ` iff `ReachablyTotal p M`.
`E` is a per-star arrow, so it is exhaustive iff its relation is total
(`exhaustiveAt_iff_arrowRel`), and its relation is `R_M ∘ R_p` (#503, `composite_perStarArrows`).
No `ContextOK`: an exhaustive composite need not be R_c-shaped, and it is a member only under
`ContextOK` (#516, `composite_arrowSequent_iff_contextOK`). -/
theorem composite_exhaustiveAt_iff_reachablyTotal (hg : κ g = some G) (ha : κ a = some A)
    (hb : κ b = some B) (hp : CaseArrow κ g a p) (hM : PerStarArrow κ a b M)
    (hMne : ∃ j, (M j).isSome = true) {E : RawConstellation signature}
    (hE : CompositeExecution a p M E) :
    ExhaustiveAt genSignature (arrowLocation κ g b) (rootSite 0) G E ↔
      ReachablyTotal κ g a b G p M := by
  have hrc := hp.1.toRcShaped
  obtain ⟨hEp, hErel, -⟩ := (composite_perStarArrows hg ha hb (perStarArrow_of_rcShaped hg hrc)
    (exists_occurs_of_rcShaped hrc) hM hMne).2 E hE
  rw [exhaustiveAt_iff_arrowRel hEp.shape]
  exact forall_congr' fun γ => imp_congr_right fun _ =>
    ⟨fun ⟨z, hz⟩ => let ⟨y, hpy, hyz⟩ := (hErel γ z).mp hz; ⟨y, z, hpy, hyz⟩,
      fun ⟨y, z, hpy, hyz⟩ => ⟨z, (hErel γ z).mpr ⟨y, hpy, hyz⟩⟩⟩

/-- **A composite's relation is a total function iff the context is reachably total and reachably
functional** (generated; ledger G1.comp, given S0.*, S1.wire; the review of #516, item 6: "totality
+ ReachablyFunctional"): for a case-defined `p : Γ → A`, a per-star arrow `M : A → B` with a star,
and every composite `E`, `R_E` is a total function on `V_Γ` (`ArrowRelTotalFunction`) iff
`ReachablyTotal p M` and `ReachablyFunctional p M`: total iff exhaustive iff reachably total
(`composite_exhaustiveAt_iff_reachablyTotal`), and functional iff reachably functional (#516,
`composite_functional_iff_reachablyFunctional`). It reads the relation `R_E` only: a composite
with a total functional relation is still `≃_c` to a case-defined arrow only under `ContextOK`
(#516, `composite_equivC_caseArrow_iff`). -/
theorem composite_totalFunction_iff_reachable (hg : κ g = some G) (ha : κ a = some A)
    (hb : κ b = some B) (hp : CaseArrow κ g a p) (hM : PerStarArrow κ a b M)
    (hMne : ∃ j, (M j).isSome = true) {E : RawConstellation signature}
    (hE : CompositeExecution a p M E) :
    ArrowRelTotalFunction genSignature (arrowLocation κ g b) (rootSite 0) (rootSite 1) G E ↔
      ReachablyTotal κ g a b G p M ∧ ReachablyFunctional κ g a b p M := by
  have hrc := hp.1.toRcShaped
  obtain ⟨hEp, -⟩ := (composite_perStarArrows hg ha hb (perStarArrow_of_rcShaped hg hrc)
    (exists_occurs_of_rcShaped hrc) hM hMne).2 E hE
  exact and_congr ((exhaustiveAt_iff_arrowRel hEp.shape).symm.trans
      (composite_exhaustiveAt_iff_reachablyTotal hg ha hb hp hM hMne hE))
    (composite_functional_iff_reachablyFunctional hg ha hb hp hM hMne hE)

end Totality

/-! ## The extensional repair: a case-defined arrow with the composite relation

The review of #516, item 6: "prove that totality + ReachablyFunctional iff existence of a CaseArrow
with the same composite RELATION, by explicit ground-table realization. This is an extensional
repair, not EquivC to the raw composite when ContextOK fails". The ground table is #495's ground
split over `V_Γ` with closed outputs, which #498 proves a case-defined arrow
(`caseArrow_groundSplit_values`); no second realisation is built. The first three statements read
the relations `R_p` and `R_M` only, so they ask nothing of `M`. -/

section Repair

variable {κ : Nat → Option (CaseSort genSignature.Base)} {g a b : Nat}
  {G A B : CaseSort genSignature.Base} {p M : RawConstellation signature}

/-- **The ground table of a choice of reachable outputs is a case-defined arrow with the composite
relation** (generated; ledger G1.cmor, given S0.*; the review of #516, item 6: "by explicit
ground-table realization"; TFb report l. 127, "every function is a ground split"): for a
case-defined `p : Γ → A`, a candidate `M` at `A → B` that is reachably functional, and a map `u` of
terms that sends each closed value `γ` of `Γ` to an output that `γ` reaches (`(γ, y)` in `R_p` and
`(y, u γ)` in `R_M`, for some `y`), the ground split `{[+i(γ), −o(u γ)] : γ ∈ V_Γ}`
(`groundSplit (genValues Γ) u`) is a case-defined arrow `Γ → B`, and its relation is `R_M ∘ R_p`.
This is an equality of relations. The table is #498's (`caseArrow_groundSplit_values`): each `u γ`
is a closed value of `B` (`isValue_of_arrowRel`), so the split is R_c-shaped, determinate and
exhaustive; it relates `γ` to `u γ` alone, which is the one output that `γ` reaches, `R_p` being
functional (`caseArrow_functional`) and `M` reachably functional. Nothing is asked of `M` but its
relation: no arrow shape, typing, finite support, star or `ContextOK`. -/
theorem caseArrow_groundSplit_reachable (hg : κ g = some G) (ha : κ a = some A)
    (hb : κ b = some B) (hp : CaseArrow κ g a p) (hrf : ReachablyFunctional κ g a b p M)
    {u : Term signature → Term signature}
    (hu : ∀ γ, IsValue genSignature G γ → ∃ y,
      ArrowRel genSignature (arrowLocation κ g a) (rootSite 0) (rootSite 1) p γ y ∧
        ArrowRel genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) M y (u γ)) :
    CaseArrow κ g b (groundSplit (genValues G) u) ∧
      ∀ γ z, ArrowRel genSignature (arrowLocation κ g b) (rootSite 0) (rootSite 1)
          (groundSplit (genValues G) u) γ z ↔
        ∃ y, ArrowRel genSignature (arrowLocation κ g a) (rootSite 0) (rootSite 1) p γ y ∧
          ArrowRel genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) M y z := by
  have hfun := (caseArrow_functional hg ha hp).2.2
  obtain ⟨hcase, hrel⟩ := caseArrow_groundSplit_values (A := G) (B := B) (u := u) fun γ hγ =>
    let ⟨_, _, hyz⟩ := hu γ hγ
    (isValue_of_arrowRel (arrowLocation_sortAt_input.trans ha)
      (arrowLocation_sortAt_output.trans hb) hyz).2
  rw [← arrowLocation_arrowTyping hg hb] at hrel
  refine ⟨(caseArrow_arrowTyping_iff hg hb).mpr hcase, fun γ z => (hrel γ z).trans ⟨?_, ?_⟩⟩
  · rintro ⟨hγ, rfl⟩
    exact hu γ hγ
  · rintro ⟨y, hpy, hyz⟩
    have hγ := (isValue_of_arrowRel (arrowLocation_sortAt_input.trans hg)
      (arrowLocation_sortAt_output.trans ha) hpy).1
    obtain ⟨y', hpy', hyu⟩ := hu γ hγ
    rw [hfun γ y' y hpy' hpy] at hyu
    exact ⟨hγ, hrf γ y z (u γ) hpy hyz hyu⟩

/-- **A reachably total, reachably functional context has a ground table** (generated; ledger
G1.cmor, given S0.*; the review of #516, item 6): for a case-defined `p : Γ → A` and a candidate `M`
at `A → B` with `ReachablyTotal p M` and `ReachablyFunctional p M`, some map `u` of terms sends
each closed value of `Γ` to an output it reaches, and its ground split over `V_Γ` is a case-defined
arrow with relation `R_M ∘ R_p` (`caseArrow_groundSplit_reachable`). The map is read off the
relation by #498's finite choice over `genValues Γ` (`exists_fun_of_forall_mem`): the library's
terms have no decidable equality, so this uses `Classical.choice`. -/
theorem exists_caseArrow_groundSplit_reachable (hg : κ g = some G) (ha : κ a = some A)
    (hb : κ b = some B) (hp : CaseArrow κ g a p) (hrt : ReachablyTotal κ g a b G p M)
    (hrf : ReachablyFunctional κ g a b p M) :
    ∃ u : Term signature → Term signature,
      (∀ γ, IsValue genSignature G γ → ∃ y,
        ArrowRel genSignature (arrowLocation κ g a) (rootSite 0) (rootSite 1) p γ y ∧
          ArrowRel genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) M y (u γ)) ∧
      CaseArrow κ g b (groundSplit (genValues G) u) ∧
      ∀ γ z, ArrowRel genSignature (arrowLocation κ g b) (rootSite 0) (rootSite 1)
          (groundSplit (genValues G) u) γ z ↔
        ∃ y, ArrowRel genSignature (arrowLocation κ g a) (rootSite 0) (rootSite 1) p γ y ∧
          ArrowRel genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) M y z := by
  obtain ⟨u, hu⟩ := exists_fun_of_forall_mem (l := genValues G)
    (P := fun γ z => ∃ y,
      ArrowRel genSignature (arrowLocation κ g a) (rootSite 0) (rootSite 1) p γ y ∧
        ArrowRel genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) M y z)
    fun γ hγ => let ⟨y, z, hpy, hyz⟩ := hrt γ (mem_genValues_iff.mp hγ); ⟨z, y, hpy, hyz⟩
  have hu' : ∀ γ, IsValue genSignature G γ → ∃ y,
      ArrowRel genSignature (arrowLocation κ g a) (rootSite 0) (rootSite 1) p γ y ∧
        ArrowRel genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) M y (u γ) :=
    fun γ hγ => hu γ (mem_genValues_iff.mpr hγ)
  exact ⟨u, hu', caseArrow_groundSplit_reachable hg ha hb hp hrf hu'⟩

/-- **The extensional repair: a case-defined arrow has the composite relation iff the context is
reachably total and reachably functional** (generated; ledger G1.cmor, given S0.*; the review of
#516, item 6: "prove that totality + ReachablyFunctional iff existence of a CaseArrow with the same
composite RELATION, by explicit ground-table realization"; the review of #510, P3; HD4e, l. 31: "a
separate extensional repair can exist even though ContextOK fails"): for a case-defined
`p : Γ → A` between generated types and a candidate `M` at `A → B`, some case-defined arrow
`f : Γ → B` has `R_f = R_M ∘ R_p` iff `ReachablyTotal p M` and `ReachablyFunctional p M`.
- (⇒) `R_f` is total, a member being exhaustive (IC6), and functional (`caseArrow_functional`).
- (⇐) the ground table of the function (`exists_caseArrow_groundSplit_reachable`).

The equality is of relations. `ContextOK` is not a hypothesis, and nothing is asked of `M`: the
statement reads `R_M` only. It is not `≃_c` to a composite: for a per-star `M` with a star, the
arrow `f` is `≃_c` to a composite of `p` then `M` only where `ContextOK p M` holds as well
(`composite_equivC_repair_iff_contextOK`, from #516). -/
theorem exists_caseArrow_compositeRel_iff (hg : κ g = some G) (ha : κ a = some A)
    (hb : κ b = some B) (hp : CaseArrow κ g a p) :
    (∃ f, CaseArrow κ g b f ∧
        ∀ γ z, ArrowRel genSignature (arrowLocation κ g b) (rootSite 0) (rootSite 1) f γ z ↔
          ∃ y, ArrowRel genSignature (arrowLocation κ g a) (rootSite 0) (rootSite 1) p γ y ∧
            ArrowRel genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) M y z) ↔
      ReachablyTotal κ g a b G p M ∧ ReachablyFunctional κ g a b p M := by
  constructor
  · rintro ⟨f, hf, hrel⟩
    have hfrc := hf.1.toRcShaped
    refine ⟨fun γ hγ => ?_, fun γ y z z' hpy hz hz' =>
      (caseArrow_functional hg hb hf).2.2 γ z z' ((hrel γ z).mpr ⟨y, hpy, hz⟩)
        ((hrel γ z').mpr ⟨y, hpy, hz'⟩)⟩
    obtain ⟨z, hz⟩ := (exhaustiveAt_iff_arrowRel (arrowShape_of_rcShaped hg hb hfrc)).mp
      ((arrowSequent_iff_exhaustiveAt hg hb hfrc).mp hf.2) γ hγ
    obtain ⟨y, hpy, hyz⟩ := (hrel γ z).mp hz
    exact ⟨y, z, hpy, hyz⟩
  · rintro ⟨hrt, hrf⟩
    obtain ⟨u, -, hcase, hrel⟩ := exists_caseArrow_groundSplit_reachable hg ha hb hp hrt hrf
    exact ⟨_, hcase, hrel⟩

/-- **The repaired arrow against a composite: one relation always, `≃_c` iff `ContextOK`**
(generated; ledger G1.D4, given S0.*, S1.wire; the review of #516, item 6: "This is an extensional
repair, not EquivC to the raw composite when ContextOK fails (#516 now proves that impossible)"):
for a case-defined `p : Γ → A`, a per-star arrow `M : A → B` with a star, every composite `E` of
`p` then `M`, and every case-defined arrow `f : Γ → B` with `R_f = R_M ∘ R_p`:
- *equality of relations*: `R_E = R_f`, whether or not `ContextOK` holds, `R_E` being `R_M ∘ R_p`
  (#503, `composite_perStarArrows`);
- *`≃_c`*: `E ≃_c f` iff `ContextOK p M`. (⇒) a composite `≃_c` to a case-defined arrow forces
  `ContextOK` (#516, `composite_equivC_caseArrow_iff`). (⇐) under `ContextOK` the composite is
  R_c-shaped (#510), so D1-b reads `≃_c` off the relations (`equivC_iff_arrowRel`).

So the repair is by relation: where `ContextOK` fails, `f` and `E` have one relation and are not
`≃_c`. No literal equality is claimed in either case. -/
theorem composite_equivC_repair_iff_contextOK (hg : κ g = some G) (ha : κ a = some A)
    (hb : κ b = some B) (hp : CaseArrow κ g a p) (hM : PerStarArrow κ a b M)
    (hMne : ∃ j, (M j).isSome = true) {E : RawConstellation signature}
    (hE : CompositeExecution a p M E) {f : RawConstellation signature}
    (hf : CaseArrow κ g b f)
    (hrel : ∀ γ z, ArrowRel genSignature (arrowLocation κ g b) (rootSite 0) (rootSite 1) f γ z ↔
      ∃ y, ArrowRel genSignature (arrowLocation κ g a) (rootSite 0) (rootSite 1) p γ y ∧
        ArrowRel genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) M y z) :
    (∀ γ z, ArrowRel genSignature (arrowLocation κ g b) (rootSite 0) (rootSite 1) E γ z ↔
        ArrowRel genSignature (arrowLocation κ g b) (rootSite 0) (rootSite 1) f γ z) ∧
      (EquivC (arrowLocation κ g b) E f ↔ ContextOK κ g a b p M) := by
  have hrc := hp.1.toRcShaped
  obtain ⟨-, hErel, -⟩ := (composite_perStarArrows hg ha hb (perStarArrow_of_rcShaped hg hrc)
    (exists_occurs_of_rcShaped hrc) hM hMne).2 E hE
  have hEf : ∀ γ z, ArrowRel genSignature (arrowLocation κ g b) (rootSite 0) (rootSite 1) E γ z ↔
      ArrowRel genSignature (arrowLocation κ g b) (rootSite 0) (rootSite 1) f γ z :=
    fun γ z => (hErel γ z).trans (hrel γ z).symm
  refine ⟨hEf, fun h =>
    ((composite_equivC_caseArrow_iff hg ha hb hp hM hMne hE).mp ⟨f, hf, h⟩).1, fun hok => ?_⟩
  obtain ⟨hErc, -⟩ :=
    (composite_rcShaped_exhaustive_iff_contextOK hg ha hb hp hM hMne hE).mpr hok
  exact (equivC_iff_arrowRel SortOracle.gen hg hb hErc hf.1.toRcShaped
    (exists_occurs_of_rcShaped hErc) (exists_occurs_of_rcShaped hf.1.toRcShaped)).mpr hEf

/-- **The extensional repair, for every composite** (generated; ledger G1.D4, given S0.*, S1.wire,
L.hMGU; the review of #516, item 6; the review of #510, P3; HD4e, l. 31; HD4f, l. 37: "Do not
conflate the two repairs"): for a case-defined `p : Γ → A` and a per-star arrow `M : A → B` with a
star, between generated types,
- *existence of a composite*: with principal unifiers, a composite of `p` then `M` exists (#510's
  `contextComposition`);
- *the repair*: some case-defined arrow `f : Γ → B` has `R_f = R_M ∘ R_p` iff `ReachablyTotal p M`
  and `ReachablyFunctional p M` (`exists_caseArrow_compositeRel_iff`); `ContextOK` is not asked;
- for *every* composite `E`:
  - `E` is exhaustive iff `ReachablyTotal p M`, and `R_E` is functional iff
    `ReachablyFunctional p M` (`composite_exhaustiveAt_iff_reachablyTotal`, and #516's
    `composite_functional_iff_reachablyFunctional`);
  - for every such `f`, `R_E = R_f`, an equality of relations, and `E ≃_c f` iff `ContextOK p M`
    (`composite_equivC_repair_iff_contextOK`).

`HMGU` is a hypothesis of the composite's existence only, kept apart, so that nothing holds by
vacuity; the repaired arrow needs none. Two repairs, kept apart: under `ContextOK`, HD4e's
specialization and #516's normal form are `≃_c` to the composite; without it, the repaired arrow
has the composite's relation and nothing more. -/
theorem extensionalRepair (hg : κ g = some G) (ha : κ a = some A) (hb : κ b = some B)
    (hp : CaseArrow κ g a p) (hM : PerStarArrow κ a b M) (hMne : ∃ j, (M j).isSome = true) :
    (HMGU → ∃ E, CompositeExecution a p M E) ∧
      ((∃ f, CaseArrow κ g b f ∧
          ∀ γ z, ArrowRel genSignature (arrowLocation κ g b) (rootSite 0) (rootSite 1) f γ z ↔
            ∃ y, ArrowRel genSignature (arrowLocation κ g a) (rootSite 0) (rootSite 1) p γ y ∧
              ArrowRel genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) M y z) ↔
        ReachablyTotal κ g a b G p M ∧ ReachablyFunctional κ g a b p M) ∧
      ∀ E, CompositeExecution a p M E →
        (ExhaustiveAt genSignature (arrowLocation κ g b) (rootSite 0) G E ↔
          ReachablyTotal κ g a b G p M) ∧
        ((∀ γ z z',
            ArrowRel genSignature (arrowLocation κ g b) (rootSite 0) (rootSite 1) E γ z →
            ArrowRel genSignature (arrowLocation κ g b) (rootSite 0) (rootSite 1) E γ z' →
              z = z') ↔ ReachablyFunctional κ g a b p M) ∧
        ∀ f, CaseArrow κ g b f →
          (∀ γ z, ArrowRel genSignature (arrowLocation κ g b) (rootSite 0) (rootSite 1) f γ z ↔
            ∃ y, ArrowRel genSignature (arrowLocation κ g a) (rootSite 0) (rootSite 1) p γ y ∧
              ArrowRel genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) M y z) →
          (∀ γ z, ArrowRel genSignature (arrowLocation κ g b) (rootSite 0) (rootSite 1) E γ z ↔
            ArrowRel genSignature (arrowLocation κ g b) (rootSite 0) (rootSite 1) f γ z) ∧
          (EquivC (arrowLocation κ g b) E f ↔ ContextOK κ g a b p M) :=
  ⟨(contextComposition hg ha hb hp hM hMne).1, exists_caseArrow_compositeRel_iff hg ha hb hp,
    fun _ hE => ⟨composite_exhaustiveAt_iff_reachablyTotal hg ha hb hp hM hMne hE,
      composite_functional_iff_reachablyFunctional hg ha hb hp hM hMne hE, fun _ hf hrel =>
        composite_equivC_repair_iff_contextOK hg ha hb hp hM hMne hE hf hrel⟩⟩

end Repair

/-! ## Without functionality: a member with the composite relation, fibre by fibre

The review of #516, item 6: "For nondeterministic fibres, separately test single-pattern
realizability (anti-diagonal #495), and do not assume arbitrary total relations admit shaped
representatives". A total relation need not be the relation of an R_c-shaped arrow: each fibre of
such an arrow is the instance set of one term (D1-c's first half), and not every nonempty set of
closed values is one (#495's anti-diagonal). What decides it is stated here, from D1-a and D1-c;
the calibration tests it on a fibre that is realisable and on one that is not. -/

section Fibres

variable {κ : Nat → Option (CaseSort genSignature.Base)} {g a b : Nat}
  {G A B : CaseSort genSignature.Base} {p M : RawConstellation signature}

/-- **A member has the composite relation iff a single pattern realises each of its fibres**
(generated; ledger G1.rel, given S0.*; the review of #510, P3: "Characterize when the union of
reachable fibres is realizable"; the review of #516, item 6: "do not assume arbitrary total
relations admit shaped representatives"; DT report §1.5, ll. 221–223, Corollary D1-c): between
generated types, for `p` at `Γ → A` and a candidate `M` at `A → B`, some member `f` of `⊢ Γ^⊥, B`,
which is then R_c-shaped (D1-a), has `R_f = R_M ∘ R_p` iff at every closed value `γ` of `Γ` the
fibre `{z | ∃ y, R_p γ y ∧ R_M y z}` is the instance set of one term of `T_B`, an element of DT's
`Real⁺(B)`. This is an equality of relations, and D1-c for the members
(`memberClasses_correspond`) read at the relation `R_M ∘ R_p`:
- (⇒) a member is exhaustive and R_c-shaped, so each fibre of its relation at a closed input is an
  instance set (`realPlusPartialMap_arrowRel`);
- (⇐) the fibres being instance sets, the relation is a total map `V_Γ → Real⁺(B)`, an instance
  set of a term of a generated type being nonempty (`genValue`), and a ground split with one
  pattern per closed input realises it.

The condition is on the relation, not on the stars of `M`: nothing is asked of `p` or `M`. Reachable
totality is part of it, a realisable set being nonempty. For a case-defined `p`, reachable totality
and reachable functionality together make each fibre exactly one closed value, its own pattern:
functionality alone gives at most one, and the fibre may be empty. The member can then be taken
case-defined (`exists_caseArrow_compositeRel_iff`); and under `ContextOK`, for `M` with the arrow
shape star by star, the condition holds, by HD4e's specialization (`contextSpecialization`).
Without `ContextOK` it can hold or fail (the calibration). Not claimed: a criterion on the stars of
`M` for the union of the fibres of the stars that admit a reached input to be one instance set;
that the member is `≃_c` to a composite, which it is only under `ContextOK`; or that such members
compose. -/
theorem exists_member_compositeRel_iff (hg : κ g = some G) (ha : κ a = some A)
    (hb : κ b = some B) :
    (∃ f, RcShaped κ (arrowPlacement g b) f ∧ arrowSequent κ g b f ∧
        ∀ γ z, ArrowRel genSignature (arrowLocation κ g b) (rootSite 0) (rootSite 1) f γ z ↔
          ∃ y, ArrowRel genSignature (arrowLocation κ g a) (rootSite 0) (rootSite 1) p γ y ∧
            ArrowRel genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) M y z) ↔
      ∀ γ, IsValue genSignature G γ → ∃ (Δ : SortCtx genSignature) (u : Term signature),
        InT genSignature Δ B u ∧
          ∀ z, (∃ y, ArrowRel genSignature (arrowLocation κ g a) (rootSite 0) (rootSite 1) p γ y ∧
              ArrowRel genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) M y z) ↔
            InstanceSet genSignature Δ u z := by
  obtain ⟨h₁, h₂, -⟩ := memberClasses_correspond (κ := κ) hg hb
  constructor
  · rintro ⟨f, -, hmem, hrel⟩ γ hγ
    obtain ⟨hR, htot⟩ := h₁ f hmem
    obtain ⟨z₀, hz₀⟩ := htot γ hγ
    obtain ⟨-, Δ, u, hu, hfib⟩ := hR γ z₀ hz₀
    exact ⟨Δ, u, hu, fun z => (hrel γ z).symm.trans (hfib z)⟩
  · intro h
    have hR : RealPlusPartialMap genSignature G B fun γ z => ∃ y,
        ArrowRel genSignature (arrowLocation κ g a) (rootSite 0) (rootSite 1) p γ y ∧
          ArrowRel genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) M y z := by
      rintro γ z₀ ⟨y, hpy, -⟩
      have hγ := (isValue_of_arrowRel (arrowLocation_sortAt_input.trans hg)
        (arrowLocation_sortAt_output.trans ha) hpy).1
      exact ⟨hγ, h γ hγ⟩
    have htot : ∀ c, IsValue genSignature G c → ∃ d y,
        ArrowRel genSignature (arrowLocation κ g a) (rootSite 0) (rootSite 1) p c y ∧
          ArrowRel genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) M y d := by
      intro c hc
      obtain ⟨Δ, u, -, hfib⟩ := h c hc
      refine ⟨_, (hfib _).mpr ⟨fun x => match Δ x with
        | some τ => genValue τ
        | none => .var x, fun x τ hx => ?_, rfl⟩⟩
      show IsValue genSignature τ (match Δ x with | some τ => genValue τ | none => .var x)
      rw [hx]
      exact isValue_genValue τ
    obtain ⟨f, hmem, hrel⟩ := h₂ _ hR htot
    exact ⟨f, rcShaped_of_arrowSequent hg hb hmem, hmem, hrel⟩

end Fibres

/-! ## The observational readings, beside #514's flat probe

The review of #516, item 6: "A further observation theorem could read reachable functionality via
at-most-one distinct output z with an anchored graph witness (not at-most-one graph class:
duplicates at the same z are allowed); combine with #514's flat input-path count. Keep both
observational criteria separate, not PSh or a new pole." The witness is HD4b's graph probe of `M`
at the input that `p` reaches (`LinkDiagram.GraphAnchoredAt`, #502), bridged to `R_M` by #510's
count API (`exists_graphAnchoredAt_iff_arrowRel`). Branch uniqueness stays #514's count of complete
flat paths. Neither is shown to be `P_sh`, a test or a pole. -/

section Observation

variable {κ : Nat → Option (CaseSort genSignature.Base)} {g a b : Nat}
  {G A B : CaseSort genSignature.Base} {p M : RawConstellation signature}

/-- **Reachable functionality through graph probes: at each closed input, at most one distinct
output has an anchored graph witness** (generated; ledger G1.rel, given S0.*; the review of #516,
item 6: "read reachable functionality via at-most-one distinct output z with an anchored graph
witness (not at-most-one graph class: duplicates at the same z are allowed)"; HD4b,
issuecomment-7327782545, l. 11, `G_M(x, y)`): for a case-defined `p : Γ → A` and a per-star arrow
`M : A → B`, `ReachablyFunctional p M` iff for every closed value `γ` of `Γ` and closed values `z`
and `z'` of `B`, if `M ⊎ ([−i(y)] ⊎ [+o(z)])` and `M ⊎ ([−i(y')] ⊎ [+o(z')])` each have a correct
saturated diagram anchored at both probes through a star of `M`, at inputs `y` and `y'` that `p`
relates to `γ`, then `z = z'`. A witness at `(y, z)` exists iff `(y, z)` is in `R_M`
(`exists_graphAnchoredAt_iff_arrowRel`), and `R_p` is functional. The criterion counts the distinct
outputs that have a witness, not the witnesses: two stars realising one pair give two anchored
classes at one output and leave it true (the calibration's `M_a`). It is not "at most one graph
class", and it is not `ContextOK`, which #514 reads off the flat probe's complete paths
(`contextOK_iff_flatAnchoredClassCount`). Not shown to be `P_sh`, a test or a pole. -/
theorem reachablyFunctional_iff_graphAnchored (hg : κ g = some G) (ha : κ a = some A)
    (hb : κ b = some B) (hp : CaseArrow κ g a p) (hM : PerStarArrow κ a b M) :
    ReachablyFunctional κ g a b p M ↔
      ∀ γ, IsValue genSignature G γ → ∀ z z', IsValue genSignature B z →
        IsValue genSignature B z' →
        (∃ y, ArrowRel genSignature (arrowLocation κ g a) (rootSite 0) (rootSite 1) p γ y ∧
          ∃ δ : PairDiagram (arrowLocation κ a b) M (graphProbe (rootSite 0) (rootSite 1) y z),
            δ.CorrectSaturated ∧ ∃ k, δ.GraphAnchoredAt (rootSite 0) (rootSite 1) k) →
        (∃ y, ArrowRel genSignature (arrowLocation κ g a) (rootSite 0) (rootSite 1) p γ y ∧
          ∃ δ : PairDiagram (arrowLocation κ a b) M (graphProbe (rootSite 0) (rootSite 1) y z'),
            δ.CorrectSaturated ∧ ∃ k, δ.GraphAnchoredAt (rootSite 0) (rootSite 1) k) →
        z = z' := by
  have hi : (arrowLocation κ a b).CaseTypedAt (rootSite 0) A :=
    ⟨arrowLocation_sites.mpr (.inl rfl), arrowLocation_sortAt_input.trans ha⟩
  have ho : (arrowLocation κ a b).CaseTypedAt (rootSite 1) B :=
    ⟨arrowLocation_sites.mpr (.inr rfl), arrowLocation_sortAt_output.trans hb⟩
  have hval : ∀ {γ y : Term signature},
      ArrowRel genSignature (arrowLocation κ g a) (rootSite 0) (rootSite 1) p γ y →
        IsValue genSignature G γ ∧ IsValue genSignature A y := fun h =>
    isValue_of_arrowRel (arrowLocation_sortAt_input.trans hg)
      (arrowLocation_sortAt_output.trans ha) h
  have hfun := (caseArrow_functional hg ha hp).2.2
  constructor
  · rintro hrf γ - z z' hz hz' ⟨y, hpy, hδ⟩ ⟨y', hpy', hδ'⟩
    have hyz := (exists_graphAnchoredAt_iff_arrowRel SortOracle.gen rootSite_zero_ne_one hi ho
      hM.shape hM.typed (hval hpy).2 hz).mp hδ
    have hyz' := (exists_graphAnchoredAt_iff_arrowRel SortOracle.gen rootSite_zero_ne_one hi ho
      hM.shape hM.typed (hval hpy').2 hz').mp hδ'
    rw [hfun γ y' y hpy' hpy] at hyz'
    exact hrf γ y z z' hpy hyz hyz'
  · intro h γ y z z' hpy hyz hyz'
    have hz := (isValue_of_arrowRel (arrowLocation_sortAt_input.trans ha)
      (arrowLocation_sortAt_output.trans hb) hyz).2
    have hz' := (isValue_of_arrowRel (arrowLocation_sortAt_input.trans ha)
      (arrowLocation_sortAt_output.trans hb) hyz').2
    exact h γ (hval hpy).1 z z' hz hz'
      ⟨y, hpy, (exists_graphAnchoredAt_iff_arrowRel SortOracle.gen rootSite_zero_ne_one hi ho
        hM.shape hM.typed (hval hpy).2 hz).mpr hyz⟩
      ⟨y, hpy, (exists_graphAnchoredAt_iff_arrowRel SortOracle.gen rootSite_zero_ne_one hi ho
        hM.shape hM.typed (hval hpy).2 hz').mpr hyz'⟩

/-- **Reachable totality through graph probes: at each closed input, some output has an anchored
graph witness** (generated; ledger G1.rel, given S0.*; HD4b, l. 11, `G_M(x, y)`): for `p` at
`Γ → A` and a per-star arrow `M : A → B`, `ReachablyTotal p M` iff every closed value `γ` of `Γ`
has a closed value `z` of `B` and an input `y` that `p` relates to `γ` such that
`M ⊎ ([−i(y)] ⊎ [+o(z)])` has a correct saturated diagram anchored at both probes through a star of
`M` (`exists_graphAnchoredAt_iff_arrowRel`). Nothing is asked of `p`: its pairs are closed values
by typing (`isValue_of_arrowRel`). Not shown to be `P_sh`, a test or a pole. -/
theorem reachablyTotal_iff_graphAnchored (hg : κ g = some G) (ha : κ a = some A)
    (hb : κ b = some B) (hM : PerStarArrow κ a b M) :
    ReachablyTotal κ g a b G p M ↔
      ∀ γ, IsValue genSignature G γ → ∃ z, IsValue genSignature B z ∧
        ∃ y, ArrowRel genSignature (arrowLocation κ g a) (rootSite 0) (rootSite 1) p γ y ∧
          ∃ δ : PairDiagram (arrowLocation κ a b) M (graphProbe (rootSite 0) (rootSite 1) y z),
            δ.CorrectSaturated ∧ ∃ k, δ.GraphAnchoredAt (rootSite 0) (rootSite 1) k := by
  have hi : (arrowLocation κ a b).CaseTypedAt (rootSite 0) A :=
    ⟨arrowLocation_sites.mpr (.inl rfl), arrowLocation_sortAt_input.trans ha⟩
  have ho : (arrowLocation κ a b).CaseTypedAt (rootSite 1) B :=
    ⟨arrowLocation_sites.mpr (.inr rfl), arrowLocation_sortAt_output.trans hb⟩
  refine forall_congr' fun γ => imp_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨y, z, hpy, hyz⟩
    have hy := (isValue_of_arrowRel (arrowLocation_sortAt_input.trans hg)
      (arrowLocation_sortAt_output.trans ha) hpy).2
    have hz := (isValue_of_arrowRel (arrowLocation_sortAt_input.trans ha)
      (arrowLocation_sortAt_output.trans hb) hyz).2
    exact ⟨z, hz, y, hpy, (exists_graphAnchoredAt_iff_arrowRel SortOracle.gen
      rootSite_zero_ne_one hi ho hM.shape hM.typed hy hz).mpr hyz⟩
  · rintro ⟨z, hz, y, hpy, hδ⟩
    have hy := (isValue_of_arrowRel (arrowLocation_sortAt_input.trans hg)
      (arrowLocation_sortAt_output.trans ha) hpy).2
    exact ⟨y, z, hpy, (exists_graphAnchoredAt_iff_arrowRel SortOracle.gen rootSite_zero_ne_one
      hi ho hM.shape hM.typed hy hz).mp hδ⟩

/-- **The observations of a context, side by side** (generated; ledger G1.rel, given S0.*, S1.wire;
the review of #516, item 6: "combine with #514's flat input-path count. Keep both observational
criteria separate, not PSh or a new pole"): for a case-defined `p : Γ → A`, a per-star arrow
`M : A → B` and any relocations of the composite, between generated types,
- *branch uniqueness, by input paths*: `ContextOK p M` iff at every closed value `γ` of `Γ` the
  flat probe's complete paths, point – `p`'s star – wire – `M`'s star, form exactly one class
  (#514, `contextOK_iff_flatAnchoredClassCount`);
- *output functionality, by distinct outputs*: `ReachablyFunctional p M` iff at every closed `γ`
  at most one distinct output `z` has an anchored graph witness of `M` at the input that `p`
  reaches from `γ` (`reachablyFunctional_iff_graphAnchored`);
- *output totality*: `ReachablyTotal p M` iff at every closed `γ` some output has one
  (`reachablyTotal_iff_graphAnchored`).

The three are separate criteria on separate diagrams: the first counts classes of complete paths
of one flat diagram with its output free, the other two ask which outputs have a witness in `M`'s
graph probes, whatever the number of witnesses. Together they read #516's and this module's
characterisations: a composite is `≃_c` to a case-defined arrow iff the first two hold, and a
case-defined arrow has the composite relation iff the last two hold. No flat probe with an output
point is built, and none of the three is shown to be `P_sh`, a test, a pole or an internal
judgement. -/
theorem contextObservations {ρ₀ ρ₁ : SiteRelocation} (hg : κ g = some G) (ha : κ a = some A)
    (hb : κ b = some B) (hρ : CompositeRelocations ρ₀ ρ₁) (hp : CaseArrow κ g a p)
    (hM : PerStarArrow κ a b M) :
    (ContextOK κ g a b p M ↔ ∀ γ, IsValue genSignature G γ →
        FlatAnchoredClassCount (arrowLocation κ g b) a ρ₀ ρ₁ p M γ 1) ∧
      (ReachablyFunctional κ g a b p M ↔
        ∀ γ, IsValue genSignature G γ → ∀ z z', IsValue genSignature B z →
          IsValue genSignature B z' →
          (∃ y, ArrowRel genSignature (arrowLocation κ g a) (rootSite 0) (rootSite 1) p γ y ∧
            ∃ δ : PairDiagram (arrowLocation κ a b) M (graphProbe (rootSite 0) (rootSite 1) y z),
              δ.CorrectSaturated ∧ ∃ k, δ.GraphAnchoredAt (rootSite 0) (rootSite 1) k) →
          (∃ y, ArrowRel genSignature (arrowLocation κ g a) (rootSite 0) (rootSite 1) p γ y ∧
            ∃ δ : PairDiagram (arrowLocation κ a b) M
                (graphProbe (rootSite 0) (rootSite 1) y z'),
              δ.CorrectSaturated ∧ ∃ k, δ.GraphAnchoredAt (rootSite 0) (rootSite 1) k) →
          z = z') ∧
      (ReachablyTotal κ g a b G p M ↔
        ∀ γ, IsValue genSignature G γ → ∃ z, IsValue genSignature B z ∧
          ∃ y, ArrowRel genSignature (arrowLocation κ g a) (rootSite 0) (rootSite 1) p γ y ∧
            ∃ δ : PairDiagram (arrowLocation κ a b) M (graphProbe (rootSite 0) (rootSite 1) y z),
              δ.CorrectSaturated ∧ ∃ k, δ.GraphAnchoredAt (rootSite 0) (rootSite 1) k) :=
  ⟨contextOK_iff_flatAnchoredClassCount hg ha hb hρ hp hM,
    reachablyFunctional_iff_graphAnchored hg ha hb hp hM,
    reachablyTotal_iff_graphAnchored hg ha hb hM⟩

end Observation

end TranscendentalSyntax.MLL.CaseTyped
