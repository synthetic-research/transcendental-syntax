import Experiments.CaseTyped.ArrowCategory
import Experiments.CaseTyped.ContextDeterminacy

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

**What it proves.** For a case-defined `p : Γ → A` between generated types:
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

**Source contract.**
- The review of #516, item 6: "Next: separate the two repairs (HD4e/f, #510 P3). Define reachable
  totality (every closed source input has a reachable candidate output) independently of branch
  uniqueness, and prove that totality + ReachablyFunctional iff existence of a CaseArrow with the
  same composite RELATION, by explicit ground-table realization. This is an extensional repair, not
  EquivC to the raw composite when ContextOK fails (#516 now proves that impossible)".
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
- That `ReachablyTotal` or `ReachablyFunctional` is a test, a pole, a typing judgement or an
  internal contextual judgement; dependent formation, comprehension, or descent of dependent types.
  No closure of C3 or B1.5.
- No definition of Gate 0 (`P_sh`, `RcShaped`, `H3_c`, `≃_c`, `IsExecution`, `CompositeExecution`),
  no `CaseArrow`, no `ContextOK`, no `ReachablyFunctional`, no target and no existing statement is
  changed.

**Choices made here.**
- *Reachable totality quantifies the closed values of `Γ`*, so it takes the sort `Γ` as an
  argument, as `ExhaustiveAt` and `ArrowRelTotalFunction` take theirs; `ReachablyFunctional`, which
  quantifies the pairs of `R_p`, takes none. For a case-defined `p` the two readings agree
  (`reachablyTotal_iff_forall_reached`).
- *Per execution*: each statement about a composite is about one composite, with every
  representative behind it.
- *Hypotheses*: the setting is #516's, a case-defined `p` and a per-star arrow `M` with a star;
  a statement that reads the relations only asks nothing of `M`.

**Choice.** `Classical.choice` is used by `reachablyTotal_iff_forall_reached` and
`reachablyTotal_of_contextOK`, through IC6 (the totality of `R_p`), and by
`composite_exhaustiveAt_iff_reachablyTotal` and `composite_totalFunction_iff_reachable`, through
`CaseTyped.Composition` (`composite_perStarArrows`). `ReachablyTotal` uses none.

**Ledger** (plan §4). Scope: base. Generated here: `composite_exhaustiveAt_iff_reachablyTotal` and
`composite_totalFunction_iff_reachable` (G1.comp, given S0.*, S1.wire), with the HD4 record.
Support: `ReachablyTotal`, `reachablyTotal_iff_forall_reached` and `reachablyTotal_of_contextOK`
(S0.sequent, with the HD4 record). Supplied here: nothing.

**Imports.** `CaseTyped.ContextDeterminacy`, for #516 (`ReachablyFunctional`,
`composite_functional_iff_reachablyFunctional`); `CaseTyped.ArrowCategory`, for #498's realisation
of a function as a ground table. Through them `CaseTyped.ContextComposition` (#510),
`CaseTyped.ContextSpecialization` (`ContextOK`), `CaseTyped.AnchoredProbes`
(`exists_starJointRel_of_admitsInput`), `CaseTyped.Composition` (`composite_perStarArrows`),
`CaseTyped.DeterminacyCriterion` (`caseArrow_functional`, `arrowSequent_iff_exhaustiveAt`,
`ArrowRelTotalFunction`), `CaseTyped.JointRelations` (`jointRel_singleton_iff`),
`CaseTyped.ArrowRelations` (`isValue_of_arrowRel`, `exhaustiveAt_iff_arrowRel`),
`CaseTyped.InternalCompleteness` (`exists_occurs_of_rcShaped`) and `CaseTyped.ArrowPlacement`
(`perStarArrow_of_rcShaped`, `arrowShape_of_rcShaped`). It imports no calibration module;
`CaseTyped.ContextRepairCalibration` imports it, and no other module does.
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
make. With `ReachablyFunctional` it says that `R_M ∘ R_p` is a total function on `V_Γ`; alone it
permits several outputs, and `ReachablyFunctional` alone permits none. For a case-defined `p` it
is `ReachablyFunctional`'s formula with "at least one" for "at most one"
(`reachablyTotal_iff_forall_reached`). -/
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
`composite_functional_iff_reachablyFunctional`). An equality of relations is all it reads: `E` with
a total functional relation is still `≃_c` to a case-defined arrow only under `ContextOK` (#516,
`composite_equivC_caseArrow_iff`). -/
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

end TranscendentalSyntax.MLL.CaseTyped
