import Experiments.CaseTyped.ContextComposition

/-!
# R_c⁺: relative determinacy, the composites of a context with a candidate up to `≃_c`

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module carries the P1 of the review of #510, relative
determinacy, on the cut-level `ContextOK` theorem of `CaseTyped.ContextComposition` (#510), with
the determinacy criterion of `CaseTyped.DeterminacyCriterion` and `CaseTyped.FreshNormalisation`
(#492) and D1-b. Its fixtures are in `CaseTyped.ContextDeterminacyCalibration`.

**What it defines.** *Reachable functionality* (`ReachablyFunctional p M`): for `p` at `Γ → A` and
a candidate `M` at `A → B`, `R_M` relates each input that `p` reaches, a `y` with `(γ, y)` in
`R_p`, to at most one output. It reads the relations `R_p` and `R_M` only, and it is a predicate
distinct from `ContextOK`, which counts the stars of `M` that admit each such `y`: neither implies
the other (the calibration).

**What it proves.** For a case-defined `p : Γ → A` and a per-star arrow `M` at `A → B` with a star
(`PerStarArrow`: finite, typed, of the arrow shape star by star, no split condition), between
generated types, and every composite `E` of `p` then `M` (`CompositeExecution`, the cut at `A`),
for every representative and principal solution that `IsExecution` admits:
- *The composite's functionality is reachable functionality*
  (`composite_functional_iff_reachablyFunctional`): every fibre of `R_E` has at most one element
  iff `ReachablyFunctional p M`, `R_E` being `R_M ∘ R_p` (#503, `composite_perStarArrows`) and
  `R_p` functional (`caseArrow_functional`). No `ContextOK`.
- *The composite's membership is `ContextOK`* (`composite_arrowSequent_iff_contextOK`): `E` is a
  member of `⊢ Γ^⊥, B` iff `ContextOK p M`, by #510's characterisation
  (`composite_rcShaped_exhaustive_iff_contextOK`), IC6 on R_c-shaped arrows
  (`arrowSequent_iff_exhaustiveAt`) and D1-a (`rcShaped_of_arrowSequent`).
- *The fresh-variable criterion on the composite*
  (`composite_freshOutputsOneValue_iff_reachablyFunctional`): under `ContextOK`, `E` is R_c-shaped,
  and every fresh output variable of `E` has a one-value type iff `ReachablyFunctional p M` (DT's
  D2 (c), `arrowRel_functional_iff`).
- *Relative determinacy, the review's P1* (`composite_equivC_caseArrow_iff_reachablyFunctional`):
  under `ContextOK`, `E` is `≃_c` to a case-defined arrow iff `ReachablyFunctional p M`. `E` is
  R_c-shaped, exhaustive and has a star (#510), so D4's second arm applies to it
  (`equivC_caseArrow_iff`: #492's normal form `f°` and the criterion, with D1-b), its totality
  holding by exhaustiveness.
- *Which case-defined arrow* (`composite_caseArrow_freshNormal`): under `ContextOK` and reachable
  functionality, #492's normal form `E°` (`freshNormal`) is a case-defined arrow, `E ≃_c E°`, and
  `R_{E°} = R_M ∘ R_p`. The statement is about `E°`: `E` itself is a case-defined arrow only when
  it is determinate, which nothing here asks.
- *With no hypothesis on `ContextOK`* (`composite_equivC_caseArrow_iff`): `E` is `≃_c` to a
  case-defined arrow iff `ContextOK p M` and `ReachablyFunctional p M`, by the K3 analogue for
  every constellation (`equivC_caseArrow_iff_arrowSequent_functional`, D1-a with D4) and the two
  first items. So `ContextOK` cannot be dropped from the P1 characterisation: exactly two stars of
  `M` admitting a reachable input, each relating it to one and the same output, break `ContextOK`
  and leave `R_M` functional there, and where `ContextOK` fails no composite is `≃_c` to a
  case-defined arrow (the calibration's `M_a`).
- *The theorem, packaged* (`contextDeterminacy`): under `ContextOK`, with principal unifiers a
  composite exists; and every composite is `≃_c` to a case-defined arrow iff
  `ReachablyFunctional p M`, and then its normal form is one, `≃_c` to it. `HMGU` is a hypothesis
  of existence only.

**Source contract.**
- The review of #510, its P1: "relative determinacy. Distinguish ContextOK from functionality of
  R_M restricted to reachable inputs. Under ContextOK, prove that reachable functionality
  characterizes equivalence of the composite to a CaseArrow, using the existing determinacy
  criterion; do not silently strengthen to raw CaseArrow. Add a fixture with a uniquely admitting
  branch and a fresh output variable at sort 2: ContextOK holds but functionality fails. Retain the
  converse separation with duplicate branches producing the same value"; and its item 6: "Neither
  branch uniqueness nor this comparison alone establishes output determinacy or a CaseArrow".
- The HD4 record, issuecomment-7327782545 (its body, line by line). HD4b, l. 15: "The two anchored
  counts distinguish branch existence, branch uniqueness and output functionality, which are
  different. E.g. a single fresh output variable of sort 2 gives one input-matching branch but two
  output values; two duplicate closed stars give two input matches but one output value". HD4e,
  l. 31: "If M is functional at reachable points, specialized fibres singleton, so normalize using
  #492 to CaseArrow". HD4f, l. 37: "Relative branch uniqueness is stricter than extensional
  functionality. The duplicate-star example at b is functionally single-valued but fails ContextOK
  at b".
- DT's D4 and its K3 analogue (DT report §1.10, ll. 320–331), as `CaseTyped.DeterminacyCriterion`
  and `CaseTyped.Members` state them.

**What is not claimed.**
- That a composite is a case-defined arrow (`CaseArrow`): the characterisation is up to `≃_c`, and
  the case-defined arrow it names is the normal form `E°`. A composite with a fresh output variable
  of a one-value type is not determinate, so not a case-defined arrow itself.
- HD4e's extensional repair, which `CaseTyped.ContextRepair` proves; HD4f's labelled bundles (the
  P3 of the review of #510); empty factors (#504); and HD4c's single flat contextual probe, which
  is in `CaseTyped.ContextProbe`.
- That `ContextOK` or `ReachablyFunctional` is a test, a pole, a typing judgement or an internal
  contextual judgement; comprehension, dependent types, or descent of dependent types.
- No definition of Gate 0 (`P_sh`, `RcShaped`, `H3_c`, `≃_c`, `IsExecution`, `CompositeExecution`),
  no `CaseArrow`, no `ContextOK`, no target and no existing statement is changed.

**Choices made here.**
- *The reachable inputs* are the outputs of the pairs of `R_p`, as `ContextOK` quantifies them; for
  a case-defined `p` they are closed values (`isValue_of_arrowRel`), `p`'s image at the closed
  values of `Γ`. The predicate is the hypothesis that `caseArrow_freshNormal_contextSpecialization`
  states inline, named.
- *"`E` is `≃_c` to a case-defined arrow"* is `∃ f, CaseArrow κ g b f ∧ EquivC … E f` at the
  composite's location, `arrowLocation κ g b`, as `equivC_caseArrow_iff` reads D4's second arm.
- *The P1 statement* is proved through the determinacy criterion, as the review asks
  (`equivC_caseArrow_iff`), on `E`, which `ContextOK` makes R_c-shaped; the statement with no
  hypothesis on `ContextOK` goes through D1-a instead, which needs no shape of `E`.
- *Per execution*: each statement is about one composite, with every representative behind it, and
  the existence of a composite is a separate clause, under `HMGU`.

**Choice.** `Classical.choice` is used by every theorem about a composite, through
`CaseTyped.Composition` (`composite_perStarArrows`) and #510's characterisation, and through IC6,
D1-a and D1-b: `composite_functional_iff_reachablyFunctional`,
`composite_arrowSequent_iff_contextOK`, `composite_freshOutputsOneValue_iff_reachablyFunctional`,
`composite_equivC_caseArrow_iff_reachablyFunctional`, `composite_caseArrow_freshNormal`,
`composite_equivC_caseArrow_iff` and `contextDeterminacy`. `ReachablyFunctional` uses none.

**Ledger** (plan §4). Scope: base. Generated here: `composite_functional_iff_reachablyFunctional`
and `composite_arrowSequent_iff_contextOK` (G1.comp, given S0.*, S1.wire);
`composite_freshOutputsOneValue_iff_reachablyFunctional`,
`composite_equivC_caseArrow_iff_reachablyFunctional`, `composite_caseArrow_freshNormal` and
`composite_equivC_caseArrow_iff` (G1.D4, given S0.*, S1.wire); and `contextDeterminacy` (G1.D4,
given S0.*, S1.wire, L.hMGU); with the HD4 record. Support: `ReachablyFunctional` (S0.sequent,
with the HD4 record). Supplied here: nothing.

**Imports.** `CaseTyped.ContextComposition`, for #510
(`composite_rcShaped_exhaustive_iff_contextOK`, `contextComposition`). Through it
`CaseTyped.ContextSpecialization` (`ContextOK`),
`CaseTyped.Composition` (`composite_perStarArrows`), `CaseTyped.Members` (D1-a,
`rcShaped_of_arrowSequent`, and the K3 analogue for every constellation,
`equivC_caseArrow_iff_arrowSequent_functional`), `CaseTyped.DeterminacyCriterion`
(`equivC_caseArrow_iff`, `caseArrow_functional`, `arrowSequent_iff_exhaustiveAt`),
`CaseTyped.FreshNormalisation` (`freshNormal`, `rcAdmissible_freshNormal`, `equivC_freshNormal`,
`arrowRel_freshNormal_iff`), `CaseTyped.FreshVariables` (`arrowRel_functional_iff`,
`freshOutputsOneValue_of_functional`), `CaseTyped.InternalCompleteness`
(`memberIffExhaustive_holds`, `exists_occurs_of_rcShaped`), `CaseTyped.ArrowRelations`
(`exhaustiveAt_iff_arrowRel`) and `CaseTyped.ArrowPlacement` (`perStarArrow_of_rcShaped`,
`arrowShape_of_rcShaped`, `arrowLocation_isCaseTyped`). It imports no calibration module;
`CaseTyped.ContextDeterminacyCalibration` imports it, and no other module does.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

/-! ## Reachable functionality -/

section Reach

variable {S : SortSignature}

/-- **`M` is functional on the inputs that `p` reaches** (support; ledger S0.sequent; the review of
#510, P1: "Distinguish ContextOK from functionality of R_M restricted to reachable inputs"; HD4e,
issuecomment-7327782545, l. 31: "If M is functional at reachable points"). For `p` at `Γ → A`, at
the arrows' placement `arrowLocation κ g a`, and a candidate `M` at `A → B`, at
`arrowLocation κ a b`: at every pair `(γ, y)` of `R_p` (`ArrowRel`), `R_M` relates `y` to at most
one output. For a case-defined `p` the pairs of `R_p` are closed values, so the inputs are `p`'s
image at the closed values of `Γ`. It reads the relations only, not the stars of `M`: when exactly
two stars admit `y`, each relating it to one and the same output, `ContextOK` fails at `y` and `R_M`
is functional there; when one star alone admits `y`, with a fresh output variable of a type with
two values, `ContextOK` holds at `y` and `R_M` is not functional there (HD4b, l. 15: "a single
fresh output variable of sort 2 gives one input-matching branch but two output values; two
duplicate closed stars give two input matches but one output value"). -/
def ReachablyFunctional (κ : Nat → Option (CaseSort S.Base)) (g a b : Nat)
    (p M : RawConstellation signature) : Prop :=
  ∀ γ y z z', ArrowRel S (arrowLocation κ g a) (rootSite 0) (rootSite 1) p γ y →
    ArrowRel S (arrowLocation κ a b) (rootSite 0) (rootSite 1) M y z →
    ArrowRel S (arrowLocation κ a b) (rootSite 0) (rootSite 1) M y z' → z = z'

end Reach

/-! ## The composites: their functionality and their membership

Every composite `E` of `p` then `M`, for every representative and principal solution that
`IsExecution` admits, through #503's relation of the composite, `R_M ∘ R_p`, and #510's
characterisation. Neither statement assumes `ContextOK`. -/

section Composites

variable {κ : Nat → Option (CaseSort genSignature.Base)} {g a b : Nat}
  {G A B : CaseSort genSignature.Base} {p M : RawConstellation signature}

/-- **A composite's relation is functional iff `M` is functional on the inputs that `p` reaches**
(generated; ledger G1.comp, given S0.*, S1.wire; the review of #510, P1: "Distinguish ContextOK
from functionality of R_M restricted to reachable inputs"): for a case-defined `p : Γ → A`, a
per-star arrow `M : A → B` with a star, and every composite `E`, every fibre of `R_E` has at most
one element iff `ReachablyFunctional p M`. `R_E` is `R_M ∘ R_p` (#503,
`composite_perStarArrows`). (⇐) two outputs of `R_E` at `γ` pass through values `y` and `y'` of
`p` at `γ`, which are one, `R_p` being functional (`caseArrow_functional`). (⇒) two outputs of
`R_M` at a reachable `y` are two outputs of `R_E` at `γ`. No `ContextOK`: the composite need not
be R_c-shaped. -/
theorem composite_functional_iff_reachablyFunctional (hg : κ g = some G) (ha : κ a = some A)
    (hb : κ b = some B) (hp : CaseArrow κ g a p) (hM : PerStarArrow κ a b M)
    (hMne : ∃ j, (M j).isSome = true) {E : RawConstellation signature}
    (hE : CompositeExecution a p M E) :
    (∀ γ z z', ArrowRel genSignature (arrowLocation κ g b) (rootSite 0) (rootSite 1) E γ z →
        ArrowRel genSignature (arrowLocation κ g b) (rootSite 0) (rootSite 1) E γ z' → z = z') ↔
      ReachablyFunctional κ g a b p M := by
  have hrc := hp.1.toRcShaped
  obtain ⟨-, hErel, -⟩ := (composite_perStarArrows hg ha hb (perStarArrow_of_rcShaped hg hrc)
    (exists_occurs_of_rcShaped hrc) hM hMne).2 E hE
  have hfun := (caseArrow_functional hg ha hp).2.2
  constructor
  · intro h γ y z z' hpy hz hz'
    exact h γ z z' ((hErel γ z).mpr ⟨y, hpy, hz⟩) ((hErel γ z').mpr ⟨y, hpy, hz'⟩)
  · intro h γ z z' hz hz'
    obtain ⟨y, hpy, hyz⟩ := (hErel γ z).mp hz
    obtain ⟨y', hpy', hyz'⟩ := (hErel γ z').mp hz'
    obtain rfl := hfun γ y y' hpy hpy'
    exact h γ y z z' hpy hyz hyz'

/-- **A composite is a member of `⊢ Γ^⊥, B` iff `ContextOK p M`** (generated; ledger G1.comp,
given S0.*, S1.wire): for a case-defined `p : Γ → A`, a per-star arrow `M : A → B` with a star,
and every composite `E`. A member is R_c-shaped (D1-a, `rcShaped_of_arrowSequent`) and exhaustive
(IC6 on R_c-shaped arrows, `arrowSequent_iff_exhaustiveAt`), and an R_c-shaped exhaustive arrow is
a member (the same); and `E` is R_c-shaped and exhaustive iff `ContextOK p M` (#510,
`composite_rcShaped_exhaustive_iff_contextOK`). -/
theorem composite_arrowSequent_iff_contextOK (hg : κ g = some G) (ha : κ a = some A)
    (hb : κ b = some B) (hp : CaseArrow κ g a p) (hM : PerStarArrow κ a b M)
    (hMne : ∃ j, (M j).isSome = true) {E : RawConstellation signature}
    (hE : CompositeExecution a p M E) :
    arrowSequent κ g b E ↔ ContextOK κ g a b p M := by
  rw [← composite_rcShaped_exhaustive_iff_contextOK hg ha hb hp hM hMne hE]
  constructor
  · intro hmem
    have hErc := rcShaped_of_arrowSequent hg hb hmem
    exact ⟨hErc, (arrowSequent_iff_exhaustiveAt hg hb hErc).mp hmem⟩
  · rintro ⟨hErc, hEex⟩
    exact (arrowSequent_iff_exhaustiveAt hg hb hErc).mpr hEex

end Composites

/-! ## Relative determinacy under `ContextOK`

The review of #510, P1: "Under ContextOK, prove that reachable functionality characterizes
equivalence of the composite to a CaseArrow, using the existing determinacy criterion; do not
silently strengthen to raw CaseArrow". Under `ContextOK` every composite is R_c-shaped and
exhaustive (#510), so the determinacy criterion applies to it. -/

section Determinacy

variable {κ : Nat → Option (CaseSort genSignature.Base)} {g a b : Nat}
  {G A B : CaseSort genSignature.Base} {p M : RawConstellation signature}

/-- **Under `ContextOK`, the fresh-variable criterion on a composite is reachable functionality**
(generated; ledger G1.D4, given S0.*, S1.wire; DT report §0, l. 60, and §1.8 (c), l. 286): for a
case-defined `p : Γ → A`, a per-star arrow `M : A → B` with a star, `ContextOK p M`, and every
composite `E`: every fresh output variable of `E` has a one-value type iff
`ReachablyFunctional p M`. `E` is R_c-shaped (#510), so DT's D2 (c) applies to it
(`arrowRel_functional_iff`), and its relation is functional iff `M` is reachably so
(`composite_functional_iff_reachablyFunctional`). -/
theorem composite_freshOutputsOneValue_iff_reachablyFunctional (hg : κ g = some G)
    (ha : κ a = some A) (hb : κ b = some B) (hp : CaseArrow κ g a p) (hM : PerStarArrow κ a b M)
    (hMne : ∃ j, (M j).isSome = true) (hok : ContextOK κ g a b p M)
    {E : RawConstellation signature} (hE : CompositeExecution a p M E) :
    FreshOutputsOneValue genSignature (arrowLocation κ g b) (rootSite 0) (rootSite 1) E ↔
      ReachablyFunctional κ g a b p M := by
  obtain ⟨hErc, -⟩ := (composite_rcShaped_exhaustive_iff_contextOK hg ha hb hp hM hMne hE).mpr hok
  rw [← composite_functional_iff_reachablyFunctional hg ha hb hp hM hMne hE]
  exact (arrowRel_functional_iff SortOracle.gen (arrowLocation_isCaseTyped hg hb).1
    (arrowLocation_isCaseTyped hg hb).2 (arrowShape_of_rcShaped hg hb hErc) hErc.splits).symm

/-- **Relative determinacy: under `ContextOK`, a composite is `≃_c` to a case-defined arrow iff
`M` is functional on the inputs that `p` reaches** (generated; ledger G1.D4, given S0.*, S1.wire;
the review of #510, P1: "Under ContextOK, prove that reachable functionality characterizes
equivalence of the composite to a CaseArrow, using the existing determinacy criterion; do not
silently strengthen to raw CaseArrow"; HD4e, l. 31): for a case-defined `p : Γ → A`, a per-star
arrow `M : A → B` with a star, `ContextOK p M`, and every composite `E`. `E` is R_c-shaped and
exhaustive, with a star (#510), so D4's second arm applies to it (`equivC_caseArrow_iff`, through
#492's normal form, the criterion and D1-b): `E` is `≃_c` to a case-defined arrow iff `R_E` is a
total function. It is total, `E` being exhaustive (`exhaustiveAt_iff_arrowRel`), and functional iff
`ReachablyFunctional p M` (`composite_functional_iff_reachablyFunctional`). The case-defined arrow
is `E`'s normal form (`composite_caseArrow_freshNormal`); `E` itself is not claimed to be one. -/
theorem composite_equivC_caseArrow_iff_reachablyFunctional (hg : κ g = some G)
    (ha : κ a = some A) (hb : κ b = some B) (hp : CaseArrow κ g a p) (hM : PerStarArrow κ a b M)
    (hMne : ∃ j, (M j).isSome = true) (hok : ContextOK κ g a b p M)
    {E : RawConstellation signature} (hE : CompositeExecution a p M E) :
    (∃ f, CaseArrow κ g b f ∧ EquivC (arrowLocation κ g b) E f) ↔
      ReachablyFunctional κ g a b p M := by
  obtain ⟨hErc, hEex⟩ :=
    (composite_rcShaped_exhaustive_iff_contextOK hg ha hb hp hM hMne hE).mpr hok
  rw [equivC_caseArrow_iff hg hb hErc (exists_occurs_of_rcShaped hErc),
    ← composite_functional_iff_reachablyFunctional hg ha hb hp hM hMne hE]
  exact ⟨fun ⟨_, hfun⟩ => hfun, fun hfun =>
    ⟨(exhaustiveAt_iff_arrowRel (arrowShape_of_rcShaped hg hb hErc)).mp hEex, hfun⟩⟩

/-- **Under `ContextOK` and reachable functionality, a composite's normal form is a case-defined
arrow, `≃_c` to it** (generated; ledger G1.D4, given S0.*, S1.wire; HD4e, l. 31: "If M is
functional at reachable points, specialized fibres singleton, so normalize using #492 to
CaseArrow"; the review of #510, P1): for a case-defined `p : Γ → A`, a per-star arrow `M : A → B`
with a star, `ContextOK p M`, `ReachablyFunctional p M`, and every composite `E`. `E` is R_c-shaped
and exhaustive (#510), and its relation `R_M ∘ R_p` is functional
(`composite_functional_iff_reachablyFunctional`), so its fresh output variables have one-value
types (`freshOutputsOneValue_of_functional`) and #492's normal form `E°` (`freshNormal`) is
R_c-admissible (`rcAdmissible_freshNormal`), with `E`'s relation (`arrowRel_freshNormal_iff`), so
exhaustive and a member (IC6), and `E ≃_c E°` (`equivC_freshNormal`, D1-b). `E` itself is a
case-defined arrow only when it is determinate; the normal form replaces its fresh output variables
of one-value types. -/
theorem composite_caseArrow_freshNormal (hg : κ g = some G) (ha : κ a = some A)
    (hb : κ b = some B) (hp : CaseArrow κ g a p) (hM : PerStarArrow κ a b M)
    (hMne : ∃ j, (M j).isSome = true) (hok : ContextOK κ g a b p M)
    (hrf : ReachablyFunctional κ g a b p M) {E : RawConstellation signature}
    (hE : CompositeExecution a p M E) :
    CaseArrow κ g b (freshNormal (rootSite 1) B E) ∧
      EquivC (arrowLocation κ g b) E (freshNormal (rootSite 1) B E) ∧
      ∀ γ z, ArrowRel genSignature (arrowLocation κ g b) (rootSite 0) (rootSite 1)
          (freshNormal (rootSite 1) B E) γ z ↔
        ∃ y, ArrowRel genSignature (arrowLocation κ g a) (rootSite 0) (rootSite 1) p γ y ∧
          ArrowRel genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) M y z := by
  obtain ⟨hErc, hEex⟩ :=
    (composite_rcShaped_exhaustive_iff_contextOK hg ha hb hp hM hMne hE).mpr hok
  have hrc := hp.1.toRcShaped
  obtain ⟨-, hErel, -⟩ := (composite_perStarArrows hg ha hb (perStarArrow_of_rcShaped hg hrc)
    (exists_occurs_of_rcShaped hrc) hM hMne).2 E hE
  have hne := exists_occurs_of_rcShaped hErc
  have hadm := rcAdmissible_freshNormal hg hb hErc hne (freshOutputsOneValue_of_functional
    SortOracle.gen ((composite_functional_iff_reachablyFunctional hg ha hb hp hM hMne hE).mpr hrf))
  have hrelN : ∀ x z, ArrowRel genSignature (arrowLocation κ g b) (rootSite 0) (rootSite 1)
        (freshNormal (rootSite 1) B E) x z ↔
      ArrowRel genSignature (arrowLocation κ g b) (rootSite 0) (rootSite 1) E x z := fun _ _ =>
    arrowRel_freshNormal_iff (arrowLocation_sortAt_output.trans hb) hErc.typed
  have hex : ExhaustiveAt genSignature (arrowLocation κ g b) (rootSite 0) G
      (freshNormal (rootSite 1) B E) :=
    (exhaustiveAt_iff_arrowRel (arrowShape_of_rcShaped hg hb hadm.toRcShaped)).mpr fun x hx => by
      obtain ⟨z, hz⟩ := (exhaustiveAt_iff_arrowRel (arrowShape_of_rcShaped hg hb hErc)).mp hEex x hx
      exact ⟨z, (hrelN x z).mpr hz⟩
  exact ⟨⟨hadm, (memberIffExhaustive_holds κ g b G B hg hb _ hadm).mpr hex⟩,
    equivC_freshNormal hg hb hErc hne, fun γ z => (hrelN γ z).trans (hErel γ z)⟩

end Determinacy

/-! ## With no hypothesis on `ContextOK`, and the theorem packaged -/

section Exact

variable {κ : Nat → Option (CaseSort genSignature.Base)} {g a b : Nat}
  {G A B : CaseSort genSignature.Base} {p M : RawConstellation signature}

/-- **A composite is `≃_c` to a case-defined arrow iff `ContextOK p M` and `M` is functional on the
inputs that `p` reaches** (generated; ledger G1.D4, given S0.*, S1.wire; HD4f, l. 37: "Relative
branch uniqueness is stricter than extensional functionality"): for a case-defined `p : Γ → A`, a
per-star arrow `M : A → B` with a star, and every composite `E`, with no hypothesis on `ContextOK`.
A constellation is `≃_c` to a case-defined arrow iff it is a member whose relation is functional
(the K3 analogue for every constellation, `equivC_caseArrow_iff_arrowSequent_functional`, through
D1-a); `E` is a member iff `ContextOK p M` (`composite_arrowSequent_iff_contextOK`), and its
relation is functional iff `ReachablyFunctional p M`
(`composite_functional_iff_reachablyFunctional`). So `ContextOK` cannot be dropped from the P1
characterisation (`composite_equivC_caseArrow_iff_reachablyFunctional`): where it fails, no
composite is `≃_c` to a case-defined arrow, however functional `M` is at the inputs `p` reaches. -/
theorem composite_equivC_caseArrow_iff (hg : κ g = some G) (ha : κ a = some A)
    (hb : κ b = some B) (hp : CaseArrow κ g a p) (hM : PerStarArrow κ a b M)
    (hMne : ∃ j, (M j).isSome = true) {E : RawConstellation signature}
    (hE : CompositeExecution a p M E) :
    (∃ f, CaseArrow κ g b f ∧ EquivC (arrowLocation κ g b) E f) ↔
      ContextOK κ g a b p M ∧ ReachablyFunctional κ g a b p M := by
  rw [equivC_caseArrow_iff_arrowSequent_functional hg hb,
    composite_arrowSequent_iff_contextOK hg ha hb hp hM hMne hE,
    composite_functional_iff_reachablyFunctional hg ha hb hp hM hMne hE]

/-- **Relative determinacy, for every composite** (generated; ledger G1.D4, given S0.*, S1.wire,
L.hMGU; the review of #510, P1): for a case-defined `p : Γ → A`, a per-star arrow `M : A → B` with
a star, between generated types, and `ContextOK p M`,
- *existence*: with principal unifiers, a composite of `p` then `M` exists (#510's
  `contextComposition`);
- for *every* composite `E`:
  - `E` is `≃_c` to a case-defined arrow iff `ReachablyFunctional p M`
    (`composite_equivC_caseArrow_iff_reachablyFunctional`);
  - with `ReachablyFunctional p M`, the case-defined arrow is `E`'s normal form `E°`, and
    `E ≃_c E°` (`composite_caseArrow_freshNormal`).

`HMGU` is a hypothesis of existence only, kept apart, so that nothing holds by vacuity. The
statement is up to `≃_c`: `E` is not claimed to be a case-defined arrow. Without `ContextOK`, no
composite is `≃_c` to one (`composite_equivC_caseArrow_iff`, a separate theorem). -/
theorem contextDeterminacy (hg : κ g = some G) (ha : κ a = some A) (hb : κ b = some B)
    (hp : CaseArrow κ g a p) (hM : PerStarArrow κ a b M) (hMne : ∃ j, (M j).isSome = true)
    (hok : ContextOK κ g a b p M) :
    (HMGU → ∃ E, CompositeExecution a p M E) ∧
      ∀ E, CompositeExecution a p M E →
        ((∃ f, CaseArrow κ g b f ∧ EquivC (arrowLocation κ g b) E f) ↔
          ReachablyFunctional κ g a b p M) ∧
        (ReachablyFunctional κ g a b p M →
          CaseArrow κ g b (freshNormal (rootSite 1) B E) ∧
            EquivC (arrowLocation κ g b) E (freshNormal (rootSite 1) B E)) :=
  ⟨(contextComposition hg ha hb hp hM hMne).1, fun _ hE =>
    ⟨composite_equivC_caseArrow_iff_reachablyFunctional hg ha hb hp hM hMne hok hE, fun hrf =>
      let h := composite_caseArrow_freshNormal hg ha hb hp hM hMne hok hrf hE
      ⟨h.1, h.2.1⟩⟩⟩

end Exact

end TranscendentalSyntax.MLL.CaseTyped
