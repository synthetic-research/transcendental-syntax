import Experiments.CaseTyped.AnchoredProbes
import Experiments.CaseTyped.Composition
import Experiments.CaseTyped.Realisation

/-!
# R_c⁺: a context given by an actual arrow, and specialization (HD4c, HD4d, HD4e)

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module checks in Lean three hand results of the H-track's
HD4 record (issuecomment-7327782545), after HD4a and HD4b (`CaseTyped.AnchoredProbes`): HD4c's
`ContextOK`, a context given by an actual case-defined arrow; HD4d's locality of `ContextOK` under
substitution; and HD4e's specialization theorem. Its fixtures are in
`CaseTyped.ContextSpecializationCalibration`.

**What it proves.**
- *HD4c's `ContextOK p M`* (`ContextOK`), for a case-defined `p : Γ → A` and a candidate `M` at
  `A → B`, both at the arrows' placement: at every pair `(γ, y)` of `R_p`, exactly one star index of
  `M` admits `y` (`AdmitsInput`, HD4b's `K_M(y)`). A supplied experimental predicate: the
  quantification over the closed pairs of `R_p` and the counting rule are supplied, not generated
  by tests, and it is no internal contextual judgement. Its two readings agree: for `M` typed and
  arrow-shaped star by star, one admitting star index iff one anchored diagram class, HD4b's
  `A_M(y)` (`exactlyOne_admitsInput_iff_anchoredClassCount`, through `anchoredInputProbe_count` and
  `anchoredInputProbe`; for the predicate, `contextOK_iff_anchoredClassCount`). The reachable
  inputs are those whose graph probe `p` passes, HD4c's "EXISTING graph probe for p"
  (`contextOK_iff_graphProbe`, by D-1's `psh_graphProbe_iff`): no subset of inputs is supplied.
- *HD4d's locality under substitution* (`contextOK_substitution`), for case-defined `u : Δ → Γ` and
  `p : Γ → A` between generated types, through #496's relation theorem (`compositionLemmaA_holds`):
  `ContextOK p M` implies `ContextOK E M` for every composite `E` of `u` then `p`
  (`contextOK_of_compositeExecution`); the converse holds for every composite when `u` is surjective
  on closed values (`contextOK_of_compositeExecution_of_surjective`); and, for a jointly surjective
  family of case-defined arrows with a composite of each, `ContextOK p M` iff it holds along each
  (`contextOK_iff_of_jointlySurjective`). The composites are `CaseTyped.Composition`'s, every one
  quantified, with their existence apart, under `HMGU` (`exists_compositeExecution_of_caseArrow`,
  `exists_compositeExecution_family`). And `ContextOK p M` depends on `p` only through its
  `≃_c`-class (`contextOK_congr_equivC`, by D1-b), while, by the calibration, it is no function of
  the raw `≃_c`-class of `M`.
- *HD4e's `t_{k,y}`, one star specialized at an input* (`SpecializedOutput`, `guardSubst`), at any
  sort signature: star `k`'s output with exactly the guard's variables sent to the values that
  match the guard to `y`, under the star's context cut down to its variables. It is a term of `T_B`
  whose instances are exactly the outputs that star `k` relates to `y`
  (`specializedOutput_instanceSet`, the argument of `exists_instanceSet_fibre` at one star, with no
  split disjointness), and it is fixed by `k` and `y` (`specializedOutput_unique`). With one star
  admitting `y`, `R_M` at `y` is that star's relation (`arrowRel_iff_starJointRel_of_unique`).
- *HD4e's specialization theorem* (`contextSpecialization`), at the generated types, for a
  case-defined `p : Γ → A`, a candidate `M` at `A → B` with the arrow shape star by star, and
  `ContextOK p M`. The outputs `t_{k,y}` exist at every closed value of `Γ`
  (`exists_isContextSpecialization`) and are fixed by `p` and `M` (`isContextSpecialization_unique`,
  `groundSplit_eq_of_isContextSpecialization`). The ground split over `V_Γ` with them,
  `groundSplit (genValues Γ) u`, has a star, is R_c-shaped, so typed with well-shaped, disjoint
  splits (`rcShaped_contextSpecialization`), is exhaustive (`exhaustiveAt_contextSpecialization`)
  and a member of `⊢ Γ^⊥, B` (`arrowSequent_contextSpecialization`, IC6), and has the relation
  exactly `R_M ∘ R_p` (`arrowRel_contextSpecialization_iff`). If `M` is functional at the points
  that `p` reaches, its normal form `f°` (#492) is a case-defined arrow, `≃_c` to it, with the same
  relation (`caseArrow_freshNormal_contextSpecialization`). The ground split itself need not be one:
  a fixture of the calibration is not determinate.

**Source contract.**
- The HD4 record, issuecomment-7327782545 (its body, line by line). HD4c, l. 19: "Let p:Γ→A be a
  case-defined arrow; define ContextOK(p,M) := ∀γ∈V_Γ, A_M(p(γ)) is a singleton. Here p(γ) is a
  comparison notation: avoid assuming a function primitive; equivalently for every γ,y such that
  the EXISTING graph probe for p passes, require A_M(y) singleton … Quantification over closed
  values and the anchored counting/selection rule still supplied; not an internal contextual
  judgment yet. An input outside im(p) imposes no condition". HD4d, l. 25: "For case-defined
  u:Δ→Γ, ContextOK(p,M) implies ContextOK(p∘u,M) by #496's relation theorem. If u is surjective on
  closed values the converse holds. More generally for a jointly surjective finite family u_j, the
  contextual predicate holds iff it holds on each p∘u_j. This is a hand descent statement about a
  predicate, not sheaf/descent of dependent types". HD4e, l. 31: "For ContextOK(p,M) and each
  closed γ choose its unique y selected by p's graph probes and unique k selected by the anchored
  probe. Match the guard π_k to y … replace just those variables in output t_k by their matched
  values, leaving fresh output variables unchanged. The resulting t_{k,y} is well-sorted; its
  instance set is exactly {z | R_{M,k}(y,z)} … Build groundSplit indexed by genValues Γ with closed
  guards γ and output t_{k,y}. Nonempty, well-typed, split disjoint and exhaustive by #495's
  groundSplit and IC6 (use fresh contexts per star). Its relation is exactly
  ∃y R_p(γ,y)∧R_M(y,z). This is a new shaped representative relative to p; it does not assert raw M
  is valid, nor that every M is context-repairable. If M is functional at reachable points,
  specialized fibres singleton, so normalize using #492 to CaseArrow". The record's setting, l. 3:
  "Work at generated finite nonempty sorts, apart single-leaf sites, finite per-star typed two-ray
  shape plus optional plain R00 pads; do not assume global split disjointness on the candidate M".
- The H-track record, issuecomment-7326503626, and the review of #497 (its "Next": "prioritize
  H3c/HD3–HD4 operational context and empty-fibre counterexamples").

**What is not claimed.**
- HD4e's "stronger operational cut target" (l. 33), that the residual of `p ; M` is R_c-shaped iff
  `ContextOK`: it needs the per-star generalisation of `CaseTyped.Composition`, a later step. Nor
  HD4e's extensional repair (l. 31: "a separate extensional repair can exist even though ContextOK
  fails"), HD4c's single flat contextual probe (l. 21), or HD4f's comparison with labelled bundles.
- That raw `M` is valid, or that every `M` can be repaired in context: `ContextOK` is a hypothesis.
- That `ContextOK` is a test, a pole, a typing judgement or an internal contextual judgement;
  context extension, comprehension, dependent formation, or descent of dependent types. Nothing
  about HoTT.
- No definition of Gate 0 (`P_sh`, `RcShaped`, `H3_c`, `≃_c`, `IsExecution`, `CompositeExecution`)
  is changed, and no execution rule is added.

**Choices made here.**
- *`ContextOK` at the arrows' placement*: `p` at `arrowLocation κ g a` and `M` at
  `arrowLocation κ a b`, inputs at `(0, [])` and outputs at `(1, [])`, as `CaseTyped.Composition`
  states its arrows. It is stated for any `p`, and for one that is not an arrow it can hold
  vacuously (the empty `p` has no pair); every theorem here assumes `p` case-defined (`CaseArrow`),
  the record's setting.
- *"Exactly one"* is one star index, `∃ k, AdmitsInput … k ∧ ∀ k', AdmitsInput … k' → k' = k`, with
  the reading by anchored classes proved equivalent.
- *The composites* are `CompositeExecution g u p E`, the cut at `Γ`; the universal clauses need no
  `HMGU`, their existence does. The jointly surjective family is indexed by any type; finiteness
  enters only the existence of a family of composites, by `exists_fin_family`.
- *HD4e's outputs are a function of the guard*, `u`, with their contexts `Δ`, as `Realisation`'s
  `groundSplit` takes them, and `IsContextSpecialization` asks them to be `t_{k,y}` at every closed
  value of `Γ`. They are chosen by `Classical.choice` (`exists_isContextSpecialization`): terms have
  no decidable equality to define them by cases on the guard. They are unique on `V_Γ`, so the
  ground split is.
- *`t_{k,y}`'s context* is the admitting star's context cut down to the star's variables
  (`restrictCtx`), HD4e's "fresh contexts per star"; the guard's variables are read off
  `π.varList`, as `exists_instanceSet_fibre` reads them.
- *Hypotheses on `M`*: the arrow shape star by star. HD4e's typing and finite support of `M` are
  not used by the specialization: `AdmitsInput`'s witness types each admitting star, and the ground
  split is indexed by `V_Γ`. Typing is used by the reading by anchored classes only.
- *"It is a case-defined arrow"* is read as #492's normal form being one (`freshNormal`), `≃_c` to
  the ground split, with its relation; the ground split itself is one only when it is
  determinate.

**Choice.** `Classical.choice` is used by HD4d's theorems, through `CaseTyped.Composition`'s
composites (`compositionLemmaA_holds`, `compositionExecutions_holds`; `CompositeExecution` relocates
by `SiteRelocation.relocate`, which chooses): `exists_compositeExecution_of_caseArrow`,
`contextOK_of_compositeExecution`, `contextOK_of_compositeExecution_of_surjective`,
`contextOK_substitution`, `contextOK_iff_of_jointlySurjective` and
`exists_compositeExecution_family`; through D1-b (`equivC_iff_arrowRel`) by
`contextOK_congr_equivC`, and through D-1 (`psh_graphProbe_iff`) by `contextOK_iff_graphProbe`;
through IC6 by `arrowSequent_contextSpecialization` and
`caseArrow_freshNormal_contextSpecialization` (with D1-b's `equivC_freshNormal`); by the choice of
the outputs, and IC6 for the totality of `R_p`, in `exists_isContextSpecialization`; and by
`contextSpecialization`. The rest use none: `ContextOK` and its two readings by star indices and
by anchored classes, `guardSubst`,
`SpecializedOutput` and the star lemmas, `IsContextSpecialization`, the ground split's typing,
shape, exhaustiveness and relation (`arrowRel_contextSpecialization_iff`), and the uniqueness of
the outputs.

**Ledger** (plan §4). Scope: base. Supplied here: `ContextOK` (S0.sequent), HD4c's experimental
predicate, with the HD4 record. Generated here: `contextOK_of_compositeExecution`,
`contextOK_of_compositeExecution_of_surjective` and `contextOK_iff_of_jointlySurjective` (G1.rel,
given S0.*, S1.wire), `contextOK_substitution` (G1.rel, given S0.*, S1.wire, L.hMGU);
`contextOK_congr_equivC` (G1.eqc, given S0.*); `specializedOutput_instanceSet`,
`arrowRel_contextSpecialization_iff` and `contextSpecialization` (G1.rel, given S0.*);
`arrowSequent_contextSpecialization` (G0.exhaustive, given S0.*); and
`caseArrow_freshNormal_contextSpecialization` (G1.D4, given S0.*). Support: the readings by
anchored classes and by graph probes (S0.psh), the composites' existence (S0.exec), `guardSubst`
and `specializedOutput_unique` (S0.pres), the ground split's typing (S0.universe), and the other
lemmas on stars and on the ground split (S0.sequent).

**Imports.** `CaseTyped.AnchoredProbes`, for HD4b (`AdmitsInput`, `AnchoredClassCount`,
`anchoredInputProbe`, `anchoredInputProbe_count`, `payload_eq_of_star`); `CaseTyped.Composition`,
for #496's composites and its relation theorem (`CompositeExecution`, `compositionLemmaA_holds`,
`compositionExecutions_holds`); `CaseTyped.Realisation`, for the ground split (`groundSplit`,
`groundSplit_eq_some`, `groundStar`, `rayTyped_groundStar`, `rcShaped_groundSplit`,
`arrowRel_groundSplit_iff`, `occurs_groundSplit`). Through them: `CaseTyped.DeterminacyCriterion`
(`caseArrow_functional`, and IC6 on R_c-shaped arrows, `arrowSequent_iff_exhaustiveAt`),
`CaseTyped.FreshNormalisation` (#492's `freshNormal`, `rcAdmissible_freshNormal`,
`equivC_freshNormal`, `arrowRel_freshNormal_iff`), `CaseTyped.FreshVariables`
(`freshOutputsOneValue_of_functional`), `CaseTyped.InternalCompleteness`
(`memberIffExhaustive_holds`, `exists_occurs_of_rcShaped`), `CaseTyped.JointRelations`
(`StarJointRel`, `pairValues`, `jointRel_singleton_iff`), `CaseTyped.ArrowRelations` (D1-b's
`equivC_iff_arrowRel`, D-1's `graphProbe` and `psh_graphProbe_iff`, `isValue_of_arrowRel`,
`exhaustiveAt_iff_arrowRel`, `restrictCtx_eq_some`),
`CaseTyped.PointBiorthogonals` (`genValues`, `mem_genValues_iff`, `genValues_nodup`,
`instanceSet_self_of_value`), `CaseTyped.Grounding` (`restrictCtx`, `starVars`,
`RayTyped.restrictCtx`, `InTWith.subst`, `SortOracle.gen`), `CaseTyped.RelationalInvariance`
(`eq_of_subst_eq_of_hasVar`, `RayTyped.ctx_eq`), `CaseTyped.Sorts` (`exists_fin_family`) and
`CaseTyped.ArrowPlacement` (`ArrowShape`, the arrows' location). It imports no calibration module;
`CaseTyped.ContextSpecializationCalibration` imports it, and no other module does.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

/-! ## HD4c: a context given by an actual arrow -/

section Context

variable {S : SortSignature}

/-- **`ContextOK p M`: at each input that `p` reaches, exactly one star of `M` admits it**
(supplied; ledger S0.sequent; HD4c, issuecomment-7327782545, l. 19: "Let p:Γ→A be a case-defined
arrow; define ContextOK(p,M) := ∀γ∈V_Γ, A_M(p(γ)) is a singleton … equivalently for every γ,y such
that the EXISTING graph probe for p passes, require A_M(y) singleton … Quantification over closed
values and the anchored counting/selection rule still supplied; not an internal contextual judgment
yet. An input outside im(p) imposes no condition"). For `p` at `Γ → A`, at the arrows' placement
`arrowLocation κ g a`, and a candidate `M` at `A → B`, at `arrowLocation κ a b`: for every pair
`(γ, y)` of `R_p` (`ArrowRel`), exactly one star index `k` of `M` admits `y` (`AdmitsInput`,
HD4b's `K_M(y)`). An experimental predicate, supplied: the quantification over the closed pairs of
`R_p` and the counting rule, one star index, are given here, not generated by tests; it is not an
internal contextual judgement. It is meant for a case-defined `p` (`CaseArrow`), and every theorem
below assumes one: for such a `p` the pairs of `R_p` are closed values and `R_p` is total and
functional, so one `y` is selected per closed `γ`. With `M` typed and arrow-shaped, the count of
star indices is the count of anchored diagram classes (`contextOK_iff_anchoredClassCount`); and the
pairs of `R_p` are those whose graph probe `p` passes (`contextOK_iff_graphProbe`). -/
def ContextOK (κ : Nat → Option (CaseSort S.Base)) (g a b : Nat)
    (p M : RawConstellation signature) : Prop :=
  ∀ γ y, ArrowRel S (arrowLocation κ g a) (rootSite 0) (rootSite 1) p γ y →
    ∃ k, AdmitsInput S (arrowLocation κ a b) (rootSite 0) M y k ∧
      ∀ k', AdmitsInput S (arrowLocation κ a b) (rootSite 0) M y k' → k' = k

/-- **"Exactly one star admits `y`" in its two readings: one star index, or one anchored class**
(support; ledger S0.psh; HD4c's "A_M(y) singleton", through HD4b's `A_M(y) ≅ K_M(y)`): for a member
typed and arrow-shaped star by star, at a closed value `y` of the input's sort, exactly one star of
`M` admits `y` iff the correct saturated diagrams of `M ⊎ [−i(y)]` anchored at a star of `M` form
exactly one isomorphism class. (⇒) by `anchoredInputProbe_count` with the list `[k]`; (⇐) by
`anchoredInputProbe`: the representative's star admits `y`, and an anchored diagram at any star
that admits `y` is isomorphic to the representative, so anchored at the same star. -/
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

/-- **`ContextOK` in the reading by anchored classes** (support; ledger S0.psh; HD4c: "A_M(p(γ)) is
a singleton"): for `M` typed and arrow-shaped star by star at `A → B`, `ContextOK p M` iff at every
pair `(γ, y)` of `R_p` the anchored diagram classes of `M ⊎ [−i(y)]` number exactly one
(`exactlyOne_admitsInput_iff_anchoredClassCount`), `y` being a closed value of `A`
(`isValue_of_arrowRel`). -/
theorem contextOK_iff_anchoredClassCount (O : SortOracle S) {κ : Nat → Option (CaseSort S.Base)}
    {g a b : Nat} {G A : CaseSort S.Base} (hg : κ g = some G) (ha : κ a = some A)
    {p M : RawConstellation signature} (hM : ArrowShape (rootSite 0) (rootSite 1) M)
    (hMT : Typed S (arrowLocation κ a b) M) :
    ContextOK κ g a b p M ↔
      ∀ γ y, ArrowRel S (arrowLocation κ g a) (rootSite 0) (rootSite 1) p γ y →
        AnchoredClassCount (arrowLocation κ a b) (rootSite 0) M y 1 := by
  have hi : (arrowLocation κ a b).CaseTypedAt (rootSite 0) A :=
    ⟨arrowLocation_sites.mpr (.inl rfl), arrowLocation_sortAt_input.trans ha⟩
  refine forall_congr' fun γ => forall_congr' fun y => imp_congr_right fun h => ?_
  exact exactlyOne_admitsInput_iff_anchoredClassCount O rootSite_zero_ne_one hi hM hMT
    (isValue_of_arrowRel (arrowLocation_sortAt_input.trans hg)
      (arrowLocation_sortAt_output.trans ha) h).2

/-- **`ContextOK` with the reachable inputs read off `p`'s graph probes** (support; ledger S0.psh;
HD4c, l. 19: "equivalently for every γ,y such that the EXISTING graph probe for p passes, require
A_M(y) singleton … This defines the reachable inputs through ordinary stellar probes; no additional
arbitrary subset is supplied"): for a case-defined `p`, `ContextOK p M` iff, for all closed values
`γ` of `Γ` and `y` of `A` such that `p` passes D-1's graph probe `[−i(γ)] ⊎ [+o(y)]` (`P_sh`),
exactly one star of `M` admits `y`; the probe passes exactly at the pairs of `R_p`
(`psh_graphProbe_iff`). -/
theorem contextOK_iff_graphProbe (O : SortOracle S) {κ : Nat → Option (CaseSort S.Base)}
    {g a b : Nat} {G A : CaseSort S.Base} (hg : κ g = some G) (ha : κ a = some A)
    {p M : RawConstellation signature} (hp : CaseArrow κ g a p) :
    ContextOK κ g a b p M ↔
      ∀ γ y, IsValue S G γ → IsValue S A y →
        PSh (arrowLocation κ g a) p (graphProbe (rootSite 0) (rootSite 1) γ y) →
        ∃ k, AdmitsInput S (arrowLocation κ a b) (rootSite 0) M y k ∧
          ∀ k', AdmitsInput S (arrowLocation κ a b) (rootSite 0) M y k' → k' = k := by
  have hrc := hp.1.toRcShaped
  have hne := exists_occurs_of_rcShaped hrc
  constructor
  · intro hok γ y hγ hy hpsh
    exact hok γ y ((psh_graphProbe_iff O hg ha hrc hne hγ hy).mp hpsh)
  · intro h γ y hpy
    obtain ⟨hγ, hy⟩ := isValue_of_arrowRel (arrowLocation_sortAt_input.trans hg)
      (arrowLocation_sortAt_output.trans ha) hpy
    exact h γ y hγ hy ((psh_graphProbe_iff O hg ha hrc hne hγ hy).mpr hpy)

end Context

/-! ## HD4d: `ContextOK` is local under substitution

For case-defined `u : Δ → Γ` and `p : Γ → A`, the composites of `u` then `p` are the executions of
`CaseTyped.Composition` (`CompositeExecution g u p E`, the cut at `Γ`), stated as `Composition`'s
theorems state them: every composite, for every relocation and representative that the execution
admits, and their existence apart, under `HMGU`. The statements are about the predicate
`ContextOK` along a substitution, not descent of dependent types. -/

section Substitution

variable {κ : Nat → Option (CaseSort genSignature.Base)} {d g a b : Nat}
  {D G A : CaseSort genSignature.Base} {u p M : RawConstellation signature}

/-- **Composites of case-defined arrows exist, with principal unifiers** (support; ledger S0.exec;
the review of #474's rule that a law over executions be paired with their existence): R00's
relocations of a composite and an execution of the wired cut for them, by
`compositionExecutions_holds`. -/
theorem exists_compositeExecution_of_caseArrow (hMGU : HMGU) (hd : κ d = some D)
    (hg : κ g = some G) (ha : κ a = some A) (hu : CaseArrow κ d g u) (hp : CaseArrow κ g a p) :
    ∃ E, CompositeExecution g u p E := by
  obtain ⟨⟨ρ₀, ρ₁, hρ⟩, hex, -⟩ :=
    compositionExecutions_holds hMGU κ d g a D G A hd hg ha u p hu hp
  obtain ⟨E, hE⟩ := hex ρ₀ ρ₁ hρ
  exact ⟨E, ρ₀, ρ₁, hρ, hE⟩

/-- **`ContextOK p M` passes to every composite of `u` then `p`** (generated; ledger G1.rel, given
S0.*, S1.wire; HD4d, issuecomment-7327782545, l. 25: "For case-defined u:Δ→Γ, ContextOK(p,M)
implies ContextOK(p∘u,M) by #496's relation theorem"): an input that the composite reaches is one
that `p` reaches, since its relation is `R_p ∘ R_u` (Lemma A, `compositionLemmaA_holds`). For every
composite `E`; that one exists is `exists_compositeExecution_of_caseArrow`, under `HMGU`. -/
theorem contextOK_of_compositeExecution (hd : κ d = some D) (hg : κ g = some G)
    (ha : κ a = some A) (hu : CaseArrow κ d g u) (hp : CaseArrow κ g a p)
    (hok : ContextOK κ g a b p M) {E : RawConstellation signature}
    (hE : CompositeExecution g u p E) : ContextOK κ d a b E M := by
  intro δ y hEy
  obtain ⟨γ, -, hpy⟩ :=
    (((compositionLemmaA_holds κ d g a D G A hd hg ha u p hu hp).2 E hE).2 δ y).mp hEy
  exact hok γ y hpy

/-- **With `u` surjective on closed values, `ContextOK` returns from a composite** (generated;
ledger G1.rel, given S0.*, S1.wire; HD4d, l. 25: "If u is surjective on closed values the converse
holds"): a pair `(γ, y)` of `R_p` has `γ` a closed value of `Γ` (`isValue_of_arrowRel`), so some
`δ` with `(δ, γ)` in `R_u`, and `(δ, y)` is in the composite's relation (Lemma A). -/
theorem contextOK_of_compositeExecution_of_surjective (hd : κ d = some D) (hg : κ g = some G)
    (ha : κ a = some A) (hu : CaseArrow κ d g u) (hp : CaseArrow κ g a p)
    (hsurj : ∀ γ, IsValue genSignature G γ →
      ∃ δ, ArrowRel genSignature (arrowLocation κ d g) (rootSite 0) (rootSite 1) u δ γ)
    {E : RawConstellation signature} (hE : CompositeExecution g u p E)
    (hok : ContextOK κ d a b E M) : ContextOK κ g a b p M := by
  intro γ y hpy
  obtain ⟨δ, hδ⟩ := hsurj γ (isValue_of_arrowRel (arrowLocation_sortAt_input.trans hg)
    (arrowLocation_sortAt_output.trans ha) hpy).1
  exact hok δ y ((((compositionLemmaA_holds κ d g a D G A hd hg ha u p hu hp).2 E hE).2 δ
    y).mpr ⟨γ, hδ, hpy⟩)

/-- **HD4d's locality of `ContextOK` under substitution** (generated; ledger G1.rel, given S0.*,
S1.wire, L.hMGU; HD4d, l. 25: "For case-defined u:Δ→Γ, ContextOK(p,M) implies ContextOK(p∘u,M) by
#496's relation theorem. If u is surjective on closed values the converse holds … This is a hand
descent statement about a predicate, not sheaf/descent of dependent types"), for case-defined
`u : Δ → Γ` and `p : Γ → A` between generated types:
- with principal unifiers, a composite of `u` then `p` exists
  (`exists_compositeExecution_of_caseArrow`);
- for every composite `E`, `ContextOK p M` implies `ContextOK E M`
  (`contextOK_of_compositeExecution`);
- if `u` is surjective on closed values, then for every composite `E`, `ContextOK E M` iff
  `ContextOK p M` (`contextOK_of_compositeExecution_of_surjective`).

The two universal clauses need no principal unifiers, and the first clause keeps them from holding
by vacuity. A statement about the predicate along `u`, not descent of dependent types. -/
theorem contextOK_substitution (hd : κ d = some D) (hg : κ g = some G) (ha : κ a = some A)
    (hu : CaseArrow κ d g u) (hp : CaseArrow κ g a p) :
    (HMGU → ∃ E, CompositeExecution g u p E) ∧
      (∀ E, CompositeExecution g u p E → ContextOK κ g a b p M → ContextOK κ d a b E M) ∧
      ((∀ γ, IsValue genSignature G γ →
          ∃ δ, ArrowRel genSignature (arrowLocation κ d g) (rootSite 0) (rootSite 1) u δ γ) →
        ∀ E, CompositeExecution g u p E → (ContextOK κ d a b E M ↔ ContextOK κ g a b p M)) :=
  ⟨fun hMGU => exists_compositeExecution_of_caseArrow hMGU hd hg ha hu hp,
    fun _ hE hok => contextOK_of_compositeExecution hd hg ha hu hp hok hE,
    fun hsurj _ hE => ⟨contextOK_of_compositeExecution_of_surjective hd hg ha hu hp hsurj hE,
      fun hok => contextOK_of_compositeExecution hd hg ha hu hp hok hE⟩⟩

/-- **A jointly surjective family: `ContextOK p M` iff it holds along each member** (generated;
ledger G1.rel, given S0.*, S1.wire; HD4d, l. 25: "More generally for a jointly surjective finite
family u_j, the contextual predicate holds iff it holds on each p∘u_j"): for case-defined
`u_j : Δ_j → Γ` whose relations together reach every closed value of `Γ`, and a composite `E_j` of
each `u_j` then `p`, `ContextOK p M` iff `ContextOK E_j M` for every `j`. Any index type: finiteness
is not used here, only for a family of composites to exist (`exists_compositeExecution_family`). -/
theorem contextOK_iff_of_jointlySurjective {ι : Type} {ds : ι → Nat}
    {Ds : ι → CaseSort genSignature.Base} (hds : ∀ j, κ (ds j) = some (Ds j))
    (hg : κ g = some G) (ha : κ a = some A) {us : ι → RawConstellation signature}
    (hus : ∀ j, CaseArrow κ (ds j) g (us j)) (hp : CaseArrow κ g a p)
    (hjoint : ∀ γ, IsValue genSignature G γ → ∃ j δ,
      ArrowRel genSignature (arrowLocation κ (ds j) g) (rootSite 0) (rootSite 1) (us j) δ γ)
    {Es : ι → RawConstellation signature} (hEs : ∀ j, CompositeExecution g (us j) p (Es j)) :
    ContextOK κ g a b p M ↔ ∀ j, ContextOK κ (ds j) a b (Es j) M := by
  constructor
  · intro hok j
    exact contextOK_of_compositeExecution (hds j) hg ha (hus j) hp hok (hEs j)
  · intro hall γ y hpy
    obtain ⟨j, δ, hδ⟩ := hjoint γ (isValue_of_arrowRel (arrowLocation_sortAt_input.trans hg)
      (arrowLocation_sortAt_output.trans ha) hpy).1
    exact hall j δ y ((((compositionLemmaA_holds κ (ds j) g a (Ds j) G A (hds j) hg ha (us j) p
      (hus j) hp).2 (Es j) (hEs j)).2 δ y).mpr ⟨γ, hδ, hpy⟩)

/-- **`ContextOK p M` depends on `p` only through its `≃_c`-class** (generated; ledger G1.eqc, given
S0.*; HD4d, l. 25: "It is independent of p's representative by D1-b; it cannot be independent of
arbitrary unshaped M modulo existing EquivC (HD4a)"): for case-defined `p` and `p'` with
`p ≃_c p'`, the relations are equal (D1-b, `equivC_iff_arrowRel`), and `ContextOK` reads `p` through
its relation only. The other half, that `ContextOK f` is no function of the raw `≃_c`-class of `M`,
is the calibration's `contextOK_ctxRepeat`. -/
theorem contextOK_congr_equivC (hg : κ g = some G) (ha : κ a = some A)
    {p' : RawConstellation signature} (hp : CaseArrow κ g a p) (hp' : CaseArrow κ g a p')
    (h : EquivC (arrowLocation κ g a) p p') : ContextOK κ g a b p M ↔ ContextOK κ g a b p' M := by
  have hrel := (equivC_iff_arrowRel SortOracle.gen hg ha hp.1.toRcShaped hp'.1.toRcShaped
    (exists_occurs_of_rcShaped hp.1.toRcShaped) (exists_occurs_of_rcShaped hp'.1.toRcShaped)).mp h
  exact ⟨fun hok γ y hy => hok γ y ((hrel γ y).mpr hy),
    fun hok γ y hy => hok γ y ((hrel γ y).mp hy)⟩

/-- **A finite family of composites exists, with principal unifiers** (support; ledger S0.exec):
one composite of each `u_j` then `p`, chosen for each `j` of `Fin n` without choice
(`exists_fin_family`), each by `exists_compositeExecution_of_caseArrow`. -/
theorem exists_compositeExecution_family (hMGU : HMGU) {n : Nat} {ds : Fin n → Nat}
    {Ds : Fin n → CaseSort genSignature.Base} (hds : ∀ j, κ (ds j) = some (Ds j))
    (hg : κ g = some G) (ha : κ a = some A) {us : Fin n → RawConstellation signature}
    (hus : ∀ j, CaseArrow κ (ds j) g (us j)) (hp : CaseArrow κ g a p) :
    ∃ Es : Fin n → RawConstellation signature, ∀ j, CompositeExecution g (us j) p (Es j) :=
  exists_fin_family fun j => exists_compositeExecution_of_caseArrow hMGU (hds j) hg ha (hus j) hp

end Substitution

/-! ## HD4e: one star specialized at an input

HD4e's `t_{k,y}`: "Match the guard π_k to y. Matching a closed term fixes the assignment on Var(π_k)
uniquely (structural substitution equality); replace just those variables in output t_k by their
matched values, leaving fresh output variables unchanged … its instance set is exactly
{z | R_{M,k}(y,z)}". At any sort signature, for a member with the arrow shape star by star. -/

section Star

variable {S : SortSignature} {L : Location S} {i o : StableSite} {M : RawConstellation signature}

/-- **The variables of the guard `π` sent to their matched values under `σ`, every other variable
kept** (support; ledger S0.pres; HD4e: "replace just those variables in output t_k by their matched
values, leaving fresh output variables unchanged"). Read off `π.varList`, as
`exists_instanceSet_fibre` does, so with no choice. -/
def guardSubst (π : Term signature) (σ : Nat → Term signature) : Nat → Term signature :=
  fun x => if x ∈ π.varList then σ x else .var x

variable (S) in
/-- **`v`, under the sort context `Δ`, is HD4e's `t_{k,y}`** (support; ledger S0.sequent; HD4e,
issuecomment-7327782545, l. 31): star `k` of `M` holds the guard `+i(π)` and the output `−o(t)`; a
sort context `Γ` types the star and a closed sorted `σ` sends `π` to `y`; `v` is `t` with exactly
the guard's variables sent to their values under `σ` (`guardSubst`), and `Δ` is `Γ` cut down to the
star's variables (`restrictCtx`), "fresh contexts per star". The star then admits `y`
(`admitsInput_of_specializedOutput`); `Δ` and `v` are fixed by `k` and `y`
(`specializedOutput_unique`). -/
def SpecializedOutput (L : Location S) (i o : StableSite) (M : RawConstellation signature)
    (y : Term signature) (k : Nat) (Δ : SortCtx S) (v : Term signature) : Prop :=
  ∃ (s : RawStar signature) (Γ : SortCtx S) (p q : Fin s.1) (π t : Term signature)
    (σ : Nat → Term signature), M k = some s ∧ (∀ j, RayTyped S L Γ (s.2 j)) ∧
    s.2 p = LocalisedStellar.siteRay true i π ∧ s.2 q = LocalisedStellar.siteRay false o t ∧
    ClosedSorted S Γ σ ∧ Term.subst σ π = y ∧ Δ = restrictCtx Γ s ∧
      v = Term.subst (guardSubst π σ) t

/-- **A star that realises a pair admits its input** (support; ledger S0.sequent): with the arrow
shape, the star's input ray is sent to the pair's input by the realising substitution. -/
theorem admitsInput_of_starJointRel (hM : ArrowShape i o M) {k : Nat} {s : RawStar signature}
    (hs : M k = some s) {y z : Term signature} (h : StarJointRel S L i [o] s (pairValues y z)) :
    AdmitsInput S L i M y k := by
  obtain ⟨Γ, hΓ, σ, hσ, hin, -⟩ := h
  have hk : Occurs M k := by
    unfold Occurs
    rw [hs]
    rfl
  obtain ⟨p, π, hp⟩ := hM.input k hk
  obtain ⟨p', hp', -⟩ := exists_of_starRayAt ((rayRef_eq_rayAt hs p).symm.trans hp)
  exact ⟨s, Γ, p', π, hs, hΓ, hp', σ, hσ, hin p' π hp'⟩

/-- **With one star admitting `y`, the outputs related to `y` are that star's** (support; ledger
S0.sequent): a star that realises `(y, z)` admits `y` (`admitsInput_of_starJointRel`), so it is the
one; and `R_M` is the joint relation with one output (`jointRel_singleton_iff`). No split
disjointness is used: uniqueness is assumed at `y` alone. -/
theorem arrowRel_iff_starJointRel_of_unique (hM : ArrowShape i o M) {y : Term signature}
    {k : Nat} (hk : ∀ k', AdmitsInput S L i M y k' → k' = k) (z : Term signature) :
    ArrowRel S L i o M y z ↔ ∃ s, M k = some s ∧ StarJointRel S L i [o] s (pairValues y z) := by
  constructor
  · intro h
    obtain ⟨k', s, hs, hsj⟩ := (jointRel_singleton_iff hM (pairValues y z)).mpr h
    obtain rfl := hk k' (admitsInput_of_starJointRel hM hs hsj)
    exact ⟨s, hs, hsj⟩
  · rintro ⟨s, hs, hsj⟩
    exact (jointRel_singleton_iff hM (pairValues y z)).mp ⟨k, s, hs, hsj⟩

/-- **The star of `t_{k,y}` admits `y`** (support; ledger S0.sequent). -/
theorem admitsInput_of_specializedOutput {y : Term signature} {k : Nat} {Δ : SortCtx S}
    {v : Term signature} (h : SpecializedOutput S L i o M y k Δ v) : AdmitsInput S L i M y k := by
  obtain ⟨s, Γ, p, -, π, -, σ, hs, hΓ, hp, -, hσ, hπ, -⟩ := h
  exact ⟨s, Γ, p, π, hs, hΓ, hp, σ, hσ, hπ⟩

/-- **A star that admits `y` has its `t_{k,y}`** (support; ledger S0.sequent; HD4e: "Match the guard
π_k to y"): the admitting substitution matches the guard, and the arrow shape gives the output ray.
-/
theorem exists_specializedOutput (hM : ArrowShape i o M) {y : Term signature} {k : Nat}
    (h : AdmitsInput S L i M y k) : ∃ Δ v, SpecializedOutput S L i o M y k Δ v := by
  obtain ⟨s, Γ, p, π, hs, hΓ, hp, σ, hσ, hπ⟩ := h
  have hk : Occurs M k := by
    unfold Occurs
    rw [hs]
    rfl
  obtain ⟨q, t, hq⟩ := hM.output k hk
  obtain ⟨q', hq', -⟩ := exists_of_starRayAt ((rayRef_eq_rayAt hs q).symm.trans hq)
  exact ⟨_, _, s, Γ, p, q', π, t, σ, hs, hΓ, hp, hq', hσ, hπ, rfl, rfl⟩

/-- **`t_{k,y}` and its context are fixed by `k` and `y`** (support; ledger S0.pres; HD4e: "Matching
a closed term fixes the assignment on Var(π_k) uniquely (structural substitution equality)"): with
the arrow shape, the guard and the output are the star's one input and one output payloads, two
matching substitutions agree on the guard's variables (`eq_of_subst_eq_of_hasVar`), and two
contexts typing the star agree on its variables (`RayTyped.ctx_eq`). -/
theorem specializedOutput_unique (hM : ArrowShape i o M) {y : Term signature} {k : Nat}
    {Δ Δ' : SortCtx S} {v v' : Term signature} (h : SpecializedOutput S L i o M y k Δ v)
    (h' : SpecializedOutput S L i o M y k Δ' v') : Δ = Δ' ∧ v = v' := by
  obtain ⟨s, Γ, p, q, π, t, σ, hs, hΓ, hp, hq, -, hπ, rfl, rfl⟩ := h
  obtain ⟨s', Γ', p', q', π', t', σ', hs', hΓ', hp', hq', -, hπ', rfl, rfl⟩ := h'
  obtain rfl : s = s' := Option.some.inj (hs.symm.trans hs')
  have hk₀ : M.rayRef k p.val = some (LocalisedStellar.siteRay true i π) := by
    rw [rayRef_eq_rayAt hs, starRayAt_val, hp]
  have hk₁ : M.rayRef k q.val = some (LocalisedStellar.siteRay false o t) := by
    rw [rayRef_eq_rayAt hs, starRayAt_val, hq]
  obtain rfl : π' = π := payload_eq_of_star hM hs hp' hk₀
  obtain rfl : t' = t := payload_eq_of_star hM hs hq' hk₁
  refine ⟨funext fun x => ?_, Term.subst_congr_hasVar _ _ fun x _ => ?_⟩
  · show (if x ∈ starVars s then Γ x else none) = (if x ∈ starVars s then Γ' x else none)
    by_cases hm : x ∈ starVars s
    · rw [ite_eq_left hm, ite_eq_left hm]
      obtain ⟨j, hj⟩ := mem_starVars.mp hm
      exact (hΓ j).ctx_eq (hΓ' j) hj
    · rw [ite_eq_right hm, ite_eq_right hm]
  · show (if x ∈ π'.varList then σ x else .var x) = (if x ∈ π'.varList then σ' x else .var x)
    by_cases hm : x ∈ π'.varList
    · rw [ite_eq_left hm, ite_eq_left hm]
      exact eq_of_subst_eq_of_hasVar (hπ.trans hπ'.symm) (Term.hasVar_of_mem_varList hm)
    · rw [ite_eq_right hm, ite_eq_right hm]

/-- **`t_{k,y}` is a term of `T_B`, and its instances are the outputs that star `k` relates to `y`**
(generated; ledger G1.rel, given S0.*; HD4e, l. 31: "The resulting t_{k,y} is well-sorted; its
instance set is exactly {z | R_{M,k}(y,z)}: forward extend any assignment of remaining variables
with fixed guard values, backward restrict a witness matching y"): for a member with the arrow
shape star by star, at a case-typed input and an output of sort `B`. `R_{M,k}` is `StarJointRel` at
star `k`. Forwards, an instance under `θ` is realised by `θ` with the guard's variables sent to
their values; backwards, a witness agrees with the matching substitution on the guard's variables,
both sending the guard to `y`. The argument of `exists_instanceSet_fibre`, at one star, with no
split disjointness. -/
theorem specializedOutput_instanceSet (hcti : L.IsCaseTyped i) {B : CaseSort S.Base}
    (ho : L.sortAt o = some B) (hM : ArrowShape i o M) {y : Term signature} {k : Nat}
    {Δ : SortCtx S} {v : Term signature} (h : SpecializedOutput S L i o M y k Δ v) :
    InT S Δ B v ∧ ∀ z, InstanceSet S Δ v z ↔
      ∃ s, M k = some s ∧ StarJointRel S L i [o] s (pairValues y z) := by
  obtain ⟨s, Γ, p, q, π, t, σ, hs, hΓ, hp, hq, hσ, hπ, rfl, rfl⟩ := h
  have hΓc : ∀ j, RayTyped S L (restrictCtx Γ s) (s.2 j) := RayTyped.restrictCtx hΓ
  have hσc : ClosedSorted S (restrictCtx Γ s) σ := fun x s' hx =>
    hσ x s' (restrictCtx_eq_some hx).2
  obtain ⟨τi, -, hτi⟩ := hcti
  have hπT : InT S (restrictCtx Γ s) τi π := inT_of_rayTyped hτi (hp ▸ hΓc p)
  have htT : InT S (restrictCtx Γ s) B t := inT_of_rayTyped ho (hq ▸ hΓc q)
  have hground : ∀ x, x ∈ π.varList → Term.Ground (σ x) := fun x hm => by
    obtain ⟨s', hs', -⟩ := InTWith.exists_of_hasVar hπT (Term.hasVar_of_mem_varList hm)
    exact ground_of_isValue (hσc x s' hs')
  have key : ∀ θ : Nat → Term signature, Term.subst θ (Term.subst (guardSubst π σ) t) =
      Term.subst (fun x => if x ∈ π.varList then σ x else θ x) t := by
    intro θ
    rw [SourceDualDescent.subst_subst]
    refine Term.subst_congr_hasVar _ _ fun x _ => ?_
    show Term.subst θ (if x ∈ π.varList then σ x else .var x) =
      (if x ∈ π.varList then σ x else θ x)
    by_cases hm : x ∈ π.varList
    · rw [ite_eq_left hm, ite_eq_left hm, LocalisedStellar.subst_eq_self_of_ground (hground x hm)]
    · rw [ite_eq_right hm, ite_eq_right hm]
      rfl
  have hk₀ : M.rayRef k p.val = some (LocalisedStellar.siteRay true i π) := by
    rw [rayRef_eq_rayAt hs, starRayAt_val, hp]
  have hk₁ : M.rayRef k q.val = some (LocalisedStellar.siteRay false o t) := by
    rw [rayRef_eq_rayAt hs, starRayAt_val, hq]
  refine ⟨InTWith.subst htT fun x s' hx => ?_, fun z => ⟨?_, ?_⟩⟩
  · show InTWith S (Z2Var S (restrictCtx Γ s)) s' (if x ∈ π.varList then σ x else .var x)
    by_cases hm : x ∈ π.varList
    · rw [ite_eq_left hm]
      exact InTWith.mono (fun _ _ h => h.elim) (hσc x s' hx.1)
    · rw [ite_eq_right hm]
      exact .var hx
  · rintro ⟨θ, hθ, rfl⟩
    refine ⟨s, hs, restrictCtx Γ s, hΓc, fun x => if x ∈ π.varList then σ x else θ x,
      fun x s' hx => ?_, fun j π' hj => ?_, fun n hn j t' hj => ?_⟩
    · show IsValue S s' (if x ∈ π.varList then σ x else θ x)
      by_cases hm : x ∈ π.varList
      · rw [ite_eq_left hm]
        exact hσc x s' hx
      · rw [ite_eq_right hm]
        exact hθ x s' hx
    · show Term.subst _ π' = y
      rw [payload_eq_of_star hM hs hj hk₀, ← hπ]
      exact Term.subst_congr_hasVar _ _ fun x hx => ite_eq_left (Term.mem_varList hx)
    · obtain rfl : n = 0 := by simp only [List.length_singleton] at hn; omega
      show Term.subst _ t' = Term.subst θ (Term.subst (guardSubst π σ) t)
      rw [payload_eq_of_star hM hs hj hk₁, key]
  · rintro ⟨s', hs', Γ', hΓ', σ', hσ', hin, hout⟩
    obtain rfl : s' = s := Option.some.inj (hs'.symm.trans hs)
    have hπ' : Term.subst σ' π = y := hin p π hp
    have ht' : Term.subst σ' t = z := hout 0 (by simp) q t hq
    refine ⟨σ', fun x s₀ hx => ?_, ?_⟩
    · obtain ⟨hm, hΓx⟩ := restrictCtx_eq_some hx
      obtain ⟨j, hj⟩ := mem_starVars.mp hm
      exact hσ' x s₀ (((hΓ' j).ctx_eq (hΓ j) hj).trans hΓx)
    · rw [key, ← ht']
      refine Term.subst_congr_hasVar _ _ fun x _ => ?_
      by_cases hm : x ∈ π.varList
      · rw [ite_eq_left hm]
        exact eq_of_subst_eq_of_hasVar (hπ.trans hπ'.symm) (Term.hasVar_of_mem_varList hm)
      · exact ite_eq_right hm

end Star

/-! ## HD4e: the specialization of `M` along `p`, as a ground split

HD4e's construction, at the generated types: "Build groundSplit indexed by genValues Γ with closed
guards γ and output t_{k,y}. Nonempty, well-typed, split disjoint and exhaustive by #495's
groundSplit and IC6 (use fresh contexts per star). Its relation is exactly ∃y R_p(γ,y)∧R_M(y,z) …
If M is functional at reachable points, specialized fibres singleton, so normalize using #492 to
CaseArrow". The outputs and their contexts are functions of the guard, `u` and `Δ`, which
`IsContextSpecialization` asks to be HD4e's at every closed value of `Γ`; they exist
(`exists_isContextSpecialization`, by choice, terms having no decidable equality) and are fixed by
`p` and `M` at every value (`isContextSpecialization_unique`), so the ground split is
(`groundSplit_eq_of_isContextSpecialization`). -/

variable (κ : Nat → Option (CaseSort genSignature.Base)) (g a b : Nat)
  (G : CaseSort genSignature.Base) (p M : RawConstellation signature) in
/-- **The outputs of HD4e's ground split** (support; ledger S0.sequent; HD4e, l. 31: "For
ContextOK(p,M) and each closed γ choose its unique y selected by p's graph probes and unique k
selected by the anchored probe … Build groundSplit indexed by genValues Γ with closed guards γ and
output t_{k,y}"): at every closed value `γ` of `Γ`, for `p` at `Γ → A` and `M` at `A → B`, the
output `u γ`, under the context `Δ γ`, is `t_{k,y}` (`SpecializedOutput`) for a pair `(γ, y)` of
`R_p` and a star `k` of `M`, which then admits `y`. Under `ContextOK p M`, with `p` case-defined,
`y` and `k` are the unique ones. -/
def IsContextSpecialization (Δ : Term signature → SortCtx genSignature)
    (u : Term signature → Term signature) : Prop :=
  ∀ γ, γ ∈ genValues G → ∃ y k,
    ArrowRel genSignature (arrowLocation κ g a) (rootSite 0) (rootSite 1) p γ y ∧
      SpecializedOutput genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) M y k (Δ γ)
        (u γ)

section Specialization

variable {κ : Nat → Option (CaseSort genSignature.Base)} {g a b : Nat}
  {G A B : CaseSort genSignature.Base} {p M : RawConstellation signature}
  {Δ : Term signature → SortCtx genSignature} {u : Term signature → Term signature}

/-- **The guards and outputs of HD4e's ground split are typed** (support; ledger S0.universe): each
guard is a closed value of `Γ`, each output a term of `T_B` under its context
(`specializedOutput_instanceSet`). -/
theorem contextSpecialization_dom (ha : κ a = some A) (hb : κ b = some B)
    (hM : ArrowShape (rootSite 0) (rootSite 1) M) (hu : IsContextSpecialization κ g a b G p M Δ u) :
    ∀ c ∈ genValues G, IsValue genSignature G c ∧ InT genSignature (Δ c) B (u c) := by
  intro c hc
  obtain ⟨y, k, -, hspec⟩ := hu c hc
  exact ⟨mem_genValues_iff.mp hc, (specializedOutput_instanceSet (arrowLocation_isCaseTyped ha hb).1
    (arrowLocation_sortAt_output.trans hb) hM hspec).1⟩

/-- **HD4e's ground split is R_c-shaped** (support; ledger S0.sequent; HD4e: "Nonempty,
well-typed, split disjoint … by #495's groundSplit"): `rcShaped_groundSplit`, its guards the
distinct closed values of `Γ` (`genValues_nodup`), a nonempty list (`isValue_genValue`). So it is
typed at `Γ → B`, with well-shaped, disjoint splits. -/
theorem rcShaped_contextSpecialization (hg : κ g = some G) (ha : κ a = some A)
    (hb : κ b = some B) (hM : ArrowShape (rootSite 0) (rootSite 1) M)
    (hu : IsContextSpecialization κ g a b G p M Δ u) :
    RcShaped κ (arrowPlacement g b) (groundSplit (genValues G) u) :=
  rcShaped_groundSplit hg hb (List.ne_nil_of_mem (mem_genValues_iff.mpr (isValue_genValue G)))
    (genValues_nodup G) (contextSpecialization_dom ha hb hM hu)

/-- **HD4e's ground split is exhaustive** (support; ledger S0.sequent; HD4e: "exhaustive"): every
closed value of `Γ` is the guard of its own star, an instance of itself under the star's context
(`instanceSet_self_of_value`). -/
theorem exhaustiveAt_contextSpecialization (hg : κ g = some G) (ha : κ a = some A)
    (hb : κ b = some B) (hM : ArrowShape (rootSite 0) (rootSite 1) M)
    (hu : IsContextSpecialization κ g a b G p M Δ u) :
    ExhaustiveAt genSignature (arrowLocation κ g b) (rootSite 0) G
      (groundSplit (genValues G) u) := by
  intro c hc
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp (mem_genValues_iff.mpr hc)
  have hcd := contextSpecialization_dom ha hb hM hu c (mem_genValues_iff.mpr hc)
  exact ⟨k, groundStar c (u c), Δ c, ⟨0, Nat.zero_lt_two⟩, c, groundSplit_eq_some.mpr ⟨c, hk, rfl⟩,
    rayTyped_groundStar hg hb hcd.1 hcd.2, rfl, instanceSet_self_of_value hc⟩

/-- **The relation of HD4e's ground split is `R_M ∘ R_p`** (generated; ledger G1.rel, given S0.*;
HD4e, l. 31: "Its relation is exactly ∃y R_p(γ,y)∧R_M(y,z)"), for a case-defined `p` at `Γ → A`, a
candidate `M` at `A → B` with the arrow shape star by star and `ContextOK p M`. The ground split
relates `γ` to `z` iff `γ` is a closed value of `Γ` and `z` an instance of `t_{k,y}`
(`arrowRel_groundSplit_iff`), iff `(y, z)` is realised by star `k`
(`specializedOutput_instanceSet`), iff `(y, z)` is in `R_M`, star `k` being the one star that
admits `y` (`ContextOK`, `arrowRel_iff_starJointRel_of_unique`); and `y` is the one value that `p`
relates to `γ` (`caseArrow_functional`). No split disjointness of `M`, no typing of `M` beyond its
admitting stars, and no finite support of `M`: the ground split is indexed by `V_Γ`. -/
theorem arrowRel_contextSpecialization_iff (hg : κ g = some G) (ha : κ a = some A)
    (hb : κ b = some B) (hp : CaseArrow κ g a p) (hM : ArrowShape (rootSite 0) (rootSite 1) M)
    (hok : ContextOK κ g a b p M) (hu : IsContextSpecialization κ g a b G p M Δ u)
    (γ z : Term signature) :
    ArrowRel genSignature (arrowLocation κ g b) (rootSite 0) (rootSite 1)
        (groundSplit (genValues G) u) γ z ↔
      ∃ y, ArrowRel genSignature (arrowLocation κ g a) (rootSite 0) (rootSite 1) p γ y ∧
        ArrowRel genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) M y z := by
  have hcti := (arrowLocation_isCaseTyped ha hb).1
  have ho : (arrowLocation κ a b).sortAt (rootSite 1) = some B :=
    arrowLocation_sortAt_output.trans hb
  rw [arrowRel_groundSplit_iff hg hb (contextSpecialization_dom ha hb hM hu)]
  constructor
  · rintro ⟨hγ, hz⟩
    obtain ⟨y, k, hpy, hspec⟩ := hu γ hγ
    obtain ⟨s, hs, hsj⟩ := ((specializedOutput_instanceSet hcti ho hM hspec).2 z).mp hz
    exact ⟨y, hpy, (jointRel_singleton_iff hM (pairValues y z)).mp ⟨k, s, hs, hsj⟩⟩
  · rintro ⟨y', hpy', hMyz⟩
    have hγ : γ ∈ genValues G := mem_genValues_iff.mpr (isValue_of_arrowRel
      (arrowLocation_sortAt_input.trans hg) (arrowLocation_sortAt_output.trans ha) hpy').1
    obtain ⟨y, k, hpy, hspec⟩ := hu γ hγ
    have hyy : y' = y := (caseArrow_functional hg ha hp).2.2 γ y' y hpy' hpy
    rw [hyy] at hMyz
    obtain ⟨k₀, -, huniq⟩ := hok γ y hpy
    have hk : ∀ k', AdmitsInput genSignature (arrowLocation κ a b) (rootSite 0) M y k' → k' = k :=
      fun k' hk' => (huniq k' hk').trans (huniq k (admitsInput_of_specializedOutput hspec)).symm
    exact ⟨hγ, ((specializedOutput_instanceSet hcti ho hM hspec).2 z).mpr
      ((arrowRel_iff_starJointRel_of_unique hM hk z).mp hMyz)⟩

/-- **HD4e's ground split is a member of `⊢ Γ^⊥, B`** (generated; ledger G0.exhaustive, given S0.*;
HD4e: "by #495's groundSplit and IC6"): R_c-shaped and exhaustive, so a member by IC6 on R_c-shaped
arrows (`arrowSequent_iff_exhaustiveAt`). -/
theorem arrowSequent_contextSpecialization (hg : κ g = some G) (ha : κ a = some A)
    (hb : κ b = some B) (hM : ArrowShape (rootSite 0) (rootSite 1) M)
    (hu : IsContextSpecialization κ g a b G p M Δ u) :
    arrowSequent κ g b (groundSplit (genValues G) u) :=
  (arrowSequent_iff_exhaustiveAt hg hb (rcShaped_contextSpecialization hg ha hb hM hu)).mpr
    (exhaustiveAt_contextSpecialization hg ha hb hM hu)

/-- **With `M` functional at the points that `p` reaches, HD4e's ground split normalises to a
case-defined arrow** (generated; ledger G1.D4, given S0.*; HD4e: "If M is functional at reachable
points, specialized fibres singleton, so normalize using #492 to CaseArrow"): its relation
`R_M ∘ R_p` is then functional, `R_p` being functional, so its fresh output variables have one
value each (`freshOutputsOneValue_of_functional`), and #492's normal form `f°` (`freshNormal`) is
R_c-admissible (`rcAdmissible_freshNormal`), exhaustive with the same relation
(`arrowRel_freshNormal_iff`), so a member (IC6), and `≃_c` to the ground split
(`equivC_freshNormal`). The ground split itself is a case-defined arrow only when it is
determinate: a fresh output variable of a one-value sort in `t_{k,y}` is kept by HD4e's
construction and removed by the normal form. -/
theorem caseArrow_freshNormal_contextSpecialization (hg : κ g = some G) (ha : κ a = some A)
    (hb : κ b = some B) (hp : CaseArrow κ g a p) (hM : ArrowShape (rootSite 0) (rootSite 1) M)
    (hok : ContextOK κ g a b p M) (hu : IsContextSpecialization κ g a b G p M Δ u)
    (hfun : ∀ γ y z z',
      ArrowRel genSignature (arrowLocation κ g a) (rootSite 0) (rootSite 1) p γ y →
      ArrowRel genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) M y z →
      ArrowRel genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) M y z' → z = z') :
    CaseArrow κ g b (freshNormal (rootSite 1) B (groundSplit (genValues G) u)) ∧
      EquivC (arrowLocation κ g b) (groundSplit (genValues G) u)
        (freshNormal (rootSite 1) B (groundSplit (genValues G) u)) ∧
      ∀ γ z, ArrowRel genSignature (arrowLocation κ g b) (rootSite 0) (rootSite 1)
          (freshNormal (rootSite 1) B (groundSplit (genValues G) u)) γ z ↔
        ∃ y, ArrowRel genSignature (arrowLocation κ g a) (rootSite 0) (rootSite 1) p γ y ∧
          ArrowRel genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) M y z := by
  have hrc := rcShaped_contextSpecialization hg ha hb hM hu
  have hne : ∃ k, (groundSplit (genValues G) u k).isSome :=
    ⟨0, occurs_groundSplit.mpr (List.length_pos_iff.mpr
      (List.ne_nil_of_mem (mem_genValues_iff.mpr (isValue_genValue G))))⟩
  have hrel := arrowRel_contextSpecialization_iff hg ha hb hp hM hok hu
  have hEfun : ∀ x z z', ArrowRel genSignature (arrowLocation κ g b) (rootSite 0) (rootSite 1)
        (groundSplit (genValues G) u) x z →
      ArrowRel genSignature (arrowLocation κ g b) (rootSite 0) (rootSite 1)
        (groundSplit (genValues G) u) x z' → z = z' := by
    intro x z z' hz hz'
    obtain ⟨y, hpy, hMyz⟩ := (hrel x z).mp hz
    obtain ⟨y', hpy', hMyz'⟩ := (hrel x z').mp hz'
    rw [(caseArrow_functional hg ha hp).2.2 x y' y hpy' hpy] at hMyz'
    exact hfun x y z z' hpy hMyz hMyz'
  have hadm := rcAdmissible_freshNormal hg hb hrc hne
    (freshOutputsOneValue_of_functional SortOracle.gen hEfun)
  have hrelN : ∀ x z, ArrowRel genSignature (arrowLocation κ g b) (rootSite 0) (rootSite 1)
        (freshNormal (rootSite 1) B (groundSplit (genValues G) u)) x z ↔
      ArrowRel genSignature (arrowLocation κ g b) (rootSite 0) (rootSite 1)
        (groundSplit (genValues G) u) x z := fun _ _ =>
    arrowRel_freshNormal_iff (arrowLocation_sortAt_output.trans hb) hrc.typed
  have hex : ExhaustiveAt genSignature (arrowLocation κ g b) (rootSite 0) G
      (freshNormal (rootSite 1) B (groundSplit (genValues G) u)) :=
    (exhaustiveAt_iff_arrowRel (arrowShape_of_rcShaped hg hb hadm.toRcShaped)).mpr fun x hx => by
      obtain ⟨z, hz⟩ := (exhaustiveAt_iff_arrowRel (arrowShape_of_rcShaped hg hb hrc)).mp
        (exhaustiveAt_contextSpecialization hg ha hb hM hu) x hx
      exact ⟨z, (hrelN x z).mpr hz⟩
  exact ⟨⟨hadm, (memberIffExhaustive_holds κ g b G B hg hb _ hadm).mpr hex⟩,
    equivC_freshNormal hg hb hrc hne, fun γ z => (hrelN γ z).trans (hrel γ z)⟩

/-- **HD4e's outputs exist** (support; ledger S0.sequent; HD4e, l. 31): at each closed value `γ`
of `Γ`, `p` relates `γ` to some `y` (a member is exhaustive, IC6, so its relation is total), one
star of `M` admits `y` (`ContextOK`), and it has its `t_{k,y}` (`exists_specializedOutput`). The
outputs are then chosen as functions of the guard with `Classical.choice`: terms have no decidable
equality to define them by cases on `γ`. -/
theorem exists_isContextSpecialization (hg : κ g = some G) (ha : κ a = some A)
    (hp : CaseArrow κ g a p) (hM : ArrowShape (rootSite 0) (rootSite 1) M)
    (hok : ContextOK κ g a b p M) : ∃ Δ u, IsContextSpecialization κ g a b G p M Δ u := by
  classical
  have hpt : ∀ γ, ∃ q : SortCtx genSignature × Term signature, γ ∈ genValues G → ∃ y k,
      ArrowRel genSignature (arrowLocation κ g a) (rootSite 0) (rootSite 1) p γ y ∧
        SpecializedOutput genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) M y k
          q.1 q.2 := by
    intro γ
    by_cases hγ : γ ∈ genValues G
    · have hex := (memberIffExhaustive_holds κ g a G A hg ha p hp.1).mp hp.2
      obtain ⟨y, hpy⟩ := (exhaustiveAt_iff_arrowRel
        (arrowShape_of_rcShaped hg ha hp.1.toRcShaped)).mp hex γ (mem_genValues_iff.mp hγ)
      obtain ⟨k, hk, -⟩ := hok γ y hpy
      obtain ⟨Δ₀, v, hspec⟩ := exists_specializedOutput hM hk
      exact ⟨(Δ₀, v), fun _ => ⟨y, k, hpy, hspec⟩⟩
    · exact ⟨(fun _ => none, .var 0), fun h => absurd h hγ⟩
  exact ⟨fun γ => (Classical.choose (hpt γ)).1, fun γ => (Classical.choose (hpt γ)).2,
    fun γ hγ => Classical.choose_spec (hpt γ) hγ⟩

/-- **HD4e's outputs are fixed by `p` and `M` at every closed value of `Γ`** (support; ledger
S0.sequent; HD4e: "choose its unique y … and unique k"): `y` by `R_p`'s functionality
(`caseArrow_functional`), `k` by `ContextOK`, and `t_{k,y}` with its context by `k` and `y`
(`specializedOutput_unique`). -/
theorem isContextSpecialization_unique (hg : κ g = some G) (ha : κ a = some A)
    (hp : CaseArrow κ g a p) (hM : ArrowShape (rootSite 0) (rootSite 1) M)
    (hok : ContextOK κ g a b p M) {Δ' : Term signature → SortCtx genSignature}
    {u' : Term signature → Term signature} (hu : IsContextSpecialization κ g a b G p M Δ u)
    (hu' : IsContextSpecialization κ g a b G p M Δ' u') :
    ∀ γ ∈ genValues G, Δ γ = Δ' γ ∧ u γ = u' γ := by
  intro γ hγ
  obtain ⟨y, k, hpy, hspec⟩ := hu γ hγ
  obtain ⟨y', k', hpy', hspec'⟩ := hu' γ hγ
  obtain rfl : y' = y := (caseArrow_functional hg ha hp).2.2 γ y' y hpy' hpy
  obtain ⟨k₀, -, huniq⟩ := hok γ y' hpy
  have hkk : k' = k := (huniq k' (admitsInput_of_specializedOutput hspec')).trans
    (huniq k (admitsInput_of_specializedOutput hspec)).symm
  subst hkk
  exact specializedOutput_unique hM hspec hspec'

/-- **So HD4e's ground split is fixed by `p` and `M`** (support; ledger S0.sequent): two choices of
its outputs give one constellation. -/
theorem groundSplit_eq_of_isContextSpecialization (hg : κ g = some G) (ha : κ a = some A)
    (hp : CaseArrow κ g a p) (hM : ArrowShape (rootSite 0) (rootSite 1) M)
    (hok : ContextOK κ g a b p M) {Δ' : Term signature → SortCtx genSignature}
    {u' : Term signature → Term signature} (hu : IsContextSpecialization κ g a b G p M Δ u)
    (hu' : IsContextSpecialization κ g a b G p M Δ' u') :
    groundSplit (genValues G) u = groundSplit (genValues G) u' := by
  unfold groundSplit
  rw [List.map_congr_left fun c hc => by
    rw [(isContextSpecialization_unique hg ha hp hM hok hu hu' c hc).2]]

/-- **HD4e, the specialization theorem** (generated; ledger G1.rel, given S0.*; HD4e,
issuecomment-7327782545, l. 31: "Build groundSplit indexed by genValues Γ with closed guards γ and
output t_{k,y}. Nonempty, well-typed, split disjoint and exhaustive by #495's groundSplit and IC6
(use fresh contexts per star). Its relation is exactly ∃y R_p(γ,y)∧R_M(y,z). This is a new shaped
representative relative to p; it does not assert raw M is valid, nor that every M is
context-repairable. If M is functional at reachable points, specialized fibres singleton, so
normalize using #492 to CaseArrow"). For a case-defined `p : Γ → A` between generated types, a
candidate `M` at `A → B` with the arrow shape star by star, and `ContextOK p M`, the outputs
`t_{k,y}` exist (`IsContextSpecialization`), and the ground split `E` over `V_Γ` with them:
- has a star, and is R_c-shaped, so typed with well-shaped, disjoint splits;
- is exhaustive, and a member of `⊢ Γ^⊥, B` (IC6);
- has the relation `R_M ∘ R_p`;
- if `M` is functional at the points that `p` reaches, normalises to a case-defined arrow `E°`,
  `≃_c` to `E`, with the same relation.

Not claimed: that `M` is valid, or that every `M` can be repaired in context; nor HD4e's
extensional repair, nor its cut target, that the residual of `p ; M` is R_c-shaped iff
`ContextOK`. -/
theorem contextSpecialization (hg : κ g = some G) (ha : κ a = some A) (hb : κ b = some B)
    (hp : CaseArrow κ g a p) (hM : ArrowShape (rootSite 0) (rootSite 1) M)
    (hok : ContextOK κ g a b p M) :
    ∃ Δ u, IsContextSpecialization κ g a b G p M Δ u ∧
      (∃ k, Occurs (groundSplit (genValues G) u) k) ∧
      RcShaped κ (arrowPlacement g b) (groundSplit (genValues G) u) ∧
      ExhaustiveAt genSignature (arrowLocation κ g b) (rootSite 0) G (groundSplit (genValues G) u) ∧
      arrowSequent κ g b (groundSplit (genValues G) u) ∧
      (∀ γ z, ArrowRel genSignature (arrowLocation κ g b) (rootSite 0) (rootSite 1)
          (groundSplit (genValues G) u) γ z ↔
        ∃ y, ArrowRel genSignature (arrowLocation κ g a) (rootSite 0) (rootSite 1) p γ y ∧
          ArrowRel genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) M y z) ∧
      ((∀ γ y z z', ArrowRel genSignature (arrowLocation κ g a) (rootSite 0) (rootSite 1) p γ y →
          ArrowRel genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) M y z →
          ArrowRel genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) M y z' →
          z = z') →
        CaseArrow κ g b (freshNormal (rootSite 1) B (groundSplit (genValues G) u)) ∧
          EquivC (arrowLocation κ g b) (groundSplit (genValues G) u)
            (freshNormal (rootSite 1) B (groundSplit (genValues G) u)) ∧
          ∀ γ z, ArrowRel genSignature (arrowLocation κ g b) (rootSite 0) (rootSite 1)
              (freshNormal (rootSite 1) B (groundSplit (genValues G) u)) γ z ↔
            ∃ y, ArrowRel genSignature (arrowLocation κ g a) (rootSite 0) (rootSite 1) p γ y ∧
              ArrowRel genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) M y z) := by
  obtain ⟨Δ, u, hu⟩ := exists_isContextSpecialization hg ha hp hM hok
  exact ⟨Δ, u, hu, ⟨0, occurs_groundSplit.mpr (List.length_pos_iff.mpr
      (List.ne_nil_of_mem (mem_genValues_iff.mpr (isValue_genValue G))))⟩,
    rcShaped_contextSpecialization hg ha hb hM hu,
    exhaustiveAt_contextSpecialization hg ha hb hM hu,
    arrowSequent_contextSpecialization hg ha hb hM hu,
    arrowRel_contextSpecialization_iff hg ha hb hp hM hok hu,
    caseArrow_freshNormal_contextSpecialization hg ha hb hp hM hok hu⟩

end Specialization

end TranscendentalSyntax.MLL.CaseTyped
