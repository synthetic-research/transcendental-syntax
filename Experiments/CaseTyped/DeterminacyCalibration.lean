import Experiments.CaseTyped.DeterminacyCriterion

/-!
# R_c⁺: a calibration of the copy law, determinacy and `f°` (the review of #490's suite)

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module is the calibration suite that the review of #490
lists for the claims of `CaseTyped.FreshVariables`, `CaseTyped.FreshNormalisation` and
`CaseTyped.DeterminacyCriterion`: "A small end-to-end calibration suite for a partial functional
arrow (copy yes/discard no), an exhaustive nonfunctional arrow (copy no/discard yes), a
singleton-sort fresh output (observational copy yes but literal determinacy no), and a pad-bearing
deterministic arrow would be useful once these downstream claims are proved."

**What it proves.** Each case is one star at the arrows' sites, R_c-shaped by
`rcShaped_calOneStar` (through `rcShaped_of_arrowShape`), and each law is read for every
execution, with principal unifiers, through `copyLaw_holds`.
- *A partial functional arrow* (`calPartialArrow`, `[+i(inl(⋆)), −o(⋆)]` at `1+1 → 1`):
  R_c-admissible and not exhaustive; copy yes, discard no (`calPartialArrow_copy_not_discard`). It
  also calibrates D4's second arm under Gate 0's `RcAdmissible`: the arrow is `≃_c` to an
  R_c-admissible arrow, itself, and its relation is not a total function
  (`calPartialArrow_admissible_not_totalFunction`), so in that reading the second arm is not
  equivalent to the other three.
- *An exhaustive non-functional arrow* (`calFreshArrow`, `[+i(x), −o(v)]`, at `1 → 1+1`; DT's
  stellar form of Study 8's counterexample): its fresh variable has two values; copy no, discard
  yes (`calFreshArrow_not_copy_discard`).
- *A singleton-type fresh output* (`calFreshArrow` at `1 → 1`): copy and discard yes, not
  determinate, and its normalisation `f°` R_c-admissible and `≃_c` to it (`calFreshArrow_unit`):
  DT's one-value precision.
- *A pad-bearing deterministic arrow* (`calPaddedIdentity`, `[+i(x), −o(x), l]` at `1+1 → 1+1`,
  VDT's counterexample to the literal laws): an arrow of `M_c^gen` (`calPaddedIdentity_caseArrow`),
  with copy and discard up to `≃_c` (`calPaddedIdentity_copy_discard`).

**Source contract.** The review of #490 (the suite). DT's final report: ll. 24–25 (Study 8's
counterexample, "realised by f = [+i(x), −o(v:2)] at 1 → 2"), l. 61 (a partial candidate satisfying
the copy law), l. 324 (the admissible partner). VDT's final report: l. 25 and ll. 198–205 (claim
4c, the padded identity), l. 246 (the one-value precision). The TFa record 7230024791 (corrected)
§2 ("at a one-value codomain, [+i(w), −o(v : 1)] ≃_c const ⋆").

**What is not claimed.** The literal and erasure laws with VDT's pad-multiplicity condition (D-5):
the padded identity is calibrated up to `≃_c` only. The `×` form, and anything without principal
unifiers.

**Choices made here.**
- *One star at index `0`* (`calOneStar`), with its input ray first, its output ray second and its
  pads after (`calArrowStar`); the arrows' location `calKappa A B`, `A` and `B` at the atom indices
  `0` and `1`; the stars' sort contexts `calCtx`.
- *The four cases are those the review names*, at the smallest types that show them. The partial
  arrow is at `1+1 → 1` rather than DT's `2 → 2`: one type with two values is enough.

**Choice.** The laws come through `copyLaw_holds` and IC6, which use `Classical.choice`, and so do
`calPartialArrow_copy_not_discard`, `calFreshArrow_not_copy_discard`, `calFreshArrow_unit`,
`calPaddedIdentity_caseArrow` and `calPaddedIdentity_copy_discard`. Every other declaration here,
the shape and typing of the stars, `calPartialArrow_admissible_not_totalFunction` among them, uses
none.

**Ledger** (plan §4). Scope: base. Calibration: the data and the theorems (G1.D4). Support: the
one-star lemmas `eq_of_calOneStar`, `rayRef_calOneStar`, `calArrowStar_siteRay`,
`rcShaped_calOneStar` and `hasVar_of_hasVar_siteRay` (S0.sequent), and `calArrowStar_typed`
(S0.universe). Supplied here: nothing. Generated here: nothing.

**Imports.** `CaseTyped.DeterminacyCriterion`, for D4's arms (`ArrowRelTotalFunction`,
`functional_of_rcAdmissible`); through it `CaseTyped.FreshNormalisation` (`freshNormal`,
`rcAdmissible_freshNormal`, `equivC_freshNormal`, `oneValueSort_iff_unitLike`),
`CaseTyped.ArrowPlacement` (`rcShaped_of_arrowShape`, moved there from
`CaseTyped.FreshNormalisation`),
`CaseTyped.FreshVariables` (`FreshOutputsOneValue`, `copyLaw_iff_freshOutputsOneValue`),
`CaseTyped.CopyLaw` (`copyLaw_holds`) and IC6's `CaseTyped.InternalCompleteness`
(`memberIffExhaustive_holds`). No calibration module of another wave is imported.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

/-! ## One-star arrows -/

section OneStar

/-- **The star `[+i(π), −o(t), pads…]`** at the arrows' sites (calibration; ledger G1.D4). -/
def calArrowStar (π t : Term signature) (pads : List (Term signature)) : RawStar signature :=
  ⟨pads.length + 2, fun j => match j with
    | ⟨0, _⟩ => LocalisedStellar.siteRay true (rootSite 0) π
    | ⟨1, _⟩ => LocalisedStellar.siteRay false (rootSite 1) t
    | ⟨n + 2, h⟩ => pads[n]'(by omega)⟩

/-- **One star as a constellation**, at index `0` (calibration; ledger G1.D4). -/
def calOneStar (s : RawStar signature) : RawConstellation signature :=
  fun k => if k = 0 then some s else none

/-- **The arrows' location for two types** (calibration; ledger G1.D4): `A` at the atom index `0`
and `B` at `1`. -/
def calKappa (A B : CaseSort genSignature.Base) : Nat → Option (CaseSort genSignature.Base) :=
  fun n => if n = 0 then some A else if n = 1 then some B else none

/-- **A sort context for the variables `0` and `1`** (calibration; ledger G1.D4). -/
def calCtx (a b : CaseSort genSignature.Base) : SortCtx genSignature :=
  fun n => if n = 0 then some a else if n = 1 then some b else none

theorem eq_of_calOneStar {s s' : RawStar signature} {k : Nat} (h : calOneStar s k = some s') :
    k = 0 ∧ s' = s := by
  unfold calOneStar at h
  split at h
  · exact ⟨by assumption, (Option.some.inj h).symm⟩
  · cases h

theorem rayRef_calOneStar {s : RawStar signature} {k p : Nat} {r : Term signature}
    (h : (calOneStar s).rayRef k p = some r) : k = 0 ∧ ∃ j : Fin s.1, j.val = p ∧ s.2 j = r := by
  obtain ⟨s', hs'⟩ := Option.isSome_iff_exists.mp (RawConstellation.isSome_of_rayRef h)
  obtain ⟨rfl, rfl⟩ := eq_of_calOneStar hs'
  rw [rayRef_eq_rayAt hs'] at h
  obtain ⟨j, hj, hjp⟩ := exists_of_starRayAt h
  exact ⟨rfl, j, hjp, hj⟩

/-- **The site rays of `[+i(π), −o(t), pads…]`** (support; ledger S0.sequent): its input and its
output, the pads being plain. -/
theorem calArrowStar_siteRay {π t : Term signature} {pads : List (Term signature)}
    (hpads : ∀ r ∈ pads, PlainTerm r) :
    ∀ (j : Fin (calArrowStar π t pads).1) {c : Bool} {ℓ : StableSite} {u : Term signature},
      (calArrowStar π t pads).2 j = LocalisedStellar.siteRay c ℓ u →
      (j.val = 0 ∧ c = true ∧ ℓ = rootSite 0 ∧ u = π) ∨
        (j.val = 1 ∧ c = false ∧ ℓ = rootSite 1 ∧ u = t)
  | ⟨0, _⟩, c, ℓ, u, h => by
      have h' : LocalisedStellar.siteRay true (rootSite 0) π = LocalisedStellar.siteRay c ℓ u := h
      obtain ⟨rfl, rfl, rfl⟩ := LocalisedStellar.siteRay_inj h'
      exact .inl ⟨rfl, rfl, rfl, rfl⟩
  | ⟨1, _⟩, c, ℓ, u, h => by
      have h' : LocalisedStellar.siteRay false (rootSite 1) t = LocalisedStellar.siteRay c ℓ u := h
      obtain ⟨rfl, rfl, rfl⟩ := LocalisedStellar.siteRay_inj h'
      exact .inr ⟨rfl, rfl, rfl, rfl⟩
  | ⟨n + 2, hn⟩, c, ℓ, u, h => by
      have h' : pads[n]'(by simp [calArrowStar] at hn; omega) = LocalisedStellar.siteRay c ℓ u := h
      have hp := hpads _ (List.getElem_mem (by simp [calArrowStar] at hn; omega))
      rw [h'] at hp
      exact absurd hp LocalisedStellar.siteRay_not_plain

/-- **`[+i(π), −o(t), pads…]` is typed** at the arrows' location (support; ledger S0.universe). -/
theorem calArrowStar_typed {κ : Nat → Option (CaseSort genSignature.Base)} {a b : Nat}
    {A B : CaseSort genSignature.Base} (ha : κ a = some A) (hb : κ b = some B)
    {Γ : SortCtx genSignature} {π t : Term signature} {pads : List (Term signature)}
    (hπ : InT genSignature Γ A π) (ht : InT genSignature Γ B t)
    (hpads : ∀ r ∈ pads, R00Payload genSignature Γ r) :
    ∀ j, RayTyped genSignature (arrowLocation κ a b) Γ ((calArrowStar π t pads).2 j)
  | ⟨0, _⟩ => .inl ⟨true, rootSite 0, π, rfl, arrowLocation_sites.mpr (.inl rfl),
      .inl ⟨A, arrowLocation_sortAt_input.trans ha, hπ⟩⟩
  | ⟨1, _⟩ => .inl ⟨false, rootSite 1, t, rfl, arrowLocation_sites.mpr (.inr rfl),
      .inl ⟨B, arrowLocation_sortAt_output.trans hb, ht⟩⟩
  | ⟨n + 2, hn⟩ => .inr (hpads _ (List.getElem_mem (by simp [calArrowStar] at hn; omega)))

/-- **One star `[+i(π), −o(t), pads…]` is an R_c-shaped arrow** (support; ledger S0.sequent), by
`rcShaped_of_arrowShape`. -/
theorem rcShaped_calOneStar {κ : Nat → Option (CaseSort genSignature.Base)} {a b : Nat}
    {A B : CaseSort genSignature.Base} (ha : κ a = some A) (hb : κ b = some B)
    {Γ : SortCtx genSignature} {π t : Term signature} {pads : List (Term signature)}
    (hπ : InT genSignature Γ A π) (ht : InT genSignature Γ B t)
    (hpads : ∀ r ∈ pads, R00Payload genSignature Γ r) :
    RcShaped κ (arrowPlacement a b) (calOneStar (calArrowStar π t pads)) := by
  have hplain : ∀ r ∈ pads, PlainTerm r := fun r hr => (hpads r hr).1
  have hk : ∀ {k : Nat}, Occurs (calOneStar (calArrowStar π t pads)) k → k = 0 := by
    intro k hk
    obtain ⟨s', hs'⟩ := Option.isSome_iff_exists.mp hk
    exact (eq_of_calOneStar hs').1
  refine rcShaped_of_arrowShape ha hb ⟨fun {k p c ℓ u} h => ?_, fun k hk' => ?_, fun k hk' => ?_,
    fun {k p p' c ℓ u u'} h h' => ?_⟩ ?_ ⟨1, fun k hk' => ?_⟩ ⟨0, rfl⟩
    fun {k k'} _ _ _ _ hne h h' =>
      absurd ((rayRef_calOneStar h).1.trans (rayRef_calOneStar h').1.symm) hne
  · obtain ⟨-, j, -, hj⟩ := rayRef_calOneStar h
    rcases calArrowStar_siteRay hplain j hj with ⟨-, rfl, rfl, -⟩ | ⟨-, rfl, rfl, -⟩
    · exact .inl ⟨rfl, rfl⟩
    · exact .inr ⟨rfl, rfl⟩
  · obtain rfl := hk hk'
    exact ⟨0, π, rfl⟩
  · obtain rfl := hk hk'
    exact ⟨1, t, rfl⟩
  · obtain ⟨-, j, rfl, hj⟩ := rayRef_calOneStar h
    obtain ⟨-, j', rfl, hj'⟩ := rayRef_calOneStar h'
    rcases calArrowStar_siteRay hplain j hj with ⟨h0, rfl, -, -⟩ | ⟨h1, rfl, -, -⟩ <;>
      rcases calArrowStar_siteRay hplain j' hj' with ⟨h0', hc, -, -⟩ | ⟨h1', hc, -, -⟩
    · rw [h0, h0']
    · cases hc
    · cases hc
    · rw [h1, h1']
  · intro k s hs
    obtain ⟨rfl, rfl⟩ := eq_of_calOneStar hs
    exact ⟨Γ, calArrowStar_typed ha hb hπ ht hpads⟩
  · rw [hk hk']
    exact Nat.zero_lt_one

/-- **A variable of a site ray is a variable of its payload** (support; ledger S0.sequent). -/
theorem hasVar_of_hasVar_siteRay {b : Bool} {ℓ : StableSite} {t : Term signature} {x : Nat}
    (h : (LocalisedStellar.siteRay b ℓ t).HasVar x) : t.HasVar x := by
  obtain ⟨_, h⟩ := h
  exact h

end OneStar

/-! ## A partial functional arrow: copy yes, discard no -/

section Partial

/-- **The partial arrow `[+i(inl(⋆)), −o(⋆)]`** at `1+1 → 1` (calibration; ledger G1.D4; DT
report l. 61, "[+i(a), −o(b)] at 2 → 2 satisfies the copy law on the nose"): determinate, with no
star at `inr(⋆)`. -/
def calPartialArrow : RawConstellation signature :=
  calOneStar (calArrowStar (inlTerm unitTerm) unitTerm [])

theorem calPartialArrow_rcShaped :
    RcShaped (calKappa (.sum .one .one) .one) (arrowPlacement 0 1) calPartialArrow :=
  rcShaped_calOneStar (Γ := fun _ => none) rfl rfl (.inl .unit) .unit
    fun _ h => absurd h List.not_mem_nil

/-- **The partial arrow is R_c-admissible** (calibration; ledger G1.D4): its rays have no variable.
-/
theorem calPartialArrow_rcAdmissible :
    RcAdmissible (calKappa (.sum .one .one) .one) (arrowPlacement 0 1) calPartialArrow := by
  refine ⟨calPartialArrow_rcShaped, fun k s hs Γ _ x τ j _ hx => ?_⟩
  obtain ⟨rfl, rfl⟩ := eq_of_calOneStar hs
  exfalso
  match j, hx with
  | ⟨0, _⟩, hx =>
      exact Term.ground_iff_forall_not_hasVar.mp
        (ground_of_isValue (S := genSignature) (τ := .sum .one .one) (.inl .unit)) x
        (hasVar_of_hasVar_siteRay hx)
  | ⟨1, _⟩, hx =>
      exact Term.ground_iff_forall_not_hasVar.mp
        (ground_of_isValue (S := genSignature) (τ := .one) .unit) x (hasVar_of_hasVar_siteRay hx)
  | ⟨n + 2, hn⟩, _ => exact absurd hn (by simp [calArrowStar])

/-- **The partial arrow is not exhaustive** (calibration; ledger G1.D4): `inr(⋆)` is no instance of
its guard `inl(⋆)`. -/
theorem not_exhaustiveAt_calPartialArrow :
    ¬ ExhaustiveAt genSignature (arrowLocation (calKappa (.sum .one .one) .one) 0 1) (rootSite 0)
      (.sum .one .one) calPartialArrow := by
  intro h
  obtain ⟨k, s, Γ, p, π, hs, -, hp, θ, -, hθ⟩ := h (inrTerm unitTerm) (.inr .unit)
  obtain ⟨rfl, rfl⟩ := eq_of_calOneStar hs
  rcases calArrowStar_siteRay (fun _ h => absurd h List.not_mem_nil) p hp with
    ⟨-, -, -, rfl⟩ | ⟨-, h, -, -⟩
  · rw [Term.subst_of_ground (ground_of_isValue (S := genSignature) (τ := .sum .one .one)
      (.inl .unit))] at hθ
    exact ctorTerm_ne_of_ne (GenCtor.six_le_symbol .inr) (by decide) hθ
  · cases h

/-- **A partial functional arrow satisfies the copy law and fails the discard law** (calibration;
ledger G1.D4; the review of #490's suite, "a partial functional arrow (copy yes/discard no)"): with
principal unifiers, through `copyLaw_holds`. -/
theorem calPartialArrow_copy_not_discard (hMGU : HMGU) {ρ₀ ρ₁ : SiteRelocation}
    (hρ₀i : ρ₀.map (rootSite 0) = leafSite 5 .left)
    (hρ₀o : ρ₀.map (rootSite 1) = leafSite 3 .left)
    (hρ₁i : ρ₁.map (rootSite 0) = leafSite 5 .right)
    (hρ₁o : ρ₁.map (rootSite 1) = leafSite 3 .right) :
    (∀ E₁ E₂, WiredCutExecution (.negAtom 1) (1, []) (2, []) calPartialArrow
          (copyStar (rootSite 2) (leafSite 3 .left) (leafSite 3 .right)) E₁ →
        WiredCutExecution (.par (.negAtom 0) (.negAtom 0)) (4, []) (5, [])
          (copyStar (rootSite 0) (leafSite 4 .left) (leafSite 4 .right))
          (parTwice ρ₀ ρ₁ calPartialArrow) E₂ →
        EquivC ((Location.single (S := genSignature) (rootSite 0) (.sum .one .one)).union
          ((Location.single (S := genSignature) (leafSite 3 .left) .one).union
            (Location.single (S := genSignature) (leafSite 3 .right) .one))) E₁ E₂) ∧
      ¬ ∀ E, WiredCutExecution (.negAtom 1) (1, []) (2, []) calPartialArrow
          (discardStar (rootSite 2)) E →
        EquivC (Location.single (S := genSignature) (rootSite 0) (.sum .one .one)) E
          (discardStar (rootSite 0)) := by
  obtain ⟨hcopy, hdiscard⟩ := copyLaw_holds hMGU _ 0 1 _ _ rfl rfl _ calPartialArrow_rcShaped
    ⟨0, rfl⟩ ρ₀ ρ₁ hρ₀i hρ₀o hρ₁i hρ₁o
  exact ⟨hcopy.mpr (functional_of_rcAdmissible rfl rfl calPartialArrow_rcAdmissible),
    fun h => not_exhaustiveAt_calPartialArrow (hdiscard.mp h)⟩

/-- **D4's second arm, read with Gate 0's `RcAdmissible`, does not give the third** (calibration;
ledger G1.D4; `equivC_rcAdmissible_iff`): the partial arrow is `≃_c` to an R_c-admissible arrow,
itself, and its relation is not a total function. So with admissibility without exhaustiveness
DT's four arms are not equivalent; with VDT's repair R7 they are (`copyLaw_tfae`). -/
theorem calPartialArrow_admissible_not_totalFunction :
    (∃ g, RcAdmissible (calKappa (.sum .one .one) .one) (arrowPlacement 0 1) g ∧
        EquivC (arrowLocation (calKappa (.sum .one .one) .one) 0 1) calPartialArrow g) ∧
      ¬ ArrowRelTotalFunction genSignature (arrowLocation (calKappa (.sum .one .one) .one) 0 1)
        (rootSite 0) (rootSite 1) (.sum .one .one) calPartialArrow :=
  ⟨⟨_, calPartialArrow_rcAdmissible, fun _ _ => Iff.rfl⟩, fun h => not_exhaustiveAt_calPartialArrow
    ((exhaustiveAt_iff_arrowRel (arrowShape_of_rcShaped rfl rfl calPartialArrow_rcShaped)).mpr h.1)⟩

end Partial

/-! ## A fresh output variable: `[+i(x), −o(v)]` -/

section Fresh

/-- **The arrow `[+i(x), −o(v)]`**, `v` fresh (calibration; ledger G1.D4; DT report l. 25,
"f = [+i(x), −o(v:2)] at 1 → 2"; TFa record 7230024791 (corrected) §2, "at a one-value codomain,
[+i(w), −o(v : 1)] ≃_c const ⋆"): at `1 → 1+1` an exhaustive arrow whose fibre has two elements,
and at `1 → 1` one whose fresh variable has a one-value type. -/
def calFreshArrow : RawConstellation signature :=
  calOneStar (calArrowStar (.var 0) (.var 1) [])

theorem calFreshArrow_rcShaped (B : CaseSort genSignature.Base) :
    RcShaped (calKappa .one B) (arrowPlacement 0 1) calFreshArrow :=
  rcShaped_calOneStar (Γ := calCtx .one B) rfl rfl (.var ⟨rfl, sortInhabited_gen _⟩)
    (.var ⟨rfl, sortInhabited_gen _⟩) fun _ h => absurd h List.not_mem_nil

/-- **`[+i(x), −o(v)]` is exhaustive at `1`** (calibration; ledger G1.D4): `⋆` is an instance of
`x`. -/
theorem exhaustiveAt_calFreshArrow (B : CaseSort genSignature.Base) :
    ExhaustiveAt genSignature (arrowLocation (calKappa .one B) 0 1) (rootSite 0) .one
      calFreshArrow := by
  intro v hv
  have hθ := SortOracle.gen.closedSorted_sortedGrounding (Γ := calCtx .one B)
    (fun _ s _ => sortInhabited_gen s) Term.var
  refine ⟨0, _, calCtx .one B, ⟨0, by decide⟩, .var 0, rfl,
    calArrowStar_typed rfl rfl (.var ⟨rfl, sortInhabited_gen _⟩) (.var ⟨rfl, sortInhabited_gen _⟩)
      (fun _ h => absurd h List.not_mem_nil), rfl, _, hθ, ?_⟩
  exact (eq_unitTerm_of_isValue_one (hθ 0 .one rfl)).trans (eq_unitTerm_of_isValue_one hv).symm

/-- **At `1 → 1+1`, the fresh variable has two values** (calibration; ledger G1.D4). -/
theorem not_freshOutputsOneValue_calFreshArrow :
    ¬ FreshOutputsOneValue genSignature (arrowLocation (calKappa .one (.sum .one .one)) 0 1)
      (rootSite 0) (rootSite 1) calFreshArrow := by
  intro h
  have hone := h 0 _ rfl (calCtx .one (.sum .one .one))
    (calArrowStar_typed rfl rfl (.var ⟨rfl, sortInhabited_gen _⟩) (.var ⟨rfl, sortInhabited_gen _⟩)
      fun _ h => absurd h List.not_mem_nil) ⟨0, by decide⟩ (.var 0) ⟨1, by decide⟩ (.var 1) rfl rfl
    1 (.sum .one .one) rfl (fun h => absurd (show (0 : Nat) = 1 from h) (by decide)) rfl
  exact absurd ((oneValueSort_iff_unitLike _).mp hone) (by decide)

/-- **An exhaustive non-functional arrow fails the copy law and satisfies the discard law**
(calibration; ledger G1.D4; the review of #490's suite, "an exhaustive nonfunctional arrow (copy
no/discard yes)"; DT report ll. 24–25, Study 8's counterexample): `[+i(x), −o(v)]` at `1 → 1+1`,
with principal unifiers, through `copyLaw_holds` and the criterion. -/
theorem calFreshArrow_not_copy_discard (hMGU : HMGU) {ρ₀ ρ₁ : SiteRelocation}
    (hρ₀i : ρ₀.map (rootSite 0) = leafSite 5 .left)
    (hρ₀o : ρ₀.map (rootSite 1) = leafSite 3 .left)
    (hρ₁i : ρ₁.map (rootSite 0) = leafSite 5 .right)
    (hρ₁o : ρ₁.map (rootSite 1) = leafSite 3 .right) :
    (¬ ∀ E₁ E₂, WiredCutExecution (.negAtom 1) (1, []) (2, []) calFreshArrow
          (copyStar (rootSite 2) (leafSite 3 .left) (leafSite 3 .right)) E₁ →
        WiredCutExecution (.par (.negAtom 0) (.negAtom 0)) (4, []) (5, [])
          (copyStar (rootSite 0) (leafSite 4 .left) (leafSite 4 .right))
          (parTwice ρ₀ ρ₁ calFreshArrow) E₂ →
        EquivC ((Location.single (S := genSignature) (rootSite 0) .one).union
          ((Location.single (S := genSignature) (leafSite 3 .left) (.sum .one .one)).union
            (Location.single (S := genSignature) (leafSite 3 .right) (.sum .one .one)))) E₁ E₂) ∧
      ∀ E, WiredCutExecution (.negAtom 1) (1, []) (2, []) calFreshArrow
          (discardStar (rootSite 2)) E →
        EquivC (Location.single (S := genSignature) (rootSite 0) .one) E
          (discardStar (rootSite 0)) := by
  have hf := calFreshArrow_rcShaped (.sum .one .one)
  obtain ⟨-, hdiscard⟩ := copyLaw_holds hMGU _ 0 1 _ _ rfl rfl _ hf ⟨0, rfl⟩ ρ₀ ρ₁ hρ₀i hρ₀o hρ₁i
    hρ₁o
  exact ⟨fun h => not_freshOutputsOneValue_calFreshArrow
    ((copyLaw_iff_freshOutputsOneValue hMGU rfl rfl hf ⟨0, rfl⟩ hρ₀i hρ₀o hρ₁i hρ₁o).mp h),
    hdiscard.mpr (exhaustiveAt_calFreshArrow (.sum .one .one))⟩

/-- **At `1 → 1`, the fresh variable has a one-value type** (calibration; ledger G1.D4): every
sort context typing the star gives the output's variable the type `1`. -/
theorem freshOutputsOneValue_calFreshArrow :
    FreshOutputsOneValue genSignature (arrowLocation (calKappa .one .one) 0 1) (rootSite 0)
      (rootSite 1) calFreshArrow := by
  intro k s hs Γ hΓ p π q t hp hq x τ hxt _ hxτ
  obtain ⟨rfl, rfl⟩ := eq_of_calOneStar hs
  rcases calArrowStar_siteRay (fun _ h => absurd h List.not_mem_nil) q hq with
    ⟨-, h, -, -⟩ | ⟨-, -, -, rfl⟩
  · cases h
  · obtain rfl : 1 = x := hxt
    have hin := inT_of_rayTyped (arrowLocation_sortAt_output.trans rfl) (hq ▸ hΓ q)
    rw [(InTWith.inv_var hin).1] at hxτ
    cases hxτ
    exact (oneValueSort_iff_unitLike .one).mpr rfl

/-- **At `1 → 1`, `[+i(x), −o(v)]` is not determinate** (calibration; ledger G1.D4): `v` is in the
output and not in the input. -/
theorem not_determinate_calFreshArrow :
    ¬ Determinate (arrowLocation (calKappa .one .one) 0 1) (arrowPlacement 0 1) calFreshArrow := by
  intro h
  obtain ⟨p, ℓ, t, -, hp, ht⟩ := h 0 _ rfl (calCtx .one .one)
    (calArrowStar_typed rfl rfl (.var ⟨rfl, sortInhabited_gen _⟩) (.var ⟨rfl, sortInhabited_gen _⟩)
      fun _ h => absurd h List.not_mem_nil) 1 .one ⟨1, by decide⟩ rfl
    (hasVar_siteRay (b := false) (ℓ := rootSite 1) (t := .var 1) rfl)
  rcases calArrowStar_siteRay (fun _ h => absurd h List.not_mem_nil) p hp with
    ⟨-, -, -, rfl⟩ | ⟨-, h, -, -⟩
  · exact absurd (show (0 : Nat) = 1 from ht) (by decide)
  · cases h

/-- **A singleton-type fresh output satisfies the copy and discard laws, and is not literally
determinate; its normalisation is admissible and `≃_c` to it** (calibration; ledger G1.D4; the
review of #490's suite, "a singleton-sort fresh output (observational copy yes but literal
determinacy no)"; DT report l. 324, the admissible partner; VDT report l. 246, the one-value
precision): `[+i(x), −o(v)]` at `1 → 1`, with principal unifiers. -/
theorem calFreshArrow_unit (hMGU : HMGU) {ρ₀ ρ₁ : SiteRelocation}
    (hρ₀i : ρ₀.map (rootSite 0) = leafSite 5 .left)
    (hρ₀o : ρ₀.map (rootSite 1) = leafSite 3 .left)
    (hρ₁i : ρ₁.map (rootSite 0) = leafSite 5 .right)
    (hρ₁o : ρ₁.map (rootSite 1) = leafSite 3 .right) :
    (∀ E₁ E₂, WiredCutExecution (.negAtom 1) (1, []) (2, []) calFreshArrow
          (copyStar (rootSite 2) (leafSite 3 .left) (leafSite 3 .right)) E₁ →
        WiredCutExecution (.par (.negAtom 0) (.negAtom 0)) (4, []) (5, [])
          (copyStar (rootSite 0) (leafSite 4 .left) (leafSite 4 .right))
          (parTwice ρ₀ ρ₁ calFreshArrow) E₂ →
        EquivC ((Location.single (S := genSignature) (rootSite 0) .one).union
          ((Location.single (S := genSignature) (leafSite 3 .left) .one).union
            (Location.single (S := genSignature) (leafSite 3 .right) .one))) E₁ E₂) ∧
      (∀ E, WiredCutExecution (.negAtom 1) (1, []) (2, []) calFreshArrow
          (discardStar (rootSite 2)) E →
        EquivC (Location.single (S := genSignature) (rootSite 0) .one) E
          (discardStar (rootSite 0))) ∧
      ¬ Determinate (arrowLocation (calKappa .one .one) 0 1) (arrowPlacement 0 1) calFreshArrow ∧
      RcAdmissible (calKappa .one .one) (arrowPlacement 0 1)
        (freshNormal (rootSite 1) .one calFreshArrow) ∧
      EquivC (arrowLocation (calKappa .one .one) 0 1) calFreshArrow
        (freshNormal (rootSite 1) .one calFreshArrow) := by
  obtain ⟨-, hdiscard⟩ := copyLaw_holds hMGU _ 0 1 _ _ rfl rfl _ (calFreshArrow_rcShaped .one)
    ⟨0, rfl⟩ ρ₀ ρ₁ hρ₀i hρ₀o hρ₁i hρ₁o
  exact ⟨(copyLaw_iff_freshOutputsOneValue hMGU rfl rfl (calFreshArrow_rcShaped .one) ⟨0, rfl⟩ hρ₀i
    hρ₀o hρ₁i hρ₁o).mpr freshOutputsOneValue_calFreshArrow,
    hdiscard.mpr (exhaustiveAt_calFreshArrow .one), not_determinate_calFreshArrow,
    rcAdmissible_freshNormal rfl rfl (calFreshArrow_rcShaped .one) ⟨0, rfl⟩
      freshOutputsOneValue_calFreshArrow,
    equivC_freshNormal rfl rfl (calFreshArrow_rcShaped .one) ⟨0, rfl⟩⟩

end Fresh

/-! ## A pad-bearing deterministic arrow -/

section Padded

/-- **The padded identity `[+i(x), −o(x), l]`** at `1+1 → 1+1` (calibration; ledger G1.D4; VDT
report l. 25 and l. 199, claim 4c: "f = [+i(x), −o(x), pad(l)] at {i: 2, o: 2}. It is a typed,
determinate, exhaustive member"). -/
def calPaddedIdentity : RawConstellation signature :=
  calOneStar (calArrowStar (.var 0) (.var 0) [branchTerm .left])

theorem calPaddedIdentity_rcShaped :
    RcShaped (calKappa (.sum .one .one) (.sum .one .one)) (arrowPlacement 0 1) calPaddedIdentity :=
  rcShaped_calOneStar (Γ := calCtx (.sum .one .one) (.sum .one .one)) rfl rfl
    (.var ⟨rfl, sortInhabited_gen _⟩) (.var ⟨rfl, sortInhabited_gen _⟩) fun r hr => by
      rw [List.mem_singleton.mp hr]
      exact ⟨plainTerm_branchTerm _, fun y hy => absurd hy
        (Term.ground_iff_forall_not_hasVar.mp (ground_branchTerm _) y), noGenCtor_branchTerm _⟩

/-- **The padded identity is an arrow of `M_c^gen`** (calibration; ledger G1.D4): determinate, its
one variable being in the input; exhaustive; so a member (IC6). -/
theorem calPaddedIdentity_caseArrow :
    CaseArrow (calKappa (.sum .one .one) (.sum .one .one)) 0 1 calPaddedIdentity := by
  have hadm : RcAdmissible (calKappa (.sum .one .one) (.sum .one .one)) (arrowPlacement 0 1)
      calPaddedIdentity := by
    refine ⟨calPaddedIdentity_rcShaped, fun k s hs Γ _ x τ j _ hx => ?_⟩
    obtain ⟨rfl, rfl⟩ := eq_of_calOneStar hs
    refine ⟨⟨0, by decide⟩, rootSite 0, .var 0, inputSite_arrow_iff.mpr rfl, rfl, ?_⟩
    match j, hx with
    | ⟨0, _⟩, hx => exact hasVar_of_hasVar_siteRay hx
    | ⟨1, _⟩, hx => exact hasVar_of_hasVar_siteRay hx
    | ⟨2, _⟩, hx =>
      exact (Term.ground_iff_forall_not_hasVar.mp (ground_branchTerm .left) x hx).elim
    | ⟨n + 3, hn⟩, _ => exact absurd hn (by simp [calArrowStar])
  refine ⟨hadm, (memberIffExhaustive_holds _ 0 1 _ _ rfl rfl _ hadm).mpr fun v hv => ?_⟩
  refine ⟨0, _, calCtx (.sum .one .one) (.sum .one .one), ⟨0, by decide⟩, .var 0, rfl,
    (calPaddedIdentity_rcShaped.typed 0 _ rfl).elim fun Γ hΓ => ?_, rfl, fun _ => v,
    fun x s hx => ?_, rfl⟩
  · exact calArrowStar_typed rfl rfl (.var ⟨rfl, sortInhabited_gen _⟩)
      (.var ⟨rfl, sortInhabited_gen _⟩) fun r hr => by
        rw [List.mem_singleton.mp hr]
        exact ⟨plainTerm_branchTerm _, fun y hy => absurd hy
          (Term.ground_iff_forall_not_hasVar.mp (ground_branchTerm _) y), noGenCtor_branchTerm _⟩
  · unfold calCtx at hx
    split at hx
    · cases hx
      exact hv
    · split at hx
      · cases hx
        exact hv
      · cases hx

/-- **A pad-bearing deterministic arrow satisfies the copy and discard laws** (calibration; ledger
G1.D4; the review of #490's suite, "a pad-bearing deterministic arrow"): with principal unifiers,
up to `≃_c`. The literal laws, where VDT finds the pad counted once on one side and twice on the
other (VDT report claim 4c, ll. 198–205), are D-5's, not claimed here. -/
theorem calPaddedIdentity_copy_discard (hMGU : HMGU) {ρ₀ ρ₁ : SiteRelocation}
    (hρ₀i : ρ₀.map (rootSite 0) = leafSite 5 .left)
    (hρ₀o : ρ₀.map (rootSite 1) = leafSite 3 .left)
    (hρ₁i : ρ₁.map (rootSite 0) = leafSite 5 .right)
    (hρ₁o : ρ₁.map (rootSite 1) = leafSite 3 .right) :
    (∀ E₁ E₂, WiredCutExecution (.negAtom 1) (1, []) (2, []) calPaddedIdentity
          (copyStar (rootSite 2) (leafSite 3 .left) (leafSite 3 .right)) E₁ →
        WiredCutExecution (.par (.negAtom 0) (.negAtom 0)) (4, []) (5, [])
          (copyStar (rootSite 0) (leafSite 4 .left) (leafSite 4 .right))
          (parTwice ρ₀ ρ₁ calPaddedIdentity) E₂ →
        EquivC ((Location.single (S := genSignature) (rootSite 0) (.sum .one .one)).union
          ((Location.single (S := genSignature) (leafSite 3 .left) (.sum .one .one)).union
            (Location.single (S := genSignature) (leafSite 3 .right) (.sum .one .one)))) E₁ E₂) ∧
      ∀ E, WiredCutExecution (.negAtom 1) (1, []) (2, []) calPaddedIdentity
          (discardStar (rootSite 2)) E →
        EquivC (Location.single (S := genSignature) (rootSite 0) (.sum .one .one)) E
          (discardStar (rootSite 0)) := by
  obtain ⟨hcopy, hdiscard⟩ := copyLaw_holds hMGU _ 0 1 _ _ rfl rfl _ calPaddedIdentity_rcShaped
    ⟨0, rfl⟩ ρ₀ ρ₁ hρ₀i hρ₀o hρ₁i hρ₁o
  have hcase := calPaddedIdentity_caseArrow
  exact ⟨hcopy.mpr (functional_of_rcAdmissible rfl rfl hcase.1),
    hdiscard.mpr ((memberIffExhaustive_holds _ 0 1 _ _ rfl rfl _ hcase.1).mp hcase.2)⟩

end Padded

end TranscendentalSyntax.MLL.CaseTyped
