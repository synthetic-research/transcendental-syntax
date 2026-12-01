import Experiments.CaseTyped.FreshVariables
import Experiments.CaseTyped.PointBiorthogonals

/-!
# R_c⁺: the observational normalisation `f ↦ f°` (D4, DT's admissible partner)

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module is the observational normalisation of DT's D4
(DT report §1.10, l. 324: "The admissible partner: f° = f with every one-value fresh variable
replaced by its value. f° is unique up to ≃_c"), as the review of #490 asks for it: "This would also
establish the observational normalization to a determinate arrow by replacing singleton-sort fresh
variables with their unique value (prove retained shape and relation)".

**What it proves.**
- *The one-value generated types* (`unitLike`, `oneValueSort_iff_unitLike`,
  `eq_genValue_of_unitLike`; DT report l. 288, "Under this grammar, the one-value sorts are exactly
  the products of 1"; VDT report l. 195): a generated type has at most one closed value iff it is a
  product of `1`s, and then `genValue` is that value.
- *The normalisation* (`freshNormal o B f`; star by star `freshNormalStar`, ray by ray
  `freshFillRay`, payload by payload `freshFill`): in each star, the payload of the `−` ray at the
  output `o` is filled along the output type `B`: a variable that occurs in none of the star's other
  rays (`keptVars`: its input payload's and its pads'), at a position of a unit-like type, becomes
  that type's value. The fill reads each variable's type off its position, so `f°` is a function of
  `f`, the output site and the output type: no sort context is chosen. For a typed star the fill is
  the substitution `freshSubst` that any sort context typing it gives (`freshFill_eq_subst`,
  `freshFillRay_eq_subst`, `freshNormalStar_eq_instanceStar`): `f°`'s stars are instances of `f`'s.
- *The relation is kept* (`arrowRel_freshNormal_iff`; DT report l. 327, "R_{f°} = R_f"), for a typed
  `f` at a location where the output has the type `B`: a closed sorted substitution does not see the
  replaced variables, whose one value it already gives them (`subst_freshSubst`), and one of `f°`'s
  star, composed with the fill's substitution, is one of `f`'s (F2's `instance_ctx`).
- *The shape is kept* (`rcShaped_freshNormal`): through `rcShaped_of_arrowShape`, the converse of
  IC6's `arrowShape_of_rcShaped` at the arrows' placement: an arrow-shaped, typed constellation with
  finite support, a star and pairwise non-unifiable guards is R_c-shaped (its stars have even
  profiles, `ArrowShape.evenProfiles`; a branch keeps exactly one star). `f°` is typed
  (`typed_freshNormal`), has `f`'s arrow shape (`arrowShape_freshNormal`) and `f`'s guards
  (`rayRef_freshNormal_plus_iff`).
- *`f ≃_c f°`* (`equivC_freshNormal`), by D1-b (`equivC_iff_arrowRel`).
- *Under the criterion `f°` is determinate* (`determinate_freshNormal`), so R_c-admissible
  (`rcAdmissible_freshNormal`): a variable of a star of `f°` is one of `f`'s star that the fill
  kept; if it were not in the input payload it would be fresh, of a one-value type by the
  criterion (`FreshOutputsOneValue`), so unit-like, and in no other ray: the fill would have
  replaced it.

**Source contract.**
- DT's final report §1.10, ll. 320–328 (D4; "The admissible partner: f° = f with every one-value
  fresh variable replaced by its value. f° is unique up to ≃_c"; "Then R_{f°} = R_f, so f ≃_c f° by
  D1-b"), and l. 288 (the one-value sorts).
- VDT's final report, claim 4 (b), l. 195 ("The one-value sorts are exactly the products of 1"), and
  claim 5, l. 246 (the one-value precision: "the three cases are ≃_c to their values").
- The TFa record 7230024791 (corrected) §2: "In general, a non-determinate member is ≃_c to an
  admissible arrow iff each of its fresh output variables has a one-value sort".
- The DT/GC record 7236434619 §1 (the one-value precision), the VDT record 7238091634, and the
  review of #490.

**What is not claimed.**
- DT's uniqueness of `f°` beyond D1-b: any two R_c-shaped constellations with `f`'s relation are
  `≃_c` (`equivC_iff_arrowRel`); this module constructs one.
- The normalisation over other sort signatures: the fill reads the generated types, whose one-value
  types are decided (`unitLike`); a base sort with one value, as B4's `U`, would need a decision of
  its own.
- Anything on the nose (`~ps`): `f°` differs from `f` literally when a fresh output variable has a
  one-value type, DT's one-value precision. D-5, the literal laws, and the empty candidate, which
  the hypotheses `∃ k, (f k).isSome` exclude.

**Choices made here.**
- *The kept variables are those of the star's other rays*, its input payload's and its pads'
  (`keptVars`). A pad holds no sorted variable, so at the arrows' location the replaced variables
  are exactly DT's one-value fresh ones; guard variables of a one-value type stay variables.
- *The fill reads types off positions*, along the shapes of F1's projection (`SortOracle.childShape`
  of the generated types' oracle), rather than from a chosen sort context: no context is chosen, and
  every context typing a star gives the same instance (`freshFillRay_eq_subst`).
- *`rcShaped_of_arrowShape` takes the guards' disjointness as a hypothesis*, at the arrows'
  placement: the arrow shape and typing fix everything else of R_c-shapedness.

**Choice.** `equivC_freshNormal` uses `Classical.choice`, through D1-b's `equivC_iff_arrowRel`.
Every other declaration here uses none: the one-value types, the fill and its lemmas, the
normalisation of rays, stars and constellations, `arrowRel_freshNormal_iff`,
`ArrowShape.evenProfiles` (its matching decided by the input's position), `rcShaped_of_arrowShape`
(a branch's star found by a search below the support's bound, `exists_ne_occurs_or_eq`),
`rcShaped_freshNormal`, `determinate_freshNormal` and `rcAdmissible_freshNormal`.

**Ledger** (plan §4). Scope: base. Generated here: `arrowRel_freshNormal_iff`,
`rcShaped_freshNormal`, `equivC_freshNormal`, `determinate_freshNormal` and
`rcAdmissible_freshNormal` (G1.D4, given S0.*). Support: the one-value types (S0.sorts, S0.pres),
the fill and its substitution (S0.sorts, S0.pres), the normalisation of rays, stars and
constellations (S0.sequent), its typing (S0.universe), and `rcShaped_of_arrowShape` with its lemmas
(S0.sequent, S0.H3c). Supplied here: nothing.

**Imports.** `CaseTyped.FreshVariables`, for the criterion (`OneValueSort`, `FreshOutputsOneValue`);
through it `CaseTyped.CopyLaw`, IC6's `CaseTyped.InternalCompleteness` (`ArrowShape`,
`arrowShape_of_rcShaped`, `isAlternative_arrow_iff`, `arrowLocation_isCaseTyped`), D-2's
`CaseTyped.ArrowRelations` (`equivC_iff_arrowRel`, `restrictCtx_eq_some`), F2's
`CaseTyped.RelationalInvariance` (`instanceStar`, `instance_ctx`, `subst_eq_of_fix`,
`exists_hasVar_of_hasVar_subst`, `starRayAt_mapRays`), `CaseTyped.ChainExecutions`
(`RayTyped.subst`), `CaseTyped.CoPoints` (`genValue`, `sortInhabited_gen`) and F1's
`CaseTyped.Grounding` (`SortOracle.childShape`, `SortOracle.gen`, `subst_unitTerm`,
`subst_pairTerm`). `CaseTyped.PointBiorthogonals`, for `pairTerm_inj` and
`eq_unitTerm_of_isValue_one`.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

/-! ## The one-value generated types -/

section OneValue

/-- **A product of `1`s**, decided (support; ledger S0.sorts; DT report l. 288: "Under this grammar,
the one-value sorts are exactly the products of 1"). -/
def unitLike : CaseSort genSignature.Base → Bool
  | .one => true
  | .sum _ _ => false
  | .prod a b => unitLike a && unitLike b
  | .base b => nomatch (b : Empty)

/-- **The one-value generated types are the products of `1`** (support; ledger S0.sorts; DT
report l. 288; VDT report l. 195, "The one-value sorts are exactly the products of 1"): a sum has
the two values `inl(v)` and `inr(w)`, and a product has one value exactly when both factors have,
every generated type being inhabited. -/
theorem oneValueSort_iff_unitLike :
    ∀ τ : CaseSort genSignature.Base, OneValueSort genSignature τ ↔ unitLike τ = true
  | .one => ⟨fun _ => rfl, fun _ v w hv hw =>
      (eq_unitTerm_of_isValue_one hv).trans (eq_unitTerm_of_isValue_one hw).symm⟩
  | .sum a b => by
      refine ⟨fun h => absurd (h _ _ (.inl (isValue_genValue a)) (.inr (isValue_genValue b)))
        (ctorTerm_ne_of_ne (GenCtor.six_le_symbol .inr) (by decide)), fun h => nomatch h⟩
  | .prod a b => by
      have iha := oneValueSort_iff_unitLike a
      have ihb := oneValueSort_iff_unitLike b
      constructor
      · intro h
        have ha : OneValueSort genSignature a := fun u u' hu hu' =>
          (pairTerm_inj (h _ _ (.pair hu (isValue_genValue b)) (.pair hu' (isValue_genValue b)))).1
        have hb : OneValueSort genSignature b := fun u u' hu hu' =>
          (pairTerm_inj (h _ _ (.pair (isValue_genValue a) hu) (.pair (isValue_genValue a) hu'))).2
        exact Bool.and_eq_true_iff.mpr ⟨iha.mp ha, ihb.mp hb⟩
      · intro h v w hv hw
        obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h
        unfold IsValue at hv hw
        cases hv with
        | var h => exact h.elim
        | pair hu₁ hu₂ =>
            cases hw with
            | var h => exact h.elim
            | pair hw₁ hw₂ =>
                rw [iha.mpr ha _ _ hu₁ hw₁, ihb.mpr hb _ _ hu₂ hw₂]
  | .base b => nomatch (b : Empty)

/-- **The value of a unit-like type is its only one** (support; ledger S0.pres). -/
theorem eq_genValue_of_unitLike {τ : CaseSort genSignature.Base} (h : unitLike τ = true)
    {v : Term signature} (hv : IsValue genSignature τ v) : v = genValue τ :=
  (oneValueSort_iff_unitLike τ).mpr h _ _ hv (isValue_genValue τ)

end OneValue

/-! ## The fill: one-value variables replaced by their values, read along a sort -/

section Fill

/-- **The fill of a term along a sort shape** (support; ledger S0.sorts): a variable that is not
kept, at a position of a unit-like type, becomes that type's value; every other variable, and every
head, is kept. The shape of each argument is the oracle's (`SortOracle.childShape`), as in F1's
projection. -/
def freshFill (keep : Nat → Bool) :
    Term signature → SortShape genSignature.Base → Term signature
  | .var x, .sort τ => if keep x || !unitLike τ then .var x else genValue τ
  | .var x, .dot _ _ => .var x
  | .var x, .leaf => .var x
  | .app h args, sh =>
      .app h fun j => freshFill keep (args j) (SortOracle.gen.childShape h sh j.val)

/-- **The substitution of the fill under a sort context** (support; ledger S0.pres): a variable that
is not kept, of a unit-like type, goes to that type's value; every other variable is kept. -/
def freshSubst (keep : Nat → Bool) (Γ : SortCtx genSignature) (x : Nat) : Term signature :=
  match Γ x with
  | some τ => if keep x || !unitLike τ then .var x else genValue τ
  | none => .var x

/-- **A ground term is its own fill** (support; ledger S0.sorts). -/
theorem freshFill_of_ground (keep : Nat → Bool) :
    ∀ {t : Term signature}, Term.Ground t → ∀ sh, freshFill keep t sh = t
  | .var _, h, _ => h.elim
  | .app _ _, h, _ => congrArg (Term.app _) (funext fun j => freshFill_of_ground keep (h j) _)

/-- **The fill of a plain term is plain** (support; ledger S0.universe). -/
theorem plainTerm_freshFill (keep : Nat → Bool) {t : Term signature} (ht : PlainTerm t) :
    ∀ sh, PlainTerm (freshFill keep t sh) := by
  induction ht with
  | var x =>
      intro sh
      cases sh with
      | sort τ =>
          show PlainTerm (if keep x || !unitLike τ then .var x else genValue τ)
          split
          · exact .var x
          · exact (isValue_genValue τ).plainTerm
      | dot _ _ => exact .var x
      | leaf => exact .var x
  | app f _ _ ih => exact fun sh => .app f _ fun j => ih j _

/-- **The fill of a term of a type is its substitution** (support; ledger S0.sorts): for `t` in
`T_τ` under `Γ`, filling `t` along `τ` is substituting `freshSubst keep Γ` in it, the fill reading
each variable's type off its position and the substitution off `Γ`. -/
theorem freshFill_eq_subst (keep : Nat → Bool) {Γ : SortCtx genSignature}
    {τ : CaseSort genSignature.Base} {t : Term signature} (ht : InT genSignature Γ τ t) :
    freshFill keep t (.sort τ) = Term.subst (freshSubst keep Γ) t := by
  unfold InT at ht
  induction ht with
  | @var x s hv =>
      show (if keep x || !unitLike s then .var x else genValue s) = freshSubst keep Γ x
      unfold freshSubst
      rw [hv.1]
  | unit =>
      rw [freshFill_of_ground keep (ground_of_isValue (S := genSignature) (τ := .one) .unit),
        subst_unitTerm]
  | @inl a b u _ ih =>
      show Term.app (.plain GenCtor.inl.symbol) (fun j => freshFill keep u
          (SortOracle.gen.childShape (.plain GenCtor.inl.symbol) (.sort (.sum a b)) j.val)) =
        Term.subst _ (inlTerm u)
      have hc : ∀ n, SortOracle.gen.childShape (.plain GenCtor.inl.symbol) (.sort (.sum a b)) n =
          .sort a := fun _ => ite_eq_left rfl
      simp only [hc, ih]
      rfl
  | @inr a b u _ ih =>
      show Term.app (.plain GenCtor.inr.symbol) (fun j => freshFill keep u
          (SortOracle.gen.childShape (.plain GenCtor.inr.symbol) (.sort (.sum a b)) j.val)) =
        Term.subst _ (inrTerm u)
      have hc : ∀ n, SortOracle.gen.childShape (.plain GenCtor.inr.symbol) (.sort (.sum a b)) n =
          .sort b := fun _ => ite_eq_right (by decide)
      simp only [hc, ih]
      rfl
  | @pair a b u v _ _ ih₁ ih₂ =>
      rw [subst_pairTerm]
      show Term.app (.plain GenCtor.pair.symbol) (fun _ => Term.app (.plain 1) fun j =>
          freshFill keep (if j.val = 0 then u else v)
            (SortOracle.gen.childShape (.plain 1) (.dot (.sort a) (.sort b)) j.val)) =
        Term.app (.plain GenCtor.pair.symbol) fun _ =>
          Term.app (.plain 1) fun j => if j.val = 0 then Term.subst _ u else Term.subst _ v
      refine congrArg _ (funext fun _ => congrArg _ (funext fun j => ?_))
      by_cases hj : j.val = 0
      · have hc : SortOracle.gen.childShape (.plain 1) (.dot (.sort a) (.sort b)) j.val =
            .sort a := ite_eq_left hj
        rw [hc, ite_eq_left hj, ite_eq_left hj, ih₁]
      · have hc : SortOracle.gen.childShape (.plain 1) (.dot (.sort a) (.sort b)) j.val =
            .sort b := ite_eq_right hj
        rw [hc, ite_eq_right hj, ite_eq_right hj, ih₂]
  | @base c => exact nomatch (c : Empty)

/-- **A closed sorted substitution does not see the fill's substitution** (support; ledger
S0.pres): a variable that the substitution replaces has a unit-like type, whose one value is the
closed substitution's value there. -/
theorem subst_freshSubst {keep : Nat → Bool} {Γ : SortCtx genSignature}
    {σ : Nat → Term signature} (hσ : ClosedSorted genSignature Γ σ) (u : Term signature) :
    Term.subst σ (Term.subst (freshSubst keep Γ) u) = Term.subst σ u := by
  rw [SourceDualDescent.subst_subst]
  refine Term.subst_congr_hasVar _ _ fun z _ => ?_
  unfold freshSubst
  cases hz : Γ z with
  | none => rfl
  | some τ =>
      show Term.subst σ (if keep z || !unitLike τ then .var z else genValue τ) = σ z
      split
      · rfl
      · rename_i hk
        have hu : unitLike τ = true := by
          cases h : unitLike τ with
          | true => rfl
          | false => rw [h, Bool.not_false, Bool.or_true] at hk; exact absurd rfl hk
        rw [Term.subst_of_ground (ground_of_isValue (isValue_genValue τ)),
          eq_genValue_of_unitLike hu (hσ z τ hz)]

end Fill

/-! ## The normalisation of rays, stars and constellations -/

section Normal

/-- **`r` is a `−` ray at `o`**, decided (support; ledger S0.sequent). -/
def isMinusRayAt (o : StableSite) : Term signature → Bool
  | .var _ => false
  | .app (.plain _) _ => false
  | .app (.colour true _ _) _ => false
  | .app (.colour false c _) _ => decide (c = o.colour)

/-- **The `−` rays at `o` are the site rays of sign `−` at `o`** (support; ledger S0.sequent). -/
theorem isMinusRayAt_siteRay {o ℓ : StableSite} {b : Bool} {t : Term signature} :
    isMinusRayAt o (LocalisedStellar.siteRay b ℓ t) = true ↔ b = false ∧ ℓ = o := by
  cases b
  · show decide (ℓ.colour = o.colour) = true ↔ _
    rw [decide_eq_true_iff]
    exact ⟨fun h => ⟨rfl, StableSite.colour_injective h⟩, fun ⟨_, h⟩ => h ▸ rfl⟩
  · show false = true ↔ true = false ∧ ℓ = o
    simp

/-- **No plain ray is a site ray** (support; ledger S0.sequent). -/
theorem isMinusRayAt_of_plain {o : StableSite} {r : Term signature} (h : PlainTerm r) :
    isMinusRayAt o r = false := by
  cases h <;> rfl

/-- **The normalisation of a ray** (support; ledger S0.sequent): a `−` ray at `o` gets its payload
filled along the output type `B`; every other ray is kept. -/
def freshFillRay (o : StableSite) (B : CaseSort genSignature.Base) (keep : Nat → Bool) :
    Term signature → Term signature
  | .var x => .var x
  | .app (.plain f) args => .app (.plain f) args
  | .app (.colour true c hc) args => .app (.colour true c hc) args
  | .app (.colour false c hc) args =>
      if c = o.colour then .app (.colour false c hc) fun j => freshFill keep (args j) (.sort B)
      else .app (.colour false c hc) args

/-- **A ray that is no `−` ray at `o` is kept** (support; ledger S0.sequent). -/
theorem freshFillRay_of_not_isMinusRayAt {o : StableSite} {B : CaseSort genSignature.Base}
    {keep : Nat → Bool} : ∀ {r : Term signature}, isMinusRayAt o r = false →
      freshFillRay o B keep r = r
  | .var _, _ => rfl
  | .app (.plain _) _, _ => rfl
  | .app (.colour true _ _) _, _ => rfl
  | .app (.colour false c _) _, h => by
      have hne : ¬ c = o.colour := of_decide_eq_false h
      show (if c = o.colour then _ else _) = _
      rw [ite_eq_right hne]

/-- **A `−` ray at `o` gets its payload filled** (support; ledger S0.sequent). -/
theorem freshFillRay_minus {o : StableSite} {B : CaseSort genSignature.Base} {keep : Nat → Bool}
    (t : Term signature) :
    freshFillRay o B keep (LocalisedStellar.siteRay false o t) =
      LocalisedStellar.siteRay false o (freshFill keep t (.sort B)) := by
  show (if o.colour = o.colour then _ else _) = _
  rw [ite_eq_left rfl]
  rfl

/-- **A site ray stays a site ray of its sign and site** (support; ledger S0.sequent). -/
theorem freshFillRay_siteRay {o : StableSite} {B : CaseSort genSignature.Base}
    {keep : Nat → Bool} (b : Bool) (ℓ : StableSite) (t : Term signature) :
    ∃ t', freshFillRay o B keep (LocalisedStellar.siteRay b ℓ t) =
      LocalisedStellar.siteRay b ℓ t' := by
  by_cases h : b = false ∧ ℓ = o
  · obtain ⟨rfl, rfl⟩ := h
    exact ⟨_, freshFillRay_minus t⟩
  · refine ⟨t, freshFillRay_of_not_isMinusRayAt ?_⟩
    cases hm : isMinusRayAt o (LocalisedStellar.siteRay b ℓ t) with
    | false => rfl
    | true => exact absurd (isMinusRayAt_siteRay.mp hm) h

/-- **A `+` ray is kept** (support; ledger S0.sequent). -/
theorem freshFillRay_plus {o : StableSite} {B : CaseSort genSignature.Base} {keep : Nat → Bool}
    (ℓ : StableSite) (t : Term signature) :
    freshFillRay o B keep (LocalisedStellar.siteRay true ℓ t) = LocalisedStellar.siteRay true ℓ t :=
  rfl

/-- **The variables the normalisation of a star keeps** (support; ledger S0.sequent): those of its
rays other than its `−` rays at `o`, its input payload's and its pads'. -/
def keptVars (o : StableSite) (s : RawStar signature) : List Nat :=
  (List.finRange s.1).flatMap fun p => if isMinusRayAt o (s.2 p) = true then [] else (s.2 p).varList

theorem mem_keptVars {o : StableSite} {s : RawStar signature} {x : Nat} :
    x ∈ keptVars o s ↔ ∃ p, isMinusRayAt o (s.2 p) = false ∧ (s.2 p).HasVar x := by
  unfold keptVars
  constructor
  · intro h
    obtain ⟨p, -, hp⟩ := List.mem_flatMap.mp h
    cases hm : isMinusRayAt o (s.2 p) with
    | true => simp [hm] at hp
    | false =>
        simp only [hm] at hp
        exact ⟨p, hm, Term.hasVar_of_mem_varList hp⟩
  · rintro ⟨p, hm, hx⟩
    refine List.mem_flatMap.mpr ⟨p, List.mem_finRange p, ?_⟩
    simp only [hm]
    exact Term.mem_varList hx

/-- **The normalisation of a star** (support; ledger S0.sequent): its `−` rays at `o` filled along
`B`, keeping the variables of its other rays. -/
def freshNormalStar (o : StableSite) (B : CaseSort genSignature.Base) (s : RawStar signature) :
    RawStar signature :=
  s.mapRays (freshFillRay o B fun x => decide (x ∈ keptVars o s))

/-- **The observational normalisation `f°`** (support; ledger S0.sequent; DT report §1.10, l. 324:
"f° = f with every one-value fresh variable replaced by its value"): every star normalised, the
occurrences kept. At the arrows' placement `o` is the output `(1, [])` and `B` the output type. -/
def freshNormal (o : StableSite) (B : CaseSort genSignature.Base) (f : RawConstellation signature) :
    RawConstellation signature :=
  fun k => (f k).map (freshNormalStar o B)

/-- **The normalisation of a ray of a typed star is an instance of it** (support; ledger S0.pres):
under the substitution that sends every variable of a unit-like type that the star does not keep to
that type's value. The output's payload is in `T_B`, so the fill along `B` is that substitution
(`freshFill_eq_subst`); every other ray has only kept variables, which it fixes. -/
theorem freshFillRay_eq_subst {L : Location genSignature} {o : StableSite}
    {B : CaseSort genSignature.Base} (ho : L.sortAt o = some B) {s : RawStar signature}
    {Γ : SortCtx genSignature} (hΓ : ∀ j, RayTyped genSignature L Γ (s.2 j)) (p : Fin s.1) :
    freshFillRay o B (fun x => decide (x ∈ keptVars o s)) (s.2 p) =
      Term.subst (freshSubst (fun x => decide (x ∈ keptVars o s)) Γ) (s.2 p) := by
  cases hm : isMinusRayAt o (s.2 p) with
  | false =>
      rw [freshFillRay_of_not_isMinusRayAt hm]
      refine (subst_eq_of_fix fun y hy => ?_).symm
      have hk : decide (y ∈ keptVars o s) = true :=
        decide_eq_true (mem_keptVars.mpr ⟨p, hm, hy⟩)
      unfold freshSubst
      cases Γ y with
      | none => rfl
      | some τ => simp [hk]
  | true =>
      rcases hΓ p with ⟨b, ℓ, t, he, -, ⟨τ, hτ, ht⟩ | ⟨hτ, -⟩⟩ | hpad
      · rw [he] at hm ⊢
        obtain ⟨rfl, rfl⟩ := isMinusRayAt_siteRay.mp hm
        rw [ho] at hτ
        cases hτ
        rw [freshFillRay_minus, freshFill_eq_subst _ ht]
        rfl
      · rw [he] at hm
        obtain ⟨-, rfl⟩ := isMinusRayAt_siteRay.mp hm
        rw [ho] at hτ
        cases hτ
      · rw [isMinusRayAt_of_plain hpad.1] at hm
        cases hm

/-- **The normalisation of a typed star is an instance of it** (support; ledger S0.pres), ray by ray
(`freshFillRay_eq_subst`). -/
theorem freshNormalStar_eq_instanceStar {L : Location genSignature} {o : StableSite}
    {B : CaseSort genSignature.Base} (ho : L.sortAt o = some B) {s : RawStar signature}
    {Γ : SortCtx genSignature} (hΓ : ∀ j, RayTyped genSignature L Γ (s.2 j)) :
    freshNormalStar o B s =
      instanceStar s (freshSubst (fun x => decide (x ∈ keptVars o s)) Γ) :=
  congrArg (Sigma.mk s.1) (funext fun p => freshFillRay_eq_subst ho hΓ p)

/-- **The stars of `f°`** (support; ledger S0.sequent). -/
theorem freshNormal_apply (o : StableSite) (B : CaseSort genSignature.Base)
    (f : RawConstellation signature) (k : Nat) :
    freshNormal o B f k = (f k).map (freshNormalStar o B) :=
  rfl

/-- **`f°` has the stars of `f`** (support; ledger S0.sequent). -/
theorem occurs_freshNormal {o : StableSite} {B : CaseSort genSignature.Base}
    {f : RawConstellation signature} {k : Nat} : Occurs (freshNormal o B f) k ↔ Occurs f k := by
  unfold Occurs freshNormal
  rw [Option.isSome_map]

/-- **The rays of `f°`** (support; ledger S0.sequent): those of `f`, normalised. -/
theorem rayRef_freshNormal {o : StableSite} {B : CaseSort genSignature.Base}
    {f : RawConstellation signature} {k : Nat} {s : RawStar signature} (hs : f k = some s)
    (p : Nat) :
    (freshNormal o B f).rayRef k p =
      (f.rayRef k p).map (freshFillRay o B fun x => decide (x ∈ keptVars o s)) := by
  have h : freshNormal o B f k = some (freshNormalStar o B s) := by
    rw [freshNormal_apply, hs]
    rfl
  rw [rayRef_eq_rayAt h, rayRef_eq_rayAt hs]
  exact starRayAt_mapRays s _ p

/-- **A site ray of `f°` is a site ray of `f` of its sign and site** (support; ledger S0.sequent),
for typed `f`, whose rays are site rays and plain pads. -/
theorem exists_rayRef_of_freshNormal {L : Location genSignature} {o : StableSite}
    {B : CaseSort genSignature.Base} {f : RawConstellation signature}
    (hT : Typed genSignature L f) {k p : Nat} {c : Bool} {ℓ : StableSite} {u : Term signature}
    (h : (freshNormal o B f).rayRef k p = some (LocalisedStellar.siteRay c ℓ u)) :
    ∃ u₀, f.rayRef k p = some (LocalisedStellar.siteRay c ℓ u₀) := by
  have hk : Occurs f k := occurs_freshNormal.mp (RawConstellation.isSome_of_rayRef h)
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hk
  rw [rayRef_freshNormal hs] at h
  obtain ⟨r, hr, hfr⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨Γ, hΓ⟩ := hT k s hs
  rw [rayRef_eq_rayAt hs] at hr
  obtain ⟨j, hj, -⟩ := exists_of_starRayAt hr
  rcases hΓ j with ⟨b, ℓ', t, he, -⟩ | hpad
  · rw [hj] at he
    subst he
    obtain ⟨t', ht'⟩ := freshFillRay_siteRay (o := o) (B := B)
      (keep := fun x => decide (x ∈ keptVars o s)) b ℓ' t
    rw [ht'] at hfr
    obtain ⟨rfl, rfl, -⟩ := LocalisedStellar.siteRay_inj hfr
    exact ⟨t, by rw [rayRef_eq_rayAt hs, hr]⟩
  · rw [hj] at hpad
    rw [freshFillRay_of_not_isMinusRayAt (isMinusRayAt_of_plain hpad.1)] at hfr
    rw [hfr] at hpad
    exact absurd hpad.1 LocalisedStellar.siteRay_not_plain

/-- **The `+` rays of `f°` are those of `f`** (support; ledger S0.sequent). -/
theorem rayRef_freshNormal_plus_iff {L : Location genSignature} {o : StableSite}
    {B : CaseSort genSignature.Base} {f : RawConstellation signature}
    (hT : Typed genSignature L f) {k p : Nat} {ℓ : StableSite} {u : Term signature} :
    (freshNormal o B f).rayRef k p = some (LocalisedStellar.siteRay true ℓ u) ↔
      f.rayRef k p = some (LocalisedStellar.siteRay true ℓ u) := by
  constructor
  · intro h
    obtain ⟨u₀, h₀⟩ := exists_rayRef_of_freshNormal hT h
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp (RawConstellation.isSome_of_rayRef h₀)
    rw [rayRef_freshNormal hs, h₀, Option.map_some, freshFillRay_plus] at h
    rw [h₀, (LocalisedStellar.siteRay_inj (Option.some.inj h)).2.2]
  · intro h
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp (RawConstellation.isSome_of_rayRef h)
    rw [rayRef_freshNormal hs, h, Option.map_some, freshFillRay_plus]

/-- **The output rays of `f°`** (support; ledger S0.sequent): `f`'s, their payloads filled. -/
theorem rayRef_freshNormal_minus {o : StableSite} {B : CaseSort genSignature.Base}
    {f : RawConstellation signature} {k p : Nat} {t : Term signature}
    (h : f.rayRef k p = some (LocalisedStellar.siteRay false o t)) :
    ∃ t', (freshNormal o B f).rayRef k p = some (LocalisedStellar.siteRay false o t') := by
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp (RawConstellation.isSome_of_rayRef h)
  rw [rayRef_freshNormal hs, h, Option.map_some, freshFillRay_minus]
  exact ⟨_, rfl⟩

end Normal

/-! ## Typing and the relation of `f°` -/

section Relation

variable {L : Location genSignature} {i o : StableSite} {B : CaseSort genSignature.Base}
  {f : RawConstellation signature}

/-- **The fill's substitution sends every variable to a plain term** (support; ledger
S0.universe). -/
theorem plainTerm_freshSubst (keep : Nat → Bool) (Γ : SortCtx genSignature) (y : Nat) :
    PlainTerm (freshSubst keep Γ y) := by
  unfold freshSubst
  cases Γ y with
  | none => exact .var y
  | some τ =>
      show PlainTerm (if keep y || !unitLike τ then .var y else genValue τ)
      split
      · exact .var y
      · exact (isValue_genValue τ).plainTerm

/-- **The fill's substitution keeps a typed ray typed** (support; ledger S0.universe): it sends a
variable of type `τ` to itself or to `τ`'s value, and an R00 variable to itself. -/
theorem rayTyped_freshSubst {Γ : SortCtx genSignature} {keep : Nat → Bool} {r : Term signature}
    (h : RayTyped genSignature L Γ r) :
    RayTyped genSignature L Γ (Term.subst (freshSubst keep Γ) r) := by
  refine h.subst (fun y τ _ hyτ => ?_) (fun y _ hy => ⟨y, ?_, hy⟩)
  · show InT genSignature Γ τ (freshSubst keep Γ y)
    unfold freshSubst
    rw [hyτ]
    show InT genSignature Γ τ (if keep y || !unitLike τ then .var y else genValue τ)
    split
    · exact .var ⟨hyτ, sortInhabited_gen τ⟩
    · exact InTWith.mono (fun _ _ h => h.elim) (isValue_genValue τ)
  · unfold freshSubst
    rw [hy]

/-- **A site ray under the fill's substitution came from a site ray of its sign and site**
(support; ledger S0.universe): a typed ray is a site ray or a plain pad, and a plain pad stays
plain. -/
theorem eq_siteRay_of_subst_freshSubst {Γ : SortCtx genSignature} {keep : Nat → Bool}
    {r : Term signature} (hr : RayTyped genSignature L Γ r) {b : Bool} {ℓ : StableSite}
    {u : Term signature}
    (h : Term.subst (freshSubst keep Γ) r = LocalisedStellar.siteRay b ℓ u) :
    ∃ u₀, r = LocalisedStellar.siteRay b ℓ u₀ ∧ u = Term.subst (freshSubst keep Γ) u₀ := by
  rcases hr with ⟨b', ℓ', t, rfl, -⟩ | hpad
  · rw [LocalisedStellar.subst_siteRay] at h
    obtain ⟨rfl, rfl, rfl⟩ := LocalisedStellar.siteRay_inj h
    exact ⟨t, rfl, rfl⟩
  · have hp : PlainTerm (Term.subst (freshSubst keep Γ) r) :=
      plainTerm_subst hpad.1 fun y _ => plainTerm_freshSubst keep Γ y
    rw [h] at hp
    exact absurd hp LocalisedStellar.siteRay_not_plain

/-- **`f°` is typed** (support; ledger S0.universe): each star under its own sort context. -/
theorem typed_freshNormal (ho : L.sortAt o = some B) (hT : Typed genSignature L f) :
    Typed genSignature L (freshNormal o B f) := by
  intro k s' hs'
  rw [freshNormal_apply] at hs'
  obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.mp hs'
  obtain ⟨Γ, hΓ⟩ := hT k s hs
  refine ⟨Γ, fun j => ?_⟩
  show RayTyped genSignature L Γ (freshFillRay o B _ (s.2 j))
  rw [freshFillRay_eq_subst ho hΓ j]
  exact rayTyped_freshSubst (hΓ j)

/-- **`f°` has the relation of `f`** (generated; ledger G1.D4, given S0.*; DT report §1.10,
l. 327: "Then R_{f°} = R_f"): for a typed `f` at a location where the output `o` has the type `B`.
(⇐) A closed sorted substitution of a star of `f` is one of its normal form, and it does not see
the replaced variables, whose one value it already gives them. (⇒) A closed sorted substitution
`σ` of a normal form, composed with the fill's substitution, is a closed sorted substitution of
the star of `f`: a replaced variable goes to its type's value, and a kept one has the same type in
both stars (`instance_ctx`). -/
theorem arrowRel_freshNormal_iff (ho : L.sortAt o = some B) (hT : Typed genSignature L f)
    {x y : Term signature} :
    ArrowRel genSignature L i o (freshNormal o B f) x y ↔ ArrowRel genSignature L i o f x y := by
  constructor
  · rintro ⟨k, s', Γ', hs', hΓ', p, q, π', t', hp, hq, σ, hσ, rfl, rfl⟩
    rw [freshNormal_apply] at hs'
    obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.mp hs'
    obtain ⟨Γ, hΓ⟩ := hT k s hs
    obtain ⟨θ, hθ⟩ : ∃ θ, θ = freshSubst (fun x => decide (x ∈ keptVars o s)) Γ := ⟨_, rfl⟩
    have hray : ∀ j : Fin s.1, (freshNormalStar o B s).2 j = Term.subst θ (s.2 j) := fun j => by
      rw [hθ]
      exact freshFillRay_eq_subst ho hΓ j
    have hp' : Term.subst θ (s.2 p) = LocalisedStellar.siteRay true i π' := (hray p).symm.trans hp
    have hq' : Term.subst θ (s.2 q) = LocalisedStellar.siteRay false o t' :=
      (hray q).symm.trans hq
    rw [hθ] at hp' hq'
    obtain ⟨π₀, hπ₀, rfl⟩ := eq_siteRay_of_subst_freshSubst (hΓ p) hp'
    obtain ⟨t₀, ht₀, rfl⟩ := eq_siteRay_of_subst_freshSubst (hΓ q) hq'
    rw [← hθ]
    have hfix : ∀ y, y ∈ starVars s → Γ y = none → θ y = .var y := fun y _ hy => by
      rw [hθ]
      unfold freshSubst
      rw [hy]
    have hΓi : ∀ j, RayTyped genSignature L Γ' ((instanceStar s θ).2 j) := fun j => by
      have h := hΓ' j
      rwa [hray j] at h
    refine ⟨k, s, restrictCtx Γ s, hs, RayTyped.restrictCtx hΓ, p, q, π₀, t₀, hπ₀, ht₀,
      fun z => Term.subst σ (θ z), fun z τ hz => ?_, by rw [SourceDualDescent.subst_subst],
      by rw [SourceDualDescent.subst_subst]⟩
    obtain ⟨hzm, hzτ⟩ := restrictCtx_eq_some hz
    have hθz : θ z = if decide (z ∈ keptVars o s) || !unitLike τ then .var z else genValue τ := by
      rw [hθ]
      unfold freshSubst
      rw [hzτ]
    show IsValue genSignature τ (Term.subst σ (θ z))
    by_cases hc : (decide (z ∈ keptVars o s) || !unitLike τ) = true
    · rw [hθz, ite_eq_left hc]
      have hz' := (instance_ctx hΓ hfix hΓi hzm).1 τ hzτ
      rw [hθz, ite_eq_left hc] at hz'
      exact hσ z τ (InTWith.inv_var hz').1
    · rw [hθz, ite_eq_right hc, Term.subst_of_ground (ground_of_isValue (isValue_genValue τ))]
      exact isValue_genValue τ
  · rintro ⟨k, s, Γ, hs, hΓ, p, q, π, t, hp, hq, σ, hσ, rfl, rfl⟩
    have hray : ∀ j : Fin s.1, (freshNormalStar o B s).2 j =
        Term.subst (freshSubst (fun x => decide (x ∈ keptVars o s)) Γ) (s.2 j) :=
      fun j => freshFillRay_eq_subst ho hΓ j
    refine ⟨k, freshNormalStar o B s, Γ, by rw [freshNormal_apply, hs]; rfl, fun j => ?_, p, q,
      _, _, by rw [hray p, hp]; rfl, by rw [hray q, hq]; rfl, σ, hσ, subst_freshSubst hσ π,
      subst_freshSubst hσ t⟩
    rw [hray j]
    exact rayTyped_freshSubst (hΓ j)

end Relation

/-! ## An arrow-shaped, typed constellation with disjoint guards is R_c-shaped -/

section ArrowShaped

variable {S : SortSignature} {κ : Nat → Option (CaseSort S.Base)} {a b : Nat}
  {A B : CaseSort S.Base} {f : RawConstellation signature}

/-- **A site ray of a star fixes the signs and sites of its position** (support; ledger S0.H3c). -/
theorem siteRayAt_iff_of_eq {s : RawStar signature} {j : Fin s.1} {b' : Bool} {ℓ' : StableSite}
    {u' : Term signature} (h : s.2 j = LocalisedStellar.siteRay b' ℓ' u') {b : Bool}
    {ℓ : StableSite} : SiteRayAt s j b ℓ ↔ b = b' ∧ ℓ = ℓ' := by
  constructor
  · rintro ⟨u, hu⟩
    rw [h] at hu
    obtain ⟨rfl, rfl, -⟩ := LocalisedStellar.siteRay_inj hu
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨u', h⟩

/-- **Two stars of the single-leaf arrow shape have even profiles** (support; ledger S0.H3c; B10's
even split): each has one site ray at the input and one at the output, matched with each other. No
choice: the matching is decided by the input's position. -/
theorem ArrowShape.evenProfiles {i o : StableSite} (hf : ArrowShape i o f) {k k' : Nat}
    {s s' : RawStar signature} (hs : f k = some s) (hs' : f k' = some s') : EvenProfiles s s' := by
  have pos : ∀ {kk : Nat} {st : RawStar signature}, f kk = some st →
      (∃ (ji jo : Fin st.1) (π t : Term signature),
        st.2 ji = LocalisedStellar.siteRay true i π ∧
          st.2 jo = LocalisedStellar.siteRay false o t) ∧
      (∀ (j : Fin st.1) c ℓ u, st.2 j = LocalisedStellar.siteRay c ℓ u →
        (c = true ∧ ℓ = i) ∨ (c = false ∧ ℓ = o)) ∧
      (∀ (j j' : Fin st.1) c ℓ u u', st.2 j = LocalisedStellar.siteRay c ℓ u →
        st.2 j' = LocalisedStellar.siteRay c ℓ u' → j = j') := by
    intro kk st hst
    have hk : Occurs f kk := by
      unfold Occurs
      rw [hst]
      rfl
    obtain ⟨pi, π, hpi⟩ := hf.input kk hk
    obtain ⟨po, t, hpo⟩ := hf.output kk hk
    rw [rayRef_eq_rayAt hst] at hpi hpo
    obtain ⟨ji, hji, -⟩ := exists_of_starRayAt hpi
    obtain ⟨jo, hjo, -⟩ := exists_of_starRayAt hpo
    refine ⟨⟨ji, jo, π, t, hji, hjo⟩, fun j c ℓ u h => hf.sign (k := kk) (p := j.val) (u := u)
      (by rw [rayRef_eq_rayAt hst, starRayAt_val, h]), fun j j' c ℓ u u' h h' => ?_⟩
    exact Fin.ext (hf.uniq (k := kk) (u := u) (u' := u')
      (by rw [rayRef_eq_rayAt hst, starRayAt_val, h])
      (by rw [rayRef_eq_rayAt hst, starRayAt_val, h']))
  obtain ⟨⟨ji, jo, π, t, hji, hjo⟩, hsg, hun⟩ := pos hs
  obtain ⟨⟨ji', jo', π', t', hji', hjo'⟩, hsg', hun'⟩ := pos hs'
  have hio : jo ≠ ji := fun e => by
    rw [e, hji] at hjo
    exact absurd (LocalisedStellar.siteRay_inj hjo).1 (by decide)
  have hio' : jo' ≠ ji' := fun e => by
    rw [e, hji'] at hjo'
    exact absurd (LocalisedStellar.siteRay_inj hjo').1 (by decide)
  -- a site-ray position is the input's or the output's
  have two : ∀ {st : RawStar signature} {ji jo : Fin st.1} {π t : Term signature},
      st.2 ji = LocalisedStellar.siteRay true i π → st.2 jo = LocalisedStellar.siteRay false o t →
      (∀ (j : Fin st.1) c ℓ u, st.2 j = LocalisedStellar.siteRay c ℓ u →
        (c = true ∧ ℓ = i) ∨ (c = false ∧ ℓ = o)) →
      (∀ (j j' : Fin st.1) c ℓ u u', st.2 j = LocalisedStellar.siteRay c ℓ u →
        st.2 j' = LocalisedStellar.siteRay c ℓ u' → j = j') →
      ∀ q : {p : Fin st.1 // IsSiteRayPos st p}, q.1 ≠ ji → q.1 = jo := by
    intro st ji jo π t hji hjo hsg hun q hq
    obtain ⟨c, ℓ, u, hu⟩ := q.2
    rcases hsg _ c ℓ u hu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd (hun _ _ _ _ _ _ hu hji) hq
    · exact hun _ _ _ _ _ _ hu hjo
  let F : {p : Fin s.1 // IsSiteRayPos s p} → {p : Fin s'.1 // IsSiteRayPos s' p} := fun q =>
    if q.1 = ji then ⟨ji', true, i, π', hji'⟩ else ⟨jo', false, o, t', hjo'⟩
  let G : {p : Fin s'.1 // IsSiteRayPos s' p} → {p : Fin s.1 // IsSiteRayPos s p} := fun q =>
    if q.1 = ji' then ⟨ji, true, i, π, hji⟩ else ⟨jo, false, o, t, hjo⟩
  refine ⟨⟨F, G, fun q => ?_, fun q => ?_⟩, fun q c ℓ => ?_⟩
  · by_cases hq : q.1 = ji
    · show G (if q.1 = ji then _ else _) = q
      rw [ite_eq_left hq]
      show (if ji' = ji' then _ else _) = q
      rw [ite_eq_left rfl]
      exact Subtype.ext hq.symm
    · show G (if q.1 = ji then _ else _) = q
      rw [ite_eq_right hq]
      show (if jo' = ji' then _ else _) = q
      rw [ite_eq_right hio']
      exact Subtype.ext (two hji hjo hsg hun q hq).symm
  · by_cases hq : q.1 = ji'
    · show F (if q.1 = ji' then _ else _) = q
      rw [ite_eq_left hq]
      show (if ji = ji then _ else _) = q
      rw [ite_eq_left rfl]
      exact Subtype.ext hq.symm
    · show F (if q.1 = ji' then _ else _) = q
      rw [ite_eq_right hq]
      show (if jo = ji then _ else _) = q
      rw [ite_eq_right hio]
      exact Subtype.ext (two hji' hjo' hsg' hun' q hq).symm
  · show SiteRayAt s q.1 c ℓ ↔ SiteRayAt s' (F q).1 c ℓ
    simp only [F]
    split
    · rename_i hq
      rw [hq, siteRayAt_iff_of_eq hji]
      exact (siteRayAt_iff_of_eq hji').symm
    · rename_i hq
      rw [two hji hjo hsg hun q hq, siteRayAt_iff_of_eq hjo]
      exact (siteRayAt_iff_of_eq hjo').symm

/-- **A constellation with finite support has a second star or only one** (support; ledger
S0.sequent), decided by a search below its bound, with no choice. -/
theorem exists_ne_occurs_or_eq {N : Nat} (hN : f.SupportBelow N) (k : Nat) :
    (∃ k', k' ≠ k ∧ Occurs f k') ∨ ∀ k', Occurs f k' → k' = k := by
  cases h : (List.range N).any (fun k' => k' != k && (f k').isSome) with
  | true =>
      obtain ⟨k', -, hk'⟩ := List.any_eq_true.mp h
      obtain ⟨hne, hsome⟩ := Bool.and_eq_true_iff.mp hk'
      exact .inl ⟨k', bne_iff_ne.mp hne, hsome⟩
  | false =>
      refine .inr fun k' hk' => Decidable.byContradiction fun hne => ?_
      have hany : (List.range N).any (fun k' => k' != k && (f k').isSome) = true :=
        List.any_eq_true.mpr ⟨k', List.mem_range.mpr (hN k' hk'),
          Bool.and_eq_true_iff.mpr ⟨bne_iff_ne.mpr hne, hk'⟩⟩
      rw [h] at hany
      cases hany

/-- **An arrow-shaped, typed constellation with a star and disjoint guards is R_c-shaped** (support;
ledger S0.sequent; B19, the converse of IC6's `arrowShape_of_rcShaped`): its splits are at the
input, with one guard per alternative, disjoint guards and even profiles
(`ArrowShape.evenProfiles`); each star holds the one input ray; and a branch keeps at most one star,
two stars of it being alternatives of the input's split, and at least one, so it is
admissible-shaped. No choice: the branch's star is found by a search below the support's bound
(`exists_ne_occurs_or_eq`). -/
theorem rcShaped_of_arrowShape (ha : κ a = some A) (hb : κ b = some B)
    (hf : ArrowShape (rootSite 0) (rootSite 1) f) (hT : Typed S (arrowLocation κ a b) f)
    (hsupp : ∃ N, f.SupportBelow N) (hne : ∃ k, Occurs f k)
    (hdisj : ∀ {k k' p p' : Nat} {π π' : Term signature}, k ≠ k' →
      f.rayRef k p = some (LocalisedStellar.siteRay true (rootSite 0) π) →
      f.rayRef k' p' = some (LocalisedStellar.siteRay true (rootSite 0) π') →
      ¬ LocalisedStellar.Unifiable π π') :
    RcShaped κ (arrowPlacement a b) f := by
  have hplus : ∀ {k : Nat} {d : StableSite}, HoldsPlusAt f k d → d = rootSite 0 := by
    rintro k d ⟨p, t, hp⟩
    rcases hf.sign hp with ⟨-, rfl⟩ | ⟨h, -⟩
    · rfl
    · cases h
  have hcti := (arrowLocation_isCaseTyped ha hb).1
  have halt : ∀ {k k' : Nat}, Occurs f k → Occurs f k' → k' ≠ k →
      IsAlternative (arrowLocation κ a b) f k (rootSite 0) := fun {k k'} hk hk' hne => by
    obtain ⟨p, π, hp⟩ := hf.input k hk
    obtain ⟨p', π', hp'⟩ := hf.input k' hk'
    exact ⟨hcti, ⟨p, π, hp⟩, k', hne, ⟨p', π', hp'⟩⟩
  refine ⟨hsupp, hT, ⟨fun k d _ p p' g g' hg hg' => hf.uniq hg hg', ?_, fun k d d' hd hd' =>
    (hplus hd.2.1).trans (hplus hd'.2.1).symm, fun k k' d s s' _ _ hs hs' =>
    hf.evenProfiles hs hs'⟩, fun k s hs => ?_, fun k d hd => inputSite_arrow_iff.mpr
    (hplus hd.2.1), fun Bc hB => ?_⟩
  · intro k k' d hk hk' hne p p' g g' hg hg'
    obtain rfl := hplus hk.2.1
    exact hdisj hne hg hg'
  · have hk : Occurs f k := by
      unfold Occurs
      rw [hs]
      rfl
    obtain ⟨p, π, hp⟩ := hf.input k hk
    rw [rayRef_eq_rayAt hs] at hp
    obtain ⟨j, hj, -⟩ := exists_of_starRayAt hp
    refine ⟨j, ⟨rootSite 0, π, inputSite_arrow_iff.mpr rfl, hj⟩, fun q ⟨ℓ, t, hℓ, hq⟩ => ?_⟩
    obtain rfl := inputSite_arrow_iff.mp hℓ
    exact Fin.ext (hf.uniq (by rw [rayRef_eq_rayAt hs, starRayAt_val, hq])
      (by rw [rayRef_eq_rayAt hs, starRayAt_val, hj]))
  · obtain ⟨hsub, hkeep, hone, hat⟩ := hB
    -- the branch's stars are stars of `f`, and its rays rays of `f`
    have hBf : ∀ {k : Nat}, (Bc k).isSome → Bc k = f k := fun {k} hk =>
      (hsub k).resolve_right fun e => by rw [e] at hk; cases hk
    have hray : ∀ {k p : Nat} {x : Term signature}, Bc.rayRef k p = some x →
        f.rayRef k p = some x := fun {k p x} h => by
      rw [← rayRef_congr (hBf (RawConstellation.isSome_of_rayRef h)) p]
      exact h
    have hrayB : ∀ {k : Nat} (p : Nat), (Bc k).isSome → Bc.rayRef k p = f.rayRef k p :=
      fun p hk => rayRef_congr (hBf hk) p
    obtain ⟨N, hN⟩ := hsupp
    -- a star of the branch
    obtain ⟨k₀, hk₀⟩ : ∃ k₀, (Bc k₀).isSome := by
      obtain ⟨k, hk⟩ := hne
      rcases exists_ne_occurs_or_eq hN k with ⟨k', hne', hk'⟩ | huniq
      · obtain ⟨k₀, hk₀, he⟩ := hone k (rootSite 0) (halt hk hk' hne')
        refine ⟨k₀, ?_⟩
        rw [he]
        obtain ⟨-, ⟨p, t, hp⟩, -⟩ := hk₀
        exact RawConstellation.isSome_of_rayRef hp
      · refine ⟨k, ?_⟩
        rw [hkeep k fun ⟨d, hd⟩ => by
          obtain ⟨-, -, k', hk'ne, p, t, hp⟩ := hd
          exact hk'ne (huniq k' (RawConstellation.isSome_of_rayRef hp))]
        exact hk
    refine ⟨⟨N, fun k hk => hN k (by rw [← hBf hk]; exact hk)⟩, fun k p x hx => ?_,
      fun {k p c ℓ t} h => ?_, ⟨fun {ℓ k p k' p' t t'} h h' => ?_⟩, fun ℓ hℓ => ?_,
      fun k hk => ?_⟩
    · -- located
      obtain ⟨Γ, hΓ⟩ := hT.rayTyped (hray hx)
      rcases hΓ with ⟨c, ℓ, t, rfl, hℓ, ⟨τ, -, ht⟩ | ⟨-, ht⟩⟩ | hpad
      · exact .inl ⟨c, ℓ, t, placedSites_arrow.mpr (arrowLocation_sites.mp hℓ), ht.plainTerm, rfl⟩
      · exact .inl ⟨c, ℓ, t, placedSites_arrow.mpr (arrowLocation_sites.mp hℓ), ht.1, rfl⟩
      · exact .inr hpad.1
    · -- sign
      rcases hf.sign (hray h) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact placedSign_arrow_input.symm
      · exact placedSign_arrow_output.symm
    · -- at most one ray at each site
      by_cases hkk : k = k'
      · subst hkk
        rw [hf.uniq (hray h) (hray h')]
      · have hk : Occurs f k := RawConstellation.isSome_of_rayRef (hray h)
        have hk' : Occurs f k' := RawConstellation.isSome_of_rayRef (hray h')
        exact absurd (hat k k' (rootSite 0) (halt hk hk' (Ne.symm hkk)) (halt hk' hk hkk)
          (hBf (RawConstellation.isSome_of_rayRef h)) (hBf (RawConstellation.isSome_of_rayRef h')))
          hkk
    · -- every leaf is covered, by the branch's star
      have hk₀f : Occurs f k₀ := by
        unfold Occurs
        rw [← hBf hk₀]
        exact hk₀
      rcases placedSites_arrow.mp hℓ with rfl | rfl
      · obtain ⟨p, π, hp⟩ := hf.input k₀ hk₀f
        exact ⟨k₀, p, π, by rw [hrayB p hk₀, placedSign_arrow_input]; exact hp⟩
      · obtain ⟨p, t, hp⟩ := hf.output k₀ hk₀f
        exact ⟨k₀, p, t, by rw [hrayB p hk₀, placedSign_arrow_output]; exact hp⟩
    · -- every star holds a site ray
      have hkf : Occurs f k := by
        unfold Occurs
        rw [← hBf hk]
        exact hk
      obtain ⟨p, π, hp⟩ := hf.input k hkf
      exact ⟨rootSite 0, p, π, by rw [hrayB p hk, placedSign_arrow_input]; exact hp⟩

end ArrowShaped

/-! ## `f°` is R_c-shaped, `≃_c` to `f`, and admissible under the criterion -/

section Arrows

variable {κ : Nat → Option (CaseSort genSignature.Base)} {a b : Nat}
  {A B : CaseSort genSignature.Base} {f : RawConstellation signature}

/-- **`f°` has the arrow shape of `f`** (support; ledger S0.sequent): its site rays are `f`'s, of
the same signs and sites. -/
theorem arrowShape_freshNormal {L : Location genSignature} {i o : StableSite}
    (hT : Typed genSignature L f) (hf : ArrowShape i o f) :
    ArrowShape i o (freshNormal o B f) where
  sign h := by
    obtain ⟨_, h₀⟩ := exists_rayRef_of_freshNormal hT h
    exact hf.sign h₀
  input k hk := by
    obtain ⟨p, π, hp⟩ := hf.input k (occurs_freshNormal.mp hk)
    exact ⟨p, π, (rayRef_freshNormal_plus_iff hT).mpr hp⟩
  output k hk := by
    obtain ⟨p, t, hp⟩ := hf.output k (occurs_freshNormal.mp hk)
    obtain ⟨t', ht'⟩ := rayRef_freshNormal_minus (B := B) hp
    exact ⟨p, t', ht'⟩
  uniq h h' := by
    obtain ⟨_, h₀⟩ := exists_rayRef_of_freshNormal hT h
    obtain ⟨_, h₀'⟩ := exists_rayRef_of_freshNormal hT h'
    exact hf.uniq h₀ h₀'

/-- **`f°` is R_c-shaped** (generated; ledger G1.D4, given S0.*; DT report §1.10, l. 324; the review
of #490: "prove retained shape"): typed (`typed_freshNormal`), of the arrow shape
(`arrowShape_freshNormal`), with `f`'s guards, so `rcShaped_of_arrowShape` applies. -/
theorem rcShaped_freshNormal (ha : κ a = some A) (hb : κ b = some B)
    (hf : RcShaped κ (arrowPlacement a b) f) (hne : ∃ k, (f k).isSome) :
    RcShaped κ (arrowPlacement a b) (freshNormal (rootSite 1) B f) := by
  have hT : Typed genSignature (arrowLocation κ a b) f := hf.typed
  refine rcShaped_of_arrowShape ha hb (arrowShape_freshNormal hT (arrowShape_of_rcShaped ha hb hf))
    (typed_freshNormal (arrowLocation_sortAt_output.trans hb) hT) ?_ ?_ ?_
  · obtain ⟨N, hN⟩ := hf.support
    exact ⟨N, fun k hk => hN k (occurs_freshNormal.mp hk)⟩
  · obtain ⟨k, hk⟩ := hne
    exact ⟨k, occurs_freshNormal.mpr hk⟩
  · intro k k' p p' π π' hkk h h'
    rw [rayRef_freshNormal_plus_iff hT] at h h'
    have hk := RawConstellation.isSome_of_rayRef h
    have hk' := RawConstellation.isSome_of_rayRef h'
    exact hf.splits.disjoint k k' (rootSite 0)
      ((isAlternative_arrow_iff ha hb hf).mpr ⟨rfl, hk, k', Ne.symm hkk, hk'⟩)
      ((isAlternative_arrow_iff ha hb hf).mpr ⟨rfl, hk', k, hkk, hk⟩) hkk p p' π π' h h'

/-- **`f ≃_c f°`** (generated; ledger G1.D4, given S0.*; DT report §1.10, l. 327: "Then
R_{f°} = R_f, so f ≃_c f° by D1-b"): `f°` is R_c-shaped with the relation of `f`
(`rcShaped_freshNormal`, `arrowRel_freshNormal_iff`), and `≃_c` is equality of relations
(`equivC_iff_arrowRel`). -/
theorem equivC_freshNormal (ha : κ a = some A) (hb : κ b = some B)
    (hf : RcShaped κ (arrowPlacement a b) f) (hne : ∃ k, (f k).isSome) :
    EquivC (arrowLocation κ a b) f (freshNormal (rootSite 1) B f) := by
  have hne' : ∃ k, (freshNormal (rootSite 1) B f k).isSome := by
    obtain ⟨k, hk⟩ := hne
    exact ⟨k, occurs_freshNormal.mpr hk⟩
  exact (equivC_iff_arrowRel SortOracle.gen ha hb hf (rcShaped_freshNormal ha hb hf hne) hne
    hne').mpr fun x y =>
      (arrowRel_freshNormal_iff (arrowLocation_sortAt_output.trans hb) hf.typed).symm

/-- **Under the criterion `f°` is determinate** (generated; ledger G1.D4, given S0.*; DT report
§1.10, l. 324; TFa record 7230024791-corrected §2, "a non-determinate member is ≃_c to an
admissible arrow iff each of its fresh output variables has a one-value sort"): a variable of a
star of `f°` is one of the star of `f` that the fill kept. If it is not in the input payload, it is
in the output payload, so fresh, of a one-value type by the criterion, so unit-like; and the fill
keeps no such variable, since the star's other rays, its input and its pads, do not hold it. -/
theorem determinate_freshNormal (ha : κ a = some A) (hb : κ b = some B)
    (hf : RcShaped κ (arrowPlacement a b) f)
    (hfresh : FreshOutputsOneValue genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) f) :
    Determinate (arrowLocation κ a b) (arrowPlacement a b) (freshNormal (rootSite 1) B f) := by
  have hshape := arrowShape_of_rcShaped ha hb hf
  have hT : Typed genSignature (arrowLocation κ a b) f := hf.typed
  have ho : (arrowLocation κ a b).sortAt (rootSite 1) = some B :=
    arrowLocation_sortAt_output.trans hb
  intro k s' hs' Γ' hΓ' x τ j hxτ hx
  rw [freshNormal_apply] at hs'
  obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.mp hs'
  obtain ⟨Γ, hΓ⟩ := hT k s hs
  have hk : Occurs f k := by
    unfold Occurs
    rw [hs]
    rfl
  -- the star's rays, by their positions
  have hsg : ∀ (p : Fin s.1) c ℓ u, s.2 p = LocalisedStellar.siteRay c ℓ u →
      (c = true ∧ ℓ = rootSite 0) ∨ (c = false ∧ ℓ = rootSite 1) := fun p c ℓ u h =>
    hshape.sign (k := k) (p := p.val) (u := u) (by rw [rayRef_eq_rayAt hs, starRayAt_val, h])
  have hun : ∀ (p p' : Fin s.1) c ℓ u u', s.2 p = LocalisedStellar.siteRay c ℓ u →
      s.2 p' = LocalisedStellar.siteRay c ℓ u' → p = p' := fun p p' c ℓ u u' h h' =>
    Fin.ext (hshape.uniq (k := k) (u := u) (u' := u')
      (by rw [rayRef_eq_rayAt hs, starRayAt_val, h])
      (by rw [rayRef_eq_rayAt hs, starRayAt_val, h']))
  obtain ⟨pi, π, hpi⟩ := hshape.input k hk
  rw [rayRef_eq_rayAt hs] at hpi
  obtain ⟨ji, hji, -⟩ := exists_of_starRayAt hpi
  have hnoR00 : ∀ ℓ, (arrowLocation κ a b).sites ℓ → (arrowLocation κ a b).sortAt ℓ ≠ none := by
    intro ℓ hℓ
    rcases arrowLocation_sites.mp hℓ with rfl | rfl
    · rw [arrowLocation_sortAt_input, ha]
      exact Option.some_ne_none _
    · rw [ho]
      exact Option.some_ne_none _
  -- the variable is a variable of the star that the fill kept
  have hray := freshFillRay_eq_subst ho hΓ j
  change (freshFillRay (rootSite 1) B _ (s.2 j)).HasVar x at hx
  rw [hray] at hx
  obtain ⟨y, hy, hθy⟩ := exists_hasVar_of_hasVar_subst hx
  have hfix : freshSubst (fun z => decide (z ∈ keptVars (rootSite 1) s)) Γ y = .var y := by
    unfold freshSubst at hθy ⊢
    cases hΓy : Γ y with
    | none => rfl
    | some τ₀ =>
        rw [hΓy] at hθy
        change (if decide (y ∈ keptVars (rootSite 1) s) || !unitLike τ₀ then Term.var y
          else genValue τ₀).HasVar x at hθy
        change (if decide (y ∈ keptVars (rootSite 1) s) || !unitLike τ₀ then Term.var y
          else genValue τ₀) = .var y
        split at hθy
        · rename_i hc
          rw [ite_eq_left hc]
        · exact absurd hθy (Term.ground_iff_forall_not_hasVar.mp
            (ground_of_isValue (isValue_genValue τ₀)) x)
  rw [hfix] at hθy
  obtain rfl : y = x := hθy
  by_cases hxπ : y ∈ π.varList
  · refine ⟨ji, rootSite 0, π, inputSite_arrow_iff.mpr rfl, ?_, Term.hasVar_of_mem_varList hxπ⟩
    change freshFillRay (rootSite 1) B _ (s.2 ji) = _
    rw [hji, freshFillRay_plus]
  · exfalso
    -- the variable is in no ray of the star that the fill keeps
    have hnotkept : y ∉ keptVars (rootSite 1) s := by
      intro hm
      obtain ⟨p, hpm, hpy⟩ := mem_keptVars.mp hm
      rcases hΓ p with ⟨c, ℓ, t, he, hℓ, hsort⟩ | hpad
      · rcases hsg p c ℓ t he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · obtain rfl := hun p ji true (rootSite 0) t π he hji
          rw [he] at hji
          rw [he, (LocalisedStellar.siteRay_inj hji).2.2] at hpy
          obtain ⟨_, hpy⟩ := hpy
          exact hxπ (Term.mem_varList hpy)
        · rw [he] at hpm
          exact absurd (isMinusRayAt_siteRay.mpr ⟨rfl, rfl⟩) (by rw [hpm]; decide)
      · exact absurd (hpad.2.1 y hpy) (by
          rcases hΓ j with ⟨c, ℓ, t, he, hℓ, ⟨τ₁, hτ₁, ht⟩ | ⟨hτ₁, -⟩⟩ | hpadj
          · rw [he] at hy
            obtain ⟨_, hy⟩ := hy
            obtain ⟨τ₂, hτ₂, -⟩ := InTWith.exists_of_hasVar ht hy
            rw [hτ₂]
            exact Option.some_ne_none _
          · exact absurd hτ₁ (hnoR00 ℓ hℓ)
          · -- `y` is in a pad of `s` and of `f°`'s star, which `Γ'` types with no sort for it
            have hpad' := hΓ' j
            change RayTyped genSignature _ Γ' (freshFillRay (rootSite 1) B _ (s.2 j)) at hpad'
            rw [freshFillRay_of_not_isMinusRayAt (isMinusRayAt_of_plain hpadj.1)] at hpad'
            rcases hpad' with ⟨c, ℓ, t, he, -⟩ | hpad''
            · exact absurd (he ▸ hpadj.1) LocalisedStellar.siteRay_not_plain
            · exact fun _ => Option.some_ne_none τ ((hpad''.2.1 y hy).symm.trans hxτ).symm)
    -- so the ray holding it is the output, and the variable is fresh
    rcases hΓ j with ⟨c, ℓ, t, he, hℓ, ⟨τ₁, hτ₁, ht⟩ | ⟨hτ₁, -⟩⟩ | hpad
    · rw [he] at hy
      obtain ⟨_, hy⟩ := hy
      rcases hsg j c ℓ t he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · obtain rfl := hun j ji true (rootSite 0) t π he hji
        rw [he] at hji
        rw [(LocalisedStellar.siteRay_inj hji).2.2] at hy
        exact hxπ (Term.mem_varList hy)
      · obtain ⟨τ₀, hτ₀, -⟩ := InTWith.exists_of_hasVar ht hy
        have hone := hfresh k s hs Γ hΓ ji π j t hji he y τ₀ hy
          (fun h => hxπ (Term.mem_varList h)) hτ₀
        have hu : unitLike τ₀ = true := (oneValueSort_iff_unitLike τ₀).mp hone
        unfold freshSubst at hfix
        rw [hτ₀] at hfix
        change (if decide (y ∈ keptVars (rootSite 1) s) || !unitLike τ₀ then Term.var y
          else genValue τ₀) = .var y at hfix
        have hc : (decide (y ∈ keptVars (rootSite 1) s) || !unitLike τ₀) = false := by
          rw [decide_eq_false hnotkept, hu]
          rfl
        rw [hc, ite_eq_right Bool.false_ne_true] at hfix
        have hg := ground_of_isValue (isValue_genValue τ₀)
        rw [hfix] at hg
        exact hg
    · exact hnoR00 ℓ hℓ hτ₁
    · have hpad' := hΓ' j
      change RayTyped genSignature _ Γ' (freshFillRay (rootSite 1) B _ (s.2 j)) at hpad'
      rw [freshFillRay_of_not_isMinusRayAt (isMinusRayAt_of_plain hpad.1)] at hpad'
      rcases hpad' with ⟨c, ℓ, t, he, -⟩ | hpad''
      · exact absurd (he ▸ hpad.1) LocalisedStellar.siteRay_not_plain
      · exact Option.some_ne_none τ ((hpad''.2.1 y hy).symm.trans hxτ).symm

/-- **Under the criterion `f°` is R_c-admissible** (generated; ledger G1.D4, given S0.*; DT report
§1.10, l. 324, "The admissible partner"): R_c-shaped (`rcShaped_freshNormal`) and determinate
(`determinate_freshNormal`). -/
theorem rcAdmissible_freshNormal (ha : κ a = some A) (hb : κ b = some B)
    (hf : RcShaped κ (arrowPlacement a b) f) (hne : ∃ k, (f k).isSome)
    (hfresh : FreshOutputsOneValue genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) f) :
    RcAdmissible κ (arrowPlacement a b) (freshNormal (rootSite 1) B f) :=
  { rcShaped_freshNormal ha hb hf hne with determinate := determinate_freshNormal ha hb hf hfresh }

end Arrows

end TranscendentalSyntax.MLL.CaseTyped
