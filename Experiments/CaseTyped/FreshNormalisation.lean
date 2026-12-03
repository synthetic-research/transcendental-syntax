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
variables with their unique value (prove retained shape and relation)". After the reviews of #509
(issuecomment-7342955052, item 6 (i)) and #518 (item 5 (ii): "lift FreshNormalisation and relevant
criterion arms next using explicit singleton-sort filler/classifier, not enumeration") it is proved
over any sort signature, and the statements at the generated types are instances.

**What it proves.**
- *Over any sort signature `S`*, with a sort oracle `O`, a singleton-sort classifier
  `u : CaseSort S.Base → Bool` and a filler `d : CaseSort S.Base → Term signature`, the general
  forms (`…At` for the definitions, `…_at` for the statements), each with the hypotheses it uses:
  `hd`, the filler is a value of each sort; `hu`, the classifier is sound (a sort it accepts has at
  most one value); `hc`, it is complete (it accepts every one-value sort). No value is enumerated,
  and no sort is asked to be finite.
  - *The classifier* (`unitLikeAt`, `oneValueSort_iff_unitLikeAt`): the structural one, `1` and the
    products of singleton sorts, no sum, and a base sort as a classifier of the base sorts says. It
    is exact when that base classifier is and every sort has a value.
  - *The normalisation* (`freshNormalAt O u d o B f`; star by star `freshNormalStarAt`, ray by ray
    `freshFillRayAt`, payload by payload `freshFillAt`, with its substitution `freshSubstAt`), and
    its instance lemmas (`freshFill_eq_subst_at`, `freshFillRay_eq_subst_at`,
    `freshNormalStar_eq_instanceStar_at`), which ask nothing of `u` and `d`.
  - In the order the review of #509 sets ("Show guard preservation, no fresh output variables,
    typing and relation preservation before obtaining equivalence"): *the guards are kept*
    (`rayRef_freshNormal_plus_iff_at`); *`f°` is typed* (`typed_freshNormal_at`, with `hd`); *the
    relation is kept* (`arrowRel_freshNormal_iff_at`, with `hd` and `hu`); *the shape is kept*
    (`rcShaped_freshNormal_at`); *under the criterion `f°` has no fresh output variable*, it is
    determinate (`determinate_freshNormal_at`, with `hd` and `hc`), so R_c-admissible
    (`rcAdmissible_freshNormal_at`); and then *`f ≃_c f°`* (`equivC_freshNormal_at`, with `hd` and
    `hu`, by D1-b through the oracle).
- *The one-value generated types* (`unitLike`, `oneValueSort_iff_unitLike`,
  `eq_genValue_of_unitLike`; DT report l. 288, "Under this grammar, the one-value sorts are exactly
  the products of 1"; VDT report l. 195): a generated type has at most one closed value iff it is a
  product of `1`s, and then `genValue` is that value. `unitLike` is the structural classifier at
  the generated types (`unitLike_eq_unitLikeAt`).
- *The normalisation at the generated types* (`freshNormal o B f`; star by star `freshNormalStar`,
  ray by ray `freshFillRay`, payload by payload `freshFill`): in each star, the payload of the `−`
  ray at the output `o` is filled along the output type `B`: a variable that occurs in none of the
  star's other rays (`keptVars`: its input payload's and its pads'), at a position of a unit-like
  type, becomes that type's value. The fill reads each variable's type off its position, so `f°` is
  a function of `f`, the output site and the output type: no sort context is chosen. For a typed
  star the fill is the substitution `freshSubst` that any sort context typing it gives
  (`freshFill_eq_subst`, `freshFillRay_eq_subst`, `freshNormalStar_eq_instanceStar`): `f°`'s stars
  are instances of `f`'s. These definitions are unchanged, and each is the general one at the
  generated types, with `SortOracle.gen`, `unitLike` and `genValue` (`freshFill_eq_freshFillAt`,
  `freshSubst_eq_freshSubstAt`, `freshFillRay_eq_freshFillRayAt`,
  `freshNormalStar_eq_freshNormalStarAt`, `freshNormal_eq_freshNormalAt`).
- *The relation is kept* (`arrowRel_freshNormal_iff`; DT report l. 327, "R_{f°} = R_f"), for a typed
  `f` at a location where the output has the type `B`: a closed sorted substitution does not see the
  replaced variables, whose one value it already gives them (`subst_freshSubst`), and one of `f°`'s
  star, composed with the fill's substitution, is one of `f`'s (F2's `instance_ctx`).
- *The shape is kept* (`rcShaped_freshNormal`): through `rcShaped_of_arrowShape`, the converse of
  IC6's `arrowShape_of_rcShaped` at the arrows' placement: an arrow-shaped, typed constellation with
  finite support, a star and pairwise non-unifiable guards is R_c-shaped (its stars have even
  profiles, `ArrowShape.evenProfiles`; a branch keeps exactly one star). `f°` is typed
  (`typed_freshNormal`), has `f`'s arrow shape (`arrowShape_freshNormal`) and `f`'s guards
  (`rayRef_freshNormal_plus_iff`). The converse and its lemmas (`siteRayAt_iff_of_eq`,
  `ArrowShape.evenProfiles`, `exists_ne_occurs_or_eq`) were proved here first; they moved to
  `CaseTyped.ArrowPlacement`, beside `ArrowShape`, names and statements kept, when D1-c's
  realisation (`CaseTyped.Realisation`) became their next consumer, as the review of #492 asks.
- *`f ≃_c f°`* (`equivC_freshNormal`), by D1-b (`equivC_iff_arrowRel`).
- *Under the criterion `f°` is determinate* (`determinate_freshNormal`), so R_c-admissible
  (`rcAdmissible_freshNormal`): a variable of a star of `f°` is one of `f`'s star that the fill
  kept; if it were not in the input payload it would be fresh, of a one-value type by the
  criterion (`FreshOutputsOneValue`), so unit-like, and in no other ray: the fill would have
  replaced it.

Every statement at the generated types keeps its name and its type, and is proved as the instance
of its general form at `SortOracle.gen`, `unitLike` and `genValue` (`isValue_genValue`,
`oneValueSort_iff_unitLike`).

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
- For the general forms: IK report §1.3, ll. 216–229 ("DT's D4 equivalences hold up to ≃_c … the
  one-value sorts are still the products of 1"); the review of #509 (issuecomment-7342955052), item
  6 (i): "Generalize freshNormal via an explicit constructive singleton-sort classifier and filler
  (one and products of singleton sorts; Nat itself is not singleton). Show guard preservation, no
  fresh output variables, typing and relation preservation before obtaining equivalence; do not use
  finite value enumeration on N"; and the review of #518, item 5 (ii).

**What is not claimed.**
- DT's uniqueness of `f°` beyond D1-b: any two R_c-shaped constellations with `f`'s relation are
  `≃_c` (`equivC_iff_arrowRel`); this module constructs one.
- A classifier of every sort signature: the general forms take the classifier and the filler as
  data. `unitLikeAt` is the structural one, exact when its base classifier is; a base sort with one
  value, as B4's `U`, is accepted when the base classifier says so, which is supplied.
- Signatures with an empty sort: the general forms ask a value of every sort (`hd`), as #518's do.
- Anything on the nose (`~ps`): `f°` differs from `f` literally when a fresh output variable has a
  one-value type, DT's one-value precision. D-5, the literal laws, and the empty candidate, which
  the hypotheses `∃ k, (f k).isSome` exclude.

**Choices made here.**
- *The kept variables are those of the star's other rays*, its input payload's and its pads'
  (`keptVars`). A pad holds no sorted variable, so at the arrows' location the replaced variables
  are exactly DT's one-value fresh ones; guard variables of a one-value type stay variables.
- *The fill reads types off positions*, along the shapes of F1's projection
  (`SortOracle.childShape`), rather than from a chosen sort context: no context is chosen, and every
  context typing a star gives the same instance (`freshFillRay_eq_subst_at`). So the general forms
  take a sort oracle, not only values: below a base constructor the argument sorts are read through
  the oracle's decoder.
- *The classifier and the filler are parameters*, two functions `u` and `d`, each general statement
  with the hypotheses it uses (`hd`, `hu`, `hc`). The filler is the value function `d`, `hd`, of
  #518's general forms: at a sort that a sound classifier accepts it is the sort's only value.
- *The base definitions are unchanged.* `unitLike`, `freshFill`, `freshSubst`, `freshFillRay`,
  `freshNormalStar` and `freshNormal` keep their definitions; each is shown equal to the general
  one at the generated types, and the statements about them are proved through that equality.
- *`rcShaped_of_arrowShape` takes the guards' disjointness as a hypothesis*, at the arrows'
  placement: the arrow shape and typing fix everything else of R_c-shapedness. (It is in
  `CaseTyped.ArrowPlacement` now.)

**Choice.** `equivC_freshNormal_at` and `equivC_freshNormal` use `Classical.choice`, through D1-b's
`equivC_iff_arrowRel`. Every other declaration here uses none: the classifiers, the fills and their
lemmas, the normalisation of rays, stars and constellations, `arrowRel_freshNormal_iff_at`,
`rcShaped_freshNormal_at`, `determinate_freshNormal_at` and `rcAdmissible_freshNormal_at`, and
their instances at the generated types.

**Ledger** (plan §4). Scope: base. Generated here: `arrowRel_freshNormal_iff`,
`rcShaped_freshNormal`, `equivC_freshNormal`, `determinate_freshNormal` and
`rcAdmissible_freshNormal`, with their general forms `…_at` (G1.D4, given S0.*). Support: the
one-value types and the structural classifier (S0.sorts, S0.pres), the fill and its substitution
(S0.sorts, S0.pres), the normalisation of rays, stars and constellations (S0.sequent) and its typing
(S0.universe), each with its general form, and the equalities of the base definitions with the
general ones at the generated types. `rcShaped_of_arrowShape` with its lemmas (S0.sequent, S0.H3c),
proved here first, moved to `CaseTyped.ArrowPlacement` with their rows. Supplied here: nothing.

**Imports.** `CaseTyped.FreshVariables`, for the criterion (`OneValueSort`, `FreshOutputsOneValue`);
through it `CaseTyped.CopyLaw`, `CaseTyped.ArrowPlacement` (`ArrowShape`, `arrowShape_of_rcShaped`,
`isAlternative_arrow_iff`, `arrowLocation_isCaseTyped`, and the converse `rcShaped_of_arrowShape`),
D-2's `CaseTyped.ArrowRelations` (`equivC_iff_arrowRel`, `restrictCtx_eq_some`), F2's
`CaseTyped.RelationalInvariance` (`instanceStar`, `instance_ctx`, `subst_eq_of_fix`,
`exists_hasVar_of_hasVar_subst`, `starRayAt_mapRays`), `CaseTyped.ChainExecutions`
(`RayTyped.subst`), `CaseTyped.CoPoints` (`genValue`, `isValue_genValue`) and F1's
`CaseTyped.Grounding` (`SortOracle`, `SortOracle.childShape`, `SortOracle.decode_ctor`,
`SortOracle.gen`, `SortShape.ofArgs`, `subst_unitTerm`, `subst_pairTerm`, `subst_baseTerm`,
`ground_branchTerm`). `CaseTyped.PointBiorthogonals`, for `pairTerm_inj` and
`eq_unitTerm_of_isValue_one`. No naturals module is imported: N's classifier and its normalisation
are instances, in `CaseTyped.Naturals.Normalisation`.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

/-! ## The one-value sorts, classified

Over any sort signature: the structural classifier `unitLikeAt`, `1` and the products of singleton
sorts, a base sort as a classifier of the base sorts says. The generated types' `unitLike` follows,
unchanged, as its instance. -/

section OneValueAt

variable {S : SortSignature}

variable (S) in
/-- **The structural singleton-sort classifier over a sort signature** (support; ledger S0.sorts;
DT report l. 288: "Under this grammar, the one-value sorts are exactly the products of 1"; the
review of #509, issuecomment-7342955052, item 6 (i): "an explicit constructive singleton-sort
classifier and filler (one and products of singleton sorts; Nat itself is not singleton)"): `1` is a
singleton sort, a product is one when both factors are, a sum is none, and a base sort is one when
the classifier `ub` of the base sorts says so. No value is enumerated. `unitLike` is this classifier
at the generated types (`unitLike_eq_unitLikeAt`), which have no base sort; at N the base sort is
not a singleton (`CaseTyped.Naturals.Normalisation`). -/
def unitLikeAt (ub : S.Base → Bool) : CaseSort S.Base → Bool
  | .one => true
  | .sum _ _ => false
  | .prod a b => unitLikeAt ub a && unitLikeAt ub b
  | .base b => ub b

/-- **The one-value sorts are those the structural classifier accepts, over any sort signature with
a value `d s` of each sort** (support; ledger S0.sorts; DT report l. 288; VDT report l. 195, "The
one-value sorts are exactly the products of 1"): when the base classifier `ub` is exact, a sort has
at most one closed value iff `unitLikeAt S ub` accepts it. A sum has the two values `inl(d a)` and
`inr(d b)`, and a product has one value exactly when both factors have, every sort being inhabited.
`oneValueSort_iff_unitLike` is its instance at the generated types. No choice. -/
theorem oneValueSort_iff_unitLikeAt {d : CaseSort S.Base → Term signature}
    (hd : ∀ s, IsValue S s (d s)) {ub : S.Base → Bool}
    (hub : ∀ b, OneValueSort S (.base b) ↔ ub b = true) :
    ∀ τ : CaseSort S.Base, OneValueSort S τ ↔ unitLikeAt S ub τ = true
  | .one => ⟨fun _ => rfl, fun _ v w hv hw =>
      (eq_unitTerm_of_isValue_one hv).trans (eq_unitTerm_of_isValue_one hw).symm⟩
  | .sum a b => by
      refine ⟨fun h => absurd (h _ _ (.inl (hd a)) (.inr (hd b)))
        (ctorTerm_ne_of_ne (GenCtor.six_le_symbol .inr) (by decide)), fun h => nomatch h⟩
  | .prod a b => by
      have iha := oneValueSort_iff_unitLikeAt hd hub a
      have ihb := oneValueSort_iff_unitLikeAt hd hub b
      constructor
      · intro h
        have ha : OneValueSort S a := fun v v' hv hv' =>
          (pairTerm_inj (h _ _ (.pair hv (hd b)) (.pair hv' (hd b)))).1
        have hb : OneValueSort S b := fun v v' hv hv' =>
          (pairTerm_inj (h _ _ (.pair (hd a) hv) (.pair (hd a) hv'))).2
        exact Bool.and_eq_true_iff.mpr ⟨iha.mp ha, ihb.mp hb⟩
      · intro h v w hv hw
        obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h
        unfold IsValue at hv hw
        cases hv with
        | var h => exact h.elim
        | pair hv₁ hv₂ =>
            cases hw with
            | var h => exact h.elim
            | pair hw₁ hw₂ =>
                rw [iha.mpr ha _ _ hv₁ hw₁, ihb.mpr hb _ _ hv₂ hw₂]
  | .base b => hub b

end OneValueAt

/-! ### The one-value generated types

The base's statements, unchanged: `unitLike` is the structural classifier at the generated types. -/

section OneValue

/-- **A product of `1`s**, decided (support; ledger S0.sorts; DT report l. 288: "Under this grammar,
the one-value sorts are exactly the products of 1"). -/
def unitLike : CaseSort genSignature.Base → Bool
  | .one => true
  | .sum _ _ => false
  | .prod a b => unitLike a && unitLike b
  | .base b => nomatch (b : Empty)

/-- **`unitLike` is the structural classifier at the generated types** (support; ledger S0.sorts):
`unitLikeAt` at `genSignature`, which has no base sort to classify. -/
theorem unitLike_eq_unitLikeAt :
    ∀ τ : CaseSort genSignature.Base, unitLike τ = unitLikeAt genSignature Empty.elim τ
  | .one => rfl
  | .sum _ _ => rfl
  | .prod a b => by
      show (unitLike a && unitLike b) =
        (unitLikeAt genSignature Empty.elim a && unitLikeAt genSignature Empty.elim b)
      rw [unitLike_eq_unitLikeAt a, unitLike_eq_unitLikeAt b]
  | .base b => nomatch (b : Empty)

/-- **The one-value generated types are the products of `1`** (support; ledger S0.sorts; DT
report l. 288; VDT report l. 195, "The one-value sorts are exactly the products of 1"): a sum has
the two values `inl(v)` and `inr(w)`, and a product has one value exactly when both factors have,
every generated type being inhabited. `oneValueSort_iff_unitLikeAt` at the generated types, with
their values `genValue`. -/
theorem oneValueSort_iff_unitLike :
    ∀ τ : CaseSort genSignature.Base, OneValueSort genSignature τ ↔ unitLike τ = true :=
  fun τ => by
    rw [unitLike_eq_unitLikeAt]
    exact oneValueSort_iff_unitLikeAt isValue_genValue (fun b => nomatch (b : Empty)) τ

/-- **The value of a unit-like type is its only one** (support; ledger S0.pres). -/
theorem eq_genValue_of_unitLike {τ : CaseSort genSignature.Base} (h : unitLike τ = true)
    {v : Term signature} (hv : IsValue genSignature τ v) : v = genValue τ :=
  (oneValueSort_iff_unitLike τ).mpr h _ _ hv (isValue_genValue τ)

end OneValue

/-! ## The fill: one-value variables replaced by their values, read along a sort

Over any sort signature `S`, with a sort oracle `O` (its decoder reads the argument sorts of a base
constructor), a singleton-sort classifier `u` and a filler `d`. -/

section FillAt

variable {S : SortSignature}

/-- **The fill of a term along a sort shape, over a sort signature** (support; ledger S0.sorts; the
review of #509, issuecomment-7342955052, item 6 (i)): a variable that is not kept, at a position of
a sort that the classifier `u` accepts, becomes the filler's value `d τ` of that sort; every other
variable, and every head, is kept. The shape of each argument is the oracle's
(`SortOracle.childShape`), as in F1's projection: below a base constructor, the shape of its
argument sorts, which the oracle's decoder finds. `freshFill` is this fill at the generated types
(`freshFill_eq_freshFillAt`). -/
def freshFillAt (O : SortOracle S) (u : CaseSort S.Base → Bool)
    (d : CaseSort S.Base → Term signature) (keep : Nat → Bool) :
    Term signature → SortShape S.Base → Term signature
  | .var x, .sort τ => if keep x || !u τ then .var x else d τ
  | .var x, .dot _ _ => .var x
  | .var x, .leaf => .var x
  | .app h args, sh =>
      .app h fun j => freshFillAt O u d keep (args j) (O.childShape h sh j.val)

/-- **The substitution of the fill under a sort context, over a sort signature** (support; ledger
S0.pres): a variable that is not kept, of a sort that the classifier accepts, goes to the filler's
value of that sort; every other variable is kept. `freshSubst` is it at the generated types
(`freshSubst_eq_freshSubstAt`). -/
def freshSubstAt (u : CaseSort S.Base → Bool) (d : CaseSort S.Base → Term signature)
    (keep : Nat → Bool) (Γ : SortCtx S) (x : Nat) : Term signature :=
  match Γ x with
  | some τ => if keep x || !u τ then .var x else d τ
  | none => .var x

/-- **A ground term is its own fill, over any sort signature** (support; ledger S0.sorts). -/
theorem freshFill_of_ground_at (O : SortOracle S) (u : CaseSort S.Base → Bool)
    (d : CaseSort S.Base → Term signature) (keep : Nat → Bool) :
    ∀ {t : Term signature}, Term.Ground t → ∀ sh, freshFillAt O u d keep t sh = t
  | .var _, h, _ => h.elim
  | .app _ _, h, _ =>
      congrArg (Term.app _) (funext fun j => freshFill_of_ground_at O u d keep (h j) _)

/-- **The fill of a plain term is plain, over any sort signature with a value `d s` of each sort**
(support; ledger S0.universe). -/
theorem plainTerm_freshFill_at (O : SortOracle S) (u : CaseSort S.Base → Bool)
    {d : CaseSort S.Base → Term signature} (hd : ∀ s, IsValue S s (d s)) (keep : Nat → Bool)
    {t : Term signature} (ht : PlainTerm t) : ∀ sh, PlainTerm (freshFillAt O u d keep t sh) := by
  induction ht with
  | var x =>
      intro sh
      cases sh with
      | sort τ =>
          show PlainTerm (if keep x || !u τ then .var x else d τ)
          split
          · exact .var x
          · exact (hd τ).plainTerm
      | dot _ _ => exact .var x
      | leaf => exact .var x
  | app f _ _ ih => exact fun sh => .app f _ fun j => ih j _

/-- **The fill of `a·b` along a `dot` shape** (support; ledger S0.sorts): the fills of `a` and of
`b` along the two shapes. -/
theorem freshFill_dot_at (O : SortOracle S) (u : CaseSort S.Base → Bool)
    (d : CaseSort S.Base → Term signature) (keep : Nat → Bool) (a b : Term signature)
    (sa sb : SortShape S.Base) :
    freshFillAt O u d keep (dot a b) (.dot sa sb) =
      dot (freshFillAt O u d keep a sa) (freshFillAt O u d keep b sb) := by
  show Term.app (.plain 1) (fun j => freshFillAt O u d keep (if j.val = 0 then a else b)
      (O.childShape (.plain 1) (.dot sa sb) j.val)) =
    Term.app (.plain 1) fun j =>
      if j.val = 0 then freshFillAt O u d keep a sa else freshFillAt O u d keep b sb
  refine congrArg _ (funext fun j => ?_)
  by_cases hj : j.val = 0
  · have hc : O.childShape (.plain 1) (.dot sa sb) j.val = sa := ite_eq_left hj
    rw [hc, ite_eq_left hj, ite_eq_left hj]
  · have hc : O.childShape (.plain 1) (.dot sa sb) j.val = sb := ite_eq_right hj
    rw [hc, ite_eq_right hj, ite_eq_right hj]

/-- **The fill of a constructor's arguments along their shape** (support; ledger S0.sorts): each
argument filled along its own sort, as `SortOracle.project_argsTerm` for F1's projection. -/
theorem freshFill_argsTerm_at (O : SortOracle S) (u : CaseSort S.Base → Bool)
    (d : CaseSort S.Base → Term signature) (keep : Nat → Bool) :
    ∀ (l : List (CaseSort S.Base)) (ws : Fin l.length → Term signature),
      freshFillAt O u d keep (argsTerm l.length ws) (SortShape.ofArgs l) =
        argsTerm l.length fun i => freshFillAt O u d keep (ws i) (.sort (l.get i))
  | [], _ => freshFill_of_ground_at O u d keep (ground_branchTerm .left) _
  | [_], _ => rfl
  | a :: b :: rest, ws => by
      show freshFillAt O u d keep
          (dot (ws 0) (argsTerm (List.length (b :: rest)) fun i => ws i.succ))
          (.dot (.sort a) (SortShape.ofArgs (b :: rest))) = _
      rw [freshFill_dot_at, freshFill_argsTerm_at O u d keep (b :: rest)]
      rfl

/-- **The fill of a base constructor's term along its sort** (support; ledger S0.sorts): the
constructor kept, each argument filled along its sort, the oracle's decoder finding the constructor
(`SortOracle.decode_ctor`). -/
theorem freshFill_baseTerm_at (O : SortOracle S) (u : CaseSort S.Base → Bool)
    (d : CaseSort S.Base → Term signature) (keep : Nat → Bool) (c : S.Ctor)
    (us : Fin (S.args c).length → Term signature) :
    freshFillAt O u d keep (baseTerm S c us) (.sort (.base (S.result c))) =
      baseTerm S c fun i => freshFillAt O u d keep (us i) (.sort ((S.args c).get i)) := by
  have hc : ∀ n, O.childShape (.plain (baseSymbol (S.code c))) (.sort (.base (S.result c))) n =
      .ofArgs (S.args c) := fun _ => by
    simp only [SortOracle.childShape, plainHeadSymbol?, O.decode_ctor c]
  show Term.app (.plain (baseSymbol (S.code c))) (fun j => freshFillAt O u d keep (argsTerm _ us)
      (O.childShape (.plain (baseSymbol (S.code c))) (.sort (.base (S.result c))) j.val)) = _
  simp only [hc, freshFill_argsTerm_at]
  rfl

/-- **The fill of a term of a sort is its substitution, over any sort signature** (support; ledger
S0.sorts): for `t` in `T_τ` under `Γ`, filling `t` along `τ` is substituting `freshSubstAt u d keep
Γ` in it, the fill reading each variable's sort off its position and the substitution off `Γ`. No
hypothesis on the classifier or the filler. `freshFill_eq_subst` is its instance at the generated
types. -/
theorem freshFill_eq_subst_at (O : SortOracle S) (u : CaseSort S.Base → Bool)
    (d : CaseSort S.Base → Term signature) (keep : Nat → Bool) {Γ : SortCtx S}
    {τ : CaseSort S.Base} {t : Term signature} (ht : InT S Γ τ t) :
    freshFillAt O u d keep t (.sort τ) = Term.subst (freshSubstAt u d keep Γ) t := by
  unfold InT at ht
  induction ht with
  | @var x s hv =>
      show (if keep x || !u s then .var x else d s) = freshSubstAt u d keep Γ x
      unfold freshSubstAt
      rw [hv.1]
  | unit =>
      rw [freshFill_of_ground_at O u d keep (ground_of_isValue (S := S) (τ := .one) .unit),
        subst_unitTerm]
  | @inl a b t₁ _ ih =>
      show Term.app (.plain GenCtor.inl.symbol) (fun j => freshFillAt O u d keep t₁
          (O.childShape (.plain GenCtor.inl.symbol) (.sort (.sum a b)) j.val)) =
        Term.subst _ (inlTerm t₁)
      have hc : ∀ n, O.childShape (.plain GenCtor.inl.symbol) (.sort (.sum a b)) n =
          .sort a := fun _ => ite_eq_left rfl
      simp only [hc, ih]
      rfl
  | @inr a b t₁ _ ih =>
      show Term.app (.plain GenCtor.inr.symbol) (fun j => freshFillAt O u d keep t₁
          (O.childShape (.plain GenCtor.inr.symbol) (.sort (.sum a b)) j.val)) =
        Term.subst _ (inrTerm t₁)
      have hc : ∀ n, O.childShape (.plain GenCtor.inr.symbol) (.sort (.sum a b)) n =
          .sort b := fun _ => ite_eq_right (by decide)
      simp only [hc, ih]
      rfl
  | @pair a b t₁ t₂ _ _ ih₁ ih₂ =>
      rw [subst_pairTerm]
      show Term.app (.plain GenCtor.pair.symbol) (fun _ => freshFillAt O u d keep (dot t₁ t₂)
          (.dot (.sort a) (.sort b))) = _
      rw [freshFill_dot_at, ih₁, ih₂]
      rfl
  | @base c us _ ih =>
      rw [subst_baseTerm, freshFill_baseTerm_at]
      exact congrArg (baseTerm S c) (funext ih)

/-- **A closed sorted substitution does not see the fill's substitution, over any sort signature
with a value `d s` of each sort and a sound classifier** (support; ledger S0.pres): a variable that
the substitution replaces has a sort that `u` accepts, whose one value (`hu`) is the closed
substitution's value there. `subst_freshSubst` is its instance at the generated types. -/
theorem subst_freshSubst_at {u : CaseSort S.Base → Bool} {d : CaseSort S.Base → Term signature}
    (hd : ∀ s, IsValue S s (d s)) (hu : ∀ τ, u τ = true → OneValueSort S τ) {keep : Nat → Bool}
    {Γ : SortCtx S} {σ : Nat → Term signature} (hσ : ClosedSorted S Γ σ) (t : Term signature) :
    Term.subst σ (Term.subst (freshSubstAt u d keep Γ) t) = Term.subst σ t := by
  rw [SourceDualDescent.subst_subst]
  refine Term.subst_congr_hasVar _ _ fun z _ => ?_
  unfold freshSubstAt
  cases hz : Γ z with
  | none => rfl
  | some τ =>
      show Term.subst σ (if keep z || !u τ then .var z else d τ) = σ z
      split
      · rfl
      · rename_i hk
        have hτ : u τ = true := by
          cases h : u τ with
          | true => rfl
          | false => rw [h, Bool.not_false, Bool.or_true] at hk; exact absurd rfl hk
        rw [Term.subst_of_ground (ground_of_isValue (hd τ))]
        exact hu τ hτ _ _ (hd τ) (hσ z τ hz)

end FillAt

/-! ### The fill at the generated types

The base's definitions and statements, unchanged: `freshFill` and `freshSubst` are the general fill
and its substitution at the generated types, with their oracle `SortOracle.gen`, the classifier
`unitLike` and the filler `genValue`, and the statements are the instances of the general forms. -/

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

/-- **`freshFill` is the general fill at the generated types** (support; ledger S0.sorts):
`freshFillAt` with the generated types' oracle `SortOracle.gen`, the classifier `unitLike` and the
filler `genValue`. The definition of `freshFill` is unchanged; this is why its statements are
instances of the general forms. -/
theorem freshFill_eq_freshFillAt (keep : Nat → Bool) :
    ∀ (t : Term signature) (sh : SortShape genSignature.Base),
      freshFill keep t sh = freshFillAt SortOracle.gen unitLike genValue keep t sh
  | .var _, .sort _ => rfl
  | .var _, .dot _ _ => rfl
  | .var _, .leaf => rfl
  | .app h args, _ =>
      congrArg (Term.app h) (funext fun j => freshFill_eq_freshFillAt keep (args j) _)

/-- **`freshSubst` is the general fill's substitution at the generated types** (support; ledger
S0.pres): `freshSubstAt` with the classifier `unitLike` and the filler `genValue`. -/
theorem freshSubst_eq_freshSubstAt : freshSubst = freshSubstAt unitLike genValue := by
  funext keep Γ x
  unfold freshSubst freshSubstAt
  cases Γ x <;> rfl

/-- **A ground term is its own fill** (support; ledger S0.sorts). -/
theorem freshFill_of_ground (keep : Nat → Bool) :
    ∀ {t : Term signature}, Term.Ground t → ∀ sh, freshFill keep t sh = t := fun h sh => by
  rw [freshFill_eq_freshFillAt]
  exact freshFill_of_ground_at SortOracle.gen unitLike genValue keep h sh

/-- **The fill of a plain term is plain** (support; ledger S0.universe). -/
theorem plainTerm_freshFill (keep : Nat → Bool) {t : Term signature} (ht : PlainTerm t) :
    ∀ sh, PlainTerm (freshFill keep t sh) := fun sh => by
  rw [freshFill_eq_freshFillAt]
  exact plainTerm_freshFill_at SortOracle.gen unitLike isValue_genValue keep ht sh

/-- **The fill of a term of a type is its substitution** (support; ledger S0.sorts): for `t` in
`T_τ` under `Γ`, filling `t` along `τ` is substituting `freshSubst keep Γ` in it, the fill reading
each variable's type off its position and the substitution off `Γ`. -/
theorem freshFill_eq_subst (keep : Nat → Bool) {Γ : SortCtx genSignature}
    {τ : CaseSort genSignature.Base} {t : Term signature} (ht : InT genSignature Γ τ t) :
    freshFill keep t (.sort τ) = Term.subst (freshSubst keep Γ) t := by
  rw [freshFill_eq_freshFillAt, freshSubst_eq_freshSubstAt]
  exact freshFill_eq_subst_at SortOracle.gen unitLike genValue keep ht

/-- **A closed sorted substitution does not see the fill's substitution** (support; ledger
S0.pres): a variable that the substitution replaces has a unit-like type, whose one value is the
closed substitution's value there. -/
theorem subst_freshSubst {keep : Nat → Bool} {Γ : SortCtx genSignature}
    {σ : Nat → Term signature} (hσ : ClosedSorted genSignature Γ σ) (u : Term signature) :
    Term.subst σ (Term.subst (freshSubst keep Γ) u) = Term.subst σ u := by
  rw [freshSubst_eq_freshSubstAt]
  exact subst_freshSubst_at isValue_genValue (fun τ h => (oneValueSort_iff_unitLike τ).mpr h) hσ u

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

end Normal

/-! ### The normalisation over a sort signature -/

section NormalAt

variable {S : SortSignature}

/-- **The normalisation of a ray, over a sort signature** (support; ledger S0.sequent): a `−` ray at
`o` gets its payload filled along the output sort `B` (`freshFillAt`); every other ray is kept.
`freshFillRay` is it at the generated types (`freshFillRay_eq_freshFillRayAt`). -/
def freshFillRayAt (O : SortOracle S) (u : CaseSort S.Base → Bool)
    (d : CaseSort S.Base → Term signature) (o : StableSite) (B : CaseSort S.Base)
    (keep : Nat → Bool) : Term signature → Term signature
  | .var x => .var x
  | .app (.plain f) args => .app (.plain f) args
  | .app (.colour true c hc) args => .app (.colour true c hc) args
  | .app (.colour false c hc) args =>
      if c = o.colour then
        .app (.colour false c hc) fun j => freshFillAt O u d keep (args j) (.sort B)
      else .app (.colour false c hc) args

/-- **A ray that is no `−` ray at `o` is kept, over any sort signature** (support; ledger
S0.sequent). -/
theorem freshFillRay_of_not_isMinusRayAt_at (O : SortOracle S) (u : CaseSort S.Base → Bool)
    (d : CaseSort S.Base → Term signature) {o : StableSite} {B : CaseSort S.Base}
    {keep : Nat → Bool} : ∀ {r : Term signature}, isMinusRayAt o r = false →
      freshFillRayAt O u d o B keep r = r
  | .var _, _ => rfl
  | .app (.plain _) _, _ => rfl
  | .app (.colour true _ _) _, _ => rfl
  | .app (.colour false c _) _, h => by
      have hne : ¬ c = o.colour := of_decide_eq_false h
      show (if c = o.colour then _ else _) = _
      rw [ite_eq_right hne]

/-- **A `−` ray at `o` gets its payload filled, over any sort signature** (support; ledger
S0.sequent). -/
theorem freshFillRay_minus_at (O : SortOracle S) (u : CaseSort S.Base → Bool)
    (d : CaseSort S.Base → Term signature) {o : StableSite} {B : CaseSort S.Base}
    {keep : Nat → Bool} (t : Term signature) :
    freshFillRayAt O u d o B keep (LocalisedStellar.siteRay false o t) =
      LocalisedStellar.siteRay false o (freshFillAt O u d keep t (.sort B)) := by
  show (if o.colour = o.colour then _ else _) = _
  rw [ite_eq_left rfl]
  rfl

/-- **A site ray stays a site ray of its sign and site, over any sort signature** (support; ledger
S0.sequent). -/
theorem freshFillRay_siteRay_at (O : SortOracle S) (u : CaseSort S.Base → Bool)
    (d : CaseSort S.Base → Term signature) {o : StableSite} {B : CaseSort S.Base}
    {keep : Nat → Bool} (b : Bool) (ℓ : StableSite) (t : Term signature) :
    ∃ t', freshFillRayAt O u d o B keep (LocalisedStellar.siteRay b ℓ t) =
      LocalisedStellar.siteRay b ℓ t' := by
  by_cases h : b = false ∧ ℓ = o
  · obtain ⟨rfl, rfl⟩ := h
    exact ⟨_, freshFillRay_minus_at O u d t⟩
  · refine ⟨t, freshFillRay_of_not_isMinusRayAt_at O u d ?_⟩
    cases hm : isMinusRayAt o (LocalisedStellar.siteRay b ℓ t) with
    | false => rfl
    | true => exact absurd (isMinusRayAt_siteRay.mp hm) h

/-- **A `+` ray is kept, over any sort signature** (support; ledger S0.sequent): guards are not
touched. -/
theorem freshFillRay_plus_at (O : SortOracle S) (u : CaseSort S.Base → Bool)
    (d : CaseSort S.Base → Term signature) {o : StableSite} {B : CaseSort S.Base}
    {keep : Nat → Bool} (ℓ : StableSite) (t : Term signature) :
    freshFillRayAt O u d o B keep (LocalisedStellar.siteRay true ℓ t) =
      LocalisedStellar.siteRay true ℓ t :=
  rfl

/-- **The normalisation of a star, over a sort signature** (support; ledger S0.sequent): its `−`
rays at `o` filled along `B`, keeping the variables of its other rays (`keptVars`).
`freshNormalStar` is it at the generated types. -/
def freshNormalStarAt (O : SortOracle S) (u : CaseSort S.Base → Bool)
    (d : CaseSort S.Base → Term signature) (o : StableSite) (B : CaseSort S.Base)
    (s : RawStar signature) : RawStar signature :=
  s.mapRays (freshFillRayAt O u d o B fun x => decide (x ∈ keptVars o s))

/-- **The observational normalisation `f°`, over a sort signature** (support; ledger S0.sequent; DT
report §1.10, l. 324: "f° = f with every one-value fresh variable replaced by its value"; the
review of #509, issuecomment-7342955052, item 6 (i), and the review of #518, item 5 (ii): "lift
FreshNormalisation and relevant criterion arms next using explicit singleton-sort
filler/classifier, not enumeration"): every star normalised, the occurrences kept, with a sort
oracle `O`, a singleton-sort classifier `u` and a filler `d`. `freshNormal` is it at the generated
types (`freshNormal_eq_freshNormalAt`), and `CaseTyped.Naturals.Normalisation`'s `freshNormalNat`
at N. -/
def freshNormalAt (O : SortOracle S) (u : CaseSort S.Base → Bool)
    (d : CaseSort S.Base → Term signature) (o : StableSite) (B : CaseSort S.Base)
    (f : RawConstellation signature) : RawConstellation signature :=
  fun k => (f k).map (freshNormalStarAt O u d o B)

/-- **The normalisation of a ray of a typed star is an instance of it, over any sort signature**
(support; ledger S0.pres): under the substitution that sends every variable of a sort that `u`
accepts and that the star does not keep to the filler's value. The output's payload is in `T_B`, so
the fill along `B` is that substitution (`freshFill_eq_subst_at`); every other ray has only kept
variables, which it fixes. No hypothesis on the classifier or the filler. -/
theorem freshFillRay_eq_subst_at (O : SortOracle S) (u : CaseSort S.Base → Bool)
    (d : CaseSort S.Base → Term signature) {L : Location S} {o : StableSite}
    {B : CaseSort S.Base} (ho : L.sortAt o = some B) {s : RawStar signature}
    {Γ : SortCtx S} (hΓ : ∀ j, RayTyped S L Γ (s.2 j)) (p : Fin s.1) :
    freshFillRayAt O u d o B (fun x => decide (x ∈ keptVars o s)) (s.2 p) =
      Term.subst (freshSubstAt u d (fun x => decide (x ∈ keptVars o s)) Γ) (s.2 p) := by
  cases hm : isMinusRayAt o (s.2 p) with
  | false =>
      rw [freshFillRay_of_not_isMinusRayAt_at O u d hm]
      refine (subst_eq_of_fix fun y hy => ?_).symm
      have hk : decide (y ∈ keptVars o s) = true :=
        decide_eq_true (mem_keptVars.mpr ⟨p, hm, hy⟩)
      unfold freshSubstAt
      cases Γ y with
      | none => rfl
      | some τ => simp [hk]
  | true =>
      rcases hΓ p with ⟨b, ℓ, t, he, -, ⟨τ, hτ, ht⟩ | ⟨hτ, -⟩⟩ | hpad
      · rw [he] at hm ⊢
        obtain ⟨rfl, rfl⟩ := isMinusRayAt_siteRay.mp hm
        rw [ho] at hτ
        cases hτ
        rw [freshFillRay_minus_at, freshFill_eq_subst_at O u d _ ht]
        rfl
      · rw [he] at hm
        obtain ⟨-, rfl⟩ := isMinusRayAt_siteRay.mp hm
        rw [ho] at hτ
        cases hτ
      · rw [isMinusRayAt_of_plain hpad.1] at hm
        cases hm

/-- **The normalisation of a typed star is an instance of it, over any sort signature** (support;
ledger S0.pres), ray by ray (`freshFillRay_eq_subst_at`). -/
theorem freshNormalStar_eq_instanceStar_at (O : SortOracle S) (u : CaseSort S.Base → Bool)
    (d : CaseSort S.Base → Term signature) {L : Location S} {o : StableSite}
    {B : CaseSort S.Base} (ho : L.sortAt o = some B) {s : RawStar signature}
    {Γ : SortCtx S} (hΓ : ∀ j, RayTyped S L Γ (s.2 j)) :
    freshNormalStarAt O u d o B s =
      instanceStar s (freshSubstAt u d (fun x => decide (x ∈ keptVars o s)) Γ) :=
  congrArg (Sigma.mk s.1) (funext fun p => freshFillRay_eq_subst_at O u d ho hΓ p)

/-- **The stars of `f°`, over any sort signature** (support; ledger S0.sequent). -/
theorem freshNormal_apply_at (O : SortOracle S) (u : CaseSort S.Base → Bool)
    (d : CaseSort S.Base → Term signature) (o : StableSite) (B : CaseSort S.Base)
    (f : RawConstellation signature) (k : Nat) :
    freshNormalAt O u d o B f k = (f k).map (freshNormalStarAt O u d o B) :=
  rfl

/-- **`f°` has the stars of `f`, over any sort signature** (support; ledger S0.sequent). -/
theorem occurs_freshNormal_at (O : SortOracle S) (u : CaseSort S.Base → Bool)
    (d : CaseSort S.Base → Term signature) {o : StableSite} {B : CaseSort S.Base}
    {f : RawConstellation signature} {k : Nat} :
    Occurs (freshNormalAt O u d o B f) k ↔ Occurs f k := by
  unfold Occurs freshNormalAt
  rw [Option.isSome_map]

/-- **The rays of `f°`, over any sort signature** (support; ledger S0.sequent): those of `f`,
normalised. -/
theorem rayRef_freshNormal_at (O : SortOracle S) (u : CaseSort S.Base → Bool)
    (d : CaseSort S.Base → Term signature) {o : StableSite} {B : CaseSort S.Base}
    {f : RawConstellation signature} {k : Nat} {s : RawStar signature} (hs : f k = some s)
    (p : Nat) :
    (freshNormalAt O u d o B f).rayRef k p =
      (f.rayRef k p).map (freshFillRayAt O u d o B fun x => decide (x ∈ keptVars o s)) := by
  have h : freshNormalAt O u d o B f k = some (freshNormalStarAt O u d o B s) := by
    rw [freshNormal_apply_at, hs]
    rfl
  rw [rayRef_eq_rayAt h, rayRef_eq_rayAt hs]
  exact starRayAt_mapRays s _ p

/-- **A site ray of `f°` is a site ray of `f` of its sign and site, over any sort signature**
(support; ledger S0.sequent), for typed `f`, whose rays are site rays and plain pads. -/
theorem exists_rayRef_of_freshNormal_at (O : SortOracle S) (u : CaseSort S.Base → Bool)
    (d : CaseSort S.Base → Term signature) {L : Location S} {o : StableSite}
    {B : CaseSort S.Base} {f : RawConstellation signature}
    (hT : Typed S L f) {k p : Nat} {c : Bool} {ℓ : StableSite} {t : Term signature}
    (h : (freshNormalAt O u d o B f).rayRef k p = some (LocalisedStellar.siteRay c ℓ t)) :
    ∃ t₀, f.rayRef k p = some (LocalisedStellar.siteRay c ℓ t₀) := by
  have hk : Occurs f k :=
    (occurs_freshNormal_at O u d).mp (RawConstellation.isSome_of_rayRef h)
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hk
  rw [rayRef_freshNormal_at O u d hs] at h
  obtain ⟨r, hr, hfr⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨Γ, hΓ⟩ := hT k s hs
  rw [rayRef_eq_rayAt hs] at hr
  obtain ⟨j, hj, -⟩ := exists_of_starRayAt hr
  rcases hΓ j with ⟨b, ℓ', t₁, he, -⟩ | hpad
  · rw [hj] at he
    subst he
    obtain ⟨t', ht'⟩ := freshFillRay_siteRay_at O u d (o := o) (B := B)
      (keep := fun x => decide (x ∈ keptVars o s)) b ℓ' t₁
    rw [ht'] at hfr
    obtain ⟨rfl, rfl, -⟩ := LocalisedStellar.siteRay_inj hfr
    exact ⟨t₁, by rw [rayRef_eq_rayAt hs, hr]⟩
  · rw [hj] at hpad
    rw [freshFillRay_of_not_isMinusRayAt_at O u d (isMinusRayAt_of_plain hpad.1)] at hfr
    rw [hfr] at hpad
    exact absurd hpad.1 LocalisedStellar.siteRay_not_plain

/-- **Guard preservation: the `+` rays of `f°` are those of `f`, over any sort signature** (support;
ledger S0.sequent; the review of #509, item 6 (i): "Show guard preservation, no fresh output
variables, typing and relation preservation before obtaining equivalence"). -/
theorem rayRef_freshNormal_plus_iff_at (O : SortOracle S) (u : CaseSort S.Base → Bool)
    (d : CaseSort S.Base → Term signature) {L : Location S} {o : StableSite}
    {B : CaseSort S.Base} {f : RawConstellation signature}
    (hT : Typed S L f) {k p : Nat} {ℓ : StableSite} {t : Term signature} :
    (freshNormalAt O u d o B f).rayRef k p = some (LocalisedStellar.siteRay true ℓ t) ↔
      f.rayRef k p = some (LocalisedStellar.siteRay true ℓ t) := by
  constructor
  · intro h
    obtain ⟨t₀, h₀⟩ := exists_rayRef_of_freshNormal_at O u d hT h
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp (RawConstellation.isSome_of_rayRef h₀)
    rw [rayRef_freshNormal_at O u d hs, h₀, Option.map_some, freshFillRay_plus_at] at h
    rw [h₀, (LocalisedStellar.siteRay_inj (Option.some.inj h)).2.2]
  · intro h
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp (RawConstellation.isSome_of_rayRef h)
    rw [rayRef_freshNormal_at O u d hs, h, Option.map_some, freshFillRay_plus_at]

/-- **The output rays of `f°`, over any sort signature** (support; ledger S0.sequent): `f`'s, their
payloads filled. -/
theorem rayRef_freshNormal_minus_at (O : SortOracle S) (u : CaseSort S.Base → Bool)
    (d : CaseSort S.Base → Term signature) {o : StableSite} {B : CaseSort S.Base}
    {f : RawConstellation signature} {k p : Nat} {t : Term signature}
    (h : f.rayRef k p = some (LocalisedStellar.siteRay false o t)) :
    ∃ t', (freshNormalAt O u d o B f).rayRef k p =
      some (LocalisedStellar.siteRay false o t') := by
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp (RawConstellation.isSome_of_rayRef h)
  rw [rayRef_freshNormal_at O u d hs, h, Option.map_some, freshFillRay_minus_at]
  exact ⟨_, rfl⟩

end NormalAt

/-! ### The normalisation at the generated types

The base's definitions and statements, unchanged: `freshFillRay`, `freshNormalStar` and
`freshNormal` are the general normalisation at the generated types, and the statements are the
instances of the general forms. -/

section NormalGen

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

/-- **`freshFillRay` is the general normalisation of a ray at the generated types** (support;
ledger S0.sequent): `freshFillRayAt` with `SortOracle.gen`, `unitLike` and `genValue`. -/
theorem freshFillRay_eq_freshFillRayAt :
    freshFillRay = freshFillRayAt SortOracle.gen unitLike genValue := by
  funext o B keep r
  match r with
  | .var _ => rfl
  | .app (.plain _) _ => rfl
  | .app (.colour true _ _) _ => rfl
  | .app (.colour false c hc) args =>
      show (if c = o.colour then _ else _) = (if c = o.colour then _ else _)
      by_cases h : c = o.colour
      · rw [ite_eq_left h, ite_eq_left h]
        exact congrArg _ (funext fun j => freshFill_eq_freshFillAt keep (args j) _)
      · rw [ite_eq_right h, ite_eq_right h]

/-- **A ray that is no `−` ray at `o` is kept** (support; ledger S0.sequent). -/
theorem freshFillRay_of_not_isMinusRayAt {o : StableSite} {B : CaseSort genSignature.Base}
    {keep : Nat → Bool} : ∀ {r : Term signature}, isMinusRayAt o r = false →
      freshFillRay o B keep r = r := fun h => by
  rw [freshFillRay_eq_freshFillRayAt]
  exact freshFillRay_of_not_isMinusRayAt_at SortOracle.gen unitLike genValue h

/-- **A `−` ray at `o` gets its payload filled** (support; ledger S0.sequent). -/
theorem freshFillRay_minus {o : StableSite} {B : CaseSort genSignature.Base} {keep : Nat → Bool}
    (t : Term signature) :
    freshFillRay o B keep (LocalisedStellar.siteRay false o t) =
      LocalisedStellar.siteRay false o (freshFill keep t (.sort B)) := by
  rw [freshFillRay_eq_freshFillRayAt, freshFill_eq_freshFillAt]
  exact freshFillRay_minus_at SortOracle.gen unitLike genValue t

/-- **A site ray stays a site ray of its sign and site** (support; ledger S0.sequent). -/
theorem freshFillRay_siteRay {o : StableSite} {B : CaseSort genSignature.Base}
    {keep : Nat → Bool} (b : Bool) (ℓ : StableSite) (t : Term signature) :
    ∃ t', freshFillRay o B keep (LocalisedStellar.siteRay b ℓ t) =
      LocalisedStellar.siteRay b ℓ t' := by
  rw [freshFillRay_eq_freshFillRayAt]
  exact freshFillRay_siteRay_at SortOracle.gen unitLike genValue b ℓ t

/-- **A `+` ray is kept** (support; ledger S0.sequent). -/
theorem freshFillRay_plus {o : StableSite} {B : CaseSort genSignature.Base} {keep : Nat → Bool}
    (ℓ : StableSite) (t : Term signature) :
    freshFillRay o B keep (LocalisedStellar.siteRay true ℓ t) = LocalisedStellar.siteRay true ℓ t :=
  rfl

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

/-- **`freshNormalStar` is the general normalisation of a star at the generated types** (support;
ledger S0.sequent). -/
theorem freshNormalStar_eq_freshNormalStarAt :
    freshNormalStar = freshNormalStarAt SortOracle.gen unitLike genValue := by
  funext o B s
  show s.mapRays (freshFillRay o B _) =
    s.mapRays (freshFillRayAt SortOracle.gen unitLike genValue o B _)
  rw [freshFillRay_eq_freshFillRayAt]

/-- **`freshNormal` is the general normalisation at the generated types** (support; ledger
S0.sequent): `freshNormalAt` with the generated types' oracle `SortOracle.gen`, the classifier
`unitLike` and the filler `genValue`. The definition of `freshNormal` is unchanged, and it has the
general normalisation's meaning: the statements about it below are instances of the general
forms. -/
theorem freshNormal_eq_freshNormalAt :
    freshNormal = freshNormalAt SortOracle.gen unitLike genValue := by
  funext o B f k
  show (f k).map (freshNormalStar o B) =
    (f k).map (freshNormalStarAt SortOracle.gen unitLike genValue o B)
  rw [freshNormalStar_eq_freshNormalStarAt]

/-- **The normalisation of a ray of a typed star is an instance of it** (support; ledger S0.pres):
under the substitution that sends every variable of a unit-like type that the star does not keep to
that type's value. The output's payload is in `T_B`, so the fill along `B` is that substitution
(`freshFill_eq_subst`); every other ray has only kept variables, which it fixes. -/
theorem freshFillRay_eq_subst {L : Location genSignature} {o : StableSite}
    {B : CaseSort genSignature.Base} (ho : L.sortAt o = some B) {s : RawStar signature}
    {Γ : SortCtx genSignature} (hΓ : ∀ j, RayTyped genSignature L Γ (s.2 j)) (p : Fin s.1) :
    freshFillRay o B (fun x => decide (x ∈ keptVars o s)) (s.2 p) =
      Term.subst (freshSubst (fun x => decide (x ∈ keptVars o s)) Γ) (s.2 p) := by
  rw [freshFillRay_eq_freshFillRayAt, freshSubst_eq_freshSubstAt]
  exact freshFillRay_eq_subst_at SortOracle.gen unitLike genValue ho hΓ p

/-- **The normalisation of a typed star is an instance of it** (support; ledger S0.pres), ray by ray
(`freshFillRay_eq_subst`). -/
theorem freshNormalStar_eq_instanceStar {L : Location genSignature} {o : StableSite}
    {B : CaseSort genSignature.Base} (ho : L.sortAt o = some B) {s : RawStar signature}
    {Γ : SortCtx genSignature} (hΓ : ∀ j, RayTyped genSignature L Γ (s.2 j)) :
    freshNormalStar o B s =
      instanceStar s (freshSubst (fun x => decide (x ∈ keptVars o s)) Γ) := by
  rw [freshNormalStar_eq_freshNormalStarAt, freshSubst_eq_freshSubstAt]
  exact freshNormalStar_eq_instanceStar_at SortOracle.gen unitLike genValue ho hΓ

/-- **The stars of `f°`** (support; ledger S0.sequent). -/
theorem freshNormal_apply (o : StableSite) (B : CaseSort genSignature.Base)
    (f : RawConstellation signature) (k : Nat) :
    freshNormal o B f k = (f k).map (freshNormalStar o B) :=
  rfl

/-- **`f°` has the stars of `f`** (support; ledger S0.sequent). -/
theorem occurs_freshNormal {o : StableSite} {B : CaseSort genSignature.Base}
    {f : RawConstellation signature} {k : Nat} : Occurs (freshNormal o B f) k ↔ Occurs f k := by
  rw [freshNormal_eq_freshNormalAt]
  exact occurs_freshNormal_at SortOracle.gen unitLike genValue

/-- **The rays of `f°`** (support; ledger S0.sequent): those of `f`, normalised. -/
theorem rayRef_freshNormal {o : StableSite} {B : CaseSort genSignature.Base}
    {f : RawConstellation signature} {k : Nat} {s : RawStar signature} (hs : f k = some s)
    (p : Nat) :
    (freshNormal o B f).rayRef k p =
      (f.rayRef k p).map (freshFillRay o B fun x => decide (x ∈ keptVars o s)) := by
  rw [freshNormal_eq_freshNormalAt, freshFillRay_eq_freshFillRayAt]
  exact rayRef_freshNormal_at SortOracle.gen unitLike genValue hs p

/-- **A site ray of `f°` is a site ray of `f` of its sign and site** (support; ledger S0.sequent),
for typed `f`, whose rays are site rays and plain pads. -/
theorem exists_rayRef_of_freshNormal {L : Location genSignature} {o : StableSite}
    {B : CaseSort genSignature.Base} {f : RawConstellation signature}
    (hT : Typed genSignature L f) {k p : Nat} {c : Bool} {ℓ : StableSite} {u : Term signature}
    (h : (freshNormal o B f).rayRef k p = some (LocalisedStellar.siteRay c ℓ u)) :
    ∃ u₀, f.rayRef k p = some (LocalisedStellar.siteRay c ℓ u₀) := by
  rw [freshNormal_eq_freshNormalAt] at h
  exact exists_rayRef_of_freshNormal_at SortOracle.gen unitLike genValue hT h

/-- **The `+` rays of `f°` are those of `f`** (support; ledger S0.sequent). -/
theorem rayRef_freshNormal_plus_iff {L : Location genSignature} {o : StableSite}
    {B : CaseSort genSignature.Base} {f : RawConstellation signature}
    (hT : Typed genSignature L f) {k p : Nat} {ℓ : StableSite} {u : Term signature} :
    (freshNormal o B f).rayRef k p = some (LocalisedStellar.siteRay true ℓ u) ↔
      f.rayRef k p = some (LocalisedStellar.siteRay true ℓ u) := by
  rw [freshNormal_eq_freshNormalAt]
  exact rayRef_freshNormal_plus_iff_at SortOracle.gen unitLike genValue hT

/-- **The output rays of `f°`** (support; ledger S0.sequent): `f`'s, their payloads filled. -/
theorem rayRef_freshNormal_minus {o : StableSite} {B : CaseSort genSignature.Base}
    {f : RawConstellation signature} {k p : Nat} {t : Term signature}
    (h : f.rayRef k p = some (LocalisedStellar.siteRay false o t)) :
    ∃ t', (freshNormal o B f).rayRef k p = some (LocalisedStellar.siteRay false o t') := by
  rw [freshNormal_eq_freshNormalAt]
  exact rayRef_freshNormal_minus_at SortOracle.gen unitLike genValue h

end NormalGen

/-! ## Typing and the relation of `f°`, over a sort signature -/

section RelationAt

variable {S : SortSignature} {L : Location S} {i o : StableSite} {B : CaseSort S.Base}
  {f : RawConstellation signature} {u : CaseSort S.Base → Bool}
  {d : CaseSort S.Base → Term signature}

/-- **The fill's substitution sends every variable to a plain term, over any sort signature with a
value `d s` of each sort** (support; ledger S0.universe). -/
theorem plainTerm_freshSubst_at (hd : ∀ s, IsValue S s (d s)) (keep : Nat → Bool)
    (Γ : SortCtx S) (y : Nat) : PlainTerm (freshSubstAt u d keep Γ y) := by
  unfold freshSubstAt
  cases Γ y with
  | none => exact .var y
  | some τ =>
      show PlainTerm (if keep y || !u τ then .var y else d τ)
      split
      · exact .var y
      · exact (hd τ).plainTerm

/-- **The fill's substitution keeps a typed ray typed, over any sort signature with a value `d s` of
each sort** (support; ledger S0.universe): it sends a variable of sort `τ` to itself or to the value
`d τ`, and an R00 variable to itself. -/
theorem rayTyped_freshSubst_at (hd : ∀ s, IsValue S s (d s)) {Γ : SortCtx S}
    {keep : Nat → Bool} {r : Term signature} (h : RayTyped S L Γ r) :
    RayTyped S L Γ (Term.subst (freshSubstAt u d keep Γ) r) := by
  refine h.subst (fun y τ _ hyτ => ?_) (fun y _ hy => ⟨y, ?_, hy⟩)
  · show InT S Γ τ (freshSubstAt u d keep Γ y)
    unfold freshSubstAt
    rw [hyτ]
    show InT S Γ τ (if keep y || !u τ then .var y else d τ)
    split
    · exact .var ⟨hyτ, d τ, hd τ⟩
    · exact InTWith.mono (fun _ _ h => h.elim) (hd τ)
  · unfold freshSubstAt
    rw [hy]

/-- **A site ray under the fill's substitution came from a site ray of its sign and site, over any
sort signature with a value `d s` of each sort** (support; ledger S0.universe): a typed ray is a
site ray or a plain pad, and a plain pad stays plain. -/
theorem eq_siteRay_of_subst_freshSubst_at (hd : ∀ s, IsValue S s (d s)) {Γ : SortCtx S}
    {keep : Nat → Bool} {r : Term signature} (hr : RayTyped S L Γ r) {b : Bool} {ℓ : StableSite}
    {t : Term signature}
    (h : Term.subst (freshSubstAt u d keep Γ) r = LocalisedStellar.siteRay b ℓ t) :
    ∃ t₀, r = LocalisedStellar.siteRay b ℓ t₀ ∧ t = Term.subst (freshSubstAt u d keep Γ) t₀ := by
  rcases hr with ⟨b', ℓ', t₁, rfl, -⟩ | hpad
  · rw [LocalisedStellar.subst_siteRay] at h
    obtain ⟨rfl, rfl, rfl⟩ := LocalisedStellar.siteRay_inj h
    exact ⟨t₁, rfl, rfl⟩
  · have hp : PlainTerm (Term.subst (freshSubstAt u d keep Γ) r) :=
      plainTerm_subst hpad.1 fun y _ => plainTerm_freshSubst_at hd keep Γ y
    rw [h] at hp
    exact absurd hp LocalisedStellar.siteRay_not_plain

/-- **Typing: `f°` is typed, over any sort signature with a value `d s` of each sort** (support;
ledger S0.universe; the review of #509, item 6 (i)): each star under its own sort context. -/
theorem typed_freshNormal_at (O : SortOracle S) (u : CaseSort S.Base → Bool)
    (hd : ∀ s, IsValue S s (d s)) (ho : L.sortAt o = some B) (hT : Typed S L f) :
    Typed S L (freshNormalAt O u d o B f) := by
  intro k s' hs'
  rw [freshNormal_apply_at] at hs'
  obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.mp hs'
  obtain ⟨Γ, hΓ⟩ := hT k s hs
  refine ⟨Γ, fun j => ?_⟩
  show RayTyped S L Γ (freshFillRayAt O u d o B _ (s.2 j))
  rw [freshFillRay_eq_subst_at O u d ho hΓ j]
  exact rayTyped_freshSubst_at hd (hΓ j)

/-- **Relation preservation: `f°` has the relation of `f`, over any sort signature with a value
`d s` of each sort and a sound classifier** (generated; ledger G1.D4, given S0.*; DT report §1.10,
l. 327: "Then R_{f°} = R_f"; the review of #509, item 6 (i)): for a typed `f` at a location where
the output `o` has the sort `B`. (⇐) A closed sorted substitution of a star of `f` is one of its
normal form, and it does not see the replaced variables, whose one value (`hu`) it already gives
them. (⇒) A closed sorted substitution `σ` of a normal form, composed with the fill's substitution,
is a closed sorted substitution of the star of `f`: a replaced variable goes to the filler's value
of its sort, and a kept one has the same sort in both stars (`instance_ctx`). No value is
enumerated. `arrowRel_freshNormal_iff` is its instance at the generated types. -/
theorem arrowRel_freshNormal_iff_at (O : SortOracle S) (hd : ∀ s, IsValue S s (d s))
    (hu : ∀ τ, u τ = true → OneValueSort S τ) (ho : L.sortAt o = some B) (hT : Typed S L f)
    {x y : Term signature} :
    ArrowRel S L i o (freshNormalAt O u d o B f) x y ↔ ArrowRel S L i o f x y := by
  constructor
  · rintro ⟨k, s', Γ', hs', hΓ', p, q, π', t', hp, hq, σ, hσ, rfl, rfl⟩
    rw [freshNormal_apply_at] at hs'
    obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.mp hs'
    obtain ⟨Γ, hΓ⟩ := hT k s hs
    obtain ⟨θ, hθ⟩ : ∃ θ, θ = freshSubstAt u d (fun x => decide (x ∈ keptVars o s)) Γ := ⟨_, rfl⟩
    have hray : ∀ j : Fin s.1, (freshNormalStarAt O u d o B s).2 j = Term.subst θ (s.2 j) :=
      fun j => by
        rw [hθ]
        exact freshFillRay_eq_subst_at O u d ho hΓ j
    have hp' : Term.subst θ (s.2 p) = LocalisedStellar.siteRay true i π' := (hray p).symm.trans hp
    have hq' : Term.subst θ (s.2 q) = LocalisedStellar.siteRay false o t' :=
      (hray q).symm.trans hq
    rw [hθ] at hp' hq'
    obtain ⟨π₀, hπ₀, rfl⟩ := eq_siteRay_of_subst_freshSubst_at hd (hΓ p) hp'
    obtain ⟨t₀, ht₀, rfl⟩ := eq_siteRay_of_subst_freshSubst_at hd (hΓ q) hq'
    rw [← hθ]
    have hfix : ∀ y, y ∈ starVars s → Γ y = none → θ y = .var y := fun y _ hy => by
      rw [hθ]
      unfold freshSubstAt
      rw [hy]
    have hΓi : ∀ j, RayTyped S L Γ' ((instanceStar s θ).2 j) := fun j => by
      have h := hΓ' j
      rwa [hray j] at h
    refine ⟨k, s, restrictCtx Γ s, hs, RayTyped.restrictCtx hΓ, p, q, π₀, t₀, hπ₀, ht₀,
      fun z => Term.subst σ (θ z), fun z τ hz => ?_, by rw [SourceDualDescent.subst_subst],
      by rw [SourceDualDescent.subst_subst]⟩
    obtain ⟨hzm, hzτ⟩ := restrictCtx_eq_some hz
    have hθz : θ z = if decide (z ∈ keptVars o s) || !u τ then .var z else d τ := by
      rw [hθ]
      unfold freshSubstAt
      rw [hzτ]
    show IsValue S τ (Term.subst σ (θ z))
    by_cases hc : (decide (z ∈ keptVars o s) || !u τ) = true
    · rw [hθz, ite_eq_left hc]
      have hz' := (instance_ctx hΓ hfix hΓi hzm).1 τ hzτ
      rw [hθz, ite_eq_left hc] at hz'
      exact hσ z τ (InTWith.inv_var hz').1
    · rw [hθz, ite_eq_right hc, Term.subst_of_ground (ground_of_isValue (hd τ))]
      exact hd τ
  · rintro ⟨k, s, Γ, hs, hΓ, p, q, π, t, hp, hq, σ, hσ, rfl, rfl⟩
    have hray : ∀ j : Fin s.1, (freshNormalStarAt O u d o B s).2 j =
        Term.subst (freshSubstAt u d (fun x => decide (x ∈ keptVars o s)) Γ) (s.2 j) :=
      fun j => freshFillRay_eq_subst_at O u d ho hΓ j
    refine ⟨k, freshNormalStarAt O u d o B s, Γ, by rw [freshNormal_apply_at, hs]; rfl,
      fun j => ?_, p, q, _, _, by rw [hray p, hp]; rfl, by rw [hray q, hq]; rfl, σ, hσ,
      subst_freshSubst_at hd hu hσ π, subst_freshSubst_at hd hu hσ t⟩
    rw [hray j]
    exact rayTyped_freshSubst_at hd (hΓ j)

end RelationAt

/-! ### Typing and the relation of `f°` at the generated types

The base's statements, unchanged: the instances of the general forms above. -/

section Relation

variable {L : Location genSignature} {i o : StableSite} {B : CaseSort genSignature.Base}
  {f : RawConstellation signature}

/-- **The fill's substitution sends every variable to a plain term** (support; ledger
S0.universe): `plainTerm_freshSubst_at` at the generated types, read at the one variable, so with
no function extensionality. -/
theorem plainTerm_freshSubst (keep : Nat → Bool) (Γ : SortCtx genSignature) (y : Nat) :
    PlainTerm (freshSubst keep Γ y) := by
  have h : freshSubst keep Γ y = freshSubstAt unitLike genValue keep Γ y := by
    unfold freshSubst freshSubstAt
    cases Γ y <;> rfl
  rw [h]
  exact plainTerm_freshSubst_at isValue_genValue keep Γ y

/-- **The fill's substitution keeps a typed ray typed** (support; ledger S0.universe): it sends a
variable of type `τ` to itself or to `τ`'s value, and an R00 variable to itself. -/
theorem rayTyped_freshSubst {Γ : SortCtx genSignature} {keep : Nat → Bool} {r : Term signature}
    (h : RayTyped genSignature L Γ r) :
    RayTyped genSignature L Γ (Term.subst (freshSubst keep Γ) r) := by
  rw [freshSubst_eq_freshSubstAt]
  exact rayTyped_freshSubst_at isValue_genValue h

/-- **A site ray under the fill's substitution came from a site ray of its sign and site**
(support; ledger S0.universe): a typed ray is a site ray or a plain pad, and a plain pad stays
plain. -/
theorem eq_siteRay_of_subst_freshSubst {Γ : SortCtx genSignature} {keep : Nat → Bool}
    {r : Term signature} (hr : RayTyped genSignature L Γ r) {b : Bool} {ℓ : StableSite}
    {u : Term signature}
    (h : Term.subst (freshSubst keep Γ) r = LocalisedStellar.siteRay b ℓ u) :
    ∃ u₀, r = LocalisedStellar.siteRay b ℓ u₀ ∧ u = Term.subst (freshSubst keep Γ) u₀ := by
  rw [freshSubst_eq_freshSubstAt] at h ⊢
  exact eq_siteRay_of_subst_freshSubst_at isValue_genValue hr h

/-- **`f°` is typed** (support; ledger S0.universe): each star under its own sort context. -/
theorem typed_freshNormal (ho : L.sortAt o = some B) (hT : Typed genSignature L f) :
    Typed genSignature L (freshNormal o B f) := by
  rw [freshNormal_eq_freshNormalAt]
  exact typed_freshNormal_at SortOracle.gen unitLike isValue_genValue ho hT

/-- **`f°` has the relation of `f`** (generated; ledger G1.D4, given S0.*; DT report §1.10,
l. 327: "Then R_{f°} = R_f"): for a typed `f` at a location where the output `o` has the type `B`.
(⇐) A closed sorted substitution of a star of `f` is one of its normal form, and it does not see
the replaced variables, whose one value it already gives them. (⇒) A closed sorted substitution
`σ` of a normal form, composed with the fill's substitution, is a closed sorted substitution of
the star of `f`: a replaced variable goes to its type's value, and a kept one has the same type in
both stars (`instance_ctx`). `arrowRel_freshNormal_iff_at` at the generated types. -/
theorem arrowRel_freshNormal_iff (ho : L.sortAt o = some B) (hT : Typed genSignature L f)
    {x y : Term signature} :
    ArrowRel genSignature L i o (freshNormal o B f) x y ↔ ArrowRel genSignature L i o f x y := by
  rw [freshNormal_eq_freshNormalAt]
  exact arrowRel_freshNormal_iff_at SortOracle.gen isValue_genValue
    (fun τ h => (oneValueSort_iff_unitLike τ).mpr h) ho hT

end Relation

/-! ## `f°` is R_c-shaped, determinate under the criterion, and `≃_c` to `f`, over a sort signature

In the order the review of #509 sets (item 6 (i)): the guards are kept
(`rayRef_freshNormal_plus_iff_at`), `f°` is typed (`typed_freshNormal_at`) and has the relation of
`f` (`arrowRel_freshNormal_iff_at`), above; here its shape, and under the criterion no fresh output
variable (`determinate_freshNormal_at`); the equivalence `f ≃_c f°` comes last. -/

section ArrowsAt

variable {S : SortSignature} {κ : Nat → Option (CaseSort S.Base)} {a b : Nat}
  {A B : CaseSort S.Base} {f : RawConstellation signature} {u : CaseSort S.Base → Bool}
  {d : CaseSort S.Base → Term signature}

/-- **`f°` has the arrow shape of `f`, over any sort signature** (support; ledger S0.sequent): its
site rays are `f`'s, of the same signs and sites. -/
theorem arrowShape_freshNormal_at (O : SortOracle S) (u : CaseSort S.Base → Bool)
    (d : CaseSort S.Base → Term signature) {L : Location S} {i o : StableSite}
    (hT : Typed S L f) (hf : ArrowShape i o f) :
    ArrowShape i o (freshNormalAt O u d o B f) where
  sign h := by
    obtain ⟨_, h₀⟩ := exists_rayRef_of_freshNormal_at O u d hT h
    exact hf.sign h₀
  input k hk := by
    obtain ⟨p, π, hp⟩ := hf.input k ((occurs_freshNormal_at O u d).mp hk)
    exact ⟨p, π, (rayRef_freshNormal_plus_iff_at O u d hT).mpr hp⟩
  output k hk := by
    obtain ⟨p, t, hp⟩ := hf.output k ((occurs_freshNormal_at O u d).mp hk)
    obtain ⟨t', ht'⟩ := rayRef_freshNormal_minus_at O u d (B := B) hp
    exact ⟨p, t', ht'⟩
  uniq h h' := by
    obtain ⟨_, h₀⟩ := exists_rayRef_of_freshNormal_at O u d hT h
    obtain ⟨_, h₀'⟩ := exists_rayRef_of_freshNormal_at O u d hT h'
    exact hf.uniq h₀ h₀'

/-- **`f°` is R_c-shaped, over any sort signature with a value `d s` of each sort** (generated;
ledger G1.D4, given S0.*; DT report §1.10, l. 324; the review of #490: "prove retained shape"):
typed (`typed_freshNormal_at`), of the arrow shape (`arrowShape_freshNormal_at`), with `f`'s guards
(`rayRef_freshNormal_plus_iff_at`), so `rcShaped_of_arrowShape` applies. `rcShaped_freshNormal` is
its instance at the generated types. -/
theorem rcShaped_freshNormal_at (O : SortOracle S) (u : CaseSort S.Base → Bool)
    (hd : ∀ s, IsValue S s (d s)) (ha : κ a = some A) (hb : κ b = some B)
    (hf : RcShaped κ (arrowPlacement a b) f) (hne : ∃ k, (f k).isSome) :
    RcShaped κ (arrowPlacement a b) (freshNormalAt O u d (rootSite 1) B f) := by
  have hT : Typed S (arrowLocation κ a b) f := hf.typed
  refine rcShaped_of_arrowShape ha hb
    (arrowShape_freshNormal_at O u d hT (arrowShape_of_rcShaped ha hb hf))
    (typed_freshNormal_at O u hd (arrowLocation_sortAt_output.trans hb) hT) ?_ ?_ ?_
  · obtain ⟨N, hN⟩ := hf.support
    exact ⟨N, fun k hk => hN k ((occurs_freshNormal_at O u d).mp hk)⟩
  · obtain ⟨k, hk⟩ := hne
    exact ⟨k, (occurs_freshNormal_at O u d).mpr hk⟩
  · intro k k' p p' π π' hkk h h'
    rw [rayRef_freshNormal_plus_iff_at O u d hT] at h h'
    have hk := RawConstellation.isSome_of_rayRef h
    have hk' := RawConstellation.isSome_of_rayRef h'
    exact hf.splits.disjoint k k' (rootSite 0)
      ((isAlternative_arrow_iff ha hb hf).mpr ⟨rfl, hk, k', Ne.symm hkk, hk'⟩)
      ((isAlternative_arrow_iff ha hb hf).mpr ⟨rfl, hk', k, hkk, hk⟩) hkk p p' π π' h h'

/-- **No fresh output variables: under the criterion `f°` is determinate, over any sort signature
with a value `d s` of each sort and a complete classifier** (generated; ledger G1.D4, given S0.*;
DT report §1.10, l. 324; TFa record 7230024791-corrected §2, "a non-determinate member is ≃_c to an
admissible arrow iff each of its fresh output variables has a one-value sort"; the review of #509,
item 6 (i)): a variable of a star of `f°` is one of the star of `f` that the fill kept. If it is not
in the input payload, it is in the output payload, so fresh, of a one-value sort by the criterion,
which the classifier accepts (`hc`); and the fill keeps no such variable, since the star's other
rays, its input and its pads, do not hold it. `determinate_freshNormal` is its instance at the
generated types. -/
theorem determinate_freshNormal_at (O : SortOracle S) (hd : ∀ s, IsValue S s (d s))
    (hc : ∀ τ, OneValueSort S τ → u τ = true) (ha : κ a = some A) (hb : κ b = some B)
    (hf : RcShaped κ (arrowPlacement a b) f)
    (hfresh : FreshOutputsOneValue S (arrowLocation κ a b) (rootSite 0) (rootSite 1) f) :
    Determinate (arrowLocation κ a b) (arrowPlacement a b)
      (freshNormalAt O u d (rootSite 1) B f) := by
  have hshape := arrowShape_of_rcShaped ha hb hf
  have hT : Typed S (arrowLocation κ a b) f := hf.typed
  have ho : (arrowLocation κ a b).sortAt (rootSite 1) = some B :=
    arrowLocation_sortAt_output.trans hb
  intro k s' hs' Γ' hΓ' x τ j hxτ hx
  rw [freshNormal_apply_at] at hs'
  obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.mp hs'
  obtain ⟨Γ, hΓ⟩ := hT k s hs
  have hk : Occurs f k := by
    unfold Occurs
    rw [hs]
    rfl
  -- the star's rays, by their positions
  have hsg : ∀ (p : Fin s.1) c ℓ t, s.2 p = LocalisedStellar.siteRay c ℓ t →
      (c = true ∧ ℓ = rootSite 0) ∨ (c = false ∧ ℓ = rootSite 1) := fun p c ℓ t h =>
    hshape.sign (k := k) (p := p.val) (u := t) (by rw [rayRef_eq_rayAt hs, starRayAt_val, h])
  have hun : ∀ (p p' : Fin s.1) c ℓ t t', s.2 p = LocalisedStellar.siteRay c ℓ t →
      s.2 p' = LocalisedStellar.siteRay c ℓ t' → p = p' := fun p p' c ℓ t t' h h' =>
    Fin.ext (hshape.uniq (k := k) (u := t) (u' := t')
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
  have hray := freshFillRay_eq_subst_at O u d ho hΓ j
  change (freshFillRayAt O u d (rootSite 1) B _ (s.2 j)).HasVar x at hx
  rw [hray] at hx
  obtain ⟨y, hy, hθy⟩ := exists_hasVar_of_hasVar_subst hx
  have hfix : freshSubstAt u d (fun z => decide (z ∈ keptVars (rootSite 1) s)) Γ y = .var y := by
    unfold freshSubstAt at hθy ⊢
    cases hΓy : Γ y with
    | none => rfl
    | some τ₀ =>
        rw [hΓy] at hθy
        change (if decide (y ∈ keptVars (rootSite 1) s) || !u τ₀ then Term.var y
          else d τ₀).HasVar x at hθy
        change (if decide (y ∈ keptVars (rootSite 1) s) || !u τ₀ then Term.var y
          else d τ₀) = .var y
        split at hθy
        · rename_i hcond
          rw [ite_eq_left hcond]
        · exact absurd hθy (Term.ground_iff_forall_not_hasVar.mp
            (ground_of_isValue (hd τ₀)) x)
  rw [hfix] at hθy
  obtain rfl : y = x := hθy
  by_cases hxπ : y ∈ π.varList
  · refine ⟨ji, rootSite 0, π, inputSite_arrow_iff.mpr rfl, ?_, Term.hasVar_of_mem_varList hxπ⟩
    change freshFillRayAt O u d (rootSite 1) B _ (s.2 ji) = _
    rw [hji, freshFillRay_plus_at]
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
            change RayTyped S _ Γ' (freshFillRayAt O u d (rootSite 1) B _ (s.2 j)) at hpad'
            rw [freshFillRay_of_not_isMinusRayAt_at O u d (isMinusRayAt_of_plain hpadj.1)]
              at hpad'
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
        have hτu : u τ₀ = true := hc τ₀ hone
        unfold freshSubstAt at hfix
        rw [hτ₀] at hfix
        change (if decide (y ∈ keptVars (rootSite 1) s) || !u τ₀ then Term.var y
          else d τ₀) = .var y at hfix
        have hcond : (decide (y ∈ keptVars (rootSite 1) s) || !u τ₀) = false := by
          rw [decide_eq_false hnotkept, hτu]
          rfl
        rw [hcond, ite_eq_right Bool.false_ne_true] at hfix
        have hg := ground_of_isValue (hd τ₀)
        rw [hfix] at hg
        exact hg
    · exact hnoR00 ℓ hℓ hτ₁
    · have hpad' := hΓ' j
      change RayTyped S _ Γ' (freshFillRayAt O u d (rootSite 1) B _ (s.2 j)) at hpad'
      rw [freshFillRay_of_not_isMinusRayAt_at O u d (isMinusRayAt_of_plain hpad.1)] at hpad'
      rcases hpad' with ⟨c, ℓ, t, he, -⟩ | hpad''
      · exact absurd (he ▸ hpad.1) LocalisedStellar.siteRay_not_plain
      · exact Option.some_ne_none τ ((hpad''.2.1 y hy).symm.trans hxτ).symm

/-- **Under the criterion `f°` is R_c-admissible, over any sort signature with a value `d s` of each
sort and a complete classifier** (generated; ledger G1.D4, given S0.*; DT report §1.10, l. 324,
"The admissible partner"): R_c-shaped (`rcShaped_freshNormal_at`) and determinate
(`determinate_freshNormal_at`). `rcAdmissible_freshNormal` is its instance at the generated
types. -/
theorem rcAdmissible_freshNormal_at (O : SortOracle S) (hd : ∀ s, IsValue S s (d s))
    (hc : ∀ τ, OneValueSort S τ → u τ = true) (ha : κ a = some A) (hb : κ b = some B)
    (hf : RcShaped κ (arrowPlacement a b) f) (hne : ∃ k, (f k).isSome)
    (hfresh : FreshOutputsOneValue S (arrowLocation κ a b) (rootSite 0) (rootSite 1) f) :
    RcAdmissible κ (arrowPlacement a b) (freshNormalAt O u d (rootSite 1) B f) :=
  { rcShaped_freshNormal_at O u hd ha hb hf hne with
    determinate := determinate_freshNormal_at O hd hc ha hb hf hfresh }

/-- **`f ≃_c f°`, over any sort signature with a value `d s` of each sort and a sound classifier**
(generated; ledger G1.D4, given S0.*; DT report §1.10, l. 327: "Then R_{f°} = R_f, so f ≃_c f° by
D1-b"): `f°` is R_c-shaped with the relation of `f` (`rcShaped_freshNormal_at`,
`arrowRel_freshNormal_iff_at`), and `≃_c` is equality of relations (`equivC_iff_arrowRel`, with the
oracle). The equivalence comes after the guards, the typing, the relation and the shape, as the
review of #509 asks (item 6 (i)). `equivC_freshNormal` is its instance at the generated types. -/
theorem equivC_freshNormal_at (O : SortOracle S) (hd : ∀ s, IsValue S s (d s))
    (hu : ∀ τ, u τ = true → OneValueSort S τ) (ha : κ a = some A) (hb : κ b = some B)
    (hf : RcShaped κ (arrowPlacement a b) f) (hne : ∃ k, (f k).isSome) :
    EquivC (arrowLocation κ a b) f (freshNormalAt O u d (rootSite 1) B f) := by
  have hne' : ∃ k, (freshNormalAt O u d (rootSite 1) B f k).isSome := by
    obtain ⟨k, hk⟩ := hne
    exact ⟨k, (occurs_freshNormal_at O u d).mpr hk⟩
  exact (equivC_iff_arrowRel O ha hb hf (rcShaped_freshNormal_at O u hd ha hb hf hne) hne
    hne').mpr fun x y =>
      (arrowRel_freshNormal_iff_at O hd hu (arrowLocation_sortAt_output.trans hb) hf.typed).symm

end ArrowsAt

/-! ### `f°` at the generated types

The base's statements, unchanged: the instances of the general forms above, with the generated
types' oracle `SortOracle.gen`, their classifier `unitLike`, sound and complete
(`oneValueSort_iff_unitLike`), and their values `genValue`. -/

section Arrows

variable {κ : Nat → Option (CaseSort genSignature.Base)} {a b : Nat}
  {A B : CaseSort genSignature.Base} {f : RawConstellation signature}

/-- **`f°` has the arrow shape of `f`** (support; ledger S0.sequent): its site rays are `f`'s, of
the same signs and sites. -/
theorem arrowShape_freshNormal {L : Location genSignature} {i o : StableSite}
    (hT : Typed genSignature L f) (hf : ArrowShape i o f) :
    ArrowShape i o (freshNormal o B f) := by
  rw [freshNormal_eq_freshNormalAt]
  exact arrowShape_freshNormal_at SortOracle.gen unitLike genValue hT hf

/-- **`f°` is R_c-shaped** (generated; ledger G1.D4, given S0.*; DT report §1.10, l. 324; the review
of #490: "prove retained shape"): typed (`typed_freshNormal`), of the arrow shape
(`arrowShape_freshNormal`), with `f`'s guards, so `rcShaped_of_arrowShape` applies;
`rcShaped_freshNormal_at` at the generated types. -/
theorem rcShaped_freshNormal (ha : κ a = some A) (hb : κ b = some B)
    (hf : RcShaped κ (arrowPlacement a b) f) (hne : ∃ k, (f k).isSome) :
    RcShaped κ (arrowPlacement a b) (freshNormal (rootSite 1) B f) := by
  rw [freshNormal_eq_freshNormalAt]
  exact rcShaped_freshNormal_at SortOracle.gen unitLike isValue_genValue ha hb hf hne

/-- **`f ≃_c f°`** (generated; ledger G1.D4, given S0.*; DT report §1.10, l. 327: "Then
R_{f°} = R_f, so f ≃_c f° by D1-b"): `f°` is R_c-shaped with the relation of `f`
(`rcShaped_freshNormal`, `arrowRel_freshNormal_iff`), and `≃_c` is equality of relations
(`equivC_iff_arrowRel`); `equivC_freshNormal_at` at the generated types. -/
theorem equivC_freshNormal (ha : κ a = some A) (hb : κ b = some B)
    (hf : RcShaped κ (arrowPlacement a b) f) (hne : ∃ k, (f k).isSome) :
    EquivC (arrowLocation κ a b) f (freshNormal (rootSite 1) B f) := by
  rw [freshNormal_eq_freshNormalAt]
  exact equivC_freshNormal_at SortOracle.gen isValue_genValue
    (fun τ h => (oneValueSort_iff_unitLike τ).mpr h) ha hb hf hne

/-- **Under the criterion `f°` is determinate** (generated; ledger G1.D4, given S0.*; DT report
§1.10, l. 324; TFa record 7230024791-corrected §2, "a non-determinate member is ≃_c to an
admissible arrow iff each of its fresh output variables has a one-value sort"): a variable of a
star of `f°` is one of the star of `f` that the fill kept. If it is not in the input payload, it is
in the output payload, so fresh, of a one-value type by the criterion, so unit-like; and the fill
keeps no such variable, since the star's other rays, its input and its pads, do not hold it.
`determinate_freshNormal_at` at the generated types. -/
theorem determinate_freshNormal (ha : κ a = some A) (hb : κ b = some B)
    (hf : RcShaped κ (arrowPlacement a b) f)
    (hfresh : FreshOutputsOneValue genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) f) :
    Determinate (arrowLocation κ a b) (arrowPlacement a b) (freshNormal (rootSite 1) B f) := by
  rw [freshNormal_eq_freshNormalAt]
  exact determinate_freshNormal_at SortOracle.gen isValue_genValue
    (fun τ h => (oneValueSort_iff_unitLike τ).mp h) ha hb hf hfresh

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
