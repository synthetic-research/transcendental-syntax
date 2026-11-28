import Probe.R00BridgeBasics
import Probe.R00BridgeTransport

/-!
# Research probe (#58, C3): the bridge from `Fam_×(M)` to R00's `C`, unconditionally

**Never merged into main.** Part of the probe of review 29 on the comonoid morphisms and products of
R00, branch `research/c3-r00-products`.

Agent L4's abstract results on `Fam_×(M)` (`Probe/FamM.lean`, `Probe/FamMCarrable.lean`,
`Probe/FamMZero.lean`, untouched) carried to R00's category `C` through K3. The statements are those
fixed in `Probe/R00BridgeStatements.lean`. The proofs are in `Probe/R00BridgeBasics.lean` (the
identification and essential surjectivity) and `Probe/R00BridgeTransport.lean` (the transports, given
the basics). Here each transported theorem is instantiated with the basics, suffixed `_R00`.

The stages are the reusable objects (`IsReusable`), which are all the objects of `C`
(`everyObjectReusable`), and every one is isomorphic to a `famObj` (`reusableIsoFamObj`). So each
statement covers every object, not only the `famObj`.

**Not transported** (see `Probe/R00BridgeStatements.lean`, the section on non-transports):
- F3.6 in `C⁰` (`carrableZero_indexDotX`) and F3.8 (`sections_of_carrableZero`) need an adjoined `0`.
  R00's `C` has none, and none is invented here. The weaker statement that does transport is
  `indexDotX_pullback_or_noCone_R00`.
- `C⁺`'s formal terminal object: `C` has no terminal object (Theorem T, `noTerminal_negPar`).

The labels: [Lean research] for every declaration here.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar.ProbeR00

open SourceStellar

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **Carrability transfers through K3**: a `famK3F f` is carrable in `C` exactly when L4's
`homOfFamHom f` is carrable in `Fam_×(M)`. -/
theorem carrable_transfer_R00 : CarrableTransferStatement hMGU :=
  carrableTransfer_of hMGU homFamHom_bijection homFamHom_functor ctxOfList_spec
    (reusableIsoFamObj hMGU)

/-- **F3.4, from L4's `carrable_iff_injective_X`**: `famK3F (φ, t)` is carrable in `C` exactly when
`φ` is injective and every `t_k` is `x`. -/
theorem carrable_iff_injective_X_R00 : CarrableIffInjectiveXStatement hMGU :=
  carrableIffInjectiveX_of hMGU mIffInM homFamHom_bijection homFamHom_functor ctxOfList_spec
    (reusableIsoFamObj hMGU)

/-- **F3.4, from L4's `carrable_iff_projection`**: a map of `C` is carrable exactly when it is
isomorphic over its codomain to a product projection `π₁ : Γ ⅋ B → Γ`, or is an isomorphism. -/
theorem carrable_iff_projection_R00 : CarrableIffProjectionStatement hMGU :=
  carrableIffProjection_of hMGU mIffInM homFamHom_bijection homFamHom_functor ctxOfList_spec
    (reusableIsoFamObj hMGU)

/-- **F3.4, from L4's `sliceCarrable_iff_projection`**: the same in every slice of `C`. -/
theorem sliceCarrable_iff_projection_R00 : SliceCarrableIffProjectionStatement hMGU :=
  sliceCarrableIffProjection_of hMGU mIffInM homFamHom_bijection homFamHom_functor ctxOfList_spec
    (reusableIsoFamObj hMGU)

/-- **F3.7, from L4's `not_carrable_of_ground`**: a `famK3F f` with a ground term is not carrable. -/
theorem not_carrable_of_ground_R00 : NotCarrableOfGroundStatement hMGU :=
  notCarrableOfGround_of hMGU mIffInM homFamHom_bijection homFamHom_functor ctxOfList_spec
    (reusableIsoFamObj hMGU)

/-- **F3.7, from L4's `no_weak_pullback_of_ground`**: along the ground `σ`, no cone of `C` is a weak
pullback for the stage `Y₀`. -/
theorem no_weak_pullback_of_ground_R00 : NoWeakPullbackOfGroundStatement hMGU :=
  noWeakPullbackOfGround_of hMGU mIffInM homFamHom_bijection homFamHom_functor
    (reusableIsoFamObj hMGU) (everyObjectReusable hMGU) famGroundSigma_matches

/-- **F3.6, from L4's `not_carrable_indexDotX`**: `(indexTerm i)·x : Y_e → Y_i` is not carrable in
`C`. -/
theorem not_carrable_indexDotX_R00 : NotCarrableIndexDotXStatement hMGU :=
  notCarrableIndexDotX_of hMGU mIffInM homFamHom_bijection homFamHom_functor ctxOfList_spec
    (reusableIsoFamObj hMGU)

/-- **F3.6, the part that transports** (from L4's `carrableZero_indexDotX` and `carrableZero_iff`,
read in `C` with no `0`): along each `σ`, `(indexTerm i)·x` has no cone at all, or has a pullback. -/
theorem indexDotX_pullback_or_noCone_R00 : IndexDotXPullbackOrNoConeStatement hMGU :=
  indexDotXPullbackOrNoCone_of hMGU mIffInM homFamHom_bijection homFamHom_functor ctxOfList_spec
    (reusableIsoFamObj hMGU)

end TranscendentalSyntax.MLL.LocalisedStellar.ProbeR00
