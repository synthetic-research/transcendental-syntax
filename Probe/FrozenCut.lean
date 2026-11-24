import Probe.TreeExecutionFreeze
import Probe.Bracketing
import Experiments.LocalisedStellar.Cut
import Experiments.LocalisedStellar.BalancedCompleteness

/-!
# Probe (research only, #58 C3): the frozen cut, first checks

The frozen cut executes the model's cut configuration and then freezes the consumed sites (track
C's `freeze`). First checks of it as a composition operation, on the library's polarised cut wiring.

- **Presentations** (`freeze_equiv`): freezing respects presentation equivalence.
- **The exhibited counterexample** (`frozen_naive_cut_mem`): the cut of `naive_cut_fails`, frozen
  at its consumed sites, lies in `⟦⊢ Xᵢ^⊥⟧ᵒ`. It is the star `[p, −(0, ε)(X)]` with `p` plain: an
  inert plain ray beside `−ℓ(X)` keeps it a member (`orthogonal_addPlain`, from the library's
  `orthogonal_addRay_of_tree`).
- **Conservativity** (`frozen_cut_conservative`): freezing at any sites apart from the conclusion's
  changes nothing in the executed cut of two MIX-free derivations, since it is located at the
  conclusion's sites (`freeze_eq_self`).
- **The strict identity law fails** (`frozen_identity_fails`): the right premise of
  `naive_cut_fails` is the identity of `Xᵢ^⊥`, and its frozen cut with `∅` has a star, so it is not
  a presentation of `∅`, whatever sites are frozen.

`hMGU` is an explicit hypothesis wherever the execution is used. Scope: the localised stellar model
of `Experiments/LocalisedStellar`, unchanged.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar.FrozenCutChecks

open SourceStellar LocalisedStellar ProofLikeStructure
open LocalisedStellar.TreeExecution

/-! ## Freezing and presentations -/


theorem freezeRay_rename (L₁ : StableSite → Prop) (ρ : Nat → Nat) (t : Term signature) :
    Term.rename ρ (freezeRay L₁ t) = freezeRay L₁ (Term.rename ρ t) := by
  by_cases h : HasSelectedColour (siteColours L₁) t
  · rw [freezeRay_of_sel h, freezeRay_of_sel (by simpa [hasSelectedColour_rename] using h)]
    exact (Term.underlying_rename _ _).symm
  · rw [freezeRay_of_not h, freezeRay_of_not (by simpa [hasSelectedColour_rename] using h)]

theorem get_mapRays (f : Term signature → Term signature) (x : Option (RawStar signature))
    (h : x.isSome) (h' : (x.map (RawStar.mapRays f)).isSome) :
    (x.map (RawStar.mapRays f)).get h' = RawStar.mapRays f (x.get h) := by
  cases x with
  | none => exact absurd h (by simp)
  | some s => rfl

theorem starAt_mapRays (f : Term signature → Term signature) (Φ : RawConstellation signature)
    (o : (Φ.mapRays f).Occurrence) (h : (Φ o.val).isSome) :
    (Φ.mapRays f).starAt o = RawStar.mapRays f (Φ.starAt ⟨o.val, h⟩) :=
  get_mapRays f (Φ o.val) h o.property

/-- **Freezing respects presentations.** -/
noncomputable def freeze_equiv (L₁ : StableSite → Prop) {Φ Φ' : RawConstellation signature}
    (e : Φ.PresentationEquiv Φ') : (freeze L₁ Φ).PresentationEquiv (freeze L₁ Φ') where
  occurrence :=
    { forward := fun o => ⟨(e.occurrence.forward ⟨o.val, (isSome_mapRays _ Φ _) ▸ o.property⟩).val,
        (isSome_mapRays _ Φ' _).symm ▸ (e.occurrence.forward _).property⟩
      backward := fun o =>
        ⟨(e.occurrence.backward ⟨o.val, (isSome_mapRays _ Φ' _) ▸ o.property⟩).val,
        (isSome_mapRays _ Φ _).symm ▸ (e.occurrence.backward _).property⟩
      leftInv := fun o => by
        apply Subtype.ext
        simp [e.occurrence.leftInv]
      rightInv := fun o => by
        apply Subtype.ext
        simp [e.occurrence.rightInv] }
  star := fun o => by
    have h : (Φ o.val).isSome := (isSome_mapRays _ Φ _) ▸ o.property
    let v := e.star ⟨o.val, h⟩
    have h1 := starAt_mapRays (freezeRay L₁) Φ o h
    have h2 := starAt_mapRays (freezeRay L₁) Φ'
      ⟨(e.occurrence.forward ⟨o.val, h⟩).val, (isSome_mapRays _ Φ' _).symm ▸
        (e.occurrence.forward ⟨o.val, h⟩).property⟩ (e.occurrence.forward ⟨o.val, h⟩).property
    refine (RawStar.VariantMap.ofEq h1).trans
      ((?_ : RawStar.VariantMap _ _).trans (RawStar.VariantMap.ofEq h2.symm))
    exact ⟨v.rays, v.permutation, fun i => by
      show Term.rename v.permutation.forward (freezeRay L₁ _) = freezeRay L₁ _
      rw [freezeRay_rename, v.maps i]⟩

/-! ## The counterexample of `naive_cut_fails`, frozen -/

/-- The consumed sites of the cut: the leaf of `A = Xᵢ^⊥` at `(1, ε)` and of `A^⊥` at `(2, ε)`. -/
abbrev consumed : StableSite → Prop := fun ℓ => ℓ = .address (1, []) ∨ ℓ = .address (2, [])

theorem addRay_oneRay_eq (ℓ : StableSite) (p : Term signature) :
    addRay (oneRay false ℓ X) 0 p = RawConstellation.ofList [binaryStar (siteRay false ℓ X) p] := by
  funext j
  unfold addRay
  by_cases hj : j = 0
  · subst hj
    simp only [↓reduceIte]
    show (some (unaryStar (siteRay false ℓ X))).map _ = some _
    simp only [Option.map_some, unaryStar, binaryStar, Option.some.injEq]
    congr 1
    funext i
    by_cases hi : i.val = 0
    · simp [hi]
    · simp [hi, show ¬ i.val < 1 by omega]
  · simp only [hj, ↓reduceIte]
    show ([unaryStar _] : List (RawStar signature))[j]? =
      ([binaryStar _ _] : List (RawStar signature))[j]?
    rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]

/-- **An inert plain ray beside `−ℓ(X)` keeps it a member of `⟦Xᵢ^⊥⟧`.** -/
theorem orthogonal_addPlain (i : Nat) (u : SequentVertex) {p : Term signature} (hp : PlainTerm p)
    {T : RawConstellation signature} (hT : tests (.negAtom i) u T) :
    Orthogonal (formulaSites (.negAtom i) u) (addRay (oneRay false (.address u) X) 0 p) T := by
  have hM : interp (.negAtom i) u (oneRay false (.address u) X) :=
    oneRay_test (ℓ := .address u) (i := i) plainTerm_X (unifiable_X _)
  obtain ⟨hac, hreach⟩ := member_test_tree (.negAtom i) u hT hM
  exact orthogonal_addRay_of_tree (hT.2 _ hM) hac hreach
    (fun _ _ _ => not_dual_plain_left hp) (.inr hp)

/-- The frozen result of the counterexample, as a list of stars. -/
theorem freeze_pair :
    freeze consumed (ofPairs [((true, .address (1, [])), (false, .address (0, [])))]) =
      RawConstellation.ofList [binaryStar (Term.underlying (siteRay true (.address (1, [])) X))
        (siteRay false (.address (0, [])) X)] := by
  unfold freeze ofPairs
  rw [RawConstellation.mapRays_ofList]
  show RawConstellation.ofList [RawStar.mapRays _ (binaryStar _ _)] = _
  rw [mapRays_binaryStar]
  have h1 : freezeRay consumed (siteRay true (.address (1, [])) X) =
      Term.underlying (siteRay true (.address (1, [])) X) :=
    freezeRay_of_sel ((hasSelectedColour_siteRay plainTerm_X).mpr (.inl rfl))
  have h2 : freezeRay consumed (siteRay false (.address (0, [])) X) =
      siteRay false (.address (0, [])) X :=
    freezeRay_of_not fun h => by
      rcases (hasSelectedColour_siteRay plainTerm_X).mp h with h | h <;>
        exact absurd (StableSite.address.inj h) (by decide)
  show RawConstellation.ofList
    [binaryStar (freezeRay consumed (siteRay true (.address (1, [])) X))
      (freezeRay consumed (siteRay false (.address (0, [])) X))] = _
  rw [h1, h2]

/-- **The frozen star lies in `⟦⊢ Xᵢ^⊥⟧ᵒ`.** -/
theorem frozen_star_mem (i : Nat) :
    sequent [.negAtom i]
      (freeze consumed (ofPairs [((true, .address (1, [])), (false, .address (0, [])))])) := by
  have hp : PlainTerm (Term.underlying (siteRay true (.address (1, [])) X)) :=
    PlainTerm.underlying_is_plain _
  -- The two presentations of the frozen star.
  have e : (freeze consumed
      (ofPairs [((true, .address (1, [])), (false, .address (0, [])))])).PresentationEquiv
      (addRay (oneRay false (.address (0, [])) X) 0
        (Term.underlying (siteRay true (.address (1, [])) X))) := by
    rw [freeze_pair, addRay_oneRay_eq]
    exact ofList_moveToEnd [] [] (binaryStar_swap _ _)
  -- Its universe.
  have hU : Universe (formulaSites (.negAtom i) (0, []))
      (freeze consumed (ofPairs [((true, .address (1, [])), (false, .address (0, [])))])) := by
    refine freeze_universe (supportBelow_ofPairs _) ?_ ?_
    · rintro ⟨a, a'⟩ ⟨b, b'⟩ v w hv hw hd
      obtain ⟨-, x, hx, rfl⟩ := rayRef_ofPairs_lt hv
      obtain ⟨-, y, hy, rfl⟩ := rayRef_ofPairs_lt hw
      obtain ⟨hsign, hsite, -⟩ := (dual_siteRay_iff plainTerm_X plainTerm_X).mp hd
      have hx' : x = (true, StableSite.address (1, [])) ∨
          x = (false, StableSite.address (0, [])) := by
        have := List.mem_of_getElem? hx
        simpa [pairEnds] using this
      have hy' : y = (true, StableSite.address (1, [])) ∨
          y = (false, StableSite.address (0, [])) := by
        have := List.mem_of_getElem? hy
        simpa [pairEnds] using this
      rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl
      · exact absurd hsign (by decide)
      · exact absurd (StableSite.address.inj hsite) (by decide)
      · exact absurd (StableSite.address.inj hsite) (by decide)
      · exact absurd hsign (by decide)
    · intro k p x hx
      obtain ⟨hp', y, hy, rfl⟩ := rayRef_ofPairs_lt hx
      refine .inl ⟨y.1, y.2, X, ?_, plainTerm_X, rfl⟩
      have hy' : y = (true, StableSite.address (1, [])) ∨
          y = (false, StableSite.address (0, [])) := by
        have := List.mem_of_getElem? hy
        simpa [pairEnds] using this
      rcases hy' with rfl | rfl
      · exact .inl (.inl rfl)
      · exact .inr rfl
  have hmem : interp (.negAtom i) (0, [])
      (freeze consumed (ofPairs [((true, .address (1, [])), (false, .address (0, [])))])) := by
    rw [← neg_neg_interp (.negAtom i) (0, [])]
    refine ⟨hU, fun T hT => ?_⟩
    exact ((orthogonal_addPlain i (0, []) hp hT).of_equiv
      (e.symm.disjointUnion (.refl T)) fun _ h => h).symm
  have hs := LocalisedStellar.BlockFacts.placed_singleton (.negAtom i) (0, [])
  show placed [(.negAtom i, (0, []))] _
  rw [hs]
  exact hmem

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **The cut of `naive_cut_fails`, frozen at its consumed sites, lies in `⟦⊢ Xᵢ^⊥⟧ᵒ`.** -/
theorem frozen_naive_cut_mem (i : Nat) :
    sequent [.negAtom i] (freeze consumed (rayInjectiveExecutionRaw hMGU
      (compose (emptyConstellation signature) (oneCutWiring (.negAtom i) 1 2)
        (oneLinkingVehicle ((Derivation.ax i).links (cutRight [] [.negAtom i] (.negAtom i)))))
      selectStable)) := by
  let w : SignedSite := (true, .address (1, []))
  let x : SignedSite := (false, .address (2, []))
  let z : SignedSite := (false, .address (0, []))
  have hK : oneCutWiring (.negAtom i) 1 2 = ofPairs [(w, x)] :=
    oneCutWiring_negAtom i 1 2 (by decide)
  have hW : oneLinkingVehicle ((Derivation.ax i).links (cutRight [] [.negAtom i] (.negAtom i))) =
      ofPairs [(siteOpposite x, z)] := by
    rw [oneLinkingVehicle_eq_ofPairs]
    rfl
  rw [hK, hW]
  have e₀ : (compose (emptyConstellation signature) (ofPairs [(w, x)])
      (ofPairs [(siteOpposite x, z)])).PresentationEquiv (ofPairs (twoStar w x z)) :=
    (((RawConstellation.disjointUnion_empty_left _).disjointUnion
      (RawConstellation.PresentationEquiv.refl _))).trans (ofPairsAppend [(w, x)] _).symm
  obtain ⟨a⟩ := rayInjectiveExecutionRaw_presentationEquiv hMGU (A := selectStable) e₀
  obtain ⟨b⟩ := twoStar_execution (w := w) (x := x) (z := z) (by decide) (by decide) hMGU
  exact sequent_of_equiv (frozen_star_mem i) (freeze_equiv consumed (a.trans b).symm)

/-! ## Conservativity, and the strict identity law -/

/-- **Freezing does nothing to a constellation located apart from the frozen sites.** -/
theorem freeze_eq_self {L₁ L : StableSite → Prop} (hap : Apart L₁ L)
    {Φ : RawConstellation signature} (h : Located L Φ) : freeze L₁ Φ = Φ :=
  TreeExecution.mapRays_eq_self fun i p x hx => freezeRay_of_not fun hs => by
    rcases h i p x hx with ⟨b, ℓ, t, hℓ, ht, he⟩ | hp
    · rw [he] at hs
      exact hap ℓ ((hasSelectedColour_siteRay ht).mp hs) hℓ
    · exact PlainTerm.not_hasSelectedColour hp hs

section Laws

variable {Γ Δ : List Formula} {A : Formula}
variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **Conservativity, derivations.** At any sites apart from the conclusion's, freezing changes
nothing in the executed cut of two MIX-free derivations. -/
theorem frozen_cut_conservative {L₁ : StableSite → Prop}
    (hap : Apart L₁ (placedSites (rootPlacement (Γ ++ Δ) 0)))
    (d' : Derivation (A :: Γ)) (hm' : d'.MixFree)
    (d : Derivation (A.dual :: Δ)) (hm : d.MixFree) :
    freeze L₁ (rayInjectiveExecutionRaw hMGU
      (compose (oneLinkingVehicle (d'.links (cutLeft Γ Δ A)))
        (oneCutWiring A (Γ.length + Δ.length) (Γ.length + Δ.length + 1))
        (oneLinkingVehicle (d.links (cutRight Γ Δ A)))) selectStable) =
      rayInjectiveExecutionRaw hMGU
      (compose (oneLinkingVehicle (d'.links (cutLeft Γ Δ A)))
        (oneCutWiring A (Γ.length + Δ.length) (Γ.length + Δ.length + 1))
        (oneLinkingVehicle (d.links (cutRight Γ Δ A)))) selectStable :=
  freeze_eq_self hap (cut_mem_sequent hMGU d' hm' d hm).1.2

/-- **Conservativity, proof nets.** The same for the executed cut of two MLL proof nets. -/
theorem frozen_cut_conservative_nets {L₁ : StableSite → Prop}
    (hap : Apart L₁ (placedSites (rootPlacement (Γ ++ Δ) 0))) {K₁ K₂ : Links}
    (hL₁ : IsLinking (A :: Γ) K₁) (hd₁ : JoinsDual (A :: Γ) K₁)
    (hc₁ : (structureOf (A :: Γ) K₁).CorrectMLL = true)
    (hL₂ : IsLinking (A.dual :: Δ) K₂) (hd₂ : JoinsDual (A.dual :: Δ) K₂)
    (hc₂ : (structureOf (A.dual :: Δ) K₂).CorrectMLL = true) :
    freeze L₁ (rayInjectiveExecutionRaw hMGU
      (compose (oneLinkingVehicle (moveLeft Γ Δ (orient (A :: Γ) K₁)))
        (oneCutWiring A (Γ.length + Δ.length) (Γ.length + Δ.length + 1))
        (oneLinkingVehicle (moveRight Γ Δ (orient (A.dual :: Δ) K₂)))) selectStable) =
      rayInjectiveExecutionRaw hMGU
      (compose (oneLinkingVehicle (moveLeft Γ Δ (orient (A :: Γ) K₁)))
        (oneCutWiring A (Γ.length + Δ.length) (Γ.length + Δ.length + 1))
        (oneLinkingVehicle (moveRight Γ Δ (orient (A.dual :: Δ) K₂)))) selectStable :=
  freeze_eq_self hap (cut_mem_sequent_nets hMGU hL₁ hd₁ hc₁ hL₂ hd₂ hc₂).1.2

/-- **The strict identity law fails for the frozen cut**, whatever sites are frozen: cutting
`∅ ∈ ⟦⊢ Xᵢ^⊥⟧ᵒ` against the axiom's vehicle `⊢ Xᵢ, Xᵢ^⊥` (the identity of `Xᵢ^⊥`) gives a
constellation with a star. -/
theorem frozen_identity_fails (L₁ : StableSite → Prop) (i : Nat) :
    ¬ (freeze L₁ (rayInjectiveExecutionRaw hMGU
        (compose (emptyConstellation signature) (oneCutWiring (.negAtom i) 1 2)
          (oneLinkingVehicle ((Derivation.ax i).links (cutRight [] [.negAtom i] (.negAtom i)))))
        selectStable)).PresentationEquivalent (emptyConstellation signature) := by
  let w : SignedSite := (true, .address (1, []))
  let x : SignedSite := (false, .address (2, []))
  let z : SignedSite := (false, .address (0, []))
  have hK : oneCutWiring (.negAtom i) 1 2 = ofPairs [(w, x)] :=
    oneCutWiring_negAtom i 1 2 (by decide)
  have hW : oneLinkingVehicle ((Derivation.ax i).links (cutRight [] [.negAtom i] (.negAtom i))) =
      ofPairs [(siteOpposite x, z)] := by
    rw [oneLinkingVehicle_eq_ofPairs]
    rfl
  rw [hK, hW]
  have e₀ : (compose (emptyConstellation signature) (ofPairs [(w, x)])
      (ofPairs [(siteOpposite x, z)])).PresentationEquiv (ofPairs (twoStar w x z)) :=
    (((RawConstellation.disjointUnion_empty_left _).disjointUnion
      (RawConstellation.PresentationEquiv.refl _))).trans (ofPairsAppend [(w, x)] _).symm
  obtain ⟨a⟩ := rayInjectiveExecutionRaw_presentationEquiv hMGU (A := selectStable) e₀
  obtain ⟨b⟩ := twoStar_execution (w := w) (x := x) (z := z) (by decide) (by decide) hMGU
  rintro ⟨c⟩
  -- The execution has a star, and so has its freezing.
  have hocc : (ofPairs [(w, z)] 0).isSome := rfl
  let o := (a.trans b).symm.occurrence.forward ⟨0, hocc⟩
  have hfr : ((freeze L₁ (rayInjectiveExecutionRaw hMGU (compose (emptyConstellation signature)
      (ofPairs [(w, x)]) (ofPairs [(siteOpposite x, z)])) selectStable)) o.val).isSome := by
    rw [freeze, isSome_mapRays]
    exact o.property
  exact absurd (c.occurrence.forward ⟨o.val, hfr⟩).property (by simp [emptyConstellation])

end Laws

end TranscendentalSyntax.MLL.LocalisedStellar.FrozenCutChecks
