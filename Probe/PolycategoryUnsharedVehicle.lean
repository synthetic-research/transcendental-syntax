import Probe.PolycategoryErasedCut
import Probe.ResidualProjection

/-!
# Probe (research only, #58 C3): two admissible inhabitants that are not definable (P9 d′)

Track P, stage P9 (d′), a second example, for the note on observations. Every result is [Lean].

`unshared u v` is the axiom star with its variable unshared: `[+u(X), −v(Y)]`, two bare variables
and no plain ray. For every `i`, over `⊢ Xᵢ, Xᵢ^⊥` (with `Xᵢ` at `u`, `Xᵢ^⊥` at `v`, apart):
- it is a member (`unshared_mem`, for all atoms `i`, `j`, by the gluing theorem of
  `LocalisedStellar.Atoms`: the two payloads share no variable, so the two links are solved
  separately), and an admissible arrow (`unshared_isAdmissibleArrow`);
- it is not wire-shaped (`unshared_not_wireShaped`), so not definable, and neither is anything
  equal to it up to `~ps` (`unshared_plainSite_not_definable`);
- it differs from the axiom vehicle even after erasing the plain rays
  (`unshared_not_sameErased_wire`).
So the padded vehicle of `Probe/PolycategoryPaddedVehicle.lean` is not the only obstruction to
definability: VariablePairing fails here for a reason that plain rays do not account for.

Track A's `closedTwoRay u v i`, `[+u(X), −v(i·r)]`, a member of `⊢ Xᵢ, Xᵢ^⊥` whose second payload is
not a variable, is an admissible arrow there (`closedTwoRay_isAdmissibleArrow`, from
`sameP_not_kerNorm_frozen`) and not wire-shaped (`closedTwoRay_not_wireShaped`), so not definable
(`closedTwoRay_not_definable`): VariablePairing fails in its other two ingredients, the bare payload
and the sharing of a variable between two rays of opposite signs.

Whether an orthogonality to arbitrary tests separates these from the definable vehicles is not
settled in this file; see the note.

Scope: the localised stellar model of `Experiments/LocalisedStellar`, unchanged; MLL without units.
No `hMGU`.
-/

namespace TranscendentalSyntax.MLL.ProbeMultiplicative

open SourceStellar LocalisedStellar
open LocalisedStellar.FrozenCutRelocation (PlainSiteEquivalent)
open ProbeDerivations (WireShaped)
open ProbeFrozenCut (AdmissibleAt HasSiteRay)
open ProbeResidual (erasePlain admissibleAt_atom_of admissibleAt_negAtom_of
  hasSiteRay_ofList_listStar ne_of_placedApart)

section Unshared

variable {u v : SequentVertex} {i j : Nat}

/-- **The axiom star with its variable unshared**, `[+u(X), −v(Y)]`. -/
abbrev unshared (u v : SequentVertex) : RawConstellation signature :=
  twoRay true (.address u) X false (.address v) (.var 1)

/-- **It is a member of `⊢ Xᵢ, Xⱼ^⊥`**, for all `i` and `j`: by the gluing theorem, as the two
payloads share no variable. -/
theorem unshared_mem (huv : u ≠ v) (i j : Nat) :
    placed [(.atom i, u), (.negAtom j, v)] (unshared u v) := by
  have hne : StableSite.address u ≠ .address v := fun e => huv (StableSite.address.inj e)
  have hN : (unshared u v).SupportBelow 1 := fun n hn => by
    have := RawConstellation.ofList_isSome_iff.mp hn
    simp at this
    omega
  refine ⟨⟨RawConstellation.linearConstellations_of_noLink (fun a b x y hx hy => ?_) hN,
    fun k p x hx => ?_⟩, ?_⟩
  · obtain ⟨-, (⟨-, rfl⟩ | ⟨-, rfl⟩)⟩ := twoRay_rayRef hx <;>
      obtain ⟨-, (⟨-, rfl⟩ | ⟨-, rfl⟩)⟩ := twoRay_rayRef hy
    all_goals
      exact twoRay_not_dual (c₁ := true) (c₂ := false) hne plainTerm_X (PlainTerm.var 1)
        (by first | exact .inl rfl | exact .inr rfl) (by first | exact .inl rfl | exact .inr rfl)
  · obtain ⟨-, (⟨-, rfl⟩ | ⟨-, rfl⟩)⟩ := twoRay_rayRef hx
    · exact .inl ⟨_, _, _, placedSites_of_sitesUnion (j := j) _ (.inl rfl), plainTerm_X, rfl⟩
    · exact .inl ⟨_, _, _, placedSites_of_sitesUnion (i := i) _ (.inr rfl), PlainTerm.var 1, rfl⟩
  · rintro _ ⟨a, _, ha, ⟨b, _, hb, rfl, rfl⟩, rfl⟩
    obtain ⟨t, ra, hA, -⟩ := test_side ha
    obtain ⟨s, rb, hB, hBne, -⟩ := member_side_neg_neg hb
    have hg := gluing_universe_singleClass (c₁ := true) (c₂ := false) (w₁ := X)
      (w₂ := .var 1) (α := Term.var) (μ := fun x => if x = 0 then t else s) (β := Term.var) hA hB
      hBne hne plainTerm_X (PlainTerm.var 1) ha.1.1.1.choose_spec hb.1.1.1.choose_spec
      ⟨by rw [Term.subst_var]; rfl, by rw [Term.subst_var]; rfl⟩
    exact (show Orthogonal (fun ℓ => ℓ = .address u ∨ ℓ = .address v) a
      ((unshared u v).disjointUnion b) from hg).of_equiv
        (axiomEquiv a b (unshared u v)).symm placedSites_of_sitesUnion

/-- **The unshared star, as a list star.** -/
theorem unshared_eq_ofList (u v : SequentVertex) :
    unshared u v = RawConstellation.ofList [listStar [siteRay true (.address u) X,
      siteRay false (.address v) (.var 1)]] := by
  rw [listStar_pair]

/-- **It is an admissible arrow over the placement of `Xᵢ` and `Xᵢ^⊥`.** -/
theorem unshared_isAdmissibleArrow
    (hΘ : PlacedApart [(Formula.atom i, u), (Formula.negAtom i, v)]) :
    IsAdmissibleArrow [(.atom i, u), (.negAtom i, v)] (unshared u v) := by
  have huv : u ≠ v := ne_of_placedApart hΘ
  have hne : StableSite.address u ≠ .address v := fun e => huv (StableSite.address.inj e)
  refine ⟨⟨hΘ, unshared_mem huv i i⟩, fun c hc => ?_⟩
  rcases List.mem_cons.mp hc with rfl | hc
  · refine admissibleAt_atom_of fun s => ?_
    rw [unshared_eq_ofList, hasSiteRay_ofList_listStar]
    constructor
    · rintro ⟨t, ht⟩
      rcases List.mem_cons.mp ht with ht | ht
      · exact (siteRay_inj ht).1
      · rw [List.mem_singleton] at ht
        exact absurd (siteRay_inj ht).2.1 hne
    · rintro rfl
      exact ⟨X, List.mem_cons_self⟩
  · rw [List.mem_singleton.mp hc]
    refine admissibleAt_negAtom_of fun s => ?_
    rw [unshared_eq_ofList, hasSiteRay_ofList_listStar]
    constructor
    · rintro ⟨t, ht⟩
      rcases List.mem_cons.mp ht with ht | ht
      · exact absurd (siteRay_inj ht).2.1.symm hne
      · rw [List.mem_singleton] at ht
        exact (siteRay_inj ht).1
    · rintro rfl
      exact ⟨.var 1, List.mem_cons_of_mem _ (List.mem_singleton_self _)⟩

/-- **It is not wire-shaped**: its two payloads are two different variables. -/
theorem unshared_not_wireShaped : ¬ WireShaped (unshared u v) := by
  intro h
  obtain ⟨b, ℓ, ℓ', x, hs⟩ := h 0 _ rfl
  have hl : siteRay true (.address u) X = siteRay b ℓ (.var x) ∧
      siteRay false (.address v) (.var 1) = siteRay (!b) ℓ' (.var x) := by
    have := congrArg (fun s : RawStar signature => List.ofFn s.2) hs
    simpa [binaryStar, List.ofFn_succ] using this
  obtain ⟨-, -, e₀⟩ := siteRay_inj hl.1
  obtain ⟨-, -, e₁⟩ := siteRay_inj hl.2
  have h₀ : x = 0 := by injection e₀ with h; exact h.symm
  have h₁ : x = 1 := by injection e₁ with h; exact h.symm
  omega

/-- **So it is not a definable arrow.** -/
theorem unshared_not_definable {Θ : Placement} : ¬ IsDefinableArrow Θ (unshared u v) :=
  fun h => unshared_not_wireShaped h.wires

/-- **Neither is anything equal to it up to the sites of plain rays.** -/
theorem unshared_plainSite_not_definable {Θ : Placement} {Φ' : RawConstellation signature}
    (e : PlainSiteEquivalent (unshared u v) Φ') : ¬ IsDefinableArrow Θ Φ' :=
  fun h => unshared_not_wireShaped ((wireShaped_plainSite e).mpr h.wires)

/-- **It has no plain ray**: erasing them changes nothing. -/
theorem erasePlain_unshared : erasePlain (unshared u v) = unshared u v := by
  rw [unshared_eq_ofList]
  show ProbeResidual.keepRays _ _ = _
  rw [ProbeResidual.keepRays_ofList_listStar]
  congr 3
  rw [List.filter_cons_of_pos (by simpa using siteRay_not_plain),
    List.filter_cons_of_pos (by simpa using siteRay_not_plain), List.filter_nil]

/-- **Even after erasing the plain rays it is not the axiom vehicle.** -/
theorem unshared_not_sameErased_wire :
    ¬ SameErased (unshared (0, []) (1, [])) (wire (0, []) (1, [])) := by
  intro h
  have h' : PlainSiteEquivalent (unshared (0, []) (1, [])) (wire (0, []) (1, [])) := by
    have e := h
    unfold SameErased at e
    rwa [erasePlain_unshared, erasePlain_wire] at e
  exact unshared_plainSite_not_definable (Θ := rootPlacement [.atom 0, .negAtom 0] 0) h'
    (axiomVehicle_definable 0)

end Unshared

/-! ## A payload that is not a variable -/

section Closed

variable {u v : SequentVertex} {i : Nat}

/-- **Track A's star `[+u(X), −v(i·r)]`**, a member of `⊢ Xᵢ, Xᵢ^⊥` (`closedTwoRay_mem`), is an
admissible arrow there (the first conjunct of `sameP_not_kerNorm_frozen`). -/
theorem closedTwoRay_isAdmissibleArrow
    (hMGU : ∀ n, ScopedEquation.SingleEquationMGUExists signature (Fin n))
    (hΘ : PlacedApart [(Formula.atom i, u), (Formula.negAtom i, v)]) :
    IsAdmissibleArrow [(.atom i, u), (.negAtom i, v)] (ProbeFrozenCut.closedTwoRay u v i) :=
  (ProbeResidual.sameP_not_kerNorm_frozen hMGU hΘ).1

/-- **It is not wire-shaped**: a payload is not a variable. -/
theorem closedTwoRay_not_wireShaped : ¬ WireShaped (ProbeFrozenCut.closedTwoRay u v i) := by
  intro h
  obtain ⟨b, ℓ, ℓ', x, hs⟩ := h 0 _ rfl
  have hl : siteRay true (.address u) X = siteRay b ℓ (.var x) ∧
      siteRay false (.address v) (ProbeFrozenCut.closedPayload i) =
        siteRay (!b) ℓ' (.var x) := by
    have := congrArg (fun s : RawStar signature => List.ofFn s.2) hs
    simpa [binaryStar, List.ofFn_succ] using this
  obtain ⟨-, -, e₁⟩ := siteRay_inj hl.2
  cases e₁

/-- **So it is not a definable arrow.** -/
theorem closedTwoRay_not_definable {Θ : Placement} :
    ¬ IsDefinableArrow Θ (ProbeFrozenCut.closedTwoRay u v i) :=
  fun h => closedTwoRay_not_wireShaped h.wires

end Closed

end TranscendentalSyntax.MLL.ProbeMultiplicative
