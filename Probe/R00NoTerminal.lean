import Probe.R00FoxModel
import Experiments.LocalisedStellar.GNetConditions

/-!
# Research probe (#58, C3): Theorem T in R00, `C` has no terminal object

**Never merged into main.** Part of the probe of review 29 on the comonoid morphisms and products of
R00, branch `research/c3-r00-products`.

**Theorem T** (agent K, final report §5.1; `noTerminal_R00`). In R00's category `C` of commutative
`⅋`-comonoids and comonoid morphisms, no object is terminal; more generally no full subcategory
closed under `⅋` has a terminal object. The abstract reduction is `Cotensor.no_terminal`
(`Probe/R00Fox.lean`): by P0 and P1, `π₁, π₂ : T ⅋ T → T` are arrows of `C`, so it suffices that
they differ. Here, for every object `T` (`proj_ne_R00`):
- in `π₁ = ε ∘_{T₂} ∂`, the wires of the first copy of `T` are a bystander of the cut
  (`wiredCut_bystander`), so one star joins a leaf of that copy of `T^⊥` to the output leaf;
- in `π₂ = ε ∘_{T₁} ∂`, the wires of the second copy are the bystander, and they already hold the
  output leaves; an admissible arrow has one ray at each leaf, so no star joins the output leaf to
  the first copy;
- star partitions do not see `PlainSiteEquivalent` (`starPartition_plainSite`).
K's proof says the same in one line: in `π₁` the star of the first copy's leaf is an η-wire, which
also holds an output leaf; in `π₂` it belongs to `ε_T`.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar.ProbeR00

open SourceStellar

/-! ## Star partitions up to the sites of plain rays -/

section Partitions

variable {Φ Φ' : RawConstellation signature}

/-- **Forgetting the sites of plain rays keeps the star partition**: site rays are not plain, so
they are untouched. -/
theorem starPartition_forgetSite (Φ : RawConstellation signature) (s : StableSite → Bool) :
    starPartition (Φ.mapRays forgetSite) s = starPartition Φ s := by
  have key : ∀ k ℓ, HoldsSite (Φ.mapRays forgetSite) s k ℓ ↔ HoldsSite Φ s k ℓ := by
    intro k ℓ
    constructor
    · rintro ⟨p, t, h⟩
      rw [RawConstellation.rayRef_mapRays] at h
      cases hx : Φ.rayRef k p with
      | none => rw [hx] at h; cases h
      | some x =>
        rw [hx] at h
        have hx' : forgetSite x = siteRay (s ℓ) ℓ t := Option.some.inj h
        by_cases hp : PlainTerm x
        · exact absurd (hx' ▸ plainTerm_forgetSite_iff.mpr hp) siteRay_not_plain
        · rw [forgetSite_of_not_plain hp] at hx'
          exact ⟨p, t, hx' ▸ hx⟩
    · rintro ⟨p, t, h⟩
      refine ⟨p, t, ?_⟩
      rw [RawConstellation.rayRef_mapRays, h, Option.map_some,
        forgetSite_of_not_plain siteRay_not_plain]
  funext x y
  exact propext ⟨fun ⟨k, a, b⟩ => ⟨k, (key k x).mp a, (key k y).mp b⟩,
    fun ⟨k, a, b⟩ => ⟨k, (key k x).mpr a, (key k y).mpr b⟩⟩

/-- **Star partitions do not see the sites of plain rays.** -/
theorem starPartition_plainSite (h : PlainSiteEquivalent Φ Φ') (s : StableSite → Bool) :
    starPartition Φ s = starPartition Φ' s := by
  rw [← starPartition_forgetSite Φ s, ← starPartition_forgetSite Φ' s]
  exact (starPartition_presentationEquivalent h s).symm

end Partitions

/-! ## A wire star holds both its ends -/

section Wires

theorem pairEnds_getElem? : ∀ (l : List (SignedSite × SignedSite)) (i : Nat)
    {e : SignedSite × SignedSite}, l[i]? = some e →
      (pairEnds l)[2 * i]? = some e.1 ∧ (pairEnds l)[2 * i + 1]? = some e.2
  | [], _, _, h => by simp at h
  | _ :: _, 0, _, h => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      exact ⟨rfl, rfl⟩
  | _ :: l, i + 1, _, h => by
      simp only [List.getElem?_cons_succ] at h
      obtain ⟨h₁, h₂⟩ := pairEnds_getElem? l i h
      refine ⟨?_, ?_⟩
      · rw [show 2 * (i + 1) = 2 * i + 1 + 1 by omega]
        exact h₁
      · rw [show 2 * (i + 1) + 1 = 2 * i + 1 + 1 + 1 by omega]
        exact h₂

/-- **The star of a wire holds both its ends**: `+` at the first, `−` at the second. -/
theorem etaWires_star (C : Formula) (v v' : SequentVertex) {e : SequentVertex × SequentVertex}
    (he : e ∈ wires C v v') :
    ∃ i, (etaWires C v v').rayRef i 0 = some (siteRay true (.address e.1) X) ∧
      (etaWires C v v').rayRef i 1 = some (siteRay false (.address e.2) X) := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp he
  have h := pairEnds_getElem? ((wires C v v').map oneLinkPair) i (e := oneLinkPair e)
    (by rw [List.getElem?_map, hi]; rfl)
  refine ⟨i, ?_, ?_⟩
  · rw [etaWires_eq_ofPairs, rayRef_ofPairs]
    simp only [show (0 : Nat) < 2 from by omega, ↓reduceIte, Nat.add_zero]
    rw [h.1]
    rfl
  · rw [etaWires_eq_ofPairs, rayRef_ofPairs]
    simp only [show (1 : Nat) < 2 from by omega, ↓reduceIte]
    rw [h.2]
    rfl

end Wires

/-! ## The two projections differ -/

section Projections

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **The root cotensor named with its two outputs exchanged**, as in the composite of `π₂`. -/
theorem named_swapCotensor (A : Formula) :
    named [((Formula.par A A).dual, 0), (A, 2), (A, 1)]
        (tensorArrow A.dual A.dual (1, []) (2, []) (0, [])) =
      tensorArrow A.dual A.dual (2, []) (1, []) (0, []) := by
  have hρ := named_moves (Q := [((Formula.par A A).dual, 0), (A, 2), (A, 1)])
    (by simp only [List.map_cons, List.map_nil]; decide)
  unfold named
  generalize moveRel _ _ = ρ at hρ ⊢
  simp only [List.map_cons, List.map_nil, List.zipIdx_cons, List.zipIdx_nil, rootsAt] at hρ
  cases hρ with
  | cons _ h₀ t =>
    cases t with
    | cons _ h₁ t =>
      cases t with
      | cons _ h₂ t =>
        unfold tensorArrow
        rw [SiteRelocation.relocate_disjointUnion, relocate_etaWires _ h₁ (h₀.child .left),
          relocate_etaWires _ h₂ (h₀.child .right)]

/-- **Two eta-wire constellations at apart addresses, as a bystander of a cut at a root**: located
at sites apart from the cut entries' sites. -/
theorem etaWires_bystander_facts (C : Formula) {v v' u x : SequentVertex}
    (hvv' : v.1 ≠ v'.1) (hu : u.1 ≠ v.1 ∧ u.1 ≠ v'.1) (hx : x.1 ≠ v.1 ∧ x.1 ≠ v'.1)
    (D : Formula) :
    Apart (formulaSites D u) (placedSites [(C, v), (C.dual, v')]) ∧
      Apart (formulaSites D x) (placedSites [(C, v), (C.dual, v')]) ∧
      Located (placedSites [(C, v), (C.dual, v')]) (etaWires C v v') := by
  refine ⟨formulaSites_apart_placed fun d hd => ?_, formulaSites_apart_placed fun d hd => ?_,
    (placed_etaWires C (apart_of_index hvv')).1.2⟩
  · rcases List.mem_cons.mp hd with rfl | hd
    · exact apart_of_index hu.1
    · rcases List.mem_singleton.mp hd with rfl
      exact apart_of_index hu.2
  · rcases List.mem_cons.mp hd with rfl | hd
    · exact apart_of_index hx.1
    · rcases List.mem_singleton.mp hd with rfl
      exact apart_of_index hx.2

/-- **The two projections of `T ⅋ T` differ in R00**, for every object `T` of `C` (agent K, §5.1):
in `π₁` a star joins a leaf of the first copy of `T^⊥` to the output leaf, in `π₂` none does. -/
theorem proj_ne_R00 (Tc : CObj (admStar hMGU)) :
    (admCotensor hMGU).proj₁ Tc Tc ≠ (admCotensor hMGU).proj₂ Tc Tc := by
  intro e
  have K := isAdmissibleArrow_closed hMGU
  obtain ⟨⟨ε₀, hε₀⟩, hX⟩ := Quotient.exists_rep Tc.ε
  have hg : IsAdmissibleArrow (rootPlacement [(Formula.par Tc.carrier Tc.carrier).dual, Tc.carrier,
      Tc.carrier] 0) (tensorArrow Tc.carrier.dual Tc.carrier.dual (1, []) (2, []) (0, [])) :=
    (rootCotensor_isCotensor hMGU Tc.carrier Tc.carrier).over
  unfold Cotensor.proj₁ Cotensor.proj₂ at e
  rw [← hX] at e
  have e₁ := ((homComp_cls hMGU (K := isAdmissibleArrow_closed hMGU) Tc.carrier (Ψ₁ := [])
    (Ψ₂ := []) (Δ₁ := [(Formula.par Tc.carrier Tc.carrier).dual, Tc.carrier]) (Δ₂ := []) hε₀
    hg).symm.trans e).trans (homComp_cls hMGU (K := isAdmissibleArrow_closed hMGU) Tc.carrier
      (Ψ₁ := []) (Ψ₂ := []) (Δ₁ := [(Formula.par Tc.carrier Tc.carrier).dual])
      (Δ₂ := [Tc.carrier]) hε₀ hg)
  have hR₂ := repComp_mem hMGU K (Ψ₁ := []) (Ψ₂ := [])
    (Δ₁ := [(Formula.par Tc.carrier Tc.carrier).dual]) (Δ₂ := [Tc.carrier]) hε₀ hg
  have hsame := (K.laws.cls_eq_iff _ _).mp e₁
  -- the generic names
  clear e e₁ hX
  generalize Tc.carrier = A at *
  -- a leaf of `A`
  obtain ⟨ℓ₀, hℓ₀⟩ := SitePartition.formulaSites_nonempty A (1, [])
  obtain ⟨π₀, hπ₀, -⟩ := (formulaSites_iff_route A (1, [])).mp hℓ₀
  -- the composites, unfolded: the names of `∂`, and its two halves
  have hL₁ : leftNames A [] [] [(Formula.par A A).dual, A] [] =
      [(Formula.par A A).dual, A, A].zipIdx := rfl
  have hL₂ : leftNames A [] [] [(Formula.par A A).dual] [A] =
      [((Formula.par A A).dual, 0), (A, 2), (A, 1)] := rfl
  simp only [repComp_eq] at hsame hR₂
  rw [hL₁, named_zipIdx (ClosedClass.isArrow hMGU K hg) rfl, hL₂, named_swapCotensor] at hsame
  rw [hL₂, named_swapCotensor] at hR₂
  unfold tensorArrow at hsame hR₂
  rw [Formula.dual_dual] at hsame hR₂
  generalize named (rightNames A [] [] [(Formula.par A A).dual, A] []) ε₀ = ε₁ at hsame
  generalize named (rightNames A [] [] [(Formula.par A A).dual] [A]) ε₀ = ε₂ at hsame hR₂
  replace hsame : PlainSiteEquivalent
      (wiredCut hMGU A (2, []) (3, [])
        ((etaWires A (1, []) (child (0, []) .left)).disjointUnion
          (etaWires A (2, []) (child (0, []) .right))) ε₁)
      (wiredCut hMGU A (2, []) (3, [])
        ((etaWires A (2, []) (child (0, []) .left)).disjointUnion
          (etaWires A (1, []) (child (0, []) .right))) ε₂) := hsame
  replace hR₂ : IsAdmissibleArrow (rootPlacement ([(Formula.par A A).dual] ++ [A] ++ [] ++ []) 0)
      (wiredCut hMGU A (2, []) (3, [])
        ((etaWires A (2, []) (child (0, []) .left)).disjointUnion
          (etaWires A (1, []) (child (0, []) .right))) ε₂) := hR₂
  obtain ⟨u₁, x₁, f₁⟩ := etaWires_bystander_facts A (v := (1, [])) (v' := child (0, []) .left)
    (u := (2, [])) (x := (3, [])) (by decide) ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ A
  obtain ⟨u₂, x₂, f₂⟩ := etaWires_bystander_facts A (v := (1, [])) (v' := child (0, []) .right)
    (u := (2, [])) (x := (3, [])) (by decide) ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ A
  have b₁ := wiredCut_bystander hMGU u₁ x₁ f₁ (f := etaWires A (2, []) (child (0, []) .right))
    (h := ε₁)
  have b₂ := wiredCut_bystander hMGU u₂ x₂ f₂ (f := etaWires A (2, []) (child (0, []) .left))
    (h := ε₂)
  have c₁ : PlainSiteEquivalent
      (wiredCut hMGU A (2, []) (3, [])
        ((etaWires A (1, []) (child (0, []) .left)).disjointUnion
          (etaWires A (2, []) (child (0, []) .right))) ε₁)
      ((wiredCut hMGU A (2, []) (3, []) (etaWires A (2, []) (child (0, []) .right)) ε₁).disjointUnion
        (etaWires A (1, []) (child (0, []) .left))) :=
    (PlainSiteEquivalent.wiredCut hMGU
      (PlainSiteEquivalent.of_equivalent ⟨RawConstellation.disjointUnion_comm _ _⟩)
      (PlainSiteEquivalent.refl _)).trans (PlainSiteEquivalent.of_equivalent b₁)
  -- the wire of the leaf `π₀`, in the first copy
  let ℓ₁ : StableSite := .address (((1, []) : SequentVertex).1, ((1, []) : SequentVertex).2 ++ π₀)
  let ℓ₂ : StableSite := .address ((child (0, []) .left).1, (child (0, []) .left).2 ++ π₀)
  have h₁₂ : ℓ₁ ≠ ℓ₂ := fun h => absurd (congrArg Prod.fst (StableSite.address.inj h)) (by simp [child])
  let s : StableSite → Bool := fun ℓ =>
    @ite _ (ℓ = ℓ₁) (Classical.propDecidable _) (!isNegativeRoute A π₀) (isNegativeRoute A π₀)
  have hs₁ : s ℓ₁ = !isNegativeRoute A π₀ := if_pos rfl
  have hs₂ : s ℓ₂ = isNegativeRoute A π₀ := if_neg (Ne.symm h₁₂)
  have hjoin : starPartition (etaWires A (1, []) (child (0, []) .left)) s ℓ₁ ℓ₂ := by
    have he := (mem_wires_iff_route A (1, []) (child (0, []) .left)).mpr ⟨π₀, hπ₀, rfl⟩
    obtain ⟨i, hi₀, hi₁⟩ := etaWires_star A _ _ he
    cases hneg : isNegativeRoute A π₀
    · simp only [hneg, Bool.false_eq_true, ↓reduceIte] at hi₀ hi₁
      exact ⟨i, ⟨0, X, by rw [hs₁, hneg]; exact hi₀⟩, ⟨1, X, by rw [hs₂, hneg]; exact hi₁⟩⟩
    · simp only [hneg, ↓reduceIte] at hi₀ hi₁
      exact ⟨i, ⟨1, X, by rw [hs₁, hneg]; exact hi₁⟩, ⟨0, X, by rw [hs₂, hneg]; exact hi₀⟩⟩
  -- so in the second projection too
  have hjoin₂ : starPartition
      ((wiredCut hMGU A (2, []) (3, []) (etaWires A (2, []) (child (0, []) .left)) ε₂).disjointUnion
        (etaWires A (1, []) (child (0, []) .right))) s ℓ₁ ℓ₂ := by
    rw [← starPartition_plainSite (PlainSiteEquivalent.of_equivalent b₂), ← starPartition_plainSite
      (c₁.symm.trans hsame), starPartition_disjointUnion]
    exact .inr hjoin
  rw [starPartition_disjointUnion] at hjoin₂
  -- the wires of the second copy hold no site of the first
  rcases hjoin₂ with ⟨k, hk₁, -⟩ | ⟨k, -, hk₂⟩
  · -- a star of the cut holds the output leaf, and so does a wire: two rays of one sign at one site
    obtain ⟨e₂⟩ := b₂
    have hZ := (IsAdmissibleArrow.congr (PlainSiteEquivalent.of_equivalent ⟨e₂⟩)).mp hR₂
    have hap := hZ.arrow.apart
    have hu := placed_atMostOneRayPerSite hap hZ.arrow.mem
    have hmem : (A, ((1, []) : SequentVertex)) ∈
        rootPlacement ([(Formula.par A A).dual] ++ [A] ++ [] ++ []) 0 := by
      simp [rootPlacement]
    have hsite : formulaSites A (1, []) ℓ₁ := (formulaSites_iff_route A (1, [])).mpr ⟨π₀, hπ₀, rfl⟩
    have hsign := placedSign_eq_leafSign hap hmem hsite
    have hadm := admissibleAt_iff_leafSign.mp (hZ.admissible _ hmem) ℓ₁ hsite
    obtain ⟨p, t, hp⟩ := hk₁
    have hwire : HasSiteRay (etaWires A (1, []) (child (0, []) .right)) (!isNegativeRoute A π₀) ℓ₁ :=
      hasSiteRay_etaWires.mpr ⟨π₀, hπ₀, .inl ⟨rfl, rfl⟩⟩
    obtain ⟨k', p', t', hp'⟩ := hwire
    have hZk : (RawConstellation.disjointUnion
        (wiredCut hMGU A (2, []) (3, []) (etaWires A (2, []) (child (0, []) .left)) ε₂)
        (etaWires A (1, []) (child (0, []) .right))).rayRef (2 * k) p = some (siteRay (s ℓ₁) ℓ₁ t) := by
      rw [RawConstellation.rayRef_disjointUnion]
      simp only [show 2 * k % 2 = 0 by omega, show 2 * k / 2 = k by omega, ↓reduceIte]
      exact hp
    have hZk' : (RawConstellation.disjointUnion
        (wiredCut hMGU A (2, []) (3, []) (etaWires A (2, []) (child (0, []) .left)) ε₂)
        (etaWires A (1, []) (child (0, []) .right))).rayRef (2 * k' + 1) p' =
          some (siteRay (!isNegativeRoute A π₀) ℓ₁ t') := by
      rw [RawConstellation.rayRef_disjointUnion]
      simp only [show (2 * k' + 1) % 2 = 1 by omega, show (2 * k' + 1) / 2 = k' by omega]
      exact hp'
    have hl₁ : s ℓ₁ = placedSign (rootPlacement ([(Formula.par A A).dual] ++ [A] ++ [] ++ []) 0) ℓ₁ := by
      rw [hsign]
      exact (hadm _).mp ⟨2 * k, p, t, hZk⟩
    have hl₂ : (!isNegativeRoute A π₀) =
        placedSign (rootPlacement ([(Formula.par A A).dual] ++ [A] ++ [] ++ []) 0) ℓ₁ := by
      rw [hsign]
      exact (hadm _).mp ⟨2 * k' + 1, p', t', hZk'⟩
    rw [hl₁] at hZk
    rw [hl₂] at hZk'
    have := hu.eq hZk hZk'
    simp only [Prod.mk.injEq] at this
    omega
  · -- the wires of the second copy are at the output and at the second copy's leaves
    obtain ⟨p, t, hp⟩ := hk₂
    obtain ⟨π, -, ⟨-, h⟩ | ⟨-, h⟩⟩ := hasSiteRay_etaWires.mp ⟨k, p, t, hp⟩
    · exact absurd (congrArg Prod.fst (StableSite.address.inj h)) (by simp [child])
    · have hh := congrArg List.head? (congrArg Prod.snd (StableSite.address.inj h))
      simp [child] at hh

/-- **Theorem T in R00** (agent K, §5.1): R00's category `C` of commutative `⅋`-comonoids and
comonoid morphisms has no terminal object; nor has any full subcategory closed under `⅋`. -/
theorem noTerminal_R00 (O : CObj (admStar hMGU) → Prop)
    (hO : ∀ X Y, O X → O Y → O ((admCotensor hMGU).parObj X Y)) :
    ¬ ∃ T₀, Cotensor.IsTerminalIn O T₀ :=
  (admCotensor hMGU).no_terminal O hO fun X _ => proj_ne_R00 hMGU X

end Projections

end TranscendentalSyntax.MLL.LocalisedStellar.ProbeR00
