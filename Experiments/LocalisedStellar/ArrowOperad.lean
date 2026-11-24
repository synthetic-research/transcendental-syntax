import Experiments.LocalisedStellar.CyclicOperadLaws
import Experiments.LocalisedStellar.ArrowLaws
import Experiments.LocalisedStellar.UnitLaws

/-!
# The localised stellar model: the arrows as a coloured cyclic operad

The arrows of the localised stellar model ((V0) in #58, C3), and the admissible ones, satisfy the
laws of a coloured cyclic operad of `LocalisedStellar.CyclicOperadLaws`, with no quotient, the
admissible ones with the canonical identities as units, under the library's assumption on
unification (`hMGU`). Like the rest of the model, this is an experimental alternative in the
blueprint's sense (role X), not ES2022 as printed; (c) stays the established reconstruction in the
main library.

**What it defines and proves.**
- *The data of the model* (`arrowData`), for a notion of arrow: the colours are the formulas, with
  the linear negation; the names are the addresses, apart when their subtrees are
  (`arrowData_disjoint`); the renamings are the relocations, whose moves are the library's
  `MovesPlacement` (`arrowData_moves`); the equality is `PlainSiteEquivalent`; the composition is
  the wired cut.
- *Closed classes* (`ClosedClass`): a class of arrows that the equality, exchange, relocation and
  composition respect satisfies the laws, without units (`ClosedClass.laws`). All arrows are one
  (`isArrow_closed`), and so are the admissible arrows (`isAdmissibleArrow_closed`).
- *The instances*:
  ```lean
  theorem arrow_laws
      (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n)) :
      CyclicOperadLaws (arrowData hMGU IsArrow)
  theorem admissible_arrow_laws
      (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n)) :
      CyclicOperadUnitLaws (arrowData hMGU IsAdmissibleArrow) fun A x y => etaWires A.dual x y
  ```
  The laws come from those of the cut in contexts: (A1) `comp_sequential`, (CO) `comp_comm`, (EQ)
  `comp_equivariant`; the units from (U1) `comp_identity`, (U3) `relocate_identity` and the symmetry
  of the canonical identity (`etaWires_dual`).
- *List arrows*: every list arrow of a closed class has a representative over the root placement of
  its formulas, unique up to `PlainSiteEquivalent` (`exists_root_representative`).

**What it does not say.** On all arrows the canonical identities are not units: (U1) holds for an
arrow exactly when it is admissible at the entry (`comp_identity_iff`, `LocalisedStellar.UnitLaws`).
At some objects no arrow at all is a unit, not even for the morphisms: there is no left identity at
`Xⱼ^⊥` or at `Xⱼ ⊗ X_k^⊥`, and no right identity at `Xⱼ` or at `Xⱼ^⊥ ⅋ X_k`
(`no_left_identity_negAtom`, `no_left_identity_tensor`, `no_right_identity_atom`,
`no_right_identity_par`, `LocalisedStellar.IdentityCriterion`). Admissibility is a condition on the
signs of rays, not provability: that an admissible arrow comes from a derivation is not claimed. The
laws hold up to `PlainSiteEquivalent`, with no quotient here. Composition is partial; the entries
are lists, up to permutation. Shulman's Definition 7.2 is not instantiated literally here; it is in
`LocalisedStellar.ArrowStarPolycategory`. No coherence laws, no units of a tensor, no freeness, no
cut elimination on derivations.

**The proof** (#58 issuecomment-7136793672). Each field is a law of the model: the equality, apart
addresses and relocations of `LocalisedStellar.PlacementRelocation` (fresh names at roots past the
placement, `freshIndex`), and the laws of the cut in contexts.

**Its contract here** (stated in full in `LocalisedStellar.Core`): that of
`LocalisedStellar.ArrowLaws` and `LocalisedStellar.UnitLaws`, through their theorems.

**Changes from the research proofs.** The probe's `placedApart_cut` is `placedApart_cut_colours`, as
`placedApart_cut` (`LocalisedStellar.CutPartitions`) is another statement. The probe's
`IsArrow.relocate_self` and `IsArrow.relocate_relocate` are the library's
`MovesPlacement.relocate_self` and `MovesPlacement.relocate_eq`, with
`SiteRelocation.relocate_comp`, and its `comp_congr` the library's `PlainSiteEquivalent.wiredCut`.

**Scope.** The localised, restricted reconstruction of `LocalisedStellar.Core`: counting classes, on
the library's ray-injective execution, #292's linear base and stable sites. Not ES2022 as printed,
and no equivalence with ES2022's semantics is claimed. MLL without units.

**Not here.** The tensor and the cotensor (`LocalisedStellar.ArrowTensor`). The arrows up to the
equality of the model, and the definable arrows, are not ported here. Statements of the research
probes `Probe/PolycategoryLaws.lean` and `Probe/PolycategoryLists.lean` (their model sections), of
branch `research/c3-v0-formula-associativity`, unchanged but for the name above.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar

open SourceStellar

/-! ## The data of the model -/

section Model

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **The data of the model**, for a notion of arrow: the colours are the formulas, with the linear
negation; the names are the addresses, apart when their subtrees are; the renamings are the
relocations; the equality is `PlainSiteEquivalent`; the composition is the wired cut. -/
noncomputable def arrowData (Over : Placement → RawConstellation signature → Prop) :
    CyclicOperadData Formula SequentVertex (RawConstellation signature) SiteRelocation where
  dual := Formula.dual
  apart w v := Apart (Below w) (Below v)
  sends ρ w w' := ρ.MovesBelow w w'
  rename ρ Φ := ρ.relocate Φ
  Over := Over
  Same := PlainSiteEquivalent
  comp A w v f g := wiredCut hMGU A w v f g

variable {Over : Placement → RawConstellation signature → Prop} {Θ Θ' Γ Δ : Placement}
  {ρ : SiteRelocation}

/-- **Disjoint names are an apart placement.** -/
theorem arrowData_disjoint : (arrowData hMGU Over).Disjoint Θ ↔ PlacedApart Θ := Iff.rfl

/-- **The moves of the renamings are those of the relocations.** -/
theorem arrowData_moves : (arrowData hMGU Over).Moves ρ Θ Θ' ↔ MovesPlacement ρ Θ Θ' := by
  constructor
  · intro h
    induction h with
    | nil => exact .nil
    | cons A hw _ ih => exact .cons A hw ih
  · intro h
    induction h with
    | nil => exact .nil
    | cons A hw _ ih => exact .cons A hw ih

/-- **The colours of the cut entries do not matter for apartness.** -/
theorem placedApart_cut_colours {A A' : Formula} {w v : SequentVertex}
    (h : PlacedApart ((A, w) :: (A', v) :: Θ)) : PlacedApart ((A, w) :: (A, v) :: Θ) :=
  placedApart_of_addresses h

/-- **A class of arrows of the model** that the equality, exchange, relocation and composition
respect. -/
structure ClosedClass (Over : Placement → RawConstellation signature → Prop) : Prop where
  arrow : ∀ {Θ Φ}, Over Θ Φ → IsArrow Θ Φ
  congr : ∀ {Θ Φ Φ'}, PlainSiteEquivalent Φ Φ' → Over Θ Φ → Over Θ Φ'
  perm : ∀ {Θ Θ' Φ}, Θ.Perm Θ' → Over Θ Φ → Over Θ' Φ
  relocate : ∀ {ρ Θ Θ' Φ}, MovesPlacement ρ Θ Θ' → Over Θ Φ →
    Over Θ' (SiteRelocation.relocate ρ Φ)
  comp : ∀ {A w v Γ Δ f g}, PlacedApart ((A, w) :: (A, v) :: (Γ ++ Δ)) → Over ((A, w) :: Γ) f →
    Over ((A.dual, v) :: Δ) g → Over (Γ ++ Δ) (wiredCut hMGU A w v f g)

/-- **Such a class satisfies the laws**, without units. -/
theorem ClosedClass.laws (K : ClosedClass hMGU Over) :
    CyclicOperadLaws (arrowData hMGU Over) where
  dual_dual := Formula.dual_dual
  apart_symm h := fun ℓ h₁ h₂ => h ℓ h₂ h₁
  refl := PlainSiteEquivalent.refl
  symm h := h.symm
  trans h h' := h.trans h'
  over_congr h := ⟨K.congr h, K.congr h.symm⟩
  over_disjoint h := (K.arrow h).apart
  exchange p h := K.perm p h
  exists_moves h hΘ hΘ' := by
    obtain ⟨ρ, hρ, -⟩ := exists_movesPlacement h hΘ hΘ' [] fun _ _ _ hc =>
      absurd hc List.not_mem_nil
    exact ⟨ρ, (arrowData_moves hMGU).mpr hρ⟩
  exists_fresh {Θ} l h := by
    refine ⟨rootPlacement l (freshIndex Θ), map_fst_rootPlacement _ _,
      List.pairwise_append.mpr ⟨h, rootPlacement_apart _ _, fun c hc d hd => ?_⟩⟩
    obtain ⟨j, hj, -⟩ := mem_rootPlacement _ _ hd
    refine apart_of_index ?_
    rw [hj]
    have := lt_freshIndex hc
    show c.2.1 ≠ freshIndex Θ + j
    omega
  rename_over h hf := K.relocate ((arrowData_moves hMGU).mp h) hf
  rename_congr h := h.relocate _
  rename_id h hf := by
    have e := ((arrowData_moves hMGU).mp h).relocate_self (K.arrow hf).mem.1.2
    show PlainSiteEquivalent (SiteRelocation.relocate _ _) _
    rw [e]
    exact PlainSiteEquivalent.refl _
  rename_comp {ρ σ τ _ _ _ f} h h₁ h' hf := by
    have e : σ.relocate (ρ.relocate f) = τ.relocate f := by
      rw [SiteRelocation.relocate_comp]
      exact (((arrowData_moves hMGU).mp h).comp ((arrowData_moves hMGU).mp h₁)).relocate_eq
        ((arrowData_moves hMGU).mp h') (K.arrow hf).mem.1.2
    show PlainSiteEquivalent (σ.relocate (ρ.relocate f)) (τ.relocate f)
    rw [e]
    exact PlainSiteEquivalent.refl _
  comp_over hap hf hg := K.comp (placedApart_cut_colours hap) hf hg
  comp_congr h h' := h.wiredCut hMGU h'
  assoc hap hf hg hh := PlainSiteEquivalent.of_equivalent (comp_sequential hMGU
    (placedApart_of_addresses ((arrowData_disjoint hMGU).mp hap)) (K.arrow hf) (K.arrow hg)
    (K.arrow hh))
  comm hap hf hg := PlainSiteEquivalent.of_equivalent
    (comp_comm hMGU (placedApart_cut_colours hap) (K.arrow hf) (K.arrow hg))
  equivariance hap hap' hf hg h₁ h₂ hσ :=
    comp_equivariant hMGU (placedApart_cut_colours hap) (placedApart_cut_colours hap')
      (K.arrow hf) (K.arrow hg) ((arrowData_moves hMGU).mp h₁) ((arrowData_moves hMGU).mp h₂)
      ((arrowData_moves hMGU).mp hσ)

/-- **All arrows are such a class.** -/
theorem isArrow_closed : ClosedClass hMGU IsArrow where
  arrow h := h
  congr h hf := (IsArrow.congr h).mp hf
  perm p h := h.perm p
  relocate h hf := hf.relocate h
  comp hap hf hg := hf.comp hMGU hap hg

/-- **The admissible arrows are such a class.** -/
theorem isAdmissibleArrow_closed : ClosedClass hMGU IsAdmissibleArrow where
  arrow h := h.arrow
  congr h hf := (IsAdmissibleArrow.congr h).mp hf
  perm p h := h.perm p
  relocate h hf := hf.relocate h
  comp hap hf hg := hf.comp hMGU hap hg

/-- **All arrows satisfy the laws**, without units. -/
theorem arrow_laws : CyclicOperadLaws (arrowData hMGU IsArrow) := (isArrow_closed hMGU).laws

/-- **The admissible arrows satisfy the laws, with the canonical identities as units.** -/
theorem admissible_arrow_laws : CyclicOperadUnitLaws (arrowData hMGU IsAdmissibleArrow)
    (fun A x y => etaWires A.dual x y) where
  toCyclicOperadLaws := (isAdmissibleArrow_closed hMGU).laws
  ident_over h := etaWires_isAdmissibleArrow _ h
  ident_symm A x y := by
    show PlainSiteEquivalent (etaWires A.dual x y) (etaWires A.dual.dual y x)
    rw [etaWires_dual]
    exact PlainSiteEquivalent.refl _
  rename_ident h := by
    have e := relocate_identity ((arrowData_moves hMGU).mp h)
    show PlainSiteEquivalent (SiteRelocation.relocate _ _) _
    rw [e]
    exact PlainSiteEquivalent.refl _
  unit hap hf hρ := PlainSiteEquivalent.of_equivalent (comp_identity hMGU
    (placedApart_cut_colours hap) hf.arrow (hf.admissible _ List.mem_cons_self)
    ((arrowData_moves hMGU).mp hρ))

/-- **Every list arrow of the model has a representative over the root placement** of its formulas,
unique up to `PlainSiteEquivalent` (`listSame_iff`). -/
theorem exists_root_representative {f : RawConstellation signature} (K : ClosedClass hMGU Over)
    (hf : Over Θ f) :
    ∃ f', ListSame (arrowData hMGU Over) Θ f (rootPlacement (Θ.map Prod.fst) 0) f' :=
  exists_listSame (D := arrowData hMGU Over) K.laws hf (map_fst_rootPlacement _ _).symm
    (rootPlacement_apart _ _)

end Model

end TranscendentalSyntax.MLL.LocalisedStellar
