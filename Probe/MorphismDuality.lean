import Probe.RetractionKernel

/-!
# Probe (research only, #58 C3): the duality of morphisms (D)

**At addresses.** A morphism `f : A → B`, with `A^⊥` at `a` and `B` at `b`, is a morphism
`B^⊥ → A^⊥`, with `B` (that is `B^⊥^⊥`) at `b` and `A^⊥` at `a`: the same constellation, its two
addresses read in the other order (`isMorphism_dual_iff`). It is admissible in the one reading
exactly when it is in the other (`isAdmissible_dual_iff`). So the duality is the identity on
constellations, and involutive on the nose. With no relocation, at any apart addresses, and up to
presentation:
- it reverses composition, for all morphisms (`wiredCut_dual`): `f` then `g` along `B` is `g` then
  `f` along `B^⊥`. In general the wired cut of two members, with any contexts, is symmetric
  (`wiredCut_swap`), by the coherence of the two cuts with the wiring, the symmetry of the wiring,
  and that of the frozen cut (`frozenCut_comm`, and at one address `frozenCut_swap`);
- it sends the canonical identity of `B` to that of `B^⊥` (`canonicalIdentity_dual_equivalent`);
- it commutes with `N` (`canonicalComposite_dual`).

**At the roots** (`DualityLaws`, `morphism_duality`, `admissible_duality`). The dual of a morphism
at the roots is the morphism with the roots `0` and `1` exchanged (`rootDual`, `rootSwap`). With no
quotient, it is a contravariant involution of the semicategory of all morphisms and of the category
of the admissible ones: it exchanges the two ends, respects the equality, reverses the composition
(`rootDual_comp`), and sends the canonical identities to the canonical identities, up to
presentation (`rootDual_ident`). It is its own inverse on the nose: an equality of constellations
(`rootDual_rootDual`). It commutes with `N` (`rootDual_rootRetract`).

At the roots the reversal of the composition is up to the equality of morphisms,
`PlainSiteEquivalent`, and not stated up to presentation: the exchange of the roots `0` and `1`
exchanges the roles of the two interface roots `2` and `3`, and so moves the sites of what is frozen
there. At addresses nothing moves, and the reversal is up to presentation.

**Not claimed.** No tensor or par of morphisms, no closed structure. `hMGU` appears where a cut
does. Scope: the localised stellar model of `Experiments/LocalisedStellar`, unchanged; MLL without
units.
-/

namespace TranscendentalSyntax.MLL.ProbeFrozenCut

open SourceStellar LocalisedStellar
open LocalisedStellar.CutWiring (etaWires relocate_etaWires)
open LocalisedStellar.FrozenCutCoherence (frozenCut frozenContraction_equivalent)
open LocalisedStellar.FrozenCutRelocation (PlainSiteEquivalent Moves relocate_congr_located)

/-! ## The dual of a morphism, at addresses -/

section Dual

variable {A B C : Formula} {a a₀ a₁ b b' c : SequentVertex} {f g : RawConstellation signature}

/-- **A morphism `A → B` is a morphism `B^⊥ → A^⊥`**, the same constellation with its two addresses
read in the other order. -/
theorem isMorphism_dual_iff : IsMorphism A B a b f ↔ IsMorphism B.dual A.dual b a f := by
  constructor
  · intro h
    refine ⟨placedApart_of_snd_perm h.apart (List.Perm.swap b a []), ?_⟩
    rw [Formula.dual_dual]
    exact placed_perm (List.Perm.swap _ _ _) h.mem
  · intro h
    have hm := h.mem
    rw [Formula.dual_dual] at hm
    exact ⟨placedApart_of_snd_perm h.apart (List.Perm.swap a b []),
      placed_perm (List.Perm.swap _ _ _) hm⟩

/-- **An admissible morphism `A → B` is an admissible morphism `B^⊥ → A^⊥`.** -/
theorem isAdmissible_dual_iff : IsAdmissible A B a b f ↔ IsAdmissible B.dual A.dual b a f := by
  constructor
  · intro h
    refine ⟨isMorphism_dual_iff.mp h.morphism, ?_, h.input⟩
    rw [Formula.dual_dual]
    exact h.output
  · intro h
    have hi := h.input
    rw [Formula.dual_dual] at hi
    exact ⟨isMorphism_dual_iff.mpr h.morphism, h.output, hi⟩

/-- **The canonical identity of `B`**, read as a morphism `B^⊥ → B^⊥`, is the canonical identity of
`B^⊥`, as a presentation. -/
theorem canonicalIdentity_dual_equivalent (B : Formula) (b' c : SequentVertex) :
    (etaWires B.dual b' c).PresentationEquivalent (etaWires B.dual.dual c b') := by
  rw [Formula.dual_dual]
  obtain ⟨e₁⟩ := canonicalIdentity_equivalent_wiring B b' c
  obtain ⟨e₂⟩ := etaWires_equivalent_wiring B c b'
  exact ⟨e₁.trans e₂.symm⟩

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **The frozen cut is symmetric**, up to presentation. -/
theorem frozenCut_comm (L : StableSite → Prop) (X Y : RawConstellation signature) :
    (frozenCut hMGU L X Y).PresentationEquivalent (frozenCut hMGU L Y X) :=
  frozenContraction_equivalent hMGU ⟨RawConstellation.disjointUnion_comm X Y⟩

/-- **The frozen cut at one address is symmetric**: the cut of `X` and `Y` along `B` is that of `Y`
and `X` along `B^⊥`, at the same address, up to presentation. Nothing is asked of `X` or `Y`. -/
theorem frozenCut_swap (B : Formula) (w : SequentVertex) (X Y : RawConstellation signature) :
    (frozenCut hMGU (formulaSites B w) X Y).PresentationEquivalent
      (frozenCut hMGU (formulaSites B.dual w) Y X) := by
  rw [formulaSites_dual]
  exact frozenCut_comm hMGU _ X Y

/-- **The wired cut is symmetric**, up to presentation: for members `Φ` of `⊢ B, Γ` and `Ψ` of
`⊢ B^⊥, Δ`, at apart addresses, the wired cut of `Φ` and `Ψ` along `B` is that of `Ψ` and `Φ` along
`B^⊥`. By the coherence of the two cuts with the wiring, its symmetry, and that of the frozen
cut. -/
theorem wiredCut_swap {Γ Δ : Placement} {Φ Ψ : RawConstellation signature}
    (hap : PlacedApart ((B, b) :: (B, b') :: (Γ ++ Δ))) (hΦ : placed ((B, b) :: Γ) Φ)
    (hΨ : placed ((B.dual, b') :: Δ) Ψ) :
    (wiredCut hMGU B b b' Φ Ψ).PresentationEquivalent (wiredCut hMGU B.dual b' b Ψ Φ) := by
  obtain ⟨e₁⟩ := (two_cuts_coherent hMGU (Δ' := []) (by rw [List.nil_append]; exact hap) hΦ
    (placed_wiring hap) hΨ).2.2
  obtain ⟨e₂⟩ := frozenCut_comm hMGU (formulaSites B b) Φ
    (frozenCut hMGU (formulaSites B b') (wiring B b b') Ψ)
  obtain ⟨e₃⟩ := frozenCut_comm hMGU (formulaSites B b') (wiring B b b') Ψ
  obtain ⟨w⟩ := wiring_dual_equivalent B b b'
  obtain ⟨e₄⟩ := frozenCut_congr hMGU (L := formulaSites B b') (Φ := Ψ)
    ⟨RawConstellation.PresentationEquiv.refl Ψ⟩ ⟨w.symm⟩
  obtain ⟨e₅⟩ := frozenCut_congr hMGU (L := formulaSites B b) (Ψ := Φ) ⟨e₃.trans e₄⟩
    ⟨RawConstellation.PresentationEquiv.refl Φ⟩
  show (frozenCut hMGU (formulaSites B b') (frozenCut hMGU (formulaSites B b) Φ (wiring B b b'))
    Ψ).PresentationEquivalent (frozenCut hMGU (formulaSites B.dual b)
      (frozenCut hMGU (formulaSites B.dual b') Ψ (wiring B.dual b' b)) Φ)
  rw [formulaSites_dual, formulaSites_dual]
  exact ⟨(e₁.trans e₂).trans e₅⟩

/-- **The duality reverses composition**, up to presentation: for `f : A → B` and `g : B → C` at
apart addresses, the composite `f` then `g` is the composite, along `B^⊥`, of `g : C^⊥ → B^⊥` then
`f : B^⊥ → A^⊥`. -/
theorem wiredCut_dual (hap : PlacedApart [(A.dual, a), (B, b), (B.dual, b'), (C, c)])
    (hf : IsMorphism A B a b f) (hg : IsMorphism B C b' c g) :
    (wiredCut hMGU B b b' f g).PresentationEquivalent (wiredCut hMGU B.dual b' b g f) :=
  wiredCut_swap hMGU (Γ := [(A.dual, a)]) (Δ := [(C, c)])
    (placedApart_of_snd_perm hap
      ((List.Perm.swap b a [b', c]).trans ((List.Perm.swap b' a [c]).cons b)))
    (placed_perm (List.Perm.swap _ _ _) hf.mem) hg.mem

/-- **The duality commutes with `N`**, up to presentation: the canonical composite of `f : A → B` is
the canonical composite of `f : B^⊥ → A^⊥`, at the same addresses read in the other order. -/
theorem canonicalComposite_dual
    (hap : PlacedApart [(A.dual, a₀), (A, a₁), (A.dual, a), (B, b), (B.dual, b'), (B, c)])
    (hf : IsMorphism A B a b f) :
    (canonicalComposite hMGU A B a₀ a₁ a b b' c f).PresentationEquivalent
      (canonicalComposite hMGU B.dual A.dual c b' b a a₁ a₀ f) := by
  have hap₁ : PlacedApart [(A.dual, a₀), (A, a₁), (A.dual, a), (B, b)] :=
    hap.sublist (.cons_cons _ (.cons_cons _ (.cons_cons _ (.cons_cons _ (List.nil_sublist _)))))
  have hap₂ : PlacedApart [(A.dual, a₀), (B, b), (B.dual, b'), (B, c)] :=
    hap.sublist (.cons_cons _ (.cons _ (.cons _ (List.Sublist.refl _))))
  have hA := canonicalIdentity_isMorphism A (hap.head (A, a₁) List.mem_cons_self)
  have hB := canonicalIdentity_isMorphism B (hap.tail.tail.tail.tail.head (B, c) List.mem_cons_self)
  -- the two compositions, reversed
  obtain ⟨e₁⟩ := wiredCut_dual hMGU hap₂ (identity_comp_isMorphism hMGU hap₁ hf) hB
  obtain ⟨e₂⟩ := wiredCut_dual hMGU hap₁ hA hf
  obtain ⟨e₃⟩ := wiredCut_congr_equivalent hMGU (B := B.dual) (b := b') (b' := b)
    (f := etaWires B.dual b' c) ⟨RawConstellation.PresentationEquiv.refl _⟩ ⟨e₂⟩
  -- and reassociated
  have hap' : PlacedApart [(B.dual.dual, c), (B.dual, b'), (B.dual.dual, b), (A.dual, a),
      (A.dual.dual, a₁), (A.dual, a₀)] :=
    placedApart_of_snd_perm hap (List.reverse_perm [a₀, a₁, a, b, b', c]).symm
  obtain ⟨e₄⟩ := (comp_assoc hMGU hap' (isMorphism_dual_iff.mp hB) (isMorphism_dual_iff.mp hf)
    (isMorphism_dual_iff.mp hA)).1
  -- with the identities of the duals
  obtain ⟨e₅⟩ := wiredCut_congr_equivalent hMGU (B := A.dual) (b := a) (b' := a₁)
    (wiredCut_congr_equivalent hMGU (B := B.dual) (b := b') (b' := b) (g := f)
      (canonicalIdentity_dual_equivalent B b' c) ⟨RawConstellation.PresentationEquiv.refl _⟩)
    (canonicalIdentity_dual_equivalent A a₀ a₁)
  exact ⟨(((e₁.trans e₃).trans e₄.symm).trans e₅)⟩

end Dual

/-! ## The duality at the roots -/

section Root

/-- **Two relocations that move a placement alike** move a constellation located at it alike. -/
theorem relocate_congr_of_moves {Θ Θ' : Placement} {σ τ : SiteRelocation} (h : Moves σ Θ Θ')
    (h' : Moves τ Θ Θ') {Φ : RawConstellation signature} (hΦ : Located (placedSites Θ) Φ) :
    σ.relocate Φ = τ.relocate Φ := by
  have hid : Moves (SiteRelocation.reindex (fun n => n) fun h => h) Θ Θ :=
    Moves.of_fixed fun _ _ _ => rfl
  refine relocate_congr_located hΦ fun ℓ hℓ => ?_
  have e := hid.map_eq h' h ℓ hℓ
  rw [hid.map_fixed ℓ hℓ] at e
  exact e.symm

/-- **The exchange of the roots** `0` and `1`. -/
def rootSwap : SiteRelocation := tableReloc [1, 0] (by decide) (by decide)

/-- **The dual of a morphism at the roots**: the morphism, with the two roots exchanged. -/
noncomputable def rootDual (f : RawConstellation signature) : RawConstellation signature :=
  rootSwap.relocate f

theorem rootSwap_moves (C₁ C₂ : Formula) :
    Moves rootSwap [(C₁, (0, [])), (C₂, (1, []))] [(C₁, (1, [])), (C₂, (0, []))] :=
  tableReloc_moves_two rfl rfl

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {A B C : Formula} {f f' g : RawConstellation signature}

/-- **The dual of a morphism `A → B` at the roots is a morphism `B^⊥ → A^⊥` at the roots.** -/
theorem rootDual_isMorphism (hf : IsMorphism A B (0, []) (1, []) f) :
    IsMorphism B.dual A.dual (0, []) (1, []) (rootDual f) :=
  isMorphism_dual_iff.mp ⟨(rootSwap_moves A.dual B).placedApart hf.apart,
    (rootSwap_moves A.dual B).placed_iff.mpr hf.mem⟩

theorem rootDual_isAdmissible (hf : IsAdmissible A B (0, []) (1, []) f) :
    IsAdmissible B.dual A.dual (0, []) (1, []) (rootDual f) :=
  isAdmissible_dual_iff.mp (hf.relocate (rootSwap_moves A.dual B))

/-- **The duality is involutive on the nose.** -/
theorem rootDual_rootDual (hf : IsMorphism A B (0, []) (1, []) f) : rootDual (rootDual f) = f :=
  relocate_back (rootSwap_moves A.dual B)
    (tableReloc_moves_two (C₁ := A.dual) (C₂ := B) rfl rfl) hf.mem.1.2

/-- **The duality reverses the composition at the roots**, up to the equality of morphisms: the
exchange of the roots exchanges the two interface roots, and moves the sites of what is frozen. -/
theorem rootDual_comp (hf : IsMorphism A B (0, []) (1, []) f)
    (hg : IsMorphism B C (0, []) (1, []) g) :
    PlainSiteEquivalent (rootDual (rootComp hMGU B f g))
      (rootComp hMGU B.dual (rootDual g) (rootDual f)) := by
  have hF : Moves (tableReloc [1, 3] (by decide) (by decide))
      [(A.dual, (0, [])), (B, (1, []))] [(A.dual, (1, [])), (B, (3, []))] :=
    tableReloc_moves_two rfl rfl
  have hG : Moves (tableReloc [2, 0] (by decide) (by decide))
      [(B.dual, (0, [])), (C, (1, []))] [(B.dual, (2, [])), (C, (0, []))] :=
    tableReloc_moves_two rfl rfl
  -- the exchange of the roots, with the two interface roots, commutes with the composition
  have e₁ := comp_relocate hMGU (rootComp_apart A.dual B B.dual C) (a₁ := (1, [])) (b₁ := (3, []))
    (b₁' := (2, [])) (c₁ := (0, [])) (ρ := tableReloc [1, 0, 3, 2] (by decide) (by decide))
    ⟨(rootOut_moves _ _).placedApart hf.apart, (rootOut_moves _ _).placed_iff.mpr hf.mem⟩
    ⟨(rootIn_moves _ _).placedApart hg.apart, (rootIn_moves _ _).placed_iff.mpr hg.mem⟩
    (tableReloc_moves_four rfl rfl rfl rfl)
  rw [relocate_eq_of_moves (rootOut_moves A.dual B)
      (tableReloc_moves_two (C₁ := A.dual) (C₂ := B) rfl rfl) hF hf.mem.1.2,
    relocate_eq_of_moves (rootIn_moves B.dual C)
      (tableReloc_moves_two (C₁ := B.dual) (C₂ := C) rfl rfl) hG hg.mem.1.2] at e₁
  have hX := rootComp_isMorphism hMGU hf hg
  have e₂ : rootDual (rootComp hMGU B f g) =
      (tableReloc [1, 0, 3, 2] (by decide) (by decide)).relocate (rootComp hMGU B f g) :=
    relocate_congr_of_moves (rootSwap_moves A.dual C) (tableReloc_moves_two rfl rfl) hX.mem.1.2
  -- there, the composition is reversed
  have hap : PlacedApart [(A.dual, ((1 : Nat), ([] : List Branch))), (B, (3, [])),
      (B.dual, (2, [])), (C, (0, []))] :=
    placedApart_roots [(A.dual, 1), (B, 3), (B.dual, 2), (C, 0)]
      (by show ([1, 3, 2, 0] : List Nat).Nodup; decide)
  have e₃ := wiredCut_dual hMGU hap ⟨hF.placedApart hf.apart, hF.placed_iff.mpr hf.mem⟩
    ⟨hG.placedApart hg.apart, hG.placed_iff.mpr hg.mem⟩
  -- the same constellations, at the roots of the reversed composition
  have e₄ : rootOut.relocate (rootDual g) =
      (tableReloc [2, 0] (by decide) (by decide)).relocate g :=
    relocate_eq_of_moves (rootSwap_moves B.dual C)
      (tableReloc_moves_two (C₁ := B.dual) (C₂ := C) rfl rfl) hG hg.mem.1.2
  have e₅ : rootIn.relocate (rootDual f) =
      (tableReloc [1, 3] (by decide) (by decide)).relocate f :=
    relocate_eq_of_moves (rootSwap_moves A.dual B)
      (tableReloc_moves_two (C₁ := A.dual) (C₂ := B) rfl rfl) hF hf.mem.1.2
  rw [e₂]
  unfold rootComp
  rw [e₄, e₅]
  exact e₁.symm.trans (PlainSiteEquivalent.of_equivalent e₃)

/-- **The duality sends the canonical identity of `B` to that of `B^⊥`**, up to presentation. -/
theorem rootDual_ident (B : Formula) :
    (rootDual (rootIdent B)).PresentationEquivalent (rootIdent B.dual) := by
  have h : rootDual (rootIdent B) = etaWires B.dual (1, []) (0, []) :=
    relocate_etaWires B.dual (movesBelow_of_moves_pair (rootSwap_moves B.dual B)).1
      (movesBelow_of_moves_pair (rootSwap_moves B.dual B)).2
  rw [h]
  exact canonicalIdentity_dual_equivalent B (1, []) (0, [])

/-- **The duality commutes with `N`, at the roots.** -/
theorem rootDual_rootRetract (hf : IsMorphism A B (0, []) (1, []) f) :
    PlainSiteEquivalent (rootDual (rootRetract hMGU A B f))
      (rootRetract hMGU B.dual A.dual (rootDual f)) := by
  have hA := (rootIdent_isAdmissible A).morphism
  have hB := (rootIdent_isAdmissible B).morphism
  have hX := rootComp_isMorphism hMGU hA hf
  have eA := PlainSiteEquivalent.of_equivalent (rootDual_ident A)
  have eB := PlainSiteEquivalent.of_equivalent (rootDual_ident B)
  have e₁ := rootDual_comp hMGU hX hB
  have e₂ := (rootDual_comp hMGU hA hf).trans
    (rootComp_congr hMGU (PlainSiteEquivalent.refl (rootDual f)) eA)
  have e₃ := rootComp_assoc hMGU (rootIdent_isAdmissible B.dual).morphism
    (rootDual_isMorphism hf) (rootIdent_isAdmissible A.dual).morphism
  exact (e₁.trans (rootComp_congr hMGU eB e₂)).trans e₃.symm

/-- **The laws of a contravariant involution**, with no quotient: an involution of the objects, and
a map of the arrows that exchanges the two ends, respects the equality, reverses the composition,
sends the identities to the identities, and is its own inverse on the nose. -/
structure DualityLaws {Obj Arr : Type} (Hom : Obj → Obj → Arr → Prop) (Same : Arr → Arr → Prop)
    (comp : Obj → Arr → Arr → Arr) (ident : Obj → Arr) (dualObj : Obj → Obj) (dualArr : Arr → Arr) :
    Prop where
  dual_dual : ∀ A, dualObj (dualObj A) = A
  mem : ∀ {A B f}, Hom A B f → Hom (dualObj B) (dualObj A) (dualArr f)
  congr : ∀ {f f'}, Same f f' → Same (dualArr f) (dualArr f')
  reverses_comp : ∀ {A B C f g}, Hom A B f → Hom B C g →
    Same (dualArr (comp B f g)) (comp (dualObj B) (dualArr g) (dualArr f))
  respects_ident : ∀ B, Same (dualArr (ident B)) (ident (dualObj B))
  involutive : ∀ {A B f}, Hom A B f → dualArr (dualArr f) = f

/-- **The duality of all morphisms**, at the roots. -/
theorem morphism_duality : DualityLaws AllArrows PlainSiteEquivalent (rootComp hMGU) rootIdent
    Formula.dual rootDual where
  dual_dual := Formula.dual_dual
  mem hf := rootDual_isMorphism hf
  congr e := e.relocate rootSwap
  reverses_comp hf hg := rootDual_comp hMGU hf hg
  respects_ident B := PlainSiteEquivalent.of_equivalent (rootDual_ident B)
  involutive hf := rootDual_rootDual hf

/-- **The duality of the category of admissible morphisms**, at the roots. -/
theorem admissible_duality : DualityLaws AdmissibleArrows PlainSiteEquivalent (rootComp hMGU)
    rootIdent Formula.dual rootDual where
  dual_dual := Formula.dual_dual
  mem hf := rootDual_isAdmissible hf
  congr e := e.relocate rootSwap
  reverses_comp hf hg := rootDual_comp hMGU hf.morphism hg.morphism
  respects_ident B := PlainSiteEquivalent.of_equivalent (rootDual_ident B)
  involutive hf := rootDual_rootDual hf.morphism

end Root

end TranscendentalSyntax.MLL.ProbeFrozenCut
