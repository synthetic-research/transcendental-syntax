import Experiments.LocalisedStellar.AdmissibleCategory

/-!
# The localised stellar model: the duality of morphisms

A morphism `A → B` is a morphism `B^⊥ → A^⊥`, the same constellation with its two addresses read in
the other order, and at the root addresses this duality satisfies the laws of a contravariant
involution, for all morphisms and for the admissible ones, in the localised stellar model ((V0) in
#58, C3), under the library's assumption on unification (`hMGU`) where a composite appears. Like
the rest of the model, this is an experimental alternative in the blueprint's sense (role X), not
ES2022 as printed; (c) stays the established reconstruction in the main library.

**What it defines and proves.**
- *At addresses.* A morphism `f : A → B`, with `A^⊥` at `a` and `B` at `b`, is a morphism
  `B^⊥ → A^⊥`, with `B^⊥^⊥`, that is `B`, at `b` and `A^⊥` at `a` (`isMorphism_dual_iff`), and it is
  admissible in the one reading exactly when it is in the other (`isAdmissible_dual_iff`). So the
  duality is the identity on constellations. With no relocation, at apart addresses, it reverses the
  composition of all morphisms up to presentation: `f` then `g` along `B` is `g` then `f` along
  `B^⊥` (`wiredCut_swap`, for arrows `comp_comm`, and at one address `frozenCut_swap`, in
  `LocalisedStellar.CutArrows`). The canonical identity of `B`, read as a morphism `B^⊥ → B^⊥`, is
  the canonical identity of `B^⊥`, as a constellation (`etaWires_dual`,
  `LocalisedStellar.CanonicalIdentity`).
- *At the roots, with no quotient* (`morphism_duality`, `admissible_duality`). The dual of a
  morphism at the roots is the morphism with the roots `0` and `1` exchanged (`rootDual`, by
  `rootSwap`). The laws of a contravariant involution (`DualityLaws`, `LocalisedStellar.LawRecords`)
  hold for the morphisms at the roots (`IsRootMorphism`) and for the admissible ones
  (`IsRootAdmissible`), with the composition and the identities of
  `LocalisedStellar.AdmissibleCategory`: the duality exchanges the two ends, respects the equality,
  reverses the composition up to the sites of plain rays (`rootDual_comp`), sends the canonical
  identities to the canonical identities, as constellations (`rootDual_ident`), and is its own
  inverse, as constellations (`rootDual_rootDual`).
  ```lean
  theorem admissible_duality
      (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n)) :
      DualityLaws IsRootAdmissible PlainSiteEquivalent (rootComp hMGU) rootIdent Formula.dual
        rootDual
  ```
At the roots the reversal of the composition is up to `PlainSiteEquivalent`, not up to presentation:
the exchange of the roots `0` and `1` exchanges the roles of the two interface roots `2` and `3`,
and so moves the sites of what is frozen there. At addresses nothing moves, and the reversal is up
to presentation.

**What it does not say.** The duality is of two-entry morphisms, and its laws are stated at the
roots. No duality law relates the tensor and the par of morphisms, and no closed, monoidal or
∗-autonomous structure is claimed: no coherence laws, no units of a tensor, no freeness, and no cut
elimination on derivations. For all morphisms the canonical identities are not units
(`identity_law_fails_morphism`, `LocalisedStellar.IdentityFailures`), so `morphism_duality` is the
duality of a semicategory with chosen identities, not of a category; the category is that of the
admissible morphisms (`admissible_duality`). Freezing is the model's operation, not ES2022's. The
closest precedent is Girard's explicit forms (Transcendental syntax I, revised 2016, §2.4), which
replace residual colours by uncoloured duplicates: there for the residues of all correct diagrams,
with one duplicate for each colour, here only for what the saturated classes leave, with the site
kept and the sign dropped. With them Girard states the Church–Rosser property for several cuts and
anticipates the compositionality of cut (§4.2). The model realises that programme locally: it is
neither the explicit-form construction nor ES2022's semantics, and it is not a proof of the result
that Eng and Seiller state and omit (a ∗-autonomous category of conducts and vehicles, ES2020,
p. 17).

**The proof** (#58 issuecomment-7135447752). The two readings of a morphism have the same placement
up to order (`placed_perm`). At the roots, the relocation that exchanges the roots `0` and `1`, and
the interface roots `2` and `3`, commutes with the composition (`wiredCut_relocate_sites`), and
there the composition is reversed (`wiredCut_swap`). The canonical identity: the wires of `B^⊥` from
one address to another are those of `B` the other way round (`etaWires_dual`).

**Its contract here** (stated in full in `LocalisedStellar.Core`): that of
`LocalisedStellar.AdmissibleCategory` and `LocalisedStellar.CutArrows`, through their theorems.

**Changes from the research proofs.** `rootDual_ident` is an equality of constellations, where the
probe has it up to presentation through its `canonicalIdentity_dual_equivalent`, which is the
equality `etaWires_dual` here and is not ported. The probe's `wiredCut_dual` restates
`wiredCut_swap` for morphisms and is not ported; `rootDual_comp` uses `wiredCut_swap`, and the
library's `wiredCut_relocate_sites` for the probe's `comp_relocate`. `frozenCut_swap` is in
`LocalisedStellar.CutArrows`, with the commutativity of the frozen cut. The probes' `AllArrows` and
`AdmissibleArrows` are `IsRootMorphism` and `IsRootAdmissible`, and `tableReloc` takes no bound of
its entries (`LocalisedStellar.AdmissibleCategory`).

**Scope.** The localised, restricted reconstruction of `LocalisedStellar.Core`: counting classes, on
the library's ray-injective execution, #292's linear base and stable sites. Not ES2022 as printed,
and no equivalence with ES2022's semantics is claimed. MLL without units.

**Not here.** The commutation of the duality with the retraction of morphisms
(`rootDual_rootRetract`) is in `LocalisedStellar.MorphismRetraction`; the probe's
`canonicalComposite_dual` is not ported. Statements of the research probe
`Probe/MorphismDuality.lean`, of branch `research/c3-v0-formula-associativity`, unchanged but for
the changes above.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar

open SourceStellar

/-! ## The dual of a morphism, at addresses -/

section Dual

variable {A B : Formula} {a b : SequentVertex} {f : RawConstellation signature}

/-- **A morphism `A → B` is a morphism `B^⊥ → A^⊥`**, the same constellation with its two addresses
read in the other order. -/
theorem isMorphism_dual_iff : IsMorphism A B a b f ↔ IsMorphism B.dual A.dual b a f := by
  constructor
  · intro h
    refine ⟨placedApart_of_addresses h.apart, ?_⟩
    rw [Formula.dual_dual]
    exact placed_perm (List.Perm.swap _ _ _) h.mem
  · intro h
    have hm := h.mem
    rw [Formula.dual_dual] at hm
    exact ⟨placedApart_of_addresses h.apart, placed_perm (List.Perm.swap _ _ _) hm⟩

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

end Dual

/-! ## The duality at the roots -/

section Root

/-- **The exchange of the roots** `0` and `1`. -/
def rootSwap : SiteRelocation := tableReloc [1, 0] (by decide)

/-- **The dual of a morphism at the roots**: the morphism, with the two roots exchanged. -/
noncomputable def rootDual (f : RawConstellation signature) : RawConstellation signature :=
  rootSwap.relocate f

theorem rootSwap_moves (C₁ C₂ : Formula) :
    MovesPlacement rootSwap [(C₁, (0, [])), (C₂, (1, []))] [(C₁, (1, [])), (C₂, (0, []))] :=
  tableReloc_moves_two rfl rfl

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {A B C : Formula} {f g : RawConstellation signature}

/-- **The dual of a morphism `A → B` at the roots is a morphism `B^⊥ → A^⊥` at the roots.** -/
theorem rootDual_isMorphism (hf : IsMorphism A B (0, []) (1, []) f) :
    IsMorphism B.dual A.dual (0, []) (1, []) (rootDual f) :=
  isMorphism_dual_iff.mp (hf.relocate (rootSwap_moves A.dual B))

/-- **And of an admissible one an admissible one.** -/
theorem rootDual_isAdmissible (hf : IsAdmissible A B (0, []) (1, []) f) :
    IsAdmissible B.dual A.dual (0, []) (1, []) (rootDual f) :=
  isAdmissible_dual_iff.mp (hf.relocate (rootSwap_moves A.dual B))

/-- **The duality is involutive on the nose**: an equality of constellations. -/
theorem rootDual_rootDual (hf : IsMorphism A B (0, []) (1, []) f) : rootDual (rootDual f) = f := by
  unfold rootDual
  rw [SiteRelocation.relocate_comp]
  exact ((rootSwap_moves A.dual B).comp (tableReloc_moves_two rfl rfl)).relocate_self hf.mem.1.2

/-- **The duality reverses the composition at the roots**, up to the sites of plain rays. -/
theorem rootDual_comp (hf : IsMorphism A B (0, []) (1, []) f)
    (hg : IsMorphism B C (0, []) (1, []) g) :
    PlainSiteEquivalent (rootDual (rootComp hMGU B f g))
      (rootComp hMGU B.dual (rootDual g) (rootDual f)) := by
  have hF : MovesPlacement (tableReloc [1, 3] (by decide))
      [(A.dual, (0, [])), (B, (1, []))] [(A.dual, (1, [])), (B, (3, []))] :=
    tableReloc_moves_two rfl rfl
  have hG : MovesPlacement (tableReloc [2, 0] (by decide))
      [(B.dual, (0, [])), (C, (1, []))] [(B.dual, (2, [])), (C, (0, []))] :=
    tableReloc_moves_two rfl rfl
  -- the exchange of the roots, with the two interface roots, commutes with the composition
  have e₁ := wiredCut_relocate_sites hMGU (A := B) (ρ := tableReloc [1, 0, 3, 2] (by decide))
    ((rootOut_moves A.dual B).placed_iff.mpr hf.mem).1.2
    ((rootIn_moves B.dual C).placed_iff.mpr hg.mem).1.2
    (tableReloc_movesBelow (n₁ := 2) (x₁ := 3) rfl) (tableReloc_movesBelow (n₁ := 3) (x₁ := 2) rfl)
  have ef : (tableReloc [1, 0, 3, 2] (by decide)).relocate (rootOut.relocate f) =
      (tableReloc [1, 3] (by decide)).relocate f := by
    rw [SiteRelocation.relocate_comp]
    exact ((rootOut_moves A.dual B).comp (tableReloc_moves_two rfl rfl)).relocate_eq hF hf.mem.1.2
  have eg : (tableReloc [1, 0, 3, 2] (by decide)).relocate (rootIn.relocate g) =
      (tableReloc [2, 0] (by decide)).relocate g := by
    rw [SiteRelocation.relocate_comp]
    exact ((rootIn_moves B.dual C).comp (tableReloc_moves_two rfl rfl)).relocate_eq hG hg.mem.1.2
  rw [ef, eg] at e₁
  have eX : rootDual (rootComp hMGU B f g) =
      (tableReloc [1, 0, 3, 2] (by decide)).relocate (rootComp hMGU B f g) :=
    (rootSwap_moves A.dual C).relocate_eq (tableReloc_moves_two rfl rfl)
      (rootComp_isMorphism hMGU hf hg).mem.1.2
  -- there, the composition is reversed
  have hap : PlacedApart ((B, ((3 : Nat), ([] : List Branch))) :: (B, (2, [])) ::
      ([(A.dual, (1, []))] ++ [(C, (0, []))])) :=
    placedApart_roots [(B, 3), (B, 2), (A.dual, 1), (C, 0)]
      (by show ([3, 2, 1, 0] : List Nat).Nodup; decide)
  have e₂ := wiredCut_swap hMGU hap (placed_perm (List.Perm.swap _ _ _) (hF.placed_iff.mpr hf.mem))
    (hG.placed_iff.mpr hg.mem)
  -- the same constellations, at the roots of the reversed composition
  have eg' : rootOut.relocate (rootDual g) = (tableReloc [2, 0] (by decide)).relocate g := by
    unfold rootDual
    rw [SiteRelocation.relocate_comp]
    exact ((rootSwap_moves B.dual C).comp (tableReloc_moves_two rfl rfl)).relocate_eq hG hg.mem.1.2
  have ef' : rootIn.relocate (rootDual f) = (tableReloc [1, 3] (by decide)).relocate f := by
    unfold rootDual
    rw [SiteRelocation.relocate_comp]
    exact ((rootSwap_moves A.dual B).comp (tableReloc_moves_two rfl rfl)).relocate_eq hF hf.mem.1.2
  rw [eX]
  unfold rootComp
  rw [eg', ef']
  exact e₁.symm.trans (.of_equivalent e₂)

/-- **The duality sends the canonical identity of `B` to that of `B^⊥`**, on the nose: an equality
of constellations. -/
theorem rootDual_ident (B : Formula) : rootDual (rootIdent B) = rootIdent B.dual :=
  (relocate_identity (rootSwap_moves B.dual B)).trans (etaWires_dual B (1, []) (0, []))

/-- **The duality of all morphisms**, at the roots: a contravariant involution of the semicategory
of the morphisms, which sends the canonical identities to the canonical identities. -/
theorem morphism_duality : DualityLaws IsRootMorphism PlainSiteEquivalent (rootComp hMGU) rootIdent
    Formula.dual rootDual where
  dual_dual := Formula.dual_dual
  mem hf := rootDual_isMorphism hf
  congr e := e.relocate rootSwap
  reverses_comp hf hg := rootDual_comp hMGU hf hg
  respects_ident B := by
    rw [rootDual_ident]
    exact .refl _
  involutive hf := rootDual_rootDual hf

/-- **The duality of the category of admissible morphisms**, at the roots. -/
theorem admissible_duality : DualityLaws IsRootAdmissible PlainSiteEquivalent (rootComp hMGU)
    rootIdent Formula.dual rootDual where
  dual_dual := Formula.dual_dual
  mem hf := rootDual_isAdmissible hf
  congr e := e.relocate rootSwap
  reverses_comp hf hg := rootDual_comp hMGU hf.morphism hg.morphism
  respects_ident B := by
    rw [rootDual_ident]
    exact .refl _
  involutive hf := rootDual_rootDual hf.morphism

end Root

end TranscendentalSyntax.MLL.LocalisedStellar
