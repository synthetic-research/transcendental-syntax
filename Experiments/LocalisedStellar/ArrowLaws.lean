import Experiments.LocalisedStellar.CutArrows

/-!
# The localised stellar model: the laws of the cut for arrows in arbitrary contexts

Arrows over placements compose by the wired cut, and the composition satisfies, in arbitrary
contexts, the laws of the composition of a cyclic operad named by Curien and Obradović
(arXiv 1602.07502, Definition 1), in the localised stellar model ((V0) in #58, C3), under the
library's assumption on unification (`hMGU`). Like the rest of the model, this is an experimental
alternative in the blueprint's sense (role X), not ES2022 as printed; (c) stays the established
reconstruction in the main library.

**What it proves.** For arrows `f`, `g`, `h` (`IsArrow`, `LocalisedStellar.CutArrows`), all the
addresses apart:
- *(A1), sequential associativity* (`comp_sequential`), up to presentation: `f` cut with `g` along
  `A`, and `g` with `h` along `B`. It is the library's `wiredCut_assoc`, for arrows.
- *(A2), parallel associativity* (`comp_parallel`), up to presentation: `f` cut with `g` along `A`
  and with `h` along `B`, in either order; from (A1) and (CO) (`comp_comm`), as in Lemma 1 of Curien
  and Obradović.
- *Two arrows cut into a third* (`comp_parallel_out`), up to the sites of plain rays: `f` cut with
  `h` along `A`, and `g` with `h` along `B`, in either order; from (A1) and (CO). It is the model's
  form of Shulman's (2.5) (`LocalisedStellar.ArrowStarPolycategory`).
- *(EQ), equivariance* (`comp_equivariant`), up to the sites of plain rays: for relocations of `f`
  and of `g` that may differ, and one of the composite that moves the entries that are not cut as
  they do, the cut of the relocated arrows is the relocated cut.
  ```lean
  theorem comp_equivariant
      (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
      {A : Formula} {w w₁ v v₁ : SequentVertex} {Γ Γ' Δ Δ' : Placement}
      {f g : RawConstellation signature} {σ σ₁ σ₂ : SiteRelocation}
      (hap : PlacedApart ((A, w) :: (A, v) :: (Γ ++ Δ)))
      (hap' : PlacedApart ((A, w₁) :: (A, v₁) :: (Γ' ++ Δ'))) (hf : IsArrow ((A, w) :: Γ) f)
      (hg : IsArrow ((A.dual, v) :: Δ) g)
      (h₁ : MovesPlacement σ₁ ((A, w) :: Γ) ((A, w₁) :: Γ'))
      (h₂ : MovesPlacement σ₂ ((A.dual, v) :: Δ) ((A.dual, v₁) :: Δ'))
      (hσ : MovesPlacement σ (Γ ++ Δ) (Γ' ++ Δ')) :
      PlainSiteEquivalent (wiredCut hMGU A w₁ v₁ (σ₁.relocate f) (σ₂.relocate g))
        (σ.relocate (wiredCut hMGU A w v f g))
  ```
The other laws are elsewhere: exchange (`IsArrow.perm`), closure (`IsArrow.comp`) and (CO)
(`comp_comm`) in `LocalisedStellar.CutArrows`, the units in `LocalisedStellar.UnitLaws`.

**What it does not say.** (EQ) holds up to the sites of plain rays, not up to presentation: a
relocation of the cut addresses moves the sites of what is frozen there. Composition is partial: the
addresses are given and must be apart. There are arrows over the empty placement. No coherence laws,
no units of a tensor, no freeness, no cut elimination on derivations. The composition is the wired
cut, whose cuts freeze what the saturated classes leave; freezing is the model's operation, not
ES2022's. The closest precedent is Girard's explicit forms (Transcendental syntax I, revised 2016,
§2.4), which replace residual colours by uncoloured duplicates: there for the residues of all
correct diagrams, with one duplicate for each colour, here only for what the saturated classes
leave, with the site kept and the sign dropped. With them Girard states the Church–Rosser property
for several cuts and anticipates the compositionality of cut (§4.2). The model realises that
programme locally: it is neither the explicit-form construction nor ES2022's semantics, and it is
not a proof of the result that Eng and Seiller state and omit (a ∗-autonomous category of conducts
and vehicles, ES2020, p. 17).

**The proof** (#58 issuecomment-7135824748). (A1) is `wiredCut_assoc` (`LocalisedStellar.WiredCut`);
(A2) is (CO), (A1) and (CO) again, and so is `comp_parallel_out`, up to the sites of plain rays.
(EQ): one relocation moves the whole configuration onto the new addresses (`exists_movesPlacement`),
the given relocations agree with it on the arrows (`MovesPlacement.relocate_eq`), and the wired cut
commutes with a relocation of its two addresses (`wiredCut_relocate_sites`,
`LocalisedStellar.CutRelocation`).

**Its contract here** (stated in full in `LocalisedStellar.Core`): that of
`LocalisedStellar.CutArrows` and `LocalisedStellar.CutRelocation`, through their theorems.

**Changes from the research proofs.** The probe's `comp_relocate_single` is the library's
`wiredCut_relocate_sites`, its `exists_moves` the library's `exists_movesPlacement`, its
`moves_append_inv` and `map_fst_of_moves` the library's `MovesPlacement.append_inv` and
`MovesPlacement.map_fst`, and its `IsArrow.relocate_congr` the library's
`MovesPlacement.relocate_eq`. `comp_parallel_out` comes from the probe `Probe/PolycategoryStar.lean`
(branch `research/c3-v0-multiplicative`, at `425e24c`), with the library's
`placedApart_of_addresses` for its `placedApart_of_snd_subperm` and `placedApart_of_snd_perm`.

**Scope.** The localised, restricted reconstruction of `LocalisedStellar.Core`: counting classes, on
the library's ray-injective execution, #292's linear base and stable sites. Not ES2022 as printed,
and no equivalence with ES2022's semantics is claimed. MLL without units.

**Not here.** The laws as an instance of the records of `LocalisedStellar.CyclicOperadLaws`
(`LocalisedStellar.ArrowOperad`) and of Shulman's Definition 7.2
(`LocalisedStellar.ArrowStarPolycategory`). Statements of the research probes
`Probe/PolycategoryArrows.lean`, of branch `research/c3-v0-formula-associativity`, and
`Probe/PolycategoryStar.lean` (`comp_parallel_out`), of branch `research/c3-v0-multiplicative`,
unchanged.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar

open SourceStellar

/-! ## Associativity -/

section Associativity

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {A B : Formula} {w v u z : SequentVertex} {Γ Δ Λ : Placement}
  {f g h : RawConstellation signature}

/-- **(A1), sequential associativity**, up to presentation: `f` is cut with `g` along `A`, and `g`
with `h` along `B`. The case of `wiredCut_assoc` for arrows. -/
theorem comp_sequential
    (hap : PlacedApart ((A, w) :: (A, v) :: (B, u) :: (B, z) :: (Γ ++ (Δ ++ Λ))))
    (hf : IsArrow ((A, w) :: Γ) f) (hg : IsArrow ((A.dual, v) :: (B, u) :: Δ) g)
    (hh : IsArrow ((B.dual, z) :: Λ) h) :
    (wiredCut hMGU B u z (wiredCut hMGU A w v f g) h).PresentationEquivalent
      (wiredCut hMGU A w v f (wiredCut hMGU B u z g h)) :=
  wiredCut_assoc hMGU hap hf.mem hg.mem hh.mem

/-- **(A2), parallel associativity**, up to presentation: `f` is cut with `g` along `A`, and with
`h` along `B`. From (A1) and (CO), as in Lemma 1 of Curien and Obradović. -/
theorem comp_parallel
    (hap : PlacedApart ((A, w) :: (A, v) :: (B, u) :: (B, z) :: (Γ ++ (Δ ++ Λ))))
    (hf : IsArrow ((A, w) :: (B, u) :: Γ) f) (hg : IsArrow ((A.dual, v) :: Δ) g)
    (hh : IsArrow ((B.dual, z) :: Λ) h) :
    (wiredCut hMGU B u z (wiredCut hMGU A w v f g) h).PresentationEquivalent
      (wiredCut hMGU A w v (wiredCut hMGU B u z f h) g) := by
  -- the placements of the four cuts
  have hap₁ : PlacedApart ((A, w) :: (A, v) :: (((B, u) :: Γ) ++ Δ)) :=
    placedApart_of_addresses hap
  have hap₂ : PlacedApart ((A.dual, v) :: (A.dual, w) :: (B, u) :: (B, z) ::
      (Δ ++ (Γ ++ Λ))) := placedApart_of_addresses hap
  have hap₃ : PlacedApart ((B, u) :: (B, z) :: (((A, w) :: Γ) ++ Λ)) :=
    placedApart_of_addresses hap
  have hap₄ : PlacedApart ((A, w) :: (A, v) :: ((Γ ++ Λ) ++ Δ)) := placedApart_of_addresses hap
  -- the arrows in the order in which they are cut
  have hf' : placed ((A.dual.dual, w) :: (B, u) :: Γ) f := by
    rw [Formula.dual_dual]
    exact hf.mem
  have hf'' : placed ((B, u) :: (A, w) :: Γ) f := placed_perm (List.Perm.swap _ _ _) hf.mem
  have hfh : placed ((A, w) :: (Γ ++ Λ)) (wiredCut hMGU B u z f h) :=
    wiredCut_mem hMGU (Γ := (A, w) :: Γ) hap₃ hf'' hh.mem
  obtain ⟨e₁⟩ := wiredCut_congr_equivalent hMGU (B := B) (b := u) (b' := z)
    (wiredCut_swap hMGU hap₁ hf.mem hg.mem) ⟨RawConstellation.PresentationEquiv.refl h⟩
  obtain ⟨e₂⟩ := wiredCut_assoc hMGU hap₂ hg.mem hf' hh.mem
  obtain ⟨e₃⟩ := wiredCut_swap hMGU hap₄ hfh hg.mem
  exact ⟨(e₁.trans e₂).trans e₃.symm⟩

/-- **Two arrows cut into a third**, up to the sites of plain rays: `f` is cut with `h` along `A`,
and `g` with `h` along `B`, in either order. From (A1) and (CO); the model's form of Shulman's
(2.5). -/
theorem comp_parallel_out
    (hap : PlacedApart ((A, w) :: (A, v) :: (B, u) :: (B, z) :: (Γ ++ (Δ ++ Λ))))
    (hf : IsArrow ((A, w) :: Γ) f) (hg : IsArrow ((B, u) :: Δ) g)
    (hh : IsArrow ((A.dual, v) :: (B.dual, z) :: Λ) h) :
    PlainSiteEquivalent (wiredCut hMGU A w v f (wiredCut hMGU B u z g h))
      (wiredCut hMGU B u z g (wiredCut hMGU A w v f h)) := by
  have hg' : IsArrow ((B.dual.dual, u) :: Δ) g := by
    rw [Formula.dual_dual]
    exact hg
  -- the inner cut of the left side, exchanged
  have hap₁ : PlacedApart ((B, u) :: (B, z) :: (Δ ++ (A.dual, v) :: Λ)) :=
    placedApart_of_addresses hap
  have e₁ := comp_comm hMGU hap₁ hg (hh.perm (List.Perm.swap _ _ _))
  -- (A1), with `h` in the middle
  have hap₂ : PlacedApart ((A, w) :: (A, v) :: (B.dual, z) :: (B.dual, u) :: (Γ ++ (Λ ++ Δ))) :=
    placedApart_of_addresses hap
  have e₂ := comp_sequential hMGU hap₂ hf hh hg'
  -- the outer cut of the right side, exchanged
  have hap₄ : PlacedApart ((A, w) :: (A, v) :: (Γ ++ (B.dual, z) :: Λ)) :=
    placedApart_of_addresses hap
  have hfh : IsArrow ((B.dual, z) :: (Γ ++ Λ)) (wiredCut hMGU A w v f h) :=
    (hf.comp hMGU hap₄ hh).perm List.perm_middle
  have hap₃ : PlacedApart ((B.dual, z) :: (B.dual, u) :: ((Γ ++ Λ) ++ Δ)) :=
    placedApart_of_addresses hap
  have e₃ := comp_comm hMGU hap₃ hfh hg'
  have e := (PlainSiteEquivalent.wiredCut hMGU (PlainSiteEquivalent.refl f)
    (PlainSiteEquivalent.of_equivalent e₁)).trans
    ((PlainSiteEquivalent.of_equivalent e₂).symm.trans (PlainSiteEquivalent.of_equivalent e₃))
  rwa [Formula.dual_dual] at e

end Associativity

/-! ## Equivariance -/

section Equivariance

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {A : Formula} {w w₁ v v₁ : SequentVertex} {Γ Γ' Δ Δ' : Placement}
  {f g : RawConstellation signature} {σ σ₁ σ₂ : SiteRelocation}

/-- **(EQ), equivariance**, up to the sites of plain rays: for relocations of `f` and of `g` that
may differ, and a relocation of the composite that moves the entries that are not cut as they do,
the cut of the relocated arrows is the relocated cut. The new addresses are apart. -/
theorem comp_equivariant (hap : PlacedApart ((A, w) :: (A, v) :: (Γ ++ Δ)))
    (hap' : PlacedApart ((A, w₁) :: (A, v₁) :: (Γ' ++ Δ'))) (hf : IsArrow ((A, w) :: Γ) f)
    (hg : IsArrow ((A.dual, v) :: Δ) g)
    (h₁ : MovesPlacement σ₁ ((A, w) :: Γ) ((A, w₁) :: Γ'))
    (h₂ : MovesPlacement σ₂ ((A.dual, v) :: Δ) ((A.dual, v₁) :: Δ'))
    (hσ : MovesPlacement σ (Γ ++ Δ) (Γ' ++ Δ')) :
    PlainSiteEquivalent (wiredCut hMGU A w₁ v₁ (σ₁.relocate f) (σ₂.relocate g))
      (σ.relocate (wiredCut hMGU A w v f g)) := by
  have eΓ : Γ.map Prod.fst = Γ'.map Prod.fst := by
    have := h₁.map_fst
    simp only [List.map_cons, List.cons.injEq, true_and] at this
    exact this
  have eΔ : Δ.map Prod.fst = Δ'.map Prod.fst := by
    have := h₂.map_fst
    simp only [List.map_cons, List.cons.injEq, true_and] at this
    exact this
  -- one relocation of the whole configuration
  obtain ⟨ρ, hρ, -⟩ := exists_movesPlacement
    (by simp only [List.map_cons, List.map_append, eΓ, eΔ]) hap hap' []
    (fun _ _ _ hc => absurd hc List.not_mem_nil)
  obtain ⟨tΓ, tΔ⟩ := hρ.tail.tail.append_inv eΓ
  rw [h₁.relocate_eq (.cons A hρ.head tΓ) hf.mem.1.2,
    h₂.relocate_eq (.cons A.dual hρ.tail.head tΔ) hg.mem.1.2,
    hσ.relocate_eq hρ.tail.tail (hf.comp hMGU hap hg).mem.1.2]
  exact wiredCut_relocate_sites hMGU hf.mem.1.2 hg.mem.1.2 hρ.head hρ.tail.head

end Equivariance

end TranscendentalSyntax.MLL.LocalisedStellar
