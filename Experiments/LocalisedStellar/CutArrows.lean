import Experiments.LocalisedStellar.CanonicalIdentity

/-!
# The localised stellar model: arrows, and the commutativity of the cut

Arrows over a placement, their composition by the wired cut, and the commutativity of the cut, in
the localised stellar model ((V0) in #58, C3), under the library's assumption on unification
(`hMGU`). Like the rest of the model, this is an experimental alternative in the blueprint's sense
(role X), not ES2022 as printed; (c) stays the established reconstruction in the main library.

**What it defines and proves.**
- *Arrows* (`IsArrow`). An arrow over an apart placement `Θ` is a member of `placed Θ`; its entries
  are the formulas of `Θ`, at their addresses. With the two entries `A^⊥` and `B` it is a morphism
  `A → B` (`IsMorphism`, `LocalisedStellar.SemicategoryLaws`). Arrows `f` over `(A, w), Γ` and `g`
  over `(A^⊥, v), Δ`, all the addresses apart, compose by the wired cut `wiredCut hMGU A w v f g`,
  an arrow over `Γ, Δ` (`IsArrow.comp`). The names of the laws are those of Curien and Obradović
  (arXiv 1602.07502, Definition 1), whose cyclic operads have one colour: here the colours are the
  formulas, and an entry of colour `A` is composed with one of colour `A^⊥`.
- *Equality, exchange and relocation.* Arrows respect the equality up to the sites of plain rays
  (`IsArrow.congr`), do not see the order of their entries (`IsArrow.perm`), and a relocation that
  moves the entries moves them (`IsArrow.relocate`). With two entries the arrows are the morphisms
  (`isMorphism_iff_isArrow`), which so are moved too (`IsMorphism.relocate`).
- *Congruence* (`wiredCut_congr_equivalent`): the wired cut respects presentations, in both
  arguments, with nothing asked of the constellations, as it respects the equality up to the sites
  of plain rays (`PlainSiteEquivalent.wiredCut`, `LocalisedStellar.PlainSiteEquivalence`).
- *Commutativity*, up to presentation. The frozen cut is symmetric (`frozenCut_comm`), with nothing
  asked of the constellations; at one address, the cut of `X` and `Y` along `B` is that of `Y` and
  `X` along `B^⊥` (`frozenCut_swap`). The wired cut of members `Φ` of `⊢ B, Γ` and `Ψ` of
  `⊢ B^⊥, Δ`, all the addresses apart, along `B`, is that of `Ψ` and `Φ` along `B^⊥`, with the two
  addresses exchanged, in arbitrary contexts (`wiredCut_swap`); for arrows this is (CO)
  (`comp_comm`).
  ```lean
  theorem wiredCut_swap
      (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
      {B : Formula} {b b' : SequentVertex} {Γ Δ : Placement} {Φ Ψ : RawConstellation signature}
      (hap : PlacedApart ((B, b) :: (B, b') :: (Γ ++ Δ))) (hΦ : placed ((B, b) :: Γ) Φ)
      (hΨ : placed ((B.dual, b') :: Δ) Ψ) :
      (wiredCut hMGU B b b' Φ Ψ).PresentationEquivalent (wiredCut hMGU B.dual b' b Ψ Φ)
  ```

**What it does not say.** Composition is partial: the composite is the wired cut at the addresses
that the arrows have, defined when they are all apart, and no canonical choice of addresses is made.
There are arrows over the empty placement, the members of the empty sequent
(`LocalisedStellar.EmptySequent`). Commutativity is up to presentation, not an equality of
constellations. Nothing here is a law of identities, a coherence law, a unit of the tensor or a
freeness result, and nothing is said of cut elimination on derivations. The cut is frozen, and
freezing is the model's operation, not ES2022's. The closest precedent is Girard's explicit forms
(Transcendental syntax I, revised 2016, §2.4), which replace residual colours by uncoloured
duplicates: there for the residues of all correct diagrams, with one duplicate for each colour, here
only for what the saturated classes leave, with the site kept and the sign dropped. With them Girard
states the Church–Rosser property for several cuts and anticipates the compositionality of cut
(§4.2). The model realises that programme locally: it is neither the explicit-form construction nor
ES2022's semantics, and it is not a proof of the result that Eng and Seiller state and omit (a
∗-autonomous category of conducts and vehicles, ES2020, p. 17).

**The proof** (#58 issuecomment-7135447752 and issuecomment-7135824748). The frozen cut of `X` and
`Y` is the frozen contraction of `X ⊎ Y`, which presents `Y ⊎ X`. The two frozen cuts of the wired
cut are coherent (`two_cuts_coherent`, `LocalisedStellar.TwoCuts`): `Φ` is cut with the cut of the
wiring and `Ψ`, which the symmetry of the frozen cut turns into the cut of `Ψ` and the wiring, and
the wiring of `B` is that of `B^⊥` read from the other end (`wiring_dual_equivalent`,
`LocalisedStellar.CanonicalIdentity`).

**Its contract here** (stated in full in `LocalisedStellar.Core`).
- Item 1 [H3]: the library's ray-injective execution, under `hMGU`, through the frozen contraction.
- Items 4–9 [H1–H4]: the membership of placements, in `IsArrow.comp` and `wiredCut_swap`.
- Item 10: the polarised cut wiring.
Items 2 and 3 enter only through the frozen contraction: located rays, and the colours of the sites
of the cut formula.

**Changes from the research proofs.** The statements are the probes', with `hMGU` first in
`wiredCut_swap`. `IsMorphism.relocate` is new: the probes build its proof where they need it.

**Scope.** The localised, restricted reconstruction of `LocalisedStellar.Core`: counting classes, on
the library's ray-injective execution, #292's linear base and stable sites. Not ES2022 as printed,
and no equivalence with ES2022's semantics is claimed. MLL without units.

**Not here.** The admissibility of composites, and the admissible arrows
(`LocalisedStellar.Admissibility`). The other laws of the composition of arrows (associativity in
its two forms, equivariance, exchange, units) are not ported here; associativity of the wired cut is
`wiredCut_assoc` (`LocalisedStellar.WiredCut`). Statements of the research probes
`Probe/PolycategoryArrows.lean` (arrows), `Probe/MorphismDuality.lean` (commutativity) and
`Probe/CanonicalRetraction.lean` (`wiredCut_congr_equivalent`), of branch
`research/c3-v0-formula-associativity`, unchanged.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar

open SourceStellar

/-! ## Arrows over a placement -/

section Arrows

/-- **An arrow over an apart placement**: a member of its interpretation. Its *entries* are the
formulas of the placement, at their addresses. With the two entries `A^⊥` and `B` it is a morphism
`A → B` (`IsMorphism`). -/
structure IsArrow (Θ : Placement) (Φ : RawConstellation signature) : Prop where
  apart : PlacedApart Θ
  mem : placed Θ Φ

section Equality

variable {Θ Θ' : Placement} {Φ Φ' : RawConstellation signature} {ρ : SiteRelocation}

/-- **A morphism is an arrow over two entries.** -/
theorem isMorphism_iff_isArrow {A B : Formula} {a b : SequentVertex} :
    IsMorphism A B a b Φ ↔ IsArrow [(A.dual, a), (B, b)] Φ :=
  ⟨fun h => ⟨h.apart, h.mem⟩, fun h => ⟨h.apart, h.mem⟩⟩

/-- **Being an arrow respects the equality**, up to the sites of plain rays. -/
theorem IsArrow.congr (h : PlainSiteEquivalent Φ Φ') : IsArrow Θ Φ ↔ IsArrow Θ Φ' :=
  ⟨fun hf => ⟨hf.apart, h.placed_iff.mp hf.mem⟩, fun hf => ⟨hf.apart, h.placed_iff.mpr hf.mem⟩⟩

/-- **Exchange**: an arrow does not see the order of its entries. -/
theorem IsArrow.perm (p : Θ.Perm Θ') (h : IsArrow Θ Φ) : IsArrow Θ' Φ :=
  ⟨PlacedApart.perm p.symm h.apart, placed_perm p h.mem⟩

/-- **A relocation that moves the entries moves the arrows.** -/
theorem IsArrow.relocate (h : MovesPlacement ρ Θ Θ') (hf : IsArrow Θ Φ) :
    IsArrow Θ' (ρ.relocate Φ) :=
  ⟨h.placedApart hf.apart, h.placed_iff.mpr hf.mem⟩

/-- **And the morphisms**: the two-entry case. -/
theorem IsMorphism.relocate {A B : Formula} {a b a₁ b₁ : SequentVertex}
    (h : MovesPlacement ρ [(A.dual, a), (B, b)] [(A.dual, a₁), (B, b₁)])
    (hf : IsMorphism A B a b Φ) : IsMorphism A B a₁ b₁ (ρ.relocate Φ) :=
  isMorphism_iff_isArrow.mpr ((isMorphism_iff_isArrow.mp hf).relocate h)

end Equality

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {A : Formula} {w v : SequentVertex} {Γ Δ : Placement} {f g : RawConstellation signature}

/-- **Composition of arrows**: for an arrow `f` over `(A, w), Γ` and an arrow `g` over
`(A^⊥, v), Δ`, all the addresses apart, the wired cut is an arrow over `Γ, Δ`. -/
theorem IsArrow.comp (hap : PlacedApart ((A, w) :: (A, v) :: (Γ ++ Δ)))
    (hf : IsArrow ((A, w) :: Γ) f) (hg : IsArrow ((A.dual, v) :: Δ) g) :
    IsArrow (Γ ++ Δ) (wiredCut hMGU A w v f g) :=
  ⟨hap.tail.tail, wiredCut_mem hMGU hap hf.mem hg.mem⟩

end Arrows

/-! ## The wired cut respects presentations, and is commutative -/

section Commutativity

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {A B : Formula} {w v b b' : SequentVertex} {Γ Δ : Placement}
  {f f' g g' : RawConstellation signature}

/-- **The wired cut respects presentations**, in both arguments. Nothing is asked of the
constellations. -/
theorem wiredCut_congr_equivalent (hf : f.PresentationEquivalent f')
    (hg : g.PresentationEquivalent g') :
    (wiredCut hMGU B b b' f g).PresentationEquivalent (wiredCut hMGU B b b' f' g') :=
  frozenCut_congr hMGU (frozenCut_congr hMGU hf ⟨RawConstellation.PresentationEquiv.refl _⟩) hg

/-- **The frozen cut is symmetric**, up to presentation. Nothing is asked of the constellations. -/
theorem frozenCut_comm (L : StableSite → Prop) (X Y : RawConstellation signature) :
    (frozenCut hMGU L X Y).PresentationEquivalent (frozenCut hMGU L Y X) :=
  frozenContraction_congr hMGU ⟨RawConstellation.disjointUnion_comm X Y⟩

/-- **The frozen cut at one address is symmetric**: the cut of `X` and `Y` along `B` is that of `Y`
and `X` along `B^⊥`, at the same address, up to presentation. Nothing is asked of `X` or `Y`. -/
theorem frozenCut_swap (B : Formula) (w : SequentVertex) (X Y : RawConstellation signature) :
    (frozenCut hMGU (formulaSites B w) X Y).PresentationEquivalent
      (frozenCut hMGU (formulaSites B.dual w) Y X) := by
  rw [formulaSites_dual]
  exact frozenCut_comm hMGU _ X Y

/-- **The wired cut is symmetric**, up to presentation: for members `Φ` of `⊢ B, Γ` and `Ψ` of
`⊢ B^⊥, Δ`, all the addresses apart, the wired cut of `Φ` and `Ψ` along `B` is that of `Ψ` and `Φ`
along `B^⊥`, with the two addresses exchanged. By the coherence of the two cuts with the wiring, the
symmetry of the frozen cut, and that of the wiring. -/
theorem wiredCut_swap {Φ Ψ : RawConstellation signature}
    (hap : PlacedApart ((B, b) :: (B, b') :: (Γ ++ Δ))) (hΦ : placed ((B, b) :: Γ) Φ)
    (hΨ : placed ((B.dual, b') :: Δ) Ψ) :
    (wiredCut hMGU B b b' Φ Ψ).PresentationEquivalent (wiredCut hMGU B.dual b' b Ψ Φ) := by
  obtain ⟨e₁⟩ := (two_cuts_coherent hMGU (Δ' := []) (by rw [List.nil_append]; exact hap) hΦ
    (placed_wiring hap) hΨ).2.2
  obtain ⟨e₂⟩ := frozenCut_comm hMGU (formulaSites B b) Φ
    (frozenCut hMGU (formulaSites B b') (wiring B b b') Ψ)
  obtain ⟨e₃⟩ := frozenCut_comm hMGU (formulaSites B b') (wiring B b b') Ψ
  obtain ⟨d⟩ := wiring_dual_equivalent B b b'
  obtain ⟨e₄⟩ := frozenCut_congr hMGU (L := formulaSites B b') (X := Ψ) (Y := wiring B b b')
    ⟨RawConstellation.PresentationEquiv.refl Ψ⟩ ⟨d.symm⟩
  obtain ⟨e₅⟩ := frozenCut_congr hMGU (L := formulaSites B b) (Y := Φ) ⟨e₃.trans e₄⟩
    ⟨RawConstellation.PresentationEquiv.refl Φ⟩
  show (frozenCut hMGU (formulaSites B b') (frozenCut hMGU (formulaSites B b) Φ (wiring B b b'))
    Ψ).PresentationEquivalent (frozenCut hMGU (formulaSites B.dual b)
      (frozenCut hMGU (formulaSites B.dual b') Ψ (wiring B.dual b' b)) Φ)
  rw [formulaSites_dual, formulaSites_dual]
  exact ⟨(e₁.trans e₂).trans e₅⟩

/-- **(CO), commutativity of the composition of arrows**, up to presentation: the case of
`wiredCut_swap` for arrows. -/
theorem comp_comm (hap : PlacedApart ((A, w) :: (A, v) :: (Γ ++ Δ)))
    (hf : IsArrow ((A, w) :: Γ) f) (hg : IsArrow ((A.dual, v) :: Δ) g) :
    (wiredCut hMGU A w v f g).PresentationEquivalent (wiredCut hMGU A.dual v w g f) :=
  wiredCut_swap hMGU hap hf.mem hg.mem

end Commutativity

end TranscendentalSyntax.MLL.LocalisedStellar
