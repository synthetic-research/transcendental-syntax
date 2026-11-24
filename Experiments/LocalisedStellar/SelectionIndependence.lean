import Experiments.LocalisedStellar.ForestContraction
import Experiments.LocalisedStellar.SiteColours

/-!
# The localised stellar model: executing with every site selected, and with the linked sites only

When every link of a constellation is at the sites of `L₁`, executing it with every stable site
selected is executing it for the colours of `L₁`, in the localised stellar model ((V0) in #58, C3).
So the contraction for `L₁` presents the execution for the model's own selection. Like the rest of
the model, this is an experimental alternative in the blueprint's sense (role X), not ES2022 as
printed; (c) stays the established reconstruction in the main library.

**What it proves.**
- *Selections with the same links* (over any signature). If every link for a selection `S` is at a
  ray with a colour of a smaller selection `B`, then `S` and `B` give the same links
  (`sameLinks_of_hasSelectedColour`).
- *The execution* (`execution_selectStable_equiv_contracted`). If every link of `R` for
  `selectStable` is at a ray with a colour of `L₁`, the execution of `R` for `selectStable` is
  presentation-equivalent to the one for `siteColours L₁`, and to the contracted constellation.
- *Located constellations* (`hasSelectedColour_of_located_links`). The hypothesis holds for a
  located `R` with no link at a site outside `L₁`.

**The proof** (#58 issuecomment-7129047558). The two selections give `R` the same links, and the
execution depends on the selection only through the links: a selected ray with no partner is a free
ray that keeps its colour, under either (the main library's `rayInjectiveExecutionRaw_reselect`).

**Its contract here** (stated in full in `LocalisedStellar.Core`).
- Item 1 [H3]: the library's ray-injective execution.
- Item 2 [H4]: located rays and their links, in `hasSelectedColour_of_located_links` only.
- Item 3 is not used: it compares selections of every site colour, and `siteColours L₁` selects
  those of `L₁` only.
No universe, orthogonality, behaviour or test enters. Most general unifiers (`hMGU`, as in the
library's execution) are used in `execution_selectStable_equiv_contracted` only.

**The hypothesis on the links cannot be dropped.** For the pair `[+ℓ(X)] ⊎ [−ℓ(X)]` and `L₁` empty,
the execution for `selectStable` has no ray, every ray being linked, and the one for `siteColours
L₁` is the pair itself (`selection_not_equivalent`, in
`LocalisedStellar.ContractionCounterexamples`).

**Changes from the research proofs.** The statements are those of the probe, with these renamings:
`sameLinks_of_hasSelectedColour` (the probe's `sameLinks_of_links_in`) and
`hasSelectedColour_of_located_links` (`links_of_located`).

**Scope.** Under the library's ray-injective execution, at stable sites. Not ES2022 as printed, and
no equivalence with ES2022's semantics is claimed.

Statements of the research probe `Probe/FrozenCutSelection.lean` (branch
`research/c3-v0-formula-associativity`, unchanged).
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar

open SourceStellar

/-! ## Selections with the same links -/

section SameLinks

variable {σ : Signature} {R : RawConstellation σ} {S B : Bool → Nat → Prop}

/-- **If every link for `S` is at a ray with a colour of `B`, `S` and `B` give the same links**, for
a smaller selection `B`: a link is between two rays, each with a colour of `B` (by symmetry of the
hypothesis), so it is a link for `B`; and a link for `B` is one for `S`. -/
theorem sameLinks_of_hasSelectedColour (hBS : ∀ p f, B p f → S p f)
    (hlink : ∀ {i j : Nat} (r : IndexedRay R i) (s : IndexedRay R j), Dual S r.value s.value →
      HasSelectedColour B r.value) : R.SameLinks S B :=
  fun r s => ⟨fun hd => ⟨hlink r s hd, hlink s r hd.symm, hd.2.2⟩, fun hd => Dual.mono hBS hd⟩

end SameLinks

/-! ## Every stable site selected, against the sites of `L₁` -/

section Selection

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {L₁ : StableSite → Prop} {R : RawConstellation signature}

/-- **The execution with every stable site selected is the execution for the colours of `L₁`**, when
every link of `R` for `selectStable` is between rays with a colour of `L₁`; and so the contracted
constellation presents it. -/
theorem execution_selectStable_equiv_contracted
    (hlink : ∀ {i j : Nat} (r : IndexedRay R i) (s : IndexedRay R j),
      Dual selectStable r.value s.value → HasSelectedColour (siteColours L₁) r.value) :
    (rayInjectiveExecutionRaw hMGU R selectStable).PresentationEquivalent
        (rayInjectiveExecutionRaw hMGU R (siteColours L₁)) ∧
      (rayInjectiveExecutionRaw hMGU R selectStable).PresentationEquivalent
        (contracted hMGU R (siteColours L₁)) := by
  have h : R.SameLinks selectStable (siteColours L₁) :=
    sameLinks_of_hasSelectedColour (siteColours_le_selectStable L₁) hlink
  have e₁ := rayInjectiveExecutionRaw_reselect hMGU h
  obtain ⟨e₂⟩ := execution_equiv_contracted hMGU (R := R) (B := siteColours L₁)
  exact ⟨⟨e₁⟩, ⟨e₁.trans e₂⟩⟩

end Selection

/-! ## Located constellations -/

section Located

variable {L₁ L : StableSite → Prop} {R : RawConstellation signature}

/-- **If the located `R` has no link at a site outside `L₁`, each linked ray has a colour of
`L₁`.** -/
theorem hasSelectedColour_of_located_links (hR : Located L R)
    (hout : ∀ {i j : Nat} (r : IndexedRay R i) (s : IndexedRay R j) (b : Bool) (ℓ : StableSite)
      (t : Term signature), r.value = siteRay b ℓ t → Dual selectStable r.value s.value → L₁ ℓ) :
    ∀ {i j : Nat} (r : IndexedRay R i) (s : IndexedRay R j), Dual selectStable r.value s.value →
      HasSelectedColour (siteColours L₁) r.value := by
  intro i j r s hd
  obtain ⟨c, ℓ, t, t', -, -, ht, -, hr, -, -⟩ :=
    dual_located (hR _ _ _ r.rayRef_eq) (hR _ _ _ s.rayRef_eq) hd
  rw [hr, hasSelectedColour_siteRay_iff ht]
  exact hout r s c ℓ t hr hd

end Located

end TranscendentalSyntax.MLL.LocalisedStellar
