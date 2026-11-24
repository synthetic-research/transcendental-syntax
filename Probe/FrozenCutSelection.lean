import Probe.TreeExecutionFreeze

/-!
# Probe (#58, C3), task C5: which selection executes the frozen cut

Research probe, never merged. The model's cut executes with every stable site selected
(`selectStable`); the contraction of C1 selects the colours of a set of sites
(`siteColours L`). This module compares the two on a constellation `R`.

**The result** (`execution_selectStable_equiv_contracted`). If every link of `R` for
`selectStable` is at a site of `L` (every ray in such a link has a colour of `siteColours L`), then
`rayInjectiveExecutionRaw hMGU R selectStable` and `rayInjectiveExecutionRaw hMGU R (siteColours L)`
are equivalent presentations, and so are the former and `contracted hMGU R (siteColours L)`. The
two selections then give `R` the same links, and the library's `rayInjectiveExecutionRaw_reselect`
applies: correct saturated classes, free rays and principal solutions depend on the selection only
through the links (saturation is the absence of a linkable free port, and a ray with a selected
colour but no partner is a free ray that keeps its colour, under either selection). No locatedness
is needed; `links_of_located` gives the located form, where `R` has no link at a site outside `L`.

**The hypothesis is needed** (`selection_not_equivalent`): for the pair `[+ℓ(X)] ⊎ [−ℓ(X)]`, with no
site selected (`L = ∅`), the execution for `selectStable` has exactly one star (one class), while
the execution for `siteColours ∅` has two stars, so no equivalence of presentations relates them.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar.FrozenCutSelection

open SourceStellar
open TreeExecution

/-! ## Selections with the same links -/

section SameLinks

variable {σ : Signature} {R : RawConstellation σ} {S B : Bool → Nat → Prop}

/-- **Every link for `S` at a ray with a colour of `B` makes `S` and `B` give the same links**, for a
smaller selection `B`: a link is between two rays, each with a colour of `B` (by symmetry of the
hypothesis), so it is a link for `B`; and a link for `B` is one for `S`. -/
theorem sameLinks_of_links_in (hBS : ∀ p f, B p f → S p f)
    (hlink : ∀ {i j : Nat} (r : IndexedRay R i) (s : IndexedRay R j), Dual S r.value s.value →
      HasSelectedColour B r.value) : R.SameLinks S B :=
  fun r s => ⟨fun hd => ⟨hlink r s hd, hlink s r hd.symm, hd.2.2⟩, fun hd => Dual.mono hBS hd⟩

end SameLinks

/-! ## C5 -/

section Selection

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {L₁ L : StableSite → Prop} {R : RawConstellation signature}

/-- **C5: the execution with every stable site selected is the execution for the colours of
`L`**, when every link of `R` for `selectStable` is between rays with a colour of `siteColours L`;
and so it is presented by the contracted constellation of C1. -/
theorem execution_selectStable_equiv_contracted
    (hlink : ∀ {i j : Nat} (r : IndexedRay R i) (s : IndexedRay R j),
      Dual selectStable r.value s.value → HasSelectedColour (siteColours L₁) r.value) :
    (rayInjectiveExecutionRaw hMGU R selectStable).PresentationEquivalent
        (rayInjectiveExecutionRaw hMGU R (siteColours L₁)) ∧
      (rayInjectiveExecutionRaw hMGU R selectStable).PresentationEquivalent
        (contracted hMGU R (siteColours L₁)) := by
  have h : R.SameLinks selectStable (siteColours L₁) :=
    sameLinks_of_links_in (siteColours_le L₁) hlink
  have e₁ : (rayInjectiveExecutionRaw hMGU R selectStable).PresentationEquivalent
      (rayInjectiveExecutionRaw hMGU R (siteColours L₁)) :=
    ⟨rayInjectiveExecutionRaw_reselect hMGU h⟩
  obtain ⟨e₁'⟩ := e₁
  obtain ⟨e₂⟩ := execution_presentationEquivalent hMGU (R := R) (B := siteColours L₁)
  exact ⟨⟨e₁'⟩, ⟨e₁'.trans e₂⟩⟩

/-- **The payload of a located ray that is a site ray is plain.** -/
theorem plainTerm_of_located_siteRay (hR : Located L R) {i : Nat} (r : IndexedRay R i) {b : Bool}
    {ℓ : StableSite} {t : Term signature} (h : r.value = siteRay b ℓ t) : PlainTerm t := by
  rcases hR _ _ _ r.rayRef_eq with ⟨b', ℓ', t', -, ht', e⟩ | hp
  · rw [h] at e
    exact (siteRay_inj e).2.2 ▸ ht'
  · rw [h] at hp
    exact absurd hp siteRay_not_plain

/-- **The located form of the hypothesis of C5**: if every link of the located `R` for `selectStable`
is at a site of `L₁`, i.e. `R` has no link at a site outside `L₁`, then each linked ray has a colour
of `L₁`. -/
theorem links_of_located (hR : Located L R)
    (hout : ∀ {i j : Nat} (r : IndexedRay R i) (s : IndexedRay R j) (b : Bool) (ℓ : StableSite)
      (t : Term signature), r.value = siteRay b ℓ t → Dual selectStable r.value s.value → L₁ ℓ) :
    ∀ {i j : Nat} (r : IndexedRay R i) (s : IndexedRay R j), Dual selectStable r.value s.value →
      HasSelectedColour (siteColours L₁) r.value := by
  intro i j r s hd
  obtain ⟨c, ℓ, t, t', -, -, ht, -, hr, -, -⟩ :=
    dual_located (hR _ _ _ r.rayRef_eq) (hR _ _ _ s.rayRef_eq) hd
  rw [hr, hasSelectedColour_siteRay ht]
  exact hout r s c ℓ t hr hd

/-- **C5, located form**: if the located `R` has no link at a site outside `L₁`, its execution with
every stable site selected is presented by its execution for `siteColours L₁`, and by the contracted
constellation. -/
theorem execution_selectStable_equiv_of_located (hR : Located L R)
    (hout : ∀ {i j : Nat} (r : IndexedRay R i) (s : IndexedRay R j) (b : Bool) (ℓ : StableSite)
      (t : Term signature), r.value = siteRay b ℓ t → Dual selectStable r.value s.value → L₁ ℓ) :
    (rayInjectiveExecutionRaw hMGU R selectStable).PresentationEquivalent
        (rayInjectiveExecutionRaw hMGU R (siteColours L₁)) ∧
      (rayInjectiveExecutionRaw hMGU R selectStable).PresentationEquivalent
        (contracted hMGU R (siteColours L₁)) :=
  execution_selectStable_equiv_contracted hMGU (links_of_located hR hout)

end Selection

/-! ## The hypothesis is needed -/

section Necessary

/-- **Executions with equivalent presentations have classes in bijection**, so each has exactly one
class exactly when the other has. -/
theorem singleClass_iff_of_executions {σ : Signature}
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    {R R' : RawConstellation σ} {S S' : Bool → Nat → Prop}
    (e : (rayInjectiveExecutionRaw hMGU R S).PresentationEquivalent
      (rayInjectiveExecutionRaw hMGU R' S')) : R.SingleClass S ↔ R'.SingleClass S' := by
  have key : ∀ {T T' : RawConstellation σ} {A A' : Bool → Nat → Prop},
      (rayInjectiveExecutionRaw hMGU T A).PresentationEquivalent
        (rayInjectiveExecutionRaw hMGU T' A') → T.SingleClass A → T'.SingleClass A' := by
    rintro T T' A A' ⟨e⟩ ⟨d, hd⟩
    let b := (rayInjectiveExecutionRaw_occurrences hMGU (Φ := T) (A := A)).symm.trans
      (e.occurrence.trans (rayInjectiveExecutionRaw_occurrences hMGU (Φ := T') (A := A')))
    refine ⟨b.forward d, fun d' => ?_⟩
    have := hd (b.backward d')
    rw [← this, b.rightInv]
  obtain ⟨e⟩ := e
  exact ⟨key ⟨e⟩, key ⟨e.symm⟩⟩

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- The pair `[+ℓ(X)] ⊎ [−ℓ(X)]`, linked at the site `ℓ` for every stable colour. -/
abbrev linkedPair (ℓ : StableSite) : RawConstellation signature :=
  (oneRay true ℓ X).disjointUnion (oneRay false ℓ X)

/-- No colour is selected when no site is. -/
theorem not_hasSelectedColour_emptySites {t : Term signature} :
    ¬ HasSelectedColour (siteColours (fun _ => False)) t := by
  intro h
  exact not_hasSelectedColour_none (HasSelectedColour.mono (fun _ _ ⟨_, h, _⟩ => h) h)

/-- **The hypothesis of C5 is needed**: for the pair `[+ℓ(X)] ⊎ [−ℓ(X)]`, linked at `ℓ`, the
execution with every stable site selected is one empty star, while the execution for no site
(`siteColours (fun _ => False)`, so with no link selected) has both stars; no equivalence of
presentations relates them. -/
theorem selection_not_equivalent (ℓ : StableSite) :
    ¬ (rayInjectiveExecutionRaw hMGU (linkedPair ℓ) selectStable).PresentationEquivalent
      (rayInjectiveExecutionRaw hMGU (linkedPair ℓ) (siteColours (fun _ => False))) := by
  intro h
  have hs : (linkedPair ℓ).SingleClass selectStable :=
    (orthogonal_pair plainTerm_X plainTerm_X (unifiable_X X) : Orthogonal (· = ℓ)
      (oneRay true ℓ X) (oneRay (!true) ℓ X)).2
  have hs' := (singleClass_iff_of_executions hMGU h).mp hs
  have hN : (linkedPair ℓ).SupportBelow 2 := fun n hn => by
    rcases isSome_oneRay_union hn with h | ⟨h1, h2⟩
    · omega
    · have := RawConstellation.ofList_isSome_iff.mp h2; simp at this; omega
  have hnone : ∀ (a b : Nat × Nat) (x y : Term signature), (linkedPair ℓ).rayRef a.1 a.2 = some x →
      (linkedPair ℓ).rayRef b.1 b.2 = some y → ¬ Dual (siteColours (fun _ => False)) x y :=
    fun _ _ _ _ _ _ hd => not_hasSelectedColour_emptySites hd.1
  obtain ⟨⟨o⟩, heq⟩ := (RawConstellation.singleClass_iff_of_noLink hnone hN).mp hs'
  have h0 : ((linkedPair ℓ) 0).isSome := rfl
  have h1 : ((linkedPair ℓ) 1).isSome := rfl
  have := heq ⟨0, h0⟩ ⟨1, h1⟩
  simp at this

end Necessary

end TranscendentalSyntax.MLL.LocalisedStellar.FrozenCutSelection
