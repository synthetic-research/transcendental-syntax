import Experiments.LocalisedStellar.WiringRelocation

/-!
# The localised stellar model: the unit laws, exactly on the admissible entries

The canonical identity is a unit for the wired cut exactly at the entries where an arrow is
admissible, in the localised stellar model ((V0) in #58, C3), under the library's assumption on
unification (`hMGU`): there up to presentation, and elsewhere not even up to the sites of plain
rays. Like the rest of the model, this is an experimental alternative in the blueprint's sense
(role X), not ES2022 as printed; (c) stays the established reconstruction in the main library.

**What it defines and proves.**
- *The unit laws for arrows, in arbitrary contexts.* (U1) (`comp_identity`): an arrow over
  `(A, w), Γ` that is admissible at the entry `(A, w)`, cut there with the canonical identity of
  `A`, is the arrow with that entry relocated, up to presentation; nothing is asked at the other
  entries. (U2) is the same on the other side (`identity_comp`). The exact domain:
  ```lean
  theorem comp_identity_iff
      (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
      {A : Formula} {x y w : SequentVertex} {ρ : SiteRelocation} {Γ : Placement}
      {f : RawConstellation signature} (hap : PlacedApart ((A, w) :: (A, x) :: (A, y) :: Γ))
      (hf : IsArrow ((A, w) :: Γ) f) (hρ : MovesPlacement ρ ((A, w) :: Γ) ((A, y) :: Γ)) :
      PlainSiteEquivalent (wiredCut hMGU A w x f (etaWires A.dual x y)) (ρ.relocate f) ↔
        AdmissibleAt A w f
  ```
- *Morphisms* (two-entry cases). A morphism `f : A → B` is *left-invariant* (`IsLeftInvariant`)
  when its composite with the canonical identity of `B` is `f` with its output relocated, up to
  the sites of plain rays, and *right-invariant* (`IsRightInvariant`) likewise at its input. Then
  `leftInvariant_iff`, `rightInvariant_iff`: left-invariant if and only if admissible at the output,
  right-invariant if and only if admissible at the input; `isAdmissible_iff_invariant`: admissible
  if and only if both. On the admissible side the laws hold up to presentation
  (`wiredCut_canonicalIdentity_left`, `wiredCut_canonicalIdentity_right`).
- *The middle insertion, in arbitrary contexts* (`insert_identity_ctx`), up to presentation: for an
  arrow `f` over `(B, b), Γ` and any constellation `g`, inserting the canonical identity of `B`
  between them changes nothing, the two outer interface addresses kept. Nothing is asked of `f`
  besides membership, and nothing at all of `g`.
- *The two cuts agree on an admissible interface*, up to presentation: the wired cut of `Φ` and `Ψ`
  is the frozen cut at one address, of `Φ` relocated to `Ψ`'s address when `Φ` is admissible at the
  cut formula (`wiredCut_of_admissible_left`), of `Ψ` relocated to `Φ`'s when `Ψ` is
  (`wiredCut_of_admissible_right`); for morphisms (`comp_of_admissible_output`,
  `comp_of_admissible_input`), and for admissible ones in both readings (`admissible_comp_cuts`).

**What it does not say.** The identity is the canonical one (`etaWires`,
`LocalisedStellar.CanonicalIdentity`), at given apart addresses, with a relocation of the end that
moves. (U1) fails for an arrow that is not admissible at the entry (`comp_identity_iff`, and for
morphisms `identity_law_fails_morphism`, `LocalisedStellar.IdentityFailures`). The middle insertion
for any `g` is for the wired cut only: for the frozen cut at one address the inserted identity adds
a wiring, and there `LocalisedStellar.RawCut` proves the insertion for two members, up to the sites
of plain rays (`frozenCut_insert_identity`); nothing is claimed for other `g`, or up to
presentation. The two cuts on an admissible interface, above, are at different addresses: at the
address of `Ψ` when `Φ` is admissible, at that of `Φ` when `Ψ` is. When neither member is
admissible, the two cuts agree up to the sites of plain rays, at either address and for all members
(`wiredCut_same_frozenCut`, `wiredCut_same_frozenCut_right`, `LocalisedStellar.RawCut`). Whether
they agree up to presentation is not formalised: by hand, they do not. The Lean witness in
`LocalisedStellar.RawCut` (`raw_wired_not_equivalent`) is of another case: `Ψ` admissible and `Φ`
not, where the raw cut at the address of `Ψ`, with `Φ` relocated, is not the wired cut up to
presentation, while `wiredCut_of_admissible_right` puts the raw cut at the address of `Φ`. No
category is claimed here: these are the unit laws, and the category of the admissible morphisms,
with its laws, is in `LocalisedStellar.AdmissibleCategory`. No coherence laws, no units of the
tensor, no freeness, no cut elimination on derivations. Freezing is the model's operation, not
ES2022's. The closest precedent is Girard's explicit forms (Transcendental syntax I, revised 2016,
§2.4), which replace residual colours by uncoloured duplicates: there for the residues of all
correct diagrams, with one duplicate for each colour, here only for what the saturated classes
leave, with the site kept and the sign dropped. With them Girard states the Church–Rosser property
for several cuts and anticipates the compositionality of cut (§4.2). The model realises that
programme locally: it is neither the explicit-form construction nor ES2022's semantics, and it is
not a proof of the result that Eng and Seiller state and omit (a ∗-autonomous category of conducts
and vehicles, ES2020, p. 17).

**The proof** (#58 issuecomment-7134282713, issuecomment-7135824748, issuecomment-7135098916 and
issuecomment-7135447752). The canonical identity presents the wiring
(`canonicalIdentity_equivalent_wiring`), so each of the two cuts of the wired cut with it relocates
(`frozenCut_wiring_equivalent`); (U2) is (U1) commuted (`comp_comm`). The exact domain: the
composite is admissible at the moved entry, as the identity is (`admissibleAt_wiredCut_right`), and
admissibility does not see the equality or the relocation. The middle insertion: two wirings in a
row are one (`frozenCut_wiring_wiring`). The two cuts: cutting with the wiring relocates, and the
wired cut is commutative (`wiredCut_swap`).

**Its contract here** (stated in full in `LocalisedStellar.Core`): that of
`LocalisedStellar.WiringRelocation`, through its theorems.

**Changes from the research proofs.** The probes prove the morphism forms on their own: the left law
from the lemma of the wiring twice, and the characterisations through the sign profiles of fixed
points (`fixed_point_admissible_left`, `_right` and `fixed_point_admissible`, not ported). Here the
laws are proved once, for arrows in arbitrary contexts, and the morphism forms are their two-entry
cases: `wiredCut_canonicalIdentity_left` of (U1), `wiredCut_canonicalIdentity_right` of (U2),
`leftInvariant_iff` and `rightInvariant_iff` of the exact domain. The probes' `wiredCut_identity` is
`comp_identity`. `hMGU` comes first in `comp_identity`, `identity_comp` and `comp_identity_iff`,
where the probe puts it after the formula, the addresses and the relocation; `MovesPlacement` is the
probes' `Moves`, and `exists_movesPlacement` their `exists_moves_head`.

**Scope.** The localised, restricted reconstruction of `LocalisedStellar.Core`: counting classes, on
the library's ray-injective execution, #292's linear base and stable sites. Not ES2022 as printed,
and no equivalence with ES2022's semantics is claimed. MLL without units.

**Not here.** Which objects have identities (`LocalisedStellar.IdentityCriterion`), and the category
of the admissible morphisms (`LocalisedStellar.AdmissibleCategory`). Statements of the research
probes `Probe/PolycategoryArrows.lean` (the unit laws for arrows), `Probe/IdentityAdmissible.lean`
(for morphisms), `Probe/AdmissibleFixedPoints.lean` (invariance), `Probe/ArrowNormalisation.lean`
(`insert_identity_ctx`) and `Probe/AdmissibleCuts.lean` (the two cuts), of branch
`research/c3-v0-formula-associativity`, unchanged.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar

open SourceStellar

/-! ## The unit laws for arrows -/

section Units

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {A : Formula} {x y w : SequentVertex} {ρ : SiteRelocation} {Γ : Placement}
  {f : RawConstellation signature}

/-- **(U1), the unit law**, up to presentation: an arrow over `(A, w), Γ` that is admissible at the
entry `(A, w)`, cut there with the canonical identity of `A`, is the arrow with that entry relocated
from `w` to `y`. Nothing is asked at the other entries. -/
theorem comp_identity (hap : PlacedApart ((A, w) :: (A, x) :: (A, y) :: Γ))
    (hf : IsArrow ((A, w) :: Γ) f) (hA : AdmissibleAt A w f)
    (hρ : MovesPlacement ρ ((A, w) :: Γ) ((A, y) :: Γ)) :
    (wiredCut hMGU A w x f (etaWires A.dual x y)).PresentationEquivalent (ρ.relocate f) := by
  obtain ⟨ρ₁, h₁, -⟩ := exists_movesPlacement (Θ := (A, w) :: Γ) (Θ' := (A, x) :: Γ) rfl
    (placedApart_of_addresses hap) (placedApart_of_addresses hap) []
    fun _ _ _ hc => absurd hc List.not_mem_nil
  obtain ⟨ρ₂, h₂, -⟩ := exists_movesPlacement (Θ := (A, x) :: Γ) (Θ' := (A, y) :: Γ) rfl
    (placedApart_of_addresses hap) (placedApart_of_addresses hap) []
    fun _ _ _ hc => absurd hc List.not_mem_nil
  have hf₁ : placed ((A, x) :: Γ) (ρ₁.relocate f) := h₁.placed_iff.mpr hf.mem
  have hA₁ : AdmissibleAt A x (ρ₁.relocate f) := (admissibleAt_relocate hf.mem.1.2 h₁.head).mpr hA
  obtain ⟨e₁⟩ := frozenCut_wiring_equivalent hMGU (placedApart_of_addresses hap) hf.mem hA h₁
  obtain ⟨e₂⟩ := frozenCut_wiring_equivalent hMGU hap.tail hf₁ hA₁ h₂
  obtain ⟨e⟩ := frozenCut_congr hMGU (L := formulaSites A x) ⟨e₁⟩
    (canonicalIdentity_equivalent_wiring A x y)
  have hrel : ρ₂.relocate (ρ₁.relocate f) = ρ.relocate f := by
    rw [SiteRelocation.relocate_comp]
    exact (h₁.comp h₂).relocate_eq hρ hf.mem.1.2
  rw [hrel] at e₂
  exact ⟨e.trans e₂⟩

/-- **(U2)**, up to presentation: the canonical identity of `A`, cut with an arrow that is
admissible at the entry `(A, w)`, is the arrow with that entry relocated. From (U1) and (CO). -/
theorem identity_comp (hap : PlacedApart ((A, w) :: (A, x) :: (A, y) :: Γ))
    (hf : IsArrow ((A, w) :: Γ) f) (hA : AdmissibleAt A w f)
    (hρ : MovesPlacement ρ ((A, w) :: Γ) ((A, y) :: Γ)) :
    (wiredCut hMGU A.dual x w (etaWires A.dual x y) f).PresentationEquivalent (ρ.relocate f) := by
  have hid := etaWires_isAdmissibleArrow A (hap.tail.head (A, y) List.mem_cons_self)
  obtain ⟨e₁⟩ := comp_comm hMGU (Δ := [(A, y)]) (placedApart_of_addresses hap) hf hid.arrow
  obtain ⟨e₂⟩ := comp_identity hMGU hap hf hA hρ
  exact ⟨e₁.symm.trans e₂⟩

/-- **The exact domain of the unit law**: an arrow over `(A, w), Γ`, cut with the canonical identity
of `A`, is the arrow with that entry relocated, up to the sites of plain rays, if and only if it is
admissible at that entry. -/
theorem comp_identity_iff (hap : PlacedApart ((A, w) :: (A, x) :: (A, y) :: Γ))
    (hf : IsArrow ((A, w) :: Γ) f) (hρ : MovesPlacement ρ ((A, w) :: Γ) ((A, y) :: Γ)) :
    PlainSiteEquivalent (wiredCut hMGU A w x f (etaWires A.dual x y)) (ρ.relocate f) ↔
      AdmissibleAt A w f := by
  constructor
  · intro e
    have hid := etaWires_isAdmissibleArrow A (hap.tail.head (A, y) List.mem_cons_self)
    have h₁ := (admissibleAt_wiredCut_right hMGU (Δ := [(A, y)]) (placedApart_of_addresses hap)
      hf.mem hid.arrow.mem (c := (A, y)) List.mem_cons_self).mpr
        (hid.admissible (A, y) (List.mem_cons_of_mem _ List.mem_cons_self))
    exact (admissibleAt_relocate hf.mem.1.2 hρ.head).mp ((admissibleAt_plainSite e).mp h₁)
  · exact fun hA => PlainSiteEquivalent.of_equivalent (comp_identity hMGU hap hf hA hρ)

/-- **The middle insertion, in arbitrary contexts**, up to presentation: for an arrow `f` over
`(B, b), Γ` and any constellation `g`, inserting the canonical identity of `B` between them changes
nothing, when the two outer interface addresses are kept. Nothing is asked of `f` besides
membership, and nothing at all of `g`. -/
theorem insert_identity_ctx {B : Formula} {b b₁ b₂ b' : SequentVertex}
    (hap : PlacedApart ((B, b) :: (B, b₁) :: (B, b₂) :: (B, b') :: Γ))
    (hf : IsArrow ((B, b) :: Γ) f) (g : RawConstellation signature) :
    (wiredCut hMGU B b₂ b' (wiredCut hMGU B b b₁ f (etaWires B.dual b₁ b₂))
      g).PresentationEquivalent (wiredCut hMGU B b b' f g) := by
  -- the identity presents a wiring, and two wirings in a row are one
  obtain ⟨a₁⟩ := frozenCut_congr hMGU (L := formulaSites B b₁)
    (X := frozenCut hMGU (formulaSites B b) f (wiring B b b₁))
    ⟨RawConstellation.PresentationEquiv.refl _⟩ (canonicalIdentity_equivalent_wiring B b₁ b₂)
  obtain ⟨a₂⟩ := frozenCut_wiring_wiring hMGU (w₁ := b₁) (w₂ := b₂)
    (placedApart_of_addresses hap) hf.mem
  obtain ⟨e₁⟩ := wiredCut_congr_equivalent hMGU (B := B) (b := b₂) (b' := b') (g := g) (g' := g)
    ⟨a₁.trans a₂⟩ ⟨RawConstellation.PresentationEquiv.refl _⟩
  obtain ⟨e₂⟩ := frozenCut_congr hMGU (L := formulaSites B b') (Y := g) (Y' := g)
    (frozenCut_wiring_wiring hMGU (w₁ := b₂) (w₂ := b') (placedApart_of_addresses hap) hf.mem)
    ⟨RawConstellation.PresentationEquiv.refl _⟩
  exact ⟨e₁.trans e₂⟩

end Units

/-! ## Morphisms: the unit laws hold exactly on the admissible ones -/

section Morphisms

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {A B : Formula} {a a₀ a₁ b b' c : SequentVertex} {f : RawConstellation signature}
  {ρ : SiteRelocation}

/-- **`f : A → B` is left-invariant** under the canonical identity of `B`, at the addresses `b'` and
`c`: the composite of `f` with it is `f`, with its output relocated from `b` to `c` and its input
kept, up to the sites of plain rays. -/
def IsLeftInvariant (A B : Formula) (a b b' c : SequentVertex)
    (f : RawConstellation signature) : Prop :=
  ∃ ρ : SiteRelocation, MovesPlacement ρ [(A.dual, a), (B, b)] [(A.dual, a), (B, c)] ∧
    PlainSiteEquivalent (wiredCut hMGU B b b' f (etaWires B.dual b' c)) (ρ.relocate f)

/-- **`f : A → B` is right-invariant** under the canonical identity of `A`, at the addresses `a₀`
and `a₁`: the composite of it with `f` is `f`, with its input relocated from `a` to `a₀` and its
output kept, up to the sites of plain rays. -/
def IsRightInvariant (A B : Formula) (a₀ a₁ a b : SequentVertex)
    (f : RawConstellation signature) : Prop :=
  ∃ ρ : SiteRelocation, MovesPlacement ρ [(A.dual, a), (B, b)] [(A.dual, a₀), (B, b)] ∧
    PlainSiteEquivalent (wiredCut hMGU A a₁ a (etaWires A.dual a₀ a₁) f) (ρ.relocate f)

/-- **The left law**, up to presentation: the composite of a morphism that is admissible at its
output with the canonical identity is the morphism, with its output relocated. The case of (U1) at
the entry `B`. -/
theorem wiredCut_canonicalIdentity_left
    (hap : PlacedApart [(A.dual, a), (B, b), (B.dual, b'), (B, c)]) (hf : IsMorphism A B a b f)
    (hB : AdmissibleAt B b f) (hρ : MovesPlacement ρ [(A.dual, a), (B, b)] [(A.dual, a), (B, c)]) :
    (wiredCut hMGU B b b' f (etaWires B.dual b' c)).PresentationEquivalent (ρ.relocate f) :=
  comp_identity hMGU (Γ := [(A.dual, a)]) (placedApart_of_addresses hap)
    ⟨placedApart_of_addresses hap, placed_perm (List.Perm.swap _ _ _) hf.mem⟩ hB
    (.cons B hρ.tail.head (.cons _ hρ.head .nil))

/-- **The right law**, up to presentation: the composite of the canonical identity with a morphism
that is admissible at its input is the morphism, with its input relocated. The case of (U2) at the
entry `A^⊥`. -/
theorem wiredCut_canonicalIdentity_right
    (hap : PlacedApart [(A.dual, a₀), (A, a₁), (A.dual, a), (B, b)]) (hf : IsMorphism A B a b f)
    (hA : AdmissibleAt A.dual a f)
    (hρ : MovesPlacement ρ [(A.dual, a), (B, b)] [(A.dual, a₀), (B, b)]) :
    (wiredCut hMGU A a₁ a (etaWires A.dual a₀ a₁) f).PresentationEquivalent (ρ.relocate f) := by
  have e := identity_comp hMGU (A := A.dual) (x := a₁) (y := a₀) (Γ := [(B, b)])
    (placedApart_of_addresses hap) ⟨hf.apart, hf.mem⟩ hA hρ
  rwa [← etaWires_dual, Formula.dual_dual] at e

/-- **The left law characterised**: a morphism is left-invariant under the canonical identity if
and only if it is admissible at its output. Then the law holds up to presentation
(`wiredCut_canonicalIdentity_left`). -/
theorem leftInvariant_iff (hap : PlacedApart [(A.dual, a), (B, b), (B.dual, b'), (B, c)])
    (hf : IsMorphism A B a b f) : IsLeftInvariant hMGU A B a b b' c f ↔ AdmissibleAt B b f := by
  constructor
  · rintro ⟨ρ, hρ, e⟩
    exact (comp_identity_iff hMGU (Γ := [(A.dual, a)]) (placedApart_of_addresses hap)
      ⟨placedApart_of_addresses hap, placed_perm (List.Perm.swap _ _ _) hf.mem⟩
      (.cons B hρ.tail.head (.cons _ hρ.head .nil))).mp e
  · intro hB
    obtain ⟨ρ, hρ, -⟩ := exists_movesPlacement (Θ := [(A.dual, a), (B, b)])
      (Θ' := [(A.dual, a), (B, c)]) rfl hf.apart (placedApart_of_addresses hap) []
      fun _ _ _ hc => absurd hc List.not_mem_nil
    exact ⟨ρ, hρ,
      PlainSiteEquivalent.of_equivalent (wiredCut_canonicalIdentity_left hMGU hap hf hB hρ)⟩

/-- **The right law characterised**: a morphism is right-invariant under the canonical identity if
and only if it is admissible at its input. -/
theorem rightInvariant_iff (hap : PlacedApart [(A.dual, a₀), (A, a₁), (A.dual, a), (B, b)])
    (hf : IsMorphism A B a b f) :
    IsRightInvariant hMGU A B a₀ a₁ a b f ↔ AdmissibleAt A.dual a f := by
  -- the right law is (U1) at the entry `A^⊥`, commuted
  have hid := etaWires_isAdmissibleArrow A.dual (x := a₁) (y := a₀) fun ℓ h₁ h₂ =>
    hap.head (A, a₁) List.mem_cons_self ℓ h₂ h₁
  obtain ⟨E⟩ := comp_comm hMGU (A := A.dual) (w := a) (v := a₁) (Γ := [(B, b)])
    (Δ := [(A.dual, a₀)]) (placedApart_of_addresses hap) ⟨hf.apart, hf.mem⟩ hid.arrow
  rw [← etaWires_dual, Formula.dual_dual] at E
  have key : ∀ σ : SiteRelocation, MovesPlacement σ [(A.dual, a), (B, b)] [(A.dual, a₀), (B, b)] →
      (PlainSiteEquivalent (wiredCut hMGU A a₁ a (etaWires A.dual a₀ a₁) f) (σ.relocate f) ↔
        AdmissibleAt A.dual a f) := fun σ hσ => by
    have h := comp_identity_iff hMGU (A := A.dual) (x := a₁) (y := a₀) (Γ := [(B, b)])
      (placedApart_of_addresses hap) ⟨hf.apart, hf.mem⟩ hσ
    rw [← etaWires_dual] at h
    exact ⟨fun e => h.mp ((PlainSiteEquivalent.of_equivalent ⟨E⟩).trans e),
      fun hA => (PlainSiteEquivalent.of_equivalent ⟨E⟩).symm.trans (h.mpr hA)⟩
  constructor
  · rintro ⟨ρ, hρ, e⟩
    exact (key ρ hρ).mp e
  · intro hA
    obtain ⟨ρ, hρ, -⟩ := exists_movesPlacement (Θ := [(A.dual, a), (B, b)])
      (Θ' := [(A.dual, a₀), (B, b)]) rfl hf.apart (placedApart_of_addresses hap) []
      fun _ _ _ hc => absurd hc List.not_mem_nil
    exact ⟨ρ, hρ, (key ρ hρ).mpr hA⟩

/-- **On both sides**: a morphism is admissible if and only if it is left-invariant and
right-invariant. -/
theorem isAdmissible_iff_invariant
    (hap : PlacedApart [(A.dual, a), (B, b), (B.dual, b'), (B, c)])
    (hap' : PlacedApart [(A.dual, a₀), (A, a₁), (A.dual, a), (B, b)]) (hf : IsMorphism A B a b f) :
    IsAdmissible A B a b f ↔
      IsLeftInvariant hMGU A B a b b' c f ∧ IsRightInvariant hMGU A B a₀ a₁ a b f :=
  ⟨fun h => ⟨(leftInvariant_iff hMGU hap hf).mpr h.output,
      (rightInvariant_iff hMGU hap' hf).mpr h.input⟩,
    fun h => ⟨hf, (rightInvariant_iff hMGU hap' hf).mp h.2, (leftInvariant_iff hMGU hap hf).mp h.1⟩⟩

end Morphisms

/-! ## The two cuts agree on an admissible interface -/

section Cuts

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {A B C : Formula} {w w' a b b' c : SequentVertex} {Γ Δ : Placement}
  {Φ Ψ f g : RawConstellation signature} {ρ σ : SiteRelocation}

/-- **On the left**: the wired cut of a member `Φ` of `⊢ A, Γ` that is admissible at `A` with any
constellation is, up to presentation, the frozen cut at one address of `Φ`, relocated to the second
interface address, with it. -/
theorem wiredCut_of_admissible_left (hap : PlacedApart ((A, w) :: (A, w') :: Γ))
    (hΦ : placed ((A, w) :: Γ) Φ) (hA : AdmissibleAt A w Φ)
    (hρ : MovesPlacement ρ ((A, w) :: Γ) ((A, w') :: Γ)) (Ψ : RawConstellation signature) :
    (wiredCut hMGU A w w' Φ Ψ).PresentationEquivalent
      (frozenCut hMGU (formulaSites A w') (ρ.relocate Φ) Ψ) :=
  frozenCut_congr hMGU (frozenCut_wiring_equivalent hMGU hap hΦ hA hρ)
    ⟨RawConstellation.PresentationEquiv.refl Ψ⟩

/-- **On the right**: the wired cut of a member `Φ` of `⊢ A, Γ` with a member `Ψ` of `⊢ A^⊥, Δ` that
is admissible at `A^⊥` is, up to presentation, the frozen cut at one address of `Φ` with `Ψ`,
relocated to the first interface address. -/
theorem wiredCut_of_admissible_right (hap : PlacedApart ((A, w) :: (A, w') :: (Γ ++ Δ)))
    (hΦ : placed ((A, w) :: Γ) Φ) (hΨ : placed ((A.dual, w') :: Δ) Ψ)
    (hA : AdmissibleAt A.dual w' Ψ) (hρ : MovesPlacement ρ ((A.dual, w') :: Δ) ((A.dual, w) :: Δ)) :
    (wiredCut hMGU A w w' Φ Ψ).PresentationEquivalent
      (frozenCut hMGU (formulaSites A w) Φ (ρ.relocate Ψ)) := by
  obtain ⟨e₁⟩ := wiredCut_swap hMGU hap hΦ hΨ
  obtain ⟨e₂⟩ := wiredCut_of_admissible_left hMGU (A := A.dual) (w := w') (w' := w) (Γ := Δ)
    (placedApart_of_addresses hap) hΨ hA hρ Φ
  obtain ⟨e₃⟩ := frozenCut_comm hMGU (formulaSites A.dual w) (ρ.relocate Ψ) Φ
  rw [formulaSites_dual] at e₂ e₃
  exact ⟨(e₁.trans e₂).trans e₃⟩

/-- **For a morphism `f : A → B` that is admissible at its output**, its composite with `g` is, up
to presentation, the frozen cut at the address `b'` of `g`. -/
theorem comp_of_admissible_output (hap : PlacedApart [(A.dual, a), (B, b), (B.dual, b'), (C, c)])
    (hf : IsMorphism A B a b f) (hB : AdmissibleAt B b f)
    (hρ : MovesPlacement ρ [(A.dual, a), (B, b)] [(A.dual, a), (B, b')]) :
    (wiredCut hMGU B b b' f g).PresentationEquivalent
      (frozenCut hMGU (formulaSites B b') (ρ.relocate f) g) :=
  wiredCut_of_admissible_left hMGU (Γ := [(A.dual, a)]) (placedApart_of_addresses hap)
    (placed_perm (List.Perm.swap _ _ _) hf.mem) hB (.cons B hρ.tail.head (.cons _ hρ.head .nil)) g

/-- **For a morphism `g : B → C` that is admissible at its input**, the composite of `f : A → B`
with it is, up to presentation, the frozen cut at the address `b` of `f`. -/
theorem comp_of_admissible_input (hap : PlacedApart [(A.dual, a), (B, b), (B.dual, b'), (C, c)])
    (hf : IsMorphism A B a b f) (hg : IsMorphism B C b' c g) (hB : AdmissibleAt B.dual b' g)
    (hσ : MovesPlacement σ [(B.dual, b'), (C, c)] [(B.dual, b), (C, c)]) :
    (wiredCut hMGU B b b' f g).PresentationEquivalent
      (frozenCut hMGU (formulaSites B b) f (σ.relocate g)) :=
  wiredCut_of_admissible_right hMGU (Γ := [(A.dual, a)]) (Δ := [(C, c)])
    (placedApart_of_addresses hap) (placed_perm (List.Perm.swap _ _ _) hf.mem) hg.mem hB hσ

/-- **For admissible morphisms**, the composite can be read with either cut, at either of the two
interface addresses, up to presentation. -/
theorem admissible_comp_cuts (hap : PlacedApart [(A.dual, a), (B, b), (B.dual, b'), (C, c)])
    (hf : IsAdmissible A B a b f) (hg : IsAdmissible B C b' c g)
    (hρ : MovesPlacement ρ [(A.dual, a), (B, b)] [(A.dual, a), (B, b')])
    (hσ : MovesPlacement σ [(B.dual, b'), (C, c)] [(B.dual, b), (C, c)]) :
    (wiredCut hMGU B b b' f g).PresentationEquivalent
        (frozenCut hMGU (formulaSites B b') (ρ.relocate f) g) ∧
      (wiredCut hMGU B b b' f g).PresentationEquivalent
        (frozenCut hMGU (formulaSites B b) f (σ.relocate g)) :=
  ⟨comp_of_admissible_output hMGU hap hf.morphism hf.output hρ,
    comp_of_admissible_input hMGU hap hf.morphism hg.morphism hg.input hσ⟩

end Cuts

end TranscendentalSyntax.MLL.LocalisedStellar
