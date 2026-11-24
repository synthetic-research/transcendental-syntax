import Probe.EmptyStar
import Probe.SequentTestSide

/-!
# Probe (research only, #58 C3): every star of a sequent member holds a site

Stage 6 of the formula-associativity probes (branch `research/c3-v0-formula-associativity`). For
a member `Φ` of `placed Θ`, `Θ` apart and nonempty, every star of `Φ` holds a ray of the member
sign (`placed_holdsSite`, `sequent_holdsSite`): `HoldsSite Φ (placedSign Θ) k ℓ` for some site
`ℓ`. This is #378's `tests_holdsSite` on the member's side, at placement generality.

- The proof. The generic adapted test `G` of the placement is a test of it with a ray of the test
  sign at every site (`placedAdaptedTest_sides`); `Φ` is a test side for the test signs (stage 1)
  orthogonal to it, so `G ⊎ Φ` is connected (`GenericSide.frame_tree`). As `Θ` has a site, `G` has
  a star, and every star of `Φ` is reached from it, so it has a link. A link of the frame joins a
  ray of `G`, of the test sign, to a ray of `Φ` of the opposite sign, the member sign
  (`frameLink_of_linkedRefs`): `Φ` has no link inside it.
- `Θ ≠ []` is needed (`sequent_nil_star_holds_no_site`). The empty sequent's interpretation holds
  the constellation with one star and no ray (`emptyStar_mem_sequent_nil`), whose star holds no
  site, and not the empty constellation (`not_empty_mem_sequent_nil`): its one test is `∅`, and an
  empty star beside `∅` is one class, while `∅` beside `∅` is none (stage 0).

Scope: the localised stellar model of `Experiments/LocalisedStellar`, unchanged; counting classes,
on the library's ray-injective execution, #292's linear base and stable sites. No `hMGU` is used.
-/

namespace TranscendentalSyntax.MLL.ProbeFormulaAssociativity

open SourceStellar LocalisedStellar

/-! ## Nonempty placements -/

section Nonempty

/-- **A nonempty placement has a site.** -/
theorem exists_placedSites_of_ne_nil {Θ : Placement} (hne : Θ ≠ []) : ∃ ℓ, placedSites Θ ℓ := by
  cases Θ with
  | nil => exact absurd rfl hne
  | cons c Θ =>
      obtain ⟨ℓ, hℓ⟩ := SitePartition.formulaSites_nonempty c.1 c.2
      exact ⟨ℓ, c, List.mem_cons_self, hℓ⟩

/-- **The root placement of a nonempty sequent is nonempty.** -/
theorem rootPlacement_ne_nil {Γ : List Formula} (hne : Γ ≠ []) (k : Nat) :
    rootPlacement Γ k ≠ [] := by
  cases Γ with
  | nil => exact absurd rfl hne
  | cons C Γ => simp [rootPlacement]

end Nonempty

/-! ## Stage 6: every star of a member holds a site -/

section HoldsSite

/-- **Stage 6, for an apart nonempty placement.** Every star of a member of `placed Θ` holds a ray
of the member sign. -/
theorem placed_holdsSite {Θ : Placement} (hΘ : PlacedApart Θ) (hne : Θ ≠ [])
    {Φ : RawConstellation signature} (h : placed Θ Φ) {k : Nat} (hk : (Φ k).isSome) :
    ∃ ℓ, HoldsSite Φ (placedSign Θ) k ℓ := by
  obtain ⟨gG, -, -⟩ := placedAdaptedTest_sides (fun _ => false) Θ hΘ
  have hpre := placed_testSide hΘ h
  obtain ⟨-, hreach⟩ :=
    gG.frame_tree hpre (h.2 _ (placedAdaptedTest_mem_placedTests (fun _ => false) Θ))
  obtain ⟨ℓ₀, hℓ₀⟩ := exists_placedSites_of_ne_nil hne
  obtain ⟨g, q, v, hgq⟩ := gG.cover ℓ₀ hℓ₀
  obtain ⟨i, r, s', hd⟩ := exists_linked_of_linkReach
    (hreach ⟨2 * g, by simpa only [RawConstellation.disjointUnion_even] using
      RawConstellation.isSome_of_rayRef hgq⟩
      ⟨2 * k + 1, by simpa only [RawConstellation.disjointUnion_odd] using hk⟩)
    (by simp only; omega)
  rcases frameLink_of_linkedRefs gG.vehicleSide hpre (a := (i, r.index.val))
      (b := (2 * k + 1, s'.index.val)) ⟨_, _, r.rayRef_eq, s'.rayRef_eq, hd⟩ with
    ⟨ℓ, k₁, p₁, k₂, p₂, w₁, t₁, -, h2, -, -, e⟩ | ⟨ℓ, k₁, p₁, k₂, p₂, w₁, t₁, -, -, -, e, -⟩
  · simp only [Prod.mk.injEq] at e
    obtain ⟨e₁, -⟩ := e
    obtain rfl : k₂ = k := by omega
    exact ⟨ℓ, p₂, t₁, by simpa only [Bool.not_not] using h2⟩
  · simp only [Prod.mk.injEq] at e
    omega

/-- **Stage 6, for a nonempty sequent.** Every star of a member of `⟦⊢ Γ⟧ᵒ` holds a ray of the
member sign of its root placement. -/
theorem sequent_holdsSite {Γ : List Formula} (hne : Γ ≠ []) {Φ : RawConstellation signature}
    (h : sequent Γ Φ) {k : Nat} (hk : (Φ k).isSome) :
    ∃ ℓ, HoldsSite Φ (placedSign (rootPlacement Γ 0)) k ℓ :=
  placed_holdsSite (rootPlacement_apart Γ 0) (rootPlacement_ne_nil hne 0) h hk

end HoldsSite

/-! ## The empty sequent: why `Θ ≠ []` is needed -/

section Empty

/-- **The empty sequent holds the empty star**: one star with no ray. -/
theorem emptyStar_mem_sequent_nil : sequent [] (emptyStar : RawConstellation signature) := by
  have hU : Universe (placedSites (rootPlacement [] 0)) (emptyStar : RawConstellation signature) :=
    ⟨RawConstellation.linearConstellations_of_noLink
      (fun a b x y hx _ => by rw [emptyStar_rayRef] at hx; cases hx) emptyStar_supportBelow,
     fun k p x hx => by rw [emptyStar_rayRef] at hx; cases hx⟩
  refine ⟨hU, fun T hT => ?_⟩
  change T = emptyConstellation signature at hT
  subst hT
  exact ⟨hU.of_equiv (fun _ h => h) (RawConstellation.disjointUnion_empty_left _).symm,
    (empty_union_singleClass_iff _ _).mpr (emptyStar_singleClass _)⟩

/-- **The empty sequent does not hold the empty constellation**: `∅ ⊎ ∅` has no class. -/
theorem not_empty_mem_sequent_nil : ¬ sequent [] (emptyConstellation signature) := fun h =>
  empty_noClass _ ((empty_union_singleClass_iff _ _).mp (h.2 _ rfl).2).choose

/-- **So stage 6 needs `Θ ≠ []`**: the empty star is a member of the empty sequent, and its one
star holds no site. -/
theorem sequent_nil_star_holds_no_site :
    sequent [] (emptyStar : RawConstellation signature) ∧
      ((emptyStar : RawConstellation signature) 0).isSome ∧
      ∀ ℓ, ¬ HoldsSite (emptyStar : RawConstellation signature) (placedSign (rootPlacement [] 0))
        0 ℓ :=
  ⟨emptyStar_mem_sequent_nil, rfl, fun _ ⟨_, _, h⟩ => by rw [emptyStar_rayRef] at h; cases h⟩

end Empty

end TranscendentalSyntax.MLL.ProbeFormulaAssociativity
