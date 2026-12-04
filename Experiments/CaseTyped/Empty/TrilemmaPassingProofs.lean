import Experiments.CaseTyped.Empty.TrilemmaProofs
import Experiments.CaseTyped.ContextProbe

/-!
# R_c⁰: the trilemma at the located arrows out of `0` that pass a test, proved

(Docstring to be completed.)
-/

namespace TranscendentalSyntax.MLL.CaseTyped.Empty

open SourceStellar

/-! ## The rays of a constellation at `⊢ 0^⊥, C`, and of the cut unions -/

section Rays

/-- **A ray of a relocated constellation is a relocated ray** (copy of
`CaseTyped.EmptyTypeCalibration`'s `exists_rayRef_of_relocate`, private in
`CaseTyped.Empty.TrilemmaProofs` too). -/
private theorem rayRef_of_relocate' (ρ : SiteRelocation) {Φ : RawConstellation signature}
    {j p : Nat} {x : Term signature} (h : (ρ.relocate Φ).rayRef j p = some x) :
    ∃ y, Φ.rayRef j p = some y ∧ x = ρ.ray y := by
  change (Φ.mapRays ρ.ray).rayRef j p = some x at h
  rw [RawConstellation.rayRef_mapRays] at h
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨y, hy, rfl⟩

/-- **The rays of a constellation typed at `⊢ 0^⊥, C`** (support; ledger S0.universe): a site ray
at the output `(1, [])` with a plain payload, or a plain pad. Under Z2 no payload is in `T_0`, so
no ray sits at the input. No choice. -/
theorem rays_of_typed_zero {C : ZeroSort} {Φ : RawConstellation signature}
    (h : Typed emptyBaseSignature (zeroLocation zero C) Φ) {k p : Nat} {x : Term signature}
    (hx : Φ.rayRef k p = some x) :
    (∃ b t, x = LocalisedStellar.siteRay b (rootSite 1) t ∧ PlainTerm t) ∨ PlainTerm x := by
  obtain ⟨Γ, hΓ⟩ := h.rayTyped hx
  rcases hΓ with ⟨b, ℓ, t, rfl, hs, hsort⟩ | hpad
  · rcases arrowLocation_sites.mp hs with rfl | rfl
    · exfalso
      rcases hsort with ⟨τ, hτ, hin⟩ | ⟨hn, -⟩
      · rw [arrowLocation_sortAt_input] at hτ
        cases hτ
        exact not_sortInhabited_base () (sortInhabited_of_inTWith (fun _ _ hv => hv.2) hin)
      · rw [arrowLocation_sortAt_input] at hn
        cases hn
    · refine .inl ⟨b, t, rfl, ?_⟩
      rcases hsort with ⟨τ, -, hin⟩ | ⟨-, hr⟩
      · exact hin.plainTerm
      · exact hr.1
  · exact .inr hpad.1

variable {ρ₀ ρ₁ : SiteRelocation}

/-- **The rays of a member out of `0`, relocated as the composite's first factor** (support; ledger
S1.wire): a site ray at the cut site `(2, [])`, the relocation of one at `(1, [])`, or a plain pad.
No choice beyond the relocation's. -/
theorem relocate_rays_of_typed_zero (hρ : CompositeRelocations ρ₀ ρ₁) {B : ZeroSort}
    {e : RawConstellation signature} (he : Typed emptyBaseSignature (zeroLocation zero B) e)
    {k p : Nat} {y : Term signature} (h : (ρ₀.relocate e).rayRef k p = some y) :
    (∃ b t, y = LocalisedStellar.siteRay b (rootSite 2) t ∧ PlainTerm t ∧
        e.rayRef k p = some (LocalisedStellar.siteRay b (rootSite 1) t)) ∨
      (PlainTerm y ∧ e.rayRef k p = some y) := by
  obtain ⟨x, hx, rfl⟩ := rayRef_of_relocate' ρ₀ h
  rcases rays_of_typed_zero he hx with ⟨b, t, rfl, ht⟩ | hp
  · refine .inl ⟨b, t, ?_, ht, hx⟩
    rw [LocalisedStellar.relocate_siteRay, hρ.2.1]
  · exact .inr ⟨by rw [ρ₀.ray_plain hp]; exact hp, by rw [ρ₀.ray_plain hp]; exact hx⟩

/-- **A site ray of a member out of `0` at its output, relocated** (support; ledger S1.wire): at
the cut site `(2, [])`, in the union with the cut's test at an even index. No choice beyond the
relocation's. -/
theorem rayRef_closureUnion_member (hρ : CompositeRelocations ρ₀ ρ₁)
    {e g T : RawConstellation signature} {k p : Nat} {b : Bool} {t : Term signature}
    (h : e.rayRef k p = some (LocalisedStellar.siteRay b (rootSite 1) t)) :
    (pairUnion (ρ₀.relocate e) (closureTest ρ₁ g T)).rayRef (2 * k) p =
      some (LocalisedStellar.siteRay b (rootSite 2) t) := by
  rw [rayRef_pairUnion, ite_eq_left (by omega), show 2 * k / 2 = k by omega,
    relocate_rayRef_siteRay ρ₀ h, hρ.2.1]

/-- **The rays of a cut union `M ⊎ (K ⊎ g ⊎ T)`, for a one-star `g = [+(0)(x), −(1)(v)]`**
(support; ledger S1.wire): the member's at even indices; R00's wire `K = [+(2)(x), −(3)(x)]` at `1`;
`g`, relocated so that its input is `(3, [])`, at `5`; and the test's star `j` at `4j + 3`. No
choice beyond the relocation's. -/
theorem rayRef_closureUnion (hρ : CompositeRelocations ρ₀ ρ₁) {M T : RawConstellation signature}
    {v : Term signature} {m p : Nat} {y : Term signature}
    (h : (pairUnion M (closureTest ρ₁ (twoRayStar (rootSite 0) X (rootSite 1) v) T)).rayRef m p =
      some y) :
    (m % 2 = 0 ∧ M.rayRef (m / 2) p = some y) ∨
      (m = 1 ∧ ((p = 0 ∧ y = LocalisedStellar.siteRay true (rootSite 2) X) ∨
        (p = 1 ∧ y = LocalisedStellar.siteRay false (rootSite 3) X))) ∨
      (m = 5 ∧ ((p = 0 ∧ y = LocalisedStellar.siteRay true (rootSite 3) X) ∨
        (p = 1 ∧ y = LocalisedStellar.siteRay false (rootSite 1) v))) ∨
      (m % 4 = 3 ∧ T.rayRef (m / 4) p = some y) := by
  rw [rayRef_pairUnion] at h
  split at h
  · rename_i hm
    exact .inl ⟨hm, h⟩
  · rename_i hm
    unfold closureTest at h
    rw [RawConstellation.rayRef_disjointUnion, RawConstellation.rayRef_disjointUnion] at h
    split at h
    · rename_i hm2
      split at h
      · rename_i hm4
        obtain ⟨hj, hp⟩ := wire_negAtom_rayRef 1 (2, []) (3, []) h
        exact .inr (.inl ⟨by omega, hp⟩)
      · rename_i hm4
        obtain ⟨x, hx, rfl⟩ := rayRef_of_relocate' ρ₁ h
        obtain ⟨hj, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩ := twoRayStar_rayRef hx
        · refine .inr (.inr (.inl ⟨by omega, .inl ⟨rfl, ?_⟩⟩))
          rw [LocalisedStellar.relocate_siteRay, hρ.2.2.1]
        · refine .inr (.inr (.inl ⟨by omega, .inr ⟨rfl, ?_⟩⟩))
          rw [LocalisedStellar.relocate_siteRay, hρ.2.2.2]
    · rename_i hm2
      refine .inr (.inr (.inr ⟨by omega, ?_⟩))
      rw [show m / 4 = m / 2 / 2 by omega]
      exact h

/-- **The stars of a cut union `M ⊎ (K ⊎ g ⊎ T)`** (support; ledger S1.wire): the member's at even
indices, `K` at `1`, `g` at `5`, the test's at `4j + 3`. No choice beyond the relocation's. -/
theorem occurs_closureUnion {M T : RawConstellation signature} {v : Term signature} {m : Nat}
    (h : Occurs (pairUnion M (closureTest ρ₁ (twoRayStar (rootSite 0) X (rootSite 1) v) T)) m) :
    (m % 2 = 0 ∧ Occurs M (m / 2)) ∨ m = 1 ∨ m = 5 ∨ (m % 4 = 3 ∧ Occurs T (m / 4)) := by
  unfold Occurs pairUnion RawConstellation.disjointUnion at h
  split at h
  · rename_i hm
    exact .inl ⟨hm, h⟩
  · rename_i hm
    unfold closureTest RawConstellation.disjointUnion at h
    split at h
    · rename_i hm2
      split at h
      · rename_i hm4
        have := wire_negAtom_isSome 1 (2, []) (3, []) h
        exact .inr (.inl (by omega))
      · rename_i hm4
        rw [relocate_isSome] at h
        have := twoRayStar_isSome h
        exact .inr (.inr (.inl (by omega)))
    · rename_i hm2
      refine .inr (.inr (.inr ⟨by omega, ?_⟩))
      show (T (m / 4)).isSome = true
      rw [show m / 4 = m / 2 / 2 by omega]
      exact h

/-- **Distinct roots are distinct sites** (copy of `CaseTyped.Empty.TrilemmaProofs`' private
`rootSite_ne`). -/
private theorem rootSite_ne' {m m' : Nat} (h : m ≠ m') : rootSite m ≠ rootSite m' := fun e => by
  unfold rootSite at e
  injection e with e
  injection e with e
  exact h e

/-- **The site rays of a cut union of a member out of `0`, by site** (support; ledger S1.wire): at
the cut site `(2, [])`, the member's relocated outputs and `K`'s `+(2)(x)`; at `(3, [])`, `K`'s
`−(3)(x)` and `g`'s input `+(3)(x)`; at the output `(1, [])`, `g`'s `−(1)(v)` and the test's rays.
No other site carries a ray. No choice beyond the relocation's. -/
theorem siteRay_closureUnion (hρ : CompositeRelocations ρ₀ ρ₁) {B C : ZeroSort}
    {e T : RawConstellation signature} (he : Typed emptyBaseSignature (zeroLocation zero B) e)
    (hT : Typed emptyBaseSignature (zeroLocation zero C) T) {v : Term signature} {m p : Nat}
    {b : Bool} {ℓ : StableSite} {t : Term signature}
    (h : (pairUnion (ρ₀.relocate e)
      (closureTest ρ₁ (twoRayStar (rootSite 0) X (rootSite 1) v) T)).rayRef m p =
        some (LocalisedStellar.siteRay b ℓ t)) :
    (ℓ = rootSite 2 ∧ ((m % 2 = 0 ∧
        e.rayRef (m / 2) p = some (LocalisedStellar.siteRay b (rootSite 1) t)) ∨
        (m = 1 ∧ p = 0 ∧ b = true ∧ t = X))) ∨
      (ℓ = rootSite 3 ∧ ((m = 1 ∧ p = 1 ∧ b = false ∧ t = X) ∨ (m = 5 ∧ p = 0 ∧ b = true ∧ t = X))) ∨
      (ℓ = rootSite 1 ∧ ((m = 5 ∧ p = 1 ∧ b = false ∧ t = v) ∨
        (m % 4 = 3 ∧ T.rayRef (m / 4) p = some (LocalisedStellar.siteRay b (rootSite 1) t)))) := by
  rcases rayRef_closureUnion hρ h with ⟨hm, hM⟩ | ⟨rfl, ⟨rfl, hy⟩ | ⟨rfl, hy⟩⟩ |
      ⟨rfl, ⟨rfl, hy⟩ | ⟨rfl, hy⟩⟩ | ⟨hm, hT'⟩
  · rcases relocate_rays_of_typed_zero hρ he hM with ⟨b', t', hy, -, he'⟩ | ⟨hp, -⟩
    · obtain ⟨rfl, rfl, rfl⟩ := LocalisedStellar.siteRay_inj hy
      exact .inl ⟨rfl, .inl ⟨hm, he'⟩⟩
    · exact absurd hp LocalisedStellar.siteRay_not_plain
  · obtain ⟨rfl, rfl, rfl⟩ := LocalisedStellar.siteRay_inj hy
    exact .inl ⟨rfl, .inr ⟨rfl, rfl, rfl, rfl⟩⟩
  · obtain ⟨rfl, rfl, rfl⟩ := LocalisedStellar.siteRay_inj hy
    exact .inr (.inl ⟨rfl, .inl ⟨rfl, rfl, rfl, rfl⟩⟩)
  · obtain ⟨rfl, rfl, rfl⟩ := LocalisedStellar.siteRay_inj hy
    exact .inr (.inl ⟨rfl, .inr ⟨rfl, rfl, rfl, rfl⟩⟩)
  · obtain ⟨rfl, rfl, rfl⟩ := LocalisedStellar.siteRay_inj hy
    exact .inr (.inr ⟨rfl, .inl ⟨rfl, rfl, rfl, rfl⟩⟩)
  · rcases rays_of_typed_zero hT hT' with ⟨b', t', hy, -⟩ | hp
    · obtain ⟨rfl, rfl, rfl⟩ := LocalisedStellar.siteRay_inj hy
      exact .inr (.inr ⟨rfl, .inr ⟨hm, hT'⟩⟩)
    · exact absurd hp LocalisedStellar.siteRay_not_plain

/-- **`K` is no alternative of the cut's test** (support; ledger S0.H3c): of the test's stars, `K`
alone holds a `+` ray at the cut site `(2, [])`; `g`'s are at `(3, [])` and the test's at the
output. No choice beyond the relocation's. -/
theorem not_altIn_wire (hρ : CompositeRelocations ρ₀ ρ₁) {C : ZeroSort} {L : Location emptyBaseSignature}
    {M T : RawConstellation signature} (hT : Typed emptyBaseSignature (zeroLocation zero C) T)
    {v : Term signature} (d : StableSite) :
    ¬ AltIn L M (closureTest ρ₁ (twoRayStar (rootSite 0) X (rootSite 1) v) T) 1 d := by
  rintro (⟨h0, -⟩ | ⟨-, -, ⟨p, t, hp⟩, k', hk', ⟨p', t', hp'⟩⟩)
  · exact absurd h0 (by decide)
  · have lift : ∀ {n q u}, (closureTest ρ₁ (twoRayStar (rootSite 0) X (rootSite 1) v) T).rayRef
        n q = some (LocalisedStellar.siteRay true d u) →
        (pairUnion M (closureTest ρ₁ (twoRayStar (rootSite 0) X (rootSite 1) v) T)).rayRef
          (2 * n + 1) q = some (LocalisedStellar.siteRay true d u) := fun {n q u} h => by
      rw [rayRef_pairUnion, ite_eq_right (by omega), show (2 * n + 1) / 2 = n by omega]
      exact h
    have hd : d = rootSite 2 := by
      rcases rayRef_closureUnion hρ (lift hp) with ⟨h, -⟩ | ⟨-, ⟨-, he⟩ | ⟨-, he⟩⟩ |
          ⟨h, -⟩ | ⟨h, -⟩
      · omega
      · exact (LocalisedStellar.siteRay_inj he).2.1
      · exact absurd (LocalisedStellar.siteRay_inj he).1 (by decide)
      · omega
      · omega
    subst hd
    rcases rayRef_closureUnion hρ (lift hp') with ⟨h, -⟩ | ⟨h, -⟩ |
        ⟨-, ⟨-, he⟩ | ⟨-, he⟩⟩ | ⟨-, hT'⟩
    · omega
    · exact hk' (by omega)
    · exact rootSite_ne' (by decide) (LocalisedStellar.siteRay_inj he).2.1
    · exact absurd (LocalisedStellar.siteRay_inj he).1 (by decide)
    · rcases rays_of_typed_zero hT hT' with ⟨b', t'', he, -⟩ | hpl
      · exact rootSite_ne' (by decide) (LocalisedStellar.siteRay_inj he).2.1
      · exact LocalisedStellar.siteRay_not_plain hpl

end Rays

/-! ## Two ways a pair has more than one shadow class -/

section TwoClasses

variable {S : SortSignature} {L : Location S} {M T : RawConstellation signature}

/-- **Two correct saturated diagrams with different numbers of vertices: the pair fails** (support;
ledger S0.psh): a shadow isomorphism is a bijection of vertices, and one shadow class would relate
the two diagrams. No choice. -/
theorem not_pSh_of_vertexCount_lt {δ ε : PairDiagram L M T} (hδ : δ.CorrectSaturated)
    (hε : ε.CorrectSaturated) (hlt : δ.graph.vertexCount < ε.graph.vertexCount) :
    ¬ PSh L M T := by
  rintro ⟨-, rep, -, -, hcov⟩
  obtain ⟨i, hi⟩ := hcov δ hδ
  obtain ⟨j, hj⟩ := hcov ε hε
  have hij : i = j := Fin.ext (by have := i.isLt; have := j.isLt; omega)
  subst hij
  obtain ⟨iso⟩ := hj.trans hi.symm
  have hle := fin_le_of_injective iso.vertex.forward fun x y h => by
    rw [← iso.vertex.leftInv x, h, iso.vertex.leftInv]
  omega

/-- **Two stars, each no alternative and alone a correct saturated diagram: the pair fails**
(support; ledger S0.psh; `Fixtures.fixtureBlankPair_holds`' argument, for any two such stars): a
shadow isomorphism keeps a star that is no alternative, so the two one-star diagrams are in two
shadow classes. No choice. -/
theorem not_pSh_of_two_singles {k₁ k₂ : Nat} (hne : k₁ ≠ k₂) (h₁ : Occurs (pairUnion M T) k₁)
    (h₂ : Occurs (pairUnion M T) k₂)
    (hs₁ : (LinkDiagram.single (pairUnion M T) (DualC L) k₁ h₁).CorrectSaturated)
    (hs₂ : (LinkDiagram.single (pairUnion M T) (DualC L) k₂ h₂).CorrectSaturated)
    (hl₁ : VertexLabelOf L M T k₁ (.star k₁)) (hl₂ : VertexLabelOf L M T k₂ (.star k₂)) :
    ¬ PSh L M T := by
  rintro ⟨-, rep, -, -, hcov⟩
  obtain ⟨i₁, ⟨e₁⟩⟩ := hcov _ hs₁
  obtain ⟨i₂, ⟨e₂⟩⟩ := hcov _ hs₂
  have hi : i₂ = i₁ := Fin.ext (by have := i₁.isLt; have := i₂.isLt; omega)
  subst hi
  have a := (e₁.vertexLabel ⟨0, Nat.one_pos⟩ (.star k₁)).mp hl₁
  have b := (e₂.vertexLabel ⟨0, Nat.one_pos⟩ (.star k₂)).mp hl₂
  have hw : e₂.vertex.forward ⟨0, Nat.one_pos⟩ = e₁.vertex.forward ⟨0, Nat.one_pos⟩ := by
    rw [← e₁.vertex.rightInv (e₂.vertex.forward _)]
    exact congrArg e₁.vertex.forward
      (Fin.ext (Nat.lt_one_iff.mp (e₁.vertex.backward (e₂.vertex.forward ⟨0, Nat.one_pos⟩)).isLt))
  rw [hw] at b
  rcases a with ⟨_, _, ha⟩ | ⟨_, ha⟩
  · cases ha
  · rcases b with ⟨_, _, hb⟩ | ⟨_, hb⟩
    · cases hb
    · have h12 : VertexLabel.star k₁ = .star k₂ := ha.trans hb.symm
      injection h12 with h
      exact hne h

/-- **A site ray has a skeleton key, up to double negation** (support; ledger S0.H3c): its bundle
if its star is an alternative, the ray itself otherwise; whether it is one is not decided, but the
negation of both refutes itself. No choice. -/
theorem not_not_exists_skelOf {m p : Nat} {b : Bool} {ℓ : StableSite} {t : Term signature}
    (hr : (pairUnion M T).rayRef m p = some (LocalisedStellar.siteRay b ℓ t)) :
    ¬¬ ∃ K, SkelOf L M T m p K := fun hn =>
  hn ⟨.ray m p, .inr ⟨fun ⟨d, hd⟩ => hn ⟨.bundle (sideOf m) d ℓ b, .inl ⟨d, hd, b, ℓ, t, hr, rfl⟩⟩,
    rfl⟩⟩

end TwoClasses

/-! ## Case 1: a `−` ray at the output beside another ray there breaks H3_c -/

section CaseOne

variable {ρ₀ ρ₁ : SiteRelocation} {B C : ZeroSort} {e T : RawConstellation signature}
  {v : Term signature}

/-- **A member star that is an alternative at the cut holds a `+` ray at the output** (support;
ledger S0.H3c): its `+` ray at the split's site is a relocated output. No choice beyond the
relocation's. -/
theorem plus_of_altIn_member (hρ : CompositeRelocations ρ₀ ρ₁)
    (he : Typed emptyBaseSignature (zeroLocation zero B) e) {L : Location emptyBaseSignature}
    {Tt : RawConstellation signature} {k : Nat} {d : StableSite}
    (h : AltIn L (ρ₀.relocate e) Tt (2 * k) d) :
    ∃ p t, e.rayRef k p = some (LocalisedStellar.siteRay true (rootSite 1) t) := by
  rcases h with ⟨-, -, ⟨p, t, hp⟩, -⟩ | ⟨h1, -⟩
  · rw [show 2 * k / 2 = k by omega] at hp
    rcases relocate_rays_of_typed_zero hρ he hp with ⟨b, t', hy, -, he'⟩ | ⟨hpl, -⟩
    · obtain ⟨rfl, -, rfl⟩ := LocalisedStellar.siteRay_inj hy
      exact ⟨p, t, he'⟩
    · exact absurd hpl LocalisedStellar.siteRay_not_plain
  · omega

/-- **A `−` ray and a `+` ray at the output break H3_c in every cut union** (support; ledger S0.H3c;
VET report §1.1 (c), case 1: "some −c ray of e has two skeleton partners (K's ray and e's own +c
ray)"): relocated, the `−` ray faces `K`'s `+(2)(x)`, whose key is a ray, `K` being no alternative,
and the member's own `+` ray, whose key is a member's; H3_c (ii) would make them one. No choice
beyond the relocation's. -/
theorem not_h3c_of_minus_plus (hρ : CompositeRelocations ρ₀ ρ₁)
    (he : Typed emptyBaseSignature (zeroLocation zero B) e)
    (hT : Typed emptyBaseSignature (zeroLocation zero C) T) {k₁ p₁ k₂ p₂ : Nat}
    {t₁ t₂ : Term signature}
    (h₁ : e.rayRef k₁ p₁ = some (LocalisedStellar.siteRay false (rootSite 1) t₁))
    (h₂ : e.rayRef k₂ p₂ = some (LocalisedStellar.siteRay true (rootSite 1) t₂)) :
    ¬ H3c (closureLocation zero B C) (ρ₀.relocate e)
      (closureTest ρ₁ (twoRayStar (rootSite 0) X (rootSite 1) v) T) := by
  intro hH
  have hc : (closureLocation zero B C).IsCaseTyped (rootSite 2) :=
    ⟨B, closureLocation_sites zero B C (by omega), (closureLocation_sortAt zero B C).2.2.1⟩
  have hp₁ : PlainTerm t₁ := by
    rcases rays_of_typed_zero he h₁ with ⟨b₀, t₀, hy, ht⟩ | hpl
    · rw [(LocalisedStellar.siteRay_inj hy).2.2]; exact ht
    · exact absurd hpl LocalisedStellar.siteRay_not_plain
  have hp₂ : PlainTerm t₂ := by
    rcases rays_of_typed_zero he h₂ with ⟨b₀, t₀, hy, ht⟩ | hpl
    · rw [(LocalisedStellar.siteRay_inj hy).2.2]; exact ht
    · exact absurd hpl LocalisedStellar.siteRay_not_plain
  have r₁ := rayRef_closureUnion_member (g := twoRayStar (rootSite 0) X (rootSite 1) v) (T := T)
    hρ h₁
  have r₂ := rayRef_closureUnion_member (g := twoRayStar (rootSite 0) X (rootSite 1) v) (T := T)
    hρ h₂
  have rK : (pairUnion (ρ₀.relocate e)
      (closureTest ρ₁ (twoRayStar (rootSite 0) X (rootSite 1) v) T)).rayRef 1 0 =
        some (LocalisedStellar.siteRay true (rootSite 2) X) := by
    rw [rayRef_pairUnion, ite_eq_right (by omega)]
    unfold closureTest
    rw [RawConstellation.rayRef_disjointUnion, RawConstellation.rayRef_disjointUnion]
    exact wire_negAtom_rayRef_zero 1 (2, []) (3, [])
  have hK : SkelOf (closureLocation zero B C) (ρ₀.relocate e)
      (closureTest ρ₁ (twoRayStar (rootSite 0) X (rootSite 1) v) T) 1 0 (.ray 1 0) :=
    .inr ⟨fun ⟨d, hd⟩ => not_altIn_wire hρ hT d hd, rfl⟩
  apply not_not_exists_skelOf (L := closureLocation zero B C) r₁
  rintro ⟨K₀, hK₀⟩
  apply not_not_exists_skelOf (L := closureLocation zero B C) r₂
  rintro ⟨K₂, hK₂⟩
  have hK₂eq := hH.skeleton _ _ _ _ _ _ _ _ _ _ _ hK₀ hK₀
    ⟨_, _, r₁, rK, dualC_of_caseTyped (b := false) hc hp₁ plainTerm_X⟩
    ⟨_, _, r₁, r₂, dualC_of_caseTyped (b := false) hc hp₁ hp₂⟩ hK hK₂
  rcases hK₂ with ⟨d₀, -, b₀, ℓ₀, t₀, -, rfl⟩ | ⟨-, rfl⟩
  · cases hK₂eq
  · injection hK₂eq with h
    omega

/-- **A `−` ray at the output beside another ray there breaks H3_c in every cut union** (support;
ledger S0.H3c; VET report §1.1 (c), case 1: "e has rays of both signs at q, or two −q rays. Then
some −c ray of e has two skeleton partners (K's ray and e's own +c ray), or K's +c(z) has two"):
with a `+` ray, `not_h3c_of_minus_plus`; with a second `−` ray, `K`'s `+(2)(x)` faces both, in one
star (H3_c (iii)) or in two, whose keys are two rays unless one star is an alternative, which then
holds a `+` ray. No choice beyond the relocation's. -/
theorem not_h3c_of_minus (hρ : CompositeRelocations ρ₀ ρ₁)
    (he : Typed emptyBaseSignature (zeroLocation zero B) e)
    (hT : Typed emptyBaseSignature (zeroLocation zero C) T) {k₁ p₁ k₂ p₂ : Nat} {b₂ : Bool}
    {t₁ t₂ : Term signature}
    (h₁ : e.rayRef k₁ p₁ = some (LocalisedStellar.siteRay false (rootSite 1) t₁))
    (h₂ : e.rayRef k₂ p₂ = some (LocalisedStellar.siteRay b₂ (rootSite 1) t₂))
    (hne : k₁ ≠ k₂ ∨ p₁ ≠ p₂) :
    ¬ H3c (closureLocation zero B C) (ρ₀.relocate e)
      (closureTest ρ₁ (twoRayStar (rootSite 0) X (rootSite 1) v) T) := by
  cases b₂
  · intro hH
    have hc : (closureLocation zero B C).IsCaseTyped (rootSite 2) :=
      ⟨B, closureLocation_sites zero B C (by omega), (closureLocation_sortAt zero B C).2.2.1⟩
    have hp : ∀ {k p t}, e.rayRef k p = some (LocalisedStellar.siteRay false (rootSite 1) t) →
        PlainTerm t := fun {k p t} h => by
      rcases rays_of_typed_zero he h with ⟨b₀, t₀, hy, ht⟩ | hpl
      · rw [(LocalisedStellar.siteRay_inj hy).2.2]; exact ht
      · exact absurd hpl LocalisedStellar.siteRay_not_plain
    have r₁ := rayRef_closureUnion_member (g := twoRayStar (rootSite 0) X (rootSite 1) v) (T := T)
      hρ h₁
    have r₂ := rayRef_closureUnion_member (g := twoRayStar (rootSite 0) X (rootSite 1) v) (T := T)
      hρ h₂
    have rK : (pairUnion (ρ₀.relocate e)
        (closureTest ρ₁ (twoRayStar (rootSite 0) X (rootSite 1) v) T)).rayRef 1 0 =
          some (LocalisedStellar.siteRay true (rootSite 2) X) := by
      rw [rayRef_pairUnion, ite_eq_right (by omega)]
      unfold closureTest
      rw [RawConstellation.rayRef_disjointUnion, RawConstellation.rayRef_disjointUnion]
      exact wire_negAtom_rayRef_zero 1 (2, []) (3, [])
    have hP₁ : PartnerC (closureLocation zero B C) (pairUnion (ρ₀.relocate e)
        (closureTest ρ₁ (twoRayStar (rootSite 0) X (rootSite 1) v) T)) 1 0 (2 * k₁) p₁ :=
      ⟨_, _, rK, r₁, dualC_of_caseTyped (b := true) hc plainTerm_X (hp h₁)⟩
    have hP₂ : PartnerC (closureLocation zero B C) (pairUnion (ρ₀.relocate e)
        (closureTest ρ₁ (twoRayStar (rootSite 0) X (rootSite 1) v) T)) 1 0 (2 * k₂) p₂ :=
      ⟨_, _, rK, r₂, dualC_of_caseTyped (b := true) hc plainTerm_X (hp h₂)⟩
    have hK : SkelOf (closureLocation zero B C) (ρ₀.relocate e)
        (closureTest ρ₁ (twoRayStar (rootSite 0) X (rootSite 1) v) T) 1 0 (.ray 1 0) :=
      .inr ⟨fun ⟨d, hd⟩ => not_altIn_wire hρ hT d hd, rfl⟩
    -- A member star that is an alternative holds a `+` ray: the first case.
    have hplus : ∀ {k d}, AltIn (closureLocation zero B C) (ρ₀.relocate e)
        (closureTest ρ₁ (twoRayStar (rootSite 0) X (rootSite 1) v) T) (2 * k) d → False :=
      fun {k d} hd => by
      obtain ⟨p, t, hpt⟩ := plus_of_altIn_member hρ he hd
      exact not_h3c_of_minus_plus hρ he hT h₁ hpt hH
    by_cases hk : k₁ = k₂
    · subst hk
      have hq := hH.oneRayPerStar _ _ _ _ _ hP₁ hP₂
      rcases hne with h | h
      · exact h rfl
      · exact h hq
    · apply not_not_exists_skelOf (L := closureLocation zero B C) r₁
      rintro ⟨K₁, hK₁⟩
      apply not_not_exists_skelOf (L := closureLocation zero B C) r₂
      rintro ⟨K₂, hK₂⟩
      have heq := hH.skeleton _ _ _ _ _ _ _ _ _ _ _ hK hK hP₁ hP₂ hK₁ hK₂
      rcases hK₁ with ⟨d, hd, -⟩ | ⟨-, rfl⟩
      · exact hplus hd
      · rcases hK₂ with ⟨d, hd, -⟩ | ⟨-, rfl⟩
        · exact hplus hd
        · injection heq with h
          omega
  · exact not_h3c_of_minus_plus hρ he hT h₁ h₂

end CaseOne

end TranscendentalSyntax.MLL.CaseTyped.Empty
