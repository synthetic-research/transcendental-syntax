import TranscendentalSyntax.StructureIsomorphism

/-!
# A linking's vehicle determines the linking

#58 (C3), item 4 of §6 of the proof-like completeness study. Two linkings of the leaves of one
`⊢ Γ` whose vehicles are equivalent presentations are the same linking up to the order of the
pairs and the orientation of each pair (`linkingVehicle_injective`). With the converse
(`linkingVehicle_presentationEquivalent`) it is an iff (`linkingVehicle_presentationEquivalent_iff`).
The reading is presentation-theoretic: `PresentationEquivalent` is a bijection of occurrences,
so multiplicities are included, and the vehicles' rays are at the stable sites. The proof uses no
`linearBase` membership, `FiniteClasses`, `hMGU` or execution result: it is a fact about how
linking vehicles encode their linkings.

- **A link star is its two sites, unordered** (`linkStar_variantMap`). A variant map between
  `[+s_u(X), +s_v(X)]` and `[+s_{u'}(X), +s_{v'}(X)]` renames variables and reindexes the two
  rays. A renaming keeps each ray's site (`site_eq_of_rename_stableRay`), and address sites of
  distinct vertices differ, so `(u', v')` is `(u, v)` or `(v, u)`.
- **Vehicles.** An equivalence of presentations sends the star of each pair of `L` to the star of
  a pair of `L'`, so each pair of `L` is in `L'` in one orientation or the other
  (`mem_of_linkingVehicle_presentationEquiv`). The ends of a linking are distinct, and two
  linkings of `Γ` have the same length, so `L` is `L'` up to orientation and order
  (`UnorientedPerm.of_ends_nodup`). No list permutation is built from the bijection of
  occurrences: membership, distinct ends and the lengths suffice.
- **Proof-likeness determines the linking** (`LocatedProofLike.linkEquiv`): two linkings
  witnessing #315's `LocatedProofLike Γ Φ` (ES2022 Def 6.9 read at the stable sites; a reading,
  not the source's definition) are equal up to `LinkEquiv`.

**Not claimed.** Anything about constellations that do not present the vehicle of a linking of
one sequent; sets of entries (where equal stars would be identified).
-/

namespace TranscendentalSyntax.MLL

open SourceStellar ProofLikeStructure

/-- **A renaming keeps a stable ray's site.** -/
theorem site_eq_of_rename_stableRay {ρ : Nat → Nat} {b b' : Bool} {ℓ ℓ' : StableSite}
    (h : Term.rename ρ (stableRay b ℓ) = stableRay b' ℓ') : ℓ = ℓ' := by
  unfold stableRay colouredBy Term.rename at h
  injection h with h₁
  injection h₁ with _ hc
  exact StableSite.colour_injective hc

theorem vertex_eq_of_rename_linkRay {ρ : Nat → Nat} {w w' : SequentVertex}
    (h : Term.rename ρ (stableRay true (.address w)) = stableRay true (.address w')) : w = w' := by
  have := site_eq_of_rename_stableRay h
  injection this

/-- **A link star is its two sites, unordered**: a variant map between the link stars at
`(u, v)` and at `(u', v')` makes `(u', v')` one of `(u, v)` and `(v, u)`. -/
theorem linkStar_variantMap {u v u' v' : SequentVertex}
    (m : (linkStar u v).VariantMap (linkStar u' v')) : (u', v') = (u, v) ∨ (u', v') = (v, u) := by
  have h0 := m.maps ⟨0, Nat.zero_lt_succ 1⟩
  have h1 := m.maps ⟨1, Nat.lt_succ_self 1⟩
  have hne : m.rays.forward ⟨0, Nat.zero_lt_succ 1⟩ ≠ m.rays.forward ⟨1, Nat.lt_succ_self 1⟩ := fun h => by
    have := congrArg m.rays.backward h
    rw [m.rays.leftInv, m.rays.leftInv] at this
    exact Nat.zero_ne_one (congrArg Fin.val this)
  revert h0 h1 hne
  generalize m.rays.forward ⟨0, Nat.zero_lt_succ 1⟩ = i
  generalize m.rays.forward ⟨1, Nat.lt_succ_self 1⟩ = j
  intro h0 h1 hne
  match i, j, h0, h1, hne with
  | ⟨0, _⟩, ⟨0, _⟩, _, _, hne => exact absurd rfl hne
  | ⟨1, _⟩, ⟨1, _⟩, _, _, hne => exact absurd rfl hne
  | ⟨0, _⟩, ⟨1, _⟩, h0, h1, _ =>
      left
      rw [vertex_eq_of_rename_linkRay h0, vertex_eq_of_rename_linkRay h1]
  | ⟨1, _⟩, ⟨0, _⟩, h0, h1, _ =>
      right
      rw [vertex_eq_of_rename_linkRay h0, vertex_eq_of_rename_linkRay h1]

theorem linkingVehicle_apply (L : Links) (i : Nat) :
    linkingVehicle L i = (L[i]?).map fun e => linkStar e.1 e.2 := by
  simp [linkingVehicle, RawConstellation.ofList]

/-- **Each pair of `L` is a pair of `L'`, in one orientation or the other**, when their vehicles
are equivalent presentations. -/
theorem mem_of_linkingVehicle_presentationEquiv {L L' : Links}
    (e : (linkingVehicle L).PresentationEquiv (linkingVehicle L')) :
    ∀ p ∈ L, p ∈ L' ∨ (p.2, p.1) ∈ L' := by
  intro p hp
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
  have hsome : (linkingVehicle L i).isSome := by simp [linkingVehicle_apply, hi]
  let o : (linkingVehicle L).Occurrence := ⟨i, hsome⟩
  have m := e.star o
  generalize e.occurrence.forward o = o' at m
  obtain ⟨j, hj⟩ := o'
  have hj' : j < L'.length := by
    rw [linkingVehicle_apply] at hj
    rcases Nat.lt_or_ge j L'.length with h | h
    · exact h
    · simp [List.getElem?_eq_none h] at hj
  have hs : (linkingVehicle L).starAt o = linkStar L[i].1 L[i].2 := by
    simp [RawConstellation.starAt, o, linkingVehicle_apply, hi]
  have hs' : (linkingVehicle L').starAt ⟨j, hj⟩ = linkStar L'[j].1 L'[j].2 := by
    simp [RawConstellation.starAt, linkingVehicle_apply, hj']
  rw [hs, hs'] at m
  rcases linkStar_variantMap m with h | h
  · have h' : L'[j] = L[i] := h
    exact .inl (h' ▸ List.getElem_mem hj')
  · have h' : L'[j] = (L[i].2, L[i].1) := h
    exact .inr (h' ▸ List.getElem_mem hj')

theorem linkingEnds_length : ∀ L : Links, (L.flatMap fun e => [e.1, e.2]).length = 2 * L.length
  | [] => rfl
  | _ :: L => by
      rw [List.flatMap_cons, List.length_append, linkingEnds_length L, List.length_cons]
      simp only [List.length_cons, List.length_nil]
      omega

/-- **Vehicle injectivity**: two linkings of the leaves of `⊢ Γ` whose vehicles are equivalent
presentations (counting occurrences, so multiplicities included, at the stable sites) are equal up
to the order of their pairs and the orientation of each pair. -/
theorem linkingVehicle_injective {Γ : List Formula} {L L' : Links} (hL : IsLinking Γ L)
    (hL' : IsLinking Γ L')
    (h : (linkingVehicle L).PresentationEquivalent (linkingVehicle L')) : LinkEquiv L L' := by
  obtain ⟨e⟩ := h
  refine UnorientedPerm.linkEquiv (UnorientedPerm.of_ends_nodup
    (hL.nodup_iff.mpr (leafVertices_nodup Γ 0)) (mem_of_linkingVehicle_presentationEquiv e) ?_)
  have := hL.length_eq.trans hL'.length_eq.symm
  rw [linkingEnds_length, linkingEnds_length] at this
  omega

/-- **Up to presentation, the vehicle of a linking of `⊢ Γ` is the linking up to `LinkEquiv`**:
vehicle injectivity, with #315's converse. -/
theorem linkingVehicle_presentationEquivalent_iff {Γ : List Formula} {L L' : Links}
    (hL : IsLinking Γ L) (hL' : IsLinking Γ L') :
    (linkingVehicle L).PresentationEquivalent (linkingVehicle L') ↔ LinkEquiv L L' :=
  ⟨linkingVehicle_injective hL hL', linkingVehicle_presentationEquivalent⟩

/-- **Proof-likeness determines the linking**, up to `LinkEquiv`: two linkings of `⊢ Γ` whose
vehicles both present `Φ` (#315's `LocatedProofLike`, ES2022 Def 6.9 read at the stable sites; a
reading, not the source's definition) are equal up to order and orientation. -/
theorem LocatedProofLike.linkEquiv {Γ : List Formula} {Φ : RawConstellation signature}
    {L L' : Links} (hL : IsLinking Γ L) (hL' : IsLinking Γ L')
    (hΦ : Φ.PresentationEquivalent (linkingVehicle L))
    (hΦ' : Φ.PresentationEquivalent (linkingVehicle L')) : LinkEquiv L L' := by
  obtain ⟨e⟩ := hΦ
  obtain ⟨e'⟩ := hΦ'
  exact linkingVehicle_injective hL hL' ⟨e.symm.trans e'⟩

end TranscendentalSyntax.MLL
