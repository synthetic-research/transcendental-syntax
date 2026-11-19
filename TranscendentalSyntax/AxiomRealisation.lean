import TranscendentalSyntax.LocatedBasis

/-!
# The atomic axiom over a located basis: the realiser condition

The gate that #302's review (section 1) set for #58's C3 programme: does the axiom vehicle lie in
the interpretation of `⊢ X, X^⊥` over a located basis (`LocatedBasis`)? This module is a
reconstruction (#58's evidence label 6), on the library's ray-injective execution, which ES2022
Def 2.16 does not ask for, at the stable sites (`stableLocations`, `selectStable`), in #292's
linear base (`linearBase`: finite support, at most one partner for each ray, finitely many correct
saturated classes, the counting-classes reading). It is not the sources' semantics, and it does not
reproduce ES2022's Thm 6.7 axiom case: it states what that case asks of a basis in this setting.

**The vehicle** (`axiomVehicle`). #294's stable vehicle of the axiom `(0, 1)` whose ends are the
conclusions `0 : X` and `1 : X^⊥` is the one star `ξ = [+s₀(X), +s₁(X)]`, with `sᵢ` the address
site of `(i, ε)` (`ProofStructure.stableAxiomStar?`: `+t.p_c(π·X)` becomes `+ℓ(X)` at the atom's
address site). `AxiomRealisationExamples` (`Calibration`) checks this on a concrete structure. The
reading: `X` at index `0` and `X^⊥` at index `1`, as `LocatedBasis.sequent_axiom` orders them,
and the ray of `X` first, as ES2022 prints `Φ^ax_S = [+t.p_{Xᵢ}(X), +t.p_{Xᵢ^⊥}(X)]`. Both rays
are positive, as in the source and in #294.

**The source.** ES2022 Thm 6.7's axiom case (rendered from page 54) takes a test `Φ₁ ⊎ Φ₂` of
`Ω(Xᵢ, i, X)^⊥ ⊗ Ω(Xᵢ^⊥, i, X)`, with `Φ₁ ∈ Ω(Xᵢ, i, X)^⊥` and `Φ₂ ∈ Ω(Xᵢ^⊥, i, X)`, and argues
"by Definition 6.1 … we have `Φ^ax_S ⊎ Φ₂ ∈ Ω(Xᵢ, i, X)` which is orthogonal to `Φ₁`". So Def 6.1
is used as a realiser condition: the connector star added to a member of one atomic behaviour gives
a member of the other. Thesis §70.17 writes `Ex(Φ^ax_S ⊎ Φ₂)` there, with §70.9's `Ex`.

**Connector adequacy** (`ConnectorAdequate`), the realiser reading, named: for `A = Ω i (0, [])` and
`B = Ω i (1, [])`, every `b ∈ B` with `ξ` added passes every test of `A`, at both sites: for every
`a ∈ A^⊥` (taken at `s₀`), `(a ⊎ b) ⊎ ξ` is linear. It reads the printed "`Φ^ax_S ⊎ Φ₂ ∈
Ω(Xᵢ, i, X)`" as membership by tests, the only use the proof makes of it, and as an inclusion
`B + ξ ⊆ A`, not the printed equality, which has no instance (`not_printedAdapter`); it uses no
execution, unlike thesis §70.9. `ξ ⊎ b` is not located at `s₀`, so it is not a member of `A`
itself: the tests of `A` see it in the universe at both sites.

**The result: adequacy is exactly membership** (`mem_parAt_iff`,
`LocatedBasis.axiomVehicle_mem_iff`, both directions). `ξ` lies in `⟦⊢ Xᵢ, Xᵢ^⊥⟧ = A ⅋ B^⊥`
(Remark 6.3, `LocatedBasis.sequent_axiom`) exactly when `A` and `B` are connector-adequate, for
`B` a behaviour at `s₁` and any `A`. The par is `¬(¬A ⊗ ¬¬B)` (`parAt_eq`), `¬¬B = B` (`negAt_negAt`), and the orthogonal of a tensor is
that of its pre-tensor (`PreBehaviour.triorthogonalIn`); the pre-tensor's members are the `a ⊎ b`.
So the realiser condition that the source's proof uses is necessary as well as sufficient, in this
reading. #302's relocation condition (`LocatedBasis.adapter`) is not among the hypotheses: it plays
no part.

**An obstruction** (`not_adequate_of_right`, `not_adequate_of_left`,
`LocatedBasis.not_axiomVehicle_mem_of_right`). If some `b ∈ B` has two rays (at distinct
occurrences or positions) linked to `+s₁(X)`, adequacy fails, against the test `a = ∅` of `A`:
`+s₁(X)` has two partners in `(∅ ⊎ b) ⊎ ξ`. Likewise if some `a ∈ A^⊥` has two rays linked to
`+s₀(X)`, against `b = ∅`. For instance `[−s(X)] + [−s(X)]`, two negative one-ray stars. #302's
`top` basis holds it at every site, so `ξ` is not in its axiom (`AxiomRealisationExamples`), which
makes #302's by-hand warning a theorem. Neither condition is about the number of rays at a site:
two positive rays at `s₁` in `b` are no obstruction (`AxiomRealisationExamples.positive_double`).

**What is not claimed.** Thm 6.7 beyond the atomic axiom, cut, the ⊗ and ⅋ rules, the
normalising bases, and an execution reading of Def 6.1 (fusing `ξ` with `b` along `s₁`, thesis
§70.9's `Ex`): adequacy here is stated by tests. Which bases are adequate is calibrated, partly by
hand, in `AxiomRealisationExamples`. None of this is an instance of a printed result.
-/

namespace TranscendentalSyntax.MLL

open SourceStellar

/-! ## The axiom vehicle -/

/-- **The address site of the conclusion `k`**, `(k, ε)`. -/
abbrev axiomSite (k : Nat) : StableSite := .address (k, [])

/-- **The axiom's star** `[+s₀(X), +s₁(X)]`. -/
def axiomStar : RawStar signature :=
  binaryStar (stableRay true (axiomSite 0)) (stableRay true (axiomSite 1))

/-- **The axiom vehicle** `ξ`: the one star `[+s₀(X), +s₁(X)]`, #294's stable vehicle of the
axiom between the conclusions `0` and `1`. -/
def axiomVehicle : RawConstellation signature := RawConstellation.ofList [axiomStar]

/-- **The axiom's sites**: the address sites of its two conclusions. -/
abbrev axiomSites : StableSite → Prop := sitesUnion (addressSite (0, [])) (addressSite (1, []))

theorem axiomVehicle_zero : axiomVehicle 0 = some axiomStar := rfl

/-- **A ray of the vehicle is `+s₀(X)` or `+s₁(X)`**, at the occurrence `0`. -/
theorem axiomVehicle_ray {i : Nat} (r : IndexedRay axiomVehicle i) :
    i = 0 ∧ (r.value = stableRay true (axiomSite 0) ∨ r.value = stableRay true (axiomSite 1)) := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · have hc : r.count = 2 :=
      congrArg Sigma.fst (Option.some.inj (r.found.symm.trans axiomVehicle_zero))
    have hlt : r.index.val < 2 := hc ▸ r.index.isLt
    refine ⟨rfl, ?_⟩
    rw [IndexedRay.value_eq_of_position r ⟨2, axiomStar.2, axiomVehicle_zero, ⟨r.index.val, hlt⟩⟩
      rfl]
    by_cases h0 : r.index.val = 0
    · exact .inl (by simp [IndexedRay.value, axiomStar, binaryStar, h0])
    · exact .inr (by simp [IndexedRay.value, axiomStar, binaryStar, h0])
  · have hf := r.found
    rw [show axiomVehicle i = none from List.getElem?_eq_none (by simp; omega)] at hf
    cases hf

theorem axiomVehicle_support : axiomVehicle.SupportBelow 1 := fun i hi => by
  rcases Nat.eq_zero_or_pos i with rfl | h
  · exact Nat.one_pos
  · rw [show axiomVehicle i = none from List.getElem?_eq_none (by simp; omega)] at hi
    exact absurd hi (by simp)

/-- **The vehicle is at the axiom's sites.** -/
theorem axiomVehicle_locatedAt :
    stableLocations.LocatedAt axiomSites selectStable axiomVehicle := fun r _ => by
  rcases (axiomVehicle_ray r).2 with e | e
  · exact ⟨axiomSite 0, .inl rfl, e ▸ stableRay_at true _⟩
  · exact ⟨axiomSite 1, .inr rfl, e ▸ stableRay_at true _⟩

/-- **Its two rays are not linked**: both are positive. -/
theorem axiomVehicle_not_dual {i j : Nat} (r : IndexedRay axiomVehicle i)
    (s : IndexedRay axiomVehicle j) : ¬ Dual selectStable r.value s.value := fun hd => by
  rcases (axiomVehicle_ray r).2 with e | e <;> rcases (axiomVehicle_ray s).2 with e' | e' <;>
    · rw [e, e'] at hd
      exact absurd (dual_stableRay_iff.mp hd).2.2.1 (by decide)

/-- **The vehicle lies in `𝒰` at the axiom's sites**: one star, no link. -/
theorem axiomVehicle_mem :
    stableLocations.UniverseAt selectStable linearBase axiomSites axiomVehicle :=
  have hone : axiomVehicle.AtMostOnePartner selectStable := fun r s _ hd _ =>
    (axiomVehicle_not_dual r s hd).elim
  ⟨⟨⟨1, axiomVehicle_support⟩, hone,
    (RawConstellation.AtMostOnePartner.finiteClasses_iff_dependencyAcyclic axiomVehicle_support
      hone axiomVehicle_locatedAt.renamingLinked).mpr
      fun t _ _ _ => axiomVehicle_not_dual t.link.left t.link.right t.link.dual⟩,
    axiomVehicle_locatedAt⟩

/-! ## Connector adequacy -/

/-- **Connector adequacy**, the realiser reading of ES2022 Def 6.1 as Thm 6.7's axiom case uses it:
for `A` at `s₀` and `B` at `s₁`, every `b ∈ B` with `ξ` added passes every test `a ∈ A^⊥` of `A`
(taken at `s₀`): `(a ⊎ b) ⊎ ξ` is linear. Membership by tests, at both sites; no execution. -/
def ConnectorAdequate (A B : PreBehaviour signature) : Prop :=
  ∀ a, negAt linearBase (addressSite (0, [])) A a → ∀ b, B b →
    linearBase ((a.disjointUnion b).disjointUnion axiomVehicle)

/-- The two conclusions' address sites are apart. -/
theorem axiomSites_apart : Apart (addressSite (0, [])) (addressSite (1, [])) := fun _ h₁ h₂ => by
  rw [h₁] at h₂
  exact absurd (StableSite.address.inj h₂) (by decide)

/-- **Connector adequacy is membership of the axiom's par**: for any pre-behaviour `A` and a
behaviour `B` at `s₁`, `ξ ∈ A ⅋ B^⊥` (#299's indexed par, `B^⊥` at `s₁`) exactly when `A` and
`B` are connector-adequate: an equivalence of memberships, both directions. -/
theorem mem_parAt_iff {A B : PreBehaviour signature}
    (hB : IsBehaviourAt linearBase (addressSite (1, [])) B) :
    parAt linearBase (addressSite (0, [])) (addressSite (1, [])) A
        (negAt linearBase (addressSite (1, [])) B) axiomVehicle ↔ ConnectorAdequate A B := by
  have hP := Locations.isPole_universeAt (Λ := stableLocations) baseUniverse_linearBase axiomSites
  have hsub := Locations.pretensor_universeAt (Λ := stableLocations) baseUniverse_linearBase
    axiomSites_apart (L := axiomSites) (fun _ => Or.inl) (fun _ => Or.inr)
    (A := negAt linearBase (addressSite (0, [])) A) (B := B)
    (fun _ h => h.1) hB.subset
  rw [parAt_eq, negAt_negAt baseUniverse_linearBase hB]
  show PreBehaviour.orthogonalIn (stableLocations.UniverseAt selectStable linearBase axiomSites)
      (stableLocations.OrthogonalAt selectStable linearBase axiomSites)
      (PreBehaviour.orthogonalIn (stableLocations.UniverseAt selectStable linearBase axiomSites)
        (stableLocations.OrthogonalAt selectStable linearBase axiomSites)
        (PreBehaviour.orthogonalIn (stableLocations.UniverseAt selectStable linearBase axiomSites)
          (stableLocations.OrthogonalAt selectStable linearBase axiomSites)
          ((negAt linearBase (addressSite (0, [])) A).pretensor B))) axiomVehicle ↔ _
  rw [PreBehaviour.triorthogonalIn hP.symm hsub]
  constructor
  · rintro ⟨-, h⟩ a ha b hb
    exact (h _ ⟨a, b, ha, hb, rfl⟩).1
  · intro h
    refine ⟨axiomVehicle_mem, ?_⟩
    rintro _ ⟨a, b, ha, hb, rfl⟩
    exact ⟨h a ha b hb, Locations.LocatedAt.disjointUnion (hsub _ ⟨a, b, ha, hb, rfl⟩).2
      axiomVehicle_locatedAt⟩

/-- **For a located basis**: the vehicle lies in `⟦⊢ Xᵢ, Xᵢ^⊥⟧` exactly when `Ω i (0, [])` and
`Ω i (1, [])` are connector-adequate. -/
theorem LocatedBasis.axiomVehicle_mem_iff (Ω : LocatedBasis linearBase) (i : Nat) :
    (Ω.sequent [.atom i, .negAtom i]).carrier axiomVehicle ↔
      ConnectorAdequate (Ω.behaviour i (0, [])).carrier (Ω.behaviour i (1, [])).carrier := by
  rw [Ω.sequent_axiom i]
  show parAt linearBase (Ω.behaviour i (0, [])).sites (Ω.behaviour i (1, [])).sites _
      (negAt linearBase (Ω.behaviour i (1, [])).sites _) axiomVehicle ↔ _
  have h1 := (Ω.behaviour i (1, [])).isBehaviour
  rw [Ω.sites_eq] at h1
  rw [Ω.sites_eq, Ω.sites_eq]
  exact mem_parAt_iff h1

/-! ## An obstruction: two partners for a ray of the vehicle -/

/-- **`Φ` has two rays linked to `v`**, at distinct occurrences or positions. -/
def TwoPartners (Φ : RawConstellation signature) (v : Term signature) : Prop :=
  ∃ (i j : Nat) (r : IndexedRay Φ i) (r' : IndexedRay Φ j),
    (i, r.index.val) ≠ (j, r'.index.val) ∧ Dual selectStable v r.value ∧
      Dual selectStable v r'.value

/-- **The vehicle's star at an odd index of a union.** -/
theorem union_axiomVehicle (Φ : RawConstellation signature) :
    (Φ.disjointUnion axiomVehicle) 1 = some axiomStar :=
  (RawConstellation.disjointUnion_odd Φ axiomVehicle 0).trans axiomVehicle_zero

/-- **No adequacy if a member of `B` has two rays linked to `+s₁(X)`**: against the test `∅` of `A`,
that ray of `ξ` has two partners. -/
theorem not_adequate_of_right {A B : PreBehaviour signature}
    (hA : IsBehaviourAt linearBase (addressSite (0, [])) A) {b : RawConstellation signature}
    (hb : B b) (h2 : TwoPartners b (stableRay true (axiomSite 1))) : ¬ ConnectorAdequate A B := by
  intro had
  have h0 : negAt linearBase (addressSite (0, [])) A (emptyConstellation signature) :=
    IndexedBehaviour.empty_mem baseUniverse_linearBase
      ⟨addressSite (0, []), _, isBehaviourAt_negAt hA.subset⟩
  have hone : (((emptyConstellation signature).disjointUnion b).disjointUnion
      axiomVehicle).AtMostOnePartner selectStable := (had _ h0 b hb).2.1
  obtain ⟨i, j, r, r', hne, hd, hd'⟩ := h2
  have e : ∀ k, (((emptyConstellation signature).disjointUnion b).disjointUnion axiomVehicle)
      (4 * k + 2) = b k := fun k => by
    rw [show 4 * k + 2 = 2 * (2 * k + 1) by omega, RawConstellation.disjointUnion_even,
      RawConstellation.disjointUnion_odd]
  let v : IndexedRay (((emptyConstellation signature).disjointUnion b).disjointUnion
      axiomVehicle) 1 := ⟨2, axiomStar.2, union_axiomVehicle _, ⟨1, by decide⟩⟩
  have hv : v.value = stableRay true (axiomSite 1) := by
    simp [v, IndexedRay.value, axiomStar, binaryStar]
  obtain ⟨e₁, e₂⟩ := hone v (r.relabel (e i)) (r'.relabel (e j)) (hv ▸ hd) (hv ▸ hd')
  exact hne (Prod.ext (by omega) e₂)

/-- **No adequacy if a test of `A` has two rays linked to `+s₀(X)`**: against the member `∅` of
`B`, that ray of `ξ` has two partners. -/
theorem not_adequate_of_left {A B : PreBehaviour signature}
    (hB : IsBehaviourAt linearBase (addressSite (1, [])) B) {a : RawConstellation signature}
    (ha : negAt linearBase (addressSite (0, [])) A a)
    (h2 : TwoPartners a (stableRay true (axiomSite 0))) : ¬ ConnectorAdequate A B := by
  intro had
  have h0 : B (emptyConstellation signature) :=
    IndexedBehaviour.empty_mem baseUniverse_linearBase ⟨addressSite (1, []), B, hB⟩
  have hone : ((a.disjointUnion (emptyConstellation signature)).disjointUnion
      axiomVehicle).AtMostOnePartner selectStable := (had a ha _ h0).2.1
  obtain ⟨i, j, r, r', hne, hd, hd'⟩ := h2
  have e : ∀ k, ((a.disjointUnion (emptyConstellation signature)).disjointUnion axiomVehicle)
      (4 * k) = a k := fun k => by
    rw [show 4 * k = 2 * (2 * k) by omega, RawConstellation.disjointUnion_even,
      RawConstellation.disjointUnion_even]
  let v : IndexedRay ((a.disjointUnion (emptyConstellation signature)).disjointUnion
      axiomVehicle) 1 := ⟨2, axiomStar.2, union_axiomVehicle _, ⟨0, by decide⟩⟩
  have hv : v.value = stableRay true (axiomSite 0) := by
    simp [v, IndexedRay.value, axiomStar, binaryStar]
  obtain ⟨e₁, e₂⟩ := hone v (r.relabel (e i)) (r'.relabel (e j)) (hv ▸ hd) (hv ▸ hd')
  exact hne (Prod.ext (by omega) e₂)

/-- **For a located basis**: if `Ω i (1, [])` holds a constellation with two rays linked to
`+s₁(X)`, the vehicle is not in `⟦⊢ Xᵢ, Xᵢ^⊥⟧`. -/
theorem LocatedBasis.not_axiomVehicle_mem_of_right (Ω : LocatedBasis linearBase) (i : Nat)
    {b : RawConstellation signature} (hb : (Ω.behaviour i (1, [])).carrier b)
    (h2 : TwoPartners b (stableRay true (axiomSite 1))) :
    ¬ (Ω.sequent [.atom i, .negAtom i]).carrier axiomVehicle := by
  rw [Ω.axiomVehicle_mem_iff]
  have h0 := (Ω.behaviour i (0, [])).isBehaviour
  rw [Ω.sites_eq] at h0
  exact not_adequate_of_right h0 hb h2

end TranscendentalSyntax.MLL
