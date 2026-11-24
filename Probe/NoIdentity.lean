import Probe.ExternalCoverage
import Probe.IdentityMorphismFails

/-!
# Probe (research only, #58 C3): objects without identities (X2)

**The statement.** At some objects, the wired composition of morphisms has no identity on one side,
whatever morphism is tried. It is a consequence of the invariance of external coverage (X1,
`Probe/ExternalCoverage.lean`): it uses no completion and no fixed point, and analyses no composite.

**Identities** (`IsLeftIdentity`, `IsRightIdentity`). A *left identity* at `B`, at the addresses
`b'` and `c`, is a morphism `u : B → B` such that, for every object `A` and every morphism
`f : A → B` at addresses apart from its own, the composite `f` then `u` is `f` with its output
relocated from `b` to `c` and its input kept. *Is* means equal as morphisms, `PlainSiteEquivalent`.
A *right identity* at `A` is the same for the morphisms out of `A`, relocated at their input.

**The criterion.** By X1, the composite `f` then `u` covers the leaves of its output that `u`
covers. So if it is `f` relocated, then `f` covers the leaves of `B` that `u` covers: one equation
is enough, for one `f`, at any apart addresses (`leafCoverage_of_left_unit`). Hence a left identity
at `B` has the output coverage of every morphism into `B`, at any addresses
(`IsLeftIdentity.leafCoverage_eq`, by putting the morphism at fresh addresses,
`exists_fresh_morphism`). So
- `no_left_identity`: two morphisms into `B` with different output coverages exclude the left
  identities at `B`, at every pair of addresses;
- `no_right_identity`: two morphisms out of `A` with different input coverages exclude the right
  identities at `A`;
- `no_left_identity_of_missed`, `no_right_identity_of_missed`: one morphism that misses a leaf is
  enough. The other one is the canonical identity, the η-expansion's wires: it is a morphism at
  every object (`canonicalIdentity_isMorphism`) and covers every leaf of its input and of its output
  (`leafCoverage_canonicalIdentity_input`, `leafCoverage_canonicalIdentity_output`).

**The two instances**, for all atoms `j`, `k`:
- `no_left_identity_tensor`: there is no left identity at `Xⱼ ⊗ X_k^⊥`. The star `[+a(X), −y(Y)]` of
  `Probe/IdentityMorphismFails.lean`, a morphism `Xᵢ^⊥ → Xⱼ ⊗ X_k^⊥`, covers the right leaf and
  misses the left one (`leafCoverage_twoVarStar`).
- `no_right_identity_par`: there is no right identity at the dual, `Xⱼ^⊥ ⅋ X_k`. The same star is a
  morphism `Xⱼ^⊥ ⅋ X_k → Xᵢ` (`twoVarStar_isMorphism_dual`), and misses the same leaf of its input.

So the failure of the identity law (`identity_law_fails_morphism`) is not particular to the
canonical identity: at `Xⱼ ⊗ X_k^⊥` every morphism fails as a left identity. In particular, no
choice of identities makes the wired composition of all morphisms, with this equality, a category.

**Not claimed.** Which other objects have a left or a right identity is open here, and so is the
other side at these two objects; a criterion for every object is in `Probe/IdentityAdmissible.lean`.
It is not claimed that an object has one when every morphism into it covers every leaf. The equality
is `PlainSiteEquivalent`, up to the relocation above: nothing is said about a coarser one that does
not keep the active rays, nor about restricted classes of morphisms.

`hMGU` appears through the composite only. Scope: the localised stellar model of
`Experiments/LocalisedStellar`, unchanged; MLL without units.
-/

namespace TranscendentalSyntax.MLL.ProbeFrozenCut

open SourceStellar LocalisedStellar
open LocalisedStellar.CutWiring (litNeg litNeg_dual wires etaWires placed_etaWires)
open LocalisedStellar.FrozenCutRelocation (PlainSiteEquivalent Moves exists_reloc_moving
  apart_of_index apart_comm)

/-! ## The canonical identity covers every leaf -/

section Canonical

variable {C : Formula} {v v' : SequentVertex} {π : List Branch}

/-- **The wire of a leaf route**, from the positive literal to the negative one. -/
theorem wires_route : ∀ (C : Formula) (v v' : SequentVertex) {π : List Branch},
    π ∈ C.leafRoutes → (if litNeg C π then ((v'.1, v'.2 ++ π), (v.1, v.2 ++ π))
      else ((v.1, v.2 ++ π), (v'.1, v'.2 ++ π))) ∈ wires C v v'
  | .atom _, v, v', π, h => by
      simp only [Formula.leafRoutes, List.mem_singleton] at h
      subst h
      simp [wires, litNeg]
  | .negAtom _, v, v', π, h => by
      simp only [Formula.leafRoutes, List.mem_singleton] at h
      subst h
      simp [wires, litNeg]
  | .tensor a b, v, v', π, h => by
      simp only [Formula.leafRoutes, List.mem_append, List.mem_map] at h
      rcases h with ⟨π', h', rfl⟩ | ⟨π', h', rfl⟩
      · have := wires_route a (child v .left) (child v' .left) h'
        simp only [child, List.append_assoc, List.cons_append, List.nil_append] at this
        exact List.mem_append_left _ this
      · have := wires_route b (child v .right) (child v' .right) h'
        simp only [child, List.append_assoc, List.cons_append, List.nil_append] at this
        exact List.mem_append_right _ this
  | .par a b, v, v', π, h => by
      simp only [Formula.leafRoutes, List.mem_append, List.mem_map] at h
      rcases h with ⟨π', h', rfl⟩ | ⟨π', h', rfl⟩
      · have := wires_route a (child v .left) (child v' .left) h'
        simp only [child, List.append_assoc, List.cons_append, List.nil_append] at this
        exact List.mem_append_left _ this
      · have := wires_route b (child v .right) (child v' .right) h'
        simp only [child, List.append_assoc, List.cons_append, List.nil_append] at this
        exact List.mem_append_right _ this

/-- **The rays of a list of binary stars.** -/
theorem hasSiteRay_ofPairs {l : List (SignedSite × SignedSite)} {x : SignedSite}
    (h : x ∈ pairEnds l) : HasSiteRay (ofPairs l) x.1 x.2 := by
  obtain ⟨p, hp⟩ := List.getElem?_of_mem h
  exact ⟨p / 2, p % 2, X, rayRef_ofPairs_of_getElem? hp⟩

/-- **The two rays of a link of the polarised vehicle.** -/
theorem hasSiteRay_oneLinkingVehicle {L : Links} {e : SequentVertex × SequentVertex} (h : e ∈ L) :
    HasSiteRay (oneLinkingVehicle L) true (.address e.1) ∧
      HasSiteRay (oneLinkingVehicle L) false (.address e.2) := by
  rw [oneLinkingVehicle_eq_ofPairs]
  have hm : oneLinkPair e ∈ L.map oneLinkPair := List.mem_map_of_mem h
  exact ⟨hasSiteRay_ofPairs (mem_pairEnds.mpr ⟨_, hm, .inl rfl⟩),
    hasSiteRay_ofPairs (mem_pairEnds.mpr ⟨_, hm, .inr rfl⟩)⟩

/-- **The wires of `⊢ C, C^⊥` cover every leaf of `C`.** -/
theorem leafCoverage_etaWires_left (hπ : π ∈ C.leafRoutes) :
    leafCoverage C v (etaWires C v v') π := by
  refine ⟨hπ, ?_⟩
  obtain ⟨h₁, h₂⟩ := hasSiteRay_oneLinkingVehicle (wires_route C v v' hπ)
  cases h : litNeg C π
  · simp only [h] at h₁
    exact h₁
  · simp only [h] at h₂
    exact h₂

/-- **And every leaf of `C^⊥`.** -/
theorem leafCoverage_etaWires_right (hπ : π ∈ C.dual.leafRoutes) :
    leafCoverage C.dual v' (etaWires C v v') π := by
  refine ⟨hπ, ?_⟩
  have hπ' : π ∈ C.leafRoutes := by rwa [Formula.leafRoutes_dual] at hπ
  rw [litNeg_dual C hπ', Bool.not_not]
  obtain ⟨h₁, h₂⟩ := hasSiteRay_oneLinkingVehicle (wires_route C v v' hπ')
  cases h : litNeg C π
  · simp only [h] at h₂
    exact h₂
  · simp only [h] at h₁
    exact h₁

end Canonical

/-- **The canonical identity** of `B` is a morphism `B → B` at any two apart addresses. -/
theorem canonicalIdentity_isMorphism (B : Formula) {b' c : SequentVertex}
    (hap : MLL.Apart (Below b') (Below c)) :
    IsMorphism B B b' c (etaWires B.dual b' c) where
  apart := List.pairwise_cons.mpr ⟨fun d hd => by
    rw [List.mem_singleton.mp hd]
    exact hap, List.pairwise_singleton _ _⟩
  mem := by
    have h := placed_etaWires B.dual hap
    rwa [Formula.dual_dual] at h

/-- **It covers every leaf of its output.** -/
theorem leafCoverage_canonicalIdentity_output {B : Formula} {b' c : SequentVertex}
    {π : List Branch} (hπ : π ∈ B.leafRoutes) : leafCoverage B c (etaWires B.dual b' c) π := by
  have h := leafCoverage_etaWires_right (C := B.dual) (v := b') (v' := c) (π := π)
    (by rwa [Formula.dual_dual])
  rwa [Formula.dual_dual] at h

/-- **And every leaf of its input.** -/
theorem leafCoverage_canonicalIdentity_input {B : Formula} {b' c : SequentVertex}
    {π : List Branch} (hπ : π ∈ B.dual.leafRoutes) :
    leafCoverage B.dual b' (etaWires B.dual b' c) π :=
  leafCoverage_etaWires_left hπ

/-! ## Identities -/

section Identities

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **A left identity at `B`**, at the addresses `b'` and `c`: a morphism `u : B → B` such that, for
every morphism `f : A → B` at addresses apart from its own, the composite `f` then `u` is `f`, with
its output relocated from `b` to `c` and its input kept. -/
structure IsLeftIdentity (B : Formula) (b' c : SequentVertex)
    (u : RawConstellation signature) : Prop where
  morphism : IsMorphism B B b' c u
  law : ∀ {A : Formula} {a b : SequentVertex} {f : RawConstellation signature},
    PlacedApart [(A.dual, a), (B, b), (B.dual, b'), (B, c)] → IsMorphism A B a b f →
      ∃ ρ : SiteRelocation, Moves ρ [(A.dual, a), (B, b)] [(A.dual, a), (B, c)] ∧
        PlainSiteEquivalent (wiredCut hMGU B b b' f u) (ρ.relocate f)

/-- **A right identity at `A`**, at the addresses `a` and `b`: a morphism `u : A → A` such that, for
every morphism `g : A → C` at addresses apart from its own, the composite `u` then `g` is `g`, with
its input relocated from `b'` to `a` and its output kept. -/
structure IsRightIdentity (A : Formula) (a b : SequentVertex)
    (u : RawConstellation signature) : Prop where
  morphism : IsMorphism A A a b u
  law : ∀ {C : Formula} {b' c : SequentVertex} {g : RawConstellation signature},
    PlacedApart [(A.dual, a), (A, b), (A.dual, b'), (C, c)] → IsMorphism A C b' c g →
      ∃ ρ : SiteRelocation, Moves ρ [(A.dual, b'), (C, c)] [(A.dual, a), (C, c)] ∧
        PlainSiteEquivalent (wiredCut hMGU A b b' u g) (ρ.relocate g)

/-- **What a relocation of two addresses does.** -/
theorem movesBelow_of_moves_pair {ρ : SiteRelocation} {C D : Formula}
    {v w v' w' : SequentVertex} (h : Moves ρ [(C, v), (D, w)] [(C, v'), (D, w')]) :
    ρ.MovesBelow v v' ∧ ρ.MovesBelow w w' := by
  cases h with
  | cons _ hv t =>
    cases t with
    | cons _ hw _ => exact ⟨hv, hw⟩

variable {A A' B C C' : Formula} {a b b' c a₁ b₁ b₁' c₁ : SequentVertex}
  {f f' g g' u : RawConstellation signature} {ρ : SiteRelocation}

/-- **One equation is enough**: if the composite of `f : A → B` with `u : B → B` is `f`, relocated
at its output, then `f` covers the leaves of `B` that `u` covers. -/
theorem leafCoverage_of_left_unit
    (hap : PlacedApart [(A.dual, a), (B, b), (B.dual, b'), (B, c)]) (hf : IsMorphism A B a b f)
    (hu : IsMorphism B B b' c u) (hρ : ρ.MovesBelow b c)
    (h : PlainSiteEquivalent (wiredCut hMGU B b b' f u) (ρ.relocate f)) :
    leafCoverage B b f = leafCoverage B c u := by
  rw [← leafCoverage_output hMGU hap hf hu, leafCoverage_plainSite h,
    leafCoverage_relocate hf.mem.1.2 hρ]

/-- **One equation is enough**, at the input: if the composite of `u : A → A` with `g : A → C` is
`g`, relocated at its input, then `g` covers the leaves of `A^⊥` that `u` covers. -/
theorem leafCoverage_of_right_unit
    (hap : PlacedApart [(A.dual, a), (A, b), (A.dual, b'), (C, c)]) (hu : IsMorphism A A a b u)
    (hg : IsMorphism A C b' c g) (hρ : ρ.MovesBelow b' a)
    (h : PlainSiteEquivalent (wiredCut hMGU A b b' u g) (ρ.relocate g)) :
    leafCoverage A.dual b' g = leafCoverage A.dual a u := by
  rw [← leafCoverage_input hMGU hap hu hg, leafCoverage_plainSite h,
    leafCoverage_relocate hg.mem.1.2 hρ]

/-- **A morphism can be put at fresh addresses**, apart from two given apart ones. -/
theorem exists_fresh_morphism (D E : Formula) {v w : SequentVertex}
    (hvw : MLL.Apart (Below v) (Below w)) (hf : IsMorphism A B a b f) :
    ∃ (a₀ b₀ : SequentVertex) (σ : SiteRelocation), σ.MovesBelow a a₀ ∧ σ.MovesBelow b b₀ ∧
      IsMorphism A B a₀ b₀ (σ.relocate f) ∧
        PlacedApart [(A.dual, a₀), (B, b₀), (D, v), (E, w)] := by
  let N := max (v.1 + 1) (w.1 + 1)
  have hab : MLL.Apart (Below a) (Below b) := hf.apart.head (B, b) List.mem_cons_self
  have h₀ : MLL.Apart (Below (N, [])) (Below (N + 1, [])) :=
    apart_of_index (by show N ≠ N + 1; omega)
  have h₁ : MLL.Apart (Below (N, [])) (Below v) := apart_of_index (by show N ≠ v.1; omega)
  have h₂ : MLL.Apart (Below (N, [])) (Below w) := apart_of_index (by show N ≠ w.1; omega)
  have h₃ : MLL.Apart (Below (N + 1, [])) (Below v) :=
    apart_of_index (by show N + 1 ≠ v.1; omega)
  have h₄ : MLL.Apart (Below (N + 1, [])) (Below w) :=
    apart_of_index (by show N + 1 ≠ w.1; omega)
  obtain ⟨σ, hσ, hσ', -⟩ := exists_reloc_moving [] hab h₀ (by simp) (by simp) (by simp) (by simp)
  have hm : Moves σ [(A.dual, a), (B, b)] [(A.dual, (N, [])), (B, (N + 1, []))] :=
    .cons _ hσ (.cons _ hσ' .nil)
  refine ⟨(N, []), (N + 1, []), σ, hσ, hσ', ⟨hm.placedApart hf.apart, hm.placed_iff.mpr hf.mem⟩, ?_⟩
  refine List.Pairwise.cons ?_ (List.Pairwise.cons ?_ (List.Pairwise.cons ?_
    (List.pairwise_singleton _ _)))
  · intro d hd
    rcases List.mem_cons.mp hd with rfl | hd
    · exact h₀
    · rcases List.mem_cons.mp hd with rfl | hd
      · exact h₁
      · rw [List.mem_singleton.mp hd]
        exact h₂
  · intro d hd
    rcases List.mem_cons.mp hd with rfl | hd
    · exact h₃
    · rw [List.mem_singleton.mp hd]
      exact h₄
  · intro d hd
    rw [List.mem_singleton.mp hd]
    exact hvw

/-- **A left identity at `B` has the output coverage of every morphism into `B`.** -/
theorem IsLeftIdentity.leafCoverage_eq (hu : IsLeftIdentity hMGU B b' c u)
    (hf : IsMorphism A B a b f) : leafCoverage B b f = leafCoverage B c u := by
  obtain ⟨a₀, b₀, σ, -, hσ, hσf, hap⟩ := exists_fresh_morphism B.dual B
    (hu.morphism.apart.head (B, c) List.mem_cons_self) hf
  obtain ⟨ρ, hρ, h⟩ := hu.law hap hσf
  rw [← leafCoverage_of_left_unit hMGU hap hσf hu.morphism (movesBelow_of_moves_pair hρ).2 h,
    leafCoverage_relocate hf.mem.1.2 hσ]

/-- **A right identity at `A` has the input coverage of every morphism out of `A`.** -/
theorem IsRightIdentity.leafCoverage_eq (hu : IsRightIdentity hMGU A a b u)
    (hg : IsMorphism A C b' c g) : leafCoverage A.dual b' g = leafCoverage A.dual a u := by
  obtain ⟨b₀, c₀, σ, hσ, -, hσg, hap⟩ := exists_fresh_morphism A.dual A
    (hu.morphism.apart.head (A, b) List.mem_cons_self) hg
  have hap' : PlacedApart [(A.dual, a), (A, b), (A.dual, b₀), (C, c₀)] :=
    placedApart_of_snd_perm hap (List.perm_append_comm (l₁ := [b₀, c₀]) (l₂ := [a, b]))
  obtain ⟨ρ, hρ, h⟩ := hu.law hap' hσg
  rw [← leafCoverage_of_right_unit hMGU hap' hu.morphism hσg (movesBelow_of_moves_pair hρ).1 h,
    leafCoverage_relocate hg.mem.1.2 hσ]

/-- **X2, the criterion at the left.** If `B` has two morphisms into it with different output
coverages, then there is no left identity at `B`, at any addresses. -/
theorem no_left_identity (hf : IsMorphism A B a b f) (hf' : IsMorphism A' B a₁ b₁ f')
    (hne : leafCoverage B b f ≠ leafCoverage B b₁ f') :
    ¬ ∃ (b' c : SequentVertex) (u : RawConstellation signature), IsLeftIdentity hMGU B b' c u :=
  fun ⟨_, _, _, hu⟩ => hne ((hu.leafCoverage_eq hMGU hf).trans (hu.leafCoverage_eq hMGU hf').symm)

/-- **X2, the criterion at the right.** If `A` has two morphisms out of it with different input
coverages, then there is no right identity at `A`, at any addresses. -/
theorem no_right_identity (hg : IsMorphism A C b' c g) (hg' : IsMorphism A C' b₁' c₁ g')
    (hne : leafCoverage A.dual b' g ≠ leafCoverage A.dual b₁' g') :
    ¬ ∃ (a b : SequentVertex) (u : RawConstellation signature), IsRightIdentity hMGU A a b u :=
  fun ⟨_, _, _, hu⟩ => hne ((hu.leafCoverage_eq hMGU hg).trans (hu.leafCoverage_eq hMGU hg').symm)

/-- **A morphism into `B` that misses a leaf of `B` excludes the left identities at `B`**: the
canonical identity covers every leaf. -/
theorem no_left_identity_of_missed (hf : IsMorphism A B a b f) {π : List Branch}
    (hπ : π ∈ B.leafRoutes) (hm : ¬ leafCoverage B b f π) :
    ¬ ∃ (b' c : SequentVertex) (u : RawConstellation signature), IsLeftIdentity hMGU B b' c u :=
  no_left_identity hMGU hf (canonicalIdentity_isMorphism B (b' := (0, [])) (c := (1, []))
    (apart_of_index (by decide))) fun e => hm (by
      rw [e]
      exact leafCoverage_canonicalIdentity_output hπ)

/-- **A morphism out of `A` that misses a leaf of `A^⊥` excludes the right identities at `A`.** -/
theorem no_right_identity_of_missed (hg : IsMorphism A C b' c g) {π : List Branch}
    (hπ : π ∈ A.dual.leafRoutes) (hm : ¬ leafCoverage A.dual b' g π) :
    ¬ ∃ (a b : SequentVertex) (u : RawConstellation signature), IsRightIdentity hMGU A a b u :=
  no_right_identity hMGU hg (canonicalIdentity_isMorphism A (b' := (0, [])) (c := (1, []))
    (apart_of_index (by decide))) fun e => hm (by
      rw [e]
      exact leafCoverage_canonicalIdentity_input hπ)

/-! ## The two instances -/

/-- **The star of `Xᵢ^⊥ → Xⱼ ⊗ X_k^⊥` covers the right leaf and misses the left one.** -/
theorem leafCoverage_twoVarStar (j k : Nat) {π : List Branch} :
    leafCoverage (tensorB j k) icB (twoVarStar icA (child icB .right)) π ↔ π = [.right] := by
  constructor
  · rintro ⟨-, n, p, t, h⟩
    obtain ⟨-, ⟨-, e⟩ | ⟨-, e⟩⟩ := twoVarStar_rayRef.mp h
    · exact absurd (congrArg Prod.fst (StableSite.address.inj (siteRay_inj e).2.1))
        (by show ¬ (1 : Nat) = 0; decide)
    · exact congrArg Prod.snd (StableSite.address.inj (siteRay_inj e).2.1)
  · rintro rfl
    exact ⟨by simp [Formula.leafRoutes], 0, 1, .var 1, twoVarStar_rayRef.mpr ⟨rfl, .inr ⟨rfl, rfl⟩⟩⟩

/-- **X2, at `Xⱼ ⊗ X_k^⊥`: no left identity.** The star `[+a(X), −y(Y)]`, a morphism
`X₀^⊥ → Xⱼ ⊗ X_k^⊥`, misses the left leaf, which the canonical identity covers. -/
theorem no_left_identity_tensor (j k : Nat) :
    ¬ ∃ (b' c : SequentVertex) (u : RawConstellation signature),
      IsLeftIdentity hMGU (tensorB j k) b' c u :=
  no_left_identity_of_missed hMGU (twoVarStar_isMorphism 0 j k) (π := [.left])
    (by simp [Formula.leafRoutes]) fun h => by
      exact absurd ((leafCoverage_twoVarStar j k).mp h) (by decide)

/-- **The star as a morphism out of `Xⱼ^⊥ ⅋ X_k`**: a member of `⊢ Xⱼ ⊗ X_k^⊥, Xᵢ`. -/
theorem twoVarStar_isMorphism_dual (i j k : Nat) :
    IsMorphism (Formula.dual (tensorB j k)) (.atom i) icB icA
      (twoVarStar icA (child icB .right)) := by
  have h := twoVarStar_isMorphism i j k
  refine ⟨?_, ?_⟩
  · exact placedApart_of_snd_perm h.apart (List.Perm.swap icB icA [])
  · have hm := placed_perm (List.Perm.swap (tensorB j k, icB) (Formula.atom i, icA) []) h.mem
    rwa [Formula.dual_dual]

/-- **X2, at `Xⱼ^⊥ ⅋ X_k`, the dual of the same formula: no right identity.** -/
theorem no_right_identity_par (j k : Nat) :
    ¬ ∃ (a b : SequentVertex) (u : RawConstellation signature),
      IsRightIdentity hMGU (Formula.dual (tensorB j k)) a b u :=
  no_right_identity_of_missed hMGU (twoVarStar_isMorphism_dual 0 j k) (π := [.left])
    (by simp [Formula.leafRoutes, Formula.dual]) fun h => by
      rw [Formula.dual_dual] at h
      exact absurd ((leafCoverage_twoVarStar j k).mp h) (by decide)

end Identities

end TranscendentalSyntax.MLL.ProbeFrozenCut
