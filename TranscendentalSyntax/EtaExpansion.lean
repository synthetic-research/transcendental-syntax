import TranscendentalSyntax.AxiomRealisation
import TranscendentalSyntax.LinearDistributivity

/-!
# η-expansion over a located basis, in the linear base

The next step of #58's C3 programme after #304 and the decision on #58 that atom matching belongs
to syntax: does the interpretation keep correctly typed identity links? This module is a
reconstruction (#58's evidence label 6), on the library's ray-injective execution, which ES2022
Def 2.16 does not ask for, at the stable sites (`stableLocations`, `selectStable`), in #292's
linear base (`linearBase`: finite support, at most one partner for each ray, finitely many correct
saturated classes; the counting-classes reading), over #302's located bases with #302's readings
(`LocatedBasis`). It is about correctly typed identity links, not about telling atoms apart: by
#304, no located basis of the linear base separates atoms through the fixed vehicle, and nothing
here tries to make the semantics reject untyped links.

**The vehicle** (`etaVehicle`). For a formula `A`, with `A` at the address `w` and `A^⊥` at `w'`,
`ξ_A` has one link star `[+s_u(X), +s_{u'}(X)]` (`linkStar`, `linkVehicle`) for each atom leaf `π`
of `A`, joining the addresses `w·π` and `w'·π` (Def 6.2's `l · t` read as `child`, as in
`LocatedBasis`), the leaf of the positive atom `Xᵢ` first (#303's order, as ES2022 prints
`Φ^ax_S = [+t.p_{Xᵢ}(X), +t.p_{Xᵢ^⊥}(X)]`): at `w·π` when `A` has `Xᵢ` there, at `w'·π` when it
has `Xᵢ^⊥`. The stars of a compound formula are the disjoint union of its premises'. At
`w = (0, ε)`, `w' = (1, ε)` this is the vehicle of the η-expanded proof-structure of
`⊢ A, A^⊥`: #294's stable vehicle (`ProofStructure.stableVehicle?`) has one star
`[+ℓ₁(X), +ℓ₂(X)]` for each axiom, at its ends' address sites. In Lean only for `X₀ ⊗ X₁`, where the
two are equal (`EtaExpansionExamples.eta_stableVehicle`); by hand, in general they have the same
stars up to the order of the stars and, for an axiom written with its negative end first, of the
two rays in a star, so they are presentations of one constellation.

**The site indexing, and the hypothesis** (`LinkAdequate`, `LocatedBasis.LeafAdequate`). #303's
connector adequacy (`ConnectorAdequate`) is stated at the two fixed sites `(0, ε)` and `(1, ε)`:
the tests of `A` are taken at `s₀`, and the link is `axiomVehicle`. At a leaf `π` the atomic
behaviours `Ω i (0, π)` and `Ω i (1, π)` are at the sites of `(0, π)` and `(1, π)`, so
`ConnectorAdequate (Ω i (0, π)) (Ω i (1, π))` is not the condition there. `LinkAdequate w w'` is
the same condition at `w` and `w'`, with the link `[+s_w(X), +s_{w'}(X)]`; at the root it is
`ConnectorAdequate` (`linkAdequate_root`, `linkVehicle_root`, both by `rfl`), and #303's
equivalence with membership holds at any two distinct addresses (`mem_parAt_link_iff`).
`LeafAdequate A B w w'` asks it at each leaf of two formulas of the same shape, the positive
occurrence first (`LinkAdequate (w·π) (w'·π) (Ω i (w·π)) (Ω j (w'·π))` where `A` has `Xᵢ` and `B`
has `Xⱼ`; `LinkAdequate (w'·π) (w·π) (Ω j (w'·π)) (Ω i (w·π))` where they have `Xᵢ^⊥` and
`Xⱼ^⊥`), and is false for different shapes. For `B = A` it is the adequacy of the identity links
of `A`'s η-expansion. Adequacy at every pair of addresses gives it for every formula
(`LocatedBasis.leafAdequate_of_uniform`).

**The result: η-expansion** (`LocatedBasis.etaVehicle_mem`). For a located basis `Ω` of the linear
base and a formula `A` whose identity links are adequate, `ξ_A ∈ ⟦⊢ A, A^⊥⟧_Ω`. More generally
(`LocatedBasis.etaVehicle_mem_par`), for `w`, `w'` at distinct conclusions,
`ξ_A ∈ ⟦A⟧_w ⅋ ⟦B^⊥⟧_{w'}` when the leaves of `A` and `B` are adequate. By induction on `A`,
following the shape of ES2022 Thm 6.7's ⊗ and ⅋ cases (rendered from page 54):
- **atoms**: #303's equivalence at the leaf's two addresses; for `Xᵢ^⊥` with #299's commutativity;
- **`A = B ⊗ C`**: `⟦(B ⊗ C)^⊥⟧ = ⟦B^⊥⟧ ⅋ ⟦C^⊥⟧` by definition. `ξ_B ⊎ ξ_C` lies in
  `(⟦B⟧ ⅋ ⟦B^⊥⟧) ⊗ (⟦C⟧ ⅋ ⟦C^⊥⟧)` (the pre-tensor lies in the tensor), and that lies in
  `(⟦B⟧ ⊗ ⟦C⟧) ⅋ (⟦B^⊥⟧ ⅋ ⟦C^⊥⟧)` by the four-operand law
  (`IndexedBehaviour.tensor_par_par_subset_linear`), the shape of ES2022 Lemma 6.4, from linear
  distributivity (`LinearDistributivity`) twice, #299's commutativity and #301's associativity;
- **`A = B ⅋ C`**: `⟦(B ⅋ C)^⊥⟧ = ⟦B^⊥⟧ ⊗ ⟦C^⊥⟧`; commuting each premise's par, the same law
  gives `(⟦B^⊥⟧ ⊗ ⟦C^⊥⟧) ⅋ (⟦B⟧ ⅋ ⟦C⟧)`, and commutativity the goal.
#302's adapter (relocation) and Lemma 6.6, false as printed (#286), are not used.

**What is conditional.** This is η-expanded vehicle membership under `LeafAdequate`, not identity
for all types from the basis alone. `LeafAdequate` asks link adequacy separately at every pair of
leaf addresses. What #303 relates to the axiom is `ConnectorAdequate` at the root pair `(0, ε)`,
`(1, ε)`, and #302's adapter gives a relocation of one atomic behaviour between two addresses;
neither is shown here to transfer the two-sided interaction to a joint relocation of the pair. So
"root atomic adequacy plus the basis axioms implies `LeafAdequate`" is **not derived here**; it is
derived in `LeafAdequacy` (#306), by equivariance of `LinkAdequate` under one joint relocation,
which makes this result unconditional relative to the atomic axioms. `leafAdequate_of_uniform`
assumes adequacy at every pair of addresses, which is stronger than #302–#303 give;
`posBasis` meets it only because nothing in it interacts. Nor is `etaVehicle A` proved to be the
stable vehicle of a well-typed η-expanded proof-structure for every `A` (by hand, below; Lean for
`X₀ ⊗ X₁`).

**Typed links, not discrimination** (`LocatedBasis.etaVehicle_mem_mismatched`). The induction does
not look at atom indices: for `A` and `B` of the same shape with pairwise adequate leaves, `ξ_A`
lies in `⟦⊢ A, B^⊥⟧`, whatever the atoms of `B`. This is #304's no-go lifted to compound formulas
under the pairwise hypothesis: the result says the interpretation keeps correctly typed identity
links, and the typing is the syntax's, as #58's decision has it. #304's `ConnectorAdequate.mix`,
which derives pairwise from atomwise adequacy, is stated at the root sites only; its analogue at
leaf addresses is not proved here (it is in `LeafAdequacy`, #306).

**By hand and in Lean.** In Lean: everything named above, and in `EtaExpansionExamples` the stable
vehicle of `X₀ ⊗ X₁` and a basis, #303's `posBasis`, adequate at every pair of addresses, so
realising every η-expansion, mismatched ones included. By hand only: that `ξ_A` is #294's stable
vehicle in general, up to presentation.

**What is not claimed.** Lemma 6.8, cut, Thm 6.7 in full (the ⊗ rule's relocation of a premise's
vehicle, MIX, cut elimination), the normalising bases, typed completeness, and source
correspondence for the connectives (#298, #299). Not an instance of a printed result: ES2022 states
no η-expansion lemma, and its Lemma 6.4 is for its own connectives, by another proof.
-/

namespace TranscendentalSyntax.MLL

open SourceStellar

/-! ## The bundled connectives: monotonicity and the four-operand law -/

namespace IndexedBehaviour

/-- **The par is monotone in its right operand**, for two operands with the same sites. -/
theorem par_mono_right {U : PreBehaviour signature} (A X Y : IndexedBehaviour U)
    (hs : X.sites = Y.sites) (hc : ∀ Φ, X.carrier Φ → Y.carrier Φ) (hX : Apart A.sites X.sites)
    (hY : Apart A.sites Y.sites) : ∀ Φ, (A.par X hX).carrier Φ → (A.par Y hY).carrier Φ := by
  obtain ⟨sX, cX, iX⟩ := X
  obtain ⟨sY, cY, iY⟩ := Y
  obtain rfl : sX = sY := hs
  refine PreBehaviour.orthogonalIn_antitone (PreBehaviour.orthogonalIn_antitone
    (PreBehaviour.orthogonalIn_antitone ?_))
  rintro _ ⟨a, y, ha, hy, rfl⟩
  exact ⟨a, y, ha, PreBehaviour.orthogonalIn_antitone hc y hy, rfl⟩

/-- **Linear distributivity, bundled**: `(A ⅋ B) ⊗ C ⊆ A ⅋ (B ⊗ C)` for indexed behaviours of the
linear universe at pairwise apart sites. -/
theorem par_tensor_subset_linear (A B C : IndexedBehaviour linearBase)
    (h₁₂ : Apart A.sites B.sites) (h₂₃ : Apart B.sites C.sites) (h₁₃ : Apart A.sites C.sites) :
    ∀ Ψ, ((A.par B h₁₂).tensor C (fun ℓ h h₃ => h.elim (fun h₁ => h₁₃ ℓ h₁ h₃)
        fun h₂ => h₂₃ ℓ h₂ h₃)).carrier Ψ →
      (A.par (B.tensor C h₂₃) (fun ℓ h₁ h => h.elim (h₁₂ ℓ h₁) (h₁₃ ℓ h₁))).carrier Ψ :=
  tensorAt_parAt_subset_linear h₁₂ h₂₃ h₁₃ B.isBehaviour C.isBehaviour.subset

variable (P P' Q Q' : IndexedBehaviour linearBase) (hPP' : Apart P.sites P'.sites)
  (hPQ : Apart P.sites Q.sites) (hPQ' : Apart P.sites Q'.sites) (hP'Q : Apart P'.sites Q.sites)
  (hP'Q' : Apart P'.sites Q'.sites) (hQQ' : Apart Q.sites Q'.sites)

/-- **`P ⊗ (Q ⅋ Q') ⊆ (P ⊗ Q) ⅋ Q'`**, distributivity with the operands exchanged. -/
theorem tensor_par_subset_linear :
    ∀ Ψ, (P.tensor (Q.par Q' hQQ') fun ℓ h h' => h'.elim (hPQ ℓ h) (hPQ' ℓ h)).carrier Ψ →
      ((P.tensor Q hPQ).par Q' fun ℓ h h' => h.elim (fun h => hPQ' ℓ h h')
        fun h => hQQ' ℓ h h').carrier Ψ := by
  have hU := baseUniverse_linearBase
  intro Ψ h
  rw [tensor_comm hU, tensor_congr (par_comm hU Q Q' hQQ') rfl _
    (fun ℓ h h' => h.elim (fun h => hPQ' ℓ h' h) fun h => hPQ ℓ h' h)] at h
  have h' := par_tensor_subset_linear Q' Q P (fun ℓ h h' => hQQ' ℓ h' h)
    (fun ℓ h h' => hPQ ℓ h' h) (fun ℓ h h' => hPQ' ℓ h' h) Ψ h
  rw [par_congr rfl (tensor_comm hU Q P fun ℓ h h' => hPQ ℓ h' h) _
    (fun ℓ h h' => h'.elim (fun h' => hPQ' ℓ h' h) fun h' => hQQ' ℓ h' h),
    par_comm hU] at h'
  exact h'

/-- **The four-operand law: `(P ⅋ P') ⊗ (Q ⅋ Q') ⊆ (P ⊗ Q) ⅋ (P' ⅋ Q')`**, for indexed behaviours
of the linear universe at pairwise apart sites: a located form of ES2022 Lemma 6.4's shape, from
distributivity twice, #299's commutativity and #301's associativity. -/
theorem tensor_par_par_subset_linear :
    ∀ Ψ, ((P.par P' hPP').tensor (Q.par Q' hQQ') fun ℓ h h' =>
        h.elim (fun h => h'.elim (hPQ ℓ h) (hPQ' ℓ h))
          fun h => h'.elim (hP'Q ℓ h) (hP'Q' ℓ h)).carrier Ψ →
      ((P.tensor Q hPQ).par (P'.par Q' hP'Q') fun ℓ h h' =>
        h.elim (fun h => h'.elim (fun h' => hPP' ℓ h h') (hPQ' ℓ h))
          fun h => h'.elim (fun h' => hP'Q ℓ h' h) (hQQ' ℓ h)).carrier Ψ := by
  have hU := baseUniverse_linearBase
  intro Ψ h
  rw [tensor_congr (par_comm hU P P' hPP') rfl _
    (fun ℓ (h : (P'.par P fun ℓ h h' => hPP' ℓ h' h).sites ℓ) (h' : (Q.par Q' hQQ').sites ℓ) =>
      h.elim (fun h => h'.elim (hP'Q ℓ h) (hP'Q' ℓ h)) fun h => h'.elim (hPQ ℓ h) (hPQ' ℓ h))] at h
  have h₁ := par_tensor_subset_linear P' P (Q.par Q' hQQ') (fun ℓ h h' => hPP' ℓ h' h)
    (fun ℓ h h' => h'.elim (hPQ ℓ h) (hPQ' ℓ h)) (fun ℓ h h' => h'.elim (hP'Q ℓ h) (hP'Q' ℓ h)) Ψ h
  have h₂ := par_mono_right P' (P.tensor (Q.par Q' hQQ') fun ℓ h h' =>
      h'.elim (hPQ ℓ h) (hPQ' ℓ h)) ((P.tensor Q hPQ).par Q' fun ℓ h h' =>
      h.elim (fun h => hPQ' ℓ h h') fun h => hQQ' ℓ h h')
    (sitesUnion_assoc _ _ _) (tensor_par_subset_linear P Q Q' hPQ hPQ' hQQ') _
    (fun ℓ h h' => h'.elim (fun h' => h'.elim (fun h' => hPP' ℓ h' h) (hP'Q ℓ h))
      (hP'Q' ℓ h)) Ψ h₁
  rw [par_assoc_linear P' (P.tensor Q hPQ) Q'
      (fun ℓ h h' => h'.elim (fun h' => hPP' ℓ h' h) (hP'Q ℓ h))
      (fun ℓ h h' => h.elim (fun h => hPQ' ℓ h h') fun h => hQQ' ℓ h h') hP'Q',
    par_congr (par_comm hU P' (P.tensor Q hPQ)
      (fun ℓ h h' => h'.elim (fun h' => hPP' ℓ h' h) (hP'Q ℓ h))) rfl _
      (fun ℓ h h' => h.elim (fun h => h.elim (fun h => hPQ' ℓ h h') fun h => hQQ' ℓ h h')
        fun h => hP'Q' ℓ h h'),
    ← par_assoc_linear (P.tensor Q hPQ) P' Q'
      (fun ℓ h h' => h.elim (fun h => hPP' ℓ h h') fun h => hP'Q ℓ h' h)
      hP'Q' (fun ℓ h h' => h.elim (fun h => hPQ' ℓ h h') fun h => hQQ' ℓ h h')] at h₂
  exact h₂

end IndexedBehaviour

/-! ## An identity link at two leaf addresses -/

section Link

variable {w w' : SequentVertex}

/-- **The link star at `w` and `w'`**: `[+s_w(X), +s_{w'}(X)]`, `s_w` the address site of `w`.
At `(0, ε)` and `(1, ε)` it is #303's `axiomStar`. -/
def linkStar (w w' : SequentVertex) : RawStar signature :=
  binaryStar (stableRay true (.address w)) (stableRay true (.address w'))

/-- **The link vehicle**: the one star `[+s_w(X), +s_{w'}(X)]`. -/
def linkVehicle (w w' : SequentVertex) : RawConstellation signature :=
  RawConstellation.ofList [linkStar w w']

/-- **At the two conclusions it is #303's axiom vehicle.** -/
theorem linkVehicle_root : linkVehicle (0, []) (1, []) = axiomVehicle := rfl

theorem linkVehicle_zero : linkVehicle w w' 0 = some (linkStar w w') := rfl

/-- **A ray of the link vehicle is `+s_w(X)` or `+s_{w'}(X)`**, at the occurrence `0`. -/
theorem linkVehicle_ray {i : Nat} (r : IndexedRay (linkVehicle w w') i) :
    i = 0 ∧ (r.value = stableRay true (.address w) ∨ r.value = stableRay true (.address w')) := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · have hc : r.count = 2 :=
      congrArg Sigma.fst (Option.some.inj (r.found.symm.trans linkVehicle_zero))
    have hlt : r.index.val < 2 := hc ▸ r.index.isLt
    refine ⟨rfl, ?_⟩
    rw [IndexedRay.value_eq_of_position r ⟨2, (linkStar w w').2, linkVehicle_zero,
      ⟨r.index.val, hlt⟩⟩ rfl]
    by_cases h0 : r.index.val = 0
    · exact .inl (by simp [IndexedRay.value, linkStar, binaryStar, h0])
    · exact .inr (by simp [IndexedRay.value, linkStar, binaryStar, h0])
  · have hf := r.found
    rw [show linkVehicle w w' i = none from List.getElem?_eq_none (by simp; omega)] at hf
    cases hf

theorem linkVehicle_support : (linkVehicle w w').SupportBelow 1 := fun i hi => by
  rcases Nat.eq_zero_or_pos i with rfl | h
  · exact Nat.one_pos
  · rw [show linkVehicle w w' i = none from List.getElem?_eq_none (by simp; omega)] at hi
    exact absurd hi (by simp)

/-- **The link vehicle is at its two address sites.** -/
theorem linkVehicle_locatedAt :
    stableLocations.LocatedAt (sitesUnion (addressSite w) (addressSite w')) selectStable
      (linkVehicle w w') := fun r _ => by
  rcases (linkVehicle_ray r).2 with e | e
  · exact ⟨.address w, .inl rfl, e ▸ stableRay_at true _⟩
  · exact ⟨.address w', .inr rfl, e ▸ stableRay_at true _⟩

theorem linkVehicle_not_dual {i j : Nat} (r : IndexedRay (linkVehicle w w') i)
    (s : IndexedRay (linkVehicle w w') j) : ¬ Dual selectStable r.value s.value := fun hd => by
  rcases (linkVehicle_ray r).2 with e | e <;> rcases (linkVehicle_ray s).2 with e' | e' <;>
    · rw [e, e'] at hd
      exact absurd (dual_stableRay_iff.mp hd).2.2.1 (by decide)

/-- **The link vehicle lies in `𝒰` at its two sites**: one star, no link. -/
theorem linkVehicle_mem :
    stableLocations.UniverseAt selectStable linearBase
      (sitesUnion (addressSite w) (addressSite w')) (linkVehicle w w') :=
  have hone : (linkVehicle w w').AtMostOnePartner selectStable := fun r s _ hd _ =>
    (linkVehicle_not_dual r s hd).elim
  ⟨⟨⟨1, linkVehicle_support⟩, hone,
    (RawConstellation.AtMostOnePartner.finiteClasses_iff_dependencyAcyclic linkVehicle_support
      hone linkVehicle_locatedAt.renamingLinked).mpr
      fun t _ _ _ => linkVehicle_not_dual t.link.left t.link.right t.link.dual⟩,
    linkVehicle_locatedAt⟩

/-- **Link adequacy at `w` and `w'`**: #303's connector adequacy moved to two leaf addresses. For
`A` at `s_w` and `B` at `s_{w'}`, every member `b` of `B` with the link added passes every test
`a ∈ A^⊥` (taken at `s_w`): `(a ⊎ b) ⊎ [+s_w(X), +s_{w'}(X)]` is linear. -/
def LinkAdequate (w w' : SequentVertex) (A B : PreBehaviour signature) : Prop :=
  ∀ a, negAt linearBase (addressSite w) A a → ∀ b, B b →
    linearBase ((a.disjointUnion b).disjointUnion (linkVehicle w w'))

/-- **At the two conclusions it is #303's connector adequacy.** -/
theorem linkAdequate_root : LinkAdequate (0, []) (1, []) = ConnectorAdequate := rfl

/-- **Distinct addresses have apart address sites.** -/
theorem addressSite_apart (h : w ≠ w') : Apart (addressSite w) (addressSite w') :=
  fun _ h₁ h₂ => h (StableSite.address.inj (h₁.symm.trans h₂))

/-- **Link adequacy is membership of the link's par** (#303's `mem_parAt_iff` at two leaf
addresses): for any `A` and a behaviour `B` at `s_{w'}`, `w ≠ w'`, the link vehicle lies in
`A ⅋ B^⊥` exactly when `A` and `B` are link-adequate at `w`, `w'`. -/
theorem mem_parAt_link_iff (hww : w ≠ w') {A B : PreBehaviour signature}
    (hB : IsBehaviourAt linearBase (addressSite w') B) :
    parAt linearBase (addressSite w) (addressSite w') A
        (negAt linearBase (addressSite w') B) (linkVehicle w w') ↔ LinkAdequate w w' A B := by
  have hP := Locations.isPole_universeAt (Λ := stableLocations) baseUniverse_linearBase
    (sitesUnion (addressSite w) (addressSite w'))
  have hsub := Locations.pretensor_universeAt (Λ := stableLocations) baseUniverse_linearBase
    (addressSite_apart hww) (L := sitesUnion (addressSite w) (addressSite w'))
    (fun _ => Or.inl) (fun _ => Or.inr) (A := negAt linearBase (addressSite w) A) (B := B)
    (fun _ h => h.1) hB.subset
  rw [parAt_eq, negAt_negAt baseUniverse_linearBase hB]
  show PreBehaviour.orthogonalIn _ _ (PreBehaviour.orthogonalIn _ _
      (PreBehaviour.orthogonalIn _ _ ((negAt linearBase (addressSite w) A).pretensor B)))
    (linkVehicle w w') ↔ _
  rw [PreBehaviour.triorthogonalIn hP.symm hsub]
  constructor
  · rintro ⟨-, h⟩ a ha b hb
    exact (h _ ⟨a, b, ha, hb, rfl⟩).1
  · intro h
    refine ⟨linkVehicle_mem, ?_⟩
    rintro _ ⟨a, b, ha, hb, rfl⟩
    exact ⟨h a ha b hb, Locations.LocatedAt.disjointUnion (hsub _ ⟨a, b, ha, hb, rfl⟩).2
      linkVehicle_locatedAt⟩

end Link

/-! ## The η-expanded identity vehicle -/

/-- **The η-expanded identity vehicle `ξ_A`** of `A` at `w` and of `A^⊥` at `w'`: one link star
for each atom leaf `π` of `A`, joining `w·π` and `w'·π`, the positive atom's address first (the
leaf of `Xᵢ`, at `w·π` when `A` has `Xᵢ` there and at `w'·π` when it has `Xᵢ^⊥`). The union is
#294's stable vehicle up to the order of its stars (`EtaExpansionExamples` checks one case). -/
def etaVehicle : Formula → SequentVertex → SequentVertex → RawConstellation signature
  | .atom _, w, w' => linkVehicle w w'
  | .negAtom _, w, w' => linkVehicle w' w
  | .tensor a b, w, w' =>
      (etaVehicle a (child w .left) (child w' .left)).disjointUnion
        (etaVehicle b (child w .right) (child w' .right))
  | .par a b, w, w' =>
      (etaVehicle a (child w .left) (child w' .left)).disjointUnion
        (etaVehicle b (child w .right) (child w' .right))

namespace LocatedBasis

variable (Ω : LocatedBasis linearBase)

/-- **Adequacy at the leaves of two formulas of the same shape**, `A` at `w` and `B^⊥` at `w'`:
at each atom leaf `π`, the atomic behaviours of `A` and of `B` there are link-adequate, the
positive occurrence first. False for two formulas of different shapes. For `B = A` it is the
adequacy of each correctly typed identity link of `A`'s η-expansion. -/
def LeafAdequate : Formula → Formula → SequentVertex → SequentVertex → Prop
  | .atom i, .atom j, w, w' =>
      LinkAdequate w w' (Ω.behaviour i w).carrier (Ω.behaviour j w').carrier
  | .negAtom i, .negAtom j, w, w' =>
      LinkAdequate w' w (Ω.behaviour j w').carrier (Ω.behaviour i w).carrier
  | .tensor a b, .tensor c d, w, w' =>
      LeafAdequate a c (child w .left) (child w' .left) ∧
        LeafAdequate b d (child w .right) (child w' .right)
  | .par a b, .par c d, w, w' =>
      LeafAdequate a c (child w .left) (child w' .left) ∧
        LeafAdequate b d (child w .right) (child w' .right)
  | _, _, _, _ => False

/-- **Interpretations at addresses of distinct conclusions are at apart sites.** -/
theorem interp_apart_of_index {w w' : SequentVertex} (h : w.1 ≠ w'.1) (A B : Formula) :
    Apart (Ω.interp A w).sites (Ω.interp B w').sites := fun _ h₁ h₂ =>
  h ((index_of_below (Ω.interp_below A w h₁)).symm.trans (index_of_below (Ω.interp_below B w' h₂)))

/-- **The vehicle `ξ_A` lies in `⟦A⟧_w ⅋ ⟦B^⊥⟧_{w'}`**, for `w` and `w'` at distinct conclusions,
when the leaves of `A` and `B` are adequate, by induction on `A` (and `B`, of the same shape). -/
theorem etaVehicle_mem_par : ∀ (A B : Formula) (w w' : SequentVertex) (hw : w.1 ≠ w'.1),
    Ω.LeafAdequate A B w w' →
      ((Ω.interp A w).par (Ω.interp B.dual w') (Ω.interp_apart_of_index hw A B.dual)).carrier
        (etaVehicle A w w')
  | .atom i, .atom j, w, w', hw, h => by
      have hne : w ≠ w' := fun e => hw (congrArg Prod.fst e)
      have hB := (Ω.behaviour j w').isBehaviour
      rw [Ω.sites_eq] at hB
      show parAt linearBase (Ω.behaviour i w).sites (Ω.behaviour j w').sites _
        (negAt linearBase (Ω.behaviour j w').sites _) (linkVehicle w w')
      rw [Ω.sites_eq, Ω.sites_eq]
      exact (mem_parAt_link_iff hne hB).mpr h
  | .negAtom i, .negAtom j, w, w', hw, h => by
      have hne : w' ≠ w := fun e => hw (congrArg Prod.fst e).symm
      have hB := (Ω.behaviour i w).isBehaviour
      rw [Ω.sites_eq] at hB
      show parAt linearBase (Ω.behaviour i w).sites (Ω.behaviour j w').sites
        (negAt linearBase (Ω.behaviour i w).sites _) _ (linkVehicle w' w)
      rw [Ω.sites_eq, Ω.sites_eq, parAt_comm baseUniverse_linearBase]
      exact (mem_parAt_link_iff hne hB).mpr h
  | .tensor a b, .tensor c d, w, w', hw, h => by
      have hl : (child w .left).1 ≠ (child w' .left).1 := hw
      have hr : (child w .right).1 ≠ (child w' .right).1 := hw
      have hlr : (child w .left).1 ≠ (child w' .right).1 := hw
      have hrl : (child w .right).1 ≠ (child w' .left).1 := hw
      have ha := etaVehicle_mem_par a c _ _ hl h.1
      have hb := etaVehicle_mem_par b d _ _ hr h.2
      have hmem := Locations.pretensor_subset_tensorIn_universeAt baseUniverse_linearBase
        (fun ℓ h₁ h₂ => h₁.elim (fun h₁ => h₂.elim (Ω.interp_apart a b w ℓ h₁)
            (Ω.interp_apart_of_index hlr a d.dual ℓ h₁))
          fun h₁ => h₂.elim (fun h₂ => Ω.interp_apart_of_index hrl b c.dual ℓ h₂ h₁)
            (fun h₂ => Ω.interp_apart c.dual d.dual w' ℓ h₁ h₂))
        (fun _ => Or.inl) (fun _ => Or.inr)
        ((Ω.interp a _).par (Ω.interp c.dual _) (Ω.interp_apart_of_index hl _ _)).isBehaviour.subset
        ((Ω.interp b _).par (Ω.interp d.dual _) (Ω.interp_apart_of_index hr _ _)).isBehaviour.subset
        _ ⟨_, _, ha, hb, rfl⟩
      exact IndexedBehaviour.tensor_par_par_subset_linear _ _ _ _
        (Ω.interp_apart_of_index hl a c.dual) (Ω.interp_apart a b w)
        (Ω.interp_apart_of_index hlr a d.dual)
        (fun ℓ h₁ h₂ => Ω.interp_apart_of_index hrl b c.dual ℓ h₂ h₁)
        (Ω.interp_apart c.dual d.dual w') (Ω.interp_apart_of_index hr b d.dual) _ hmem
  | .par a b, .par c d, w, w', hw, h => by
      have hU := baseUniverse_linearBase
      have hl : (child w .left).1 ≠ (child w' .left).1 := hw
      have hr : (child w .right).1 ≠ (child w' .right).1 := hw
      have hlr : (child w .left).1 ≠ (child w' .right).1 := hw
      have hrl : (child w .right).1 ≠ (child w' .left).1 := hw
      have ha := etaVehicle_mem_par a c _ _ hl h.1
      have hb := etaVehicle_mem_par b d _ _ hr h.2
      rw [IndexedBehaviour.par_comm hU] at ha hb
      have hmem := Locations.pretensor_subset_tensorIn_universeAt hU
        (fun ℓ h₁ h₂ => h₁.elim (fun h₁ => h₂.elim
            (fun h₂ => Ω.interp_apart c.dual d.dual w' ℓ h₁ h₂)
            (fun h₂ => Ω.interp_apart_of_index hrl b c.dual ℓ h₂ h₁))
          fun h₁ => h₂.elim (fun h₂ => Ω.interp_apart_of_index hlr a d.dual ℓ h₁ h₂)
            (fun h₂ => Ω.interp_apart a b w ℓ h₁ h₂))
        (fun _ => Or.inl) (fun _ => Or.inr)
        ((Ω.interp c.dual _).par (Ω.interp a _) _).isBehaviour.subset
        ((Ω.interp d.dual _).par (Ω.interp b _) _).isBehaviour.subset
        _ ⟨_, _, ha, hb, rfl⟩
      have h' := IndexedBehaviour.tensor_par_par_subset_linear _ _ _ _
        (fun ℓ h₁ h₂ => Ω.interp_apart_of_index hl a c.dual ℓ h₂ h₁)
        (Ω.interp_apart c.dual d.dual w')
        (fun ℓ h₁ h₂ => Ω.interp_apart_of_index hrl b c.dual ℓ h₂ h₁)
        (Ω.interp_apart_of_index hlr a d.dual) (Ω.interp_apart a b w)
        (fun ℓ h₁ h₂ => Ω.interp_apart_of_index hr b d.dual ℓ h₂ h₁) _ hmem
      rw [IndexedBehaviour.par_comm hU] at h'
      exact h'
  | .atom _, .negAtom _, _, _, _, h => h.elim
  | .atom _, .tensor _ _, _, _, _, h => h.elim
  | .atom _, .par _ _, _, _, _, h => h.elim
  | .negAtom _, .atom _, _, _, _, h => h.elim
  | .negAtom _, .tensor _ _, _, _, _, h => h.elim
  | .negAtom _, .par _ _, _, _, _, h => h.elim
  | .tensor _ _, .atom _, _, _, _, h => h.elim
  | .tensor _ _, .negAtom _, _, _, _, h => h.elim
  | .tensor _ _, .par _ _, _, _, _, h => h.elim
  | .par _ _, .atom _, _, _, _, h => h.elim
  | .par _ _, .negAtom _, _, _, _, h => h.elim
  | .par _ _, .tensor _ _, _, _, _, h => h.elim

/-- **The sequent `⊢ A, B`**: the par of `⟦A⟧` at `(0, ε)` and `⟦B⟧` at `(1, ε)`. -/
theorem sequent_pair (A B : Formula) :
    Ω.sequent [A, B] =
      (Ω.interp A (0, [])).par (Ω.interp B (1, [])) (Ω.interp_apart_of_index (by decide) A B) :=
  (Ω.conclusions_cons A 0 [(B, 1)] (nodup_indexed [A, B] 0)).trans
    (IndexedBehaviour.par_congr rfl ((Ω.conclusions_cons B 1 [] _).trans
      (IndexedBehaviour.par_one baseUniverse_linearBase _)) _ _)

/-- **η-expansion over a located basis**: if every identity link of `A`'s η-expansion is adequate,
the η-expanded vehicle `ξ_A` lies in `⟦⊢ A, A^⊥⟧`. Conditional on leafwise adequacy, which is not
derived here from root adequacy and the basis axioms (`LeafAdequacy` derives it, #306). -/
theorem etaVehicle_mem (A : Formula) (h : Ω.LeafAdequate A A (0, []) (1, [])) :
    (Ω.sequent [A, A.dual]).carrier (etaVehicle A (0, []) (1, [])) := by
  rw [Ω.sequent_pair]
  exact Ω.etaVehicle_mem_par A A (0, []) (1, []) (by decide) h

/-- **Mismatched atoms, same shape**: if the leaves of `A` and `B` are adequate pairwise, `ξ_A`
lies in `⟦⊢ A, B^⊥⟧`, whatever the atom indices of `B`. -/
theorem etaVehicle_mem_mismatched (A B : Formula) (h : Ω.LeafAdequate A B (0, []) (1, [])) :
    (Ω.sequent [A, B.dual]).carrier (etaVehicle A (0, []) (1, [])) := by
  rw [Ω.sequent_pair]
  exact Ω.etaVehicle_mem_par A B (0, []) (1, []) (by decide) h

/-- **Uniform adequacy gives the leaves' adequacy**: if every atom is link-adequate at every
pair of addresses, every identity link of every formula is. -/
theorem leafAdequate_of_uniform
    (h : ∀ i u u', LinkAdequate u u' (Ω.behaviour i u).carrier (Ω.behaviour i u').carrier) :
    ∀ (A : Formula) (w w' : SequentVertex), Ω.LeafAdequate A A w w'
  | .atom i, w, w' => h i w w'
  | .negAtom i, w, w' => h i w' w
  | .tensor a b, _, _ => ⟨leafAdequate_of_uniform h a _ _, leafAdequate_of_uniform h b _ _⟩
  | .par a b, _, _ => ⟨leafAdequate_of_uniform h a _ _, leafAdequate_of_uniform h b _ _⟩

/-- **The atomic case at the conclusions is #303's**: the leaves' adequacy of `Xᵢ` at `(0, ε)`
and `(1, ε)` is the connector adequacy of `LocatedBasis.axiomVehicle_mem_iff`. -/
theorem leafAdequate_atom (i : Nat) :
    Ω.LeafAdequate (.atom i) (.atom i) (0, []) (1, []) ↔
      ConnectorAdequate (Ω.behaviour i (0, [])).carrier (Ω.behaviour i (1, [])).carrier :=
  Iff.rfl

end LocatedBasis

end TranscendentalSyntax.MLL
