import TranscendentalSyntax.LinearFreezing
import TranscendentalSyntax.LocatedOneClass

/-!
# One-class connectives at located sites

The next step of #58's C3 programme after #342 (candidate (b) of the MLL-laws study, §§3–7): #299's
indexed connectives with #342's relative one-class relation `O¹_L` (`OneAt L`) in place of #292's
`O_L`, and associativity of the tensor at located sites under nonemptiness. Each item is a
reconstruction (#58's evidence label 6), counting classes, on the library's ray-injective execution,
which ES2022 Def 2.16 does not ask for, at the stable sites (`stableLocations`, `selectStable`), in
#292's linear base (`linearBase`). `𝒰_L` below is the linear universe at `L`.

**Sub-union closure (D)** (`linearBase_left`, `universeAt_left`, `oneAt_down`): a member of `𝒰_L`
of the form `Φ ⊎ T` has `Φ` in `𝒰_L`: bounded support, at most one partner, location and
acyclicity pass to a sub-union. So `O¹_L X (Y ⊎ Z)` gives `X ⊎ Y ∈ 𝒰_L`, the hypothesis `hdown` of
`PreBehaviour.orthogonalIn_pretensor_biorthogonalIn_of_nonempty`, here instantiated for `OneAt`.
`OneAt` is not a pole (#334: `¬ OneAt L ∅ ∅`); (D) and nonemptiness take the place of the empty
test.

**The connectives** (`negOneAt`, `tensorOneAt`, `parOneAt`, #299's `negAt`, `tensorAt`, `parAt` with
`O¹` in place of `O_L`): the orthogonal in `𝒰_L`, the bi-orthogonal of the pre-tensor in
`𝒰_{L₁ ∪ L₂}`, and `¬(¬A ⊗ ¬B)` with each inner negation at its operand's sites. They are behaviours
relative to `𝒰_L` (`isOneBehaviourAt_negOneAt`, `isOneBehaviourAt_tensorOneAt`,
`isOneBehaviourAt_parOneAt`), and the dualities of #299 hold, as `O¹_L` is symmetric: involution
(`negOneAt_negOneAt`), De Morgan (`negOneAt_tensorOneAt`, `negOneAt_parOneAt`), and commutativity
(`tensorOneAt_comm`, `parOneAt_comm`). #299's MIX inclusion `tensorAt_subset_parAt` does not carry
over: under nonemptiness it fails (`pretensor_not_parOneAt`, `tensorOneAt_not_subset_parOneAt`).
For members `a ∈ A`, `a' ∈ ¬A`, `b ∈ B`, `b' ∈ ¬B` at apart sites, `a ⊎ b` lies in `A ⊗ B` but not
in `A ⅋ B`: `(a ⊎ a') ⊎ (b ⊎ b')` has one class on each side and no link across, so two classes
(`not_singleClass_of_noLinkAcross`).

**Associativity at located sites** (`tensorOneAt_assoc`, `parOneAt_assoc`), the companions of
#300/#301's `tensorAt_assoc_linear` and `parAt_assoc_linear`, by the same route:
- the inner tensor at `L₂ ∪ L₃` lies in the closure at `L = L₁ ∪ L₂ ∪ L₃` of its pre-tensor
  (`tensorOneAt_subset_closure`), by #342's foreign-site elimination
  (`biorthogonalIn_extend_oneAt`);
- an inner pre-behaviour between a nonempty `Y` and its closure can be replaced by `Y` without a
  pole (`PreBehaviour.orthogonalIn_pretensor_between_of_nonempty`, its mirror), the pole-free form
  of #299's `PreBehaviour.IsPole.orthogonalIn_pretensor_between`;
- the pre-tensors then agree up to presentation.

The hypotheses are `L₁, L₂` and `L₂, L₃` apart, operands in their universes, and (N): nonempty
operands for `⊗`, nonempty orthogonals for `⅋`. The operands need not be behaviours.

**What is not claimed.**
- Soundness or cut for a one-class interpretation `⟦⊢ Γ⟧¹`; units; the polarity flip.
- Any equality between a `OneAt`-generated interpretation and #337's `StrictOne`: the study's
  partial probe shows they differ at a lone atom.
- ES2022 Lemma 5.2, Def 6.13 and Thm 6.14 as printed: those use `⊥¹` among all constellations, with
  no universe, and Def 6.13 sets `⟪⊢ Γ⟫¹ = Tests(⊢ Γ)^{⊥¹}`.
- The reading on sets of entries, and thesis Def 37.28 (partitions whose connexion graph is a tree
  containing all roots): no roots are asked here.
- The located semantics `⟦⊢ Γ⟧` is unchanged and stays an MLL+MIX semantics (#334): these
  connectives are a separate, relative construction, and `OneAt` is not a pole.
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature}

/-! ## Moving an inner closure out, without a pole -/

section Between

variable {U : PreBehaviour σ} {O : RawConstellation σ → RawConstellation σ → Prop}

/-- **An inner pre-behaviour between `Y` and its closure can be replaced by `Y`, without a pole**:
`(X ⊙ W)^⊥U = (X ⊙ Y)^⊥U` when `Y ⊆ W ⊆ Y^⊥⊥U`, for a symmetric, union-invariant relation with
sub-union closure and a nonempty `Y` in `U`. The pole-free form of
`PreBehaviour.IsPole.orthogonalIn_pretensor_between`. -/
theorem PreBehaviour.orthogonalIn_pretensor_between_of_nonempty (hS : ∀ Φ Ψ, O Φ Ψ → O Ψ Φ)
    (hunion : UnionInvariant O) (hdown : ∀ X Y Z, O X (Y.disjointUnion Z) → U (X.disjointUnion Y))
    {X Y W : PreBehaviour σ} (hYU : ∀ Φ, Y Φ → U Φ) (hY : ∃ y, Y y)
    (h₁ : ∀ Φ, Y Φ → W Φ)
    (h₂ : ∀ Φ, W Φ → PreBehaviour.orthogonalIn U O (PreBehaviour.orthogonalIn U O Y) Φ) :
    PreBehaviour.orthogonalIn U O (X.pretensor W) =
      PreBehaviour.orthogonalIn U O (X.pretensor Y) := by
  funext Φ
  refine propext ⟨PreBehaviour.orthogonalIn_antitone ?_ Φ, fun hΦ => ?_⟩
  · rintro _ ⟨x, y, hx, hy, rfl⟩
    exact ⟨x, y, hx, h₁ y hy, rfl⟩
  · rw [← PreBehaviour.orthogonalIn_pretensor_biorthogonalIn_of_nonempty hS hunion hdown hYU hY]
      at hΦ
    refine PreBehaviour.orthogonalIn_antitone ?_ Φ hΦ
    rintro _ ⟨x, w, hx, hw, rfl⟩
    exact ⟨x, w, hx, h₂ w hw, rfl⟩

/-- **The mirrored form**, for a relation that also does not see presentations. -/
theorem PreBehaviour.orthogonalIn_between_pretensor_of_nonempty (hS : ∀ Φ Ψ, O Φ Ψ → O Ψ Φ)
    (hO : PresentationInvariant O) (hunion : UnionInvariant O)
    (hdown : ∀ X Y Z, O X (Y.disjointUnion Z) → U (X.disjointUnion Y))
    {X Y W : PreBehaviour σ} (hYU : ∀ Φ, Y Φ → U Φ) (hY : ∃ y, Y y)
    (h₁ : ∀ Φ, Y Φ → W Φ)
    (h₂ : ∀ Φ, W Φ → PreBehaviour.orthogonalIn U O (PreBehaviour.orthogonalIn U O Y) Φ) :
    PreBehaviour.orthogonalIn U O (W.pretensor X) =
      PreBehaviour.orthogonalIn U O (Y.pretensor X) := by
  rw [PreBehaviour.orthogonalIn_pretensor_comm hO,
    PreBehaviour.orthogonalIn_pretensor_between_of_nonempty hS hunion hdown hYU hY h₁ h₂,
    PreBehaviour.orthogonalIn_pretensor_comm hO]

end Between

/-! ## Two sides with no link across have two classes -/

section TwoSides

variable {X Y : RawConstellation σ} {S : Bool → Nat → Prop}

/-- **A union with no link across, each side with a class, has not exactly one class**: a class
of each side is a class of the union (`RayInjectiveCorrectSaturatedDiagram.inl`, `.inr`), and the
two are told apart by `RayInjectiveCorrectSaturatedDiagram.split`. -/
theorem not_singleClass_of_noLinkAcross (h : X.NoLinkAcross Y S) (hX : X.SingleClass S)
    (hY : Y.SingleClass S) : ¬ (X.disjointUnion Y).SingleClass S := by
  rintro ⟨d, hd⟩
  obtain ⟨c₁, -⟩ := hX
  obtain ⟨c₂, -⟩ := hY
  have e : RayInjectiveCorrectSaturatedDiagram.inl Y h c₁ =
      RayInjectiveCorrectSaturatedDiagram.inr X h c₂ := (hd _).trans (hd _).symm
  have e' := congrArg (RayInjectiveCorrectSaturatedDiagram.split h) e
  rw [RayInjectiveCorrectSaturatedDiagram.split_inl, RayInjectiveCorrectSaturatedDiagram.split_inr]
    at e'
  cases e'

/-- `(a ⊎ b) ⊎ (c ⊎ d)` presents `(a ⊎ c) ⊎ (b ⊎ d)`. -/
private noncomputable def interchange (a b c d : RawConstellation σ) :
    ((a.disjointUnion b).disjointUnion (c.disjointUnion d)).PresentationEquiv
      ((a.disjointUnion c).disjointUnion (b.disjointUnion d)) :=
  (RawConstellation.disjointUnion_assoc a b (c.disjointUnion d)).trans
    (((RawConstellation.PresentationEquiv.refl a).disjointUnion
      ((RawConstellation.disjointUnion_assoc b c d).symm.trans
        (((RawConstellation.disjointUnion_comm b c).disjointUnion
          (RawConstellation.PresentationEquiv.refl d)).trans
          (RawConstellation.disjointUnion_assoc c b d)))).trans
      (RawConstellation.disjointUnion_assoc a c (b.disjointUnion d)).symm)

/-- **The interchange keeps one class.** -/
theorem singleClass_interchange {a b c d : RawConstellation σ}
    (h : ((a.disjointUnion b).disjointUnion (c.disjointUnion d)).SingleClass S) :
    ((a.disjointUnion c).disjointUnion (b.disjointUnion d)).SingleClass S :=
  RawConstellation.SingleClass.of_presentationEquiv (interchange a b c d) h

end TwoSides

end TranscendentalSyntax.SourceStellar

namespace TranscendentalSyntax.MLL

open SourceStellar

/-! ## Sub-union closure (D) -/

section SubUnion

variable {L : StableSite → Prop} {Φ T : RawConstellation signature}

/-- **The left side of a located union is located.** -/
theorem locatedAt_left (h : stableLocations.LocatedAt L selectStable (Φ.disjointUnion T)) :
    stableLocations.LocatedAt L selectStable Φ :=
  fun r hr => h (r.relabel (RawConstellation.disjointUnion_even Φ T _)) hr

/-- **The left side of a located union in the linear base is in the linear base**: bounded
support and at most one partner pass to it, and so does acyclicity
(`DependencyAcyclic.left_of_disjointUnion`), which is finitely many classes for both
(`RawConstellation.AtMostOnePartner.finiteClasses_iff_dependencyAcyclic`). -/
theorem linearBase_left (h : linearBase (Φ.disjointUnion T))
    (hl : stableLocations.LocatedAt L selectStable (Φ.disjointUnion T)) : linearBase Φ := by
  obtain ⟨⟨N, hN⟩, hone, hf⟩ := h
  have hN' : Φ.SupportBelow N := fun i hi => by
    have := hN (2 * i) (by rwa [RawConstellation.disjointUnion_even])
    omega
  have hone' : Φ.AtMostOnePartner selectStable :=
    (RawConstellation.RayEmbedding.inl Φ T).atMostOnePartner hone
  refine ⟨⟨N, hN'⟩, hone', ?_⟩
  rw [hone'.finiteClasses_iff_dependencyAcyclic hN'
    (Locations.LocatedAt.renamingLinked (locatedAt_left hl))]
  exact DependencyAcyclic.left_of_disjointUnion
    ((hone.finiteClasses_iff_dependencyAcyclic hN (Locations.LocatedAt.renamingLinked hl)).mp hf)

/-- **`𝒰_L` is closed under left sides of unions.** -/
theorem universeAt_left
    (h : stableLocations.UniverseAt selectStable linearBase L (Φ.disjointUnion T)) :
    stableLocations.UniverseAt selectStable linearBase L Φ :=
  ⟨linearBase_left h.1 h.2, locatedAt_left h.2⟩

/-- **(D) for `O¹_L`: sub-union closure**, `O¹_L X (Y ⊎ Z) → X ⊎ Y ∈ 𝒰_L`. The hypothesis `hdown`
of `PreBehaviour.orthogonalIn_pretensor_biorthogonalIn_of_nonempty` and
`PreBehaviour.tensorIn_assoc_of_nonempty`, for `OneAt`. -/
theorem oneAt_down (L : StableSite → Prop) :
    ∀ X Y Z : RawConstellation signature, OneAt L X (Y.disjointUnion Z) →
      stableLocations.UniverseAt selectStable linearBase L (X.disjointUnion Y) :=
  fun X Y Z h => universeAt_left (T := Z)
    (linearAt_of_presentationEquiv (RawConstellation.disjointUnion_assoc X Y Z).symm h.1)

/-- **Generic tensor associativity in one universe, for `O¹_L`**: #342's
`PreBehaviour.tensorIn_assoc_of_nonempty` with (D) instantiated, for nonempty pre-tensors in
`𝒰_L`. -/
theorem tensorIn_oneAt_assoc {A B C : PreBehaviour signature}
    (hAB : ∀ Φ, A.pretensor B Φ → stableLocations.UniverseAt selectStable linearBase L Φ)
    (hBC : ∀ Φ, B.pretensor C Φ → stableLocations.UniverseAt selectStable linearBase L Φ)
    (hAB' : ∃ w, A.pretensor B w) (hBC' : ∃ w, B.pretensor C w) :
    PreBehaviour.tensorIn (stableLocations.UniverseAt selectStable linearBase L) (OneAt L) A
        (PreBehaviour.tensorIn (stableLocations.UniverseAt selectStable linearBase L) (OneAt L)
          B C) =
      PreBehaviour.tensorIn (stableLocations.UniverseAt selectStable linearBase L) (OneAt L)
        (PreBehaviour.tensorIn (stableLocations.UniverseAt selectStable linearBase L) (OneAt L) A B)
        C :=
  PreBehaviour.tensorIn_assoc_of_nonempty (fun _ _ => oneAt_symm) (presentationInvariant_oneAt L)
    (unionInvariant_oneAt L) (oneAt_down L) hAB hBC hAB' hBC'

end SubUnion

/-! ## The one-class connectives -/

section Connectives

/-- **A one-class behaviour at `L`**: a behaviour relative to `𝒰_L` for `O¹_L`. -/
def IsOneBehaviourAt (L : StableSite → Prop) (A : PreBehaviour signature) : Prop :=
  PreBehaviour.IsBehaviourIn (stableLocations.UniverseAt selectStable linearBase L) (OneAt L) A

/-- **The one-class negation at `L`**: the `O¹_L`-orthogonal taken in `𝒰_L`. -/
def negOneAt (L : StableSite → Prop) (A : PreBehaviour signature) : PreBehaviour signature :=
  PreBehaviour.orthogonalIn (stableLocations.UniverseAt selectStable linearBase L) (OneAt L) A

/-- **The one-class tensor of an operand at `L₁` and one at `L₂`**: the `O¹`-bi-orthogonal of the
pre-tensor, taken in `𝒰_{L₁ ∪ L₂}`. -/
def tensorOneAt (L₁ L₂ : StableSite → Prop) (A B : PreBehaviour signature) :
    PreBehaviour signature :=
  PreBehaviour.tensorIn (stableLocations.UniverseAt selectStable linearBase (sitesUnion L₁ L₂))
    (OneAt (sitesUnion L₁ L₂)) A B

/-- **The one-class par**: `¬(¬A ⊗ ¬B)` at `L₁ ∪ L₂`, each inner negation at its operand's sites,
as #297's `localParAt`. -/
def parOneAt (L₁ L₂ : StableSite → Prop) (A B : PreBehaviour signature) : PreBehaviour signature :=
  negOneAt (sitesUnion L₁ L₂) (tensorOneAt L₁ L₂ (negOneAt L₁ A) (negOneAt L₂ B))

/-- **The par is `¬(¬A ⊗ ¬B)`.** -/
theorem parOneAt_eq (L₁ L₂ : StableSite → Prop) (A B : PreBehaviour signature) :
    parOneAt L₁ L₂ A B =
      negOneAt (sitesUnion L₁ L₂) (tensorOneAt L₁ L₂ (negOneAt L₁ A) (negOneAt L₂ B)) :=
  rfl

variable {L L₁ L₂ L₃ : StableSite → Prop} {A B C : PreBehaviour signature}

/-- **A one-class behaviour at `L` lies in `𝒰_L`.** -/
theorem IsOneBehaviourAt.subset (hA : IsOneBehaviourAt L A) :
    ∀ Φ, A Φ → stableLocations.UniverseAt selectStable linearBase L Φ :=
  fun _ h => PreBehaviour.lemma6_6_in hA h

/-- **The negation of a pre-behaviour of `𝒰_L` is a one-class behaviour at `L`.** -/
theorem isOneBehaviourAt_negOneAt
    (hA : ∀ Φ, A Φ → stableLocations.UniverseAt selectStable linearBase L Φ) :
    IsOneBehaviourAt L (negOneAt L A) :=
  ⟨A, hA, rfl⟩

/-- **The one-class tensor is a one-class behaviour at `L₁ ∪ L₂`.** -/
theorem isOneBehaviourAt_tensorOneAt :
    IsOneBehaviourAt (sitesUnion L₁ L₂) (tensorOneAt L₁ L₂ A B) :=
  PreBehaviour.tensorIn_isBehaviourIn _ _

/-- **So is the one-class par.** -/
theorem isOneBehaviourAt_parOneAt : IsOneBehaviourAt (sitesUnion L₁ L₂) (parOneAt L₁ L₂ A B) :=
  ⟨_, PreBehaviour.orthogonalIn_subset_universe, rfl⟩

/-- **Involution: `¬¬A = A`** for a one-class behaviour at `L`, as `O¹_L` is symmetric. -/
theorem negOneAt_negOneAt (hA : IsOneBehaviourAt L A) : negOneAt L (negOneAt L A) = A :=
  ((PreBehaviour.isBehaviourIn_iff (fun _ _ => oneAt_symm) A).mp hA).symm

/-- **De Morgan: `¬(A ⊗ B) = ¬A ⅋ ¬B`** at `L₁ ∪ L₂`, for one-class behaviours at `L₁` and `L₂`. -/
theorem negOneAt_tensorOneAt (hA : IsOneBehaviourAt L₁ A) (hB : IsOneBehaviourAt L₂ B) :
    negOneAt (sitesUnion L₁ L₂) (tensorOneAt L₁ L₂ A B) =
      parOneAt L₁ L₂ (negOneAt L₁ A) (negOneAt L₂ B) := by
  rw [parOneAt_eq, negOneAt_negOneAt hA, negOneAt_negOneAt hB]

/-- **Duality: `¬(A ⅋ B) = ¬A ⊗ ¬B`** at `L₁ ∪ L₂`, for any pre-behaviours: the tensor is a
one-class behaviour. -/
theorem negOneAt_parOneAt :
    negOneAt (sitesUnion L₁ L₂) (parOneAt L₁ L₂ A B) =
      tensorOneAt L₁ L₂ (negOneAt L₁ A) (negOneAt L₂ B) := by
  rw [parOneAt_eq]
  exact negOneAt_negOneAt isOneBehaviourAt_tensorOneAt

/-- **The one-class tensor is commutative**: `O¹` does not see presentations. -/
theorem tensorOneAt_comm : tensorOneAt L₁ L₂ A B = tensorOneAt L₂ L₁ B A := by
  unfold tensorOneAt
  rw [sitesUnion_comm L₂ L₁]
  exact PreBehaviour.tensorIn_comm (presentationInvariant_oneAt _) A B

/-- **So is the one-class par.** -/
theorem parOneAt_comm : parOneAt L₁ L₂ A B = parOneAt L₂ L₁ B A := by
  rw [parOneAt_eq, parOneAt_eq, tensorOneAt_comm, sitesUnion_comm L₂ L₁]

/-- **The pre-tensor lies in the one-class tensor**, for pre-behaviours of `𝒰_{L₁}` and
`𝒰_{L₂}` at apart sites. -/
theorem pretensor_subset_tensorOneAt (hL : Apart L₁ L₂)
    (hA : ∀ Φ, A Φ → stableLocations.UniverseAt selectStable linearBase L₁ Φ)
    (hB : ∀ Φ, B Φ → stableLocations.UniverseAt selectStable linearBase L₂ Φ) :
    ∀ Φ, A.pretensor B Φ → tensorOneAt L₁ L₂ A B Φ :=
  PreBehaviour.pretensor_subset_tensorIn (fun _ _ => oneAt_symm)
    (Locations.pretensor_universeAt baseUniverse_linearBase hL (fun _ => Or.inl) (fun _ => Or.inr)
      hA hB)

/-! ### No MIX under nonemptiness -/

/-- **MIX fails for the one-class connectives**: for `a ∈ A`, `a' ∈ ¬A`, `b ∈ B`, `b' ∈ ¬B` at apart
sites, `a ⊎ b` is not in `A ⅋ B`. The test `a' ⊎ b'` lies in `¬A ⊗ ¬B`, and
`(a ⊎ a') ⊎ (b ⊎ b')` has one class on each side and no link across, so not exactly one class.
#299's `O_L` par contains the tensor (`tensorAt_subset_parAt`); this one does not. -/
theorem pretensor_not_parOneAt (hL : Apart L₁ L₂) {a b a' b' : RawConstellation signature}
    (ha : A a) (ha' : negOneAt L₁ A a') (hb : B b) (hb' : negOneAt L₂ B b') :
    ¬ parOneAt L₁ L₂ A B (a.disjointUnion b) := by
  intro h
  have hT : tensorOneAt L₁ L₂ (negOneAt L₁ A) (negOneAt L₂ B) (a'.disjointUnion b') :=
    pretensor_subset_tensorOneAt hL (fun _ h => h.1) (fun _ h => h.1) _ ⟨a', b', ha', hb', rfl⟩
  have hA := ha'.2 a ha
  have hB := hb'.2 b hb
  exact not_singleClass_of_noLinkAcross
    (Locations.LocatedAt.noLinkAcross hL hA.1.2 hB.1.2) hA.2 hB.2
    (singleClass_interchange (oneAt_symm (h.2 _ hT)).2)

/-- **So the one-class tensor is not contained in the one-class par** as soon as `A`, `¬A`, `B`
and `¬B` are nonempty, for pre-behaviours of `𝒰_{L₁}` and `𝒰_{L₂}` at apart sites. -/
theorem tensorOneAt_not_subset_parOneAt (hL : Apart L₁ L₂)
    (hA : ∀ Φ, A Φ → stableLocations.UniverseAt selectStable linearBase L₁ Φ)
    (hB : ∀ Φ, B Φ → stableLocations.UniverseAt selectStable linearBase L₂ Φ)
    (hAn : ∃ a, A a) (hAn' : ∃ a', negOneAt L₁ A a') (hBn : ∃ b, B b)
    (hBn' : ∃ b', negOneAt L₂ B b') :
    ∃ Θ, tensorOneAt L₁ L₂ A B Θ ∧ ¬ parOneAt L₁ L₂ A B Θ := by
  obtain ⟨a, ha⟩ := hAn
  obtain ⟨a', ha'⟩ := hAn'
  obtain ⟨b, hb⟩ := hBn
  obtain ⟨b', hb'⟩ := hBn'
  exact ⟨_, pretensor_subset_tensorOneAt hL hA hB _ ⟨a, b, ha, hb, rfl⟩,
    pretensor_not_parOneAt hL ha ha' hb hb'⟩

end Connectives

/-! ## Associativity at located sites -/

section Associativity

variable {L L₁ L₂ L₃ : StableSite → Prop} {A B C : PreBehaviour signature}

/-- **The one-class tensor at `L₁ ∪ L₂` lies in the `O¹_L`-closure of its pre-tensor at any `L`
containing both**: #342's foreign-site elimination (`biorthogonalIn_extend_oneAt`). -/
theorem tensorOneAt_subset_closure (h₁ : ∀ ℓ, L₁ ℓ → L ℓ) (h₂ : ∀ ℓ, L₂ ℓ → L ℓ)
    (hL : Apart L₁ L₂)
    (hA : ∀ Φ, A Φ → stableLocations.UniverseAt selectStable linearBase L₁ Φ)
    (hB : ∀ Φ, B Φ → stableLocations.UniverseAt selectStable linearBase L₂ Φ) :
    ∀ Φ, tensorOneAt L₁ L₂ A B Φ → negOneAt L (negOneAt L (A.pretensor B)) Φ :=
  fun _ h => biorthogonalIn_extend_oneAt (fun ℓ h => h.elim (h₁ ℓ) (h₂ ℓ))
    (Locations.pretensor_universeAt baseUniverse_linearBase hL (fun _ => Or.inl) (fun _ => Or.inr)
      hA hB) h

/-- A nonempty pre-tensor. -/
private theorem pretensor_nonempty (hA : ∃ a, A a) (hB : ∃ b, B b) : ∃ w, A.pretensor B w :=
  let ⟨a, ha⟩ := hA
  let ⟨b, hb⟩ := hB
  ⟨_, a, b, ha, hb, rfl⟩

/-- **The inner one-class tensor of `B` and `C`, put in a larger `𝒰_L`, does not change a tensor
with `A`**, for nonempty `B` and `C`. -/
theorem orthogonalIn_pretensor_tensorOneAt (h₂₃ : Apart L₂ L₃) (h₂ : ∀ ℓ, L₂ ℓ → L ℓ)
    (h₃ : ∀ ℓ, L₃ ℓ → L ℓ)
    (hB : ∀ Φ, B Φ → stableLocations.UniverseAt selectStable linearBase L₂ Φ)
    (hC : ∀ Φ, C Φ → stableLocations.UniverseAt selectStable linearBase L₃ Φ)
    (hBn : ∃ b, B b) (hCn : ∃ c, C c) :
    negOneAt L (A.pretensor (tensorOneAt L₂ L₃ B C)) = negOneAt L (A.pretensor (B.pretensor C)) :=
  PreBehaviour.orthogonalIn_pretensor_between_of_nonempty (fun _ _ => oneAt_symm)
    (unionInvariant_oneAt L) (oneAt_down L)
    (Locations.pretensor_universeAt baseUniverse_linearBase h₂₃ h₂ h₃ hB hC)
    (pretensor_nonempty hBn hCn) (pretensor_subset_tensorOneAt h₂₃ hB hC)
    (tensorOneAt_subset_closure h₂ h₃ h₂₃ hB hC)

/-- **The mirrored form**, for the left operand of a tensor with `C`. -/
theorem orthogonalIn_tensorOneAt_pretensor (h₁₂ : Apart L₁ L₂) (h₁ : ∀ ℓ, L₁ ℓ → L ℓ)
    (h₂ : ∀ ℓ, L₂ ℓ → L ℓ)
    (hA : ∀ Φ, A Φ → stableLocations.UniverseAt selectStable linearBase L₁ Φ)
    (hB : ∀ Φ, B Φ → stableLocations.UniverseAt selectStable linearBase L₂ Φ)
    (hAn : ∃ a, A a) (hBn : ∃ b, B b) :
    negOneAt L ((tensorOneAt L₁ L₂ A B).pretensor C) = negOneAt L ((A.pretensor B).pretensor C) :=
  PreBehaviour.orthogonalIn_between_pretensor_of_nonempty (fun _ _ => oneAt_symm)
    (presentationInvariant_oneAt L) (unionInvariant_oneAt L) (oneAt_down L)
    (Locations.pretensor_universeAt baseUniverse_linearBase h₁₂ h₁ h₂ hA hB)
    (pretensor_nonempty hAn hBn) (pretensor_subset_tensorOneAt h₁₂ hA hB)
    (tensorOneAt_subset_closure h₁ h₂ h₁₂ hA hB)

/-- **Associativity of the one-class tensor at located sites** (a located analogue of ES2022
Prop 5.17(2) for `⊥¹`, counting classes): for pre-behaviours of `𝒰_{L₁}`, `𝒰_{L₂}`, `𝒰_{L₃}` with
`L₁, L₂` and `L₂, L₃` apart, under (N): `A`, `B`, `C` nonempty. Each inner tensor lies between its
pre-tensor and that pre-tensor's closure at all three sites (`tensorOneAt_subset_closure`, from
#342's foreign-site elimination), so it can be replaced by the pre-tensor without a pole; the
pre-tensors then agree up to presentation. `L₁, L₃` apart is not assumed, and the operands need
not be behaviours. -/
theorem tensorOneAt_assoc (h₁₂ : Apart L₁ L₂) (h₂₃ : Apart L₂ L₃)
    (hA : ∀ Φ, A Φ → stableLocations.UniverseAt selectStable linearBase L₁ Φ)
    (hB : ∀ Φ, B Φ → stableLocations.UniverseAt selectStable linearBase L₂ Φ)
    (hC : ∀ Φ, C Φ → stableLocations.UniverseAt selectStable linearBase L₃ Φ)
    (hAn : ∃ a, A a) (hBn : ∃ b, B b) (hCn : ∃ c, C c) :
    tensorOneAt L₁ (sitesUnion L₂ L₃) A (tensorOneAt L₂ L₃ B C) =
      tensorOneAt (sitesUnion L₁ L₂) L₃ (tensorOneAt L₁ L₂ A B) C := by
  have hl := orthogonalIn_pretensor_tensorOneAt (A := A) (L := sitesUnion L₁ (sitesUnion L₂ L₃))
    h₂₃ (fun _ h => Or.inr (Or.inl h)) (fun _ h => Or.inr (Or.inr h)) hB hC hBn hCn
  have hr := orthogonalIn_tensorOneAt_pretensor (C := C) (L := sitesUnion L₁ (sitesUnion L₂ L₃))
    h₁₂ (fun _ h => Or.inl h) (fun _ h => Or.inr (Or.inl h)) hA hB hAn hBn
  show negOneAt (sitesUnion L₁ (sitesUnion L₂ L₃))
      (negOneAt (sitesUnion L₁ (sitesUnion L₂ L₃)) (A.pretensor (tensorOneAt L₂ L₃ B C))) =
    negOneAt (sitesUnion (sitesUnion L₁ L₂) L₃)
      (negOneAt (sitesUnion (sitesUnion L₁ L₂) L₃) ((tensorOneAt L₁ L₂ A B).pretensor C))
  rw [← sitesUnion_assoc, hl, hr]
  unfold negOneAt
  rw [PreBehaviour.orthogonalIn_pretensor_assoc (presentationInvariant_oneAt _)]

/-- **Associativity of the one-class par at located sites**, for any pre-behaviours, with
`L₁, L₂` and `L₂, L₃` apart, under (N) for the orthogonals: `¬A`, `¬B`, `¬C` nonempty. By duality
(`negOneAt_parOneAt`), each side is the negation of a bracketing of `¬A ⊗ ¬B ⊗ ¬C`. -/
theorem parOneAt_assoc (h₁₂ : Apart L₁ L₂) (h₂₃ : Apart L₂ L₃)
    (hAn : ∃ a, negOneAt L₁ A a) (hBn : ∃ b, negOneAt L₂ B b) (hCn : ∃ c, negOneAt L₃ C c) :
    parOneAt L₁ (sitesUnion L₂ L₃) A (parOneAt L₂ L₃ B C) =
      parOneAt (sitesUnion L₁ L₂) L₃ (parOneAt L₁ L₂ A B) C := by
  rw [parOneAt_eq L₁ (sitesUnion L₂ L₃), parOneAt_eq (sitesUnion L₁ L₂) L₃, negOneAt_parOneAt,
    negOneAt_parOneAt, tensorOneAt_assoc h₁₂ h₂₃ (fun _ h => h.1) (fun _ h => h.1)
      (fun _ h => h.1) hAn hBn hCn, sitesUnion_assoc]

end Associativity

end TranscendentalSyntax.MLL
