import Calibration.AssembledStablePairExamples
import Calibration.RelocationNaturalityExamples
import TranscendentalSyntax.ContextualFreshening

/-!
# Two copies made fresh by scoped embeddings

A calibration of `ContextualFreshening` (#58, C3), in the stable sites of `StableRelocation`, with
`RelocationNaturalityExamples`' stars `[±ℓ(X)]`, the test `T = [−(0, ε)(X)]` and the member
`M = [+(0, l)(X)]`.

- **Two copies of one local site space** (`ι`, `left_single`, `right_single`). Both copies use the
  sites of the first conclusion, `L`; the scoped embedding keeps the first and fully shifts the
  second past one conclusion, so `[±ℓ(X)]` in the second copy is `[±(shift 1)(ℓ)(X)]`.
- **Shared names made fresh** (`shared_name_fresh`). `[+(0, ε)(X)]` and `T` share the local name
  `(0, ε)` and are linked; the first copy of the one and the second copy of the other have no link
  across.
- **The contextual law** (`copies_orthogonalFinClasses`, `copies_not_orthogonalOneClasses`). The two
  copies of `M` against the two copies of `T` are `⊥^fin` counting classes, as `M ⊥ T` in each
  scope; they are not `⊥^1` counting classes, as each scope has a class of its own.
- **A behaviour in context** (`B₀`, `M_B₀`, `copies_mem_tensor`). `{T}^⊥` at `L`, counting classes,
  holds `M`, so the two copies of `M` lie in the tensor of the two copies of `{T}^⊥` at the common
  sites.
- **MIX** (`local_mix`, `global_mix_fails`), in the linear located universe (#292) at the sites
  `(0, l)` and `(0, ε)`, with `A = {∅}^⊥` at `(0, l)` and `B = {[−(0, ε)(X)]}^⊥` at `(0, ε)`. With the
  orthogonals of `A` and `B` taken at their own sites, `A ⊗ B ⊆ A ⅋ B`. With every orthogonal taken
  at both sites, it fails: `∅ ⊎ [+(0, ε)(X)]` lies in `A ⊗ B`, two copies of `[−(0, ε)(X)]` lie in
  `A^⊥ ⊗ B^⊥`, and `+(0, ε)(X)` then has two partners. The failure is the linear universe's
  condition of at most one partner; finiteness of classes alone is not what fails. The linked pair `[−(0, ε)(X)] ⊎ [+(0, ε)(X)]`
  is shown linear by acyclicity (`P_acyclic`, `P_linear`).
- **#295's two copies of `⊢ X⊥ ⅋ X`** (`twoPars_orthogonalFinClasses`): the assembled pair of
  `⊢ X⊥ ⅋ X, Y⊥ ⅋ Y` is `⊥^fin` counting classes, as both copies' stable pairs are, through
  `ProofStructure.assembled_orthogonalFinClasses_iff`.

Scope: the ray-injective reconstruction of ES2022's execution, which ES2022 Def 2.16 does not ask
for, counting classes. The universes are #290's and #292's located universes, a reading of ES2022
§6's localised formulas, not printed in the sources; the embeddings are a reconstruction (#58's
evidence label 6) of Thm 6.7's conjugations, not Def 6.1's relocation by an added star. No
execution is computed on sets of entries here.
-/

namespace TranscendentalSyntax.MLL.ContextualFresheningExamples

open SourceStellar SiteRelocation RelocationNaturalityExamples

/-! ## Single stars -/

theorem single_index {b : Bool} {ℓ : StableSite} {i : Nat} (r : IndexedRay (single b ℓ) i) :
    i = 0 ∧ r.index.val = 0 := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · have hs : single b ℓ 0 = some (starAt b ℓ) := rfl
    have hc : r.count = 1 := congrArg Sigma.fst (Option.some.inj (r.found.symm.trans hs))
    have := r.index.isLt
    exact ⟨rfl, by omega⟩
  · have hf := r.found
    rw [show single b ℓ i = none from List.getElem?_eq_none (by simp; omega)] at hf
    cases hf

theorem single_none {b : Bool} {ℓ : StableSite} {i : Nat} (hi : 0 < i) : single b ℓ i = none :=
  List.getElem?_eq_none (by simp; omega)

theorem single_support {b : Bool} {ℓ : StableSite} : (single b ℓ).SupportBelow 1 := fun i hi => by
  rcases Nat.eq_zero_or_pos i with rfl | h
  · exact Nat.one_pos
  · rw [single_none h] at hi
    exact absurd hi (by simp)

/-- **A single star has one class**, its own: it has no link. -/
theorem single_finiteClasses {b : Bool} {ℓ : StableSite} :
    (single b ℓ).FiniteClasses selectStable := by
  let c := unlinkedCensus (single_unlinked (b := b) (ℓ := ℓ))
  refine ⟨[c.backward ⟨0, rfl⟩], fun d => ?_⟩
  have e : c.forward d = ⟨0, rfl⟩ := Subtype.ext (by
    have h := (c.forward d).property
    rcases Nat.eq_zero_or_pos (c.forward d).val with h0 | hpos
    · exact h0
    · rw [single_none hpos] at h
      exact absurd h (by simp))
  rw [← c.leftInv d, e]
  exact List.mem_singleton_self _

/-- **A class of a single star.** -/
noncomputable def single_class {b : Bool} {ℓ : StableSite} :
    RayInjectiveCorrectSaturatedDiagram (quotientOfRaw (single b ℓ)) selectStable :=
  (unlinkedCensus (single_unlinked (b := b) (ℓ := ℓ))).backward ⟨0, rfl⟩

theorem single_not_dual {b : Bool} {ℓ ℓ' : StableSite} {i j : Nat} (r : IndexedRay (single b ℓ) i)
    (s : IndexedRay (single b ℓ') j) : ¬ Dual selectStable r.value s.value := fun hd => by
  rw [single_ray r, single_ray s] at hd
  have hb := (dual_stableRay_iff.mp hd).2.2.1
  cases b <;> cases hb

/-- **A single star is linear** (#292): one ray, no partner, one class. -/
theorem single_linear {b : Bool} {ℓ : StableSite} :
    LinearConstellations selectStable (single b ℓ) :=
  ⟨⟨1, single_support⟩, fun r s _ hd _ => (single_not_dual r s hd).elim, single_finiteClasses⟩

/-- **Two stars of one polarity have no link across.** -/
theorem same_noLinkAcross {b : Bool} {ℓ ℓ' : StableSite} :
    (single b ℓ).NoLinkAcross (single b ℓ') selectStable := fun r s =>
  ⟨single_not_dual r s, single_not_dual s r⟩

/-! ## Two copies, one local site space -/

/-- **The scoped embedding of two copies of the sites of the first conclusion**: the first copy
kept, the second fully shifted past one conclusion. Both copies use the same local names. -/
noncomputable abbrev ι : ScopedEmbedding L L :=
  ScopedEmbedding.shiftPast 1 fun _ (h : _ = 0) => h ▸ Nat.one_pos

/-- **A single star, in the second copy**: its site shifted. -/
theorem right_single (b : Bool) (ℓ : StableSite) :
    (single b ℓ).mapRays ι.right.term = single b ((shift 1).map ℓ) := by
  show (RawConstellation.ofList [starAt b ℓ]).mapRays (fullHeads 1).term = _
  rw [← fullShift_eq]
  show (RawConstellation.ofList [starAt b ℓ]).mapRays (fullRay 1) = _
  rw [RawConstellation.mapRays_ofList]
  show RawConstellation.ofList [⟨1, fun _ => fullRay 1 (stableRay b ℓ)⟩] = _
  rw [fullRay_stableRay]
  rfl

/-- **And in the first copy, kept.** -/
theorem left_single (b : Bool) (ℓ : StableSite) : (single b ℓ).mapRays ι.left.term = single b ℓ :=
  ScopedEmbedding.shiftPast_left _

/-- **Sharing the local name `(0, ε)`, `[+(0, ε)(X)]` and the test `[−(0, ε)(X)]` are linked**; made
fresh, the first copy of the one and the second copy of the other have no link across. -/
theorem shared_name_fresh :
    Dual selectStable (stableRay true a) (stableRay false a) ∧
      ((single true a).mapRays ι.left.term).NoLinkAcross (T.mapRays ι.right.term) selectStable :=
  ⟨dual_stableRay_iff.mpr ⟨⟨_, rfl⟩, ⟨_, rfl⟩, rfl, rfl⟩,
    ι.noLinkAcross (single_locatedAt (rfl : a.index = 0)) T_atL⟩

theorem M_T_noLinkAcross : M.NoLinkAcross T selectStable := fun r s =>
  ⟨(T_M_noLinkAcross s r).2, (T_M_noLinkAcross s r).1⟩

theorem M_T_atL : stableLocations.LocatedAt L selectStable (M.disjointUnion T) :=
  Locations.LocatedAt.disjointUnion M_atL T_atL

/-- **`M ⊥ T` counting classes**: two stars with no link, two classes. -/
theorem M_T_orthogonal : OrthogonalFinClasses selectStable M T :=
  (finiteClasses_disjointUnion_iff M_T_noLinkAcross).mpr ⟨single_finiteClasses, single_finiteClasses⟩

/-- **The two copies against the two copies of the test, `⊥^fin` counting classes**: the scopes
split, and each is `M ⊥ T`. -/
theorem copies_orthogonalFinClasses :
    OrthogonalFinClasses selectStable
      ((M.mapRays ι.left.term).disjointUnion (M.mapRays ι.right.term))
      ((T.mapRays ι.left.term).disjointUnion (T.mapRays ι.right.term)) :=
  (ι.orthogonalFinClasses_iff M_T_atL M_T_atL).mpr ⟨M_T_orthogonal, M_T_orthogonal⟩

/-- **Not `⊥^1` counting classes**: each scope has a class, so the pair has at least two. The
entries of a union are alternatives, not one star. -/
theorem copies_not_orthogonalOneClasses :
    ¬ OrthogonalOneClasses selectStable
      ((M.mapRays ι.left.term).disjointUnion (M.mapRays ι.right.term))
      ((T.mapRays ι.left.term).disjointUnion (T.mapRays ι.right.term)) :=
  ι.not_orthogonalOneClasses M_T_atL M_T_atL
    (RayInjectiveCorrectSaturatedDiagram.inl T M_T_noLinkAcross single_class)
    (RayInjectiveCorrectSaturatedDiagram.inl T M_T_noLinkAcross single_class)

/-! ## A behaviour in context, counting classes -/

/-- **The behaviour `{T}^⊥`** at the first conclusion's sites, counting classes. -/
def B₀ : PreBehaviour signature :=
  PreBehaviour.orthogonalIn (stableLocations.NormalisingClassesAt selectStable L)
    (stableLocations.OrthogonalFinClassesAt selectStable L) fun Ψ => Ψ = T

theorem B₀_isBehaviourIn :
    PreBehaviour.IsBehaviourIn (stableLocations.NormalisingClassesAt selectStable L)
      (stableLocations.OrthogonalFinClassesAt selectStable L) B₀ :=
  ⟨_, fun Ψ (e : Ψ = T) => e ▸ ⟨single_finiteClasses, T_atL⟩, rfl⟩

theorem M_mem : stableLocations.NormalisingClassesAt selectStable L M :=
  ⟨single_finiteClasses, M_atL⟩

theorem M_B₀ : B₀ M :=
  ⟨M_mem, fun Ψ (e : Ψ = T) => e ▸
    ⟨(finiteClasses_disjointUnion_iff T_M_noLinkAcross).mpr
      ⟨single_finiteClasses, single_finiteClasses⟩, T_atL.disjointUnion M_atL⟩⟩

/-- **The two copies of `M` lie in the tensor of the two copies of `{T}^⊥`**, computed at the
common sites, as `M` lies in `{T}^⊥` (`ScopedEmbedding.mem_tensorIn_normalisingClassesAt_iff`). -/
theorem copies_mem_tensor :
    PreBehaviour.tensorIn (stableLocations.NormalisingClassesAt selectStable ι.sites)
      (stableLocations.OrthogonalFinClassesAt selectStable ι.sites)
      (PreBehaviour.image (·.mapRays ι.left.term) B₀)
      (PreBehaviour.image (·.mapRays ι.right.term) B₀)
      ((M.mapRays ι.left.term).disjointUnion (M.mapRays ι.right.term)) :=
  (ι.mem_tensorIn_normalisingClassesAt_iff B₀_isBehaviourIn B₀_isBehaviourIn M_mem M_mem).mpr
    ⟨M_B₀, M_B₀⟩

/-! ## MIX: local orthogonals hold, orthogonals in `𝒰_L` fail -/

/-- The site `(0, l)`. -/
abbrev Lg : StableSite → Prop := fun ℓ => ℓ = g

/-- The site `(0, ε)`. -/
abbrev La : StableSite → Prop := fun ℓ => ℓ = a

/-- Both. -/
abbrev Lga : StableSite → Prop := fun ℓ => ℓ = g ∨ ℓ = a

theorem g_a_apart : ∀ ℓ, Lg ℓ → ¬ La ℓ := fun _ h₁ h₂ => absurd (h₁.symm.trans h₂) (by decide)

/-- **The linked pair** `[−(0, ε)(X)] ⊎ [+(0, ε)(X)]`. -/
abbrev P : RawConstellation signature := (single false a).disjointUnion (single true a)

theorem P_ray {k : Nat} (r : IndexedRay P k) :
    ((k = 0 ∧ r.value = stableRay false a) ∨ (k = 1 ∧ r.value = stableRay true a)) ∧
      r.index.val = 0 := by
  rcases Nat.mod_two_eq_zero_or_one k with hk | hk
  · let r' := r.relabel (RawConstellation.disjointUnion_of_even (single false a) (single true a) hk).symm
    obtain ⟨h0, hi⟩ := single_index r'
    exact ⟨.inl ⟨by omega, single_ray r'⟩, hi⟩
  · let r' := r.relabel (RawConstellation.disjointUnion_of_odd (single false a) (single true a) hk).symm
    obtain ⟨h0, hi⟩ := single_index r'
    exact ⟨.inr ⟨by omega, single_ray r'⟩, hi⟩

theorem P_atMostOnePartner : P.AtMostOnePartner selectStable := by
  intro i j j' r s s' hs hs'
  obtain ⟨hr, -⟩ := P_ray r
  obtain ⟨hsv, hsi⟩ := P_ray s
  obtain ⟨hs'v, hs'i⟩ := P_ray s'
  refine ⟨?_, by rw [hsi, hs'i]⟩
  rcases hr with ⟨-, er⟩ | ⟨-, er⟩ <;> rcases hsv with ⟨rfl, es⟩ | ⟨rfl, es⟩ <;>
    rcases hs'v with ⟨rfl, es'⟩ | ⟨rfl, es'⟩ <;>
    first
    | rfl
    | (rw [er, es] at hs
       rw [er, es'] at hs'
       have h₁ := (dual_stableRay_iff.mp hs).2.2.1
       have h₂ := (dual_stableRay_iff.mp hs').2.2.1
       exact absurd (h₁.symm.trans h₂) (by decide))

theorem P_edge (d : DependencyEdge P selectStable) :
    ((d.source = 0 ∧ d.target = 1) ∨ (d.source = 1 ∧ d.target = 0)) ∧
      d.left.index.val = 0 ∧ d.right.index.val = 0 := by
  obtain ⟨hl, hli⟩ := P_ray d.left
  obtain ⟨hr, hri⟩ := P_ray d.right
  refine ⟨?_, hli, hri⟩
  have hd := d.dual
  rcases hl with ⟨h1, e1⟩ | ⟨h1, e1⟩ <;> rcases hr with ⟨h2, e2⟩ | ⟨h2, e2⟩ <;>
    · rw [e1, e2] at hd
      have hb := (dual_stableRay_iff.mp hd).2.2.1
      first
      | omega
      | exact absurd hb (by decide)

theorem P_dart (t : DependencyDart P selectStable) :
    ((t.tail = 0 ∧ t.head = 1) ∨ (t.tail = 1 ∧ t.head = 0)) ∧ t.tailPosition = 0 ∧
      t.headPosition = 0 := by
  obtain ⟨link, rev⟩ := t
  obtain ⟨h, hl, hr⟩ := P_edge link
  cases rev <;>
    simp only [DependencyDart.tail, DependencyDart.head, DependencyDart.tailPosition,
      DependencyDart.headPosition, Bool.false_eq_true, ↓reduceIte] <;> omega

/-- **The linked pair is acyclic**: a walk that does not go back stops after one traversal, as each
star has one ray. -/
theorem P_acyclic : DependencyAcyclic P selectStable := by
  intro t l hw hcyc
  cases hw with
  | single =>
      obtain ⟨h, -⟩ := P_dart t
      omega
  | @cons _ u _ chain forward rest =>
      apply forward
      obtain ⟨ht, htp, hth⟩ := P_dart t
      obtain ⟨hu, hup, huh⟩ := P_dart u
      exact ⟨chain, by rw [hup, hth], by omega, by rw [huh, htp]⟩

theorem single_atLa {b : Bool} : stableLocations.LocatedAt La selectStable (single b a) :=
  single_locatedAt (L' := La) rfl

theorem single_memLa {b : Bool} : stableLocations.LinearAt selectStable La (single b a) :=
  ⟨single_linear, single_atLa⟩

theorem P_located : stableLocations.LocatedAt La selectStable P :=
  Locations.LocatedAt.disjointUnion single_atLa single_atLa

/-- **The linked pair is linear** (#292): one link, at most one partner, finitely many classes. -/
theorem P_linear : LinearConstellations selectStable P :=
  ⟨⟨_, ProofStructure.supportBelow_disjointUnion single_support single_support⟩,
    P_atMostOnePartner,
    (RawConstellation.AtMostOnePartner.finiteClasses_iff_dependencyAcyclic
      (ProofStructure.supportBelow_disjointUnion single_support single_support) P_atMostOnePartner
      P_located.renamingLinked).mpr P_acyclic⟩

/-- **`A`**: `{∅}^⊥` at `(0, l)`, in the linear located universe; it holds `∅`. -/
def A : PreBehaviour signature :=
  PreBehaviour.orthogonalIn (stableLocations.LinearAt selectStable Lg)
    (stableLocations.OrthogonalLinearAt selectStable Lg)
    fun Ψ => Ψ = emptyConstellation signature

/-- **`B`**: `{[−(0, ε)(X)]}^⊥` at `(0, ε)`; it holds `[+(0, ε)(X)]`. -/
def B : PreBehaviour signature :=
  PreBehaviour.orthogonalIn (stableLocations.LinearAt selectStable La)
    (stableLocations.OrthogonalLinearAt selectStable La) fun Ψ => Ψ = single false a

theorem A_isBehaviourIn :
    PreBehaviour.IsBehaviourIn (stableLocations.LinearAt selectStable Lg)
      (stableLocations.OrthogonalLinearAt selectStable Lg) A :=
  ⟨_, fun Ψ (e : Ψ = emptyConstellation signature) =>
    e ▸ (Locations.isPole_linearAt stableLocations selectStable Lg).hasEmptyTest.1, rfl⟩

theorem B_isBehaviourIn :
    PreBehaviour.IsBehaviourIn (stableLocations.LinearAt selectStable La)
      (stableLocations.OrthogonalLinearAt selectStable La) B :=
  ⟨_, fun Ψ (e : Ψ = single false a) => e ▸ single_memLa, rfl⟩

theorem A_empty : A (emptyConstellation signature) :=
  have hP := Locations.isPole_linearAt stableLocations selectStable Lg
  ⟨hP.hasEmptyTest.1, fun Ψ (e : Ψ = emptyConstellation signature) =>
    e ▸ hP.hasEmptyTest.2 _ hP.hasEmptyTest.1⟩

theorem B_plus : B (single true a) :=
  ⟨single_memLa, fun Ψ (e : Ψ = single false a) => e ▸ ⟨P_linear, P_located⟩⟩

/-- **The test `[−(0, ε)(X)]` is a test of `B` in `𝒰` at both sites.** -/
theorem minus_test :
    PreBehaviour.orthogonalIn (stableLocations.LinearAt selectStable Lga)
      (stableLocations.OrthogonalLinearAt selectStable Lga) B (single false a) :=
  ⟨Locations.UniverseAt.mono (fun _ h => .inr h) single_memLa,
    fun _ hx => Locations.UniverseAt.mono (fun _ h => .inr h)
      (((Locations.isPole_linearAt stableLocations selectStable La).congr
        (RawConstellation.disjointUnion_comm _ _)).mp (hx.2 _ rfl))⟩

/-- **Two copies of the test are linear**: they have no link. -/
theorem minus_twice :
    stableLocations.LinearAt selectStable Lga ((single false a).disjointUnion (single false a)) :=
  Locations.UniverseAt.mono (fun _ h => .inr h)
    ⟨(baseUniverse_linearConstellations selectStable).disjointUnion same_noLinkAcross single_linear
      single_linear,
      Locations.LocatedAt.disjointUnion single_atLa single_atLa⟩

/-- **MIX with local orthogonals holds** (`tensorIn_subset_localParAt`): `A ⊗ B ⊆ A ⅋ B` in `𝒰` at
both sites, `A^⊥` taken at `(0, l)` and `B^⊥` at `(0, ε)`. -/
theorem local_mix :
    ∀ Θ, PreBehaviour.tensorIn (stableLocations.LinearAt selectStable Lga)
        (stableLocations.OrthogonalLinearAt selectStable Lga) A B Θ →
      localParAt (LinearConstellations selectStable) Lg La Lga A B Θ :=
  tensorIn_subset_localParAt (baseUniverse_linearConstellations selectStable) g_a_apart
    (fun _ => Or.inl) (fun _ => Or.inr)

/-- **MIX with the orthogonals in `𝒰` at both sites fails** (`PreBehaviour.parIn`). `∅ ⊎ [+(0, ε)(X)]`
lies in `A ⊗ B`; `[−(0, ε)(X)]` is a test of `B`, and of `A` too, its site not being `A`'s; so
two copies of it lie in `A^⊥ ⊗ B^⊥`, and against them `+(0, ε)(X)` has two partners, which the
linear universe excludes (`mix_parIn_tests_twice`, `not_atMostOnePartner_twice`). -/
theorem global_mix_fails :
    ¬ ∀ Θ, PreBehaviour.tensorIn (stableLocations.LinearAt selectStable Lga)
        (stableLocations.OrthogonalLinearAt selectStable Lga) A B Θ →
      PreBehaviour.parIn (stableLocations.LinearAt selectStable Lga)
        (stableLocations.OrthogonalLinearAt selectStable Lga) A B Θ := fun hmix => by
  have h := mix_parIn_tests_twice (baseUniverse_linearConstellations selectStable) g_a_apart
    (fun _ => Or.inl) (fun _ => Or.inr) (fun _ h => PreBehaviour.lemma6_6_in A_isBehaviourIn h)
    (fun _ h => PreBehaviour.lemma6_6_in B_isBehaviourIn h) A_empty hmix B_plus minus_test
    single_atLa minus_twice
  exact not_atMostOnePartner_twice (i := 0) (j := 0) ⟨1, (starAt true a).2, rfl, 0⟩
    ⟨1, (starAt false a).2, rfl, 0⟩ (dual_stableRay_iff.mpr ⟨⟨_, rfl⟩, ⟨_, rfl⟩, rfl, rfl⟩) h.1.2.1

/-! ## #295's two copies of `⊢ X⊥ ⅋ X`, observed -/

open ProofStructure ProofStructureTestExecutionExamples TestMembershipExamples
  ProofStructureTestUnionExamples StableLocationsExamples AssembledStablePairExamples in
/-- **The assembled pair of `⊢ X⊥ ⅋ X, Y⊥ ⅋ Y` is `⊥^fin` counting classes**, as both copies' stable
pairs are (`ProofStructure.assembled_orthogonalFinClasses_iff`), for either switching of each
copy. -/
theorem twoPars_orthogonalFinClasses {b b' : Bool} {Θ Θ' : RawConstellation signature}
    (hΘ : twoPars.stableTest? [b, b'] = some Θ) (hΘ' : twoPars.stableVehicle? = some Θ') :
    OrthogonalFinClasses selectStable Θ Θ' := by
  obtain ⟨Φ', hΦ'⟩ := exists_stableTest b
  obtain ⟨Χ', hΧ'⟩ := exists_stableTest b'
  obtain ⟨Ψ', hΨ'⟩ := exists_stableVehicle
  exact (assembled_orthogonalFinClasses_iff wellFormed parAxiom_cutFree named wellFormed
    parAxiom_cutFree named (parAxiom_test b) parAxiom_vehicle hΦ' hΨ' (parAxiom_test b')
    parAxiom_vehicle hΧ' hΨ' hΘ hΘ').mpr
    ⟨(linearAt hΦ' hΨ').1.2.2, (linearAt hΧ' hΨ').1.2.2⟩

end TranscendentalSyntax.MLL.ContextualFresheningExamples
