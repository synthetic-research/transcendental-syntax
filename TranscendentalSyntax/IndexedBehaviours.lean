import TranscendentalSyntax.ContextualFreshening

/-!
# Location-indexed behaviours and the laws of the local par

The next step of #58's C3 programme, set by #298's review (section 3: "identify the indexed type
of behaviours and admissible embeddings, then show the negation and duality laws and source
correspondence on a stated domain") and #297's (section 1: involution, De Morgan, duality,
associativity, invariance under the choice of embeddings). This module is a reconstruction (#58's
evidence label 6) under a stated base, not the sources' semantics. It reads ES2022 §6's localised
formulas (after Seiller [98, Def 46]: "two behaviours `Xᵢ(t)` and `Xᵢ(u)` with `t ≠ u` represent
the same atom at different locations") as behaviours indexed by sets of stable sites, and the
"disjoint behaviours" of ES2022 Defs 5.14–5.18 as operands at apart sets of sites. Thesis
§§33.22–33.26 define the tensor and par of the permutation model for behaviours "with disjoint
support", `dom(A) ∩ dom(B) = ∅`; that is the closest printed analogue, for another model, not a
source for these definitions.

**The base.** A base `U` (#290's `PreBehaviour.BaseUniverse`): it does not see presentations, holds
`∅`, and holds the union of two members with no link across. The normalising constellations are
one, counting classes and on sets of entries under `hMGU`. `𝒰_L` is the members of `U` located at
`L`, with `O_L X Y` saying that `X ⊎ Y` lies in `𝒰_L`; it is the pole of `O_L`.

**The indexed type** (`IsBehaviourAt`, `IndexedBehaviour`). A behaviour at `L` is a behaviour
relative to `𝒰_L` (ES2022 Def 5.11, with its pre-behaviours read as sets of constellations of
`𝒰_L`). The connectives take each orthogonal at its operand's own sites:
- **negation** (`negAt`, `IndexedBehaviour.neg`): `A^⊥` in `𝒰_L`, at the same `L`;
- **tensor** (`tensorAt`, `IndexedBehaviour.tensor`): for operands at `L₁` and `L₂`, the
  bi-orthogonal of their pre-tensor in `𝒰_{L₁ ∪ L₂}` (Defs 5.15–5.16);
- **par** (`parAt`, `IndexedBehaviour.par`): #297's `localParAt` at `L₁ ∪ L₂`, which is
  `¬(¬A ⊗ ¬B)` with `¬A` at `L₁` and `¬B` at `L₂` (`parAt_eq`; Def 5.18's formula with the
  orthogonals placed so);
- **a self-dual neutral object at no site** (`unitAt`, `IndexedBehaviour.one`): `𝒰_∅`, the
  members of `U` with no ray of a site colour. At no site every orthogonal is `𝒰_∅`
  (`negAt_none`), so this reconstruction has one self-dual empty-site neutral object for both
  connectives. It is not ES2022's `1 = {∅}` (Def 5.25) nor its `⊥ = 1^⊥` (Def 5.28): `𝒰_∅` can hold
  nonempty constellations with uncoloured rays, and the source does not define its two units
  equal, nor does MIX ask it. So the unit laws below are not Props 5.26 or 5.29.
The bundled tensor and par take a proof that the sites are apart, the partial-tensor reading of
Def 5.16; the unbundled operations are total, and each law below says which hypotheses it uses.
Equalities are of sets of constellations.

**The admissible embeddings** are #297's scoped embeddings by two relocations
(`ScopedEmbedding.ofRelocations`): #297's tensor in context is then the indexed tensor of the
relocated operands at their image sites (`ScopedEmbedding.tensorIn_ofRelocations`). Inclusions
`L ⊆ L′` are not taken as embeddings: whether a behaviour at `L` is one at `L′` is not settled
(`LocatedBehaviours`), and whether the closure at `L` is the part at `L` of the closure at `L′` is
the hypothesis of associativity below.

**The laws**, for a base `U`:
- **Involution** (`negAt_negAt`): `¬¬A = A` for a behaviour at `L`, from the tri-orthogonal law
  (`PreBehaviour.isBehaviourIn_iff`).
- **De Morgan** (`negAt_tensorAt`): `¬(A ⊗ B) = ¬A ⅋ ¬B` at `L₁ ∪ L₂`, for behaviours at `L₁` and
  `L₂`. **Duality** (`negAt_parAt`): `¬(A ⅋ B) = ¬A ⊗ ¬B`, for any pre-behaviours. Neither asks
  that the sites be apart.
- **Commutativity** (`tensorAt_comm`, `parAt_comm`; ES2022 Prop 5.17(1) and Remark 5.19): `O_L`
  does not see presentations.
- **MIX** (`tensorAt_subset_parAt`): `A ⊗ B ⊆ A ⅋ B` for apart `L₁` and `L₂`, any pre-behaviours:
  #297's `tensorIn_subset_localParAt`, restated.
- **The empty-site neutral object** (`tensorAt_unitAt`, `parAt_unitAt`): `A ⊗ 𝒰_∅ = A` and
  `A ⅋ 𝒰_∅ = A` for a behaviour at `L`. Adding a member of `𝒰_∅` adds no link. Not the source's
  units (above).
- **Associativity** (ES2022 Prop 5.17(2)) is **proved under a hypothesis and otherwise open**
  (`tensorAt_assoc`, `parAt_assoc`). The theorems assume `L₁, L₂` and `L₂, L₃` apart only; that
  suffices for the unbundled, total expressions, but forming both outer bundled tensors also needs
  `L₁, L₃` apart, which is not assumed. So this is not a theorem about all admissible triple
  compositions, and the indexed connectives are not yet unconditionally associative: a monoidal
  semantics needs `hAB`, `hBC` derived from an admissibility condition, or a counterexample, not
  postulated. The inner
  tensor `B ⊗ C` is closed in `𝒰_{L₂ ∪ L₃}`, but the outer one is closed in `𝒰_{L₁ ∪ L₂ ∪ L₃}`,
  whose tests may have rays at `L₁` and so see `B ⊗ C` otherwise. Without hypotheses, both
  bracketings contain the closure of `A ⊙ B ⊙ C` taken at all three (`closure_subset_tensorAt_left`,
  `closure_subset_tensorAt_right`), and a member of `𝒰_{L₂ ∪ L₃}` in the closure at all three lies
  in the closure at `L₂ ∪ L₃` (`biorthogonalIn_restrict`). When conversely each inner tensor lies in
  the closure at all three (`hAB`, `hBC`), both bracketings are that closure, by #288's steps
  (`PreBehaviour.IsPole.orthogonalIn_pretensor_between`, its mirror, and
  `PreBehaviour.orthogonalIn_pretensor_assoc`). Whether the hypothesis holds for every behaviour
  over the normalising base is not decided: it asks that every test at the larger sites of
  `B ⊙ C` be met by the members of `B ⊗ C`, though only tests at `L₂ ∪ L₃` close it. No
  counterexample is known. ES2022's proof of Prop 5.17(2), "in the same fashion", uses the
  associativity of `⊎` and does not consider where the inner closure is taken.
- **Invariance under the choice of embeddings** (`SiteRelocation.image_negAt`,
  `SiteRelocation.image_tensorAt`, `SiteRelocation.image_parAt`,
  `SiteRelocation.tensorAt_relocate_invariant`, `SiteRelocation.parAt_relocate_invariant`,
  `SiteRelocation.exists_comp_of_images`, `SiteRelocation.tensorAt_invariant_of_images`). For a
  base that does not see relocations of site-prefixed constellations (counting classes:
  `SiteRelocation.normalisingClasses_relocate_iff`), relocation commutes with the three
  connectives, by #296's `SiteRelocation.transport`. Two pairs of relocations with the same apart
  images of `L₁` and `L₂` differ by one relocation `σ` on those sites, so the tensors and pars of
  the two embeddings are related by #296's transport along `σ`, which keeps the common target
  sites; when the relocations agree on `L₁` and `L₂`, the relocated operands are equal
(`SiteRelocation.relocate_congr`), and so are the results. This is relocation-qualified: the
comparison is up to a relocation of the common target, for the same image sets only. It is not a
general coherence theorem: different choices of target sites, rebracketing three or more scopes,
and #295's full shift (which renames plain roots as well as sites) are open.

**Source correspondence** (`parIn_subset_parAt`, `NegConfined`, `negAt_eq_of_confined`,
`parIn_eq_localParAt_of_confined`, `confined_degenerate`). Read in one universe `𝒰_L`, ES2022
Def 5.18's printed `(A^⊥ ⊗ B^⊥)^⊥` is the library's `PreBehaviour.parIn`. It lies in the indexed
par for any base and any pre-behaviours (#298's `parIn_subset_localParAt`). The two are equal when
the global orthogonals of `A` and `B` are confined to their own sites, since on constellations at
`L₁` the global orthogonal is the local one (`negAt_restrict_iff`). **That domain is degenerate**:
every member of `𝒰_{L₂}` is a crossed test of `A`, so confinement of `A`'s orthogonal forces every
member of `𝒰_{L₂}` to have no ray of a site colour; over the normalising base it fails whenever
`𝒰_{L₂}` has such a member, as #298's `a′` is (`IndexedBehavioursExamples.not_confined`), and by
hand, as `[+ℓ(X)]` normalises, as soon as `L₂` has a site. Outside it they can differ: #298's
`localParAt_not_parIn`, on behaviours at disjoint sites over a normalising base. So the indexed
par agrees with the printed formula read in one universe only where one side's universe has no ray
of a site colour, and the precise boundary there is crossed tests (#298's `crossed_test`). Whether
a non-degenerate domain of agreement exists through another condition than confinement is not
decided here.

**What is not claimed.** The indexed connectives are a reconstruction under the partial-tensor
reading of Def 5.16 and the located reading of §6, not ES2022's definitions; ES2022 Def 5.14's
disjointness (Def 3.15's shared variables) is not formalised, and apart sites are #285's no link
across, a sufficient separation. None of this is an instance of a printed result. Not treated: Def
6.1's basis and Def 5.6's adapters, typed sequents, Thm 6.7, the ⊗ rule's prefix relocation, scoped
embeddings by renamings of heads that are not relocations (such as #295's full shift, which also
renames roots), and coherence for more than two scopes.

Readings: the generic results hold for any base; its instances are counting classes, and on sets of
entries under `hMGU` (for the relocation results, #296's restriction to constellations with no
variable ray). Scope: the library's ray-injective execution, which ES2022 Def 2.16 does not ask
for. `IndexedBehavioursExamples` (`Calibration`) exercises the laws on #298's behaviours.
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature} {U : PreBehaviour σ} {O : RawConstellation σ → RawConstellation σ → Prop}

/-- **Mapping rays by two maps that agree on the rays of `Φ`** gives one constellation. -/
theorem RawConstellation.mapRays_congr {f g : Term σ → Term σ} {Φ : RawConstellation σ}
    (h : ∀ {i : Nat} (r : IndexedRay Φ i), f r.value = g r.value) : Φ.mapRays f = Φ.mapRays g :=
  funext fun i => by
    unfold RawConstellation.mapRays
    cases hi : Φ i with
    | none => rfl
    | some s =>
        obtain ⟨m, star⟩ := s
        exact congrArg some (congrArg (Sigma.mk m) (funext fun k => h ⟨m, star, hi, k⟩))

/-- **An inner pre-behaviour between `Y` and its closure can be replaced by `Y`**, in a pole:
`(X ⊙ W)^⊥ = (X ⊙ Y)^⊥` when `Y ⊆ W ⊆ Y^⊥⊥`, `Y` lies in `U` and has a member presenting `∅`. -/
theorem PreBehaviour.IsPole.orthogonalIn_pretensor_between (hP : PreBehaviour.IsPole U O)
    {X Y W : PreBehaviour σ} (hYU : ∀ Φ, Y Φ → U Φ)
    (hY : ∃ y₀, Y y₀ ∧ y₀.PresentationEquivalent (emptyConstellation σ))
    (h₁ : ∀ Φ, Y Φ → W Φ)
    (h₂ : ∀ Φ, W Φ → PreBehaviour.orthogonalIn U O (PreBehaviour.orthogonalIn U O Y) Φ) :
    PreBehaviour.orthogonalIn U O (X.pretensor W) =
      PreBehaviour.orthogonalIn U O (X.pretensor Y) := by
  funext Φ
  refine propext ⟨PreBehaviour.orthogonalIn_antitone ?_ Φ, fun hΦ => ?_⟩
  · rintro _ ⟨x, y, hx, hy, rfl⟩
    exact ⟨x, y, hx, h₁ y hy, rfl⟩
  · rw [← hP.orthogonalIn_pretensor_biorthogonalIn hYU hY] at hΦ
    refine PreBehaviour.orthogonalIn_antitone ?_ Φ hΦ
    rintro _ ⟨x, w, hx, hw, rfl⟩
    exact ⟨x, w, hx, h₂ w hw, rfl⟩

/-- **The mirrored form.** -/
theorem PreBehaviour.IsPole.orthogonalIn_between_pretensor (hP : PreBehaviour.IsPole U O)
    {X Y W : PreBehaviour σ} (hYU : ∀ Φ, Y Φ → U Φ)
    (hY : ∃ y₀, Y y₀ ∧ y₀.PresentationEquivalent (emptyConstellation σ))
    (h₁ : ∀ Φ, Y Φ → W Φ)
    (h₂ : ∀ Φ, W Φ → PreBehaviour.orthogonalIn U O (PreBehaviour.orthogonalIn U O Y) Φ) :
    PreBehaviour.orthogonalIn U O (W.pretensor X) =
      PreBehaviour.orthogonalIn U O (Y.pretensor X) := by
  rw [PreBehaviour.orthogonalIn_pretensor_comm hP.presentationInvariant,
    hP.orthogonalIn_pretensor_between hYU hY h₁ h₂,
    PreBehaviour.orthogonalIn_pretensor_comm hP.presentationInvariant]

end TranscendentalSyntax.SourceStellar

namespace TranscendentalSyntax.MLL

open SourceStellar

/-! ## Behaviours indexed by sets of sites -/

section Indexed

/-- **The union of two sets of sites.** -/
abbrev sitesUnion (L₁ L₂ : StableSite → Prop) : StableSite → Prop := fun ℓ => L₁ ℓ ∨ L₂ ℓ

/-- **No site in common.** -/
abbrev Apart (L₁ L₂ : StableSite → Prop) : Prop := ∀ ℓ, L₁ ℓ → ¬ L₂ ℓ

/-- The union of sites is commutative. -/
theorem sitesUnion_comm (L₁ L₂ : StableSite → Prop) : sitesUnion L₁ L₂ = sitesUnion L₂ L₁ :=
  funext fun _ => propext or_comm

/-- And associative. -/
theorem sitesUnion_assoc (L₁ L₂ L₃ : StableSite → Prop) :
    sitesUnion L₁ (sitesUnion L₂ L₃) = sitesUnion (sitesUnion L₁ L₂) L₃ :=
  funext fun _ => propext or_assoc.symm

/-- And has no site as its unit. -/
theorem sitesUnion_none (L : StableSite → Prop) : sitesUnion L (fun _ => False) = L :=
  funext fun ℓ => or_false (L ℓ)

variable (U : PreBehaviour signature)

/-- **A behaviour at `L`**: a behaviour relative to `𝒰_L` (#290), the members of the base `U`
located at `L`, with `O_L`. -/
def IsBehaviourAt (L : StableSite → Prop) (A : PreBehaviour signature) : Prop :=
  PreBehaviour.IsBehaviourIn (stableLocations.UniverseAt selectStable U L)
    (stableLocations.OrthogonalAt selectStable U L) A

/-- **The negation at `L`**: the orthogonal taken in `𝒰_L`. -/
def negAt (L : StableSite → Prop) (A : PreBehaviour signature) : PreBehaviour signature :=
  PreBehaviour.orthogonalIn (stableLocations.UniverseAt selectStable U L)
    (stableLocations.OrthogonalAt selectStable U L) A

/-- **The tensor of an operand at `L₁` and one at `L₂`**: the bi-orthogonal of the pre-tensor,
taken in `𝒰_{L₁ ∪ L₂}`. -/
def tensorAt (L₁ L₂ : StableSite → Prop) (A B : PreBehaviour signature) : PreBehaviour signature :=
  PreBehaviour.tensorIn (stableLocations.UniverseAt selectStable U (sitesUnion L₁ L₂))
    (stableLocations.OrthogonalAt selectStable U (sitesUnion L₁ L₂)) A B

/-- **The par of an operand at `L₁` and one at `L₂`**: #297's `localParAt` at `L₁ ∪ L₂`, each
negation taken at its operand's own sites. -/
def parAt (L₁ L₂ : StableSite → Prop) (A B : PreBehaviour signature) : PreBehaviour signature :=
  localParAt U L₁ L₂ (sitesUnion L₁ L₂) A B

/-- **The par is `¬(¬A ⊗ ¬B)`**, each negation at its own sites. -/
theorem parAt_eq (L₁ L₂ : StableSite → Prop) (A B : PreBehaviour signature) :
    parAt U L₁ L₂ A B =
      negAt U (sitesUnion L₁ L₂) (tensorAt U L₁ L₂ (negAt U L₁ A) (negAt U L₂ B)) :=
  rfl

/-- **The unit at no site**: `𝒰_∅`, the members of `U` with no ray of a site colour. -/
def unitAt : PreBehaviour signature :=
  stableLocations.UniverseAt selectStable U fun _ => False

variable {U} {L L₁ L₂ L₃ : StableSite → Prop} {A B C : PreBehaviour signature}

/-- **A behaviour at `L` lies in `𝒰_L`.** -/
theorem IsBehaviourAt.subset (hA : IsBehaviourAt U L A) :
    ∀ Φ, A Φ → stableLocations.UniverseAt selectStable U L Φ :=
  fun _ h => PreBehaviour.lemma6_6_in hA h

/-- **The negation of a pre-behaviour of `𝒰_L` is a behaviour at `L`.** -/
theorem isBehaviourAt_negAt (hA : ∀ Φ, A Φ → stableLocations.UniverseAt selectStable U L Φ) :
    IsBehaviourAt U L (negAt U L A) :=
  ⟨A, hA, rfl⟩

/-- **The tensor is a behaviour at `L₁ ∪ L₂`.** -/
theorem isBehaviourAt_tensorAt : IsBehaviourAt U (sitesUnion L₁ L₂) (tensorAt U L₁ L₂ A B) :=
  PreBehaviour.tensorIn_isBehaviourIn _ _

/-- **So is the par.** -/
theorem isBehaviourAt_parAt : IsBehaviourAt U (sitesUnion L₁ L₂) (parAt U L₁ L₂ A B) :=
  ⟨_, PreBehaviour.orthogonalIn_subset_universe, rfl⟩

variable (hU : PreBehaviour.BaseUniverse selectStable U)
include hU

/-- **Involution: `¬¬A = A`** for a behaviour at `L`, the negations taken in `𝒰_L`
(`PreBehaviour.isBehaviourIn_iff`, from the tri-orthogonal law). -/
theorem negAt_negAt (hA : IsBehaviourAt U L A) : negAt U L (negAt U L A) = A :=
  ((PreBehaviour.isBehaviourIn_iff (Locations.isPole_universeAt hU L).symm A).mp hA).symm

/-- **De Morgan: `¬(A ⊗ B) = ¬A ⅋ ¬B`**, at `L₁ ∪ L₂`, for behaviours at `L₁` and `L₂`. -/
theorem negAt_tensorAt (hA : IsBehaviourAt U L₁ A) (hB : IsBehaviourAt U L₂ B) :
    negAt U (sitesUnion L₁ L₂) (tensorAt U L₁ L₂ A B) =
      parAt U L₁ L₂ (negAt U L₁ A) (negAt U L₂ B) := by
  rw [parAt_eq, negAt_negAt hU hA, negAt_negAt hU hB]

/-- **Duality: `¬(A ⅋ B) = ¬A ⊗ ¬B`**, at `L₁ ∪ L₂`, for any pre-behaviours: the tensor is a
behaviour at `L₁ ∪ L₂`. -/
theorem negAt_parAt :
    negAt U (sitesUnion L₁ L₂) (parAt U L₁ L₂ A B) =
      tensorAt U L₁ L₂ (negAt U L₁ A) (negAt U L₂ B) := by
  rw [parAt_eq]
  exact negAt_negAt hU isBehaviourAt_tensorAt

/-- **The tensor is commutative** (ES2022 Prop 5.17(1)): `O_L` does not see presentations. -/
theorem tensorAt_comm : tensorAt U L₁ L₂ A B = tensorAt U L₂ L₁ B A := by
  unfold tensorAt
  rw [sitesUnion_comm L₂ L₁]
  exact PreBehaviour.tensorIn_comm (Locations.isPole_universeAt hU _).presentationInvariant A B

/-- **So is the par** (ES2022 Remark 5.19). -/
theorem parAt_comm : parAt U L₁ L₂ A B = parAt U L₂ L₁ B A := by
  rw [parAt_eq, parAt_eq, tensorAt_comm hU, sitesUnion_comm L₂ L₁]

/-- **MIX: `A ⊗ B ⊆ A ⅋ B`** at `L₁ ∪ L₂`, for apart `L₁` and `L₂` and any pre-behaviours: #297's
`tensorIn_subset_localParAt`, restated. -/
theorem tensorAt_subset_parAt (hL : Apart L₁ L₂) :
    ∀ Θ, tensorAt U L₁ L₂ A B Θ → parAt U L₁ L₂ A B Θ :=
  tensorIn_subset_localParAt hU hL (fun _ => Or.inl) (fun _ => Or.inr)

/-! ### Units at no site -/

/-- **A member of `𝒰_L` and one of `𝒰_∅` have their union in `𝒰_L`**: the second has no ray of a
site colour, so no link across. -/
theorem universeAt_disjointUnion_unit {Φ u : RawConstellation signature}
    (hΦ : stableLocations.UniverseAt selectStable U L Φ) (hu : unitAt U u) :
    stableLocations.UniverseAt selectStable U L (Φ.disjointUnion u) :=
  Locations.UniverseAt.mono (fun _ h => h.elim id False.elim)
    (Locations.UniverseAt.disjointUnion hU (fun _ _ h => h) hΦ hu)

/-- **At no site, every orthogonal is `𝒰_∅`**: the empty-site neutral object is self-dual. It is
not ES2022's `1 = {∅}` nor `⊥ = 1^⊥` (Defs 5.25, 5.28). -/
theorem negAt_none {X : PreBehaviour signature} (hX : ∀ Φ, X Φ → unitAt U Φ) :
    negAt U (fun _ => False) X = unitAt U :=
  funext fun _ => propext ⟨And.left, fun hΦ => ⟨hΦ, fun x hx =>
    universeAt_disjointUnion_unit hU (hX x hx) hΦ⟩⟩

/-- **The unit is a behaviour at no site.** -/
theorem isBehaviourAt_unitAt : IsBehaviourAt U (fun _ => False) (unitAt U) :=
  have h0 : unitAt U (emptyConstellation signature) :=
    (Locations.isPole_universeAt hU (fun _ => False)).hasEmptyTest.1
  ⟨fun Ψ => Ψ = emptyConstellation signature, fun _ (e : _ = _) => e ▸ h0,
    (negAt_none hU (X := fun Ψ => Ψ = emptyConstellation signature) fun _ e => e ▸ h0).symm⟩

/-- **The unit of the tensor: `A ⊗ 1 = A`**, for a behaviour at `L`, with `1 = 𝒰_∅` at no
site. A test of `A` is a test of `A ⊙ 𝒰_∅`: adding a member of `𝒰_∅` adds no link. -/
theorem tensorAt_unitAt (hA : IsBehaviourAt U L A) :
    tensorAt U L (fun _ => False) A (unitAt U) = A := by
  have hP := Locations.isPole_universeAt (Λ := stableLocations) hU L
  have e : PreBehaviour.orthogonalIn (stableLocations.UniverseAt selectStable U L)
      (stableLocations.OrthogonalAt selectStable U L) (A.pretensor (unitAt U)) =
      negAt U L A := by
    funext τ
    refine propext ⟨fun hτ => ⟨hτ.1, fun a ha => ?_⟩, fun hτ => ⟨hτ.1, ?_⟩⟩
    · exact (hP.presentationInvariant (RawConstellation.disjointUnion_empty_right a) τ).mp
        (hτ.2 _ ⟨a, _, ha, (Locations.isPole_universeAt hU (fun _ => False)).hasEmptyTest.1, rfl⟩)
    · rintro _ ⟨a, u, ha, hu, rfl⟩
      exact (hP.congr (ScopedEmbedding.swapRight a τ u)).mp
        (universeAt_disjointUnion_unit hU (hτ.2 a ha) hu)
  unfold tensorAt
  rw [sitesUnion_none]
  unfold PreBehaviour.tensorIn
  rw [e]
  exact negAt_negAt hU hA

/-- **The unit of the par: `A ⅋ ⊥ = A`**, for a behaviour at `L`, with `⊥ = 𝒰_∅`. -/
theorem parAt_unitAt (hA : IsBehaviourAt U L A) :
    parAt U L (fun _ => False) A (unitAt U) = A := by
  rw [parAt_eq, negAt_none hU (fun _ h => h),
    tensorAt_unitAt hU (isBehaviourAt_negAt hA.subset), sitesUnion_none, negAt_negAt hU hA]

end Indexed

/-! ## Associativity across three location sets -/

section Associativity

variable {U : PreBehaviour signature} (hU : PreBehaviour.BaseUniverse selectStable U)
  {L₁ L₂ L₃ M L : StableSite → Prop} {A B C : PreBehaviour signature}
include hU

omit hU in
/-- **Closures at a smaller location set are no smaller**: for `X` in `𝒰_M` and `M ⊆ L`, a member
of `𝒰_M` in `X^⊥⊥` taken in `𝒰_L` is in `X^⊥⊥` taken in `𝒰_M`. A test at `M` is a test at `L`.
The converse is the hypothesis of `tensorAt_assoc`. -/
theorem biorthogonalIn_restrict (hM : ∀ ℓ, M ℓ → L ℓ) {X : PreBehaviour signature}
    {Φ : RawConstellation signature} (hΦ : stableLocations.UniverseAt selectStable U M Φ)
    (h : PreBehaviour.orthogonalIn (stableLocations.UniverseAt selectStable U L)
      (stableLocations.OrthogonalAt selectStable U L)
      (PreBehaviour.orthogonalIn (stableLocations.UniverseAt selectStable U L)
        (stableLocations.OrthogonalAt selectStable U L) X) Φ) :
    PreBehaviour.orthogonalIn (stableLocations.UniverseAt selectStable U M)
      (stableLocations.OrthogonalAt selectStable U M)
      (PreBehaviour.orthogonalIn (stableLocations.UniverseAt selectStable U M)
        (stableLocations.OrthogonalAt selectStable U M) X) Φ :=
  ⟨hΦ, fun τ hτ => ⟨(h.2 τ ⟨Locations.UniverseAt.mono hM hτ.1,
    fun x hx => Locations.UniverseAt.mono hM (hτ.2 x hx)⟩).1,
    Locations.LocatedAt.disjointUnion hτ.1.2 hΦ.2⟩⟩

/-- **The tensor of `B` and `C` at `M = L₂ ∪ L₃`, put in a larger `𝒰_L`, does not change a tensor
with `A`** when it lies in the tensor of `B` and `C` taken in `𝒰_L`. -/
theorem orthogonalIn_pretensor_tensorAt (hBC₀ : Apart L₂ L₃) (h₂ : ∀ ℓ, L₂ ℓ → L ℓ)
    (h₃ : ∀ ℓ, L₃ ℓ → L ℓ) (hB : IsBehaviourAt U L₂ B) (hC : IsBehaviourAt U L₃ C)
    (hBC : ∀ Φ, tensorAt U L₂ L₃ B C Φ → negAt U L (negAt U L (B.pretensor C)) Φ) :
    negAt U L (A.pretensor (tensorAt U L₂ L₃ B C)) = negAt U L (A.pretensor (B.pretensor C)) :=
  (Locations.isPole_universeAt hU L).orthogonalIn_pretensor_between
    (Locations.pretensor_universeAt hU hBC₀ h₂ h₃ hB.subset hC.subset)
    ⟨_, ⟨_, _, PreBehaviour.empty_mem_of_isBehaviourIn
        (Locations.isPole_universeAt hU L₂).hasEmptyTest hB,
      PreBehaviour.empty_mem_of_isBehaviourIn (Locations.isPole_universeAt hU L₃).hasEmptyTest hC,
      rfl⟩, ⟨RawConstellation.disjointUnion_empty_right _⟩⟩
    (Locations.pretensor_subset_tensorIn_universeAt hU hBC₀ (fun _ => Or.inl) (fun _ => Or.inr)
      hB.subset hC.subset) hBC

/-- **The mirrored form**, for the left operand of a tensor with `C`. -/
theorem orthogonalIn_tensorAt_pretensor (hAB₀ : Apart L₁ L₂) (h₁ : ∀ ℓ, L₁ ℓ → L ℓ)
    (h₂ : ∀ ℓ, L₂ ℓ → L ℓ) (hA : IsBehaviourAt U L₁ A) (hB : IsBehaviourAt U L₂ B)
    (hAB : ∀ Φ, tensorAt U L₁ L₂ A B Φ → negAt U L (negAt U L (A.pretensor B)) Φ) :
    negAt U L ((tensorAt U L₁ L₂ A B).pretensor C) = negAt U L ((A.pretensor B).pretensor C) :=
  (Locations.isPole_universeAt hU L).orthogonalIn_between_pretensor
    (Locations.pretensor_universeAt hU hAB₀ h₁ h₂ hA.subset hB.subset)
    ⟨_, ⟨_, _, PreBehaviour.empty_mem_of_isBehaviourIn
        (Locations.isPole_universeAt hU L₁).hasEmptyTest hA,
      PreBehaviour.empty_mem_of_isBehaviourIn (Locations.isPole_universeAt hU L₂).hasEmptyTest hB,
      rfl⟩, ⟨RawConstellation.disjointUnion_empty_right _⟩⟩
    (Locations.pretensor_subset_tensorIn_universeAt hU hAB₀ (fun _ => Or.inl) (fun _ => Or.inr)
      hA.subset hB.subset) hAB

/-- **Both bracketings contain the closure of the threefold pre-tensor** taken in `𝒰_L`, for
`L = L₁ ∪ L₂ ∪ L₃`, with no further hypothesis: the inner tensor holds the inner pre-tensor. -/
theorem closure_subset_tensorAt_left (h₂₃ : Apart L₂ L₃) (hB : IsBehaviourAt U L₂ B)
    (hC : IsBehaviourAt U L₃ C) :
    ∀ Θ, negAt U (sitesUnion L₁ (sitesUnion L₂ L₃))
        (negAt U (sitesUnion L₁ (sitesUnion L₂ L₃)) (A.pretensor (B.pretensor C))) Θ →
      tensorAt U L₁ (sitesUnion L₂ L₃) A (tensorAt U L₂ L₃ B C) Θ :=
  PreBehaviour.orthogonalIn_antitone (PreBehaviour.orthogonalIn_antitone fun _ ⟨a, w, ha, hw, e⟩ =>
    ⟨a, w, ha, Locations.pretensor_subset_tensorIn_universeAt hU h₂₃ (fun _ => Or.inl)
      (fun _ => Or.inr) hB.subset hC.subset w hw, e⟩)

/-- **And the other bracketing.** -/
theorem closure_subset_tensorAt_right (h₁₂ : Apart L₁ L₂) (hA : IsBehaviourAt U L₁ A)
    (hB : IsBehaviourAt U L₂ B) :
    ∀ Θ, negAt U (sitesUnion (sitesUnion L₁ L₂) L₃)
        (negAt U (sitesUnion (sitesUnion L₁ L₂) L₃) ((A.pretensor B).pretensor C)) Θ →
      tensorAt U (sitesUnion L₁ L₂) L₃ (tensorAt U L₁ L₂ A B) C Θ :=
  PreBehaviour.orthogonalIn_antitone (PreBehaviour.orthogonalIn_antitone fun _ ⟨w, c, hw, hc, e⟩ =>
    ⟨w, c, Locations.pretensor_subset_tensorIn_universeAt hU h₁₂ (fun _ => Or.inl)
      (fun _ => Or.inr) hA.subset hB.subset w hw, hc, e⟩)

/-- **Associativity of the indexed tensor** (ES2022 Prop 5.17(2)), for behaviours at `L₁`, `L₂`
and `L₃` with `L₁, L₂` and `L₂, L₃` apart (`L₁, L₃` apart is not assumed), **when each inner tensor lies in the closure taken in the whole
`𝒰_{L₁ ∪ L₂ ∪ L₃}`** (`hAB`, `hBC`). The converse inclusion always holds on members of the inner
universe (`biorthogonalIn_restrict`), so the hypotheses say that the inner tensor, taken at its own
sites, is the part at those sites of the tensor taken at all three. Both sides are then the
closure of the threefold pre-tensor, by #288's steps. -/
theorem tensorAt_assoc (h₁₂ : Apart L₁ L₂) (h₂₃ : Apart L₂ L₃)
    (hA : IsBehaviourAt U L₁ A) (hB : IsBehaviourAt U L₂ B) (hC : IsBehaviourAt U L₃ C)
    (hAB : ∀ Φ, tensorAt U L₁ L₂ A B Φ →
      negAt U (sitesUnion L₁ (sitesUnion L₂ L₃))
        (negAt U (sitesUnion L₁ (sitesUnion L₂ L₃)) (A.pretensor B)) Φ)
    (hBC : ∀ Φ, tensorAt U L₂ L₃ B C Φ →
      negAt U (sitesUnion L₁ (sitesUnion L₂ L₃))
        (negAt U (sitesUnion L₁ (sitesUnion L₂ L₃)) (B.pretensor C)) Φ) :
    tensorAt U L₁ (sitesUnion L₂ L₃) A (tensorAt U L₂ L₃ B C) =
      tensorAt U (sitesUnion L₁ L₂) L₃ (tensorAt U L₁ L₂ A B) C := by
  have hl := orthogonalIn_pretensor_tensorAt hU (A := A) (L := sitesUnion L₁ (sitesUnion L₂ L₃)) h₂₃
    (fun _ h => Or.inr (Or.inl h)) (fun _ h => Or.inr (Or.inr h)) hB hC hBC
  have hr := orthogonalIn_tensorAt_pretensor hU (C := C) (L := sitesUnion L₁ (sitesUnion L₂ L₃)) h₁₂
    (fun _ h => Or.inl h) (fun _ h => Or.inr (Or.inl h)) hA hB hAB
  show negAt U (sitesUnion L₁ (sitesUnion L₂ L₃))
      (negAt U (sitesUnion L₁ (sitesUnion L₂ L₃)) (A.pretensor (tensorAt U L₂ L₃ B C))) =
    negAt U (sitesUnion (sitesUnion L₁ L₂) L₃)
      (negAt U (sitesUnion (sitesUnion L₁ L₂) L₃) ((tensorAt U L₁ L₂ A B).pretensor C))
  rw [← sitesUnion_assoc, hl, hr]
  unfold negAt
  rw [PreBehaviour.orthogonalIn_pretensor_assoc
    (Locations.isPole_universeAt hU _).presentationInvariant]

/-- **Associativity of the indexed par**, under the hypotheses of `tensorAt_assoc` for the
negations: by duality, each side is the negation of a bracketing of `¬A ⊗ ¬B ⊗ ¬C`. -/
theorem parAt_assoc (h₁₂ : Apart L₁ L₂) (h₂₃ : Apart L₂ L₃)
    (hA : ∀ Φ, A Φ → stableLocations.UniverseAt selectStable U L₁ Φ)
    (hB : ∀ Φ, B Φ → stableLocations.UniverseAt selectStable U L₂ Φ)
    (hC : ∀ Φ, C Φ → stableLocations.UniverseAt selectStable U L₃ Φ)
    (hAB : ∀ Φ, tensorAt U L₁ L₂ (negAt U L₁ A) (negAt U L₂ B) Φ →
      negAt U (sitesUnion L₁ (sitesUnion L₂ L₃)) (negAt U (sitesUnion L₁ (sitesUnion L₂ L₃))
        ((negAt U L₁ A).pretensor (negAt U L₂ B))) Φ)
    (hBC : ∀ Φ, tensorAt U L₂ L₃ (negAt U L₂ B) (negAt U L₃ C) Φ →
      negAt U (sitesUnion L₁ (sitesUnion L₂ L₃)) (negAt U (sitesUnion L₁ (sitesUnion L₂ L₃))
        ((negAt U L₂ B).pretensor (negAt U L₃ C))) Φ) :
    parAt U L₁ (sitesUnion L₂ L₃) A (parAt U L₂ L₃ B C) =
      parAt U (sitesUnion L₁ L₂) L₃ (parAt U L₁ L₂ A B) C := by
  rw [parAt_eq U L₁ (sitesUnion L₂ L₃), parAt_eq U (sitesUnion L₁ L₂) L₃, negAt_parAt hU,
    negAt_parAt hU, tensorAt_assoc hU h₁₂ h₂₃ (isBehaviourAt_negAt hA) (isBehaviourAt_negAt hB)
      (isBehaviourAt_negAt hC) hAB hBC, sitesUnion_assoc]

end Associativity

/-! ## The indexed type -/

/-- **A location-indexed behaviour** over a base `U`: a set of sites `L` and a behaviour at `L`,
relative to `𝒰_L`. -/
structure IndexedBehaviour (U : PreBehaviour signature) where
  /-- The sites. -/
  sites : StableSite → Prop
  /-- The constellations. -/
  carrier : PreBehaviour signature
  /-- A behaviour relative to `𝒰` at the sites. -/
  isBehaviour : IsBehaviourAt U sites carrier

namespace IndexedBehaviour

variable {U : PreBehaviour signature}

/-- **Two indexed behaviours with the same sites and the same constellations are equal.** -/
theorem ext' {A B : IndexedBehaviour U} (hs : A.sites = B.sites) (hc : A.carrier = B.carrier) :
    A = B := by
  cases A
  cases B
  cases hs
  cases hc
  rfl

/-- **Negation**, at the same sites. -/
def neg (A : IndexedBehaviour U) : IndexedBehaviour U :=
  ⟨A.sites, negAt U A.sites A.carrier, isBehaviourAt_negAt A.isBehaviour.subset⟩

/-- **The tensor of indexed behaviours at apart sites**, at the union of their sites. -/
def tensor (A B : IndexedBehaviour U) (_ : Apart A.sites B.sites) : IndexedBehaviour U :=
  ⟨sitesUnion A.sites B.sites, tensorAt U A.sites B.sites A.carrier B.carrier,
    isBehaviourAt_tensorAt⟩

/-- **The par of indexed behaviours at apart sites**, at the union of their sites. -/
def par (A B : IndexedBehaviour U) (_ : Apart A.sites B.sites) : IndexedBehaviour U :=
  ⟨sitesUnion A.sites B.sites, parAt U A.sites B.sites A.carrier B.carrier, isBehaviourAt_parAt⟩

/-- **The empty-site neutral object** `𝒰_∅`, self-dual; not ES2022's `1` or `⊥`. -/
def one (hU : PreBehaviour.BaseUniverse selectStable U) : IndexedBehaviour U :=
  ⟨fun _ => False, unitAt U, isBehaviourAt_unitAt hU⟩

variable (hU : PreBehaviour.BaseUniverse selectStable U) (A B : IndexedBehaviour U)
  (h : Apart A.sites B.sites)
include hU

/-- **Involution.** -/
theorem neg_neg : A.neg.neg = A := ext' rfl (negAt_negAt hU A.isBehaviour)

/-- **De Morgan.** -/
theorem neg_tensor : (A.tensor B h).neg = A.neg.par B.neg h :=
  ext' rfl (negAt_tensorAt hU A.isBehaviour B.isBehaviour)

/-- **Duality.** -/
theorem neg_par : (A.par B h).neg = A.neg.tensor B.neg h := ext' rfl (negAt_parAt hU)

/-- **The tensor is commutative.** -/
theorem tensor_comm : A.tensor B h = B.tensor A fun ℓ h₂ h₁ => h ℓ h₁ h₂ :=
  ext' (sitesUnion_comm _ _) (tensorAt_comm hU)

/-- **So is the par.** -/
theorem par_comm : A.par B h = B.par A fun ℓ h₂ h₁ => h ℓ h₁ h₂ :=
  ext' (sitesUnion_comm _ _) (parAt_comm hU)

/-- **MIX.** -/
theorem tensor_subset_par : ∀ Θ, (A.tensor B h).carrier Θ → (A.par B h).carrier Θ :=
  tensorAt_subset_parAt hU h

/-- **The unit of the tensor.** -/
theorem tensor_one : A.tensor (one hU) (fun _ _ h => h) = A :=
  ext' (sitesUnion_none _) (tensorAt_unitAt hU A.isBehaviour)

/-- **The unit of the par.** -/
theorem par_one : A.par (one hU) (fun _ _ h => h) = A :=
  ext' (sitesUnion_none _) (parAt_unitAt hU A.isBehaviour)

end IndexedBehaviour

/-! ## Relocation, and the choice of embeddings -/

namespace SiteRelocation

/-- **One relocation after another.** -/
def comp (σ ρ : SiteRelocation) : SiteRelocation where
  map ℓ := σ.map (ρ.map ℓ)
  injective h := ρ.injective (σ.injective h)

/-- The colours of the composite. -/
theorem colourMap_comp (σ ρ : SiteRelocation) (f : Nat) :
    (σ.comp ρ).colourMap f = σ.colourMap (ρ.colourMap f) := by
  by_cases h : ∃ ℓ : StableSite, ℓ.colour = f
  · obtain ⟨ℓ, rfl⟩ := h
    rw [colourMap_colour, colourMap_colour, colourMap_colour]
    rfl
  · rw [colourMap_other _ h, colourMap_other _ h, colourMap_other _ h]

/-- **Relocating twice is relocating by the composite.** -/
theorem relocate_comp (σ ρ : SiteRelocation) (Φ : RawConstellation signature) :
    σ.relocate (ρ.relocate Φ) = (σ.comp ρ).relocate Φ := by
  show (Φ.mapRays ρ.ray).mapRays σ.ray = Φ.mapRays (σ.comp ρ).ray
  rw [mapRays_mapRays]
  congr 1
  funext t
  cases t with
  | var x => rfl
  | app h args =>
    cases h with
    | plain f => rfl
    | colour b f hf => exact colouredBy_congr (colourMap_comp σ ρ f).symm b _

/-- **A constellation located at `L` is relocated alike by two relocations that agree on `L`.** -/
theorem relocate_congr {ρ ρ' : SiteRelocation} {L : StableSite → Prop}
    {Φ : RawConstellation signature} (hΦ : stableLocations.LocatedAt L selectStable Φ)
    (h : ∀ ℓ, L ℓ → ρ.map ℓ = ρ'.map ℓ) : ρ.relocate Φ = ρ'.relocate Φ :=
  RawConstellation.mapRays_congr fun r => by
    by_cases hs : HasSelectedColour selectStable r.value
    · obtain ⟨ℓ, hL, hat⟩ := hΦ r hs
      obtain ⟨b, hf, y, hy⟩ := eq_colouredBy_of_at hat hs
      rw [hy, ray_colouredBy, ray_colouredBy]
      exact colouredBy_congr (by rw [colourMap_colour, colourMap_colour, h ℓ hL]) b _
    · rw [ρ.ray_of_not_selected hs, ρ'.ray_of_not_selected hs]

variable {L L₁ L₂ : StableSite → Prop}

/-- **The image of a union of sites is the union of the images.** -/
theorem imageSites_sitesUnion (ρ : SiteRelocation) :
    ρ.imageSites (sitesUnion L₁ L₂) = sitesUnion (ρ.imageSites L₁) (ρ.imageSites L₂) :=
  funext fun _ => propext
    ⟨fun ⟨ℓ, h, e⟩ => h.elim (fun h => Or.inl ⟨ℓ, h, e⟩) (fun h => Or.inr ⟨ℓ, h, e⟩),
      fun h => h.elim (fun ⟨ℓ, h, e⟩ => ⟨ℓ, Or.inl h, e⟩) (fun ⟨ℓ, h, e⟩ => ⟨ℓ, Or.inr h, e⟩)⟩

/-- **Images of sites under relocations that agree with a composite.** -/
theorem imageSites_comp {σ ρ ρ' : SiteRelocation} (h : ∀ ℓ, L ℓ → σ.map (ρ.map ℓ) = ρ'.map ℓ) :
    σ.imageSites (ρ.imageSites L) = ρ'.imageSites L :=
  funext fun _ => propext
    ⟨fun ⟨_, ⟨ℓ, hL, e⟩, e'⟩ => ⟨ℓ, hL, by rw [← h ℓ hL, e, e']⟩,
      fun ⟨ℓ, hL, e⟩ => ⟨ρ.map ℓ, ⟨ℓ, hL, rfl⟩, by rw [h ℓ hL, e]⟩⟩

/-- **Images of a pre-behaviour located at `L` under relocations that agree with a composite.** -/
theorem image_relocate_comp {σ ρ ρ' : SiteRelocation} {A : PreBehaviour signature}
    (hA : ∀ Φ, A Φ → stableLocations.LocatedAt L selectStable Φ)
    (h : ∀ ℓ, L ℓ → σ.map (ρ.map ℓ) = ρ'.map ℓ) :
    PreBehaviour.image σ.relocate (PreBehaviour.image ρ.relocate A) =
      PreBehaviour.image ρ'.relocate A :=
  funext fun _ => propext
    ⟨fun ⟨_, ⟨Φ, hΦ, e⟩, e'⟩ => ⟨Φ, hΦ, by
        rw [← e', ← e, relocate_comp]
        exact (relocate_congr (ρ := σ.comp ρ) (hA Φ hΦ) h).symm⟩,
      fun ⟨Φ, hΦ, e⟩ => ⟨ρ.relocate Φ, ⟨Φ, hΦ, rfl⟩, by
        rw [← e, relocate_comp]
        exact relocate_congr (ρ := σ.comp ρ) (hA Φ hΦ) h⟩⟩

/-- **The image of a pre-behaviour located at `L` is site-prefixed.** -/
theorem sitePrefixed_image {ρ : SiteRelocation} {A : PreBehaviour signature}
    (hA : ∀ Φ, A Φ → stableLocations.LocatedAt L selectStable Φ) :
    ∀ Φ, PreBehaviour.image ρ.relocate A Φ → SitePrefixed Φ :=
  fun _ ⟨Φ, hΦ, e⟩ => e ▸ SitePrefixed.of_locatedAt
    ((locatedAt_relocate_iff (SitePrefixed.of_locatedAt (hA Φ hΦ))).mpr (hA Φ hΦ))

section Natural

variable {U : PreBehaviour signature} {A B : PreBehaviour signature} (ρ : SiteRelocation)
  (hB : ∀ Z, SitePrefixed Z → (U (ρ.relocate Z) ↔ U Z))
include hB

/-- **Relocation commutes with the negation**, for a base that does not see `ρ` on site-prefixed
constellations (#296's `SiteRelocation.transport`). -/
theorem image_negAt (hA : ∀ Φ, A Φ → SitePrefixed Φ) :
    PreBehaviour.image ρ.relocate (negAt U L A) =
      negAt U (ρ.imageSites L) (PreBehaviour.image ρ.relocate A) :=
  ((transport hB L).orthogonalIn_image hA).symm

/-- **With the tensor.** -/
theorem image_tensorAt (hA : ∀ Φ, A Φ → SitePrefixed Φ) (hB' : ∀ Φ, B Φ → SitePrefixed Φ) :
    PreBehaviour.image ρ.relocate (tensorAt U L₁ L₂ A B) =
      tensorAt U (ρ.imageSites L₁) (ρ.imageSites L₂) (PreBehaviour.image ρ.relocate A)
        (PreBehaviour.image ρ.relocate B) := by
  unfold tensorAt
  rw [← imageSites_sitesUnion]
  exact ((transport hB _).tensorIn_image ρ.relocate_disjointUnion
    (fun _ _ => SitePrefixed.disjointUnion) hA hB').symm

/-- **And with the par.** -/
theorem image_parAt (hA : ∀ Φ, A Φ → SitePrefixed Φ) (hB' : ∀ Φ, B Φ → SitePrefixed Φ) :
    PreBehaviour.image ρ.relocate (parAt U L₁ L₂ A B) =
      parAt U (ρ.imageSites L₁) (ρ.imageSites L₂) (PreBehaviour.image ρ.relocate A)
        (PreBehaviour.image ρ.relocate B) := by
  have hpre : ∀ (L : StableSite → Prop) (X : PreBehaviour signature) Φ, negAt U L X Φ →
      SitePrefixed Φ := fun _ _ _ h => SitePrefixed.of_locatedAt h.1.2
  rw [parAt_eq, parAt_eq, image_negAt ρ hB (L := sitesUnion L₁ L₂)
      (A := tensorAt U L₁ L₂ (negAt U L₁ A) (negAt U L₂ B)) (hpre _ _), imageSites_sitesUnion,
    image_tensorAt ρ hB (A := negAt U L₁ A) (B := negAt U L₂ B) (hpre _ _) (hpre _ _),
    image_negAt ρ hB (L := L₁) hA,
    image_negAt ρ hB (L := L₂) hB']

omit hB in
/-- **Invariance under the choice of embeddings, for the tensor.** Operands at `L₁` and `L₂`,
relocated by `ρ₁` and `ρ₂` or by `ρ₁′` and `ρ₂′`, give tensors related by #296's transport along
any relocation `σ` with `σ ρ₁ = ρ₁′` on `L₁` and `σ ρ₂ = ρ₂′` on `L₂`, for a base that does not see
`σ`: `σ` sends the first tensor onto the second. -/
theorem tensorAt_relocate_invariant {ρ₁ ρ₂ ρ₁' ρ₂' σ : SiteRelocation}
    (hσ : ∀ Z, SitePrefixed Z → (U (σ.relocate Z) ↔ U Z))
    (hA : ∀ Φ, A Φ → stableLocations.LocatedAt L₁ selectStable Φ)
    (hB' : ∀ Φ, B Φ → stableLocations.LocatedAt L₂ selectStable Φ)
    (h₁ : ∀ ℓ, L₁ ℓ → σ.map (ρ₁.map ℓ) = ρ₁'.map ℓ)
    (h₂ : ∀ ℓ, L₂ ℓ → σ.map (ρ₂.map ℓ) = ρ₂'.map ℓ) :
    PreBehaviour.image σ.relocate
        (tensorAt U (ρ₁.imageSites L₁) (ρ₂.imageSites L₂) (PreBehaviour.image ρ₁.relocate A)
          (PreBehaviour.image ρ₂.relocate B)) =
      tensorAt U (ρ₁'.imageSites L₁) (ρ₂'.imageSites L₂) (PreBehaviour.image ρ₁'.relocate A)
        (PreBehaviour.image ρ₂'.relocate B) := by
  rw [image_tensorAt σ hσ (sitePrefixed_image hA) (sitePrefixed_image hB'),
    image_relocate_comp hA h₁, image_relocate_comp hB' h₂, imageSites_comp h₁, imageSites_comp h₂]

omit hB in
/-- **And for the par.** -/
theorem parAt_relocate_invariant {ρ₁ ρ₂ ρ₁' ρ₂' σ : SiteRelocation}
    (hσ : ∀ Z, SitePrefixed Z → (U (σ.relocate Z) ↔ U Z))
    (hA : ∀ Φ, A Φ → stableLocations.LocatedAt L₁ selectStable Φ)
    (hB' : ∀ Φ, B Φ → stableLocations.LocatedAt L₂ selectStable Φ)
    (h₁ : ∀ ℓ, L₁ ℓ → σ.map (ρ₁.map ℓ) = ρ₁'.map ℓ)
    (h₂ : ∀ ℓ, L₂ ℓ → σ.map (ρ₂.map ℓ) = ρ₂'.map ℓ) :
    PreBehaviour.image σ.relocate
        (parAt U (ρ₁.imageSites L₁) (ρ₂.imageSites L₂) (PreBehaviour.image ρ₁.relocate A)
          (PreBehaviour.image ρ₂.relocate B)) =
      parAt U (ρ₁'.imageSites L₁) (ρ₂'.imageSites L₂) (PreBehaviour.image ρ₁'.relocate A)
        (PreBehaviour.image ρ₂'.relocate B) := by
  rw [image_parAt σ hσ (sitePrefixed_image hA) (sitePrefixed_image hB'),
    image_relocate_comp hA h₁, image_relocate_comp hB' h₂, imageSites_comp h₁, imageSites_comp h₂]

end Natural

open Classical in
/-- **Two pairs of relocations with the same images differ by one relocation**: if `ρ₁` and `ρ₁′`
send `L₁` onto the same sites, `ρ₂` and `ρ₂′` send `L₂` onto the same sites, and each pair keeps
the images of `L₁` and `L₂` apart, some relocation `σ` has `σ ρ₁ = ρ₁′` on `L₁` and `σ ρ₂ = ρ₂′`
on `L₂`. It permutes the two images and fixes every other site. -/
theorem exists_comp_of_images {ρ₁ ρ₂ ρ₁' ρ₂' : SiteRelocation}
    (hap : ∀ ℓ₁ ℓ₂, L₁ ℓ₁ → L₂ ℓ₂ → ρ₁.map ℓ₁ ≠ ρ₂.map ℓ₂)
    (hap' : ∀ ℓ₁ ℓ₂, L₁ ℓ₁ → L₂ ℓ₂ → ρ₁'.map ℓ₁ ≠ ρ₂'.map ℓ₂)
    (e₁ : ρ₁.imageSites L₁ = ρ₁'.imageSites L₁) (e₂ : ρ₂.imageSites L₂ = ρ₂'.imageSites L₂) :
    ∃ σ : SiteRelocation, (∀ ℓ, L₁ ℓ → σ.map (ρ₁.map ℓ) = ρ₁'.map ℓ) ∧
      ∀ ℓ, L₂ ℓ → σ.map (ρ₂.map ℓ) = ρ₂'.map ℓ := by
  let f : StableSite → StableSite := fun m =>
    if h₁ : ρ₁.imageSites L₁ m then ρ₁'.map h₁.choose
    else if h₂ : ρ₂.imageSites L₂ m then ρ₂'.map h₂.choose else m
  have f₁ : ∀ ℓ, L₁ ℓ → f (ρ₁.map ℓ) = ρ₁'.map ℓ := fun ℓ hℓ => by
    have h : ρ₁.imageSites L₁ (ρ₁.map ℓ) := ⟨ℓ, hℓ, rfl⟩
    dsimp only [f]
    rw [dite_eq_left h, ρ₁.injective h.choose_spec.2]
  have f₂ : ∀ ℓ, L₂ ℓ → f (ρ₂.map ℓ) = ρ₂'.map ℓ := fun ℓ hℓ => by
    have hn : ¬ ρ₁.imageSites L₁ (ρ₂.map ℓ) := fun ⟨ℓ', h', e⟩ => hap ℓ' ℓ h' hℓ e
    have h : ρ₂.imageSites L₂ (ρ₂.map ℓ) := ⟨ℓ, hℓ, rfl⟩
    dsimp only [f]
    rw [dite_eq_right hn, dite_eq_left h, ρ₂.injective h.choose_spec.2]
  have f₃ : ∀ m, ¬ ρ₁.imageSites L₁ m → ¬ ρ₂.imageSites L₂ m → f m = m := fun m h₁ h₂ => by
    dsimp only [f]
    rw [dite_eq_right h₁, dite_eq_right h₂]
  have cls : ∀ m, ρ₁.imageSites L₁ m ∨ ρ₂.imageSites L₂ m ∨
      (¬ ρ₁.imageSites L₁ m ∧ ¬ ρ₂.imageSites L₂ m) := fun m => by
    by_cases a : ρ₁.imageSites L₁ m
    · exact Or.inl a
    · by_cases b : ρ₂.imageSites L₂ m
      · exact Or.inr (Or.inl b)
      · exact Or.inr (Or.inr ⟨a, b⟩)
  have in₁ : ∀ ℓ, L₁ ℓ → ρ₁.imageSites L₁ (ρ₁'.map ℓ) := fun ℓ hℓ => by
    rw [e₁]
    exact ⟨ℓ, hℓ, rfl⟩
  have in₂ : ∀ ℓ, L₂ ℓ → ρ₂.imageSites L₂ (ρ₂'.map ℓ) := fun ℓ hℓ => by
    rw [e₂]
    exact ⟨ℓ, hℓ, rfl⟩
  refine ⟨⟨f, fun {m m'} h => ?_⟩, f₁, f₂⟩
  rcases cls m with ⟨ℓ, hℓ, rfl⟩ | ⟨ℓ, hℓ, rfl⟩ | ⟨n₁, n₂⟩ <;>
    rcases cls m' with ⟨ℓ', hℓ', rfl⟩ | ⟨ℓ', hℓ', rfl⟩ | ⟨n₁', n₂'⟩
  · rw [f₁ ℓ hℓ, f₁ ℓ' hℓ'] at h
    rw [ρ₁'.injective h]
  · rw [f₁ ℓ hℓ, f₂ ℓ' hℓ'] at h
    exact absurd h (hap' ℓ ℓ' hℓ hℓ')
  · rw [f₁ ℓ hℓ, f₃ m' n₁' n₂'] at h
    exact absurd (h ▸ in₁ ℓ hℓ) n₁'
  · rw [f₂ ℓ hℓ, f₁ ℓ' hℓ'] at h
    exact absurd h.symm (hap' ℓ' ℓ hℓ' hℓ)
  · rw [f₂ ℓ hℓ, f₂ ℓ' hℓ'] at h
    rw [ρ₂'.injective h]
  · rw [f₂ ℓ hℓ, f₃ m' n₁' n₂'] at h
    exact absurd (h ▸ in₂ ℓ hℓ) n₂'
  · rw [f₃ m n₁ n₂, f₁ ℓ' hℓ'] at h
    exact absurd (h ▸ in₁ ℓ' hℓ') n₁
  · rw [f₃ m n₁ n₂, f₂ ℓ' hℓ'] at h
    exact absurd (h ▸ in₂ ℓ' hℓ') n₂
  · rwa [f₃ m n₁ n₂, f₃ m' n₁' n₂'] at h

/-- **Invariance under the choice of embeddings with the same images.** For two pairs of
relocations sending `L₁` and `L₂` onto the same apart images, over a base that does not see
relocations of site-prefixed constellations, some relocation `σ` sends the tensor of the first
embedding onto that of the second (#296's transport), and `σ` keeps the common target sites. -/
theorem tensorAt_invariant_of_images {U : PreBehaviour signature} {A B : PreBehaviour signature}
    (hall : ∀ σ : SiteRelocation, ∀ Z, SitePrefixed Z → (U (σ.relocate Z) ↔ U Z))
    {ρ₁ ρ₂ ρ₁' ρ₂' : SiteRelocation}
    (hap : ∀ ℓ₁ ℓ₂, L₁ ℓ₁ → L₂ ℓ₂ → ρ₁.map ℓ₁ ≠ ρ₂.map ℓ₂)
    (hap' : ∀ ℓ₁ ℓ₂, L₁ ℓ₁ → L₂ ℓ₂ → ρ₁'.map ℓ₁ ≠ ρ₂'.map ℓ₂)
    (e₁ : ρ₁.imageSites L₁ = ρ₁'.imageSites L₁) (e₂ : ρ₂.imageSites L₂ = ρ₂'.imageSites L₂)
    (hA : ∀ Φ, A Φ → stableLocations.LocatedAt L₁ selectStable Φ)
    (hB : ∀ Φ, B Φ → stableLocations.LocatedAt L₂ selectStable Φ) :
    ∃ σ : SiteRelocation,
      σ.imageSites (sitesUnion (ρ₁.imageSites L₁) (ρ₂.imageSites L₂)) =
          sitesUnion (ρ₁.imageSites L₁) (ρ₂.imageSites L₂) ∧
        PreBehaviour.image σ.relocate
            (tensorAt U (ρ₁.imageSites L₁) (ρ₂.imageSites L₂) (PreBehaviour.image ρ₁.relocate A)
              (PreBehaviour.image ρ₂.relocate B)) =
          tensorAt U (ρ₁'.imageSites L₁) (ρ₂'.imageSites L₂) (PreBehaviour.image ρ₁'.relocate A)
            (PreBehaviour.image ρ₂'.relocate B) := by
  obtain ⟨σ, h₁, h₂⟩ := exists_comp_of_images hap hap' e₁ e₂
  refine ⟨σ, ?_, tensorAt_relocate_invariant (hall σ) hA hB h₁ h₂⟩
  rw [imageSites_sitesUnion, imageSites_comp h₁, imageSites_comp h₂, e₁, e₂]

end SiteRelocation

/-! ### #297's scoped embeddings by two relocations -/

/-- **The sites renamed by a relocation's renaming of heads are its image sites.** -/
theorem renamedSites_heads (ρ : SiteRelocation) (L : StableSite → Prop) :
    renamedSites ρ.heads L = ρ.imageSites L :=
  funext fun _ => propext
    ⟨fun ⟨ℓ, hL, e⟩ => ⟨ℓ, hL, StableSite.colour_injective ((ρ.colourMap_colour ℓ).symm.trans e)⟩,
      fun ⟨ℓ, hL, e⟩ => ⟨ℓ, hL, by rw [← e]; exact ρ.colourMap_colour ℓ⟩⟩

/-- **The image of a pre-behaviour under a relocation's renaming of heads is its relocation.** -/
theorem image_heads (ρ : SiteRelocation) (A : PreBehaviour signature) :
    PreBehaviour.image (·.mapRays ρ.heads.term) A = PreBehaviour.image ρ.relocate A :=
  congrArg (PreBehaviour.image · A) (funext fun Φ => (ρ.relocate_eq Φ).symm)

/-- **#297's tensor in context, for a scoped embedding by two relocations, is the indexed tensor
of the relocated operands at their image sites.** -/
theorem ScopedEmbedding.tensorIn_ofRelocations {U : PreBehaviour signature}
    {L₁ L₂ : StableSite → Prop} (ρ₁ ρ₂ : SiteRelocation)
    (h : ∀ ℓ₁ ℓ₂, L₁ ℓ₁ → L₂ ℓ₂ → ρ₁.map ℓ₁ ≠ ρ₂.map ℓ₂) (A B : PreBehaviour signature) :
    PreBehaviour.tensorIn
        (stableLocations.UniverseAt selectStable U (ScopedEmbedding.ofRelocations ρ₁ ρ₂ h).sites)
        (stableLocations.OrthogonalAt selectStable U (ScopedEmbedding.ofRelocations ρ₁ ρ₂ h).sites)
        (PreBehaviour.image (·.mapRays (ScopedEmbedding.ofRelocations ρ₁ ρ₂ h).left.term) A)
        (PreBehaviour.image (·.mapRays (ScopedEmbedding.ofRelocations ρ₁ ρ₂ h).right.term) B) =
      tensorAt U (ρ₁.imageSites L₁) (ρ₂.imageSites L₂) (PreBehaviour.image ρ₁.relocate A)
        (PreBehaviour.image ρ₂.relocate B) := by
  have e : (ScopedEmbedding.ofRelocations ρ₁ ρ₂ h).sites =
      sitesUnion (ρ₁.imageSites L₁) (ρ₂.imageSites L₂) := by
    show sitesUnion (renamedSites ρ₁.heads L₁) (renamedSites ρ₂.heads L₂) = _
    rw [renamedSites_heads, renamedSites_heads]
  rw [e]
  show PreBehaviour.tensorIn _ _ (PreBehaviour.image (·.mapRays ρ₁.heads.term) A)
    (PreBehaviour.image (·.mapRays ρ₂.heads.term) B) = _
  rw [image_heads, image_heads]
  rfl

/-! ## The global par and the local par -/

section Source

variable {U : PreBehaviour signature} {L L₁ L₂ : StableSite → Prop} {A B : PreBehaviour signature}

/-- **The global negation is confined to `L₁`**: every member of `A^⊥` taken in `𝒰_L` is located
at `L₁`. -/
def NegConfined (U : PreBehaviour signature) (L₁ L : StableSite → Prop)
    (A : PreBehaviour signature) : Prop :=
  ∀ τ, negAt U L A τ → stableLocations.LocatedAt L₁ selectStable τ

/-- **The global par lies in the indexed par**, for any base and any pre-behaviours (#298's
`parIn_subset_localParAt`, at `L₁ ∪ L₂`): an orthogonal taken at `L₁` lies in the one taken at
`L₁ ∪ L₂`. -/
theorem parIn_subset_parAt :
    ∀ Θ, PreBehaviour.parIn (stableLocations.UniverseAt selectStable U (sitesUnion L₁ L₂))
        (stableLocations.OrthogonalAt selectStable U (sitesUnion L₁ L₂)) A B Θ →
      parAt U L₁ L₂ A B Θ := by
  have sub : ∀ {L' : StableSite → Prop} {X : PreBehaviour signature},
      (∀ ℓ, L' ℓ → sitesUnion L₁ L₂ ℓ) → ∀ Φ, negAt U L' X Φ → negAt U (sitesUnion L₁ L₂) X Φ :=
    fun h Φ hΦ =>
      ⟨Locations.UniverseAt.mono h hΦ.1, fun x hx => Locations.UniverseAt.mono h (hΦ.2 x hx)⟩
  intro Θ hΘ
  refine PreBehaviour.orthogonalIn_antitone (h := fun χ hχ => ?_) Θ hΘ
  refine PreBehaviour.orthogonalIn_antitone (h := PreBehaviour.orthogonalIn_antitone (h := ?_)) χ hχ
  rintro _ ⟨x, y, hx, hy, rfl⟩
  exact ⟨x, y, sub (fun _ => Or.inl) x hx, sub (fun _ => Or.inr) y hy, rfl⟩

/-- **On constellations located at `L₁`, the global negation is the local one**, for `A` in
`𝒰_{L₁}` and `L₁ ⊆ L`. -/
theorem negAt_restrict_iff (h₁ : ∀ ℓ, L₁ ℓ → L ℓ)
    (hA : ∀ Φ, A Φ → stableLocations.UniverseAt selectStable U L₁ Φ)
    {τ : RawConstellation signature} (hτ : stableLocations.LocatedAt L₁ selectStable τ) :
    negAt U L A τ ↔ negAt U L₁ A τ :=
  ⟨fun h => ⟨⟨h.1.1, hτ⟩, fun a ha =>
      ⟨(h.2 a ha).1, Locations.LocatedAt.disjointUnion (hA a ha).2 hτ⟩⟩,
    fun h => ⟨Locations.UniverseAt.mono h₁ h.1, fun a ha =>
      Locations.UniverseAt.mono h₁ (h.2 a ha)⟩⟩

/-- **A confined global negation is the local one.** -/
theorem negAt_eq_of_confined (h₁ : ∀ ℓ, L₁ ℓ → L ℓ)
    (hA : ∀ Φ, A Φ → stableLocations.UniverseAt selectStable U L₁ Φ) (hc : NegConfined U L₁ L A) :
    negAt U L A = negAt U L₁ A :=
  funext fun τ => propext ⟨fun h => (negAt_restrict_iff h₁ hA (hc τ h)).mp h,
    fun h => (negAt_restrict_iff h₁ hA h.1.2).mpr h⟩

/-- **Source correspondence on the confined domain**: when the global negations of `A` and `B`, in
`𝒰_L`, are confined to `L₁` and `L₂`, ES2022 Def 5.18's printed par read in the one universe
`𝒰_L` (`PreBehaviour.parIn`) is the local par. -/
theorem parIn_eq_localParAt_of_confined (h₁ : ∀ ℓ, L₁ ℓ → L ℓ) (h₂ : ∀ ℓ, L₂ ℓ → L ℓ)
    (hA : ∀ Φ, A Φ → stableLocations.UniverseAt selectStable U L₁ Φ)
    (hB : ∀ Φ, B Φ → stableLocations.UniverseAt selectStable U L₂ Φ)
    (hcA : NegConfined U L₁ L A) (hcB : NegConfined U L₂ L B) :
    PreBehaviour.parIn (stableLocations.UniverseAt selectStable U L)
      (stableLocations.OrthogonalAt selectStable U L) A B = localParAt U L₁ L₂ L A B := by
  have e₁ := negAt_eq_of_confined h₁ hA hcA
  have e₂ := negAt_eq_of_confined h₂ hB hcB
  unfold negAt at e₁ e₂
  unfold PreBehaviour.parIn localParAt
  rw [e₁, e₂]

/-- **A ray of a site colour is at one site only.** -/
theorem at_unique {ℓ ℓ' : StableSite} {r : Term signature} (hs : HasSelectedColour selectStable r)
    (h : stableLocations.At ℓ r) (h' : stableLocations.At ℓ' r) : ℓ = ℓ' := by
  obtain ⟨b, hf, y, hy⟩ := eq_colouredBy_of_at h hs
  obtain ⟨b', hf', y', hy'⟩ := eq_colouredBy_of_at h' hs
  rw [hy] at hy'
  injection hy' with hh
  injection hh with _ hc
  exact StableSite.colour_injective hc

/-- **The confined domain is degenerate**: if the global negation of `A` at `L₁` in
`𝒰_{L₁ ∪ L₂}`, for apart `L₁` and `L₂`, is confined to `L₁`, then no member of `𝒰_{L₂}` has a ray
of a site colour. Every member of `𝒰_{L₂}` is a crossed test of `A` (#298's `crossed_test`). -/
theorem confined_degenerate (hU : PreBehaviour.BaseUniverse selectStable U) (hL : Apart L₁ L₂)
    (hA : ∀ Φ, A Φ → stableLocations.UniverseAt selectStable U L₁ Φ)
    (hc : NegConfined U L₁ (sitesUnion L₁ L₂) A) {τ : RawConstellation signature}
    (hτ : stableLocations.UniverseAt selectStable U L₂ τ) :
    stableLocations.LocatedAt (fun _ => False) selectStable τ := by
  intro i r hs
  have hneg : negAt U (sitesUnion L₁ L₂) A τ :=
    ⟨Locations.UniverseAt.mono (fun _ => Or.inr) hτ, fun a ha => Locations.UniverseAt.disjointUnion
      hU hL (hA a ha) hτ⟩
  obtain ⟨ℓ, hℓ, hat⟩ := hc τ hneg r hs
  obtain ⟨ℓ', hℓ', hat'⟩ := hτ.2 r hs
  exact absurd (at_unique hs hat hat' ▸ hℓ') (hL ℓ hℓ)

end Source

end TranscendentalSyntax.MLL
