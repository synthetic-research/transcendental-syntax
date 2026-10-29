import TranscendentalSyntax.BehaviourConnectives

/-!
# Behaviours relative to a universe

ES2022 Defs 5.10–5.11 (thesis §§69.29–69.30) take a pre-behaviour to be any set of
constellations and a behaviour to be the orthogonal of one, the orthogonal ranging over all
constellations. Read so, ES2022 Lemmas 6.5–6.6 and thesis §§70.15–70.16 fail for `⊥^fin`,
counting classes and on sets of entries (#286, `BehaviourNormalisationCounterexample` in
`Calibration`). This module states a proposed repair, step 1 of #58's plan for C3:
orthogonals, behaviours and the multiplicative connectives taken relative to a universe `U`, a
set of constellations. It is a repair under study, not the sources' semantics.

- **Orthogonals and behaviours relative to `U`** (`PreBehaviour.orthogonalIn`,
  `PreBehaviour.IsBehaviourIn`). `A^⊥U = {Φ′ ∈ U | ∀ Φ ∈ A, Φ ⊥ Φ′}`, and a behaviour relative
  to `U` is `T^⊥U` for tests `T` in `U`: Def 5.11, with its pre-behaviours read as sets of
  constellations of `U`. Their members lie in `U` (`PreBehaviour.orthogonalIn_subset_universe`).
  With every constellation in `U`, they and the connectives below are the printed notions
  (`PreBehaviour.orthogonalIn_univ`, `PreBehaviour.isBehaviourIn_univ_iff`,
  `PreBehaviour.tensorIn_univ`, `PreBehaviour.parIn_univ`, `PreBehaviour.limpIn_univ`).
- **The bi-orthogonal closure, for a symmetric relation.** The orthogonal reverses inclusion
  (`PreBehaviour.orthogonalIn_antitone`); a pre-behaviour of `U` lies in its bi-orthogonal, and
  its tri-orthogonal is its orthogonal (`PreBehaviour.subset_biorthogonalIn`,
  `PreBehaviour.triorthogonalIn`); and ES2022 Prop 5.13 (thesis §69.32) holds relative to `U`:
  `A` is a behaviour relative to `U` exactly when `A = A^⊥⊥`, both orthogonals relative to `U`
  (`PreBehaviour.isBehaviourIn_iff`). With a test outside `U` the closure can fail, which is why
  the tests are taken in `U`: on sets of entries, for #286's diverging `V`, `{V}^⊥U` is empty in
  the normalising universe below, while its bi-orthogonal contains `∅`
  (`RelativeBehavioursExamples`, `Calibration`).
- **The connectives relative to `U`** (`PreBehaviour.tensorIn`, `PreBehaviour.parIn`,
  `PreBehaviour.limpIn`): ES2022 Defs 5.16 and 5.18 (thesis §§69.36 and 69.40), with
  `BehaviourConnectives`' pre-tensor and orthogonals relative to `U`. As there, they are total;
  no result here uses disjointness. They are behaviours relative to `U`
  (`PreBehaviour.tensorIn_isBehaviourIn`, `PreBehaviour.parIn_isBehaviourIn`,
  `PreBehaviour.limpIn_isBehaviourIn`); for a symmetric relation, the pre-tensor lies in the
  tensor when it lies in `U` (`PreBehaviour.pretensor_subset_tensorIn`); and the tensor is
  commutative (ES2022 Prop 5.17(1), thesis §69.38) for a relation that does not see
  presentations (`PreBehaviour.tensorIn_comm`).
- **Lemmas 6.5–6.6 relative to `U`**, when `∅ ∈ U` and every member of `U` is related to `∅`
  (`PreBehaviour.HasEmptyTest`). Then `∅` is in the orthogonal of every pre-behaviour of `U`,
  which so is not empty (`PreBehaviour.lemma6_5_in`), and in every behaviour relative to `U`
  (`PreBehaviour.empty_mem_of_isBehaviourIn`). The witness is one that the printed proof
  allows, as `∅` has only uncoloured rays, vacuously. That proof claims such a constellation to
  be orthogonal to every constellation, which fails (#286); relative to `U`, `∅` need only be
  related to the members of `U`. Lemma 6.6 needs no argument relative to `U`: a member of a
  behaviour relative to `U` lies in `U` (`PreBehaviour.lemma6_6_in`), so it normalises when the
  members of `U` do.
- **A test cannot absorb the divergence of a union**
  (`PreBehaviour.orthogonal_of_mem_orthogonalIn_pretensor`). Under the same conditions, for a
  relation that does not see presentations and `B` in `U`: if `Φf ∈ (A ⊙ B^⊥U)^⊥U` and
  `Φa ∈ A`, then `Φa ⊥ Φf`. The test `∅ ∈ B^⊥U` gives `(Φa ⊎ ∅) ⊥ Φf`, and `Φa ⊎ ∅` presents
  `Φa`. For a symmetric relation this is the condition `Φf ⊥ Φa` of ES2022 Prop 5.23's
  description of `A ⊸ B`, for the members of `(A ⊙ B^⊥U)^⊥U`; thesis §69.48 states that
  description without the condition. Prop 5.23 itself is not treated. Without a universe the step can fail, because a test can make the diagrams of
  a diverging union unsaturated. By hand, not in Lean, with every colour selected:
  `Φ = [+b(X), −b(X), +e(X)]` diverges, as every cycle of two or more copies of its star,
  linked by `b`, is a correct saturated diagram; but `Ex(Φ ⊎ Φ′)` is empty for
  `Φ′ = [−e(Y), +e(f(Y))]`. A diagram with a copy of `Φ`'s star has more `+e` than `−e` rays,
  so a free `+e`, which a new copy of `Φ′` can extend. A diagram of copies of `Φ′` alone either
  has a free ray, which another copy can extend, or is a cycle, whose equations ask
  `Y = f(…f(Y))`, and so is not correct. So the behaviour `{Φ′}^⊥` for `⊥^fin` contains the
  diverging `Φ`, while its orthogonal contains `Φ′`: as printed, Lemma 6.6 fails even for a
  behaviour whose orthogonal is not empty. In `𝒰_SN` below, `Φ` is in no behaviour, and a test
  cannot hide the divergence of `Φf ⊎ Φa` in this way, since `∅` is among the tests.
- **For `⊥^fin`, the universe `𝒰_SN` of normalising constellations**, in two readings:
  `NormalisingEntries`, the constellations whose execution has finitely many entries (ES2022
  Def 2.27's set, under `hMGU`), and `NormalisingClasses`, those with finitely many correct
  saturated classes (ES2022 Def 3.8's `|CSatDiags(Φ)| < ∞`, thesis §69.4's reading). The empty
  constellation has no class (`not_class_empty`), so it is in both (`normalisingEntries_empty`,
  `normalisingClasses_empty`), and `Ψ ⊥^fin ∅` exactly when `Ψ` normalises, since `Ψ ⊎ ∅`
  presents `Ψ` (`orthogonalFin_empty_iff`, `orthogonalFinClasses_empty_iff`). So both meet the
  conditions above (`hasEmptyTest_normalisingEntries`, `hasEmptyTest_normalisingClasses`), and,
  for `⊥^fin` in each reading:
  - ES2022 Lemma 6.5 and thesis §70.15, relative to `𝒰_SN`: `∅` is in the orthogonal of every
    pre-behaviour of normalising constellations (`lemma6_5_normalisingEntries`,
    `lemma6_5_normalisingClasses`);
  - `∅` is in every behaviour relative to `𝒰_SN` (`empty_mem_normalisingEntries`,
    `empty_mem_normalisingClasses`);
  - ES2022 Lemma 6.6 and thesis §70.16, relative to `𝒰_SN`: the members of a behaviour relative
    to `𝒰_SN` normalise (`lemma6_6_normalisingEntries`, `lemma6_6_normalisingClasses`);
  - for `B` in `𝒰_SN`, a member of `(A ⊙ B^⊥𝒰)^⊥𝒰` normalises beside each member of `A`
    (`orthogonalFin_of_mem_orthogonalIn_pretensor`,
    `orthogonalFinClasses_of_mem_orthogonalIn_pretensor`).

  #286's counterexamples lie outside `𝒰_SN`, and a behaviour relative to `𝒰_SN` can have
  members other than `∅` (`RelativeBehavioursExamples`, `Calibration`). Whether the soundness
  results hold relative to `𝒰_SN` is not addressed here.

Scope: the generic part holds for any relation `O` and any universe `U`; the instances are for
`⊥^fin`, counting classes and on sets of entries, the latter under `hMGU`; all of it is on the
library's ray-injective execution. Not treated: ES2022 Prop 5.23, the associativity of the
tensor (Prop 5.17(2)), Lemma 6.4 and the adjunction (Cor 5.22), which are step 2 of #58's plan;
the interpretation of formulas (Defs 6.1–6.2) and Thm 6.7, step 4; and `⊥^1` and `⊥^R`.
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature}

/-! ## Orthogonals and behaviours relative to a universe -/

section Generic

variable (U : PreBehaviour σ) (O : RawConstellation σ → RawConstellation σ → Prop)

/-- **The orthogonal relative to a universe** `U`: the constellations `Φ′` of `U` with `O Φ Φ′`
for every `Φ` in `A`. -/
def PreBehaviour.orthogonalIn (A : PreBehaviour σ) : PreBehaviour σ :=
  fun Φ' => U Φ' ∧ PreBehaviour.orthogonal O A Φ'

/-- **A behaviour relative to `U`** (ES2022 Def 5.11, with its pre-behaviours read as sets of
constellations of `U`): the orthogonal relative to `U` of some tests in `U`. -/
def PreBehaviour.IsBehaviourIn (A : PreBehaviour σ) : Prop :=
  ∃ T : PreBehaviour σ, (∀ Φ, T Φ → U Φ) ∧ A = PreBehaviour.orthogonalIn U O T

/-- **The tensor relative to `U`**, `(A ⊙ B)^⊥⊥` with orthogonals relative to `U` (ES2022
Def 5.16, thesis §69.36). -/
def PreBehaviour.tensorIn (A B : PreBehaviour σ) : PreBehaviour σ :=
  PreBehaviour.orthogonalIn U O (PreBehaviour.orthogonalIn U O (A.pretensor B))

/-- **The par relative to `U`**, `(A^⊥ ⊗ B^⊥)^⊥` (ES2022 Def 5.18, thesis §69.40). -/
def PreBehaviour.parIn (A B : PreBehaviour σ) : PreBehaviour σ :=
  PreBehaviour.orthogonalIn U O
    (PreBehaviour.tensorIn U O (PreBehaviour.orthogonalIn U O A) (PreBehaviour.orthogonalIn U O B))

/-- **The linear implication relative to `U`**, `A^⊥ ⅋ B` (ES2022 Def 5.18, thesis §69.40). -/
def PreBehaviour.limpIn (A B : PreBehaviour σ) : PreBehaviour σ :=
  PreBehaviour.parIn U O (PreBehaviour.orthogonalIn U O A) B

/-- **The empty constellation is a test in `U`**: it lies in `U`, and every member of `U` is
related to it. -/
def PreBehaviour.HasEmptyTest : Prop :=
  U (emptyConstellation σ) ∧ ∀ Ψ, U Ψ → O Ψ (emptyConstellation σ)

variable {U O}

/-- **The orthogonal relative to `U` lies in `U`.** -/
theorem PreBehaviour.orthogonalIn_subset_universe {A : PreBehaviour σ} :
    ∀ Φ, PreBehaviour.orthogonalIn U O A Φ → U Φ :=
  fun _ h => h.1

/-- **With every constellation in the universe, the orthogonal is the printed one.** -/
theorem PreBehaviour.orthogonalIn_univ (A : PreBehaviour σ) :
    PreBehaviour.orthogonalIn (fun _ => True) O A = PreBehaviour.orthogonal O A :=
  funext fun _ => propext ⟨And.right, And.intro trivial⟩

/-- **And so are the behaviours.** -/
theorem PreBehaviour.isBehaviourIn_univ_iff (A : PreBehaviour σ) :
    PreBehaviour.IsBehaviourIn (fun _ => True) O A ↔ PreBehaviour.IsBehaviour O A :=
  ⟨fun ⟨T, _, h⟩ => ⟨T, h.trans (PreBehaviour.orthogonalIn_univ T)⟩,
    fun ⟨T, h⟩ => ⟨T, fun _ _ => trivial, h.trans (PreBehaviour.orthogonalIn_univ T).symm⟩⟩

/-- **The orthogonal relative to `U` reverses inclusion.** -/
theorem PreBehaviour.orthogonalIn_antitone {A B : PreBehaviour σ} (h : ∀ Φ, A Φ → B Φ) :
    ∀ Φ, PreBehaviour.orthogonalIn U O B Φ → PreBehaviour.orthogonalIn U O A Φ :=
  fun Φ hΦ => ⟨hΦ.1, PreBehaviour.orthogonal_antitone h Φ hΦ.2⟩

/-- **A pre-behaviour of `U` lies in its bi-orthogonal relative to `U`**, for a symmetric
relation. -/
theorem PreBehaviour.subset_biorthogonalIn (hO : ∀ Φ Ψ, O Φ Ψ → O Ψ Φ) {A : PreBehaviour σ}
    (hA : ∀ Φ, A Φ → U Φ) :
    ∀ Φ, A Φ → PreBehaviour.orthogonalIn U O (PreBehaviour.orthogonalIn U O A) Φ :=
  fun Φ hΦ => ⟨hA Φ hΦ, fun _ hΨ => hO _ _ (hΨ.2 Φ hΦ)⟩

/-- **`A^⊥⊥⊥ = A^⊥` relative to `U`**, for a pre-behaviour of `U` and a symmetric relation. -/
theorem PreBehaviour.triorthogonalIn (hO : ∀ Φ Ψ, O Φ Ψ → O Ψ Φ) {A : PreBehaviour σ}
    (hA : ∀ Φ, A Φ → U Φ) :
    PreBehaviour.orthogonalIn U O
        (PreBehaviour.orthogonalIn U O (PreBehaviour.orthogonalIn U O A)) =
      PreBehaviour.orthogonalIn U O A :=
  funext fun Φ => propext
    ⟨PreBehaviour.orthogonalIn_antitone (PreBehaviour.subset_biorthogonalIn hO hA) Φ,
      PreBehaviour.subset_biorthogonalIn hO PreBehaviour.orthogonalIn_subset_universe Φ⟩

/-- **ES2022 Prop 5.13 relative to `U`**: a pre-behaviour is a behaviour relative to `U`
exactly when it is its own bi-orthogonal relative to `U`, for a symmetric relation. -/
theorem PreBehaviour.isBehaviourIn_iff (hO : ∀ Φ Ψ, O Φ Ψ → O Ψ Φ) (A : PreBehaviour σ) :
    PreBehaviour.IsBehaviourIn U O A ↔
      A = PreBehaviour.orthogonalIn U O (PreBehaviour.orthogonalIn U O A) := by
  constructor
  · rintro ⟨T, hT, rfl⟩
    exact (PreBehaviour.triorthogonalIn hO hT).symm
  · intro h
    exact ⟨PreBehaviour.orthogonalIn U O A, PreBehaviour.orthogonalIn_subset_universe, h⟩

end Generic

/-! ## The connectives relative to a universe -/

section Connectives

variable {U : PreBehaviour σ} {O : RawConstellation σ → RawConstellation σ → Prop}

/-- **The tensor relative to `U` is a behaviour relative to `U`**: the orthogonal of
`(A ⊙ B)^⊥`, which lies in `U`. -/
theorem PreBehaviour.tensorIn_isBehaviourIn (A B : PreBehaviour σ) :
    PreBehaviour.IsBehaviourIn U O (PreBehaviour.tensorIn U O A B) :=
  ⟨PreBehaviour.orthogonalIn U O (A.pretensor B), PreBehaviour.orthogonalIn_subset_universe,
    rfl⟩

/-- **So is the par.** -/
theorem PreBehaviour.parIn_isBehaviourIn (A B : PreBehaviour σ) :
    PreBehaviour.IsBehaviourIn U O (PreBehaviour.parIn U O A B) :=
  ⟨PreBehaviour.tensorIn U O (PreBehaviour.orthogonalIn U O A) (PreBehaviour.orthogonalIn U O B),
    PreBehaviour.orthogonalIn_subset_universe, rfl⟩

/-- **And the linear implication.** -/
theorem PreBehaviour.limpIn_isBehaviourIn (A B : PreBehaviour σ) :
    PreBehaviour.IsBehaviourIn U O (PreBehaviour.limpIn U O A B) :=
  PreBehaviour.parIn_isBehaviourIn _ _

/-- **The pre-tensor lies in the tensor relative to `U`** when it lies in `U`, for a symmetric
relation. -/
theorem PreBehaviour.pretensor_subset_tensorIn (hO : ∀ Φ Ψ, O Φ Ψ → O Ψ Φ)
    {A B : PreBehaviour σ} (hU : ∀ Φ, A.pretensor B Φ → U Φ) :
    ∀ Φ, A.pretensor B Φ → PreBehaviour.tensorIn U O A B Φ :=
  PreBehaviour.subset_biorthogonalIn hO hU

/-- **ES2022 Prop 5.17(1) relative to `U`: the tensor is commutative**, for a relation that does
not see presentations, as `Φ₁ ⊎ Φ₂` and `Φ₂ ⊎ Φ₁` are equivalent presentations. -/
theorem PreBehaviour.tensorIn_comm (hO : PresentationInvariant O) (A B : PreBehaviour σ) :
    PreBehaviour.tensorIn U O A B = PreBehaviour.tensorIn U O B A := by
  have h : ∀ (A B : PreBehaviour σ) (Ψ : RawConstellation σ),
      PreBehaviour.orthogonalIn U O (A.pretensor B) Ψ →
        PreBehaviour.orthogonalIn U O (B.pretensor A) Ψ := by
    rintro A B Ψ ⟨hU, hΨ⟩
    refine ⟨hU, ?_⟩
    rintro _ ⟨Φ₂, Φ₁, hB, hA, rfl⟩
    exact (hO (RawConstellation.disjointUnion_comm Φ₁ Φ₂) Ψ).mp (hΨ _ ⟨Φ₁, Φ₂, hA, hB, rfl⟩)
  have e : PreBehaviour.orthogonalIn U O (A.pretensor B) =
      PreBehaviour.orthogonalIn U O (B.pretensor A) :=
    funext fun Ψ => propext ⟨h A B Ψ, h B A Ψ⟩
  unfold PreBehaviour.tensorIn
  rw [e]

/-- **With every constellation in the universe, the tensor is the printed one.** -/
theorem PreBehaviour.tensorIn_univ (A B : PreBehaviour σ) :
    PreBehaviour.tensorIn (fun _ => True) O A B = PreBehaviour.tensor O A B := by
  simp only [PreBehaviour.tensorIn, PreBehaviour.tensor, PreBehaviour.orthogonalIn_univ]

/-- **So is the par.** -/
theorem PreBehaviour.parIn_univ (A B : PreBehaviour σ) :
    PreBehaviour.parIn (fun _ => True) O A B = PreBehaviour.par O A B := by
  simp only [PreBehaviour.parIn, PreBehaviour.par, PreBehaviour.tensorIn_univ,
    PreBehaviour.orthogonalIn_univ]

/-- **And the linear implication.** -/
theorem PreBehaviour.limpIn_univ (A B : PreBehaviour σ) :
    PreBehaviour.limpIn (fun _ => True) O A B = PreBehaviour.limp O A B := by
  simp only [PreBehaviour.limpIn, PreBehaviour.limp, PreBehaviour.parIn_univ,
    PreBehaviour.orthogonalIn_univ]

end Connectives

/-! ## Lemmas 6.5 and 6.6 relative to a universe -/

section Lemmas

variable {U : PreBehaviour σ} {O : RawConstellation σ → RawConstellation σ → Prop}

/-- **ES2022 Lemma 6.5 and thesis §70.15 relative to `U`**: when the empty constellation is a
test in `U`, it is in the orthogonal relative to `U` of every pre-behaviour of `U`, which so is
not empty. -/
theorem PreBehaviour.lemma6_5_in (hE : PreBehaviour.HasEmptyTest U O) {A : PreBehaviour σ}
    (hA : ∀ Φ, A Φ → U Φ) : PreBehaviour.orthogonalIn U O A (emptyConstellation σ) :=
  ⟨hE.1, fun Ψ hΨ => hE.2 Ψ (hA Ψ hΨ)⟩

/-- **Every behaviour relative to `U` contains the empty constellation**, when it is a test in
`U`: its tests lie in `U`. -/
theorem PreBehaviour.empty_mem_of_isBehaviourIn (hE : PreBehaviour.HasEmptyTest U O)
    {A : PreBehaviour σ} (hA : PreBehaviour.IsBehaviourIn U O A) : A (emptyConstellation σ) := by
  obtain ⟨T, hT, rfl⟩ := hA
  exact PreBehaviour.lemma6_5_in hE hT

/-- **ES2022 Lemma 6.6 and thesis §70.16 relative to `U`**, by construction: a member of a
behaviour relative to `U` lies in `U`. -/
theorem PreBehaviour.lemma6_6_in {A : PreBehaviour σ} (hA : PreBehaviour.IsBehaviourIn U O A)
    {Φ : RawConstellation σ} (hΦ : A Φ) : U Φ := by
  obtain ⟨T, -, rfl⟩ := hA
  exact hΦ.1

/-- **A test cannot absorb the divergence of a union**: when the empty constellation is a test
in `U`, for a relation that does not see presentations and `B` in `U`, a member `Φf` of
`(A ⊙ B^⊥U)^⊥U` is related to each member `Φa` of `A` as `O Φa Φf`. The test `∅ ∈ B^⊥U` gives
`O (Φa ⊎ ∅) Φf`, and `Φa ⊎ ∅` presents `Φa`. -/
theorem PreBehaviour.orthogonal_of_mem_orthogonalIn_pretensor (hE : PreBehaviour.HasEmptyTest U O)
    (hO : PresentationInvariant O) {A B : PreBehaviour σ} (hB : ∀ Φ, B Φ → U Φ)
    {Φf Φa : RawConstellation σ}
    (hf : PreBehaviour.orthogonalIn U O (A.pretensor (PreBehaviour.orthogonalIn U O B)) Φf)
    (ha : A Φa) : O Φa Φf :=
  (hO (RawConstellation.disjointUnion_empty_right Φa) Φf).mp
    (hf.2 _ ⟨Φa, _, ha, PreBehaviour.lemma6_5_in hE hB, rfl⟩)

end Lemmas

/-! ## `⊥^fin` relative to the normalising constellations -/

section Normalising

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
  (S : Bool → Nat → Prop)

/-- **The normalising constellations, on sets of entries**: those whose execution for `S` has
finitely many entries (ES2022 Def 2.27's set), on the ray-injective execution under `hMGU`. -/
def NormalisingEntries : PreBehaviour σ :=
  fun Φ => FiniteEntries (rayInjectiveExecutionEntries hMGU Φ S)

/-- **The normalising constellations, counting classes**: those with finitely many correct
saturated classes for `S` (ES2022 Def 3.8's `|CSatDiags(Φ)| < ∞`, thesis §69.4's reading). -/
def NormalisingClasses : PreBehaviour σ :=
  fun Φ => Φ.FiniteClasses S

/-- **The empty constellation has no correct saturated class**: a diagram has a vertex, which
is labelled by a star. -/
theorem not_class_empty
    (d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw (emptyConstellation σ)) S) : False :=
  not_occurs_empty σ _ (d.onRaw.presentation.map.vertexDefined ⟨0, d.onRaw.connected.1⟩)

/-- **The empty constellation normalises, counting classes**: it has none. -/
theorem normalisingClasses_empty : NormalisingClasses S (emptyConstellation σ) :=
  ⟨[], fun d => (not_class_empty S d).elim⟩

/-- **And on sets of entries.** -/
theorem normalisingEntries_empty : NormalisingEntries hMGU S (emptyConstellation σ) :=
  finiteEntries_of_finiteClasses hMGU (normalisingClasses_empty S)

/-- **`Ψ ⊥^fin ∅` on sets of entries exactly when `Ψ` normalises**: `Ψ ⊎ ∅` presents `Ψ`, with
the same entries. -/
theorem orthogonalFin_empty_iff (Ψ : RawConstellation σ) :
    OrthogonalFin hMGU S Ψ (emptyConstellation σ) ↔ NormalisingEntries hMGU S Ψ := by
  unfold OrthogonalFin NormalisingEntries
  rw [rayInjectiveExecutionEntries_presentationEquiv hMGU
    (RawConstellation.disjointUnion_empty_right Ψ)]

/-- **`Ψ ⊥^fin ∅` counting classes exactly when `Ψ` normalises**: the classes of `Ψ ⊎ ∅` and of
`Ψ` correspond. -/
theorem orthogonalFinClasses_empty_iff (Ψ : RawConstellation σ) :
    OrthogonalFinClasses S Ψ (emptyConstellation σ) ↔ NormalisingClasses S Ψ :=
  ⟨RawConstellation.FiniteClasses.of_presentationEquiv
      (RawConstellation.disjointUnion_empty_right Ψ),
    RawConstellation.FiniteClasses.of_presentationEquiv
      (RawConstellation.disjointUnion_empty_right Ψ).symm⟩

/-- **The empty constellation is a test for `⊥^fin` among the normalising constellations**, on
sets of entries. -/
theorem hasEmptyTest_normalisingEntries :
    PreBehaviour.HasEmptyTest (NormalisingEntries hMGU S) (OrthogonalFin hMGU S) :=
  ⟨normalisingEntries_empty hMGU S, fun Ψ => (orthogonalFin_empty_iff hMGU S Ψ).mpr⟩

/-- **And counting classes.** -/
theorem hasEmptyTest_normalisingClasses :
    PreBehaviour.HasEmptyTest (NormalisingClasses (σ := σ) S) (OrthogonalFinClasses S) :=
  ⟨normalisingClasses_empty S, fun Ψ => (orthogonalFinClasses_empty_iff S Ψ).mpr⟩

variable {S} {A : PreBehaviour σ}

/-- **ES2022 Lemma 6.5 and thesis §70.15 for `⊥^fin` on sets of entries, relative to the
normalising constellations**: the empty constellation is in the orthogonal of every
pre-behaviour of normalising constellations, which so is not empty. -/
theorem lemma6_5_normalisingEntries (hA : ∀ Φ, A Φ → NormalisingEntries hMGU S Φ) :
    PreBehaviour.orthogonalIn (NormalisingEntries hMGU S) (OrthogonalFin hMGU S) A
      (emptyConstellation σ) :=
  PreBehaviour.lemma6_5_in (hasEmptyTest_normalisingEntries hMGU S) hA

/-- **ES2022 Lemma 6.5 and thesis §70.15 for `⊥^fin` counting classes, relative to the
normalising constellations.** -/
theorem lemma6_5_normalisingClasses (hA : ∀ Φ, A Φ → NormalisingClasses S Φ) :
    PreBehaviour.orthogonalIn (NormalisingClasses S) (OrthogonalFinClasses S) A
      (emptyConstellation σ) :=
  PreBehaviour.lemma6_5_in (hasEmptyTest_normalisingClasses S) hA

/-- **Every behaviour for `⊥^fin` on sets of entries relative to the normalising constellations
contains the empty constellation.** -/
theorem empty_mem_normalisingEntries
    (hA : PreBehaviour.IsBehaviourIn (NormalisingEntries hMGU S) (OrthogonalFin hMGU S) A) :
    A (emptyConstellation σ) :=
  PreBehaviour.empty_mem_of_isBehaviourIn (hasEmptyTest_normalisingEntries hMGU S) hA

/-- **And counting classes.** -/
theorem empty_mem_normalisingClasses
    (hA : PreBehaviour.IsBehaviourIn (NormalisingClasses S) (OrthogonalFinClasses S) A) :
    A (emptyConstellation σ) :=
  PreBehaviour.empty_mem_of_isBehaviourIn (hasEmptyTest_normalisingClasses S) hA

/-- **ES2022 Lemma 6.6 and thesis §70.16 for `⊥^fin` on sets of entries, relative to the
normalising constellations**: the execution of a member of a behaviour relative to them has
finitely many entries. -/
theorem lemma6_6_normalisingEntries
    (hA : PreBehaviour.IsBehaviourIn (NormalisingEntries hMGU S) (OrthogonalFin hMGU S) A)
    {Φ : RawConstellation σ} (hΦ : A Φ) : FiniteEntries (rayInjectiveExecutionEntries hMGU Φ S) :=
  PreBehaviour.lemma6_6_in hA hΦ

/-- **ES2022 Lemma 6.6 and thesis §70.16 for `⊥^fin` counting classes, relative to the
normalising constellations**: a member of a behaviour relative to them has finitely many
correct saturated classes. -/
theorem lemma6_6_normalisingClasses
    (hA : PreBehaviour.IsBehaviourIn (NormalisingClasses S) (OrthogonalFinClasses S) A)
    {Φ : RawConstellation σ} (hΦ : A Φ) : Φ.FiniteClasses S :=
  PreBehaviour.lemma6_6_in hA hΦ

/-- **No test absorbs a divergence, for `⊥^fin` on sets of entries relative to the normalising
constellations**: for `B` of normalising constellations, if `Φf ∈ (A ⊙ B^⊥𝒰)^⊥𝒰` and `Φa ∈ A`,
then `Ex(Φa ⊎ Φf)` has finitely many entries. -/
theorem orthogonalFin_of_mem_orthogonalIn_pretensor {B : PreBehaviour σ}
    (hB : ∀ Φ, B Φ → NormalisingEntries hMGU S Φ) {Φf Φa : RawConstellation σ}
    (hf : PreBehaviour.orthogonalIn (NormalisingEntries hMGU S) (OrthogonalFin hMGU S)
      (A.pretensor
        (PreBehaviour.orthogonalIn (NormalisingEntries hMGU S) (OrthogonalFin hMGU S) B)) Φf)
    (ha : A Φa) : OrthogonalFin hMGU S Φa Φf :=
  PreBehaviour.orthogonal_of_mem_orthogonalIn_pretensor (hasEmptyTest_normalisingEntries hMGU S)
    (presentationInvariant_orthogonalFin hMGU S) hB hf ha

/-- **And counting classes**: then `Φa ⊎ Φf` has finitely many correct saturated classes. -/
theorem orthogonalFinClasses_of_mem_orthogonalIn_pretensor {B : PreBehaviour σ}
    (hB : ∀ Φ, B Φ → NormalisingClasses S Φ) {Φf Φa : RawConstellation σ}
    (hf : PreBehaviour.orthogonalIn (NormalisingClasses S) (OrthogonalFinClasses S)
      (A.pretensor (PreBehaviour.orthogonalIn (NormalisingClasses S) (OrthogonalFinClasses S) B))
        Φf)
    (ha : A Φa) : OrthogonalFinClasses S Φa Φf :=
  PreBehaviour.orthogonal_of_mem_orthogonalIn_pretensor (hasEmptyTest_normalisingClasses S)
    (presentationInvariant_orthogonalFinClasses S) hB hf ha

end Normalising

end TranscendentalSyntax.SourceStellar
