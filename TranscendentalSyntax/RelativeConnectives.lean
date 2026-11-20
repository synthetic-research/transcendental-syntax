import TranscendentalSyntax.RelativeBehaviours

/-!
# The multiplicative connectives relative to a universe

Step 2 of #58's plan for C3: ES2022 Prop 5.23, the associativity of the tensor (Prop 5.17(2))
and Lemma 6.4, relative to a universe `U`, for the orthogonals, behaviours and connectives of
`RelativeBehaviours` (#287, step 1), with an instance for `⊥^fin` relative to the normalising
constellations `𝒰_SN`. They are conditional theorems (evidence label 5 of #58) in a proposed
repair (label 6), not results about the sources' semantics.

**The setting.** `U` is the pole of the relation `O` (`PreBehaviour.IsPole`): `O` is symmetric
and does not see presentations; it depends on the union only, `O (X ⊎ Y) Z ↔ O X (Y ⊎ Z)`,
which does not follow from the other two; the empty constellation is a test in `U`
(`PreBehaviour.HasEmptyTest`); and `U` holds what is related to `∅`. Together they say that
`O X Y` holds exactly when `X ⊎ Y` lies in `U` (`PreBehaviour.IsPole.iff`, and conversely
`PreBehaviour.IsPole.of_iff`), as for the pole of ES2022 §5.3, which that section takes after
execution. For `⊥^fin` and `𝒰_SN` this holds by definition, on sets of entries and counting
classes (`isPole_normalisingEntries`, `isPole_normalisingClasses`): ES2022 Def 5.1's
`Φ₁ ⊥^fin Φ₂` asks that `Φ₁ ⊎ Φ₂` normalise.

**The predicate** (`SeesExecution O ex X Ψ`, `Ψ` sees `X` and its execution alike):
`O X Ψ ↔ O (ex X) Ψ`, for an execution `ex` of constellations, Lemma 5.2's conclusion for one
pair. For `⊥^fin` on sets of entries it follows from Lemma 5.2's identity
`Ex(Ex(X) ⊎ Ψ) = Ex(X ⊎ Ψ)` (`seesExecution_of_entries`). With union invariance, the adjunction
(ES2022 Cor 5.22, thesis §69.46) is the predicate for `X = Φf ⊎ Φa`
(`SeesExecution.adjunction`). ES2022's Lemma 5.2, Cor 5.22 and Prop 5.23 assume it through
Def 3.15's condition on shared variables, and as printed it fails (#194, #282, #283). #284 gives
a sufficient condition, a recolouring that splits the links, with H1′ and H2
(`ExecutionAdjunction`); step 3 of the plan asks when it holds for located behaviours. Here it
is an explicit hypothesis, for the pairs that a proof uses, and only Prop 5.23 uses it.

**The pre-tensors must lie in `U`.** `RelativeBehaviours`' connectives are total, but `𝒰_SN`
is not closed under `⊎`: two normalising constellations can diverge together. For a pre-tensor
that leaves `U`, `W ⊆ W^⊥⊥U` and the tri-orthogonal law can fail, and the tensor relative to
`𝒰_SN` can be all of `𝒰_SN` (`RelativeConnectivesExamples`, `Calibration`). So every result
below that uses a pre-tensor in `U` takes it as a hypothesis. For `⊥^fin`, `PreBehaviour.Disjoint`
gives it for pre-behaviours of normalising constellations, as ES2022 Lemma 3.14
(`ExecutionUnion`) executes each side of such a union (`pretensor_normalisingEntries`,
`pretensor_normalisingClasses`). That is #285's no-link-across surrogate for ES2022 Def 5.14,
strictly stronger than the printed condition on shared variables (Def 3.15): `[+c]` and `[−c]`
share no variable, yet they are linked. The sources define the connectives for disjoint
behaviours only (Defs 5.15–5.16).

- **Currying** (`PreBehaviour.IsPole.mem_orthogonalIn_pretensor_iff`): when `Y` has a member
  that presents `∅`, `Θ ∈ (X ⊙ Y)^⊥U` exactly when `Θ ∈ U` and `Θ ⊎ x ∈ Y^⊥U` for every
  `x ∈ X`. It is the adjunction before execution, and needs no instance of Lemma 5.2.
- **ES2022 Lemma 5.12 relative to `U`** (`PreBehaviour.lemma5_12_in`): if every test of a
  behaviour `B` relative to `U` sees `X` and `ex X` alike, `X ∈ B` exactly when `ex X ∈ B`. The
  test `∅` handles membership in `U`.
- **ES2022 Prop 5.23 relative to `U`** (`PreBehaviour.IsPole.prop5_23_in`, and the thesis's
  form without `Φf ⊥ Φa`, §69.48, `PreBehaviour.IsPole.prop5_23_thesis_in`; the two agree): for
  behaviours `A` and `B` relative to `U` whose pre-tensor `A ⊙ B^⊥U` lies in `U`, when every
  test of `B` sees each `Φf ⊎ Φa` (`Φf ∈ U`, `Φa ∈ A`) and its execution alike, `Φf ∈ A ⊸ B`
  exactly when `Φf ∈ U` and, for every `Φa ∈ A`, `O Φf Φa` and `ex (Φf ⊎ Φa) ∈ B`. Membership in
  `U` comes from the test `∅ ∈ B^⊥U`. The pre-tensor hypothesis cannot be dropped: `∅` is in
  every behaviour relative to `U`, `A ⊸ B` among them, so under the predicate Prop 5.23 puts
  the pre-tensor in `U` (`PreBehaviour.IsPole.pretensor_subset_of_prop5_23`); for behaviours
  that is `A ⊆ B` (`PreBehaviour.IsPole.pretensor_orthogonalIn_subset_iff`). Without it,
  `(A ⊙ B^⊥U)^⊥U` is still the set of functions from `A` to `B` before execution
  (`PreBehaviour.IsPole.mem_orthogonalIn_pretensor_orthogonalIn_iff`), and it lies in
  `A ⊸ B`, its tri-orthogonal (`PreBehaviour.IsPole.orthogonalIn_pretensor_subset_limpIn`);
  with it the two are equal (`PreBehaviour.IsPole.limpIn_eq_orthogonalIn_pretensor`). ES2022
  asks `A` and `B` to be disjoint, but the tensor in `A ⊸ B = (A ⊗ B^⊥)^⊥` pairs `A` with
  `B^⊥`, and the instance asks `A` and `B^⊥` to be disjoint (`prop5_23_normalisingEntries`).
- **Moving an inner closure out** (`PreBehaviour.IsPole.orthogonalIn_pretensor_biorthogonalIn`,
  and mirrored, `PreBehaviour.IsPole.orthogonalIn_biorthogonalIn_pretensor`):
  `(X ⊙ W^⊥⊥U)^⊥U = (X ⊙ W)^⊥U` when `W` lies in `U` and has a member that presents `∅`; one
  inclusion needs only the member
  (`PreBehaviour.IsPole.orthogonalIn_pretensor_subset_biorthogonalIn`). No instance of
  Lemma 5.2 is used: by currying, `Φ ⊎ x` itself is the test, where `BehaviourConnectives`
  expects a use of the adjunction (by hand).
- **ES2022 Prop 5.17(2) and thesis §69.38(2) relative to `U`**
  (`PreBehaviour.IsPole.tensorIn_assoc`): the tensor is associative for behaviours `A`, `B` and
  `C` relative to `U` whose pre-tensors `A ⊙ B` and `B ⊙ C` lie in `U`, with no instance of
  Lemma 5.2: the inner closures move out, and the pre-tensors agree up to presentation
  (`PreBehaviour.orthogonalIn_pretensor_assoc`). Without the hypotheses, associativity can fail
  for a pole (by hand, not in Lean): for four stars `s₀`, …, `s₃`, let `U` hold the
  constellations of pairwise distinct stars among them that do not contain `s₀` and `s₂`
  without `s₁`. Up to presentation, `A = {∅, s₂}`, `B = {∅, s₀}` and `C = {∅, s₁}` are
  behaviours relative to `U`. `B ⊗ C` contains `s₂`, and no union with `s₂ ⊎ s₂` lies in `U`, so
  `A ⊗ (B ⊗ C)` is `U`, while `(A ⊗ B) ⊗ C` does not contain `s₃`. There `A ⊙ B` contains
  `s₀ ⊎ s₂`, outside `U`.
- **Without an empty test** (`PreBehaviour.orthogonalIn_pretensor_biorthogonalIn_of_nonempty`,
  `PreBehaviour.tensorIn_assoc_of_nonempty`, #58's C3 MLL-laws study): for a relation that is not
  a pole, the inner closure moves out when `W` is nonempty and the relation's related pairs have
  their sub-unions in `U`, and the tensor is associative for nonempty pre-tensors `A ⊙ B` and
  `B ⊙ C` in `U`. Nonemptiness and sub-union closure take the place of the empty test.
- **ES2022 Lemma 6.4 and thesis §70.14, abstract, relative to `U`**
  (`PreBehaviour.IsPole.lemma6_4_in`): `(C ⊸ A) ⊗ (D ⊸ B) ⊆ (C ⊗ D) ⊸ (A ⊗ B)` for behaviours
  relative to `U` whose pre-tensors `C ⊙ A^⊥U`, `D ⊙ B^⊥U` and `A ⊙ B` lie in `U`, with no
  instance of Lemma 5.2. The first two make `C ⊸ A` and `D ⊸ B` sets of functions before
  execution, so a test `(Φc ⊎ Φd) ⊎ χ` of the right side, rearranged, meets
  `(Φ₁ ⊎ Φc) ⊎ (Φ₂ ⊎ Φd)`, which the third puts in `A ⊗ B`. The printed form
  `(G ⅋ A) ⊗ (D ⅋ B) ⊆ (G ⅋ D) ⅋ (A ⊗ B)` follows by unfolding the definitions
  (`PreBehaviour.IsPole.lemma6_4_par_in`), with `⅋` bracketed to the left where ES2022 writes
  `⊢Γ ⅋ ⊢Δ ⅋ (A ⊗ B)`. Without the hypotheses, Lemma 6.4 fails as soon as two members of `U` are
  not related (`PreBehaviour.IsPole.not_lemma6_4_in`), as in `𝒰_SN`, in both readings
  (`RelativeConnectivesExamples`).

**For `⊥^fin` relative to `𝒰_SN`**: Prop 5.23 on sets of entries, for behaviours with `A` and
`B^⊥` disjoint and under Lemma 5.2's identity for the pairs `(Φf ⊎ Φa, Φb)`
(`prop5_23_normalisingEntries`; the identity gives the predicate for `⊥^fin`,
`seesExecution_of_entries`, and for `⊥^1`, `seesExecution_one_of_entries`), and the associativity of the tensor for behaviours with `A`, `B`
and `B`, `C` disjoint, on sets of entries and counting classes
(`tensorIn_assoc_normalisingEntries`, `tensorIn_assoc_normalisingClasses`). Lemma 6.4 applies
through `isPole_normalisingEntries` and `isPole_normalisingClasses`.

Scope: the generic results hold for any pole; the instances are for `⊥^fin` on the library's
ray-injective execution, those on sets of entries under `hMGU`. Prop 5.23's instance is on sets
of entries only: counting classes, ES2022 Lemma 3.17, from which the sources derive Lemma 5.2,
fails even under H1′ and H2 (`Calibration.MultiplicityCounterexample`). Associativity and
Lemma 6.4 use no instance of Lemma 5.2, so they hold in both readings. Not treated: whether the
predicate and the disjointness hold for the located behaviours of ES2022 Def 6.1 (step 3); the
interpretation of formulas and Thm 6.7 (step 4); `⊥^1`, whose pole, the constellations with one
entry, does not contain `∅`, and `⊥^R`; the units (ES2022 §5.3).
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature}

/-! ## Rearranging unions -/

namespace RawConstellation

variable (a b c d : RawConstellation σ)

/-- `(a ⊎ b) ⊎ c` presents `b ⊎ (c ⊎ a)`. -/
private noncomputable def curryEquiv :
    ((a.disjointUnion b).disjointUnion c).PresentationEquiv (b.disjointUnion (c.disjointUnion a)) :=
  (disjointUnion_comm (a.disjointUnion b) c).trans
    ((disjointUnion_assoc c a b).symm.trans (disjointUnion_comm (c.disjointUnion a) b))

/-- `(a ⊎ b) ⊎ (c ⊎ d)` presents `(a ⊎ c) ⊎ (b ⊎ d)`. -/
private noncomputable def interchangeEquiv :
    ((a.disjointUnion b).disjointUnion (c.disjointUnion d)).PresentationEquiv
      ((a.disjointUnion c).disjointUnion (b.disjointUnion d)) :=
  (disjointUnion_assoc a b (c.disjointUnion d)).trans
    (((PresentationEquiv.refl a).disjointUnion
      ((disjointUnion_assoc b c d).symm.trans
        (((disjointUnion_comm b c).disjointUnion (PresentationEquiv.refl d)).trans
          (disjointUnion_assoc c b d)))).trans
      (disjointUnion_assoc a c (b.disjointUnion d)).symm)

end RawConstellation

/-! ## A pole, and Lemma 5.2 for one pair -/

section Pole

/-- **`U` is the pole of `O`**: `O` is symmetric, does not see presentations and depends on the
union of its arguments only; the empty constellation is a test in `U`; and `U` holds exactly the
constellations related to `∅`. Together, `O X Y` holds exactly when `X ⊎ Y` lies in `U`
(`PreBehaviour.IsPole.iff`), as for the pole `‚` of ES2022 §5.3, which is taken after
execution: `Φ ⊥ Φ′` exactly when `Ex(Φ ⊎ Φ′) ∈ ‚`. -/
structure PreBehaviour.IsPole (U : PreBehaviour σ)
    (O : RawConstellation σ → RawConstellation σ → Prop) : Prop where
  /-- `O` is symmetric. -/
  symm : ∀ Φ Ψ, O Φ Ψ → O Ψ Φ
  /-- `O` does not see presentations. -/
  presentationInvariant : PresentationInvariant O
  /-- `O` depends on the union only: `O (X ⊎ Y) Z ↔ O X (Y ⊎ Z)`. -/
  union : ∀ X Y Z, O (X.disjointUnion Y) Z ↔ O X (Y.disjointUnion Z)
  /-- The empty constellation is a test in `U`. -/
  hasEmptyTest : PreBehaviour.HasEmptyTest U O
  /-- `U` holds what is related to `∅`. -/
  universe_of_empty : ∀ Y, O Y (emptyConstellation σ) → U Y

/-- **Lemma 5.2's conclusion for one pair**, `Ψ` sees `X` and its execution alike:
`O X Ψ ↔ O (ex X) Ψ`, for an execution `ex` of constellations. -/
def SeesExecution (O : RawConstellation σ → RawConstellation σ → Prop)
    (ex : RawConstellation σ → RawConstellation σ) (X Ψ : RawConstellation σ) : Prop :=
  O X Ψ ↔ O (ex X) Ψ

variable {U : PreBehaviour σ} {O : RawConstellation σ → RawConstellation σ → Prop}

/-- **The adjunction (ES2022 Cor 5.22, thesis §69.46) is the predicate for `X = Φf ⊎ Φa`, with
union invariance**: then `O Φf (Φa ⊎ Φb)` holds exactly when `O (ex (Φf ⊎ Φa)) Φb` does. -/
theorem SeesExecution.adjunction
    (hunion : ∀ X Y Z, O (X.disjointUnion Y) Z ↔ O X (Y.disjointUnion Z))
    {ex : RawConstellation σ → RawConstellation σ} {Φf Φa Φb : RawConstellation σ}
    (h : SeesExecution O ex (Φf.disjointUnion Φa) Φb) :
    O Φf (Φa.disjointUnion Φb) ↔ O (ex (Φf.disjointUnion Φa)) Φb :=
  (hunion Φf Φa Φb).symm.trans h

namespace PreBehaviour.IsPole

variable (hP : PreBehaviour.IsPole U O)
include hP

/-- **`U` holds exactly what is related to `∅`.** -/
theorem mem_iff (Y : RawConstellation σ) : U Y ↔ O Y (emptyConstellation σ) :=
  ⟨hP.hasEmptyTest.2 Y, hP.universe_of_empty Y⟩

/-- **The universe does not see presentations.** -/
theorem congr {X Y : RawConstellation σ} (e : X.PresentationEquiv Y) : U X ↔ U Y :=
  (hP.mem_iff X).trans ((hP.presentationInvariant e _).trans (hP.mem_iff Y).symm)

/-- **`O X Y` holds exactly when `X ⊎ Y` lies in `U`.** -/
theorem iff (X Y : RawConstellation σ) : O X Y ↔ U (X.disjointUnion Y) := by
  have h2 : O X Y ↔ O X (Y.disjointUnion (emptyConstellation σ)) :=
    ⟨fun h => hP.symm _ _ ((hP.presentationInvariant
        (RawConstellation.disjointUnion_empty_right Y).symm X).mp (hP.symm _ _ h)),
      fun h => hP.symm _ _ ((hP.presentationInvariant
        (RawConstellation.disjointUnion_empty_right Y) X).mp (hP.symm _ _ h))⟩
  exact h2.trans ((hP.union X Y _).symm.trans (hP.mem_iff _).symm)

/-- **`O` depends on the union only, up to presentation.** -/
theorem rel_congr {X Y X' Y' : RawConstellation σ}
    (e : (X.disjointUnion Y).PresentationEquiv (X'.disjointUnion Y')) : O X Y ↔ O X' Y' :=
  (hP.iff X Y).trans ((hP.congr e).trans (hP.iff X' Y').symm)

/-- **An orthogonal relative to `U` does not see presentations.** -/
theorem orthogonalIn_congr {T : PreBehaviour σ} {X Y : RawConstellation σ}
    (e : X.PresentationEquiv Y) :
    PreBehaviour.orthogonalIn U O T X ↔ PreBehaviour.orthogonalIn U O T Y :=
  ⟨fun h => ⟨(hP.congr e).mp h.1, fun Ψ hΨ =>
      (hP.rel_congr ((RawConstellation.PresentationEquiv.refl Ψ).disjointUnion e)).mp (h.2 Ψ hΨ)⟩,
    fun h => ⟨(hP.congr e).mpr h.1, fun Ψ hΨ =>
      (hP.rel_congr ((RawConstellation.PresentationEquiv.refl Ψ).disjointUnion e.symm)).mp
        (h.2 Ψ hΨ)⟩⟩

end PreBehaviour.IsPole

/-- **A pole from the union**: if `U` does not see presentations, holds `∅`, and `O X Y` holds
exactly when `X ⊎ Y` lies in `U`, then `U` is the pole of `O`. -/
theorem PreBehaviour.IsPole.of_iff
    (hU : ∀ {X Y : RawConstellation σ}, X.PresentationEquiv Y → (U X ↔ U Y))
    (h0 : U (emptyConstellation σ)) (hO : ∀ X Y, O X Y ↔ U (X.disjointUnion Y)) :
    PreBehaviour.IsPole U O where
  symm Φ Ψ h := (hO Ψ Φ).mpr ((hU (RawConstellation.disjointUnion_comm Φ Ψ)).mp ((hO Φ Ψ).mp h))
  presentationInvariant e Ψ := (hO _ Ψ).trans
    ((hU (e.disjointUnion (RawConstellation.PresentationEquiv.refl Ψ))).trans (hO _ Ψ).symm)
  union X Y Z := (hO _ Z).trans ((hU (RawConstellation.disjointUnion_assoc X Y Z)).trans
    (hO X _).symm)
  hasEmptyTest := ⟨h0, fun Ψ hΨ =>
    (hO Ψ _).mpr ((hU (RawConstellation.disjointUnion_empty_right Ψ)).mpr hΨ)⟩
  universe_of_empty Y h := (hU (RawConstellation.disjointUnion_empty_right Y)).mp ((hO Y _).mp h)

end Pole

/-! ## Currying, and Lemma 5.12 relative to a universe -/

section Currying

variable {U : PreBehaviour σ} {O : RawConstellation σ → RawConstellation σ → Prop}
  (hP : PreBehaviour.IsPole U O)
include hP

/-- **A member of a pre-behaviour `A` that lies in `U` lies in `A^⊥⊥U`.** -/
theorem PreBehaviour.IsPole.mem_biorthogonalIn {A : PreBehaviour σ} {Φ : RawConstellation σ}
    (hA : A Φ) (hU : U Φ) :
    PreBehaviour.orthogonalIn U O (PreBehaviour.orthogonalIn U O A) Φ :=
  ⟨hU, fun _ hΨ => hP.symm _ _ (hΨ.2 Φ hA)⟩

/-- **Currying** (the adjunction before execution): when `Y` has a member that presents `∅`,
`Θ` is in `(X ⊙ Y)^⊥U` exactly when it lies in `U` and `Θ ⊎ x` is in `Y^⊥U` for every member
`x` of `X`. `O (x ⊎ y) Θ` and `O y (Θ ⊎ x)` hold together, as both say that the union of the
three lies in `U`. -/
theorem PreBehaviour.IsPole.mem_orthogonalIn_pretensor_iff {X Y : PreBehaviour σ}
    (hY : ∃ y₀, Y y₀ ∧ y₀.PresentationEquivalent (emptyConstellation σ))
    (Θ : RawConstellation σ) :
    PreBehaviour.orthogonalIn U O (X.pretensor Y) Θ ↔
      U Θ ∧ ∀ x, X x → PreBehaviour.orthogonalIn U O Y (Θ.disjointUnion x) := by
  constructor
  · rintro ⟨hΘ, h⟩
    refine ⟨hΘ, fun x hx => ⟨?_, fun y hy => ?_⟩⟩
    · obtain ⟨y₀, hy₀, ⟨e₀⟩⟩ := hY
      exact (hP.congr ((RawConstellation.curryEquiv x y₀ Θ).trans
        ((e₀.disjointUnion (RawConstellation.PresentationEquiv.refl _)).trans
          (RawConstellation.disjointUnion_empty_left _)))).mp
        ((hP.iff _ _).mp (h _ ⟨x, y₀, hx, hy₀, rfl⟩))
    · exact (hP.rel_congr (RawConstellation.curryEquiv x y Θ)).mp (h _ ⟨x, y, hx, hy, rfl⟩)
  · rintro ⟨hΘ, h⟩
    refine ⟨hΘ, ?_⟩
    rintro _ ⟨x, y, hx, hy, rfl⟩
    exact (hP.rel_congr (RawConstellation.curryEquiv x y Θ)).mpr ((h x hx).2 y hy)

/-- **ES2022 Lemma 5.12 and thesis §69.31 relative to `U`, for one constellation**: if every
test of a behaviour `B` relative to `U` sees `X` and its execution alike, `X` is in `B` exactly
when `ex X` is. The test `∅` handles membership in `U`. -/
theorem PreBehaviour.lemma5_12_in {B : PreBehaviour σ} (hB : PreBehaviour.IsBehaviourIn U O B)
    {ex : RawConstellation σ → RawConstellation σ} {X : RawConstellation σ}
    (h : ∀ Ψ, PreBehaviour.orthogonalIn U O B Ψ → SeesExecution O ex X Ψ) :
    B X ↔ B (ex X) := by
  have hBU : ∀ Φ, B Φ → U Φ := fun _ hΦ => PreBehaviour.lemma6_6_in hB hΦ
  rw [(PreBehaviour.isBehaviourIn_iff hP.symm B).mp hB]
  have h0 := h _ (PreBehaviour.lemma6_5_in hP.hasEmptyTest hBU)
  constructor
  · rintro ⟨hX, hXB⟩
    exact ⟨(hP.mem_iff _).mpr (h0.mp ((hP.mem_iff X).mp hX)), fun Ψ hΨ =>
      hP.symm _ _ ((h Ψ hΨ).mp (hP.symm _ _ (hXB Ψ hΨ)))⟩
  · rintro ⟨hX, hXB⟩
    exact ⟨(hP.mem_iff X).mpr (h0.mpr ((hP.mem_iff _).mp hX)), fun Ψ hΨ =>
      hP.symm _ _ ((h Ψ hΨ).mpr (hP.symm _ _ (hXB Ψ hΨ)))⟩

end Currying

/-! ## ES2022 Prop 5.23 relative to a universe -/

section Limp

variable {U : PreBehaviour σ} {O : RawConstellation σ → RawConstellation σ → Prop}
  (hP : PreBehaviour.IsPole U O) {A B : PreBehaviour σ}
include hP

/-- **The pre-limp `(A ⊙ B^⊥U)^⊥U` is the set of functions from `A` to `B`, before
execution**: for a behaviour `B` relative to `U`, `Φf` is in it exactly when it lies in `U` and
`Φf ⊎ Φa` is in `B` for every member `Φa` of `A`. -/
theorem PreBehaviour.IsPole.mem_orthogonalIn_pretensor_orthogonalIn_iff
    (hB : PreBehaviour.IsBehaviourIn U O B) (Φf : RawConstellation σ) :
    PreBehaviour.orthogonalIn U O (A.pretensor (PreBehaviour.orthogonalIn U O B)) Φf ↔
      U Φf ∧ ∀ Φa, A Φa → B (Φf.disjointUnion Φa) := by
  have hBU : ∀ Φ, B Φ → U Φ := fun _ hΦ => PreBehaviour.lemma6_6_in hB hΦ
  rw [hP.mem_orthogonalIn_pretensor_iff ⟨_, PreBehaviour.lemma6_5_in hP.hasEmptyTest hBU,
    ⟨RawConstellation.PresentationEquiv.refl _⟩⟩,
    ← (PreBehaviour.isBehaviourIn_iff hP.symm B).mp hB]

/-- **The pre-limp lies in the linear implication relative to `U`**, for a behaviour `A`
relative to `U`: `limpIn U O A B` is the tri-orthogonal of `A ⊙ B^⊥U`. -/
theorem PreBehaviour.IsPole.orthogonalIn_pretensor_subset_limpIn
    (hA : PreBehaviour.IsBehaviourIn U O A) :
    ∀ Φ, PreBehaviour.orthogonalIn U O (A.pretensor (PreBehaviour.orthogonalIn U O B)) Φ →
      PreBehaviour.limpIn U O A B Φ := by
  intro Φ hΦ
  unfold PreBehaviour.limpIn PreBehaviour.parIn PreBehaviour.tensorIn
  rw [← (PreBehaviour.isBehaviourIn_iff hP.symm A).mp hA]
  exact PreBehaviour.subset_biorthogonalIn hP.symm PreBehaviour.orthogonalIn_subset_universe Φ hΦ

/-- **When the pre-tensor `A ⊙ B^⊥U` lies in `U`, the linear implication relative to `U` is the
pre-limp**: the tri-orthogonal is then the orthogonal. -/
theorem PreBehaviour.IsPole.limpIn_eq_orthogonalIn_pretensor (hA : PreBehaviour.IsBehaviourIn U O A)
    (hAB : ∀ Φ, A.pretensor (PreBehaviour.orthogonalIn U O B) Φ → U Φ) :
    PreBehaviour.limpIn U O A B =
      PreBehaviour.orthogonalIn U O (A.pretensor (PreBehaviour.orthogonalIn U O B)) := by
  unfold PreBehaviour.limpIn PreBehaviour.parIn PreBehaviour.tensorIn
  rw [← (PreBehaviour.isBehaviourIn_iff hP.symm A).mp hA]
  exact PreBehaviour.triorthogonalIn hP.symm hAB

/-- **The pre-tensor `A ⊙ B^⊥U` lies in `U` exactly when `A ⊆ B`**, for `A` in `U` and a
behaviour `B` relative to `U`: both say that every member of `A` is related to every test of
`B`. -/
theorem PreBehaviour.IsPole.pretensor_orthogonalIn_subset_iff (hA : ∀ Φ, A Φ → U Φ)
    (hB : PreBehaviour.IsBehaviourIn U O B) :
    (∀ Φ, A.pretensor (PreBehaviour.orthogonalIn U O B) Φ → U Φ) ↔ ∀ Φ, A Φ → B Φ := by
  constructor
  · intro h Φa ha
    rw [(PreBehaviour.isBehaviourIn_iff hP.symm B).mp hB]
    exact ⟨hA Φa ha, fun Φb hb => hP.symm _ _ ((hP.iff _ _).mpr (h _ ⟨Φa, Φb, ha, hb, rfl⟩))⟩
  · rintro h _ ⟨Φa, Φb, ha, hb, rfl⟩
    exact (hP.iff _ _).mp (hb.2 Φa (h Φa ha))

/-- **ES2022 Prop 5.23 relative to `U`, in the thesis's form (§69.48)**: for behaviours `A`
and `B` relative to `U` whose pre-tensor `A ⊙ B^⊥U` lies in `U`, and when each test of `B` sees
each `Φf ⊎ Φa` and its execution alike, `Φf ∈ A ⊸ B` exactly when `Φf` lies in `U` and
`ex (Φf ⊎ Φa) ∈ B` for every `Φa ∈ A`. -/
theorem PreBehaviour.IsPole.prop5_23_thesis_in (hA : PreBehaviour.IsBehaviourIn U O A)
    (hB : PreBehaviour.IsBehaviourIn U O B)
    (hAB : ∀ Φ, A.pretensor (PreBehaviour.orthogonalIn U O B) Φ → U Φ)
    {ex : RawConstellation σ → RawConstellation σ}
    (hL : ∀ Φf Φa Φb, U Φf → A Φa → PreBehaviour.orthogonalIn U O B Φb →
      SeesExecution O ex (Φf.disjointUnion Φa) Φb)
    (Φf : RawConstellation σ) :
    PreBehaviour.limpIn U O A B Φf ↔ U Φf ∧ ∀ Φa, A Φa → B (ex (Φf.disjointUnion Φa)) := by
  rw [hP.limpIn_eq_orthogonalIn_pretensor hA hAB, hP.mem_orthogonalIn_pretensor_orthogonalIn_iff hB]
  exact and_congr_right fun hf => forall_congr' fun Φa => imp_congr_right fun ha =>
    PreBehaviour.lemma5_12_in hP hB fun Φb hb => hL Φf Φa Φb hf ha hb

/-- **ES2022 Prop 5.23 relative to `U`**, with ES2022's condition `Φf ⊥ Φa`: under the same
hypotheses, `Φf ∈ A ⊸ B` exactly when `Φf` lies in `U` and, for every `Φa ∈ A`, `O Φf Φa`
and `ex (Φf ⊎ Φa) ∈ B`. The condition follows from the rest, so the two forms agree. -/
theorem PreBehaviour.IsPole.prop5_23_in (hA : PreBehaviour.IsBehaviourIn U O A)
    (hB : PreBehaviour.IsBehaviourIn U O B)
    (hAB : ∀ Φ, A.pretensor (PreBehaviour.orthogonalIn U O B) Φ → U Φ)
    {ex : RawConstellation σ → RawConstellation σ}
    (hL : ∀ Φf Φa Φb, U Φf → A Φa → PreBehaviour.orthogonalIn U O B Φb →
      SeesExecution O ex (Φf.disjointUnion Φa) Φb)
    (Φf : RawConstellation σ) :
    PreBehaviour.limpIn U O A B Φf ↔
      U Φf ∧ ∀ Φa, A Φa → O Φf Φa ∧ B (ex (Φf.disjointUnion Φa)) := by
  rw [hP.prop5_23_thesis_in hA hB hAB hL]
  refine and_congr_right fun hf => forall_congr' fun Φa => imp_congr_right fun ha =>
    ⟨fun h => ⟨?_, h⟩, And.right⟩
  have hBU : ∀ Φ, B Φ → U Φ := fun _ hΦ => PreBehaviour.lemma6_6_in hB hΦ
  have h0 := hL Φf Φa _ hf ha (PreBehaviour.lemma6_5_in hP.hasEmptyTest hBU)
  exact (hP.iff _ _).mpr ((hP.mem_iff _).mpr (h0.mpr (hP.hasEmptyTest.2 _ (hBU _ h))))

/-- **Without the pre-tensor in `U`, Prop 5.23 fails**: `∅` is in every behaviour relative to
`U`, `A ⊸ B` among them, so the direction from left to right of Prop 5.23 would make
`ex (∅ ⊎ Φa)` a member of `B` for each `Φa ∈ A`; when each test of `B` sees each `∅ ⊎ Φa`
and its execution alike, that puts the pre-tensor `A ⊙ B^⊥U` in `U`. -/
theorem PreBehaviour.IsPole.pretensor_subset_of_prop5_23
    (hB : PreBehaviour.IsBehaviourIn U O B) {ex : RawConstellation σ → RawConstellation σ}
    (hL : ∀ Φa Φb, A Φa → PreBehaviour.orthogonalIn U O B Φb →
      SeesExecution O ex ((emptyConstellation σ).disjointUnion Φa) Φb)
    (h : ∀ Φf, PreBehaviour.limpIn U O A B Φf → ∀ Φa, A Φa → B (ex (Φf.disjointUnion Φa))) :
    ∀ Φ, A.pretensor (PreBehaviour.orthogonalIn U O B) Φ → U Φ := by
  rintro _ ⟨Φa, Φb, ha, hb, rfl⟩
  have hE := h _ (PreBehaviour.empty_mem_of_isBehaviourIn hP.hasEmptyTest
    (PreBehaviour.limpIn_isBehaviourIn A B)) Φa ha
  have h1 := (PreBehaviour.lemma5_12_in hP hB fun Ψ hΨ => hL Φa Ψ ha hΨ).mpr hE
  exact (hP.congr ((RawConstellation.disjointUnion_empty_left Φa).disjointUnion
    (RawConstellation.PresentationEquiv.refl Φb))).mp ((hP.iff _ _).mp (hb.2 _ h1))

end Limp

/-! ## Pre-tensors -/

section Pretensors

variable {U : PreBehaviour σ} {O : RawConstellation σ → RawConstellation σ → Prop}

/-- **The orthogonal of a pre-tensor does not see the order of its factors**, relative to `U`,
for a relation that does not see presentations. -/
theorem PreBehaviour.orthogonalIn_pretensor_comm (hO : PresentationInvariant O)
    (A B : PreBehaviour σ) :
    PreBehaviour.orthogonalIn U O (A.pretensor B) =
      PreBehaviour.orthogonalIn U O (B.pretensor A) := by
  have h : ∀ (A B : PreBehaviour σ) (Ψ : RawConstellation σ),
      PreBehaviour.orthogonalIn U O (A.pretensor B) Ψ →
        PreBehaviour.orthogonalIn U O (B.pretensor A) Ψ := by
    rintro A B Ψ ⟨hU, hΨ⟩
    refine ⟨hU, ?_⟩
    rintro _ ⟨Φ₂, Φ₁, hB, hA, rfl⟩
    exact (hO (RawConstellation.disjointUnion_comm Φ₁ Φ₂) Ψ).mp (hΨ _ ⟨Φ₁, Φ₂, hA, hB, rfl⟩)
  exact funext fun Ψ => propext ⟨h A B Ψ, h B A Ψ⟩

/-- **The pre-tensors of ES2022 Prop 5.17(2) have the same orthogonal relative to `U`**, for a
relation that does not see presentations (`PreBehaviour.orthogonal_pretensor_assoc`). -/
theorem PreBehaviour.orthogonalIn_pretensor_assoc (hO : PresentationInvariant O)
    (A B C : PreBehaviour σ) :
    PreBehaviour.orthogonalIn U O (A.pretensor (B.pretensor C)) =
      PreBehaviour.orthogonalIn U O ((A.pretensor B).pretensor C) := by
  unfold PreBehaviour.orthogonalIn
  rw [PreBehaviour.orthogonal_pretensor_assoc hO]

/-- `∅ ⊎ ∅` is in the pre-tensor of two pre-behaviours that contain `∅`, and presents `∅`. -/
private theorem empty_pretensor {A B : PreBehaviour σ} (hA : A (emptyConstellation σ))
    (hB : B (emptyConstellation σ)) :
    ∃ w₀, A.pretensor B w₀ ∧ w₀.PresentationEquivalent (emptyConstellation σ) :=
  ⟨_, ⟨_, _, hA, hB, rfl⟩, ⟨RawConstellation.disjointUnion_empty_right _⟩⟩

end Pretensors

/-! ## Moving an inner closure out -/

section InnerClosure

variable {U : PreBehaviour σ} {O : RawConstellation σ → RawConstellation σ → Prop}
  (hP : PreBehaviour.IsPole U O) {X W : PreBehaviour σ}
include hP

/-- **Half of the inner closure needs no hypothesis on `W` but a member presenting `∅`**:
`(X ⊙ W)^⊥U ⊆ (X ⊙ W^⊥⊥U)^⊥U`. By currying, a member `Φ` of the left side makes each `Φ ⊎ x` a
member of `W^⊥U`, which is related to every member of `W^⊥⊥U`. No execution is used: `Φ ⊎ x`
itself is the test. -/
theorem PreBehaviour.IsPole.orthogonalIn_pretensor_subset_biorthogonalIn
    (hW : ∃ w₀, W w₀ ∧ w₀.PresentationEquivalent (emptyConstellation σ)) :
    ∀ Φ, PreBehaviour.orthogonalIn U O (X.pretensor W) Φ →
      PreBehaviour.orthogonalIn U O
        (X.pretensor (PreBehaviour.orthogonalIn U O (PreBehaviour.orthogonalIn U O W))) Φ := by
  intro Φ hΦ
  rw [hP.mem_orthogonalIn_pretensor_iff hW] at hΦ
  rw [hP.mem_orthogonalIn_pretensor_iff
    ⟨_, PreBehaviour.lemma6_5_in hP.hasEmptyTest PreBehaviour.orthogonalIn_subset_universe,
      ⟨RawConstellation.PresentationEquiv.refl _⟩⟩]
  exact ⟨hΦ.1, fun x hx => PreBehaviour.subset_biorthogonalIn hP.symm
    PreBehaviour.orthogonalIn_subset_universe _ (hΦ.2 x hx)⟩

/-- **Moving an inner closure out**: `(X ⊙ W^⊥⊥U)^⊥U = (X ⊙ W)^⊥U` when the pre-behaviour `W`
lies in `U` and has a member that presents `∅`. `W ⊆ W^⊥⊥U` needs `W` in `U`. No instance of
Lemma 5.2 is used. -/
theorem PreBehaviour.IsPole.orthogonalIn_pretensor_biorthogonalIn (hWU : ∀ Φ, W Φ → U Φ)
    (hW : ∃ w₀, W w₀ ∧ w₀.PresentationEquivalent (emptyConstellation σ)) :
    PreBehaviour.orthogonalIn U O
        (X.pretensor (PreBehaviour.orthogonalIn U O (PreBehaviour.orthogonalIn U O W))) =
      PreBehaviour.orthogonalIn U O (X.pretensor W) := by
  funext Φ
  refine propext ⟨PreBehaviour.orthogonalIn_antitone ?_ Φ,
    hP.orthogonalIn_pretensor_subset_biorthogonalIn hW Φ⟩
  rintro _ ⟨x, w, hx, hw, rfl⟩
  exact ⟨x, w, hx, PreBehaviour.subset_biorthogonalIn hP.symm hWU w hw, rfl⟩

/-- **The mirrored inner closure**: `(W^⊥⊥U ⊙ X)^⊥U = (W ⊙ X)^⊥U` under the same conditions. -/
theorem PreBehaviour.IsPole.orthogonalIn_biorthogonalIn_pretensor (hWU : ∀ Φ, W Φ → U Φ)
    (hW : ∃ w₀, W w₀ ∧ w₀.PresentationEquivalent (emptyConstellation σ)) :
    PreBehaviour.orthogonalIn U O
        ((PreBehaviour.orthogonalIn U O (PreBehaviour.orthogonalIn U O W)).pretensor X) =
      PreBehaviour.orthogonalIn U O (W.pretensor X) := by
  rw [PreBehaviour.orthogonalIn_pretensor_comm hP.presentationInvariant,
    hP.orthogonalIn_pretensor_biorthogonalIn hWU hW,
    PreBehaviour.orthogonalIn_pretensor_comm hP.presentationInvariant]

end InnerClosure

/-! ## ES2022 Prop 5.17(2): associativity of the tensor -/

section Associativity

variable {U : PreBehaviour σ} {O : RawConstellation σ → RawConstellation σ → Prop}

/-- **ES2022 Prop 5.17(2) and thesis §69.38(2) relative to `U`: the tensor is associative**,
for behaviours `A`, `B` and `C` relative to `U` whose pre-tensors `A ⊙ B` and `B ⊙ C` lie in
`U`. The inner closures move out (`PreBehaviour.IsPole.orthogonalIn_pretensor_biorthogonalIn`),
and the pre-tensors then agree up to presentation. No instance of Lemma 5.2 is used. -/
theorem PreBehaviour.IsPole.tensorIn_assoc (hP : PreBehaviour.IsPole U O) {A B C : PreBehaviour σ}
    (hA : PreBehaviour.IsBehaviourIn U O A) (hB : PreBehaviour.IsBehaviourIn U O B)
    (hC : PreBehaviour.IsBehaviourIn U O C) (hAB : ∀ Φ, A.pretensor B Φ → U Φ)
    (hBC : ∀ Φ, B.pretensor C Φ → U Φ) :
    PreBehaviour.tensorIn U O A (PreBehaviour.tensorIn U O B C) =
      PreBehaviour.tensorIn U O (PreBehaviour.tensorIn U O A B) C := by
  have hE := hP.hasEmptyTest
  unfold PreBehaviour.tensorIn
  rw [hP.orthogonalIn_pretensor_biorthogonalIn hBC
      (empty_pretensor (PreBehaviour.empty_mem_of_isBehaviourIn hE hB)
        (PreBehaviour.empty_mem_of_isBehaviourIn hE hC)),
    hP.orthogonalIn_biorthogonalIn_pretensor hAB
      (empty_pretensor (PreBehaviour.empty_mem_of_isBehaviourIn hE hA)
        (PreBehaviour.empty_mem_of_isBehaviourIn hE hB)),
    PreBehaviour.orthogonalIn_pretensor_assoc hP.presentationInvariant]

/-- **Moving an inner closure out without an empty test**: `(X ⊙ W^⊥⊥U)^⊥U = (X ⊙ W)^⊥U` relative
to `U`, for a symmetric, union-invariant relation whose related pairs have their sub-unions in `U`
(`O X (Y ⊎ Z) → X ⊎ Y ∈ U`), and a nonempty `W` in `U`. No pole is asked, and no member of `W` need
present `∅`: a member `w` of `W` makes `Φ ⊎ x` a member of `W^⊥U`, through sub-union closure. -/
theorem PreBehaviour.orthogonalIn_pretensor_biorthogonalIn_of_nonempty (hS : ∀ Φ Ψ, O Φ Ψ → O Ψ Φ)
    (hunion : UnionInvariant O) (hdown : ∀ X Y Z, O X (Y.disjointUnion Z) → U (X.disjointUnion Y))
    {X W : PreBehaviour σ} (hWU : ∀ Φ, W Φ → U Φ) (hW : ∃ w, W w) :
    PreBehaviour.orthogonalIn U O
        (X.pretensor (PreBehaviour.orthogonalIn U O (PreBehaviour.orthogonalIn U O W))) =
      PreBehaviour.orthogonalIn U O (X.pretensor W) := by
  funext Φ
  refine propext ⟨PreBehaviour.orthogonalIn_antitone ?_ Φ, ?_⟩
  · rintro _ ⟨x, w, hx, hw, rfl⟩
    exact ⟨x, w, hx, PreBehaviour.subset_biorthogonalIn hS hWU w hw, rfl⟩
  · rintro ⟨hΦ, h⟩
    refine ⟨hΦ, ?_⟩
    rintro _ ⟨x, w', hx, hw', rfl⟩
    obtain ⟨w, hw⟩ := hW
    have hxw : ∀ w, W w → O (Φ.disjointUnion x) w := fun w hw =>
      (hunion Φ x w).mpr (hS _ _ (h _ ⟨x, w, hx, hw, rfl⟩))
    have hperp : PreBehaviour.orthogonalIn U O W (Φ.disjointUnion x) :=
      ⟨hdown Φ x w ((hunion Φ x w).mp (hxw w hw)), fun w hw => hS _ _ (hxw w hw)⟩
    exact hS _ _ ((hunion Φ x w').mp (hw'.2 _ hperp))

/-- **Associativity of the tensor relative to `U` without an empty test**: for a symmetric,
presentation- and union-invariant relation with sub-union closure, and nonempty pre-tensors
`A ⊙ B` and `B ⊙ C` lying in `U`. No pole is asked, and `A`, `B`, `C` need not be behaviours: the
inner closures move out (`PreBehaviour.orthogonalIn_pretensor_biorthogonalIn_of_nonempty`), and
the pre-tensors agree up to presentation. It applies to relations with no empty test, such as a
one-class relation (`LocatedOneClass`), where `PreBehaviour.IsPole.tensorIn_assoc` does not. -/
theorem PreBehaviour.tensorIn_assoc_of_nonempty (hS : ∀ Φ Ψ, O Φ Ψ → O Ψ Φ)
    (hO : PresentationInvariant O) (hunion : UnionInvariant O)
    (hdown : ∀ X Y Z, O X (Y.disjointUnion Z) → U (X.disjointUnion Y))
    {A B C : PreBehaviour σ} (hAB : ∀ Φ, A.pretensor B Φ → U Φ) (hBC : ∀ Φ, B.pretensor C Φ → U Φ)
    (hAB' : ∃ w, A.pretensor B w) (hBC' : ∃ w, B.pretensor C w) :
    PreBehaviour.tensorIn U O A (PreBehaviour.tensorIn U O B C) =
      PreBehaviour.tensorIn U O (PreBehaviour.tensorIn U O A B) C := by
  unfold PreBehaviour.tensorIn
  rw [PreBehaviour.orthogonalIn_pretensor_biorthogonalIn_of_nonempty hS hunion hdown hBC hBC',
    PreBehaviour.orthogonalIn_pretensor_comm hO
      (PreBehaviour.orthogonalIn U O (PreBehaviour.orthogonalIn U O (A.pretensor B))) C,
    PreBehaviour.orthogonalIn_pretensor_biorthogonalIn_of_nonempty hS hunion hdown hAB hAB',
    PreBehaviour.orthogonalIn_pretensor_comm hO C (A.pretensor B),
    PreBehaviour.orthogonalIn_pretensor_assoc hO]

end Associativity

/-! ## ES2022 Lemma 6.4 -/

section Lemma64

variable {U : PreBehaviour σ} {O : RawConstellation σ → RawConstellation σ → Prop}
  (hP : PreBehaviour.IsPole U O) {A B C D : PreBehaviour σ}
include hP

/-- **ES2022 Lemma 6.4 and thesis §70.14, abstract, relative to `U`**:
`(C ⊸ A) ⊗ (D ⊸ B) ⊆ (C ⊗ D) ⊸ (A ⊗ B)` for behaviours relative to `U` whose pre-tensors
`C ⊙ A^⊥U`, `D ⊙ B^⊥U` and `A ⊙ B` lie in `U`. The first two make `C ⊸ A` and `D ⊸ B` sets of
functions (`PreBehaviour.IsPole.limpIn_eq_orthogonalIn_pretensor`), and the third puts
`(Φ₁ ⊎ Φc) ⊎ (Φ₂ ⊎ Φd)` in `A ⊗ B`, for `Φ₁ ∈ C ⊸ A`, `Φ₂ ∈ D ⊸ B`, `Φc ∈ C` and `Φd ∈ D`. No
instance of Lemma 5.2 is used. -/
theorem PreBehaviour.IsPole.lemma6_4_in (hA : PreBehaviour.IsBehaviourIn U O A)
    (hB : PreBehaviour.IsBehaviourIn U O B) (hC : PreBehaviour.IsBehaviourIn U O C)
    (hD : PreBehaviour.IsBehaviourIn U O D)
    (hCA : ∀ Φ, C.pretensor (PreBehaviour.orthogonalIn U O A) Φ → U Φ)
    (hDB : ∀ Φ, D.pretensor (PreBehaviour.orthogonalIn U O B) Φ → U Φ)
    (hAB : ∀ Φ, A.pretensor B Φ → U Φ) :
    ∀ Φ, PreBehaviour.tensorIn U O (PreBehaviour.limpIn U O C A) (PreBehaviour.limpIn U O D B) Φ →
      PreBehaviour.limpIn U O (PreBehaviour.tensorIn U O C D)
        (PreBehaviour.tensorIn U O A B) Φ := by
  have hE := hP.hasEmptyTest
  -- the two linear implications are sets of functions
  have hLA : ∀ Φ₁, PreBehaviour.limpIn U O C A Φ₁ → ∀ Φc, C Φc → A (Φ₁.disjointUnion Φc) := by
    intro Φ₁ h₁
    rw [hP.limpIn_eq_orthogonalIn_pretensor hC hCA,
      hP.mem_orthogonalIn_pretensor_orthogonalIn_iff hA] at h₁
    exact h₁.2
  have hLB : ∀ Φ₂, PreBehaviour.limpIn U O D B Φ₂ → ∀ Φd, D Φd → B (Φ₂.disjointUnion Φd) := by
    intro Φ₂ h₂
    rw [hP.limpIn_eq_orthogonalIn_pretensor hD hDB,
      hP.mem_orthogonalIn_pretensor_orthogonalIn_iff hB] at h₂
    exact h₂.2
  -- the tests `(Φc ⊎ Φd) ⊎ χ` are related to every member of the pre-tensor of the left side
  have key : ∀ Φ₁ Φ₂ Φc Φd χ, PreBehaviour.limpIn U O C A Φ₁ → PreBehaviour.limpIn U O D B Φ₂ →
      C Φc → D Φd → PreBehaviour.orthogonalIn U O (PreBehaviour.tensorIn U O A B) χ →
      O (Φ₁.disjointUnion Φ₂) ((Φc.disjointUnion Φd).disjointUnion χ) := by
    intro Φ₁ Φ₂ Φc Φd χ h₁ h₂ hc hd hχ
    have hmem : PreBehaviour.tensorIn U O A B
        ((Φ₁.disjointUnion Φc).disjointUnion (Φ₂.disjointUnion Φd)) :=
      hP.mem_biorthogonalIn ⟨_, _, hLA Φ₁ h₁ Φc hc, hLB Φ₂ h₂ Φd hd, rfl⟩
        (hAB _ ⟨_, _, hLA Φ₁ h₁ Φc hc, hLB Φ₂ h₂ Φd hd, rfl⟩)
    exact (hP.rel_congr (((RawConstellation.disjointUnion_assoc _ _ _).symm.trans
      ((RawConstellation.interchangeEquiv Φ₁ Φ₂ Φc Φd).disjointUnion
        (RawConstellation.PresentationEquiv.refl χ))))).mpr (hχ.2 _ hmem)
  intro Φ hΦ
  -- the right side contains `((C ⊙ D) ⊙ (A ⊗ B)^⊥U)^⊥U`
  have hR : PreBehaviour.orthogonalIn U O
      ((C.pretensor D).pretensor
        (PreBehaviour.orthogonalIn U O (PreBehaviour.tensorIn U O A B))) Φ := by
    refine PreBehaviour.orthogonalIn_antitone (B := PreBehaviour.orthogonalIn U O
      ((PreBehaviour.limpIn U O C A).pretensor (PreBehaviour.limpIn U O D B))) ?_ Φ hΦ
    rintro _ ⟨_, χ, ⟨Φc, Φd, hc, hd, rfl⟩, hχ, rfl⟩
    refine ⟨?_, ?_⟩
    · have h0 := key _ _ Φc Φd χ
        (PreBehaviour.empty_mem_of_isBehaviourIn hE (PreBehaviour.limpIn_isBehaviourIn C A))
        (PreBehaviour.empty_mem_of_isBehaviourIn hE (PreBehaviour.limpIn_isBehaviourIn D B))
        hc hd hχ
      exact (hP.congr (((RawConstellation.disjointUnion_empty_right _).disjointUnion
        (RawConstellation.PresentationEquiv.refl _)).trans
          (RawConstellation.disjointUnion_empty_left _))).mp ((hP.iff _ _).mp h0)
    · rintro _ ⟨Φ₁, Φ₂, h₁, h₂, rfl⟩
      exact key Φ₁ Φ₂ Φc Φd χ h₁ h₂ hc hd hχ
  have hCD : PreBehaviour.orthogonalIn U O
      ((PreBehaviour.tensorIn U O C D).pretensor
        (PreBehaviour.orthogonalIn U O (PreBehaviour.tensorIn U O A B))) Φ := by
    rw [PreBehaviour.orthogonalIn_pretensor_comm hP.presentationInvariant] at hR ⊢
    exact hP.orthogonalIn_pretensor_subset_biorthogonalIn (empty_pretensor
      (PreBehaviour.empty_mem_of_isBehaviourIn hE hC)
      (PreBehaviour.empty_mem_of_isBehaviourIn hE hD)) Φ hR
  unfold PreBehaviour.limpIn PreBehaviour.parIn
  rw [← (PreBehaviour.isBehaviourIn_iff hP.symm _).mp
    (PreBehaviour.tensorIn_isBehaviourIn (U := U) (O := O) C D)]
  exact PreBehaviour.subset_biorthogonalIn hP.symm PreBehaviour.orthogonalIn_subset_universe Φ hCD

/-- **ES2022 Lemma 6.4 in its printed form, with `⅋`, relative to `U`**:
`(G ⅋ A) ⊗ (D ⅋ B) ⊆ (G ⅋ D) ⅋ (A ⊗ B)`, for behaviours relative to `U` whose pre-tensors
`G^⊥U ⊙ A^⊥U`, `D^⊥U ⊙ B^⊥U` and `A ⊙ B` lie in `U`. `G ⅋ A` is `G^⊥U ⊸ A`, and `(G ⅋ D) ⅋ X`
is `(G^⊥U ⊗ D^⊥U) ⊸ X`, by definition, so this is `PreBehaviour.IsPole.lemma6_4_in` with
`G^⊥U` and `D^⊥U`. ES2022 writes the right side `⊢Γ ⅋ ⊢Δ ⅋ (A ⊗ B)`, with `⅋` bracketed to
the left here. -/
theorem PreBehaviour.IsPole.lemma6_4_par_in {G : PreBehaviour σ}
    (hG : PreBehaviour.IsBehaviourIn U O G) (hA : PreBehaviour.IsBehaviourIn U O A)
    (hD : PreBehaviour.IsBehaviourIn U O D) (hB : PreBehaviour.IsBehaviourIn U O B)
    (hGA : ∀ Φ, (PreBehaviour.orthogonalIn U O G).pretensor (PreBehaviour.orthogonalIn U O A) Φ →
      U Φ)
    (hDB : ∀ Φ, (PreBehaviour.orthogonalIn U O D).pretensor (PreBehaviour.orthogonalIn U O B) Φ →
      U Φ)
    (hAB : ∀ Φ, A.pretensor B Φ → U Φ) :
    ∀ Φ, PreBehaviour.tensorIn U O (PreBehaviour.parIn U O G A) (PreBehaviour.parIn U O D B) Φ →
      PreBehaviour.parIn U O (PreBehaviour.parIn U O G D) (PreBehaviour.tensorIn U O A B) Φ := by
  have eG : PreBehaviour.parIn U O G A =
      PreBehaviour.limpIn U O (PreBehaviour.orthogonalIn U O G) A := by
    unfold PreBehaviour.limpIn
    rw [← (PreBehaviour.isBehaviourIn_iff hP.symm G).mp hG]
  have eD : PreBehaviour.parIn U O D B =
      PreBehaviour.limpIn U O (PreBehaviour.orthogonalIn U O D) B := by
    unfold PreBehaviour.limpIn
    rw [← (PreBehaviour.isBehaviourIn_iff hP.symm D).mp hD]
  rw [eG, eD]
  exact hP.lemma6_4_in hA hB ⟨G, fun _ h => PreBehaviour.lemma6_6_in hG h, rfl⟩
    ⟨D, fun _ h => PreBehaviour.lemma6_6_in hD h, rfl⟩ hGA hDB hAB

/-- **Without its hypotheses, Lemma 6.4 fails relative to `U`** as soon as two members `Φ` and
`Ψ` of `U` are not related: at `C = B = U^⊥U` and `A = D = U`, `Φ ⊎ ∅`, which presents `Φ`, is
in the left side, since `Φ ∈ U^⊥U ⊸ U`, but not in the right, which is the orthogonal of a
tensor that contains `Ψ ⊎ ∅`. Here `D ⊙ B^⊥U` contains `Φ ⊎ Ψ`, outside `U`; the other two
pre-tensors lie in `U` (by hand). -/
theorem PreBehaviour.IsPole.not_lemma6_4_in {Φ Ψ : RawConstellation σ} (hΦ : U Φ) (hΨ : U Ψ)
    (h : ¬ O Φ Ψ) :
    ¬ ∀ Θ, PreBehaviour.tensorIn U O
        (PreBehaviour.limpIn U O (PreBehaviour.orthogonalIn U O U) U)
        (PreBehaviour.limpIn U O U (PreBehaviour.orthogonalIn U O U)) Θ →
      PreBehaviour.limpIn U O
        (PreBehaviour.tensorIn U O (PreBehaviour.orthogonalIn U O U) U)
        (PreBehaviour.tensorIn U O U (PreBehaviour.orthogonalIn U O U)) Θ := by
  intro h64
  have hE := hP.hasEmptyTest
  have hUU : ∀ Φ, U Φ → U Φ := fun _ h => h
  -- `Φ` is in `U^⊥ ⊸ U`
  have h1 : PreBehaviour.limpIn U O (PreBehaviour.orthogonalIn U O U) U Φ := by
    refine ⟨hΦ, fun Θ hΘ => ?_⟩
    have hΘ' : PreBehaviour.orthogonalIn U O U Θ := by
      refine PreBehaviour.orthogonalIn_antitone ?_ Θ hΘ
      intro u hu
      refine ⟨hu, ?_⟩
      rintro _ ⟨e₁, e₂, he₁, he₂, rfl⟩
      rw [PreBehaviour.triorthogonalIn hP.symm hUU] at he₁
      have h2u : U (e₂.disjointUnion u) :=
        (hP.iff _ _).mp (hP.symm _ _ (he₂.2 u hu))
      exact (hP.rel_congr (RawConstellation.disjointUnion_assoc e₁ e₂ u).symm).mp
        (hP.symm _ _ (he₁.2 _ h2u))
    exact hP.symm _ _ (hΘ'.2 Φ hΦ)
  -- so `Φ ⊎ ∅` is in the left side
  have hl := h64 (Φ.disjointUnion (emptyConstellation σ)) (hP.mem_biorthogonalIn
    ⟨_, _, h1, PreBehaviour.empty_mem_of_isBehaviourIn hE (PreBehaviour.limpIn_isBehaviourIn _ _),
      rfl⟩ ((hP.congr (RawConstellation.disjointUnion_empty_right Φ)).mpr hΦ))
  -- `Ψ ⊎ ∅` is in the tensor that the right side is the orthogonal of
  have hT : PreBehaviour.tensorIn U O (PreBehaviour.orthogonalIn U O U) U Ψ := by
    refine (hP.orthogonalIn_congr (RawConstellation.disjointUnion_empty_left Ψ)).mp
      (hP.mem_biorthogonalIn ⟨_, Ψ, PreBehaviour.lemma6_5_in hE hUU, hΨ, rfl⟩ ?_)
    exact (hP.congr (RawConstellation.disjointUnion_empty_left Ψ)).mpr hΨ
  have hT' := (PreBehaviour.isBehaviourIn_iff hP.symm _).mp
    (PreBehaviour.tensorIn_isBehaviourIn (U := U) (O := O) (PreBehaviour.orthogonalIn U O U) U)
  have hm : PreBehaviour.tensorIn U O
      (PreBehaviour.orthogonalIn U O (PreBehaviour.orthogonalIn U O
        (PreBehaviour.tensorIn U O (PreBehaviour.orthogonalIn U O U) U)))
      (PreBehaviour.orthogonalIn U O
        (PreBehaviour.tensorIn U O U (PreBehaviour.orthogonalIn U O U)))
      (Ψ.disjointUnion (emptyConstellation σ)) :=
    hP.mem_biorthogonalIn ⟨Ψ, _, hT' ▸ hT,
      PreBehaviour.lemma6_5_in hE PreBehaviour.orthogonalIn_subset_universe, rfl⟩
      ((hP.congr (RawConstellation.disjointUnion_empty_right Ψ)).mpr hΨ)
  apply h
  exact (hP.rel_congr ((RawConstellation.disjointUnion_comm _ _).trans
    ((RawConstellation.disjointUnion_empty_right Φ).disjointUnion
      (RawConstellation.disjointUnion_empty_right Ψ)))).mp (hl.2 _ hm)

end Lemma64

/-! ## `⊥^fin` relative to the normalising constellations -/

section Normalising

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
  {S : Bool → Nat → Prop}

/-- **The normalising constellations are the pole of `⊥^fin`, on sets of entries**: `Φ ⊥^fin Ψ`
says, by definition, that `Φ ⊎ Ψ` normalises. -/
theorem isPole_normalisingEntries :
    PreBehaviour.IsPole (NormalisingEntries hMGU S) (OrthogonalFin hMGU S) :=
  PreBehaviour.IsPole.of_iff
    (fun e => by
      unfold NormalisingEntries
      rw [rayInjectiveExecutionEntries_presentationEquiv hMGU e])
    (normalisingEntries_empty hMGU S) fun _ _ => Iff.rfl

/-- **And counting classes.** -/
theorem isPole_normalisingClasses :
    PreBehaviour.IsPole (NormalisingClasses (σ := σ) S) (OrthogonalFinClasses S) :=
  PreBehaviour.IsPole.of_iff
    (fun e => ⟨RawConstellation.FiniteClasses.of_presentationEquiv e,
      RawConstellation.FiniteClasses.of_presentationEquiv e.symm⟩)
    (normalisingClasses_empty S) fun _ _ => Iff.rfl

/-- **Lemma 5.2's identity on sets of entries gives the predicate**: if `Ex(Ex(X) ⊎ Ψ)` and
`Ex(X ⊎ Ψ)` have the same entries, `Ψ` sees `X` and `Ex(X)` alike for `⊥^fin`. -/
theorem seesExecution_of_entries {X Ψ : RawConstellation σ}
    (h : rayInjectiveExecutionEntries hMGU ((rayInjectiveExecutionRaw hMGU X S).disjointUnion Ψ) S =
      rayInjectiveExecutionEntries hMGU (X.disjointUnion Ψ) S) :
    SeesExecution (OrthogonalFin hMGU S) (fun Φ => rayInjectiveExecutionRaw hMGU Φ S) X Ψ := by
  show FiniteEntries (rayInjectiveExecutionEntries hMGU (X.disjointUnion Ψ) S) ↔
    FiniteEntries (rayInjectiveExecutionEntries hMGU
      ((rayInjectiveExecutionRaw hMGU X S).disjointUnion Ψ) S)
  rw [h]

/-- **And for `⊥^1`, on sets of entries**: under the same identity, `Ψ` sees `X` and `Ex(X)` alike
for `⊥^1`, which asks for exactly one entry. -/
theorem seesExecution_one_of_entries {X Ψ : RawConstellation σ}
    (h : rayInjectiveExecutionEntries hMGU ((rayInjectiveExecutionRaw hMGU X S).disjointUnion Ψ) S =
      rayInjectiveExecutionEntries hMGU (X.disjointUnion Ψ) S) :
    SeesExecution (OrthogonalOne hMGU S) (fun Φ => rayInjectiveExecutionRaw hMGU Φ S) X Ψ := by
  show SingleEntry (rayInjectiveExecutionEntries hMGU (X.disjointUnion Ψ) S) ↔
    SingleEntry (rayInjectiveExecutionEntries hMGU
      ((rayInjectiveExecutionRaw hMGU X S).disjointUnion Ψ) S)
  rw [h]

/-- **A union with no link across normalises when its two sides do**, on sets of entries: each
class of the union is a class of one side, with the same entry (`ExecutionUnion`). -/
theorem normalisingEntries_disjointUnion {X Y : RawConstellation σ} (h : X.NoLinkAcross Y S)
    (hX : NormalisingEntries hMGU S X) (hY : NormalisingEntries hMGU S Y) :
    NormalisingEntries hMGU S (X.disjointUnion Y) := by
  obtain ⟨L₁, h₁⟩ := hX
  obtain ⟨L₂, h₂⟩ := hY
  refine ⟨L₁ ++ L₂, fun s ⟨d, hd⟩ => ?_⟩
  rw [← hd, ← rayInjectiveExecution_split hMGU h d]
  cases d.split h with
  | inl c => exact List.mem_append_left _ (h₁ _ ⟨c, rfl⟩)
  | inr c => exact List.mem_append_right _ (h₂ _ ⟨c, rfl⟩)

/-- **And counting classes**: the classes of the union are those of its two sides. -/
theorem normalisingClasses_disjointUnion {X Y : RawConstellation σ} (h : X.NoLinkAcross Y S)
    (hX : NormalisingClasses S X) (hY : NormalisingClasses S Y) :
    NormalisingClasses S (X.disjointUnion Y) := by
  obtain ⟨L₁, h₁⟩ := hX
  obtain ⟨L₂, h₂⟩ := hY
  refine ⟨L₁.map (RayInjectiveCorrectSaturatedDiagram.inl Y h) ++
    L₂.map (RayInjectiveCorrectSaturatedDiagram.inr X h), fun d => ?_⟩
  rw [← RayInjectiveCorrectSaturatedDiagram.elim_split h d]
  cases d.split h with
  | inl c => exact List.mem_append_left _ (List.mem_map_of_mem (h₁ c))
  | inr c => exact List.mem_append_right _ (List.mem_map_of_mem (h₂ c))

/-- **Disjoint pre-behaviours of normalising constellations have their pre-tensor among them**,
on sets of entries: `PreBehaviour.Disjoint`, #285's no-link-across surrogate for ES2022
Def 5.14, stronger than the printed condition on shared variables, gives the hypothesis that the
results above put on pre-tensors. -/
theorem pretensor_normalisingEntries {A B : PreBehaviour σ} (hAB : PreBehaviour.Disjoint S A B)
    (hA : ∀ Φ, A Φ → NormalisingEntries hMGU S Φ) (hB : ∀ Φ, B Φ → NormalisingEntries hMGU S Φ) :
    ∀ Φ, A.pretensor B Φ → NormalisingEntries hMGU S Φ := by
  rintro _ ⟨Φ₁, Φ₂, h₁, h₂, rfl⟩
  exact normalisingEntries_disjointUnion hMGU (hAB Φ₁ Φ₂ h₁ h₂) (hA Φ₁ h₁) (hB Φ₂ h₂)

/-- **And counting classes.** -/
theorem pretensor_normalisingClasses {A B : PreBehaviour σ} (hAB : PreBehaviour.Disjoint S A B)
    (hA : ∀ Φ, A Φ → NormalisingClasses S Φ) (hB : ∀ Φ, B Φ → NormalisingClasses S Φ) :
    ∀ Φ, A.pretensor B Φ → NormalisingClasses S Φ := by
  rintro _ ⟨Φ₁, Φ₂, h₁, h₂, rfl⟩
  exact normalisingClasses_disjointUnion (hAB Φ₁ Φ₂ h₁ h₂) (hA Φ₁ h₁) (hB Φ₂ h₂)

/-- **ES2022 Prop 5.23 for `⊥^fin` on sets of entries, relative to the normalising
constellations**: for behaviours `A` and `B` relative to them, with `A` and the tests `B^⊥` of
`B` disjoint, and when Lemma 5.2's identity on sets of entries holds for each pair
`(Φf ⊎ Φa, Φb)` with `Φf` normalising, `Φa ∈ A` and `Φb ∈ B^⊥`, a constellation `Φf` is in
`A ⊸ B` exactly when it normalises and, for every `Φa ∈ A`, `Φf ⊎ Φa` normalises and
`Ex(Φf ⊎ Φa) ∈ B`. -/
theorem prop5_23_normalisingEntries {A B : PreBehaviour σ}
    (hA : PreBehaviour.IsBehaviourIn (NormalisingEntries hMGU S) (OrthogonalFin hMGU S) A)
    (hB : PreBehaviour.IsBehaviourIn (NormalisingEntries hMGU S) (OrthogonalFin hMGU S) B)
    (hAB : PreBehaviour.Disjoint S A
      (PreBehaviour.orthogonalIn (NormalisingEntries hMGU S) (OrthogonalFin hMGU S) B))
    (hL : ∀ Φf Φa Φb, NormalisingEntries hMGU S Φf → A Φa →
      PreBehaviour.orthogonalIn (NormalisingEntries hMGU S) (OrthogonalFin hMGU S) B Φb →
      rayInjectiveExecutionEntries hMGU
          ((rayInjectiveExecutionRaw hMGU (Φf.disjointUnion Φa) S).disjointUnion Φb) S =
        rayInjectiveExecutionEntries hMGU ((Φf.disjointUnion Φa).disjointUnion Φb) S)
    (Φf : RawConstellation σ) :
    PreBehaviour.limpIn (NormalisingEntries hMGU S) (OrthogonalFin hMGU S) A B Φf ↔
      NormalisingEntries hMGU S Φf ∧ ∀ Φa, A Φa →
        OrthogonalFin hMGU S Φf Φa ∧ B (rayInjectiveExecutionRaw hMGU (Φf.disjointUnion Φa) S) :=
  (isPole_normalisingEntries hMGU).prop5_23_in (ex := fun Φ => rayInjectiveExecutionRaw hMGU Φ S)
    hA hB
    (pretensor_normalisingEntries hMGU hAB (fun _ h => PreBehaviour.lemma6_6_in hA h)
      fun _ h => h.1)
    (fun Φf Φa Φb hf ha hb => seesExecution_of_entries hMGU (hL Φf Φa Φb hf ha hb)) Φf

/-- **ES2022 Prop 5.17(2) for `⊥^fin` on sets of entries, relative to the normalising
constellations: the tensor is associative** for behaviours `A`, `B` and `C` relative to them
with `A` and `B` disjoint, and `B` and `C` disjoint. No instance of Lemma 5.2 is needed. -/
theorem tensorIn_assoc_normalisingEntries {A B C : PreBehaviour σ}
    (hA : PreBehaviour.IsBehaviourIn (NormalisingEntries hMGU S) (OrthogonalFin hMGU S) A)
    (hB : PreBehaviour.IsBehaviourIn (NormalisingEntries hMGU S) (OrthogonalFin hMGU S) B)
    (hC : PreBehaviour.IsBehaviourIn (NormalisingEntries hMGU S) (OrthogonalFin hMGU S) C)
    (hAB : PreBehaviour.Disjoint S A B) (hBC : PreBehaviour.Disjoint S B C) :
    PreBehaviour.tensorIn (NormalisingEntries hMGU S) (OrthogonalFin hMGU S) A
        (PreBehaviour.tensorIn (NormalisingEntries hMGU S) (OrthogonalFin hMGU S) B C) =
      PreBehaviour.tensorIn (NormalisingEntries hMGU S) (OrthogonalFin hMGU S)
        (PreBehaviour.tensorIn (NormalisingEntries hMGU S) (OrthogonalFin hMGU S) A B) C :=
  (isPole_normalisingEntries hMGU).tensorIn_assoc hA hB hC
    (pretensor_normalisingEntries hMGU hAB (fun _ h => PreBehaviour.lemma6_6_in hA h)
      fun _ h => PreBehaviour.lemma6_6_in hB h)
    (pretensor_normalisingEntries hMGU hBC (fun _ h => PreBehaviour.lemma6_6_in hB h)
      fun _ h => PreBehaviour.lemma6_6_in hC h)

/-- **And counting classes**, which need no instance of Lemma 5.2 either. -/
theorem tensorIn_assoc_normalisingClasses {A B C : PreBehaviour σ}
    (hA : PreBehaviour.IsBehaviourIn (NormalisingClasses S) (OrthogonalFinClasses S) A)
    (hB : PreBehaviour.IsBehaviourIn (NormalisingClasses S) (OrthogonalFinClasses S) B)
    (hC : PreBehaviour.IsBehaviourIn (NormalisingClasses S) (OrthogonalFinClasses S) C)
    (hAB : PreBehaviour.Disjoint S A B) (hBC : PreBehaviour.Disjoint S B C) :
    PreBehaviour.tensorIn (NormalisingClasses S) (OrthogonalFinClasses S) A
        (PreBehaviour.tensorIn (NormalisingClasses S) (OrthogonalFinClasses S) B C) =
      PreBehaviour.tensorIn (NormalisingClasses S) (OrthogonalFinClasses S)
        (PreBehaviour.tensorIn (NormalisingClasses S) (OrthogonalFinClasses S) A B) C :=
  isPole_normalisingClasses.tensorIn_assoc hA hB hC
    (pretensor_normalisingClasses hAB (fun _ h => PreBehaviour.lemma6_6_in hA h)
      fun _ h => PreBehaviour.lemma6_6_in hB h)
    (pretensor_normalisingClasses hBC (fun _ h => PreBehaviour.lemma6_6_in hB h)
      fun _ h => PreBehaviour.lemma6_6_in hC h)

end Normalising

end TranscendentalSyntax.SourceStellar
