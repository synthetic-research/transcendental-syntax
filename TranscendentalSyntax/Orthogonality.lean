import TranscendentalSyntax.ConstellationUnion
import TranscendentalSyntax.ExecutionEntries
import TranscendentalSyntax.PartialExecutionNormalisation
import TranscendentalSyntax.PresentationExecution

/-!
# Orthogonality

ES2022 Def 5.1 and thesis §69.4 define three orthogonality relations between two
constellations through the execution of their union for a set of colours `A`:
`Φ₁ ⊥^fin_A Φ₂` when `|Ex_A(Φ₁ ⊎ Φ₂)| < ∞`, `Φ₁ ⊥^1_A Φ₂` when `|Ex_A(Φ₁ ⊎ Φ₂)| = 1`, and
`Φ₁ ⊥^R_A Φ₂` when `Ex_A(Φ₁ ⊎ Φ₂) = {Roots(Φ₁ ⊎ Φ₂)}`, `Roots(Φ)` being "the star of
uncoloured rays in Φ". ES2022 writes `Ex` without `A` in `⊥^R`; the thesis writes
`Ex_C`, which is followed here. This module states them on the library's ray-injective
execution (#135), under `hMGU`, the union being #174's `⊎`.
- **Two readings of `|Ex|`.** ES2022 Def 2.27 writes the execution as a set,
  `{⇓δ | δ ∈ CSatDiags_A(Φ)}`, so read literally its `|Ex|` counts entries. ES2022 itself
  intends multiplicities, though: right after Def 2.27 it makes constellations indexed
  families "to allow a quantitative analysis in the normal form", to "count how many
  times a given star appeared", and its Example 4.21 writes `Σ_{i=1}^∞ []`. The thesis's
  §69.4 writes `|AEx_C(Φ₁ ⊎ Φ₂)| = 1` with its abstract execution, which keeps one entry
  for each producing diagram (§52.3, `ExecutionMultiplicity`), so it counts classes. Both are
  stated: on sets of entries (`FiniteEntries`, `SingleEntry`, through #191's
  `rayInjectiveExecutionEntries`), and on correct saturated classes
  (`RawConstellation.FiniteClasses`, `RawConstellation.SingleClass`). Counting classes
  bounds counting entries (`finiteEntries_of_finiteClasses`,
  `singleEntry_of_singleClass`), not conversely: thesis §52.3's printed
  `[X, +c(X)] + [−c(X)] + [−c(X)]` has a single entry, `[X]`, from exactly two classes,
  one through each `[−c(X)]`
  (`OrthogonalityExamples.multiplicity_singleEntry_not_singleClass`, `Calibration`). The readings part ways for
  Lemma 5.2: with multiplicities, the repaired partial execution fails even where its
  set version holds (#192), and as sets Lemma 5.2 fails under Def 3.15's condition
  (#194).
- **The relations**, on sets of entries (`OrthogonalFin`, `OrthogonalOne`,
  `OrthogonalRoots`) and counting classes (`OrthogonalFinClasses`,
  `OrthogonalOneClasses`, `OrthogonalRootsClasses`), each class version implying its
  set version (`OrthogonalFinClasses.orthogonalFin`, …). ES2022 §5 calls the relations
  symmetric. For `⊥^fin` and `⊥^1` in both readings that holds
  (`orthogonalFin_comm`, `orthogonalOne_comm`, `orthogonalFinClasses_comm`,
  `orthogonalOneClasses_comm`): `Φ₁ ⊎ Φ₂` and `Φ₂ ⊎ Φ₁` are equivalent presentations
  (`RawConstellation.disjointUnion_comm`), with the same entries (#191) and
  corresponding classes (#166, `RawConstellation.FiniteClasses.of_presentationEquiv`,
  `RawConstellation.SingleClass.of_presentationEquiv`). Two selections that give one
  constellation the same links give it corresponding classes too
  (`RawConstellation.FiniteClasses.of_sameLinks`, `RawConstellation.SingleClass.of_sameLinks`).
- **The star of uncoloured rays.** `RawConstellation.roots` follows the text: the
  rays of the stars below a bound `N` in which no colour occurs at any depth
  (`Term.hasColour`), as ES2022 Def 2.2 and thesis §48 define uncoloured rays,
  in order of index, put in one star with their variables as they are
  (`RawConstellation.rootRays`). It does not depend on `N` once `N` bounds the support
  (`RawConstellation.roots_eq_of_supportBelow`). As printed, `Roots` depends on the
  presentation, since the variables of different stars that share a name are
  identified: `[f(X)] + [f(X)]` and `[f(X)] + [f(Y)]` present one constellation, but
  their stars of uncoloured rays, `[f(X), f(X)]` and `[f(X), f(Y)]`, are not variants
  (`OrthogonalityExamples.roots_depends_on_presentation`, `Calibration`). The sources'
  uses rely on this: the translations give every star the one variable `X`, and the
  concatenation then identifies them as the execution of a connected interaction
  does. In thesis Figure 70.1, `[+1(X), +2(X)] + [3(X), +4(X)] + [+5(X), 6(X)]`
  against its cuts is expected to give the roots `[3(X), 6(X)]`. Keeping each star's
  variables apart would make `Roots` invariant under presentation, but would give
  `[3(X), 6(Y)]` there, which that execution does not produce (by hand, not
  formalised). So `⊥^R` is stated as printed, for a given presentation.

Scope: the ray-injective reconstruction of ES2022's execution, under `hMGU`. Not here:
the symmetry of `⊥^R`, which is in `RootsOrthogonality`; orthogonals and behaviours
(Defs 5.10–5.11), which are in `Behaviours`; and Lemma 5.2, which fails as printed
(#194). For the tests of well-formed cut-free proof-structures against their vehicles,
Lemma 5.2 holds for `⊥^fin` and `⊥^1`, on sets of entries (`ProofStructureOrthogonality`)
and counting classes (`ProofStructureTestClasses`), and for structures with cuts too
(`ProofStructureTestCuts`).
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature}

/-! ## The size of an execution, in two readings -/

/-- A set of entries is **finite**: its entries all lie in one list. -/
def FiniteEntries (E : UnorderedAlphaStar σ → Prop) : Prop :=
  ∃ L : List (UnorderedAlphaStar σ), ∀ s, E s → s ∈ L

/-- A set of entries has **exactly one** element. -/
def SingleEntry (E : UnorderedAlphaStar σ → Prop) : Prop :=
  ∃ s, ∀ s', E s' ↔ s' = s

/-- **Finitely many classes**: the correct saturated classes of `Φ` for `A` all lie in
one list. -/
def RawConstellation.FiniteClasses (Φ : RawConstellation σ) (A : Bool → Nat → Prop) : Prop :=
  ∃ L : List (RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Φ) A), ∀ d, d ∈ L

/-- **Exactly one class**: `Φ` has one correct saturated class for `A`. -/
def RawConstellation.SingleClass (Φ : RawConstellation σ) (A : Bool → Nat → Prop) : Prop :=
  ∃ d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Φ) A, ∀ d', d' = d

section Readings

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
  {Φ : RawConstellation σ} {A : Bool → Nat → Prop}

/-- **Finitely many classes give finitely many entries**, one for each class. -/
theorem finiteEntries_of_finiteClasses (h : Φ.FiniteClasses A) :
    FiniteEntries (rayInjectiveExecutionEntries hMGU Φ A) := by
  obtain ⟨L, hL⟩ := h
  refine ⟨L.map (rayInjectiveExecution hMGU), fun s hs => ?_⟩
  obtain ⟨d, rfl⟩ := hs
  exact List.mem_map_of_mem (hL d)

/-- **One class gives one entry**, its own. -/
theorem singleEntry_of_singleClass (h : Φ.SingleClass A) :
    SingleEntry (rayInjectiveExecutionEntries hMGU Φ A) := by
  obtain ⟨d, hd⟩ := h
  refine ⟨rayInjectiveExecution hMGU d, fun s => ⟨?_, ?_⟩⟩
  · rintro ⟨d', rfl⟩
    rw [hd d']
  · rintro rfl
    exact ⟨d, rfl⟩

end Readings

/-- **Finitely many classes, in every equivalent presentation**: the classes
correspond (#166). -/
theorem RawConstellation.FiniteClasses.of_presentationEquiv {Φ Φ' : RawConstellation σ}
    {A : Bool → Nat → Prop} (e : Φ.PresentationEquiv Φ') (h : Φ.FiniteClasses A) :
    Φ'.FiniteClasses A := by
  obtain ⟨L, hL⟩ := h
  let b := RayInjectiveCorrectSaturatedDiagram.transportBijection (A := A) e
  refine ⟨L.map b.forward, fun d => ?_⟩
  rw [← b.rightInv d]
  exact List.mem_map_of_mem (hL (b.backward d))

/-- **Exactly one class, in every equivalent presentation.** -/
theorem RawConstellation.SingleClass.of_presentationEquiv {Φ Φ' : RawConstellation σ}
    {A : Bool → Nat → Prop} (e : Φ.PresentationEquiv Φ') (h : Φ.SingleClass A) :
    Φ'.SingleClass A := by
  obtain ⟨d, hd⟩ := h
  let b := RayInjectiveCorrectSaturatedDiagram.transportBijection (A := A) e
  refine ⟨b.forward d, fun d' => ?_⟩
  rw [← b.rightInv d', hd (b.backward d')]

/-- **Finitely many classes, for every selection with the same links**: the classes for the two
selections correspond (`RayInjectiveCorrectSaturatedDiagram.reselectBijection`). -/
theorem RawConstellation.FiniteClasses.of_sameLinks {Φ : RawConstellation σ}
    {S S' : Bool → Nat → Prop} (h : Φ.SameLinks S S') (hs : Φ.FiniteClasses S) :
    Φ.FiniteClasses S' := by
  obtain ⟨L, hL⟩ := hs
  let e := RayInjectiveCorrectSaturatedDiagram.reselectBijection h
  exact ⟨L.map e.forward, fun d => by rw [← e.rightInv d]; exact List.mem_map_of_mem (hL _)⟩

/-- **Exactly one class, for every selection with the same links.** -/
theorem RawConstellation.SingleClass.of_sameLinks {Φ : RawConstellation σ}
    {S S' : Bool → Nat → Prop} (h : Φ.SameLinks S S') (hs : Φ.SingleClass S) :
    Φ.SingleClass S' := by
  obtain ⟨d, hd⟩ := hs
  let e := RayInjectiveCorrectSaturatedDiagram.reselectBijection h
  exact ⟨e.forward d, fun d' => by rw [← e.rightInv d', hd (e.backward d')]⟩

/-! ## The star of uncoloured rays -/

/-- **Whether a colour occurs in a term**, anywhere in it. -/
def Term.hasColour : Term σ → Bool
  | .var _ => false
  | .app (.plain _) args => (List.finRange _).any fun i => (args i).hasColour
  | .app (.colour _ _ _) _ => true

/-- The rays of a star of `n` rays, in order. -/
def starRays : (n : Nat) → (Fin n → Term σ) → List (Term σ)
  | 0, _ => []
  | n + 1, f => f 0 :: starRays n (fun i => f i.succ)

/-- The **uncoloured rays** of the stars below `N`: in order of index, each star's rays
in order, keeping the rays in which no colour occurs, with their variables as they
are. -/
def RawConstellation.rootRays (Φ : RawConstellation σ) (N : Nat) : List (Term σ) :=
  (List.range N).flatMap fun i =>
    match Φ i with
    | none => []
    | some s => (starRays s.1 s.2).filter fun t => !t.hasColour

/-- **The star of uncoloured rays** of `Φ`, `Roots(Φ)` in ES2022 Def 5.1 and thesis
§69.4, as printed: the uncoloured rays of the stars below `N`, in one star, with
their variables as they are, so that variables of different stars with one name are
identified. -/
def RawConstellation.roots (Φ : RawConstellation σ) (N : Nat) : UnorderedAlphaStar σ :=
  Quotient.mk _ ⟨(Φ.rootRays N).length, fun k => (Φ.rootRays N).get k⟩

/-- The uncoloured rays below `N + 1` are those below `N`, then those of the star at
`N`. -/
theorem RawConstellation.rootRays_succ (Φ : RawConstellation σ) (N : Nat) :
    Φ.rootRays (N + 1) = Φ.rootRays N ++
      (match Φ N with
        | none => []
        | some s => (starRays s.1 s.2).filter fun t => !t.hasColour) := by
  simp only [RawConstellation.rootRays, List.range_succ, List.flatMap_append,
    List.flatMap_cons, List.flatMap_nil, List.append_nil]

/-- **Beyond a bound of the support, no more uncoloured rays.** -/
theorem RawConstellation.rootRays_of_supportBelow {Φ : RawConstellation σ} {N : Nat}
    (h : Φ.SupportBelow N) : ∀ d, Φ.rootRays (N + d) = Φ.rootRays N
  | 0 => rfl
  | d + 1 => by
    have hn : Φ (N + d) = none := by
      cases hΦ : Φ (N + d) with
      | none => rfl
      | some s =>
          have hlt := h (N + d) (by rw [hΦ]; rfl)
          omega
    rw [← Nat.add_assoc, RawConstellation.rootRays_succ, hn,
      RawConstellation.rootRays_of_supportBelow h d]
    exact List.append_nil _

/-- **The star of uncoloured rays does not depend on the bound** of the support. -/
theorem RawConstellation.roots_eq_of_supportBelow {Φ : RawConstellation σ} {N₁ N₂ : Nat}
    (h₁ : Φ.SupportBelow N₁) (h₂ : Φ.SupportBelow N₂) : Φ.roots N₁ = Φ.roots N₂ := by
  have key : ∀ {M M' : Nat}, Φ.SupportBelow M → M ≤ M' → Φ.rootRays M' = Φ.rootRays M := by
    intro M M' hM hle
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    exact RawConstellation.rootRays_of_supportBelow hM d
  unfold RawConstellation.roots
  rcases Nat.le_total N₁ N₂ with h | h
  · rw [key h₁ h]
  · rw [key h₂ h]

/-! ## The orthogonality relations -/

section Relations

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
  (A : Bool → Nat → Prop)

/-- **`⊥^fin`, on sets of entries** (ES2022 Def 5.1): `Ex_A(Φ₁ ⊎ Φ₂)` has finitely many
entries. -/
def OrthogonalFin (Φ₁ Φ₂ : RawConstellation σ) : Prop :=
  FiniteEntries (rayInjectiveExecutionEntries hMGU (Φ₁.disjointUnion Φ₂) A)

/-- **`⊥^1`, on sets of entries** (ES2022 Def 5.1): `Ex_A(Φ₁ ⊎ Φ₂)` has exactly one
entry. -/
def OrthogonalOne (Φ₁ Φ₂ : RawConstellation σ) : Prop :=
  SingleEntry (rayInjectiveExecutionEntries hMGU (Φ₁.disjointUnion Φ₂) A)

/-- **`⊥^R`, on sets of entries** (ES2022 Def 5.1, thesis §69.4): `Ex_A(Φ₁ ⊎ Φ₂)` has
exactly one entry, the star of uncoloured rays of `Φ₁ ⊎ Φ₂`, taken below a bound of
its support (which bound does not matter, `RawConstellation.roots_eq_of_supportBelow`). -/
def OrthogonalRoots (Φ₁ Φ₂ : RawConstellation σ) : Prop :=
  ∃ N, (Φ₁.disjointUnion Φ₂).SupportBelow N ∧
    ∀ s, rayInjectiveExecutionEntries hMGU (Φ₁.disjointUnion Φ₂) A s ↔
      s = (Φ₁.disjointUnion Φ₂).roots N

/-- **`⊥^R`, counting classes** (thesis §69.4 with §52.3's abstract execution):
`Φ₁ ⊎ Φ₂` has exactly one correct saturated class for `A`, and its entry is the star of
uncoloured rays. -/
def OrthogonalRootsClasses (Φ₁ Φ₂ : RawConstellation σ) : Prop :=
  ∃ N, (Φ₁.disjointUnion Φ₂).SupportBelow N ∧
    ∃ d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw (Φ₁.disjointUnion Φ₂)) A,
      (∀ d', d' = d) ∧ rayInjectiveExecution hMGU d = (Φ₁.disjointUnion Φ₂).roots N

end Relations

/-- **`⊥^fin`, counting classes** (thesis §69.4): `Φ₁ ⊎ Φ₂` has finitely many correct
saturated classes for `A`. -/
def OrthogonalFinClasses (A : Bool → Nat → Prop) (Φ₁ Φ₂ : RawConstellation σ) : Prop :=
  (Φ₁.disjointUnion Φ₂).FiniteClasses A

/-- **`⊥^1`, counting classes** (thesis §69.4: `|AEx_C(Φ₁ ⊎ Φ₂)| = 1`): `Φ₁ ⊎ Φ₂` has
exactly one correct saturated class for `A`. -/
def OrthogonalOneClasses (A : Bool → Nat → Prop) (Φ₁ Φ₂ : RawConstellation σ) : Prop :=
  (Φ₁.disjointUnion Φ₂).SingleClass A

section Properties

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
  (A : Bool → Nat → Prop)

/-- **Counting classes implies counting entries**, for `⊥^fin`. -/
theorem OrthogonalFinClasses.orthogonalFin {Φ₁ Φ₂ : RawConstellation σ}
    (h : OrthogonalFinClasses A Φ₁ Φ₂) : OrthogonalFin hMGU A Φ₁ Φ₂ :=
  finiteEntries_of_finiteClasses hMGU h

/-- **Counting classes implies counting entries**, for `⊥^1`. -/
theorem OrthogonalOneClasses.orthogonalOne {Φ₁ Φ₂ : RawConstellation σ}
    (h : OrthogonalOneClasses A Φ₁ Φ₂) : OrthogonalOne hMGU A Φ₁ Φ₂ :=
  singleEntry_of_singleClass hMGU h

/-- **Counting classes implies counting entries**, for `⊥^R`. -/
theorem OrthogonalRootsClasses.orthogonalRoots {Φ₁ Φ₂ : RawConstellation σ}
    (h : OrthogonalRootsClasses hMGU A Φ₁ Φ₂) : OrthogonalRoots hMGU A Φ₁ Φ₂ := by
  obtain ⟨N, hN, d, hd, hroots⟩ := h
  refine ⟨N, hN, fun s => ⟨?_, ?_⟩⟩
  · rintro ⟨d', rfl⟩
    rw [hd d', hroots]
  · rintro rfl
    exact ⟨d, hroots⟩

/-- **`⊥^R` implies `⊥^1`**, in the reading on sets. -/
theorem OrthogonalRoots.orthogonalOne {Φ₁ Φ₂ : RawConstellation σ}
    (h : OrthogonalRoots hMGU A Φ₁ Φ₂) : OrthogonalOne hMGU A Φ₁ Φ₂ :=
  let ⟨_, _, hroots⟩ := h
  ⟨_, hroots⟩

/-- **`⊥^fin` is symmetric**, on sets of entries. -/
theorem orthogonalFin_comm (Φ₁ Φ₂ : RawConstellation σ) :
    OrthogonalFin hMGU A Φ₁ Φ₂ ↔ OrthogonalFin hMGU A Φ₂ Φ₁ := by
  unfold OrthogonalFin
  rw [rayInjectiveExecutionEntries_presentationEquiv hMGU
    (RawConstellation.disjointUnion_comm Φ₁ Φ₂)]

/-- **`⊥^1` is symmetric**, on sets of entries. -/
theorem orthogonalOne_comm (Φ₁ Φ₂ : RawConstellation σ) :
    OrthogonalOne hMGU A Φ₁ Φ₂ ↔ OrthogonalOne hMGU A Φ₂ Φ₁ := by
  unfold OrthogonalOne
  rw [rayInjectiveExecutionEntries_presentationEquiv hMGU
    (RawConstellation.disjointUnion_comm Φ₁ Φ₂)]

/-- **`⊥^fin` is symmetric**, counting classes. -/
theorem orthogonalFinClasses_comm (Φ₁ Φ₂ : RawConstellation σ) :
    OrthogonalFinClasses A Φ₁ Φ₂ ↔ OrthogonalFinClasses A Φ₂ Φ₁ :=
  ⟨RawConstellation.FiniteClasses.of_presentationEquiv
      (RawConstellation.disjointUnion_comm Φ₁ Φ₂),
    RawConstellation.FiniteClasses.of_presentationEquiv
      (RawConstellation.disjointUnion_comm Φ₂ Φ₁)⟩

/-- **`⊥^1` is symmetric**, counting classes. -/
theorem orthogonalOneClasses_comm (Φ₁ Φ₂ : RawConstellation σ) :
    OrthogonalOneClasses A Φ₁ Φ₂ ↔ OrthogonalOneClasses A Φ₂ Φ₁ :=
  ⟨RawConstellation.SingleClass.of_presentationEquiv
      (RawConstellation.disjointUnion_comm Φ₁ Φ₂),
    RawConstellation.SingleClass.of_presentationEquiv
      (RawConstellation.disjointUnion_comm Φ₂ Φ₁)⟩

end Properties

end TranscendentalSyntax.SourceStellar
