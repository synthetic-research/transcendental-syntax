import TranscendentalSyntax.Orthogonality
import TranscendentalSyntax.PartialExecutionUnion

/-!
# Behaviours

ES2022 §5.2 groups constellations by how they interact. For a symmetric orthogonality
relation `⊥`:
- a **pre-behaviour** (Def 5.10) is a set of constellations, and its **orthogonal**
  `A^⊥ = {Φ′ | ∀Φ ∈ A, Φ ⊥ Φ′}` is the set of constellations orthogonal to all of them;
- a **behaviour** (Def 5.11) is a pre-behaviour `A = B^⊥` for some pre-behaviour `B`, its
  tests;
- **Prop 5.13** (bi-orthogonal closure): `A` is a behaviour exactly when `A = A^⊥⊥`;
- **Lemma 5.12** (invariance of typing under execution): for a behaviour `A`, `Φ ∈ A` if and
  only if `Ex(Φ) ∈ A`. Its proof: `A = A^⊥⊥`, so `A` is characterised by the tests `A^⊥`,
  and Lemma 5.2 makes each test see `Φ` and `Ex(Φ)` alike.

This module states them for the library's ray-injective execution, for #204's `⊥^fin` and
`⊥^1` read on sets of entries.
- **For any symmetric relation** (`PreBehaviour`, `PreBehaviour.orthogonal`,
  `PreBehaviour.IsBehaviour`): `A ⊆ A^⊥⊥` (`PreBehaviour.subset_biorthogonal`), the
  orthogonal reverses inclusion (`PreBehaviour.orthogonal_antitone`),
  `A^⊥⊥⊥ = A^⊥` (`PreBehaviour.triorthogonal`), and Prop 5.13
  (`PreBehaviour.isBehaviour_iff`). Lemma 5.12 holds whenever every test of `A` sees `Φ`
  and `Ψ` alike (`PreBehaviour.mem_iff_of_tests`); for `A = T^⊥` it is enough that every
  test of `T` does (`PreBehaviour.mem_orthogonal_iff`).
- **For `⊥^fin` and `⊥^1` on sets** (`OrthogonalFin`, `OrthogonalOne`, #204), which are
  symmetric:
  - Lemma 5.2's identity `Ex(Ex(Φ) ⊎ Φ′) = Ex(Φ ⊎ Φ′)`, read on the sets of entries, makes
    `Φ′` see `Φ` and `Ex(Φ)` alike (`orthogonalFin_iff_of_entries`,
    `orthogonalOne_iff_of_entries`). So **Lemma 5.12 holds, on sets, under Lemma 5.2's
    identity for every test** (`lemma5_12_orthogonalFin_of_entries`,
    `lemma5_12_orthogonalOne_of_entries`, and their forms through `A^⊥`).
  - **Membership in a behaviour does not depend on the presentation**
    (`orthogonal_orthogonalFin_presentationEquiv`, `isBehaviour_orthogonalFin_presentationEquiv`,
    and the same for `⊥^1`): the entries of a union are invariant under equivalence of
    presentations (#191).
  - **Under #195's conditions** (`lemma5_12_orthogonalFin_of_noSelectedRay`,
    `lemma5_12_orthogonalOne_of_noSelectedRay`). Execute `Φ` for its own colours `B`, and
    orthogonality for `A ∪ B`. In #184's fragment (objective rays, disjoint selections
    closed under `op`), with semantic separation (H1′) and normalisation (H2) for `B` on
    `Φ`, and tests that are objective with no ray coloured in `B`, `Φ` is in a behaviour
    with those tests exactly when `Ex_B(Φ)` is. When `B` and `A ∪ B` give the same links on
    `Φ`, as when `Φ` has no link for `A`, that is `Ex_{A∪B}(Φ)`, the execution with the
    orthogonality's own colours (`lemma5_12_orthogonalFin_of_sameLinks`,
    `lemma5_12_orthogonalOne_of_sameLinks`).

**ES2022's Lemma 5.12 fails on sets of entries.** Its proof needs Lemma 5.2 for every
test, and Lemma 5.2 fails there (#194). In `BehavioursExamples` (`Calibration`), the
behaviour `{[−c]}^⊥` for `⊥^1` contains #194's `Φ = [+c] + [−c]` but not `Ex(Φ)`. This
refutes the lemma only under the literal set-of-distinct-entries reading of the execution
(ES2022 Def 2.27 writes a set, but keeps multiplicities after it, as thesis §52.3 does).
In that fixture both sides fail when classes are counted, since `Φ ⊎ [−c]` and
`Ex(Φ) ⊎ [−c]` each have two classes (by hand). Counting classes, the lemma fails too, as
`BehavioursClassesExamples` (`Calibration`) checks (#30): for `A = {[−c, −d]}^⊥`, with `⊥^1`
or `⊥^fin`, the constellation `Φ = [+c, +d] + [−c]` is not in `A`, since `Φ ⊎ [−c, −d]` has a
closed correct saturated class for every even cycle, but `Ex(Φ)`, which presents `[+d]`, is,
since `[+d] ⊎ [−c, −d]` has one class. The thesis's analogue, §69.31 (tel-04179276v2), assumes
`⋒_C(Φ, Φ′) = ∅` for every test `Φ′ ∈ A^⊥`. Its `⋒` is §64.7's set of shared *rays*, the
rays reachable from both constellations. #194's fixture shares `+c`, so §69.31's premise
excludes it, as it does for Lemma 64.9 (#194). ES2022's Lemma 5.12 states no such
premise, and ES2022's Def 3.15, the shared-*variable* condition of its Lemma 5.2, does not
see a ray without variables.

Scope: the ray-injective reconstruction of ES2022's execution, under `hMGU`. `⊥^fin` and
`⊥^1` are read on sets of entries. Counting classes, as the thesis's readings do,
`ProofStructureTestClasses` proves Lemma 5.12 for the test of a well-formed cut-free
proof-structure and the behaviour `{Ψ}^⊥` of its vehicle
(`ProofStructure.test_lemma5_12_orthogonalFinClasses`,
`ProofStructure.test_lemma5_12_orthogonalOneClasses`). `⊥^R` is in `RootsOrthogonality`:
#135 kept it on presentations, as printed, and its behaviours do distinguish equivalent
presentations. Pre-behaviours are sets of raw constellations, as presented; for `⊥^fin`
and `⊥^1`, behaviours do not distinguish equivalent presentations.
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature}

/-! ## Pre-behaviours, orthogonals and behaviours -/

section Generic

/-- **A pre-behaviour** (ES2022 Def 5.10): a set of constellations, here of raw
constellations. -/
abbrev PreBehaviour (σ : Signature) := RawConstellation σ → Prop

variable (O : RawConstellation σ → RawConstellation σ → Prop)

/-- **The orthogonal** `A^⊥` of a pre-behaviour, for a relation `O`: the constellations
`Φ′` with `O Φ Φ′` for every `Φ` in `A`. -/
def PreBehaviour.orthogonal (A : PreBehaviour σ) : PreBehaviour σ :=
  fun Φ' => ∀ Φ, A Φ → O Φ Φ'

/-- **A behaviour** (ES2022 Def 5.11): the orthogonal of some pre-behaviour, its tests. -/
def PreBehaviour.IsBehaviour (A : PreBehaviour σ) : Prop :=
  ∃ T : PreBehaviour σ, A = PreBehaviour.orthogonal O T

variable {O}

/-- **The orthogonal reverses inclusion.** -/
theorem PreBehaviour.orthogonal_antitone {A B : PreBehaviour σ} (h : ∀ Φ, A Φ → B Φ) :
    ∀ Φ, PreBehaviour.orthogonal O B Φ → PreBehaviour.orthogonal O A Φ :=
  fun _ hΦ Ψ hΨ => hΦ Ψ (h Ψ hΨ)

/-- **Every pre-behaviour lies in its bi-orthogonal**, for a symmetric relation. -/
theorem PreBehaviour.subset_biorthogonal (hO : ∀ Φ Ψ, O Φ Ψ → O Ψ Φ) (A : PreBehaviour σ) :
    ∀ Φ, A Φ → PreBehaviour.orthogonal O (PreBehaviour.orthogonal O A) Φ :=
  fun Φ hΦ Ψ hΨ => hO Φ Ψ (hΨ Φ hΦ)

/-- **`A^⊥⊥⊥ = A^⊥`**, for a symmetric relation. -/
theorem PreBehaviour.triorthogonal (hO : ∀ Φ Ψ, O Φ Ψ → O Ψ Φ) (A : PreBehaviour σ) :
    PreBehaviour.orthogonal O
        (PreBehaviour.orthogonal O (PreBehaviour.orthogonal O A)) =
      PreBehaviour.orthogonal O A :=
  funext fun Φ => propext
    ⟨PreBehaviour.orthogonal_antitone (PreBehaviour.subset_biorthogonal hO A) Φ,
      PreBehaviour.subset_biorthogonal hO (PreBehaviour.orthogonal O A) Φ⟩

/-- **ES2022 Prop 5.13 (bi-orthogonal closure)**: a pre-behaviour is a behaviour exactly
when it is its own bi-orthogonal, for a symmetric relation. -/
theorem PreBehaviour.isBehaviour_iff (hO : ∀ Φ Ψ, O Φ Ψ → O Ψ Φ) (A : PreBehaviour σ) :
    PreBehaviour.IsBehaviour O A ↔
      A = PreBehaviour.orthogonal O (PreBehaviour.orthogonal O A) := by
  constructor
  · rintro ⟨T, rfl⟩
    exact (PreBehaviour.triorthogonal hO T).symm
  · intro h
    exact ⟨PreBehaviour.orthogonal O A, h⟩

/-- **Lemma 5.12 for `A = T^⊥`**: if every test of `T` sees `Φ` and `Ψ` alike, `Φ` is in
`T^⊥` exactly when `Ψ` is. -/
theorem PreBehaviour.mem_orthogonal_iff {T : PreBehaviour σ} {Φ Ψ : RawConstellation σ}
    (h : ∀ Φ', T Φ' → (O Φ' Φ ↔ O Φ' Ψ)) :
    PreBehaviour.orthogonal O T Φ ↔ PreBehaviour.orthogonal O T Ψ :=
  ⟨fun hΦ Φ' hΦ' => (h Φ' hΦ').mp (hΦ Φ' hΦ'),
    fun hΨ Φ' hΦ' => (h Φ' hΦ').mpr (hΨ Φ' hΦ')⟩

/-- **Lemma 5.12, through the tests `A^⊥`** (ES2022's proof): for a behaviour `A` of a
symmetric relation, if every test of `A` sees `Φ` and `Ψ` alike, `Φ` is in `A` exactly
when `Ψ` is. -/
theorem PreBehaviour.mem_iff_of_tests (hO : ∀ Φ Ψ, O Φ Ψ → O Ψ Φ) {A : PreBehaviour σ}
    (hA : PreBehaviour.IsBehaviour O A) {Φ Ψ : RawConstellation σ}
    (h : ∀ Φ', PreBehaviour.orthogonal O A Φ' → (O Φ' Φ ↔ O Φ' Ψ)) : A Φ ↔ A Ψ := by
  rw [(PreBehaviour.isBehaviour_iff hO A).mp hA]
  exact PreBehaviour.mem_orthogonal_iff h

end Generic

/-! ## `⊥^fin` and `⊥^1`, on sets of entries -/

section Entries

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
  (S : Bool → Nat → Prop)

/-- `⊥^fin` is symmetric (#204), as a relation. -/
theorem orthogonalFin_symm (Φ Ψ : RawConstellation σ) (h : OrthogonalFin hMGU S Φ Ψ) :
    OrthogonalFin hMGU S Ψ Φ :=
  (orthogonalFin_comm hMGU S Φ Ψ).mp h

/-- `⊥^1` is symmetric (#204), as a relation. -/
theorem orthogonalOne_symm (Φ Ψ : RawConstellation σ) (h : OrthogonalOne hMGU S Φ Ψ) :
    OrthogonalOne hMGU S Ψ Φ :=
  (orthogonalOne_comm hMGU S Φ Ψ).mp h

variable {S}

/-- **Lemma 5.2's identity makes a test see `Φ` and `Ψ` alike**, for `⊥^fin`: if `Ψ ⊎ Φ′`
and `Φ ⊎ Φ′` have the same entries, `Φ′ ⊥^fin Φ` exactly when `Φ′ ⊥^fin Ψ`. -/
theorem orthogonalFin_iff_of_entries {Φ Ψ Φ' : RawConstellation σ}
    (h : rayInjectiveExecutionEntries hMGU (Ψ.disjointUnion Φ') S =
      rayInjectiveExecutionEntries hMGU (Φ.disjointUnion Φ') S) :
    OrthogonalFin hMGU S Φ' Φ ↔ OrthogonalFin hMGU S Φ' Ψ := by
  rw [orthogonalFin_comm hMGU S Φ' Φ, orthogonalFin_comm hMGU S Φ' Ψ]
  unfold OrthogonalFin
  rw [h]

/-- **The same for `⊥^1`.** -/
theorem orthogonalOne_iff_of_entries {Φ Ψ Φ' : RawConstellation σ}
    (h : rayInjectiveExecutionEntries hMGU (Ψ.disjointUnion Φ') S =
      rayInjectiveExecutionEntries hMGU (Φ.disjointUnion Φ') S) :
    OrthogonalOne hMGU S Φ' Φ ↔ OrthogonalOne hMGU S Φ' Ψ := by
  rw [orthogonalOne_comm hMGU S Φ' Φ, orthogonalOne_comm hMGU S Φ' Ψ]
  unfold OrthogonalOne
  rw [h]

/-- **ES2022 Lemma 5.12 for `⊥^fin`, on sets, under Lemma 5.2's identity**: if
`Ex(Ψ ⊎ Φ′)` and `Ex(Φ ⊎ Φ′)` have the same entries for every test `Φ′` of `T`, `Φ` is in
the behaviour `T^⊥` exactly when `Ψ` is. With `Ψ = Ex(Φ)`, this is Lemma 5.12. -/
theorem lemma5_12_orthogonalFin_of_entries {T : PreBehaviour σ} {Φ Ψ : RawConstellation σ}
    (h : ∀ Φ', T Φ' → rayInjectiveExecutionEntries hMGU (Ψ.disjointUnion Φ') S =
      rayInjectiveExecutionEntries hMGU (Φ.disjointUnion Φ') S) :
    PreBehaviour.orthogonal (OrthogonalFin hMGU S) T Φ ↔
      PreBehaviour.orthogonal (OrthogonalFin hMGU S) T Ψ :=
  PreBehaviour.mem_orthogonal_iff fun Φ' hΦ' => orthogonalFin_iff_of_entries hMGU (h Φ' hΦ')

/-- **ES2022 Lemma 5.12 for `⊥^1`, on sets, under Lemma 5.2's identity.** -/
theorem lemma5_12_orthogonalOne_of_entries {T : PreBehaviour σ} {Φ Ψ : RawConstellation σ}
    (h : ∀ Φ', T Φ' → rayInjectiveExecutionEntries hMGU (Ψ.disjointUnion Φ') S =
      rayInjectiveExecutionEntries hMGU (Φ.disjointUnion Φ') S) :
    PreBehaviour.orthogonal (OrthogonalOne hMGU S) T Φ ↔
      PreBehaviour.orthogonal (OrthogonalOne hMGU S) T Ψ :=
  PreBehaviour.mem_orthogonal_iff fun Φ' hΦ' => orthogonalOne_iff_of_entries hMGU (h Φ' hΦ')

/-- **Lemma 5.12 for `⊥^fin` in ES2022's form**: for a behaviour `A`, under Lemma 5.2's
identity for every test of `A`, that is every member of `A^⊥`. -/
theorem lemma5_12_orthogonalFin_of_tests {A : PreBehaviour σ}
    (hA : PreBehaviour.IsBehaviour (OrthogonalFin hMGU S) A) {Φ Ψ : RawConstellation σ}
    (h : ∀ Φ', PreBehaviour.orthogonal (OrthogonalFin hMGU S) A Φ' →
      rayInjectiveExecutionEntries hMGU (Ψ.disjointUnion Φ') S =
        rayInjectiveExecutionEntries hMGU (Φ.disjointUnion Φ') S) :
    A Φ ↔ A Ψ :=
  PreBehaviour.mem_iff_of_tests (orthogonalFin_symm hMGU S) hA fun Φ' hΦ' =>
    orthogonalFin_iff_of_entries hMGU (h Φ' hΦ')

/-- **Lemma 5.12 for `⊥^1` in ES2022's form.** -/
theorem lemma5_12_orthogonalOne_of_tests {A : PreBehaviour σ}
    (hA : PreBehaviour.IsBehaviour (OrthogonalOne hMGU S) A) {Φ Ψ : RawConstellation σ}
    (h : ∀ Φ', PreBehaviour.orthogonal (OrthogonalOne hMGU S) A Φ' →
      rayInjectiveExecutionEntries hMGU (Ψ.disjointUnion Φ') S =
        rayInjectiveExecutionEntries hMGU (Φ.disjointUnion Φ') S) :
    A Φ ↔ A Ψ :=
  PreBehaviour.mem_iff_of_tests (orthogonalOne_symm hMGU S) hA fun Φ' hΦ' =>
    orthogonalOne_iff_of_entries hMGU (h Φ' hΦ')

/-! ### Behaviours do not distinguish equivalent presentations -/

/-- **Membership in an orthogonal for `⊥^fin` does not depend on the presentation**: the
entries of `Φ′ ⊎ Ψ` and `Φ′ ⊎ Ψ′` agree when `Ψ` and `Ψ′` are equivalent presentations. -/
theorem orthogonal_orthogonalFin_presentationEquiv {T : PreBehaviour σ}
    {Ψ Ψ' : RawConstellation σ} (e : Ψ.PresentationEquiv Ψ') :
    PreBehaviour.orthogonal (OrthogonalFin hMGU S) T Ψ ↔
      PreBehaviour.orthogonal (OrthogonalFin hMGU S) T Ψ' :=
  PreBehaviour.mem_orthogonal_iff fun Φ' _ => by
    unfold OrthogonalFin
    rw [rayInjectiveExecutionEntries_presentationEquiv hMGU
      ((RawConstellation.PresentationEquiv.refl Φ').disjointUnion e)]

/-- **The same for `⊥^1`.** -/
theorem orthogonal_orthogonalOne_presentationEquiv {T : PreBehaviour σ}
    {Ψ Ψ' : RawConstellation σ} (e : Ψ.PresentationEquiv Ψ') :
    PreBehaviour.orthogonal (OrthogonalOne hMGU S) T Ψ ↔
      PreBehaviour.orthogonal (OrthogonalOne hMGU S) T Ψ' :=
  PreBehaviour.mem_orthogonal_iff fun Φ' _ => by
    unfold OrthogonalOne
    rw [rayInjectiveExecutionEntries_presentationEquiv hMGU
      ((RawConstellation.PresentationEquiv.refl Φ').disjointUnion e)]

/-- **So a behaviour for `⊥^fin` does not distinguish equivalent presentations.** -/
theorem isBehaviour_orthogonalFin_presentationEquiv {A : PreBehaviour σ}
    (hA : PreBehaviour.IsBehaviour (OrthogonalFin hMGU S) A) {Ψ Ψ' : RawConstellation σ}
    (e : Ψ.PresentationEquiv Ψ') : A Ψ ↔ A Ψ' := by
  obtain ⟨T, rfl⟩ := hA
  exact orthogonal_orthogonalFin_presentationEquiv hMGU e

/-- **The same for `⊥^1`.** -/
theorem isBehaviour_orthogonalOne_presentationEquiv {A : PreBehaviour σ}
    (hA : PreBehaviour.IsBehaviour (OrthogonalOne hMGU S) A) {Ψ Ψ' : RawConstellation σ}
    (e : Ψ.PresentationEquiv Ψ') : A Ψ ↔ A Ψ' := by
  obtain ⟨T, rfl⟩ := hA
  exact orthogonal_orthogonalOne_presentationEquiv hMGU e

end Entries

/-! ## Lemma 5.12 under #195's conditions -/

section Union

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
  {Φ : RawConstellation σ} {A B : Bool → Nat → Prop}

/-- **Lemma 5.12 for `⊥^fin`, on sets, under #195's conditions.** Execute `Φ` for its own
colours `B`, and orthogonality for `A ∪ B`. In #184's fragment, with H1′ and H2 for `B` on
`Φ`, if every test of `T` is objective and has no ray coloured in `B`, then `Φ` is in the
behaviour `T^⊥` exactly when `Ex_B(Φ)` is: #195's Lemma 3.17 with `Φ′` gives each test
Lemma 5.2's identity. -/
theorem lemma5_12_orthogonalFin_of_noSelectedRay (hobj : Φ.Objective) (hA : OpClosed A)
    (hB : OpClosed B) (hdisj : ∀ p f, A p f → ¬ B p f) (hren : Φ.RenamesSelected A B)
    (hnorm : Φ.Normalising B) {T : PreBehaviour σ}
    (hT : ∀ Φ', T Φ' → Φ'.Objective ∧ Φ'.NoSelectedRay B) :
    PreBehaviour.orthogonal (OrthogonalFin hMGU (fun p f => A p f ∨ B p f)) T Φ ↔
      PreBehaviour.orthogonal (OrthogonalFin hMGU (fun p f => A p f ∨ B p f)) T
        (rayInjectiveExecutionRaw hMGU Φ B) :=
  lemma5_12_orthogonalFin_of_entries hMGU fun Φ' hΦ' =>
    rayInjectiveExecutionEntries_expansion_disjointUnion hMGU hobj (hT Φ' hΦ').1 hA hB hdisj
      hren hnorm (hT Φ' hΦ').2

/-- **Lemma 5.12 for `⊥^1`, on sets, under #195's conditions.** -/
theorem lemma5_12_orthogonalOne_of_noSelectedRay (hobj : Φ.Objective) (hA : OpClosed A)
    (hB : OpClosed B) (hdisj : ∀ p f, A p f → ¬ B p f) (hren : Φ.RenamesSelected A B)
    (hnorm : Φ.Normalising B) {T : PreBehaviour σ}
    (hT : ∀ Φ', T Φ' → Φ'.Objective ∧ Φ'.NoSelectedRay B) :
    PreBehaviour.orthogonal (OrthogonalOne hMGU (fun p f => A p f ∨ B p f)) T Φ ↔
      PreBehaviour.orthogonal (OrthogonalOne hMGU (fun p f => A p f ∨ B p f)) T
        (rayInjectiveExecutionRaw hMGU Φ B) :=
  lemma5_12_orthogonalOne_of_entries hMGU fun Φ' hΦ' =>
    rayInjectiveExecutionEntries_expansion_disjointUnion hMGU hobj (hT Φ' hΦ').1 hA hB hdisj
      hren hnorm (hT Φ' hΦ').2

/-- **With the orthogonality's own colours**: when `B` and `A ∪ B` give the same links on
`Φ`, as when `Φ` has no link for `A`, `Ex_B(Φ)` and `Ex_{A∪B}(Φ)` are equivalent
presentations (#191), so `Φ` is in `T^⊥` exactly when `Ex_{A∪B}(Φ)` is, for `⊥^fin`. -/
theorem lemma5_12_orthogonalFin_of_sameLinks (hobj : Φ.Objective) (hA : OpClosed A)
    (hB : OpClosed B) (hdisj : ∀ p f, A p f → ¬ B p f) (hren : Φ.RenamesSelected A B)
    (hnorm : Φ.Normalising B) (hsame : Φ.SameLinks B (fun p f => A p f ∨ B p f))
    {T : PreBehaviour σ} (hT : ∀ Φ', T Φ' → Φ'.Objective ∧ Φ'.NoSelectedRay B) :
    PreBehaviour.orthogonal (OrthogonalFin hMGU (fun p f => A p f ∨ B p f)) T Φ ↔
      PreBehaviour.orthogonal (OrthogonalFin hMGU (fun p f => A p f ∨ B p f)) T
        (rayInjectiveExecutionRaw hMGU Φ (fun p f => A p f ∨ B p f)) :=
  (lemma5_12_orthogonalFin_of_noSelectedRay hMGU hobj hA hB hdisj hren hnorm hT).trans
    (orthogonal_orthogonalFin_presentationEquiv hMGU
      (rayInjectiveExecutionRaw_reselect hMGU hsame))

/-- **The same for `⊥^1`.** -/
theorem lemma5_12_orthogonalOne_of_sameLinks (hobj : Φ.Objective) (hA : OpClosed A)
    (hB : OpClosed B) (hdisj : ∀ p f, A p f → ¬ B p f) (hren : Φ.RenamesSelected A B)
    (hnorm : Φ.Normalising B) (hsame : Φ.SameLinks B (fun p f => A p f ∨ B p f))
    {T : PreBehaviour σ} (hT : ∀ Φ', T Φ' → Φ'.Objective ∧ Φ'.NoSelectedRay B) :
    PreBehaviour.orthogonal (OrthogonalOne hMGU (fun p f => A p f ∨ B p f)) T Φ ↔
      PreBehaviour.orthogonal (OrthogonalOne hMGU (fun p f => A p f ∨ B p f)) T
        (rayInjectiveExecutionRaw hMGU Φ (fun p f => A p f ∨ B p f)) :=
  (lemma5_12_orthogonalOne_of_noSelectedRay hMGU hobj hA hB hdisj hren hnorm hT).trans
    (orthogonal_orthogonalOne_presentationEquiv hMGU
      (rayInjectiveExecutionRaw_reselect hMGU hsame))

end Union

end TranscendentalSyntax.SourceStellar
