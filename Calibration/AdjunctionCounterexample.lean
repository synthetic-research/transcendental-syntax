import Calibration.AssociativityCounterexample
import Calibration.BehavioursClassesExamples

/-!
# The adjunction fails under its printed premises

ES2022 Cor 5.22 (p. 51) states that for constellations `Φf`, `Φa` and `Φb` with
`Φa ⋒_A Φb = ∅` (Def 3.15, shared variables), `Φf ⊥_A Φa ⊎ Φb` exactly when
`Ex_A(Φf ⊎ Φa) ⊥_A Φb`. Thesis §69.46 states the same under `⋒_C(Φa, Φb) = ∅`, with
§64.7's shared rays. Both derive it from the trefoil property (ES2022 Thm 5.21, thesis
§69.44), whose premise is about all three constellations. ES2022 Prop 5.23, the
alternative linear implication (thesis §69.48), rests on the adjunction.

This module gives two triples that meet both premises, read as printed, and fail the
conclusion. In each, `Φa` and `Φb` have no variable and no link between them, and they
compete for the same ray `+c` of `Φf`.
- **On sets of entries, for `⊥^1`** (ES2022 Def 5.1, with Def 2.27's execution as a set),
  with `AssociativityCounterexample`'s stars `Φf = [+c]` and `Φa = Φb = [−c]`
  (`Sets.adjunction_fails`):
  - `Φf ⊎ (Φa ⊎ Φb)` has exactly the entry `[]` (`Sets.union_entries`), so
    `Φf ⊥^1 Φa ⊎ Φb`;
  - `Ex(Φf ⊎ Φa) ⊎ Φb` has both `[]` and `[−c]`, so `Ex(Φf ⊎ Φa) ⊥^1 Φb` fails
    (`AssociativityCounterexample.trefoil_fails`).
- **Counting classes, for `⊥^fin` and `⊥^1`** (thesis §69.4), with
  `BehavioursClassesExamples`'s stars `Φf = [+c, +d]`, `Φa = [−c]` and `Φb = [−c, −d]`
  (`Classes.adjunction_fails_fin`, `Classes.adjunction_fails_one`):
  - `Φf ⊎ (Φa ⊎ Φb)` is `[+c, +d] + [−c] ⊎ [−c, −d]` up to presentation
    (`Classes.unionEquiv`), which has infinitely many classes, the covers of a 2-cycle, so
    `Φf ⊥ Φa ⊎ Φb` fails;
  - `Ex(Φf ⊎ Φa)` presents `[+d]`, and `[+d] ⊎ [−c, −d]` has one class, so
    `Ex(Φf ⊎ Φa) ⊥ Φb` holds.

The premises:
- **ES2022's.** No ray of either triple has a variable
  (`AssociativityCounterexample.no_variable`, `Classes.no_variable`). Def 3.15's
  `Φa ⋒_A Φb` collects variables `X ∈ vars(r′)`, so it is empty. Def 3.15 is not formalised:
  that step is a reading of the definition, not a theorem.
- **The thesis's.** Nothing links in `Φa ⊎ Φb`, whose rays all have one polarity
  (`AssociativityCounterexample.no_link`, `Classes.no_link_between`). So in §64.4's
  interaction map of `Φa ⊎ Φb` no path leaves `Φa`'s ray, and §64.7's `⋒_C(Φa, Φb)` is
  empty. §64.7 is not formalised either: that step is a reading, not a theorem.

What breaks is the step to the trefoil property: `Φf`'s `+c` can be linked to both `Φa`
and `Φb`, so, read as printed, it is shared by the three constellations. So these triples
show that `Φa` and `Φb` not interacting does not rule out competition for a ray of `Φf`.
The locality premise of #58's plan for B1.4(b) forbids that competition; whether it
suffices, and whether it is needed, is not shown here.

What these triples do not show:
- **Prop 5.23 itself**, whose proof applies the adjunction to every test of a behaviour.
- **The first triple counting classes.** Both sides have two classes, so `⊥^1` fails on
  both, as in `AssociativityCounterexample`.
- **`⊥^R`**, not stated here. By hand, on sets of entries the first triple fails the
  adjunction for it too, as for `⊥^1`.

Scope: ES2022's execution (Def 2.27) on ray-injective diagrams, with ES2022's correctness
and structural saturation, as in `Execution`, under `hMGU`. The union is #174's
`RawConstellation.disjointUnion`. A calibration for #58 (B1.4).
-/

namespace TranscendentalSyntax.SourceStellar.AdjunctionCounterexample

/-! ## On sets of entries, for `⊥^1` -/

namespace Sets

open SharedRayCounterexample AssociativityCounterexample

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))

/-- **The entries of `Φf ⊎ (Φa ⊎ Φb)` are exactly `[]`**: it is `(Φf ⊎ Φa) ⊎ Φb` up to
presentation, which is `SharedRayCounterexample`'s `Φ ⊎ Φ′`
(`SharedRayCounterexample.union_entries`). -/
theorem union_entries (s : UnorderedAlphaStar σ) :
    rayInjectiveExecutionEntries hMGU (Φ1.disjointUnion (Φ2.disjointUnion Φ3)) S s ↔
      s = UnorderedAlphaStar.empty := by
  rw [← rayInjectiveExecutionEntries_presentationEquiv hMGU
    (RawConstellation.disjointUnion_assoc Φ1 Φ2 Φ3), union12_eq]
  exact SharedRayCounterexample.union_entries hMGU s

/-- **ES2022 Cor 5.22 fails on sets of entries, for `⊥^1`**, although `Φa` and `Φb` share
no variable and are not linked: `Φf ⊥^1 Φa ⊎ Φb` holds, and `Ex(Φf ⊎ Φa) ⊥^1 Φb` does
not. -/
theorem adjunction_fails :
    OrthogonalOne hMGU S Φ1 (Φ2.disjointUnion Φ3) ∧
      ¬ OrthogonalOne hMGU S (rayInjectiveExecutionRaw hMGU (Φ1.disjointUnion Φ2) S) Φ3 :=
  ⟨⟨UnorderedAlphaStar.empty, union_entries hMGU⟩, (trefoil_fails hMGU).2⟩

end Sets

/-! ## Counting classes, for `⊥^fin` and `⊥^1` -/

namespace Classes

open BehavioursClassesExamples

/-- `Φf = [+c, +d]`. -/
def Φf : RawConstellation σ := RawConstellation.ofList [pair true]

/-- `Φa = [−c]`. -/
def Φa : RawConstellation σ := RawConstellation.ofList [single 0 false]

/-- `Φb = [−c, −d]`, `BehavioursClassesExamples`' test `Φ′`. -/
abbrev Φb : RawConstellation σ := Φ'

/-- **`Φf ⊎ Φa` is `BehavioursClassesExamples`' `Φ = [+c, +d] + [−c]`.** -/
theorem union_fa : Φf.disjointUnion Φa = Φ := by
  funext k
  simp only [RawConstellation.disjointUnion, Φf, Φa, Φ, RawConstellation.ofList]
  match k with
  | 0 => rfl
  | 1 => rfl
  | k + 2 =>
      have h : (k + 2) / 2 = k / 2 + 1 := by omega
      split <;> simp [h]

/-- **`Φf ⊎ (Φa ⊎ Φb)` is `Φ ⊎ Φ′`, up to presentation.** -/
noncomputable def unionEquiv :
    (Φ.disjointUnion Φ').PresentationEquiv (Φf.disjointUnion (Φa.disjointUnion Φb)) :=
  union_fa ▸ RawConstellation.disjointUnion_assoc Φf Φa Φb

/-- **No ray of `Φf`, `Φa` or `Φb` has a variable**: their stars are `[+c, +d]`, `[−c]` and
`[−c, −d]`, whose rays are colours with no argument. -/
theorem no_variable (x : Nat) :
    (∀ j, ¬ ((pair true).2 j).HasVar x) ∧ (∀ j, ¬ ((single 0 false).2 j).HasVar x) ∧
      ∀ j, ¬ ((pair false).2 j).HasVar x :=
  ⟨fun j => ray_noVar j true x, fun _ => ray_noVar 0 false x, fun j => ray_noVar j false x⟩

/-- **Nothing links in `Φa ⊎ Φb`**: its rays are `−c`, `−c` and `−d`, and two rays of one
polarity are not dual. -/
theorem no_link_between (d : DependencyEdge (Φa.disjointUnion Φb) S) : False := by
  have key : ∀ {i : Nat} (r : IndexedRay (Φa.disjointUnion Φb) i), ∃ f, r.value = ray f false := by
    rintro i ⟨n, s, hf, k⟩
    simp only [RawConstellation.disjointUnion, Φa, Φb, Φ', RawConstellation.ofList] at hf
    split at hf
    · rcases h : i / 2 with _ | m
      · rw [h] at hf
        cases hf
        exact ⟨0, rfl⟩
      · rw [h] at hf
        simp at hf
    · rcases h : i / 2 with _ | m
      · rw [h] at hf
        cases hf
        exact ⟨k, rfl⟩
      · rw [h] at hf
        simp at hf
  obtain ⟨f, hl⟩ := key d.left
  obtain ⟨g, hr⟩ := key d.right
  have hd := d.dual
  rw [hl, hr] at hd
  obtain ⟨-, -, -, h⟩ := dual_ray_iff.mp hd
  cases h

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))

/-- **ES2022 Cor 5.22 and thesis §69.46 fail for `⊥^fin`, counting classes**, although `Φa`
and `Φb` share no variable and are not linked: `Φf ⊎ (Φa ⊎ Φb)` has infinitely many
classes (`BehavioursClassesExamples.not_orthogonalFinClasses`), while
`Ex(Φf ⊎ Φa) ⊎ Φb` has one (`BehavioursClassesExamples.execution_orthogonalFinClasses`). -/
theorem adjunction_fails_fin :
    ¬ OrthogonalFinClasses S Φf (Φa.disjointUnion Φb) ∧
      OrthogonalFinClasses S (rayInjectiveExecutionRaw hMGU (Φf.disjointUnion Φa) S) Φb := by
  refine ⟨fun h => not_orthogonalFinClasses
    (RawConstellation.FiniteClasses.of_presentationEquiv unionEquiv.symm h), ?_⟩
  rw [union_fa]
  exact execution_orthogonalFinClasses hMGU

/-- **They fail for `⊥^1`, counting classes, too**: `Φf ⊎ (Φa ⊎ Φb)` has more than one
class (`BehavioursClassesExamples.not_orthogonalOneClasses`), while `Ex(Φf ⊎ Φa) ⊎ Φb` has
exactly one (`BehavioursClassesExamples.execution_orthogonalOneClasses`). -/
theorem adjunction_fails_one :
    ¬ OrthogonalOneClasses S Φf (Φa.disjointUnion Φb) ∧
      OrthogonalOneClasses S (rayInjectiveExecutionRaw hMGU (Φf.disjointUnion Φa) S) Φb := by
  refine ⟨fun h => not_orthogonalOneClasses
    (RawConstellation.SingleClass.of_presentationEquiv unionEquiv.symm h), ?_⟩
  rw [union_fa]
  exact execution_orthogonalOneClasses hMGU

end Classes

end TranscendentalSyntax.SourceStellar.AdjunctionCounterexample
