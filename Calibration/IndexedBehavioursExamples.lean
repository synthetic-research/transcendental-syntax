import Calibration.ParDisjointnessExamples
import TranscendentalSyntax.IndexedBehaviours

/-!
# Location-indexed behaviours on #298's example

A calibration of `IndexedBehaviours` (#58, C3) on #298's behaviours, over the normalising base
counting classes: `A = {∅}^⊥` at `L₁ = {(0, l)}` and `B = {b′}^⊥` at `L₂ = {c₁, c₂, c₃}`, each
relative to its own located universe, with `b′ = [−c₁(X), +c₃(X)]` and the member
`b = [+c₁(X), +c₂(X), X]` of `B`.

- **The indexed type** (`indexedA`, `indexedB`): `A` and `B` as indexed behaviours.
- **MIX and commutativity** (`mem_tensor`, `mem_par`, `mem_tensor_comm`): `∅ ⊎ b` lies in
  `A ⊗ B`, so in `A ⅋ B`, and in `B ⊗ A`, all at `L₁ ∪ L₂`.
- **De Morgan, duality, involution and the empty-site neutral object (not ES2022's `1` or `⊥`)** (`deMorgan`, `neg_neg_one`), as equalities of
  indexed behaviours.
- **The printed par read in one universe differs** (`not_parIn`): `∅ ⊎ b` is not in
  `(A^⊥ ⊗ B^⊥)^⊥` with every orthogonal in `𝒰_{L₁ ∪ L₂}` (#298's `localParAt_not_parIn`).
- **Outside the confined domain** (`not_confined`): the global orthogonal of `A` is not confined to
  `L₁`, as the crossed test `a′ = [−c₂(X), −c₃(X)]` lies in `𝒰_{L₂}` and has rays of site colours
  (`confined_degenerate`).

Associativity is not exercised: its hypothesis is not checked on an example here.

Scope: counting classes, on the library's ray-injective execution, which ES2022 Def 2.16 does not
ask for. The universes are #290's located universes, a reading of ES2022 §6's localised formulas,
and the indexed connectives are a reconstruction (#58's evidence label 6), not ES2022's
definitions; `A` and `B` are not shown to come from a Def 6.1 basis.
-/

namespace TranscendentalSyntax.MLL.IndexedBehavioursExamples

open SourceStellar ParDisjointnessExamples

/-- The base: the constellations with finitely many correct saturated classes. -/
abbrev U : PreBehaviour signature := NormalisingClasses selectStable

theorem hU : PreBehaviour.BaseUniverse selectStable U :=
  baseUniverse_normalisingClasses selectStable

/-- **`A = {∅}^⊥` at `L₁ = {(0, l)}`**, as an indexed behaviour. -/
def indexedA : IndexedBehaviour U := ⟨L₁, A U, A_isBehaviourIn hU⟩

/-- **`B = {b′}^⊥` at `L₂ = {c₁, c₂, c₃}`**, as an indexed behaviour. -/
def indexedB : IndexedBehaviour U := ⟨L₂, B U, B_isBehaviourIn fun _ h => h⟩

/-- **`∅ ⊎ b` lies in `A ⊗ B`**, at `L₁ ∪ L₂`. -/
theorem mem_tensor :
    (indexedA.tensor indexedB apart).carrier ((emptyConstellation signature).disjointUnion b) :=
  mem_tensorIn hU fun _ h => h

/-- **And so in `A ⅋ B`** (MIX). -/
theorem mem_par :
    (indexedA.par indexedB apart).carrier ((emptyConstellation signature).disjointUnion b) :=
  IndexedBehaviour.tensor_subset_par hU indexedA indexedB apart _ mem_tensor

/-- **And in `B ⊗ A`**, by commutativity. -/
theorem mem_tensor_comm :
    (indexedB.tensor indexedA fun ℓ h₂ h₁ => apart ℓ h₁ h₂).carrier
      ((emptyConstellation signature).disjointUnion b) := by
  rw [← IndexedBehaviour.tensor_comm hU indexedA indexedB apart]
  exact mem_tensor

/-- **De Morgan and duality** on `A` and `B`. -/
theorem deMorgan : (indexedA.tensor indexedB apart).neg = indexedA.neg.par indexedB.neg apart ∧
    (indexedA.par indexedB apart).neg = indexedA.neg.tensor indexedB.neg apart :=
  ⟨IndexedBehaviour.neg_tensor hU indexedA indexedB apart,
    IndexedBehaviour.neg_par hU indexedA indexedB apart⟩

/-- **Involution and the empty-site neutral object** (not ES2022's `1` or `⊥`) on `A`. -/
theorem neg_neg_one : indexedA.neg.neg = indexedA ∧
    indexedA.tensor (IndexedBehaviour.one hU) (fun _ _ h => h) = indexedA ∧
    indexedA.par (IndexedBehaviour.one hU) (fun _ _ h => h) = indexedA :=
  ⟨IndexedBehaviour.neg_neg hU indexedA, IndexedBehaviour.tensor_one hU indexedA,
    IndexedBehaviour.par_one hU indexedA⟩

/-- **The global par differs**: `∅ ⊎ b` is not in ES2022 Def 5.18's par read in the one universe
`𝒰_{L₁ ∪ L₂}` (#298's `localParAt_not_parIn`). -/
theorem not_parIn :
    ¬ PreBehaviour.parIn (stableLocations.UniverseAt selectStable U (sitesUnion L₁ L₂))
      (stableLocations.OrthogonalAt selectStable U (sitesUnion L₁ L₂)) (A U) (B U)
      ((emptyConstellation signature).disjointUnion b) :=
  (localParAt_not_parIn hU (fun _ h => h) tri_not_finiteClasses).2

/-- **`A`'s global negation is not confined to `L₁`**: the crossed test `a′`, at `L₂`, has a ray
of a site colour. -/
theorem not_confined : ¬ NegConfined U L₁ (sitesUnion L₁ L₂) (A U) := fun hc => by
  have h : stableLocations.LocatedAt (fun _ => False) selectStable a' :=
    confined_degenerate hU apart (fun _ h => PreBehaviour.lemma6_6_in (A_isBehaviourIn hU) h) hc
      (a'_mem fun _ h => h)
  obtain ⟨r, -, er⟩ := exists_ray (ls := [sa']) (j := 0) (q := 0) rfl
  obtain ⟨_, hf, -⟩ := h r (by rw [er]; exact Or.inl ⟨c₂, rfl⟩)
  exact hf

end TranscendentalSyntax.MLL.IndexedBehavioursExamples
