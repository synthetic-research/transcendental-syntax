import Calibration.AdjunctionCounterexample
import Calibration.AssociativityWithoutSharingCounterexample

/-!
# Lemma 5.2 by drop-out, and the trefoil with an inert third party

ES2022 Lemma 5.2 (es2022.txt, ll. 2538–2539, p. 45; spacing normalised):
> **Lemma 5.2 (Invariance of orthogonality under execution).** Let Φ and Φ′ be constellations
> such that Φ ⋒A∪B Φ′ = ∅. We have Φ ⊥ Φ′ if and only if Ex(Φ) ⊥ Φ′ for ⊥ ∈ {⊥1, ⊥fin, ⊥R}.

Thesis §69.8 (eng-thesis-v2.txt, ll. 15056–15059, p. 324; the text file prints `⊎` as `]` and
sets the superscripts `fin` and `R` on the following lines, all restored here):
> **Lemma (Invariance of orthogonality under execution).** Let Φ and Φ′ be constellations such
> that ⋒C(Φ, Φ′) = ∅ for a set of colours C ⊆ F+ ⊎ F−. We have Φ ⊥C Φ′ if and only if
> ExC(Φ) ⊥C Φ′ for ⊥C ∈ {⊥1C, ⊥finC, ⊥RC}.

ES2022 Thm 5.21 (es2022.txt, ll. 2812–2815, p. 50):
> **Theorem 5.21 (Trefoil Property for execution-based orthogonality).** Choose a set of colours
> A ⊆ C. For constellations Φ1, Φ2, Φ3 and for i, j, k ∈ {1, 2, 3} such that
> Φ1 ⋒A Φ2 ⋒A Φ3 = ∅, we have:
> Φ1 ⊥A ExA(Φ2 ⊎ Φ3) if and only if ExA(Φ1 ⊎ Φ2) ⊥A Φ3.

Thesis §69.44 (eng-thesis-v2.txt, ll. 15389–15393, p. 331; `⊎` restored):
> **Theorem (Trefoil Property for execution-based orthogonality).** Let C ⊆ F+ ⊎ F− be a set
> of colours. For constellations Φ1, Φ2, Φ3 and for i, j, k ∈ {1, 2, 3} such that
> ⋒C(Φ1, Φ2, Φ3) = ∅, we have:
> Φ1 ⊥C ExC(Φ2 ⊎ Φ3) if and only if ExC(Φ1 ⊎ Φ2) ⊥C Φ3.

Both trefoil proofs end "This is a direct consequence of the associativity" (es2022.txt l. 2819,
Theorem 5.20; eng-thesis-v2.txt l. 15398, Theorem 69.43). Neither statement uses its `i, j, k`.

This module states and proves, for every `hMGU`, the source audit's new counterexamples (agent
PSR, #58 record 7522064441), on the library's ray-injective execution `rayInjectiveExecutionRaw`
(`Ex`) with every colour selected. Each orthogonality is read in both counts:
`OrthogonalOne`, `OrthogonalFin` and `OrthogonalRoots` on sets of entries (ES2022 Def 5.1 read
on sets), and `OrthogonalOneClasses`, `OrthogonalFinClasses` and `OrthogonalRootsClasses`
counting classes (thesis §69.4's count). `K = [−c, +c, +c, +e]` is #291's stuck star
(`StuckStarCounterexample.starK`): `K` lies in no saturated diagram where only `K` has
`c`-rays (`StuckStarCounterexample.class_no_K`), as `n` copies have `2n` rays `+c` and only
`n` rays `−c`.
1. **Lemma 5.2 for `⊥^R` on sets, by competition** (`lemma5_2_roots_fails`,
   `lemma5_2_roots_fails_twoColour`). With #194's `Φ = [+c] + [−c]` and `Φ′ = [−c]`,
   `Ex(Φ ⊎ Φ′)` has the one entry `[]`, the star of uncoloured rays, while `Ex(Ex(Φ) ⊎ Φ′)` has
   `[]` and `[−c]`. With #278's `Φ = [+c, +d] + [−c]` and `Φ′ = [−c, −d]` (`d` a colour),
   `Ex(Φ ⊎ Φ′)` has the one entry `[]` and `Ex(Ex(Φ) ⊎ Φ′)` the one entry `[−c]`, which has a
   colour, so it is not the star of uncoloured rays (`roots_ne_of_hasColour`): `⊥^1` and
   `⊥^fin` hold on both sides, and only `⊥^R` tells them apart.
2. **Lemma 5.2 for `⊥^1` and `⊥^R` counting classes, by drop-out** (`lemma5_2_oneClasses_fails`,
   `lemma5_2_rootsClasses_fails`), with `Φ = K + [d]`, `d` an uncoloured ray, and `Φ′ = [−e]`.
   In `Φ ⊎ Φ′`, `[−e]`'s `−e` can be linked to `K`'s `+e`, so a saturated diagram links it, to a
   copy of `K`: `[−e]` drops out with `K`, and the one class is `[d]`, whose entry is the star
   of uncoloured rays. `Ex(Φ)` presents `[d]` (`execution_KD`), and `Ex(Φ) ⊎ Φ′` has the two
   classes `[d]` and `[−e]`, with different entries. The same fails on sets
   (`lemma5_2_dropOut_sets`).
3. **ES2022 Thm 5.21 and thesis §69.44 for `⊥^1`, `⊥^R` and `⊥^fin`, in both counts**
   (`trefoil_one_fails` with `([−e], K, G)`, `G = [+b, +b′]`; `trefoil_roots_fails` with
   `([−e], K, [d])`; `trefoil_fin_fails` with `(W, K, ∅)`, `W = [+b, −b, −e]`). In each, the
   left side `Φ1 ⊥ Ex(Φ2 ⊎ Φ3)` fails and the right side `Ex(Φ1 ⊎ Φ2) ⊥ Φ3` holds. `K` drops
   out of `Ex(Φ2 ⊎ Φ3)`, so `Φ1`'s stars stay: `[−e] ⊎ G` and `[−e] ⊎ [d]` have two classes
   with different entries, and `W ⊎ ∅` has infinitely many, the covers of `W`'s loop through
   `b` (`not_orthogonalFinClasses_of_onCycle`). But in `Φ1 ⊎ Φ2`, `K`'s `+e` still obliges
   `Φ1`'s `−e`, so `Φ1`'s stars drop out too: `Ex(Φ1 ⊎ Φ2)` has no star, and the right union
   is `G`, `[d]` or `∅` alone.
4. **Thesis §69.46, the adjunction** (`adjunction69_46_fails`): `AdjunctionCounterexample`'s
   triples (#282, #283) fail it with no link across `Φa` and `Φb`, in either order.

**The premises.**
- *ES2022's* `Φ ⋒A∪B Φ′` and `Φ1 ⋒A Φ2 ⋒A Φ3` are sets of variables: Def 3.15
  (es2022.txt, ll. 1449–1459) puts `Xji` in `Φ1 ⋒A Φ2` for `X ∈ vars(r′)`, and its `n`-ary form
  intersects the pairwise ones. No ray here has a variable (`StarsIn.noVar`, `rayD_noVar`,
  `SharedRayCounterexample.no_variable`, `BehavioursClassesExamples.ray_noVar`), so both are
  empty, on any reading. Def 3.15 is not formalised: that step is a reading, not a theorem.
- *The thesis's* `⋒C(Φ1, Φ2, Φ3)` (§64.7, ll. 13820–13838, quoted in
  `AssociativityWithoutSharingCounterexample`) is a set of rays reachable from each of the three
  in §64.4's interaction map. In each trefoil triple `Φ3` is inert (`ThirdInert`, #582's formal
  surrogate) or empty, so under each reading of §64.7 that #582 lists, no ray is shared by the
  three. *Walks:* an edge of the interaction map at a ray of `Φ3` is a link, to a ray of `Φ3`,
  or an edge within its star, a star of `Φ3`; so a non-empty path from a ray of `Φ3` stays
  among `Φ3`'s rays, which no path from `Φ1` reaches, and `∅` has no ray. *Single links:* no ray
  of `Φ3` is linked to a ray of `Φ1` or `Φ2`. *Locations:* `G` holds `b` and `b′`, which `[−e]`
  does not hold, and `[d]` and `∅` hold none. This is record 7522064441's Fact G2: an inert
  third party empties a three-party premise, and the trefoil then compares `Φ1 ⊥ Ex(Φ2 ⊎ Φ3)`
  with `Ex(Φ1 ⊎ Φ2) ⊥ Φ3` with no premise left. §64.7 is not formalised: that `⋒C` is empty is
  a reading, by hand, not a theorem. The union is objective (`objective`), as #582 asks.

**What is not claimed.**
- That thesis §69.8 fails under the walk or path readings of §64.7. There its two-party premise
  forbids any link between `Φ` and `Φ′` (record 7522064441, Fact G1), and here a ray of `Φ′` is
  linked to a ray of `Φ` in every pair: `[−e]`'s `−e` to `K`'s `+e`, `[−c]` to `+c`.
- Anything about repairs, (Sep) and (H2′), or enriched execution.
- §64.7 or Def 3.15 as Lean definitions: `ThirdInert` and the absence of variables are
  surrogates, read by hand.

**Choices.**
- *The uncoloured star* is `[d]`, `d` the constant `rayD` (the plain symbol `0`, which has no
  colour), as in PSR's witnesses: #291's signature has plain symbols. By hand, the empty star
  `[]` would keep each failure: `K + []` and `[−e]` have the one class `[]`, whose entry `[]` is
  then the star of uncoloured rays, and staged, `[] ⊎ [−e]` has two classes.
- *`W`* is `[+b, −b, −e]` over #291's signature, for PSR's `[+f, −f, −e]`; `G` is not in that
  triple. `[−e]` is #582's `Stuck.Φ1` (`Me`), and `K + [d]` is `K ⊎ [d]` (`KD`).
- *The adjunction's surrogate* is `RawConstellation.NoLinkAcross`, as in `ThirdInert`: no ray of
  `Φa` is dual to a ray of `Φb`, in either order. A separate one-way `NoCrossLink` would repeat
  it.

**`Classical.choice`.** The execution chooses representatives (`rayInjectiveExecutionRaw`), so
every statement about it uses choice, and saturation arguments go by contradiction
(`StuckStarCounterexample.incident_of_dual`).

Scope: the library's ray-injective execution, with ES2022's correctness and structural
saturation, under `hMGU`; the union is #174's `RawConstellation.disjointUnion`. Entries are stars
up to α and reindexing, and classes are counted up to diagram isomorphism. A calibration for the
paper on compositionality (#58).
-/

namespace TranscendentalSyntax.SourceStellar.TrefoilCounterexample

/-! ## The fixtures over #291's signature -/

section Fixtures

open StuckStarCounterexample AssociativityWithoutSharingCounterexample

/-- `d`, a ray with no colour: the plain constant `0`. -/
def rayD : Term σ := .app (.plain 0) Fin.elim0

/-- `[d]`. -/
def starD : RawStar σ := ⟨1, fun _ => rayD⟩

/-- `[d]` alone. -/
def Dc : RawConstellation σ := RawConstellation.ofList [starD]

/-- `[−e]` alone: #582's `Stuck.Φ1`. -/
abbrev Me : RawConstellation σ := Stuck.Φ1

/-- **`K + [d]`**: `K` at `0` and `[d]` at `1`. -/
abbrev KD : RawConstellation σ := Kc.disjointUnion Dc

/-- The tags of `W = [+b, −b, −e]`. -/
def listW : List Tag := [(b, true), (b, false), (e, false)]

/-- `W = [+b, −b, −e]`. -/
abbrev starW : RawStar σ := starOf listW

/-- `W` alone. -/
def Wc : RawConstellation σ := RawConstellation.ofList [starW]

end Fixtures

/-! ## The targets -/

open SharedRayCounterexample in
/-- **1. ES2022 Lemma 5.2 fails for `⊥^R` on sets of entries, by competition** (proved below:
`lemma5_2_roots_fails_holds`; record 7522064441). For every `hMGU`, with #194's `Φ = [+c] + [−c]`
and `Φ′ = [−c]`: `Φ ⊥^R Φ′` holds and `Ex(Φ) ⊥^R Φ′` fails. -/
def lemma5_2_roots_fails : Prop :=
  ∀ hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n),
    OrthogonalRoots hMGU S Φ Φ' ∧ ¬ OrthogonalRoots hMGU S (rayInjectiveExecutionRaw hMGU Φ S) Φ'

open BehavioursClassesExamples in
/-- **1′. The same with #278's two colours, where only `⊥^R` separates the two sides** (proved
below: `lemma5_2_roots_fails_twoColour_holds`). For every `hMGU`, with `Φ = [+c, +d] + [−c]` and
`Φ′ = [−c, −d]`: `Φ ⊥^R Φ′` holds and `Ex(Φ) ⊥^R Φ′` fails, while `⊥^1` and `⊥^fin` hold on
both sides, on sets of entries. -/
def lemma5_2_roots_fails_twoColour : Prop :=
  ∀ hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n),
    (OrthogonalRoots hMGU S Φ Φ' ∧
        ¬ OrthogonalRoots hMGU S (rayInjectiveExecutionRaw hMGU Φ S) Φ') ∧
      (OrthogonalOne hMGU S Φ Φ' ∧ OrthogonalOne hMGU S (rayInjectiveExecutionRaw hMGU Φ S) Φ') ∧
      (OrthogonalFin hMGU S Φ Φ' ∧ OrthogonalFin hMGU S (rayInjectiveExecutionRaw hMGU Φ S) Φ')

section StuckTargets

open StuckStarCounterexample AssociativityWithoutSharingCounterexample

/-- **2. ES2022 Lemma 5.2 fails for `⊥^1` counting classes, by drop-out** (proved below:
`lemma5_2_oneClasses_fails_holds`). For every `hMGU`, with `Φ = K + [d]` and `Φ′ = [−e]`:
`Φ ⊎ Φ′` has one class, and `Ex(Φ) ⊎ Φ′` does not. -/
def lemma5_2_oneClasses_fails : Prop :=
  ∀ hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n),
    OrthogonalOneClasses S KD Me ∧ ¬ OrthogonalOneClasses S (rayInjectiveExecutionRaw hMGU KD S) Me

/-- **2′. And for `⊥^R` counting classes** (proved below: `lemma5_2_rootsClasses_fails_holds`):
the one class of `Φ ⊎ Φ′` has the star of uncoloured rays, `[d]`, as its entry. -/
def lemma5_2_rootsClasses_fails : Prop :=
  ∀ hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n),
    OrthogonalRootsClasses hMGU S KD Me ∧
      ¬ OrthogonalRootsClasses hMGU S (rayInjectiveExecutionRaw hMGU KD S) Me

/-- **3. ES2022 Thm 5.21 and thesis §69.44 fail for `⊥^1`, in both counts, with an inert third
party** (proved below: `trefoil_one_fails_holds`). For every `hMGU`, with `Φ1 = [−e]`, `Φ2 = K` and
`Φ3 = G`: `Φ1 ⊥^1 Ex(Φ2 ⊎ Φ3)` fails and `Ex(Φ1 ⊎ Φ2) ⊥^1 Φ3` holds, counting classes and on sets
of entries; `Φ3` is inert, and the union is objective. -/
def trefoil_one_fails : Prop :=
  ∀ hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n),
    (¬ OrthogonalOneClasses S Me (rayInjectiveExecutionRaw hMGU (Kc.disjointUnion Gc) S) ∧
        OrthogonalOneClasses S (rayInjectiveExecutionRaw hMGU (Me.disjointUnion Kc) S) Gc) ∧
      (¬ OrthogonalOne hMGU S Me (rayInjectiveExecutionRaw hMGU (Kc.disjointUnion Gc) S) ∧
        OrthogonalOne hMGU S (rayInjectiveExecutionRaw hMGU (Me.disjointUnion Kc) S) Gc) ∧
      ThirdInert S Me Kc Gc ∧ ((Me.disjointUnion Kc).disjointUnion Gc).Objective

/-- **3′. They fail for `⊥^R`** (proved below: `trefoil_roots_fails_holds`), with `Φ1 = [−e]`,
`Φ2 = K` and `Φ3 = [d]`, in both counts, with `Φ3` inert and the union objective. -/
def trefoil_roots_fails : Prop :=
  ∀ hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n),
    (¬ OrthogonalRootsClasses hMGU S Me (rayInjectiveExecutionRaw hMGU (Kc.disjointUnion Dc) S) ∧
        OrthogonalRootsClasses hMGU S (rayInjectiveExecutionRaw hMGU (Me.disjointUnion Kc) S) Dc) ∧
      (¬ OrthogonalRoots hMGU S Me (rayInjectiveExecutionRaw hMGU (Kc.disjointUnion Dc) S) ∧
        OrthogonalRoots hMGU S (rayInjectiveExecutionRaw hMGU (Me.disjointUnion Kc) S) Dc) ∧
      ThirdInert S Me Kc Dc ∧ ((Me.disjointUnion Kc).disjointUnion Dc).Objective

/-- **3″. And for `⊥^fin`** (proved below: `trefoil_fin_fails_holds`), with `Φ1 = W`, `Φ2 = K` and
`Φ3 = ∅`, in both counts, with `Φ3` inert and the union objective. -/
def trefoil_fin_fails : Prop :=
  ∀ hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n),
    (¬ OrthogonalFinClasses S Wc
          (rayInjectiveExecutionRaw hMGU (Kc.disjointUnion (emptyConstellation σ)) S) ∧
        OrthogonalFinClasses S (rayInjectiveExecutionRaw hMGU (Wc.disjointUnion Kc) S)
          (emptyConstellation σ)) ∧
      (¬ OrthogonalFin hMGU S Wc
          (rayInjectiveExecutionRaw hMGU (Kc.disjointUnion (emptyConstellation σ)) S) ∧
        OrthogonalFin hMGU S (rayInjectiveExecutionRaw hMGU (Wc.disjointUnion Kc) S)
          (emptyConstellation σ)) ∧
      ThirdInert S Wc Kc (emptyConstellation σ) ∧
      ((Wc.disjointUnion Kc).disjointUnion (emptyConstellation σ)).Objective

end StuckTargets

/-- **4. Thesis §69.46, the adjunction, fails with no link across `Φa` and `Φb`** (proved below:
`adjunction69_46_fails_holds`): `AdjunctionCounterexample`'s two triples, each with
`Φa.NoLinkAcross Φb` as the surrogate of §69.46's `⋒C(Φa, Φb) = ∅` (§64.7 is not formalised),
paired with its failure. On sets of entries for `⊥^1`, `Φf = [+c]` and `Φa = Φb = [−c]`; counting
classes for `⊥^fin` and `⊥^1`, `Φf = [+c, +d]`, `Φa = [−c]` and `Φb = [−c, −d]`. -/
def adjunction69_46_fails : Prop :=
  (∀ hMGU : ∀ n : Nat,
      ScopedEquation.SingleEquationMGUExists SharedRayCounterexample.σ (Fin n),
    AssociativityCounterexample.Φ2.NoLinkAcross AssociativityCounterexample.Φ3
        SharedRayCounterexample.S ∧
      OrthogonalOne hMGU SharedRayCounterexample.S AssociativityCounterexample.Φ1
        (AssociativityCounterexample.Φ2.disjointUnion AssociativityCounterexample.Φ3) ∧
      ¬ OrthogonalOne hMGU SharedRayCounterexample.S
        (rayInjectiveExecutionRaw hMGU
          (AssociativityCounterexample.Φ1.disjointUnion AssociativityCounterexample.Φ2)
          SharedRayCounterexample.S)
        AssociativityCounterexample.Φ3) ∧
    ∀ hMGU : ∀ n : Nat,
      ScopedEquation.SingleEquationMGUExists BehavioursClassesExamples.σ (Fin n),
    AdjunctionCounterexample.Classes.Φa.NoLinkAcross AdjunctionCounterexample.Classes.Φb
        BehavioursClassesExamples.S ∧
      (¬ OrthogonalFinClasses BehavioursClassesExamples.S AdjunctionCounterexample.Classes.Φf
          (AdjunctionCounterexample.Classes.Φa.disjointUnion AdjunctionCounterexample.Classes.Φb) ∧
        OrthogonalFinClasses BehavioursClassesExamples.S
          (rayInjectiveExecutionRaw hMGU
            (AdjunctionCounterexample.Classes.Φf.disjointUnion AdjunctionCounterexample.Classes.Φa)
            BehavioursClassesExamples.S)
          AdjunctionCounterexample.Classes.Φb) ∧
      (¬ OrthogonalOneClasses BehavioursClassesExamples.S AdjunctionCounterexample.Classes.Φf
          (AdjunctionCounterexample.Classes.Φa.disjointUnion AdjunctionCounterexample.Classes.Φb) ∧
        OrthogonalOneClasses BehavioursClassesExamples.S
          (rayInjectiveExecutionRaw hMGU
            (AdjunctionCounterexample.Classes.Φf.disjointUnion AdjunctionCounterexample.Classes.Φa)
            BehavioursClassesExamples.S)
          AdjunctionCounterexample.Classes.Φb)

/-! ## Stars up to α, the star of uncoloured rays, and supports -/

section General

variable {σ : Signature}

/-- **Renaming variables keeps whether a colour occurs.** -/
theorem hasColour_rename (ρ : Nat → Nat) : ∀ t : Term σ, (Term.rename ρ t).hasColour = t.hasColour
  | .var _ => rfl
  | .app (.colour _ _ _) _ => rfl
  | .app (.plain _) args => by
      show ((List.finRange _).any fun i => (Term.rename ρ (args i)).hasColour) =
        (List.finRange _).any fun i => (args i).hasColour
      congr 1
      funext i
      exact hasColour_rename ρ (args i)

/-- **A star of uncoloured rays is not a variant of a star with a coloured ray**: a variant maps
each ray to a ray of the other star, renamed. -/
theorem mk_ne_of_hasColour {a b : RawStar σ} (ha : ∀ i, (a.2 i).hasColour = false) {j : Fin b.1}
    (hb : (b.2 j).hasColour = true) :
    (Quotient.mk _ a : UnorderedAlphaStar σ) ≠ Quotient.mk _ b := fun h => by
  obtain ⟨π, ρ, hρ⟩ := Quotient.exact h
  have hc := congrArg Term.hasColour (hρ (π.backward j))
  rw [π.rightInv, hasColour_rename, ha, hb] at hc
  cases hc

/-- The rays of the star of uncoloured rays have no colour. -/
theorem hasColour_of_mem_rootRays {Φ : RawConstellation σ} {N : Nat} {t : Term σ}
    (h : t ∈ Φ.rootRays N) : t.hasColour = false := by
  obtain ⟨i, -, hi⟩ := List.mem_flatMap.mp h
  split at hi
  · cases hi
  · simpa using (List.mem_filter.mp hi).2

/-- **The star of uncoloured rays is no star with a coloured ray.** -/
theorem roots_ne_of_hasColour (Φ : RawConstellation σ) (N : Nat) {b : RawStar σ} {j : Fin b.1}
    (hb : (b.2 j).hasColour = true) : Φ.roots N ≠ Quotient.mk _ b :=
  mk_ne_of_hasColour (fun k => hasColour_of_mem_rootRays (List.get_mem _ k)) hb

/-- **With no uncoloured ray below `N`, the star of uncoloured rays is `[]`.** -/
theorem roots_eq_empty {Φ : RawConstellation σ} {N : Nat} (h : Φ.rootRays N = []) :
    Φ.roots N = UnorderedAlphaStar.empty :=
  Quotient.sound (RawStar.variant_empty (congrArg List.length h))

/-- **With the one uncoloured ray `t` below `N`, it is `[t]`.** -/
theorem roots_eq_single {Φ : RawConstellation σ} {N : Nat} {t : Term σ}
    (h : Φ.rootRays N = [t]) : Φ.roots N = Quotient.mk _ ⟨1, fun _ => t⟩ := by
  unfold RawConstellation.roots
  rw [h]
  refine congrArg (Quotient.mk _) (congrArg (Sigma.mk 1) (funext fun k => ?_))
  obtain ⟨_ | n, hk⟩ := k
  · rfl
  · exact absurd hk (by simp)

/-- **Two different entries are not one.** -/
theorem not_singleEntry_of_two {E : UnorderedAlphaStar σ → Prop} {s t : UnorderedAlphaStar σ}
    (hs : E s) (ht : E t) (hst : s ≠ t) : ¬ SingleEntry E := fun ⟨_, hu⟩ =>
  hst (((hu s).mp hs).trans ((hu t).mp ht).symm)

/-- **No link in a union means no link across it**: a link across would be one of the union. -/
theorem noLinkAcross_of_unlinked {X Y : RawConstellation σ} {A : Bool → Nat → Prop}
    (h : DependencyEdge (X.disjointUnion Y) A → False) : X.NoLinkAcross Y A := fun r s =>
  ⟨fun hd => h ⟨_, _, r.relabel (RawConstellation.disjointUnion_even X Y _),
      s.relabel (RawConstellation.disjointUnion_odd X Y _), hd⟩,
    fun hd => h ⟨_, _, s.relabel (RawConstellation.disjointUnion_odd X Y _),
      r.relabel (RawConstellation.disjointUnion_even X Y _), hd⟩⟩

/-- A list of stars has its stars below its length. -/
theorem supportBelow_ofList (L : List (RawStar σ)) :
    (RawConstellation.ofList L).SupportBelow L.length := fun i hi =>
  Nat.lt_of_not_le fun hle => by
    change (L[i]?).isSome = true at hi
    rw [List.getElem?_eq_none hle] at hi
    cases hi

/-- The empty constellation has no star. -/
theorem supportBelow_empty : (emptyConstellation σ).SupportBelow 0 := fun _ h => by
  cases h

end General

/-! ## 1. Lemma 5.2 for `⊥^R` on sets, by competition -/

section Competition

open SharedRayCounterexample

/-- `Φ ⊎ Φ′` has its stars below `3`. -/
theorem shared_supportBelow : (Φ.disjointUnion Φ').SupportBelow 3 := by
  rw [union_eq]
  intro i hi
  unfold U at hi
  by_cases h0 : i = 0
  · omega
  · by_cases h1 : i = 1
    · omega
    · by_cases h2 : i = 2
      · omega
      · simp [h0, h1, h2] at hi

/-- **Target 1 holds.** `Ex(Φ ⊎ Φ′)` has the one entry `[]` (`SharedRayCounterexample.union_entries`),
which is the star of uncoloured rays, as every ray of `Φ ⊎ Φ′` is coloured. `Ex(Ex(Φ) ⊎ Φ′)` has
the two entries `[]` and `[−c]` (`SharedRayCounterexample.empty_entry_after`,
`SharedRayCounterexample.minus_entry`), so not exactly one. -/
theorem lemma5_2_roots_fails_holds : lemma5_2_roots_fails := fun hMGU =>
  ⟨⟨3, shared_supportBelow, fun s => (union_entries hMGU s).trans
      (by rw [roots_eq_empty (Φ := Φ.disjointUnion Φ') (N := 3) rfl])⟩,
    fun h => not_singleEntry_of_two (empty_entry_after hMGU) (minus_entry hMGU) empty_ne_minus
      (OrthogonalRoots.orthogonalOne hMGU S h)⟩

end Competition

section TwoColour

open BehavioursClassesExamples

/-- `Φ ⊎ Φ′` has its stars below `3`. -/
theorem union_supportBelow : union.SupportBelow 3 := fun _ hi =>
  Nat.lt_of_not_le fun h => by
    rw [union_none h] at hi
    cases hi

/-- **Target 1′ holds.** `Ex(Φ ⊎ Φ′)` has the one entry `[]`
(`BehavioursClassesExamples.union_entry`), the star of uncoloured rays. `Ex(Φ)` presents `[+d]`,
so `Ex(Ex(Φ) ⊎ Φ′)` has the entry `[−c]` (`BehavioursClassesExamples.minusClass_entry`), which has
a colour and so is not the star of uncoloured rays (`roots_ne_of_hasColour`). `⊥^1` and `⊥^fin`
hold on both sides (`BehavioursClassesExamples.orthogonal_entries`). -/
theorem lemma5_2_roots_fails_twoColour_holds : lemma5_2_roots_fails_twoColour := fun hMGU => by
  obtain ⟨h1, h2, h3, h4⟩ := orthogonal_entries hMGU
  have hroots := roots_eq_empty (Φ := Φ.disjointUnion Φ') (N := 3) rfl
  refine ⟨⟨⟨3, union_supportBelow, fun s => ⟨?_, ?_⟩⟩, ?_⟩, ⟨h1, h2⟩, ⟨h3, h4⟩⟩
  · rintro ⟨D, rfl⟩
    rw [hroots]
    exact union_entry hMGU D
  · rintro rfl
    rw [hroots]
    exact ⟨cycleCover 0, union_entry hMGU _⟩
  · rintro ⟨N, -, h⟩
    obtain ⟨ε⟩ := execution_presentationEquivalent hMGU
    have hentry : rayInjectiveExecutionEntries hMGU
        ((rayInjectiveExecutionRaw hMGU Φ S).disjointUnion Φ') S (Quotient.mk _ (single 0 false)) := by
      rw [rayInjectiveExecutionEntries_presentationEquiv hMGU
        (ε.disjointUnion (RawConstellation.PresentationEquiv.refl Φ'))]
      exact ⟨minusClass, minusClass_entry hMGU⟩
    exact roots_ne_of_hasColour _ N (j := ⟨0, Nat.zero_lt_one⟩) rfl ((h _).mp hentry).symm

end TwoColour

/-! ## The uncoloured star, executions with no class, and unions with one class -/

section StuckFacts

open StuckStarCounterexample AssociativityWithoutSharingCounterexample

/-- `d` has no variable. -/
theorem rayD_noVar (x : Nat) : ¬ rayD.HasVar x := fun ⟨i, _⟩ => Fin.elim0 i

/-- A ray of `[d]` is `d`. -/
theorem Dc_value {i : Nat} (r : IndexedRay Dc i) : r.value = rayD := by
  obtain ⟨n, s, hf, k⟩ := r
  rcases i with _ | i
  · cases hf
    rfl
  · simp [Dc, RawConstellation.ofList] at hf

/-- **No ray of `[d]` has a selected colour**: `d` has no colour. -/
theorem Dc_not_selected {i : Nat} (r : IndexedRay Dc i) : ¬ HasSelectedColour S r.value := by
  rw [Dc_value r]
  exact fun ⟨j, _⟩ => Fin.elim0 j

/-- **No link across any constellation and `[d]`**, in either order. -/
theorem noLinkAcross_Dc (X : RawConstellation σ) : X.NoLinkAcross Dc S := fun _ s =>
  ⟨fun h => Dc_not_selected s h.2.1, fun h => Dc_not_selected s h.1⟩

/-- And with `[d]` first. -/
theorem Dc_noLinkAcross (X : RawConstellation σ) : Dc.NoLinkAcross X S := fun r _ =>
  ⟨fun h => Dc_not_selected r h.1, fun h => Dc_not_selected r h.2.1⟩

/-- `[d]` has no link. -/
theorem Dc_unlinked : DependencyEdge Dc S → False := fun d => Dc_not_selected d.left d.dual.1

/-- `[−e]` has no link. -/
theorem Me_unlinked : DependencyEdge Me S → False := Stuck.Φ1_starsIn.no_edge (by decide)

/-- **`[d]` and `[−e]` are different stars up to α**: `d` has no colour, `−e` has one. -/
theorem starD_ne_starMe : (Quotient.mk _ starD : UnorderedAlphaStar σ) ≠ Quotient.mk _ starMe :=
  mk_ne_of_hasColour (fun _ => rfl) (j := ⟨0, Nat.zero_lt_one⟩) rfl

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))

/-- **An execution with no class is the empty constellation.** -/
theorem execution_eq_empty {Ψ : RawConstellation σ}
    (h : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Ψ) S → False) :
    rayInjectiveExecutionRaw hMGU Ψ S = emptyConstellation σ :=
  funext fun i => by
    cases hs : rayInjectiveExecutionRaw hMGU Ψ S i with
    | none => rfl
    | some _ =>
        exact (h ((rayInjectiveExecutionRaw_occurrences hMGU).forward ⟨i, by rw [hs]; rfl⟩)).elim

/-- **A constellation with no star has no class.** -/
theorem no_class_of_starsIn_nil {X : RawConstellation σ} (h : StarsIn X [])
    (D : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw X) S) : False := by
  obtain ⟨L, hL, -⟩ := h.vertex_label D.onRaw ⟨0, D.onRaw.connected.1⟩
  cases hL

/-- **With no link across, and no class on the left, `X ⊎ [s]` has one class**, the one-vertex
diagram on `[s]`: a class of the union is one of either side (ES2022 Lemma 3.14, `elim_split`). -/
theorem eq_inr_single {X : RawConstellation σ} {s : RawStar σ}
    (h : X.NoLinkAcross (RawConstellation.ofList [s]) S)
    (hX : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw X) S → False)
    (hs : DependencyEdge (RawConstellation.ofList [s]) S → False)
    (d : RayInjectiveCorrectSaturatedDiagram
      (quotientOfRaw (X.disjointUnion (RawConstellation.ofList [s]))) S) :
    d = RayInjectiveCorrectSaturatedDiagram.inr X h
      (RayInjectiveCorrectSaturatedDiagram.single hs ⟨0, rfl⟩) := by
  have hd := RayInjectiveCorrectSaturatedDiagram.elim_split h d
  rcases hsplit : d.split h with c | c
  · exact (hX c).elim
  · rw [hsplit] at hd
    rw [← hd, ofList_class_eq hs c]
    rfl

/-- **Its entry is `[s]`.** -/
theorem execution_inr_single {X : RawConstellation σ} {s : RawStar σ}
    (h : X.NoLinkAcross (RawConstellation.ofList [s]) S)
    (hs : DependencyEdge (RawConstellation.ofList [s]) S → False) :
    rayInjectiveExecution hMGU (RayInjectiveCorrectSaturatedDiagram.inr X h
      (RayInjectiveCorrectSaturatedDiagram.single hs ⟨0, rfl⟩)) = Quotient.mk _ s :=
  (rayInjectiveExecution_inr hMGU h _).trans (rayInjectiveExecution_single hMGU hs _)

/-- **`Ex(K + [d])` presents `[d]`**: with no link across, it presents `Ex(K) ⊎ [d]`
(`rayInjectiveExecutionRaw_disjointUnion_unlinked`), and `K` alone has no class. -/
theorem execution_KD : (rayInjectiveExecutionRaw hMGU KD S).PresentationEquivalent Dc := by
  have ε := rayInjectiveExecutionRaw_disjointUnion_unlinked hMGU (noLinkAcross_Dc Kc) Dc_unlinked
  rw [execution_eq_empty hMGU Kc_no_class] at ε
  exact ⟨ε.trans (RawConstellation.disjointUnion_empty_left Dc)⟩

end StuckFacts

/-! ## 2. Lemma 5.2 for `⊥^1` and `⊥^R` counting classes, by drop-out -/

section DropOut

open StuckStarCounterexample AssociativityWithoutSharingCounterexample

/-- **`(K + [d]) ⊎ [−e]` presents `([−e] ⊎ K) ⊎ [d]`.** -/
noncomputable def dropOutEquiv :
    (KD.disjointUnion Me).PresentationEquiv ((Me.disjointUnion Kc).disjointUnion Dc) :=
  (RawConstellation.disjointUnion_comm KD Me).trans
    (RawConstellation.disjointUnion_assoc Me Kc Dc).symm

/-- **The class of `[d]` alone, in `(K + [d]) ⊎ [−e]`.** -/
noncomputable def dropOutClass :
    RayInjectiveCorrectSaturatedDiagram (quotientOfRaw (KD.disjointUnion Me)) S :=
  (RayInjectiveCorrectSaturatedDiagram.inr (Me.disjointUnion Kc) (noLinkAcross_Dc _)
    (RayInjectiveCorrectSaturatedDiagram.single Dc_unlinked ⟨0, rfl⟩)).transport dropOutEquiv.symm

/-- **It is the one class of `(K + [d]) ⊎ [−e]`**: in `([−e] ⊎ K) ⊎ [d]`, `[−e] ⊎ K` has no class
(`AssociativityWithoutSharingCounterexample.Stuck.Φ12_no_class`), as `[−e]`'s `−e` is linked to a
copy of `K`, which is stuck. -/
theorem dropOut_class_eq
    (d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw (KD.disjointUnion Me)) S) :
    d = dropOutClass := by
  obtain ⟨d₀, hd₀⟩ := RawConstellation.SingleClass.of_presentationEquiv dropOutEquiv.symm
    ⟨_, eq_inr_single (noLinkAcross_Dc _) Stuck.Φ12_no_class Dc_unlinked⟩
  exact (hd₀ d).trans (hd₀ dropOutClass).symm

/-- **So `K + [d] ⊥^1 [−e]`, counting classes.** -/
theorem dropOut_orthogonalOneClasses : OrthogonalOneClasses S KD Me :=
  ⟨dropOutClass, dropOut_class_eq⟩

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))

/-- **Its entry is `[d]`.** -/
theorem dropOutClass_entry : rayInjectiveExecution hMGU dropOutClass = Quotient.mk _ starD :=
  (rayInjectiveExecution_transport hMGU _ _).trans
    (execution_inr_single hMGU (noLinkAcross_Dc _) Dc_unlinked)

/-- **And `K + [d] ⊥^R [−e]`, counting classes**: `[d]` is the star of uncoloured rays of
`(K + [d]) ⊎ [−e]`, whose stars are below `13`. -/
theorem dropOut_orthogonalRootsClasses : OrthogonalRootsClasses hMGU S KD Me :=
  ⟨13, ((supportBelow_ofList [starK]).disjointUnion (supportBelow_ofList [starD])).disjointUnion
      (supportBelow_ofList [starMe]), dropOutClass, dropOut_class_eq,
    (dropOutClass_entry hMGU).trans
      (roots_eq_single (Φ := KD.disjointUnion Me) (N := 13) (t := rayD) rfl).symm⟩

/-- **`Ex(K + [d]) ⊎ [−e]` has the entries `[d]` and `[−e]`**: it presents `[d] ⊎ [−e]`
(`execution_KD`), with no link. -/
theorem dropOut_executed_entries :
    rayInjectiveExecutionEntries hMGU ((rayInjectiveExecutionRaw hMGU KD S).disjointUnion Me) S
        (Quotient.mk _ starD) ∧
      rayInjectiveExecutionEntries hMGU ((rayInjectiveExecutionRaw hMGU KD S).disjointUnion Me) S
        (Quotient.mk _ starMe) := by
  obtain ⟨ε⟩ := execution_KD hMGU
  rw [rayInjectiveExecutionEntries_presentationEquiv hMGU
    (ε.disjointUnion (RawConstellation.PresentationEquiv.refl Me))]
  exact ⟨⟨_, (rayInjectiveExecution_inl hMGU (Dc_noLinkAcross Me) _).trans
      (rayInjectiveExecution_single hMGU Dc_unlinked ⟨0, rfl⟩)⟩,
    ⟨_, (rayInjectiveExecution_inr hMGU (Dc_noLinkAcross Me) _).trans
      (rayInjectiveExecution_single hMGU Me_unlinked ⟨0, rfl⟩)⟩⟩

/-- **So `Ex(K + [d]) ⊥^1 [−e]` fails, on sets of entries**: two different entries
(`starD_ne_starMe`). -/
theorem dropOut_not_orthogonalOne :
    ¬ OrthogonalOne hMGU S (rayInjectiveExecutionRaw hMGU KD S) Me :=
  not_singleEntry_of_two (dropOut_executed_entries hMGU).1 (dropOut_executed_entries hMGU).2
    starD_ne_starMe

/-- **Target 2 holds**: `(K + [d]) ⊎ [−e]` has one class (`dropOut_class_eq`), and
`Ex(K + [d]) ⊎ [−e]` two entries, so more than one class. -/
theorem lemma5_2_oneClasses_fails_holds : lemma5_2_oneClasses_fails := fun hMGU =>
  ⟨dropOut_orthogonalOneClasses,
    fun h => dropOut_not_orthogonalOne hMGU (OrthogonalOneClasses.orthogonalOne hMGU S h)⟩

/-- **Target 2′ holds**: the one class of `(K + [d]) ⊎ [−e]` has the entry `[d]`, its star of
uncoloured rays; `⊥^R` implies `⊥^1`, which fails on the right. -/
theorem lemma5_2_rootsClasses_fails_holds : lemma5_2_rootsClasses_fails := fun hMGU =>
  ⟨dropOut_orthogonalRootsClasses hMGU, fun h => dropOut_not_orthogonalOne hMGU
    (OrthogonalRoots.orthogonalOne hMGU S (OrthogonalRootsClasses.orthogonalRoots hMGU S h))⟩

/-- **The drop-out also refutes Lemma 5.2 on sets of entries**, for `⊥^1` and `⊥^R` (beyond the
targets): counting classes implies counting entries on the left, and the right has two entries. -/
theorem lemma5_2_dropOut_sets :
    (OrthogonalOne hMGU S KD Me ∧ ¬ OrthogonalOne hMGU S (rayInjectiveExecutionRaw hMGU KD S) Me) ∧
      (OrthogonalRoots hMGU S KD Me ∧
        ¬ OrthogonalRoots hMGU S (rayInjectiveExecutionRaw hMGU KD S) Me) :=
  ⟨⟨OrthogonalOneClasses.orthogonalOne hMGU S dropOut_orthogonalOneClasses,
      dropOut_not_orthogonalOne hMGU⟩,
    ⟨OrthogonalRootsClasses.orthogonalRoots hMGU S (dropOut_orthogonalRootsClasses hMGU),
      fun h => dropOut_not_orthogonalOne hMGU (OrthogonalRoots.orthogonalOne hMGU S h)⟩⟩

end DropOut

end TranscendentalSyntax.SourceStellar.TrefoilCounterexample
