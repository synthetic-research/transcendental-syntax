import Calibration.StuckStarCounterexample

/-!
# No location held by three: the D3 bridge fails, and a source-qualified obstruction to §69.43

Thesis §69.43 (eng-thesis-v2.txt, ll. 15372–15387; the text file prints `⊎` as `]` and
loses subscripts, both restored here):
> **Theorem (Associativity of (pairwise) execution).** Choose a set of colours C ⊆ F+ ⊎ F−.
> For constellations Φ1, Φ2 and Φ3 such that ⋒C(Φ1, Φ2, Φ3) = ∅, we have:
> ExC(Φ1 ⊎ ExC(Φ2 ⊎ Φ3)) = ExC(ExC(Φ1 ⊎ Φ2) ⊎ Φ3).
>
> *Proof.* Assume we have ⋒C(Φ1, Φ2, Φ3) = ∅. Hence, by definition, no ray is shared by the
> three constellations. Let P(i, j), be the set of paths reaching (Φ1 ⊎ Φ2 ⊎ Φ3)[i][j] in
> D[Φ1 ⊎ Φ2 ⊎ Φ3; A]. By the previous statement, these paths traverse at most two
> constellations in {Φ1, Φ2, Φ3}. By using the reasoning of the proof of partial
> pre-execution (cf. Lemma 64.9), the paths P(i, j) traversing Φ2 and Φ3 can be reduced with
> no effect on other connexions (since no rays are shared). Hence, the stars of Φ1 can
> connect to the stars of ExC(Φ2 ⊎ Φ3) in the same way as in Φ2 ⊎ Φ3. It follows that
> ExC(Φ1 ⊎ ExC(Φ2 ⊎ Φ3)) = ExC(Φ1 ⊎ Φ2 ⊎ Φ3). By the same reasoning, we also have
> ExC(ExC(Φ1 ⊎ Φ2) ⊎ Φ3) = ExC(Φ1 ⊎ Φ2 ⊎ Φ3), hence execution is associative.

Its premise is thesis §64.7 (ll. 13820–13838; the displayed sum, `∑_{i=1}^n Φi`, is split
over three lines in the text file):
> **Definition (Shared rays).** We define the set of rays shared by the constellations
> Φ1, ..., Φn w.r.t. a set of colours C ⊆ F+ ⊎ F− as the set:
> ⋒C(Φ1, ..., Φn) := {(∑_{i=1}^n Φi)[i][j] | (∑_{i=1}^n Φi)[i][j] is reachable from some
> Φi[k][l] for all 1 ≤ i ≤ n in IMC(Φ) with a non-empty path}.
> We omit the set of colours when we consider all colours.

where the interaction map `IMC(Φ)` of §64.4 (ll. 13807–13812) joins two rays when they are
linked, "or i = i′ (in order to travel from one star to another)".

#58's research agent D3S proposed a located form, **the D3 bridge** (`D3Bridge`): on located
objective constellations where no location is held by all three (`NoLocationOfThree`), execution
is associative, up to equivalent presentations, wherever both sides have finitely many classes.
This module refutes it in Lean, for the library's reconstructed ray-injective execution, with
three variable-free triples over #291's signature (`StuckStarCounterexample`): four colours with
no argument, every colour selected, and
a location for each colour, at which every constellation over the signature is located. In each,
the third constellation is **inert** (`ThirdInert`): no ray of it can be linked to a ray of the
other two. The left side is `Ex(Φ1 ⊎ Ex(Φ2 ⊎ Φ3))`, the right side `Ex(Ex(Φ1 ⊎ Φ2) ⊎ Φ3)`.
- **Competition** (`competitionNotAssoc_holds`): `Φ1 = [−c]`, `Φ2 = [+c] + [−c]`,
  `Φ3 = [+b, +b′]`. `[−c]` is an entry of the left side and not of the right
  (`Competition.left_entry`, `Competition.not_right_entry`). Executing `Φ2 ⊎ Φ3` first uses up the
  one `[+c]` within `Φ2`, so `Ex(Φ2)` has only empty stars (`starsIn_execution_nil`), and the left
  union presents `Φ1 ⊎ (Ex(Φ2) ⊎ Φ3)` (`Competition.leftEquiv`), with no link: its classes are its
  stars `[−c]`, `[]` and `[+b, +b′]`. On the right, `Ex(Φ1 ⊎ Φ2)` has only empty stars, and the
  right union's stars have no ray or two.
- **Competition, counting classes** (`competitionClassesNotAssoc_holds`): `Φ1 = [−c] + [+c]`,
  `Φ2 = [+c] + [−c]`, `Φ3 = ∅`. Both sides have the one entry `[]`
  (`CompetitionClasses.left_entries`, `CompetitionClasses.right_entries`), and they are not
  equivalent presentations (`CompetitionClasses.not_presentations`): the right side has an
  occurrence for each class of `[−c] + [+c] + [+c] + [−c]`, among them three different pairs,
  while the left side's occurrences inject into the classes of `[−c] + [+c]` and of
  `[+c] + [−c]`, which have one class each (by hand, two classes against four).
- **A stuck star** (`stuckNotAssoc_holds`): `Φ1 = [−e]`, `Φ2 = [−c, +c, +c, +e]` (#291's `K`) and
  `Φ3 = [+b, +b′]` (#291's `G`). `K` lies in no saturated diagram where only `K` has `c`-rays
  (`StuckStarCounterexample.class_no_K`). So `Ex(K ⊎ G)` presents `G` (`Stuck.execution_23`), and
  `[−e]` is an entry of the left side (`Stuck.left_entry`); but `[−e] ⊎ K` has no class, as `−e`
  must be linked to `K` (`Stuck.Φ12_no_class`), and the right side's only stars are copies of `G`
  (`Stuck.not_right_entry`). Entries that differ rule out equivalent presentations
  (`entries_eq_of_presentationEquivalent`).

Each triple meets every premise of `D3Bridge`, with `L` every location: the union is objective
(`objective`) and located (`StuckStarCounterexample.locatedAt`), no location is held by all three
(`noLocationOfThree_of_tags`), both sides have finitely many classes, and the third constellation
is inert. So `D3Bridge` fails, for every `hMGU` (`notD3Bridge_holds`, through the stuck star).

**The census.** The finiteness premises ask for every class of constellations in which a ray has
two partners, as `[−c] + [+c] + [−c]`, which #292's results on at most one partner do not reach.
Every class of a constellation of `[+c]`s and `[−c]`s, with at least one of each, is the pair of
a `[+c]` and a `[−c]` (`eq_pairClass`): each ray has a partner, so a saturated diagram has an
edge; each star has one ray, so by ray-injectivity each vertex is at one edge, and a connected
diagram is one edge (`pair_eq_of_shape`). So such a constellation with bounded support has
finitely many classes (`finiteClasses_of_pairs`), one when it has one `[+c]` and one `[−c]`
(`classes_subsingleton`), and pairs at different stars are different classes (`pairClass_eq`).
Executions inherit finitely many classes (`finiteClasses_execution`).

**A source-qualified obstruction to thesis §69.43, by hand, under every reading of §64.7** that
#58's record
7413578980 lists, since in each triple `Φ3` is inert:
- *Walks* (the interaction map's paths, as §64.7 prints them): an edge of `IMC` at a ray of
  `Φ3` is a link, which joins it to a ray of `Φ3`, or an edge within its star, which is a star
  of `Φ3`. So a non-empty path from a ray of `Φ3` stays among the rays of `Φ3`, and one from a
  ray of `Φ1` never reaches them: no ray is reachable from a ray of each of the three.
- *Single links* (§64.8's example lists only rays linked across): no ray of `Φ3` is linked at
  all, so no ray is linked to each of the three.
- *Locations*: `Φ3` holds the locations `b` and `b′` only, where `Φ1` holds none
  (`NoLocationOfThree`, proved).

So `⋒C(Φ1, Φ2, Φ3) = ∅` under each reading, and §69.43's conclusion fails on these triples, on
the library's execution. §64.7 is not formalised; that `⋒C` is empty is a reading, by hand, not a
theorem. By hand, not formalised here, `Ex(Φ1 ⊎ Φ2 ⊎ Φ3)` is the right side in all three
triples, so the proof's first step, `ExC(Φ1 ⊎ ExC(Φ2 ⊎ Φ3)) = ExC(Φ1 ⊎ Φ2 ⊎ Φ3)`, is the one
that fails: executing `Φ2 ⊎ Φ3` first uses up a ray (competition) or drops a stuck star. Thesis
§69.44's proof, "This is a direct consequence of the associativity (cf. Theorem 69.43)"
(l. 15398), fails with it; §69.44's statement is not checked here.

This is a source-qualified obstruction, argued by hand from the thesis's text, not a machine
check of it: §64.7 is not formalised, and the library's execution is a reconstruction whose
actualisation and free rays differ from the sources in recorded ways. What Lean checks is that the
D3 bridge fails, and that the two bracketings differ, on that reconstruction. And what fails is a
premise that only excludes rays or locations shared by all three: conditions on pairwise sharing,
or on competition inside and across the parts, can exclude these examples.

**Choices.**
- The selection is every colour, and the locations are the colours (`StuckStarCounterexample.Λ`),
  so `L` is every location.
- `ThirdInert` reads "cannot be linked" with the library's `Dual`, through
  `RawConstellation.NoLinkAcross`, in either order.
- The definitions are those of #58's record 7413578980, §5: `HoldsAt` and `NoLocationOfThree`
  (§2's `Locations.Holds` and `Locations.NoLocationOfThree`, with the system of locations as an
  argument), `ExecutionAssocEntries`, `ExecutionAssocPresentations` and `D3Bridge`.
- The triples are over #291's signature, so that one system of locations serves all three; the
  competition does not use #194's one-colour constellations (`SharedRayCounterexample`), whose
  signature has no colour for `[+b, +b′]`.

**`Classical.choice`.** The execution chooses representatives (`rayInjectiveExecutionRaw`), so
every statement about it uses choice. Here also `finiteClasses_of_pairs` decides `Ψ a = some _`
classically to list the pairs, and saturation arguments go by contradiction
(`StuckStarCounterexample.incident_of_dual`).

What this does not show: the repaired, per-bracketing conditions of the record's §4.3, which are
not stated here; anything about §69.44's statement, C3 or MLL.

Scope: the library's ray-injective execution (`rayInjectiveExecutionRaw`), with ES2022's
correctness and structural saturation, under `hMGU`; the union is #174's
`RawConstellation.disjointUnion`. Entries are stars up to α and reindexing, and classes are
counted up to diagram isomorphism. A calibration for #58 (B1.4, D3).
-/

namespace TranscendentalSyntax.SourceStellar.AssociativityWithoutSharingCounterexample

/-! ## The statements -/

section Statements

variable {σ : Signature} {Loc : Type}

/-- **The constellation `Φ` holds the location `ℓ`**, for the selection `S`: a ray of `Φ` with a
colour in `S` is at `ℓ`. -/
def HoldsAt (Λ : Locations σ Loc) (S : Bool → Nat → Prop) (ℓ : Loc)
    (Φ : RawConstellation σ) : Prop :=
  ∃ (i : Nat) (r : IndexedRay Φ i), HasSelectedColour S r.value ∧ Λ.At ℓ r.value

/-- **No location is held by all three** of `Φ₁`, `Φ₂` and `Φ₃`: the D3 bridge's located
replacement for thesis §64.7's `⋒C(Φ1, Φ2, Φ3) = ∅`. -/
def NoLocationOfThree (Λ : Locations σ Loc) (S : Bool → Nat → Prop)
    (Φ₁ Φ₂ Φ₃ : RawConstellation σ) : Prop :=
  ∀ ℓ, ¬ (HoldsAt Λ S ℓ Φ₁ ∧ HoldsAt Λ S ℓ Φ₂ ∧ HoldsAt Λ S ℓ Φ₃)

/-- **The third constellation is inert**: no ray of `Φ₃` can be linked for `S` to a ray of `Φ₁`
or of `Φ₂`, in either order, for the library's `Dual` (`RawConstellation.NoLinkAcross`). -/
def ThirdInert (S : Bool → Nat → Prop) (Φ₁ Φ₂ Φ₃ : RawConstellation σ) : Prop :=
  Φ₁.NoLinkAcross Φ₃ S ∧ Φ₂.NoLinkAcross Φ₃ S

/-- **Associativity of execution on sets of entries**: `Ex(Φ₁ ⊎ Ex(Φ₂ ⊎ Φ₃))` and
`Ex(Ex(Φ₁ ⊎ Φ₂) ⊎ Φ₃)` have the same entries. -/
def ExecutionAssocEntries (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    (S : Bool → Nat → Prop) (Φ₁ Φ₂ Φ₃ : RawConstellation σ) : Prop :=
  rayInjectiveExecutionEntries hMGU
      (Φ₁.disjointUnion (rayInjectiveExecutionRaw hMGU (Φ₂.disjointUnion Φ₃) S)) S =
    rayInjectiveExecutionEntries hMGU
      ((rayInjectiveExecutionRaw hMGU (Φ₁.disjointUnion Φ₂) S).disjointUnion Φ₃) S

/-- **Associativity of execution counting classes**: `Ex(Φ₁ ⊎ Ex(Φ₂ ⊎ Φ₃))` and
`Ex(Ex(Φ₁ ⊎ Φ₂) ⊎ Φ₃)` are equivalent presentations, multiplicities included. -/
def ExecutionAssocPresentations
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    (S : Bool → Nat → Prop) (Φ₁ Φ₂ Φ₃ : RawConstellation σ) : Prop :=
  (rayInjectiveExecutionRaw hMGU
      (Φ₁.disjointUnion (rayInjectiveExecutionRaw hMGU (Φ₂.disjointUnion Φ₃) S))
        S).PresentationEquivalent
    (rayInjectiveExecutionRaw hMGU
      ((rayInjectiveExecutionRaw hMGU (Φ₁.disjointUnion Φ₂) S).disjointUnion Φ₃) S)

/-- **The D3 bridge**, as #58's record 7413578980 (§5) states D3S's proposal: for every set `L`
of locations and every triple whose union is objective and located at `L`, with no location held
by all three, if both sides have finitely many classes, execution is associative up to
equivalent presentations. -/
def D3Bridge (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    (Λ : Locations σ Loc) (S : Bool → Nat → Prop) : Prop :=
  ∀ (L : Loc → Prop) (Φ₁ Φ₂ Φ₃ : RawConstellation σ),
    ((Φ₁.disjointUnion Φ₂).disjointUnion Φ₃).Objective →
    Λ.LocatedAt L S ((Φ₁.disjointUnion Φ₂).disjointUnion Φ₃) →
    NoLocationOfThree Λ S Φ₁ Φ₂ Φ₃ →
    (Φ₁.disjointUnion (rayInjectiveExecutionRaw hMGU (Φ₂.disjointUnion Φ₃) S)).FiniteClasses S →
    ((rayInjectiveExecutionRaw hMGU (Φ₁.disjointUnion Φ₂) S).disjointUnion Φ₃).FiniteClasses S →
    ExecutionAssocPresentations hMGU S Φ₁ Φ₂ Φ₃

end Statements

/-! ## The three triples -/

open StuckStarCounterexample

/-- `[+c]` (`q = true`) and `[−c]` (`q = false`). -/
abbrev starC (q : Bool) : RawStar σ := starOf [(c, q)]

/-- `[−e]`. -/
abbrev starMe : RawStar σ := starOf [(e, false)]

namespace Competition

/-- `Φ₁ = [−c]`. -/
def Φ1 : RawConstellation σ := RawConstellation.ofList [starC false]

/-- `Φ₂ = [+c] + [−c]`. -/
def Φ2 : RawConstellation σ := RawConstellation.ofList [starC true, starC false]

/-- `Φ₃ = [+b, +b′]`, #291's `G`. -/
abbrev Φ3 : RawConstellation σ := Gc

end Competition

namespace CompetitionClasses

/-- `Φ₁ = [−c] + [+c]`. -/
def Φ1 : RawConstellation σ := RawConstellation.ofList [starC false, starC true]

/-- `Φ₂ = [+c] + [−c]`, the competition's `Φ₂`. -/
abbrev Φ2 : RawConstellation σ := Competition.Φ2

/-- `Φ₃ = ∅`. -/
abbrev Φ3 : RawConstellation σ := emptyConstellation σ

end CompetitionClasses

namespace Stuck

/-- `Φ₁ = [−e]`. -/
def Φ1 : RawConstellation σ := RawConstellation.ofList [starMe]

/-- `Φ₂ = [−c, +c, +c, +e]`, #291's `K`. -/
abbrev Φ2 : RawConstellation σ := Kc

/-- `Φ₃ = [+b, +b′]`, #291's `G`. -/
abbrev Φ3 : RawConstellation σ := Gc

end Stuck

/-! ## The targets -/

/-- **1. Competition breaks associativity on sets of entries, with every premise of the D3
bridge** (proved below: `competitionNotAssoc_holds`; #58 record 7413578980, §4.1's A). For every
`hMGU`, `Φ1 = [−c]`, `Φ2 = [+c] + [−c]` and `Φ3 = [+b, +b′]`: the two sides have different
entries; the union is objective and located at every location; no location is held by all
three; both sides have finitely many classes; and `Φ3` is inert. -/
def competitionNotAssoc : Prop :=
  ∀ hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n),
    ¬ ExecutionAssocEntries hMGU S Competition.Φ1 Competition.Φ2 Competition.Φ3 ∧
      ((Competition.Φ1.disjointUnion Competition.Φ2).disjointUnion Competition.Φ3).Objective ∧
      Λ.LocatedAt (fun _ => True) S
        ((Competition.Φ1.disjointUnion Competition.Φ2).disjointUnion Competition.Φ3) ∧
      NoLocationOfThree Λ S Competition.Φ1 Competition.Φ2 Competition.Φ3 ∧
      (Competition.Φ1.disjointUnion (rayInjectiveExecutionRaw hMGU
        (Competition.Φ2.disjointUnion Competition.Φ3) S)).FiniteClasses S ∧
      ((rayInjectiveExecutionRaw hMGU (Competition.Φ1.disjointUnion Competition.Φ2) S).disjointUnion
        Competition.Φ3).FiniteClasses S ∧
      ThirdInert S Competition.Φ1 Competition.Φ2 Competition.Φ3

/-- **2. Competition breaks associativity counting classes, with the same entries and every
premise** (proved below: `competitionClassesNotAssoc_holds`; record 7413578980, §4.1's A′). For
every `hMGU`, `Φ1 = [−c] + [+c]`, `Φ2 = [+c] + [−c]` and `Φ3 = ∅`: the two sides have the same
entries and are not equivalent presentations; and every premise holds, as in 1. -/
def competitionClassesNotAssoc : Prop :=
  ∀ hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n),
    ExecutionAssocEntries hMGU S CompetitionClasses.Φ1 CompetitionClasses.Φ2
        CompetitionClasses.Φ3 ∧
      ¬ ExecutionAssocPresentations hMGU S CompetitionClasses.Φ1 CompetitionClasses.Φ2
        CompetitionClasses.Φ3 ∧
      ((CompetitionClasses.Φ1.disjointUnion CompetitionClasses.Φ2).disjointUnion
        CompetitionClasses.Φ3).Objective ∧
      Λ.LocatedAt (fun _ => True) S
        ((CompetitionClasses.Φ1.disjointUnion CompetitionClasses.Φ2).disjointUnion
          CompetitionClasses.Φ3) ∧
      NoLocationOfThree Λ S CompetitionClasses.Φ1 CompetitionClasses.Φ2 CompetitionClasses.Φ3 ∧
      (CompetitionClasses.Φ1.disjointUnion (rayInjectiveExecutionRaw hMGU
        (CompetitionClasses.Φ2.disjointUnion CompetitionClasses.Φ3) S)).FiniteClasses S ∧
      ((rayInjectiveExecutionRaw hMGU
        (CompetitionClasses.Φ1.disjointUnion CompetitionClasses.Φ2) S).disjointUnion
          CompetitionClasses.Φ3).FiniteClasses S ∧
      ThirdInert S CompetitionClasses.Φ1 CompetitionClasses.Φ2 CompetitionClasses.Φ3

/-- **3. A stuck star breaks associativity on sets of entries and counting classes, with every
premise** (proved below: `stuckNotAssoc_holds`; record 7413578980, §4.1's B). For every `hMGU`,
`Φ1 = [−e]`, `Φ2 = [−c, +c, +c, +e]` and `Φ3 = [+b, +b′]`: the two sides have different entries
and are not equivalent presentations; and every premise holds, as in 1. -/
def stuckNotAssoc : Prop :=
  ∀ hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n),
    ¬ ExecutionAssocEntries hMGU S Stuck.Φ1 Stuck.Φ2 Stuck.Φ3 ∧
      ¬ ExecutionAssocPresentations hMGU S Stuck.Φ1 Stuck.Φ2 Stuck.Φ3 ∧
      ((Stuck.Φ1.disjointUnion Stuck.Φ2).disjointUnion Stuck.Φ3).Objective ∧
      Λ.LocatedAt (fun _ => True) S ((Stuck.Φ1.disjointUnion Stuck.Φ2).disjointUnion Stuck.Φ3) ∧
      NoLocationOfThree Λ S Stuck.Φ1 Stuck.Φ2 Stuck.Φ3 ∧
      (Stuck.Φ1.disjointUnion (rayInjectiveExecutionRaw hMGU
        (Stuck.Φ2.disjointUnion Stuck.Φ3) S)).FiniteClasses S ∧
      ((rayInjectiveExecutionRaw hMGU (Stuck.Φ1.disjointUnion Stuck.Φ2) S).disjointUnion
        Stuck.Φ3).FiniteClasses S ∧
      ThirdInert S Stuck.Φ1 Stuck.Φ2 Stuck.Φ3

/-- **4. The D3 bridge fails** (proved below: `notD3Bridge_holds`; record 7413578980, §5): for
every `hMGU`, some system of locations, here a location for each colour, makes `D3Bridge` false
with every colour selected. -/
def notD3Bridge : Prop :=
  ∀ hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n),
    ∃ (Loc : Type) (Λ' : Locations σ Loc), ¬ D3Bridge hMGU Λ' S

/-! ## Rays, locations and stars over the signature -/

/-- **Every term over `σ` is objective**: no symbol has an argument. -/
theorem objectiveRay (t : Term σ) : ObjectiveRay t := by
  cases t with
  | var x => exact .inl (.var x)
  | app h args =>
      cases h with
      | plain f => exact .inl (.app f args fun i => Fin.elim0 i)
      | colour p f hf => exact .inr ⟨p, f, hf, args, rfl, fun i => Fin.elim0 i⟩

/-- **So every constellation over `σ` is objective.** -/
theorem objective (Ψ : RawConstellation σ) : Ψ.Objective := fun r => objectiveRay r.value

/-- **A ray `±k` is at the location `k` only.** -/
theorem eq_of_at {ℓ k : Fin 4} {p : Bool} (h : Λ.At ℓ (ray k p)) : ℓ = k := by
  obtain ⟨π, hπ⟩ := h
  injection hπ with hh
  injection hh with hh
  exact Fin.ext hh.symm

/-- **A constellation holds only the colours of its tags.** -/
theorem holdsAt_tag {Ψ : RawConstellation σ} {Ls : List (List Tag)} (h : StarsIn Ψ Ls)
    {ℓ : Fin 4} (hℓ : HoldsAt Λ S ℓ Ψ) : ∃ x ∈ Ls.flatten, x.1 = ℓ := by
  obtain ⟨_, r, -, hat⟩ := hℓ
  obtain ⟨x, hx, hr⟩ := h.ray_mem r
  rw [hr] at hat
  exact ⟨x, hx, (eq_of_at hat).symm⟩

/-- **No location is held by all three** when no colour of `Φ₁` is a colour of `Φ₃`. -/
theorem noLocationOfThree_of_tags {Φ₁ Φ₂ Φ₃ : RawConstellation σ} {A B : List (List Tag)}
    (h₁ : StarsIn Φ₁ A) (h₃ : StarsIn Φ₃ B) (hAB : ∀ x ∈ A.flatten, ∀ y ∈ B.flatten, x.1 ≠ y.1) :
    NoLocationOfThree Λ S Φ₁ Φ₂ Φ₃ := fun _ ⟨hl₁, _, hl₃⟩ => by
  obtain ⟨x, hx, rfl⟩ := holdsAt_tag h₁ hl₁
  obtain ⟨y, hy, hxy⟩ := holdsAt_tag h₃ hl₃
  exact hAB x hx y hy hxy.symm

/-- The empty constellation has no star. -/
theorem starsIn_empty : StarsIn (emptyConstellation σ) [] := fun _ _ h => by cases h

/-- The stars of a constellation of a list of stars. -/
theorem starsIn_ofList_map (Ls : List (List Tag)) :
    StarsIn (RawConstellation.ofList (Ls.map starOf)) Ls := fun _ _ h => by
  obtain ⟨L, hL, rfl⟩ := List.mem_map.mp (List.mem_of_getElem? h)
  exact ⟨L, hL, rfl⟩

/-! ## Executions -/

section Executions

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))

/-- **Every ray of `Ψ` has a partner** in `Ψ`. -/
def AllPartnered (Ψ : RawConstellation σ) : Prop :=
  ∀ {i : Nat} (r : IndexedRay Ψ i), ∃ (j : Nat) (s : IndexedRay Ψ j), Dual S r.value s.value

/-- **Every ray has a partner** when every ray is `+c` or `−c` and both occur. -/
theorem allPartnered_of_tags {Ψ : RawConstellation σ} {Ls : List (List Tag)} (h : StarsIn Ψ Ls)
    (hc : ∀ x ∈ Ls.flatten, x.1 = c) {a b : Nat} (ha : Ψ a = some (starC true))
    (hb : Ψ b = some (starC false)) : AllPartnered Ψ := by
  intro i r
  obtain ⟨⟨k, q⟩, hx, hr⟩ := h.ray_mem r
  obtain rfl : k = c := hc _ hx
  rw [hr]
  cases q
  · exact ⟨a, rayAt ha ⟨0, by decide⟩, dual_ray_iff.mpr ⟨rfl, rfl⟩⟩
  · exact ⟨b, rayAt hb ⟨0, by decide⟩, dual_ray_iff.mpr ⟨rfl, rfl⟩⟩

/-- **When every ray has a partner, every class is closed, with the entry `[]`**: a free ray could
be linked, against saturation. -/
theorem entry_empty_of_allPartnered {Ψ : RawConstellation σ} (hp : AllPartnered Ψ)
    (d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Ψ) S) :
    rayInjectiveExecution hMGU d = UnorderedAlphaStar.empty := by
  have hi := d.onRaw_rayInjective
  have hsat := (rayInjectiveSaturated_iff_not_linkable _ hi).mp d.onRaw_saturated
  have hclosed : DiagramClosed (presentedDiagramOver d.onRaw) := by
    rintro ⟨q, havail, hinc⟩
    obtain ⟨r, hr⟩ := (presentedDiagramOver d.onRaw).rawRayAtAvailablePort q havail
    obtain ⟨_, s, hd⟩ := hp r
    have hq : (⟨q.vertex, r.index.val⟩ : RayPort d.onRaw.presentation.graph) = q := by
      rw [hr]
      rfl
    exact hinc (hq ▸ incident_of_dual d.onRaw hsat r s hd)
  have hd : d = RayInjectiveCorrectSaturatedDiagram.ofClosed (presentedDiagramOver d.onRaw) hi
      hclosed d.onRaw_correct :=
    Subtype.ext (Subtype.ext d.onRaw_class.symm)
  rw [hd]
  exact rayInjectiveExecution_ofClosed hMGU _ hi hclosed _

/-- **So the stars of its execution are empty.** -/
theorem starsIn_execution_nil {Ψ : RawConstellation σ} (hp : AllPartnered Ψ) :
    StarsIn (rayInjectiveExecutionRaw hMGU Ψ S) [[]] := by
  intro i s hs
  have ho : (rayInjectiveExecutionRaw hMGU Ψ S i).isSome := by rw [hs]; rfl
  have h := rayInjectiveExecutionRaw_starAt hMGU (A := S) ⟨i, ho⟩
  rw [entry_empty_of_allPartnered hMGU hp,
    show (rayInjectiveExecutionRaw hMGU Ψ S).starAt ⟨i, ho⟩ = s from
      Option.get_of_eq_some ho hs] at h
  obtain ⟨π, -, -⟩ := Quotient.exact h
  obtain ⟨n, f⟩ := s
  obtain rfl : n = 0 := π.eq_of_fin
  exact ⟨[], List.mem_singleton_self _, congrArg (Sigma.mk 0) (funext fun k => Fin.elim0 k)⟩

/-- **A constellation with no class has an execution with no star.** -/
theorem starsIn_execution_none {Ψ : RawConstellation σ}
    (h : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Ψ) S → False) :
    StarsIn (rayInjectiveExecutionRaw hMGU Ψ S) [] := fun i _ hs =>
  (h ((rayInjectiveExecutionRaw_occurrences hMGU).forward ⟨i, by rw [hs]; rfl⟩)).elim

/-- **With no link, the entries are the stars**, up to α and reindexing. -/
theorem entries_unlinked {X : RawConstellation σ} (hX : DependencyEdge X S → False)
    (s : UnorderedAlphaStar σ) :
    rayInjectiveExecutionEntries hMGU X S s ↔ ∃ o : X.Occurrence, Quotient.mk _ (X.starAt o) = s :=
  ⟨fun ⟨d, hd⟩ => ⟨(unlinkedCensus hX).forward d,
      (rayInjectiveExecution_unlinked hMGU hX d).symm.trans hd⟩,
    fun ⟨o, ho⟩ => ⟨RayInjectiveCorrectSaturatedDiagram.single hX o,
      (rayInjectiveExecution_single hMGU hX o).trans ho⟩⟩

/-- **A star of `X` has a tag list of `Ls`.** -/
theorem starAt_of_starsIn {X : RawConstellation σ} {Ls : List (List Tag)} (h : StarsIn X Ls)
    (o : X.Occurrence) : ∃ L ∈ Ls, X.starAt o = starOf L :=
  h o.val _ (Option.some_get o.property).symm

/-- **Equivalent executions have the same entries.** -/
theorem entries_eq_of_presentationEquivalent {X Y : RawConstellation σ}
    (h : (rayInjectiveExecutionRaw hMGU X S).PresentationEquivalent
      (rayInjectiveExecutionRaw hMGU Y S)) :
    rayInjectiveExecutionEntries hMGU X S = rayInjectiveExecutionEntries hMGU Y S := by
  obtain ⟨e⟩ := h
  funext s
  apply propext
  rw [rayInjectiveExecutionEntries_iff, rayInjectiveExecutionEntries_iff]
  exact ⟨fun ⟨o, ho⟩ => ⟨e.occurrence.forward o, (Quotient.sound (e.star o).variant).symm.trans ho⟩,
    fun ⟨o, ho⟩ => ⟨e.symm.occurrence.forward o,
      (Quotient.sound (e.symm.star o).variant).symm.trans ho⟩⟩

/-- **An execution has finitely many classes when its input has**: it has no link, so its classes
are its stars, one for each class of the input. -/
theorem finiteClasses_execution {Ψ : RawConstellation σ} (h : Ψ.FiniteClasses S) :
    (rayInjectiveExecutionRaw hMGU Ψ S).FiniteClasses S := by
  obtain ⟨L, hL⟩ := h
  have hR := rayInjectiveExecutionRaw_no_dependencyEdge hMGU Ψ S
  refine ⟨L.map fun d =>
    (unlinkedCensus hR).backward ((rayInjectiveExecutionRaw_occurrences hMGU).backward d),
    fun c => List.mem_map.mpr ⟨_, hL ((rayInjectiveExecutionRaw_occurrences hMGU).forward
      ((unlinkedCensus hR).forward c)), ?_⟩⟩
  rw [(rayInjectiveExecutionRaw_occurrences hMGU).leftInv, (unlinkedCensus hR).leftInv]

/-- **A constellation of one star with no link has finitely many classes**: one. -/
theorem finiteClasses_single {s : RawStar σ}
    (h : DependencyEdge (RawConstellation.ofList [s]) S → False) :
    (RawConstellation.ofList [s]).FiniteClasses S :=
  ⟨[RayInjectiveCorrectSaturatedDiagram.single h ⟨0, rfl⟩], fun d =>
    List.mem_singleton.mpr (ofList_class_eq h d)⟩

end Executions

/-! ## Pairs: the classes of constellations of `[+c]`s and `[−c]`s -/

section Pair

private theorem fin2 (w : Fin 2) : w = 0 ∨ w = 1 := by
  have hw := w.isLt
  by_cases hz : w.val = 0
  · exact Or.inl (Fin.ext hz)
  · exact Or.inr (Fin.ext (by show w.val = 1; omega))

variable {Ψ : RawConstellation σ} {a b : Nat} (ha : Ψ a = some (starC true))
  (hb : Ψ b = some (starC false))

/-- The link from the `+c` at `a` to the `−c` at `b`. -/
def pairEdge : DependencyEdge Ψ S where
  source := a
  target := b
  left := rayAt ha ⟨0, by decide⟩
  right := rayAt hb ⟨0, by decide⟩
  dual := dual_ray_iff.mpr ⟨rfl, rfl⟩

/-- **The pair**: the `[+c]` at `a` linked to the `[−c]` at `b`. -/
def pairPresented : PresentedDiagram Ψ S where
  presentation :=
    { graph := ⟨2, 1, fun _ => 0, fun _ => 1⟩
      map :=
        { vertex := fun v => if v.val = 0 then a else b
          vertexDefined := fun v => by
            rcases fin2 v with rfl | rfl
            · show (Ψ a).isSome
              rw [ha]
              rfl
            · show (Ψ b).isSome
              rw [hb]
              rfl
          edge := fun _ => pairEdge ha hb
          preservesSource := fun _ => rfl
          preservesTarget := fun _ => rfl } }
  connected := ⟨Nat.zero_lt_two, fun u v => by
    rcases fin2 u with rfl | rfl <;> rcases fin2 v with rfl | rfl
    · exact .refl _
    · exact .step (0 : Fin 1) (Or.inl ⟨rfl, rfl⟩) (.refl _)
    · exact .step (0 : Fin 1) (Or.inr ⟨rfl, rfl⟩) (.refl _)
    · exact .refl _⟩
  rayLinksSimple := by
    refine ⟨fun e h => ?_, fun e f hne => ?_⟩
    · have hv := congrArg (fun p => p.vertex.val) h
      change (0 : Nat) = 1 at hv
      exact absurd hv (by decide)
    · have he := e.isLt
      have hf := f.isLt
      change e.val < 1 at he
      change f.val < 1 at hf
      exact absurd (Fin.ext (by omega)) hne

theorem pair_rayInjective : DiagramRayInjective (presentedDiagramOver (pairPresented ha hb)) :=
  fun _ e f _ _ => Fin.ext (by
    have he := e.isLt
    have hf := f.isLt
    change e.val < 1 at he
    change f.val < 1 at hf
    omega)

/-- **The pair is closed**: each of its two stars has one ray, and the link uses both. -/
theorem pair_closed : DiagramClosed (presentedDiagramOver (pairPresented ha hb)) := by
  rintro ⟨⟨v, k⟩, hav, hinc⟩
  obtain ⟨r, hr⟩ := (presentedDiagramOver (pairPresented ha hb)).rawRayAtAvailablePort ⟨v, k⟩ hav
  change r.index.val = k at hr
  rcases fin2 v with rfl | rfl
  · obtain ⟨hlt, -⟩ := value_of_found ha r
    have hk : k = 0 := by change r.index.val < 1 at hlt; omega
    subst hk
    exact hinc ⟨⟨0, Nat.zero_lt_one⟩, Or.inl rfl⟩
  · obtain ⟨hlt, -⟩ := value_of_found hb r
    have hk : k = 0 := by change r.index.val < 1 at hlt; omega
    subst hk
    exact hinc ⟨⟨0, Nat.zero_lt_one⟩, Or.inr rfl⟩

/-- **The pair is correct**: every constellation over `σ` is located, so its links rename. -/
theorem pair_correct : (presentedDiagramOver (pairPresented ha hb)).correct2022 :=
  RawConstellation.RenamingLinked.diagramsCorrect
    (Locations.LocatedAt.renamingLinked (locatedAt S Ψ)) _

/-- **The class of the pair**, closed. -/
def pairClass : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Ψ) S :=
  RayInjectiveCorrectSaturatedDiagram.ofClosed _ (pair_rayInjective ha hb) (pair_closed ha hb)
    (pair_correct ha hb)

/-- **Its entry is `[]`.** -/
theorem pairClass_entry (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n)) :
    rayInjectiveExecution hMGU (pairClass ha hb) = UnorderedAlphaStar.empty :=
  rayInjectiveExecution_ofClosed hMGU _ _ _ _

/-- **A diagram with two vertices `u` and `w`, labelled `a` and `b`, and one edge, between the
rays of `u` and `w` at position `0`, is the pair**, up to isomorphism. -/
theorem pair_eq_of_shape (δ : PresentedDiagram Ψ S) {u w : Fin δ.presentation.graph.vertexCount}
    (hne : u ≠ w) (hcover : ∀ x, x = u ∨ x = w) {e₀ : Fin δ.presentation.graph.edgeCount}
    (hall : ∀ f, f = e₀) (hu : δ.presentation.map.vertex u = a)
    (hw : δ.presentation.map.vertex w = b)
    (hlink : SameUndirectedLink (⟨u, 0⟩ : RayPort δ.presentation.graph) ⟨w, 0⟩
      (δ.presentation.leftPort e₀) (δ.presentation.rightPort e₀)) :
    sourceDiagramOf (presentedDiagramOver (pairPresented ha hb)) =
      sourceDiagramOf (presentedDiagramOver δ) :=
  sourceDiagram_eq_of_iso
    { vertex := IndexBijection.ofTwo u w hne hcover
      edge :=
        { forward := fun _ => e₀
          backward := fun _ => ⟨0, Nat.zero_lt_one⟩
          leftInv := fun x => Fin.ext (by
            have hx := x.isLt
            change x.val < 1 at hx
            show 0 = x.val
            omega)
          rightInv := fun y => (hall y).symm }
      starLabel := fun v => by
        rcases fin2 v with rfl | rfl
        · exact hu.symm
        · exact hw.symm
      rayLink := fun _ => hlink }

end Pair

/-! ## The census -/

/-- `[+c]` and `[−c]` are different stars. -/
theorem starC_inj {p q : Bool} (h : starC p = starC q) : p = q := by
  obtain ⟨-, hf⟩ := Sigma.mk.inj h
  exact (ray_injective (congrFun (eq_of_heq hf) ⟨0, Nat.zero_lt_one⟩)).2

/-- **Every class of a constellation of `[+c]`s and `[−c]`s, with at least one of each, is a
pair.** Each ray has a partner, so a saturated diagram has an edge; each star has one ray, so by
ray-injectivity each vertex is at one edge, and a connected diagram is one edge between two
vertices. -/
theorem eq_pairClass {Ψ : RawConstellation σ} {Ls : List (List Tag)} (h : StarsIn Ψ Ls)
    (hLs : ∀ L ∈ Ls, L = [(c, true)] ∨ L = [(c, false)]) {a₀ b₀ : Nat}
    (ha₀ : Ψ a₀ = some (starC true)) (hb₀ : Ψ b₀ = some (starC false))
    (d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Ψ) S) :
    ∃ (a b : Nat) (ha : Ψ a = some (starC true)) (hb : Ψ b = some (starC false)),
      d = pairClass ha hb := by
  have hi := d.onRaw_rayInjective
  have hsat := (rayInjectiveSaturated_iff_not_linkable _ hi).mp d.onRaw_saturated
  have hray : ∀ {i : Nat} (r : IndexedRay Ψ i),
      r.index.val = 0 ∧ ∃ q, Ψ i = some (starC q) ∧ r.value = ray c q := by
    intro i r
    obtain ⟨L, hL, hf, x, hx, hr⟩ := h.ray_cases r
    obtain ⟨hlt, -⟩ := value_of_found hf r
    rcases hLs L hL with rfl | rfl
    · rw [List.mem_singleton.mp hx] at hr
      exact ⟨by change r.index.val < 1 at hlt; omega, true, hf, hr⟩
    · rw [List.mem_singleton.mp hx] at hr
      exact ⟨by change r.index.val < 1 at hlt; omega, false, hf, hr⟩
  let δ := d.onRaw
  obtain ⟨L₀, hL₀, hv₀⟩ := h.vertex_label δ ⟨0, δ.connected.1⟩
  obtain ⟨e₀, -⟩ : PortIncident (presentedDiagramOver δ) ⟨⟨0, δ.connected.1⟩, 0⟩ := by
    rcases hLs L₀ hL₀ with rfl | rfl
    · exact incident_of_dual δ hsat (rayAt hv₀ ⟨0, by decide⟩) (rayAt hb₀ ⟨0, by decide⟩)
        (dual_ray_iff.mpr ⟨rfl, rfl⟩)
    · exact incident_of_dual δ hsat (rayAt hv₀ ⟨0, by decide⟩) (rayAt ha₀ ⟨0, by decide⟩)
        (dual_ray_iff.mpr ⟨rfl, rfl⟩)
  have hleft : ∀ f, δ.presentation.leftPort f = ⟨δ.presentation.graph.source f, 0⟩ :=
    fun f => by
      unfold DiagramPresentation.leftPort
      rw [(hray _).1]
  have hright : ∀ f, δ.presentation.rightPort f = ⟨δ.presentation.graph.target f, 0⟩ :=
    fun f => by
      unfold DiagramPresentation.rightPort
      rw [(hray _).1]
  obtain ⟨-, q, hqs, hlv⟩ := hray (δ.presentation.map.edge e₀).left
  obtain ⟨-, q', hqt, hrv⟩ := hray (δ.presentation.map.edge e₀).right
  have hd := (δ.presentation.map.edge e₀).dual
  rw [hlv, hrv] at hd
  obtain ⟨-, hqq⟩ := dual_ray_iff.mp hd
  rw [δ.presentation.map.preservesSource e₀] at hqs
  rw [δ.presentation.map.preservesTarget e₀] at hqt
  let s := δ.presentation.graph.source e₀
  let t := δ.presentation.graph.target e₀
  have hst : s ≠ t := fun hst => by
    have h' : δ.presentation.map.vertex s = δ.presentation.map.vertex t := by rw [hst]
    rw [h', hqt] at hqs
    have := starC_inj (Option.some.inj hqs)
    subst hqq
    cases q' <;> exact absurd this (by decide)
  have key : ∀ f (v : Fin δ.presentation.graph.vertexCount), (v = s ∨ v = t) →
      (δ.presentation.graph.source f = v ∨ δ.presentation.graph.target f = v) → f = e₀ := by
    intro f v hv hf
    have hf' : PortUsedBy (presentedDiagramOver δ) ⟨v, 0⟩ f := by
      rcases hf with rfl | rfl
      · exact Or.inl (hleft f)
      · exact Or.inr (hright f)
    have he : PortUsedBy (presentedDiagramOver δ) ⟨v, 0⟩ e₀ := by
      rcases hv with rfl | rfl
      · exact Or.inl (hleft e₀)
      · exact Or.inr (hright e₀)
    exact hi _ f e₀ hf' he
  have hcover : ∀ v, v = s ∨ v = t :=
    δ.connected.forall_of_closed (fun v => v = s ∨ v = t) s (Or.inl rfl) fun f =>
      ⟨fun hf => by rw [key f _ hf (Or.inl rfl)]; exact Or.inr rfl,
        fun hf => by rw [key f _ hf (Or.inr rfl)]; exact Or.inl rfl⟩
  have hall : ∀ f, f = e₀ := fun f => key f _ (hcover _) (Or.inl rfl)
  cases q
  · obtain rfl : q' = true := by
      cases q'
      · exact absurd hqq (by decide)
      · rfl
    refine ⟨_, _, hqt, hqs, Subtype.ext (Subtype.ext ?_)⟩
    exact (d.onRaw_class.symm.trans (pair_eq_of_shape hqt hqs δ (Ne.symm hst)
      (fun x => (hcover x).symm) hall rfl rfl (Or.inr ⟨(hright e₀).symm, (hleft e₀).symm⟩)).symm)
  · obtain rfl : q' = false := by
      cases q'
      · rfl
      · exact absurd hqq (by decide)
    refine ⟨_, _, hqs, hqt, Subtype.ext (Subtype.ext ?_)⟩
    exact (d.onRaw_class.symm.trans (pair_eq_of_shape hqs hqt δ hst hcover hall rfl rfl
      (Or.inl ⟨(hleft e₀).symm, (hright e₀).symm⟩)).symm)

/-- **Equal pairs have the same stars.** -/
theorem pairClass_eq {Ψ : RawConstellation σ} {a b a' b' : Nat} {ha : Ψ a = some (starC true)}
    {hb : Ψ b = some (starC false)} {ha' : Ψ a' = some (starC true)}
    {hb' : Ψ b' = some (starC false)} (h : pairClass ha hb = pairClass ha' hb') :
    (a' = a ∨ a' = b) ∧ (b' = a ∨ b' = b) := by
  obtain ⟨iso⟩ := Quotient.exact (congrArg (fun d => d.val.val) h).symm
  have h0 := iso.starLabel ⟨0, Nat.zero_lt_two⟩
  have h1 := iso.starLabel ⟨1, Nat.one_lt_two⟩
  change a' = _ at h0
  change b' = _ at h1
  constructor
  · rcases fin2 (iso.vertex.forward ⟨0, Nat.zero_lt_two⟩) with hv | hv <;> rw [hv] at h0
    · exact Or.inl h0
    · exact Or.inr h0
  · rcases fin2 (iso.vertex.forward ⟨1, Nat.one_lt_two⟩) with hv | hv <;> rw [hv] at h1
    · exact Or.inl h1
    · exact Or.inr h1

/-- **With one `[+c]` and one `[−c]`, there is one class**, their pair. -/
theorem classes_subsingleton {Ψ : RawConstellation σ} {Ls : List (List Tag)} (h : StarsIn Ψ Ls)
    (hLs : ∀ L ∈ Ls, L = [(c, true)] ∨ L = [(c, false)]) {a₀ b₀ : Nat}
    (ha₀ : Ψ a₀ = some (starC true)) (hb₀ : Ψ b₀ = some (starC false))
    (hua : ∀ a, Ψ a = some (starC true) → a = a₀) (hub : ∀ b, Ψ b = some (starC false) → b = b₀)
    (d d' : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Ψ) S) : d = d' := by
  obtain ⟨a, b, ha, hb, rfl⟩ := eq_pairClass h hLs ha₀ hb₀ d
  obtain ⟨a', b', ha', hb', rfl⟩ := eq_pairClass h hLs ha₀ hb₀ d'
  obtain rfl : a = a' := (hua a ha).trans (hua a' ha').symm
  obtain rfl : b = b' := (hub b hb).trans (hub b' hb').symm
  rfl

/-- **Finitely many classes**, when the support is bounded: each is the pair at two stars. -/
theorem finiteClasses_of_pairs {Ψ : RawConstellation σ} {Ls : List (List Tag)} (h : StarsIn Ψ Ls)
    (hLs : ∀ L ∈ Ls, L = [(c, true)] ∨ L = [(c, false)]) {a₀ b₀ : Nat}
    (ha₀ : Ψ a₀ = some (starC true)) (hb₀ : Ψ b₀ = some (starC false)) {N : Nat}
    (hN : Ψ.SupportBelow N) : Ψ.FiniteClasses S := by
  classical
  refine ⟨(List.range N).flatMap fun a => (List.range N).filterMap fun b =>
    if hab : Ψ a = some (starC true) ∧ Ψ b = some (starC false) then
      some (pairClass hab.1 hab.2) else none, fun d => ?_⟩
  obtain ⟨a, b, ha, hb, rfl⟩ := eq_pairClass h hLs ha₀ hb₀ d
  exact List.mem_flatMap.mpr ⟨a, List.mem_range.mpr (hN a (by rw [ha]; rfl)),
    List.mem_filterMap.mpr ⟨b, List.mem_range.mpr (hN b (by rw [hb]; rfl)),
      by rw [dite_eq_left ⟨ha, hb⟩]⟩⟩

/-! ## Bounded support -/

private theorem supportBelow_ofList (L : List (RawStar σ)) :
    (RawConstellation.ofList L).SupportBelow L.length := fun i hi =>
  Nat.lt_of_not_le fun hle => by
    change (L[i]?).isSome = true at hi
    rw [List.getElem?_eq_none hle] at hi
    cases hi

private theorem supportBelow_empty : (emptyConstellation σ).SupportBelow 0 := fun _ h => by
  cases h

private theorem supportBelow_disjointUnion {X Y : RawConstellation σ} {N M : Nat}
    (hX : X.SupportBelow N) (hY : Y.SupportBelow M) :
    (X.disjointUnion Y).SupportBelow (2 * N + 2 * M + 1) := by
  intro k hk
  rcases Nat.mod_two_eq_zero_or_one k with h | h
  · have := hX (k / 2) (by rw [← RawConstellation.disjointUnion_of_even X Y h]; exact hk)
    omega
  · have := hY (k / 2) (by rw [← RawConstellation.disjointUnion_of_odd X Y h]; exact hk)
    omega

/-- The stars of `[x, y]`. -/
private theorem ofList_two {x y s : RawStar σ} {a : Nat}
    (h : RawConstellation.ofList [x, y] a = some s) : (a = 0 ∧ x = s) ∨ (a = 1 ∧ y = s) := by
  obtain ⟨ha, hs⟩ := List.getElem?_eq_some_iff.mp h
  match a, ha, hs with
  | 0, _, hs => exact .inl ⟨rfl, hs⟩
  | 1, _, hs => exact .inr ⟨rfl, hs⟩
  | n + 2, ha, _ => exact absurd ha (by change ¬ n + 2 < 2; omega)

/-- Three different elements do not fit in a sum of two types with at most one element each. -/
private theorem not_three {α β : Type} (hα : ∀ x y : α, x = y) (hβ : ∀ x y : β, x = y)
    {x y z : α ⊕ β} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) : False := by
  rcases x with x | x <;> rcases y with y | y <;> rcases z with z | z
  · exact hxy (congrArg _ (hα x y))
  · exact hxy (congrArg _ (hα x y))
  · exact hxz (congrArg _ (hα x z))
  · exact hyz (congrArg _ (hβ y z))
  · exact hyz (congrArg _ (hα y z))
  · exact hxz (congrArg _ (hβ x z))
  · exact hxy (congrArg _ (hβ x y))
  · exact hxy (congrArg _ (hβ x y))

/-! ## The competition -/

namespace Competition

theorem Φ1_starsIn : StarsIn Φ1 [[(c, false)]] := starsIn_ofList _

theorem Φ2_starsIn : StarsIn Φ2 [[(c, true)], [(c, false)]] :=
  starsIn_ofList_map [[(c, true)], [(c, false)]]

/-- **`Φ₃` has no link to `Φ₂`.** -/
theorem noLinkAcross_23 : Φ2.NoLinkAcross Φ3 S := Φ2_starsIn.noLinkAcross Gc_starsIn (by decide)

theorem Φ2_partnered : AllPartnered Φ2 :=
  allPartnered_of_tags Φ2_starsIn (by decide) (a := 0) (b := 1) rfl rfl

theorem Φ12_starsIn :
    StarsIn (Φ1.disjointUnion Φ2) ([[(c, false)]] ++ [[(c, true)], [(c, false)]]) :=
  Φ1_starsIn.disjointUnion Φ2_starsIn

theorem Φ12_partnered : AllPartnered (Φ1.disjointUnion Φ2) :=
  allPartnered_of_tags Φ12_starsIn (by decide) (a := 1) (b := 0) rfl rfl

theorem Φ2_finiteClasses : Φ2.FiniteClasses S :=
  finiteClasses_of_pairs Φ2_starsIn (by decide) (a₀ := 0) (b₀ := 1) rfl rfl (supportBelow_ofList _)

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))

/-- **The left side's union presents `Φ₁ ⊎ (Ex(Φ₂) ⊎ Φ₃)`**: `Φ₃` has no link to `Φ₂` and none
inside (`rayInjectiveExecutionRaw_disjointUnion_unlinked`). -/
noncomputable def leftEquiv :
    (Φ1.disjointUnion (rayInjectiveExecutionRaw hMGU (Φ2.disjointUnion Φ3) S)).PresentationEquiv
      (Φ1.disjointUnion ((rayInjectiveExecutionRaw hMGU Φ2 S).disjointUnion Φ3)) :=
  (RawConstellation.PresentationEquiv.refl _).disjointUnion
    (rayInjectiveExecutionRaw_disjointUnion_unlinked hMGU noLinkAcross_23 Gc_unlinked)

theorem left_starsIn :
    StarsIn (Φ1.disjointUnion ((rayInjectiveExecutionRaw hMGU Φ2 S).disjointUnion Φ3))
      ([[(c, false)]] ++ ([[]] ++ [listG])) :=
  Φ1_starsIn.disjointUnion ((starsIn_execution_nil hMGU Φ2_partnered).disjointUnion Gc_starsIn)

theorem right_starsIn :
    StarsIn ((rayInjectiveExecutionRaw hMGU (Φ1.disjointUnion Φ2) S).disjointUnion Φ3)
      ([[]] ++ [listG]) :=
  (starsIn_execution_nil hMGU Φ12_partnered).disjointUnion Gc_starsIn

/-- **`[−c]` is an entry of the left side**: its union has no link, once `Ex(Φ₂)` has used up the
`[+c]`, so its classes are its stars. -/
theorem left_entry :
    rayInjectiveExecutionEntries hMGU
      (Φ1.disjointUnion (rayInjectiveExecutionRaw hMGU (Φ2.disjointUnion Φ3) S)) S
      (Quotient.mk _ (starC false)) := by
  rw [rayInjectiveExecutionEntries_presentationEquiv hMGU (leftEquiv hMGU),
    entries_unlinked hMGU ((left_starsIn hMGU).no_edge (by decide))]
  exact ⟨(RawConstellation.disjointUnionOccurrences _ _).backward (.inl ⟨0, rfl⟩),
    congrArg (Quotient.mk _) (RawConstellation.disjointUnion_starAt_inl _ _ _)⟩

/-- **It is not an entry of the right side**, whose stars have no ray or two. -/
theorem not_right_entry :
    ¬ rayInjectiveExecutionEntries hMGU
      ((rayInjectiveExecutionRaw hMGU (Φ1.disjointUnion Φ2) S).disjointUnion Φ3) S
      (Quotient.mk _ (starC false)) := by
  rw [entries_unlinked hMGU ((right_starsIn hMGU).no_edge (by decide))]
  rintro ⟨o, ho⟩
  obtain ⟨L, hL, hs⟩ := starAt_of_starsIn (right_starsIn hMGU) o
  have hsize := congrArg UnorderedAlphaStar.size ho
  rw [hs] at hsize
  exact (by decide : ∀ L ∈ [[]] ++ [listG], L.length ≠ 1) L hL hsize

theorem left_finiteClasses :
    (Φ1.disjointUnion (rayInjectiveExecutionRaw hMGU (Φ2.disjointUnion Φ3) S)).FiniteClasses S :=
  RawConstellation.FiniteClasses.of_presentationEquiv (leftEquiv hMGU).symm
    (normalisingClasses_disjointUnion
      (Φ1_starsIn.noLinkAcross ((starsIn_execution_nil hMGU Φ2_partnered).disjointUnion
        Gc_starsIn) (by decide))
      (finiteClasses_single (Φ1_starsIn.no_edge (by decide)))
      (normalisingClasses_disjointUnion
        ((starsIn_execution_nil hMGU Φ2_partnered).noLinkAcross Gc_starsIn (by decide))
        (finiteClasses_execution hMGU Φ2_finiteClasses) (finiteClasses_single Gc_unlinked)))

theorem right_finiteClasses :
    ((rayInjectiveExecutionRaw hMGU (Φ1.disjointUnion Φ2) S).disjointUnion Φ3).FiniteClasses S :=
  normalisingClasses_disjointUnion
    ((starsIn_execution_nil hMGU Φ12_partnered).noLinkAcross Gc_starsIn (by decide))
    (finiteClasses_execution hMGU (finiteClasses_of_pairs Φ12_starsIn (by decide) (a₀ := 1)
      (b₀ := 0) rfl rfl (supportBelow_disjointUnion (supportBelow_ofList _)
        (supportBelow_ofList _))))
    (finiteClasses_single Gc_unlinked)

end Competition

/-- **Target 1 holds.** -/
theorem competitionNotAssoc_holds : competitionNotAssoc := fun hMGU =>
  ⟨fun h => Competition.not_right_entry hMGU ((congrFun h _).mp (Competition.left_entry hMGU)),
    objective _, locatedAt S _,
    noLocationOfThree_of_tags Competition.Φ1_starsIn Gc_starsIn (by decide),
    Competition.left_finiteClasses hMGU, Competition.right_finiteClasses hMGU,
    ⟨Competition.Φ1_starsIn.noLinkAcross Gc_starsIn (by decide), Competition.noLinkAcross_23⟩⟩

/-! ## The competition, counting classes -/

namespace CompetitionClasses

theorem Φ1_starsIn : StarsIn Φ1 [[(c, false)], [(c, true)]] :=
  starsIn_ofList_map [[(c, false)], [(c, true)]]

theorem Φ23_starsIn : StarsIn (Φ2.disjointUnion Φ3) ([[(c, true)], [(c, false)]] ++ []) :=
  Competition.Φ2_starsIn.disjointUnion starsIn_empty

theorem Φ23_partnered : AllPartnered (Φ2.disjointUnion Φ3) :=
  allPartnered_of_tags Φ23_starsIn (by decide) (a := 0) (b := 2) rfl rfl

theorem Φ12_starsIn :
    StarsIn (Φ1.disjointUnion Φ2) ([[(c, false)], [(c, true)]] ++ [[(c, true)], [(c, false)]]) :=
  Φ1_starsIn.disjointUnion Competition.Φ2_starsIn

theorem Φ12_partnered : AllPartnered (Φ1.disjointUnion Φ2) :=
  allPartnered_of_tags Φ12_starsIn (by decide) (a := 2) (b := 0) rfl rfl

/-- **`[−c] + [+c]` has one class**, the pair. -/
theorem Φ1_subsingleton (d d' : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Φ1) S) :
    d = d' :=
  classes_subsingleton Φ1_starsIn (by decide) (a₀ := 1) (b₀ := 0) rfl rfl
    (fun _ h => by
      rcases ofList_two (x := starC false) (y := starC true) h with ⟨rfl, h'⟩ | ⟨rfl, -⟩
      · exact absurd (starC_inj h') (by decide)
      · rfl)
    (fun _ h => by
      rcases ofList_two (x := starC false) (y := starC true) h with ⟨rfl, -⟩ | ⟨rfl, h'⟩
      · rfl
      · exact absurd (starC_inj h') (by decide))
    d d'

/-- **So has `[+c] + [−c]`, and so has its union with `∅`**, an equivalent presentation. -/
theorem Φ23_subsingleton
    (d d' : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw (Φ2.disjointUnion Φ3)) S) :
    d = d' :=
  (RayInjectiveCorrectSaturatedDiagram.transportBijection (A := S)
    (RawConstellation.disjointUnion_empty_right Φ2)).forward_injective
    (classes_subsingleton Competition.Φ2_starsIn (by decide) (a₀ := 0) (b₀ := 1) rfl rfl
      (fun _ h => by
        rcases ofList_two (x := starC true) (y := starC false) h with ⟨rfl, -⟩ | ⟨rfl, h'⟩
        · rfl
        · exact absurd (starC_inj h') (by decide))
      (fun _ h => by
        rcases ofList_two (x := starC true) (y := starC false) h with ⟨rfl, h'⟩ | ⟨rfl, -⟩
        · exact absurd (starC_inj h') (by decide)
        · rfl) _ _)

/-- `[]`, as the star with no ray. -/
theorem starOf_nil :
    (Quotient.mk _ (starOf []) : UnorderedAlphaStar σ) = UnorderedAlphaStar.empty :=
  congrArg (Quotient.mk _) (congrArg (Sigma.mk 0) (funext fun k => Fin.elim0 k))

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))

theorem E_starsIn : StarsIn (rayInjectiveExecutionRaw hMGU (Φ2.disjointUnion Φ3) S) [[]] :=
  starsIn_execution_nil hMGU Φ23_partnered

theorem left_partnered :
    AllPartnered (Φ1.disjointUnion (rayInjectiveExecutionRaw hMGU (Φ2.disjointUnion Φ3) S)) :=
  allPartnered_of_tags (Φ1_starsIn.disjointUnion (E_starsIn hMGU)) (by decide) (a := 2) (b := 0)
    rfl rfl

theorem right_starsIn :
    StarsIn ((rayInjectiveExecutionRaw hMGU (Φ1.disjointUnion Φ2) S).disjointUnion Φ3)
      ([[]] ++ []) :=
  (starsIn_execution_nil hMGU Φ12_partnered).disjointUnion starsIn_empty

theorem right_unlinked :
    DependencyEdge ((rayInjectiveExecutionRaw hMGU (Φ1.disjointUnion Φ2) S).disjointUnion Φ3) S →
      False :=
  (right_starsIn hMGU).no_edge (by decide)

/-- **The left side's only entry is `[]`**: every ray of its union has a partner, and the pair in
`Φ₁` is a class. -/
theorem left_entries (s : UnorderedAlphaStar σ) :
    rayInjectiveExecutionEntries hMGU
        (Φ1.disjointUnion (rayInjectiveExecutionRaw hMGU (Φ2.disjointUnion Φ3) S)) S s ↔
      s = UnorderedAlphaStar.empty :=
  ⟨fun ⟨d, hd⟩ => hd.symm.trans (entry_empty_of_allPartnered hMGU (left_partnered hMGU) d),
    fun hs => ⟨pairClass (Ψ := Φ1.disjointUnion (rayInjectiveExecutionRaw hMGU
      (Φ2.disjointUnion Φ3) S)) (a := 2) (b := 0) rfl rfl,
      (pairClass_entry _ _ hMGU).trans hs.symm⟩⟩

/-- **So is the right side's**: its union has no ray, and `Φ₁ ⊎ Φ₂` has a class. -/
theorem right_entries (s : UnorderedAlphaStar σ) :
    rayInjectiveExecutionEntries hMGU
        ((rayInjectiveExecutionRaw hMGU (Φ1.disjointUnion Φ2) S).disjointUnion Φ3) S s ↔
      s = UnorderedAlphaStar.empty := by
  have hstar : ∀ o, (Quotient.mk _ (((rayInjectiveExecutionRaw hMGU (Φ1.disjointUnion Φ2)
      S).disjointUnion Φ3).starAt o) : UnorderedAlphaStar σ) = UnorderedAlphaStar.empty := by
    intro o
    obtain ⟨L, hL, hs⟩ := starAt_of_starsIn (right_starsIn hMGU) o
    rw [hs, (by decide : ∀ L ∈ [[]] ++ ([] : List (List Tag)), L = []) L hL]
    exact starOf_nil
  rw [entries_unlinked hMGU (right_unlinked hMGU)]
  exact ⟨fun ⟨o, ho⟩ => ho.symm.trans (hstar o), fun hs =>
    ⟨(RawConstellation.disjointUnionOccurrences _ _).backward (.inl
      ((rayInjectiveExecutionRaw_occurrences hMGU).backward
        (pairClass (Ψ := Φ1.disjointUnion Φ2) (a := 2) (b := 0) rfl rfl))),
      (hstar _).trans hs.symm⟩⟩

theorem entries : ExecutionAssocEntries hMGU S Φ1 Φ2 Φ3 :=
  funext fun s => propext ((left_entries hMGU s).trans (right_entries hMGU s).symm)

/-- **The two sides are not equivalent presentations**: the right side has an occurrence for each
class of `Φ₁ ⊎ Φ₂`, which has the three different pairs at `(2, 0)`, `(2, 3)` and `(1, 0)`
(`pairClass_eq`); the left side's occurrences inject into the classes of `Φ₁` and those of
`Ex(Φ₂ ⊎ Φ₃)`, which correspond to those of `Φ₂ ⊎ Φ₃`, one each. -/
theorem not_presentations : ¬ ExecutionAssocPresentations hMGU S Φ1 Φ2 Φ3 := by
  rintro ⟨eq⟩
  have h12 : pairClass (Ψ := Φ1.disjointUnion Φ2) (a := 2) (b := 0) rfl rfl ≠
      pairClass (Ψ := Φ1.disjointUnion Φ2) (a := 2) (b := 3) rfl rfl :=
    fun h => absurd (pairClass_eq h).2 (by decide)
  have h13 : pairClass (Ψ := Φ1.disjointUnion Φ2) (a := 2) (b := 0) rfl rfl ≠
      pairClass (Ψ := Φ1.disjointUnion Φ2) (a := 1) (b := 0) rfl rfl :=
    fun h => absurd (pairClass_eq h).1 (by decide)
  have h23 : pairClass (Ψ := Φ1.disjointUnion Φ2) (a := 2) (b := 3) rfl rfl ≠
      pairClass (Ψ := Φ1.disjointUnion Φ2) (a := 1) (b := 0) rfl rfl :=
    fun h => absurd (pairClass_eq h).1 (by decide)
  have hE := rayInjectiveExecutionRaw_no_dependencyEdge hMGU (Φ2.disjointUnion Φ3) S
  have h1E : Φ1.NoLinkAcross (rayInjectiveExecutionRaw hMGU (Φ2.disjointUnion Φ3) S) S :=
    Φ1_starsIn.noLinkAcross (E_starsIn hMGU) (by decide)
  have hsubE : ∀ x y : RayInjectiveCorrectSaturatedDiagram
      (quotientOfRaw (rayInjectiveExecutionRaw hMGU (Φ2.disjointUnion Φ3) S)) S, x = y :=
    fun x y => (unlinkedCensus hE).forward_injective
      ((rayInjectiveExecutionRaw_occurrences hMGU).forward_injective (Φ23_subsingleton _ _))
  let g := fun d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw (Φ1.disjointUnion Φ2)) S =>
    (RayInjectiveCorrectSaturatedDiagram.unionBijection h1E).forward
      ((rayInjectiveExecutionRaw_occurrences hMGU).forward (eq.occurrence.backward
        ((rayInjectiveExecutionRaw_occurrences hMGU).backward
          ((unlinkedCensus (right_unlinked hMGU)).backward
            ((RawConstellation.disjointUnionOccurrences _ _).backward
              (.inl ((rayInjectiveExecutionRaw_occurrences hMGU).backward d)))))))
  have hg : ∀ {x y}, g x = g y → x = y := fun h =>
    (rayInjectiveExecutionRaw_occurrences hMGU).backward_injective (Sum.inl.inj
      ((RawConstellation.disjointUnionOccurrences _ _).backward_injective
        ((unlinkedCensus (right_unlinked hMGU)).backward_injective
          ((rayInjectiveExecutionRaw_occurrences hMGU).backward_injective
            (eq.occurrence.backward_injective
              ((rayInjectiveExecutionRaw_occurrences hMGU).forward_injective
                ((RayInjectiveCorrectSaturatedDiagram.unionBijection h1E).forward_injective h)))))))
  exact not_three Φ1_subsingleton hsubE (fun h => h12 (hg h)) (fun h => h13 (hg h))
    (fun h => h23 (hg h))

theorem left_finiteClasses :
    (Φ1.disjointUnion (rayInjectiveExecutionRaw hMGU (Φ2.disjointUnion Φ3) S)).FiniteClasses S :=
  normalisingClasses_disjointUnion (Φ1_starsIn.noLinkAcross (E_starsIn hMGU) (by decide))
    (finiteClasses_of_pairs Φ1_starsIn (by decide) (a₀ := 1) (b₀ := 0) rfl rfl
      (supportBelow_ofList _))
    (finiteClasses_execution hMGU (finiteClasses_of_pairs Φ23_starsIn (by decide) (a₀ := 0)
      (b₀ := 2) rfl rfl (supportBelow_disjointUnion (supportBelow_ofList _) supportBelow_empty)))

theorem right_finiteClasses :
    ((rayInjectiveExecutionRaw hMGU (Φ1.disjointUnion Φ2) S).disjointUnion Φ3).FiniteClasses S :=
  normalisingClasses_disjointUnion
    ((starsIn_execution_nil hMGU Φ12_partnered).noLinkAcross starsIn_empty (by decide))
    (finiteClasses_execution hMGU (finiteClasses_of_pairs Φ12_starsIn (by decide) (a₀ := 2)
      (b₀ := 0) rfl rfl (supportBelow_disjointUnion (supportBelow_ofList _)
        (supportBelow_ofList _))))
    (normalisingClasses_empty S)

end CompetitionClasses

/-- **Target 2 holds.** -/
theorem competitionClassesNotAssoc_holds : competitionClassesNotAssoc := fun hMGU =>
  ⟨CompetitionClasses.entries hMGU, CompetitionClasses.not_presentations hMGU,
    objective _, locatedAt S _,
    noLocationOfThree_of_tags CompetitionClasses.Φ1_starsIn starsIn_empty (by decide),
    CompetitionClasses.left_finiteClasses hMGU, CompetitionClasses.right_finiteClasses hMGU,
    ⟨CompetitionClasses.Φ1_starsIn.noLinkAcross starsIn_empty (by decide),
      Competition.Φ2_starsIn.noLinkAcross starsIn_empty (by decide)⟩⟩

/-! ## The stuck star -/

namespace Stuck

theorem Φ1_starsIn : StarsIn Φ1 [[(e, false)]] := starsIn_ofList _

/-- **`[−e] ⊎ K` has no class.** A vertex labelled `K` is excluded, as only `K` has `c`-rays
(`StuckStarCounterexample.class_no_K`); and the `−e` of a vertex labelled `[−e]` can be linked, to
`K`'s `+e`, so it is linked, and the other end of its edge is a copy of `K`. -/
theorem Φ12_no_class
    (D : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw (Φ1.disjointUnion Φ2)) S) : False := by
  have hst : StarsIn (Φ1.disjointUnion Φ2) ([[(e, false)]] ++ [listK]) :=
    Φ1_starsIn.disjointUnion Kc_starsIn
  have hK : OnlyKHasC (Φ1.disjointUnion Φ2) := hst.onlyKHasC (by decide)
  have hsat := (rayInjectiveSaturated_iff_not_linkable _ D.onRaw_rayInjective).mp
    D.onRaw_saturated
  obtain ⟨L, hL, hf⟩ := hst.vertex_label D.onRaw ⟨0, D.onRaw.connected.1⟩
  rcases (by decide : ∀ L ∈ [[(e, false)]] ++ [listK], L = [(e, false)] ∨ L = listK) L hL
    with rfl | rfl
  · obtain ⟨f, hf'⟩ := incident_of_dual D.onRaw hsat (rayAt hf ⟨0, by decide⟩)
      (rayAt (i := 1) (L := listK) rfl ⟨3, by decide⟩) (dual_ray_iff.mpr ⟨rfl, rfl⟩)
    obtain ⟨u, s, -, hd⟩ := other_end D.onRaw (rayAt hf ⟨0, by decide⟩) hf'
    obtain ⟨L', hL', hu, hx⟩ := hst.label_of_ray s (x := (e, true)) (eq_of_dual hd)
    rw [(by decide : ∀ L ∈ [[(e, false)]] ++ [listK], (e, true) ∈ L → L = listK) L' hL' hx] at hu
    exact class_no_K hK D hu
  · exact class_no_K hK D hf

theorem left_starsIn : StarsIn (Φ1.disjointUnion Gc) ([[(e, false)]] ++ [listG]) :=
  Φ1_starsIn.disjointUnion Gc_starsIn

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))

/-- **`Ex(K ⊎ G)` presents `G`** (`StuckStarCounterexample.execution_presentationEquivalent`, for
`G ⊎ K`). -/
theorem execution_23 :
    (rayInjectiveExecutionRaw hMGU (Φ2.disjointUnion Φ3) S).PresentationEquivalent Gc := by
  obtain ⟨e₁⟩ := rayInjectiveExecutionRaw_presentationEquiv hMGU (A := S)
    (RawConstellation.disjointUnion_comm Kc Gc)
  obtain ⟨e₂⟩ := execution_presentationEquivalent hMGU
  exact ⟨e₁.trans e₂⟩

theorem right_starsIn :
    StarsIn ((rayInjectiveExecutionRaw hMGU (Φ1.disjointUnion Φ2) S).disjointUnion Φ3)
      ([] ++ [listG]) :=
  (starsIn_execution_none hMGU Φ12_no_class).disjointUnion Gc_starsIn

/-- **`[−e]` is an entry of the left side**, whose union presents `[−e] ⊎ G`, with no link. -/
theorem left_entry :
    rayInjectiveExecutionEntries hMGU
      (Φ1.disjointUnion (rayInjectiveExecutionRaw hMGU (Φ2.disjointUnion Φ3) S)) S
      (Quotient.mk _ starMe) := by
  obtain ⟨e₀⟩ := execution_23 hMGU
  rw [rayInjectiveExecutionEntries_presentationEquiv hMGU
      ((RawConstellation.PresentationEquiv.refl Φ1).disjointUnion e₀),
    entries_unlinked hMGU (left_starsIn.no_edge (by decide))]
  exact ⟨(RawConstellation.disjointUnionOccurrences _ _).backward (.inl ⟨0, rfl⟩),
    congrArg (Quotient.mk _) (RawConstellation.disjointUnion_starAt_inl _ _ _)⟩

/-- **It is not an entry of the right side**, whose only stars are copies of `G`. -/
theorem not_right_entry :
    ¬ rayInjectiveExecutionEntries hMGU
      ((rayInjectiveExecutionRaw hMGU (Φ1.disjointUnion Φ2) S).disjointUnion Φ3) S
      (Quotient.mk _ starMe) := by
  rw [entries_unlinked hMGU ((right_starsIn hMGU).no_edge (by decide))]
  rintro ⟨o, ho⟩
  obtain ⟨L, hL, hs⟩ := starAt_of_starsIn (right_starsIn hMGU) o
  have hsize := congrArg UnorderedAlphaStar.size ho
  rw [hs] at hsize
  exact (by decide : ∀ L ∈ [] ++ [listG], L.length ≠ 1) L hL hsize

theorem not_entries : ¬ ExecutionAssocEntries hMGU S Φ1 Φ2 Φ3 := fun h =>
  not_right_entry hMGU ((congrFun h _).mp (left_entry hMGU))

theorem left_finiteClasses :
    (Φ1.disjointUnion (rayInjectiveExecutionRaw hMGU (Φ2.disjointUnion Φ3) S)).FiniteClasses S := by
  obtain ⟨e₀⟩ := execution_23 hMGU
  exact RawConstellation.FiniteClasses.of_presentationEquiv
    ((RawConstellation.PresentationEquiv.refl Φ1).disjointUnion e₀).symm
    (normalisingClasses_disjointUnion (Φ1_starsIn.noLinkAcross Gc_starsIn (by decide))
      (finiteClasses_single (Φ1_starsIn.no_edge (by decide))) (finiteClasses_single Gc_unlinked))

theorem right_finiteClasses :
    ((rayInjectiveExecutionRaw hMGU (Φ1.disjointUnion Φ2) S).disjointUnion Φ3).FiniteClasses S :=
  normalisingClasses_disjointUnion
    ((starsIn_execution_none hMGU Φ12_no_class).noLinkAcross Gc_starsIn (by decide))
    (finiteClasses_execution hMGU ⟨[], fun d => (Φ12_no_class d).elim⟩)
    (finiteClasses_single Gc_unlinked)

end Stuck

/-- **Target 3 holds.** -/
theorem stuckNotAssoc_holds : stuckNotAssoc := fun hMGU =>
  ⟨Stuck.not_entries hMGU,
    fun h => Stuck.not_entries hMGU (entries_eq_of_presentationEquivalent hMGU h),
    objective _, locatedAt S _,
    noLocationOfThree_of_tags Stuck.Φ1_starsIn Gc_starsIn (by decide),
    Stuck.left_finiteClasses hMGU, Stuck.right_finiteClasses hMGU,
    ⟨Stuck.Φ1_starsIn.noLinkAcross Gc_starsIn (by decide),
      Kc_starsIn.noLinkAcross Gc_starsIn (by decide)⟩⟩

/-- **Target 4 holds**: the stuck star meets every premise of `D3Bridge` for `Λ`, and its two sides
have different entries, so they are not equivalent presentations. -/
theorem notD3Bridge_holds : notD3Bridge := fun hMGU =>
  ⟨Fin 4, Λ, fun h => by
    obtain ⟨hne, -, hobj, hloc, hthree, hfl, hfr, -⟩ := stuckNotAssoc_holds hMGU
    exact hne (entries_eq_of_presentationEquivalent hMGU (h _ _ _ _ hobj hloc hthree hfl hfr))⟩

end TranscendentalSyntax.SourceStellar.AssociativityWithoutSharingCounterexample
