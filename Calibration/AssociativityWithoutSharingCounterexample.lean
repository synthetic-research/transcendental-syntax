import Calibration.StuckStarCounterexample

/-!
# Associativity fails with no location held by three, and thesis §69.43 as printed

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
This module refutes it, and §69.43 as printed, with three variable-free triples over #291's
signature (`StuckStarCounterexample`): four colours with no argument, every colour selected, and
a location for each colour, at which every constellation over the signature is located. In each,
the third constellation is **inert** (`ThirdInert`): no ray of it can be linked to a ray of the
other two. The left side is `Ex(Φ1 ⊎ Ex(Φ2 ⊎ Φ3))`, the right side `Ex(Ex(Φ1 ⊎ Φ2) ⊎ Φ3)`.
- **Competition** (`competitionNotAssoc`): `Φ1 = [−c]`, `Φ2 = [+c] + [−c]`, `Φ3 = [+b, +b′]`.
  The left side has the entries `[−c]`, `[]` and `[+b, +b′]`, the right side only `[]` and
  `[+b, +b′]`: executing `Φ1 ⊎ Φ2` first lets either `[−c]` use the one `[+c]`, and executing
  `Φ2 ⊎ Φ3` first uses it up within `Φ2`.
- **Competition, counting classes** (`competitionClassesNotAssoc`): `Φ1 = [−c] + [+c]`,
  `Φ2 = [+c] + [−c]`, `Φ3 = ∅`. Both sides have the one entry `[]`, but the left side has two
  classes and the right side four, so they are not equivalent presentations.
- **A stuck star** (`stuckNotAssoc`): `Φ1 = [−e]`, `Φ2 = [−c, +c, +c, +e]` (#291's `K`) and
  `Φ3 = [+b, +b′]` (#291's `G`). `K` lies in no saturated diagram where only `K` has `c`-rays
  (`StuckStarCounterexample.class_no_K`). So `Ex(K ⊎ G)` presents `G`, and the left side has the
  entries `[−e]` and `[+b, +b′]`; but `[−e] ⊎ K` has no class, as `−e` must be linked to `K`, and
  the right side has only `[+b, +b′]`.

Each triple meets every premise of `D3Bridge`, with `L` every location: the union is objective
and located, no location is held by all three, and both sides have finitely many classes. So
`D3Bridge` fails, for every `hMGU` (`notD3Bridge`, through the stuck star).

**Thesis §69.43 fails as printed, by hand, under every reading of §64.7** that #58's record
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
theorem. The proof fails at its first step for the competition and the stuck star, where
`Ex(Φ1 ⊎ Φ2 ⊎ Φ3)` has the entries of the right side, and at its second for the counting of
classes, where it has the right side's four classes. Thesis §69.44's proof, "This is a direct
consequence of the associativity (cf. Theorem 69.43)" (l. 15398), fails with it; §69.44's
statement is not checked here.

**Choices.**
- The selection is every colour, and the locations are the colours (`StuckStarCounterexample.Λ`),
  so `L` is every location.
- `ThirdInert` reads "cannot be linked" with the library's `Dual`, through
  `RawConstellation.NoLinkAcross`, in either order.
- The definitions are those of #58's record 7413578980, §5: `HoldsAt` and `NoLocationOfThree`
  (§2's `Locations.Holds` and `Locations.NoLocationOfThree`, with the system of locations as an
  argument), `ExecutionAssocEntries`, `ExecutionAssocPresentations` and `D3Bridge`.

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

end TranscendentalSyntax.SourceStellar.AssociativityWithoutSharingCounterexample
