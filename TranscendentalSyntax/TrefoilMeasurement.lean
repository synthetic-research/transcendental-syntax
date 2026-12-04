import TranscendentalSyntax.LinearTrefoil

/-!
# IN's trefoil identity for colour-separated linear triples

Part of #58's programme for D3 (B1.4). The linear realisability of *A Calculus of Types in Isbell
Nuclei* (IN, arXiv:2606.03369) starts from a measurement of an associative execution
(isbell-nuclei-2606.03369.txt, ll. 477–488):
> **Definition 11.** A real linear realisability situation is a triple (C, Ex, p), where C is a
> set, Ex : C × C → C is an associative execution product, and p : C → R is a function. We write
> Ex(a, b) = ab.
> No unit is assumed, and no compatibility between p and execution is assumed. Instead we measure
> the defect of execution to be additive by the function M : C × C −→ R defined by
> M(a, b) := p(ab) − p(a) − p(b). (3.1)
> We call M the measurement of the linear realisability situation.
>
> **Proposition 12 (Trefoil identity).** The measurement M satisfies
> M(ab, c) + M(a, b) = M(a, bc) + M(b, c) (3.2)
> for all a, b, c ∈ C.
>
> *Proof.* Associativity gives p((ab)c) = p(a(bc)) = p(abc).

**The setting.** The product of `X` and `Y` is an execution `ex` applied to their union,
`ex(X ⊎ Y)`, and `p` takes integer values: the library has no real numbers. IN's measurement is
`measurementDefect ex p X Y`, and (3.2) for one triple is `TrefoilIdentity ex p Φ₁ Φ₂ Φ₃`. A measure
that does not see presentations gives equivalent presentations the same value
(`MeasureRespectsPresentation`).

**What is proved.**
- **IN's proof is pointwise** (`trefoilIdentity_of_presentationEquivalent`): both sides of (3.2)
  are `p` of a bracketing minus `p(Φ₁) + p(Φ₂) + p(Φ₃)`, so the identity holds for a triple as
  soon as `p` gives `ex(ex(Φ₁ ⊎ Φ₂) ⊎ Φ₃)` and `ex(Φ₁ ⊎ ex(Φ₂ ⊎ Φ₃))` the same value. For a measure
  that respects presentations, it holds wherever these two are equivalent presentations, whatever
  `ex` is elsewhere.
- **The linear case** (`Locations.LinearPair.trefoilIdentity`): for the library's execution, the
  identity holds for every measure that respects presentations, on every triple whose union is a
  colour-separated linear pair, `Λ.LinearPair S L (Φf ⊎ Φa) Φb`, with finitely many classes. These
  are exactly the hypotheses of `Locations.LinearPair.executionAssoc_presentationEquivalent`
  (`LinearTrefoil`), which gives the two bracketings as equivalent presentations; of
  `LinearTrefoil`'s results, the identity needs that one only.
- **Minus the finite class count or zero** is such a measure
  (`measureRespectsPresentation_neg_finiteClassCountOrZero`). `Φ.HasClassCount A n` says that
  `Fin n` numbers the correct saturated classes of `Φ` for `A`.
  `RawConstellation.finiteClassCountOrZero` is that `n` when there is one, the number of classes
  when they are finitely many (`RawConstellation.FiniteClasses.hasClassCount`), and `0` otherwise.
  Equivalent presentations have corresponding classes
  (`RawConstellation.HasClassCount.of_presentationEquiv`), so the same value. For this measure the
  identity unfolds to the two bracketings having the same finite class count or zero.

**A totalised measurement, not a cardinality.** `finiteClassCountOrZero` is the number of classes
when they are finitely many, and `0` both when there is none and when there are infinitely many.
An equality of its values is an equality of this totalised measurement, not of cardinalities, and
it cannot recover the finiteness observation (`RawConstellation.FiniteClasses`), which tells a
constellation with no class from one with infinitely many. `HasClassCount` keeps that distinction;
the `0` is a choice that IN's arbitrary `p` permits. `TrefoilMeasurementExamples`, in
`Calibration`, checks this on the empty constellation and #207's loop.

**The hand formula**, by hand from the results cited, not a Lean theorem. When the classes are
counted for the execution's own selection `S`, IN's measurement for this measure is
`M(X, Y) = |X| + |Y| − |X ⊎ Y|`, where `|–|` is the finite class count, on inputs `X`, `Y` and
unions `X ⊎ Y` with finitely many classes. Its step is `|ex(X ⊎ Y)| = |X ⊎ Y|`, which rests on
each star of an execution being a class of its own. That uses the absence of selected dependency
edges in the output, not only the indexing of the execution's stars by the classes of its input
(`rayInjectiveExecutionRaw_occurrences`):
- the execution for `S` has no link for `S` (`rayInjectiveExecutionRaw_no_dependencyEdge`, in
  `ExecutedColours`);
- so every diagram over it is one star (`DiagramOver.vertexCount_eq_one_of_unlinked`), its classes
  are its occurrences (`unlinkedCensus`), and the entry of each is the star at its occurrence
  (`rayInjectiveExecution_unlinked`), all three in `ExecutionIdempotence`.

On inputs or unions with infinitely many classes, the same formula holds of the totalised
measurement, not of cardinalities.

**Status** (the review of #583, §3).
- **A transfer lemma**, a calibration under D3, not foundational progress: IN's proof of Prop 12,
  carried to the triples on which `LinearTrefoil` (#341) already gives associativity up to
  presentation. Supplied: the measurement, the integer-valued measure, the execution, the linear,
  colour and finite-class restrictions, and `hMGU`. Derived: the identity for each such triple,
  from that associativity and the measure's invariance.
- **IN's Prop 12 is a consequence** of an associative execution and a chosen measurement, not a
  test that discovers associativity. The two sides of (3.2) differ by `p((Φ₁Φ₂)Φ₃) − p(Φ₁(Φ₂Φ₃))`,
  so a constant `p` satisfies it on every triple, associative or not. By hand: on one triple, if
  the identity holds for every integer measure that respects presentations, the two bracketings
  are equivalent presentations (take the 0/1 indicator of one bracketing's presentation class).
- **Three different claims.** ES2022's Thm 5.21 concerns orthogonality defined by execution. IN's
  Prop 12 is a numerical cocycle identity: IN's Remark 13 reads (3.2) as the cocycle equation of
  `M = δ(−p)` (ll. 495–519). IN's Thm 21 (l. 737) and Prop 36 (l. 1109) concern types, and the
  associative product of middle types. Neither Thm 21 nor Prop 36 is transferred, and no closed
  associative carrier is constructed.

**What this does not claim.**
- **Not IN's Definition 11.** The library's execution is not associative on all constellations
  (`AssociativityCounterexample` in `Calibration`, #282), and the identity is proved triple by
  triple, not on a set of constellations closed under execution. IN's later results, which use
  its associative product throughout (as in Proposition 36) and the extended reals `[−∞, +∞]` of
  its §2.1, are not transferred.
- **Not B1.4's positive theorem beyond #341.** The triples are those of `LinearTrefoil`, and
  neither B1.4 nor D3 is closed.
- **One particular measure.** Of the measures that respect presentations, only minus the finite
  class count or zero is treated.
- Not the triples outside colour-separated linear pairs, nor those with infinitely many classes,
  where `LinearTrefoil` does not give the two bracketings as equivalent presentations.

Scope: the library's ray-injective execution (`rayInjectiveExecutionRaw`), entries under `hMGU`,
and integer-valued measures on raw constellations. The union is #174's
`RawConstellation.disjointUnion`.
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature}

/-! ## IN's measurement and the trefoil identity -/

/-- **IN's measurement** (IN Def 11, (3.1)): `M(X, Y) = p(XY) − p(X) − p(Y)`, for the product
`XY = ex(X ⊎ Y)`, the defect of `p` to be additive along execution. -/
def measurementDefect (ex : RawConstellation σ → RawConstellation σ)
    (p : RawConstellation σ → Int) (X Y : RawConstellation σ) : Int :=
  p (ex (X.disjointUnion Y)) - p X - p Y

/-- **IN's trefoil identity for one triple** (IN Prop 12, (3.2)):
`M(Φ₁Φ₂, Φ₃) + M(Φ₁, Φ₂) = M(Φ₁, Φ₂Φ₃) + M(Φ₂, Φ₃)`. -/
def TrefoilIdentity (ex : RawConstellation σ → RawConstellation σ)
    (p : RawConstellation σ → Int) (Φ₁ Φ₂ Φ₃ : RawConstellation σ) : Prop :=
  measurementDefect ex p (ex (Φ₁.disjointUnion Φ₂)) Φ₃ + measurementDefect ex p Φ₁ Φ₂ =
    measurementDefect ex p Φ₁ (ex (Φ₂.disjointUnion Φ₃)) + measurementDefect ex p Φ₂ Φ₃

/-- **A measure that does not see presentations**: equivalent presentations have the same
value. -/
def MeasureRespectsPresentation (p : RawConstellation σ → Int) : Prop :=
  ∀ {X Y : RawConstellation σ}, X.PresentationEquivalent Y → p X = p Y

/-- **IN Prop 12 for one triple, by IN's proof**: if `p` respects presentations and the two
bracketings `ex(ex(Φ₁ ⊎ Φ₂) ⊎ Φ₃)` and `ex(Φ₁ ⊎ ex(Φ₂ ⊎ Φ₃))` are equivalent presentations, the
trefoil identity holds. Both sides of (3.2) are `p` of a bracketing minus
`p(Φ₁) + p(Φ₂) + p(Φ₃)`, so they differ by `p((Φ₁Φ₂)Φ₃) − p(Φ₁(Φ₂Φ₃))`. The identity is thus a
consequence of associativity, here up to presentation, and of the choice of `p`, not a test that
discovers associativity: a constant `p` satisfies it on every triple. -/
theorem trefoilIdentity_of_presentationEquivalent {ex : RawConstellation σ → RawConstellation σ}
    {p : RawConstellation σ → Int} (hp : MeasureRespectsPresentation p)
    {Φ₁ Φ₂ Φ₃ : RawConstellation σ}
    (h : (ex ((ex (Φ₁.disjointUnion Φ₂)).disjointUnion Φ₃)).PresentationEquivalent
      (ex (Φ₁.disjointUnion (ex (Φ₂.disjointUnion Φ₃))))) :
    TrefoilIdentity ex p Φ₁ Φ₂ Φ₃ := by
  have hbr := hp h
  unfold TrefoilIdentity measurementDefect
  omega

namespace Locations

variable {Loc : Type} {Λ : Locations σ Loc} {S : Bool → Nat → Prop} {L : Loc → Prop}
  {Φf Φa Φb : RawConstellation σ}

/-- **IN Prop 12 for colour-separated linear triples**: under the hypotheses of
`Locations.LinearPair.executionAssoc_presentationEquivalent`, a triple whose union is a
colour-separated linear pair with finitely many classes, the library's execution satisfies the
trefoil identity for every measure that respects presentations. A transfer lemma, a calibration
under D3: IN's proof carried to the triples on which #341 gives associativity up to presentation.
It is not IN's Def 11, and it takes B1.4's positive theorem no further than #341. -/
theorem LinearPair.trefoilIdentity (h : Λ.LinearPair S L (Φf.disjointUnion Φa) Φb)
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    (hc : ((Φf.disjointUnion Φa).disjointUnion Φb).FiniteClasses S)
    {p : RawConstellation σ → Int} (hp : MeasureRespectsPresentation p) :
    TrefoilIdentity (fun Φ => rayInjectiveExecutionRaw hMGU Φ S) p Φf Φa Φb :=
  trefoilIdentity_of_presentationEquivalent hp (h.executionAssoc_presentationEquivalent hMGU hc)

end Locations

/-! ## Minus the finite class count or zero -/

section Count

variable {Φ Φ' : RawConstellation σ} {A : Bool → Nat → Prop}

/-- **`Φ` has `n` classes** for `A`: its correct saturated classes are in bijection with
`Fin n`. A cardinality, for finitely many classes: with infinitely many, no `n` qualifies
(`TrefoilMeasurementExamples.finiteClasses_of_hasClassCount`, in `Calibration`). -/
def RawConstellation.HasClassCount (Φ : RawConstellation σ) (A : Bool → Nat → Prop) (n : Nat) :
    Prop :=
  Nonempty (IndexBijection (RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Φ) A) (Fin n))

open Classical in
/-- **The finite class count, or `0`**, of `Φ` for `A`: the `n` with `Φ.HasClassCount A n` when
there is one, the number of classes when they are finitely many
(`RawConstellation.FiniteClasses.hasClassCount`), and `0` otherwise. A totalised measurement, not
a cardinality: it is `0` both when there is no class and when there are infinitely many. An
equality of its values is an equality of this measurement, not of cardinalities, and it cannot
recover the finiteness observation (`RawConstellation.FiniteClasses`;
`TrefoilMeasurementExamples.finiteClasses_not_recovered`, in `Calibration`). -/
noncomputable def RawConstellation.finiteClassCountOrZero (Φ : RawConstellation σ)
    (A : Bool → Nat → Prop) : Nat :=
  if h : ∃ n, Φ.HasClassCount A n then Classical.choose h else 0

/-- The number is unique: `Fin m` and `Fin n` in bijection have `m = n`. -/
theorem RawConstellation.HasClassCount.unique {m n : Nat} (hm : Φ.HasClassCount A m)
    (hn : Φ.HasClassCount A n) : m = n :=
  let ⟨f⟩ := hm
  let ⟨g⟩ := hn
  (f.symm.trans g).eq_of_fin

/-- **With `n` classes, the measurement is `n`.** -/
theorem RawConstellation.finiteClassCountOrZero_eq {n : Nat} (h : Φ.HasClassCount A n) :
    Φ.finiteClassCountOrZero A = n := by
  have hex : ∃ n, Φ.HasClassCount A n := ⟨n, h⟩
  unfold RawConstellation.finiteClassCountOrZero
  rw [dite_eq_left hex]
  exact (Classical.choose_spec hex).unique h

/-- **Equivalent presentations have the same number of classes**: their classes correspond
(`RayInjectiveCorrectSaturatedDiagram.transportBijection`). -/
theorem RawConstellation.HasClassCount.of_presentationEquiv {n : Nat} (e : Φ.PresentationEquiv Φ')
    (h : Φ.HasClassCount A n) : Φ'.HasClassCount A n :=
  let ⟨f⟩ := h
  ⟨(RayInjectiveCorrectSaturatedDiagram.transportBijection e).symm.trans f⟩

/-- **Equivalent presentations have the same finite class count or zero**: the same number of
classes when one of them has finitely many (`RawConstellation.HasClassCount.of_presentationEquiv`),
and `0` for both otherwise. -/
theorem RawConstellation.finiteClassCountOrZero_presentationEquivalent
    (h : Φ.PresentationEquivalent Φ') :
    Φ.finiteClassCountOrZero A = Φ'.finiteClassCountOrZero A := by
  obtain ⟨e⟩ := h
  by_cases hex : ∃ n, Φ.HasClassCount A n
  · obtain ⟨n, hn⟩ := hex
    rw [RawConstellation.finiteClassCountOrZero_eq hn,
      RawConstellation.finiteClassCountOrZero_eq (hn.of_presentationEquiv e)]
  · have hex' : ¬ ∃ n, Φ'.HasClassCount A n := fun ⟨n, hn⟩ =>
      hex ⟨n, hn.of_presentationEquiv e.symm⟩
    unfold RawConstellation.finiteClassCountOrZero
    rw [dite_eq_right hex, dite_eq_right hex']

/-- A list's members without repetitions. -/
private def dedup {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | a :: l => if a ∈ l then dedup l else a :: dedup l

private theorem mem_dedup {α : Type} [DecidableEq α] {a : α} :
    ∀ {l : List α}, a ∈ dedup l ↔ a ∈ l
  | [] => Iff.rfl
  | b :: l => by
      by_cases hb : b ∈ l
      · rw [dedup, ite_eq_left hb, mem_dedup, List.mem_cons]
        exact ⟨Or.inr, fun h => h.elim (fun h' => h' ▸ hb) id⟩
      · rw [dedup, ite_eq_right hb, List.mem_cons, List.mem_cons, mem_dedup]

private theorem nodup_dedup {α : Type} [DecidableEq α] : ∀ l : List α, (dedup l).Nodup
  | [] => List.nodup_nil
  | b :: l => by
      by_cases hb : b ∈ l
      · rw [dedup, ite_eq_left hb]
        exact nodup_dedup l
      · rw [dedup, ite_eq_right hb]
        exact List.nodup_cons.mpr ⟨fun h => hb (mem_dedup.mp h), nodup_dedup l⟩

/-- **With finitely many classes, `finiteClassCountOrZero` is their number**: the classes listed
once each are in bijection with `Fin (Φ.finiteClassCountOrZero A)`
(`IndexBijection.ofComplete`). -/
theorem RawConstellation.FiniteClasses.hasClassCount (h : Φ.FiniteClasses A) :
    Φ.HasClassCount A (Φ.finiteClassCountOrZero A) := by
  classical
  obtain ⟨L, hL⟩ := h
  have hn : Φ.HasClassCount A (dedup L).length :=
    ⟨(IndexBijection.ofComplete (dedup L) (nodup_dedup L) fun d => mem_dedup.mpr (hL d)).symm⟩
  rw [RawConstellation.finiteClassCountOrZero_eq hn]
  exact hn

/-- **Minus the finite class count or zero does not see presentations**, so IN Prop 12 holds for
it wherever `Locations.LinearPair.trefoilIdentity` applies, as an equality of this totalised
measurement of the two bracketings, not of their cardinalities.

By hand, not in Lean: when `A` is the execution's own selection, IN's measurement is then
`M(X, Y) = |X| + |Y| − |X ⊎ Y|`, where `|–|` is the finite class count, on inputs and unions with
finitely many classes. It rests on each star of an execution being a class of its own, which uses
the absence of selected dependency edges in the output
(`rayInjectiveExecutionRaw_no_dependencyEdge`, in `ExecutedColours`), through
`DiagramOver.vertexCount_eq_one_of_unlinked` and `rayInjectiveExecution_unlinked`
(`ExecutionIdempotence`). -/
theorem measureRespectsPresentation_neg_finiteClassCountOrZero (A : Bool → Nat → Prop) :
    MeasureRespectsPresentation
      (fun X : RawConstellation σ => -(X.finiteClassCountOrZero A : Int)) :=
  fun h => congrArg (fun n : Nat => -(n : Int))
    (RawConstellation.finiteClassCountOrZero_presentationEquivalent h)

end Count

end TranscendentalSyntax.SourceStellar
