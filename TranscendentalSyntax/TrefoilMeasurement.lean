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
- **Minus the number of classes** is such a measure
  (`measureRespectsPresentation_neg_finiteClassCountOrZero`).
  `RawConstellation.finiteClassCountOrZero` is the `n` for which `Fin n` numbers the correct
  saturated classes, and `0` when there is none; with finitely many classes, it is their number
  (`RawConstellation.FiniteClasses.hasClassCount`). Equivalent presentations have corresponding
  classes, so the same number. For this measure the identity unfolds to the two bracketings having
  equally many classes.

**What this does not claim.**
- **Not IN's Definition 11.** The library's execution is not associative on all constellations
  (`AssociativityCounterexample` in `Calibration`, #282), and the identity is proved triple by
  triple, not on a set of constellations closed under execution. IN's later results, which use
  its associative product throughout (as in Proposition 36) and the extended reals `[−∞, +∞]` of
  its §2.1, are not transferred.
- **One particular measure.** Of the measures that respect presentations, only minus the number of
  classes is treated.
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
`p(Φ₁) + p(Φ₂) + p(Φ₃)`. -/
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
trefoil identity for every measure that respects presentations. -/
theorem LinearPair.trefoilIdentity (h : Λ.LinearPair S L (Φf.disjointUnion Φa) Φb)
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    (hc : ((Φf.disjointUnion Φa).disjointUnion Φb).FiniteClasses S)
    {p : RawConstellation σ → Int} (hp : MeasureRespectsPresentation p) :
    TrefoilIdentity (fun Φ => rayInjectiveExecutionRaw hMGU Φ S) p Φf Φa Φb :=
  trefoilIdentity_of_presentationEquivalent hp (h.executionAssoc_presentationEquivalent hMGU hc)

end Locations

/-! ## Minus the number of classes -/

section Count

variable {Φ Φ' : RawConstellation σ} {A : Bool → Nat → Prop}

/-- **`Φ` has `n` classes** for `A`: its correct saturated classes are in bijection with
`Fin n`. -/
def RawConstellation.HasClassCount (Φ : RawConstellation σ) (A : Bool → Nat → Prop) (n : Nat) :
    Prop :=
  Nonempty (IndexBijection (RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Φ) A) (Fin n))

open Classical in
/-- **The number of classes** of `Φ` for `A`: the `n` with `Φ.HasClassCount A n`, and `0` when
there is none. With finitely many classes it is their number
(`RawConstellation.FiniteClasses.hasClassCount`). -/
noncomputable def RawConstellation.finiteClassCountOrZero (Φ : RawConstellation σ)
    (A : Bool → Nat → Prop) : Nat :=
  if h : ∃ n, Φ.HasClassCount A n then Classical.choose h else 0

/-- The number is unique: `Fin m` and `Fin n` in bijection have `m = n`. -/
theorem RawConstellation.HasClassCount.unique {m n : Nat} (hm : Φ.HasClassCount A m)
    (hn : Φ.HasClassCount A n) : m = n :=
  let ⟨f⟩ := hm
  let ⟨g⟩ := hn
  (f.symm.trans g).eq_of_fin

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

/-- **Minus the number of classes does not see presentations**, so IN Prop 12 holds for it
wherever `Locations.LinearPair.trefoilIdentity` applies. By hand, with `|·|` the number of
classes, IN's measurement is then `M(X, Y) = |X| + |Y| − |X ⊎ Y|` for the library's execution,
whose classes are its stars, one for each class of its input. -/
theorem measureRespectsPresentation_neg_finiteClassCountOrZero (A : Bool → Nat → Prop) :
    MeasureRespectsPresentation
      (fun X : RawConstellation σ => -(X.finiteClassCountOrZero A : Int)) :=
  fun h => congrArg (fun n : Nat => -(n : Int))
    (RawConstellation.finiteClassCountOrZero_presentationEquivalent h)

end Count

end TranscendentalSyntax.SourceStellar
