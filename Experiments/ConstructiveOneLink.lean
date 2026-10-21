import TranscendentalSyntax.RayDuality

/-!
# Issue #170: a proof-relevant, quotient-free one-link experiment

This is a *restricted candidate interaction*, not an alternative
definition of Eng–Seiller execution. There are exactly two source-star
occurrences, each with one selected **nullary** signed colour and an
indexed residual payload. Payload terms have no selected colours,
but may contain variables or other non-selected symbols.

A link certificate records distinct occurrence identities, a shared
selected symbol, and opposite polarities. The single candidate link
retains both source occurrence identities and their residual lists.
It does NOT choose alpha-quotient representatives, normalize a general
diagram, decide unifiability, implement maximal saturation, or claim
the source's general duality criterion is equivalent to this link
certificate. These are deliberately separate adequacy obligations.

The result below establishes a nontrivial, proof-relevant observation
invariance under reversal of the unique edge, without collapsing two
equal-valued residual payloads into one output occurrence.
-/

namespace TranscendentalSyntax.SourceStellar.ConstructiveOneLink

/-- One source-star occurrence with a selected nullary signed port and
    an ordered list of *other* rays without selected colours. -/
structure Occurrence (σ : Signature) (A : Bool → Nat → Prop) where
  index : Nat
  symbol : Nat
  positive : Bool
  colourable : σ.colourable symbol
  arityZero : σ.arity symbol = 0
  selected : A positive symbol
  residual : List (Term σ)
  residualUnselected : ∀ t, t ∈ residual → ¬ HasSelectedColour A t

/-- The chosen port is an actual source `Term`; its indexed arity is
    empty by the nullary-symbol evidence, so no variables occur in it. -/
def Occurrence.selectedRay {σ : Signature} {A : Bool → Nat → Prop}
    (o : Occurrence σ A) : Term σ :=
  .app (.colour o.positive o.symbol o.colourable)
    (fun i => Fin.elim0 (Fin.cast o.arityZero i))

/-- This is a sufficient *experimental* one-link condition, not the
    complete source `Dual` predicate. Distinct identities prevent a
    self-link and the one-port grammar prevents resource competition. -/
structure Linkable {σ : Signature} {A : Bool → Nat → Prop}
    (a b : Occurrence σ A) : Prop where
  distinct : a.index ≠ b.index
  sameSymbol : a.symbol = b.symbol
  opposite : a.positive ≠ b.positive

theorem Linkable.reverse {σ : Signature} {A : Bool → Nat → Prop}
    {a b : Occurrence σ A} (h : Linkable a b) : Linkable b a :=
  ⟨h.distinct.symm, h.sameSymbol.symm, h.opposite.symm⟩

/-- A producing occurrence carries its *source identity*, not merely
    its residual ray values. -/
structure ResidualOccurrence (σ : Signature) where
  index : Nat
  rays : List (Term σ)

/-- Two distinct contributing occurrences remain two slots even when
    their output lists are identical. This is a deliberately restricted
    witness-sensitive observation, not ES2022's general execution. -/
structure Output (σ : Signature) where
  first : ResidualOccurrence σ
  second : ResidualOccurrence σ

/-- Interchanging source vertices interchanges the output's slots. -/
def Output.reverse {σ : Signature} (o : Output σ) : Output σ :=
  ⟨o.second, o.first⟩

/-- No quotient: equivalence is witnessed by preserving or swapping
    the two output slots. -/
def Output.Equivalent {σ : Signature} (o p : Output σ) : Prop :=
  (o.first = p.first ∧ o.second = p.second) ∨
  (o.first = p.second ∧ o.second = p.first)

/-- Observation includes the producing source occurrence. -/
def Output.Observes {σ : Signature} (o : Output σ)
    (r : ResidualOccurrence σ) : Prop :=
  r = o.first ∨ r = o.second

/-- An explicit equivalence preserves the whole observation relation.
    No equality of functions or extensional propositions is needed. -/
theorem Output.observes_iff {σ : Signature} {o p : Output σ}
    (h : Equivalent o p) (r : ResidualOccurrence σ) :
    o.Observes r ↔ p.Observes r := by
  rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · constructor
    · intro hr
      rcases hr with hr | hr
      · exact Or.inl (hr.trans h₁)
      · exact Or.inr (hr.trans h₂)
    · intro hr
      rcases hr with hr | hr
      · exact Or.inl (hr.trans h₁.symm)
      · exact Or.inr (hr.trans h₂.symm)
  · constructor
    · intro hr
      rcases hr with hr | hr
      · exact Or.inr (hr.trans h₁)
      · exact Or.inl (hr.trans h₂)
    · intro hr
      rcases hr with hr | hr
      · exact Or.inr (hr.trans h₂.symm)
      · exact Or.inl (hr.trans h₁.symm)

/-- The restricted one-link output: retain two distinct producing
    identities and their residual source rays. -/
def output {σ : Signature} {A : Bool → Nat → Prop}
    (a b : Occurrence σ A) : Output σ :=
  ⟨⟨a.index, a.residual⟩, ⟨b.index, b.residual⟩⟩

/-- The restricted execution relation retains its actual link witness. -/
structure Executes {σ : Signature} {A : Bool → Nat → Prop}
    (a b : Occurrence σ A) (r : Output σ) : Prop where
  link : Linkable a b
  result : r = output a b

/-- Reversing a certified link produces an explicitly equivalent output,
    with matching observations for every source-labelled residual. -/
theorem reverse_preserves_observation
    {σ : Signature} {A : Bool → Nat → Prop}
    {a b : Occurrence σ A} (h : Linkable a b) :
    Executes a b (output a b) ∧
      Executes b a (output b a) ∧
      (∀ r : ResidualOccurrence σ,
        (output a b).Observes r ↔ (output b a).Observes r) := by
  refine ⟨⟨h, rfl⟩, ⟨h.reverse, rfl⟩, ?_⟩
  intro r
  apply Output.observes_iff
  exact Or.inr ⟨rfl, rfl⟩

/-- Even equal *values* do not collapse distinct producing occurrence
    identities, as required by the one-link resource protocol. -/
theorem output_distinct_occurrences
    {σ : Signature} {A : Bool → Nat → Prop}
    {a b : Occurrence σ A} (h : Linkable a b) :
    (output a b).first.index ≠ (output a b).second.index :=
  h.distinct

/-- An entirely concrete ground selected-port instance. Both residual
    lists are empty, yet the two producing source occurrences remain
    distinct. -/
private def σ₀ : Signature where
  arity := fun _ => 0
  colourable := fun f => f = 0

private def A₀ : Bool → Nat → Prop := fun _ f => f = 0

private def positive : Occurrence σ₀ A₀ where
  index := 0
  symbol := 0
  positive := true
  colourable := rfl
  arityZero := rfl
  selected := rfl
  residual := []
  residualUnselected := by intro _ h; cases h

private def negative : Occurrence σ₀ A₀ where
  index := 1
  symbol := 0
  positive := false
  colourable := rfl
  arityZero := rfl
  selected := rfl
  residual := []
  residualUnselected := by intro _ h; cases h

theorem concrete_link : Linkable positive negative := by
  refine ⟨?_, rfl, ?_⟩ <;> decide

theorem concrete_equal_residuals_distinct_occurrences :
    (output positive negative).first.rays =
      (output positive negative).second.rays ∧
    (output positive negative).first.index ≠
      (output positive negative).second.index := by
  constructor
  · rfl
  · exact output_distinct_occurrences concrete_link

end TranscendentalSyntax.SourceStellar.ConstructiveOneLink
