import TranscendentalSyntax.FiniteUnification
import TranscendentalSyntax.SourceResidualAdequacy

/-!
# Study 21 — Occurrence-scoped finite stellar unification

An occurrence owns its own local address variables. Simply concatenating
the original template terms loses that scope: `X_0` in two different
occurrences would be mistaken for one and the same variable.

We encode (occurrence, local variable) injectively into the global
first-order term variables, compile all well-formed links to a finite
first-order equation list, and prove that a principal derivation of that
list yields a most-general occurrence-scoped stellar solution.

The encoding is binary: occurrence 0 uses even variables; occurrence
(n+1) adds one low-order binary one and doubles the previous code.
This requires no Mathlib dependency and avoids arbitrary finite-name
bounds. The equation compiler's harmless fallback is used only outside
the explicitly required `WellFormedLinks` hypothesis.

This is *proof-carrying* principality of a finite equation system. It is
not yet completeness of a standalone unification search algorithm, and
does not define canonical actualized residual outputs.
-/

namespace TranscendentalSyntax
namespace ScopedUnification

universe u
variable {Symbol : Type u}

/-- Inject two independent natural-number coordinates into a single
    first-order variable namespace. -/
def encode : Nat → Nat → Nat
  | 0, x => 2 * x
  | n + 1, x => 2 * encode n x + 1

/-- Distinct occurrence/variable pairs never alias, even if their
    local variable numbers coincide. -/
theorem encode_injective (a b x y : Nat)
    (h : encode a x = encode b y) : a = b ∧ x = y := by
  induction a generalizing b with
  | zero =>
      cases b with
      | zero =>
          constructor
          · rfl
          · simp only [encode] at h
            omega
      | succ b =>
          simp only [encode] at h
          omega
  | succ a ih =>
      cases b with
      | zero =>
          simp only [encode] at h
          omega
      | succ b =>
          have hinner : encode a x = encode b y := by
            simp only [encode] at h
            omega
          obtain ⟨hab, hxy⟩ := ih b hinner
          exact ⟨congrArg Nat.succ hab,hxy⟩

/-- Replace every local address variable by its globally fresh,
    occurrence-indexed representation. -/
def scopeTerm (occ : Nat) : Term Symbol → Term Symbol
  | .var x => .var (encode occ x)
  | .atom a => .atom a
  | .pair a b => .pair (scopeTerm occ a) (scopeTerm occ b)

/-- Scoped terms evaluate exactly as local terms under the corresponding
    occurrence-indexed slices of a global substitution. -/
theorem subst_scopeTerm (σ : Nat → Term Symbol) (occ : Nat)
    (t : Term Symbol) :
    Term.subst σ (scopeTerm occ t) =
      Term.subst (fun x => σ (encode occ x)) t := by
  induction t with
  | var x => rfl
  | atom a => rfl
  | pair a b ha hb => simp [scopeTerm, Term.subst,ha,hb]

/-- Noncomputable extension of an arbitrary family of occurrence-local
    solutions to the entire global variable namespace. Any number not
    represented by an encoded pair defaults to its own variable. -/
noncomputable def flattenSolution
    (ρ : Nat → Nat → Term Symbol) (n : Nat) : Term Symbol := by
  classical
  exact if h : ∃ p : Nat × Nat, encode p.1 p.2 = n then
      ρ (Classical.choose h).1 (Classical.choose h).2
    else Term.var n

/-- The extension agrees with the local solution at every encoded pair.
    The proof explicitly relies on injectivity of the encoding. -/
theorem flattenSolution_on (ρ : Nat → Nat → Term Symbol)
    (occ x : Nat) :
    flattenSolution ρ (encode occ x) = ρ occ x := by
  classical
  unfold flattenSolution
  split
  · rename_i hex
    have hpair : encode (Classical.choose hex).1
        (Classical.choose hex).2 = encode occ x :=
      Classical.choose_spec hex
    obtain ⟨ho,hx⟩ := encode_injective
      (Classical.choose hex).1 occ
      (Classical.choose hex).2 x hpair
    simp [ho,hx]
  · rename_i hn
    exact False.elim (hn ⟨(occ,x),rfl⟩)

/-- Flattening occurrence-indexed substitution environments commutes
    with evaluating each scoped address. -/
theorem flatten_subst_scopeTerm
    (ρ : Nat → Nat → Term Symbol) (occ : Nat)
    (t : Term Symbol) :
    Term.subst (flattenSolution ρ) (scopeTerm occ t) =
      Term.subst (ρ occ) t := by
  rw [subst_scopeTerm]
  have hfun : (fun x => flattenSolution ρ (encode occ x)) = ρ occ :=
    funext (flattenSolution_on ρ occ)
  rw [hfun]

/-- Structural and typing side conditions for every existing link.
    These are separate from global simultaneous unifiability. -/
def WellFormedLinks (catalog : List (Star Symbol))
    (d : OccurrenceDiagram) : Prop :=
  ∀ edge ∈ d.wiring, ∃ ra rb,
    occurrenceRay catalog d edge.left = some ra ∧
    occurrenceRay catalog d edge.right = some rb ∧
    ra.color = rb.color ∧ ra.positive ≠ rb.positive

/-- Compile one link into the equation between its occurrence-scoped
    address terms. The default reflexive equation is unreachable for
    diagrams satisfying `WellFormedLinks`. -/
def equationAt (catalog : List (Star Symbol))
    (d : OccurrenceDiagram) (edge : Link) :
    FiniteUnification.Equation Symbol :=
  match occurrenceRay catalog d edge.left,
        occurrenceRay catalog d edge.right with
  | some ra, some rb =>
      (scopeTerm edge.left.occurrence ra.address,
       scopeTerm edge.right.occurrence rb.address)
  | _, _ => (.var 0, .var 0)

/-- This is a genuinely finite collection, one equation per link,
    preserving list multiplicity and occurrence identity. -/
def constraints (catalog : List (Star Symbol))
    (d : OccurrenceDiagram) : List (FiniteUnification.Equation Symbol) :=
  d.wiring.map (equationAt catalog d)

/-- For each global substitution, satisfying the finite compiled
    equations is exactly satisfying every stellar link under the
    corresponding occurrence-local substitution family. -/
theorem solves_constraints_iff
    (catalog : List (Star Symbol)) (d : OccurrenceDiagram)
    (hwell : WellFormedLinks catalog d)
    (σ : Nat → Term Symbol) :
    FiniteUnification.Solves (constraints catalog d) σ ↔
      ResidualCorrespondence.Solves catalog d
        (fun occ x => σ (encode occ x)) := by
  constructor
  · intro hσ edge he
    obtain ⟨ra,rb,hra,hrb,hcol,hpol⟩ := hwell edge he
    have hm : equationAt catalog d edge ∈ constraints catalog d :=
      List.mem_map.mpr ⟨edge,he,rfl⟩
    have hh := hσ _ hm
    refine ⟨ra,rb,hra,hrb,hcol,hpol,?_⟩
    simpa [equationAt,hra,hrb,subst_scopeTerm] using hh
  · intro hρ q hq
    obtain ⟨edge, he, heq⟩ := List.mem_map.mp hq
    subst q
    obtain ⟨ra,rb,hra,hrb,hcol,hpol,hterm⟩ := hρ edge he
    simpa [equationAt,hra,hrb,subst_scopeTerm] using hterm

/-- Every independently given family of local substitutions has a global
    representation yielding the very same evaluated link equations. -/
theorem solves_local_iff_flattened
    (catalog : List (Star Symbol)) (d : OccurrenceDiagram)
    (hwell : WellFormedLinks catalog d)
    (ρ : Nat → Nat → Term Symbol) :
    ResidualCorrespondence.Solves catalog d ρ ↔
      FiniteUnification.Solves (constraints catalog d)
        (flattenSolution ρ) := by
  rw [solves_constraints_iff catalog d hwell (flattenSolution ρ)]
  have hfun :
      (fun occ x => flattenSolution ρ (encode occ x)) = ρ := by
    funext occ x
    exact flattenSolution_on ρ occ x
  rw [hfun]
  exact Iff.rfl

/-- Under independent link well-formedness, the original joint-correctness
    judgment is equivalent to satisfiability of one compiled finite
    first-order equation system with properly separated scopes. -/
theorem jointlyCorrect_iff_finite_solvable
    (catalog : List (Star Symbol)) (d : OccurrenceDiagram)
    (hwell : WellFormedLinks catalog d) :
    JointlyCorrect catalog d ↔
      ∃ σ : Nat → Term Symbol,
        FiniteUnification.Solves (constraints catalog d) σ := by
  rw [ResidualCorrespondence.jointlyCorrect_iff_exists_solves]
  constructor
  · rintro ⟨ρ,hρ⟩
    exact ⟨flattenSolution ρ,
      (solves_local_iff_flattened catalog d hwell ρ).mp hρ⟩
  · rintro ⟨σ,hσ⟩
    refine ⟨fun occ x => σ (encode occ x), ?_⟩
    exact (solves_constraints_iff catalog d hwell σ).mp hσ

/-- An explicit finite unification derivation for the compiled stellar
    equations yields a most-general *occurrence-scoped* joint solution.
    Every other local solution factors through this global unifier via
    one common substitution, with no collision between occurrences. -/
theorem finite_diagram_principal_of_derivation
    (catalog : List (Star Symbol)) (d : OccurrenceDiagram)
    (hwell : WellFormedLinks catalog d)
    (μ : Nat → Term Symbol)
    (h : FiniteUnification.Derivation (constraints catalog d) μ) :
    ResidualCorrespondence.Solves catalog d
      (fun occ x => μ (encode occ x)) ∧
    (∀ ρ : Nat → Nat → Term Symbol,
      ResidualCorrespondence.Solves catalog d ρ →
      ∃ θ : Nat → Term Symbol,
        ∀ occ x, ρ occ x =
          Term.subst θ (μ (encode occ x))) := by
  have hp := FiniteUnification.Derivation.principal h
  constructor
  · exact (solves_constraints_iff catalog d hwell μ).mp hp.1
  · intro ρ hρ
    have hflat := (solves_local_iff_flattened catalog d hwell ρ).mp hρ
    obtain ⟨θ,hθ⟩ := hp.2 (flattenSolution ρ) hflat
    refine ⟨θ, ?_⟩
    intro occ x
    calc
      ρ occ x = flattenSolution ρ (encode occ x) :=
        (flattenSolution_on ρ occ x).symm
      _ = Term.subst θ (μ (encode occ x)) := hθ (encode occ x)

end ScopedUnification
end TranscendentalSyntax
