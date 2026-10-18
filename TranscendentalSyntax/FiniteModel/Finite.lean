import TranscendentalSyntax.FiniteModel.Stellar

/-!
# Finite indexed interaction model (Studies 20, 44–46)

A fixed finite set of rays, not yet unrestricted stellar execution.
A possible edge is checked with its *own* substitution.
Correctness requires *one common* substitution for all selected edges.
Saturation tests whether a structurally possible edge could be added,
without restricting extensions to those jointly consistent with the
already selected edges.

This exact distinction is fundamental to the counterexample in Study 44.
-/

namespace TranscendentalSyntax

universe u

structure Edge where
  left : Nat
  right : Nat
  deriving DecidableEq, Repr

structure FiniteDiagram where
  edges : List Edge

structure FiniteNetwork (Symbol : Type u) where
  rays : List (Ray Symbol)

namespace FiniteDiagram

def Uses (d : FiniteDiagram) (i : Nat) : Prop :=
  ∃ e ∈ d.edges, e.left = i ∨ e.right = i

/-- This bounded variant does not generate fresh occurrences of templates. -/
def RayInjective (d : FiniteDiagram) : Prop :=
  d.edges.Pairwise (fun e f =>
    e.left ≠ f.left ∧ e.left ≠ f.right ∧
    e.right ≠ f.left ∧ e.right ≠ f.right) ∧
  ∀ e ∈ d.edges, e.left ≠ e.right

end FiniteDiagram

namespace FiniteNetwork

variable {Symbol : Type u}

/-- A link is compatible after some individual substitution. -/
def Matches (n : FiniteNetwork Symbol)
    (ρ : Nat → Term Symbol) (e : Edge) : Prop :=
  ∃ r s,
    (n.rays[e.left]?) = some r ∧
    (n.rays[e.right]?) = some s ∧
    r.color = s.color ∧
    r.positive ≠ s.positive ∧
    Term.subst ρ r.address = Term.subst ρ s.address

def Possible (n : FiniteNetwork Symbol) (e : Edge) : Prop :=
  ∃ ρ, n.Matches ρ e

/-- This predicate does not inspect the diagram's *global* unifier. -/
def CanAdd (n : FiniteNetwork Symbol)
    (d : FiniteDiagram) (e : Edge) : Prop :=
  n.Possible e ∧ e.left ≠ e.right ∧
  ¬d.Uses e.left ∧ ¬d.Uses e.right

def Saturated (n : FiniteNetwork Symbol) (d : FiniteDiagram) : Prop :=
  ∀ e, ¬ n.CanAdd d e

def Correct (n : FiniteNetwork Symbol) (d : FiniteDiagram) : Prop :=
  ∃ ρ, ∀ e ∈ d.edges, n.Matches ρ e

theorem correct_empty (n : FiniteNetwork Symbol) :
    n.Correct ⟨[]⟩ := by
  refine ⟨Term.var, ?_⟩
  intro e he
  cases he

theorem correct_singleton (n : FiniteNetwork Symbol) (e : Edge)
    (h : n.Possible e) : n.Correct ⟨[e]⟩ := by
  obtain ⟨ρ, hρ⟩ := h
  refine ⟨ρ, ?_⟩
  intro f hf
  simp only [List.mem_singleton] at hf
  subst f
  exact hρ

/-- Restricting a jointly correct diagram preserves correctness. -/
theorem correct_of_edges_subset (n : FiniteNetwork Symbol)
    (d₁ d₂ : FiniteDiagram)
    (hsubset : ∀ e, e ∈ d₁.edges → e ∈ d₂.edges)
    (h : n.Correct d₂) : n.Correct d₁ := by
  obtain ⟨ρ, hρ⟩ := h
  exact ⟨ρ, fun e he => hρ e (hsubset e he)⟩

/-- With every index already occupied, there is no unused port for an
    additional edge; this is finite-network saturation, not a theorem
    about an unbounded constellation's fresh occurrences. -/
theorem saturated_of_all_used (n : FiniteNetwork Symbol)
    (d : FiniteDiagram) (h : ∀ i, d.Uses i) :
    n.Saturated d := by
  intro e hcan
  exact hcan.2.2.1 (h e.left)

theorem not_saturated_of_canAdd (n : FiniteNetwork Symbol)
    (d : FiniteDiagram) (e : Edge)
    (h : n.CanAdd d e) : ¬ n.Saturated d := by
  intro hs
  exact (hs e) h

end FiniteNetwork
end TranscendentalSyntax
