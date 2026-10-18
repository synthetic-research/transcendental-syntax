import TranscendentalSyntax.ScopedUnification

/-!
# Checked input boundary for the restricted finite stellar fragment

Raw occurrence diagrams may contain nonexistent catalogue entries, missing
rays, reused ports, or same-occurrence links that the present structural
grammar does not construct. These are input-validity failures, not failed
first-order unification.

The small checker returns *proofs* of the validity conditions accepted by
our current operational fragment. In particular, a successful check
supplies exactly the WellFormedLinks assumption used by the existing
joint-unification adequacy theorems.

No claim about full Eng–Seiller diagram admissibility is made here.
-/

namespace TranscendentalSyntax
namespace StellarValidation

variable {Symbol : Type}

/-- Raw-link well-formedness is independent of joint unifiability. -/
def LinkWellFormed (catalog : List (Star Symbol))
    (d : OccurrenceDiagram) (edge : Link) : Prop :=
  ∃ ra rb,
    occurrenceRay catalog d edge.left = some ra ∧
    occurrenceRay catalog d edge.right = some rb ∧
    ra.color = rb.color ∧ ra.positive ≠ rb.positive

/-- A checked input for the *current, distinct-occurrence* fragment. -/
structure Valid (catalog : List (Star Symbol))
    (d : OccurrenceDiagram) : Prop where
  templatesDefined : CatalogWellFormed.ValidTemplates catalog d
  wellFormedLinks : ScopedUnification.WellFormedLinks catalog d
  rayInjective : OccurrenceLinearity.RayInjective d
  noSelfLinks : OccurrenceInvariants.NoSelfLinks d

/-- A finite conjunction checker returning evidence, rather than an
    unverified Boolean used as if it were a proof. -/
private def checkAll {α : Type} (p : α → Prop)
    (check : (x : α) → Option (p x)) :
    (xs : List α) → Option (∀ x ∈ xs, p x)
  | [] => some (by intro x hx; cases hx)
  | x :: xs =>
      match check x, checkAll p check xs with
      | some hx, some hxs =>
          some (by
            intro y hy
            rcases List.mem_cons.mp hy with heq | htail
            · subst y
              exact hx
            · exact hxs y htail)
      | _, _ => none

private def checkTemplate (catalog : List (Star Symbol)) (i : Nat) :
    Option (CatalogWellFormed.TemplateDefined catalog i) := by
  cases h : catalog[i]? with
  | none => exact none
  | some star => exact some ⟨star, h⟩

private def checkLink (catalog : List (Star Symbol))
    (d : OccurrenceDiagram) (edge : Link) :
    Option (LinkWellFormed catalog d edge) := by
  cases hl : occurrenceRay catalog d edge.left with
  | none => exact none
  | some ra =>
      cases hr : occurrenceRay catalog d edge.right with
      | none => exact none
      | some rb =>
          by_cases hc : ra.color = rb.color
          · by_cases hp : ra.positive ≠ rb.positive
            · exact some ⟨ra, rb, hl, hr, hc, hp⟩
            · exact none
          · exact none

private def checkPairwise (d : OccurrenceDiagram) :
    Option (d.wiring.Pairwise Link.Disjoint) := by
  if h : d.wiring.Pairwise Link.Disjoint then
    exact some h
  else
    exact none

private def checkDistinctPorts (edge : Link) :
    Option (edge.left ≠ edge.right) := by
  if h : edge.left ≠ edge.right then exact some h else exact none

private def checkDistinctOccurrences (edge : Link) :
    Option (edge.left.occurrence ≠ edge.right.occurrence) := by
  if h : edge.left.occurrence ≠ edge.right.occurrence then
    exact some h
  else
    exact none

/-- Computable validation with a proof-bearing success path.
    In particular, missing rays do not become reflexive constraints. -/
def certify (catalog : List (Star Symbol)) (d : OccurrenceDiagram) :
    Option (Valid catalog d) := do
  let htemplates ← checkAll
    (CatalogWellFormed.TemplateDefined catalog)
    (checkTemplate catalog) d.instances
  let hlinks ← checkAll
    (LinkWellFormed catalog d)
    (checkLink catalog d) d.wiring
  let hpairwise ← checkPairwise d
  let hports ← checkAll
    (fun e : Link => e.left ≠ e.right)
    checkDistinctPorts d.wiring
  let hbetween ← checkAll
    (fun e : Link => e.left.occurrence ≠ e.right.occurrence)
    checkDistinctOccurrences d.wiring
  return {
    templatesDefined := htemplates
    wellFormedLinks := hlinks
    rayInjective := ⟨hpairwise, hports⟩
    noSelfLinks := hbetween
  }

/-- The proof carried by certification is usable directly by the
    existing finite unification semantics; no soundness axiom is added. -/
theorem certified_wellFormed (catalog : List (Star Symbol))
    (d : OccurrenceDiagram) (h : Valid catalog d) :
    ScopedUnification.WellFormedLinks catalog d :=
  h.wellFormedLinks

end StellarValidation
end TranscendentalSyntax
