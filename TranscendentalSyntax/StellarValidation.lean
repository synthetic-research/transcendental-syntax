import TranscendentalSyntax.ScopedUnification
import TranscendentalSyntax.CatalogWellFormed

/-!
# Checked input boundary for the restricted finite stellar fragment

Raw occurrence diagrams can contain missing templates, nonexistent rays,
reused ports, and links between rays of one occurrence. These are distinct
from first-order unification failures. The checker constructs decidable
evidence for the accepted finite operational grammar.

The restrictions here are **not** claimed to cover all of Eng–Seiller's
diagram semantics: notably same-occurrence links remain a research question.
-/

namespace TranscendentalSyntax
namespace StellarValidation

variable {Symbol : Type}

def LinkWellFormed (catalog : List (Star Symbol))
    (d : OccurrenceDiagram) (edge : Link) : Prop :=
  ∃ ra rb,
    occurrenceRay catalog d edge.left = some ra ∧
    occurrenceRay catalog d edge.right = some rb ∧
    ra.color = rb.color ∧ ra.positive ≠ rb.positive

/-- Exactly the currently accepted raw-input properties. -/
def Valid (catalog : List (Star Symbol))
    (d : OccurrenceDiagram) : Prop :=
  CatalogWellFormed.ValidTemplates catalog d ∧
  ScopedUnification.WellFormedLinks catalog d ∧
  OccurrenceLinearity.RayInjective d ∧
  OccurrenceInvariants.NoSelfLinks d

/-- Explicit finite bounded quantification with a computable refutation. -/
private def checkAll {α : Type} (p : α → Prop)
    (check : (x : α) → Decidable (p x)) :
    (xs : List α) → Decidable (∀ x ∈ xs, p x)
  | [] => .isTrue (by intro x hx; cases hx)
  | x :: xs =>
      match check x, checkAll p check xs with
      | .isTrue hx, .isTrue hxs =>
          .isTrue (by
            intro y hy
            rcases List.mem_cons.mp hy with heq | htail
            · subst y
              exact hx
            · exact hxs y htail)
      | .isFalse hnot, _ =>
          .isFalse (by
            intro hall
            exact hnot (hall x (by simp)))
      | .isTrue _, .isFalse hnot =>
          .isFalse (by
            intro hall
            apply hnot
            intro y hy
            exact hall y (by simp [hy]))

private def checkTemplate (catalog : List (Star Symbol)) (i : Nat) :
    Decidable (CatalogWellFormed.TemplateDefined catalog i) := by
  cases h : catalog[i]? with
  | none =>
      apply Decidable.isFalse
      rintro ⟨star, hs⟩
      simp [CatalogWellFormed.TemplateDefined, h] at hs
  | some star =>
      exact .isTrue ⟨star, h⟩

private def checkLink (catalog : List (Star Symbol))
    (d : OccurrenceDiagram) (edge : Link) :
    Decidable (LinkWellFormed catalog d edge) := by
  unfold LinkWellFormed
  cases hl : occurrenceRay catalog d edge.left with
  | none =>
      apply Decidable.isFalse
      rintro ⟨ra, rb, hra, _⟩
      simp [hl] at hra
  | some ra =>
      cases hr : occurrenceRay catalog d edge.right with
      | none =>
          apply Decidable.isFalse
          rintro ⟨a, b, ha, hb, _⟩
          simp [hr] at hb
      | some rb =>
          by_cases hc : ra.color = rb.color
          · by_cases hp : ra.positive ≠ rb.positive
            · exact .isTrue ⟨ra, rb, rfl, rfl, hc, hp⟩
            · apply Decidable.isFalse
              rintro ⟨a, b, ha, hb, _, hab⟩
              have heqa : a = ra := by simpa [hl] using ha.symm
              have heqb : b = rb := by simpa [hr] using hb.symm
              subst a
              subst b
              exact hp hab
          · apply Decidable.isFalse
            rintro ⟨a, b, ha, hb, hab, _⟩
            have heqa : a = ra := by simpa [hl] using ha.symm
            have heqb : b = rb := by simpa [hr] using hb.symm
            subst a
            subst b
            exact hc hab

/-- Pairwise disjointness is checked recursively rather than invoking
    noncomputable classical decidability of an arbitrary proposition. -/
private def checkPairwise :
    (es : List Link) → Decidable (es.Pairwise Link.Disjoint)
  | [] => .isTrue .nil
  | e :: es =>
      match checkAll (fun f : Link => Link.Disjoint e f)
            (fun f => by unfold Link.Disjoint; infer_instance) es, checkPairwise es with
      | .isTrue hhead, .isTrue htail =>
          .isTrue (.cons hhead htail)
      | .isFalse hnot, _ =>
          .isFalse (by
            intro hp
            cases hp with
            | cons hhead _ => exact hnot hhead)
      | .isTrue _, .isFalse hnot =>
          .isFalse (by
            intro hp
            cases hp with
            | cons _ htail => exact hnot htail)

/-- Computable decision, carrying a proof of each accepted input. -/
def decideValid (catalog : List (Star Symbol))
    (d : OccurrenceDiagram) : Decidable (Valid catalog d) := by
  letI : Decidable (CatalogWellFormed.ValidTemplates catalog d) :=
    checkAll (CatalogWellFormed.TemplateDefined catalog)
      (checkTemplate catalog) d.instances
  letI : Decidable (ScopedUnification.WellFormedLinks catalog d) :=
    checkAll (LinkWellFormed catalog d)
      (checkLink catalog d) d.wiring
  letI : Decidable (d.wiring.Pairwise Link.Disjoint) :=
    checkPairwise d.wiring
  letI : Decidable (∀ e ∈ d.wiring, e.left ≠ e.right) :=
    checkAll (fun e : Link => e.left ≠ e.right)
      (fun e => inferInstance) d.wiring
  letI : Decidable (OccurrenceLinearity.RayInjective d) := by
    unfold OccurrenceLinearity.RayInjective
    infer_instance
  letI : Decidable (OccurrenceInvariants.NoSelfLinks d) :=
    checkAll (fun e : Link =>
      e.left.occurrence ≠ e.right.occurrence)
      (fun e => inferInstance) d.wiring
  unfold Valid
  infer_instance

/-- This is precisely the premise used by the existing finite
    unification-to-stellar correctness theorem. -/
theorem valid_wellFormed (catalog : List (Star Symbol))
    (d : OccurrenceDiagram) (h : Valid catalog d) :
    ScopedUnification.WellFormedLinks catalog d :=
  h.2.1

end StellarValidation
end TranscendentalSyntax
