import TranscendentalSyntax.Composition.Hiding.SymmetricSum
import TranscendentalSyntax.Composition.Hiding.SymmetricNormality

/-!
# Context avoidance and symmetric sums

A context avoiding A cannot contribute an obligation complementary to
an A-label: complementarity requires equal head symbols. Normality of
one summand therefore survives adding such a context. Normality of
both summands alone would NOT suffice, since cross-summand obligations
could create new eligibility.

These are structural lemmas, not the expansion equivalence.
-/

namespace TranscendentalSyntax

universe u u' v w w' z z'

namespace Symmetric.Object

variable {C : Type u} {D : Type u'} {Symbol : Type v}
variable (X : Object.{u, v, w, z} C Symbol)
variable (Y : Object.{u', v, w', z'} D Symbol)

theorem sum_linkable_iff (A : Symbol → Prop) (a : Literal Symbol) :
    (X.sum Y).Linkable A a ↔ X.Linkable A a ∨ Y.Linkable A a := by
  constructor
  · rintro ⟨hA, b, hb, hc⟩
    rcases hb with hx | hy
    · exact Or.inl ⟨hA, b, hx, hc⟩
    · exact Or.inr ⟨hA, b, hy, hc⟩
  · rintro (⟨hA, b, hx, hc⟩ | ⟨hA, b, hy, hc⟩)
    · exact ⟨hA, b, Or.inl hx, hc⟩
    · exact ⟨hA, b, Or.inr hy, hc⟩

/-- Avoidance rules out eligibility even for labels not declared
in the avoiding object. -/
theorem not_linkable_of_avoids {A : Symbol → Prop} (h : Y.Avoids A)
    (a : Literal Symbol) : ¬ Y.Linkable A a := by
  rintro ⟨hA, b, hb, hc⟩
  exact h b hb (hc.2.1 ▸ hA)

theorem sum_linkable_iff_of_avoids {A : Symbol → Prop} (h : Y.Avoids A)
    (a : Literal Symbol) :
    (X.sum Y).Linkable A a ↔ X.Linkable A a := by
  rw [X.sum_linkable_iff Y]
  exact ⟨fun he => he.elim id (fun hy => (not_linkable_of_avoids Y h a hy).elim),
    Or.inl⟩

theorem sum_avoids_iff (A : Symbol → Prop) :
    (X.sum Y).Avoids A ↔ X.Avoids A ∧ Y.Avoids A := by
  constructor
  · intro h
    exact ⟨fun a ha => h a (Or.inl ha), fun a ha => h a (Or.inr ha)⟩
  · rintro ⟨hx, hy⟩ a ha
    exact ha.elim (hx a) (hy a)

/-- Normality survives adding an avoiding context. -/
theorem sum_normalOn_of_avoids {A : Symbol → Prop}
    (hx : X.NormalOn A) (hy : Y.Avoids A) :
    (X.sum Y).NormalOn A := by
  intro c p a ha hl
  cases c with
  | inl c =>
    exact hx c p.down a ha ((X.sum_linkable_iff_of_avoids Y hy a).mp hl)
  | inr c =>
    have ho := Y.label_obligation c p.down
    change (Y.item c p.down).label = .literal a at ha
    rw [ha] at ho
    exact hy a ho hl.1

/-- The outer interaction cannot use private A-links when the context
avoids A. -/
theorem hide_sum_normalOn {A : Symbol → Prop} (hy : Y.Avoids A) :
    ((X.hide A).sum Y).NormalOn A :=
  (X.hide A).sum_normalOn_of_avoids Y (X.hide_normalOn A) hy

end Symmetric.Object

namespace Symmetric.Presentation

variable {C : Type u} {D : Type u'} {Symbol : Type v}
variable {X : Object.{u, v, w, z} C Symbol}
variable {Y : Object.{u', v, w', z'} D Symbol}

/-- In a staged presentation with an avoiding context, the private
part of the outer selection is redundant. -/
theorem staged_accepted_diff_iff (A B : Symbol → Prop) (h : Y.Avoids A)
    (E : Presentation ((X.hide A).sum Y)) :
    E.Accepted B ↔ E.Accepted (fun s => B s ∧ ¬ A s) :=
  E.accepted_diff_iff A B (X.hide_sum_normalOn Y h)

theorem staged_accepted_union_iff (A B : Symbol → Prop) (h : Y.Avoids A)
    (E : Presentation ((X.hide A).sum Y)) :
    E.Accepted (fun s => A s ∨ B s) ↔ E.Accepted B :=
  E.accepted_union_normal_iff A B (X.hide_sum_normalOn Y h)

end Symmetric.Presentation

end TranscendentalSyntax
