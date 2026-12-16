import TranscendentalSyntax.Composition.Hiding.SymmetricHide
import TranscendentalSyntax.Composition.Hiding.SymmetricEligibility

/-!
# Private normality

Hiding keeps obligations, but no remaining port is linkable on the
hidden selection. This is weaker than syntactic avoidance: a private
literal can remain if it is not complementary to an obligation.
In any normal object, enlarging a selection by normal symbols changes
neither selected matchings nor completion. We prove equality of the
acceptance predicates on the SAME presentations, without needing
expansion or comparing residual representatives.
-/

namespace TranscendentalSyntax

universe u v w z

namespace Symmetric.Object

variable {C : Type u} {Symbol : Type v}
variable (X : Object.{u, v, w, z} C Symbol)

/-- No declared port is eligible on the indicated selection. -/
def NormalOn (A : Symbol → Prop) : Prop :=
  ∀ c p (a : Literal Symbol), (X.item c p).label = .literal a →
    ¬ X.Linkable A a

/-- A context avoids a selection if it has no literal obligation on it. -/
def Avoids (A : Symbol → Prop) : Prop :=
  ∀ a : Literal Symbol, X.obligation (.literal a) → ¬ A a.symbol

theorem avoids_normalOn {A : Symbol → Prop} (h : X.Avoids A) :
    X.NormalOn A := by
  intro c p a ha hlink
  have ho := X.label_obligation c p
  rw [ha] at ho
  exact h a ho hlink.1

/-- Completion of the inner interaction forces every residual port
to be ineligible on the hidden selection. -/
theorem hide_normalOn (A : Symbol → Prop) : (X.hide A).NormalOn A := by
  intro D p a ha hlink
  change D.val.label p.val = .literal a at ha
  change X.Linkable A a at hlink
  obtain ⟨q, hq⟩ := D.property.complete p.val a ha hlink
  exact p.property q hq

theorem hide_avoids {A B : Symbol → Prop} (h : X.Avoids A) :
    (X.hide B).Avoids A := h

theorem hide_linkable_iff (A B : Symbol → Prop) (a : Literal Symbol) :
    (X.hide A).Linkable B a ↔ X.Linkable B a := Iff.rfl

end Symmetric.Object

namespace Symmetric.Presentation

variable {C : Type u} {Symbol : Type v}
variable {X : Object.{u, v, w, z} C Symbol} (D : Presentation X)

/-- A selected link always has an eligible label: the other endpoint
is itself a declared obligation. Thus it cannot use a normal symbol. -/
theorem selected_diff_iff (A B : Symbol → Prop) (hn : X.NormalOn A) :
    D.Selected B ↔ D.Selected (fun s => B s ∧ ¬ A s) := by
  constructor
  · intro h p q hpq
    obtain ⟨a, b, ha, hb, hB, hc⟩ := h p q hpq
    refine ⟨a, b, ha, hb, ⟨hB, ?_⟩, hc⟩
    intro hA
    have ho := X.label_obligation (D.family.template q.1) q.2
    change X.obligation (D.label q) at ho
    rw [hb] at ho
    exact hn (D.family.template p.1) p.2 a ha ⟨hA, b, ho, hc⟩
  · intro h p q hpq
    obtain ⟨a, b, ha, hb, hB, hc⟩ := h p q hpq
    exact ⟨a, b, ha, hb, hB.1, hc⟩

theorem complete_diff_iff (A B : Symbol → Prop) (hn : X.NormalOn A) :
    D.Complete B ↔ D.Complete (fun s => B s ∧ ¬ A s) := by
  constructor
  · intro h p a ha hlink
    exact h p a ha ⟨hlink.1.1, hlink.2⟩
  · intro h p a ha hlink
    have hnot : ¬ A a.symbol := by
      intro hA
      exact hn (D.family.template p.1) p.2 a ha ⟨hA, hlink.2⟩
    exact h p a ha ⟨⟨hlink.1, hnot⟩, hlink.2⟩

theorem accepted_diff_iff (A B : Symbol → Prop) (hn : X.NormalOn A) :
    D.Accepted B ↔ D.Accepted (fun s => B s ∧ ¬ A s) :=
  ⟨fun h => ⟨h.nonempty, h.connected, (D.selected_diff_iff A B hn).mp h.selected,
    h.solvable, (D.complete_diff_iff A B hn).mp h.complete⟩,
  fun h => ⟨h.nonempty, h.connected, (D.selected_diff_iff A B hn).mpr h.selected,
    h.solvable, (D.complete_diff_iff A B hn).mpr h.complete⟩⟩

/-- On a normal object the selection may be enlarged by normal symbols,
including when the original selection already overlaps them. -/
theorem accepted_union_normal_iff (A B : Symbol → Prop) (hn : X.NormalOn A) :
    D.Accepted (fun s => A s ∨ B s) ↔ D.Accepted B := by
  have he : (fun s => (A s ∨ B s) ∧ ¬ A s) =
      (fun s => B s ∧ ¬ A s) := by
    funext s
    apply propext
    constructor
    · rintro ⟨h | h, hn'⟩
      · exact (hn' h).elim
      · exact ⟨h, hn'⟩
    · exact fun h => ⟨Or.inr h.1, h.2⟩
  rw [D.accepted_diff_iff A (fun s => A s ∨ B s) hn, he]
  exact (D.accepted_diff_iff A B hn).symm

end Symmetric.Presentation

end TranscendentalSyntax
