import TranscendentalSyntax.Composition.Hiding.SymmetricComparison
import TranscendentalSyntax.Composition.Hiding.SymmetricHide
import TranscendentalSyntax.Composition.Hiding.SymmetricNormality
import TranscendentalSyntax.Composition.Hiding.SymmetricContext

/-!
# Selection changes as decorated equivalences

Equal acceptance predicates induce a comparison of the actual hidden
objects. This is not just a bijection of execution classes: the map
changes only the proof of acceptance, is identity on matching arrows and
ports, and preserves residual decorations using principal-choice
independence. Normality supplies the first concrete applications.

No expansion or contraction of instances occurs here.
-/

namespace TranscendentalSyntax

universe u u' v w w' z z'

namespace Symmetric.Object

variable {C : Type u} {Symbol : Type v}
variable (X : Object.{u, v, w, z} C Symbol)

/-- Change the selection when both selections accept exactly the same
raw presentations. -/
noncomputable def reselect (A B : Symbol → Prop)
    (h : ∀ D : Presentation X, D.Accepted A ↔ D.Accepted B) :
    Comparison (X.hide A) (X.hide B) where
  functor := {
    obj := fun D => ⟨D.val, (h D.val).mp D.property⟩
    map := fun f => f
    map_id := fun _ => rfl
    map_comp := fun _ _ => rfl }
  port _ p := p
  port_injective _ _ _ he := he
  port_surjective _ q := ⟨q, rfl⟩
  naturality _ _ := rfl
  value_alpha := by
    intro D
    let E : Presentation.AcceptedTemplate X B := ⟨D.val, (h D.val).mp D.property⟩
    exact X.hide_value_alpha_of_principal A D (Presentation.principalSolution_principal E)
  label_alpha _ _ := Item.Alpha.refl _
  obligation_iff _ := Iff.rfl

theorem reselect_isEquivalence (A B : Symbol → Prop)
    (h : ∀ D : Presentation X, D.Accepted A ↔ D.Accepted B) :
    (X.reselect A B h).IsEquivalence := by
  refine ⟨?_, ?_, ?_⟩
  · intro D E f g he
    exact he
  · intro D E f
    exact ⟨f, rfl⟩
  · intro E
    exact ⟨⟨E.val, (h E.val).mpr E.property⟩, ⟨Presentation.Iso.refl E.val⟩⟩

/-- The extra normal symbols may be removed from a selection at the
level of decorated groupoids. -/
noncomputable def normalUnionComparison (A B : Symbol → Prop)
    (hn : X.NormalOn A) :
    Comparison (X.hide (fun s => A s ∨ B s)) (X.hide B) :=
  X.reselect (fun s => A s ∨ B s) B (fun D => D.accepted_union_normal_iff A B hn)

theorem normalUnionComparison_isEquivalence (A B : Symbol → Prop)
    (hn : X.NormalOn A) :
    (X.normalUnionComparison A B hn).IsEquivalence :=
  X.reselect_isEquivalence _ _ _

variable {D : Type u'}
variable (Y : Object.{u', v, w', z'} D Symbol)

/-- Selection change on an actual staged object with an avoiding context. -/
noncomputable def stagedUnionComparison (A B : Symbol → Prop) (h : Y.Avoids A) :
    Comparison (((X.hide A).sum Y).hide (fun s => A s ∨ B s))
      (((X.hide A).sum Y).hide B) :=
  ((X.hide A).sum Y).normalUnionComparison A B (X.hide_sum_normalOn Y h)

theorem stagedUnionComparison_isEquivalence (A B : Symbol → Prop)
    (h : Y.Avoids A) :
    (X.stagedUnionComparison Y A B h).IsEquivalence :=
  ((X.hide A).sum Y).normalUnionComparison_isEquivalence A B (X.hide_sum_normalOn Y h)

end Symmetric.Object

end TranscendentalSyntax
