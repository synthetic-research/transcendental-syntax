import TranscendentalSyntax.ScopedUnification
import TranscendentalSyntax.CatalogWellFormed
import TranscendentalSyntax.Connectivity
import TranscendentalSyntax.OccurrenceLinearity

/-!
# Checked input boundary for the restricted finite stellar fragment

We distinguish *local formation* (existing templates, resolvable and
dually-coloured link endpoints), *fragment restrictions* (ray injectivity
and links between distinct occurrences), and *source-inspired connected
formation* (the additional independent graph-connectedness judgment).
The finite equation solver operates on locally well-formed link systems:
its domain is broader than the connected source-diagram grammar.

The current fragment is neither defined to be source admissibility nor
proved equivalent to it. A decision procedure for connectedness in the
full published diagram category is not claimed here.
-/

namespace TranscendentalSyntax
namespace StellarValidation

variable {Symbol : Type}

private abbrev LinkCondition (catalog : List (Star Symbol))
    (d : OccurrenceDiagram) (edge : Link) : Prop :=
  ∃ ra rb,
    occurrenceRay catalog d edge.left = some ra ∧
    occurrenceRay catalog d edge.right = some rb ∧
    ra.color = rb.color ∧ ra.positive ≠ rb.positive

/-- Local source-inspired formation: all occurrences refer to defined
    templates, and each chosen link has valid dual endpoints.
    This is not the complete graph-homomorphism diagram formation rule
    of Eng–Seiller. -/
def LocalFormation (catalog : List (Star Symbol))
    (d : OccurrenceDiagram) : Prop :=
  CatalogWellFormed.ValidTemplates catalog d ∧
  ScopedUnification.WellFormedLinks catalog d

/-- Stronger restrictions of our current *operational fragment*;
    these are **not** incorporated into the meaning of local formation. -/
def FragmentAdmissible (d : OccurrenceDiagram) : Prop :=
  OccurrenceLinearity.RayInjective d ∧
  OccurrenceInvariants.NoSelfLinks d

/-- Current executable finite link-system domain. This does not
    assert connectedness or structural reachability. -/
def FiniteInput (catalog : List (Star Symbol))
    (d : OccurrenceDiagram) : Prop :=
  LocalFormation catalog d ∧ FragmentAdmissible d

/-- Connected formation is an independent additional mathematical
    judgment needed for comparison with source diagrams. It does not
    follow merely from successful finite link-system checking. -/
def ConnectedFormation (catalog : List (Star Symbol))
    (d : OccurrenceDiagram) : Prop :=
  LocalFormation catalog d ∧ OccurrenceGraph.Connected d

/-- A checked value whose formation and fragment hypotheses cannot
    silently be dropped at the semantic/execution boundary. -/
abbrev CheckedInput (catalog : List (Star Symbol)) :=
  { d : OccurrenceDiagram // FiniteInput catalog d }

theorem finiteInput_formation (catalog : List (Star Symbol))
    (d : OccurrenceDiagram) (h : FiniteInput catalog d) :
    LocalFormation catalog d := h.1

theorem finiteInput_wellFormed (catalog : List (Star Symbol))
    (d : OccurrenceDiagram) (h : FiniteInput catalog d) :
    ScopedUnification.WellFormedLinks catalog d := h.1.2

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
    Decidable (LinkCondition catalog d edge) := by
  unfold LinkCondition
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

/-- Separate decision procedures for local formation and for the
    additional operational-fragment restrictions. -/
def decideLocalFormation (catalog : List (Star Symbol))
    (d : OccurrenceDiagram) : Decidable (LocalFormation catalog d) := by
  letI : Decidable (CatalogWellFormed.ValidTemplates catalog d) :=
    checkAll (CatalogWellFormed.TemplateDefined catalog)
      (checkTemplate catalog) d.instances
  letI : Decidable (ScopedUnification.WellFormedLinks catalog d) :=
    checkAll (LinkCondition catalog d)
      (checkLink catalog d) d.wiring
  unfold LocalFormation
  infer_instance

def decideFragmentAdmissible (d : OccurrenceDiagram) :
    Decidable (FragmentAdmissible d) := by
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
  unfold FragmentAdmissible
  infer_instance

/-- Decidable, proof-carrying admission into the *finite link-system*
    interpreter. This is deliberately not named \`Valid\`: a disconnected
    system can be admitted for unification without being a source diagram. -/
def decideFiniteInput (catalog : List (Star Symbol))
    (d : OccurrenceDiagram) : Decidable (FiniteInput catalog d) := by
  letI : Decidable (LocalFormation catalog d) :=
    decideLocalFormation catalog d
  letI : Decidable (FragmentAdmissible d) :=
    decideFragmentAdmissible d
  unfold FiniteInput
  infer_instance

def checkInput (catalog : List (Star Symbol))
    (d : OccurrenceDiagram) :
    Option (CheckedInput catalog) :=
  match decideFiniteInput catalog d with
  | .isTrue h => some ⟨d, h⟩
  | .isFalse _ => none

/-- The checked input proposition is decidable. It is separate from the
    independent connectedness and structural-reachability judgments. -/
theorem checked_wellFormed (catalog : List (Star Symbol))
    (input : CheckedInput catalog) :
    ScopedUnification.WellFormedLinks catalog input.val :=
  finiteInput_wellFormed catalog input.val input.property

/-- Every compiled equation for a checked input has real ray endpoints.
    Hence the reflexive fallback branch of the legacy raw equation
    compiler is unreachable on accepted inputs. -/
theorem equationAt_checked (catalog : List (Star Symbol))
    (input : CheckedInput catalog) (edge : Link)
    (he : edge ∈ input.val.wiring) :
    ∃ ra rb,
      occurrenceRay catalog input.val edge.left = some ra ∧
      occurrenceRay catalog input.val edge.right = some rb ∧
      ScopedUnification.equationAt catalog input.val edge =
        (ScopedUnification.scopeTerm edge.left.occurrence ra.address,
         ScopedUnification.scopeTerm edge.right.occurrence rb.address) := by
  obtain ⟨ra, rb, hl, hr, _, _⟩ :=
    checked_wellFormed catalog input edge he
  refine ⟨ra, rb, hl, hr, ?_⟩
  simp [ScopedUnification.equationAt, hl, hr]

end StellarValidation
end TranscendentalSyntax
