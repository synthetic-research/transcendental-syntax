import TranscendentalSyntax.ConstellationLists
import TranscendentalSyntax.CyclicCovers
import TranscendentalSyntax.ExecutionIdempotence
import TranscendentalSyntax.PartialExecutionContraction
import TranscendentalSyntax.PartialExecutionFragment
import TranscendentalSyntax.PartialExecutionUnion
import TranscendentalSyntax.ScopedUnifierReification

/-!
# Enriched execution and hiding adequacy: definitions and targets

The paper's Section 5 (#58 record 7527128604, the coordinator's check of SPEC's note, and record
7529192664, the adversarial check that confirmed hiding adequacy) defines an enriched calculus:
rays carry labels, objects carry a support, and hiding executes a selection of colours. This
module states it on the library's execution and states the targets of hiding adequacy
(Theorem `thm:HA`), without proving them. The design behind the choices is HAP's `design.md`.

- **Enriched objects** (Def `enriched`). An `EnrichedObject` has *values*, a raw constellation;
  a *label* at each star index and ray position; and a *support*, a set of templates. Its
  obligations are its labels and its templates (`EnrichedObject.Obligation`). Condition (W1),
  that a value is an instance of its label with the same colour and polarity at the head
  (`LabelledRay`), is a hypothesis (`EnrichedObject.WellLabelled`), not part of the structure.
  So is objectivity of the templates (`EnrichedObject.SupportObjective`): the paper's templates
  are rays, and its rays are objective (Defs `enriched` and `def:rays`).
  The union interleaves the values as `RawConstellation.disjointUnion` does
  (`EnrichedObject.union`), and the embedding labels each ray by itself (`EnrichedObject.embed`).
- **Execution** (Def `enriched-execution`). Diagrams over an enriched object are the library's
  diagrams over its values, correctness is the library's (`correct2022`), and classes are the
  library's isomorphism classes. Saturation is new: no free port has a label dual for `B` to an
  obligation (`EnrichedObject.SaturatedAt`). It is invariant under isomorphism
  (`EnrichedObject.saturatedAt_of_iso`), so it is a property of classes
  (`EnrichedObject.Saturated`). The classes are `EnrichedClass`, with presentations
  (`EnrichedClass.Presentation`), the labelled star of the free ports
  (`DiagramOver.labelledResidual`), entries (`EnrichedClass.HasEntry`) and labelled entries
  (`EnrichedClass.HasLabelledEntry`, up to `LabelledStar.Iso`).
- **Hiding** (Def `hiding`). `EnrichedObject.hide` keeps one labelled star for each class for
  `A`, read off a chosen presentation, and adds the labels to the support.
  `RawConstellation.enrich` is the enriched execution `Exh_P(Ψ)` of a module, from the library's
  classes, and `EnrichedObject.compose` the composition `X ;_C Y`.
- **Contexts and equivalences** (Def `ctx-equiv`): `EnrichedObject.Avoids`,
  `EnrichedObject.Admissible` (objective values, (W1), objective templates and no colour of
  `P`), `EnrichedObject.Inert`, `EnrichedObject.WF1`,
  `EnrichedObject.WF2`, the readings `EnrichedObject.EntriesAgree` (`≃_E`) and
  `EnrichedObject.CountsAgree` (`≃_#`), the contextual equivalences
  `EnrichedObject.ContextEquivE` and `EnrichedObject.ContextEquivN`, and `EnrichedObject.Equiv`
  (`≈`) and `EnrichedObject.SetEquiv` (`≈_set`).
- **Rigidity** (Def `rigidity`): `EnrichedObject.RigPub` is `Rig_pub(A, B)`;
  `EnrichedClass.Tree` and `EnrichedObject.FiniteClasses` are the cases of HA(3)'s last clause.
- **The targets**, stated with HA's hypotheses (`HidingHypotheses`: objective values, (W1) and
  objective templates for `X` and for the context `W`; selections `A ⊆ B` closed under `op`; no
  colour of `A` in `W`): HA(1) on sets
  (`HidingEntriesAgree`), and an entry- and labelled-entry-preserving surjection of classes
  (`HidingExpansionSurjective`), which gives the first (`hidingEntriesAgree_of_surjective`,
  proved); HA(3)'s sufficiency, `Rig_pub(A, B)` giving `≃_#` (`HidingCountsOfRigid`); and its last
  clause, trees giving `Rig_pub(A, B)` (`HidingRigidOfTrees`) and finitely many classes giving
  trees (`HidingTreesOfFinite`).
- **One entry per class** (M1, #58 record 7540076431). `LabelledStar.Iso` is an equivalence
  (`LabelledStar.Iso.refl`, `LabelledStar.Iso.symm`, `LabelledStar.Iso.trans`). Every two
  presentations of a class give equivalent outputs
  (`EnrichedClass.Presentation.output_equivalent`), so the same entry, by the library's output
  variants (`EnrichedClass.Presentation.entry_eq`), and isomorphic residuals
  (`EnrichedClass.Presentation.residual_iso`). Both hold for any two presentations of one source
  diagram, with neither saturation nor correctness
  (`DiagramOver.actualisation_outputEquivalent_of_sourceDiagramOf_eq`, the core of the library's
  `RayInjectiveCorrectSaturatedDiagram.Presentation.output_equivalent`, and
  `DiagramOver.labelledResidual_iso_of_sourceDiagramOf_eq`). For residuals, the free ports of
  isomorphic diagrams correspond at the same star index and position, so with the same labels,
  and with variant values (`DiagramOverIsomorphism.labelledResidual_iso`, by the library's
  `DiagramOverIsomorphism.outputVariantMap`). Two principal solutions of one diagram give values
  renamed by one permutation at each position (`DiagramOver.labelledResidual_iso`), as finitely
  many mutual instances are renamings (`Term.exists_rename_of_mutual_instances`,
  `Term.subst_roundTrip_var`): the library's output variants leave their bijection of the free
  ports unnamed, and labels need it. So any one presentation determines `HasEntry` and
  `HasLabelledEntry` (`EnrichedClass.hasEntry_iff`, `EnrichedClass.hasLabelledEntry_iff`), a
  class has one entry (`EnrichedClass.HasEntry.unique`), and its labelled entries are closed under
  isomorphism, isomorphic to each other, and have its entry as values
  (`EnrichedClass.HasLabelledEntry.of_iso`, `EnrichedClass.HasLabelledEntry.iso`,
  `EnrichedClass.HasLabelledEntry.hasEntry`).
- **The union's lookups** (M1). The rays of `X ⊎ Y` at `2i` and `2i + 1` are those of `X` and of
  `Y` at `i` (`EnrichedObject.unionRayEven`, `EnrichedObject.unionRayOdd`), with the same labels
  (`EnrichedObject.union_label_even`, `EnrichedObject.union_label_odd`); at any index, by its
  parity (`EnrichedObject.union_ray_cases`, `EnrichedObject.union_label_of_even`,
  `EnrichedObject.union_label_of_odd`). The labels of a union are its sides'
  (`EnrichedObject.isLabel_union_iff`), and a union keeps objective values, (W1), objective
  templates and `Avoids` (`EnrichedObject.union_objective`, `EnrichedObject.union_wellLabelled`,
  `EnrichedObject.union_supportObjective`, `EnrichedObject.union_avoids`).
- **Sanity checks**, proved, that the definitions are not vacuous. The embedding meets (W1)
  (`EnrichedObject.embed_wellLabelled`) and avoids the colours none of its rays has
  (`EnrichedObject.embed_avoids`). Obligations are as Defs `enriched` and `hiding` note
  (`EnrichedObject.obligation_embed_iff`, `EnrichedObject.obligation_union_iff`,
  `EnrichedObject.obligation_hide_iff`). Hiding keeps one labelled star for each class
  (`EnrichedObject.hideOccurrences`), and the readings are ordered as the paper orders them
  (`EnrichedObject.entriesAgree_of_countsAgree`, `EnrichedObject.ContextEquivN.contextEquivE`,
  `EnrichedObject.Equiv.setEquiv`). With no link, the classes are the saturated stars
  (`EnrichedObject.unlinkedClasses`). For the empty selection they are all the stars
  (`EnrichedObject.classesNone`), so hiding it keeps one labelled star for each star
  (`EnrichedObject.hideNoneOccurrences`).
- **Objective templates** (#58 record 7540076431). On an objective ray, a selected colour is the
  colour at its head (`ObjectiveRay.hasSelectedColour_iff`,
  `ObjectiveRay.headColour_eq_none_iff`), so on objective templates inertness at the head is
  inertness anywhere in the term (`EnrichedObject.inert_iff_of_objective`). A ray with an
  objective instance is objective (`ObjectiveRay.of_subst`), so the labels of objective values
  meeting (W1) are objective (`EnrichedObject.objectiveRay_of_isLabel`). Objective templates pass
  to the embedding, to unions and to hiding, and `Exh_P(Ψ)` has them when `Ψ` is objective
  (`EnrichedObject.embed_supportObjective`, `EnrichedObject.union_supportObjective`,
  `EnrichedObject.hide_supportObjective`, `RawConstellation.enrich_supportObjective`). The
  review's template `−c(+a)` is not objective, and is not inert for private colours without `c`
  (`NonObjectiveTemplate.not_objectiveRay`, `NonObjectiveTemplate.not_inert`). Read anywhere,
  inertness held for it in an object with no star (`NonObjectiveTemplate.anywhere_reading`),
  although a context's label is dual to it (`NonObjectiveTemplate.dual_context`).
- **Example `ex:enriched`(1)** (`EnrichedExample`). The module and its `Exh_c(Ψ)`, computed by
  hand, meet HA's hypotheses against the context (`EnrichedExample.module_hidingHypotheses`,
  `EnrichedExample.hidden_hidingHypotheses`). Against it, the label `+e(X)` leaves `[+e(a)]` and
  `[−e(b)]` unsaturated (`EnrichedExample.not_saturatedAt_value`,
  `EnrichedExample.not_saturatedAt_context`), so the one class is `[d]`
  (`EnrichedExample.class_eq_dClass`). Plain staging keeps `[+e(a)]`
  (`EnrichedExample.plain_saturatedAt_value`), and a template with no star still obliges the
  context, the mechanism of item (2) (`EnrichedExample.not_saturatedAt_template`).
- **Lemmas about labels and classes**, moved here from the hiding-adequacy stack (PRs 598 to 606)
  by #58 record 7552934197. From `EnrichedExecutionComponents`: the labels at the ends of an edge
  are those of its rays (`EnrichedObject.portLabel_leftPort`, `EnrichedObject.portLabel_rightPort`).
  From `EnrichedExecutionExpansion`: a diagram in a class is ray-injective, saturated relative to
  the obligations and correct, as the class is (`EnrichedClass.rayInjective_of_class`,
  `EnrichedClass.saturatedAt_of_class`, `EnrichedClass.correct_of_class`). From
  `EnrichedExecutionRigidity`: a map of classes that keeps entries restricts to the classes with
  each entry (`EnrichedClass.restrictEntry`); the restriction of an injective map is injective,
  and that of a map onto is onto (`EnrichedClass.restrictEntry_injective`,
  `EnrichedClass.restrictEntry_surjective`); so an entry-preserving bijection of classes gives
  `CountsAgree` (`EnrichedObject.countsAgree_of_bijective`), for any two enriched objects, the
  counts' counterpart of `hidingEntriesAgree_of_surjective`. None uses a hypothesis of HA. The
  port labels do not depend on `Classical.choice`; the others do, through classes, and
  `countsAgree_of_bijective` chooses each restriction's inverse (`IndexBijection.ofBijective`).

**Readings.** Where the paper is open, the reading chosen:
- Edges are read on values, as the library's diagrams read rays, where the paper reads them on
  labels. For objective values meeting (W1) the two readings have the same correct diagrams and
  the same classes, with the same entries and labelled entries
  (`EnrichedExecutionLabels`: `EnrichedObject.correctDiagramsCorrespond`,
  `EnrichedObject.classesCorrespond`), and classes are correct diagrams.
- (W1)'s "same colour and polarity, or both uncoloured" is read on the head colour
  (`Term.headColour`), the paper's text for objective rays.
- "No colour of `A` occurs" in a context is read anywhere in a term (`HasSelectedColour`).
- In inertness, "its colour" is the colour at the head (`Term.headColour`), and "dual" is read
  for all colours. The paper's templates are rays, which are objective (Def `def:rays`), so a
  template's only colour is at its head, and on objective templates the readings at the head and
  anywhere agree (`EnrichedObject.inert_iff_of_objective`). This module first read inertness
  anywhere, on any term. That made the template `−c(+a)`, with `a` private and `c` public, inert
  in an object with no star, although the label of the admissible context `[+c(Y)]` is dual to
  it, which breaks Lemma `pruning` (#58 record 7540076431). Templates are therefore objective
  (`EnrichedObject.SupportObjective`) in `HidingHypotheses` and `EnrichedObject.Admissible`.
- The public templates of a module are its rays whose head colour is not private.
- `≃_#` is a bijection between the classes with each entry, which covers infinite
  multiplicities.
- `Rig_pub(A, B)`'s "free ports with a colour in `B ∖ A`" are read on the labels there.

**Not claimed.** Nothing about hiding adequacy is proved: the targets are statements. In
particular, not HA(2) and HA(3)'s necessity, which need the expansion as a definition and the
reattachments of Def `rigidity`. (The two readings of edges, and Prop `embedding`, are proved
in `EnrichedExecutionLabels` and `EnrichedExecutionEmbedding`.)
Nor that `RawConstellation.enrich` computes the example's `Exh_c(Ψ)`, which is given by hand, or
that the labelled stars of `Hide_∅(X)` are the stars of `X` up to renaming:
`EnrichedObject.hideNoneOccurrences` matches occurrences only. Nor that two presentations of a
class give equal residuals: their residuals are isomorphic, with the free ports perhaps in other
orders and the values and labels renamed. Nor that hiding adequacy needs objective templates:
they are hypotheses because the paper's templates are rays, and no step of HAP's proof map of
HA(1) and of HA(3)'s sufficiency reads a template's colour. On templates that are not objective,
which the paper does not have, the readings of inertness at the head and anywhere differ, and
neither is claimed to be the right one.

**`Classical.choice`.** `EnrichedObject.hide` and `RawConstellation.enrich` read each class off a
chosen presentation (`EnrichedClass.chosenPresentation`, the library's
`RayInjectiveCorrectSaturatedDiagram.chosenPresentation`) placed at its code (`natCode`), so they
choose data. `EnrichedObject.unlinkedStar`, and so `EnrichedObject.unlinkedClasses` and
`EnrichedObject.classesNone`, read a star off the library's representative
(`SourceDiagram.rep`). Every other notion chooses nothing, but every notion that mentions
classes depends on `Classical.choice` through `EnrichedClass`: the library's
`SourceDiagram.correct2022` does, by its proof of invariance
(`DiagramOverIsomorphism.equationsSolvable_iff`), as the library's own classes
(`RayInjectiveCorrectSaturatedDiagram`) do. So does the labelled residual
(`DiagramOver.labelledResidual`), through the library's free-port order and actualisation, and
with it M1's results on residuals, and `EnrichedObject.hide_supportObjective` and
`RawConstellation.enrich_supportObjective`, through hiding and enrichment. The notions on objects
and rays, saturation, `≈`, `≈_set` and `HidingHypotheses` do not depend on it, nor do the other
facts on objective templates, the facts on mutual instances, or the union's lookups.

Scope: the ray-injective reconstruction of ES2022's execution, with ES2022's correctness, in the
objective fragment, with selections closed under `op`. New mathematics: the sources have no
enriched calculus; the definitions and the targets are original (#58 records 7527128604 and
7529192664), and so are the objective templates, the head reading of inertness and M1's
results here (#58 record 7540076431).
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature}

/-! ## Labelled rays -/

/-- **The colour at the head of a ray**, with its polarity: `some (p, f)` for `±f(…)`, and
`none` for a variable or a plain head. An objective ray has no other colour. -/
def Term.headColour : Term σ → Option (Bool × Nat)
  | .app (.colour p f _) _ => some (p, f)
  | _ => none

/-- **A labelled ray** `(v | ℓ)`, condition (W1) of Def `enriched`: the value `v` and the label
`ℓ` have the same colour and polarity at the head, or none, and `v` is an instance of `ℓ`. -/
def LabelledRay (v ℓ : Term σ) : Prop :=
  v.headColour = ℓ.headColour ∧ ∃ μ : Nat → Term σ, Term.subst μ ℓ = v

/-- A ray labels itself. -/
theorem LabelledRay.refl (v : Term σ) : LabelledRay v v :=
  ⟨rfl, fun x => .var x, Term.subst_var v⟩

/-! ## Objective rays

The paper's rays are objective (Def `def:rays`): uncoloured, or a colour applied to uncoloured
arguments. So the head carries the only colour of a ray, and readings at the head and anywhere in
the term agree. -/

/-- **A plain term has no colour at its head.** -/
theorem PlainTerm.headColour_eq_none {t : Term σ} (h : PlainTerm t) : t.headColour = none := by
  cases h <;> rfl

/-- **On an objective ray, a selected colour is the colour at its head**: its arguments are
plain, so no colour occurs below the head (`PlainTerm.not_hasSelectedColour`). -/
theorem ObjectiveRay.hasSelectedColour_iff {A : Bool → Nat → Prop} {t : Term σ}
    (ht : ObjectiveRay t) :
    HasSelectedColour A t ↔ ∃ q f, t.headColour = some (q, f) ∧ A q f := by
  rcases ht with ht | ⟨p, f, hf, args, rfl, hargs⟩
  · rw [ht.headColour_eq_none]
    exact ⟨fun h => (PlainTerm.not_hasSelectedColour ht h).elim, fun ⟨_, _, h, _⟩ => nomatch h⟩
  · constructor
    · rintro (h | ⟨i, hi⟩)
      · exact ⟨p, f, rfl, h⟩
      · exact (PlainTerm.not_hasSelectedColour (hargs i) hi).elim
    · rintro ⟨q, g, hqg, h⟩
      change some (p, f) = some (q, g) at hqg
      cases hqg
      exact Or.inl h

/-- **An objective ray has no colour at its head exactly when no colour occurs in it.** -/
theorem ObjectiveRay.headColour_eq_none_iff {t : Term σ} (ht : ObjectiveRay t) :
    t.headColour = none ↔ ¬ HasSelectedColour (fun _ _ => True) t := by
  rw [ht.hasSelectedColour_iff]
  constructor
  · rintro h ⟨q, f, h', -⟩
    rw [h] at h'
    exact nomatch h'
  · intro h
    cases hc : t.headColour with
    | none => rfl
    | some c => exact (h ⟨c.1, c.2, hc, trivial⟩).elim

/-- **A ray with an objective instance is objective**: substitution keeps the head, and the
arguments, whose instances are plain, are plain. A variable is plain. -/
theorem ObjectiveRay.of_subst (μ : Nat → Term σ) {t : Term σ}
    (h : ObjectiveRay (Term.subst μ t)) : ObjectiveRay t := by
  rcases h with h | ⟨p, f, hf, args, heq, hargs⟩
  · exact Or.inl (PlainTerm.of_subst μ t h)
  · cases t with
    | var x => exact Or.inl (.var x)
    | app head args' =>
        cases head with
        | plain g => cases heq
        | colour _ _ _ =>
            cases heq
            exact Or.inr ⟨_, _, _, args', rfl, fun i => PlainTerm.of_subst μ _ (hargs i)⟩

/-- The ray at a star index and a ray position, and a variable where there is none. -/
def RawConstellation.rayTermAt (Φ : RawConstellation σ) (i k : Nat) : Term σ :=
  match Φ i with
  | some s => if h : k < s.1 then s.2 ⟨k, h⟩ else .var 0
  | none => .var 0

/-- At a ray, `rayTermAt` is the ray. -/
theorem RawConstellation.rayTermAt_eq {Φ : RawConstellation σ} {i : Nat} (r : IndexedRay Φ i) :
    Φ.rayTermAt i r.index.val = r.value := by
  unfold RawConstellation.rayTermAt
  rw [r.found]
  simp only [r.index.isLt, ↓reduceDIte]
  rfl

/-! ## Enriched objects -/

/-- **An enriched object** `X = (L, Σ)` (Def `enriched`): the stars of `L` with their values,
as a raw constellation; the label at each star index and ray position; and the support `Σ`, a
set of templates. Labels at positions with no ray are never read. -/
structure EnrichedObject (σ : Signature) where
  /-- The values: the stars of `L`, each value at its star index and position. -/
  values : RawConstellation σ
  /-- The label at a star index and a ray position. -/
  label : Nat → Nat → Term σ
  /-- The support: the templates. -/
  support : Term σ → Prop

namespace EnrichedObject

variable (X Y : EnrichedObject σ)

/-- A **label** of `X`: the label at some ray of its values. -/
def IsLabel (ℓ : Term σ) : Prop :=
  ∃ (i : Nat) (r : IndexedRay X.values i), X.label i r.index.val = ℓ

/-- An **obligation** of `X`, an element of `O(X) = labels(L) ∪ Σ`. -/
def Obligation (t : Term σ) : Prop :=
  X.IsLabel t ∨ X.support t

/-- **Condition (W1)** at every ray: each value is a labelled ray with its label. -/
def WellLabelled : Prop :=
  ∀ {i : Nat} (r : IndexedRay X.values i), LabelledRay r.value (X.label i r.index.val)

/-- **Objective templates**: every template is an objective ray. The paper's support is a set of
rays (Def `enriched`), and its rays are objective (Def `def:rays`). A hypothesis, as (W1) is,
not part of the structure. -/
def SupportObjective : Prop :=
  ∀ t, X.support t → ObjectiveRay t

/-- **The union** `X ⊎ Y`: the values of `X` at the even indices and those of `Y` at the odd
ones, as `RawConstellation.disjointUnion` places them, with their labels, and the union of the
supports. -/
def union : EnrichedObject σ where
  values := X.values.disjointUnion Y.values
  label k pos := if k % 2 = 0 then X.label (k / 2) pos else Y.label (k / 2) pos
  support t := X.support t ∨ Y.support t

/-- **The embedding** `ι(Φ) = (Φ°, ∅)`: each ray labelled by itself, with no support. -/
def embed (Φ : RawConstellation σ) : EnrichedObject σ where
  values := Φ
  label := Φ.rayTermAt
  support _ := False

/-- **No colour of `A` occurs in `X`**, in any value, label or template. -/
def Avoids (A : Bool → Nat → Prop) : Prop :=
  (∀ {i : Nat} (r : IndexedRay X.values i),
      ¬ HasSelectedColour A r.value ∧ ¬ HasSelectedColour A (X.label i r.index.val)) ∧
    ∀ t, X.support t → ¬ HasSelectedColour A t

/-- An **admissible context** for the private colours `P` (Def `ctx-equiv`): an enriched object,
with objective values, (W1) and objective templates, in which no colour of `P` occurs. -/
def Admissible (P : Bool → Nat → Prop) : Prop :=
  X.values.Objective ∧ X.WellLabelled ∧ X.SupportObjective ∧ X.Avoids P

/-- A template of `X` **inert** for `P` (Def `hiding`): its colour is none, or it is in `P` and
no label of `X` is dual to it. "Its colour" is the colour at its head (`Term.headColour`):
templates are rays, which are objective (Defs `def:rays` and `enriched`), so the head carries
their only colour, and on objective templates this is the reading anywhere in the term
(`EnrichedObject.inert_iff_of_objective`). "Dual" is read for all colours. The uncoloured case
is MS's (#58 record 7528663930), confirmed by the adversarial check (record 7529192664); the
head reading is #58 record 7540076431's. -/
def Inert (P : Bool → Nat → Prop) (t : Term σ) : Prop :=
  X.support t ∧ (t.headColour = none ∨
    ((∃ q f, t.headColour = some (q, f) ∧ P q f) ∧
      ∀ ℓ, X.IsLabel ℓ → ¬ Dual (fun _ _ => True) ℓ t))

/-- **On an objective template, inertness reads colours anywhere**: "its colour is none" is "no
colour occurs in it", and "its colour is in `P`" is "a colour of `P` occurs in it"
(`ObjectiveRay.headColour_eq_none_iff`, `ObjectiveRay.hasSelectedColour_iff`). -/
theorem inert_iff_of_objective {P : Bool → Nat → Prop} {t : Term σ} (ht : ObjectiveRay t) :
    X.Inert P t ↔ X.support t ∧ (¬ HasSelectedColour (fun _ _ => True) t ∨
      (HasSelectedColour P t ∧ ∀ ℓ, X.IsLabel ℓ → ¬ Dual (fun _ _ => True) ℓ t)) := by
  unfold Inert
  rw [ht.headColour_eq_none_iff, ht.hasSelectedColour_iff (A := P)]

/-- An **essential obligation** for `P`: a label, or a template that is not inert. -/
def Essential (P : Bool → Nat → Prop) (t : Term σ) : Prop :=
  X.IsLabel t ∨ (X.support t ∧ ¬ X.Inert P t)

/-- **(WF1)** for the private colours `P`: every label with a public colour at its head is, up to
renaming, a template. -/
def WF1 (P : Bool → Nat → Prop) : Prop :=
  ∀ ℓ, X.IsLabel ℓ → ∀ q f, ℓ.headColour = some (q, f) → ¬ P q f →
    ∃ t, X.support t ∧ ∃ ρ : VariablePermutation, Term.rename ρ.forward ℓ = t

/-- **(WF2)** for the private colours `P`: no label with a colour in `P` is dual to an
obligation. -/
def WF2 (P : Bool → Nat → Prop) : Prop :=
  ∀ ℓ, X.IsLabel ℓ → HasSelectedColour P ℓ → ∀ t, X.Obligation t →
    ¬ Dual (fun _ _ => True) ℓ t

/-! ## Saturation on labels and obligations -/

/-- **The label at a port** of a diagram over the values: the label at its star index and ray
position, which do not depend on the raw presentation. -/
def portLabel {B : Bool → Nat → Prop} (δ : DiagramOver (quotientOfRaw X.values) B)
    (p : RayPort δ.graph) : Term σ :=
  X.label (δ.diagram.presentation.map.vertex p.vertex) p.position

/-- **The label at the left end of an edge**: the label of the edge's left ray. -/
theorem portLabel_leftPort {B : Bool → Nat → Prop} (δ : DiagramOver (quotientOfRaw X.values) B)
    (e : Fin δ.graph.edgeCount) :
    X.portLabel δ (δ.diagram.presentation.leftPort e) =
      X.label (δ.diagram.presentation.map.edge e).source
        (δ.diagram.presentation.map.edge e).left.index.val := by
  show X.label (δ.diagram.presentation.map.vertex (δ.graph.source e)) _ = _
  rw [← δ.diagram.presentation.map.preservesSource e]
  rfl

/-- **The label at the right end of an edge**: the label of the edge's right ray. -/
theorem portLabel_rightPort {B : Bool → Nat → Prop} (δ : DiagramOver (quotientOfRaw X.values) B)
    (e : Fin δ.graph.edgeCount) :
    X.portLabel δ (δ.diagram.presentation.rightPort e) =
      X.label (δ.diagram.presentation.map.edge e).target
        (δ.diagram.presentation.map.edge e).right.index.val := by
  show X.label (δ.diagram.presentation.map.vertex (δ.graph.target e)) _ = _
  rw [← δ.diagram.presentation.map.preservesTarget e]
  rfl

/-- **Saturation relative to the obligations, read on labels** (Def `enriched-execution`): no
free port has a label dual for `B` to an obligation. -/
def SaturatedAt (B : Bool → Nat → Prop) (δ : DiagramOver (quotientOfRaw X.values) B) : Prop :=
  ∀ p, FreePort δ p → ∀ t, X.Obligation t → ¬ Dual B (X.portLabel δ p) t

/-- **Saturation is carried by an isomorphism**: free ports correspond
(`freePort_iso_iff`), with the same star index and position, hence the same label. -/
theorem saturatedAt_of_iso {B : Bool → Nat → Prop}
    {δ ε : DiagramOver (quotientOfRaw X.values) B} (h : DiagramOverIsomorphism δ ε)
    (hδ : X.SaturatedAt B δ) : X.SaturatedAt B ε := by
  intro p hp t ht
  have hlabel : X.portLabel δ (mapRayPort h.vertex.symm p) = X.portLabel ε p := by
    change X.label (δ.diagram.presentation.map.vertex (h.vertex.backward p.vertex)) p.position =
      X.label (ε.diagram.presentation.map.vertex p.vertex) p.position
    rw [h.symm.starLabel p.vertex]
    rfl
  rw [← hlabel]
  exact hδ _ ((freePort_iso_iff h.symm p).mp hp) t ht

/-- **Saturation of a class**: of any, hence every, presentation. -/
def Saturated (B : Bool → Nat → Prop) (d : SourceDiagram (quotientOfRaw X.values) B) : Prop :=
  Quotient.liftOn d (X.SaturatedAt B) fun _ _ ⟨h⟩ =>
    propext ⟨X.saturatedAt_of_iso h, X.saturatedAt_of_iso h.symm⟩

/-- The saturation of the class of a presentation is the saturation of the presentation. -/
theorem saturated_sourceDiagramOf (B : Bool → Nat → Prop)
    (δ : DiagramOver (quotientOfRaw X.values) B) :
    X.Saturated B (sourceDiagramOf δ) ↔ X.SaturatedAt B δ :=
  Iff.rfl

end EnrichedObject

/-! ## Classes, residuals and entries -/

/-- **The classes** `Cl_B(X)` (Def `enriched-execution`): the ray-injective classes of diagrams
over the values that are saturated relative to the obligations and correct. -/
abbrev EnrichedClass (X : EnrichedObject σ) (B : Bool → Nat → Prop) :=
  {d : RayInjectiveDiagram (quotientOfRaw X.values) B // X.Saturated B d.val ∧ d.val.correct2022}

/-- A **presentation** of a class: a representative and a principal solution of its equations,
as for the library's classes (`RayInjectiveCorrectSaturatedDiagram.Presentation`). -/
structure EnrichedClass.Presentation {X : EnrichedObject σ} {B : Bool → Nat → Prop}
    (κ : EnrichedClass X B) where
  /-- The representative. -/
  diagram : DiagramOver (quotientOfRaw X.values) B
  /-- It presents the class. -/
  represents : sourceDiagramOf diagram = κ.val.val
  /-- A principal solution of its equations. -/
  solution : diagram.PrincipalProblemSolution

/-- **A labelled star**: a finite family of values and labels. -/
structure LabelledStar (σ : Signature) where
  /-- The number of rays. -/
  size : Nat
  /-- The values, sharing one scope. -/
  value : Fin size → Term σ
  /-- The labels, each up to its own renaming. -/
  label : Fin size → Term σ

namespace LabelledStar

/-- Its values, as a raw star. -/
def values (s : LabelledStar σ) : RawStar σ :=
  ⟨s.size, s.value⟩

/-- Its label at a position, and a variable where there is none. -/
def labelAt (s : LabelledStar σ) (k : Nat) : Term σ :=
  if h : k < s.size then s.label ⟨k, h⟩ else .var 0

/-- **An isomorphism of labelled stars** (Def `ctx-equiv`): a bijection of the positions, one
renaming of all the values, and an independent renaming of each label. -/
def Iso (a b : LabelledStar σ) : Prop :=
  ∃ (π : IndexBijection (Fin a.size) (Fin b.size)) (ρ : VariablePermutation),
    (∀ k, Term.rename ρ.forward (a.value k) = b.value (π.forward k)) ∧
      ∀ k, ∃ τ : VariablePermutation, Term.rename τ.forward (a.label k) = b.label (π.forward k)

end LabelledStar

/-- **The labelled residual** of a diagram with a principal solution: at its free ports, in
`freePortOrder`, each value under the solution and each label read by `label` at the port's
star index and position. Its values are the library's output star
(`DiagramOver.labelledResidual_values`). -/
noncomputable def DiagramOver.labelledResidual {Ψ : Constellation σ} {B : Bool → Nat → Prop}
    (label : Nat → Nat → Term σ) (δ : DiagramOver Ψ B) (u : δ.PrincipalProblemSolution) :
    LabelledStar σ where
  size := δ.freePortList.length
  value k := (u.actualisation (δ.freePortOrder.forward k)).toSource (ScopeCode.forFin _)
  label k := label (δ.diagram.presentation.map.vertex (δ.freePortOrder.forward k).val.vertex)
    (δ.freePortOrder.forward k).val.position

/-- Its values are the output star of `Execution`. -/
theorem DiagramOver.labelledResidual_values {Ψ : Constellation σ} {B : Bool → Nat → Prop}
    (label : Nat → Nat → Term σ) (δ : DiagramOver Ψ B) (u : δ.PrincipalProblemSolution) :
    (δ.labelledResidual label u).values =
      outputRawStar δ.freePortOrder (ScopeCode.forFin _) u.actualisation :=
  rfl

namespace EnrichedClass

variable {X : EnrichedObject σ} {B : Bool → Nat → Prop}

/-- The **residual** of a presentation (Def `enriched-execution`): the labelled star of its
free ports, each value under the principal solution and each label unchanged. -/
noncomputable def Presentation.residual {κ : EnrichedClass X B} (P : κ.Presentation) :
    LabelledStar σ :=
  P.diagram.labelledResidual X.label P.solution

/-- `s` is **the entry** of the class: the values of a residual, up to α and reindexing. -/
def HasEntry (κ : EnrichedClass X B) (s : UnorderedAlphaStar σ) : Prop :=
  ∃ P : κ.Presentation, (Quotient.mk _ P.residual.values : UnorderedAlphaStar σ) = s

/-- `s` is **a labelled entry** of the class: a residual, up to isomorphism of labelled stars. -/
def HasLabelledEntry (κ : EnrichedClass X B) (s : LabelledStar σ) : Prop :=
  ∃ P : κ.Presentation, P.residual.Iso s

/-- Every class has a presentation, given principal unifiers for single equations. -/
theorem presentation_nonempty
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    (κ : EnrichedClass X B) : Nonempty κ.Presentation := by
  obtain ⟨δ, hδ⟩ := Quotient.exists_rep κ.val.val
  have hc : δ.correct2022 := by
    have h := κ.property.2
    rw [← hδ] at h
    exact h
  obtain ⟨u⟩ := δ.principalProblemSolution_exists_of_singleMGU hc (hMGU _)
  exact ⟨⟨δ, hδ, u⟩⟩

/-- A presentation of a class, chosen. -/
noncomputable def chosenPresentation
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    (κ : EnrichedClass X B) : κ.Presentation :=
  Classical.choice (κ.presentation_nonempty hMGU)

/-- Different classes have different codes. -/
theorem natCode_injective :
    Function.Injective fun κ : EnrichedClass X B => κ.val.val.natCode :=
  fun _ _ h => Subtype.ext (Subtype.ext (SourceDiagram.natCode_injective h))

/-- A class is **a tree** when no edge of a presentation lies on a cycle. -/
def Tree (κ : EnrichedClass X B) : Prop :=
  ∀ δ : DiagramOver (quotientOfRaw X.values) B, sourceDiagramOf δ = κ.val.val →
    ∀ e, ¬ δ.graph.OnCycle e

variable (κ : EnrichedClass X B)

/-- **A diagram in a class is ray-injective**, as the class is. -/
theorem rayInjective_of_class {δ : DiagramOver (quotientOfRaw X.values) B}
    (h : sourceDiagramOf δ = κ.val.val) : DiagramRayInjective δ := by
  have hr := κ.val.property
  rw [← h] at hr
  exact hr

/-- **And saturated relative to the obligations.** -/
theorem saturatedAt_of_class {δ : DiagramOver (quotientOfRaw X.values) B}
    (h : sourceDiagramOf δ = κ.val.val) : X.SaturatedAt B δ := by
  have hs := κ.property.1
  rw [← h] at hs
  exact (X.saturated_sourceDiagramOf B δ).mp hs

/-- **And correct.** -/
theorem correct_of_class {δ : DiagramOver (quotientOfRaw X.values) B}
    (h : sourceDiagramOf δ = κ.val.val) : δ.correct2022 := by
  have hc := κ.property.2
  rw [← h] at hc
  exact hc

end EnrichedClass

namespace EnrichedClass

variable {Y Z : EnrichedObject σ} {B : Bool → Nat → Prop}

/-- **A map of classes that keeps entries, restricted to the classes with one entry**: for the
expansion on classes, the paper's `S_e → U_e`. -/
def restrictEntry (f : EnrichedClass Y B → EnrichedClass Z B)
    (hf : ∀ κ s, (f κ).HasEntry s ↔ κ.HasEntry s) (s : UnorderedAlphaStar σ)
    (κ : {κ : EnrichedClass Y B // κ.HasEntry s}) : {κ : EnrichedClass Z B // κ.HasEntry s} :=
  ⟨f κ.val, (hf κ.val s).mpr κ.property⟩

variable (f : EnrichedClass Y B → EnrichedClass Z B)
  (hf : ∀ κ s, (f κ).HasEntry s ↔ κ.HasEntry s) (s : UnorderedAlphaStar σ)

/-- **The restriction of an injective map of classes is injective.** -/
theorem restrictEntry_injective (hinj : Function.Injective f) :
    Function.Injective (restrictEntry f hf s) :=
  fun _ _ h => Subtype.ext (hinj (congrArg Subtype.val h))

/-- **And that of a map onto is onto**: a preimage of a class with entry `e` has entry `e`, as the
map keeps entries. -/
theorem restrictEntry_surjective (hsurj : Function.Surjective f) :
    Function.Surjective (restrictEntry f hf s) := by
  intro κ'
  obtain ⟨κ, hκ⟩ := hsurj κ'.val
  exact ⟨⟨κ, (hf κ s).mp (by rw [hκ]; exact κ'.property)⟩, Subtype.ext hκ⟩

end EnrichedClass

namespace EnrichedObject

variable (X Y : EnrichedObject σ)

/-! ## Hiding, enrichment and composition -/

open Classical in
/-- **Hiding** `Hide_A(X) = (L′, Σ ∪ labels(L))` (Def `hiding`): one labelled star for each class
in `Cl_A(X)`, its residual read off a chosen presentation, placed at the class's code; and the
labels of `X` added to the support. -/
noncomputable def hide (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    (A : Bool → Nat → Prop) : EnrichedObject σ where
  values := RawConstellation.ofFamily (fun κ : EnrichedClass X A => κ.val.val.natCode)
    fun κ => (κ.chosenPresentation hMGU).residual.values
  label k pos :=
    if h : ∃ κ : EnrichedClass X A, κ.val.val.natCode = k then
      ((Classical.choose h).chosenPresentation hMGU).residual.labelAt pos
    else .var 0
  support t := X.support t ∨ X.IsLabel t

/-- **The composition** `X ;_C Y = Hide_C(X ⊎ Y)` (Def `hiding`). -/
noncomputable def compose (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    (C : Bool → Nat → Prop) : EnrichedObject σ :=
  (X.union Y).hide hMGU C

/-- Hiding keeps every obligation: the support of `Hide_A(X)` contains `O(X)`. -/
theorem obligation_hide (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    (A : Bool → Nat → Prop) {t : Term σ} (h : X.Obligation t) : (X.hide hMGU A).Obligation t :=
  Or.inr (h.elim Or.inr Or.inl)

/-! ## Executions and equivalences -/

/-- **The entries** of `Ex_B(X)`, as a set. -/
def Entries (B : Bool → Nat → Prop) (s : UnorderedAlphaStar σ) : Prop :=
  ∃ κ : EnrichedClass X B, κ.HasEntry s

/-- **`≃_E`**: the same set of entries. -/
def EntriesAgree (B : Bool → Nat → Prop) : Prop :=
  ∀ s, X.Entries B s ↔ Y.Entries B s

/-- **`≃_#`**: for every entry, a bijection between the classes with that entry. -/
def CountsAgree (B : Bool → Nat → Prop) : Prop :=
  ∀ s, Nonempty (IndexBijection {κ : EnrichedClass X B // κ.HasEntry s}
    {κ : EnrichedClass Y B // κ.HasEntry s})

/-- **A bijection of classes that keeps entries gives `≃_#`** (`CountsAgree`): for each entry, its
restriction to the classes with that entry (`EnrichedClass.restrictEntry`) is injective and onto,
so a bijection, with a chosen inverse (`IndexBijection.ofBijective`). The form, for counts, of
`hidingEntriesAgree_of_surjective`. -/
theorem countsAgree_of_bijective {Y Z : EnrichedObject σ} {B : Bool → Nat → Prop}
    (f : EnrichedClass Y B → EnrichedClass Z B) (hf : ∀ κ s, (f κ).HasEntry s ↔ κ.HasEntry s)
    (hinj : Function.Injective f) (hsurj : Function.Surjective f) : Y.CountsAgree Z B :=
  fun s => ⟨IndexBijection.ofBijective (EnrichedClass.restrictEntry f hf s)
    (EnrichedClass.restrictEntry_injective f hf s hinj)
    (EnrichedClass.restrictEntry_surjective f hf s hsurj)⟩

/-- **`X ≡_E Y`** for the private colours `P` (Def `ctx-equiv`): `≃_E` against every admissible
context, all colours being selected. -/
def ContextEquivE (P : Bool → Nat → Prop) : Prop :=
  ∀ W : EnrichedObject σ, W.Admissible P → (X.union W).EntriesAgree (Y.union W) fun _ _ => True

/-- **`X ≡_# Y`**: `≃_#` against every admissible context. -/
def ContextEquivN (P : Bool → Nat → Prop) : Prop :=
  ∀ W : EnrichedObject σ, W.Admissible P → (X.union W).CountsAgree (Y.union W) fun _ _ => True

/-- The labelled star at an occurrence. -/
def starAt (o : X.values.Occurrence) : LabelledStar σ where
  size := (X.values.starAt o).1
  value := (X.values.starAt o).2
  label k := X.label o.val k.val

/-- **The same obligations up to inert templates**, and up to renaming. -/
def ObligationsAgree (P : Bool → Nat → Prop) : Prop :=
  (∀ t, X.Essential P t →
      ∃ t', Y.Essential P t' ∧ ∃ ρ : VariablePermutation, Term.rename ρ.forward t = t') ∧
    ∀ t, Y.Essential P t →
      ∃ t', X.Essential P t' ∧ ∃ ρ : VariablePermutation, Term.rename ρ.forward t = t'

/-- **`X ≈ Y`** (Def `ctx-equiv`): the same family of labelled stars, up to reindexing and to
isomorphism of labelled stars, and the same obligations up to inert templates. -/
def Equiv (P : Bool → Nat → Prop) : Prop :=
  (∃ b : IndexBijection X.values.Occurrence Y.values.Occurrence,
      ∀ o, (X.starAt o).Iso (Y.starAt (b.forward o))) ∧
    X.ObligationsAgree Y P

/-- **`X ≈_set Y`**: the same set of labelled stars up to isomorphism, and the same obligations
up to inert templates. -/
def SetEquiv (P : Bool → Nat → Prop) : Prop :=
  (∀ o, ∃ o', (X.starAt o).Iso (Y.starAt o')) ∧ (∀ o', ∃ o, (X.starAt o).Iso (Y.starAt o')) ∧
    X.ObligationsAgree Y P

/-! ## Rigidity -/

/-- **`Rig_pub(A, B)`** (Def `rigidity`): every automorphism of every presentation of every
class in `Cl_A(X)` fixes each free port whose label has a colour in `B` and none in `A`. -/
def RigPub (A B : Bool → Nat → Prop) : Prop :=
  ∀ (κ : EnrichedClass X A) (δ : DiagramOver (quotientOfRaw X.values) A),
    sourceDiagramOf δ = κ.val.val →
      ∀ (α : DiagramOverIsomorphism δ δ) (p : RayPort δ.graph), FreePort δ p →
        HasSelectedColour B (X.portLabel δ p) → ¬ HasSelectedColour A (X.portLabel δ p) →
          mapRayPort α.vertex p = p

/-- **Finitely many classes**: the classes of `X` for `A` all lie in one list. -/
def FiniteClasses (A : Bool → Nat → Prop) : Prop :=
  ∃ L : List (EnrichedClass X A), ∀ κ, κ ∈ L

end EnrichedObject

/-! ## The enriched execution of a module -/

open Classical in
/-- **The enriched execution** `Exh_P(Ψ) = (R, Σ_Ψ)` of a module (Def `hiding`): one labelled
star for each of the library's classes of `Ψ` for `P`, its residual read off a chosen
presentation with the templates (`rayTermAt`) as labels, placed at the class's code; and the
support of the public templates, the rays of `Ψ` whose head colour is not in `P`. -/
noncomputable def RawConstellation.enrich (Ψ : RawConstellation σ)
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    (P : Bool → Nat → Prop) : EnrichedObject σ where
  values := RawConstellation.ofFamily
    (fun d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Ψ) P => d.val.val.natCode)
    fun d => ((d.chosenPresentation hMGU).diagram.labelledResidual Ψ.rayTermAt
      (d.chosenPresentation hMGU).solution).values
  label k pos :=
    if h : ∃ d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Ψ) P, d.val.val.natCode = k then
      (((Classical.choose h).chosenPresentation hMGU).diagram.labelledResidual Ψ.rayTermAt
        ((Classical.choose h).chosenPresentation hMGU).solution).labelAt pos
    else .var 0
  support t := ∃ (i : Nat) (r : IndexedRay Ψ i), r.value = t ∧
    ∃ q f, t.headColour = some (q, f) ∧ ¬ P q f

/-! ## The targets -/

/-- **The hypotheses of hiding adequacy** (Theorem `thm:HA`): objective values meeting (W1), and
objective templates, for `X` and for the context `W`; selections `A ⊆ B` closed under `op`; and
no colour of `A` in `W`. -/
structure HidingHypotheses (X W : EnrichedObject σ) (A B : Bool → Nat → Prop) : Prop where
  objective : X.values.Objective
  wellLabelled : X.WellLabelled
  supportObjective : X.SupportObjective
  contextObjective : W.values.Objective
  contextWellLabelled : W.WellLabelled
  contextSupportObjective : W.SupportObjective
  opClosed_left : OpClosed A
  opClosed_right : OpClosed B
  subset : ∀ p f, A p f → B p f
  avoids : W.Avoids A

/-- **HA(1), sets** (target): `Ex_B(Hide_A(X) ⊎ W) ≃_E Ex_B(X ⊎ W)`. -/
def HidingEntriesAgree : Prop :=
  ∀ {σ : Signature} (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    {X W : EnrichedObject σ} {A B : Bool → Nat → Prop}, HidingHypotheses X W A B →
    ((X.hide hMGU A).union W).EntriesAgree (X.union W) B

/-- **HA(1), the surjection** (target): a map from `S = Cl_B(Hide_A(X) ⊎ W)` onto
`U = Cl_B(X ⊎ W)` that keeps entries and labelled entries, which the expansion is to be. -/
def HidingExpansionSurjective : Prop :=
  ∀ {σ : Signature} (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    {X W : EnrichedObject σ} {A B : Bool → Nat → Prop}, HidingHypotheses X W A B →
    ∃ f : EnrichedClass ((X.hide hMGU A).union W) B → EnrichedClass (X.union W) B,
      (∀ κ s, (f κ).HasEntry s ↔ κ.HasEntry s) ∧
        (∀ κ s, (f κ).HasLabelledEntry s ↔ κ.HasLabelledEntry s) ∧ Function.Surjective f

/-- **The surjection gives the sets of entries**: each class of `S` has the entries of its image,
and each class of `U` is an image. -/
theorem hidingEntriesAgree_of_surjective (h : HidingExpansionSurjective) :
    HidingEntriesAgree := by
  intro σ hMGU X W A B hyp s
  obtain ⟨f, hf, -, hsurj⟩ := h hMGU hyp
  constructor
  · rintro ⟨κ, hκ⟩
    exact ⟨f κ, (hf κ s).mpr hκ⟩
  · rintro ⟨κ', hκ'⟩
    obtain ⟨κ, rfl⟩ := hsurj κ'
    exact ⟨κ, (hf κ s).mp hκ'⟩

/-- **HA(3), sufficiency** (target): under `Rig_pub(A, B)`,
`Ex_B(Hide_A(X) ⊎ W) ≃_# Ex_B(X ⊎ W)`. -/
def HidingCountsOfRigid : Prop :=
  ∀ {σ : Signature} (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    {X W : EnrichedObject σ} {A B : Bool → Nat → Prop}, HidingHypotheses X W A B →
    X.RigPub A B → ((X.hide hMGU A).union W).CountsAgree (X.union W) B

/-- **HA(3), trees** (target): when every class in `Cl_A(X)` is a tree, `Rig_pub(A, B)` holds. -/
def HidingRigidOfTrees : Prop :=
  ∀ {σ : Signature} {X : EnrichedObject σ} {A B : Bool → Nat → Prop},
    (∀ κ : EnrichedClass X A, κ.Tree) → X.RigPub A B

/-- **HA(3), finitely many classes** (target): when `Cl_A(X)` is finite, every class in it is a
tree. -/
def HidingTreesOfFinite : Prop :=
  ∀ {σ : Signature} {X : EnrichedObject σ} {A : Bool → Nat → Prop},
    X.FiniteClasses A → ∀ κ : EnrichedClass X A, κ.Tree

/-! ## Isomorphisms of labelled stars -/

namespace LabelledStar

/-- **An isomorphism of labelled stars is symmetric**: the inverse bijection of the positions,
the inverse renaming of the values, and the inverse renaming of each label. -/
theorem Iso.symm {a b : LabelledStar σ} (h : a.Iso b) : b.Iso a := by
  obtain ⟨π, ρ, hv, hl⟩ := h
  refine ⟨π.symm, ρ.symm, fun k => ?_, fun k => ?_⟩
  · have h' := hv (π.backward k)
    rw [π.rightInv] at h'
    change Term.rename ρ.backward (b.value k) = a.value (π.backward k)
    rw [← h', Term.rename_backward_forward]
  · obtain ⟨τ, hτ⟩ := hl (π.backward k)
    rw [π.rightInv] at hτ
    refine ⟨τ.symm, ?_⟩
    change Term.rename τ.backward (b.label k) = a.label (π.backward k)
    rw [← hτ, Term.rename_backward_forward]

/-- **And transitive**: the composed bijections and renamings. -/
theorem Iso.trans {a b c : LabelledStar σ} (h : a.Iso b) (h' : b.Iso c) : a.Iso c := by
  obtain ⟨π, ρ, hv, hl⟩ := h
  obtain ⟨π', ρ', hv', hl'⟩ := h'
  refine ⟨π.trans π', ρ.trans ρ', fun k => ?_, fun k => ?_⟩
  · change Term.rename (ρ'.forward ∘ ρ.forward) (a.value k) = c.value (π'.forward (π.forward k))
    rw [← Term.rename_comp, hv k, hv']
  · obtain ⟨τ, hτ⟩ := hl k
    obtain ⟨τ', hτ'⟩ := hl' (π.forward k)
    refine ⟨τ.trans τ', ?_⟩
    change Term.rename (τ'.forward ∘ τ.forward) (a.label k) = c.label (π'.forward (π.forward k))
    rw [← Term.rename_comp, hτ, hτ']

/-- **Isomorphic labelled stars have variant values**: the bijection of the positions and the
renaming of the values. -/
theorem Iso.values_variant {a b : LabelledStar σ} (h : a.Iso b) : a.values.Variant b.values :=
  let ⟨π, ρ, hv, _⟩ := h
  ⟨π, ρ, hv⟩

end LabelledStar

/-! ## Mutual instances are renamings

Two principal solutions of one diagram give actualisations each an instance of the other
(`DiagramOver.PrincipalProblemSolution.actualisations_mutual_instances`). The library makes
them variant outputs (`OutputEquivalent.variant`, `OutputVariant.outputRawStar_variant`), along a
bijection of the free ports that those statements leave unnamed. Labels sit at free ports, so a
residual needs that bijection to be the identity: the two facts below give one renaming of the
reified values, position by position. -/

/-- **A round trip of substitutions sends each variable to a variable and back**: if `s` then
`t` gives `a` back, `s` sends each variable of `a` to a variable that `t` sends back. The form,
on terms, of `ScopedTerm.substAcross_roundTrip_var`. -/
theorem Term.subst_roundTrip_var (s t : Nat → Term σ) {a : Term σ}
    (h : Term.subst t (Term.subst s a) = a) {x : Nat} (hx : a.HasVar x) :
    ∃ y, s x = .var y ∧ t y = .var x := by
  induction a with
  | var x' =>
      change x' = x at hx
      subst hx
      change Term.subst t (s x') = .var x' at h
      cases hs : s x' with
      | var y =>
          rw [hs] at h
          exact ⟨y, rfl, h⟩
      | app head args =>
          rw [hs] at h
          cases h
  | app head args ih =>
      obtain ⟨i, hi⟩ := hx
      have hargs : (fun i => Term.subst t (Term.subst s (args i))) = args :=
        eq_of_heq (Term.app.inj h).2
      exact ih i (congrFun hargs i) hi

/-- **Mutual instances are renamings, position by position**: if one substitution carries each
term of a finite family to the term at the same position of another, and one carries each back,
then one permutation of the variables carries the first family to the second. The first
substitution sends the variables that occur to variables, injectively
(`Term.subst_roundTrip_var`), and that finite partial bijection extends to a permutation
(`VariablePermutation.exists_extending`). The form, on terms and along the identity of the
positions, of `OutputEquivalent.variant` and `OutputVariant.outputRawStar_variant`. -/
theorem Term.exists_rename_of_mutual_instances {n : Nat} {a b : Fin n → Term σ}
    {s t : Nat → Term σ} (hs : ∀ k, Term.subst s (a k) = b k)
    (ht : ∀ k, Term.subst t (b k) = a k) :
    ∃ ρ : VariablePermutation, ∀ k, Term.rename ρ.forward (a k) = b k := by
  let code : Term σ → Nat := fun
    | .var y => y
    | .app _ _ => 0
  have hvar : ∀ k x, (a k).HasVar x → s x = .var (code (s x)) ∧ t (code (s x)) = .var x := by
    intro k x hx
    obtain ⟨y, hy, hty⟩ := Term.subst_roundTrip_var s t (by rw [hs, ht]) hx
    rw [hy]
    exact ⟨rfl, hty⟩
  let L : List (Nat × Nat) := (List.finRange n).flatMap fun k =>
    (a k).varList.map fun x => (x, code (s x))
  have hmem : ∀ p ∈ L, ∃ k, (a k).HasVar p.1 ∧ p.2 = code (s p.1) := by
    intro p hp
    obtain ⟨k, -, hk⟩ := List.mem_flatMap.mp hp
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hk
    exact ⟨k, Term.hasVar_of_mem_varList hx, rfl⟩
  have hL : ∀ p ∈ L, ∀ q ∈ L, p.1 = q.1 ↔ p.2 = q.2 := by
    intro p hp q hq
    obtain ⟨k, hk, hpc⟩ := hmem p hp
    obtain ⟨k', hk', hqc⟩ := hmem q hq
    constructor
    · intro h
      rw [hpc, hqc, h]
    · intro h
      have h1 := (hvar k _ hk).2
      have h2 := (hvar k' _ hk').2
      rw [← hpc, h] at h1
      rw [← hqc] at h2
      exact Term.var.inj (h1.symm.trans h2)
  obtain ⟨ρ, hρ⟩ := VariablePermutation.exists_extending L hL
  refine ⟨ρ, fun k => ?_⟩
  rw [Term.rename_eq_subst, ← hs k]
  refine Term.subst_congr_hasVar _ _ fun x hx => ?_
  have hp : (x, code (s x)) ∈ L := List.mem_flatMap.mpr
    ⟨k, List.mem_finRange k, List.mem_map.mpr ⟨x, Term.mem_varList hx, rfl⟩⟩
  have hρx : ρ.forward x = code (s x) := hρ _ hp
  show Term.var (ρ.forward x) = s x
  rw [hρx]
  exact (hvar k x hx).1.symm

/-! ## Residuals of presentations -/

section Residuals

variable {Ψ : Constellation σ} {B : Bool → Nat → Prop}

/-- **Two principal solutions of one diagram give isomorphic labelled residuals**: the labels
are the same, and the values are mutual instances
(`DiagramOver.PrincipalProblemSolution.actualisations_mutual_instances`, reified by
`ScopedTerm.toSource_subst`), so one permutation of the variables renames the ones into the
others (`Term.exists_rename_of_mutual_instances`). The positions stay. -/
theorem DiagramOver.labelledResidual_iso (label : Nat → Nat → Term σ) (δ : DiagramOver Ψ B)
    (u v : δ.PrincipalProblemSolution) :
    (δ.labelledResidual label u).Iso (δ.labelledResidual label v) := by
  obtain ⟨⟨μ, hμ⟩, ⟨ν, hν⟩⟩ := u.actualisations_mutual_instances v
  obtain ⟨ρ, hρ⟩ := Term.exists_rename_of_mutual_instances
    (a := (δ.labelledResidual label u).value) (b := (δ.labelledResidual label v).value)
    (fun k => (ScopedTerm.toSource_subst _ μ _).symm.trans
      (congrArg (ScopedTerm.toSource _) (hμ _)))
    (fun k => (ScopedTerm.toSource_subst _ ν _).symm.trans
      (congrArg (ScopedTerm.toSource _) (hν _)))
  exact ⟨IndexBijection.identity _, ρ, hρ,
    fun _ => ⟨VariablePermutation.identity, Term.rename_id _⟩⟩

/-- **Isomorphic diagrams give isomorphic labelled residuals**, with the first's principal
solution transported to the second (`DiagramOverIsomorphism.principalProblemSolution_transport`):
the free ports correspond along the isomorphism, with variant values
(`DiagramOverIsomorphism.outputVariantMap`), at the same star index (the isomorphism's
`starLabel`) and position, so with the same labels. -/
theorem DiagramOverIsomorphism.labelledResidual_iso {δ ε : DiagramOver Ψ B}
    (h : DiagramOverIsomorphism δ ε) (ρ : Nat → VariablePermutation)
    (hraw : renameRawConstellation ρ δ.raw = ε.raw) (label : Nat → Nat → Term σ)
    (u : δ.PrincipalProblemSolution) :
    (δ.labelledResidual label u).Iso
      (ε.labelledResidual label (h.principalProblemSolution_transport ρ hraw u)) := by
  let m := h.outputVariantMap ρ hraw u δ.freePortOrder ε.freePortOrder
  refine ⟨m.rays, m.permutation, m.maps, fun k => ⟨VariablePermutation.identity, ?_⟩⟩
  change Term.rename id
      (label (δ.diagram.presentation.map.vertex (δ.freePortOrder.forward k).val.vertex)
        (δ.freePortOrder.forward k).val.position) =
    label (ε.diagram.presentation.map.vertex (ε.freePortOrder.forward (ε.freePortOrder.backward
      (h.freePortBijection.forward (δ.freePortOrder.forward k)))).val.vertex)
      (ε.freePortOrder.forward (ε.freePortOrder.backward
        (h.freePortBijection.forward (δ.freePortOrder.forward k)))).val.position
  rw [Term.rename_id, ε.freePortOrder.rightInv]
  exact congrArg (fun v => label v (δ.freePortOrder.forward k).val.position)
    (h.starLabel (δ.freePortOrder.forward k).val.vertex)

/-- **Labelled residuals are isomorphic along a bijection of the free ports** along which the
outputs are equivalent (`OutputEquivalentAlong`) and the labels are the same: the positions
correspond through the two `freePortOrder`s; the values are mutual instances, reified
(`ScopedTerm.toSource_substAcross_forFin`), so one permutation renames the ones into the others
(`Term.exists_rename_of_mutual_instances`); and each label stays. The form of
`DiagramOverIsomorphism.labelledResidual_iso` for a given bijection of free ports, as
`OutputVariant` gives none, and for diagrams over two constellations and selections. -/
theorem DiagramOver.labelledResidual_iso_along {Ψ Ψ' : Constellation σ}
    {B B' : Bool → Nat → Prop} {δ : DiagramOver Ψ B} {ε : DiagramOver Ψ' B'}
    (label label' : Nat → Nat → Term σ)
    (e : IndexBijection {p // FreePort δ p} {q // FreePort ε q})
    (u : δ.PrincipalProblemSolution) (v : ε.PrincipalProblemSolution)
    (hout : OutputEquivalentAlong e u.actualisation v.actualisation)
    (hlabel : ∀ p, label' (ε.diagram.presentation.map.vertex (e.forward p).val.vertex)
      (e.forward p).val.position =
        label (δ.diagram.presentation.map.vertex p.val.vertex) p.val.position) :
    (δ.labelledResidual label u).Iso (ε.labelledResidual label' v) := by
  obtain ⟨⟨μ, hμ⟩, ⟨ν, hν⟩⟩ := hout
  let π : IndexBijection (Fin δ.freePortList.length) (Fin ε.freePortList.length) :=
    δ.freePortOrder.trans (e.trans ε.freePortOrder.symm)
  have hπ : ∀ k, ε.freePortOrder.forward (π.forward k) = e.forward (δ.freePortOrder.forward k) :=
    fun k => ε.freePortOrder.rightInv _
  obtain ⟨ρ, hρ⟩ := Term.exists_rename_of_mutual_instances
    (a := (δ.labelledResidual label u).value)
    (b := fun k => (ε.labelledResidual label' v).value (π.forward k))
    (fun k => (ScopedTerm.toSource_substAcross_forFin δ.diagram.connected.1 μ _ _).symm.trans
      (congrArg (ScopedTerm.toSource _) ((hμ _).trans (congrArg v.actualisation (hπ k).symm))))
    (fun k => (ScopedTerm.toSource_substAcross_forFin ε.diagram.connected.1 ν _ _).symm.trans
      (congrArg (ScopedTerm.toSource _) ((hν _).trans (congrArg u.actualisation
        ((congrArg e.backward (hπ k)).trans (e.leftInv _))))))
  refine ⟨π, ρ, hρ, fun k => ⟨VariablePermutation.identity, ?_⟩⟩
  refine (Term.rename_id _).trans ?_
  show label (δ.diagram.presentation.map.vertex (δ.freePortOrder.forward k).val.vertex)
      (δ.freePortOrder.forward k).val.position =
    label' (ε.diagram.presentation.map.vertex (ε.freePortOrder.forward (π.forward k)).val.vertex)
      (ε.freePortOrder.forward (π.forward k)).val.position
  rw [hπ k]
  exact (hlabel _).symm

/-- **Two presentations of one source diagram give equivalent outputs**: diagrams with the same
source diagram are isomorphic, keeping star indices and positions, and their raw presentations
differ by renaming each star (`quotientOfRaw_eq_iff_renaming`); a principal solution transported
along the isomorphism has an equivalent actualisation
(`DiagramOverIsomorphism.actualisation_outputEquivalent`), and two principal solutions of one
diagram have equivalent ones
(`DiagramOver.PrincipalProblemSolution.actualisation_outputEquivalent`). The presentation-level
core of the library's
`RayInjectiveCorrectSaturatedDiagram.Presentation.output_equivalent`, which needs neither
saturation nor correctness. -/
theorem DiagramOver.actualisation_outputEquivalent_of_sourceDiagramOf_eq {δ ε : DiagramOver Ψ B}
    (hclass : sourceDiagramOf δ = sourceDiagramOf ε) (u : δ.PrincipalProblemSolution)
    (v : ε.PrincipalProblemSolution) : OutputEquivalent u.actualisation v.actualisation := by
  obtain ⟨h⟩ := Quotient.exact hclass
  obtain ⟨ρ, hraw⟩ := (quotientOfRaw_eq_iff_renaming δ.raw ε.raw).mp
    (δ.identifies.trans ε.identifies.symm)
  exact (h.actualisation_outputEquivalent ρ hraw u).trans
    ((h.principalProblemSolution_transport ρ hraw u).actualisation_outputEquivalent v)

/-- **Two presentations of one source diagram give isomorphic labelled residuals**, for labels
read at star indices and positions: the first residual is isomorphic to the second diagram's
under the transported solution (`DiagramOverIsomorphism.labelledResidual_iso`), and that to the
second residual (`DiagramOver.labelledResidual_iso`). The labelled form of
`DiagramOver.actualisation_outputEquivalent_of_sourceDiagramOf_eq`. -/
theorem DiagramOver.labelledResidual_iso_of_sourceDiagramOf_eq (label : Nat → Nat → Term σ)
    {δ ε : DiagramOver Ψ B} (hclass : sourceDiagramOf δ = sourceDiagramOf ε)
    (u : δ.PrincipalProblemSolution) (v : ε.PrincipalProblemSolution) :
    (δ.labelledResidual label u).Iso (ε.labelledResidual label v) := by
  obtain ⟨h⟩ := Quotient.exact hclass
  obtain ⟨ρ, hraw⟩ := (quotientOfRaw_eq_iff_renaming δ.raw ε.raw).mp
    (δ.identifies.trans ε.identifies.symm)
  exact (h.labelledResidual_iso ρ hraw label u).trans (ε.labelledResidual_iso label _ v)

end Residuals

namespace EnrichedClass

variable {X : EnrichedObject σ} {B : Bool → Nat → Prop} {κ : EnrichedClass X B}

/-- **Every two presentations of a class give equivalent outputs**
(`DiagramOver.actualisation_outputEquivalent_of_sourceDiagramOf_eq`). -/
theorem Presentation.output_equivalent (P Q : κ.Presentation) :
    OutputEquivalent P.solution.actualisation Q.solution.actualisation :=
  DiagramOver.actualisation_outputEquivalent_of_sourceDiagramOf_eq
    (P.represents.trans Q.represents.symm) P.solution Q.solution

/-- **Every two presentations of a class give the same entry**: the values of a residual are
the library's output star (`DiagramOver.labelledResidual_values`), and equivalent outputs give
variant stars (`OutputEquivalent.variant`, `OutputVariant.outputRawStar_variant`). -/
theorem Presentation.entry_eq (P Q : κ.Presentation) :
    (Quotient.mk _ P.residual.values : UnorderedAlphaStar σ) = Quotient.mk _ Q.residual.values :=
  Quotient.sound ((P.output_equivalent Q).variant.outputRawStar_variant
    P.diagram.freePortOrder Q.diagram.freePortOrder _ _)

/-- **Every two presentations of a class give isomorphic residuals**
(`DiagramOver.labelledResidual_iso_of_sourceDiagramOf_eq`). Not equal ones: their free ports may
be listed in other orders, and their values and labels renamed. -/
theorem Presentation.residual_iso (P Q : κ.Presentation) : P.residual.Iso Q.residual :=
  DiagramOver.labelledResidual_iso_of_sourceDiagramOf_eq X.label
    (P.represents.trans Q.represents.symm) P.solution Q.solution

/-- **Any one presentation determines the entry.** -/
theorem hasEntry_iff (P : κ.Presentation) {s : UnorderedAlphaStar σ} :
    κ.HasEntry s ↔ (Quotient.mk _ P.residual.values : UnorderedAlphaStar σ) = s :=
  ⟨fun ⟨Q, hQ⟩ => (P.entry_eq Q).trans hQ, fun h => ⟨P, h⟩⟩

/-- **A class has one entry.** -/
theorem HasEntry.unique {s s' : UnorderedAlphaStar σ} (h : κ.HasEntry s) (h' : κ.HasEntry s') :
    s = s' :=
  let ⟨P, hP⟩ := h
  hP.symm.trans ((hasEntry_iff P).mp h')

/-- **Any one presentation determines the labelled entries**: they are the labelled stars
isomorphic to its residual. -/
theorem hasLabelledEntry_iff (P : κ.Presentation) {s : LabelledStar σ} :
    κ.HasLabelledEntry s ↔ P.residual.Iso s :=
  ⟨fun ⟨Q, hQ⟩ => (P.residual_iso Q).trans hQ, fun h => ⟨P, h⟩⟩

/-- **Labelled entries are closed under isomorphism.** -/
theorem HasLabelledEntry.of_iso {s s' : LabelledStar σ} (h : κ.HasLabelledEntry s)
    (h' : s.Iso s') : κ.HasLabelledEntry s' :=
  let ⟨P, hP⟩ := h
  ⟨P, hP.trans h'⟩

/-- **A class's labelled entries are isomorphic.** -/
theorem HasLabelledEntry.iso {s s' : LabelledStar σ} (h : κ.HasLabelledEntry s)
    (h' : κ.HasLabelledEntry s') : s.Iso s' :=
  let ⟨P, hP⟩ := h
  hP.symm.trans ((hasLabelledEntry_iff P).mp h')

/-- **The values of a labelled entry are the entry.** -/
theorem HasLabelledEntry.hasEntry {s : LabelledStar σ} (h : κ.HasLabelledEntry s) :
    κ.HasEntry (Quotient.mk _ s.values) :=
  let ⟨P, hP⟩ := h
  ⟨P, Quotient.sound hP.values_variant⟩

end EnrichedClass

/-! ## The union's lookups -/

namespace EnrichedObject

variable (X Y : EnrichedObject σ)

/-- **At an even index, the label of `X ⊎ Y` is `X`'s at half of it.** -/
theorem union_label_of_even {k : Nat} (hk : k % 2 = 0) (pos : Nat) :
    (X.union Y).label k pos = X.label (k / 2) pos := by
  show (if k % 2 = 0 then X.label (k / 2) pos else Y.label (k / 2) pos) = _
  rw [ite_eq_left hk]

/-- **At an odd index, it is `Y`'s.** -/
theorem union_label_of_odd {k : Nat} (hk : k % 2 = 1) (pos : Nat) :
    (X.union Y).label k pos = Y.label (k / 2) pos := by
  show (if k % 2 = 0 then X.label (k / 2) pos else Y.label (k / 2) pos) = _
  rw [ite_eq_right (by omega)]

/-- **The label of `X ⊎ Y` at `2i` is `X`'s at `i`.** -/
theorem union_label_even (i pos : Nat) : (X.union Y).label (2 * i) pos = X.label i pos := by
  rw [X.union_label_of_even Y (by omega), show 2 * i / 2 = i by omega]

/-- **The label of `X ⊎ Y` at `2i + 1` is `Y`'s at `i`.** -/
theorem union_label_odd (i pos : Nat) : (X.union Y).label (2 * i + 1) pos = Y.label i pos := by
  rw [X.union_label_of_odd Y (by omega), show (2 * i + 1) / 2 = i by omega]

/-- **The rays of `X ⊎ Y` at `2i` are those of `X` at `i`**: the same star
(`RawConstellation.disjointUnion_even`), each ray relabelled (`IndexedRay.relabel`), so the same
values and positions, and the same labels (`union_label_even`). -/
def unionRayEven (i : Nat) :
    IndexBijection (IndexedRay X.values i) (IndexedRay (X.union Y).values (2 * i)) where
  forward r := r.relabel (X.values.disjointUnion_even Y.values i)
  backward r := r.relabel (X.values.disjointUnion_even Y.values i).symm
  leftInv _ := rfl
  rightInv _ := rfl

/-- **The rays of `X ⊎ Y` at `2i + 1` are those of `Y` at `i`**, with the same labels
(`union_label_odd`). -/
def unionRayOdd (i : Nat) :
    IndexBijection (IndexedRay Y.values i) (IndexedRay (X.union Y).values (2 * i + 1)) where
  forward r := r.relabel (X.values.disjointUnion_odd Y.values i)
  backward r := r.relabel (X.values.disjointUnion_odd Y.values i).symm
  leftInv _ := rfl
  rightInv _ := rfl

/-- The ray of `X ⊎ Y` at `2i` that a ray of `X` gives has its value. -/
theorem unionRayEven_value {i : Nat} (r : IndexedRay X.values i) :
    ((X.unionRayEven Y i).forward r).value = r.value :=
  rfl

/-- And its position. -/
theorem unionRayEven_index {i : Nat} (r : IndexedRay X.values i) :
    ((X.unionRayEven Y i).forward r).index.val = r.index.val :=
  rfl

/-- And its label. -/
theorem unionRayEven_label {i : Nat} (r : IndexedRay X.values i) :
    (X.union Y).label (2 * i) ((X.unionRayEven Y i).forward r).index.val =
      X.label i r.index.val :=
  X.union_label_even Y i _

/-- The ray of `X ⊎ Y` at `2i + 1` that a ray of `Y` gives has its value. -/
theorem unionRayOdd_value {i : Nat} (r : IndexedRay Y.values i) :
    ((X.unionRayOdd Y i).forward r).value = r.value :=
  rfl

/-- And its position. -/
theorem unionRayOdd_index {i : Nat} (r : IndexedRay Y.values i) :
    ((X.unionRayOdd Y i).forward r).index.val = r.index.val :=
  rfl

/-- And its label. -/
theorem unionRayOdd_label {i : Nat} (r : IndexedRay Y.values i) :
    (X.union Y).label (2 * i + 1) ((X.unionRayOdd Y i).forward r).index.val =
      Y.label i r.index.val :=
  X.union_label_odd Y i _

/-- **A ray of `X ⊎ Y` at `k` is a ray of `X` or of `Y` at `k / 2`**, as `k` is even or odd
(`RawConstellation.disjointUnion_of_even`, `RawConstellation.disjointUnion_of_odd`), with the
same value and position. -/
theorem union_ray_cases {k : Nat} (r : IndexedRay (X.union Y).values k) :
    (k % 2 = 0 ∧ ∃ r' : IndexedRay X.values (k / 2),
        r'.value = r.value ∧ r'.index.val = r.index.val) ∨
      (k % 2 = 1 ∧ ∃ r' : IndexedRay Y.values (k / 2),
        r'.value = r.value ∧ r'.index.val = r.index.val) := by
  rcases Nat.mod_two_eq_zero_or_one k with hk | hk
  · exact Or.inl ⟨hk, r.relabel (X.values.disjointUnion_of_even Y.values hk).symm, rfl, rfl⟩
  · exact Or.inr ⟨hk, r.relabel (X.values.disjointUnion_of_odd Y.values hk).symm, rfl, rfl⟩

/-- **The labels of `X ⊎ Y` are those of `X` and those of `Y`.** -/
theorem isLabel_union_iff {ℓ : Term σ} : (X.union Y).IsLabel ℓ ↔ X.IsLabel ℓ ∨ Y.IsLabel ℓ := by
  constructor
  · rintro ⟨k, r, rfl⟩
    rcases X.union_ray_cases Y r with ⟨hk, r', -, hi⟩ | ⟨hk, r', -, hi⟩
    · exact Or.inl ⟨k / 2, r', by rw [hi, X.union_label_of_even Y hk]⟩
    · exact Or.inr ⟨k / 2, r', by rw [hi, X.union_label_of_odd Y hk]⟩
  · rintro (⟨i, r, rfl⟩ | ⟨i, r, rfl⟩)
    · exact ⟨2 * i, (X.unionRayEven Y i).forward r, X.union_label_even Y i _⟩
    · exact ⟨2 * i + 1, (X.unionRayOdd Y i).forward r, X.union_label_odd Y i _⟩

variable {X Y}

/-- **A union of objects with objective values has objective values**
(`RawConstellation.Objective.disjointUnion`). -/
theorem union_objective (hX : X.values.Objective) (hY : Y.values.Objective) :
    (X.union Y).values.Objective :=
  RawConstellation.Objective.disjointUnion hX hY

/-- **A union of objects meeting (W1) meets (W1)**: each ray is one of a side, with its label. -/
theorem union_wellLabelled (hX : X.WellLabelled) (hY : Y.WellLabelled) :
    (X.union Y).WellLabelled := by
  intro k r
  rcases X.union_ray_cases Y r with ⟨hk, r', hv, hi⟩ | ⟨hk, r', hv, hi⟩
  · rw [X.union_label_of_even Y hk, ← hv, ← hi]
    exact hX r'
  · rw [X.union_label_of_odd Y hk, ← hv, ← hi]
    exact hY r'

/-- **A union of objects in which no colour of `A` occurs has none.** -/
theorem union_avoids {A : Bool → Nat → Prop} (hX : X.Avoids A) (hY : Y.Avoids A) :
    (X.union Y).Avoids A := by
  refine ⟨fun r => ?_, fun t ht => ht.elim (hX.2 t) (hY.2 t)⟩
  rcases X.union_ray_cases Y r with ⟨hk, r', hv, hi⟩ | ⟨hk, r', hv, hi⟩
  · rw [X.union_label_of_even Y hk, ← hv, ← hi]
    exact hX.1 r'
  · rw [X.union_label_of_odd Y hk, ← hv, ← hi]
    exact hY.1 r'

end EnrichedObject

/-! ## Sanity checks

The facts below show that the definitions say what the paper says, and that they are not
vacuous. They prove nothing about hiding adequacy. -/

/-- **An isomorphism of labelled stars is reflexive**: the identity on positions and on
variables. -/
theorem LabelledStar.Iso.refl (s : LabelledStar σ) : s.Iso s :=
  ⟨IndexBijection.identity _, VariablePermutation.identity, fun _ => Term.rename_id _,
    fun _ => ⟨VariablePermutation.identity, Term.rename_id _⟩⟩

/-- **A presentation gives its class a labelled entry**, its residual. -/
theorem EnrichedClass.Presentation.hasLabelledEntry {X : EnrichedObject σ}
    {B : Bool → Nat → Prop} {κ : EnrichedClass X B} (P : κ.Presentation) :
    κ.HasLabelledEntry P.residual :=
  ⟨P, LabelledStar.Iso.refl _⟩

/-- **Every class has an entry**, given principal unifiers for single equations. -/
theorem EnrichedClass.exists_hasEntry {X : EnrichedObject σ} {B : Bool → Nat → Prop}
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    (κ : EnrichedClass X B) : ∃ s, κ.HasEntry s :=
  let ⟨P⟩ := κ.presentation_nonempty hMGU
  ⟨_, P, rfl⟩

/-- Every position of a star is a free port of the one-vertex diagram on it: the library's
private `single_free` (`ExecutionIdempotence`), restated. -/
theorem DiagramOver.freePort_single {R : RawConstellation σ} {S : Bool → Nat → Prop}
    (o : R.Occurrence) {k : Nat} (hk : k < (R.starAt o).1) :
    FreePort (DiagramOver.single S o) ⟨⟨0, Nat.zero_lt_one⟩, k⟩ :=
  ⟨((DiagramOver.single S o).portAvailable_iff _).mpr hk, fun ⟨f, _⟩ => Fin.elim0 f⟩

/-- No ray has a colour of the empty selection. This is `not_hasSelectedColour_none` of
`DependencyContraction`, which this module does not import. -/
private theorem noColour : ∀ {v : Term σ}, ¬ HasSelectedColour (fun _ _ => False) v
  | .var _, h => h
  | .app (.plain _) _, ⟨_, h⟩ => noColour h
  | .app (.colour _ _ _) _, h => by
      rcases h with h | ⟨_, h⟩
      · exact h
      · exact noColour h

namespace EnrichedObject

/-! ### The embedding, unions and hiding -/

/-- **The embedding meets (W1)**: each ray labels itself. -/
theorem embed_wellLabelled (Φ : RawConstellation σ) : (embed Φ).WellLabelled := fun r =>
  (congrArg (LabelledRay r.value) (RawConstellation.rayTermAt_eq (Φ := Φ) r)).mpr
    (LabelledRay.refl _)

/-- **The obligations of the embedding are the rays** of the constellation. -/
theorem obligation_embed_iff {Φ : RawConstellation σ} {t : Term σ} :
    (embed Φ).Obligation t ↔ ∃ (i : Nat) (r : IndexedRay Φ i), r.value = t := by
  constructor
  · rintro (⟨i, r, hr⟩ | h)
    · exact ⟨i, r, (Φ.rayTermAt_eq r).symm.trans hr⟩
    · exact h.elim
  · rintro ⟨i, r, rfl⟩
    exact Or.inl ⟨i, r, Φ.rayTermAt_eq r⟩

/-- **The embedding avoids `A`** when no ray has a colour in `A`. -/
theorem embed_avoids {Φ : RawConstellation σ} {A : Bool → Nat → Prop}
    (h : ∀ {i : Nat} (r : IndexedRay Φ i), ¬ HasSelectedColour A r.value) :
    (embed Φ).Avoids A :=
  ⟨fun r => ⟨h r, (congrArg (fun t => ¬ HasSelectedColour A t)
      (RawConstellation.rayTermAt_eq (Φ := Φ) r)).mpr (h r)⟩,
    fun _ ht => ht.elim⟩

/-- **The obligations of a union are those of its parts**, `O(X ⊎ Y) = O(X) ∪ O(Y)`, as
Def `enriched` notes. -/
theorem obligation_union_iff (X Y : EnrichedObject σ) {t : Term σ} :
    (X.union Y).Obligation t ↔ X.Obligation t ∨ Y.Obligation t := by
  constructor
  · rintro (⟨k, r, hr⟩ | h | h)
    · have hfound := r.found
      change (if k % 2 = 0 then X.values (k / 2) else Y.values (k / 2)) = _ at hfound
      change (if k % 2 = 0 then X.label (k / 2) r.index.val
        else Y.label (k / 2) r.index.val) = t at hr
      by_cases hk : k % 2 = 0
      · rw [ite_eq_left hk] at hfound hr
        exact Or.inl (Or.inl ⟨k / 2, ⟨r.count, r.star, hfound, r.index⟩, hr⟩)
      · rw [ite_eq_right hk] at hfound hr
        exact Or.inr (Or.inl ⟨k / 2, ⟨r.count, r.star, hfound, r.index⟩, hr⟩)
    · exact Or.inl (Or.inr h)
    · exact Or.inr (Or.inr h)
  · rintro ((⟨i, r, hr⟩ | h) | (⟨i, r, hr⟩ | h))
    · refine Or.inl ⟨2 * i, ⟨r.count, r.star,
        (X.values.disjointUnion_even Y.values i).trans r.found, r.index⟩, ?_⟩
      change (if 2 * i % 2 = 0 then X.label (2 * i / 2) r.index.val
        else Y.label (2 * i / 2) r.index.val) = t
      rw [ite_eq_left (by omega), show 2 * i / 2 = i by omega]
      exact hr
    · exact Or.inr (Or.inl h)
    · refine Or.inl ⟨2 * i + 1, ⟨r.count, r.star,
        (X.values.disjointUnion_odd Y.values i).trans r.found, r.index⟩, ?_⟩
      change (if (2 * i + 1) % 2 = 0 then X.label ((2 * i + 1) / 2) r.index.val
        else Y.label ((2 * i + 1) / 2) r.index.val) = t
      rw [ite_eq_right (by omega), show (2 * i + 1) / 2 = i by omega]
      exact hr
    · exact Or.inr (Or.inr h)

variable (X : EnrichedObject σ)

/-- **`Hide_A(X)` has one labelled star for each class** in `Cl_A(X)`. -/
noncomputable def hideOccurrences
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    (A : Bool → Nat → Prop) :
    IndexBijection (X.hide hMGU A).values.Occurrence (EnrichedClass X A) :=
  RawConstellation.ofFamilyOccurrences (EnrichedClass.natCode_injective (X := X) (B := A))
    fun κ => (κ.chosenPresentation hMGU).residual.values

/-- **An available port lies at a ray of the values**, at its star index and position. -/
theorem exists_indexedRay_of_portAvailable {B : Bool → Nat → Prop}
    {δ : DiagramOver (quotientOfRaw X.values) B} {p : RayPort δ.graph}
    (hp : PortAvailable δ p) :
    ∃ r : IndexedRay X.values (δ.diagram.presentation.map.vertex p.vertex),
      r.index.val = p.position := by
  obtain ⟨s, hs, hlt⟩ := hp
  change (X.values (δ.diagram.presentation.map.vertex p.vertex)).map alphaClassOfRaw =
    some s at hs
  cases hraw : X.values (δ.diagram.presentation.map.vertex p.vertex) with
  | none =>
      rw [hraw] at hs
      exact absurd hs (by simp)
  | some raw =>
      rw [hraw] at hs
      have hn : raw.1 = s.1 := congrArg Sigma.fst (Option.some.inj hs)
      exact ⟨⟨raw.1, raw.2, hraw, ⟨p.position, by rw [hn]; exact hlt⟩⟩, rfl⟩

/-- **The label at an available port is a label** of `X`. -/
theorem isLabel_portLabel {B : Bool → Nat → Prop} {δ : DiagramOver (quotientOfRaw X.values) B}
    {p : RayPort δ.graph} (hp : PortAvailable δ p) : X.IsLabel (X.portLabel δ p) := by
  obtain ⟨r, hr⟩ := X.exists_indexedRay_of_portAvailable hp
  exact ⟨_, r, by rw [hr]; rfl⟩

/-- **The labels of `Hide_A(X)` are labels of `X`**: each is the label at a free port of the
chosen presentation of a class. -/
theorem isLabel_of_isLabel_hide
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    (A : Bool → Nat → Prop) {ℓ : Term σ} (h : (X.hide hMGU A).IsLabel ℓ) : X.IsLabel ℓ := by
  obtain ⟨k, r, hr⟩ := h
  have hfound := r.found
  by_cases hk : ∃ κ : EnrichedClass X A, κ.val.val.natCode = k
  · have hv : (X.hide hMGU A).values k =
        some ((Classical.choose hk).chosenPresentation hMGU).residual.values :=
      dite_eq_left hk
    have hl : (X.hide hMGU A).label k r.index.val =
        ((Classical.choose hk).chosenPresentation hMGU).residual.labelAt r.index.val :=
      dite_eq_left hk
    rw [hv] at hfound
    have hsize : ((Classical.choose hk).chosenPresentation hMGU).residual.size = r.count :=
      congrArg Sigma.fst (Option.some.inj hfound)
    have hlt : r.index.val < ((Classical.choose hk).chosenPresentation hMGU).residual.size := by
      rw [hsize]
      exact r.index.isLt
    rw [hl, LabelledStar.labelAt, dite_eq_left hlt] at hr
    rw [← hr]
    exact X.isLabel_portLabel (((Classical.choose hk).chosenPresentation
      hMGU).diagram.freePortOrder.forward ⟨r.index.val, hlt⟩).property.1
  · have hv : (X.hide hMGU A).values k = none := dite_eq_right hk
    rw [hv] at hfound
    exact absurd hfound (by simp)

/-- **Hiding keeps the obligations**: `O(Hide_A(X)) = O(X)`, as Def `hiding` notes. -/
theorem obligation_hide_iff (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    (A : Bool → Nat → Prop) {t : Term σ} : (X.hide hMGU A).Obligation t ↔ X.Obligation t :=
  ⟨fun h => h.elim (fun hl => Or.inl (X.isLabel_of_isLabel_hide hMGU A hl))
      fun hs => hs.elim Or.inr Or.inl,
    X.obligation_hide hMGU A⟩

/-! ### Objective templates -/

/-- **The embedding has objective templates**: it has none. -/
theorem embed_supportObjective (Φ : RawConstellation σ) : (embed Φ).SupportObjective :=
  fun _ h => h.elim

/-- **A union of objects with objective templates has objective templates.** -/
theorem union_supportObjective {X Y : EnrichedObject σ} (hX : X.SupportObjective)
    (hY : Y.SupportObjective) : (X.union Y).SupportObjective :=
  fun t h => h.elim (hX t) (hY t)

/-- **The labels of objective values meeting (W1) are objective**: each value is an instance of
its label (`ObjectiveRay.of_subst`). -/
theorem objectiveRay_of_isLabel (hobj : X.values.Objective) (hwl : X.WellLabelled)
    {ℓ : Term σ} (h : X.IsLabel ℓ) : ObjectiveRay ℓ := by
  obtain ⟨i, r, rfl⟩ := h
  obtain ⟨-, μ, hμ⟩ := hwl r
  exact ObjectiveRay.of_subst μ (by rw [hμ]; exact hobj r)

/-- **Hiding keeps objective templates**, given objective values and (W1): the templates of
`Hide_A(X)` are those of `X` and its labels (`objectiveRay_of_isLabel`). -/
theorem hide_supportObjective (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    (A : Bool → Nat → Prop) (hobj : X.values.Objective) (hwl : X.WellLabelled)
    (hX : X.SupportObjective) : (X.hide hMGU A).SupportObjective :=
  fun t h => h.elim (hX t) (X.objectiveRay_of_isLabel hobj hwl)

/-! ### The readings -/

/-- **`≃_#` gives `≃_E`**: a bijection between the classes with an entry carries the entry. -/
theorem entriesAgree_of_countsAgree {X Y : EnrichedObject σ} {B : Bool → Nat → Prop}
    (h : X.CountsAgree Y B) : X.EntriesAgree Y B := fun s =>
  let ⟨b⟩ := h s
  ⟨fun ⟨κ, hκ⟩ => ⟨_, (b.forward ⟨κ, hκ⟩).property⟩,
    fun ⟨κ, hκ⟩ => ⟨_, (b.backward ⟨κ, hκ⟩).property⟩⟩

/-- **`X ≡_# Y` gives `X ≡_E Y`.** -/
theorem ContextEquivN.contextEquivE {X Y : EnrichedObject σ} {P : Bool → Nat → Prop}
    (h : X.ContextEquivN Y P) : X.ContextEquivE Y P :=
  fun W hW => entriesAgree_of_countsAgree (h W hW)

/-- **`X ≈ Y` gives `X ≈_set Y`.** -/
theorem Equiv.setEquiv {X Y : EnrichedObject σ} {P : Bool → Nat → Prop} (h : X.Equiv Y P) :
    X.SetEquiv Y P := by
  obtain ⟨⟨b, hb⟩, ho⟩ := h
  refine ⟨fun o => ⟨b.forward o, hb o⟩, fun o' => ⟨b.backward o', ?_⟩, ho⟩
  have h' := hb (b.backward o')
  rwa [b.rightInv] at h'

/-! ### Objects with no link, and the empty selection -/

variable {B : Bool → Nat → Prop}

/-- **The class of the one-vertex diagram on a star**, when it is saturated. -/
def singleClass (o : X.values.Occurrence) (h : X.SaturatedAt B (DiagramOver.single B o)) :
    EnrichedClass X B :=
  ⟨⟨sourceDiagramOf (DiagramOver.single B o), DiagramOver.single_rayInjective o⟩, h,
    DiagramOver.single_correct o⟩

/-- The same star gives the same one-vertex class. -/
theorem singleClass_congr {o o' : X.values.Occurrence} (h : o = o')
    (ho : X.SaturatedAt B (DiagramOver.single B o)) :
    X.singleClass o ho = X.singleClass o' (h ▸ ho) := by
  subst h
  rfl

/-- The stars of a diagram over the values are at occurrences of the values. -/
theorem values_isSome_of_vertex (ε : DiagramOver (quotientOfRaw X.values) B)
    (v : Fin ε.graph.vertexCount) :
    (X.values (ε.diagram.presentation.map.vertex v)).isSome := by
  have h : (ε.raw (ε.diagram.presentation.map.vertex v)).isSome :=
    ε.diagram.presentation.map.vertexDefined v
  have hq : (ε.raw (ε.diagram.presentation.map.vertex v)).map alphaClassOfRaw =
      (X.values (ε.diagram.presentation.map.vertex v)).map alphaClassOfRaw :=
    congrFun ε.identifies _
  cases hx : X.values (ε.diagram.presentation.map.vertex v) with
  | none =>
      rw [hx] at hq
      cases hr : ε.raw (ε.diagram.presentation.map.vertex v) with
      | none =>
          rw [hr] at h
          exact absurd h (by simp)
      | some _ =>
          rw [hr] at hq
          exact absurd hq (by simp)
  | some _ => rfl

/-- With no link, a diagram has one vertex. -/
private theorem vertex_eq_of_unlinked (hR : DependencyEdge X.values B → False)
    (ε : DiagramOver (quotientOfRaw X.values) B) (v w : Fin ε.graph.vertexCount) : v = w :=
  Fin.ext (by
    have h := DiagramOver.vertexCount_eq_one_of_unlinked hR ε
    have hv := v.isLt
    have hw := w.isLt
    omega)

/-- With no link, a diagram whose vertex is at `o` is the one on `o`: the library's private
`singleIso` (`ExecutionIdempotence`), restated. -/
private def singleIsoOfUnlinked (hR : DependencyEdge X.values B → False)
    (o : X.values.Occurrence) (ε : DiagramOver (quotientOfRaw X.values) B)
    (hlabel : ∀ v, ε.diagram.presentation.map.vertex v = o.val) :
    DiagramOverIsomorphism (DiagramOver.single B o) ε where
  vertex :=
    { forward := fun _ => ⟨0, by
        have := DiagramOver.vertexCount_eq_one_of_unlinked hR ε
        omega⟩
      backward := fun _ => ⟨0, Nat.zero_lt_one⟩
      leftInv := fun v => Fin.ext (by
        have := v.isLt
        change v.val < 1 at this
        change 0 = v.val
        omega)
      rightInv := fun v => vertex_eq_of_unlinked X hR ε _ _ }
  edge :=
    { forward := fun f => Fin.elim0 f
      backward := fun f => (DiagramOver.no_edge_of_unlinked hR ε f).elim
      leftInv := fun f => Fin.elim0 f
      rightInv := fun f => (DiagramOver.no_edge_of_unlinked hR ε f).elim }
  starLabel := fun _ => (hlabel _).symm
  rayLink := fun f => Fin.elim0 f

/-- **The star of a class with no link**: the star at the one vertex of its representative. -/
noncomputable def unlinkedStar (hR : DependencyEdge X.values B → False)
    (κ : EnrichedClass X B) : X.values.Occurrence :=
  ⟨κ.val.val.rep.diagram.presentation.map.vertex ⟨0, by
      rw [DiagramOver.vertexCount_eq_one_of_unlinked hR κ.val.val.rep]
      exact Nat.zero_lt_one⟩,
    X.values_isSome_of_vertex _ _⟩

/-- With no link, the representative of a class is the one-vertex diagram on its star. -/
private noncomputable def unlinkedIso (hR : DependencyEdge X.values B → False)
    (κ : EnrichedClass X B) :
    DiagramOverIsomorphism (DiagramOver.single B (X.unlinkedStar hR κ)) κ.val.val.rep :=
  singleIsoOfUnlinked X hR _ κ.val.val.rep fun _ =>
    congrArg κ.val.val.rep.diagram.presentation.map.vertex (vertex_eq_of_unlinked X hR _ _ _)

/-- **With no link, the classes are the saturated stars**: each class is the one-vertex diagram
on its star, and that diagram is a class exactly when it is saturated. -/
noncomputable def unlinkedClasses (hR : DependencyEdge X.values B → False) :
    IndexBijection (EnrichedClass X B)
      {o : X.values.Occurrence // X.SaturatedAt B (DiagramOver.single B o)} where
  forward κ := ⟨X.unlinkedStar hR κ, by
    have h := κ.property.1
    rw [← κ.val.val.rep_class] at h
    exact X.saturatedAt_of_iso (unlinkedIso X hR κ).symm h⟩
  backward o := X.singleClass o.val o.property
  leftInv κ := Subtype.ext (Subtype.ext (by
    change sourceDiagramOf (DiagramOver.single B (X.unlinkedStar hR κ)) = κ.val.val
    rw [← κ.val.val.rep_class]
    exact sourceDiagram_eq_of_iso (unlinkedIso X hR κ)))
  rightInv o := Subtype.ext (by
    obtain ⟨iso⟩ := Quotient.exact (SourceDiagram.rep_class
      (sourceDiagramOf (DiagramOver.single B o.val)))
    exact Subtype.ext (iso.starLabel _))

/-- **For the empty selection, every diagram is saturated**: no label is dual to anything. -/
theorem saturatedAt_none (δ : DiagramOver (quotientOfRaw X.values) fun _ _ => False) :
    X.SaturatedAt (fun _ _ => False) δ :=
  fun _ _ _ _ hd => noColour hd.1

/-- For the empty selection, the values have no link. -/
theorem unlinked_none (l : DependencyEdge X.values fun _ _ => False) : False :=
  noColour l.dual.1

/-- **For the empty selection, the classes are the stars.** -/
noncomputable def classesNone :
    IndexBijection (EnrichedClass X fun _ _ => False) X.values.Occurrence :=
  (X.unlinkedClasses X.unlinked_none).trans
    { forward := Subtype.val
      backward := fun o => ⟨o, X.saturatedAt_none _⟩
      leftInv := fun _ => rfl
      rightInv := fun _ => rfl }

/-- **Hiding the empty selection keeps one labelled star for each star** of `X`. -/
noncomputable def hideNoneOccurrences
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n)) :
    IndexBijection (X.hide hMGU fun _ _ => False).values.Occurrence X.values.Occurrence :=
  (X.hideOccurrences hMGU _).trans X.classesNone

end EnrichedObject

/-- **`Exh_P(Ψ)` has objective templates** when `Ψ` is objective: they are rays of `Ψ`. -/
theorem RawConstellation.enrich_supportObjective (Ψ : RawConstellation σ)
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    (P : Bool → Nat → Prop) (hΨ : Ψ.Objective) : (Ψ.enrich hMGU P).SupportObjective := by
  rintro t ⟨i, r, rfl, -⟩
  exact hΨ r

/-! ### A template that is not a ray

The review of HAP's draft (#58 record 7540076431) found that a support of arbitrary terms, with
inertness read anywhere in a term, breaks Lemma `pruning`. The template `−c(+a)`, with `a`
private and `c` public, has a private colour below its head, so that reading made it inert in an
object `X` with no star, and `X ≈ ∅`; yet the label of the admissible context `[+c(Y)]` is dual
to it, so that context's star is saturated against `∅` and not against `X`. The paper's
templates are rays, hence objective, which excludes it. -/

namespace NonObjectiveTemplate

/-- A signature with the colours `c` (symbol `0`, one argument) and `a` (`1`, no argument). -/
def signature : Signature where
  arity f := if f = 0 then 1 else 0
  colourable f := f < 2

/-- `±c(t)`, with the polarity `p` (`true` for `+`). -/
def c (p : Bool) (t : Term signature) : Term signature :=
  .app (.colour p 0 (by decide : (0 : Nat) < 2)) fun _ => t

/-- `±a`, with the polarity `p`. -/
def a (p : Bool) : Term signature :=
  .app (.colour p 1 (by decide : (1 : Nat) < 2)) Fin.elim0

/-- **The review's template** `−c(+a)`. -/
def template : Term signature :=
  c false (a true)

/-- The private colour `a`, with either polarity. -/
def privateA : Bool → Nat → Prop := fun _ f => f = 1

/-- **The template is not an objective ray**: `+a`, below its head, is not plain. -/
theorem not_objectiveRay : ¬ ObjectiveRay template := by
  rintro (h | ⟨p, f, hf, args, heq, hargs⟩)
  · cases h
  · cases heq
    cases hargs ⟨0, Nat.zero_lt_one⟩

/-- **Nor is it inert** for a selection without `c`, in any object: its colour, at its head, is
`c`. -/
theorem not_inert (X : EnrichedObject signature) {P : Bool → Nat → Prop} (hc : ¬ P false 0) :
    ¬ X.Inert P template := by
  rintro ⟨-, h | ⟨⟨q, f, hqf, hP⟩, -⟩⟩
  · change some (false, 0) = none at h
    exact nomatch h
  · change some (false, 0) = some (q, f) at hqf
    cases hqf
    exact hc hP

/-- The review's `X`: no star, and the one template `−c(+a)`. -/
def object : EnrichedObject signature where
  values := RawConstellation.ofList []
  label _ _ := .var 0
  support t := t = template

/-- **`X` breaks the new hypothesis.** -/
theorem object_not_supportObjective : ¬ object.SupportObjective :=
  fun h => not_objectiveRay (h template rfl)

/-- **The reading anywhere in the term made the template inert in `X`**: the private colour `a`
occurs in it, below its head, and `X` has no label. -/
theorem anywhere_reading : HasSelectedColour privateA template ∧
    ∀ ℓ, object.IsLabel ℓ → ¬ Dual (fun _ _ => True) ℓ template := by
  refine ⟨Or.inr ⟨⟨0, Nat.zero_lt_one⟩, Or.inl rfl⟩, ?_⟩
  rintro ℓ ⟨i, r, -⟩
  have h := r.found
  change ([] : List (RawStar signature))[i]? = _ at h
  simp at h

theorem rename_a (p : Bool) (ρ : Nat → Nat) : Term.rename ρ (a p) = a p :=
  congrArg (Term.app _) (funext fun i => Fin.elim0 i)

theorem subst_a (p : Bool) (θ : Nat → Term signature) : Term.subst θ (a p) = a p :=
  congrArg (Term.app _) (funext fun i => Fin.elim0 i)

theorem opposite_a (p : Bool) : Term.opposite (a p) = a (!p) :=
  congrArg (Term.app _) (funext fun i => Fin.elim0 i)

/-- **Yet the label `+c(Y)` of a context free of `a` is dual to it**: `Y := −a` unifies `+c(Y)`
with `+c(−a)`, the template's opposite. -/
theorem dual_context : Dual (fun _ _ => True) (c true (.var 0)) template := by
  refine ⟨Or.inl trivial, Or.inl trivial, fun _ => a false, ?_⟩
  change c true (a false) =
    c true (Term.subst (fun _ => a false) (Term.opposite (Term.rename (fun x => 2 * x + 1)
      (a true))))
  rw [rename_a, opposite_a, subst_a]
  rfl

end NonObjectiveTemplate

/-! ### Example `ex:enriched`(1) -/

namespace EnrichedExample

/-- The signature of Example `ex:enriched`(1): the colours `c` (symbol `0`) and `e` (`1`), each
with one argument, and the constants `a` (`2`), `b` (`3`) and `d` (`4`). -/
def signature : Signature where
  arity f := if f < 2 then 1 else 0
  colourable f := f < 2

/-- `±c(t)`, with the polarity `p` (`true` for `+`). -/
def c (p : Bool) (t : Term signature) : Term signature :=
  .app (.colour p 0 (by decide : (0 : Nat) < 2)) fun _ => t

/-- `±e(t)`, with the polarity `p`. -/
def e (p : Bool) (t : Term signature) : Term signature :=
  .app (.colour p 1 (by decide : (1 : Nat) < 2)) fun _ => t

/-- The constant `a`. -/
def a : Term signature := .app (.plain 2) Fin.elim0

/-- The constant `b`. -/
def b : Term signature := .app (.plain 3) Fin.elim0

/-- The constant `d`, uncoloured. -/
def d : Term signature := .app (.plain 4) Fin.elim0

/-- Every colour, with either polarity: the selection of the final execution. -/
def all : Bool → Nat → Prop := fun _ _ => True

/-- The private colour `c`, with either polarity. -/
def privateC : Bool → Nat → Prop := fun _ f => f = 0

theorem rename_a (ρ : Nat → Nat) : Term.rename ρ a = a :=
  congrArg (Term.app (.plain 2)) (funext fun i => Fin.elim0 i)

theorem subst_a (θ : Nat → Term signature) : Term.subst θ a = a :=
  congrArg (Term.app (.plain 2)) (funext fun i => Fin.elim0 i)

theorem opposite_a : Term.opposite a = a :=
  congrArg (Term.app (.plain 2)) (funext fun i => Fin.elim0 i)

theorem rename_b (ρ : Nat → Nat) : Term.rename ρ b = b :=
  congrArg (Term.app (.plain 3)) (funext fun i => Fin.elim0 i)

theorem subst_b (θ : Nat → Term signature) : Term.subst θ b = b :=
  congrArg (Term.app (.plain 3)) (funext fun i => Fin.elim0 i)

theorem opposite_b : Term.opposite b = b :=
  congrArg (Term.app (.plain 3)) (funext fun i => Fin.elim0 i)

theorem a_ne_b : a ≠ b := by
  intro h
  injection h with h _
  injection h with h
  omega

theorem e_injective {p : Bool} {t u : Term signature} (h : e p t = e p u) : t = u := by
  injection h with _ h
  exact congrFun h ⟨0, Nat.zero_lt_one⟩

theorem plainTerm_a : PlainTerm a := PlainTerm.app 2 _ fun i => Fin.elim0 i

theorem plainTerm_b : PlainTerm b := PlainTerm.app 3 _ fun i => Fin.elim0 i

theorem plainTerm_d : PlainTerm d := PlainTerm.app 4 _ fun i => Fin.elim0 i

theorem no_colour_d {A : Bool → Nat → Prop} : ¬ HasSelectedColour A d :=
  fun ⟨i, _⟩ => Fin.elim0 i

theorem objectiveRay_c (p : Bool) {t : Term signature} (ht : PlainTerm t) : ObjectiveRay (c p t) :=
  Or.inr ⟨p, 0, _, fun _ => t, rfl, fun _ => ht⟩

theorem objectiveRay_e (p : Bool) {t : Term signature} (ht : PlainTerm t) : ObjectiveRay (e p t) :=
  Or.inr ⟨p, 1, _, fun _ => t, rfl, fun _ => ht⟩

/-- **Rays of one polarity are not dual**: the opposite of the second has the other polarity. -/
theorem not_dual_same (p : Bool) (t u : Term signature) : ¬ Dual all (e p t) (e p u) := by
  rintro ⟨-, -, θ, h⟩
  have hc := congrArg Term.headColour h
  change some (p, 1) = some (!p, 1) at hc
  cases p <;> simp at hc

/-- **`+e(a)` and `−e(b)` are not dual**: `a` and `b` do not unify. -/
theorem not_dual_values : ¬ Dual all (e true a) (e false b) := by
  rintro ⟨-, -, θ, h⟩
  change e true (Term.subst θ (Term.rename (fun x => 2 * x) a)) =
    e true (Term.subst θ (Term.opposite (Term.rename (fun x => 2 * x + 1) b))) at h
  rw [rename_a, subst_a, rename_b, opposite_b, subst_b] at h
  exact a_ne_b (e_injective h)

/-- Nor are `−e(b)` and `+e(a)`. -/
theorem not_dual_values_symm : ¬ Dual all (e false b) (e true a) := by
  rintro ⟨-, -, θ, h⟩
  change e false (Term.subst θ (Term.rename (fun x => 2 * x) b)) =
    e false (Term.subst θ (Term.opposite (Term.rename (fun x => 2 * x + 1) a))) at h
  rw [rename_b, subst_b, rename_a, opposite_a, subst_a] at h
  exact a_ne_b (e_injective h).symm

/-- **The label `+e(X)` is dual to `−e(b)`**: `X := b` unifies them. -/
theorem dual_label_context : Dual all (e true (.var 0)) (e false b) := by
  refine ⟨Or.inl trivial, Or.inl trivial, fun _ => b, ?_⟩
  change e true b =
    e true (Term.subst (fun _ => b) (Term.opposite (Term.rename (fun x => 2 * x + 1) b)))
  rw [rename_b, opposite_b, subst_b]

/-- And `−e(b)` to the label `+e(X)`. -/
theorem dual_context_label : Dual all (e false b) (e true (.var 0)) := by
  refine ⟨Or.inl trivial, Or.inl trivial, fun _ => b, ?_⟩
  change e false (Term.subst (fun _ => b) (Term.rename (fun x => 2 * x) b)) = e false b
  rw [rename_b, subst_b]

/-- The module `Ψ = [−c(X), +e(X)] + [+c(a)]` of the example, with `c` private. -/
def module : RawConstellation signature :=
  RawConstellation.ofList
    [⟨2, fun k => if k.val = 0 then c false (.var 0) else e true (.var 0)⟩, ⟨1, fun _ => c true a⟩]

/-- **`Exh_c(Ψ)`, as the example computes it by hand**: the one labelled star
`[(+e(a) | +e(X))]`, and the support `{+e(X)}`. `RawConstellation.enrich` is not evaluated
here. -/
def hidden : EnrichedObject signature where
  values := RawConstellation.ofList [⟨1, fun _ => e true a⟩]
  label _ _ := e true (.var 0)
  support t := t = e true (.var 0)

/-- The context `T = [−e(b)] + [d]`. -/
def context : RawConstellation signature :=
  RawConstellation.ofList [⟨1, fun _ => e false b⟩, ⟨1, fun _ => d⟩]

/-- The object of the final execution, `Exh_c(Ψ) ⊎ ι(T)`. -/
def withContext : EnrichedObject signature :=
  hidden.union (EnrichedObject.embed context)

theorem module_ray {i : Nat} (r : IndexedRay module i) :
    r.value = c false (.var 0) ∨ r.value = e true (.var 0) ∨ r.value = c true a := by
  obtain ⟨s, hs, k, hk⟩ := MLL.RawConstellation.ofList_ray r
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · by_cases h0 : k.val = 0
    · exact Or.inl (hk.trans (ite_eq_left h0))
    · exact Or.inr (Or.inl (hk.trans (ite_eq_right h0)))
  · exact Or.inr (Or.inr hk)

theorem hidden_ray {i : Nat} (r : IndexedRay hidden.values i) : r.value = e true a := by
  obtain ⟨s, hs, k, hk⟩ := MLL.RawConstellation.ofList_ray r
  rw [List.mem_singleton] at hs
  subst hs
  exact hk

theorem context_ray {i : Nat} (r : IndexedRay context i) : r.value = e false b ∨ r.value = d := by
  obtain ⟨s, hs, k, hk⟩ := MLL.RawConstellation.ofList_ray r
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact Or.inl hk
  · exact Or.inr hk

theorem union_ray {i : Nat} (r : IndexedRay (hidden.values.disjointUnion context) i) :
    r.value = e true a ∨ r.value = e false b ∨ r.value = d := by
  have hfound := r.found
  change (if i % 2 = 0 then hidden.values (i / 2) else context (i / 2)) = _ at hfound
  by_cases hi : i % 2 = 0
  · rw [ite_eq_left hi] at hfound
    exact Or.inl (hidden_ray ⟨r.count, r.star, hfound, r.index⟩)
  · rw [ite_eq_right hi] at hfound
    exact Or.inr (context_ray ⟨r.count, r.star, hfound, r.index⟩)

theorem context_objective : context.Objective := fun r => by
  rcases context_ray r with h | h <;> rw [h]
  · exact objectiveRay_e false plainTerm_b
  · exact Or.inl plainTerm_d

theorem context_avoids : (EnrichedObject.embed context).Avoids privateC :=
  EnrichedObject.embed_avoids fun r => by
    rcases context_ray r with h | h <;> rw [h]
    · rintro (h | ⟨_, h⟩)
      · exact Nat.one_ne_zero h
      · obtain ⟨i, _⟩ := h
        exact Fin.elim0 i
    · exact no_colour_d

/-- **The example meets the hypotheses of hiding adequacy**: hiding `c` in `ι(Ψ)`, against the
context `ι(T)`, all colours being selected in the final execution. -/
theorem module_hidingHypotheses :
    HidingHypotheses (EnrichedObject.embed module) (EnrichedObject.embed context) privateC all where
  objective r := by
    rcases module_ray r with h | h | h
    · exact (congrArg ObjectiveRay h).mpr (objectiveRay_c false (PlainTerm.var 0))
    · exact (congrArg ObjectiveRay h).mpr (objectiveRay_e true (PlainTerm.var 0))
    · exact (congrArg ObjectiveRay h).mpr (objectiveRay_c true plainTerm_a)
  wellLabelled := EnrichedObject.embed_wellLabelled module
  supportObjective := EnrichedObject.embed_supportObjective module
  contextObjective := context_objective
  contextWellLabelled := EnrichedObject.embed_wellLabelled context
  contextSupportObjective := EnrichedObject.embed_supportObjective context
  opClosed_left _ _ h := h
  opClosed_right _ _ _ := trivial
  subset _ _ _ := trivial
  avoids := context_avoids

/-- **So does the enriched object it hides to**, whose label `+e(X)` is not its value `+e(a)`
and whose support, the template `+e(X)`, is not empty. -/
theorem hidden_hidingHypotheses :
    HidingHypotheses hidden (EnrichedObject.embed context) privateC all where
  objective r := by
    rw [hidden_ray r]
    exact objectiveRay_e true plainTerm_a
  wellLabelled r := by
    rw [hidden_ray r]
    exact ⟨rfl, fun _ => a, rfl⟩
  supportObjective _ h := by
    rw [h]
    exact objectiveRay_e true (PlainTerm.var 0)
  contextObjective := context_objective
  contextWellLabelled := EnrichedObject.embed_wellLabelled context
  contextSupportObjective := EnrichedObject.embed_supportObjective context
  opClosed_left _ _ h := h
  opClosed_right _ _ _ := trivial
  subset _ _ _ := trivial
  avoids := context_avoids

/-- The star `[+e(a)]`, at index `0` of the union. -/
def valueStar : (hidden.values.disjointUnion context).Occurrence := ⟨0, rfl⟩

/-- The star `[−e(b)]`, at index `1`. -/
def contextStar : (hidden.values.disjointUnion context).Occurrence := ⟨1, rfl⟩

/-- The star `[d]`, at index `3`. -/
def dStar : (hidden.values.disjointUnion context).Occurrence := ⟨3, rfl⟩

/-- **Labels at work**: in `Exh_c(Ψ) ⊎ ι(T)`, the star `[+e(a)]` is not saturated, since its
label `+e(X)` is dual to the obligation `−e(b)`, a label of the context. -/
theorem not_saturatedAt_value :
    ¬ withContext.SaturatedAt all (DiagramOver.single all valueStar) := fun h =>
  h _ (DiagramOver.freePort_single valueStar Nat.zero_lt_one) (e false b)
    (Or.inl ⟨1, ⟨1, fun _ => e false b, rfl, ⟨0, Nat.zero_lt_one⟩⟩, rfl⟩) dual_label_context

/-- Nor is the star `[−e(b)]`, whose label is dual to the label `+e(X)`. -/
theorem not_saturatedAt_context :
    ¬ withContext.SaturatedAt all (DiagramOver.single all contextStar) := fun h =>
  h _ (DiagramOver.freePort_single contextStar Nat.zero_lt_one) (e true (.var 0))
    (Or.inl ⟨0, ⟨1, fun _ => e true a, rfl, ⟨0, Nat.zero_lt_one⟩⟩, rfl⟩) dual_context_label

/-- **`[d]` is saturated**: its one ray is uncoloured. -/
theorem saturatedAt_d : withContext.SaturatedAt all (DiagramOver.single all dStar) := by
  intro p _ t _ hd
  have h1 : withContext.portLabel (DiagramOver.single all dStar) p =
      withContext.label 3 p.position := rfl
  have h2 : withContext.label 3 p.position = context.rayTermAt 1 p.position := rfl
  have h3 : context.rayTermAt 1 p.position = if p.position < 1 then d else .var 0 := rfl
  rw [h1, h2, h3] at hd
  by_cases hk : p.position < 1
  · rw [ite_eq_left hk] at hd
    exact no_colour_d hd.1
  · rw [ite_eq_right hk] at hd
    exact hd.1

/-- The class of `[d]`. -/
def dClass : EnrichedClass withContext all :=
  withContext.singleClass dStar saturatedAt_d

/-- **No two values are dual**, so no diagram over `Exh_c(Ψ) ⊎ ι(T)` has an edge. -/
theorem no_link (l : DependencyEdge (hidden.values.disjointUnion context) all) : False := by
  have hd := l.dual
  rcases union_ray l.left with h1 | h1 | h1 <;> rcases union_ray l.right with h2 | h2 | h2 <;>
    rw [h1, h2] at hd
  · exact not_dual_same true a a hd
  · exact not_dual_values hd
  · exact no_colour_d hd.2.1
  · exact not_dual_values_symm hd
  · exact not_dual_same false b b hd
  · exact no_colour_d hd.2.1
  all_goals exact no_colour_d hd.1

/-- The stars of `Exh_c(Ψ) ⊎ ι(T)` are at `0`, `1` and `3`. -/
theorem occurrence_cases (o : (hidden.values.disjointUnion context).Occurrence) :
    o = valueStar ∨ o = contextStar ∨ o = dStar := by
  obtain ⟨k, hk⟩ := o
  change (if k % 2 = 0 then hidden.values (k / 2) else context (k / 2)).isSome = true at hk
  by_cases hp : k % 2 = 0
  · rw [ite_eq_left hp] at hk
    have hlt := RawConstellation.ofList_isSome_iff.mp hk
    change k / 2 < 1 at hlt
    exact Or.inl (Subtype.ext (show k = 0 by omega))
  · rw [ite_eq_right hp] at hk
    have hlt := RawConstellation.ofList_isSome_iff.mp hk
    change k / 2 < 2 at hlt
    have hk' : k = 1 ∨ k = 3 := by omega
    rcases hk' with rfl | rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)

/-- **`Ex(Exh_c(Ψ) ⊎ ι(T))` has one class, the one-vertex diagram on `[d]`**, as the example
computes: no two values are dual, so each class is one star (`EnrichedObject.unlinkedClasses`),
and `[+e(a)]` and `[−e(b)]` are not saturated. -/
theorem class_eq_dClass (κ : EnrichedClass withContext all) : κ = dClass := by
  have hκ := (withContext.unlinkedClasses no_link).leftInv κ
  rcases occurrence_cases ((withContext.unlinkedClasses no_link).forward κ).val with h | h | h
  · exact (not_saturatedAt_value
      (h ▸ ((withContext.unlinkedClasses no_link).forward κ).property)).elim
  · exact (not_saturatedAt_context
      (h ▸ ((withContext.unlinkedClasses no_link).forward κ).property)).elim
  · exact hκ.symm.trans (withContext.singleClass_congr h
      ((withContext.unlinkedClasses no_link).forward κ).property)

/-- **Plain staging keeps `[+e(a)]`**: in `ι(Ex_c(Ψ) ⊎ T)`, with the same values and no other
labels or templates, its one-vertex diagram is saturated, since `+e(a)` is dual to no ray. -/
theorem plain_saturatedAt_value :
    (EnrichedObject.embed (hidden.values.disjointUnion context)).SaturatedAt all
      (DiagramOver.single all valueStar) := by
  intro p _ t ht hd
  obtain ⟨i, r, rfl⟩ := EnrichedObject.obligation_embed_iff.mp ht
  have h1 : (EnrichedObject.embed (hidden.values.disjointUnion context)).portLabel
      (DiagramOver.single all valueStar) p =
      (EnrichedObject.embed (hidden.values.disjointUnion context)).label 0 p.position := rfl
  have h2 : (EnrichedObject.embed (hidden.values.disjointUnion context)).label 0 p.position =
      (hidden.values.disjointUnion context).rayTermAt 0 p.position := rfl
  have h3 : (hidden.values.disjointUnion context).rayTermAt 0 p.position =
      if p.position < 1 then e true a else .var 0 := rfl
  rw [h1, h2, h3] at hd
  by_cases hk : p.position < 1
  · rw [ite_eq_left hk] at hd
    rcases union_ray r with h | h | h <;> rw [h] at hd
    · exact not_dual_same true a a hd
    · exact not_dual_values hd
    · exact no_colour_d hd.2.1
  · rw [ite_eq_right hk] at hd
    exact hd.1

/-- An object with no star and the one template `+e(X)`. -/
def templateOnly : EnrichedObject signature where
  values := RawConstellation.ofList []
  label _ _ := .var 0
  support t := t = e true (.var 0)

/-- **The support at work**: the template `+e(X)` alone, with no star, still obliges the
context's ray `−e(b)`, so `[−e(b)]` is not saturated. This is the mechanism of Example
`ex:enriched`(2), on a smaller object than the paper's. -/
theorem not_saturatedAt_template :
    ¬ (templateOnly.union (EnrichedObject.embed context)).SaturatedAt all
      (DiagramOver.single all
        (⟨1, rfl⟩ : (templateOnly.values.disjointUnion context).Occurrence)) := fun h =>
  h _ (DiagramOver.freePort_single _ Nat.zero_lt_one) (e true (.var 0)) (Or.inr (Or.inl rfl))
    dual_context_label

end EnrichedExample

end TranscendentalSyntax.SourceStellar
