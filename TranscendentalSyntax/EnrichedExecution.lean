import TranscendentalSyntax.ConstellationLists
import TranscendentalSyntax.CyclicCovers
import TranscendentalSyntax.ExecutionIdempotence
import TranscendentalSyntax.PartialExecutionFragment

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
  `EnrichedObject.Admissible`, `EnrichedObject.Inert`, `EnrichedObject.WF1`,
  `EnrichedObject.WF2`, the readings `EnrichedObject.EntriesAgree` (`≃_E`) and
  `EnrichedObject.CountsAgree` (`≃_#`), the contextual equivalences
  `EnrichedObject.ContextEquivE` and `EnrichedObject.ContextEquivN`, and `EnrichedObject.Equiv`
  (`≈`) and `EnrichedObject.SetEquiv` (`≈_set`).
- **Rigidity** (Def `rigidity`): `EnrichedObject.RigPub` is `Rig_pub(A, B)`;
  `EnrichedClass.Tree` and `EnrichedObject.FiniteClasses` are the cases of HA(3)'s last clause.
- **The targets**, stated with HA's hypotheses (`HidingHypotheses`): HA(1) on sets
  (`HidingEntriesAgree`), and an entry- and labelled-entry-preserving surjection of classes
  (`HidingExpansionSurjective`), which gives the first (`hidingEntriesAgree_of_surjective`,
  proved); HA(3)'s sufficiency, `Rig_pub(A, B)` giving `≃_#` (`HidingCountsOfRigid`); and its last
  clause, trees giving `Rig_pub(A, B)` (`HidingRigidOfTrees`) and finitely many classes giving
  trees (`HidingTreesOfFinite`).

**Readings.** Where the paper is open, the reading chosen:
- Edges are read on values, as the library's diagrams read rays, where the paper reads them on
  labels. For objective values meeting (W1) the two readings have the same correct diagrams
  (`design.md`, §2.2; a lemma to prove), and classes are correct diagrams.
- (W1)'s "same colour and polarity, or both uncoloured" is read on the head colour
  (`Term.headColour`), the paper's text for objective rays.
- "No colour of `A` occurs" in a context is read anywhere in a term (`HasSelectedColour`).
- In inertness, "dual" is read for all colours, and "uncoloured" as no colour anywhere.
- The public templates of a module are its rays whose head colour is not private.
- `≃_#` is a bijection between the classes with each entry, which covers infinite
  multiplicities.
- `Rig_pub(A, B)`'s "free ports with a colour in `B ∖ A`" are read on the labels there.

**Not claimed.** Nothing about hiding adequacy is proved: the targets are statements. In
particular, not that edges read on values and on labels give the same correct diagrams, that
classes of `embed Φ` are the library's classes (Prop `embedding`), that every presentation of a
class gives one entry, or HA(2) and HA(3)'s necessity, which need the expansion as a definition
and the reattachments of Def `rigidity`.

**`Classical.choice`.** `EnrichedObject.hide` and `RawConstellation.enrich` read each class off a
chosen presentation (`EnrichedClass.chosenPresentation`, the library's
`RayInjectiveCorrectSaturatedDiagram.chosenPresentation`) placed at its code (`natCode`), so they
and every target that mentions them use choice. The class notions, entries, labelled entries and
equivalences are choice-free.

Scope: the ray-injective reconstruction of ES2022's execution, with ES2022's correctness, in the
objective fragment, with selections closed under `op`. New mathematics: the sources have no
enriched calculus; the definitions and the targets are original (#58 records 7527128604 and
7529192664).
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
with objective values and (W1), in which no colour of `P` occurs. -/
def Admissible (P : Bool → Nat → Prop) : Prop :=
  X.values.Objective ∧ X.WellLabelled ∧ X.Avoids P

/-- A template of `X` **inert** for `P`: it has no colour, or it has a colour in `P` and no label
of `X` is dual to it. "Dual" is read for all colours. The uncoloured case is MS's (#58 record
7528663930), confirmed by the adversarial check (record 7529192664). -/
def Inert (P : Bool → Nat → Prop) (t : Term σ) : Prop :=
  X.support t ∧ (¬ HasSelectedColour (fun _ _ => True) t ∨
    (HasSelectedColour P t ∧ ∀ ℓ, X.IsLabel ℓ → ¬ Dual (fun _ _ => True) ℓ t))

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

/-- **The hypotheses of hiding adequacy** (Theorem `thm:HA`): objective values meeting (W1), for
`X` and for the context `W`; selections `A ⊆ B` closed under `op`; and no colour of `A` in `W`. -/
structure HidingHypotheses (X W : EnrichedObject σ) (A B : Bool → Nat → Prop) : Prop where
  objective : X.values.Objective
  wellLabelled : X.WellLabelled
  contextObjective : W.values.Objective
  contextWellLabelled : W.WellLabelled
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

end TranscendentalSyntax.SourceStellar
