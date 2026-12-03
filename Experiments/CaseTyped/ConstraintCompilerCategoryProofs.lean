import Experiments.CaseTyped.ConstraintCompilerCategory
import Experiments.CaseTyped.ConstraintCompilerProofs

/-!
# R_c⁺: the restricted category of well-scoped systems, proved (H8-15c, H8-14d)

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module proves the nine statements of the statement-first
specification `CaseTyped.ConstraintCompilerCategory`, each by its `_holds` theorem: #530's
operational composition on admitted inputs, and the restricted category that H8-15c and H8-14d
describe and the review of #530 asks to finish (review 6164795280, items 8 and 10). No Gate 0
definition, base target, existing statement or checker changes. `HMGU` is a hypothesis of the
four results on composition only, where it is an argument of #498's `CaseHom.comp`.

**Two things are kept apart,** as in the specification.
- *What is supplied*: the objects, well-scoped systems, and the external restriction.
- *What the pole gives*: #498's ambient classes, their composition by execution and their
  comparison with functions. Every proof here reads them through `CaseHom.toFun_id`,
  `CaseHom.toFun_comp`, `CaseHom.toFun_surjective` and the three laws `CaseHom.id_comp`,
  `CaseHom.comp_id` and `CaseHom.comp_assoc`. Nothing about `P_sh`, `≃_c` or execution is proved
  again.

**What it proves,** in the specification's order.
1. *Operational composition on admitted inputs* (`constraintCompiler_composition_holds`), by #498's
   `CaseHom.toFun_comp`, under `HMGU`. The theorem is #530's, moved here from
   `CaseTyped.ConstraintCompilerProofs` with its name and its proof unchanged (the review of #530,
   item 8).
2. *The equality is an equivalence relation*
   (`constraintCompiler_restricted_equivalence_holds`): `WellScopedSystem.sameOnAdmitted_refl`,
   `WellScopedSystem.SameOnAdmitted.symm`, `WellScopedSystem.SameOnAdmitted.trans`,
   `WellScopedSystem.KeepsAdmitted.congr`, and `WellScopedSystem.RestrictedHom.ofRep_eq_ofRep_iff`,
   which is core's `Quotient.exact` and `Quotient.sound`.
3. *Identities* (`constraintCompiler_restricted_identity_holds`,
   `WellScopedSystem.keepsAdmitted_id`), by `CaseHom.toFun_id`.
4. *Composition* (`constraintCompiler_restricted_composition_holds`):
   `WellScopedSystem.keepsAdmitted_comp` and `WellScopedSystem.sameOnAdmitted_comp` are
   `constraintCompiler_composition_holds` read on objects, and `WellScopedSystem.restrict_comp` is
   `CaseHom.toFun_comp`.
5. *The laws* (`constraintCompiler_restricted_laws_holds`): #498's three equations of classes.
6. *The comparison with functions* (`constraintCompiler_restricted_functions_holds`). Realisation
   (`WellScopedSystem.exists_preservingArrow_restrict_eq`): a function on the admitted values is
   extended to every value of the source's sort by a default value of the target's sort, which is
   inhabited (`WellScopedSystem.exists_isValue`, from #530's `RecordShape.isValue_value`), and the
   extension is the function of a class by the finite realisation of the base, #498's
   `CaseHom.toFun_surjective`, which rests on #495's ground split. The equality
   (`WellScopedSystem.sameOnAdmitted_iff_restrict_eq`) and the identity
   (`WellScopedSystem.restrict_id`) are read off the definitions.
7. *An empty admitted source* (`constraintCompiler_restricted_emptySource_holds`,
   `WellScopedSystem.restrictedHom_unique_of_empty`): every class is preserving and any two are
   identified, vacuously, and a class exists (`WellScopedSystem.nonempty_caseHom`).
8. *A nonempty admitted source and an empty admitted target*
   (`constraintCompiler_restricted_emptyTarget_holds`,
   `WellScopedSystem.not_keepsAdmitted_of_empty`).
9. *The bundle* (`constraintCompiler_restricted_bundled_holds`): the record
   `WellScopedSystem.restrictedCategory`, with the identity classes
   (`WellScopedSystem.RestrictedHom.id`), composition on the classes
   (`WellScopedSystem.RestrictedHom.comp`, well defined by `WellScopedSystem.sameOnAdmitted_comp`;
   `WellScopedSystem.RestrictedHom.comp_ofRep`) and the three laws
   (`WellScopedSystem.RestrictedHom.id_comp`, `WellScopedSystem.RestrictedHom.comp_id`,
   `WellScopedSystem.RestrictedHom.comp_assoc`).

**The object with no admitted value.** What is proved of it is that, in the restricted category,
it has exactly one arrow to every object. This is about well-scoped systems, which are supplied
data, and about restricted classes of ambient arrows. It is not an initial object among the
members of a sequent, not an internal empty type and not type formation: the sort of that object
is inhabited (`WellScopedSystem.exists_isValue`), and so are its ambient hom-types
(`WellScopedSystem.nonempty_caseHom`).

**Source contract.** As in `CaseTyped.ConstraintCompilerCategory`: H8-15 (#58 record 7342327667),
§c, l. 31, "restrict to subset-preserving maps then quotient by equality on admitted inputs;
toFun_comp gives congruence (HMGU), toFun_surjective realizes default extensions since generated
ambient target is inhabited. Empty source allowed, nonempty-to-empty no preserving map"; H8-14
(7341973333), §d, l. 38; the correction (7343109274), by which these were hand arguments; and the
review of #530 (review 6164795280), items 8 and 10.

**What is not claimed.**
- Anything about the pole or about execution beyond #498's theorems, which are used as stated.
- An initial object among the members of a sequent, an internal empty type, type formation, a
  native empty arrow or an arrow defined on the admitted values alone.
- A raw symbolic compilation of arrows, a comparison with the table category of
  `CaseTyped.TableCategory`, or anything of H8-15b.
- That `HMGU` is needed for composites to exist.
- Anything about dependent or higher types, or about univalence.

**Choices made here,** where the specification leaves the proof open.
- *The default extension is decided classically*: whether a value is admitted is decided by
  `Classical.propDecidable`, as #498's finite realisation decides equality of terms.
- *The default value* of a target's sort is the value of the record that is `0` everywhere; any
  value would do, and it is not asked to be admitted.
- *Composition on the classes* is core's `Quotient.lift₂` of the ambient composite, which every
  pair of representatives computes by definition (`WellScopedSystem.RestrictedHom.comp_ofRep`);
  no composite is chosen here beyond #498's.

**Choice.** Every declaration of this module uses `Classical.choice`, through #498's
`CaseHom.toFun`, `CaseHom.comp` and their theorems, but two, which use at most `propext` and
`Quot.sound`: `WellScopedSystem.Admitted.isValue` and `WellScopedSystem.exists_isValue`.

**Ledger** (plan §4). Scope: base. Generated here: the nine `_holds` theorems, each with its
statement's row, which is now proved (G1.comp, given S0.* and L.encoding, with S1.wire and L.hMGU
for the composition, the laws and the bundle; the comparison with functions G1.cmor). Support,
proved: the lemmas on the equality, the preserving arrows and the classes, and the record's data
(G1.comp), the lemmas on the restriction (G1.cmor), and the two on the sort's values (S0.pres).
Supplied here: nothing.

**Imports.** `CaseTyped.ConstraintCompilerCategory`, for the statements and the definitions, and
through it `CaseTyped.ArrowCategory` (`CaseHom.toFun_id`, `CaseHom.toFun_comp`,
`CaseHom.toFun_surjective`, `CaseHom.id_comp`, `CaseHom.comp_id`, `CaseHom.comp_assoc`) and
`LocalisedStellar.CategoryData`; `CaseTyped.ConstraintCompilerProofs`, for
`RecordShape.isValue_value`. No calibration module is imported, and nothing of
`CaseTyped.TableCategory`.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

/-! ## 1. Operational composition on admitted inputs (H8-15c, l. 31) -/

/-- **Operational composition on admitted inputs, proved** (generated; ledger G1.comp, given
S0.*, S1.wire, L.hMGU and L.encoding; #58 record 7342327667, H8-15c, l. 31: "toFun_comp gives
congruence (HMGU)"): `constraintCompiler_composition`. In #498's bundled category the function of
a composite, an execution of the wired cut, is the composite of the functions
(`CaseHom.toFun_comp`, under `HMGU`). So the composite keeps the admitted values when its factors
do, and two composites agree on the admitted inputs when their factors agree on admitted values,
the first factor's values being admitted. The systems enter through their admitted values only.
It uses `Classical.choice`, through `CaseHom.comp` and `CaseHom.toFun`. Moved here from
`CaseTyped.ConstraintCompilerProofs`, its name and its proof unchanged (the review of #530,
item 8). -/
theorem constraintCompiler_composition_holds : constraintCompiler_composition := by
  intro hMGU S T U cs ds es f f' g g' hf hg hff' hgg' x hx
  rw [CaseHom.toFun_comp hMGU f g, CaseHom.toFun_comp hMGU f' g']
  refine ⟨hg _ (hf x hx), ?_⟩
  show g.toFun (f.toFun x) = g'.toFun (f'.toFun x)
  rw [← hff' x hx, hgg' _ (hf x hx)]

/-! ## 2. The equality, the identity and composition on the preserving arrows -/

namespace WellScopedSystem

/-- **An admitted value is a value of the object's sort** (support; ledger S0.pres). -/
theorem Admitted.isValue {A : WellScopedSystem} {v : Term signature} (h : A.Admitted v) :
    IsValue genSignature A.sort v :=
  h.1

/-- **The sort of an object is inhabited** (support; ledger S0.pres; H8-15c, l. 31, "generated
ambient target is inhabited"): it has the value of every record (#530's
`RecordShape.isValue_value`), whatever the constraints and whether or not any value is admitted.
No axiom of choice. -/
theorem exists_isValue (A : WellScopedSystem) : ∃ v, IsValue genSignature A.sort v :=
  ⟨A.shape.value fun _ => 0, A.shape.isValue_value _⟩

/-- **The equality is reflexive** (support; ledger G1.comp). -/
theorem sameOnAdmitted_refl (A : WellScopedSystem) {τ : CaseSort genSignature.Base}
    (f : CaseHom A.sort τ) : A.SameOnAdmitted f f :=
  fun _ _ => rfl

/-- **The equality is symmetric** (support; ledger G1.comp). -/
theorem SameOnAdmitted.symm {A : WellScopedSystem} {τ : CaseSort genSignature.Base}
    {f g : CaseHom A.sort τ} (h : A.SameOnAdmitted f g) : A.SameOnAdmitted g f :=
  fun x hx => (h x hx).symm

/-- **The equality is transitive** (support; ledger G1.comp). -/
theorem SameOnAdmitted.trans {A : WellScopedSystem} {τ : CaseSort genSignature.Base}
    {f g h : CaseHom A.sort τ} (hfg : A.SameOnAdmitted f g) (hgh : A.SameOnAdmitted g h) :
    A.SameOnAdmitted f h :=
  fun x hx => (hfg x hx).trans (hgh x hx)

/-- **A class identified with a preserving one is preserving** (support; ledger G1.comp; the
review of #530, item 8: "f',g' preservation follows from agreement, so no independent premise is
missing"). -/
theorem KeepsAdmitted.congr {A B : WellScopedSystem} {f g : CaseHom A.sort B.sort}
    (hf : A.KeepsAdmitted B f) (h : A.SameOnAdmitted f g) : A.KeepsAdmitted B g :=
  fun x hx => h x hx ▸ hf x hx

/-- **Two preserving arrows have one class iff they are identified** (support; ledger G1.comp):
core's `Quotient.exact` and `Quotient.sound`. -/
theorem RestrictedHom.ofRep_eq_ofRep_iff {A B : WellScopedSystem} {f g : A.PreservingArrow B} :
    RestrictedHom.ofRep f = RestrictedHom.ofRep g ↔ A.SameOnAdmitted f.1 g.1 :=
  ⟨fun h => Quotient.exact (s := A.restrictedSetoid B) h,
    fun h => Quotient.sound (s := A.restrictedSetoid B) h⟩

/-- **The identity class keeps the admitted values** (support; ledger G1.comp): its function is
the identity (#498's `CaseHom.toFun_id`). -/
theorem keepsAdmitted_id (A : WellScopedSystem) : A.KeepsAdmitted A (CaseHom.id A.sort) := by
  intro x hx
  rw [CaseHom.toFun_id]
  exact hx

/-- **The composite of two preserving arrows is preserving** (support; ledger G1.comp, given
L.hMGU; H8-15c, l. 31): `constraintCompiler_composition_holds` at the objects' shapes and
constraints, with each class identified with itself. -/
theorem keepsAdmitted_comp (hMGU : HMGU) {A B C : WellScopedSystem} {f : CaseHom A.sort B.sort}
    {g : CaseHom B.sort C.sort} (hf : A.KeepsAdmitted B f) (hg : B.KeepsAdmitted C g) :
    A.KeepsAdmitted C (CaseHom.comp hMGU f g) :=
  fun x hx => (constraintCompiler_composition_holds hMGU A.shape B.shape C.shape A.constraints
    B.constraints C.constraints f f g g hf hg (fun _ _ => rfl) (fun _ _ => rfl) x hx).1

/-- **Composition respects the equality in each argument** (support; ledger G1.comp, given
L.hMGU; H8-15c, l. 31, "toFun_comp gives congruence (HMGU)"):
`constraintCompiler_composition_holds` at the objects' shapes and constraints. -/
theorem sameOnAdmitted_comp (hMGU : HMGU) {A B C : WellScopedSystem}
    {f f' : CaseHom A.sort B.sort} {g g' : CaseHom B.sort C.sort} (hf : A.KeepsAdmitted B f)
    (hg : B.KeepsAdmitted C g) (hff' : A.SameOnAdmitted f f') (hgg' : B.SameOnAdmitted g g') :
    A.SameOnAdmitted (CaseHom.comp hMGU f g) (CaseHom.comp hMGU f' g') :=
  fun x hx => (constraintCompiler_composition_holds hMGU A.shape B.shape C.shape A.constraints
    B.constraints C.constraints f f' g g' hf hg hff' hgg' x hx).2

/-! ## 3. The comparison with functions on the admitted values -/

/-- **Every function between the admitted values is the restriction of a preserving arrow**
(support; ledger G1.cmor; #58 record 7342327667, H8-15c, l. 31: "toFun_surjective realizes default
extensions since generated ambient target is inhabited"; the review of #530, item 10). The
function is extended to every value of the source's sort, by itself on the admitted values and by
a default value of the target's sort elsewhere; that sort is inhabited (`exists_isValue`'s
witness). The extension is the function of a class by the finite realisation of the base (#498's
`CaseHom.toFun_surjective`, through #495's ground split). The class keeps the admitted values
because on them it is the given function, whose values are admitted. Whether a value is admitted
is decided classically. -/
theorem exists_preservingArrow_restrict_eq {A B : WellScopedSystem}
    (φ : A.AdmittedSet → B.AdmittedSet) : ∃ f : A.PreservingArrow B, restrict f = φ := by
  let d : ValueSet B.sort := ⟨B.shape.value fun _ => 0, B.shape.isValue_value _⟩
  let ψ : ValueSet A.sort → ValueSet B.sort := fun x =>
    @dite _ (A.Admitted x.1) (Classical.propDecidable _)
      (fun h => ⟨(φ ⟨x.1, h⟩).1, (φ ⟨x.1, h⟩).2.1⟩) (fun _ => d)
  obtain ⟨f, hf⟩ := CaseHom.toFun_surjective ψ
  have hψ : ∀ (x : ValueSet A.sort) (h : A.Admitted x.1),
      (f.toFun x).1 = (φ ⟨x.1, h⟩).1 := by
    intro x h
    rw [hf]
    show (@dite _ (A.Admitted x.1) (Classical.propDecidable _)
      (fun h => (⟨(φ ⟨x.1, h⟩).1, (φ ⟨x.1, h⟩).2.1⟩ : ValueSet B.sort)) (fun _ => d)).1 = _
    rw [dite_eq_left h]
  refine ⟨⟨f, fun x hx => ?_⟩, funext fun x => Subtype.ext ?_⟩
  · show B.Admitted (f.toFun x).1
    rw [hψ x hx]
    exact (φ ⟨x.1, hx⟩).2
  · exact hψ ⟨x.1, x.2.1⟩ x.2

/-- **Two preserving arrows are identified iff they have one restriction** (support; ledger
G1.cmor; H8-14d, l. 38): both say that the two functions agree at every admitted value of the
source. -/
theorem sameOnAdmitted_iff_restrict_eq {A B : WellScopedSystem} (f g : A.PreservingArrow B) :
    A.SameOnAdmitted f.1 g.1 ↔ restrict f = restrict g :=
  ⟨fun h => funext fun x => Subtype.ext (by
      have h' := congrArg Subtype.val (h ⟨x.1, x.2.1⟩ x.2)
      exact h'),
    fun h x hx => Subtype.ext (by
      have h' := congrArg Subtype.val (congrFun h ⟨x.1, hx⟩)
      exact h')⟩

/-- **The restriction of the identity class is the identity function** (support; ledger G1.cmor):
#498's `CaseHom.toFun_id`. -/
theorem restrict_id (A : WellScopedSystem) (h : A.KeepsAdmitted A (CaseHom.id A.sort)) :
    restrict (A := A) (B := A) ⟨CaseHom.id A.sort, h⟩ = fun x => x :=
  funext fun x => Subtype.ext (by
    have h' := congrArg Subtype.val (congrFun (CaseHom.toFun_id A.sort) ⟨x.1, x.2.1⟩)
    exact h')

/-- **The restriction of a composite is the composite of the restrictions** (support; ledger
G1.cmor, given L.hMGU): #498's `CaseHom.toFun_comp`. -/
theorem restrict_comp (hMGU : HMGU) {A B C : WellScopedSystem} (f : A.PreservingArrow B)
    (g : B.PreservingArrow C) (h : A.KeepsAdmitted C (CaseHom.comp hMGU f.1 g.1)) :
    restrict (A := A) (B := C) ⟨CaseHom.comp hMGU f.1 g.1, h⟩ =
      fun x => restrict g (restrict f x) :=
  funext fun x => Subtype.ext (by
    have h' := congrArg Subtype.val (congrFun (CaseHom.toFun_comp hMGU f.1 g.1) ⟨x.1, x.2.1⟩)
    exact h')

/-! ## 4. Empty admitted sets -/

/-- **The ambient hom-type between two objects' sorts is inhabited** (support; ledger G1.comp):
a constant function to a value of the target's sort is the function of a class (#498's
`CaseHom.toFun_surjective`). So no ambient hom-type is empty, whatever the systems admit. -/
theorem nonempty_caseHom (A B : WellScopedSystem) : Nonempty (CaseHom A.sort B.sort) :=
  let ⟨f, _⟩ := CaseHom.toFun_surjective (A := A.sort) (B := B.sort)
    fun _ => ⟨B.shape.value fun _ => 0, B.shape.isValue_value _⟩
  ⟨f⟩

/-- **With no admitted value in the source, the hom-type has exactly one element** (support;
ledger G1.comp; H8-15c, l. 31, "Empty source allowed"; the review of #530, item 10): a class
exists (`nonempty_caseHom`), every class keeps the admitted values, there being none to keep, and
any two are identified, there being none to compare at. -/
theorem restrictedHom_unique_of_empty {A B : WellScopedSystem} (hA : ∀ v, ¬ A.Admitted v) :
    ∃ p : A.RestrictedHom B, ∀ q : A.RestrictedHom B, q = p := by
  obtain ⟨f⟩ := nonempty_caseHom A B
  refine ⟨RestrictedHom.ofRep ⟨f, fun x hx => absurd hx (hA _)⟩, fun q => ?_⟩
  exact Quotient.inductionOn q fun g =>
    Quotient.sound (s := A.restrictedSetoid B) fun x hx => absurd hx (hA _)

/-- **No class keeps the admitted values from an admitted value to none** (support; ledger
G1.comp; H8-15c, l. 31, "nonempty-to-empty no preserving map"): it would send the admitted value
to an admitted one. -/
theorem not_keepsAdmitted_of_empty {A B : WellScopedSystem} (hA : ∃ v, A.Admitted v)
    (hB : ∀ v, ¬ B.Admitted v) (f : CaseHom A.sort B.sort) : ¬ A.KeepsAdmitted B f :=
  fun hf => let ⟨v, hv⟩ := hA; hB _ (hf ⟨v, hv.isValue⟩ hv)

/-! ## 5. The category on the classes, under `HMGU` -/

namespace RestrictedHom

variable {A B C D : WellScopedSystem}

/-- **The identity class of an object** (support; ledger G1.comp): the class of the identity
class of its sort, #498's `CaseHom.id`, which keeps the admitted values (`keepsAdmitted_id`). -/
def id (A : WellScopedSystem) : A.RestrictedHom A :=
  ofRep ⟨CaseHom.id A.sort, keepsAdmitted_id A⟩

/-- **Composition on the classes, under `HMGU`** (support; ledger G1.comp, given S0.*, S1.wire and
L.hMGU): the class of the ambient composite of two preserving arrows, #498's `CaseHom.comp`, by an
execution of the wired cut. It is preserving (`keepsAdmitted_comp`), and its class does not depend
on the representatives (`sameOnAdmitted_comp`). `f` comes first, as in `CaseHom.comp`. -/
noncomputable def comp (hMGU : HMGU) : A.RestrictedHom B → B.RestrictedHom C → A.RestrictedHom C :=
  Quotient.lift₂
    (fun f g => ofRep ⟨CaseHom.comp hMGU f.1 g.1, keepsAdmitted_comp hMGU f.2 g.2⟩)
    fun f g _ _ hf hg => Quotient.sound (s := A.restrictedSetoid C)
      (sameOnAdmitted_comp hMGU f.2 g.2 hf hg)

/-- **The composite of two classes is the class of the ambient composite** (support; ledger
G1.comp, given S0.*, S1.wire and L.hMGU), for any representatives, by definition. -/
theorem comp_ofRep (hMGU : HMGU) (f : A.PreservingArrow B) (g : B.PreservingArrow C)
    (h : A.KeepsAdmitted C (CaseHom.comp hMGU f.1 g.1)) :
    comp hMGU (ofRep f) (ofRep g) = ofRep ⟨CaseHom.comp hMGU f.1 g.1, h⟩ :=
  rfl

/-- **The identity class is a left unit** (support; ledger G1.comp, given S0.*, S1.wire and
L.hMGU): #498's `CaseHom.id_comp`. -/
theorem id_comp (hMGU : HMGU) (p : A.RestrictedHom B) : comp hMGU (id A) p = p :=
  Quotient.inductionOn p fun f => Quotient.sound (s := A.restrictedSetoid B) fun x _ =>
    congrFun (congrArg CaseHom.toFun (CaseHom.id_comp hMGU f.1)) x

/-- **The identity class is a right unit** (support; ledger G1.comp, given S0.*, S1.wire and
L.hMGU): #498's `CaseHom.comp_id`. -/
theorem comp_id (hMGU : HMGU) (p : A.RestrictedHom B) : comp hMGU p (id B) = p :=
  Quotient.inductionOn p fun f => Quotient.sound (s := A.restrictedSetoid B) fun x _ =>
    congrFun (congrArg CaseHom.toFun (CaseHom.comp_id hMGU f.1)) x

/-- **Composition on the classes is associative** (support; ledger G1.comp, given S0.*, S1.wire
and L.hMGU): #498's `CaseHom.comp_assoc`. -/
theorem comp_assoc (hMGU : HMGU) (p : A.RestrictedHom B) (q : B.RestrictedHom C)
    (r : C.RestrictedHom D) : comp hMGU (comp hMGU p q) r = comp hMGU p (comp hMGU q r) :=
  Quotient.inductionOn₃ p q r fun f g h => Quotient.sound (s := A.restrictedSetoid D) fun x _ =>
    congrFun (congrArg CaseHom.toFun (CaseHom.comp_assoc hMGU f.1 g.1 h.1)) x

end RestrictedHom

/-- **The restricted category of well-scoped systems, as category data** (support; ledger G1.comp,
given S0.*, S1.wire and L.hMGU; H8-15c, l. 31, "an external restricted category construction
using existing comparison"): `LocalisedStellar.CategoryData`, whose `comp g f` is `g ∘ f`, so
`RestrictedHom.comp hMGU f g`. Its objects are the well-scoped systems, supplied data, and its
arrows the classes of preserving arrows under the equality on the admitted source. `HMGU` is its
parameter, the existence of composites, as it is #498's `caseArrowCategory`'s. -/
noncomputable def restrictedCategory (hMGU : HMGU) : LocalisedStellar.CategoryData where
  Obj := WellScopedSystem
  Hom := RestrictedHom
  comp g f := RestrictedHom.comp hMGU f g
  id := RestrictedHom.id
  id_comp f := RestrictedHom.comp_id hMGU f
  comp_id f := RestrictedHom.id_comp hMGU f
  assoc h g f := (RestrictedHom.comp_assoc hMGU f g h).symm

end WellScopedSystem

/-! ## 6. The statements -/

/-- **The equality is an equivalence relation, proved** (generated; ledger G1.comp, given S0.* and
L.encoding; H8-14d, l. 38): `constraintCompiler_restricted_equivalence`, by
`WellScopedSystem.sameOnAdmitted_refl`, `WellScopedSystem.SameOnAdmitted.symm`,
`WellScopedSystem.SameOnAdmitted.trans`, `WellScopedSystem.KeepsAdmitted.congr` and
`WellScopedSystem.RestrictedHom.ofRep_eq_ofRep_iff`. No `HMGU`. -/
theorem constraintCompiler_restricted_equivalence_holds :
    constraintCompiler_restricted_equivalence :=
  fun A _ => ⟨A.sameOnAdmitted_refl, fun _ _ h => h.symm, fun _ _ _ h h' => h.trans h',
    fun _ _ hf h => hf.congr h, fun _ _ => WellScopedSystem.RestrictedHom.ofRep_eq_ofRep_iff⟩

/-- **Identities, proved** (generated; ledger G1.comp, given S0.* and L.encoding):
`constraintCompiler_restricted_identity`, by `WellScopedSystem.keepsAdmitted_id`. No `HMGU`. -/
theorem constraintCompiler_restricted_identity_holds : constraintCompiler_restricted_identity :=
  WellScopedSystem.keepsAdmitted_id

/-- **Composition, proved** (generated; ledger G1.comp, given S0.*, S1.wire, L.hMGU and
L.encoding; H8-15c, l. 31): `constraintCompiler_restricted_composition`. The composite is
preserving (`WellScopedSystem.keepsAdmitted_comp`), its restriction is the composite of the
restrictions (`WellScopedSystem.restrict_comp`), and composition respects the equality
(`WellScopedSystem.sameOnAdmitted_comp`): `constraintCompiler_composition_holds` read on objects,
with #498's `CaseHom.toFun_comp`. -/
theorem constraintCompiler_restricted_composition_holds :
    constraintCompiler_restricted_composition :=
  fun hMGU _ _ _ _ _ _ _ hf hg =>
    ⟨⟨WellScopedSystem.keepsAdmitted_comp hMGU hf hg,
        WellScopedSystem.restrict_comp hMGU ⟨_, hf⟩ ⟨_, hg⟩ _⟩,
      WellScopedSystem.sameOnAdmitted_comp hMGU hf hg⟩

/-- **The laws, proved** (generated; ledger G1.comp, given S0.*, S1.wire, L.hMGU and L.encoding):
`constraintCompiler_restricted_laws`. #498's `CaseHom.id_comp`, `CaseHom.comp_id` and
`CaseHom.comp_assoc` are equations of classes, so the two sides have one function. -/
theorem constraintCompiler_restricted_laws_holds : constraintCompiler_restricted_laws :=
  fun hMGU _ _ _ _ f g h =>
    ⟨fun x _ => congrFun (congrArg CaseHom.toFun (CaseHom.id_comp hMGU f)) x,
      fun x _ => congrFun (congrArg CaseHom.toFun (CaseHom.comp_id hMGU f)) x,
      fun x _ => congrFun (congrArg CaseHom.toFun (CaseHom.comp_assoc hMGU f g h)) x⟩

/-- **The comparison with functions on the admitted values, proved** (generated; ledger G1.cmor,
given S0.* and L.encoding; H8-15c, l. 31; H8-14d, l. 38):
`constraintCompiler_restricted_functions`. Realisation is
`WellScopedSystem.exists_preservingArrow_restrict_eq`, which uses the finite realisation of the
base, #498's `CaseHom.toFun_surjective`, and the inhabited sort of the target, #530's
`RecordShape.isValue_value`; the equality is `WellScopedSystem.sameOnAdmitted_iff_restrict_eq`;
the identity is `WellScopedSystem.restrict_id`. No `HMGU`. -/
theorem constraintCompiler_restricted_functions_holds : constraintCompiler_restricted_functions :=
  ⟨fun _ _ => ⟨WellScopedSystem.exists_preservingArrow_restrict_eq,
      WellScopedSystem.sameOnAdmitted_iff_restrict_eq⟩,
    WellScopedSystem.restrict_id⟩

/-- **An empty admitted source, proved** (generated; ledger G1.comp, given S0.* and L.encoding;
H8-15c, l. 31; the review of #530, item 10): `constraintCompiler_restricted_emptySource`. The
sort is inhabited (`WellScopedSystem.exists_isValue`); every class keeps the admitted values and
any two are identified, vacuously; and the hom-type has exactly one element
(`WellScopedSystem.restrictedHom_unique_of_empty`). About supplied systems and restricted classes
of ambient arrows only. No `HMGU`. -/
theorem constraintCompiler_restricted_emptySource_holds :
    constraintCompiler_restricted_emptySource :=
  fun A _ hA => ⟨A.exists_isValue, fun _ _ hx => absurd hx (hA _),
    fun _ _ _ hx => absurd hx (hA _), WellScopedSystem.restrictedHom_unique_of_empty hA⟩

/-- **A nonempty admitted source and an empty admitted target, proved** (generated; ledger
G1.comp, given S0.* and L.encoding; H8-15c, l. 31; the review of #530, item 10):
`constraintCompiler_restricted_emptyTarget`. The ambient hom-type is inhabited
(`WellScopedSystem.nonempty_caseHom`), no class keeps the admitted values
(`WellScopedSystem.not_keepsAdmitted_of_empty`), and so the hom-type, whose elements are classes
of preserving arrows, is empty. No `HMGU`. -/
theorem constraintCompiler_restricted_emptyTarget_holds :
    constraintCompiler_restricted_emptyTarget :=
  fun A B hA hB => ⟨WellScopedSystem.nonempty_caseHom A B,
    WellScopedSystem.not_keepsAdmitted_of_empty hA hB,
    fun p => Quotient.inductionOn (motive := fun _ => False) p fun f =>
      WellScopedSystem.not_keepsAdmitted_of_empty hA hB f.1 f.2⟩

/-- **The restricted category, bundled as data, under `HMGU`, proved** (generated; ledger G1.comp,
given S0.*, S1.wire, L.hMGU and L.encoding; H8-15c, l. 31; the review of #530, item 10):
`constraintCompiler_restricted_bundled`, by the record `WellScopedSystem.restrictedCategory`, with
the identity maps for `obj` and `hom`. Its identity and its composition are those of the
statement by definition (`WellScopedSystem.RestrictedHom.id`,
`WellScopedSystem.RestrictedHom.comp_ofRep`); the two clauses on empty admitted sets are
`WellScopedSystem.restrictedHom_unique_of_empty` and
`constraintCompiler_restricted_emptyTarget_holds`. -/
theorem constraintCompiler_restricted_bundled_holds : constraintCompiler_restricted_bundled :=
  fun hMGU => ⟨WellScopedSystem.restrictedCategory hMGU, fun A => A, fun _ _ p => p,
    ⟨fun _ _ h => h, fun O => ⟨O, rfl⟩⟩,
    fun _ _ => ⟨fun _ _ h => h, fun r => ⟨r, rfl⟩⟩,
    fun _ _ => rfl,
    fun _ _ _ _ _ _ => rfl,
    fun _ _ hA => WellScopedSystem.restrictedHom_unique_of_empty hA,
    fun A B hA hB => (constraintCompiler_restricted_emptyTarget_holds A B hA hB).2.2⟩

end TranscendentalSyntax.MLL.CaseTyped
