import Experiments.CaseTyped.ConstraintCompilerChecked
import Experiments.CaseTyped.ArrowCategory

/-!
# R_c⁺: the restricted category of well-scoped systems, statement first (H8-15c, H8-14d)

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module holds what the finite local constraint compiler
(`CaseTyped.ConstraintCompiler`, #530) states about #498's category of case-defined arrows
(`CaseTyped.ArrowCategory`): operational composition on admitted inputs, which #530 stated, and
the restricted category that H8-15c and H8-14d describe and the review of #530 asks to finish
(review 6164795280, items 8 and 10). It is a statement-first specification: every result is a
`def … : Prop`, stated here before any proof, and since **proved**, each by its `_holds` theorem, in
`CaseTyped.ConstraintCompilerCategoryProofs`: `constraintCompiler_composition`, which #530 proved,
and the eight statements on the restricted category. Nothing is proved in this module but what a
definition needs, and no existing statement changes.

**Since the review of #535** (review 6166690965, items 3 and 4), the comparison with functions is
also stated at the quotient, statement first: the map from the hom-type of the restricted category
to the functions between the admitted values, the category of those functions, and two statements,
10 and 11 below, which were stated here before any proof and are since **proved**, in
`CaseTyped.ConstraintCompilerCategoryProofs`. They are what a fully faithful functor from the
restricted category to the category of functions needs.

**Why it is a module of its own.** The review of #530 decides it (item 8): "I recommend moving the
composition target and proof to a separate RestrictedArrows/ConstraintCompilerCategory module,
with compatibility names preserved, before adding the rest of H8-15c. The compiler specification,
arithmetic, proof of admission, and classification should not depend on ArrowCategory just for
this single theorem." So `constraintCompiler_composition` is here, moved from
`CaseTyped.ConstraintCompiler` with its name and its statement, and `CaseTyped.ConstraintCompiler`
no longer imports `CaseTyped.ArrowCategory`.

**Two things are kept apart,** as in `CaseTyped.ConstraintCompiler`.
- *What is supplied*: the objects. A well-scoped system (`WellScopedSystem`,
  `CaseTyped.ConstraintCompilerChecked`) is two finite lists with a proof; its admitted values are
  those that its compiled guards admit. The restriction itself is external: which ambient classes
  are kept, and when two are identified, are defined here from the admitted values, as H8-15c
  says ("an external restricted category construction using existing comparison"). The category
  of the functions between admitted sets, the target of the comparison since the review of #535,
  is supplied too: its objects are the same systems, and its arrows are functions.
- *What the pole gives*: the ambient arrows, #498's `≃_c`-classes of case-defined arrows, with
  their composition by execution and their comparison with functions (`CaseHom`, `CaseHom.comp`,
  `CaseHom.toFun`); and the classification of the members of an object's guarded behaviour, which
  is #520's, read by #530. Neither is stated again here.

**What it defines.**
- *The admitted values of an object, as a type* (`WellScopedSystem.AdmittedSet`).
- *A class keeps the admitted values* (`WellScopedSystem.KeepsAdmitted`): its function sends
  admitted values of the source to admitted values of the target. The preserving arrows are the
  ambient classes that do (`WellScopedSystem.PreservingArrow`).
- *The equality* (`WellScopedSystem.SameOnAdmitted`; H8-14d, l. 38): two ambient classes are
  identified when their functions agree on the admitted values of the source.
- *The arrows of the restricted category* (`WellScopedSystem.restrictedSetoid`,
  `WellScopedSystem.RestrictedHom`, `WellScopedSystem.RestrictedHom.ofRep`): the classes of the
  preserving arrows under that equality. The quotient is taken for the bundle, which needs
  hom-types with Lean's equality; the other statements are on the preserving arrows.
- *The restriction of a preserving arrow* (`WellScopedSystem.restrict`): its function between the
  admitted values.
- *The function of a class* (`WellScopedSystem.RestrictedHom.toFunction`; the review of #535,
  item 3): the map from the hom-type of the restricted category to the functions between the
  admitted values, the restriction of any arrow of the class, by `Quotient.lift`.
- *The category of the functions between admitted sets*
  (`WellScopedSystem.admittedFunctionCategory`): a `LocalisedStellar.CategoryData` with the
  well-scoped systems as objects and the functions between their admitted values as arrows. It is
  supplied: the target of the comparison, defined here because the base has none with these
  objects. It is not the table category's `tableFunctionCategory`.

**What it states.** Each is a `Prop`; none is proved here. All eleven are proved, each by its
`_holds` theorem, in `CaseTyped.ConstraintCompilerCategoryProofs`: the nine of #530 and of its
review, and the two of the review of #535, 10 and 11.
1. `constraintCompiler_composition` (H8-15c, l. 31): operational composition on admitted
   inputs, on shapes and lists of constraints. For classes of case-defined arrows between the
   sorts of three shapes that keep the admitted values, equality on the admitted inputs is a
   congruence for composition by execution, under `HMGU`.
2. `constraintCompiler_restricted_equivalence`: the equality is an equivalence relation, a class
   identified with a preserving one is preserving, and two preserving arrows have one class iff
   they are identified.
3. `constraintCompiler_restricted_identity`: the identity class keeps the admitted values.
4. `constraintCompiler_restricted_composition`: under `HMGU`, the composite of two preserving
   arrows is preserving, its restriction is the composite of the restrictions, and composition
   respects the equality in each argument. This is `constraintCompiler_composition` read on
   objects.
5. `constraintCompiler_restricted_laws`: under `HMGU`, the unit laws and associativity, up to the
   equality, from #498's laws.
6. `constraintCompiler_restricted_functions`: the comparison with functions. Every function from
   the admitted values of one object to those of another is the restriction of a preserving
   arrow; two preserving arrows are identified iff they have one restriction; and the identity's
   restriction is the identity function.
7. `constraintCompiler_restricted_emptySource`: an object with no admitted value has exactly one
   class of preserving arrows to every object; and its sort is inhabited.
8. `constraintCompiler_restricted_emptyTarget`: from an object with an admitted value to an object
   with none there is no preserving arrow, although the ambient hom-type is inhabited.
9. `constraintCompiler_restricted_bundled`: under `HMGU`, a `LocalisedStellar.CategoryData` whose
   objects are the well-scoped systems and whose arrows are the classes of preserving arrows, with
   the identity classes, composition by the ambient composite, and the two statements above.
10. `constraintCompiler_restricted_toFunction`: the function of the class of a preserving arrow
    is that arrow's restriction, and the map from classes to functions between the admitted
    values is injective and surjective.
11. `constraintCompiler_restricted_functorial`: the function of the class of the identity class
    is the identity function, and, under `HMGU`, the function of the class of an ambient
    composite is the composite of the two classes' functions.

Statements 10 and 11 are the `inj`, `surj`, `map_id` and `map_comp` of a
`LocalisedStellar.FullyFaithfulTransfer` from the restricted category to
`WellScopedSystem.admittedFunctionCategory`, the identity on objects, read at the classes'
representatives. The record itself is `CaseTyped.ConstraintCompilerCategoryProofs`'s, where the
restricted category's record is: `WellScopedSystem.restrictedFunctionTransfer`. `HMGU` enters in
the restricted category's composition only.

**The object with no admitted value.** In this category an object with no admitted value has
exactly one arrow to every object. That is a statement about well-scoped systems, which are
supplied data, and about restricted classes of ambient arrows. It is not an initial object among
the members of a sequent, not an internal empty type, and not type formation: the ambient sort of
that object is inhabited, its ambient hom-types are inhabited, and nothing of R_c⁺ is made empty.
It does not conflict with #534's theorem that no generated type is initial
(`CaseTyped.NoInitialObject`), which is about #498's category of the ambient classes between
generated types. The review of #535 asks to name this at the bundled category (item 4): the
theorem is `WellScopedSystem.restrictedCategory_unique_of_empty`, in
`CaseTyped.ConstraintCompilerCategoryProofs`, where the record is. Its statement is the last
clause of `constraintCompiler_restricted_emptySource`, stated here in #535, read at
`WellScopedSystem.restrictedCategory`.

**Source contract.** The #58 records, by comment id, with the lines of the comment body.
- H8-15 (7342327667), §c, l. 31: "For admitted subsets and ambient CaseHom, restrict to
  subset-preserving maps then quotient by equality on admitted inputs; toFun_comp gives congruence
  (HMGU), toFun_surjective realizes default extensions since generated ambient target is
  inhabited. Empty source allowed, nonempty-to-empty no preserving map. This is an external
  restricted category construction using existing comparison, not a native empty CaseArrow or a
  proof of raw stellar substitution stability."
- H8-14 (7341973333), §d, l. 38: "For valid ambient CaseHom f,g preserving subsets, define f∼_S g
  iff ∀ x∈S, toFun f x=toFun g x. toFun_comp proves congruence because f,g send admitted inputs
  into admitted target; toFun_surjective realizes every finite admitted map by arbitrary default
  extension on invalid inputs (ambient inhabited); toFun_injective and existing comp/id equations
  control ambient comparison, but restricted equality is new and generally coarser than ambient
  EquivC. … (5) restriction Setoid/comp congruence/empty behaviour category … selected cut
  existence and quotient composition explicitly HMGU. No native empty arrows."
- The correction (7343109274): H8-15a–c stand as hand arguments. This module states part c's
  restricted quotient, which `CaseTyped.ConstraintCompilerCategoryProofs` proves.
- The review of #530 (review 6164795280): item 8, quoted above, and "This is the congruence for an
  EXTERNAL restriction of CaseHom, not closure for arbitrary raw guarded arrows or a selected table
  cut theorem"; item 10: "In parallel finish the restricted category: subtype of preserving
  ambient arrows, equality on admitted source, identity/composition laws, and realization by
  extending any map on the admitted subset to an inhabited ambient target using finite
  realization. Empty admitted source has unique class; nonempty-to-empty no preserving map."
- The review of #520, its item 5: "then operational composition on admitted inputs".
- The review of #535 (review 6166690965), item 3: "Next expose the actual quotient-level map
  RestrictedHom → (A.AdmittedSet → B.AdmittedSet) by Quotient.lift, prove bijective and id/comp
  preservation by induction, and bundle a hom equivalence and comparison functor. The existing
  restricted_bundled theorem is an existence statement for CategoryData with its own hom-types,
  not that comparison functor. … Do not generalize unrestricted function realization to N, where
  ambient PM fullness fails (#531)"; and item 4: "The initiality claim for supplied empty systems
  is valid; no conflict with #534's no-initial-generated-type theorem. Export a named empty-system
  initiality corollary at CategoryData if useful. … Do not identify restricted equality with
  native EquivC or claim strict category isomorphism on objects."
- `LocalisedStellar.CategoryData`'s `FullyFaithfulTransfer`: "a fully faithful functor between the
  categories reindexed on `I`", whose four fields on arrows statements 10 and 11 are.
- #498's `CaseTyped.ArrowCategory`: `CaseHom`, `CaseHom.id`, `CaseHom.comp`, `CaseHom.toFun`, and
  the record `LocalisedStellar.CategoryData`.

**What is not claimed.**
- Any proof in this module: the statements are proved in
  `CaseTyped.ConstraintCompilerCategoryProofs`.
- An initial object among the members of a sequent, an internal empty type, or type formation:
  see "The object with no admitted value".
- A native empty arrow, or an arrow defined on the admitted values alone: every arrow here is a
  class of ambient case-defined arrows, defined on all the values of an inhabited sort.
- A raw symbolic compilation of arrows: nothing compiles guards or constraints to case-defined
  arrows, and a preserving arrow is not required to be given by a map of records.
- A comparison with the finite table category of `CaseTyped.TableCategory`: none is stated. It is
  a later step of its own. `WellScopedSystem.admittedFunctionCategory` is not that track's
  `tableFunctionCategory`, and nothing relates the two, nor either to finite sets by their number
  of elements.
- An equivalence of categories as one theorem, a functor back, a natural isomorphism, or an
  inverse of the map from classes to functions: the map is stated injective and surjective, and no
  inverse is chosen.
- That the restricted equality is `≃_c`: it is the equality of functions on the admitted source,
  coarser than the equality of the ambient classes (`Fixtures.fixtureRestrictedArrows`).
- An identification of two objects: the comparison is the identity on objects, the well-scoped
  systems on both sides, and two systems with the same admitted values stay two objects.
- A realisation of functions at a type that is not generated: surjectivity is #498's finite
  realisation at generated types, and nothing is said at `N`, where the ambient comparison with
  functions is not full (#531).
- Closure for arbitrary raw guarded arrows, a selected table cut theorem, or raw stellar
  substitution stability (the review of #530, item 8; H8-15c, l. 31).
- Anything of H8-15b: no law family, no count and no selector compilation.
- Encoding independence: none beyond what #530 has.
- That `HMGU` is needed: it is a hypothesis of the existence of composites only, as it is an
  argument of `CaseHom.comp`; the identities, the equality, the comparison with functions and the
  two statements on empty admitted sets do not take it.
- Anything about dependent or higher types, or about univalence.

**Choices made here,** where the sources leave something open.
- *Objects are well-scoped systems*, not shapes with arbitrary lists: exact admission then
  identifies the admitted values with the satisfying ones, with no side hypothesis
  (`constraintCompiler_checked_admitted`). Two systems with the same admitted values are two
  objects; nothing here identifies them.
- *Arrows are classes of `CaseHom`*, already quotients by `≃_c`, so the restricted equality is a
  second, coarser identification, of classes; `≃_c` is not redefined.
- *The equality reads the source only*: its target may be any sort, so that the laws are stated
  without asking the composites to be preserving.
- *The quotient is core's `Quotient`* of the subtype of preserving arrows, as #498's `CaseHom` is
  built; it is used by the bundle, and by the two class counts.
- *The comparison is on the preserving arrows*, with functions between the subtypes of admitted
  values, and FinSet as an oracle only: no equivalence of categories is stated as one theorem.
  Since the review of #535 it is also a map on the hom-types, with a category of its own for its
  target.
- *The map on classes is well defined by a proof in its definition*, two lines that read the
  equality on the admitted source at each admitted value; the lemma that says so,
  `WellScopedSystem.sameOnAdmitted_iff_restrict_eq`, is the proofs module's.
- *The category of functions has the well-scoped systems as its objects*, not their admitted sets
  as types and not their cardinalities: the comparison is then the identity on objects, and no
  choice of a system for a set is made.
- *Statements 10 and 11 are at representatives*, as statement 9's clauses on the identity and the
  composite are: the identity and the composition of classes are defined with the proofs, where
  the two statements are read on the classes and bundled.
- *The bundle is stated as an existence*, of a record with its objects and arrows in bijection
  with the systems and the classes, as `tableCategoryBundled` is; the record itself is defined
  with the proofs.

**Choice.** `Classical.choice` enters through #498's `CaseHom.toFun` and `CaseHom.comp`, which
every definition and every statement of this module mentions but `WellScopedSystem.AdmittedSet`
and `WellScopedSystem.admittedFunctionCategory`, which use at most `propext` and `Quot.sound`.

**Ledger** (plan §4). Scope: base. Supplied here: the category of the functions between admitted
sets (L.encoding); the objects are `CaseTyped.ConstraintCompilerChecked`'s. Support: the admitted
values as a type (S0.pres), the preserving arrows, the equality and the hom-types (G1.comp), and
the restriction and the function of a class (G1.cmor).
Generated here, each stated here and proved in `CaseTyped.ConstraintCompilerCategoryProofs` (lean
proved), none a target row: `constraintCompiler_composition` (G1.comp, given S0.*, S1.wire, L.hMGU
and L.encoding); the statements on the equality, the identity and the two empty admitted sets
(G1.comp, given S0.* and L.encoding), on composition, the laws and the bundle (G1.comp, given
S0.*, S1.wire, L.hMGU and L.encoding), and the comparison with functions (G1.cmor, given S0.* and
L.encoding). And the two statements of the review of #535, proved there too: the function of a
class (G1.cmor, given S0.* and L.encoding) and its functoriality (G1.cmor, given S0.*, S1.wire,
L.hMGU and L.encoding).

**Imports.** `CaseTyped.ConstraintCompilerChecked`, for well-scoped systems and their admitted
values, and through it `CaseTyped.ConstraintCompiler`, for the shapes, the constraints and the
compiled guards; `CaseTyped.ArrowCategory`, for `CaseHom`, `CaseHom.id`, `CaseHom.comp`,
`CaseHom.toFun`, `ValueSet`, `HMGU` through `CaseTyped.Execution`, and
`LocalisedStellar.CategoryData`. This module imports no proof module and no calibration module
itself, and nothing of `CaseTyped.TableCategory`; `CaseTyped.ConstraintCompilerChecked` imports the
compiler's proofs since the review of #535, for its validated pullback, and nothing here uses
them.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

/-! ## Operational composition on admitted inputs (H8-15c, l. 31) -/

/-- **Operational composition on admitted inputs** (generated, proved in
`CaseTyped.ConstraintCompilerCategoryProofs`: `constraintCompiler_composition_holds`; ledger
G1.comp, given S0.*, S1.wire, L.hMGU and L.encoding; #58 record 7342327667, H8-15c, l. 31: "For
admitted subsets and ambient CaseHom, restrict to subset-preserving maps then quotient by equality
on admitted inputs; toFun_comp gives congruence (HMGU)"; record 7341973333, H8-14d, l. 38: "f∼_S g
iff ∀ x∈S, toFun f x=toFun g x"; the review of #520, item 5): under `HMGU`, for three shapes with a
system each, and classes of case-defined arrows `f, f'` from the first sort to the second and
`g, g'` from the second to the third in #498's bundled category, whose composition is by an
execution of the wired cut: if `f` and `g` send admitted values to admitted values, `f` and `f'`
agree on the admitted values of the first system and `g` and `g'` on those of the second, then the
composite of `f` and `g` sends admitted values to admitted values, and the two composites agree on
the admitted values of the first system. So equality on the admitted inputs is a congruence for
operational composition, among the classes that keep the admitted values.

This is an external restriction of the ambient category, as H8-15c says: no native empty arrow,
no arrow defined on the admitted values alone, and no compiler from guards to arrows.

It is the twelfth statement of #530's specification, moved here from `CaseTyped.ConstraintCompiler`
with its name and its statement unchanged (the review of #530, item 8). -/
def constraintCompiler_composition : Prop :=
  ∀ (hMGU : HMGU) (S T U : RecordShape) (cs ds es : List LocalConstraint)
    (f f' : CaseHom S.sort T.sort) (g g' : CaseHom T.sort U.sort),
    (∀ x : ValueSet S.sort, GuardAdmitted S.sort (S.guards cs) x.1 →
      GuardAdmitted T.sort (T.guards ds) (f.toFun x).1) →
    (∀ y : ValueSet T.sort, GuardAdmitted T.sort (T.guards ds) y.1 →
      GuardAdmitted U.sort (U.guards es) (g.toFun y).1) →
    (∀ x : ValueSet S.sort, GuardAdmitted S.sort (S.guards cs) x.1 → f.toFun x = f'.toFun x) →
    (∀ y : ValueSet T.sort, GuardAdmitted T.sort (T.guards ds) y.1 → g.toFun y = g'.toFun y) →
    ∀ x : ValueSet S.sort, GuardAdmitted S.sort (S.guards cs) x.1 →
      GuardAdmitted U.sort (U.guards es) ((CaseHom.comp hMGU f g).toFun x).1 ∧
      (CaseHom.comp hMGU f g).toFun x = (CaseHom.comp hMGU f' g').toFun x

/-! ## The restricted category: its arrows and its equality (H8-15c, l. 31; H8-14d, l. 38) -/

namespace WellScopedSystem

/-- **The admitted values of an object, as a type** (support; ledger S0.pres): the closed values
of its sort that its compiled guards admit. By exact admission they are the values that satisfy
the system (`constraintCompiler_checked_admitted`). A subset of the values of an inhabited sort,
which may be empty. -/
abbrev AdmittedSet (A : WellScopedSystem) : Type := {v : Term signature // A.Admitted v}

/-- **A class keeps the admitted values** (support; ledger G1.comp; #58 record 7342327667,
H8-15c, l. 31: "restrict to subset-preserving maps"; the review of #530, item 10: "subtype of
preserving ambient arrows"): the function of a class of case-defined arrows between the sorts of
two objects sends every admitted value of the first to an admitted value of the second. The class
is an ambient one, #498's, defined on every value of the first sort. -/
def KeepsAdmitted (A B : WellScopedSystem) (f : CaseHom A.sort B.sort) : Prop :=
  ∀ x : ValueSet A.sort, A.Admitted x.1 → B.Admitted (f.toFun x).1

/-- **The equality on the admitted source** (support; ledger G1.comp; #58 record 7341973333,
H8-14d, l. 38: "define f∼_S g iff ∀ x∈S, toFun f x=toFun g x"; H8-15c, l. 31: "quotient by
equality on admitted inputs"): two classes of case-defined arrows out of an object's sort are
identified when their functions agree on the object's admitted values. It reads the source only,
and it is coarser than the equality of classes: two different classes may agree there
(`Fixtures.fixtureRestrictedArrows`, in `CaseTyped.ConstraintCompilerCategoryCalibration`). -/
def SameOnAdmitted (A : WellScopedSystem) {τ : CaseSort genSignature.Base}
    (f g : CaseHom A.sort τ) : Prop :=
  ∀ x : ValueSet A.sort, A.Admitted x.1 → f.toFun x = g.toFun x

/-- **The preserving arrows from one object to another** (support; ledger G1.comp; the review of
#530, item 10: "subtype of preserving ambient arrows"): the classes of case-defined arrows between
the two sorts that keep the admitted values. They represent the arrows of the restricted
category. -/
abbrev PreservingArrow (A B : WellScopedSystem) : Type :=
  {f : CaseHom A.sort B.sort // A.KeepsAdmitted B f}

/-- **The equality on the preserving arrows** (support; ledger G1.comp; H8-14d, l. 38,
"restriction Setoid"): `SameOnAdmitted`, an equivalence relation, each of its three laws being
that of the equality of functions' values. -/
def restrictedSetoid (A B : WellScopedSystem) : Setoid (A.PreservingArrow B) where
  r f g := A.SameOnAdmitted f.1 g.1
  iseqv := ⟨fun _ _ _ => rfl, fun h x hx => (h x hx).symm,
    fun h h' x hx => (h x hx).trans (h' x hx)⟩

/-- **The hom-type of the restricted category** (support; ledger G1.comp; H8-15c, l. 31:
"restrict to subset-preserving maps then quotient by equality on admitted inputs"): the classes
of the preserving arrows from `A` to `B` under the equality on the admitted source. An external
quotient of a subtype of #498's hom-type; with no admitted value in `A` it has one element, and
with an admitted value in `A` and none in `B` it has none
(`constraintCompiler_restricted_emptySource`, `constraintCompiler_restricted_emptyTarget`). -/
def RestrictedHom (A B : WellScopedSystem) : Type := Quotient (A.restrictedSetoid B)

/-- **The class of a preserving arrow** (support; ledger G1.comp). -/
def RestrictedHom.ofRep {A B : WellScopedSystem} (f : A.PreservingArrow B) :
    A.RestrictedHom B :=
  Quotient.mk (A.restrictedSetoid B) f

/-- **The restriction of a preserving arrow** (support; ledger G1.cmor; the review of #530,
item 10: "realization by extending any map on the admitted subset"): the function between the
admitted values that its class's function gives. The arrow is defined on every value of the
source's sort; this is what it does on the admitted ones. -/
noncomputable def restrict {A B : WellScopedSystem} (f : A.PreservingArrow B) :
    A.AdmittedSet → B.AdmittedSet :=
  fun x => ⟨(f.1.toFun ⟨x.1, x.2.1⟩).1, f.2 ⟨x.1, x.2.1⟩ x.2⟩

/-- **The function of a class of preserving arrows, between the admitted values** (support; ledger
G1.cmor; the review of #535, review 6166690965, item 3: "Next expose the actual quotient-level map
RestrictedHom → (A.AdmittedSet → B.AdmittedSet) by Quotient.lift"): the restriction of any
preserving arrow of the class (`restrict`), core's `Quotient.lift`. It does not depend on the
arrow: two preserving arrows identified on the admitted source agree at every admitted value, so
they have one restriction. That is the first direction of
`WellScopedSystem.sameOnAdmitted_iff_restrict_eq`, which
`CaseTyped.ConstraintCompilerCategoryProofs` proves from this module's definitions; the definition
cannot use it, and reads it off the equality itself. The class is one of ambient case-defined
arrows, defined on every value of the source's sort; this is its function on the admitted
ones. -/
noncomputable def RestrictedHom.toFunction {A B : WellScopedSystem} :
    A.RestrictedHom B → A.AdmittedSet → B.AdmittedSet :=
  Quotient.lift restrict fun f g (h : A.SameOnAdmitted f.1 g.1) =>
    funext fun x => Subtype.ext (by
      have h' := congrArg Subtype.val (h ⟨x.1, x.2.1⟩ x.2)
      exact h')

/-- **The category of the functions between admitted sets** (supplied; ledger L.encoding; the
review of #535, item 3: "bundle a hom equivalence and comparison functor"): as
`LocalisedStellar.CategoryData`, its objects are the well-scoped systems, which are supplied data,
its arrows from `A` to `B` the functions from the admitted values of `A` to those of `B`
(`AdmittedSet`), with the composition and the identities of functions; the laws hold by
definition. It is the target of the comparison of the restricted category
(`constraintCompiler_restricted_toFunction`, `constraintCompiler_restricted_functorial`), defined
here because the base has none with these objects, and named for it.

It is not the table category's `tableFunctionCategory`, whose objects are the naturals: no
comparison with that category, and none with finite sets by their number of elements, is claimed.
Two systems with the same admitted values are two objects here. Its arrows are functions between
sets of closed values of inhabited sorts: nothing of R_c⁺ is formed by it. No choice, and no
`HMGU`. -/
def admittedFunctionCategory : LocalisedStellar.CategoryData where
  Obj := WellScopedSystem
  Hom A B := A.AdmittedSet → B.AdmittedSet
  comp g f := fun x => g (f x)
  id _ := fun x => x
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

end WellScopedSystem

/-! ## The statements on the restricted category -/

/-- **The equality is an equivalence relation** (generated, proved in
`CaseTyped.ConstraintCompilerCategoryProofs`: `constraintCompiler_restricted_equivalence_holds`;
ledger G1.comp, given S0.* and L.encoding; #58 record 7341973333, H8-14d, l. 38; the review of #530,
item 10, "equality on admitted source"): between the sorts of two objects,
- the equality on the admitted source is reflexive, symmetric and transitive;
- a class identified with one that keeps the admitted values keeps them;
- and two preserving arrows have one class in the hom-type iff they are identified.

*The equality* is that of the functions' values on the admitted values of the source. It is not
`≃_c`, which is the equality of the ambient classes, and no `HMGU` is used. -/
def constraintCompiler_restricted_equivalence : Prop :=
  ∀ A B : WellScopedSystem,
    (∀ f : CaseHom A.sort B.sort, A.SameOnAdmitted f f) ∧
    (∀ f g : CaseHom A.sort B.sort, A.SameOnAdmitted f g → A.SameOnAdmitted g f) ∧
    (∀ f g h : CaseHom A.sort B.sort,
      A.SameOnAdmitted f g → A.SameOnAdmitted g h → A.SameOnAdmitted f h) ∧
    (∀ f g : CaseHom A.sort B.sort,
      A.KeepsAdmitted B f → A.SameOnAdmitted f g → A.KeepsAdmitted B g) ∧
    ∀ f g : A.PreservingArrow B,
      WellScopedSystem.RestrictedHom.ofRep f = WellScopedSystem.RestrictedHom.ofRep g ↔
        A.SameOnAdmitted f.1 g.1

/-- **Identities** (generated, proved in `CaseTyped.ConstraintCompilerCategoryProofs`:
`constraintCompiler_restricted_identity_holds`; ledger G1.comp, given S0.* and L.encoding; the
review of #530, item 10, "identity/composition laws"): the identity class of an object's sort,
#498's `CaseHom.id`, keeps the object's admitted values. No `HMGU`. -/
def constraintCompiler_restricted_identity : Prop :=
  ∀ A : WellScopedSystem, A.KeepsAdmitted A (CaseHom.id A.sort)

/-- **Composition** (generated, proved in `CaseTyped.ConstraintCompilerCategoryProofs`:
`constraintCompiler_restricted_composition_holds`; ledger G1.comp, given S0.*, S1.wire, L.hMGU and
L.encoding; #58 record 7342327667, H8-15c, l. 31: "toFun_comp gives congruence (HMGU)"; the review
of #530, item 8): under `HMGU`, for classes `f, f'` between the sorts of the objects `A` and `B`
and `g, g'` between those of `B` and `C`, with `f` and `g` keeping the admitted values,
- the composite of `f` and `g`, #498's `CaseHom.comp`, by an execution of the wired cut, keeps
  the admitted values, and its restriction is the composite of the two restrictions, as
  functions;
- and if `f` is identified with `f'` and `g` with `g'`, each on its admitted source, the two
  composites are identified: composition respects the equality in each argument.

This is `constraintCompiler_composition` read on objects. `HMGU` is the hypothesis of the
existence of composites, and of nothing else. -/
def constraintCompiler_restricted_composition : Prop :=
  ∀ (hMGU : HMGU) (A B C : WellScopedSystem)
    (f f' : CaseHom A.sort B.sort) (g g' : CaseHom B.sort C.sort)
    (hf : A.KeepsAdmitted B f) (hg : B.KeepsAdmitted C g),
    (∃ hfg : A.KeepsAdmitted C (CaseHom.comp hMGU f g),
      WellScopedSystem.restrict (A := A) (B := C) ⟨CaseHom.comp hMGU f g, hfg⟩ =
        fun x => WellScopedSystem.restrict (A := B) (B := C) ⟨g, hg⟩
          (WellScopedSystem.restrict (A := A) (B := B) ⟨f, hf⟩ x)) ∧
    (A.SameOnAdmitted f f' → B.SameOnAdmitted g g' →
      A.SameOnAdmitted (CaseHom.comp hMGU f g) (CaseHom.comp hMGU f' g'))

/-- **The laws** (generated, proved in `CaseTyped.ConstraintCompilerCategoryProofs`:
`constraintCompiler_restricted_laws_holds`; ledger G1.comp, given S0.*, S1.wire, L.hMGU and
L.encoding; the review of #530, item 10, "identity/composition laws"): under `HMGU`, up to the
equality on the admitted source,
- the identity class is a left unit and a right unit of composition;
- and composition is associative.

They are #498's laws of the ambient classes, `CaseHom.id_comp`, `CaseHom.comp_id` and
`CaseHom.comp_assoc`, which are equations; the restricted equality is coarser. -/
def constraintCompiler_restricted_laws : Prop :=
  ∀ (hMGU : HMGU) (A B C D : WellScopedSystem) (f : CaseHom A.sort B.sort)
    (g : CaseHom B.sort C.sort) (h : CaseHom C.sort D.sort),
    A.SameOnAdmitted (CaseHom.comp hMGU (CaseHom.id A.sort) f) f ∧
    A.SameOnAdmitted (CaseHom.comp hMGU f (CaseHom.id B.sort)) f ∧
    A.SameOnAdmitted (CaseHom.comp hMGU (CaseHom.comp hMGU f g) h)
      (CaseHom.comp hMGU f (CaseHom.comp hMGU g h))

/-- **The comparison with functions on the admitted values** (generated, proved in
`CaseTyped.ConstraintCompilerCategoryProofs`: `constraintCompiler_restricted_functions_holds`;
ledger G1.cmor, given S0.* and L.encoding; #58 record 7342327667, H8-15c, l. 31: "toFun_surjective
realizes default extensions since generated ambient target is inhabited"; record 7341973333,
H8-14d, l. 38:
"toFun_surjective realizes every finite admitted map by arbitrary default extension on invalid
inputs (ambient inhabited)"; the review of #530, item 10): for two objects `A` and `B`,
- *realisation*: every function from the admitted values of `A` to those of `B` is the
  restriction of a preserving arrow;
- *the equality*: two preserving arrows are identified iff they have one restriction;

and the restriction of an object's identity class is the identity function. So the classes of
preserving arrows from `A` to `B` correspond one to one to the functions between the admitted
values; with `constraintCompiler_restricted_composition`, compatibly with composition. FinSet is
an oracle here: no equivalence of categories is stated as one theorem. No `HMGU`. -/
def constraintCompiler_restricted_functions : Prop :=
  (∀ A B : WellScopedSystem,
    (∀ φ : A.AdmittedSet → B.AdmittedSet,
      ∃ f : A.PreservingArrow B, WellScopedSystem.restrict f = φ) ∧
    ∀ f g : A.PreservingArrow B,
      A.SameOnAdmitted f.1 g.1 ↔ WellScopedSystem.restrict f = WellScopedSystem.restrict g) ∧
  ∀ (A : WellScopedSystem) (h : A.KeepsAdmitted A (CaseHom.id A.sort)),
    WellScopedSystem.restrict (A := A) (B := A) ⟨CaseHom.id A.sort, h⟩ = fun x => x

/-- **An empty admitted source** (generated, proved in
`CaseTyped.ConstraintCompilerCategoryProofs`: `constraintCompiler_restricted_emptySource_holds`;
ledger G1.comp, given S0.* and L.encoding; #58 record 7342327667, H8-15c, l. 31, "Empty source
allowed"; the review of #530, item 10: "Empty admitted source has unique class"): for an object
`A` with no admitted value and any object `B`,
- the sort of `A` has a closed value: the object is not an empty sort;
- every class of case-defined arrows from the sort of `A` to that of `B` keeps the admitted
  values, and any two are identified;
- and the hom-type from `A` to `B` has exactly one element.

So in the restricted category an object with no admitted value has exactly one arrow to every
object. This is about a supplied system and restricted classes of ambient arrows: no initial
object among the members of a sequent, no internal empty type and no type formation is claimed.
No `HMGU`. -/
def constraintCompiler_restricted_emptySource : Prop :=
  ∀ A B : WellScopedSystem, (∀ v, ¬ A.Admitted v) →
    (∃ v, IsValue genSignature A.sort v) ∧
    (∀ f : CaseHom A.sort B.sort, A.KeepsAdmitted B f) ∧
    (∀ f g : CaseHom A.sort B.sort, A.SameOnAdmitted f g) ∧
    ∃ p : A.RestrictedHom B, ∀ q : A.RestrictedHom B, q = p

/-- **A nonempty admitted source and an empty admitted target** (generated, proved in
`CaseTyped.ConstraintCompilerCategoryProofs`: `constraintCompiler_restricted_emptyTarget_holds`;
ledger G1.comp, given S0.* and L.encoding; #58 record 7342327667, H8-15c, l. 31,
"nonempty-to-empty no preserving map"; the review of #530, item 10): for an object `A` with an
admitted value and an object `B` with none,
- there are classes of case-defined arrows from the sort of `A` to that of `B`: the ambient
  hom-type is inhabited, the sort of `B` being inhabited;
- none of them keeps the admitted values;
- and the hom-type from `A` to `B` is empty.

The emptiness is of the restriction, not of an ambient hom-type: no native empty arrow is
claimed. No `HMGU`. -/
def constraintCompiler_restricted_emptyTarget : Prop :=
  ∀ A B : WellScopedSystem, (∃ v, A.Admitted v) → (∀ v, ¬ B.Admitted v) →
    Nonempty (CaseHom A.sort B.sort) ∧
    (∀ f : CaseHom A.sort B.sort, ¬ A.KeepsAdmitted B f) ∧
    (A.RestrictedHom B → False)

/-- **The restricted category, bundled as data, under `HMGU`** (generated, proved in
`CaseTyped.ConstraintCompilerCategoryProofs`: `constraintCompiler_restricted_bundled_holds`, by the
record `WellScopedSystem.restrictedCategory`; ledger G1.comp, given S0.*, S1.wire, L.hMGU and
L.encoding; #58 record 7342327667, H8-15c, l. 31: "This is an external restricted category
construction using existing comparison"; the review of #530, item 10, "finish the restricted
category"): with principal unifiers, there is a category as data
(`LocalisedStellar.CategoryData`), with a map `obj` from the well-scoped systems to its objects
and maps `hom` from the classes of preserving arrows (`WellScopedSystem.RestrictedHom`) to its
arrows, such that
- `obj` is a bijection, and each `hom` is: its objects are the well-scoped systems and its arrows
  the classes of preserving arrows under the equality on the admitted source;
- its identity at `A` is the class of the identity class of `A`'s sort;
- its composition is the class of the ambient composite, `CaseHom.comp`, by an execution of the
  wired cut;
- an object with no admitted value has exactly one arrow to every object;
- and there is no arrow from an object with an admitted value to an object with none.

The unit laws and associativity are the record's fields, equations of classes. `HMGU` is the
record's parameter, for the existence of composites, as it is #498's `caseArrowCategory`'s. What
is said of the object with no admitted value is said in this record, of supplied systems and
restricted classes of ambient arrows: it is not an initial object among the members of a sequent,
not an internal empty type and not type formation, and that object's sort is inhabited. -/
def constraintCompiler_restricted_bundled : Prop :=
  ∀ hMGU : HMGU, ∃ (𝒞 : LocalisedStellar.CategoryData) (obj : WellScopedSystem → 𝒞.Obj)
      (hom : (A B : WellScopedSystem) → A.RestrictedHom B → 𝒞.Hom (obj A) (obj B)),
    ((∀ A A', obj A = obj A' → A = A') ∧ ∀ O : 𝒞.Obj, ∃ A, obj A = O) ∧
    (∀ A B, (∀ p q, hom A B p = hom A B q → p = q) ∧
      ∀ r : 𝒞.Hom (obj A) (obj B), ∃ p, hom A B p = r) ∧
    (∀ (A : WellScopedSystem) (h : A.KeepsAdmitted A (CaseHom.id A.sort)),
      𝒞.id (obj A) = hom A A (WellScopedSystem.RestrictedHom.ofRep ⟨CaseHom.id A.sort, h⟩)) ∧
    (∀ (A B C : WellScopedSystem) (f : A.PreservingArrow B) (g : B.PreservingArrow C)
        (h : A.KeepsAdmitted C (CaseHom.comp hMGU f.1 g.1)),
      𝒞.comp (hom B C (WellScopedSystem.RestrictedHom.ofRep g))
          (hom A B (WellScopedSystem.RestrictedHom.ofRep f)) =
        hom A C (WellScopedSystem.RestrictedHom.ofRep ⟨CaseHom.comp hMGU f.1 g.1, h⟩)) ∧
    (∀ A B : WellScopedSystem, (∀ v, ¬ A.Admitted v) →
      ∃ r : 𝒞.Hom (obj A) (obj B), ∀ r' : 𝒞.Hom (obj A) (obj B), r' = r) ∧
    ∀ A B : WellScopedSystem, (∃ v, A.Admitted v) → (∀ v, ¬ B.Admitted v) →
      𝒞.Hom (obj A) (obj B) → False

/-! ## The statements: the comparison at the quotient (the review of #535, item 3) -/

/-- **The function of a class: what it is, and that the map is injective and surjective**
(generated, proved in `CaseTyped.ConstraintCompilerCategoryProofs`:
`constraintCompiler_restricted_toFunction_holds`; ledger G1.cmor, given S0.* and L.encoding; the
review of #535, item 3: "expose the actual quotient-level map RestrictedHom → (A.AdmittedSet →
B.AdmittedSet) by Quotient.lift, prove bijective"; #58 record 7341973333, H8-14d, l. 38): for two
objects `A` and `B`, the map `WellScopedSystem.RestrictedHom.toFunction` from the hom-type of the
restricted category to the functions between the admitted values
- sends the class of a preserving arrow to that arrow's restriction;
- is injective: two classes with one function are one class;
- and is surjective: every function from the admitted values of `A` to those of `B` is the
  function of a class.

So the classes of preserving arrows from `A` to `B` and the functions between the admitted values
correspond one to one, by a map and not only by statements about representatives. *The equalities*
are those of the hom-type, which is the equality on the admitted source, and of functions between
admitted sets. `≃_c` is the equality of the ambient classes, a finer one, and is not this.
Surjectivity is the finite realisation of the base, #498's `CaseHom.toFun_surjective` at two
generated types, with a default value of the target's inhabited sort; nothing is claimed at a
type that is not generated. No inverse map is chosen. No `HMGU`. -/
def constraintCompiler_restricted_toFunction : Prop :=
  ∀ A B : WellScopedSystem,
    (∀ f : A.PreservingArrow B,
      WellScopedSystem.RestrictedHom.toFunction (WellScopedSystem.RestrictedHom.ofRep f) =
        WellScopedSystem.restrict f) ∧
    (∀ p q : A.RestrictedHom B,
      WellScopedSystem.RestrictedHom.toFunction p =
        WellScopedSystem.RestrictedHom.toFunction q → p = q) ∧
    ∀ φ : A.AdmittedSet → B.AdmittedSet,
      ∃ p : A.RestrictedHom B, WellScopedSystem.RestrictedHom.toFunction p = φ

/-- **The function of a class keeps identities and, under `HMGU`, composition** (generated,
proved in `CaseTyped.ConstraintCompilerCategoryProofs`:
`constraintCompiler_restricted_functorial_holds`; ledger G1.cmor, given S0.*, S1.wire, L.hMGU and
L.encoding; the review of #535, item 3: "prove bijective and id/comp preservation by induction, and
bundle a hom equivalence and comparison functor"):
- the function of the class of an object's identity class is the identity function of its
  admitted values;
- and, under `HMGU`, the function of the class of the ambient composite of two preserving arrows,
  #498's `CaseHom.comp`, by an execution of the wired cut, is the composite of the two classes'
  functions.

With `constraintCompiler_restricted_toFunction` these are what a
`LocalisedStellar.FullyFaithfulTransfer` from the restricted category to
`WellScopedSystem.admittedFunctionCategory` needs: `inj`, `surj`, `map_id` and `map_comp`, at the
classes' representatives. `CaseTyped.ConstraintCompilerCategoryProofs` reads them on the classes,
by induction on the quotient, and bundles them as the record
`WellScopedSystem.restrictedFunctionTransfer`, the identity on objects. *`HMGU` enters in the
second clause only*, through `CaseHom.comp`: it is the hypothesis of the existence of composites
in the restricted category, and the functions' side takes none. *The equalities* are of functions
between admitted sets. No functor back, no natural isomorphism and no equivalence of categories is
stated, and nothing compares either category with the table category. -/
def constraintCompiler_restricted_functorial : Prop :=
  (∀ (A : WellScopedSystem) (h : A.KeepsAdmitted A (CaseHom.id A.sort)),
    WellScopedSystem.RestrictedHom.toFunction
        (WellScopedSystem.RestrictedHom.ofRep (A := A) (B := A) ⟨CaseHom.id A.sort, h⟩) =
      fun x => x) ∧
  ∀ (hMGU : HMGU) (A B C : WellScopedSystem) (f : A.PreservingArrow B)
      (g : B.PreservingArrow C) (h : A.KeepsAdmitted C (CaseHom.comp hMGU f.1 g.1)),
    WellScopedSystem.RestrictedHom.toFunction
        (WellScopedSystem.RestrictedHom.ofRep (A := A) (B := C)
          ⟨CaseHom.comp hMGU f.1 g.1, h⟩) =
      fun x => WellScopedSystem.RestrictedHom.toFunction (WellScopedSystem.RestrictedHom.ofRep g)
        (WellScopedSystem.RestrictedHom.toFunction (WellScopedSystem.RestrictedHom.ofRep f) x)

end TranscendentalSyntax.MLL.CaseTyped
