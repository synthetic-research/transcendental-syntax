import Experiments.CaseTyped.ArrowQuotientProofs
import Experiments.CaseTyped.GeneratedLiftProofs
import Experiments.CaseTyped.GeneratedEmbeddingTargets

/-!
# R_c⁺: the embedding of the generated types' classes in the classes over any signature, proved

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module proves the two targets of
`CaseTyped.GeneratedEmbeddingTargets`, each in full, and bundles them: the quotient owner's category
of case-defined arrows between generated types up to `≃_c` is embedded, fully and faithfully, in
the owner's category at any sort signature, as the reviews of #525 and #531 ask (6164060826,
item 7; 6165264900, item 8: "P1 fully faithful embedding of the finite generated subcategory
(transport typed terms, arrows, EquivC and actual composition; no new value enumeration at N)").
It is the generic embedding below both instances that the review of #542 asks (6171532939,
item 7), and the review of #548 sets next (6173764333, item 6).

**What it proves.**
- *On terms and representatives, over every sort signature*
  (`arrowQuotientLiftConservative_holds`):
  - the location of `⊢ A^⊥, B` between two lifted sorts is the lifted location
    (`arrowQuotientLocation_liftGen`);
  - a constellation is a case-defined arrow between the lifted sorts exactly when it is one
    between the generated types (`arrowQuotientLiftArrows_at`, from `conservativeArrows_at`);
  - `≃_c` is kept and reflected (`arrowQuotientLiftEquivC_at`, from `conservativeEquivC_at`);
  - a constellation has the same relation at a lifted location and at the location
    (`arrowQuotientArrowRel_liftGenLocation_iff`), so at the two fixed typings
    (`arrowQuotientRel_liftGen_iff`);
  - the lift is injective on the generated types (`arrowQuotientLiftGenSort_injective`);
  - and the closed values are the same terms (`isValue_liftGenSort_iff`,
    `CaseTyped.GeneratedLiftProofs`').
- *On classes, between the owner's instances* (`arrowQuotientLiftClasses_holds`): the map
  `arrowQuotientLift` sends the class of a representative to the class of the same constellation
  (`arrowQuotientLift_ofRep`); it is injective (`arrowQuotientLift_injective`) and surjective onto
  the classes between lifted sorts (`arrowQuotientLift_surjective`); it keeps the identity classes
  (`arrowQuotientLift_id`), composition (`arrowQuotientLift_comp`) and the relation of a class
  (`arrowQuotientLift_rel`).
- *The embedding, bundled at the owner*: a `LocalisedStellar.FullyFaithfulTransfer` between the
  owner's categories at `genSignature` and at `S`, at every proof of their hypotheses
  (`arrowQuotientLiftTransferOf`), and at the generated types' and at `S`'s sort oracle, code and
  values under `HMGU` (`arrowQuotientLiftTransfer`).

**Where they were, and their old names.** Until the helpers' consolidation every declaration here
was `CaseTyped.Naturals.GeneratedEmbedding`'s, in the namespace `Naturals`, with the same text. They
are proved here under the same names in the base namespace, and that module keeps each old name as
a thin wrapper at its type, with what is N's own: the embedding at N for the two existing
categories (`Naturals.arrowQuotientGeneratedEmbedding_holds`), its bundle
(`Naturals.arrowQuotientGeneratedTransfer`) and its equality with the owner's at N
(`Naturals.arrowQuotientGeneratedTransfer_eq`). The move is one of text only: no proof changed.

**What it is, and what it is not.** Full and faithful on the generated types: a bijection of
classes on each hom-type between two lifted sorts, the identity on the underlying constellations,
keeping identities and composition. Injective on objects, onto the sorts in which no base sort
occurs (`unliftGenSort`): the reading here of "M_c^gen is the full subcategory of M_c^N on the
finite types" (IK report l. 445), over any signature, with a bijection of classes where the report
has one hom-set. It says nothing about the arrows between sorts in which a base sort occurs. No
equivalence of categories is stated.

**Source contract.** `CaseTyped.GeneratedEmbeddingTargets`', whose statements these are the proofs
of: IK's report, §1.9, ll. 443–445; the reviews of #525 (6164060826, item 7) and of #531
(6165264900, item 8); for the placement, the reviews of #542 (6171532939, item 7) and of #548
(6173764333, item 6). The proofs are the bundle of `CaseTyped.GeneratedLiftProofs`' theorems over
every sort signature.

**How the Lean proof departs from the sources' argument.** The sources identify the two hom-sets,
arguing that typing and sorted constructors keep the new symbols and variables out of the
constellations at finite types. In Lean the new codes may occur at R00 positions and in pads, in
both signatures alike (`CaseTyped.GeneratedLiftProofs`' header), so the proof does not exclude
them: it shows that both signatures give the same constellations the same verdicts. The one step
that conservativity did not have is the relation: a sort context of `S` that types a star at a
lifted location is cut down to the generated types (`unliftCtx`), and a context of the generated
types is read in `S` (`liftCtx`), with the same closed sorted substitutions.

**What is not claimed.**
- *Anything about arrows between sorts in which a base sort occurs*, an equivalence of categories,
  or an inverse functor.
- *A new enumeration of values*: no carrier is listed, and no value type is built.
- *Products, a terminal object or coproducts*, or that the embedding keeps them:
  `LocalisedStellar.FullyFaithfulTransfer`'s theorems carry isomorphisms, and pullbacks and
  products with the indexed objects as the only test objects. So they do not show that a product
  of generated types stays a product against the sorts in which a base sort occurs; and none is
  instantiated here.
- *A natural-number object, recursion*, or anything about dependent or higher types or
  univalence.
- *That composites exist with no `HMGU`*: `arrowQuotientLift_comp` takes the existence of
  composites on both sides as hypotheses, and `arrowQuotientLiftTransfer` takes `HMGU`.

**Choices made here.**
- *The relation is compared at any lifted location*
  (`arrowQuotientArrowRel_liftGenLocation_iff`), not only at the arrows' location: it is the
  statement that conservativity lacks for relations.
- *Identities are kept by `rfl`*: both identity classes are the class of the identity star.
- *Composition is kept through `ArrowQuotientHom.comp_ofRep`*: the chosen execution at the
  generated types is an execution of the cut of the images, so it computes their composite class
  at `S`, whichever execution is chosen there.
- *The names are the instance's, in the base namespace*, so that each proof moved here keeps its
  text, and each old name in `Naturals` is a wrapper of the declaration of the same name here.

**Choice.** No `Classical.choice`: `arrowQuotientLocation_liftGen`, `arrowQuotientLiftArrows_at`,
`arrowQuotientLiftEquivC_at`, `arrowQuotientArrowRel_liftGenLocation_iff`,
`arrowQuotientRel_liftGen_iff`, `arrowQuotientLiftGenSort_injective`,
`arrowQuotientLiftConservative_holds`, `arrowQuotientLift_ofRep`, `arrowQuotientLift_injective`,
`arrowQuotientLift_surjective`, `arrowQuotientLift_id` and `arrowQuotientLift_rel`. The others,
`arrowQuotientLift_comp`, `arrowQuotientLiftClasses_holds` and the two bundles, use it, through
`CompositeExecution` and the chosen composite.

**Ledger** (plan §4). Scope: base. Generated here: `arrowQuotientLiftArrows_at`,
`arrowQuotientLiftEquivC_at`, `arrowQuotientRel_liftGen_iff`,
`arrowQuotientLiftConservative_holds`, `arrowQuotientLift_injective`,
`arrowQuotientLift_surjective`, `arrowQuotientLift_id` and `arrowQuotientLift_rel` (G3.PM, given
S0.*); `arrowQuotientLift_comp` and `arrowQuotientLiftClasses_holds` (G3.PM, given S0.*, S1.wire
and L.hMGU). Support, proved: `arrowQuotientLocation_liftGen` and
`arrowQuotientLiftGenSort_injective` (G3.IC); `arrowQuotientArrowRel_liftGenLocation_iff` and
`arrowQuotientLift_ofRep` (G3.PM). Support, data: `arrowQuotientLiftTransferOf` and
`arrowQuotientLiftTransfer` (G3.PM, given S0.*, S1.wire and L.hMGU). Each row is the old name's,
with this module and the base scope. The two targets of `CaseTyped.GeneratedEmbeddingTargets` are
proved here. Supplied here: nothing.

**Imports.** `CaseTyped.GeneratedEmbeddingTargets`, for the statements and the map;
`CaseTyped.GeneratedLiftProofs`, for `conservativeArrows_at`, `conservativeEquivC_at`,
`arrowLocation_liftGenAtoms`, `isValue_liftGenSort_iff`, the lifts of sort contexts (`liftCtx`,
`unliftCtx`, `rayTyped_liftGenLocation`, `rayTyped_unliftCtx`) and `unliftGenSort`;
`CaseTyped.ArrowQuotientProofs`, for the owner's typing lemmas (`arrowQuotientLocation_congr`,
`arrowQuotientCaseArrow_congr`), its classes (`ArrowQuotientHom.ofRep_eq_ofRep_iff`,
`ArrowQuotientHom.exists_rep`, `ArrowQuotientHom.comp_ofRep`, `ArrowQuotientRep.comp_spec`) and
`arrowQuotientCategory`. No module of an extension, no calibration module, and neither
`CaseTyped.ArrowCategory` nor `CaseTyped.Naturals.Category`.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

/-! ## On terms and representatives -/

section Representatives

variable {S : SortSignature}

/-- **The location of `⊢ A^⊥, B` between two lifted sorts is the lifted location** (support;
ledger G3.IC): at the fixed typing, the assignment of the lifted sorts and the lifted assignment
agree at the two atoms (`arrowQuotientLocation_congr`), and the location of a lifted assignment is
the lifted location (`arrowLocation_liftGenAtoms`). An equality of locations. No choice. -/
theorem arrowQuotientLocation_liftGen (A B : CaseSort genSignature.Base) :
    arrowLocation (arrowQuotientTyping (liftGenSort S A) (liftGenSort S B)) 0 1 =
      liftGenLocation S (arrowLocation (arrowQuotientTyping A B) 0 1) :=
  (arrowQuotientLocation_congr (κ := arrowQuotientTyping (liftGenSort S A) (liftGenSort S B))
    (κ' := liftGenAtoms S (arrowQuotientTyping A B)) (a := 0) (b := 1) (a' := 0) (b' := 1)
    rfl rfl).trans (arrowLocation_liftGenAtoms _ 0 1)

/-- **The case-defined arrows between two lifted sorts are those between the generated types, over
every sort signature** (generated; ledger G3.PM, given S0.*; IK report l. 445, "the same
hom-sets"): `conservativeArrows_at` at the fixed typing, the typing being immaterial
(`arrowQuotientCaseArrow_congr`). The same constellations: an iff. No choice. -/
theorem arrowQuotientLiftArrows_at (S : SortSignature) : arrowQuotientLiftArrowsAt S :=
  fun A B f => (arrowQuotientCaseArrow_congr
      (κ := arrowQuotientTyping (liftGenSort S A) (liftGenSort S B))
      (κ' := liftGenAtoms S (arrowQuotientTyping A B)) (a := 0) (b := 1) (a' := 0) (b' := 1)
      rfl rfl rfl rfl).trans (conservativeArrows_at S (arrowQuotientTyping A B) 0 1 f).2

/-- **`≃_c` between two lifted sorts is `≃_c` between the generated types, over every sort
signature** (generated; ledger G3.PM, given S0.*; IK report l. 445, "the same … ≃_c"):
`conservativeEquivC_at` at the location of `⊢ A^⊥, B` (`arrowQuotientLocation_liftGen`). Kept and
reflected: an iff. No choice. -/
theorem arrowQuotientLiftEquivC_at (S : SortSignature) : arrowQuotientLiftEquivCAt S :=
  fun A B f g => by
    rw [arrowQuotientLocation_liftGen]
    exact conservativeEquivC_at S _ f g

/-- **The relation of a constellation at a lifted location is its relation at the location**
(support; ledger G3.PM): a star typed at the lifted location under a sort context of `S` is typed
at the location under that context cut down to the generated types (`unliftCtx`,
`rayTyped_unliftCtx`), and a star typed at the location is typed at the lifted one under the
context read in `S` (`liftCtx`, `rayTyped_liftGenLocation`); a substitution is closed and sorted
for the one context exactly when it is for the other, the values of a lifted sort being those of
the type (`isValue_liftGenSort_iff`). An equality of relations between closed terms, at any
location of generated types and any two sites. No choice. -/
theorem arrowQuotientArrowRel_liftGenLocation_iff {L : Location genSignature} {i o : StableSite}
    {Φ : RawConstellation signature} {x y : Term signature} :
    ArrowRel S (liftGenLocation S L) i o Φ x y ↔ ArrowRel genSignature L i o Φ x y := by
  constructor
  · rintro ⟨k, s, Γ, hs, hΓ, p, q, π, t, hp, hq, σ, hσ, hx, hy⟩
    refine ⟨k, s, unliftCtx Γ, hs, fun j => rayTyped_unliftCtx (hΓ j), p, q, π, t, hp, hq, σ,
      fun z τ hz => ?_, hx, hy⟩
    obtain ⟨τ', hτ', hτ⟩ := Option.bind_eq_some_iff.mp hz
    have hv := hσ z τ' hτ'
    rw [← liftGenSort_of_unliftGenSort hτ] at hv
    exact isValue_liftGenSort_iff.mp hv
  · rintro ⟨k, s, Γ, hs, hΓ, p, q, π, t, hp, hq, σ, hσ, hx, hy⟩
    refine ⟨k, s, liftCtx S Γ, hs, fun j => rayTyped_liftGenLocation (hΓ j), p, q, π, t, hp, hq,
      σ, fun z τ hz => ?_, hx, hy⟩
    obtain ⟨τ', hτ', rfl⟩ := Option.map_eq_some_iff.mp hz
    exact isValue_liftGenSort_iff.mpr (hσ z τ' hτ')

/-- **A constellation has one relation between two lifted sorts and between the generated types,
over every sort signature** (generated; ledger G3.PM, given S0.*): at the two fixed typings, by
`arrowQuotientArrowRel_liftGenLocation_iff` at the lifted location
(`arrowQuotientLocation_liftGen`). An equality of relations between closed terms. No choice. -/
theorem arrowQuotientRel_liftGen_iff (A B : CaseSort genSignature.Base)
    (f : RawConstellation signature) (x y : Term signature) :
    arrowQuotientRel (liftGenSort S A) (liftGenSort S B) f x y ↔ arrowQuotientRel A B f x y := by
  unfold arrowQuotientRel
  rw [arrowQuotientLocation_liftGen]
  exact arrowQuotientArrowRel_liftGenLocation_iff

/-- **The lift of the generated types into a sort signature is injective** (support; ledger
G3.IC): a lifted type is read back by `unliftGenSort` (`unliftGenSort_liftGenSort`). An equality
of generated types. No choice. -/
theorem arrowQuotientLiftGenSort_injective {A B : CaseSort genSignature.Base}
    (h : liftGenSort S A = liftGenSort S B) : A = B :=
  Option.some.inj ((unliftGenSort_liftGenSort (S := S) A).symm.trans
    (h ▸ unliftGenSort_liftGenSort (S := S) B))

end Representatives

/-- **`arrowQuotientLiftConservative`, proved** (generated; ledger G3.PM, given S0.*; IK report
§1.9, ll. 443–445; the review of #531, 6165264900, item 8): over every sort signature, the values
of a lifted sort are those of the generated type (`isValue_liftGenSort_iff`); the case-defined
arrows are kept and reflected (`arrowQuotientLiftArrows_at`), and so is `≃_c`
(`arrowQuotientLiftEquivC_at`); a constellation has one relation on both sides
(`arrowQuotientRel_liftGen_iff`); and the lift is injective
(`arrowQuotientLiftGenSort_injective`). No choice, and no value is enumerated. -/
theorem arrowQuotientLiftConservative_holds : arrowQuotientLiftConservative :=
  fun S => ⟨fun _ _ => isValue_liftGenSort_iff, arrowQuotientLiftArrows_at S,
    arrowQuotientLiftEquivC_at S, arrowQuotientRel_liftGen_iff,
    fun _ _ h => arrowQuotientLiftGenSort_injective h⟩

/-! ## On classes, between the owner's instances -/

section Classes

variable {S : SortSignature} (ha : arrowQuotientLiftArrowsAt S) (he : arrowQuotientLiftEquivCAt S)
  {A B C : CaseSort genSignature.Base}

/-- **The class of a representative goes to the class of the same constellation** (support;
ledger G3.PM): by definition. An equality of classes. No choice. -/
theorem arrowQuotientLift_ofRep (f : ArrowQuotientRep A B) :
    arrowQuotientLift ha he (ArrowQuotientHom.ofRep f) =
      ArrowQuotientHom.ofRep (arrowQuotientLiftRep ha f) :=
  rfl

/-- **Faithful: the embedding is injective on each hom-type** (generated; ledger G3.PM, given
S0.*): two classes with one image have `≃_c` representatives between the lifted sorts
(`ArrowQuotientHom.ofRep_eq_ofRep_iff`), so between the generated types, `≃_c` being reflected.
No choice. -/
theorem arrowQuotientLift_injective :
    Function.Injective (arrowQuotientLift ha he : ArrowQuotientHom A B → _) := by
  intro p q
  refine Quotient.inductionOn₂ p q fun f g h => Quotient.sound ?_
  exact (he A B f.1 g.1).mp (ArrowQuotientHom.ofRep_eq_ofRep_iff.mp h)

/-- **Full on the generated types: the embedding is surjective onto the classes between two
lifted sorts** (generated; ledger G3.PM, given S0.*): a representative between the lifted sorts is
a case-defined arrow between the generated types, arrows being reflected, and its class there goes
to the given class. Onto the classes between lifted sorts only: nothing is said of the other
hom-types. No choice. -/
theorem arrowQuotientLift_surjective :
    Function.Surjective (arrowQuotientLift ha he : ArrowQuotientHom A B → _) := by
  intro p
  obtain ⟨f, rfl⟩ := ArrowQuotientHom.exists_rep p
  exact ⟨ArrowQuotientHom.ofRep ⟨f.1, (ha A B f.1).mp f.2⟩, rfl⟩

/-- **The embedding keeps identities** (generated; ledger G3.PM, given S0.*): the identity class
at `A` goes to the identity class at `liftGenSort S A`, at every proof of the two statements that
the identities read. Both are the class of the identity star: an equality of classes, by `rfl`.
No choice. -/
theorem arrowQuotientLift_id (hι : arrowQuotientIdentityAt genSignature)
    (hι' : arrowQuotientIdentityAt S) (A : CaseSort genSignature.Base) :
    arrowQuotientLift ha he (ArrowQuotientHom.id hι A) =
      ArrowQuotientHom.id hι' (liftGenSort S A) :=
  rfl

/-- **The embedding keeps composition** (generated; ledger G3.PM, given S0.*, S1.wire and L.hMGU;
IK report l. 445, "the same … composition"): the composite of two classes at the generated types
goes to the composite of their images at `S`, at every proof of the statements that the two
compositions read. The execution chosen at the generated types (`ArrowQuotientRep.comp_spec`) is
an execution of the wired cut of the two images, `CompositeExecution` mentioning no signature, so
it computes their composite class (`ArrowQuotientHom.comp_ofRep`). An equality of classes. The
existence of composites is a hypothesis on both sides, which `HMGU` gives. -/
theorem arrowQuotientLift_comp (hex : arrowQuotientExecutionsAt genSignature)
    (hA : arrowQuotientLemmaAAt genSignature) (hc : arrowQuotientCongrAt genSignature)
    (hex' : arrowQuotientExecutionsAt S) (hA' : arrowQuotientLemmaAAt S)
    (hc' : arrowQuotientCongrAt S) (p : ArrowQuotientHom A B) (q : ArrowQuotientHom B C) :
    arrowQuotientLift ha he (ArrowQuotientHom.comp hex hA hc p q) =
      ArrowQuotientHom.comp hex' hA' hc' (arrowQuotientLift ha he p)
        (arrowQuotientLift ha he q) :=
  Quotient.inductionOn₂ p q fun f g =>
    (ArrowQuotientHom.comp_ofRep hex' hA' hc' (arrowQuotientLiftRep ha f)
      (arrowQuotientLiftRep ha g) (ArrowQuotientRep.comp_spec hex hA f g)).symm

/-- **The embedding keeps the relation of a class** (generated; ledger G3.PM, given S0.*): a
class and its image have one relation, at every proof of Result S on the two sides
(`arrowQuotientRel_liftGen_iff`). An equality of relations between closed terms. No choice. -/
theorem arrowQuotientLift_rel (hs : arrowQuotientSeparationAt genSignature)
    (hs' : arrowQuotientSeparationAt S) (p : ArrowQuotientHom A B) :
    ArrowQuotientHom.rel hs' (arrowQuotientLift ha he p) = ArrowQuotientHom.rel hs p :=
  Quotient.inductionOn p fun f => funext fun x => funext fun y =>
    propext (arrowQuotientRel_liftGen_iff A B f.1 x y)

end Classes

/-- **`arrowQuotientLiftClasses`, proved** (generated; ledger G3.PM, given S0.*, S1.wire and
L.hMGU; IK report l. 445): over every sort signature and every proof of the two statements that
the map reads, the map sends the class of a representative to the class of the same constellation
(`arrowQuotientLift_ofRep`), is injective and surjective on each hom-type
(`arrowQuotientLift_injective`, `arrowQuotientLift_surjective`), has the same actual composites,
by definition, and keeps identities (`arrowQuotientLift_id`), composition
(`arrowQuotientLift_comp`) and the relation of a class (`arrowQuotientLift_rel`). -/
theorem arrowQuotientLiftClasses_holds : arrowQuotientLiftClasses :=
  fun _ ha he => ⟨fun _ _ f => arrowQuotientLift_ofRep ha he f,
    fun _ _ => ⟨arrowQuotientLift_injective ha he, arrowQuotientLift_surjective ha he⟩,
    fun _ _ _ _ _ _ => Iff.rfl, arrowQuotientLift_id ha he,
    fun hex hA hc hex' hA' hc' _ _ _ p q => arrowQuotientLift_comp ha he hex hA hc hex' hA' hc' p q,
    fun hs hs' _ _ p => arrowQuotientLift_rel ha he hs hs' p⟩

/-! ## The embedding, bundled -/

/-- **The embedding of the owner's category at the generated types in its category at `S`, as a
fully faithful functor, at every proof of the two categories' hypotheses** (support; ledger G3.PM,
given S0.*, S1.wire and L.hMGU): a `LocalisedStellar.FullyFaithfulTransfer` between the two
`arrowQuotientCategoryOf`. Its indices are the generated types; on the objects of the first it is
the identity and on those of the second `liftGenSort S`; on arrows it is `arrowQuotientLift`:
injective, surjective, keeping composition and identities. No `HMGU` is an argument: the two
categories' hypotheses are. Not an equivalence: its objects at `S` are the lifted types only. -/
def arrowQuotientLiftTransferOf {S : SortSignature} (ha : arrowQuotientLiftArrowsAt S)
    (he : arrowQuotientLiftEquivCAt S) (hι : arrowQuotientIdentityAt genSignature)
    (hex : arrowQuotientExecutionsAt genSignature) (hA : arrowQuotientLemmaAAt genSignature)
    (hc : arrowQuotientCongrAt genSignature) (hl : arrowQuotientClassLawsAt hι hex hA hc)
    (hι' : arrowQuotientIdentityAt S) (hex' : arrowQuotientExecutionsAt S)
    (hA' : arrowQuotientLemmaAAt S) (hc' : arrowQuotientCongrAt S)
    (hl' : arrowQuotientClassLawsAt hι' hex' hA' hc') :
    LocalisedStellar.FullyFaithfulTransfer (arrowQuotientCategoryOf hι hex hA hc hl)
      (arrowQuotientCategoryOf hι' hex' hA' hc' hl') where
  I := CaseSort genSignature.Base
  a := fun A => A
  b := liftGenSort S
  F := fun _ _ p => arrowQuotientLift ha he p
  inj := fun _ _ => arrowQuotientLift_injective ha he
  surj := fun _ _ => arrowQuotientLift_surjective ha he
  map_comp := fun _ _ _ g f => arrowQuotientLift_comp ha he hex hA hc hex' hA' hc' f g
  map_id := fun A => arrowQuotientLift_id ha he hι hι' A

/-- **The embedding of the owner's category at the generated types in its category at a sort
signature with a sort oracle, a code of its sorts and a closed value of each sort, with principal
unifiers** (support; ledger G3.PM, given S0.*, S1.wire and L.hMGU): `arrowQuotientLiftTransferOf`
between `arrowQuotientCategory` at `SortOracle.gen`, `SortCode.gen` and `isValue_genValue`, which
is #498's `caseArrowCategory hMGU`, and `arrowQuotientCategory O K hd hMGU`. Full and faithful on
the generated types, at every signature that the owner reaches; `HMGU` is the existence of
composites on both sides. -/
noncomputable def arrowQuotientLiftTransfer {S : SortSignature} (O : SortOracle S)
    (K : SortCode S) {d : CaseSort S.Base → Term signature} (hd : ∀ s, IsValue S s (d s))
    (hMGU : HMGU) :
    LocalisedStellar.FullyFaithfulTransfer
      (arrowQuotientCategory SortOracle.gen SortCode.gen isValue_genValue hMGU)
      (arrowQuotientCategory O K hd hMGU) :=
  arrowQuotientLiftTransferOf (arrowQuotientLiftArrows_at S) (arrowQuotientLiftEquivC_at S)
    _ _ _ _ _ _ _ _ _ _

end TranscendentalSyntax.MLL.CaseTyped
