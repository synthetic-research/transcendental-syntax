import Experiments.CaseTyped.ArrowQuotientProofs
import Experiments.CaseTyped.Composition
import Experiments.CaseTyped.Realisation
import Experiments.LocalisedStellar.CategoryData

/-!
# R_c⁺: the category of case-defined arrows, and `M_c^gen ≃ FinSet_{≠∅}`

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module is the plan's base follow-up `M_c^gen ≃
FinSet_{≠∅}` (issuecomment-7284732686, §3, "Base follow-ups"), as the review of #496 asks for it:
"bundle the quotient category and full/faithful/essentially-surjective comparison to finite
nonempty sets using #495 plus #492. Keep HMGU explicit; do not replace operational composition with
relational composition. Distinguish generated object types from arbitrary finite nonempty sets and
account for the fixed typing assignment/indexing." It proves the target `arrowCategoryEquivFinSet`
of `CaseTyped.Targets`, and builds the bundled category that the review of #498 asks for, under
explicit `HMGU`: the quotient hom-types, the identities and composition on them, and the
comparison as a map on them.

**How it is built, since the switch-over** (the review of #542, 6171532939, item 3: "Now make
ArrowQuotient/Proofs the actual canonical owner, keeping old public names as thin
instances/wrappers and their exact types"). The quotient of the case-defined arrows up to `≃_c`
has one owner over a sort signature, `CaseTyped.ArrowQuotient` with its proofs in
`CaseTyped.ArrowQuotientProofs`, and this module's category is that owner at `genSignature`, with
the generated types' sort oracle, code and values (`SortOracle.gen`, `SortCode.gen`,
`isValue_genValue`). Of its 69 declarations:
- *28 are the owner's or the typing transport's, under this module's names and at its
  statements, each in a line or two*: the six typing lemmas, the two at the fixed typing and
  `compositeExecution_cutAtom`; the laws at the fixed typing (`exists_composite_arrowTyping` to
  `assoc_arrowTyping`, `equivC_iff_arrowRel_arrowTyping`, `arrowRel_identity`); the setoid, the
  identity and the chosen composite of representatives, the identity class, composition on the
  classes and the category (`caseArrowSetoid`, `CaseArrowRep.id`, `CaseArrowRep.comp`,
  `CaseHom.id`, `CaseHom.comp`, `caseArrowCategory`); and the six lemmas on classes
  (`CaseArrowRep.comp_spec`, `CaseHom.ofRep_eq_ofRep_iff`, `CaseHom.comp_ofRep`,
  `CaseHom.id_comp`, `CaseHom.comp_id`, `CaseHom.comp_assoc`).
- *3 are the owner's by definition, and keep their own text*: the carrier, which is the types
  `CaseArrowRep` and `CaseHom` and the class map `CaseHom.ofRep` (below, "Choices made here").
- *5 are the typing transport's on the placement alone* (`placedSites_arrow_congr` to
  `admissibleShaped_arrow_congr`), `CaseTyped.ArrowPlacement`'s under this module's names.
- *33 are this module's own*: the comparison with finite sets, with its value types, and "objects
  are syntax". They are proved here, as before, on the names above.

No statement changed: every declaration has the type it had, and `HMGU` is an argument of exactly
the declarations that took it.

**What it proves.**
- *The typing is immaterial* (`arrowLocation_congr`, `caseArrow_congr`; at the fixed typing,
  `arrowLocation_arrowTyping` and `caseArrow_arrowTyping_iff`). The location of `⊢ A^⊥, B` reads
  the assignment `κ` at its two atoms only, and so do its case-defined arrows: R_c-shape and
  determinacy read the placement through its sites and signs, which do not depend on the atoms'
  indices (`placedSites_arrow_congr`, `placedSign_arrow_congr`, `inputSite_arrow_congr`,
  `inputRayAt_arrow_congr`, `admissibleShaped_arrow_congr`, `rcShaped_arrow_congr`,
  `determinate_arrow_congr`, `rcAdmissible_arrow_congr`), and membership reads it through the
  literals' interpretations, which at a case-typed atom read only its sort
  (`arrowSequent_congr`). These eleven are `CaseTyped.ArrowPlacement`'s typing transport
  (`placedSites_arrow_transport` to `caseArrow_transport`), which proves each over any sort
  signature; here each keeps its name and its statement at the generated types, in a line. The
  atom of a cut is immaterial to its composites, by definition (`compositeExecution_cutAtom`):
  R00's wiring reads only the leaves of the cut formula.
- *The category, at the fixed typing*, each law the owner's statement at the generated types,
  which reads the base's composition theorem over a sort signature at a typing of three or four
  atoms and carries it to the fixed typing: composites exist under `HMGU`
  (`exists_composite_arrowTyping`), each is a case-defined arrow with relation `R_g ∘ R_f`
  (`composite_arrowTyping`, Lemma A), `≃_c` is a congruence (`composite_congr_arrowTyping`), the
  identity is a unit (`units_arrowTyping`), and composition is associative (`assoc_arrowTyping`).
  Existence takes `HMGU`; the four laws are about supplied executions, and take no global `HMGU`
  premise.
- *The comparison with FinSet_{≠∅}*:
  - `V_A`, listed by `genValues`, is a finite nonempty set (`enumeratesValues_genValues`,
    `length_genValues_pos`);
  - `R_f` is a function `V_A → V_B` (`valueFunction_arrowRel`): its pairs are values
    (`isValue_of_arrowRel`), it is total, a member being exhaustive (IC6), and functional, `f` being
    determinate (`caseArrow_functional`);
  - two case-defined arrows are `≃_c` iff their functions are equal (D1-b at the fixed typing,
    `equivC_iff_arrowRel_arrowTyping`);
  - the identity's function is the diagonal (`arrowRel_identity`);
  - it is full: the ground split of a map of terms with closed outputs is a case-defined arrow
    whose function is the map (`caseArrow_groundSplit_values`): R_c-shaped
    (`rcShaped_groundSplit`), determinate, having no variable, and a member, being exhaustive (IC6
    on R_c-shaped arrows); every function, given by its graph, is read as such a map by finite
    choice (`exists_fun_of_forall_mem`, `exists_caseArrow_of_valueFunction`);
  - it is essentially surjective: `N_{k+1} = 1 + N_k`, with `N_1 = 1`, has `k + 1` values
    (`sizedType`, `length_genValues_sizedType`, `exists_enumeratesValues`).
- *The target*: `arrowCategoryEquivFinSet_holds`.
- *The bundled category, under `HMGU`* (the review of #498, item 1): the case-defined
  representatives (`CaseArrowRep`), `≃_c` as a setoid on them (`caseArrowSetoid`), and the quotient
  hom-types (`CaseHom`, with `CaseHom.ofRep` and `CaseHom.ofRep_eq_ofRep_iff`); the identity class
  (`CaseArrowRep.id`, `CaseHom.id`); and composition on the classes (`CaseHom.comp`), which takes
  `HMGU` as an argument and composes by an execution of the wired cut, chosen
  (`CaseArrowRep.comp`, `CaseArrowRep.comp_spec`), well defined by `composite_congr_arrowTyping`.
  Every actual cut of any representatives computes the composite class (`CaseHom.comp_ofRep`). The
  unit and associativity laws are equations in the quotient (`CaseHom.id_comp`, `CaseHom.comp_id`,
  `CaseHom.comp_assoc`). The interface is packaged as `LocalisedStellar.CategoryData`
  (`caseArrowCategory`), whose `comp g f` is `CaseHom.comp hMGU f g`; moved here from
  `CaseTyped.ProductUniversal` (the review of #519, item 7). Each of these is the owner's at
  `genSignature`, written as the owner's declaration or, for the carrier, equal to it by
  definition, and `caseArrowCategory hMGU` is the owner's `arrowQuotientCategory` at the generated
  types' sort oracle, code and values.
- *The comparison on the hom-types*: a class goes to its function `ValueSet A → ValueSet B`
  (`CaseHom.toFun`, through `CaseArrowRep.toFun`, `CaseArrowRep.arrowRel_toFun` and
  `CaseArrowRep.toFun_eq_iff`), whose graph is `R_f` (`CaseHom.arrowRel_iff_toFun`). It keeps
  identities and composition, as equations of functions (`CaseHom.toFun_id`,
  `CaseHom.toFun_comp`), and it is injective, faithful (`CaseHom.toFun_injective`), and surjective,
  full (`CaseHom.toFun_surjective`). On objects each `ValueSet A` is a finite nonempty set
  (`valueSet_finite`), and every `Fin n`, `n > 0`, is in bijection with some `ValueSet A`
  (`exists_valueSet_bijection`): essential surjectivity, clause 14 on the value types, through
  `bijective_of_enumeratesValues`. `V_{B × C}` is the cartesian product `V_B × V_C`, by `pair`
  (`valuePair`, `valuePair_bijective`); moved here from `CaseTyped.ProductUniversal`, their
  statements unchanged (the review of #519, item 7).
- *Objects are syntax* (calibration; the review of #498, item 3): two generated types with as
  many values are isomorphic, by representatives whose two composites exist under `HMGU` and are
  `≃_c` to the identity (`isomorphic_of_length_genValues_eq`), through the pairing of their lists
  of values position by position (`valuePairing`, `valueFunction_valuePairing`,
  `valuePairing_comp_iff`), and as objects of the bundled category, by an isomorphism in the
  quotient (`CaseHom.iso_of_length_genValues_eq`). Conversely, under `HMGU`, isomorphic objects
  have as many closed values (`CaseHom.length_genValues_eq_of_iso`, through
  `length_genValues_le_of_injective`). And `(1 + 1) + 1` and `1 + (1 + 1)` are two distinct,
  isomorphic objects (`sumAssoc_isomorphic`).

**Source contract.** The #58 records by comment id, and the reports of the Gate 0 notes, cited by
the plan's labels (§0).
- TS's record 7229504670, §3, l. 73: "The comparison functor to FinSet is faithful (by separation)
  and full (by full splits). Every nonempty size is generated, so M_c^gen ≃ FinSet_{≠∅}"; l. 77,
  "objects: they are syntax, and (1+1)+1 ≠ 1+(1+1), though the two are isomorphic". VTs confirmed
  it: record 7230621504, l. 42, "Lemma U, and adequacy, M_c^gen ≃ FinSet_{≠∅}".
- TFb's record 7230026267 §3, l. 103: "uniqueness, terminality and M_c^gen ≃ FinSet_{≠∅}, by
  separation, with FinSet as an oracle only"; TFb's report §1.1, l. 127: "the comparison is full
  (every function is a ground split), faithful (R2), and essentially surjective (every size n ≥ 1
  is a generated type). FinSet is used as an oracle only".
- Review 32, 7235747978, l. 11: "What it reconstructs is finite, set-level dependent mathematics:
  M_c^gen ≃ FinSet_{≠∅}".
- IK's report: l. 84, "Its finite part is FinSet_{≠∅}"; l. 113, "M_c^gen ≃ FinSet_{≠∅} is
  unchanged, as the full subcategory of M_c^N on finite types"; l. 308, "every function between
  finite sets is given by a ground split".
- DT's report §1.10, ll. 330–332 (the K3 analogue, and composition on its classes), with the DT/GC
  record 7236434619 §2, l. 86: "The comonoid morphisms are exactly the functions, and they form
  M_c^gen"; and the synthesis 7240184179 §4, l. 72, whose "the comonoid morphisms as the
  functions" is the ledger's G1.cmor.
- The review of #496, its follow-ups, quoted above.
- The review of #498: item 1, the bundled interface ("construct the thin quotient interface under
  explicit HMGU, with comp chosen from exists_composite_arrowTyping and well-defined by
  composite_congr_arrowTyping, and show the comparison on actual hom-types"), citing the Stacks
  Project, Lemma 4.2.19 (tag 02C3), for the equivalence that a fully faithful, essentially
  surjective functor gives, which needs no inverse functor here; item 3, the calibration's
  existence clause, the converse, and "equivalence, not an asserted isomorphism"; item 4, the
  ceiling (below).

**What is not claimed.**
- That the arrows are the classes of all the members of `⊢ A^⊥, B`: they are those of the
  case-defined arrows, though every member satisfying the copy law is `≃_c` to one
  (`CaseTyped.Members`); members that are not functional compose, under GC's `Ex_sl`, into total
  relations, which is not here.
- Finite nonempty sets as objects: the objects are generated types, syntax; `(1 + 1) + 1` and
  `1 + (1 + 1)` are two distinct, isomorphic objects (`sumAssoc_isomorphic`). The comparison is an
  equivalence, through its essential surjectivity; no isomorphism of categories is asserted, and
  no inverse functor is built. Against the skeletal `FinSet_{≠∅}`, whose objects are the sizes
  `Fin n`, the comparison is not injective on objects; against an arbitrary presentation of the
  finite nonempty sets, nothing beyond the equivalence is claimed.
- That composition is relational: it is execution, `CompositeExecution`, existing under `HMGU`;
  relational composition is only what the comparison computes from it.
- Limits and comprehension (the review of #498, item 4). `FinSet_{≠∅}` has no initial object:
  from any nonempty set there are two functions to `2 = 1 + 1`. Nor has it all pullbacks: the two
  point inclusions `1 → 2` have no cone from a nonempty object, since at each element of a cone's
  vertex the two composite legs take the two distinct values of `2`, where a cone needs them
  equal; in `FinSet` their pullback is empty. So the equivalence implies neither arbitrary
  comprehension nor all finite limits in `M_c^gen`. Separate targets stay separate: products and
  coproducts with their universal properties (TFb's R7); stable inhabited comprehension; the zero
  type, and the repair of empty fibres; generic and relational terms; the higher identities of the
  H and HD tracks; and `⅋`-stages.
- Anything unconditional or univalent: the bundled category and the equivalence are conditional on
  `HMGU`, for the existence of composites, and nothing here is a HoTT or univalence result.

**Choices made here.**
- *The typing* is fixed by `arrowTyping` (`CaseTyped.Targets`) and proved immaterial, rather than
  quantified over: a hom-set then depends on its two types alone.
- *The laws are the owner's.* It reads them off the base's composition theorems over a sort
  signature at the typing of three or four atoms, `fun n => [A, B, C][n]?`, where those put all
  the factors, and carries them to the fixed typing by the typing lemmas; this module did the same
  from D-3's targets until the switch-over, and now instantiates the owner's statements.
- *The carrier keeps its own text, and is the owner's by definition*: the two types and the
  class map. The structure on it, which is the setoid, the operations, the laws and the category,
  is written as the owner's.
  - `CaseArrowRep A B` stays the subtype at `arrowTyping A B`, as `arrowTyping` stays in
    `CaseTyped.Targets`. It is the owner's `ArrowQuotientRep A B`, by `rfl`; but a statement that
    reads a representative's constellation `f.1`, or builds a representative `⟨E, h⟩`, records
    this subtype's predicate, so with the type defined as `ArrowQuotientRep A B`, whose predicate
    is at `arrowQuotientTyping A B`, six statements of this module, and those of the modules
    above that mention a representative, would change to types equal by definition only.
  - `CaseHom A B` stays the quotient by `caseArrowSetoid A B`, which is the owner's setoid. It is
    the owner's `ArrowQuotientHom A B`, by `rfl`; but written as that, the representatives of a
    class would have the owner's type in every proof by induction on a class, where
    `CaseArrowRep.toFun` and its lemmas are not found by name: two proofs of this module, two of
    `CaseTyped.Coproducts`, one of `CaseTyped.ProductUniversal` and one of
    `CaseTyped.TableComparisonProofs` would not compile unchanged.
  - `CaseHom.ofRep` stays the quotient map of `caseArrowSetoid A B`, so that the quotient and its
    class map are spelled together. It is the owner's `ArrowQuotientHom.ofRep`, by `rfl`; but
    written as that, a proof that two classes are equal would read the owner's setoid off the
    class map and this module's off the hom-type, and the statements of two proofs that Lean
    lifts out of definitions above (the pairing's and the copairing's, that they respect `≃_c`)
    would change to types equal by definition only.
- *FinSet's functions are graphs* (`ValueFunction`), so the arrow map needs no choice; fullness
  reads a map of terms off a graph by finite choice over `genValues A`.
- *`V_A` is listed by `genValues`*, in its order; any list of `V_A` without repetition would do.
- *`N_n`* is `sizedType (n − 1)`: `sizedType k` has `k + 1` values.
- *The bundled category is a quotient of a subtype*, with core's `Quotient`, and no category
  library: the hom-type, the identities, composition and the laws, as definitions and equations.
  `HMGU` is an explicit argument of composition, the one place it enters: it is sufficient for the
  existence of composites, which is what the owner's composition takes, and no part of the
  quotient's definition. A composite of two representatives is chosen by `Classical.choose`,
  since its existence is a proposition; two proofs of that existence give one chosen composite.
  The actual cuts stay apart from that choice, each computing the class (`CaseHom.comp_ofRep`);
  of two supplied executions of one cut nothing is said but that they are `≃_c`.
- *The same interface as `LocalisedStellar.CategoryData`* (`caseArrowCategory`), the record that
  R00's adapters and the product's universal property read, so that the bundled category's data
  is packaged where the category is, and no later module is imported for it. It adds nothing: its
  fields are `CaseHom`, `CaseHom.id`, `CaseHom.comp` and their three laws, the factors swapped,
  each by definition, the record being the owner's `arrowQuotientCategory`.
- *Composition is written `comp hMGU f g`, `f` first*, as `CompositeExecution` reads its factors:
  it is `g ∘ f`.
- *The comparison on the hom-types goes to functions between value types*,
  `ValueSet A → ValueSet B`, rather than to graphs. These are FinSet's hom-sets themselves, with
  `fun x => g (f x)` as composition and `fun x => x` as identity, so the functor laws are
  equations of functions, and relational composition enters neither definition. Faithful and full
  are then the injectivity and surjectivity of one map between two types, over every function on
  the finite value types, not only the maps of terms. The function of a class reads each value off
  its relation by `Classical.choose`, which the relation's functionality makes unique. The graph
  form (`ValueFunction`) stays the target's, and `CaseHom.arrowRel_iff_toFun` links the two.

**Choice.** The library's terms have no decidable equality, so the finite choice
`exists_fun_of_forall_mem` decides equality of terms classically, and
`length_genValues_le_of_injective` decides classically whether a term is a value. The bundled
category chooses its composites, and its comparison each function's values, by `Classical.choose`
(`CaseArrowRep.comp`, `CaseArrowRep.toFun`). `Classical.choice` also enters through
`CompositeExecution` (`SiteRelocation.relocate`, `freezeRay`), through D1-b
(`equivC_iff_arrowRel`), and through IC6 and determinacy (`memberIffExhaustive_holds`,
`arrowSequent_iff_exhaustiveAt`, `caseArrow_functional`), the identity's membership among them.
Its users here:
- `exists_fun_of_forall_mem`, `compositeExecution_cutAtom`, the five laws at the fixed typing,
  `valueFunction_arrowRel`, `equivC_iff_arrowRel_arrowTyping`, `caseArrow_groundSplit_values`,
  `exists_caseArrow_of_valueFunction` and `arrowCategoryEquivFinSet_holds`;
- in the bundled category, `CaseArrowRep.id`, `CaseArrowRep.comp`, `CaseArrowRep.comp_spec`,
  `CaseArrowRep.toFun`, `CaseArrowRep.arrowRel_toFun`, `CaseArrowRep.toFun_eq_iff`, `CaseHom.id`,
  `CaseHom.comp`, `CaseHom.comp_ofRep`, `CaseHom.id_comp`, `CaseHom.comp_id`, `CaseHom.comp_assoc`,
  `caseArrowCategory`, `CaseHom.toFun`, `CaseHom.arrowRel_iff_toFun`, `CaseHom.toFun_id`,
  `CaseHom.toFun_comp`, `CaseHom.toFun_injective` and `CaseHom.toFun_surjective`;
- in the calibration, `isomorphic_of_length_genValues_eq`, `CaseHom.iso_of_length_genValues_eq`,
  `length_genValues_le_of_injective`, `CaseHom.length_genValues_eq_of_iso` and
  `sumAssoc_isomorphic`.

Choice-free: the typing lemmas (`arrowLocation_congr` to `caseArrow_arrowTyping_iff`, but
`compositeExecution_cutAtom`), `enumeratesValues_genValues`, `length_genValues_pos`,
`arrowRel_identity`, `sizedType`, `length_genValues_sizedType`, `exists_enumeratesValues`,
`CaseArrowRep`, `caseArrowSetoid`, `CaseHom`, `ValueSet`, `CaseHom.ofRep`,
`CaseHom.ofRep_eq_ofRep_iff`, `bijective_of_enumeratesValues`, `valueSet_finite`,
`exists_valueSet_bijection`, `valuePair`, `valuePair_bijective`, `valuePairing`,
`valueFunction_valuePairing` and `valuePairing_comp_iff`.

**Ledger** (plan §4). Scope: base.
- Generated here:
  - `arrowCategoryEquivFinSet_holds` (G1.cmor, given S0.*, S1.wire and L.hMGU);
  - `valueFunction_arrowRel`, `caseArrow_groundSplit_values` and
    `exists_caseArrow_of_valueFunction` (G1.cmor, given S0.*), and `exists_enumeratesValues`
    (G1.cmor, given S0.sorts and S0.pres);
  - `equivC_iff_arrowRel_arrowTyping` (G1.eqc, given S0.*);
  - the laws at the fixed typing, `exists_composite_arrowTyping` (G1.comp, given S0.*, S1.wire and
    L.hMGU), `composite_arrowTyping`, `composite_congr_arrowTyping`, `units_arrowTyping` and
    `assoc_arrowTyping` (G1.comp, given S0.* and S1.wire);
  - the bundled category's laws, `CaseHom.comp_ofRep`, `CaseHom.id_comp`, `CaseHom.comp_id` and
    `CaseHom.comp_assoc` (G1.comp, given S0.*, S1.wire and L.hMGU);
  - the comparison on the hom-types, `CaseHom.toFun_id`, `CaseHom.toFun_injective` and
    `CaseHom.toFun_surjective` (G1.cmor, given S0.*) and `CaseHom.toFun_comp` (G1.cmor, given S0.*,
    S1.wire and L.hMGU), and on objects `valueSet_finite`, `exists_valueSet_bijection` and
    `valuePair_bijective` (G1.cmor, given S0.sorts and S0.pres);
  - `isomorphic_of_length_genValues_eq`, `CaseHom.iso_of_length_genValues_eq` and
    `CaseHom.length_genValues_eq_of_iso` (G1.cmor, given S0.*, S1.wire and L.hMGU).
- Calibration: `sumAssoc_isomorphic` (G1.cmor, given S0.*, S1.wire and L.hMGU; proved).
- Support, proved:
  - the typing lemmas (S0.sequent; `compositeExecution_cutAtom` S0.exec) and `arrowRel_identity`
    (S0.sequent);
  - `enumeratesValues_genValues`, `length_genValues_pos`, `length_genValues_sizedType`,
    `valuePairing`, `valueFunction_valuePairing`, `valuePairing_comp_iff`, `ValueSet`,
    `valuePair`, `bijective_of_enumeratesValues` and `length_genValues_le_of_injective` (S0.pres),
    and `sizedType` (S0.sorts);
  - the bundled category's data, `CaseArrowRep`, `caseArrowSetoid`, `CaseHom`, `CaseHom.ofRep`,
    `CaseHom.ofRep_eq_ofRep_iff`, `CaseArrowRep.id`, `CaseHom.id`, `CaseArrowRep.comp`,
    `CaseArrowRep.comp_spec` and `CaseHom.comp` (G1.comp), and `caseArrowCategory` (G1.comp, given
    S0.*, S1.wire and L.hMGU);
  - the comparison's data, `CaseArrowRep.toFun`, `CaseArrowRep.arrowRel_toFun`,
    `CaseArrowRep.toFun_eq_iff`, `CaseHom.toFun` and `CaseHom.arrowRel_iff_toFun` (G1.cmor);
  - the finite choice `exists_fun_of_forall_mem` (no item).
- Supplied here: nothing.

**Imports.** `CaseTyped.ArrowQuotientProofs`, for the owner's theorems (the seven statements at
a sort signature, `arrowQuotientIdentity_at` to `arrowQuotientSeparation_at`; the typing at the
fixed typing; the classes' lemmas; `arrowQuotientCategory`), and through it
`CaseTyped.ArrowQuotient` (the owner's definitions) and `CaseTyped.ChainExecutions`
(`SortCode.gen`). `CaseTyped.Composition`, for the identity star (`idArrow_eq_listStar`); through
it `CaseTyped.DeterminacyCriterion` (`caseArrow_functional`, `arrowSequent_iff_exhaustiveAt`),
`CaseTyped.ArrowRelations` (`isValue_of_arrowRel`, `exhaustiveAt_iff_arrowRel`),
`CaseTyped.InternalCompleteness` (`memberIffExhaustive_holds`), `CaseTyped.ArrowPlacement` (the
typing transport, `placedSites_arrow_transport` to `caseArrow_transport`; the location's sorts;
`arrowShape_of_rcShaped`) and F1's `CaseTyped.Grounding` (`InTWith.exists_of_hasVar`,
`SortOracle.gen`). `CaseTyped.Realisation`, for #495's ground split (`groundSplit`,
`groundSplit_eq_some`, `arrowShape_groundSplit`, `rcShaped_groundSplit`,
`arrowRel_groundSplit_iff`); through it `CaseTyped.PointBiorthogonals` (`genValues`,
`mem_genValues_iff`, `genValues_nodup`, `instanceSet_value_iff`) and `CaseTyped.CoPoints`
(`isValue_genValue`). Core's `Quotient` (with `Quotient.lift` and `Quotient.inductionOn₂`),
`Function.Injective`, `Function.Surjective` and `List.Nodup.length_le_of_subset` are Lean's core
library. `LocalisedStellar.CategoryData`, the model-free record of a category's data, for
`caseArrowCategory`. No calibration module is imported, and no foundation module imports this one.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

/-! ## The typing is immaterial

The location of `⊢ A^⊥, B` and its case-defined arrows read the assignment `κ` at the two atoms
only, through their sorts, and the placement through its sites and signs only, which are the same
for every pair of atoms. The first eleven lemmas are `CaseTyped.ArrowPlacement`'s typing
transport, which proves each over any sort signature, under the names and at the statements that
this module gave them. -/

section Typing

variable {κ κ' : Nat → Option (CaseSort genSignature.Base)} {a b a' b' : Nat}

/-- **The location of `⊢ A^⊥, B` reads `κ` at its two atoms only** (support; ledger S0.sequent):
the location is the two roots, at the sorts `κ a` and `κ b`. `arrowLocation_transport`
(`CaseTyped.ArrowPlacement`) at the generated types. No choice. -/
theorem arrowLocation_congr (ha : κ a = κ' a') (hb : κ b = κ' b') :
    arrowLocation κ a b = arrowLocation κ' a' b' :=
  arrowLocation_transport ha hb

/-- **The sites of `⊢ A^⊥, B` do not depend on its atoms** (support; ledger S0.sequent): they are
the two roots. `placedSites_arrow_transport` (`CaseTyped.ArrowPlacement`), under this module's
name. No choice. -/
theorem placedSites_arrow_congr :
    placedSites (arrowPlacement a b) = placedSites (arrowPlacement a' b') :=
  placedSites_arrow_transport

/-- **Nor do its signs** (support; ledger S0.sequent): a leaf's sign reads whether it is an atom
or a negated atom, not its index, so the two are equal by definition.
`placedSign_arrow_transport` (`CaseTyped.ArrowPlacement`), under this module's name. No axiom. -/
theorem placedSign_arrow_congr :
    placedSign (arrowPlacement a b) = placedSign (arrowPlacement a' b') :=
  placedSign_arrow_transport

/-- **Nor its input site** (support; ledger S0.sequent): the first root.
`inputSite_arrow_transport` (`CaseTyped.ArrowPlacement`), under this module's name. No choice. -/
theorem inputSite_arrow_congr :
    InputSite (arrowPlacement a b) = InputSite (arrowPlacement a' b') :=
  inputSite_arrow_transport

/-- **Nor R00's admissible shape over it** (support; ledger S0.sequent), which reads the placement
through its sites and signs only. `admissibleShaped_arrow_transport` (`CaseTyped.ArrowPlacement`),
under this module's name. No choice. -/
theorem admissibleShaped_arrow_congr {Φ : RawConstellation signature} :
    LocalisedStellar.AdmissibleShaped (arrowPlacement a b) Φ ↔
      LocalisedStellar.AdmissibleShaped (arrowPlacement a' b') Φ :=
  admissibleShaped_arrow_transport

/-- **Nor its input rays** (support; ledger S0.sequent). `inputRayAt_arrow_transport`
(`CaseTyped.ArrowPlacement`), under this module's name. No choice. -/
theorem inputRayAt_arrow_congr :
    InputRayAt (arrowPlacement a b) = InputRayAt (arrowPlacement a' b') :=
  inputRayAt_arrow_transport

/-- **R_c-shape at `⊢ A^⊥, B` reads `κ` at its two atoms only** (support; ledger S0.sequent): its
location, and its placement through the sites, the input site and R00's admissible shape.
`rcShaped_arrow_transport` (`CaseTyped.ArrowPlacement`) at the generated types. No choice. -/
theorem rcShaped_arrow_congr (ha : κ a = κ' a') (hb : κ b = κ' b')
    {f : RawConstellation signature} :
    RcShaped κ (arrowPlacement a b) f ↔ RcShaped κ' (arrowPlacement a' b') f :=
  rcShaped_arrow_transport ha hb

/-- **So does determinacy** (support; ledger S0.sequent): through the location and the input site.
`determinate_arrow_transport` (`CaseTyped.ArrowPlacement`) at the generated types. No choice. -/
theorem determinate_arrow_congr (ha : κ a = κ' a') (hb : κ b = κ' b')
    {f : RawConstellation signature} :
    Determinate (arrowLocation κ a b) (arrowPlacement a b) f ↔
      Determinate (arrowLocation κ' a' b') (arrowPlacement a' b') f :=
  determinate_arrow_transport ha hb

/-- **And R_c-admissibility** (support; ledger S0.sequent). `rcAdmissible_arrow_transport`
(`CaseTyped.ArrowPlacement`) at the generated types. No choice. -/
theorem rcAdmissible_arrow_congr (ha : κ a = κ' a') (hb : κ b = κ' b')
    {f : RawConstellation signature} :
    RcAdmissible κ (arrowPlacement a b) f ↔ RcAdmissible κ' (arrowPlacement a' b') f :=
  rcAdmissible_arrow_transport ha hb

/-- **The members of `⊢ A^⊥, B` read `κ` at its two atoms only, through their sorts** (support;
ledger S0.sequent): at a case-typed atom, the positive literal is the co-points' orthogonal and the
negative literal the type, both at the literal's location, and neither reads the atom's index
(`posLiteral`, `negLiteral`). At an R00 atom R00's generators read the index, which is why both
atoms are asked to be case-typed. `arrowSequent_transport` (`CaseTyped.ArrowPlacement`) at the
generated types. No choice. -/
theorem arrowSequent_congr {A B : CaseSort genSignature.Base} (ha : κ a = some A)
    (ha' : κ' a' = some A) (hb : κ b = some B) (hb' : κ' b' = some B) :
    arrowSequent κ a b = arrowSequent κ' a' b' :=
  arrowSequent_transport ha ha' hb hb'

/-- **The case-defined arrows `A → B` do not depend on the typing** (support; ledger S0.sequent):
at every `κ`, `a` and `b` with `κ a = some A` and `κ b = some B` they are the same constellations.
`caseArrow_transport` (`CaseTyped.ArrowPlacement`) at the generated types. No choice. -/
theorem caseArrow_congr {A B : CaseSort genSignature.Base} (ha : κ a = some A)
    (ha' : κ' a' = some A) (hb : κ b = some B) (hb' : κ' b' = some B)
    {f : RawConstellation signature} :
    CaseArrow κ a b f ↔ CaseArrow κ' a' b' f :=
  caseArrow_transport ha ha' hb hb'

/-- **The atom of a cut is immaterial to its composites** (support; ledger S0.exec): R00's wiring
and the cut sites read the cut formula's leaves, not its atom's index, so the two are equal by
definition. The second clause of the owner's `arrowQuotientTypingImmaterial_holds`. The statement
mentions `CompositeExecution`, so it uses `Classical.choice`. -/
theorem compositeExecution_cutAtom (b b' : Nat) (f g E : RawConstellation signature) :
    CompositeExecution b f g E ↔ CompositeExecution b' f g E :=
  arrowQuotientTypingImmaterial_holds.2 b b' f g E

/-- **The location of `⊢ A^⊥, B` is the fixed typing's** (support; ledger S0.sequent): the
owner's `arrowQuotientLocation_typing` at the generated types, `arrowTyping` being its fixed
typing there. No choice. -/
theorem arrowLocation_arrowTyping {A B : CaseSort genSignature.Base} (ha : κ a = some A)
    (hb : κ b = some B) : arrowLocation κ a b = arrowLocation (arrowTyping A B) 0 1 :=
  arrowQuotientLocation_typing ha hb

/-- **So are its case-defined arrows** (support; ledger S0.sequent): the owner's
`arrowQuotientCaseArrow_typing_iff` at the generated types. No choice. -/
theorem caseArrow_arrowTyping_iff {A B : CaseSort genSignature.Base} (ha : κ a = some A)
    (hb : κ b = some B) {f : RawConstellation signature} :
    CaseArrow κ a b f ↔ CaseArrow (arrowTyping A B) 0 1 f :=
  arrowQuotientCaseArrow_typing_iff ha hb

end Typing

/-! ## The category, at the fixed typing

The owner's seven statements at the generated types, under this module's names and at its
statements: the base's composition theorems over a sort signature, stated at one assignment with
the factors at distinct atoms, which `CaseTyped.ArrowQuotientProofs` reads at the typing of three
or four atoms `fun n => [A, B, C][n]?` and carries to the fixed typing. -/

section Category

variable {A B C D : CaseSort genSignature.Base} {f g h E : RawConstellation signature}

/-- **Composites exist, with principal unifiers** (generated; ledger G1.comp, given S0.*, S1.wire
and L.hMGU): the owner's `arrowQuotientExecutions_at hMGU` at the generated types, which is the
base's `composite_exists_execution_at` at the typing `[A, B, C]`. `HMGU` is sufficient for the
existence; it is the one hypothesis. -/
theorem exists_composite_arrowTyping (hMGU : HMGU) (hf : CaseArrow (arrowTyping A B) 0 1 f)
    (hg : CaseArrow (arrowTyping B C) 0 1 g) : ∃ E, CompositeExecution 1 f g E :=
  arrowQuotientExecutions_at hMGU A B C ⟨f, hf⟩ ⟨g, hg⟩

/-- **Lemma A at the fixed typing** (generated; ledger G1.comp, given S0.* and S1.wire): every
composite of `f : A → B` and `g : B → C` is a case-defined arrow `A → C` with relation
`R_g ∘ R_f`. The owner's `arrowQuotientLemmaA_at` at the generated types' sort oracle, code and
values, which is the base's `compositionLemmaA_at` at the typing `[A, B, C]`. About a supplied
execution: no global `HMGU` premise. -/
theorem composite_arrowTyping (hf : CaseArrow (arrowTyping A B) 0 1 f)
    (hg : CaseArrow (arrowTyping B C) 0 1 g) (hE : CompositeExecution 1 f g E) :
    CaseArrow (arrowTyping A C) 0 1 E ∧ ∀ x z,
      ArrowRel genSignature (arrowLocation (arrowTyping A C) 0 1) (rootSite 0) (rootSite 1) E x z ↔
        ∃ y, ArrowRel genSignature (arrowLocation (arrowTyping A B) 0 1) (rootSite 0) (rootSite 1)
            f x y ∧
          ArrowRel genSignature (arrowLocation (arrowTyping B C) 0 1) (rootSite 0) (rootSite 1)
            g y z :=
  arrowQuotientLemmaA_at SortOracle.gen SortCode.gen isValue_genValue A B C ⟨f, hf⟩ ⟨g, hg⟩ E hE

/-- **`≃_c` is a congruence for composition, at the fixed typing** (generated; ledger G1.comp,
given S0.* and S1.wire): the owner's `arrowQuotientCongr_at` at the generated types' sort oracle,
code and values, which is the base's `compositionCongr_at` at the typing `[A, B, C]`. About
supplied executions: no global `HMGU` premise. -/
theorem composite_congr_arrowTyping {f' g' E' : RawConstellation signature}
    (hf : CaseArrow (arrowTyping A B) 0 1 f) (hf' : CaseArrow (arrowTyping A B) 0 1 f')
    (hg : CaseArrow (arrowTyping B C) 0 1 g) (hg' : CaseArrow (arrowTyping B C) 0 1 g')
    (hff : EquivC (arrowLocation (arrowTyping A B) 0 1) f f')
    (hgg : EquivC (arrowLocation (arrowTyping B C) 0 1) g g')
    (hE : CompositeExecution 1 f g E) (hE' : CompositeExecution 1 f' g' E') :
    EquivC (arrowLocation (arrowTyping A C) 0 1) E E' :=
  arrowQuotientCongr_at SortOracle.gen SortCode.gen isValue_genValue A B C ⟨f, hf⟩ ⟨f', hf'⟩
    ⟨g, hg⟩ ⟨g', hg'⟩ hff hgg E E' hE hE'

/-- **The identity is a case-defined arrow, and a unit, at the fixed typing** (generated; ledger
G1.comp, given S0.* and S1.wire): the owner's `arrowQuotientIdentity_at`, at the generated types'
values, and `arrowQuotientUnits_at`, at their sort oracle, code and values, read at the star
`ι`, which is `Fixtures.idArrow` (`idArrow_eq_listStar`). They are the base's
`caseArrow_idArrow_at` and `compositionUnits_at`. About supplied executions: no global `HMGU`
premise. -/
theorem units_arrowTyping {ι : RawConstellation signature}
    (hι : ι = RawConstellation.ofList [listStar [LocalisedStellar.siteRay true (rootSite 0) X,
      LocalisedStellar.siteRay false (rootSite 1) X]]) (A : CaseSort genSignature.Base) :
    CaseArrow (arrowTyping A A) 0 1 ι ∧
      ∀ (B : CaseSort genSignature.Base) (f : RawConstellation signature),
        CaseArrow (arrowTyping A B) 0 1 f →
        (∀ E, CompositeExecution 1 ι f E → EquivC (arrowLocation (arrowTyping A B) 0 1) E f) ∧
        ∀ E, CompositeExecution 1 f ι E → EquivC (arrowLocation (arrowTyping A B) 0 1) E f := by
  rw [hι, ← idArrow_eq_listStar]
  exact ⟨arrowQuotientIdentity_at isValue_genValue A, fun B f hf =>
    arrowQuotientUnits_at SortOracle.gen SortCode.gen isValue_genValue A B ⟨f, hf⟩⟩

/-- **Composition is associative, at the fixed typing** (generated; ledger G1.comp, given S0.* and
S1.wire): the owner's `arrowQuotientAssoc_at` at the generated types' sort oracle, code and
values, which is the base's `compositionAssoc_at` at the typing `[A, B, C, D]`. About supplied
executions: no global `HMGU` premise. -/
theorem assoc_arrowTyping {E₁ E₂ E₃ E₄ : RawConstellation signature}
    (hf : CaseArrow (arrowTyping A B) 0 1 f) (hg : CaseArrow (arrowTyping B C) 0 1 g)
    (hh : CaseArrow (arrowTyping C D) 0 1 h) (h₁ : CompositeExecution 1 f g E₁)
    (h₂ : CompositeExecution 1 E₁ h E₂) (h₃ : CompositeExecution 1 g h E₃)
    (h₄ : CompositeExecution 1 f E₃ E₄) :
    EquivC (arrowLocation (arrowTyping A D) 0 1) E₂ E₄ :=
  arrowQuotientAssoc_at SortOracle.gen SortCode.gen isValue_genValue A B C D ⟨f, hf⟩ ⟨g, hg⟩
    ⟨h, hh⟩ E₁ E₂ E₃ E₄ h₁ h₂ h₃ h₄

end Category

/-! ## The comparison with FinSet_{≠∅}

`A ↦ V_A`, `[f] ↦ R_f`: objects to finite nonempty sets, arrows to functions, faithfully, fully and
essentially surjectively, with FinSet_{≠∅} as an oracle (`EnumeratesValues`, `ValueFunction`). -/

section Comparison

variable {A B : CaseSort genSignature.Base} {f g : RawConstellation signature}

/-- **`genValues` lists `V_A`, each value once** (support; ledger S0.pres): by `mem_genValues_iff`
and `genValues_nodup`, read through any `n` equal to its length. No choice. -/
theorem enumeratesValues_genValues {n : Nat} (hn : (genValues A).length = n) :
    EnumeratesValues A (fun i : Fin n => (genValues A)[i.1]'(hn ▸ i.2)) := by
  refine ⟨fun i => mem_genValues_iff.mp (List.getElem_mem _), fun i j hij => Fin.ext ?_,
    fun v hv => ?_⟩
  · exact (List.Nodup.getElem_inj (genValues_nodup A)).mp hij
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (mem_genValues_iff.mpr hv)
    exact ⟨⟨i, hn ▸ hi⟩, rfl⟩

/-- **`V_A` is nonempty** (support; ledger S0.pres): `genValue A` is a value. No choice. -/
theorem length_genValues_pos (A : CaseSort genSignature.Base) : 0 < (genValues A).length :=
  List.length_pos_of_mem (mem_genValues_iff.mpr (isValue_genValue A))

/-- **A case-defined arrow's relation is a function `V_A → V_B`** (generated; ledger G1.cmor, given
S0.*; DT report §1.10, ll. 330–331): its pairs are values (`isValue_of_arrowRel`); it is total, a
member being exhaustive (IC6, `memberIffExhaustive_holds`, with `exhaustiveAt_iff_arrowRel`); and
functional (`caseArrow_functional`). -/
theorem valueFunction_arrowRel (hf : CaseArrow (arrowTyping A B) 0 1 f) :
    ValueFunction A B
      (ArrowRel genSignature (arrowLocation (arrowTyping A B) 0 1) (rootSite 0) (rootSite 1)
        f) := by
  have h0 : arrowTyping A B 0 = some A := rfl
  have h1 : arrowTyping A B 1 = some B := rfl
  refine ⟨fun x y h => isValue_of_arrowRel (arrowLocation_sortAt_input.trans h0)
    (arrowLocation_sortAt_output.trans h1) h, fun x hx => ?_, (caseArrow_functional h0 h1 hf).2.2⟩
  exact (exhaustiveAt_iff_arrowRel (arrowShape_of_rcShaped h0 h1 hf.1.toRcShaped)).mp
    ((memberIffExhaustive_holds _ 0 1 A B h0 h1 f hf.1).mp hf.2) x hx

/-- **D1-b at the fixed typing** (generated; ledger G1.eqc, given S0.*): two case-defined arrows
`A → B` are `≃_c` exactly when their relations are equal. The owner's
`arrowQuotientSeparation_at` at the generated types' sort oracle, which is D1-b
(`equivC_iff_arrowRel`) on two representatives, each having a star. -/
theorem equivC_iff_arrowRel_arrowTyping (hf : CaseArrow (arrowTyping A B) 0 1 f)
    (hg : CaseArrow (arrowTyping A B) 0 1 g) :
    EquivC (arrowLocation (arrowTyping A B) 0 1) f g ↔ ∀ x y,
      ArrowRel genSignature (arrowLocation (arrowTyping A B) 0 1) (rootSite 0) (rootSite 1) f x y ↔
        ArrowRel genSignature (arrowLocation (arrowTyping A B) 0 1) (rootSite 0) (rootSite 1) g
          x y :=
  arrowQuotientSeparation_at SortOracle.gen A B ⟨f, hf⟩ ⟨g, hg⟩

/-- **The identity's relation is the diagonal of `V_A`, at the fixed typing** (support; ledger
S0.sequent): the owner's `arrowQuotientRel_idArrow` at the generated types, read at the star `ι`,
which is `Fixtures.idArrow` (`idArrow_eq_listStar`). It is the base's `arrowRel_idArrow_at` at the
typing `arrowTyping A A`, whose two atoms have one sort. No choice. -/
theorem arrowRel_identity {ι : RawConstellation signature}
    (hι : ι = RawConstellation.ofList [listStar [LocalisedStellar.siteRay true (rootSite 0) X,
      LocalisedStellar.siteRay false (rootSite 1) X]]) (A : CaseSort genSignature.Base)
    (x y : Term signature) :
    ArrowRel genSignature (arrowLocation (arrowTyping A A) 0 1) (rootSite 0) (rootSite 1) ι x y ↔
      x = y ∧ IsValue genSignature A x := by
  rw [hι, ← idArrow_eq_listStar]
  exact arrowQuotientRel_idArrow A x y

/-- **Finite choice, into maps of terms** (support): a relation total on a list of terms is read as
a map of terms on it. The library's terms have no decidable equality, so the map's cases are
decided classically: `Classical.choice`. -/
theorem exists_fun_of_forall_mem {P : Term signature → Term signature → Prop} :
    ∀ {l : List (Term signature)}, (∀ x ∈ l, ∃ y, P x y) →
      ∃ u : Term signature → Term signature, ∀ x ∈ l, P x (u x)
  | [], _ => ⟨id, fun _ h => absurd h List.not_mem_nil⟩
  | x :: l, h => by
      classical
      obtain ⟨y, hy⟩ := h x List.mem_cons_self
      obtain ⟨u, hu⟩ := exists_fun_of_forall_mem fun z hz => h z (List.mem_cons_of_mem x hz)
      refine ⟨fun z => if z = x then y else u z, fun z hz => ?_⟩
      by_cases hzx : z = x
      · subst hzx
        simpa using hy
      · simp only [hzx, ite_false]
        exact hu z ((List.mem_cons.mp hz).resolve_left hzx)

/-- **Every map `V_A → V_B` is realised by a case-defined arrow, its ground split with closed
outputs** (generated; ledger G1.cmor, given S0.*; TFb report l. 127, "every function is a ground
split"; IK report l. 308; DT report §1.5, l. 222): the ground split of `genValues A` with the output
`u c` at each `c` (#495's `groundSplit`) is R_c-shaped (`rcShaped_groundSplit`), determinate, since
it has no variable, and a member, being exhaustive (IC6 on R_c-shaped arrows,
`arrowSequent_iff_exhaustiveAt`); its relation relates each value `x` of `A` to `u x` only
(`arrowRel_groundSplit_iff`, `instanceSet_value_iff`). -/
theorem caseArrow_groundSplit_values {u : Term signature → Term signature}
    (hu : ∀ x, IsValue genSignature A x → IsValue genSignature B (u x)) :
    CaseArrow (arrowTyping A B) 0 1 (groundSplit (genValues A) u) ∧ ∀ x y,
      ArrowRel genSignature (arrowLocation (arrowTyping A B) 0 1) (rootSite 0) (rootSite 1)
          (groundSplit (genValues A) u) x y ↔ IsValue genSignature A x ∧ y = u x := by
  have h0 : arrowTyping A B 0 = some A := rfl
  have h1 : arrowTyping A B 1 = some B := rfl
  have hdom : ∀ c ∈ genValues A, IsValue genSignature A c ∧
      InT genSignature ((fun _ => fun _ => none) c) B (u c) := fun c hc =>
    ⟨mem_genValues_iff.mp hc, InTWith.mono (fun _ _ h => h.elim) (hu c (mem_genValues_iff.mp hc))⟩
  have hne : genValues A ≠ [] := List.ne_nil_of_mem (mem_genValues_iff.mpr (isValue_genValue A))
  have hshaped := rcShaped_groundSplit h0 h1 hne (genValues_nodup A) hdom
  have hrel : ∀ x y, ArrowRel genSignature (arrowLocation (arrowTyping A B) 0 1) (rootSite 0)
      (rootSite 1) (groundSplit (genValues A) u) x y ↔ IsValue genSignature A x ∧ y = u x :=
    fun x y => by
      rw [arrowRel_groundSplit_iff h0 h1 hdom, mem_genValues_iff]
      exact and_congr_right fun hx => instanceSet_value_iff (hu x hx)
  refine ⟨⟨⟨hshaped, ?_⟩, ?_⟩, hrel⟩
  · intro k s hs Γ _ x τ i _ hxi
    exfalso
    obtain ⟨c, hc, rfl⟩ := groundSplit_eq_some.mp hs
    have hcv := mem_genValues_iff.mp (List.mem_of_getElem? hc)
    revert hxi
    show ((if i.val = 0 then LocalisedStellar.siteRay true (rootSite 0) c
      else LocalisedStellar.siteRay false (rootSite 1) (u c) : Term signature)).HasVar x → False
    split
    · intro hxi
      obtain ⟨_, hx⟩ := hxi
      exact (InTWith.exists_of_hasVar hcv hx).elim fun _ h => h
    · intro hxi
      obtain ⟨_, hx⟩ := hxi
      exact (InTWith.exists_of_hasVar (hu c hcv) hx).elim fun _ h => h
  · exact (arrowSequent_iff_exhaustiveAt h0 h1 hshaped).mpr
      ((exhaustiveAt_iff_arrowRel arrowShape_groundSplit).mpr fun c hc =>
        ⟨u c, (hrel c (u c)).mpr ⟨hc, rfl⟩⟩)

/-- **Full: every function `V_A → V_B` is the relation of a case-defined arrow** (generated; ledger
G1.cmor, given S0.*; TS record 7229504670, l. 73, "full (by full splits)"; TFb report l. 127): the
function's graph is read as a map of terms on `genValues A` (`exists_fun_of_forall_mem`), whose
ground split realises it (`caseArrow_groundSplit_values`). -/
theorem exists_caseArrow_of_valueFunction {R : Term signature → Term signature → Prop}
    (hR : ValueFunction A B R) : ∃ f, CaseArrow (arrowTyping A B) 0 1 f ∧ ∀ x y,
      ArrowRel genSignature (arrowLocation (arrowTyping A B) 0 1) (rootSite 0) (rootSite 1) f x y ↔
        R x y := by
  obtain ⟨u, hu⟩ := exists_fun_of_forall_mem (l := genValues A) fun x hx =>
    hR.2.1 x (mem_genValues_iff.mp hx)
  have hu' : ∀ x, IsValue genSignature A x → R x (u x) := fun x hx =>
    hu x (mem_genValues_iff.mpr hx)
  obtain ⟨hcase, hrel⟩ := caseArrow_groundSplit_values (B := B)
    fun x hx => (hR.1 x (u x) (hu' x hx)).2
  refine ⟨_, hcase, fun x y => (hrel x y).trans ⟨?_, fun h => ?_⟩⟩
  · rintro ⟨hx, rfl⟩
    exact hu' x hx
  · have hx := (hR.1 x y h).1
    exact ⟨hx, hR.2.2 x y (u x) h (hu' x hx)⟩

/-- **`N_{k+1}`, a generated type with `k + 1` values** (support; ledger S0.sorts; the review of
#496's brief: "N_n = 1 + N_{n−1}, with N_1 = 1"): `N_1 = 1`, and `N_{k+2} = 1 + N_{k+1}`. -/
def sizedType : Nat → CaseSort genSignature.Base
  | 0 => .one
  | k + 1 => .sum .one (sizedType k)

/-- **`N_{k+1}` has `k + 1` values** (support; ledger S0.pres): `V_1` has one, and `V_{1 + τ}` one
more than `V_τ`. No choice. -/
theorem length_genValues_sizedType : ∀ k, (genValues (sizedType k)).length = k + 1
  | 0 => rfl
  | k + 1 => by
      simp only [sizedType, genValues, List.length_append, List.length_map,
        length_genValues_sizedType k, List.length_singleton]
      omega

/-- **Every nonempty finite size is generated** (generated; ledger G1.cmor, given S0.sorts and
S0.pres; TS record 7229504670, l. 73, "Every nonempty size is generated"; TFb report l. 127, "every
size n ≥ 1 is a generated type"): `Fin n`, `n > 0`, is in bijection with `V_{N_n}`, listed by
`genValues`. No choice. -/
theorem exists_enumeratesValues {n : Nat} (hn : 0 < n) :
    ∃ (A : CaseSort genSignature.Base) (e : Fin n → Term signature), EnumeratesValues A e :=
  ⟨_, _, enumeratesValues_genValues (A := sizedType (n - 1))
    ((length_genValues_sizedType (n - 1)).trans (by omega))⟩

end Comparison

/-! ## The target -/

/-- **`arrowCategoryEquivFinSet`, proved** (generated; ledger G1.cmor, given S0.*, S1.wire and
L.hMGU; TS record 7229504670, l. 73; TFb record 7230026267 §3, l. 103; the review of #496): the
typing and the cut's atom are immaterial (`arrowLocation_arrowTyping`, `caseArrow_arrowTyping_iff`,
`compositeExecution_cutAtom`); the category's composites exist under `HMGU`, are case-defined
arrows, respect `≃_c`, have the identity as a unit and associate (`exists_composite_arrowTyping`,
`composite_arrowTyping`, `composite_congr_arrowTyping`, `units_arrowTyping`, `assoc_arrowTyping`);
and the comparison `A ↦ V_A`, `[f] ↦ R_f` lands in FinSet_{≠∅} (`enumeratesValues_genValues`,
`length_genValues_pos`, `valueFunction_arrowRel`), is faithful and well defined
(`equivC_iff_arrowRel_arrowTyping`), keeps identities and composites (`arrowRel_identity`,
`composite_arrowTyping`), and is full (`exists_caseArrow_of_valueFunction`) and essentially
surjective (`exists_enumeratesValues`). -/
theorem arrowCategoryEquivFinSet_holds : arrowCategoryEquivFinSet :=
  ⟨fun _ _ _ _ _ ha hb =>
      ⟨arrowLocation_arrowTyping ha hb, fun _ => caseArrow_arrowTyping_iff ha hb⟩,
    compositeExecution_cutAtom,
    fun hMGU _ _ _ _ _ hf hg => exists_composite_arrowTyping hMGU hf hg,
    fun _ _ _ _ _ _ hf hg hE => (composite_arrowTyping hf hg hE).1,
    fun _ _ _ _ _ _ _ _ _ hf hf' hg hg' hff hgg hE hE' =>
      composite_congr_arrowTyping hf hf' hg hg' hff hgg hE hE',
    fun _ hι A => units_arrowTyping hι A,
    fun _ _ _ _ _ _ _ _ _ _ _ hf hg hh h₁ h₂ h₃ h₄ => assoc_arrowTyping hf hg hh h₁ h₂ h₃ h₄,
    fun A => ⟨_, _, length_genValues_pos A, enumeratesValues_genValues rfl⟩,
    fun _ _ _ hf => valueFunction_arrowRel hf,
    fun _ _ _ _ hf hg => equivC_iff_arrowRel_arrowTyping hf hg,
    fun _ hι A x y => arrowRel_identity hι A x y,
    fun _ _ _ _ _ _ hf hg hE => (composite_arrowTyping hf hg hE).2,
    fun _ _ _ hR => exists_caseArrow_of_valueFunction hR,
    fun _ hn => exists_enumeratesValues hn⟩

/-! ## The bundled category, under `HMGU`

The thin quotient interface that the review of #498 asks for, for later proofs to consume: the
case-defined representatives of the arrows `A → B` (`CaseArrowRep`), `≃_c` on them
(`caseArrowSetoid`), and the hom-type of their classes (`CaseHom`), with the identity class
(`CaseHom.id`) and composition on the classes (`CaseHom.comp`). It is the owner's quotient
(`CaseTyped.ArrowQuotient`) at `genSignature`: the setoid, the operations and the laws are the
owner's declarations, at the proofs of its hypotheses for the generated types, and the carrier
(`CaseArrowRep`, `CaseHom`, `CaseHom.ofRep`) keeps its own text. Composition takes
`HMGU` as an explicit argument and composes by execution: it chooses an execution of the wired cut
of two representatives (`CaseArrowRep.comp`), and it is well defined because every execution of
every pair of `≃_c` representatives lies in one class (congruence). The chosen composite is the
only choice made: every actual cut of any representatives computes the same class
(`CaseHom.comp_ofRep`). The comparison is a map on the hom-types, to the functions between the
value sets (`ValueSet`, `CaseHom.toFun`). Relational composition enters only as a theorem about
that map (`CaseHom.toFun_comp`, through Lemma A), never as the definition of composition. -/

section Bundled

/-- **The case-defined representatives of the arrows `A → B`** (support; ledger G1.comp): the
constellations that are case-defined arrows at the fixed typing `arrowTyping A B`. The owner's
`ArrowQuotientRep A B` at `genSignature`, by definition (`arrowQuotientRep_gen`). It keeps its own
text, as `arrowTyping` does, so that the statements that read a representative's constellation
keep their types (the module's header, "Choices made here"). -/
abbrev CaseArrowRep (A B : CaseSort genSignature.Base) : Type :=
  {f : RawConstellation signature // CaseArrow (arrowTyping A B) 0 1 f}

/-- **`≃_c` on the representatives** (support; ledger G1.comp): `EquivC` at the location of
`⊢ A^⊥, B`, an equivalence relation. The owner's `arrowQuotientSetoid` at `genSignature`. -/
def caseArrowSetoid (A B : CaseSort genSignature.Base) : Setoid (CaseArrowRep A B) :=
  arrowQuotientSetoid A B

/-- **The hom-type `M_c^gen(A, B)`** (support; ledger G1.comp; TFa brief l. 99: "M_c^gen:
single-leaf generated types, with case-defined arrows up to ≃_c"): the `≃_c`-classes of the
case-defined arrows `A → B`, the quotient by `caseArrowSetoid A B`, which is the owner's setoid.
So it is the owner's `ArrowQuotientHom A B` at `genSignature`, by definition
(`arrowQuotientHom_gen`). It keeps its own text so that the representatives of a class have the
type `CaseArrowRep A B` in the proofs above (the module's header, "Choices made here"). -/
def CaseHom (A B : CaseSort genSignature.Base) : Type :=
  Quotient (caseArrowSetoid A B)

/-- **The closed values `V_A`, as a type** (support; ledger S0.pres): the comparison's object at
`A`, a finite nonempty set (`valueSet_finite`). -/
abbrev ValueSet (A : CaseSort genSignature.Base) : Type :=
  {x : Term signature // IsValue genSignature A x}

namespace CaseArrowRep

variable {A B C : CaseSort genSignature.Base}

/-- **The identity `[+i(x), −o(x)]` at `A`, as a representative** (support; ledger G1.comp):
`Fixtures.idArrow`, a case-defined arrow `A → A`. The owner's `ArrowQuotientRep.id` at the proof
`arrowQuotientIdentity_at isValue_genValue` that the identity star is one. -/
def id (A : CaseSort genSignature.Base) : CaseArrowRep A A :=
  ArrowQuotientRep.id (arrowQuotientIdentity_at isValue_genValue) A

/-- **A composite by execution, chosen** (support; ledger G1.comp, given L.hMGU): with principal
unifiers the wired cut of `f` and `g` has an execution; one is chosen, by `Classical.choose`, and
it is a case-defined arrow `A → C` (Lemma A). The owner's `ArrowQuotientRep.comp` at the existence
that `HMGU` gives (`arrowQuotientExecutions_at hMGU`) and at Lemma A for the generated types
(`arrowQuotientLemmaA_at`). `HMGU` is sufficient for that existence, and no part of the quotient's
definition: two proofs of the existence statement give one chosen composite. -/
noncomputable def comp (hMGU : HMGU) (f : CaseArrowRep A B) (g : CaseArrowRep B C) :
    CaseArrowRep A C :=
  ArrowQuotientRep.comp (arrowQuotientExecutions_at hMGU)
    (arrowQuotientLemmaA_at SortOracle.gen SortCode.gen isValue_genValue) f g

/-- **The chosen composite is an execution of the cut** (support; ledger G1.comp): the owner's
`ArrowQuotientRep.comp_spec`. -/
theorem comp_spec (hMGU : HMGU) (f : CaseArrowRep A B) (g : CaseArrowRep B C) :
    CompositeExecution 1 f.1 g.1 (comp hMGU f g).1 :=
  ArrowQuotientRep.comp_spec (arrowQuotientExecutions_at hMGU)
    (arrowQuotientLemmaA_at SortOracle.gen SortCode.gen isValue_genValue) f g

/-- **The function of a representative** (support; ledger G1.cmor): each value `x` of `A` goes to
the value of `B` that `R_f` relates to it, chosen by `Classical.choose`; `R_f` is a function
(`valueFunction_arrowRel`), so it relates exactly that one. -/
noncomputable def toFun (f : CaseArrowRep A B) (x : ValueSet A) : ValueSet B :=
  ⟨Classical.choose ((valueFunction_arrowRel f.2).2.1 x.1 x.2),
    ((valueFunction_arrowRel f.2).1 _ _
      (Classical.choose_spec ((valueFunction_arrowRel f.2).2.1 x.1 x.2))).2⟩

/-- **The function's pairs are pairs of `R_f`** (support; ledger G1.cmor). -/
theorem arrowRel_toFun (f : CaseArrowRep A B) (x : ValueSet A) :
    ArrowRel genSignature (arrowLocation (arrowTyping A B) 0 1) (rootSite 0) (rootSite 1) f.1 x.1
      (f.toFun x).1 :=
  Classical.choose_spec ((valueFunction_arrowRel f.2).2.1 x.1 x.2)

/-- **The function's value at `x` is the one value that `R_f` relates to `x`** (support; ledger
G1.cmor). -/
theorem toFun_eq_iff (f : CaseArrowRep A B) (x : ValueSet A) (y : ValueSet B) :
    f.toFun x = y ↔
      ArrowRel genSignature (arrowLocation (arrowTyping A B) 0 1) (rootSite 0) (rootSite 1) f.1
        x.1 y.1 :=
  ⟨fun h => h ▸ f.arrowRel_toFun x,
    fun h => Subtype.ext ((valueFunction_arrowRel f.2).2.2 _ _ _ (f.arrowRel_toFun x) h)⟩

end CaseArrowRep

namespace CaseHom

variable {A B C D : CaseSort genSignature.Base}

/-- **The class of a representative** (support; ledger G1.comp): the quotient map of
`caseArrowSetoid A B`, which is the owner's setoid. So it is the owner's
`ArrowQuotientHom.ofRep`, by definition (`arrowQuotientOfRep_gen`). It keeps its own text, as
`CaseHom` does, so that the quotient and its class map are spelled together (the module's header,
"Choices made here"). -/
def ofRep (f : CaseArrowRep A B) : CaseHom A B :=
  Quotient.mk (caseArrowSetoid A B) f

/-- **Two representatives have one class exactly when they are `≃_c`** (support; ledger
G1.comp): the owner's `ArrowQuotientHom.ofRep_eq_ofRep_iff`. -/
theorem ofRep_eq_ofRep_iff {f g : CaseArrowRep A B} :
    ofRep f = ofRep g ↔ EquivC (arrowLocation (arrowTyping A B) 0 1) f.1 g.1 :=
  ArrowQuotientHom.ofRep_eq_ofRep_iff

/-- **The identity class at `A`**, that of `[+i(x), −o(x)]` (support; ledger G1.comp): the owner's
`ArrowQuotientHom.id`, the class of `CaseArrowRep.id A`. -/
def id (A : CaseSort genSignature.Base) : CaseHom A A :=
  ArrowQuotientHom.id (arrowQuotientIdentity_at isValue_genValue) A

/-- **Composition on the classes, by execution, with principal unifiers** (support; ledger
G1.comp, given S0.*, S1.wire and L.hMGU): the class of the chosen execution of the wired cut of two
representatives (`CaseArrowRep.comp`), the same for all representatives by congruence. `f` comes
first, as in `CompositeExecution`: this is `g ∘ f`. The owner's `ArrowQuotientHom.comp` at the
existence that `HMGU` gives (`arrowQuotientExecutions_at hMGU`) and at Lemma A and congruence for
the generated types (`arrowQuotientLemmaA_at`, `arrowQuotientCongr_at`). `HMGU` stays an explicit
argument here, the one hypothesis of that existence. -/
noncomputable def comp (hMGU : HMGU) : CaseHom A B → CaseHom B C → CaseHom A C :=
  ArrowQuotientHom.comp (arrowQuotientExecutions_at hMGU)
    (arrowQuotientLemmaA_at SortOracle.gen SortCode.gen isValue_genValue)
    (arrowQuotientCongr_at SortOracle.gen SortCode.gen isValue_genValue)

/-- **Every actual cut computes the composite class** (generated; ledger G1.comp, given S0.*,
S1.wire and L.hMGU): for representatives `f` and `g`, every execution `E` of their wired cut lies in
the class `comp hMGU [f] [g]`, whichever execution `comp` chose, by congruence. So the choice of a
representative composite is invisible on the classes. The owner's `ArrowQuotientHom.comp_ofRep`. -/
theorem comp_ofRep (hMGU : HMGU) (f : CaseArrowRep A B) (g : CaseArrowRep B C)
    {E : RawConstellation signature} (hE : CompositeExecution 1 f.1 g.1 E) :
    comp hMGU (ofRep f) (ofRep g) = ofRep ⟨E, (composite_arrowTyping f.2 g.2 hE).1⟩ :=
  ArrowQuotientHom.comp_ofRep (arrowQuotientExecutions_at hMGU)
    (arrowQuotientLemmaA_at SortOracle.gen SortCode.gen isValue_genValue)
    (arrowQuotientCongr_at SortOracle.gen SortCode.gen isValue_genValue) f g hE

/-- **The identity is a left unit, as an equation of classes** (generated; ledger G1.comp, given
S0.*, S1.wire and L.hMGU): the owner's `ArrowQuotientHom.id_comp`, by the unit statement for the
generated types (`arrowQuotientUnits_at`). -/
theorem id_comp (hMGU : HMGU) (f : CaseHom A B) : comp hMGU (id A) f = f :=
  ArrowQuotientHom.id_comp (arrowQuotientIdentity_at isValue_genValue)
    (arrowQuotientExecutions_at hMGU)
    (arrowQuotientLemmaA_at SortOracle.gen SortCode.gen isValue_genValue)
    (arrowQuotientCongr_at SortOracle.gen SortCode.gen isValue_genValue)
    (arrowQuotientUnits_at SortOracle.gen SortCode.gen isValue_genValue) f

/-- **The identity is a right unit, as an equation of classes** (generated; ledger G1.comp, given
S0.*, S1.wire and L.hMGU): the owner's `ArrowQuotientHom.comp_id`, by the unit statement for the
generated types (`arrowQuotientUnits_at`). -/
theorem comp_id (hMGU : HMGU) (f : CaseHom A B) : comp hMGU f (id B) = f :=
  ArrowQuotientHom.comp_id (arrowQuotientIdentity_at isValue_genValue)
    (arrowQuotientExecutions_at hMGU)
    (arrowQuotientLemmaA_at SortOracle.gen SortCode.gen isValue_genValue)
    (arrowQuotientCongr_at SortOracle.gen SortCode.gen isValue_genValue)
    (arrowQuotientUnits_at SortOracle.gen SortCode.gen isValue_genValue) f

/-- **Composition is associative, as an equation of classes** (generated; ledger G1.comp, given
S0.*, S1.wire and L.hMGU): the owner's `ArrowQuotientHom.comp_assoc`, by the associativity
statement for the generated types (`arrowQuotientAssoc_at`), on the four chosen composites. -/
theorem comp_assoc (hMGU : HMGU) (f : CaseHom A B) (g : CaseHom B C) (h : CaseHom C D) :
    comp hMGU (comp hMGU f g) h = comp hMGU f (comp hMGU g h) :=
  ArrowQuotientHom.comp_assoc (arrowQuotientExecutions_at hMGU)
    (arrowQuotientLemmaA_at SortOracle.gen SortCode.gen isValue_genValue)
    (arrowQuotientCongr_at SortOracle.gen SortCode.gen isValue_genValue)
    (arrowQuotientAssoc_at SortOracle.gen SortCode.gen isValue_genValue) f g h

/-- **The comparison on the hom-types: a class goes to its function `V_A → V_B`** (support; ledger
G1.cmor): the function of any representative (`CaseArrowRep.toFun`), the same for `≃_c`
representatives by D1-b (`equivC_iff_arrowRel_arrowTyping`). -/
noncomputable def toFun : CaseHom A B → ValueSet A → ValueSet B :=
  Quotient.lift CaseArrowRep.toFun fun f g hfg => funext fun x =>
    (f.toFun_eq_iff x (g.toFun x)).mpr
      (((equivC_iff_arrowRel_arrowTyping f.2 g.2).mp hfg x.1 (g.toFun x).1).mpr
        (g.arrowRel_toFun x))

/-- **The graph of a class's function is its representatives' relation** (support; ledger
G1.cmor): `R_f` relates `x` to `y` exactly when `x` is a value of `A` and `y` is the function's
value there, so `toFun` is the target's arrow map `[f] ↦ R_f` (`ValueFunction`), read as a
function. -/
theorem arrowRel_iff_toFun (f : CaseArrowRep A B) (x y : Term signature) :
    ArrowRel genSignature (arrowLocation (arrowTyping A B) 0 1) (rootSite 0) (rootSite 1) f.1 x y ↔
      ∃ hx : IsValue genSignature A x, (toFun (ofRep f) ⟨x, hx⟩).1 = y := by
  constructor
  · intro h
    have hv := (valueFunction_arrowRel f.2).1 x y h
    exact ⟨hv.1, congrArg Subtype.val ((f.toFun_eq_iff ⟨x, hv.1⟩ ⟨y, hv.2⟩).mpr h)⟩
  · rintro ⟨hx, rfl⟩
    exact f.arrowRel_toFun ⟨x, hx⟩

/-- **The comparison keeps identities** (generated; ledger G1.cmor, given S0.*): the identity's
function is the identity of `V_A` (`arrowRel_identity`). -/
theorem toFun_id (A : CaseSort genSignature.Base) : toFun (id A) = fun x => x :=
  funext fun x => ((CaseArrowRep.id A).toFun_eq_iff x x).mpr
    ((arrowRel_identity idArrow_eq_listStar A x.1 x.1).mpr ⟨rfl, x.2⟩)

/-- **The comparison keeps composition** (generated; ledger G1.cmor, given S0.*, S1.wire and
L.hMGU): the function of `comp hMGU f g` is that of `f` followed by that of `g`, by Lemma A on the
chosen execution (`composite_arrowTyping`). Composition itself stays execution; this equation is a
theorem about its classes. -/
theorem toFun_comp (hMGU : HMGU) (f : CaseHom A B) (g : CaseHom B C) :
    toFun (comp hMGU f g) = fun x => toFun g (toFun f x) :=
  Quotient.inductionOn₂ f g fun f g => funext fun x =>
    ((CaseArrowRep.comp hMGU f g).toFun_eq_iff x (g.toFun (f.toFun x))).mpr
      (((composite_arrowTyping f.2 g.2 (CaseArrowRep.comp_spec hMGU f g)).2 x.1 _).mpr
        ⟨(f.toFun x).1, f.arrowRel_toFun x, g.arrowRel_toFun (f.toFun x)⟩)

/-- **The comparison is faithful: injective on the hom-types** (generated; ledger G1.cmor, given
S0.*): two classes with one function have one relation (`arrowRel_iff_toFun`), so they are one, by
D1-b (`equivC_iff_arrowRel_arrowTyping`). -/
theorem toFun_injective :
    Function.Injective (toFun : CaseHom A B → ValueSet A → ValueSet B) := by
  intro p q
  refine Quotient.inductionOn₂ p q fun f g h => Quotient.sound ?_
  refine (equivC_iff_arrowRel_arrowTyping f.2 g.2).mpr fun x y => ?_
  have h' : toFun (ofRep f) = toFun (ofRep g) := h
  rw [arrowRel_iff_toFun f x y, arrowRel_iff_toFun g x y, h']

/-- **The comparison is full: surjective on the hom-types** (generated; ledger G1.cmor, given
S0.*; TS record 7229504670, l. 73, "full (by full splits)"): every function `φ : V_A → V_B` is the
function of a class, that of the ground split of `φ`'s graph with closed outputs
(`exists_caseArrow_of_valueFunction`). -/
theorem toFun_surjective :
    Function.Surjective (toFun : CaseHom A B → ValueSet A → ValueSet B) := by
  intro φ
  obtain ⟨f, hf, hfR⟩ := exists_caseArrow_of_valueFunction (A := A) (B := B)
    (R := fun x y => ∃ hx : IsValue genSignature A x, (φ ⟨x, hx⟩).1 = y)
    ⟨fun x y ⟨hx, hy⟩ => ⟨hx, hy ▸ (φ ⟨x, hx⟩).2⟩, fun x hx => ⟨_, hx, rfl⟩,
      fun _ _ _ ⟨_, hy⟩ ⟨_, hy'⟩ => hy.symm.trans hy'⟩
  exact ⟨ofRep ⟨f, hf⟩, funext fun x =>
    (CaseArrowRep.toFun_eq_iff ⟨f, hf⟩ x (φ x)).mpr ((hfR x.1 (φ x).1).mpr ⟨x.2, rfl⟩)⟩

end CaseHom

/-- **The bundled category of case-defined arrows, as category data** (support; ledger G1.comp,
given S0.*, S1.wire and L.hMGU): #498's quotient interface (`CaseHom`, `CaseHom.id`,
`CaseHom.comp`, with its unit and associativity equations) read as `LocalisedStellar.CategoryData`,
whose `comp g f` is `g ∘ f`, so `CaseHom.comp hMGU f g`. Its objects are the generated types, its
arrows the `≃_c`-classes of case-defined arrows at the fixed typing. `HMGU` is its parameter, the
existence of composites. It is the owner's `arrowQuotientCategory` at the generated types' sort
oracle, code and values: its hom-types, identities and composition are `CaseHom`, `CaseHom.id`
and `CaseHom.comp hMGU`, each by definition. Moved here from `CaseTyped.ProductUniversal` (the
review of #519, item 7), so that nothing depends on the pairing merely to package the category's
data. -/
noncomputable def caseArrowCategory (hMGU : HMGU) : LocalisedStellar.CategoryData :=
  arrowQuotientCategory SortOracle.gen SortCode.gen isValue_genValue hMGU

/-- **A list of `V_A` is a bijection onto `ValueSet A`** (support; ledger S0.pres): read through
`EnumeratesValues`. No choice. -/
theorem bijective_of_enumeratesValues {A : CaseSort genSignature.Base} {n : Nat}
    {e : Fin n → Term signature} (h : EnumeratesValues A e) :
    Function.Injective (fun i => (⟨e i, h.1 i⟩ : ValueSet A)) ∧
      Function.Surjective (fun i => (⟨e i, h.1 i⟩ : ValueSet A)) :=
  ⟨fun i j hij => h.2.1 i j (congrArg Subtype.val hij), fun v => by
    obtain ⟨i, hi⟩ := h.2.2 v.1 v.2
    exact ⟨i, Subtype.ext hi⟩⟩

/-- **The comparison's objects: each `V_A` is a finite nonempty set** (generated; ledger G1.cmor,
given S0.sorts and S0.pres): in bijection with `Fin n`, `n > 0`, through `genValues`. No
choice. -/
theorem valueSet_finite (A : CaseSort genSignature.Base) :
    ∃ (n : Nat) (e : Fin n → ValueSet A), 0 < n ∧ Function.Injective e ∧ Function.Surjective e :=
  ⟨_, _, length_genValues_pos A, bijective_of_enumeratesValues (enumeratesValues_genValues rfl)⟩

/-- **Essential surjectivity, on objects** (generated; ledger G1.cmor, given S0.sorts and S0.pres;
TS record 7229504670, l. 73, "Every nonempty size is generated"): every `Fin n`, `n > 0`, is in
bijection with some `ValueSet A`, that of `N_n` (`exists_enumeratesValues`). No choice. -/
theorem exists_valueSet_bijection {n : Nat} (hn : 0 < n) :
    ∃ (A : CaseSort genSignature.Base) (e : Fin n → ValueSet A),
      Function.Injective e ∧ Function.Surjective e := by
  obtain ⟨A, e, he⟩ := exists_enumeratesValues hn
  exact ⟨A, _, bijective_of_enumeratesValues he⟩

/-! ### The values of a product -/

section ValuePair

variable {B C : CaseSort genSignature.Base}

/-- **The pair of two values, a value of the product** (support; ledger S0.pres): `pair(b, c)`. No
choice. -/
def valuePair (b : ValueSet B) (c : ValueSet C) : ValueSet (.prod B C) :=
  ⟨pairTerm b.1 c.1, .pair b.2 c.2⟩

/-- **`V_{B × C}` is the cartesian product `V_B × V_C`** (generated; ledger G1.cmor, given
S0.sorts and S0.pres): `valuePair` is a bijection, by `pair`'s injectivity (`pairTerm_inj`) and
since every value of `B × C` is a pair of values, by cases on its derivation. No choice. Moved
here from `CaseTyped.ProductUniversal` with `valuePair`, their statements unchanged (the review of
#519, item 7). -/
theorem valuePair_bijective :
    Function.Injective (fun p : ValueSet B × ValueSet C => valuePair p.1 p.2) ∧
      Function.Surjective (fun p : ValueSet B × ValueSet C => valuePair p.1 p.2) := by
  refine ⟨fun p q h => ?_, fun v => ?_⟩
  · obtain ⟨e₁, e₂⟩ := pairTerm_inj (congrArg Subtype.val h)
    exact Prod.ext (Subtype.ext e₁) (Subtype.ext e₂)
  · obtain ⟨t, ht⟩ := v
    cases ht with
    | var hv => exact hv.elim
    | pair hb hc => exact ⟨(⟨_, hb⟩, ⟨_, hc⟩), rfl⟩

end ValuePair

end Bundled

/-! ## Objects are syntax

The objects of `M_c^gen` are generated types, not finite sets. Two types with as many values are
isomorphic objects, and conversely, under `HMGU`, isomorphic objects have as many values; two
distinct types, such as `(1 + 1) + 1` and `1 + (1 + 1)`, may be isomorphic. So against the
skeletal `FinSet_{≠∅}`, whose objects are the sizes `Fin n`, the comparison is not injective on
objects: it is an equivalence, and no isomorphism of categories is asserted. Against an arbitrary
presentation of the finite nonempty sets nothing beyond the equivalence is claimed. -/

section Syntax

variable {A B : CaseSort genSignature.Base}

/-- **The pairing of `V_A` with `V_B` position by position** (support; ledger S0.pres): `x` and
`y` sit at one position of `genValues A` and of `genValues B`. -/
def valuePairing (A B : CaseSort genSignature.Base) (x y : Term signature) : Prop :=
  ∃ (i : Nat) (hA : i < (genValues A).length) (hB : i < (genValues B).length),
    (genValues A)[i] = x ∧ (genValues B)[i] = y

/-- **Between types with as many values, the pairing is a function** (support; ledger S0.pres):
`genValues` lists each type's values once. No choice. -/
theorem valueFunction_valuePairing (hAB : (genValues A).length = (genValues B).length) :
    ValueFunction A B (valuePairing A B) := by
  refine ⟨fun x y ⟨i, hA, hB, hx, hy⟩ => ⟨hx ▸ mem_genValues_iff.mp (List.getElem_mem _),
      hy ▸ mem_genValues_iff.mp (List.getElem_mem _)⟩, fun x hx => ?_,
    fun x y y' ⟨i, hA, hB, hx, hy⟩ ⟨j, hA', hB', hx', hy'⟩ => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (mem_genValues_iff.mpr hx)
    exact ⟨_, i, hi, hAB ▸ hi, rfl, rfl⟩
  · obtain rfl : i = j := (List.Nodup.getElem_inj (genValues_nodup A)).mp (hx.trans hx'.symm)
    exact hy.symm.trans hy'

/-- **The pairing and its converse compose to the diagonal of `V_A`** (support; ledger S0.pres):
two positions of one value of `B` are one. No choice. -/
theorem valuePairing_comp_iff (hAB : (genValues A).length = (genValues B).length)
    (x z : Term signature) :
    (∃ y, valuePairing A B x y ∧ valuePairing B A y z) ↔ x = z ∧ IsValue genSignature A x := by
  constructor
  · rintro ⟨y, ⟨i, hA, hB, hx, hy⟩, ⟨j, hB', hA', hy', hz⟩⟩
    obtain rfl : i = j := (List.Nodup.getElem_inj (genValues_nodup B)).mp (hy.trans hy'.symm)
    exact ⟨hx.symm.trans hz, hx ▸ mem_genValues_iff.mp (List.getElem_mem _)⟩
  · rintro ⟨rfl, hx⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (mem_genValues_iff.mpr hx)
    exact ⟨_, ⟨i, hi, hAB ▸ hi, rfl, rfl⟩, ⟨i, hAB ▸ hi, hi, rfl, rfl⟩⟩

/-- **Two generated types with as many values are isomorphic in `M_c^gen`, by representatives**
(generated; ledger G1.cmor, given S0.*, S1.wire and L.hMGU; TS record 7229504670, l. 77, "though the
two are isomorphic"): the pairing of `genValues A` with `genValues B` and its converse
(`valuePairing`) are functions, realised by case-defined arrows `f : A → B` and `g : B → A`
(`exists_caseArrow_of_valueFunction`); with principal unifiers both composites `g ∘ f` and `f ∘ g`
exist (`exists_composite_arrowTyping`, the review of #498, §3); and every one of them is `≃_c` to
the identity: its relation is the diagonal (`composite_arrowTyping`, `valuePairing_comp_iff`,
`arrowRel_identity`), and D1-b (`equivC_iff_arrowRel_arrowTyping`). On the classes this is
`CaseHom.iso_of_length_genValues_eq`. -/
theorem isomorphic_of_length_genValues_eq (hAB : (genValues A).length = (genValues B).length) :
    ∃ f g, CaseArrow (arrowTyping A B) 0 1 f ∧ CaseArrow (arrowTyping B A) 0 1 g ∧
      (HMGU → (∃ E, CompositeExecution 1 f g E) ∧ ∃ E, CompositeExecution 1 g f E) ∧
      ∀ ι : RawConstellation signature,
        ι = RawConstellation.ofList [listStar [LocalisedStellar.siteRay true (rootSite 0) X,
          LocalisedStellar.siteRay false (rootSite 1) X]] →
        (∀ E, CompositeExecution 1 f g E → EquivC (arrowLocation (arrowTyping A A) 0 1) E ι) ∧
        ∀ E, CompositeExecution 1 g f E → EquivC (arrowLocation (arrowTyping B B) 0 1) E ι := by
  obtain ⟨f, hf, hfR⟩ := exists_caseArrow_of_valueFunction (valueFunction_valuePairing hAB)
  obtain ⟨g, hg, hgR⟩ := exists_caseArrow_of_valueFunction (valueFunction_valuePairing hAB.symm)
  refine ⟨f, g, hf, hg, fun hMGU => ⟨exists_composite_arrowTyping hMGU hf hg,
    exists_composite_arrowTyping hMGU hg hf⟩, fun ι hι => ⟨fun E hE => ?_, fun E hE => ?_⟩⟩
  · obtain ⟨hEc, hER⟩ := composite_arrowTyping hf hg hE
    refine (equivC_iff_arrowRel_arrowTyping hEc (units_arrowTyping hι A).1).mpr fun x z => ?_
    rw [hER, arrowRel_identity hι A x z, ← valuePairing_comp_iff hAB]
    exact exists_congr fun y => and_congr (hfR x y) (hgR y z)
  · obtain ⟨hEc, hER⟩ := composite_arrowTyping hg hf hE
    refine (equivC_iff_arrowRel_arrowTyping hEc (units_arrowTyping hι B).1).mpr fun x z => ?_
    rw [hER, arrowRel_identity hι B x z, ← valuePairing_comp_iff hAB.symm]
    exact exists_congr fun y => and_congr (hgR x y) (hfR y z)

/-- **Two generated types with as many values are isomorphic objects of the bundled category**
(generated; ledger G1.cmor, given S0.*, S1.wire and L.hMGU): with principal unifiers, classes
`f : A → B` and `g : B → A` whose composites are the identity classes, as equations in the quotient;
the representatives of `isomorphic_of_length_genValues_eq`. -/
theorem CaseHom.iso_of_length_genValues_eq (hMGU : HMGU)
    (hAB : (genValues A).length = (genValues B).length) :
    ∃ (f : CaseHom A B) (g : CaseHom B A),
      CaseHom.comp hMGU f g = CaseHom.id A ∧ CaseHom.comp hMGU g f = CaseHom.id B := by
  obtain ⟨f, g, hf, hg, -, hunit⟩ := isomorphic_of_length_genValues_eq hAB
  exact ⟨CaseHom.ofRep ⟨f, hf⟩, CaseHom.ofRep ⟨g, hg⟩,
    Quotient.sound ((hunit _ idArrow_eq_listStar).1 _
      (CaseArrowRep.comp_spec hMGU ⟨f, hf⟩ ⟨g, hg⟩)),
    Quotient.sound ((hunit _ idArrow_eq_listStar).2 _
      (CaseArrowRep.comp_spec hMGU ⟨g, hg⟩ ⟨f, hf⟩))⟩

/-- **An injection between value sets compares their sizes** (support; ledger S0.pres): the image
of `genValues A` is a list of values of `B` without repetition, so it is no longer than
`genValues B` (`List.Nodup.length_le_of_subset`). The map is read on terms by deciding classically
whether a term is a value of `A`: `Classical.choice`. -/
theorem length_genValues_le_of_injective {φ : ValueSet A → ValueSet B}
    (hφ : Function.Injective φ) : (genValues A).length ≤ (genValues B).length := by
  classical
  let u : Term signature → Term signature := fun x =>
    if h : IsValue genSignature A x then (φ ⟨x, h⟩).1 else x
  have hu : ∀ x (hx : IsValue genSignature A x), u x = (φ ⟨x, hx⟩).1 := fun x hx =>
    dite_eq_left hx
  have hnd : ((genValues A).map u).Nodup := by
    refine List.pairwise_map.mpr ((genValues_nodup A).imp_of_mem fun ha hb hab he => hab ?_)
    have h := hφ (Subtype.ext ((hu _ (mem_genValues_iff.mp ha)).symm.trans
      (he.trans (hu _ (mem_genValues_iff.mp hb)))))
    exact congrArg Subtype.val h
  have hsub : (genValues A).map u ⊆ genValues B := fun y hy => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    rw [hu x (mem_genValues_iff.mp hx)]
    exact mem_genValues_iff.mpr (φ _).2
  simpa using hnd.length_le_of_subset hsub

/-- **Conversely, isomorphic objects have as many closed values** (generated; ledger G1.cmor, given
S0.*, S1.wire and L.hMGU; the review of #498, §3: "A useful converse under HMGU is iso implies
equal closed-value cardinalities"): the comparison keeps identities and composition
(`CaseHom.toFun_id`, `CaseHom.toFun_comp`), so an isomorphism's two functions are inverse, and each
is injective (`length_genValues_le_of_injective`). -/
theorem CaseHom.length_genValues_eq_of_iso (hMGU : HMGU) {f : CaseHom A B} {g : CaseHom B A}
    (hfg : CaseHom.comp hMGU f g = CaseHom.id A) (hgf : CaseHom.comp hMGU g f = CaseHom.id B) :
    (genValues A).length = (genValues B).length := by
  have hl : ∀ x, CaseHom.toFun g (CaseHom.toFun f x) = x := fun x => by
    have h := congrFun (congrArg CaseHom.toFun hfg) x
    rw [CaseHom.toFun_comp, CaseHom.toFun_id] at h
    exact h
  have hr : ∀ y, CaseHom.toFun f (CaseHom.toFun g y) = y := fun y => by
    have h := congrFun (congrArg CaseHom.toFun hgf) y
    rw [CaseHom.toFun_comp, CaseHom.toFun_id] at h
    exact h
  exact Nat.le_antisymm
    (length_genValues_le_of_injective (φ := CaseHom.toFun f) fun x x' h => by
      rw [← hl x, ← hl x', h])
    (length_genValues_le_of_injective (φ := CaseHom.toFun g) fun y y' h => by
      rw [← hr y, ← hr y', h])

/-- **`(1 + 1) + 1` and `1 + (1 + 1)`: two distinct objects, isomorphic** (calibration; ledger
G1.cmor; TS record 7229504670, l. 77: "objects: they are syntax, and (1+1)+1 ≠ 1+(1+1), though the
two are isomorphic"): distinct types, and, with principal unifiers, isomorphic objects of the
bundled category, their composites the identity classes, as equations in the quotient
(`CaseHom.iso_of_length_genValues_eq`, three values each). The comparison sends both to sets of
three elements: against the skeletal `FinSet_{≠∅}` it is not injective on objects. So it is an
equivalence, and no isomorphism of categories is asserted. -/
theorem sumAssoc_isomorphic :
    (CaseSort.sum (.sum .one .one) .one : CaseSort genSignature.Base) ≠
        .sum .one (.sum .one .one) ∧
      ∀ hMGU : HMGU,
        ∃ (f : CaseHom (.sum (.sum .one .one) .one) (.sum .one (.sum .one .one)))
          (g : CaseHom (.sum .one (.sum .one .one)) (.sum (.sum .one .one) .one)),
          CaseHom.comp hMGU f g = CaseHom.id _ ∧ CaseHom.comp hMGU g f = CaseHom.id _ :=
  ⟨(by intro h; cases h), fun hMGU => CaseHom.iso_of_length_genValues_eq hMGU rfl⟩

end Syntax

end TranscendentalSyntax.MLL.CaseTyped
