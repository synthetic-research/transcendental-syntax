import Experiments.CaseTyped.ConstraintCompiler
import Experiments.CaseTyped.NegativeGuardProofs

/-!
# R_c⁺: the finite local constraint compiler, proved (H8-15a, H8-15c)

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module proves the twenty statements of the
statement-first specification `CaseTyped.ConstraintCompiler`, H8-15a's uniform compiler (#58
record 7342327667, ll. 7–13) with H8-15c's restriction and substitution (l. 31), each by its
`_holds` theorem, in the specification's order. No Gate 0 definition, base target, existing module
or checker changes, and no proof uses `HMGU`. The fixtures are proved in
`CaseTyped.ConstraintCompilerCalibration`. Two theorems on typed record maps, the identity law and
the closure of `RecordShape.ReadsFrom` under composition, stand beside the composition of pullbacks
(the review of #530, item 6). The proof of #530's twenty-first statement,
`constraintCompiler_composition_holds`, is `CaseTyped.ConstraintCompilerCategoryProofs`'s since the
review of #530 (review 6164795280, item 8), with its statement; neither this module nor the
specification imports `CaseTyped.ArrowCategory` any more. The corollary on the classes of members
under a permutation of a field's allowed values, with its two lemmas, is here since the review of
#535 (review 6166690965, item 8), moved from the calibration: it is general, and no fixture.

**Two things are kept apart,** as in the specification.
- *The supplied encoding*: sections 1 to 3, 5, 6, 8 and most of 9 are about lists, records and
  cylinders' values. They mention no test, no pole and no behaviour, and use no axiom of choice.
- *What the pole gives*: section 4 instantiates #520's `guardedBehaviour_members_iff_holds` and
  `guardedBehaviour_classification_holds` at the compiled family, read through exact admission.
  The clauses on guarded behaviours of sections 7, 9 and 10 rest on it. Nothing about `P_sh` is
  proved again.

**What it proves,** in the specification's order.
1. *The supplied encoding is exact* (`constraintCompiler_records_holds`). A comb's values are its
   leaves (`isValue_combLeaf`, `exists_combLeaf_of_isValue`), distinct up to the reserved one
   (`combLeaf_eq_iff`, `combLeaf_eq_combReserved_iff`). By induction on the bracketing, with the
   coordinates numbered from any `n`: a record's value is a value, and every value is one
   (`CombProduct.isValue_valueFrom`, `CombProduct.exists_valueFrom_of_isValue`); two records give
   one value iff they hold the same leaves (`CombProduct.valueFrom_eq_iff`); the reserved values
   (`CombProduct.hasReservedLeaf_valueFrom_iff`); and a cylinder of a partial record is
   well-formed, over the sort, and holds a record's value iff they agree where it is defined
   (`CombProduct.cylinderFrom_wellFormed`, `CombProduct.cylinderFrom_sort`,
   `CombProduct.mem_cylinderFrom_valueFrom_iff`). The same at a `RecordShape`, the zero-coordinate
   product included (`RecordShape.value_eq_iff`, `RecordShape.mem_cylinder_value_iff`, …).
2. *Well-formedness* (`constraintCompiler_wellFormed_holds`), from `RecordShape.mem_compile_iff`.
3. *Reserve coverage* (`constraintCompiler_coversReserves_holds`), by #520's
   `coversReserves_of_reserveCylinders`.
4. *Exact admission* (`constraintCompiler_admitted_iff_holds`). The reserve cylinders hold the
   records with a reserved coordinate (`RecordShape.exists_mem_reserveCylinders_value_iff`, from
   #520's exact union); on distinct coordinates a constraint's cylinders hold exactly the records,
   with allowed values, that violate it (`RecordShape.exists_mem_constraintCylinders_value_iff`,
   through `map_mem_tuplesBelow`, `lt_of_slotValue_of_mem_tuplesBelow` and
   `eq_map_of_mem_tuplesBelow`, the last of which needs the coordinates distinct); the aliased
   constraint holds of the same records (`LocalConstraint.alias_holds_iff`); and what a record's
   value satisfies is read on the record (`RecordShape.satisfies_value_iff`).
5. *The classification, through #520* (`constraintCompiler_classification_holds`): #520's
   theorems at the compiled family; at the zero-coordinate product
   `guardedBehaviour_classification_one`, from #520's raw-member theorem and IC4.
6. *The size* (`constraintCompiler_size_holds`, `constraintCompiler_size_listed_holds`), from
   `length_tuplesBelow` and `nodup_tuplesBelow`.
7. *Aliasing* (`constraintCompiler_aliasing_holds`): `nodup_distinctCoordinates`,
   `mem_distinctCoordinates`, `LocalConstraint.alias_holds_iff`, `LocalConstraint.alias_alias`
   (through `LocalConstraint.alias_eq_self`) and `RecordShape.compile_map_alias`.
8. *The edge cases* (`constraintCompiler_emptyRelation_holds`,
   `constraintCompiler_emptyField_holds`, `constraintCompiler_zeroCoordinates_holds`,
   `constraintCompiler_zeroCoordinates_false_holds`, `constraintCompiler_emptyScope_holds`), the
   last through `RecordShape.constraintCylinders_of_scope_nil` and `RecordShape.compile_append`.
9. *Restriction*: in place (`constraintCompiler_keep_holds`, through
   `LocalConstraint.alias_keep` and `RecordShape.constraintCylinders_keep`), and to a fibre
   (`constraintCompiler_fix_holds`, through `RecordShape.readsFrom_fixSource`).
10. *Substitution* (`constraintCompiler_substitution_holds`,
    `constraintCompiler_substitution_behaviours_holds`,
    `constraintCompiler_substitution_comp_holds`): a pulled-back constraint holds of a record iff
    the constraint holds of the record read through the map (`pullTuple_eq_some_map_iff`,
    `LocalConstraint.pull_holds_iff`), a map of records keeps allowed values
    (`RecordShape.ReadsFrom.allowed`), and pullbacks compose (`readThrough_composeSources`,
    `pullScope_composeSources`, `pullTuple_composeSources`). *Typed record maps* (the review of
    #530, item 6; `constraintCompiler_recordMaps_identity`,
    `constraintCompiler_recordMaps_comp`): the identity map `FieldSource.coord` is a map of
    records (`RecordShape.readsFrom_identity`), a unit of the composition of maps
    (`constraintCompiler_composeSources_identity`) and of reading
    (`constraintCompiler_readThrough_identity`); pulling back along it keeps the rows of the
    scope's length (`LocalConstraint.pull_identity`, through
    `constraintCompiler_pullScope_identity` and `constraintCompiler_pullTuple_identity`), so it
    changes no constraint whose rows have that length (`LocalConstraint.pull_identity_of_lengths`),
    and on any constraint it keeps the records (`LocalConstraint.pull_identity_holds_iff`), the
    aliased form (`LocalConstraint.alias_pull_identity`) and the compiled family
    (`RecordShape.compile_map_pull_identity`), and is a strict unit on pullbacks
    (`LocalConstraint.pull_pull_identity`, `LocalConstraint.pull_identity_pull`); and maps of
    records compose (`RecordShape.ReadsFrom.comp`), associatively
    (`constraintCompiler_composeSources_assoc`).
11. *Encoding independence, two cases* (`constraintCompiler_sameAdmitted_holds`,
    `constraintCompiler_permuteValues_holds`, through `LocalConstraint.permuteValues_holds_iff`).
    *And the second, on the classes of members* (the review of #530, item 7;
    `constraintCompiler_permuteValues_classes`): for a permutation of a field's allowed values, the
    `≃_c`-classes of the members of the two guarded behaviours correspond one to one
    (`RecordShape.ClassesCorrespond`), through `constraintCompiler_closedPoint_iff_admitted`,
    `constraintCompiler_permuteValues`, the classification, and
    `constraintCompiler_reaches_of_injective_range`, by which an injective map that keeps a finite
    range reaches every value of it.

**Source contract.** The #58 records, by comment id, with the lines of the comment body, as in
`CaseTyped.ConstraintCompiler`.
- H8-15 (7342327667): §a, ll. 5–13: the fields, the constraints and the compiler (l. 7), the
  admitted values (l. 9), the classification (l. 11), the size and aliasing (l. 13); §c, l. 31:
  the pullback along a coordinate map, its exact preimage "at the level of closed codes and hence
  rigid behaviours, not equality of raw guard lists", and the "strict composition of restrictions on
  record values".
- H8-14 (7341973333), §b, l. 26: the fibres over a fixed `(e, a)`.
- The correction (7343109274) and the blind reproduction (7343331874): H8-15a–c stand as hand
  arguments, which this module replaces by proofs for part a and for the substitution of part c;
  H8-15d's computations, with the one corrected count, 67 against 45 for all seven law families of
  Fixture 2, are [computed] by the reproduction and are neither stated nor used here, and neither
  is H8-15b. Since #540 both are `CaseTyped.CentralLaws`'s, where the counts are theorems.
- The review of #513, points 5 and 7, and the review of #520, item 5, as quoted in the
  specification.

**What is not claimed.**
- Anything about the pole beyond #520's theorems, which are used as stated.
- Encoding independence beyond `constraintCompiler_sameAdmitted`,
  `constraintCompiler_permuteValues` and its corollary on the classes of members, which concerns
  the order of a field's allowed values and nothing else: the reserved leaf stays last, and no raw
  member of one behaviour is compared with one of another. Minimality or deduplication of the
  compiled family.
- An equality of guard lists under substitution or restriction to a fibre: the admitted values
  correspond, and the behaviours up to `≃_c`.
- Anything about arrows: `constraintCompiler_composition_holds` and the restricted category are
  `CaseTyped.ConstraintCompilerCategoryProofs`'s.
- A structure, or a category, of typed record maps: the identity law and the closure under
  composition are stated on `RecordShape.ReadsFrom`, to package them later.
- That pulling back along the identity map changes no constraint: it drops the rows of a length
  other than the scope's, `⟨[0], [[0, 0]]⟩` becoming `⟨[0], []⟩`. What holds is stated in
  `constraintCompiler_recordMaps_identity`.
- Anything about dependent or higher types, central extensions or 2-groupoids, H8-15b's law
  families, or H8-15c's variable endpoints.

**Choices made here,** where the specification leaves the proof open.
- *The inductions on the bracketing* number the coordinates from any `n`, as #520's cylinders
  are, and read the fields' sizes off `CombProduct.sizes` at the offset within the product
  (`CombProduct.sizes_getD_left`, `CombProduct.sizes_getD_right`); the shape's statements are
  the case `n = 0`.
- *The zero-coordinate product* has no instance of #520's rigidity, whose shapes are
  `CombProduct`s; its classification is proved from #520's raw-member theorem, the type `1`
  having one value, and not from a general lemma on rigid families.
- *That a constraint holds is decided* (`Decidable.byContradiction` on a list membership), and
  whether a record's index is below a field's size is decided on numbers; so exact admission
  uses no axiom of choice.
- *No cylinder is pulled back*: substitution is proved on constraints and records, and the
  discarding and merging that H8-15c describes on cylinders are done by the compiler's aliasing.
- *Library lemmas that use `Classical.choice`* are avoided where a direct induction is short:
  `List.getElem?_eraseIdx`, replaced by the private `getD_eraseIdx`, and `List.nodup_range`,
  avoided in `nodup_tuplesBelow` by an induction on the first bound. One lemma does use it,
  `constraintCompiler_reaches_of_injective_range`, which came from the calibration with its proof.
- *The correspondence of classes is a definition*, the specification's
  `RecordShape.ClassesCorrespond`, of four clauses on closed points and members, with no quotient
  type; *that a permutation reaches every allowed value is derived*, by counting on lists, so that
  the corollary has the hypotheses of `constraintCompiler_permuteValues` and no other.

**Choice.** Eleven theorems use `Classical.choice`. Ten use it through #520's theorems on the pole,
which use it: `guardedBehaviour_classification_one`, `constraintCompiler_classification_holds`,
`constraintCompiler_emptyRelation_holds`, `constraintCompiler_emptyField_holds`,
`constraintCompiler_zeroCoordinates_holds`, `constraintCompiler_zeroCoordinates_false_holds`,
`constraintCompiler_substitution_behaviours_holds`, `constraintCompiler_sameAdmitted_holds`, and,
moved here from the calibration, `constraintCompiler_closedPoint_iff_admitted` and
`constraintCompiler_permuteValues_classes`. One uses it through core's `List.nodup_range`:
`constraintCompiler_reaches_of_injective_range`, moved here too.
Every other declaration uses at most `propext` and `Quot.sound`: the encoding, well-formedness,
reserve coverage, exact admission, the size, aliasing, the empty scope, both restrictions, the
admitted values under substitution and its composition, and the permutation of a field's values.

**Ledger** (plan §4). Scope: base. Generated here: the twenty `_holds` theorems, each with its
statement's row, which is now proved (G1.rel, given S0.* and L.encoding), and the two theorems on
typed record maps (G1.rel, given S0.* and L.encoding; proved). Support, proved: the
lemmas on leaves, records, cylinders and the compiled family (S0.pres), on sizes and sorts
(S0.sorts), on scopes, tuples, aliasing, pullbacks and permutations (L.encoding), and
`guardedBehaviour_classification_one` (G1.rel). And, since the review of #535 (item 8), the
corollary on the classes of members with its two lemmas, moved from the calibration. Since the
review of #539 (item 7) the corollary's row is a generated row (G1.rel, given S0.* and
L.encoding; proved) and the two lemmas' are support rows (G1.rel; L.encoding for the counting
lemma; proved): they are general, and no fixture. Supplied here: nothing.

**Imports.** `CaseTyped.ConstraintCompiler`, for the statements and the supplied definitions;
`CaseTyped.NegativeGuardProofs`, for #520's theorems (`guardedBehaviour_members_iff_holds`,
`guardedBehaviour_classification_holds`,
`guardedBehaviour_closedPoint_iff`, `familyCovers_guards_iff`, `wellSortedFamily_guards`,
`coversReserves_of_reserveCylinders`, `CombProduct.hasReservedLeaf_iff_mem_reserveCylinders`,
`CombProduct.reserveCylinders_wellFormed`, `CombProduct.reserveCylinders_sort`, the all-wildcard
cylinder's lemmas, `Cylinder.mem_prod_pairTerm_iff`, `exists_instanceSet_gen`), and through it
`CaseTyped.PointBiorthogonals` (`equivC_point_iff`, `eq_unitTerm_of_isValue_one`, `pairTerm_inj`,
`instanceSet_value_iff`), `CaseTyped.ErasureInvariance` (`equivC_of_erasedEquivalent`) and
`CaseTyped.Roles` (`typed_point`). No calibration module is imported;
`CaseTyped.ConstraintCompilerCalibration` imports this one, and so does, since the review of #535,
the specification `CaseTyped.ConstraintCompilerChecked`, for `LocalConstraint.pull_wellScoped`,
which the definition of its validated pullback needs.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

/-! ## 1. The supplied encoding: leaves, records and cylinders (H8-15a, l. 7)

A comb's values are its leaves, an index at or beyond the field's size being the reserved leaf. A
record's value is a value of the shape's sort, every value is one, and a cylinder of a partial
record holds a record's value iff the two agree, leaf by leaf, where the partial record is
defined. The inductions are on the bracketing, with the coordinates numbered from any `n`, as
#520's cylinders are. -/

section Leaves

/-- **Every leaf index gives a value of the comb** (support; ledger S0.pres; H8-15a, l. 7): an
allowed value below the field's size, and the reserved leaf from there on. -/
theorem isValue_combLeaf : ∀ n k : Nat, IsValue genSignature (combSort n) (combLeaf n k)
  | 0, _ => InTWith.unit
  | _ + 1, 0 => InTWith.inl InTWith.unit
  | n + 1, k + 1 => InTWith.inr (isValue_combLeaf n k)

/-- **The values of a comb are its leaves** (support; ledger S0.pres; H8-15a, l. 7, "|A_i|+1 unit
leaves"): by inversion, as #520's rigidity reads a comb. -/
theorem exists_combLeaf_of_isValue : ∀ (n : Nat) {v : Term signature},
    IsValue genSignature (combSort n) v → ∃ k, k ≤ n ∧ v = combLeaf n k
  | 0, _, hv => ⟨0, Nat.le_refl 0, eq_unitTerm_of_isValue_one hv⟩
  | n + 1, v, hv => by
      have hv' : InTWith genSignature (fun _ _ => False) (.sum .one (combSort n)) v := hv
      cases hv' with
      | var h => exact h.elim
      | inl hu =>
          rw [eq_unitTerm_of_isValue_one hu]
          exact ⟨0, Nat.zero_le _, rfl⟩
      | inr hu =>
          obtain ⟨k, hk, rfl⟩ := exists_combLeaf_of_isValue n hu
          exact ⟨k + 1, Nat.succ_le_succ hk, rfl⟩

/-- **Two indices give one leaf iff they agree up to the reserved leaf** (support; ledger S0.pres;
H8-15a, l. 7): the leaves of `combSort n` are distinct for the indices `0`, …, `n`, by the
constructors' injectivity and distinct heads (`ctorTerm_inj`), and every index from `n` on gives
the reserved leaf. -/
theorem combLeaf_eq_iff : ∀ n k k' : Nat, combLeaf n k = combLeaf n k' ↔ min k n = min k' n
  | 0, k, k' => ⟨fun _ => by rw [Nat.min_zero, Nat.min_zero], fun _ => rfl⟩
  | _ + 1, 0, 0 => ⟨fun _ => rfl, fun _ => rfl⟩
  | n + 1, 0, k' + 1 =>
      ⟨fun e => absurd (ctorTerm_inj (GenCtor.six_le_symbol .inr) e).1 (by decide), fun e => by
        rw [Nat.zero_min, Nat.succ_min_succ] at e
        exact absurd e.symm (Nat.succ_ne_zero _)⟩
  | n + 1, k + 1, 0 =>
      ⟨fun e => absurd (ctorTerm_inj (GenCtor.six_le_symbol .inl) e).1 (by decide), fun e => by
        rw [Nat.zero_min, Nat.succ_min_succ] at e
        exact absurd e (Nat.succ_ne_zero _)⟩
  | n + 1, k + 1, k' + 1 =>
      ⟨fun e => by
        rw [Nat.succ_min_succ, Nat.succ_min_succ,
          (combLeaf_eq_iff n k k').mp (ctorTerm_inj (GenCtor.six_le_symbol .inr) e).2], fun e => by
        rw [Nat.succ_min_succ, Nat.succ_min_succ] at e
        exact congrArg inrTerm ((combLeaf_eq_iff n k k').mpr (Nat.succ.inj e))⟩

/-- **The leaf at the field's size is the reserved leaf** (support; ledger S0.pres; H8-15a, l. 7,
"last leaf reserved j_i"). -/
theorem combLeaf_self : ∀ n : Nat, combLeaf n n = combReserved n
  | 0 => rfl
  | n + 1 => congrArg inrTerm (combLeaf_self n)

/-- **A leaf is the reserved one iff its index is at or beyond the field's size** (support; ledger
S0.pres; H8-15a, l. 7). -/
theorem combLeaf_eq_combReserved_iff (n k : Nat) : combLeaf n k = combReserved n ↔ n ≤ k := by
  rw [← combLeaf_self n, combLeaf_eq_iff, Nat.min_self]
  exact ⟨fun h => h ▸ Nat.min_le_left k n, fun h => Nat.min_eq_right h⟩

/-- **Two allowed values with one leaf are equal** (support; ledger S0.pres): `combLeaf_eq_iff`
below the field's size. -/
theorem eq_of_combLeaf_eq {n k k' : Nat} (hk : k < n) (hk' : k' < n)
    (h : combLeaf n k = combLeaf n k') : k = k' := by
  have h' := (combLeaf_eq_iff n k k').mp h
  rw [Nat.min_eq_left (Nat.le_of_lt hk), Nat.min_eq_left (Nat.le_of_lt hk')] at h'
  exact h'

end Leaves

/-- A property of the numbers below `m + n` is one of those below `m` and of `m + j`, `j < n`: the
coordinates of a product are those of its two sides. -/
private theorem forall_lt_add_iff {m n : Nat} {Q : Nat → Prop} :
    (∀ j, j < m + n → Q j) ↔ (∀ j, j < m → Q j) ∧ ∀ j, j < n → Q (m + j) := by
  constructor
  · intro h
    exact ⟨fun j hj => h j (Nat.lt_add_right n hj),
      fun j hj => h (m + j) (Nat.add_lt_add_left hj m)⟩
  · rintro ⟨h₁, h₂⟩ j hj
    rcases Nat.lt_or_ge j m with hjm | hjm
    · exact h₁ j hjm
    · have h := h₂ (j - m) (Nat.sub_lt_left_of_lt_add hjm hj)
      rw [Nat.add_sub_cancel' hjm] at h
      exact h

/-- Some number below `m + n` has a property iff one below `m` has it, or `m + j` for a
`j < n`. -/
private theorem exists_lt_add_iff {m n : Nat} {Q : Nat → Prop} :
    (∃ j, j < m + n ∧ Q j) ↔ (∃ j, j < m ∧ Q j) ∨ ∃ j, j < n ∧ Q (m + j) := by
  constructor
  · rintro ⟨j, hj, hQ⟩
    rcases Nat.lt_or_ge j m with hjm | hjm
    · exact .inl ⟨j, hjm, hQ⟩
    · refine .inr ⟨j - m, Nat.sub_lt_left_of_lt_add hjm hj, ?_⟩
      rw [Nat.add_sub_cancel' hjm]
      exact hQ
  · rintro (⟨j, hj, hQ⟩ | ⟨j, hj, hQ⟩)
    · exact ⟨j, Nat.lt_add_right n hj, hQ⟩
    · exact ⟨m + j, Nat.add_lt_add_left hj m, hQ⟩

namespace CombProduct

/-- **A product has as many sizes as coordinates** (support; ledger S0.sorts). -/
theorem sizes_length : ∀ P : CombProduct, P.sizes.length = P.arity
  | .comb _ => rfl
  | .prod l r => by
      show (l.sizes ++ r.sizes).length = l.arity + r.arity
      rw [List.length_append, sizes_length l, sizes_length r]

/-- **The sizes of a product's left coordinates** (support; ledger S0.sorts). -/
theorem sizes_getD_left (l r : CombProduct) {j : Nat} (hj : j < l.arity) :
    (CombProduct.prod l r).sizes.getD j 0 = l.sizes.getD j 0 := by
  show (l.sizes ++ r.sizes).getD j 0 = l.sizes.getD j 0
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_left (by rw [sizes_length]; exact hj)]

/-- **The sizes of a product's right coordinates** (support; ledger S0.sorts). -/
theorem sizes_getD_right (l r : CombProduct) (j : Nat) :
    (CombProduct.prod l r).sizes.getD (l.arity + j) 0 = r.sizes.getD j 0 := by
  show (l.sizes ++ r.sizes).getD (l.arity + j) 0 = r.sizes.getD j 0
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by rw [sizes_length]; exact Nat.le_add_right _ _), sizes_length,
    Nat.add_sub_cancel_left]

/-- **A record's value reads the record at the shape's coordinates only** (support; ledger
S0.pres), numbered from any `n`. -/
theorem valueFrom_congr : ∀ (P : CombProduct) {a b : Nat → Nat} {n : Nat},
    (∀ j, j < P.arity → a (n + j) = b (n + j)) → P.valueFrom a n = P.valueFrom b n
  | .comb m, _, _, _, h => congrArg (combLeaf m) (h 0 Nat.one_pos)
  | .prod l r, a, b, n, h => by
      have h' := forall_lt_add_iff.mp h
      have hr : ∀ j, j < r.arity → a (n + l.arity + j) = b (n + l.arity + j) := fun j hj => by
        rw [Nat.add_assoc]
        exact h'.2 j hj
      show pairTerm (l.valueFrom a n) (r.valueFrom a (n + l.arity)) =
        pairTerm (l.valueFrom b n) (r.valueFrom b (n + l.arity))
      rw [valueFrom_congr l h'.1, valueFrom_congr r hr]

/-- **A record's value is a value of the product's sort** (support; ledger S0.pres; H8-15a, l. 7),
whatever the record: every leaf index gives a leaf (`isValue_combLeaf`). -/
theorem isValue_valueFrom : ∀ (P : CombProduct) (a : Nat → Nat) (n : Nat),
    IsValue genSignature P.sort (P.valueFrom a n)
  | .comb m, a, n => isValue_combLeaf m (a n)
  | .prod l r, a, n => InTWith.pair (isValue_valueFrom l a n) (isValue_valueFrom r a (n + l.arity))

/-- **Every value of the product's sort is a record's value** (support; ledger S0.pres; H8-15a,
l. 7), with the coordinates numbered from any `n`: a comb's value is a leaf
(`exists_combLeaf_of_isValue`), and the records of a pair's two sides are joined, each on its own
coordinates (`valueFrom_congr`). -/
theorem exists_valueFrom_of_isValue : ∀ (P : CombProduct) {v : Term signature},
    IsValue genSignature P.sort v → ∀ n : Nat, ∃ a : Nat → Nat, v = P.valueFrom a n
  | .comb m, _, hv, _ =>
      let ⟨k, _, hk⟩ := exists_combLeaf_of_isValue m hv
      ⟨fun _ => k, hk⟩
  | .prod l r, v, hv, n => by
      have hv' : InTWith genSignature (fun _ _ => False) (.prod l.sort r.sort) v := hv
      cases hv' with
      | var h => exact h.elim
      | pair hu hw =>
          obtain ⟨a₁, rfl⟩ := exists_valueFrom_of_isValue l hu n
          obtain ⟨a₂, rfl⟩ := exists_valueFrom_of_isValue r hw (n + l.arity)
          refine ⟨fun i => if i < n + l.arity then a₁ i else a₂ i, ?_⟩
          show pairTerm _ _ = pairTerm (l.valueFrom _ n) (r.valueFrom _ (n + l.arity))
          rw [valueFrom_congr l (a := fun i => if i < n + l.arity then a₁ i else a₂ i) (b := a₁)
              fun j hj => ite_eq_left (Nat.add_lt_add_left hj n),
            valueFrom_congr r (a := fun i => if i < n + l.arity then a₁ i else a₂ i) (b := a₂)
              fun j _ => ite_eq_right (Nat.not_lt.mpr (Nat.le_add_right _ _))]

/-- **Two records give one value iff they hold the same leaf at every coordinate** (support;
ledger S0.pres; H8-15a, l. 7), numbered from any `n`: `pair` is injective (`pairTerm_inj`), and so
are a comb's leaves up to the reserved one (`combLeaf_eq_iff`). -/
theorem valueFrom_eq_iff : ∀ (P : CombProduct) (a b : Nat → Nat) (n : Nat),
    P.valueFrom a n = P.valueFrom b n ↔
      ∀ j, j < P.arity → min (a (n + j)) (P.sizes.getD j 0) = min (b (n + j)) (P.sizes.getD j 0)
  | .comb m, a, b, n =>
      (combLeaf_eq_iff m (a n) (b n)).trans
        ⟨fun h j hj => by
          rw [Nat.lt_one_iff.mp hj]
          exact h, fun h => h 0 Nat.one_pos⟩
  | .prod l r, a, b, n => by
      show pairTerm (l.valueFrom a n) (r.valueFrom a (n + l.arity)) =
        pairTerm (l.valueFrom b n) (r.valueFrom b (n + l.arity)) ↔ _
      refine Iff.trans ⟨pairTerm_inj, fun h => by rw [h.1, h.2]⟩ ?_
      rw [valueFrom_eq_iff l a b n, valueFrom_eq_iff r a b (n + l.arity)]
      refine Iff.trans ?_ forall_lt_add_iff.symm
      refine and_congr ?_ ?_
      · exact forall_congr' fun j => imp_congr_right fun hj => by rw [sizes_getD_left l r hj]
      · exact forall_congr' fun j => imp_congr_right fun _ => by
          rw [sizes_getD_right l r j, Nat.add_assoc]

/-- **The values with a reserved leaf** (support; ledger S0.pres; H8-15a, l. 7; H8-14b, l. 28):
a record's value has a reserved leaf in some coordinate iff the record's index there is at or
beyond the field's size, numbered from any `n` (`combLeaf_eq_combReserved_iff`). -/
theorem hasReservedLeaf_valueFrom_iff : ∀ (P : CombProduct) (a : Nat → Nat) (n : Nat),
    P.HasReservedLeaf (P.valueFrom a n) ↔ ∃ j, j < P.arity ∧ P.sizes.getD j 0 ≤ a (n + j)
  | .comb m, a, n =>
      (combLeaf_eq_combReserved_iff m (a n)).trans
        ⟨fun h => ⟨0, Nat.one_pos, h⟩, fun ⟨j, hj, h⟩ => by
          rw [Nat.lt_one_iff.mp hj] at h
          exact h⟩
  | .prod l r, a, n => by
      have hpair : ∀ u v : Term signature, (CombProduct.prod l r).HasReservedLeaf (pairTerm u v) ↔
          l.HasReservedLeaf u ∨ r.HasReservedLeaf v := fun u v =>
        ⟨fun ⟨u', v', he, h⟩ => by
          obtain ⟨rfl, rfl⟩ := pairTerm_inj he
          exact h, fun h => ⟨u, v, rfl, h⟩⟩
      refine (hpair _ _).trans ?_
      rw [hasReservedLeaf_valueFrom_iff l a n, hasReservedLeaf_valueFrom_iff r a (n + l.arity)]
      refine Iff.trans ?_ exists_lt_add_iff.symm
      refine or_congr ?_ ?_
      · exact exists_congr fun j => and_congr_right fun hj => by rw [sizes_getD_left l r hj]
      · exact exists_congr fun j => and_congr_right fun _ => by
          rw [sizes_getD_right l r j, Nat.add_assoc]

/-- **The cylinder of a partial record at a fixed coordinate** (support; ledger S0.pres). -/
theorem cylinderFrom_comb_some {m n k : Nat} {σ : Nat → Option Nat} (h : σ n = some k) :
    (CombProduct.comb m).cylinderFrom σ n = .fixed (combSort m) (combLeaf m k) := by
  show (match σ n with
    | some k => Cylinder.fixed (combSort m) (combLeaf m k)
    | none => Cylinder.wild (combSort m)) = _
  rw [h]

/-- **The cylinder of a partial record at a free coordinate** (support; ledger S0.pres). -/
theorem cylinderFrom_comb_none {m n : Nat} {σ : Nat → Option Nat} (h : σ n = none) :
    (CombProduct.comb m).cylinderFrom σ n = .wild (combSort m) := by
  show (match σ n with
    | some k => Cylinder.fixed (combSort m) (combLeaf m k)
    | none => Cylinder.wild (combSort m)) = _
  rw [h]

/-- **The cylinder of a partial record is well-formed** (support; ledger S0.pres; H8-15a, l. 7),
whatever the partial record: a fixed coordinate holds a leaf, a value of its comb. -/
theorem cylinderFrom_wellFormed : ∀ (P : CombProduct) (σ : Nat → Option Nat) (n : Nat),
    (P.cylinderFrom σ n).WellFormed
  | .comb m, σ, n => by
      cases h : σ n with
      | none =>
          rw [cylinderFrom_comb_none h]
          exact trivial
      | some k =>
          rw [cylinderFrom_comb_some h]
          exact isValue_combLeaf m k
  | .prod l r, σ, n => ⟨cylinderFrom_wellFormed l σ n, cylinderFrom_wellFormed r σ (n + l.arity)⟩

/-- **The cylinder of a partial record is over the product's sort** (support; ledger S0.sorts;
H8-15a, l. 7). -/
theorem cylinderFrom_sort : ∀ (P : CombProduct) (σ : Nat → Option Nat) (n : Nat),
    (P.cylinderFrom σ n).sort = P.sort
  | .comb m, σ, n => by
      cases h : σ n with
      | none => rw [cylinderFrom_comb_none h]; rfl
      | some k => rw [cylinderFrom_comb_some h]; rfl
  | .prod l r, σ, n => by
      show CaseSort.prod (l.cylinderFrom σ n).sort (r.cylinderFrom σ (n + l.arity)).sort =
        CaseSort.prod l.sort r.sort
      rw [cylinderFrom_sort l σ n, cylinderFrom_sort r σ (n + l.arity)]

/-- **A cylinder of a partial record holds a record's value iff they agree where the partial
record is defined** (support; ledger S0.pres; H8-15a, l. 7, "fixing exactly J"), leaf by leaf,
numbered from any `n`: a fixed coordinate holds its one leaf, and a free one every leaf. -/
theorem mem_cylinderFrom_valueFrom_iff : ∀ (P : CombProduct) (σ : Nat → Option Nat)
    (a : Nat → Nat) (n : Nat), (P.cylinderFrom σ n).Mem (P.valueFrom a n) ↔
      ∀ j, j < P.arity → ∀ k, σ (n + j) = some k →
        combLeaf (P.sizes.getD j 0) k = combLeaf (P.sizes.getD j 0) (a (n + j))
  | .comb m, σ, a, n => by
      cases h : σ n with
      | none =>
          rw [cylinderFrom_comb_none h]
          refine ⟨fun _ j hj k hk => ?_, fun _ => isValue_combLeaf m (a n)⟩
          rw [Nat.lt_one_iff.mp hj] at hk
          exact absurd (h.symm.trans hk) (by simp)
      | some k₀ =>
          rw [cylinderFrom_comb_some h]
          refine ⟨fun hm j hj k hk => ?_, fun hall => (hall 0 Nat.one_pos k₀ h).symm⟩
          rw [Nat.lt_one_iff.mp hj] at hk ⊢
          cases Option.some.inj (h.symm.trans hk)
          exact (show combLeaf m (a n) = combLeaf m k₀ from hm).symm
  | .prod l r, σ, a, n => by
      show (Cylinder.prod (l.cylinderFrom σ n) (r.cylinderFrom σ (n + l.arity))).Mem
        (pairTerm (l.valueFrom a n) (r.valueFrom a (n + l.arity))) ↔ _
      rw [Cylinder.mem_prod_pairTerm_iff, mem_cylinderFrom_valueFrom_iff l σ a n,
        mem_cylinderFrom_valueFrom_iff r σ a (n + l.arity)]
      refine Iff.trans ?_ forall_lt_add_iff.symm
      refine and_congr ?_ ?_
      · exact forall_congr' fun j => imp_congr_right fun hj => by rw [sizes_getD_left l r hj]
      · exact forall_congr' fun j => imp_congr_right fun _ => by
          rw [sizes_getD_right l r j, Nat.add_assoc]

/-- **The cylinder of a partial record defined nowhere is the all-wildcard cylinder** (support;
ledger S0.pres; H8-15a, l. 7, "the all-wildcard guard"). -/
theorem cylinderFrom_eq_wildCylinder : ∀ (P : CombProduct) {σ : Nat → Option Nat} {n : Nat},
    (∀ j, j < P.arity → σ (n + j) = none) → P.cylinderFrom σ n = P.wildCylinder
  | .comb _, _, _, h => cylinderFrom_comb_none (h 0 Nat.one_pos)
  | .prod l r, σ, n, h => by
      have h' := forall_lt_add_iff.mp h
      have hr : ∀ j, j < r.arity → σ (n + l.arity + j) = none := fun j hj => by
        rw [Nat.add_assoc]
        exact h'.2 j hj
      show Cylinder.prod (l.cylinderFrom σ n) (r.cylinderFrom σ (n + l.arity)) =
        Cylinder.prod l.wildCylinder r.wildCylinder
      rw [cylinderFrom_eq_wildCylinder l h'.1, cylinderFrom_eq_wildCylinder r hr]

/-- **One reserve cylinder for each field** (support; ledger S0.pres; H8-15a, l. 7, "(i) one
reserve cylinder fixing j_i for each i"). -/
theorem reserveCylinders_length : ∀ P : CombProduct, P.reserveCylinders.length = P.arity
  | .comb _ => rfl
  | .prod l r => by
      show (l.reserveCylinders.map (fun c => Cylinder.prod c r.wildCylinder) ++
        r.reserveCylinders.map (fun c => Cylinder.prod l.wildCylinder c)).length =
          l.arity + r.arity
      rw [List.length_append, List.length_map, List.length_map, reserveCylinders_length l,
        reserveCylinders_length r]

end CombProduct

namespace RecordShape

/-- **A shape has as many sizes as coordinates** (support; ledger S0.sorts). -/
theorem sizes_length : ∀ S : RecordShape, S.sizes.length = S.arity
  | .unit => rfl
  | .fields P => P.sizes_length

/-- **Beyond the shape's coordinates the size is `0`** (support; ledger S0.sorts). -/
theorem size_eq_zero_of_le (S : RecordShape) {i : Nat} (h : S.arity ≤ i) : S.size i = 0 := by
  show S.sizes.getD i 0 = 0
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [sizes_length]; exact h)]
  rfl

/-- **A coordinate with an allowed value is a coordinate of the shape** (support; ledger
S0.sorts). -/
theorem lt_arity_of_lt_size (S : RecordShape) {i k : Nat} (h : k < S.size i) : i < S.arity :=
  Nat.lt_of_not_le fun hle => by
    rw [S.size_eq_zero_of_le hle] at h
    exact Nat.not_lt_zero k h

/-- **A record's value is a value of the shape's sort** (support; ledger S0.pres; H8-15a, l. 7),
whatever the record; at the zero-coordinate product it is `⋆`. -/
theorem isValue_value : ∀ (S : RecordShape) (a : Nat → Nat),
    IsValue genSignature S.sort (S.value a)
  | .unit, _ => InTWith.unit
  | .fields P, a => P.isValue_valueFrom a 0

/-- **Every value of the shape's sort is a record's value** (support; ledger S0.pres; H8-15a,
l. 7): `CombProduct.exists_valueFrom_of_isValue`; at the zero-coordinate product the one value is
`⋆`. -/
theorem exists_value_of_isValue : ∀ (S : RecordShape) {v : Term signature},
    IsValue genSignature S.sort v → ∃ a : Nat → Nat, v = S.value a
  | .unit, _, hv => ⟨fun _ => 0, eq_unitTerm_of_isValue_one hv⟩
  | .fields P, _, hv => P.exists_valueFrom_of_isValue hv 0

/-- **Two records give one value iff they hold the same leaf at every coordinate** (support;
ledger S0.pres; H8-15a, l. 7): `CombProduct.valueFrom_eq_iff`. -/
theorem value_eq_iff : ∀ (S : RecordShape) (a b : Nat → Nat), S.value a = S.value b ↔
    ∀ i, i < S.arity → min (a i) (S.size i) = min (b i) (S.size i)
  | .unit, _, _ => ⟨fun _ i hi => absurd hi (Nat.not_lt_zero i), fun _ => rfl⟩
  | .fields P, a, b => by
      have h := P.valueFrom_eq_iff a b 0
      simp only [Nat.zero_add] at h
      exact h

/-- **A record with allowed values is determined by its value** (support; ledger S0.pres):
a record with the value of one that has an allowed value at every coordinate agrees with it on
the coordinates. -/
theorem eq_of_value_eq (S : RecordShape) {a b : Nat → Nat} (h : S.value a = S.value b)
    (hb : ∀ i, i < S.arity → b i < S.size i) {i : Nat} (hi : i < S.arity) : a i = b i := by
  have h' := (S.value_eq_iff a b).mp h i hi
  rw [Nat.min_eq_left (Nat.le_of_lt (hb i hi))] at h'
  rcases Nat.lt_or_ge (a i) (S.size i) with hlt | hge
  · rw [Nat.min_eq_left (Nat.le_of_lt hlt)] at h'
    exact h'
  · rw [Nat.min_eq_right hge] at h'
    exact absurd (h' ▸ hb i hi) (Nat.lt_irrefl _)

/-- **The cylinder of a partial record is well-formed** (support; ledger S0.pres; H8-15a, l. 7),
whatever the partial record. -/
theorem cylinder_wellFormed : ∀ (S : RecordShape) (σ : Nat → Option Nat),
    (S.cylinder σ).WellFormed
  | .unit, _ => trivial
  | .fields P, σ => P.cylinderFrom_wellFormed σ 0

/-- **The cylinder of a partial record is over the shape's sort** (support; ledger S0.sorts;
H8-15a, l. 7). -/
theorem cylinder_sort : ∀ (S : RecordShape) (σ : Nat → Option Nat), (S.cylinder σ).sort = S.sort
  | .unit, _ => rfl
  | .fields P, σ => P.cylinderFrom_sort σ 0

/-- **A cylinder of a partial record holds a record's value iff they agree where the partial
record is defined** (support; ledger S0.pres; H8-15a, l. 7, "fixing exactly J"), leaf by leaf:
`CombProduct.mem_cylinderFrom_valueFrom_iff`. At the zero-coordinate product the one cylinder
holds the one value. -/
theorem mem_cylinder_value_iff : ∀ (S : RecordShape) (σ : Nat → Option Nat) (a : Nat → Nat),
    (S.cylinder σ).Mem (S.value a) ↔
      ∀ i, i < S.arity → ∀ k, σ i = some k → combLeaf (S.size i) k = combLeaf (S.size i) (a i)
  | .unit, _, _ => ⟨fun _ i hi => absurd hi (Nat.not_lt_zero i), fun _ => InTWith.unit⟩
  | .fields P, σ, a => by
      have h := P.mem_cylinderFrom_valueFrom_iff σ a 0
      simp only [Nat.zero_add] at h
      exact h

/-- **The cylinder of a partial record defined at no coordinate is the all-wildcard cylinder**
(support; ledger S0.pres; H8-15a, l. 7, "the all-wildcard guard"). -/
theorem cylinder_eq_wildCylinder : ∀ (S : RecordShape) {σ : Nat → Option Nat},
    (∀ i, i < S.arity → σ i = none) → S.cylinder σ = S.wildCylinder
  | .unit, _, _ => rfl
  | .fields P, _, h => P.cylinderFrom_eq_wildCylinder fun j hj => by
      rw [Nat.zero_add]
      exact h j hj

/-- **The all-wildcard cylinder is well-formed** (support; ledger S0.pres). -/
theorem wildCylinder_wellFormed : ∀ S : RecordShape, S.wildCylinder.WellFormed
  | .unit => trivial
  | .fields P => P.wildCylinder_wellFormed

/-- **The all-wildcard cylinder is over the shape's sort** (support; ledger S0.sorts). -/
theorem wildCylinder_sort : ∀ S : RecordShape, S.wildCylinder.sort = S.sort
  | .unit => rfl
  | .fields P => P.wildCylinder_sort

/-- **The all-wildcard cylinder holds every value of the shape's sort, and only them** (support;
ledger S0.pres; H8-15a, l. 7). -/
theorem mem_wildCylinder_iff : ∀ (S : RecordShape) {v : Term signature},
    S.wildCylinder.Mem v ↔ IsValue genSignature S.sort v
  | .unit, _ => Iff.rfl
  | .fields P, _ => P.mem_wildCylinder_iff

/-- **One reserve cylinder for each field** (support; ledger S0.pres; H8-15a, l. 7): none at the
zero-coordinate product. -/
theorem reserveCylinders_length : ∀ S : RecordShape, S.reserveCylinders.length = S.arity
  | .unit => rfl
  | .fields P => P.reserveCylinders_length

/-- **The reserve cylinders are well-formed, over the shape's sort** (support; ledger S0.pres;
H8-15a, l. 7): #520's `CombProduct.reserveCylinders_wellFormed` and
`CombProduct.reserveCylinders_sort`. -/
theorem reserveCylinders_wellFormed : ∀ (S : RecordShape), ∀ c ∈ S.reserveCylinders,
    c.WellFormed ∧ c.sort = S.sort
  | .unit, _, hc => absurd hc List.not_mem_nil
  | .fields P, c, hc => ⟨P.reserveCylinders_wellFormed c hc, P.reserveCylinders_sort c hc⟩

/-- **The reserve cylinders hold a record's value iff some coordinate is reserved** (support;
ledger S0.pres; H8-15a, l. 7): #520's exact union
(`CombProduct.hasReservedLeaf_iff_mem_reserveCylinders`), read on the record
(`CombProduct.hasReservedLeaf_valueFrom_iff`). At the zero-coordinate product there is neither a
reserve cylinder nor a coordinate. -/
theorem exists_mem_reserveCylinders_value_iff : ∀ (S : RecordShape) (a : Nat → Nat),
    (∃ c ∈ S.reserveCylinders, c.Mem (S.value a)) ↔ ∃ i, i < S.arity ∧ S.size i ≤ a i
  | .unit, _ =>
      ⟨fun ⟨_, hc, _⟩ => absurd hc List.not_mem_nil,
        fun ⟨i, hi, _⟩ => absurd hi (Nat.not_lt_zero i)⟩
  | .fields P, a => by
      refine (P.hasReservedLeaf_iff_mem_reserveCylinders (P.isValue_valueFrom a 0)).symm.trans ?_
      have h := P.hasReservedLeaf_valueFrom_iff a 0
      simp only [Nat.zero_add] at h
      exact h

end RecordShape

/-- **1. The supplied encoding is exact, proved** (generated; ledger G1.rel, given S0.* and
L.encoding; #58 record 7342327667, H8-15a, l. 7): `constraintCompiler_records`. The values of a
shape's sort are its records' values (`RecordShape.exists_value_of_isValue`,
`RecordShape.isValue_value`); two records give one value iff they hold the same leaf at every
coordinate (`RecordShape.value_eq_iff`); and the values with a reserved leaf are those of the
records with an index at or beyond a field's size (`CombProduct.hasReservedLeaf_valueFrom_iff`).
About the supplied encoding only; no axiom of choice. -/
theorem constraintCompiler_records_holds : constraintCompiler_records :=
  ⟨fun S => ⟨fun _ => ⟨S.exists_value_of_isValue, fun ⟨a, ha⟩ => ha ▸ S.isValue_value a⟩,
      S.value_eq_iff⟩,
    fun P a => by
      have h := P.hasReservedLeaf_valueFrom_iff a 0
      simp only [Nat.zero_add] at h
      exact h⟩

/-! ## 2. Scopes, tuples and aliasing (H8-15a, ll. 7 and 13)

A tuple on a scope is a partial record, read at each coordinate's first slot. The assignments of
allowed values to a scope are the tuples below the fields' sizes; on a scope with no coordinate
twice, such a tuple is the record's tuple iff the record agrees with it. The aliased constraint
has the distinct coordinates, holds of the same records, and is its own aliased form. -/

section Slots

/-- **A tuple gives values to the scope's coordinates only** (support; ledger L.encoding). -/
theorem mem_of_slotValue_eq_some : ∀ {J u : List Nat} {i k : Nat},
    slotValue J u i = some k → i ∈ J
  | [], _, _, _, h => by simp [slotValue] at h
  | _ :: _, [], _, _, h => by simp [slotValue] at h
  | j :: J, x :: u, i, k, h => by
      have h' : (if i = j then some x else slotValue J u i) = some k := h
      by_cases hij : i = j
      · rw [hij]
        exact List.mem_cons_self
      · rw [ite_eq_right hij] at h'
        exact List.mem_cons_of_mem _ (mem_of_slotValue_eq_some h')

/-- **A record's tuple on a scope gives each of the scope's coordinates the record's value**
(support; ledger L.encoding; H8-15a, l. 13, "consistent valuations"). -/
theorem slotValue_map (a : Nat → Nat) : ∀ {J : List Nat} {i : Nat},
    i ∈ J → slotValue J (J.map a) i = some (a i)
  | j :: J, i, hi => by
      show (if i = j then some (a j) else slotValue J (J.map a) i) = some (a i)
      by_cases hij : i = j
      · rw [ite_eq_left hij, hij]
      · rw [ite_eq_right hij]
        exact slotValue_map a ((List.mem_cons.mp hi).resolve_left hij)

/-- **The distinct coordinates of a scope are its coordinates** (support; ledger L.encoding;
H8-15a, l. 13). -/
theorem mem_distinctCoordinates : ∀ {J : List Nat} {i : Nat},
    i ∈ distinctCoordinates J ↔ i ∈ J
  | [], _ => Iff.rfl
  | j :: J, i => by
      show i ∈ j :: (distinctCoordinates J).filter (fun x => decide (x ≠ j)) ↔ i ∈ j :: J
      rw [List.mem_cons, List.mem_cons, List.mem_filter, mem_distinctCoordinates,
        decide_eq_true_iff]
      constructor
      · rintro (h | ⟨h, -⟩)
        · exact .inl h
        · exact .inr h
      · rintro (h | h)
        · exact .inl h
        · by_cases hij : i = j
          · exact .inl hij
          · exact .inr ⟨h, hij⟩

/-- **The distinct coordinates of a scope are distinct** (support; ledger L.encoding; H8-15a,
l. 7, "distinct coordinate identities"). -/
theorem nodup_distinctCoordinates : ∀ J : List Nat, (distinctCoordinates J).Nodup
  | [] => List.nodup_nil
  | _ :: J => List.nodup_cons.mpr
      ⟨fun h => of_decide_eq_true (List.mem_filter.mp h).2 rfl,
        List.Pairwise.filter _ (nodup_distinctCoordinates J)⟩

/-- **A scope with no coordinate twice is its own distinct coordinates** (support; ledger
L.encoding). -/
theorem distinctCoordinates_of_nodup : ∀ {J : List Nat}, J.Nodup → distinctCoordinates J = J
  | [], _ => rfl
  | j :: J, h => by
      have h' := List.nodup_cons.mp h
      show j :: (distinctCoordinates J).filter (fun x => decide (x ≠ j)) = j :: J
      have hf : (J.filter fun x => decide (x ≠ j)) = J :=
        List.filter_eq_self.mpr fun x hx => decide_eq_true fun (e : x = j) => h'.1 (e ▸ hx)
      rw [distinctCoordinates_of_nodup h'.2, hf]

/-- **The tuples below the bounds `n :: ns`** (support; ledger L.encoding): an index below `n`,
then a tuple below `ns`. -/
theorem mem_tuplesBelow_cons {n : Nat} {ns u : List Nat} :
    u ∈ tuplesBelow (n :: ns) ↔ ∃ k u', k < n ∧ u' ∈ tuplesBelow ns ∧ u = k :: u' := by
  show u ∈ (List.range n).flatMap (fun k => (tuplesBelow ns).map (k :: ·)) ↔ _
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨k, hk, hu⟩
    obtain ⟨u', hu', rfl⟩ := List.mem_map.mp hu
    exact ⟨k, u', List.mem_range.mp hk, hu', rfl⟩
  · rintro ⟨k, u', hk, hu', rfl⟩
    exact ⟨k, List.mem_range.mpr hk, List.mem_map.mpr ⟨u', hu', rfl⟩⟩

/-- **A record with allowed values on a scope gives one of the scope's assignments** (support;
ledger L.encoding; H8-15a, l. 7, `∏_{i∈J} A_i`). -/
theorem map_mem_tuplesBelow {a sz : Nat → Nat} : ∀ {J : List Nat},
    (∀ i ∈ J, a i < sz i) → J.map a ∈ tuplesBelow (J.map sz)
  | [], _ => List.mem_singleton.mpr rfl
  | j :: J, h => mem_tuplesBelow_cons.mpr ⟨a j, J.map a, h j List.mem_cons_self,
      map_mem_tuplesBelow fun i hi => h i (List.mem_cons_of_mem _ hi), rfl⟩

/-- **An assignment gives each coordinate an allowed value** (support; ledger L.encoding; H8-15a,
l. 7): a value below the coordinate's bound. -/
theorem lt_of_slotValue_of_mem_tuplesBelow {sz : Nat → Nat} : ∀ {J u : List Nat} {i k : Nat},
    u ∈ tuplesBelow (J.map sz) → slotValue J u i = some k → k < sz i
  | [], _, _, _, _, h => by simp [slotValue] at h
  | j :: J, u, i, k, hu, h => by
      obtain ⟨k₀, u', hk₀, hu', rfl⟩ := mem_tuplesBelow_cons.mp hu
      have h' : (if i = j then some k₀ else slotValue J u' i) = some k := h
      by_cases hij : i = j
      · rw [ite_eq_left hij] at h'
        cases h'
        rw [hij]
        exact hk₀
      · rw [ite_eq_right hij] at h'
        exact lt_of_slotValue_of_mem_tuplesBelow hu' h'

/-- **On a scope with no coordinate twice, an assignment that a record agrees with is the
record's tuple** (support; ledger L.encoding; H8-15a, l. 13). Without the hypothesis a later slot
of a repeated coordinate could hold another value: the reason for aliasing first. -/
theorem eq_map_of_mem_tuplesBelow {sz a : Nat → Nat} : ∀ {J u : List Nat}, J.Nodup →
    u ∈ tuplesBelow (J.map sz) → (∀ i k, slotValue J u i = some k → a i = k) → u = J.map a
  | [], _, _, hu, _ => List.mem_singleton.mp hu
  | j :: J, u, hJ, hu, h => by
      obtain ⟨k₀, u', -, hu', rfl⟩ := mem_tuplesBelow_cons.mp hu
      have hJ' := List.nodup_cons.mp hJ
      have h₀ : a j = k₀ :=
        h j k₀ (show (if j = j then some k₀ else slotValue J u' j) = some k₀ from ite_eq_left rfl)
      have hrest : ∀ i k, slotValue J u' i = some k → a i = k := fun i k hik => by
        have hne : i ≠ j := fun e => hJ'.1 (e ▸ mem_of_slotValue_eq_some hik)
        exact h i k (show (if i = j then some k₀ else slotValue J u' i) = some k from
          (ite_eq_right hne).trans hik)
      show k₀ :: u' = a j :: J.map a
      rw [h₀, eq_map_of_mem_tuplesBelow hJ'.2 hu' hrest]

end Slots

namespace LocalConstraint

/-- **The aliased constraint holds of the same records** (support; ledger L.encoding; #58 record
7342327667, H8-15a, l. 13: "identify aliases BEFORE enumerating forbidden assignments, or
enumerate consistent valuations on distinct coordinates"): a record's tuple on the scope as
written is consistent, and is read back from its distinct coordinates (`slotValue_map`); and a
consistent tuple that agrees with a record on the distinct coordinates is the record's tuple. -/
theorem alias_holds_iff (c : LocalConstraint) (a : Nat → Nat) : c.alias.Holds a ↔ c.Holds a := by
  show (distinctCoordinates c.scope).map a ∈ (c.allowed.filter fun t =>
      decide (c.scope.map (slotValue c.scope t) = t.map some)).map (fun t =>
        (distinctCoordinates c.scope).map fun i => (slotValue c.scope t i).getD 0) ↔
    c.scope.map a ∈ c.allowed
  rw [List.mem_map]
  constructor
  · rintro ⟨t, ht, hproj⟩
    obtain ⟨hmem, hcons⟩ := List.mem_filter.mp ht
    have hcons' : c.scope.map (slotValue c.scope t) = t.map some := of_decide_eq_true hcons
    have hval : ∀ i ∈ c.scope, slotValue c.scope t i = some (a i) := by
      intro i hi
      have h₁ : slotValue c.scope t i ∈ t.map some := hcons' ▸ List.mem_map.mpr ⟨i, hi, rfl⟩
      obtain ⟨x, -, hx⟩ := List.mem_map.mp h₁
      have h₂ : (slotValue c.scope t i).getD 0 = a i :=
        List.map_inj_left.mp hproj i (mem_distinctCoordinates.mpr hi)
      rw [← hx] at h₂ ⊢
      exact congrArg some h₂
    have ht' : t = c.scope.map a := by
      refine (List.map_inj_right fun x y h => Option.some.inj h).mp ?_
      rw [← hcons', List.map_map]
      exact List.map_congr_left hval
    rw [← ht']
    exact hmem
  · intro h
    refine ⟨c.scope.map a, List.mem_filter.mpr ⟨h, decide_eq_true ?_⟩, ?_⟩
    · rw [List.map_map]
      exact List.map_congr_left fun i hi => slotValue_map a hi
    · exact List.map_congr_left fun i hi => by
        rw [slotValue_map a (mem_distinctCoordinates.mp hi)]
        rfl

/-- **Aliasing changes nothing in a constraint on distinct coordinates whose tuples have one value
for each slot** (support; ledger L.encoding): the scope is its own distinct coordinates, every
tuple is consistent, and is read back as itself. -/
theorem alias_eq_self {c : LocalConstraint} (hnd : c.scope.Nodup)
    (hform : ∀ s ∈ c.allowed, ∃ g : Nat → Nat, s = c.scope.map g) : c.alias = c := by
  obtain ⟨scope, allowed⟩ := c
  have hnd' : scope.Nodup := hnd
  have hform' : ∀ s ∈ allowed, ∃ g : Nat → Nat, s = scope.map g := hform
  have hD : distinctCoordinates scope = scope := distinctCoordinates_of_nodup hnd'
  have hfilter : allowed.filter (fun t => decide (scope.map (slotValue scope t) = t.map some)) =
      allowed := List.filter_eq_self.mpr fun s hs => by
    obtain ⟨g, rfl⟩ := hform' s hs
    refine decide_eq_true ?_
    rw [List.map_map]
    exact List.map_congr_left fun i hi => slotValue_map g hi
  have hmap : allowed.map (fun t => scope.map fun i => (slotValue scope t i).getD 0) =
      allowed := by
    refine (List.map_congr_left fun s hs => ?_).trans (List.map_id _)
    obtain ⟨g, rfl⟩ := hform' s hs
    exact List.map_congr_left fun i hi => by
      rw [slotValue_map g hi]
      rfl
  show LocalConstraint.mk (distinctCoordinates scope) ((allowed.filter fun t =>
      decide (scope.map (slotValue scope t) = t.map some)).map fun t =>
        (distinctCoordinates scope).map fun i => (slotValue scope t i).getD 0) =
    LocalConstraint.mk scope allowed
  rw [hD, hfilter, hmap]

/-- **Aliasing twice is aliasing once** (support; ledger L.encoding; H8-15a, l. 13): the aliased
constraint is on distinct coordinates, and its tuples are read on them (`alias_eq_self`). -/
theorem alias_alias (c : LocalConstraint) : c.alias.alias = c.alias :=
  alias_eq_self (nodup_distinctCoordinates c.scope) fun _ hs =>
    let ⟨t, _, ht⟩ := List.mem_map.mp hs
    ⟨fun i => (slotValue c.scope t i).getD 0, ht.symm⟩

end LocalConstraint

/-- **Compiling the aliased constraints is compiling the constraints** (support; ledger S0.pres;
H8-15a, l. 13), as lists: the compiler aliases each constraint, and aliasing twice is aliasing
once. -/
theorem RecordShape.compile_map_alias (S : RecordShape) (cs : List LocalConstraint) :
    S.compile (cs.map LocalConstraint.alias) = S.compile cs := by
  show S.reserveCylinders ++ (cs.map LocalConstraint.alias).flatMap
      (fun c => S.constraintCylinders c.alias) =
    S.reserveCylinders ++ cs.flatMap fun c => S.constraintCylinders c.alias
  rw [List.flatMap_map]
  have h : (fun c : LocalConstraint => S.constraintCylinders c.alias.alias) =
      fun c => S.constraintCylinders c.alias := funext fun c => by rw [c.alias_alias]
  rw [h]

/-! ## 3. The compiled family: well-formedness, reserve coverage and exact admission (H8-15a)

Every compiled cylinder is a reserve cylinder or the cylinder of a forbidden assignment of an
aliased constraint. On distinct coordinates, the cylinders of a constraint hold exactly the
records, with allowed values, that violate it; and the reserve cylinders exactly the records with
a reserved coordinate. So the compiled family admits exactly the satisfying values. Nothing in
this section mentions the pole. -/

namespace RecordShape

/-- **The cylinders of the compiled family** (support; ledger S0.pres; H8-15a, l. 7, "(i) … (ii)"):
a reserve cylinder, or the cylinder of a forbidden assignment of an aliased constraint. -/
theorem mem_compile_iff (S : RecordShape) (cs : List LocalConstraint) (c : Cylinder) :
    c ∈ S.compile cs ↔ c ∈ S.reserveCylinders ∨
      ∃ d ∈ cs, ∃ u ∈ S.forbidden d.alias, c = S.cylinder (slotValue d.alias.scope u) := by
  show c ∈ S.reserveCylinders ++ cs.flatMap (fun d => S.constraintCylinders d.alias) ↔ _
  rw [List.mem_append, List.mem_flatMap]
  refine or_congr Iff.rfl (exists_congr fun d => and_congr_right fun _ => ?_)
  show c ∈ (S.forbidden d.alias).map (fun u => S.cylinder (slotValue d.alias.scope u)) ↔ _
  rw [List.mem_map]
  exact exists_congr fun u => and_congr_right fun _ => eq_comm

/-- **Compiling a longer system appends the new constraints' cylinders** (support; ledger S0.pres;
H8-15a, l. 7), as lists: the compiler reads each constraint on its own. -/
theorem compile_append (S : RecordShape) (cs ds : List LocalConstraint) :
    S.compile (cs ++ ds) = S.compile cs ++ ds.flatMap fun c => S.constraintCylinders c.alias := by
  show S.reserveCylinders ++ (cs ++ ds).flatMap (fun c => S.constraintCylinders c.alias) =
    S.reserveCylinders ++ cs.flatMap (fun c => S.constraintCylinders c.alias) ++
      ds.flatMap fun c => S.constraintCylinders c.alias
  rw [List.flatMap_append, List.append_assoc]

end RecordShape

/-- **2. Well-formedness, proved** (generated; ledger G1.rel, given S0.* and L.encoding; H8-15a,
l. 7): `constraintCompiler_wellFormed`. A compiled cylinder is a reserve cylinder, well-formed and
over the sort by #520 (`RecordShape.reserveCylinders_wellFormed`), or the cylinder of a partial
record, which is well-formed and over the sort whatever the partial record
(`RecordShape.cylinder_wellFormed`, `RecordShape.cylinder_sort`); so the guards are well-sorted
(`wellSortedFamily_guards`). No hypothesis on the constraints, and no axiom of choice. -/
theorem constraintCompiler_wellFormed_holds : constraintCompiler_wellFormed := fun S cs =>
  have hwf : ∀ c ∈ S.compile cs, c.WellFormed ∧ c.sort = S.sort := fun c hc => by
    rcases (S.mem_compile_iff cs c).mp hc with h | ⟨d, -, u, -, rfl⟩
    · exact S.reserveCylinders_wellFormed c h
    · exact ⟨S.cylinder_wellFormed _, S.cylinder_sort _⟩
  ⟨hwf, wellSortedFamily_guards hwf⟩

namespace RecordShape

/-- **The compiled guards are a well-sorted family** (support; ledger S0.sorts; H8-15a, l. 7):
`constraintCompiler_wellFormed`, as #520's theorems ask it. -/
theorem wellSorted_guards (S : RecordShape) (cs : List LocalConstraint) :
    WellSortedFamily genSignature S.sort (S.guards cs) :=
  (constraintCompiler_wellFormed_holds S cs).2

/-- **The values that the compiled guards cover are the compiled cylinders' values** (support;
ledger S0.pres; H8-14a, l. 19): #520's `familyCovers_guards_iff`, the compiled cylinders being
well-formed. -/
theorem familyCovers_compiled_iff (S : RecordShape) (cs : List LocalConstraint)
    (w : Term signature) :
    FamilyCovers genSignature (S.guards cs) w ↔ ∃ c ∈ S.compile cs, c.Mem w :=
  familyCovers_guards_iff (fun c hc => ((constraintCompiler_wellFormed_holds S cs).1 c hc).1) w

end RecordShape

/-- **3. Reserve coverage, proved** (generated; ledger G1.rel, given S0.* and L.encoding; H8-15a,
l. 7; the review of #513, answer 1): `constraintCompiler_coversReserves`. The compiled family
begins with the reserve cylinders, and a family that holds their guards covers the reserved values
(#520's `coversReserves_of_reserveCylinders`). No axiom of choice. -/
theorem constraintCompiler_coversReserves_holds : constraintCompiler_coversReserves :=
  fun P cs =>
    have h : ∀ c ∈ P.reserveCylinders, c ∈ (RecordShape.fields P).compile cs := fun c hc =>
      ((RecordShape.fields P).mem_compile_iff cs c).mpr (.inl hc)
    ⟨h, coversReserves_of_reserveCylinders fun c hc => List.mem_map.mpr ⟨c, h c hc, rfl⟩⟩

namespace RecordShape

/-- **On distinct coordinates, a constraint's cylinders hold exactly the records that violate it**
(support; ledger S0.pres; #58 record 7342327667, H8-15a, l. 7: "one cylinder for each locally
forbidden tuple …, fixing exactly J"): for a well-scoped constraint with no coordinate twice and a
record with an allowed value at every coordinate, some cylinder of the constraint holds the
record's value iff the constraint does not hold of the record.
- A cylinder that holds the value fixes the scope to a forbidden assignment `u`, which the record
  agrees with, leaf by leaf (`mem_cylinder_value_iff`), hence value by value, both being allowed
  values (`eq_of_combLeaf_eq`); so `u` is the record's tuple (`eq_map_of_mem_tuplesBelow`, which
  needs the coordinates distinct), and it is not listed.
- Conversely the record's tuple is an assignment (`map_mem_tuplesBelow`), forbidden when the
  constraint does not hold, and its cylinder holds the record's value. -/
theorem exists_mem_constraintCylinders_value_iff (S : RecordShape) {c : LocalConstraint}
    (hnd : c.scope.Nodup) (hsc : c.WellScoped S) {a : Nat → Nat}
    (ha : ∀ i, i < S.arity → a i < S.size i) :
    (∃ cyl ∈ S.constraintCylinders c, cyl.Mem (S.value a)) ↔ ¬ c.Holds a := by
  constructor
  · rintro ⟨cyl, hcyl, hm⟩ hholds
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hcyl
    obtain ⟨hu₁, hu₂⟩ := List.mem_filter.mp hu
    have hagree := (S.mem_cylinder_value_iff _ a).mp hm
    have hu' : u = c.scope.map a := eq_map_of_mem_tuplesBelow hnd hu₁ fun i k hik => by
      have hk : k < S.size i := lt_of_slotValue_of_mem_tuplesBelow hu₁ hik
      have hi : i < S.arity := S.lt_arity_of_lt_size hk
      exact (eq_of_combLeaf_eq hk (ha i hi) (hagree i hi k hik)).symm
    refine of_decide_eq_true hu₂ ?_
    rw [hu']
    exact hholds
  · intro hno
    refine ⟨S.cylinder (slotValue c.scope (c.scope.map a)), List.mem_map.mpr ⟨c.scope.map a,
      List.mem_filter.mpr ⟨map_mem_tuplesBelow fun i hi => ha i (hsc i hi), decide_eq_true hno⟩,
      rfl⟩, ?_⟩
    refine (S.mem_cylinder_value_iff _ a).mpr fun i _ k hik => ?_
    have h := slotValue_map a (mem_of_slotValue_eq_some hik)
    rw [Option.some.inj (hik.symm.trans h)]

/-- **What a record's value satisfies is read on the record** (support; ledger S0.pres; H8-15a,
l. 9): for well-scoped constraints, the value of a record satisfies the system iff the record has
an allowed value at every coordinate and every constraint holds of it. A record with allowed
values is determined, on the coordinates, by its value (`eq_of_value_eq`), and a well-scoped
constraint reads the coordinates only. -/
theorem satisfies_value_iff (S : RecordShape) {cs : List LocalConstraint}
    (hcs : ∀ c ∈ cs, c.WellScoped S) (a : Nat → Nat) :
    S.Satisfies cs (S.value a) ↔ (∀ i, i < S.arity → a i < S.size i) ∧ ∀ c ∈ cs, c.Holds a := by
  constructor
  · rintro ⟨b, hab, hb, hholds⟩
    have heq : ∀ i, i < S.arity → a i = b i := fun i hi => S.eq_of_value_eq hab hb hi
    refine ⟨fun i hi => by rw [heq i hi]; exact hb i hi, fun c hc => ?_⟩
    have hmap : c.scope.map a = c.scope.map b :=
      List.map_congr_left fun i hi => heq i (hcs c hc i hi)
    show c.scope.map a ∈ c.allowed
    rw [hmap]
    exact hholds c hc
  · rintro ⟨ha, hholds⟩
    exact ⟨a, rfl, ha, hholds⟩

end RecordShape

/-- **4. Exact admission, proved** (generated; ledger G1.rel, given S0.* and L.encoding; #58 record
7342327667, H8-15a, l. 9; the review of #513, point 7): `constraintCompiler_admitted_iff`.
- A value of the sort is a record's value (`RecordShape.exists_value_of_isValue`), and the guards
  cover it iff a compiled cylinder holds it (`RecordShape.familyCovers_compiled_iff`).
- No reserve cylinder holds it iff the record has an allowed value at every coordinate
  (`RecordShape.exists_mem_reserveCylinders_value_iff`).
- For such a record, no cylinder of a constraint holds it iff the aliased constraint holds
  (`RecordShape.exists_mem_constraintCylinders_value_iff`), iff the constraint as written does
  (`LocalConstraint.alias_holds_iff`). That a constraint holds is decided, not assumed.
- The second clause is `RecordShape.satisfies_value_iff`.

About the supplied family and its instance sets only: no test, no pole, and no axiom of choice. -/
theorem constraintCompiler_admitted_iff_holds : constraintCompiler_admitted_iff := by
  intro S cs hcs
  have hK : ∀ {a : Nat → Nat}, (∀ i, i < S.arity → a i < S.size i) → ∀ c ∈ cs,
      ((∃ cyl ∈ S.constraintCylinders c.alias, cyl.Mem (S.value a)) ↔ ¬ c.Holds a) :=
    fun ha c hc => (S.exists_mem_constraintCylinders_value_iff
      (nodup_distinctCoordinates c.scope)
      (fun i hi => hcs c hc i (mem_distinctCoordinates.mp hi)) ha).trans
        (not_congr (c.alias_holds_iff _))
  refine ⟨fun v => ⟨?_, ?_⟩, S.satisfies_value_iff hcs⟩
  · rintro ⟨hv, hno⟩
    obtain ⟨a, rfl⟩ := S.exists_value_of_isValue hv
    have hno' : ¬ ∃ c ∈ S.compile cs, c.Mem (S.value a) := fun h =>
      hno ((S.familyCovers_compiled_iff cs _).mpr h)
    have ha : ∀ i, i < S.arity → a i < S.size i := fun i hi => Nat.lt_of_not_le fun hle => by
      obtain ⟨c, hc, hm⟩ := (S.exists_mem_reserveCylinders_value_iff a).mpr ⟨i, hi, hle⟩
      exact hno' ⟨c, (S.mem_compile_iff cs c).mpr (.inl hc), hm⟩
    refine ⟨a, rfl, ha, fun c hc => ?_⟩
    refine Decidable.byContradiction (p := c.scope.map a ∈ c.allowed) fun hn => ?_
    obtain ⟨cyl, hcyl, hm⟩ := (hK ha c hc).mpr hn
    exact hno' ⟨cyl, List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨c, hc, hcyl⟩)), hm⟩
  · rintro ⟨a, rfl, ha, hholds⟩
    refine ⟨S.isValue_value a, fun hcov => ?_⟩
    obtain ⟨cyl, hcyl, hm⟩ := (S.familyCovers_compiled_iff cs _).mp hcov
    rcases List.mem_append.mp hcyl with h | h
    · obtain ⟨i, hi, hle⟩ := (S.exists_mem_reserveCylinders_value_iff a).mp ⟨cyl, h, hm⟩
      exact Nat.not_le_of_lt (ha i hi) hle
    · obtain ⟨c, hc, hcyl'⟩ := List.mem_flatMap.mp h
      exact (hK ha c hc).mp ⟨cyl, hcyl', hm⟩ (hholds c hc)

/-! ## 4. The classification, through #520 (H8-15a, ll. 9 and 11)

What the pole gives is #520's: `guardedBehaviour_members_iff_holds` and
`guardedBehaviour_classification_holds`, at the compiled family, which is well-sorted and covers
the reserved values. Exact admission then reads `GuardAdmitted` as `RecordShape.Satisfies`. At the
zero-coordinate product #520's classification has no instance: `CombProduct` has no such shape,
and `comb 0`, of the same sort, has its one value reserved. There the members are classified from
#520's raw-member theorem and IC4, the sort `1` having one value. -/

/-- **The classification at the unit type** (support; ledger G1.rel; #58 record 7342327667,
H8-15a, l. 7, "empty product is unit"; l. 11): at the type `1`, every member of a well-sorted
family's guarded behaviour is `≃_c` to the closed point of an admitted value. A member is `~E` to
a typed point whose instances are admitted (#520's `guardedBehaviour_members_iff_holds`); a term
of `1` has an instance (`exists_instanceSet_gen`), and only `⋆` (`eq_unitTerm_of_isValue_one`); so
the member is `≃_c` to that point (`equivC_of_erasedEquivalent`), and the point to the closed one
(`equivC_point_iff`). The argument of #520's classification, with "the type has one value" in
place of rigidity; no reserved leaf is involved. -/
theorem guardedBehaviour_classification_one {o : StableSite} {G : GuardFamily genSignature}
    (hws : WellSortedFamily genSignature .one G) {Φ : RawConstellation signature}
    (hΦ : guardedBehaviour .one o G Φ) :
    ∃ v, GuardAdmitted .one G v ∧
      EquivC (Location.single (S := genSignature) o .one) Φ (point o v) := by
  obtain ⟨hU, Γ, t, ht, hE, hadm⟩ :=
    ((guardedBehaviour_members_iff_holds .one o G hws).1 Φ).mp hΦ
  obtain ⟨v, hv⟩ := exists_instanceSet_gen Γ t
  have hvadm := hadm v hv
  refine ⟨v, hvadm, (equivC_of_erasedEquivalent hU.1 (typed_point ht) hE).trans ?_⟩
  refine (equivC_point_iff ht (isValue_iff_inT_none.mp hvadm.1)).mpr fun u => ?_
  have hiff : InstanceSet genSignature Γ t u ↔ u = v :=
    ⟨fun hu => by
      rw [eq_unitTerm_of_isValue_one (isValue_of_instanceSet ht hu),
        eq_unitTerm_of_isValue_one hvadm.1], fun hu => hu ▸ hv⟩
  exact hiff.trans (instanceSet_value_iff hvadm.1).symm

/-- **5. The classification, through #520, proved** (generated; ledger G1.rel, given S0.* and
L.encoding; #58 record 7342327667, H8-15a, ll. 9 and 11): `constraintCompiler_classification`.
The compiled guards are well-sorted (`constraintCompiler_wellFormed`), and exact admission
(`constraintCompiler_admitted_iff`) reads #520's `GuardAdmitted` as `RecordShape.Satisfies`.
- A satisfying value's closed point is a member: #520's `guardedBehaviour_closedPoint_iff`.
- Every member is `≃_c` to one: at a product of right combs, #520's
  `guardedBehaviour_classification_holds`, the family covering the reserved values
  (`constraintCompiler_coversReserves`); at the zero-coordinate product,
  `guardedBehaviour_classification_one`.
- Two satisfying values' closed points are `≃_c` iff the values are equal: IC4
  (`equivC_point_iff`).
- The biorthogonal and the existence of a member: #520's `guardedBehaviour_members_iff_holds`.

Nothing about the pole is proved here. It uses `Classical.choice`, as #520's theorems do. -/
theorem constraintCompiler_classification_holds : constraintCompiler_classification := by
  intro S cs hcs o
  have hws := S.wellSorted_guards cs
  have hadm := (constraintCompiler_admitted_iff_holds S cs hcs).1
  have hmem := guardedBehaviour_members_iff_holds S.sort o (S.guards cs) hws
  have h₁ : ∀ v, S.Satisfies cs v → guardedBehaviour S.sort o (S.guards cs) (point o v) :=
    fun v hv =>
      have h := (hadm v).mpr hv
      (guardedBehaviour_closedPoint_iff hws h.1).mpr h.2
  have h₃ : ∀ v v', S.Satisfies cs v → S.Satisfies cs v' →
      (EquivC (Location.single o S.sort) (point o v) (point o v') ↔ v = v') := by
    intro v v' hv hv'
    have hv₁ := ((hadm v).mpr hv).1
    have hv₂ := ((hadm v').mpr hv').1
    refine (equivC_point_iff (isValue_iff_inT_none.mp hv₁) (isValue_iff_inT_none.mp hv₂)).trans
      ⟨fun h => ?_, fun h u => ?_⟩
    · exact (instanceSet_value_iff hv₂).mp ((h v).mp ((instanceSet_value_iff hv₁).mpr rfl))
    · rw [h]
  have h₂ : ∀ Φ, guardedBehaviour S.sort o (S.guards cs) Φ →
      ∃ v, S.Satisfies cs v ∧ EquivC (Location.single o S.sort) Φ (point o v) := by
    intro Φ hΦ
    cases S with
    | unit =>
        obtain ⟨v, hv, hE⟩ := guardedBehaviour_classification_one hws hΦ
        exact ⟨v, (hadm v).mp hv, hE⟩
    | fields P =>
        obtain ⟨v, hv, hE⟩ := (guardedBehaviour_classification_holds P o _ hws
          (constraintCompiler_coversReserves_holds P cs).2).2.1 Φ hΦ
        exact ⟨v, (hadm v).mp hv, hE⟩
  refine ⟨h₁, h₂, h₃, fun Φ => ?_, ?_⟩
  · have he : (fun (_ : SortCtx genSignature) v => GuardAdmitted S.sort (S.guards cs) v) =
        fun _ v => S.Satisfies cs v := funext fun _ => funext fun v => propext (hadm v)
    have h := hmem.2.1 Φ
    rw [he] at h
    exact h
  · exact hmem.2.2.trans
      ⟨fun ⟨v, hv⟩ => ⟨v, (hadm v).mp hv⟩, fun ⟨v, hv⟩ => ⟨v, (hadm v).mpr hv⟩⟩

/-! ## 5. The size of the compiled family (H8-15a, l. 13)

One cylinder for each field and, for each constraint, one for each forbidden assignment of its
aliased form. The assignments of a scope are as many as the product of its fields' sizes, and the
forbidden ones are those that the relation does not list. Nothing is deduplicated, and no
minimality is claimed. -/

section Counting

/-- The pieces of a `flatMap` all of one length. -/
private theorem length_flatMap_const {α β : Type} (f : α → List β) (m : Nat) :
    ∀ l : List α, (∀ x ∈ l, (f x).length = m) → (l.flatMap f).length = l.length * m
  | [], _ => (Nat.zero_mul m).symm
  | x :: l, h => by
      rw [List.flatMap_cons, List.length_append, h x List.mem_cons_self,
        length_flatMap_const f m l fun y hy => h y (List.mem_cons_of_mem _ hy), List.length_cons,
        Nat.succ_mul, Nat.add_comm]

/-- A decidable property splits a list in two. -/
private theorem length_filter_not_add {α : Type} (p : α → Prop) [DecidablePred p] :
    ∀ l : List α, (l.filter fun x => decide (¬ p x)).length +
      (l.filter fun x => decide (p x)).length = l.length
  | [] => rfl
  | x :: l => by
      by_cases hx : p x
      · rw [List.filter_cons_of_neg (p := fun x => decide (¬ p x))
            (fun h => of_decide_eq_true h hx),
          List.filter_cons_of_pos (p := fun x => decide (p x)) (decide_eq_true hx),
          List.length_cons, List.length_cons, ← Nat.add_assoc, length_filter_not_add p l]
      · rw [List.filter_cons_of_pos (p := fun x => decide (¬ p x)) (decide_eq_true hx),
          List.filter_cons_of_neg (p := fun x => decide (p x))
            (fun h => hx (of_decide_eq_true h)),
          List.length_cons, List.length_cons, Nat.add_right_comm, length_filter_not_add p l]

/-- Without one of its elements, a list with no repetition is one shorter. -/
private theorem length_filter_ne_add_one {α : Type} [DecidableEq α] {x : α} :
    ∀ {R : List α}, R.Nodup → x ∈ R → (R.filter fun y => decide (y ≠ x)).length + 1 = R.length
  | y :: R, hR, hx => by
      have hR' := List.nodup_cons.mp hR
      by_cases hyx : y = x
      · have hf : (R.filter fun z => decide (z ≠ x)) = R :=
          List.filter_eq_self.mpr fun z hz => decide_eq_true fun (e : z = x) =>
            hR'.1 (hyx ▸ e ▸ hz)
        rw [List.filter_cons_of_neg (p := fun z => decide (z ≠ x))
          (fun h => of_decide_eq_true h hyx), hf, List.length_cons]
      · rw [List.filter_cons_of_pos (p := fun z => decide (z ≠ x)) (decide_eq_true hyx),
          List.length_cons, List.length_cons,
          length_filter_ne_add_one hR'.2 ((List.mem_cons.mp hx).resolve_left fun e => hyx e.symm)]

/-- In a list with no repetition, the elements that a list with no repetition lists, all of them
in the first, are as many as the second's. -/
private theorem length_filter_mem_of_nodup {α : Type} [DecidableEq α] :
    ∀ {L R : List α}, L.Nodup → R.Nodup → (∀ t ∈ R, t ∈ L) →
      (L.filter fun u => decide (u ∈ R)).length = R.length
  | [], R, _, _, hsub => by
      rw [eq_nil_of_forall_not_mem fun t ht => List.not_mem_nil (hsub t ht)]
      rfl
  | x :: L, R, hL, hR, hsub => by
      have hL' := List.nodup_cons.mp hL
      by_cases hx : x ∈ R
      · have hsub' : ∀ t ∈ R.filter (fun y => decide (y ≠ x)), t ∈ L := fun t ht => by
          obtain ⟨ht₁, ht₂⟩ := List.mem_filter.mp ht
          exact (List.mem_cons.mp (hsub t ht₁)).resolve_left (of_decide_eq_true ht₂)
        have hcongr : (L.filter fun u => decide (u ∈ R)) =
            L.filter fun u => decide (u ∈ R.filter fun y => decide (y ≠ x)) :=
          List.filter_congr fun u hu => by
            have hne : u ≠ x := fun e => hL'.1 (e ▸ hu)
            by_cases huR : u ∈ R
            · rw [decide_eq_true huR, decide_eq_true (List.mem_filter.mpr
                ⟨huR, decide_eq_true hne⟩)]
            · rw [decide_eq_false huR, decide_eq_false fun h => huR (List.mem_filter.mp h).1]
        rw [List.filter_cons_of_pos (p := fun u => decide (u ∈ R)) (decide_eq_true hx),
          List.length_cons, hcongr,
          length_filter_mem_of_nodup hL'.2 (List.Pairwise.filter _ hR) hsub',
          length_filter_ne_add_one hR hx]
      · rw [List.filter_cons_of_neg (p := fun u => decide (u ∈ R))
          (fun h => hx (of_decide_eq_true h))]
        exact length_filter_mem_of_nodup hL'.2 hR fun t ht =>
          (List.mem_cons.mp (hsub t ht)).resolve_left fun e => hx (e ▸ ht)

/-- Prefixing one index to the tuples of a list with no repetition gives no repetition. -/
private theorem nodup_map_cons (k : Nat) : ∀ {L : List (List Nat)}, L.Nodup →
    (L.map (k :: ·)).Nodup
  | [], _ => List.nodup_nil
  | x :: L, h => by
      have h' := List.nodup_cons.mp h
      refine List.nodup_cons.mpr ⟨fun hmem => ?_, nodup_map_cons k h'.2⟩
      obtain ⟨y, hy, e⟩ := List.mem_map.mp hmem
      exact h'.1 ((List.cons.inj e).2 ▸ hy)

/-- **The number of the tuples below a list of bounds is the bounds' product** (support; ledger
L.encoding; H8-15a, l. 13, `∏_{i∈J_q}|A_i|`). -/
theorem length_tuplesBelow : ∀ ns : List Nat, (tuplesBelow ns).length = ns.foldr (· * ·) 1
  | [] => rfl
  | n :: ns => by
      show ((List.range n).flatMap fun k => (tuplesBelow ns).map (k :: ·)).length =
        n * ns.foldr (· * ·) 1
      rw [length_flatMap_const _ (tuplesBelow ns).length _ fun k _ => List.length_map _,
        List.length_range, length_tuplesBelow ns]

/-- **The tuples below a list of bounds are listed once each** (support; ledger L.encoding;
H8-15a, l. 13): distinct first indices give distinct tuples, and so do distinct tails. The
library's lemma on `List.range` is not used. -/
theorem nodup_tuplesBelow : ∀ ns : List Nat, (tuplesBelow ns).Nodup
  | [] => List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩
  | n :: ns => by
      have hstep : ∀ m : Nat,
          ((List.range m).flatMap fun k => (tuplesBelow ns).map (k :: ·)).Nodup := by
        intro m
        induction m with
        | zero => exact List.nodup_nil
        | succ m ih =>
            rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
            refine List.nodup_append.mpr ⟨ih, nodup_map_cons m (nodup_tuplesBelow ns), ?_⟩
            intro u hu w hw e
            obtain ⟨k, hk, hu'⟩ := List.mem_flatMap.mp hu
            obtain ⟨u', -, rfl⟩ := List.mem_map.mp hu'
            obtain ⟨w', -, rfl⟩ := List.mem_map.mp hw
            have hkm : k < m := List.mem_range.mp hk
            rw [(List.cons.inj e).1] at hkm
            exact Nat.lt_irrefl m hkm
      exact hstep n

end Counting

/-- **6a. The size of the compiled family, proved** (generated; ledger G1.rel, given S0.* and
L.encoding; #58 record 7342327667, H8-15a, l. 13): `constraintCompiler_size`. The reserve
cylinders are as many as the fields (`RecordShape.reserveCylinders_length`), and each constraint
gives one cylinder for each forbidden assignment of its aliased form; a list is split by a
decidable property, and the assignments of a scope are as many as the product of its fields'
sizes (`length_tuplesBelow`). No minimality is claimed, and no axiom of choice is used. -/
theorem constraintCompiler_size_holds : constraintCompiler_size := fun S cs =>
  ⟨by
    show (S.reserveCylinders ++ cs.flatMap fun c => S.constraintCylinders c.alias).length = _
    have h : (cs.map fun c => (S.constraintCylinders c.alias).length) =
        cs.map fun c => (S.forbidden c.alias).length :=
      List.map_congr_left fun c _ => List.length_map _
    rw [List.length_append, S.reserveCylinders_length, List.length_flatMap, h], fun c => by
    show ((S.assignments c.scope).filter fun u => decide (u ∉ c.allowed)).length + _ = _
    rw [length_filter_not_add (fun u => u ∈ c.allowed)]
    exact length_tuplesBelow _⟩

/-- **6b. The size, for a relation listed without repetition, proved** (generated; ledger G1.rel,
given S0.* and L.encoding; H8-15a, l. 13, `∏_{i∈J_q}|A_i| − |R_q|`):
`constraintCompiler_size_listed`. The assignments of a scope are listed once each
(`nodup_tuplesBelow`), so those that a list without repetition names, all of them assignments,
are as many as the list is long. No axiom of choice. -/
theorem constraintCompiler_size_listed_holds : constraintCompiler_size_listed :=
  fun S c hnd hsub => by
    have h := (constraintCompiler_size_holds S []).2 c
    have hcount := length_filter_mem_of_nodup (L := S.assignments c.scope)
      (nodup_tuplesBelow _) hnd hsub
    rw [← hcount]
    refine Eq.trans ?_ h
    exact congrArg (fun n => (S.forbidden c).length + n)
      (congrArg List.length (List.filter_congr fun _ _ => decide_eq_decide.mpr Iff.rfl))

/-! ## 6. Aliasing (H8-15a, l. 13) -/

/-- **7. Aliasing, proved** (generated; ledger G1.rel, given S0.* and L.encoding; #58 record
7342327667, H8-15a, l. 13): `constraintCompiler_aliasing`. The aliased scope is the distinct
coordinates (`nodup_distinctCoordinates`, `mem_distinctCoordinates`,
`distinctCoordinates_of_nodup`); the aliased constraint holds of the same records
(`LocalConstraint.alias_holds_iff`) and is its own aliased form (`LocalConstraint.alias_alias`);
so compiling the aliased constraints is compiling the constraints, as lists
(`RecordShape.compile_map_alias`). No axiom of choice. -/
theorem constraintCompiler_aliasing_holds : constraintCompiler_aliasing := fun c =>
  ⟨nodup_distinctCoordinates c.scope, fun _ => mem_distinctCoordinates,
    distinctCoordinates_of_nodup, c.alias_holds_iff, c.alias_alias,
    fun S cs => (S.compile_map_alias cs).symm⟩

/-! ## 7. The edge cases -/

/-- **The cylinders of a constraint on the empty scope** (support; ledger S0.pres; #58 record
7342327667, H8-15a, l. 7: "Empty scope with false constraint generates the all-wildcard guard"):
none when its relation lists the empty tuple, and the all-wildcard cylinder alone when it does
not. The empty scope has one assignment, the empty one, whose partial record is defined nowhere
(`RecordShape.cylinder_eq_wildCylinder`). -/
theorem RecordShape.constraintCylinders_of_scope_nil (S : RecordShape) {c : LocalConstraint}
    (hs : c.scope = []) :
    S.constraintCylinders c = if [] ∈ c.allowed then [] else [S.wildCylinder] := by
  show ((S.assignments c.scope).filter fun u => decide (u ∉ c.allowed)).map
    (fun u => S.cylinder (slotValue c.scope u)) = _
  rw [hs]
  show (([[]] : List (List Nat)).filter fun u => decide (u ∉ c.allowed)).map
    (fun u => S.cylinder (slotValue [] u)) = _
  by_cases h : [] ∈ c.allowed
  · rw [ite_eq_left h, List.filter_cons_of_neg (p := fun u => decide (u ∉ c.allowed))
      (fun hd => of_decide_eq_true hd h)]
    rfl
  · rw [ite_eq_right h, List.filter_cons_of_pos (p := fun u => decide (u ∉ c.allowed))
      (decide_eq_true h)]
    show [S.cylinder (slotValue [] [])] = [S.wildCylinder]
    rw [S.cylinder_eq_wildCylinder (σ := slotValue [] []) fun _ _ => rfl]

/-- **8a. An empty allowed relation, proved** (generated; ledger G1.rel, given S0.* and L.encoding;
the review of #520, item 5): `constraintCompiler_emptyRelation`. The aliased relation is empty
too, so every assignment is forbidden; no record satisfies the system, so nothing is admitted
(`constraintCompiler_admitted_iff`) and the behaviour has no member
(`constraintCompiler_classification`, its existence clause, which is #520's). -/
theorem constraintCompiler_emptyRelation_holds : constraintCompiler_emptyRelation := by
  intro S cs c hcs hc hempty
  have hnone : ∀ v, ¬ S.Satisfies cs v := fun v ⟨a, _, _, hholds⟩ => by
    have h : c.scope.map a ∈ c.allowed := hholds c hc
    rw [hempty] at h
    exact List.not_mem_nil h
  refine ⟨?_, fun v hv => hnone v (((constraintCompiler_admitted_iff_holds S cs hcs).1 v).mp hv),
    fun o Φ hΦ => ?_⟩
  · have halias : c.alias.allowed = [] := by
      show ((c.allowed.filter fun t =>
        decide (c.scope.map (slotValue c.scope t) = t.map some)).map fun t =>
          (distinctCoordinates c.scope).map fun i => (slotValue c.scope t i).getD 0) = []
      rw [hempty]
      rfl
    show (S.assignments c.alias.scope).filter (fun u => decide (u ∉ c.alias.allowed)) = _
    rw [halias]
    exact List.filter_eq_self.mpr fun u _ => decide_eq_true List.not_mem_nil
  · obtain ⟨v, hv⟩ :=
      ((constraintCompiler_classification_holds S cs hcs o).2.2.2.2).mp ⟨Φ, hΦ⟩
    exact hnone v hv

/-- **8b. A field with no allowed value, proved** (generated; ledger G1.rel, given S0.* and
L.encoding; H8-15a, l. 7): `constraintCompiler_emptyField`. Every record's index at that field is
at or beyond its size, `0`, so the field's reserve cylinder holds every value
(`RecordShape.exists_mem_reserveCylinders_value_iff`): nothing is admitted, whatever the
constraints, and by #520's existence clause (`guardedBehaviour_members_iff_holds`) the behaviour
has no member. -/
theorem constraintCompiler_emptyField_holds : constraintCompiler_emptyField := by
  intro S cs i hi hsize
  have hnone : ∀ v, ¬ GuardAdmitted S.sort (S.guards cs) v := by
    rintro v ⟨hv, hno⟩
    obtain ⟨a, rfl⟩ := S.exists_value_of_isValue hv
    obtain ⟨c, hc, hm⟩ := (S.exists_mem_reserveCylinders_value_iff a).mpr
      ⟨i, hi, by rw [hsize]; exact Nat.zero_le _⟩
    exact hno ((S.familyCovers_compiled_iff cs _).mpr
      ⟨c, (S.mem_compile_iff cs c).mpr (.inl hc), hm⟩)
  refine ⟨hnone, fun o Φ hΦ => ?_⟩
  obtain ⟨v, hv⟩ := ((guardedBehaviour_members_iff_holds S.sort o (S.guards cs)
    (S.wellSorted_guards cs)).2.2).mp ⟨Φ, hΦ⟩
  exact hnone v hv

/-- **8c. The zero-coordinate product, unconstrained, proved** (generated; ledger G1.rel, given
S0.* and L.encoding; H8-15a, l. 7; the review of #513, point 5):
`constraintCompiler_zeroCoordinates`. The compiled family is empty by computation; the one record
value is `⋆`, which satisfies the empty system; and the one class is
`constraintCompiler_classification` at the zero-coordinate product. -/
theorem constraintCompiler_zeroCoordinates_holds : constraintCompiler_zeroCoordinates := by
  have hcs : ∀ c ∈ ([] : List LocalConstraint), c.WellScoped RecordShape.unit :=
    fun c hc => absurd hc List.not_mem_nil
  have hsat : ∀ v, RecordShape.unit.Satisfies [] v ↔ v = unitTerm := fun v =>
    ⟨fun ⟨_, hv, _, _⟩ => hv, fun hv => ⟨fun _ => 0, hv,
      fun i hi => absurd hi (Nat.not_lt_zero i), fun c hc => absurd hc List.not_mem_nil⟩⟩
  have hadm := (constraintCompiler_admitted_iff_holds RecordShape.unit [] hcs).1
  refine ⟨rfl, fun v => (hadm v).trans (hsat v), fun o => ?_⟩
  obtain ⟨h₁, h₂, -⟩ := constraintCompiler_classification_holds RecordShape.unit [] hcs o
  refine ⟨h₁ unitTerm ((hsat _).mpr rfl), fun Φ hΦ => ?_⟩
  obtain ⟨v, hv, hE⟩ := h₂ Φ hΦ
  rw [(hsat v).mp hv] at hE
  exact hE

/-- **8d. The zero-coordinate product, with a false constraint, proved** (generated; ledger
G1.rel, given S0.* and L.encoding; H8-15a, l. 7; the review of #513, point 5):
`constraintCompiler_zeroCoordinates_false`. The false constraint's family is the one variable of
sort `1`, by computation. A well-scoped constraint on the zero-coordinate product has the empty
scope, so it holds of a record iff it lists the empty tuple; one that does not is satisfied by
nothing. -/
theorem constraintCompiler_zeroCoordinates_false_holds :
    constraintCompiler_zeroCoordinates_false := by
  refine ⟨rfl, fun cs c hcs hc hfalse => ?_⟩
  have hnone : ∀ v, ¬ RecordShape.unit.Satisfies cs v := fun v ⟨a, _, _, hholds⟩ => by
    have hscope : c.scope = [] :=
      eq_nil_of_forall_not_mem fun i hi => Nat.not_lt_zero i (hcs c hc i hi)
    have h : c.scope.map a ∈ c.allowed := hholds c hc
    rw [hscope] at h
    exact hfalse h
  refine ⟨fun v hv => hnone v (((constraintCompiler_admitted_iff_holds _ cs hcs).1 v).mp hv),
    fun o Φ hΦ => ?_⟩
  obtain ⟨v, hv⟩ := ((constraintCompiler_classification_holds _ cs hcs o).2.2.2.2).mp ⟨Φ, hΦ⟩
  exact hnone v hv

/-- **8e. A constraint on the empty scope, proved** (generated; ledger G1.rel, given S0.* and
L.encoding; H8-15a, l. 7; the review of #520, item 5): `constraintCompiler_emptyScope`. The
aliased constraint is on the empty scope too, and lists the empty tuple iff the constraint does
(`LocalConstraint.alias_holds_iff`); its cylinders are none or the all-wildcard cylinder
(`RecordShape.constraintCylinders_of_scope_nil`), appended to the family
(`RecordShape.compile_append`). The all-wildcard cylinder's values are the values of the sort
(`RecordShape.mem_wildCylinder_iff`). No axiom of choice. -/
theorem constraintCompiler_emptyScope_holds : constraintCompiler_emptyScope := by
  intro S cs c hscope
  have hs : c.alias.scope = [] := by
    show distinctCoordinates c.scope = []
    rw [hscope]
    rfl
  have hmem : [] ∈ c.alias.allowed ↔ [] ∈ c.allowed := by
    have h₁ : c.alias.Holds (fun _ => 0) ↔ [] ∈ c.alias.allowed := by
      show c.alias.scope.map _ ∈ _ ↔ _
      rw [hs]
      exact Iff.rfl
    have h₂ : c.Holds (fun _ => 0) ↔ [] ∈ c.allowed := by
      show c.scope.map _ ∈ _ ↔ _
      rw [hscope]
      exact Iff.rfl
    exact h₁.symm.trans ((c.alias_holds_iff _).trans h₂)
  have hcyl := S.constraintCylinders_of_scope_nil hs
  refine ⟨fun h => ?_, fun h => ?_, S.wildCylinder_wellFormed, S.wildCylinder_sort,
    fun v => S.mem_wildCylinder_iff⟩
  · rw [S.compile_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, hcyl,
      ite_eq_left (hmem.mpr h), List.append_nil]
  · rw [S.compile_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, hcyl,
      ite_eq_right fun h' => h (hmem.mp h')]

/-! ## 8. Restriction in place (the review of #520, item 5)

The unary constraint `keep i K` is its own aliased form, and its cylinders fix the coordinate `i`
to each allowed value that `K` does not list. So keeping some of a field's allowed values appends
those cylinders: an equality of lists. -/

/-- A `flatMap` of singletons is a `map`. -/
private theorem flatMap_singleton_eq_map {α β : Type} (f : α → β) :
    ∀ l : List α, (l.flatMap fun x => [f x]) = l.map f
  | [] => rfl
  | x :: l => by
      rw [List.flatMap_cons, flatMap_singleton_eq_map f l]
      rfl

/-- **The aliased form of the unary constraint `keep i K` is itself** (support; ledger
L.encoding): one slot, and tuples with one value (`LocalConstraint.alias_eq_self`). -/
theorem LocalConstraint.alias_keep (i : Nat) (K : List Nat) :
    (LocalConstraint.keep i K).alias = LocalConstraint.keep i K :=
  LocalConstraint.alias_eq_self (List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩)
    fun _ hs =>
      let ⟨k, _, hk⟩ := List.mem_map.mp hs
      ⟨fun _ => k, hk.symm⟩

/-- **The cylinders of the unary constraint `keep i K`** (support; ledger S0.pres): one for each
allowed value of the field `i` that `K` does not list, in increasing order, which fixes the
coordinate `i` to it. -/
theorem RecordShape.constraintCylinders_keep (S : RecordShape) (i : Nat) (K : List Nat) :
    S.constraintCylinders (LocalConstraint.keep i K) =
      ((List.range (S.size i)).filter fun k => decide (k ∉ K)).map
        (fun k => S.cylinder (slotValue [i] [k])) := by
  have htuples : tuplesBelow [S.size i] = (List.range (S.size i)).map fun k => [k] :=
    flatMap_singleton_eq_map (fun k => [k]) (List.range (S.size i))
  have hfilter : ((List.range (S.size i)).filter
      ((fun u => decide (u ∉ K.map fun k => [k])) ∘ fun k => [k])) =
        (List.range (S.size i)).filter fun k => decide (k ∉ K) :=
    List.filter_congr fun k _ => decide_eq_decide.mpr (not_congr
      ⟨fun h =>
        let ⟨k', hk', e⟩ := List.mem_map.mp h
        (List.cons.inj e).1 ▸ hk', fun h => List.mem_map.mpr ⟨k, h, rfl⟩⟩)
  show ((tuplesBelow [S.size i]).filter fun u => decide (u ∉ K.map fun k => [k])).map
    (fun u => S.cylinder (slotValue [i] u)) = _
  rw [htuples, List.filter_map, hfilter, List.map_map]
  rfl

/-- **9a. Restriction in place, proved** (generated; ledger G1.rel, given S0.* and L.encoding; the
review of #520, item 5): `constraintCompiler_keep`.
- *The family, as lists*: compiling appends the new constraint's cylinders
  (`RecordShape.compile_append`); `keep i K` is its own aliased form
  (`LocalConstraint.alias_keep`), and its cylinders are those of the discarded values
  (`RecordShape.constraintCylinders_keep`).
- *The admitted values*: the unary constraint holds of a record iff the record's value at `i` is
  listed, and a satisfying record is determined at the coordinate by its value
  (`RecordShape.eq_of_value_eq`).

No axiom of choice. -/
theorem constraintCompiler_keep_holds : constraintCompiler_keep := by
  intro S cs i K
  refine ⟨?_, fun hi a => ?_⟩
  · rw [S.compile_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      LocalConstraint.alias_keep, S.constraintCylinders_keep]
  · constructor
    · rintro ⟨b, hab, hb, hholds⟩
      have hkeep : [b i] ∈ K.map fun k => [k] :=
        hholds _ (List.mem_append.mpr (.inr (List.mem_singleton.mpr rfl)))
      obtain ⟨k, hk, hkb⟩ := List.mem_map.mp hkeep
      have hbi : b i ∈ K := (List.cons.inj hkb).1 ▸ hk
      refine ⟨⟨b, hab, hb, fun c hc => hholds c (List.mem_append.mpr (.inl hc))⟩, ?_⟩
      rw [S.eq_of_value_eq hab hb hi]
      exact hbi
    · rintro ⟨⟨b, hab, hb, hholds⟩, hai⟩
      refine ⟨b, hab, hb, fun c hc => ?_⟩
      rcases List.mem_append.mp hc with h | h
      · exact hholds c h
      · rw [List.mem_singleton.mp h]
        show [b i] ∈ K.map fun k => [k]
        rw [← S.eq_of_value_eq hab hb hi]
        exact List.mem_map.mpr ⟨a i, hai, rfl⟩

/-! ## 9. Substitution along a map of records, and the fibre (H8-15c, l. 31)

A pulled-back constraint holds of a record iff the constraint holds of the record read through
the map: a tuple is pulled back to the record's tuple on the pulled-back scope iff it is the
tuple of the record read through the map, constants included. A map of records sends records with
allowed values to records with allowed values. Exact admission, at both shapes, then gives the
exact preimage of the admitted values; no cylinder is pulled back, and no list is compared. -/

section Pullback

variable {ρ : Nat → FieldSource}

/-- **Reading a coordinate** (support; ledger L.encoding). -/
theorem readThrough_coord {j i : Nat} (a : Nat → Nat) (h : ρ j = .coord i) :
    readThrough ρ a j = a i := by
  show (match ρ j with
    | .coord i => a i
    | .const k => k) = a i
  rw [h]

/-- **Reading a constant** (support; ledger L.encoding). -/
theorem readThrough_const {j k : Nat} (a : Nat → Nat) (h : ρ j = .const k) :
    readThrough ρ a j = k := by
  show (match ρ j with
    | .coord i => a i
    | .const k => k) = k
  rw [h]

/-- **The pulled-back scope at a slot that reads a coordinate** (support; ledger L.encoding). -/
theorem pullScope_cons_coord {j i : Nat} (J : List Nat) (h : ρ j = .coord i) :
    pullScope ρ (j :: J) = i :: pullScope ρ J := by
  show (match ρ j with
    | .coord i => i :: pullScope ρ J
    | .const _ => pullScope ρ J) = _
  rw [h]

/-- **The pulled-back scope at a slot that reads a constant** (support; ledger L.encoding). -/
theorem pullScope_cons_const {j k : Nat} (J : List Nat) (h : ρ j = .const k) :
    pullScope ρ (j :: J) = pullScope ρ J := by
  show (match ρ j with
    | .coord i => i :: pullScope ρ J
    | .const _ => pullScope ρ J) = _
  rw [h]

/-- **A pulled-back tuple at a slot that reads a coordinate** (support; ledger L.encoding). -/
theorem pullTuple_cons_coord {j i : Nat} (J : List Nat) (x : Nat) (t : List Nat)
    (h : ρ j = .coord i) : pullTuple ρ (j :: J) (x :: t) = (pullTuple ρ J t).map (x :: ·) := by
  show (match ρ j with
    | .coord _ => (pullTuple ρ J t).map (x :: ·)
    | .const k => if x = k then pullTuple ρ J t else none) = _
  rw [h]

/-- **A pulled-back tuple at a slot that reads a constant** (support; ledger L.encoding). -/
theorem pullTuple_cons_const {j k : Nat} (J : List Nat) (x : Nat) (t : List Nat)
    (h : ρ j = .const k) :
    pullTuple ρ (j :: J) (x :: t) = if x = k then pullTuple ρ J t else none := by
  show (match ρ j with
    | .coord _ => (pullTuple ρ J t).map (x :: ·)
    | .const k => if x = k then pullTuple ρ J t else none) = _
  rw [h]

/-- **The coordinates of a pulled-back scope are read by the scope's slots** (support; ledger
L.encoding). -/
theorem mem_pullScope : ∀ {J : List Nat} {i : Nat},
    i ∈ pullScope ρ J → ∃ j ∈ J, ρ j = .coord i
  | [], _, h => absurd h List.not_mem_nil
  | j :: J, i, h => by
      cases hρ : ρ j with
      | coord i' =>
          rw [pullScope_cons_coord J hρ] at h
          rcases List.mem_cons.mp h with rfl | h'
          · exact ⟨j, List.mem_cons_self, hρ⟩
          · obtain ⟨j', hj', hρ'⟩ := mem_pullScope h'
            exact ⟨j', List.mem_cons_of_mem _ hj', hρ'⟩
      | const k =>
          rw [pullScope_cons_const J hρ] at h
          obtain ⟨j', hj', hρ'⟩ := mem_pullScope h
          exact ⟨j', List.mem_cons_of_mem _ hj', hρ'⟩

/-- **A tuple is pulled back to a record's tuple iff it is the tuple of the record read through
the map** (support; ledger L.encoding; #58 record 7342327667, H8-15c, l. 31: "incompatible
assignments to … constants yield empty preimage"): slot by slot, a slot that reads a coordinate
holds the record's value there, and one that reads a constant holds the constant. -/
theorem pullTuple_eq_some_map_iff (ρ : Nat → FieldSource) (a : Nat → Nat) :
    ∀ J t : List Nat,
      pullTuple ρ J t = some ((pullScope ρ J).map a) ↔ t = J.map (readThrough ρ a)
  | [], [] => ⟨fun _ => rfl, fun _ => rfl⟩
  | [], _ :: _ => ⟨fun h => (nomatch h), fun h => (nomatch h)⟩
  | _ :: _, [] => ⟨fun h => (nomatch h), fun h => (nomatch h)⟩
  | j :: J, x :: t => by
      show _ ↔ x :: t = readThrough ρ a j :: J.map (readThrough ρ a)
      cases hρ : ρ j with
      | coord i =>
          rw [pullTuple_cons_coord J x t hρ, pullScope_cons_coord J hρ, readThrough_coord a hρ,
            Option.map_eq_some_iff]
          constructor
          · rintro ⟨s, hs, he⟩
            obtain ⟨rfl, rfl⟩ := List.cons.inj he
            rw [(pullTuple_eq_some_map_iff ρ a J t).mp hs]
          · intro h
            obtain ⟨rfl, rfl⟩ := List.cons.inj h
            exact ⟨_, (pullTuple_eq_some_map_iff ρ a J _).mpr rfl, rfl⟩
      | const k =>
          rw [pullTuple_cons_const J x t hρ, pullScope_cons_const J hρ, readThrough_const a hρ]
          by_cases hx : x = k
          · rw [ite_eq_left hx, pullTuple_eq_some_map_iff ρ a J t, hx]
            exact ⟨fun h => by rw [h], fun h => (List.cons.inj h).2⟩
          · rw [ite_eq_right hx]
            exact ⟨fun h => (nomatch h), fun h => absurd (List.cons.inj h).1 hx⟩

/-- **A pulled-back constraint holds of a record iff the constraint holds of the record read
through the map** (support; ledger L.encoding; H8-15c, l. 31, "exact preimage at the level of
closed codes"): `pullTuple_eq_some_map_iff`, on the listed tuples. No hypothesis on the map. -/
theorem LocalConstraint.pull_holds_iff (ρ : Nat → FieldSource) (c : LocalConstraint)
    (a : Nat → Nat) : (c.pull ρ).Holds a ↔ c.Holds (readThrough ρ a) := by
  show (pullScope ρ c.scope).map a ∈ c.allowed.filterMap (pullTuple ρ c.scope) ↔
    c.scope.map (readThrough ρ a) ∈ c.allowed
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨t, ht, hpull⟩
    rw [← (pullTuple_eq_some_map_iff ρ a c.scope t).mp hpull]
    exact ht
  · intro h
    exact ⟨_, h, (pullTuple_eq_some_map_iff ρ a c.scope _).mpr rfl⟩

/-- **Along a map of records, a well-scoped constraint is pulled back to a well-scoped one**
(support; ledger L.encoding; H8-15c, l. 31). -/
theorem LocalConstraint.pull_wellScoped {S T : RecordShape} (hρ : T.ReadsFrom S ρ)
    {c : LocalConstraint} (hc : c.WellScoped T) : (c.pull ρ).WellScoped S := by
  intro i hi
  obtain ⟨j, hj, hji⟩ := mem_pullScope hi
  have h := hρ j (hc j hj)
  rw [hji] at h
  exact (show i < S.arity ∧ S.size i ≤ T.size j from h).1

/-- **Read through a map of records, a record with allowed values has allowed values** (support;
ledger L.encoding; H8-15c, l. 31): a coordinate that reads a field with at most as many allowed
values, or an allowed constant. -/
theorem RecordShape.ReadsFrom.allowed {S T : RecordShape} (hρ : T.ReadsFrom S ρ)
    {a : Nat → Nat} (ha : ∀ i, i < S.arity → a i < S.size i) :
    ∀ j, j < T.arity → readThrough ρ a j < T.size j := by
  intro j hj
  have h := hρ j hj
  cases hρj : ρ j with
  | coord i =>
      rw [hρj] at h
      have h' : i < S.arity ∧ S.size i ≤ T.size j := h
      rw [readThrough_coord a hρj]
      exact Nat.lt_of_lt_of_le (ha i h'.1) h'.2
  | const k =>
      rw [hρj] at h
      rw [readThrough_const a hρj]
      exact h

end Pullback

/-- **10a. Substitution: the admitted values, proved** (generated; ledger G1.rel, given S0.* and
L.encoding; #58 record 7342327667, H8-15c, l. 31): `constraintCompiler_substitution`. A
pulled-back constraint is well-scoped (`LocalConstraint.pull_wellScoped`) and holds of a record
iff the constraint holds of the record read through the map (`LocalConstraint.pull_holds_iff`);
read through the map, a record with allowed values has allowed values
(`RecordShape.ReadsFrom.allowed`); and exact admission, at both shapes
(`constraintCompiler_admitted_iff`), turns this into the exact preimage of the admitted values.
The discarding and the merging that H8-15c describes on cylinders are done by aliasing, inside
exact admission; no cylinder is pulled back here. No axiom of choice. -/
theorem constraintCompiler_substitution_holds : constraintCompiler_substitution := by
  intro S T ρ ds hρ hds
  have hpulled : ∀ c ∈ ds.map (LocalConstraint.pull ρ), c.WellScoped S := fun c hc => by
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
    exact LocalConstraint.pull_wellScoped hρ (hds d hd)
  refine ⟨fun d hd => ⟨LocalConstraint.pull_wellScoped hρ (hds d hd), d.pull_holds_iff ρ⟩,
    fun a => ?_⟩
  have hS := constraintCompiler_admitted_iff_holds S _ hpulled
  have hT := constraintCompiler_admitted_iff_holds T ds hds
  refine ((hS.1 _).trans (hS.2 a)).trans
    (Iff.trans ?_ (and_congr_right fun _ => ((hT.1 _).trans (hT.2 _)).symm))
  constructor
  · rintro ⟨ha, hholds⟩
    exact ⟨ha, hρ.allowed ha, fun d hd =>
      (d.pull_holds_iff ρ a).mp (hholds _ (List.mem_map.mpr ⟨d, hd, rfl⟩))⟩
  · rintro ⟨ha, -, hholds⟩
    refine ⟨ha, fun c hc => ?_⟩
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
    exact (d.pull_holds_iff ρ a).mpr (hholds d hd)

/-- **10b. Substitution: the two guarded behaviours, proved** (generated; ledger G1.rel, given
S0.* and L.encoding; H8-15c, l. 31): `constraintCompiler_substitution_behaviours`. A closed point
is a member iff no guard covers its value (#520's `guardedBehaviour_closedPoint_iff`), at both
shapes, so the first clause is the preimage of the admitted values
(`constraintCompiler_substitution`). A member of the pulled-back behaviour is `≃_c` to the closed
point of a satisfying record (`constraintCompiler_classification`), to which the first clause
applies. What the pole gives is #520's; it uses `Classical.choice`, as #520's theorems do. -/
theorem constraintCompiler_substitution_behaviours_holds :
    constraintCompiler_substitution_behaviours := by
  intro S T ρ ds hρ hds o o'
  have hpulled : ∀ c ∈ ds.map (LocalConstraint.pull ρ), c.WellScoped S := fun c hc => by
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
    exact LocalConstraint.pull_wellScoped hρ (hds d hd)
  have hsub := (constraintCompiler_substitution_holds S T ρ ds hρ hds).2
  have hpoint : ∀ a : Nat → Nat,
      guardedBehaviour S.sort o (S.guards (ds.map (LocalConstraint.pull ρ)))
          (point o (S.value a)) ↔
        (∀ i, i < S.arity → a i < S.size i) ∧
          guardedBehaviour T.sort o' (T.guards ds) (point o' (T.value (readThrough ρ a))) := by
    intro a
    have h₁ := guardedBehaviour_closedPoint_iff (o := o)
      (S.wellSorted_guards (ds.map (LocalConstraint.pull ρ))) (S.isValue_value a)
    have h₂ := guardedBehaviour_closedPoint_iff (o := o') (T.wellSorted_guards ds)
      (T.isValue_value (readThrough ρ a))
    refine h₁.trans (Iff.trans ?_ (and_congr_right fun _ => h₂.symm))
    exact ⟨fun hno =>
      have h := (hsub a).mp ⟨S.isValue_value a, hno⟩
      ⟨h.1, h.2.2⟩, fun ⟨ha, hno⟩ => ((hsub a).mpr ⟨ha, T.isValue_value _, hno⟩).2⟩
  refine ⟨hpoint, fun Φ hΦ => ?_⟩
  have hclass := constraintCompiler_classification_holds S _ hpulled o
  obtain ⟨v, ⟨a, rfl, ha, hholds⟩, hE⟩ := hclass.2.1 Φ hΦ
  exact ⟨a, ha, hE, ((hpoint a).mp (hclass.1 _ ⟨a, rfl, ha, hholds⟩)).2⟩

section Composite

variable {ρ ρ' : Nat → FieldSource}

/-- **A composite reads through its second map where the first reads a coordinate** (support;
ledger L.encoding). -/
theorem composeSources_coord {j i : Nat} (h : ρ j = .coord i) :
    composeSources ρ ρ' j = ρ' i := by
  show (match ρ j with
    | .coord i => ρ' i
    | .const k => .const k) = ρ' i
  rw [h]

/-- **A composite keeps the first map's constants** (support; ledger L.encoding). -/
theorem composeSources_const {j k : Nat} (h : ρ j = .const k) :
    composeSources ρ ρ' j = .const k := by
  show (match ρ j with
    | .coord i => ρ' i
    | .const k => .const k) = .const k
  rw [h]

/-- **Reading through two maps is reading through their composite** (support; ledger L.encoding;
H8-15c, l. 31, "strict composition of restrictions on record values"), as functions. -/
theorem readThrough_composeSources (ρ ρ' : Nat → FieldSource) (a : Nat → Nat) :
    readThrough ρ (readThrough ρ' a) = readThrough (composeSources ρ ρ') a := by
  funext j
  cases hρ : ρ j with
  | coord i =>
      rw [readThrough_coord _ hρ]
      show (match ρ' i with
        | .coord i => a i
        | .const k => k) = (match composeSources ρ ρ' j with
        | .coord i => a i
        | .const k => k)
      rw [composeSources_coord hρ]
  | const k => rw [readThrough_const _ hρ, readThrough_const a (composeSources_const hρ)]

/-- **Pulling a scope back twice is pulling it back along the composite** (support; ledger
L.encoding). -/
theorem pullScope_composeSources (ρ ρ' : Nat → FieldSource) : ∀ J : List Nat,
    pullScope ρ' (pullScope ρ J) = pullScope (composeSources ρ ρ') J
  | [] => rfl
  | j :: J => by
      cases hρ : ρ j with
      | coord i =>
          rw [pullScope_cons_coord J hρ]
          cases hρ' : ρ' i with
          | coord i' =>
              rw [pullScope_cons_coord _ hρ', pullScope_cons_coord J
                ((composeSources_coord hρ).trans hρ'), pullScope_composeSources ρ ρ' J]
          | const k' =>
              rw [pullScope_cons_const _ hρ', pullScope_cons_const J
                ((composeSources_coord hρ).trans hρ'), pullScope_composeSources ρ ρ' J]
      | const k =>
          rw [pullScope_cons_const J hρ, pullScope_cons_const J (composeSources_const hρ),
            pullScope_composeSources ρ ρ' J]

/-- **Pulling a tuple back twice is pulling it back along the composite** (support; ledger
L.encoding), a tuple that either map discards being discarded. -/
theorem pullTuple_composeSources (ρ ρ' : Nat → FieldSource) : ∀ J t : List Nat,
    (pullTuple ρ J t).bind (pullTuple ρ' (pullScope ρ J)) =
      pullTuple (composeSources ρ ρ') J t
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | j :: J, x :: t => by
      have ih := pullTuple_composeSources ρ ρ' J t
      cases hρ : ρ j with
      | coord i =>
          rw [pullTuple_cons_coord J x t hρ, pullScope_cons_coord J hρ]
          cases hρ' : ρ' i with
          | coord i' =>
              rw [pullTuple_cons_coord J x t ((composeSources_coord hρ).trans hρ'), ← ih]
              cases pullTuple ρ J t with
              | none => rfl
              | some s => exact pullTuple_cons_coord _ x s hρ'
          | const k' =>
              rw [pullTuple_cons_const J x t ((composeSources_coord hρ).trans hρ'), ← ih]
              cases pullTuple ρ J t with
              | none =>
                  by_cases hx : x = k'
                  · rw [ite_eq_left hx]
                    rfl
                  · rw [ite_eq_right hx]
                    rfl
              | some s => exact pullTuple_cons_const _ x s hρ'
      | const k =>
          rw [pullTuple_cons_const J x t hρ, pullScope_cons_const J hρ,
            pullTuple_cons_const J x t (composeSources_const hρ), ← ih]
          by_cases hx : x = k
          · rw [ite_eq_left hx, ite_eq_left hx]
          · rw [ite_eq_right hx, ite_eq_right hx]
            rfl

end Composite

/-- **10c. Substitution composes strictly, proved** (generated; ledger G1.rel, given S0.* and
L.encoding; H8-15c, l. 31): `constraintCompiler_substitution_comp`. Reading through two maps is
reading through their composite (`readThrough_composeSources`), and so are the pulled-back scopes
(`pullScope_composeSources`) and tuples (`pullTuple_composeSources`): an equality of constraints.
No axiom of choice beyond function extensionality's `Quot.sound`. -/
theorem constraintCompiler_substitution_comp_holds : constraintCompiler_substitution_comp :=
  fun ρ ρ' => ⟨readThrough_composeSources ρ ρ', fun c => by
    have h : (fun t => (pullTuple ρ c.scope t).bind (pullTuple ρ' (pullScope ρ c.scope))) =
        pullTuple (composeSources ρ ρ') c.scope :=
      funext fun t => pullTuple_composeSources ρ ρ' c.scope t
    show LocalConstraint.mk (pullScope ρ' (pullScope ρ c.scope))
        ((c.allowed.filterMap (pullTuple ρ c.scope)).filterMap
          (pullTuple ρ' (pullScope ρ c.scope))) =
      LocalConstraint.mk (pullScope (composeSources ρ ρ') c.scope)
        (c.allowed.filterMap (pullTuple (composeSources ρ ρ') c.scope))
    rw [pullScope_composeSources, List.filterMap_filterMap, h]⟩

/-! ### Typed record maps: the identity and composition (the review of #530, item 6)

A map of records from `S` to `T` is a `ρ` with `T.ReadsFrom S ρ`: every coordinate of `T` reads a
coordinate of `S` or holds a constant. The identity map is `FieldSource.coord`, where every
coordinate reads itself, and two maps compose by `composeSources`. This section adds what the
review asks for "to package typed record maps later": the identity laws, and the closure of
`RecordShape.ReadsFrom` under composition. No structure of record maps is defined here.

*Pulling back along the identity changes no constraint whose rows have the scope's length.* On any
constraint it drops exactly the rows of another length, which hold of no record: the pulled-back
constraint holds of the same records, has the same aliased form, and compiles to the same family,
*as lists*. And the identity is a strict unit on the pulled-back constraints. -/

/-- **Reading through the identity map changes no record** (support; ledger L.encoding; the review
of #530, item 6, "identity law"): an equality of functions, by definition. -/
theorem constraintCompiler_readThrough_identity (a : Nat → Nat) :
    readThrough FieldSource.coord a = a :=
  rfl

/-- **The identity map is a unit of the composition of maps, on both sides** (support; ledger
L.encoding; the review of #530, item 6, "identity law"): equalities of functions. -/
theorem constraintCompiler_composeSources_identity (ρ : Nat → FieldSource) :
    composeSources FieldSource.coord ρ = ρ ∧ composeSources ρ FieldSource.coord = ρ :=
  ⟨rfl, funext fun j => by
    cases h : ρ j with
    | coord i => exact composeSources_coord h
    | const k => exact composeSources_const h⟩

/-- **The composition of maps is associative** (support; ledger L.encoding): an equality of
functions, by cases on what each map gives. -/
theorem constraintCompiler_composeSources_assoc (ρ ρ' ρ'' : Nat → FieldSource) :
    composeSources (composeSources ρ ρ') ρ'' = composeSources ρ (composeSources ρ' ρ'') :=
  funext fun j => by
    cases h : ρ j with
    | coord i =>
        rw [composeSources_coord (ρ' := composeSources ρ' ρ'') h]
        cases h' : ρ' i with
        | coord i' =>
            rw [composeSources_coord h', composeSources_coord ((composeSources_coord h).trans h')]
        | const k =>
            rw [composeSources_const h', composeSources_const ((composeSources_coord h).trans h')]
    | const k =>
        rw [composeSources_const h, composeSources_const (composeSources_const h)]

/-- **Pulling a scope back along the identity map changes nothing** (support; ledger
L.encoding): an equality of lists. -/
theorem constraintCompiler_pullScope_identity : ∀ J : List Nat,
    pullScope FieldSource.coord J = J
  | [] => rfl
  | j :: J => by
      rw [pullScope_cons_coord (ρ := FieldSource.coord) J rfl,
        constraintCompiler_pullScope_identity J]

/-- **Pulling a tuple back along the identity map keeps it iff it has the scope's length**
(support; ledger L.encoding): a tuple with one value for each slot is pulled back to itself, and
a tuple of another length to nothing. -/
theorem constraintCompiler_pullTuple_identity : ∀ J t : List Nat,
    pullTuple FieldSource.coord J t = if t.length = J.length then some t else none
  | [], [] => rfl
  | [], _ :: _ => (ite_eq_right (Nat.succ_ne_zero _)).symm
  | _ :: _, [] => (ite_eq_right (Nat.succ_ne_zero _).symm).symm
  | j :: J, x :: t => by
      rw [pullTuple_cons_coord (ρ := FieldSource.coord) J x t rfl,
        constraintCompiler_pullTuple_identity J t]
      show (if t.length = J.length then some t else none).map (x :: ·) =
        if t.length + 1 = J.length + 1 then some (x :: t) else none
      by_cases h : t.length = J.length
      · rw [ite_eq_left h, ite_eq_left (congrArg Nat.succ h)]
        rfl
      · rw [ite_eq_right h, ite_eq_right fun h' => h (Nat.succ.inj h')]
        rfl

/-- A `filter` by a decided property keeps a head that has it. -/
private theorem filter_decide_cons_of_pos {α : Type} (p : α → Prop) [DecidablePred p] {a : α}
    (l : List α) (h : p a) :
    (a :: l).filter (fun x => decide (p x)) = a :: l.filter fun x => decide (p x) :=
  List.filter_cons_of_pos (p := fun x => decide (p x)) (decide_eq_true h)

/-- A `filter` by a decided property drops a head that does not have it. -/
private theorem filter_decide_cons_of_neg {α : Type} (p : α → Prop) [DecidablePred p] {a : α}
    (l : List α) (h : ¬ p a) :
    (a :: l).filter (fun x => decide (p x)) = l.filter fun x => decide (p x) :=
  List.filter_cons_of_neg (p := fun x => decide (p x)) (by
    rw [decide_eq_false h]
    exact Bool.false_ne_true)

/-- Pulling the rows of a relation back along the identity map keeps those of the scope's
length. -/
private theorem filterMap_pullTuple_identity (J : List Nat) : ∀ L : List (List Nat),
    L.filterMap (pullTuple FieldSource.coord J) =
      L.filter fun t => decide (t.length = J.length)
  | [] => rfl
  | t :: L => by
      have ih := filterMap_pullTuple_identity J L
      by_cases h : t.length = J.length
      · rw [List.filterMap_cons_some (b := t)
            ((constraintCompiler_pullTuple_identity J t).trans (ite_eq_left h)),
          filter_decide_cons_of_pos (fun t : List Nat => t.length = J.length) L h, ih]
      · rw [List.filterMap_cons_none
            ((constraintCompiler_pullTuple_identity J t).trans (ite_eq_right h)),
          filter_decide_cons_of_neg (fun t : List Nat => t.length = J.length) L h, ih]

/-- **A constraint pulled back along the identity map** (support; ledger L.encoding; the review
of #530, item 6, "identity law"): the same scope, and the rows of the scope's length, *an equality
of constraints*. A row of another length is dropped; it held of no record. -/
theorem LocalConstraint.pull_identity (c : LocalConstraint) :
    c.pull FieldSource.coord =
      ⟨c.scope, c.allowed.filter fun t => decide (t.length = c.scope.length)⟩ := by
  show LocalConstraint.mk (pullScope FieldSource.coord c.scope)
      (c.allowed.filterMap (pullTuple FieldSource.coord c.scope)) = _
  rw [constraintCompiler_pullScope_identity, filterMap_pullTuple_identity]

/-- **Pulling back along the identity map changes no constraint whose rows have the scope's
length** (support; ledger L.encoding; the review of #530, item 6, "identity law"): *an equality of
constraints*, scope and list. -/
theorem LocalConstraint.pull_identity_of_lengths {c : LocalConstraint}
    (h : ∀ t ∈ c.allowed, t.length = c.scope.length) : c.pull FieldSource.coord = c := by
  rw [c.pull_identity, List.filter_eq_self.mpr fun t ht => decide_eq_true (h t ht)]

/-- **A constraint pulled back along the identity map holds of the same records** (support;
ledger L.encoding), whatever its rows: `LocalConstraint.pull_holds_iff`, reading through the
identity being the identity. -/
theorem LocalConstraint.pull_identity_holds_iff (c : LocalConstraint) (a : Nat → Nat) :
    (c.pull FieldSource.coord).Holds a ↔ c.Holds a :=
  c.pull_holds_iff FieldSource.coord a

/-- **The identity map is a right unit on pulled-back constraints** (support; ledger L.encoding;
the review of #530, item 6, "identity law"): pulling a pulled-back constraint back along the
identity changes nothing, *an equality of constraints*, since its rows have its scope's length. By
`constraintCompiler_substitution_comp` and the unit law of the composition of maps. -/
theorem LocalConstraint.pull_pull_identity (ρ : Nat → FieldSource) (c : LocalConstraint) :
    (c.pull ρ).pull FieldSource.coord = c.pull ρ := by
  rw [(constraintCompiler_substitution_comp_holds ρ FieldSource.coord).2 c,
    (constraintCompiler_composeSources_identity ρ).2]

/-- **The identity map is a left unit on pullbacks** (support; ledger L.encoding; the review of
#530, item 6, "identity law"): pulling back along the identity and then along a map is pulling
back along the map, *an equality of constraints*, whatever the constraint's rows. By
`constraintCompiler_substitution_comp`. -/
theorem LocalConstraint.pull_identity_pull (ρ : Nat → FieldSource) (c : LocalConstraint) :
    (c.pull FieldSource.coord).pull ρ = c.pull ρ :=
  (constraintCompiler_substitution_comp_holds FieldSource.coord ρ).2 c

/-- Among the rows of the scope's length, the consistent rows are the consistent rows: a
consistent row has one value for each slot. -/
private theorem filter_consistent_filter_length (J : List Nat) : ∀ L : List (List Nat),
    ((L.filter fun t => decide (t.length = J.length)).filter fun t =>
        decide (J.map (slotValue J t) = t.map some)) =
      L.filter fun t => decide (J.map (slotValue J t) = t.map some)
  | [] => rfl
  | t :: L => by
      have ih := filter_consistent_filter_length J L
      by_cases hp : J.map (slotValue J t) = t.map some
      · have hlen : t.length = J.length := by
          have h := congrArg List.length hp
          rw [List.length_map, List.length_map] at h
          exact h.symm
        rw [filter_decide_cons_of_pos (fun t : List Nat => t.length = J.length) L hlen,
          filter_decide_cons_of_pos (fun t : List Nat => J.map (slotValue J t) = t.map some) _ hp,
          filter_decide_cons_of_pos (fun t : List Nat => J.map (slotValue J t) = t.map some) L hp,
          ih]
      · rw [filter_decide_cons_of_neg (fun t : List Nat => J.map (slotValue J t) = t.map some) L
          hp]
        by_cases hlen : t.length = J.length
        · rw [filter_decide_cons_of_pos (fun t : List Nat => t.length = J.length) L hlen,
            filter_decide_cons_of_neg (fun t : List Nat => J.map (slotValue J t) = t.map some) _
              hp, ih]
        · rw [filter_decide_cons_of_neg (fun t : List Nat => t.length = J.length) L hlen, ih]

/-- **A constraint pulled back along the identity map has the same aliased form** (support;
ledger L.encoding; H8-15a, l. 13), *an equality of constraints*, whatever its rows: aliasing keeps
the consistent rows, which have the scope's length, so the rows that the identity drops were
dropped by aliasing already. -/
theorem LocalConstraint.alias_pull_identity (c : LocalConstraint) :
    (c.pull FieldSource.coord).alias = c.alias := by
  rw [c.pull_identity]
  show LocalConstraint.mk (distinctCoordinates c.scope)
      (((c.allowed.filter fun t => decide (t.length = c.scope.length)).filter fun t =>
        decide (c.scope.map (slotValue c.scope t) = t.map some)).map fun t =>
          (distinctCoordinates c.scope).map fun i => (slotValue c.scope t i).getD 0) = c.alias
  rw [filter_consistent_filter_length]
  rfl

/-- **Pulling a system back along the identity map changes no compiled family** (support; ledger
S0.pres; the review of #530, item 6, "identity law"), *as lists*, whatever the rows of its
relations: the compiler aliases each constraint (`LocalConstraint.alias_pull_identity`). -/
theorem RecordShape.compile_map_pull_identity (S : RecordShape) (cs : List LocalConstraint) :
    S.compile (cs.map (LocalConstraint.pull FieldSource.coord)) = S.compile cs := by
  show S.reserveCylinders ++ (cs.map (LocalConstraint.pull FieldSource.coord)).flatMap
      (fun c => S.constraintCylinders c.alias) =
    S.reserveCylinders ++ cs.flatMap fun c => S.constraintCylinders c.alias
  rw [List.flatMap_map]
  have h : (fun c : LocalConstraint =>
      S.constraintCylinders (c.pull FieldSource.coord).alias) =
      fun c => S.constraintCylinders c.alias := funext fun c => by rw [c.alias_pull_identity]
  rw [h]

/-- **The identity map is a map of records from a shape to itself** (support; ledger L.encoding;
the review of #530, item 6, "identity law"): every coordinate reads itself, a coordinate of the
shape with as many allowed values. -/
theorem RecordShape.readsFrom_identity (S : RecordShape) : S.ReadsFrom S FieldSource.coord :=
  fun _ hj => ⟨hj, Nat.le_refl _⟩

/-- **Maps of records compose** (support; ledger L.encoding; the review of #530, item 6, "closure
of ReadsFrom under composition"). *The orientation*: `U.ReadsFrom T ρ` says that `ρ` is a map of
records from `T` to `U`, each coordinate of `U` reading a coordinate of `T`. So for `ρ` from `T`
to `U` and `ρ'` from `S` to `T`, `composeSources ρ ρ'`, which is `ρ` read through `ρ'`, is a map
of records from `S` to `U`: a record of `S` is read through `ρ'`, then through `ρ`
(`readThrough_composeSources`). A coordinate of `U` reads a coordinate of `T` with at most as many
allowed values, which reads a coordinate of `S` with at most as many, or holds a constant allowed
in `T`, hence in `U`; or it holds a constant allowed in `U`. -/
theorem RecordShape.ReadsFrom.comp {S T U : RecordShape} {ρ ρ' : Nat → FieldSource}
    (hρ : U.ReadsFrom T ρ) (hρ' : T.ReadsFrom S ρ') :
    U.ReadsFrom S (composeSources ρ ρ') := by
  intro j hj
  have h := hρ j hj
  cases hρj : ρ j with
  | coord i =>
      rw [hρj] at h
      have hi : i < T.arity ∧ T.size i ≤ U.size j := h
      have h' := hρ' i hi.1
      rw [composeSources_coord hρj]
      cases hρi : ρ' i with
      | coord i' =>
          rw [hρi] at h'
          have hi' : i' < S.arity ∧ S.size i' ≤ T.size i := h'
          exact ⟨hi'.1, Nat.le_trans hi'.2 hi.2⟩
      | const k =>
          rw [hρi] at h'
          have hk : k < T.size i := h'
          exact Nat.lt_of_lt_of_le hk hi.2
  | const k =>
      rw [hρj] at h
      rw [composeSources_const hρj]
      exact h

/-- **Typed record maps: the identity** (generated; ledger G1.rel, given S0.* and L.encoding; the
review of #530, item 6: "Add identity law and closure of ReadsFrom under composition to package
typed record maps later"): the identity map of records, `FieldSource.coord`,
- is a map of records from every shape to itself;
- changes no record read through it, and is a unit of the composition of maps on both sides,
  *equalities of functions*;
- pulls a constraint back to the constraint with the rows of its scope's length, *an equality of
  constraints*; so it changes no constraint whose rows all have that length;
- on any constraint, gives one that holds of the same records and has the same aliased form;
- is a strict unit on pullbacks: pulling back along it after, or before, a map is pulling back
  along the map, *equalities of constraints*;
- and changes no compiled family, *as lists*.

That `pull` along the identity changes no constraint at all is false: a row of the wrong length is
dropped, `⟨[0], [[0, 0]]⟩` being pulled back to `⟨[0], []⟩` (`Fixtures.fixtureRowLengths`, in the
calibration). The third and fourth clauses are what holds instead. No axiom of choice. -/
theorem constraintCompiler_recordMaps_identity :
    (∀ S : RecordShape, S.ReadsFrom S FieldSource.coord) ∧
    (∀ a : Nat → Nat, readThrough FieldSource.coord a = a) ∧
    (∀ ρ : Nat → FieldSource,
      composeSources FieldSource.coord ρ = ρ ∧ composeSources ρ FieldSource.coord = ρ) ∧
    (∀ c : LocalConstraint,
      c.pull FieldSource.coord =
          ⟨c.scope, c.allowed.filter fun t => decide (t.length = c.scope.length)⟩ ∧
      ((∀ t ∈ c.allowed, t.length = c.scope.length) → c.pull FieldSource.coord = c) ∧
      (∀ a : Nat → Nat, (c.pull FieldSource.coord).Holds a ↔ c.Holds a) ∧
      (c.pull FieldSource.coord).alias = c.alias ∧
      ∀ ρ : Nat → FieldSource,
        (c.pull ρ).pull FieldSource.coord = c.pull ρ ∧
          (c.pull FieldSource.coord).pull ρ = c.pull ρ) ∧
    ∀ (S : RecordShape) (cs : List LocalConstraint),
      S.compile (cs.map (LocalConstraint.pull FieldSource.coord)) = S.compile cs :=
  ⟨RecordShape.readsFrom_identity, constraintCompiler_readThrough_identity,
    constraintCompiler_composeSources_identity,
    fun c => ⟨c.pull_identity, LocalConstraint.pull_identity_of_lengths,
      c.pull_identity_holds_iff, c.alias_pull_identity,
      fun ρ => ⟨c.pull_pull_identity ρ, c.pull_identity_pull ρ⟩⟩,
    RecordShape.compile_map_pull_identity⟩

/-- **Typed record maps: composition** (generated; ledger G1.rel, given S0.* and L.encoding; the
review of #530, item 6: "closure of ReadsFrom under composition"): maps of records compose, and
their composition is associative. *The orientation*: `ρ` from `T` to `U` and `ρ'` from `S` to `T`
give `composeSources ρ ρ'` from `S` to `U` (`RecordShape.ReadsFrom.comp`). With
`constraintCompiler_substitution_comp`, reading and pulling back along the composite are reading
and pulling back twice. No structure of record maps is defined, and no axiom of choice is used. -/
theorem constraintCompiler_recordMaps_comp :
    (∀ (S T U : RecordShape) (ρ ρ' : Nat → FieldSource),
      U.ReadsFrom T ρ → T.ReadsFrom S ρ' → U.ReadsFrom S (composeSources ρ ρ')) ∧
    ∀ ρ ρ' ρ'' : Nat → FieldSource,
      composeSources (composeSources ρ ρ') ρ'' = composeSources ρ (composeSources ρ' ρ'') :=
  ⟨fun _ _ _ _ _ hρ hρ' => hρ.comp hρ', constraintCompiler_composeSources_assoc⟩

/-! ### The fibre: a field fixed to one allowed value, and removed (H8-14b, l. 26) -/

/-- The entries of a list without its `i`-th: those before `i`, and those one place after. The
library's `List.getElem?_eraseIdx` uses `Classical.choice`; this proof does not. -/
private theorem getD_eraseIdx : ∀ (l : List Nat) (i j : Nat),
    (l.eraseIdx i).getD j 0 = if j < i then l.getD j 0 else l.getD (j + 1) 0
  | [], i, j => by
      by_cases h : j < i
      · rw [ite_eq_left h]
        rfl
      · rw [ite_eq_right h]
        rfl
  | _ :: _, 0, j => by
      rw [ite_eq_right (Nat.not_lt_zero j)]
      rfl
  | _ :: _, i + 1, 0 => by
      rw [ite_eq_left (Nat.succ_pos i)]
      rfl
  | _ :: l, i + 1, j + 1 => by
      show (l.eraseIdx i).getD j 0 = if j + 1 < i + 1 then l.getD j 0 else l.getD (j + 1) 0
      rw [getD_eraseIdx l i j]
      by_cases h : j < i
      · rw [ite_eq_left h, ite_eq_left (Nat.succ_lt_succ h)]
      · rw [ite_eq_right h, ite_eq_right fun h' => h (Nat.lt_of_succ_lt_succ h')]

/-- **The sizes of a shape without the field `i`** (support; ledger S0.sorts): those of the
coordinates before `i`, and of those one place after. -/
theorem RecordShape.size_of_sizes_eq_eraseIdx {S S' : RecordShape} {i : Nat}
    (h : S'.sizes = S.sizes.eraseIdx i) (j : Nat) :
    S'.size j = if j < i then S.size j else S.size (j + 1) := by
  show S'.sizes.getD j 0 = if j < i then S.sizes.getD j 0 else S.sizes.getD (j + 1) 0
  rw [h]
  exact getD_eraseIdx S.sizes i j

/-- **`fixSource i k` is a map of records onto a shape without the field `i`** (support; ledger
L.encoding; H8-14b, l. 26, "Fixing (e,a)"): from any shape whose fields are the others, in any
bracketing, when `k` is an allowed value of the field. The coordinates before `i` read
themselves, `i` is the constant, and those after read the coordinate one place before, whose
field is theirs. -/
theorem RecordShape.readsFrom_fixSource {S S' : RecordShape} {i k : Nat} (hi : i < S.arity)
    (hk : k < S.size i) (h : S'.sizes = S.sizes.eraseIdx i) : S.ReadsFrom S' (fixSource i k) := by
  have harity : S'.arity + 1 = S.arity := by
    rw [← S'.sizes_length, ← S.sizes_length, h, List.length_eraseIdx,
      ite_eq_left (by rw [S.sizes_length]; exact hi)]
    exact Nat.sub_add_cancel (by rw [S.sizes_length]; exact Nat.zero_lt_of_lt hi)
  intro j hj
  show match (if j < i then FieldSource.coord j else if j = i then .const k else .coord (j - 1))
    with
    | .coord i' => i' < S'.arity ∧ S'.size i' ≤ S.size j
    | .const k' => k' < S.size j
  by_cases hji : j < i
  · rw [ite_eq_left hji]
    show j < S'.arity ∧ S'.size j ≤ S.size j
    rw [RecordShape.size_of_sizes_eq_eraseIdx h, ite_eq_left hji]
    exact ⟨by omega, Nat.le_refl _⟩
  · rw [ite_eq_right hji]
    by_cases hje : j = i
    · rw [ite_eq_left hje, hje]
      exact hk
    · rw [ite_eq_right hje]
      show j - 1 < S'.arity ∧ S'.size (j - 1) ≤ S.size j
      rw [RecordShape.size_of_sizes_eq_eraseIdx h, ite_eq_right (by omega),
        Nat.sub_add_cancel (by omega)]
      exact ⟨by omega, Nat.le_refl _⟩

/-- **9b. Restriction to a fibre, proved** (generated; ledger G1.rel, given S0.* and L.encoding;
#58 record 7341973333, H8-14b, l. 26): `constraintCompiler_fix`. `fixSource i k` is a map of
records from any shape without the field `i` (`RecordShape.readsFrom_fixSource`), and the
admitted values are `constraintCompiler_substitution` along it: the same admitted values, along
the insertion of `k`. -/
theorem constraintCompiler_fix_holds : constraintCompiler_fix := fun S S' cs i k hi hk h hcs =>
  have hreads := RecordShape.readsFrom_fixSource hi hk h
  ⟨hreads, (constraintCompiler_substitution_holds S' S (fixSource i k) cs hreads hcs).2⟩

/-! ## 10. Encoding independence, two cases -/

/-- **11a. A guarded behaviour depends on its family through the admitted values only, proved**
(generated; ledger G1.rel, given S0.* and L.encoding; the review of #520, item 5; H8-15a, l. 9):
`constraintCompiler_sameAdmitted`. #520's `guardedBehaviour_members_iff_holds` describes the
members by the admitted values alone: the constellations of the universe that are `~E` to a typed
point whose instances are all admitted. So two well-sorted families with the same admitted values
have the same members; and two systems with the same satisfying values have the same admitted
values (`constraintCompiler_admitted_iff`). It uses `Classical.choice`, as #520's theorem does. -/
theorem constraintCompiler_sameAdmitted_holds : constraintCompiler_sameAdmitted := by
  have hgen : ∀ (τ : CaseSort genSignature.Base) (o : StableSite)
      (G G' : GuardFamily genSignature), WellSortedFamily genSignature τ G →
      WellSortedFamily genSignature τ G' → (∀ v, GuardAdmitted τ G v ↔ GuardAdmitted τ G' v) →
      ∀ Φ, guardedBehaviour τ o G Φ ↔ guardedBehaviour τ o G' Φ := by
    intro τ o G G' hG hG' hadm Φ
    refine ((guardedBehaviour_members_iff_holds τ o G hG).1 Φ).trans
      (Iff.trans ?_ ((guardedBehaviour_members_iff_holds τ o G' hG').1 Φ).symm)
    exact and_congr_right fun _ => exists_congr fun Γ => exists_congr fun t =>
      and_congr_right fun _ => and_congr_right fun _ =>
        forall_congr' fun v => imp_congr_right fun _ => hadm v
  refine ⟨hgen, fun S cs cs' hcs hcs' hsat o Φ => ?_⟩
  exact hgen S.sort o _ _ (S.wellSorted_guards cs) (S.wellSorted_guards cs') (fun v =>
    ((constraintCompiler_admitted_iff_holds S cs hcs).1 v).trans
      ((hsat v).trans ((constraintCompiler_admitted_iff_holds S cs' hcs').1 v).symm)) Φ

/-- **A tuple with a field's values permuted is the permuted record's tuple iff the tuple is the
record's** (support; ledger L.encoding), for an injective `π`. -/
theorem permuteSlots_eq_map_iff {i : Nat} {π : Nat → Nat} (hπ : ∀ x y, π x = π y → x = y)
    (a : Nat → Nat) : ∀ J t : List Nat,
      permuteSlots i π J t = J.map (fun j => if j = i then π (a j) else a j) ↔ t = J.map a
  | [], _ => Iff.rfl
  | _ :: _, [] => ⟨fun h => (nomatch h), fun h => (nomatch h)⟩
  | j :: J, x :: t => by
      show (if j = i then π x else x) :: permuteSlots i π J t =
          (if j = i then π (a j) else a j) :: J.map (fun j => if j = i then π (a j) else a j) ↔
        x :: t = a j :: J.map a
      constructor
      · intro h
        obtain ⟨h₁, h₂⟩ := List.cons.inj h
        have hx : x = a j := by
          by_cases hj : j = i
          · rw [ite_eq_left hj, ite_eq_left hj] at h₁
            exact hπ _ _ h₁
          · rw [ite_eq_right hj, ite_eq_right hj] at h₁
            exact h₁
        rw [hx, (permuteSlots_eq_map_iff hπ a J t).mp h₂]
      · intro h
        obtain ⟨rfl, rfl⟩ := List.cons.inj h
        rw [(permuteSlots_eq_map_iff hπ a J _).mpr rfl]

/-- **The constraint with a field's values permuted holds of the permuted record iff the
constraint holds of the record** (support; ledger L.encoding), for an injective `π`. -/
theorem LocalConstraint.permuteValues_holds_iff {i : Nat} {π : Nat → Nat}
    (hπ : ∀ x y, π x = π y → x = y) (c : LocalConstraint) (a : Nat → Nat) :
    (c.permuteValues i π).Holds (fun j => if j = i then π (a j) else a j) ↔ c.Holds a := by
  show c.scope.map (fun j => if j = i then π (a j) else a j) ∈
    c.allowed.map (permuteSlots i π c.scope) ↔ c.scope.map a ∈ c.allowed
  rw [List.mem_map]
  constructor
  · rintro ⟨t, ht, he⟩
    rw [← (permuteSlots_eq_map_iff hπ a c.scope t).mp he]
    exact ht
  · intro h
    exact ⟨_, h, (permuteSlots_eq_map_iff hπ a c.scope _).mpr rfl⟩

/-- **11b. Permuting a field's allowed values, proved** (generated; ledger G1.rel, given S0.* and
L.encoding; the review of #520, item 5): `constraintCompiler_permuteValues`. By exact admission on
both systems (`constraintCompiler_admitted_iff`): the permuted record has allowed values iff the
record has, `π` keeping the field's allowed values; and each permuted constraint holds of the
permuted record iff the constraint holds of the record
(`LocalConstraint.permuteValues_holds_iff`). No axiom of choice. -/
theorem constraintCompiler_permuteValues_holds : constraintCompiler_permuteValues := by
  intro S cs i π hinj hrange hcs a
  have hcs' : ∀ c ∈ cs.map (LocalConstraint.permuteValues i π), c.WellScoped S := fun c hc => by
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
    exact hcs d hd
  have h₁ := constraintCompiler_admitted_iff_holds S _ hcs'
  have h₂ := constraintCompiler_admitted_iff_holds S cs hcs
  refine ((h₁.1 _).trans (h₁.2 _)).trans (Iff.trans ?_ ((h₂.1 _).trans (h₂.2 a)).symm)
  refine and_congr ?_ ?_
  · refine forall_congr' fun j => imp_congr_right fun _ => ?_
    show (if j = i then π (a j) else a j) < S.size j ↔ a j < S.size j
    by_cases hj : j = i
    · rw [ite_eq_left hj, hj]
      exact hrange (a i)
    · rw [ite_eq_right hj]
  · constructor
    · intro h d hd
      exact (d.permuteValues_holds_iff hinj a).mp (h _ (List.mem_map.mpr ⟨d, hd, rfl⟩))
    · intro h c hc
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
      exact (d.permuteValues_holds_iff hinj a).mpr (h d hd)

/-! ### A permutation of a field's allowed values, on the classes of members

The review of #530, item 7: "A finite allowed-range permutation gives a bijection on admitted
classes; bundle that as a corollary if needed." It is a corollary of
`constraintCompiler_permuteValues` and of the classification, stated with an explicit notion of
correspondence between the `≃_c`-classes of two guarded behaviours, the specification's
`RecordShape.ClassesCorrespond`. The corollary and its two lemmas are general: they stood in
`CaseTyped.ConstraintCompilerCalibration`, and are here since the review of #535 (review
6166690965, item 8: "Move general ClassesCorrespond and its three supporting lemmas/theorem to
compiler spec/proofs rather than leave general results inside calibration"), with their names,
their statements and their proofs. Their rows of the ledger keep their values. -/

/-- **The closed point of a record is a member iff the record's value is admitted** (support;
ledger G1.rel): #520's `guardedBehaviour_closedPoint_iff` at a compiled family, whose guards are
well-sorted, and a record's value, which is a value of the sort. Moved here from
`CaseTyped.ConstraintCompilerCalibration`, unchanged (the review of #535, item 8). -/
theorem constraintCompiler_closedPoint_iff_admitted (S : RecordShape) (cs : List LocalConstraint)
    (o : StableSite) (a : Nat → Nat) :
    guardedBehaviour S.sort o (S.guards cs) (point o (S.value a)) ↔
      GuardAdmitted S.sort (S.guards cs) (S.value a) :=
  (guardedBehaviour_closedPoint_iff (S.wellSorted_guards cs) (S.isValue_value a)).trans
    ⟨fun h => ⟨S.isValue_value a, h⟩, fun h => h.2⟩

/-- **An injective map that keeps a finite range reaches every value of it** (support; ledger
L.encoding): the images of `0`, …, `n - 1` are `n` distinct numbers below `n`, so none is missing;
if `y` were, they would be `n` distinct elements of a list of length `n - 1`. By counting, on
lists, with core's `List.Nodup.length_le_of_subset`. It uses `Classical.choice`, through core's
`List.nodup_range`. Moved here from `CaseTyped.ConstraintCompilerCalibration`, unchanged (the
review of #535, item 8). -/
theorem constraintCompiler_reaches_of_injective_range {π : Nat → Nat} {n : Nat}
    (hinj : ∀ x y, π x = π y → x = y) (hrange : ∀ x, π x < n ↔ x < n) :
    ∀ y, y < n → ∃ x, π x = y := by
  intro y hy
  have hnodup : ((List.range n).map π).Nodup :=
    List.Pairwise.map π (fun a b hab h => hab (hinj a b h)) List.nodup_range
  have hmem : y ∈ (List.range n).map π := by
    refine Decidable.byContradiction fun hno => ?_
    have hsub : (List.range n).map π ⊆ (List.range n).erase y := fun z hz => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
      exact (List.mem_erase_of_ne fun h : π x = y => hno (h ▸ hz)).mpr
        (List.mem_range.mpr ((hrange x).mpr (List.mem_range.mp hx)))
    have hle := hnodup.length_le_of_subset hsub
    rw [List.length_map, List.length_range,
      List.length_erase_of_mem (List.mem_range.mpr hy), List.length_range] at hle
    exact absurd hle (Nat.not_le_of_lt (Nat.sub_lt (Nat.zero_lt_of_lt hy) Nat.one_pos))
  obtain ⟨x, -, hx⟩ := List.mem_map.mp hmem
  exact ⟨x, hx⟩

/-- **A permutation of a field's allowed values gives a bijection on the classes of members**
(generated; ledger G1.rel, given S0.* and L.encoding; the review of #530, item 7: "A finite
allowed-range permutation gives a bijection on admitted classes; bundle that as a corollary if
needed"): let `π` be injective and keep the allowed values of the field `i`, the hypotheses of
`constraintCompiler_permuteValues`. Then, for a system of well-scoped constraints, at any two
sites, the `≃_c`-classes of the members of its guarded behaviour and those of the system with `π`
applied to that field's values correspond one to one, by `π` at the coordinate `i` of the records
(`RecordShape.ClassesCorrespond`).

*The equality* is `≃_c`-classes. The closed points correspond by
`constraintCompiler_permuteValues` and #520's `guardedBehaviour_closedPoint_iff`; every member of
either behaviour is `≃_c` to a satisfying record's closed point, by the classification at each
system, and a satisfying record of the permuted system is the image of one, `π` reaching every
allowed value; and two satisfying values' closed points are `≃_c` iff the values are equal, which
`π` keeps and reflects, being injective. That `π` reaches every allowed value follows from the
two hypotheses, the range being finite (`constraintCompiler_reaches_of_injective_range`).

This is independence of the order in which a field's allowed values are listed, on the classes of
members, as `constraintCompiler_permuteValues` is on the admitted values; the reserved leaf stays
last, and nothing else of the encoding is concerned. It uses `Classical.choice`, through #520's
theorems.

Moved here from `CaseTyped.ConstraintCompilerCalibration`, its name, its statement and its proof
unchanged (the review of #535, item 8). Its fixture, `Fixtures.fixturePermuteValues`, stays in the
calibration. -/
theorem constraintCompiler_permuteValues_classes (S : RecordShape) (cs : List LocalConstraint)
    (i : Nat) (π : Nat → Nat) (hinj : ∀ x y, π x = π y → x = y)
    (hrange : ∀ x, π x < S.size i ↔ x < S.size i) (hcs : ∀ c ∈ cs, c.WellScoped S)
    (o o' : StableSite) :
    S.ClassesCorrespond cs (cs.map (LocalConstraint.permuteValues i π))
      (fun a j => if j = i then π (a j) else a j) o o' := by
  have hsurj := constraintCompiler_reaches_of_injective_range hinj hrange
  have hcs' : ∀ c ∈ cs.map (LocalConstraint.permuteValues i π), c.WellScoped S := fun c hc => by
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
    exact hcs d hd
  have hperm := constraintCompiler_permuteValues_holds S cs i π hinj hrange hcs
  have hadm := constraintCompiler_admitted_iff_holds S cs hcs
  have hadm' := constraintCompiler_admitted_iff_holds S _ hcs'
  have hclass := constraintCompiler_classification_holds S cs hcs o
  have hclass' := constraintCompiler_classification_holds S _ hcs' o'
  have hpoint : ∀ a : Nat → Nat,
      guardedBehaviour S.sort o (S.guards cs) (point o (S.value a)) ↔
        guardedBehaviour S.sort o' (S.guards (cs.map (LocalConstraint.permuteValues i π)))
          (point o' (S.value fun j => if j = i then π (a j) else a j)) := fun a =>
    (constraintCompiler_closedPoint_iff_admitted S cs o a).trans
      ((hperm a).symm.trans (constraintCompiler_closedPoint_iff_admitted S _ o' _).symm)
  have hallowed : ∀ {a : Nat → Nat},
      guardedBehaviour S.sort o (S.guards cs) (point o (S.value a)) →
        ∀ j, j < S.arity → a j < S.size j := fun {a} h =>
    ((hadm.2 a).mp ((hadm.1 _).mp
      ((constraintCompiler_closedPoint_iff_admitted S cs o a).mp h))).1
  refine ⟨hpoint, fun Φ hΦ => ?_, fun Ψ hΨ => ?_, fun a b ha hb => ?_⟩
  · obtain ⟨v, ⟨a, rfl, ha, hholds⟩, hE⟩ := hclass.2.1 Φ hΦ
    exact ⟨a, hE, (hpoint a).mp (hclass.1 _ ⟨a, rfl, ha, hholds⟩)⟩
  · obtain ⟨v, ⟨b, rfl, hb, hholds⟩, hE⟩ := hclass'.2.1 Ψ hΨ
    have hmem : guardedBehaviour S.sort o' (S.guards (cs.map (LocalConstraint.permuteValues i π)))
        (point o' (S.value b)) := hclass'.1 _ ⟨b, rfl, hb, hholds⟩
    by_cases hi : i < S.arity
    · obtain ⟨x, hx⟩ := hsurj (b i) (hb i hi)
      have hfun : (fun j => if j = i then π ((fun j => if j = i then x else b j) j)
          else (fun j => if j = i then x else b j) j) = b := funext fun j => by
        show (if j = i then π (if j = i then x else b j) else if j = i then x else b j) = b j
        by_cases hj : j = i
        · rw [ite_eq_left hj, ite_eq_left hj, hx, hj]
        · rw [ite_eq_right hj, ite_eq_right hj]
      refine ⟨fun j => if j = i then x else b j, ?_, ?_⟩
      · show EquivC (Location.single o' S.sort) Ψ (point o' (S.value fun j =>
          if j = i then π ((fun j => if j = i then x else b j) j)
          else (fun j => if j = i then x else b j) j))
        rw [hfun]
        exact hE
      · refine (hpoint _).mpr ?_
        rw [hfun]
        exact hmem
    · have hval : S.value (fun j => if j = i then π (b j) else b j) = S.value b :=
        (S.value_eq_iff _ b).mpr fun j hj => by
          show min (if j = i then π (b j) else b j) (S.size j) = min (b j) (S.size j)
          rw [ite_eq_right fun hji : j = i => hi (hji ▸ hj)]
      refine ⟨b, ?_, ?_⟩
      · show EquivC (Location.single o' S.sort) Ψ
          (point o' (S.value fun j => if j = i then π (b j) else b j))
        rw [hval]
        exact hE
      · refine (hpoint b).mpr ?_
        rw [hval]
        exact hmem
  · have hb' := hallowed hb
    have hsa : S.Satisfies cs (S.value a) :=
      (hadm.1 _).mp ((constraintCompiler_closedPoint_iff_admitted S cs o a).mp ha)
    have hsb : S.Satisfies cs (S.value b) :=
      (hadm.1 _).mp ((constraintCompiler_closedPoint_iff_admitted S cs o b).mp hb)
    have hsa' := (hadm'.1 _).mp
      ((constraintCompiler_closedPoint_iff_admitted S _ o' _).mp ((hpoint a).mp ha))
    have hsb' := (hadm'.1 _).mp
      ((constraintCompiler_closedPoint_iff_admitted S _ o' _).mp ((hpoint b).mp hb))
    have hpb : ∀ j, j < S.arity → (fun j => if j = i then π (b j) else b j) j < S.size j :=
      ((hadm'.2 _).mp hsb').1
    refine (hclass.2.2.1 _ _ hsa hsb).trans (Iff.trans ?_ (hclass'.2.2.1 _ _ hsa' hsb').symm)
    constructor
    · intro h
      refine (S.value_eq_iff _ _).mpr fun j hj => ?_
      show min (if j = i then π (a j) else a j) (S.size j) =
        min (if j = i then π (b j) else b j) (S.size j)
      rw [S.eq_of_value_eq h hb' hj]
    · intro h
      refine (S.value_eq_iff _ _).mpr fun j hj => ?_
      have hj' : (if j = i then π (a j) else a j) = if j = i then π (b j) else b j :=
        S.eq_of_value_eq h hpb hj
      by_cases hji : j = i
      · rw [ite_eq_left hji, ite_eq_left hji] at hj'
        rw [hinj _ _ hj']
      · rw [ite_eq_right hji, ite_eq_right hji] at hj'
        rw [hj']

end TranscendentalSyntax.MLL.CaseTyped
