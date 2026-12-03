import Experiments.CaseTyped.CentralLaws
import Experiments.CaseTyped.ConstraintCompilerCheckedProofs

/-!
# R_c⁺: H8-15b's central laws as generated well-scoped systems, proved

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module proves the thirteen statements of the
statement-first specification `CaseTyped.CentralLaws`, the step that the review of #535 sets next
(review 6166690965, item 9), each by its `_holds` theorem. The specification was committed before
any of these proofs, and its statements' code has not changed since. No Gate 0 definition, base
target, existing statement or checker changes, and no proof uses `HMGU`. The fixtures are proved
in `CaseTyped.CentralLawCalibration`, with the support of this module's last section.

**Three things are kept apart,** as in the specification.
- *What is supplied*: the tables, the coefficients, the coordinates, the normalisation, the seven
  generators and #530's compiler. Nothing here adds to them but `Tables.system`, the generated
  system as a `WellScopedSystem`, which is the supplied shape and constraints with the proof of
  (T1).
- *What is derived here*: sections 1 to 10 but for the last two theorems of section 9. They are
  about lists, integers and congruences: no value is tested, no pole enters, and no axiom of
  choice is used.
- *What the pole gives*: `centralLaws_classification_holds` is #535's
  `constraintCompiler_checked_classification_holds` at the generated system, which is #530's
  classification, which reads #520's theorems. Nothing about `P_sh` is proved again.

**What it proves,** in the order of dependence.
1. *Congruences* (`eqMod_iff_sub`, `EqMod.add`, `EqMod.neg`, `EqMod.mul_left`): equality in `Z/m`
   is a congruence for sums, negatives and multiples, and an equation is its difference being
   zero.
2. *The value of a form* (`Form.eval_add`, `Form.eval_neg`, `Form.eval_sub`, `Form.eval_coord`,
   `Form.zeroAt_sub_iff`): evaluation is additive, in the integers, so the form `l − r` of a law
   is zero at an assignment, in `Z/m`, iff the law's two sides are equal there.
3. *The normal form* (`Form.evalTerms_mergeTerms`, `Form.evalTerms_reduceTerms`,
   `Form.eval_normal`, `Form.zeroAt_normal_iff`, `Form.zeroAt_congr`, `Form.zeroAt_of_isZero`,
   `Form.zeroAt_neg_iff`): merging keeps the value, reducing keeps it in `Z/m`, so two forms with
   one normal form are zero at the same assignments. The merged terms are in increasing order of
   the coordinates (`Form.sorted_mergeTerms`, `Form.sorted_normal`), and the scope is the
   coordinates with a nonzero coefficient (`Form.coeff_normal`, `Form.mem_scope_iff`).
4. *(T2)* `centralLaws_constraint_iff_holds`: `Form.nodup_scope`, `Form.mem_scope_iff`,
   `Form.nodup_allowed`, `Form.allowed_subset`, `Form.alias_constraint` and
   `Form.constraint_holds_iff`. The relation's test on a record's tuple is the value of the normal
   form (`Form.rowValue_map`), and a record's tuple is an assignment of numbers below `m` iff the
   record is in range on the scope (`lt_of_map_mem_tuplesBelow` with #530's
   `map_mem_tuplesBelow`).
5. *The shape* (`arity_uniformShape`, `size_uniformShape`): `n` fields with `m` allowed values.
6. *The coordinates and the forms within them* (`position_lt`, `position_of_getElem?`,
   `position_eq_none_iff`, `Form.Within`, `Form.Within.scope`, `Tables.read_within`,
   `Tables.eval_read`): an unknown's form is the form of its place among the coordinates, or the
   zero form, so it reads coordinates of the record only, and its value is the record's accessor.
7. *The enumerated lists* (`mem_loop₂`, `mem_loop₃`, `mem_loop₄`, `Tables.forall_cocycleIndices`
   and its six companions): the listed indices of each law are those that pass its typing tests.
   So an index that passes them is listed (`Tables.mem_cocycleIndices` and its six companions),
   moved here from #549's `CaseTyped.CentralStrictMapProofs` at the consolidation after #549 (the
   review of #549, review 6174340533, item 8), whose names for them are their thin wrappers.
8. *(T1)* `centralLaws_wellScoped_holds`: every generated form is within the coordinates
   (`Tables.forms_within`), so every generated constraint is well-scoped (`Tables.wellScoped`);
   `Tables.system` is the `WellScopedSystem`, and #535's validation and checked compiler succeed
   on it.
9. *(T3)* `centralLaws_cocycle_holds`, `centralLaws_functor_holds`, `centralLaws_naturality_holds`,
   `centralLaws_vertical_holds`, `centralLaws_compositor_holds`,
   `centralLaws_associativity_holds`, `centralLaws_horizontal_holds` and
   `centralLaws_system_holds`: each generated form is zero iff its equation holds with the
   record's accessors (`Tables.cocycleForm_zeroAt_iff` and its six companions), each family's
   forms are zero iff its law holds (`Tables.cocycleForms_zeroAt_iff`, …), and the constraints of
   forms within the coordinates hold of a record iff the forms are zero at it
   (`Tables.holds_constraintsOf_iff`). *(T4)* `centralLaws_admitted_holds` and
   `centralLaws_classification_holds`: #535's two checked theorems at the generated system, read
   through `Tables.satisfies_iff`, `Tables.satisfies_value_iff` and `Tables.value_eq_iff`.
10. *The coordinates and the normalisation* `centralLaws_normalisation_holds`: the lists
    enumerated by loops have no element twice (`nodup_loop₂`, `nodup_loop₃`), so no unknown is a
    coordinate twice (`Tables.nodup_coordinates`); the coordinates are the unknowns that pass the
    typing tests and are no identity (`Tables.mem_coordinates_c` and its three companions); and an
    unknown that is no coordinate has the value `0` (`Tables.value_of_not_mem`).
11. *Support for the calibration*: multiples and combinations of forms (`Form.smul`,
    `Form.combine`, `Form.zeroAt_combine`, `Form.zeroAt_of_combination`); a check, computed on
    normal forms, that every form of one list is a combination of forms of another, and what it
    gives (`Form.spanCheck`, `Form.zeroAt_of_spanCheck`, `Form.reduction`); and the admitted
    values and the classes of members counted by a solved form (`Tables.admitted_iff`,
    `Tables.admitted_values`, `Tables.admitted_classes`).

**Source contract.** As in `CaseTyped.CentralLaws`: H8-15 (#58 record 7342327667), §b, l. 17 and
ll. 18–24, each law quoted at its generator; §a, l. 7 and l. 13; §c, l. 31. The review of #535
(review 6166690965), item 9: "Generate well-scoped systems by construction, prove each local
relation iff its equation, alias before complement enumeration". The review of #530 (review
6164795280), item 10: "prove satisfaction iff the supplied central coherence equations". And
#530's and #535's theorems, used as stated: `LocalConstraint.alias_eq_self`,
`map_mem_tuplesBelow`, `eq_map_of_mem_tuplesBelow`, `nodup_tuplesBelow`,
`RecordShape.satisfies_value_iff`, `RecordShape.value_eq_iff`, `RecordShape.validate_iff`,
`RecordShape.compileChecked_eq_ok_iff`, `WellScopedSystem.admitted_iff`,
`constraintCompiler_checked_admitted_holds` and
`constraintCompiler_checked_classification_holds`.

**What is not claimed.**
- Anything about the pole beyond #535's theorems, which are used as stated.
- That any tables are a strict 2-groupoid with a strict action: every theorem is about any
  `Tables`, and none uses an axiom of them.
- Anything of H8-15c, of pseudofunctors, icons or weak names, of the restricted category, or of
  dependent or higher types.
- Minimality, deduplication or a bound on the compiled family. `Form.spanCheck` is a check of
  given certificates, not a solver, and no elimination algorithm is verified.

**Choices made here.**
- *The scope is characterised through the indicator assignment*: the coefficient of a coordinate
  is the value of the form's terms at the assignment that is `1` there and `0` elsewhere, so that
  merging keeps it, and reducing keeps it in `Z/m`, by the lemmas on values.
- *Each law is unfolded by `simp only`* with the definitions of its form and of the accessors and
  the additivity of evaluation; everything else is by named lemmas, with no `omega`, so that the
  proofs use no axiom of choice.
- *A range's lack of repetition is proved here* (`nodup_range`), core's `List.nodup_range` using
  `Classical.choice`.
- *`Tables.system` is defined here*, not in the specification, because its third field is the
  proof of (T1); the specification states that such a system exists.
- *`EqMod` is given a `Decidable` instance* here, for the calibration's finite checks.

**Choice.** Two theorems use `Classical.choice`: `centralLaws_classification_holds` and
`Tables.admitted_classes`, both through #535's classification, which uses it through #520's
theorems on the pole. Every other declaration uses at most `propext` and `Quot.sound`:
`centralLaws_wellScoped_holds`, `centralLaws_constraint_iff_holds`,
`centralLaws_normalisation_holds`, the eight theorems of (T3), `centralLaws_admitted_holds` and
`Tables.admitted_values` among them.

**Ledger** (plan §4). Scope: base. Generated here: the thirteen `_holds` theorems, each with its
statement's row, which is now proved (G1.rel, given S0.* and L.encoding). Support, proved: the
lemmas on congruences, forms, positions, the enumerated lists, the generators and the coordinates
(L.encoding), the seven `Tables.mem_…Indices` moved from #549's proofs among them, those on the
shape (S0.sorts), `Tables.admitted_iff` and `Tables.admitted_values`
(L.encoding) and `Tables.admitted_classes` (G1.rel); and the definitions `Form.Sorted`,
`Form.Within`, `Form.smul`, `Form.combine`, `Form.spanCheck`, `Form.reduction` and `Tables.system`
(L.encoding). Supplied here: nothing.

**Imports.** `CaseTyped.CentralLaws`, for the statements and the supplied definitions;
`CaseTyped.ConstraintCompilerCheckedProofs`, the checked layer, for #535's theorems, and through
it `CaseTyped.ConstraintCompilerProofs`, for #530's. No calibration module is imported, and
nothing of the restricted category or of the arrow category.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

namespace CentralLaws

/-! ## 1. Congruences modulo `m` -/

/-- **Equality in `Z/m` is reflexive** (support; ledger L.encoding). -/
theorem EqMod.refl (m : Nat) (x : Int) : EqMod m x x := rfl

/-- **Equality in `Z/m` is symmetric** (support; ledger L.encoding). -/
theorem EqMod.symm {m : Nat} {x y : Int} (h : EqMod m x y) : EqMod m y x := Eq.symm h

/-- **Equality in `Z/m` is transitive** (support; ledger L.encoding). -/
theorem EqMod.trans {m : Nat} {x y z : Int} (h : EqMod m x y) (h' : EqMod m y z) :
    EqMod m x z := Eq.trans h h'

/-- **Zero in `Z/m`** (support; ledger L.encoding): an integer equals `0` in `Z/m` iff its
remainder modulo `m` is `0`. -/
theorem eqMod_zero_iff {m : Nat} {x : Int} : EqMod m x 0 ↔ x % (m : Int) = 0 := by
  show x % (m : Int) = 0 % (m : Int) ↔ _
  rw [Int.zero_emod]

/-- **An equation in `Z/m` is its difference being zero** (support; ledger L.encoding): the form
in which a law `l = r` is generated, as `l − r`. -/
theorem eqMod_iff_sub {m : Nat} {x y : Int} : EqMod m x y ↔ EqMod m (x - y) 0 :=
  Int.emod_eq_emod_iff_emod_sub_eq_zero.trans eqMod_zero_iff.symm

/-- **Sums respect equality in `Z/m`** (support; ledger L.encoding). -/
theorem EqMod.add {m : Nat} {x x' y y' : Int} (h : EqMod m x x') (h' : EqMod m y y') :
    EqMod m (x + y) (x' + y') := by
  show (x + y) % (m : Int) = (x' + y') % (m : Int)
  rw [Int.add_emod, Int.add_emod x']
  have h₁ : x % (m : Int) = x' % (m : Int) := h
  have h₂ : y % (m : Int) = y' % (m : Int) := h'
  rw [h₁, h₂]

/-- **Negatives respect equality in `Z/m`** (support; ledger L.encoding). -/
theorem EqMod.neg {m : Nat} {x x' : Int} (h : EqMod m x x') : EqMod m (-x) (-x') := by
  have h₀ : EqMod m (x - x') 0 := eqMod_iff_sub.mp h
  have h₁ : (-x - -x') = -(x - x') := by
    rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.neg_add]
  refine eqMod_iff_sub.mpr (eqMod_zero_iff.mpr ?_)
  rw [h₁]
  exact Int.emod_eq_zero_of_dvd (Int.dvd_neg.mpr (Int.dvd_of_emod_eq_zero (eqMod_zero_iff.mp h₀)))

/-- **Multiples respect equality in `Z/m`** (support; ledger L.encoding). -/
theorem EqMod.mul_left {m : Nat} (k : Int) {x x' : Int} (h : EqMod m x x') :
    EqMod m (k * x) (k * x') := by
  show (k * x) % (m : Int) = (k * x') % (m : Int)
  rw [Int.mul_emod, Int.mul_emod k x']
  have h₁ : x % (m : Int) = x' % (m : Int) := h
  rw [h₁]

/-- **A coefficient and its remainder give one multiple in `Z/m`** (support; ledger
L.encoding). -/
theorem eqMod_emod_mul (m : Nat) (k x : Int) : EqMod m (k % (m : Int) * x) (k * x) := by
  show (k % (m : Int) * x) % (m : Int) = (k * x) % (m : Int)
  rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]

/-- **A remainder is the integer, in `Z/m`** (support; ledger L.encoding). -/
theorem eqMod_emod (m : Nat) (x : Int) : EqMod m (x % (m : Int)) x := Int.emod_emod x m

namespace Form

/-! ## 2. The value of a form -/

/-- **The value of two lists of terms, one after the other** (support; ledger L.encoding). -/
theorem evalTerms_append (a : Nat → Nat) : ∀ s t : List (Nat × Int),
    evalTerms a (s ++ t) = evalTerms a s + evalTerms a t
  | [], t => (Int.zero_add _).symm
  | p :: s, t => by
      show p.2 * (a p.1 : Int) + evalTerms a (s ++ t) =
        p.2 * (a p.1 : Int) + evalTerms a s + evalTerms a t
      rw [evalTerms_append a s t, Int.add_assoc]

/-- **The value of the negated terms** (support; ledger L.encoding). -/
theorem evalTerms_neg (a : Nat → Nat) : ∀ ts : List (Nat × Int),
    evalTerms a (ts.map fun p => (p.1, -p.2)) = -evalTerms a ts
  | [] => by show (0 : Int) = -0; rw [Int.neg_zero]
  | p :: ts => by
      show -p.2 * (a p.1 : Int) + evalTerms a (ts.map fun p => (p.1, -p.2)) =
        -(p.2 * (a p.1 : Int) + evalTerms a ts)
      rw [evalTerms_neg a ts, Int.neg_add, Int.neg_mul]

/-- **The zero form has the value `0`** (support; ledger L.encoding). -/
theorem eval_zero (a : Nat → Nat) : zero.eval a = 0 := rfl

/-- **The form of a coordinate has the coordinate's value** (support; ledger L.encoding). -/
theorem eval_coord (i : Nat) (a : Nat → Nat) : (coord i).eval a = (a i : Int) := by
  show (0 : Int) + (1 * (a i : Int) + 0) = (a i : Int)
  rw [Int.zero_add, Int.add_zero, Int.one_mul]

/-- **The value of a sum of forms** (support; ledger L.encoding): the sum of the values, in the
integers. -/
theorem eval_add (f g : Form) (a : Nat → Nat) : (f + g).eval a = f.eval a + g.eval a := by
  show f.const + g.const + evalTerms a (f.terms ++ g.terms) =
    f.const + evalTerms a f.terms + (g.const + evalTerms a g.terms)
  rw [evalTerms_append, Int.add_assoc, Int.add_assoc, Int.add_left_comm g.const]

/-- **The value of the negative of a form** (support; ledger L.encoding). -/
theorem eval_neg (f : Form) (a : Nat → Nat) : (-f).eval a = -f.eval a := by
  show -f.const + evalTerms a (f.terms.map fun p => (p.1, -p.2)) =
    -(f.const + evalTerms a f.terms)
  rw [evalTerms_neg, Int.neg_add]

/-- **The value of a difference of forms** (support; ledger L.encoding): the difference of the
values, in the integers. So the form `l − r` of a law is zero at an assignment, in `Z/m`, iff the
law's two sides are equal there. -/
theorem eval_sub (f g : Form) (a : Nat → Nat) : (f - g).eval a = f.eval a - g.eval a := by
  show (f + -g).eval a = f.eval a - g.eval a
  rw [eval_add, eval_neg, Int.sub_eq_add_neg]

/-- **A difference of forms is zero iff the two forms have one value, in `Z/m`** (support; ledger
L.encoding). -/
theorem zeroAt_sub_iff (m : Nat) (f g : Form) (a : Nat → Nat) :
    (f - g).ZeroAt m a ↔ EqMod m (f.eval a) (g.eval a) := by
  show EqMod m ((f - g).eval a) 0 ↔ _
  rw [eval_sub]
  exact eqMod_iff_sub.symm

/-! ## 3. The normal form -/

/-- **Adding a term to the empty list** (support; ledger L.encoding). -/
theorem insertTerm_nil (i : Nat) (k : Int) : insertTerm i k [] = [(i, k)] := rfl

/-- **Adding a term to a list, unfolded** (support; ledger L.encoding). -/
theorem insertTerm_cons (i : Nat) (k : Int) (p : Nat × Int) (ts : List (Nat × Int)) :
    insertTerm i k (p :: ts) =
      if i < p.1 then (i, k) :: p :: ts
      else if i = p.1 then (i, p.2 + k) :: ts
      else p :: insertTerm i k ts := rfl

/-- **Adding a term adds its value** (support; ledger L.encoding; H8-15a, l. 13): the value of the
list, in the integers, is that of the term plus that of the list, whether the term is merged or
inserted. -/
theorem evalTerms_insertTerm (a : Nat → Nat) (i : Nat) (k : Int) : ∀ ts : List (Nat × Int),
    evalTerms a (insertTerm i k ts) = k * (a i : Int) + evalTerms a ts
  | [] => rfl
  | p :: ts => by
      rw [insertTerm_cons]
      by_cases h₁ : i < p.1
      · rw [ite_eq_left h₁]
        rfl
      · rw [ite_eq_right h₁]
        by_cases h₂ : i = p.1
        · rw [ite_eq_left h₂]
          show (p.2 + k) * (a i : Int) + evalTerms a ts =
            k * (a i : Int) + (p.2 * (a p.1 : Int) + evalTerms a ts)
          rw [← h₂, Int.add_mul, Int.add_comm (p.2 * (a i : Int)), Int.add_assoc]
        · rw [ite_eq_right h₂]
          show p.2 * (a p.1 : Int) + evalTerms a (insertTerm i k ts) =
            k * (a i : Int) + (p.2 * (a p.1 : Int) + evalTerms a ts)
          rw [evalTerms_insertTerm a i k ts, Int.add_left_comm]

/-- **Merging keeps the value** (support; ledger L.encoding; H8-15a, l. 13), in the integers, at
every assignment. -/
theorem evalTerms_mergeTerms (a : Nat → Nat) : ∀ ts : List (Nat × Int),
    evalTerms a (mergeTerms ts) = evalTerms a ts
  | [] => rfl
  | p :: ts => by
      show evalTerms a (insertTerm p.1 p.2 (mergeTerms ts)) =
        p.2 * (a p.1 : Int) + evalTerms a ts
      rw [evalTerms_insertTerm, evalTerms_mergeTerms a ts]

/-- **Reducing a list of terms, unfolded at a term that stays** (support; ledger L.encoding). -/
theorem reduceTerms_cons_of_ne (m : Nat) {p : Nat × Int} (ts : List (Nat × Int))
    (h : p.2 % (m : Int) ≠ 0) :
    reduceTerms m (p :: ts) = (p.1, p.2 % (m : Int)) :: reduceTerms m ts :=
  List.filter_cons_of_pos (decide_eq_true h)

/-- **Reducing a list of terms, unfolded at a term that is dropped** (support; ledger
L.encoding). -/
theorem reduceTerms_cons_of_eq (m : Nat) {p : Nat × Int} (ts : List (Nat × Int))
    (h : p.2 % (m : Int) = 0) : reduceTerms m (p :: ts) = reduceTerms m ts :=
  List.filter_cons_of_neg (by rw [decide_eq_true_iff]; exact fun h' => h' h)

/-- **Reducing keeps the value in `Z/m`** (support; ledger L.encoding): a coefficient and its
remainder give one multiple, and a dropped term is a multiple of `m`. -/
theorem evalTerms_reduceTerms (m : Nat) (a : Nat → Nat) : ∀ ts : List (Nat × Int),
    EqMod m (evalTerms a (reduceTerms m ts)) (evalTerms a ts)
  | [] => EqMod.refl m _
  | p :: ts => by
      by_cases h : p.2 % (m : Int) = 0
      · rw [reduceTerms_cons_of_eq m ts h]
        show EqMod m (evalTerms a (reduceTerms m ts)) (p.2 * (a p.1 : Int) + evalTerms a ts)
        have h₀ : EqMod m 0 (p.2 * (a p.1 : Int)) := by
          have h₁ := eqMod_emod_mul m p.2 (a p.1 : Int)
          rw [h, Int.zero_mul] at h₁
          exact h₁
        have h₂ := h₀.add (evalTerms_reduceTerms m a ts)
        rw [Int.zero_add] at h₂
        exact h₂
      · rw [reduceTerms_cons_of_ne m ts h]
        exact (eqMod_emod_mul m p.2 (a p.1 : Int)).add (evalTerms_reduceTerms m a ts)

/-- **The normal form has the form's value, in `Z/m`** (support; ledger L.encoding; H8-15a,
l. 13), at every assignment. -/
theorem eval_normal (m : Nat) (f : Form) (a : Nat → Nat) :
    EqMod m ((f.normal m).eval a) (f.eval a) := by
  show EqMod m (f.const % (m : Int) + evalTerms a (reduceTerms m (mergeTerms f.terms)))
    (f.const + evalTerms a f.terms)
  have h := (eqMod_emod m f.const).add (evalTerms_reduceTerms m a (mergeTerms f.terms))
  rw [evalTerms_mergeTerms] at h
  exact h

/-- **A form is zero where its normal form is, in `Z/m`** (support; ledger L.encoding). -/
theorem zeroAt_normal_iff (m : Nat) (f : Form) (a : Nat → Nat) :
    (f.normal m).ZeroAt m a ↔ f.ZeroAt m a :=
  ⟨fun h => (eval_normal m f a).symm.trans h, fun h => (eval_normal m f a).trans h⟩

/-- **Two forms with one normal form are zero at the same assignments, in `Z/m`** (support; ledger
L.encoding): the sense in which they count as equal. -/
theorem zeroAt_congr {m : Nat} {f g : Form} (h : f.normal m = g.normal m) (a : Nat → Nat) :
    f.ZeroAt m a ↔ g.ZeroAt m a := by
  rw [← zeroAt_normal_iff m f a, ← zeroAt_normal_iff m g a, h]

/-- **A form that is the zero form in `Z/m` is zero at every assignment** (support; ledger
L.encoding). -/
theorem zeroAt_of_isZero {m : Nat} {f : Form} (h : f.isZero m = true) (a : Nat → Nat) :
    f.ZeroAt m a := by
  have h' : f.normal m = zero := of_decide_eq_true h
  rw [← zeroAt_normal_iff m f a, h']
  exact EqMod.refl m _

/-- **The negative of a form is zero at the same assignments, in `Z/m`** (support; ledger
L.encoding). -/
theorem zeroAt_neg_iff (m : Nat) (f : Form) (a : Nat → Nat) : (-f).ZeroAt m a ↔ f.ZeroAt m a := by
  show EqMod m ((-f).eval a) 0 ↔ EqMod m (f.eval a) 0
  rw [eval_neg]
  constructor
  · intro h
    have h' := h.neg
    rw [Int.neg_neg, Int.neg_zero] at h'
    exact h'
  · intro h
    have h' := h.neg
    rw [Int.neg_zero] at h'
    exact h'

/-! ### The merged terms are sorted by coordinate -/

/-- **A list of terms in increasing order of the coordinates** (support; ledger L.encoding): each
coordinate once. -/
def Sorted (ts : List (Nat × Int)) : Prop := ts.Pairwise fun p q => p.1 < q.1

/-- **The terms after adding one** (support; ledger L.encoding): the new term's coordinate, or a
term of the list. -/
theorem mem_insertTerm {i : Nat} {k : Int} : ∀ {ts : List (Nat × Int)} {q : Nat × Int},
    q ∈ insertTerm i k ts → q.1 = i ∨ q ∈ ts
  | [], q, h => .inl (congrArg Prod.fst (List.mem_singleton.mp h))
  | p :: ts, q, h => by
      rw [insertTerm_cons] at h
      by_cases h₁ : i < p.1
      · rw [ite_eq_left h₁] at h
        rcases List.mem_cons.mp h with rfl | h
        · exact .inl rfl
        · exact .inr h
      · rw [ite_eq_right h₁] at h
        by_cases h₂ : i = p.1
        · rw [ite_eq_left h₂] at h
          rcases List.mem_cons.mp h with rfl | h
          · exact .inl rfl
          · exact .inr (List.mem_cons_of_mem _ h)
        · rw [ite_eq_right h₂] at h
          rcases List.mem_cons.mp h with rfl | h
          · exact .inr List.mem_cons_self
          · exact (mem_insertTerm h).imp id (List.mem_cons_of_mem _)

/-- **Adding a term keeps the order** (support; ledger L.encoding; H8-15a, l. 13). -/
theorem Sorted.insertTerm (i : Nat) (k : Int) : ∀ {ts : List (Nat × Int)},
    Sorted ts → Sorted (insertTerm i k ts)
  | [], _ => List.pairwise_singleton _ _
  | p :: ts, hs => by
      obtain ⟨hp, hts⟩ := List.pairwise_cons.mp hs
      rw [insertTerm_cons]
      by_cases h₁ : i < p.1
      · rw [ite_eq_left h₁]
        refine List.pairwise_cons.mpr ⟨fun q hq => ?_, hs⟩
        rcases List.mem_cons.mp hq with rfl | hq
        · exact h₁
        · exact Nat.lt_trans h₁ (hp q hq)
      · rw [ite_eq_right h₁]
        by_cases h₂ : i = p.1
        · rw [ite_eq_left h₂]
          exact List.pairwise_cons.mpr ⟨fun q hq => h₂ ▸ hp q hq, hts⟩
        · rw [ite_eq_right h₂]
          have h₃ : p.1 < i := Nat.lt_of_le_of_ne (Nat.le_of_not_lt h₁) fun e => h₂ e.symm
          refine List.pairwise_cons.mpr ⟨fun q hq => ?_, Sorted.insertTerm i k hts⟩
          rcases mem_insertTerm hq with hq | hq
          · rw [hq]
            exact h₃
          · exact hp q hq

/-- **The merged terms are in increasing order of the coordinates** (support; ledger L.encoding;
H8-15a, l. 13). -/
theorem sorted_mergeTerms : ∀ ts : List (Nat × Int), Sorted (mergeTerms ts)
  | [] => List.Pairwise.nil
  | p :: ts => (sorted_mergeTerms ts).insertTerm p.1 p.2

/-- **A term of the reduced list** (support; ledger L.encoding): a term of the list with its
coefficient reduced, which is not `0`. -/
theorem mem_reduceTerms {m : Nat} {ts : List (Nat × Int)} {q : Nat × Int} :
    q ∈ reduceTerms m ts ↔ q.2 ≠ 0 ∧ ∃ p ∈ ts, q = (p.1, p.2 % (m : Int)) := by
  show q ∈ (ts.map fun p => (p.1, p.2 % (m : Int))).filter (fun p => decide (p.2 ≠ 0)) ↔ _
  rw [List.mem_filter, List.mem_map, decide_eq_true_iff]
  constructor
  · rintro ⟨⟨p, hp, rfl⟩, hq⟩
    exact ⟨hq, p, hp, rfl⟩
  · rintro ⟨hq, p, hp, rfl⟩
    exact ⟨⟨p, hp, rfl⟩, hq⟩

/-- **Reducing keeps the order** (support; ledger L.encoding). -/
theorem Sorted.reduceTerms (m : Nat) {ts : List (Nat × Int)} (hs : Sorted ts) :
    Sorted (reduceTerms m ts) :=
  List.Pairwise.filter _ (List.Pairwise.map _ (fun _ _ h => h) hs)

/-- **The normal form's terms are in increasing order of the coordinates** (support; ledger
L.encoding). -/
theorem sorted_normal (m : Nat) (f : Form) : Sorted (f.normal m).terms :=
  (sorted_mergeTerms f.terms).reduceTerms m

/-- **A sorted list of terms has no coordinate twice** (support; ledger L.encoding). -/
theorem Sorted.nodup_coordinates {ts : List (Nat × Int)} (hs : Sorted ts) :
    (ts.map fun p => p.1).Nodup :=
  List.pairwise_map.mpr (List.Pairwise.imp (fun h => Nat.ne_of_lt h) hs)

end Form

/-- **A record's tuple that is an assignment has allowed values** (support; ledger L.encoding):
the converse of #530's `map_mem_tuplesBelow`, on any scope. -/
theorem lt_of_map_mem_tuplesBelow {a sz : Nat → Nat} : ∀ {J : List Nat},
    J.map a ∈ tuplesBelow (J.map sz) → ∀ i ∈ J, a i < sz i
  | [], _, i, hi => absurd hi List.not_mem_nil
  | j :: J, h, i, hi => by
      obtain ⟨k, u', hk, hu', he⟩ := mem_tuplesBelow_cons.mp h
      have he' : a j :: J.map a = k :: u' := he
      obtain ⟨h₁, h₂⟩ := List.cons.inj he'
      rcases List.mem_cons.mp hi with hij | hi'
      · rw [hij, h₁]
        exact hk
      · exact lt_of_map_mem_tuplesBelow (h₂ ▸ hu') i hi'

namespace Form

/-! ### The coefficient of a coordinate, and the scope -/

/-- **The terms at an indicator, when no term reads the coordinate** (support; ledger
L.encoding): the value is `0`. -/
theorem evalTerms_indicator_of_forall_ne {i : Nat} : ∀ {ts : List (Nat × Int)},
    (∀ p ∈ ts, p.1 ≠ i) → evalTerms (fun j => if j = i then 1 else 0) ts = 0
  | [], _ => rfl
  | p :: ts, h => by
      show p.2 * ((if p.1 = i then 1 else 0 : Nat) : Int) +
        evalTerms (fun j => if j = i then 1 else 0) ts = 0
      rw [ite_eq_right (h p List.mem_cons_self),
        evalTerms_indicator_of_forall_ne fun q hq => h q (List.mem_cons_of_mem _ hq)]
      show p.2 * 0 + 0 = 0
      rw [Int.mul_zero, Int.add_zero]

/-- **The terms at an indicator, in a sorted list** (support; ledger L.encoding): the value at the
indicator of a term's coordinate is the term's coefficient, the coordinate occurring once. -/
theorem evalTerms_indicator_of_mem : ∀ {ts : List (Nat × Int)}, Sorted ts →
    ∀ {p : Nat × Int}, p ∈ ts → evalTerms (fun j => if j = p.1 then 1 else 0) ts = p.2
  | [], _, _, hp => absurd hp List.not_mem_nil
  | q :: ts, hs, p, hp => by
      obtain ⟨hq, hts⟩ := List.pairwise_cons.mp hs
      show q.2 * ((if q.1 = p.1 then 1 else 0 : Nat) : Int) +
        evalTerms (fun j => if j = p.1 then 1 else 0) ts = p.2
      rcases List.mem_cons.mp hp with hpq | hp'
      · rw [hpq, ite_eq_left rfl,
          evalTerms_indicator_of_forall_ne fun r hr => Nat.ne_of_gt (hq r hr)]
        show q.2 * 1 + 0 = q.2
        rw [Int.mul_one, Int.add_zero]
      · rw [ite_eq_right (Nat.ne_of_lt (hq p hp')), evalTerms_indicator_of_mem hts hp']
        show q.2 * 0 + p.2 = p.2
        rw [Int.mul_zero, Int.zero_add]

/-- **The coefficient of a coordinate in the normal form's terms** (support; ledger L.encoding;
H8-15a, l. 13): it is the form's coefficient, in `Z/m`. Merging keeps the value at the indicator,
and reducing keeps it in `Z/m`. -/
theorem coeff_normal (m : Nat) (f : Form) (i : Nat) :
    EqMod m (evalTerms (fun j => if j = i then 1 else 0) (f.normal m).terms) (f.coeff i) := by
  have h := evalTerms_reduceTerms m (fun j => if j = i then 1 else 0) (mergeTerms f.terms)
  rw [evalTerms_mergeTerms] at h
  exact h

/-- **The scope of a form's constraint is the coordinates with a nonzero coefficient** (support;
ledger L.encoding; H8-15a, l. 13; the review of #535, item 9, "alias before complement
enumeration"): a coordinate is in the scope iff the sum of its coefficients in the form is not
zero in `Z/m`. -/
theorem mem_scope_iff (m : Nat) (f : Form) (i : Nat) :
    i ∈ (f.constraint m).scope ↔ ¬ EqMod m (f.coeff i) 0 := by
  have hc := coeff_normal m f i
  show i ∈ (f.normal m).terms.map (fun p => p.1) ↔ _
  constructor
  · intro hi hz
    obtain ⟨p, hp, hpi⟩ := List.mem_map.mp hi
    have hval := evalTerms_indicator_of_mem (sorted_normal m f) hp
    rw [hpi] at hval
    obtain ⟨hne, q, -, hq⟩ := mem_reduceTerms.mp hp
    have h0 : EqMod m p.2 0 := by
      rw [← hval]
      exact hc.trans hz
    have hp2 : p.2 = q.2 % (m : Int) := congrArg Prod.snd hq
    have hfix : p.2 % (m : Int) = p.2 := by
      rw [hp2]
      exact Int.emod_emod _ _
    exact hne (hfix ▸ eqMod_zero_iff.mp h0)
  · intro hnz
    refine Decidable.byContradiction fun hi => hnz ?_
    have h0 := evalTerms_indicator_of_forall_ne (i := i) (ts := (f.normal m).terms)
      fun p hp e => hi (List.mem_map.mpr ⟨p, hp, e⟩)
    rw [h0] at hc
    exact hc.symm

/-! ## 4. The constraint of a form means its equation (T2) -/

/-- **The value of a list of terms on a record's tuple** (support; ledger L.encoding): it is the
value of the terms at the record. -/
theorem rowValue_map (a : Nat → Nat) : ∀ ts : List (Nat × Int),
    rowValue ts ((ts.map fun p => p.1).map a) = evalTerms a ts
  | [] => rfl
  | p :: ts => by
      show p.2 * (a p.1 : Int) + rowValue ts ((ts.map fun p => p.1).map a) =
        p.2 * (a p.1 : Int) + evalTerms a ts
      rw [rowValue_map a ts]

/-- **The bounds of a form's scope** (support; ledger L.encoding): `m` at every slot. -/
theorem constraint_bounds (m : Nat) (f : Form) :
    ((f.normal m).terms.map fun _ => m) = (f.constraint m).scope.map fun _ => m := by
  show _ = ((f.normal m).terms.map fun p => p.1).map fun _ => m
  rw [List.map_map]
  rfl

/-- **A form's constraint has no coordinate twice in its scope** (support; ledger L.encoding;
H8-15a, l. 7, "distinct coordinate identities"). -/
theorem nodup_scope (m : Nat) (f : Form) : (f.constraint m).scope.Nodup :=
  (sorted_normal m f).nodup_coordinates

/-- **A form's constraint lists no row twice** (support; ledger L.encoding). -/
theorem nodup_allowed (m : Nat) (f : Form) : (f.constraint m).allowed.Nodup :=
  List.Pairwise.filter _ (nodup_tuplesBelow _)

/-- **The rows of a form's constraint are assignments of numbers below `m` to its scope**
(support; ledger L.encoding): no row has the wrong length and no entry is out of range. -/
theorem allowed_subset (m : Nat) (f : Form) :
    ∀ u ∈ (f.constraint m).allowed, u ∈ tuplesBelow ((f.constraint m).scope.map fun _ => m) := by
  intro u hu
  rw [← constraint_bounds]
  exact (List.mem_filter.mp hu).1

/-- **A form's constraint is its own aliased form** (support; ledger L.encoding; H8-15a, l. 13),
an equality of constraints: its scope has no coordinate twice, and each row has one value for
each slot (#530's `LocalConstraint.alias_eq_self`). -/
theorem alias_constraint (m : Nat) (f : Form) : (f.constraint m).alias = f.constraint m :=
  LocalConstraint.alias_eq_self (nodup_scope m f) fun s hs =>
    ⟨fun i => (slotValue (f.constraint m).scope s i).getD 0,
      eq_map_of_mem_tuplesBelow (sz := fun _ => m) (nodup_scope m f) (allowed_subset m f s hs)
        fun i k hik => by
          show (slotValue (f.constraint m).scope s i).getD 0 = k
          rw [hik]
          rfl⟩

/-- **A form's constraint holds of an assignment iff the assignment is in range on the scope and
the form is zero at it, in `Z/m`** (support; ledger L.encoding; the review of #535, item 9, "prove
each local relation iff its equation"): the assignment's tuple on the scope is an assignment of
numbers below `m` iff it is in range there, and the relation's test on that tuple is the value of
the normal form, which is the form's in `Z/m` (`Form.eval_normal`). -/
theorem constraint_holds_iff (m : Nat) (f : Form) (a : Nat → Nat) :
    (f.constraint m).Holds a ↔ (∀ i ∈ (f.constraint m).scope, a i < m) ∧ f.ZeroAt m a := by
  show ((f.normal m).terms.map fun p => p.1).map a ∈
    (tuplesBelow ((f.normal m).terms.map fun _ => m)).filter (fun u =>
      decide (((f.normal m).const + rowValue (f.normal m).terms u) % (m : Int) = 0)) ↔ _
  rw [List.mem_filter, decide_eq_true_iff, rowValue_map, constraint_bounds]
  exact and_congr ⟨lt_of_map_mem_tuplesBelow, map_mem_tuplesBelow⟩
    (eqMod_zero_iff.symm.trans (zeroAt_normal_iff m f a))

end Form

end CentralLaws

/-- **(T2) An affine constraint means its equation, proved** (generated; ledger G1.rel, given S0.*
and L.encoding; the review of #535, item 9; H8-15a, l. 13): `centralLaws_constraint_iff`, clause
by clause: `Form.nodup_scope`, `Form.mem_scope_iff`, `Form.nodup_allowed`, `Form.allowed_subset`,
`Form.alias_constraint` and `Form.constraint_holds_iff`. No axiom of choice. -/
theorem centralLaws_constraint_iff_holds : centralLaws_constraint_iff := fun m f =>
  ⟨CentralLaws.Form.nodup_scope m f, CentralLaws.Form.mem_scope_iff m f,
    CentralLaws.Form.nodup_allowed m f, CentralLaws.Form.allowed_subset m f,
    CentralLaws.Form.alias_constraint m f, CentralLaws.Form.constraint_holds_iff m f⟩

namespace CentralLaws

/-! ## 5. The record's shape -/

/-- **The arity of a product of `n + 1` uniform fields** (support; ledger S0.sorts). -/
theorem arity_uniformProduct (m : Nat) : ∀ n : Nat, (uniformProduct m n).arity = n + 1
  | 0 => rfl
  | n + 1 => by
      show 1 + (uniformProduct m n).arity = n + 1 + 1
      rw [arity_uniformProduct m n, Nat.add_comm]

/-- **The uniform shape of `n` coordinates has `n` coordinates** (support; ledger S0.sorts). -/
theorem arity_uniformShape (m : Nat) : ∀ n : Nat, (uniformShape m n).arity = n
  | 0 => rfl
  | n + 1 => arity_uniformProduct m n

/-- **The sizes of a product of `n + 1` uniform fields** (support; ledger S0.sorts): `m`, at each
of them. -/
theorem sizes_uniformProduct (m : Nat) : ∀ n : Nat,
    (uniformProduct m n).sizes = List.replicate (n + 1) m
  | 0 => rfl
  | n + 1 => by
      show [m] ++ (uniformProduct m n).sizes = List.replicate (n + 1 + 1) m
      rw [sizes_uniformProduct m n]
      rfl

/-- **An entry of a constant list** (support; ledger S0.sorts). -/
theorem getD_replicate (m : Nat) : ∀ {n i : Nat}, i < n → (List.replicate n m).getD i 0 = m
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, 0, _ => rfl
  | n + 1, i + 1, h => by
      show (List.replicate n m).getD i 0 = m
      exact getD_replicate m (Nat.lt_of_succ_lt_succ h)

/-- **Every field of the uniform shape has `m` allowed values** (support; ledger S0.sorts). -/
theorem size_uniformShape (m : Nat) : ∀ {n i : Nat}, i < n → (uniformShape m n).size i = m
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, i, h => by
      show (uniformProduct m n).sizes.getD i 0 = m
      rw [sizes_uniformProduct]
      exact getD_replicate m h

/-! ## 6. The coordinates, and the forms within them -/

/-- **A place of an unknown is a place of the list** (support; ledger L.encoding). -/
theorem position_lt {x : Unknown} : ∀ {l : List Unknown} {i : Nat},
    position x l = some i → i < l.length
  | [], _, h => nomatch h
  | y :: ys, i, h => by
      have h' : (if x = y then some 0 else (position x ys).map fun i => i + 1) = some i := h
      by_cases hxy : x = y
      · rw [ite_eq_left hxy] at h'
        cases h'
        exact Nat.zero_lt_succ _
      · rw [ite_eq_right hxy] at h'
        obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.mp h'
        exact Nat.succ_lt_succ (position_lt hj)

/-- **An unknown has no place iff it does not occur** (support; ledger L.encoding). -/
theorem position_eq_none_iff {x : Unknown} : ∀ {l : List Unknown}, position x l = none ↔ x ∉ l
  | [] => ⟨fun _ h => absurd h List.not_mem_nil, fun _ => rfl⟩
  | y :: ys => by
      show (if x = y then some 0 else (position x ys).map fun i => i + 1) = none ↔ _
      by_cases hxy : x = y
      · rw [ite_eq_left hxy]
        exact ⟨fun h => (nomatch h), fun h => absurd (by rw [hxy]; exact List.mem_cons_self) h⟩
      · rw [ite_eq_right hxy, Option.map_eq_none_iff, position_eq_none_iff, List.mem_cons]
        exact ⟨fun h h' => h (h'.resolve_left hxy), fun h h' => h (.inr h')⟩

/-- **The unknown at its place** (support; ledger L.encoding). -/
theorem getElem?_of_position {x : Unknown} : ∀ {l : List Unknown} {i : Nat},
    position x l = some i → l[i]? = some x
  | [], _, h => nomatch h
  | y :: ys, i, h => by
      have h' : (if x = y then some 0 else (position x ys).map fun i => i + 1) = some i := h
      by_cases hxy : x = y
      · rw [ite_eq_left hxy] at h'
        cases h'
        rw [hxy]
        rfl
      · rw [ite_eq_right hxy] at h'
        obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.mp h'
        exact List.getElem?_cons_succ.trans (getElem?_of_position hj)

/-- **In a list without repetition, the place of the `i`-th unknown is `i`** (support; ledger
L.encoding). -/
theorem position_of_getElem? {x : Unknown} : ∀ {l : List Unknown}, l.Nodup → ∀ {i : Nat},
    l[i]? = some x → position x l = some i
  | [], _, _, h => nomatch h
  | y :: ys, hl, i, h => by
      obtain ⟨hy, hys⟩ := List.nodup_cons.mp hl
      show (if x = y then some 0 else (position x ys).map fun i => i + 1) = some i
      cases i with
      | zero =>
          have hxy : y = x := Option.some.inj (List.getElem?_cons_zero.symm.trans h)
          rw [ite_eq_left hxy.symm]
      | succ i =>
          have h' : ys[i]? = some x := List.getElem?_cons_succ.symm.trans h
          have hxy : x ≠ y := fun e => hy (e ▸ List.mem_of_getElem? h')
          rw [ite_eq_right hxy, position_of_getElem? hys h']
          rfl

namespace Form

/-- **A form within the first `n` coordinates** (support; ledger L.encoding): every term reads a
coordinate below `n`. -/
def Within (n : Nat) (f : Form) : Prop := ∀ p ∈ f.terms, p.1 < n

/-- **The zero form reads no coordinate** (support; ledger L.encoding). -/
theorem within_zero (n : Nat) : zero.Within n := fun _ h => absurd h List.not_mem_nil

/-- **The form of a coordinate reads it** (support; ledger L.encoding). -/
theorem within_coord {n i : Nat} (h : i < n) : (coord i).Within n := fun p hp => by
  rw [List.mem_singleton.mp hp]
  exact h

/-- **A sum of forms within the coordinates is within them** (support; ledger L.encoding). -/
theorem Within.add {n : Nat} {f g : Form} (hf : f.Within n) (hg : g.Within n) :
    (f + g).Within n := fun p hp =>
  (List.mem_append.mp (show p ∈ f.terms ++ g.terms from hp)).elim (hf p) (hg p)

/-- **The negative of a form within the coordinates is within them** (support; ledger
L.encoding). -/
theorem Within.neg {n : Nat} {f : Form} (hf : f.Within n) : (-f).Within n := fun p hp => by
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (show p ∈ f.terms.map fun p => (p.1, -p.2) from hp)
  exact hf q hq

/-- **A difference of forms within the coordinates is within them** (support; ledger
L.encoding). -/
theorem Within.sub {n : Nat} {f g : Form} (hf : f.Within n) (hg : g.Within n) :
    (f - g).Within n := Within.add hf hg.neg

/-- **The scope of a form within the coordinates is within them** (support; ledger L.encoding;
H8-15a, l. 7, "scope J⊆I"): a coordinate of the scope has a nonzero coefficient
(`Form.mem_scope_iff`), so some term reads it. -/
theorem Within.scope {n m : Nat} {f : Form} (hf : f.Within n) :
    ∀ i ∈ (f.constraint m).scope, i < n := by
  intro i hi
  refine Nat.lt_of_not_le fun hle => (mem_scope_iff m f i).mp hi ?_
  have h0 : f.coeff i = 0 := evalTerms_indicator_of_forall_ne fun p hp e =>
    Nat.not_le_of_lt (hf p hp) (e ▸ hle)
  rw [h0]
  exact EqMod.refl m 0

end Form

namespace Tables

/-- **An unknown that is a coordinate reads as that coordinate's form** (support; ledger
L.encoding). -/
theorem read_of_slot_some (T : Tables) {x : Unknown} {i : Nat} (h : T.slot x = some i) :
    T.read x = Form.coord i := by
  show (match T.slot x with
    | some i => Form.coord i
    | none => Form.zero) = _
  rw [h]

/-- **An unknown that is no coordinate reads as the zero form** (support; ledger L.encoding;
H8-15c, l. 31, "Identity-normal fields may be literal zeros"). -/
theorem read_of_slot_none (T : Tables) {x : Unknown} (h : T.slot x = none) :
    T.read x = Form.zero := by
  show (match T.slot x with
    | some i => Form.coord i
    | none => Form.zero) = _
  rw [h]

/-- **The value of an unknown that is a coordinate** (support; ledger L.encoding). -/
theorem value_of_slot_some (T : Tables) (a : Nat → Nat) {x : Unknown} {i : Nat}
    (h : T.slot x = some i) : T.value a x = (a i : Int) := by
  show (match T.slot x with
    | some i => (a i : Int)
    | none => 0) = _
  rw [h]

/-- **The value of an unknown that is no coordinate** (support; ledger L.encoding): `0`. -/
theorem value_of_slot_none (T : Tables) (a : Nat → Nat) {x : Unknown} (h : T.slot x = none) :
    T.value a x = 0 := by
  show (match T.slot x with
    | some i => (a i : Int)
    | none => 0) = _
  rw [h]

/-- **An unknown's form has the unknown's value** (support; ledger L.encoding): the affine form
of an unknown, at a record, is the record's accessor. -/
theorem eval_read (T : Tables) (a : Nat → Nat) (x : Unknown) :
    (T.read x).eval a = T.value a x := by
  cases h : T.slot x with
  | some i => rw [T.read_of_slot_some h, T.value_of_slot_some a h, Form.eval_coord]
  | none => rw [T.read_of_slot_none h, T.value_of_slot_none a h, Form.eval_zero]

/-- **An unknown's form is within the coordinates** (support; ledger L.encoding): by
construction, a form of the generators reads coordinates of the record only. -/
theorem read_within (T : Tables) (x : Unknown) : (T.read x).Within T.coordinates.length := by
  cases h : T.slot x with
  | some i =>
      rw [T.read_of_slot_some h]
      exact Form.within_coord (position_lt h)
  | none =>
      rw [T.read_of_slot_none h]
      exact Form.within_zero _

end Tables

/-! ## 7. The lists that the generators enumerate -/

/-- **A list enumerated by two loops** (support; ledger L.encoding): an outer index below `n₁`,
then the inner indices below `n₂` that pass a test. -/
theorem mem_loop₂ {α : Type} {n₁ n₂ : Nat} {p : Nat → Nat → Bool} {g : Nat → Nat → α} {e : α} :
    e ∈ (List.range n₁).flatMap (fun x =>
        ((List.range n₂).filter fun y => p x y).map fun y => g x y) ↔
      ∃ x y, x < n₁ ∧ y < n₂ ∧ p x y = true ∧ g x y = e := by
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨x, hx, he⟩
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp he
    obtain ⟨hy₁, hy₂⟩ := List.mem_filter.mp hy
    exact ⟨x, y, List.mem_range.mp hx, List.mem_range.mp hy₁, hy₂, rfl⟩
  · rintro ⟨x, y, hx, hy, hp, rfl⟩
    exact ⟨x, List.mem_range.mpr hx, List.mem_map.mpr
      ⟨y, List.mem_filter.mpr ⟨List.mem_range.mpr hy, hp⟩, rfl⟩⟩

/-- **A list enumerated by three loops** (support; ledger L.encoding). -/
theorem mem_loop₃ {α : Type} {n₁ n₂ n₃ : Nat} {p : Nat → Nat → Nat → Bool}
    {g : Nat → Nat → Nat → α} {e : α} :
    e ∈ (List.range n₁).flatMap (fun x => (List.range n₂).flatMap fun y =>
        ((List.range n₃).filter fun z => p x y z).map fun z => g x y z) ↔
      ∃ x y z, x < n₁ ∧ y < n₂ ∧ z < n₃ ∧ p x y z = true ∧ g x y z = e := by
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨x, hx, he⟩
    obtain ⟨y, z, hy, hz, hp, rfl⟩ := mem_loop₂.mp he
    exact ⟨x, y, z, List.mem_range.mp hx, hy, hz, hp, rfl⟩
  · rintro ⟨x, y, z, hx, hy, hz, hp, rfl⟩
    exact ⟨x, List.mem_range.mpr hx, mem_loop₂.mpr ⟨y, z, hy, hz, hp, rfl⟩⟩

/-- **A list enumerated by four loops** (support; ledger L.encoding). -/
theorem mem_loop₄ {α : Type} {n₁ n₂ n₃ n₄ : Nat} {p : Nat → Nat → Nat → Nat → Bool}
    {g : Nat → Nat → Nat → Nat → α} {e : α} :
    e ∈ (List.range n₁).flatMap (fun x => (List.range n₂).flatMap fun y =>
        (List.range n₃).flatMap fun z =>
          ((List.range n₄).filter fun w => p x y z w).map fun w => g x y z w) ↔
      ∃ x y z w, x < n₁ ∧ y < n₂ ∧ z < n₃ ∧ w < n₄ ∧ p x y z w = true ∧ g x y z w = e := by
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨x, hx, he⟩
    obtain ⟨y, z, w, hy, hz, hw, hp, rfl⟩ := mem_loop₃.mp he
    exact ⟨x, y, z, w, List.mem_range.mp hx, hy, hz, hw, hp, rfl⟩
  · rintro ⟨x, y, z, w, hx, hy, hz, hw, hp, rfl⟩
    exact ⟨x, List.mem_range.mpr hx, mem_loop₃.mpr ⟨y, z, w, hy, hz, hw, hp, rfl⟩⟩

namespace Tables

/-- **The well-typed indices of the cocycle law** (support; ledger L.encoding): a property holds
at every listed index iff it holds at every composable triple of arrows. -/
theorem forall_cocycleIndices (T : Tables) (P : Nat → Nat → Nat → Prop) :
    (∀ i ∈ T.cocycleIndices, P i.1 i.2.1 i.2.2) ↔
      ∀ h k l, h < T.arrows → k < T.arrows → l < T.arrows →
        T.composable k h = true → T.composable l k = true → P h k l := by
  constructor
  · intro H h k l hh hk hl h₁ h₂
    exact H (h, k, l) (mem_loop₃.mpr ⟨h, k, l, hh, hk, hl,
      Bool.and_eq_true_iff.mpr ⟨h₁, h₂⟩, rfl⟩)
  · intro H i hi
    obtain ⟨h, k, l, hh, hk, hl, hp, rfl⟩ := mem_loop₃.mp hi
    obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp hp
    exact H h k l hh hk hl h₁ h₂

/-- **The well-typed indices of the functor law** (support; ledger L.encoding). -/
theorem forall_functorIndices (T : Tables) (P : Nat → Nat → Nat → Prop) :
    (∀ i ∈ T.functorIndices, P i.1 i.2.1 i.2.2) ↔
      ∀ u h k, u < T.cells1 → h < T.arrows → k < T.arrows →
        T.arrowOver u h = true → T.composable k h = true → P u h k := by
  constructor
  · intro H u h k hu hh hk h₁ h₂
    exact H (u, h, k) (mem_loop₃.mpr ⟨u, h, k, hu, hh, hk,
      Bool.and_eq_true_iff.mpr ⟨h₁, h₂⟩, rfl⟩)
  · intro H i hi
    obtain ⟨u, h, k, hu, hh, hk, hp, rfl⟩ := mem_loop₃.mp hi
    obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp hp
    exact H u h k hu hh hk h₁ h₂

/-- **The well-typed indices of the naturality law** (support; ledger L.encoding). -/
theorem forall_naturalityIndices (T : Tables) (P : Nat → Nat → Prop) :
    (∀ i ∈ T.naturalityIndices, P i.1 i.2) ↔
      ∀ θ h, θ < T.cells2 → h < T.arrows → T.arrowOver (T.src2 θ) h = true → P θ h := by
  constructor
  · intro H θ h hθ hh h₁
    exact H (θ, h) (mem_loop₂.mpr ⟨θ, h, hθ, hh, h₁, rfl⟩)
  · intro H i hi
    obtain ⟨θ, h, hθ, hh, hp, rfl⟩ := mem_loop₂.mp hi
    exact H θ h hθ hh hp

/-- **The well-typed indices of the vertical law** (support; ledger L.encoding). -/
theorem forall_verticalIndices (T : Tables) (P : Nat → Nat → Nat → Prop) :
    (∀ i ∈ T.verticalIndices, P i.1 i.2.1 i.2.2) ↔
      ∀ θ η p, θ < T.cells2 → η < T.cells2 → p < T.points →
        T.composable2 η θ = true → T.pointOver (T.src2 θ) p = true → P θ η p := by
  constructor
  · intro H θ η p hθ hη hp h₁ h₂
    exact H (θ, η, p) (mem_loop₃.mpr ⟨θ, η, p, hθ, hη, hp,
      Bool.and_eq_true_iff.mpr ⟨h₁, h₂⟩, rfl⟩)
  · intro H i hi
    obtain ⟨θ, η, p, hθ, hη, hp, hq, rfl⟩ := mem_loop₃.mp hi
    obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp hq
    exact H θ η p hθ hη hp h₁ h₂

/-- **The well-typed indices of the compositor naturality law** (support; ledger L.encoding). -/
theorem forall_compositorIndices (T : Tables) (P : Nat → Nat → Nat → Prop) :
    (∀ i ∈ T.compositorIndices, P i.1 i.2.1 i.2.2) ↔
      ∀ w u h, w < T.cells1 → u < T.cells1 → h < T.arrows →
        T.composable1 w u = true → T.arrowOver u h = true → P w u h := by
  constructor
  · intro H w u h hw hu hh h₁ h₂
    exact H (w, u, h) (mem_loop₃.mpr ⟨w, u, h, hw, hu, hh,
      Bool.and_eq_true_iff.mpr ⟨h₁, h₂⟩, rfl⟩)
  · intro H i hi
    obtain ⟨w, u, h, hw, hu, hh, hp, rfl⟩ := mem_loop₃.mp hi
    obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp hp
    exact H w u h hw hu hh h₁ h₂

/-- **The well-typed indices of the associativity law** (support; ledger L.encoding). -/
theorem forall_associativityIndices (T : Tables) (P : Nat → Nat → Nat → Nat → Prop) :
    (∀ i ∈ T.associativityIndices, P i.1 i.2.1 i.2.2.1 i.2.2.2) ↔
      ∀ v w u p, v < T.cells1 → w < T.cells1 → u < T.cells1 → p < T.points →
        T.composable1 v w = true → T.composable1 w u = true → T.pointOver u p = true →
          P v w u p := by
  constructor
  · intro H v w u p hv hw hu hp h₁ h₂ h₃
    exact H (v, w, u, p) (mem_loop₄.mpr ⟨v, w, u, p, hv, hw, hu, hp,
      Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨h₁, h₂⟩, h₃⟩, rfl⟩)
  · intro H i hi
    obtain ⟨v, w, u, p, hv, hw, hu, hp, hq, rfl⟩ := mem_loop₄.mp hi
    obtain ⟨h₁₂, h₃⟩ := Bool.and_eq_true_iff.mp hq
    obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp h₁₂
    exact H v w u p hv hw hu hp h₁ h₂ h₃

/-- **The well-typed indices of the horizontal law** (support; ledger L.encoding). -/
theorem forall_horizontalIndices (T : Tables) (P : Nat → Nat → Nat → Prop) :
    (∀ i ∈ T.horizontalIndices, P i.1 i.2.1 i.2.2) ↔
      ∀ η θ p, η < T.cells2 → θ < T.cells2 → p < T.points →
        T.composable1 (T.src2 η) (T.src2 θ) = true → T.pointOver (T.src2 θ) p = true →
          P η θ p := by
  constructor
  · intro H η θ p hη hθ hp h₁ h₂
    exact H (η, θ, p) (mem_loop₃.mpr ⟨η, θ, p, hη, hθ, hp,
      Bool.and_eq_true_iff.mpr ⟨h₁, h₂⟩, rfl⟩)
  · intro H i hi
    obtain ⟨η, θ, p, hη, hθ, hp, hq, rfl⟩ := mem_loop₃.mp hi
    obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp hq
    exact H η θ p hη hθ hp h₁ h₂

/-! ### An index from its typing tests

Each family's `forall_…Indices`, read at membership: moved here from #549's
`CaseTyped.CentralStrictMapProofs`, whose names for them, `CentralStrictMaps.mem_…Indices`, are
their thin wrappers. -/

/-- **A composable triple of arrows is a cocycle index** (support; ledger L.encoding):
`forall_cocycleIndices`, read at membership. -/
theorem mem_cocycleIndices {T : Tables} {h k l : Nat} (hh : h < T.arrows) (hk : k < T.arrows)
    (hl : l < T.arrows) (h₁ : T.composable k h = true) (h₂ : T.composable l k = true) :
    (h, k, l) ∈ T.cocycleIndices :=
  (T.forall_cocycleIndices fun h k l => (h, k, l) ∈ T.cocycleIndices).mp (fun _ hi => hi)
    h k l hh hk hl h₁ h₂

/-- **A functor index, from its typing tests** (support; ledger L.encoding). -/
theorem mem_functorIndices {T : Tables} {u h k : Nat} (hu : u < T.cells1) (hh : h < T.arrows)
    (hk : k < T.arrows) (h₁ : T.arrowOver u h = true) (h₂ : T.composable k h = true) :
    (u, h, k) ∈ T.functorIndices :=
  (T.forall_functorIndices fun u h k => (u, h, k) ∈ T.functorIndices).mp (fun _ hi => hi)
    u h k hu hh hk h₁ h₂

/-- **A naturality index, from its typing test** (support; ledger L.encoding). -/
theorem mem_naturalityIndices {T : Tables} {θ h : Nat} (hθ : θ < T.cells2) (hh : h < T.arrows)
    (h₁ : T.arrowOver (T.src2 θ) h = true) : (θ, h) ∈ T.naturalityIndices :=
  (T.forall_naturalityIndices fun θ h => (θ, h) ∈ T.naturalityIndices).mp (fun _ hi => hi)
    θ h hθ hh h₁

/-- **A vertical index, from its typing tests** (support; ledger L.encoding). -/
theorem mem_verticalIndices {T : Tables} {θ η p : Nat} (hθ : θ < T.cells2) (hη : η < T.cells2)
    (hp : p < T.points) (h₁ : T.composable2 η θ = true)
    (h₂ : T.pointOver (T.src2 θ) p = true) : (θ, η, p) ∈ T.verticalIndices :=
  (T.forall_verticalIndices fun θ η p => (θ, η, p) ∈ T.verticalIndices).mp (fun _ hi => hi)
    θ η p hθ hη hp h₁ h₂

/-- **A compositor naturality index, from its typing tests** (support; ledger L.encoding). -/
theorem mem_compositorIndices {T : Tables} {w u h : Nat} (hw : w < T.cells1) (hu : u < T.cells1)
    (hh : h < T.arrows) (h₁ : T.composable1 w u = true) (h₂ : T.arrowOver u h = true) :
    (w, u, h) ∈ T.compositorIndices :=
  (T.forall_compositorIndices fun w u h => (w, u, h) ∈ T.compositorIndices).mp
    (fun _ hi => hi) w u h hw hu hh h₁ h₂

/-- **An associativity index, from its typing tests** (support; ledger L.encoding). -/
theorem mem_associativityIndices {T : Tables} {v w u p : Nat} (hv : v < T.cells1)
    (hw : w < T.cells1) (hu : u < T.cells1) (hp : p < T.points) (h₁ : T.composable1 v w = true)
    (h₂ : T.composable1 w u = true) (h₃ : T.pointOver u p = true) :
    (v, w, u, p) ∈ T.associativityIndices :=
  (T.forall_associativityIndices fun v w u p => (v, w, u, p) ∈ T.associativityIndices).mp
    (fun _ hi => hi) v w u p hv hw hu hp h₁ h₂ h₃

/-- **A horizontal index, from its typing tests** (support; ledger L.encoding). -/
theorem mem_horizontalIndices {T : Tables} {η θ p : Nat} (hη : η < T.cells2) (hθ : θ < T.cells2)
    (hp : p < T.points) (h₁ : T.composable1 (T.src2 η) (T.src2 θ) = true)
    (h₂ : T.pointOver (T.src2 θ) p = true) : (η, θ, p) ∈ T.horizontalIndices :=
  (T.forall_horizontalIndices fun η θ p => (η, θ, p) ∈ T.horizontalIndices).mp
    (fun _ hi => hi) η θ p hη hθ hp h₁ h₂

/-! ### The generated forms read coordinates of the record only -/

/-- **A cocycle form is within the coordinates** (support; ledger L.encoding). -/
theorem cocycleForm_within (T : Tables) (h k l : Nat) :
    (T.cocycleForm h k l).Within T.coordinates.length :=
  Form.Within.sub (Form.Within.add (T.read_within _) (T.read_within _))
    (Form.Within.add (T.read_within _) (T.read_within _))

/-- **A functor form is within the coordinates** (support; ledger L.encoding). -/
theorem functorForm_within (T : Tables) (u h k : Nat) :
    (T.functorForm u h k).Within T.coordinates.length :=
  Form.Within.sub
    (Form.Within.sub (Form.Within.add (T.read_within _) (T.read_within _)) (T.read_within _))
    (Form.Within.sub (T.read_within _) (T.read_within _))

/-- **A naturality form is within the coordinates** (support; ledger L.encoding). -/
theorem naturalityForm_within (T : Tables) (θ h : Nat) :
    (T.naturalityForm θ h).Within T.coordinates.length :=
  Form.Within.sub (Form.Within.sub (T.read_within _) (T.read_within _))
    (Form.Within.sub
      (Form.Within.add (Form.Within.sub (T.read_within _) (T.read_within _)) (T.read_within _))
      (T.read_within _))

/-- **A vertical form is within the coordinates** (support; ledger L.encoding). -/
theorem verticalForm_within (T : Tables) (θ η p : Nat) :
    (T.verticalForm θ η p).Within T.coordinates.length :=
  Form.Within.sub (T.read_within _)
    (Form.Within.add (Form.Within.add (T.read_within _) (T.read_within _)) (T.read_within _))

/-- **A compositor naturality form is within the coordinates** (support; ledger L.encoding). -/
theorem compositorForm_within (T : Tables) (w u h : Nat) :
    (T.compositorForm w u h).Within T.coordinates.length :=
  Form.Within.sub
    (Form.Within.sub (Form.Within.sub (T.read_within _) (T.read_within _)) (T.read_within _))
    (Form.Within.sub (T.read_within _) (T.read_within _))

/-- **An associativity form is within the coordinates** (support; ledger L.encoding). -/
theorem associativityForm_within (T : Tables) (v w u p : Nat) :
    (T.associativityForm v w u p).Within T.coordinates.length :=
  Form.Within.sub (Form.Within.add (T.read_within _) (T.read_within _))
    (Form.Within.add (T.read_within _) (T.read_within _))

/-- **A horizontal form is within the coordinates** (support; ledger L.encoding). -/
theorem horizontalForm_within (T : Tables) (η θ p : Nat) :
    (T.horizontalForm η θ p).Within T.coordinates.length :=
  Form.Within.sub
    (Form.Within.sub
      (Form.Within.add
        (Form.Within.add (Form.Within.add (T.read_within _) (T.read_within _))
          (T.read_within _))
        (T.read_within _))
      (T.read_within _))
    (Form.Within.sub (T.read_within _) (T.read_within _))

/-- **A property of the generated forms, family by family** (support; ledger L.encoding): it
holds of every generated form iff it holds of every form of each of the seven families. -/
theorem forall_forms_iff (T : Tables) (P : Form → Prop) :
    (∀ f ∈ T.forms, P f) ↔
      (∀ f ∈ T.cocycleForms, P f) ∧ (∀ f ∈ T.functorForms, P f) ∧
        (∀ f ∈ T.naturalityForms, P f) ∧ (∀ f ∈ T.verticalForms, P f) ∧
        (∀ f ∈ T.compositorForms, P f) ∧ (∀ f ∈ T.associativityForms, P f) ∧
        (∀ f ∈ T.horizontalForms, P f) := by
  show (∀ f ∈ T.cocycleForms ++ T.functorForms ++ T.naturalityForms ++ T.verticalForms ++
    T.compositorForms ++ T.associativityForms ++ T.horizontalForms, P f) ↔ _
  rw [List.forall_mem_append, List.forall_mem_append, List.forall_mem_append,
    List.forall_mem_append, List.forall_mem_append, List.forall_mem_append]
  exact ⟨fun ⟨⟨⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₅⟩, h₆⟩, h₇⟩ => ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩,
    fun ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ => ⟨⟨⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₅⟩, h₆⟩, h₇⟩⟩

/-- **Every generated form is within the coordinates** (support; ledger L.encoding; the review of
#535, item 9, "Generate well-scoped systems by construction"): an unknown's form is the form of
its place among the coordinates, or the zero form. -/
theorem forms_within (T : Tables) : ∀ f ∈ T.forms, f.Within T.coordinates.length :=
  (T.forall_forms_iff _).mpr
    ⟨List.forall_mem_map.mpr fun _ _ => T.cocycleForm_within _ _ _,
      List.forall_mem_map.mpr fun _ _ => T.functorForm_within _ _ _,
      List.forall_mem_map.mpr fun _ _ => T.naturalityForm_within _ _,
      List.forall_mem_map.mpr fun _ _ => T.verticalForm_within _ _ _,
      List.forall_mem_map.mpr fun _ _ => T.compositorForm_within _ _ _,
      List.forall_mem_map.mpr fun _ _ => T.associativityForm_within _ _ _ _,
      List.forall_mem_map.mpr fun _ _ => T.horizontalForm_within _ _ _⟩

/-! ## 8. The generated system is well-scoped (T1) -/

/-- **The record's shape has one field for each coordinate** (support; ledger S0.sorts). -/
theorem arity_shape (T : Tables) : T.shape.arity = T.coordinates.length :=
  arity_uniformShape _ _

/-- **Every field of the record's shape has `m` allowed values** (support; ledger S0.sorts). -/
theorem size_shape (T : Tables) {i : Nat} (h : i < T.coordinates.length) :
    T.shape.size i = T.modulus :=
  size_uniformShape _ h

/-- **A record of the tables has an allowed value at every field** (support; ledger
L.encoding). -/
theorem isRecord_iff (T : Tables) (a : Nat → Nat) :
    T.IsRecord a ↔ ∀ i, i < T.shape.arity → a i < T.shape.size i := by
  rw [T.arity_shape]
  exact forall_congr' fun i => imp_congr_right fun hi => by rw [T.size_shape hi]

/-- **The constraints of forms within the coordinates are well-scoped** (support; ledger
L.encoding; H8-15a, l. 7, "scope J⊆I"). -/
theorem wellScoped_constraintsOf (T : Tables) {fs : List Form}
    (hfs : ∀ f ∈ fs, f.Within T.coordinates.length) :
    ∀ c ∈ T.constraintsOf fs, c.WellScoped T.shape := by
  intro c hc i hi
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hc
  rw [T.arity_shape]
  exact (hfs f hf).scope i hi

/-- **Every generated constraint is well-scoped** (support; ledger L.encoding; the review of
#535, item 9). -/
theorem wellScoped (T : Tables) : ∀ c ∈ T.constraints, c.WellScoped T.shape :=
  T.wellScoped_constraintsOf T.forms_within

/-- **The generated system, a `WellScopedSystem`** (support; ledger L.encoding; the review of
#535, item 9: "Generate well-scoped systems by construction"; the review of #530, item 3, "make
the safe entry point take a well-scoped system"): the record's shape, the generated constraints,
and the proof that each reads coordinates of the shape only (`Tables.wellScoped`). It is supplied
data with a proof about it, the input of #535's checked compiler. -/
def system (T : Tables) : WellScopedSystem := ⟨T.shape, T.constraints, T.wellScoped⟩

/-- **The rows of a generated constraint are assignments of allowed values to its scope**
(support; ledger L.encoding): with `Form.allowed_subset`, every field of the scope having `m`
allowed values. -/
theorem allowed_assignments (T : Tables) {f : Form} (hf : f.Within T.coordinates.length) :
    ∀ u ∈ (f.constraint T.modulus).allowed,
      u ∈ T.shape.assignments (f.constraint T.modulus).scope := by
  intro u hu
  show u ∈ tuplesBelow ((f.constraint T.modulus).scope.map T.shape.size)
  have hmap : (f.constraint T.modulus).scope.map T.shape.size =
      (f.constraint T.modulus).scope.map fun _ => T.modulus :=
    List.map_congr_left fun i hi => T.size_shape (hf.scope i hi)
  rw [hmap]
  exact Form.allowed_subset T.modulus f u hu

end Tables

end CentralLaws

/-- **(T1) The generated system is well-scoped by construction, proved** (generated; ledger
G1.rel, given S0.* and L.encoding; the review of #535, item 9; H8-15a, l. 7):
`centralLaws_wellScoped`. The shape is uniform (`CentralLaws.Tables.arity_shape`,
`CentralLaws.Tables.size_shape`); every generated form reads coordinates of the record only
(`CentralLaws.Tables.forms_within`), so its scope does (`CentralLaws.Form.Within.scope`); the
rows are those of `centralLaws_constraint_iff`; the system is `CentralLaws.Tables.system`; and
the validation and the checked compiler succeed by #535's `RecordShape.validate_iff` and
`RecordShape.compileChecked_eq_ok_iff`. No axiom of choice. -/
theorem centralLaws_wellScoped_holds : centralLaws_wellScoped := fun T =>
  ⟨T.arity_shape, fun _ hi => T.size_shape hi, T.wellScoped,
    fun c hc => by
      obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hc
      exact ⟨CentralLaws.Form.nodup_scope _ f, CentralLaws.Form.nodup_allowed _ f,
        T.allowed_assignments (T.forms_within f hf)⟩,
    ⟨T.system, rfl, rfl⟩,
    (RecordShape.validate_iff T.shape T.constraints).mpr T.wellScoped,
    (RecordShape.compileChecked_eq_ok_iff T.shape T.constraints _).mpr ⟨T.wellScoped, rfl⟩⟩

namespace CentralLaws

namespace Tables

/-! ## 9. Each family means its law (T3) -/

/-- **The constraints of forms within the coordinates hold of a record iff the forms are zero at
it** (support; ledger L.encoding): `Form.constraint_holds_iff`, the record being in range on every
scope. -/
theorem holds_constraintsOf_iff (T : Tables) {fs : List Form}
    (hfs : ∀ f ∈ fs, f.Within T.coordinates.length) {a : Nat → Nat} (ha : T.IsRecord a) :
    (∀ c ∈ T.constraintsOf fs, c.Holds a) ↔ ∀ f ∈ fs, f.ZeroAt T.modulus a := by
  show (∀ c ∈ fs.map (Form.constraint T.modulus), c.Holds a) ↔ _
  rw [List.forall_mem_map]
  refine forall_congr' fun f => imp_congr_right fun hf => ?_
  rw [Form.constraint_holds_iff]
  exact ⟨fun h => h.2, fun h => ⟨fun i hi => ha i ((hfs f hf).scope i hi), h⟩⟩

/-- **The seven families are within the coordinates** (support; ledger L.encoding). -/
theorem families_within (T : Tables) :
    (∀ f ∈ T.cocycleForms, f.Within T.coordinates.length) ∧
      (∀ f ∈ T.functorForms, f.Within T.coordinates.length) ∧
      (∀ f ∈ T.naturalityForms, f.Within T.coordinates.length) ∧
      (∀ f ∈ T.verticalForms, f.Within T.coordinates.length) ∧
      (∀ f ∈ T.compositorForms, f.Within T.coordinates.length) ∧
      (∀ f ∈ T.associativityForms, f.Within T.coordinates.length) ∧
      (∀ f ∈ T.horizontalForms, f.Within T.coordinates.length) :=
  (T.forall_forms_iff _).mp T.forms_within

/-- **A cocycle form is zero iff the cocycle equation holds at its index** (support; ledger
L.encoding; H8-15b, l. 18), in `Z/m`, with the record's accessors. -/
theorem cocycleForm_zeroAt_iff (T : Tables) (a : Nat → Nat) (h k l : Nat) :
    (T.cocycleForm h k l).ZeroAt T.modulus a ↔
      EqMod T.modulus (T.c a k h + T.c a l (T.comp k h)) (T.c a l k + T.c a (T.comp l k) h) := by
  simp only [cocycleForm, cForm, c, Form.zeroAt_sub_iff, Form.eval_add, eval_read]

/-- **A functor form is zero iff the functor equation holds at its index** (support; ledger
L.encoding; H8-15b, l. 19). -/
theorem functorForm_zeroAt_iff (T : Tables) (a : Nat → Nat) (u h k : Nat) :
    (T.functorForm u h k).ZeroAt T.modulus a ↔
      EqMod T.modulus (T.b a u k + T.b a u h - T.b a u (T.comp k h))
        (T.c a k h - T.c a (T.actArr u k) (T.actArr u h)) := by
  simp only [functorForm, cForm, bForm, c, b, Form.zeroAt_sub_iff, Form.eval_add, Form.eval_sub,
    eval_read]

/-- **A naturality form is zero iff the naturality equation holds at its index** (support; ledger
L.encoding; H8-15b, l. 20). -/
theorem naturalityForm_zeroAt_iff (T : Tables) (a : Nat → Nat) (θ h : Nat) :
    (T.naturalityForm θ h).ZeroAt T.modulus a ↔
      EqMod T.modulus (T.b a (T.tgt2 θ) h - T.b a (T.src2 θ) h)
        (T.z a θ (T.tgt h) - T.z a θ (T.src h) +
            T.c a (T.actCell θ (T.tgt h)) (T.actArr (T.src2 θ) h) -
          T.c a (T.actArr (T.tgt2 θ) h) (T.actCell θ (T.src h))) := by
  simp only [naturalityForm, cForm, bForm, zForm, c, b, z, Form.zeroAt_sub_iff, Form.eval_add,
    Form.eval_sub, eval_read]

/-- **A vertical form is zero iff the vertical equation holds at its index** (support; ledger
L.encoding; H8-15b, l. 21). -/
theorem verticalForm_zeroAt_iff (T : Tables) (a : Nat → Nat) (θ η p : Nat) :
    (T.verticalForm θ η p).ZeroAt T.modulus a ↔
      EqMod T.modulus (T.z a (T.vcomp η θ) p)
        (T.z a θ p + T.z a η p + T.c a (T.actCell η p) (T.actCell θ p)) := by
  simp only [verticalForm, cForm, zForm, c, z, Form.zeroAt_sub_iff, Form.eval_add, eval_read]

/-- **A compositor naturality form is zero iff the compositor naturality equation holds at its
index** (support; ledger L.encoding; H8-15b, l. 22). -/
theorem compositorForm_zeroAt_iff (T : Tables) (a : Nat → Nat) (w u h : Nat) :
    (T.compositorForm w u h).ZeroAt T.modulus a ↔
      EqMod T.modulus (T.b a (T.comp1 w u) h - T.b a u h - T.b a w (T.actArr u h))
        (T.t a w u (T.src h) - T.t a w u (T.tgt h)) := by
  simp only [compositorForm, bForm, tForm, b, t, Form.zeroAt_sub_iff, Form.eval_sub, eval_read]

/-- **An associativity form is zero iff the associativity equation holds at its index** (support;
ledger L.encoding; H8-15b, l. 23). -/
theorem associativityForm_zeroAt_iff (T : Tables) (a : Nat → Nat) (v w u p : Nat) :
    (T.associativityForm v w u p).ZeroAt T.modulus a ↔
      EqMod T.modulus (T.t a w u p + T.t a v (T.comp1 w u) p)
        (T.t a v w (T.actObj u p) + T.t a (T.comp1 v w) u p) := by
  simp only [associativityForm, tForm, t, Form.zeroAt_sub_iff, Form.eval_add, eval_read]

/-- **A horizontal form is zero iff the horizontal equation holds at its index** (support; ledger
L.encoding; H8-15b, l. 24). -/
theorem horizontalForm_zeroAt_iff (T : Tables) (a : Nat → Nat) (η θ p : Nat) :
    (T.horizontalForm η θ p).ZeroAt T.modulus a ↔
      EqMod T.modulus
        (T.z a η (T.actObj (T.tgt2 θ) p) + T.z a θ p + T.b a (T.src2 η) (T.actCell θ p) +
            T.c a (T.actCell η (T.actObj (T.tgt2 θ) p))
              (T.actArr (T.src2 η) (T.actCell θ p)) -
          T.t a (T.tgt2 η) (T.tgt2 θ) p)
        (T.z a (T.hcomp η θ) p - T.t a (T.src2 η) (T.src2 θ) p) := by
  simp only [horizontalForm, cForm, bForm, zForm, tForm, c, b, z, t, Form.zeroAt_sub_iff,
    Form.eval_add, Form.eval_sub, eval_read]

/-- **The cocycle family's forms are zero iff the cocycle law holds** (support; ledger
L.encoding; H8-15b, l. 18), at every assignment. -/
theorem cocycleForms_zeroAt_iff (T : Tables) (a : Nat → Nat) :
    (∀ f ∈ T.cocycleForms, f.ZeroAt T.modulus a) ↔ T.CocycleLaw a :=
  (List.forall_mem_map (P := fun f : Form => f.ZeroAt T.modulus a)).trans
    ((T.forall_cocycleIndices fun h k l => (T.cocycleForm h k l).ZeroAt T.modulus a).trans
      (forall_congr' fun h => forall_congr' fun k => forall_congr' fun l =>
        imp_congr_right fun _ => imp_congr_right fun _ => imp_congr_right fun _ =>
          imp_congr_right fun _ => imp_congr_right fun _ => T.cocycleForm_zeroAt_iff a h k l))

/-- **The functor family's forms are zero iff the functor law holds** (support; ledger
L.encoding; H8-15b, l. 19). -/
theorem functorForms_zeroAt_iff (T : Tables) (a : Nat → Nat) :
    (∀ f ∈ T.functorForms, f.ZeroAt T.modulus a) ↔ T.FunctorLaw a :=
  (List.forall_mem_map (P := fun f : Form => f.ZeroAt T.modulus a)).trans
    ((T.forall_functorIndices fun u h k => (T.functorForm u h k).ZeroAt T.modulus a).trans
      (forall_congr' fun u => forall_congr' fun h => forall_congr' fun k =>
        imp_congr_right fun _ => imp_congr_right fun _ => imp_congr_right fun _ =>
          imp_congr_right fun _ => imp_congr_right fun _ => T.functorForm_zeroAt_iff a u h k))

/-- **The naturality family's forms are zero iff the naturality law holds** (support; ledger
L.encoding; H8-15b, l. 20). -/
theorem naturalityForms_zeroAt_iff (T : Tables) (a : Nat → Nat) :
    (∀ f ∈ T.naturalityForms, f.ZeroAt T.modulus a) ↔ T.NaturalityLaw a :=
  (List.forall_mem_map (P := fun f : Form => f.ZeroAt T.modulus a)).trans
    ((T.forall_naturalityIndices fun θ h => (T.naturalityForm θ h).ZeroAt T.modulus a).trans
      (forall_congr' fun θ => forall_congr' fun h =>
        imp_congr_right fun _ => imp_congr_right fun _ => imp_congr_right fun _ =>
          T.naturalityForm_zeroAt_iff a θ h))

/-- **The vertical family's forms are zero iff the vertical law holds** (support; ledger
L.encoding; H8-15b, l. 21). -/
theorem verticalForms_zeroAt_iff (T : Tables) (a : Nat → Nat) :
    (∀ f ∈ T.verticalForms, f.ZeroAt T.modulus a) ↔ T.VerticalLaw a :=
  (List.forall_mem_map (P := fun f : Form => f.ZeroAt T.modulus a)).trans
    ((T.forall_verticalIndices fun θ η p => (T.verticalForm θ η p).ZeroAt T.modulus a).trans
      (forall_congr' fun θ => forall_congr' fun η => forall_congr' fun p =>
        imp_congr_right fun _ => imp_congr_right fun _ => imp_congr_right fun _ =>
          imp_congr_right fun _ => imp_congr_right fun _ => T.verticalForm_zeroAt_iff a θ η p))

/-- **The compositor naturality family's forms are zero iff the compositor naturality law holds**
(support; ledger L.encoding; H8-15b, l. 22). -/
theorem compositorForms_zeroAt_iff (T : Tables) (a : Nat → Nat) :
    (∀ f ∈ T.compositorForms, f.ZeroAt T.modulus a) ↔ T.CompositorLaw a :=
  (List.forall_mem_map (P := fun f : Form => f.ZeroAt T.modulus a)).trans
    ((T.forall_compositorIndices fun w u h => (T.compositorForm w u h).ZeroAt T.modulus a).trans
      (forall_congr' fun w => forall_congr' fun u => forall_congr' fun h =>
        imp_congr_right fun _ => imp_congr_right fun _ => imp_congr_right fun _ =>
          imp_congr_right fun _ => imp_congr_right fun _ => T.compositorForm_zeroAt_iff a w u h))

/-- **The associativity family's forms are zero iff the associativity law holds** (support;
ledger L.encoding; H8-15b, l. 23). -/
theorem associativityForms_zeroAt_iff (T : Tables) (a : Nat → Nat) :
    (∀ f ∈ T.associativityForms, f.ZeroAt T.modulus a) ↔ T.AssociativityLaw a :=
  (List.forall_mem_map (P := fun f : Form => f.ZeroAt T.modulus a)).trans
    ((T.forall_associativityIndices fun v w u p =>
        (T.associativityForm v w u p).ZeroAt T.modulus a).trans
      (forall_congr' fun v => forall_congr' fun w => forall_congr' fun u => forall_congr' fun p =>
        imp_congr_right fun _ => imp_congr_right fun _ => imp_congr_right fun _ =>
          imp_congr_right fun _ => imp_congr_right fun _ => imp_congr_right fun _ =>
            imp_congr_right fun _ => T.associativityForm_zeroAt_iff a v w u p))

/-- **The horizontal family's forms are zero iff the horizontal law holds** (support; ledger
L.encoding; H8-15b, l. 24). -/
theorem horizontalForms_zeroAt_iff (T : Tables) (a : Nat → Nat) :
    (∀ f ∈ T.horizontalForms, f.ZeroAt T.modulus a) ↔ T.HorizontalLaw a :=
  (List.forall_mem_map (P := fun f : Form => f.ZeroAt T.modulus a)).trans
    ((T.forall_horizontalIndices fun η θ p => (T.horizontalForm η θ p).ZeroAt T.modulus a).trans
      (forall_congr' fun η => forall_congr' fun θ => forall_congr' fun p =>
        imp_congr_right fun _ => imp_congr_right fun _ => imp_congr_right fun _ =>
          imp_congr_right fun _ => imp_congr_right fun _ => T.horizontalForm_zeroAt_iff a η θ p))

/-- **The generated forms are zero iff the seven laws hold** (support; ledger L.encoding; H8-15b,
ll. 18–24), at every assignment, in `Z/m`. -/
theorem forms_zeroAt_iff (T : Tables) (a : Nat → Nat) :
    (∀ f ∈ T.forms, f.ZeroAt T.modulus a) ↔ T.Laws a :=
  (T.forall_forms_iff _).trans
    (and_congr (T.cocycleForms_zeroAt_iff a) (and_congr (T.functorForms_zeroAt_iff a)
      (and_congr (T.naturalityForms_zeroAt_iff a) (and_congr (T.verticalForms_zeroAt_iff a)
        (and_congr (T.compositorForms_zeroAt_iff a)
          (and_congr (T.associativityForms_zeroAt_iff a) (T.horizontalForms_zeroAt_iff a)))))))

/-- **The generated constraints hold of a record iff the seven laws do** (support; ledger
L.encoding; the review of #530, item 10, "prove satisfaction iff the supplied central coherence
equations"). -/
theorem constraints_hold_iff (T : Tables) {a : Nat → Nat} (ha : T.IsRecord a) :
    (∀ c ∈ T.constraints, c.Holds a) ↔ T.Laws a :=
  (T.holds_constraintsOf_iff T.forms_within ha).trans (T.forms_zeroAt_iff a)

/-- **The value of an assignment satisfies the generated system iff the assignment is a record of
which the seven laws hold** (support; ledger L.encoding): #530's
`RecordShape.satisfies_value_iff`, read through `Tables.constraints_hold_iff`. -/
theorem satisfies_value_iff (T : Tables) (a : Nat → Nat) :
    T.shape.Satisfies T.constraints (T.shape.value a) ↔ T.IsRecord a ∧ T.Laws a := by
  rw [RecordShape.satisfies_value_iff T.shape T.wellScoped a, ← T.isRecord_iff]
  exact and_congr_right fun ha => T.constraints_hold_iff ha

/-- **A value satisfies the generated system iff it is the value of a record of which the seven
laws hold** (support; ledger L.encoding). -/
theorem satisfies_iff (T : Tables) (v : Term signature) :
    T.shape.Satisfies T.constraints v ↔
      ∃ a : Nat → Nat, v = T.shape.value a ∧ T.IsRecord a ∧ T.Laws a := by
  show (∃ a : Nat → Nat, v = T.shape.value a ∧
    (∀ i, i < T.shape.arity → a i < T.shape.size i) ∧ ∀ c ∈ T.constraints, c.Holds a) ↔ _
  refine exists_congr fun a => and_congr_right fun _ => ?_
  rw [← T.isRecord_iff]
  exact and_congr_right fun ha => T.constraints_hold_iff ha

/-- **Two records have one value iff they agree at every coordinate** (support; ledger
L.encoding): #530's `RecordShape.value_eq_iff`, the two being in range. -/
theorem value_eq_iff (T : Tables) {a a' : Nat → Nat} (ha : T.IsRecord a) (ha' : T.IsRecord a') :
    T.shape.value a = T.shape.value a' ↔ ∀ i, i < T.coordinates.length → a i = a' i := by
  rw [RecordShape.value_eq_iff, T.arity_shape]
  refine forall_congr' fun i => imp_congr_right fun hi => ?_
  rw [T.size_shape hi, Nat.min_eq_left (Nat.le_of_lt (ha i hi)),
    Nat.min_eq_left (Nat.le_of_lt (ha' i hi))]

end Tables

end CentralLaws

/-- **(T3.1) The cocycle family means the cocycle law, proved** (generated; ledger G1.rel, given
S0.* and L.encoding; H8-15b, l. 18): `centralLaws_cocycle`, by
`CentralLaws.Tables.cocycleForms_zeroAt_iff` and, for the constraints,
`CentralLaws.Tables.holds_constraintsOf_iff`. No axiom of choice. -/
theorem centralLaws_cocycle_holds : centralLaws_cocycle := fun T a =>
  ⟨T.cocycleForms_zeroAt_iff a, fun ha =>
    (T.holds_constraintsOf_iff T.families_within.1 ha).trans (T.cocycleForms_zeroAt_iff a)⟩

/-- **(T3.2) The functor family means the functor law, proved** (generated; ledger G1.rel, given
S0.* and L.encoding; H8-15b, l. 19): `centralLaws_functor`, by
`CentralLaws.Tables.functorForms_zeroAt_iff`. No axiom of choice. -/
theorem centralLaws_functor_holds : centralLaws_functor := fun T a =>
  ⟨T.functorForms_zeroAt_iff a, fun ha =>
    (T.holds_constraintsOf_iff T.families_within.2.1 ha).trans (T.functorForms_zeroAt_iff a)⟩

/-- **(T3.3) The naturality family means the naturality law, proved** (generated; ledger G1.rel,
given S0.* and L.encoding; H8-15b, l. 20): `centralLaws_naturality`, by
`CentralLaws.Tables.naturalityForms_zeroAt_iff`. No axiom of choice. -/
theorem centralLaws_naturality_holds : centralLaws_naturality := fun T a =>
  ⟨T.naturalityForms_zeroAt_iff a, fun ha =>
    (T.holds_constraintsOf_iff T.families_within.2.2.1 ha).trans
      (T.naturalityForms_zeroAt_iff a)⟩

/-- **(T3.4) The vertical family means the vertical law, proved** (generated; ledger G1.rel,
given S0.* and L.encoding; H8-15b, l. 21): `centralLaws_vertical`, by
`CentralLaws.Tables.verticalForms_zeroAt_iff`. No axiom of choice. -/
theorem centralLaws_vertical_holds : centralLaws_vertical := fun T a =>
  ⟨T.verticalForms_zeroAt_iff a, fun ha =>
    (T.holds_constraintsOf_iff T.families_within.2.2.2.1 ha).trans
      (T.verticalForms_zeroAt_iff a)⟩

/-- **(T3.5) The compositor naturality family means the compositor naturality law, proved**
(generated; ledger G1.rel, given S0.* and L.encoding; H8-15b, l. 22): `centralLaws_compositor`,
by `CentralLaws.Tables.compositorForms_zeroAt_iff`. No axiom of choice. -/
theorem centralLaws_compositor_holds : centralLaws_compositor := fun T a =>
  ⟨T.compositorForms_zeroAt_iff a, fun ha =>
    (T.holds_constraintsOf_iff T.families_within.2.2.2.2.1 ha).trans
      (T.compositorForms_zeroAt_iff a)⟩

/-- **(T3.6) The associativity family means the associativity law, proved** (generated; ledger
G1.rel, given S0.* and L.encoding; H8-15b, l. 23): `centralLaws_associativity`, by
`CentralLaws.Tables.associativityForms_zeroAt_iff`. No axiom of choice. -/
theorem centralLaws_associativity_holds : centralLaws_associativity := fun T a =>
  ⟨T.associativityForms_zeroAt_iff a, fun ha =>
    (T.holds_constraintsOf_iff T.families_within.2.2.2.2.2.1 ha).trans
      (T.associativityForms_zeroAt_iff a)⟩

/-- **(T3.7) The horizontal family means the horizontal law, proved** (generated; ledger G1.rel,
given S0.* and L.encoding; H8-15b, l. 24): `centralLaws_horizontal`, by
`CentralLaws.Tables.horizontalForms_zeroAt_iff`. No axiom of choice. -/
theorem centralLaws_horizontal_holds : centralLaws_horizontal := fun T a =>
  ⟨T.horizontalForms_zeroAt_iff a, fun ha =>
    (T.holds_constraintsOf_iff T.families_within.2.2.2.2.2.2 ha).trans
      (T.horizontalForms_zeroAt_iff a)⟩

/-- **(T3) The generated system means the seven laws, proved** (generated; ledger G1.rel, given
S0.* and L.encoding; the review of #530, item 10; H8-15b, ll. 18–24): `centralLaws_system`, by
`CentralLaws.Tables.forms_zeroAt_iff`, `CentralLaws.Tables.constraints_hold_iff` and
`CentralLaws.Tables.satisfies_value_iff`. No axiom of choice. -/
theorem centralLaws_system_holds : centralLaws_system := fun T a =>
  ⟨T.forms_zeroAt_iff a, fun ha => T.constraints_hold_iff ha, T.satisfies_value_iff a⟩

/-- **(T4) Admission, through #535, proved** (generated; ledger G1.rel, given S0.* and
L.encoding; H8-15a, l. 9; the review of #535, item 9): `centralLaws_admitted`. The checked
compiler succeeds (`centralLaws_wellScoped_holds`); on that success #535's
`constraintCompiler_checked_admitted_holds` reads admission as satisfaction of the system, which
`CentralLaws.Tables.satisfies_iff` and `CentralLaws.Tables.satisfies_value_iff` read as the seven
laws. Nothing about the pole, and no axiom of choice. -/
theorem centralLaws_admitted_holds : centralLaws_admitted := fun T =>
  have hok := (centralLaws_wellScoped_holds T).2.2.2.2.2.2
  have hadm := (constraintCompiler_checked_admitted_holds.1 T.shape T.constraints _ hok).1
  ⟨_, hok, fun v => (hadm v).trans (T.satisfies_iff v),
    fun a => (hadm _).trans (T.satisfies_value_iff a)⟩

/-- **(T4) The classification, through #535, proved** (generated; ledger G1.rel, given S0.* and
L.encoding; H8-15a, ll. 9 and 11; the review of #535, item 9): `centralLaws_classification`. The
checked compiler succeeds (`centralLaws_wellScoped_holds`); on that success #535's
`constraintCompiler_checked_classification_holds` gives the five clauses for the satisfying
values, which `CentralLaws.Tables.satisfies_iff` reads as the values of the records of which the
seven laws hold, and `CentralLaws.Tables.value_eq_iff` reads equality of values as agreement at
every coordinate. *What the pole gives is #520's*, through #530 and #535; nothing about it is
proved here. It uses `Classical.choice`, as they do. -/
theorem centralLaws_classification_holds : centralLaws_classification := by
  intro T
  have hok := (centralLaws_wellScoped_holds T).2.2.2.2.2.2
  refine ⟨_, hok, fun o => ?_⟩
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ :=
    constraintCompiler_checked_classification_holds T.shape T.constraints _ hok o
  refine ⟨fun a ha hl => h₁ _ ((T.satisfies_value_iff a).mpr ⟨ha, hl⟩), fun Φ hΦ => ?_,
    fun a a' ha hl ha' hl' => ?_, fun Φ => ?_, ?_⟩
  · obtain ⟨v, hv, he⟩ := h₂ Φ hΦ
    obtain ⟨a, rfl, ha, hl⟩ := (T.satisfies_iff v).mp hv
    exact ⟨a, ha, hl, he⟩
  · exact (h₃ _ _ ((T.satisfies_value_iff a).mpr ⟨ha, hl⟩)
      ((T.satisfies_value_iff a').mpr ⟨ha', hl'⟩)).trans (T.value_eq_iff ha ha')
  · have hpred : (fun (_ : SortCtx genSignature) v => T.shape.Satisfies T.constraints v) =
        fun _ v => ∃ a : Nat → Nat, v = T.shape.value a ∧ T.IsRecord a ∧ T.Laws a :=
      funext fun _ => funext fun v => propext (T.satisfies_iff v)
    rw [← hpred]
    exact h₄ Φ
  · exact h₅.trans ⟨fun ⟨v, hv⟩ =>
        let ⟨a, _, ha, hl⟩ := (T.satisfies_iff v).mp hv
        ⟨a, ha, hl⟩,
      fun ⟨a, ha, hl⟩ => ⟨_, (T.satisfies_value_iff a).mpr ⟨ha, hl⟩⟩⟩

namespace CentralLaws

/-! ## 10. The coordinates, and the normalisation -/

/-- **A range has no number twice** (support; ledger L.encoding), with no axiom of choice. -/
theorem nodup_range : ∀ n : Nat, (List.range n).Nodup
  | 0 => List.nodup_nil
  | n + 1 => by
      rw [List.range_succ]
      refine List.nodup_append.mpr
        ⟨nodup_range n, List.pairwise_singleton _ _, fun a ha b hb e => ?_⟩
      rw [List.mem_singleton.mp hb] at e
      rw [e] at ha
      exact Nat.lt_irrefl n (List.mem_range.mp ha)

/-- **A list of lists without repetition, pairwise disjoint, has no element twice when joined**
(support; ledger L.encoding). -/
theorem nodup_flatMap {α β : Type} {f : α → List β} : ∀ {l : List α}, l.Nodup →
    (∀ x ∈ l, (f x).Nodup) → (∀ x ∈ l, ∀ y ∈ l, x ≠ y → ∀ b ∈ f x, b ∉ f y) →
      (l.flatMap f).Nodup
  | [], _, _, _ => List.nodup_nil
  | x :: l, hl, hf, hd => by
      obtain ⟨hx, hl'⟩ := List.nodup_cons.mp hl
      rw [List.flatMap_cons]
      refine List.nodup_append.mpr ⟨hf x List.mem_cons_self,
        nodup_flatMap hl' (fun y hy => hf y (List.mem_cons_of_mem _ hy))
          (fun y hy z hz => hd y (List.mem_cons_of_mem _ hy) z (List.mem_cons_of_mem _ hz)), ?_⟩
      intro b hb c hc hbc
      obtain ⟨y, hy, hcy⟩ := List.mem_flatMap.mp hc
      refine hd x List.mem_cons_self y (List.mem_cons_of_mem _ hy) (fun e => hx ?_) b hb ?_
      · rw [e]
        exact hy
      · rw [hbc]
        exact hcy

/-- **A list enumerated by two loops has no element twice** (support; ledger L.encoding), when
the indices are read back from an element. -/
theorem nodup_loop₂ {α : Type} {n₁ n₂ : Nat} {p : Nat → Nat → Bool} {g : Nat → Nat → α}
    (hg : ∀ x y x' y', g x y = g x' y' → x = x' ∧ y = y') :
    ((List.range n₁).flatMap fun x =>
      ((List.range n₂).filter fun y => p x y).map fun y => g x y).Nodup := by
  refine nodup_flatMap (nodup_range n₁) (fun x _ => ?_) (fun x _ x' _ hxx' b hb hb' => ?_)
  · exact List.Pairwise.map _ (fun y y' hyy' e => hyy' (hg x y x y' e).2)
      (List.Pairwise.filter _ (nodup_range n₂))
  · obtain ⟨y, -, rfl⟩ := List.mem_map.mp hb
    obtain ⟨y', -, e⟩ := List.mem_map.mp hb'
    exact hxx' (hg x' y' x y e).1.symm

/-- **A list enumerated by three loops has no element twice** (support; ledger L.encoding). -/
theorem nodup_loop₃ {α : Type} {n₁ n₂ n₃ : Nat} {p : Nat → Nat → Nat → Bool}
    {g : Nat → Nat → Nat → α}
    (hg : ∀ x y z x' y' z', g x y z = g x' y' z' → x = x' ∧ y = y' ∧ z = z') :
    ((List.range n₁).flatMap fun x => (List.range n₂).flatMap fun y =>
      ((List.range n₃).filter fun z => p x y z).map fun z => g x y z).Nodup := by
  refine nodup_flatMap (nodup_range n₁)
    (fun x _ => nodup_loop₂ fun y z y' z' e => (hg x y z x y' z' e).2)
    (fun x _ x' _ hxx' b hb hb' => ?_)
  obtain ⟨y, z, -, -, -, rfl⟩ := mem_loop₂.mp hb
  obtain ⟨y', z', -, -, -, e⟩ := mem_loop₂.mp hb'
  exact hxx' (hg x' y' z' x y z e).1.symm

/-- **A negated test passes iff the test fails** (support; ledger L.encoding). -/
theorem not_eq_true_iff {b : Bool} : (!b) = true ↔ b = false := by
  cases b <;> decide

/-- **A test does not both pass and fail** (support; ledger L.encoding). -/
theorem false_of_true_of_false {b : Bool} (h₁ : b = true) (h₂ : b = false) : False :=
  Bool.noConfusion (h₁.symm.trans h₂)

namespace Tables

/-- **The coordinates `c(k, h)`** (support; ledger L.encoding; H8-15b, l. 17): the composable
pairs of arrows neither of which is an identity. -/
theorem mem_coordinates_c (T : Tables) (k h : Nat) :
    Unknown.c k h ∈ T.coordinates ↔
      k < T.arrows ∧ h < T.arrows ∧ T.composable k h = true ∧ T.isIdent k = false ∧
        T.isIdent h = false := by
  show Unknown.c k h ∈ T.cUnknowns ++ T.bUnknowns ++ T.tUnknowns ++ T.zUnknowns ↔ _
  rw [List.mem_append, List.mem_append, List.mem_append]
  constructor
  · rintro (((hm | hm) | hm) | hm)
    · obtain ⟨k', h', hk, hh, hp, he⟩ := mem_loop₂.mp hm
      obtain ⟨rfl, rfl⟩ := Unknown.c.inj he
      obtain ⟨h₁₂, h₃⟩ := Bool.and_eq_true_iff.mp hp
      obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp h₁₂
      exact ⟨hk, hh, h₁, not_eq_true_iff.mp h₂, not_eq_true_iff.mp h₃⟩
    · obtain ⟨_, _, _, _, _, he⟩ := mem_loop₂.mp hm
      exact nomatch he
    · obtain ⟨_, _, _, _, _, _, _, he⟩ := mem_loop₃.mp hm
      exact nomatch he
    · obtain ⟨_, _, _, _, _, he⟩ := mem_loop₂.mp hm
      exact nomatch he
  · rintro ⟨hk, hh, h₁, h₂, h₃⟩
    exact .inl (.inl (.inl (mem_loop₂.mpr ⟨k, h, hk, hh, Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨h₁, not_eq_true_iff.mpr h₂⟩, not_eq_true_iff.mpr h₃⟩, rfl⟩)))

/-- **The coordinates `b_u(h)`** (support; ledger L.encoding; H8-15b, l. 17): `u` no identity,
and `h` an arrow of the fibre over its source, no identity. -/
theorem mem_coordinates_b (T : Tables) (u h : Nat) :
    Unknown.b u h ∈ T.coordinates ↔
      u < T.cells1 ∧ h < T.arrows ∧ T.isIdent1 u = false ∧ T.arrowOver u h = true ∧
        T.isIdent h = false := by
  show Unknown.b u h ∈ T.cUnknowns ++ T.bUnknowns ++ T.tUnknowns ++ T.zUnknowns ↔ _
  rw [List.mem_append, List.mem_append, List.mem_append]
  constructor
  · rintro (((hm | hm) | hm) | hm)
    · obtain ⟨_, _, _, _, _, he⟩ := mem_loop₂.mp hm
      exact nomatch he
    · obtain ⟨u', h', hu, hh, hp, he⟩ := mem_loop₂.mp hm
      obtain ⟨rfl, rfl⟩ := Unknown.b.inj he
      obtain ⟨h₁₂, h₃⟩ := Bool.and_eq_true_iff.mp hp
      obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp h₁₂
      exact ⟨hu, hh, not_eq_true_iff.mp h₁, h₂, not_eq_true_iff.mp h₃⟩
    · obtain ⟨_, _, _, _, _, _, _, he⟩ := mem_loop₃.mp hm
      exact nomatch he
    · obtain ⟨_, _, _, _, _, he⟩ := mem_loop₂.mp hm
      exact nomatch he
  · rintro ⟨hu, hh, h₁, h₂, h₃⟩
    exact .inl (.inl (.inr (mem_loop₂.mpr ⟨u, h, hu, hh, Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨not_eq_true_iff.mpr h₁, h₂⟩, not_eq_true_iff.mpr h₃⟩, rfl⟩)))

/-- **The coordinates `t_(w,u)(a)`** (support; ledger L.encoding; H8-15b, l. 17): composable
1-cells neither of which is an identity, and a point of the fibre over the source of `u`. -/
theorem mem_coordinates_t (T : Tables) (w u p : Nat) :
    Unknown.t w u p ∈ T.coordinates ↔
      w < T.cells1 ∧ u < T.cells1 ∧ p < T.points ∧ T.composable1 w u = true ∧
        T.isIdent1 w = false ∧ T.isIdent1 u = false ∧ T.pointOver u p = true := by
  show Unknown.t w u p ∈ T.cUnknowns ++ T.bUnknowns ++ T.tUnknowns ++ T.zUnknowns ↔ _
  rw [List.mem_append, List.mem_append, List.mem_append]
  constructor
  · rintro (((hm | hm) | hm) | hm)
    · obtain ⟨_, _, _, _, _, he⟩ := mem_loop₂.mp hm
      exact nomatch he
    · obtain ⟨_, _, _, _, _, he⟩ := mem_loop₂.mp hm
      exact nomatch he
    · obtain ⟨w', u', p', hw, hu, hp, hq, he⟩ := mem_loop₃.mp hm
      obtain ⟨rfl, rfl, rfl⟩ := Unknown.t.inj he
      obtain ⟨h₁₂₃, h₄⟩ := Bool.and_eq_true_iff.mp hq
      obtain ⟨h₁₂, h₃⟩ := Bool.and_eq_true_iff.mp h₁₂₃
      obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp h₁₂
      exact ⟨hw, hu, hp, h₁, not_eq_true_iff.mp h₂, not_eq_true_iff.mp h₃, h₄⟩
    · obtain ⟨_, _, _, _, _, he⟩ := mem_loop₂.mp hm
      exact nomatch he
  · rintro ⟨hw, hu, hp, h₁, h₂, h₃, h₄⟩
    exact .inl (.inr (mem_loop₃.mpr ⟨w, u, p, hw, hu, hp, Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨h₁, not_eq_true_iff.mpr h₂⟩,
        not_eq_true_iff.mpr h₃⟩, h₄⟩, rfl⟩))

/-- **The coordinates `z_θ(a)`** (support; ledger L.encoding; H8-15b, l. 17): `θ` no identity,
and `a` a point of the fibre over the source of its 1-cells. -/
theorem mem_coordinates_z (T : Tables) (θ p : Nat) :
    Unknown.z θ p ∈ T.coordinates ↔
      θ < T.cells2 ∧ p < T.points ∧ T.isIdent2 θ = false ∧
        T.pointOver (T.src2 θ) p = true := by
  show Unknown.z θ p ∈ T.cUnknowns ++ T.bUnknowns ++ T.tUnknowns ++ T.zUnknowns ↔ _
  rw [List.mem_append, List.mem_append, List.mem_append]
  constructor
  · rintro (((hm | hm) | hm) | hm)
    · obtain ⟨_, _, _, _, _, he⟩ := mem_loop₂.mp hm
      exact nomatch he
    · obtain ⟨_, _, _, _, _, he⟩ := mem_loop₂.mp hm
      exact nomatch he
    · obtain ⟨_, _, _, _, _, _, _, he⟩ := mem_loop₃.mp hm
      exact nomatch he
    · obtain ⟨θ', p', hθ, hp, hq, he⟩ := mem_loop₂.mp hm
      obtain ⟨rfl, rfl⟩ := Unknown.z.inj he
      obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp hq
      exact ⟨hθ, hp, not_eq_true_iff.mp h₁, h₂⟩
  · rintro ⟨hθ, hp, h₁, h₂⟩
    exact .inr (mem_loop₂.mpr ⟨θ, p, hθ, hp,
      Bool.and_eq_true_iff.mpr ⟨not_eq_true_iff.mpr h₁, h₂⟩, rfl⟩)

/-- **No unknown is a coordinate twice** (support; ledger L.encoding): each of the four lists is
enumerated by loops whose indices are read back from the unknown, and the four families are
distinct. -/
theorem nodup_coordinates (T : Tables) : T.coordinates.Nodup := by
  have hc : T.cUnknowns.Nodup := nodup_loop₂ fun _ _ _ _ e => Unknown.c.inj e
  have hb : T.bUnknowns.Nodup := nodup_loop₂ fun _ _ _ _ e => Unknown.b.inj e
  have ht : T.tUnknowns.Nodup := nodup_loop₃ fun _ _ _ _ _ _ e => Unknown.t.inj e
  have hz : T.zUnknowns.Nodup := nodup_loop₂ fun _ _ _ _ e => Unknown.z.inj e
  have kc : ∀ x ∈ T.cUnknowns, ∃ k h, Unknown.c k h = x := fun x hx =>
    let ⟨k, h, _, _, _, e⟩ := mem_loop₂.mp hx
    ⟨k, h, e⟩
  have kb : ∀ x ∈ T.bUnknowns, ∃ u h, Unknown.b u h = x := fun x hx =>
    let ⟨u, h, _, _, _, e⟩ := mem_loop₂.mp hx
    ⟨u, h, e⟩
  have kt : ∀ x ∈ T.tUnknowns, ∃ w u p, Unknown.t w u p = x := fun x hx =>
    let ⟨w, u, p, _, _, _, _, e⟩ := mem_loop₃.mp hx
    ⟨w, u, p, e⟩
  have kz : ∀ x ∈ T.zUnknowns, ∃ θ p, Unknown.z θ p = x := fun x hx =>
    let ⟨θ, p, _, _, _, e⟩ := mem_loop₂.mp hx
    ⟨θ, p, e⟩
  show (T.cUnknowns ++ T.bUnknowns ++ T.tUnknowns ++ T.zUnknowns).Nodup
  refine List.nodup_append.mpr ⟨List.nodup_append.mpr
    ⟨List.nodup_append.mpr ⟨hc, hb, ?_⟩, ht, ?_⟩, hz, ?_⟩
  · intro x hx y hy e
    obtain ⟨_, _, rfl⟩ := kc x hx
    obtain ⟨_, _, rfl⟩ := kb y hy
    exact nomatch e
  · intro x hx y hy e
    obtain ⟨_, _, _, rfl⟩ := kt y hy
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨_, _, rfl⟩ := kc x hx
      exact nomatch e
    · obtain ⟨_, _, rfl⟩ := kb x hx
      exact nomatch e
  · intro x hx y hy e
    obtain ⟨_, _, rfl⟩ := kz y hy
    rcases List.mem_append.mp hx with hx | hx
    · rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨_, _, rfl⟩ := kc x hx
        exact nomatch e
      · obtain ⟨_, _, rfl⟩ := kb x hx
        exact nomatch e
    · obtain ⟨_, _, _, rfl⟩ := kt x hx
      exact nomatch e

/-- **An unknown that is no coordinate has the value `0`** (support; ledger L.encoding; H8-15c,
l. 31, "Identity-normal fields may be literal zeros"). -/
theorem value_of_not_mem (T : Tables) (a : Nat → Nat) {x : Unknown} (hx : x ∉ T.coordinates) :
    T.value a x = 0 :=
  T.value_of_slot_none a (position_eq_none_iff.mpr hx)

end Tables

end CentralLaws

/-- **The coordinates and the normalisation are what H8-15b says, proved** (generated; ledger
G1.rel, given S0.* and L.encoding; H8-15b, l. 17): `centralLaws_normalisation`. The coordinates
have no unknown twice (`CentralLaws.Tables.nodup_coordinates`), and are the unknowns that pass
the typing tests and are no identity (`CentralLaws.Tables.mem_coordinates_c` and its three
companions); in a list without repetition the place of the `i`-th unknown is `i`
(`CentralLaws.position_of_getElem?`), and an unknown that does not occur has no place
(`CentralLaws.position_eq_none_iff`), so it reads `0`. No axiom of choice. -/
theorem centralLaws_normalisation_holds : centralLaws_normalisation := fun T =>
  ⟨T.nodup_coordinates, T.mem_coordinates_c, T.mem_coordinates_b, T.mem_coordinates_t,
    T.mem_coordinates_z, fun a =>
    ⟨fun _ _ h => T.value_of_slot_some a (CentralLaws.position_of_getElem? T.nodup_coordinates h),
      fun _ hx => T.value_of_not_mem a hx,
      fun k h hid => T.value_of_not_mem a fun hm =>
        have h' := (T.mem_coordinates_c k h).mp hm
        hid.elim (fun e => CentralLaws.false_of_true_of_false e h'.2.2.2.1)
          (fun e => CentralLaws.false_of_true_of_false e h'.2.2.2.2),
      fun u h hid => T.value_of_not_mem a fun hm =>
        have h' := (T.mem_coordinates_b u h).mp hm
        hid.elim (fun e => CentralLaws.false_of_true_of_false e h'.2.2.1)
          (fun e => CentralLaws.false_of_true_of_false e h'.2.2.2.2),
      fun θ p hid => T.value_of_not_mem a fun hm =>
        CentralLaws.false_of_true_of_false hid ((T.mem_coordinates_z θ p).mp hm).2.2.1,
      fun w u p hid => T.value_of_not_mem a fun hm =>
        have h' := (T.mem_coordinates_t w u p).mp hm
        hid.elim (fun e => CentralLaws.false_of_true_of_false e h'.2.2.2.2.1)
          (fun e => CentralLaws.false_of_true_of_false e h'.2.2.2.2.2.1)⟩⟩

namespace CentralLaws

/-! ## 11. Combinations of forms, for the calibration

Two forms lists have the same zeros when each form of one is, in `Z/m`, a combination of forms of
the other. The calibration reads a solved form this way: a certificate names the instances that
give a solved coordinate, and the kernel checks an equality of normal forms. -/

instance (m : Nat) (x y : Int) : Decidable (EqMod m x y) :=
  inferInstanceAs (Decidable (x % (m : Int) = y % (m : Int)))

namespace Form

/-- **A multiple of a form** (support; ledger L.encoding): every coefficient and the constant
multiplied by an integer. -/
def smul (k : Int) (f : Form) : Form := ⟨f.terms.map fun p => (p.1, k * p.2), k * f.const⟩

/-- **The value of the multiplied terms** (support; ledger L.encoding). -/
theorem evalTerms_smul (a : Nat → Nat) (k : Int) : ∀ ts : List (Nat × Int),
    evalTerms a (ts.map fun p => (p.1, k * p.2)) = k * evalTerms a ts
  | [] => by
      show (0 : Int) = k * 0
      rw [Int.mul_zero]
  | p :: ts => by
      show k * p.2 * (a p.1 : Int) + evalTerms a (ts.map fun p => (p.1, k * p.2)) =
        k * (p.2 * (a p.1 : Int) + evalTerms a ts)
      rw [evalTerms_smul a k ts, Int.mul_add, Int.mul_assoc]

/-- **The value of a multiple of a form** (support; ledger L.encoding). -/
theorem eval_smul (k : Int) (f : Form) (a : Nat → Nat) : (smul k f).eval a = k * f.eval a := by
  show k * f.const + evalTerms a (f.terms.map fun p => (p.1, k * p.2)) =
    k * (f.const + evalTerms a f.terms)
  rw [evalTerms_smul, Int.mul_add]

/-- **A combination of forms** (support; ledger L.encoding): the sum of the multiples. -/
def combine : List (Int × Form) → Form
  | [] => zero
  | p :: ps => smul p.1 p.2 + combine ps

/-- **A combination of forms that are zero at an assignment is zero there, in `Z/m`** (support;
ledger L.encoding). -/
theorem zeroAt_combine {m : Nat} {a : Nat → Nat} : ∀ {ps : List (Int × Form)},
    (∀ p ∈ ps, p.2.ZeroAt m a) → (combine ps).ZeroAt m a
  | [], _ => EqMod.refl m _
  | p :: ps, h => by
      show EqMod m ((smul p.1 p.2 + combine ps).eval a) 0
      rw [eval_add, eval_smul]
      have h₁ : EqMod m (p.1 * p.2.eval a) (p.1 * 0) :=
        EqMod.mul_left p.1 (h p List.mem_cons_self)
      have h₂ := h₁.add (zeroAt_combine fun q hq => h q (List.mem_cons_of_mem _ hq))
      rw [Int.mul_zero, Int.add_zero] at h₂
      exact h₂

/-- **A form that is a combination, in `Z/m`, of forms that are zero at an assignment is zero
there** (support; ledger L.encoding): the form less the combination is the zero form in `Z/m`. -/
theorem zeroAt_of_combination {m : Nat} {a : Nat → Nat} {g : Form} {ps : List (Int × Form)}
    (hps : ∀ p ∈ ps, p.2.ZeroAt m a) (h : (g - combine ps).isZero m = true) : g.ZeroAt m a :=
  ((zeroAt_sub_iff m g (combine ps) a).mp (zeroAt_of_isZero h a)).trans (zeroAt_combine hps)

/-- **The `i`-th form of a list that is zero at an assignment is zero there** (support; ledger
L.encoding), the zero form standing beyond the list. -/
theorem zeroAt_getD {m : Nat} {a : Nat → Nat} {F : List Form} (hF : ∀ f ∈ F, f.ZeroAt m a)
    (i : Nat) : (F.getD i zero).ZeroAt m a := by
  rw [List.getD_eq_getElem?_getD]
  cases h : F[i]? with
  | none => exact EqMod.refl m _
  | some f => exact hF f (List.mem_of_getElem? h)

/-- **The check that every form of one list is a combination of forms of another, in `Z/m`**
(support; ledger L.encoding): the `j`-th certificate lists multipliers with places in `F`, and
the `j`-th form of `G` less that combination must be the zero form in `Z/m`. A computation on
normal forms. -/
def spanCheck (m : Nat) (F G : List Form) (certs : List (List (Int × Nat))) : Bool :=
  (List.range G.length).all fun j =>
    (G.getD j zero - combine ((certs.getD j []).map fun p => (p.1, F.getD p.2 zero))).isZero m

/-- **A checked span gives the zeros** (support; ledger L.encoding): when the check passes, every
assignment at which the forms of `F` are zero, in `Z/m`, is one at which the forms of `G` are. -/
theorem zeroAt_of_spanCheck {m : Nat} {a : Nat → Nat} {F G : List Form}
    {certs : List (List (Int × Nat))} (h : spanCheck m F G certs = true)
    (hF : ∀ f ∈ F, f.ZeroAt m a) : ∀ g ∈ G, g.ZeroAt m a := by
  intro g hg
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hg
  have hlt : j < G.length := by
    refine Nat.lt_of_not_le fun hle => ?_
    rw [List.getElem?_eq_none hle] at hj
    exact nomatch hj
  have hget : G.getD j zero = g := by
    rw [List.getD_eq_getElem?_getD, hj]
    rfl
  have hj' := List.all_eq_true.mp h j (List.mem_range.mpr hlt)
  rw [hget] at hj'
  refine zeroAt_of_combination (fun p hp => ?_) hj'
  obtain ⟨q, -, rfl⟩ := List.mem_map.mp hp
  exact zeroAt_getD hF q.2

/-- **The certificate that reduces a form by a solved form** (support; ledger L.encoding): the
multiplier of the `j`-th solved coordinate is the form's coefficient at it. Subtracting that
combination substitutes the solved form for the solved coordinates. -/
def reduction (solved : List Nat) (g : Form) : List (Int × Nat) :=
  (List.range solved.length).map fun j => (g.coeff (solved.getD j 0), j)

end Form

namespace Tables

/-- **The admitted values of the generated system are the values of the records of which the
seven laws hold** (support; ledger L.encoding; H8-15a, l. 9): #535's
`WellScopedSystem.admitted_iff`, at `Tables.system`, read through `Tables.satisfies_iff`. No
axiom of choice. -/
theorem admitted_iff (T : Tables) (v : Term signature) :
    GuardAdmitted T.shape.sort (T.shape.guards T.constraints) v ↔
      ∃ a : Nat → Nat, v = T.shape.value a ∧ T.IsRecord a ∧ T.Laws a :=
  (WellScopedSystem.admitted_iff T.system v).trans (T.satisfies_iff v)

/-- **The admitted values, by a solved form** (support; ledger L.encoding): let `free` be
coordinates of the record and `rec` send a choice of their values to an assignment, such that
- at every choice of numbers below `m`, the assignment is a record of which the seven laws hold,
  whose free coordinates are the chosen values;
- and every record of which the seven laws hold is, at every coordinate, the assignment of its
  own free coordinates.

Then the values of the assignments of the choices are listed without repetition, and they are
the admitted values (`Tables.admitted_iff`). About the supplied family and its admitted values
only: no pole, and no axiom of choice. -/
theorem admitted_values (T : Tables) (free : List Nat) (rec : List Nat → Nat → Nat)
    (hfree : ∀ i ∈ free, i < T.coordinates.length)
    (hrec : ∀ u ∈ tuplesBelow (free.map fun _ => T.modulus),
      free.map (rec u) = u ∧ T.IsRecord (rec u) ∧ T.Laws (rec u))
    (hcover : ∀ a : Nat → Nat, T.IsRecord a → T.Laws a →
      ∀ i, i < T.coordinates.length → a i = rec (free.map a) i) :
    ((tuplesBelow (free.map fun _ => T.modulus)).map fun u => T.shape.value (rec u)).Nodup ∧
      ∀ v, GuardAdmitted T.shape.sort (T.shape.guards T.constraints) v ↔
        v ∈ (tuplesBelow (free.map fun _ => T.modulus)).map fun u => T.shape.value (rec u) := by
  constructor
  · refine List.pairwise_map.mpr (List.Pairwise.imp_of_mem (fun {u u'} hu hu' hne e => hne ?_)
      (nodup_tuplesBelow _))
    have hagree := (T.value_eq_iff (hrec u hu).2.1 (hrec u' hu').2.1).mp e
    rw [← (hrec u hu).1, ← (hrec u' hu').1]
    exact List.map_congr_left fun i hi => hagree i (hfree i hi)
  · intro v
    rw [T.admitted_iff, List.mem_map]
    constructor
    · rintro ⟨a, rfl, ha, hl⟩
      have hu : free.map a ∈ tuplesBelow (free.map fun _ => T.modulus) :=
        map_mem_tuplesBelow fun i hi => ha i (hfree i hi)
      exact ⟨free.map a, hu, ((T.value_eq_iff ha (hrec _ hu).2.1).mpr (hcover a ha hl)).symm⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨rec u, rfl, (hrec u hu).2.1, (hrec u hu).2.2⟩

/-- **The classes of members, by a solved form** (support; ledger G1.rel, given S0.* and
L.encoding): under the hypotheses of `Tables.admitted_values`, there is a list of values, one for
each choice of the free coordinates, without repetition, such that the admitted values are its
members, and at every site the members of the guarded behaviour are, up to `≃_c`, the closed
points of those values, one class each. Admission is `Tables.admitted_values`; the classes are
#520's classification, through #530 and #535's `constraintCompiler_checked_classification_holds`,
and use `Classical.choice`, as it does. -/
theorem admitted_classes (T : Tables) (free : List Nat) (rec : List Nat → Nat → Nat)
    (hfree : ∀ i ∈ free, i < T.coordinates.length)
    (hrec : ∀ u ∈ tuplesBelow (free.map fun _ => T.modulus),
      free.map (rec u) = u ∧ T.IsRecord (rec u) ∧ T.Laws (rec u))
    (hcover : ∀ a : Nat → Nat, T.IsRecord a → T.Laws a →
      ∀ i, i < T.coordinates.length → a i = rec (free.map a) i) :
    ∃ L : List (Term signature), L.Nodup ∧
      L.length = (tuplesBelow (free.map fun _ => T.modulus)).length ∧
      (∀ v, GuardAdmitted T.shape.sort (T.shape.guards T.constraints) v ↔ v ∈ L) ∧
      ∀ o : StableSite,
        (∀ v ∈ L, guardedBehaviour T.shape.sort o (T.shape.guards T.constraints) (point o v)) ∧
        (∀ Φ, guardedBehaviour T.shape.sort o (T.shape.guards T.constraints) Φ →
          ∃ v ∈ L, EquivC (Location.single o T.shape.sort) Φ (point o v)) ∧
        ∀ v ∈ L, ∀ v' ∈ L,
          (EquivC (Location.single o T.shape.sort) (point o v) (point o v') ↔ v = v') := by
  obtain ⟨hnodup, hmem⟩ := T.admitted_values free rec hfree hrec hcover
  have hsat : ∀ v, v ∈ (tuplesBelow (free.map fun _ => T.modulus)).map
      (fun u => T.shape.value (rec u)) → T.shape.Satisfies T.constraints v := fun v hv =>
    (WellScopedSystem.admitted_iff T.system v).mp ((hmem v).mpr hv)
  refine ⟨_, hnodup, List.length_map _, hmem, fun o => ?_⟩
  have hok := (centralLaws_wellScoped_holds T).2.2.2.2.2.2
  obtain ⟨h₁, h₂, h₃, -, -⟩ :=
    constraintCompiler_checked_classification_holds T.shape T.constraints _ hok o
  refine ⟨fun v hv => h₁ v (hsat v hv), fun Φ hΦ => ?_,
    fun v hv v' hv' => h₃ v v' (hsat v hv) (hsat v' hv')⟩
  obtain ⟨v, hv, he⟩ := h₂ Φ hΦ
  exact ⟨v, (hmem v).mp ((WellScopedSystem.admitted_iff T.system v).mpr hv), he⟩

end Tables

end CentralLaws

end TranscendentalSyntax.MLL.CaseTyped
