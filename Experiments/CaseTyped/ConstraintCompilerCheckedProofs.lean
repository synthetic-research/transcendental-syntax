import Experiments.CaseTyped.ConstraintCompilerChecked
import Experiments.CaseTyped.ConstraintCompilerProofs

/-!
# R_c⁺: the checked entry point of the finite local constraint compiler, proved

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module proves the five statements of the statement-first
specification `CaseTyped.ConstraintCompilerChecked`, the checked entry point that the review of
#530 asks for (review 6164795280, item 3), each by its `_holds` theorem, in the specification's
order. No Gate 0 definition, base target, existing statement or checker changes, and no proof uses
`HMGU`. The two fixtures are proved in `CaseTyped.ConstraintCompilerCalibration`.

**Two things are kept apart,** as in the specification.
- *The supplied validation*: sections 1 and 2 are about lists of scopes. They mention no value, no
  test, no pole and no behaviour, and use no axiom of choice.
- *What the pole gives*: `constraintCompiler_checked_classification_holds` is #530's
  `constraintCompiler_classification_holds`, which reads #520's theorems at the compiled family.
  Nothing about `P_sh` is proved again.

**What it proves,** in the specification's order.
1. *The validation decides well-scopedness* (`constraintCompiler_validate_iff_holds`,
   `RecordShape.validate_iff`): two `List.all` unfolded.
2. *The checked compiler succeeds iff the input is valid*
   (`constraintCompiler_checked_success_holds`). There is no scope error iff every constraint is
   well-scoped (`RecordShape.find_outside_eq_none_iff`, `RecordShape.scopeErrorFrom_eq_none_iff`,
   `RecordShape.firstScopeError_eq_none_iff`), and the checked compiler returns
   `RecordShape.compile`'s family exactly then (`RecordShape.compileChecked_of_none`,
   `RecordShape.compileChecked_of_some`, `RecordShape.compileChecked_eq_ok_iff`).
3. *It rejects only ill-scoped input, with a witness*
   (`constraintCompiler_checked_failure_holds`): a scope error names a constraint of the list and
   a coordinate of its scope outside the shape, every earlier constraint being well-scoped
   (`RecordShape.scopeErrorFrom_eq_some`, `RecordShape.firstScopeError_eq_some`).
4. *On success, exact admission* (`constraintCompiler_checked_admitted_holds`): #530's
   `constraintCompiler_admitted_iff_holds`, its hypothesis given by the success; on a well-scoped
   system, by the structure's field (`WellScopedSystem.admitted_iff`). Two lemmas on a system's
   sort stand beside it since the review of #535 (review 6166690965, item 8), moved from
   `CaseTyped.ConstraintCompilerCategoryProofs`, since they do not need the arrow category: an
   admitted value is a value of the sort (`WellScopedSystem.Admitted.isValue`), and the sort is
   inhabited, whatever the system admits (`WellScopedSystem.exists_isValue`).
5. *On success, the classification* (`constraintCompiler_checked_classification_holds`): #530's
   `constraintCompiler_classification_holds`, likewise.

**Source contract.** As in `CaseTyped.ConstraintCompilerChecked`: the review of #530 (review
6164795280), item 3, "make the safe entry point take a well-scoped system (e.g. subtype/structure
with proof), or return an explicit validation error … Ideally add decidable validation and an iff
for success"; H8-15 (#58 record 7342327667), §a, l. 7, "scope J⊆I", l. 9 and l. 11; and #530's
theorems, used as stated.

**What is not claimed.**
- Anything about the pole beyond #530's theorems, which are used as stated.
- Any policy on the allowed relations: no proof here reads one.
- Anything of H8-15b, of the arrow category, or of dependent or higher types.

**Choices made here.**
- *The scope error is found by a recursion on the list*, with the constraints numbered from any
  `n`; the statements are the case `n = 0`.
- *Arithmetic is by named lemmas*, not `omega`, so that the validation's proofs use no axiom of
  choice.

**Choice.** One theorem uses `Classical.choice`:
`constraintCompiler_checked_classification_holds`, through #530's classification, which uses it
through #520's theorems on the pole. Every other declaration uses at most `propext` and
`Quot.sound`.

**Ledger** (plan §4). Scope: base. Generated here: the five `_holds` theorems, each with its
statement's row, which is now proved (G1.rel, given S0.* and L.encoding). Support, proved: the
lemmas on the validation, the scope error and the checked compiler (L.encoding, S0.pres),
`WellScopedSystem.admitted_iff` (S0.pres), and the two lemmas on a system's sort (S0.pres), whose
rows changed module only. Supplied here: nothing.

**Imports.** `CaseTyped.ConstraintCompilerChecked`, for the statements and the supplied
definitions; `CaseTyped.ConstraintCompilerProofs`, for #530's
`constraintCompiler_admitted_iff_holds`, `constraintCompiler_classification_holds` and
`RecordShape.isValue_value`. No calibration module is imported, and nothing of the arrow category.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

/-! ## 1. The validation -/

namespace RecordShape

/-- **The validation is true iff every constraint is well-scoped** (support; ledger L.encoding;
the review of #530, item 3): the two `List.all` of `RecordShape.validate`, unfolded. No axiom of
choice. -/
theorem validate_iff (S : RecordShape) (cs : List LocalConstraint) :
    S.validate cs = true ↔ ∀ c ∈ cs, c.WellScoped S := by
  show (cs.all fun c => c.scope.all fun i => decide (i < S.arity)) = true ↔ _
  rw [List.all_eq_true]
  refine forall_congr' fun c => imp_congr_right fun _ => ?_
  show (c.scope.all fun i => decide (i < S.arity)) = true ↔ ∀ i ∈ c.scope, i < S.arity
  rw [List.all_eq_true]
  exact forall_congr' fun i => imp_congr_right fun _ => decide_eq_true_iff

/-! ## 2. The scope error, and the checked compiler -/

/-- **A scope has no coordinate outside the shape iff the constraint is well-scoped** (support;
ledger L.encoding). -/
theorem find_outside_eq_none_iff (S : RecordShape) (c : LocalConstraint) :
    (c.scope.find? fun i => decide (S.arity ≤ i)) = none ↔ c.WellScoped S := by
  rw [List.find?_eq_none]
  refine forall_congr' fun i => imp_congr_right fun _ => ?_
  rw [decide_eq_true_iff]
  exact Nat.not_le

/-- **The scope error at a constraint with a coordinate outside the shape** (support; ledger
L.encoding): that constraint's place, and the first such coordinate. -/
theorem scopeErrorFrom_cons_some (S : RecordShape) {c : LocalConstraint} {i : Nat}
    (cs : List LocalConstraint) (n : Nat)
    (h : (c.scope.find? fun i => decide (S.arity ≤ i)) = some i) :
    S.scopeErrorFrom (c :: cs) n = some ⟨n, i⟩ := by
  show (match c.scope.find? fun i => decide (S.arity ≤ i) with
    | some i => some (ScopeError.mk n i)
    | none => S.scopeErrorFrom cs (n + 1)) = _
  rw [h]

/-- **The scope error after a well-scoped constraint** (support; ledger L.encoding): that of the
rest of the list, numbered from the next place. -/
theorem scopeErrorFrom_cons_none (S : RecordShape) {c : LocalConstraint}
    (cs : List LocalConstraint) (n : Nat)
    (h : (c.scope.find? fun i => decide (S.arity ≤ i)) = none) :
    S.scopeErrorFrom (c :: cs) n = S.scopeErrorFrom cs (n + 1) := by
  show (match c.scope.find? fun i => decide (S.arity ≤ i) with
    | some i => some (ScopeError.mk n i)
    | none => S.scopeErrorFrom cs (n + 1)) = _
  rw [h]

/-- **There is no scope error iff every constraint is well-scoped** (support; ledger L.encoding;
the review of #530, item 3), with the constraints numbered from any `n`. -/
theorem scopeErrorFrom_eq_none_iff (S : RecordShape) : ∀ (cs : List LocalConstraint) (n : Nat),
    S.scopeErrorFrom cs n = none ↔ ∀ c ∈ cs, c.WellScoped S
  | [], _ => ⟨fun _ _ hc => absurd hc List.not_mem_nil, fun _ => rfl⟩
  | c :: cs, n => by
      cases h : c.scope.find? fun i => decide (S.arity ≤ i) with
      | some i =>
          rw [S.scopeErrorFrom_cons_some cs n h]
          refine ⟨fun h' => (nomatch h'), fun h' => ?_⟩
          have hc := (S.find_outside_eq_none_iff c).mpr (h' c List.mem_cons_self)
          rw [h] at hc
          exact nomatch hc
      | none =>
          rw [S.scopeErrorFrom_cons_none cs n h, scopeErrorFrom_eq_none_iff S cs (n + 1)]
          refine ⟨fun h' d hd => ?_, fun h' d hd => h' d (List.mem_cons_of_mem _ hd)⟩
          rcases List.mem_cons.mp hd with rfl | hd
          · exact (S.find_outside_eq_none_iff d).mp h
          · exact h' d hd

/-- **A scope error is a witness, and the first** (support; ledger L.encoding; the review of
#530, item 3, "an explicit validation error"), with the constraints numbered from any `n`: it
names the constraint at some place `k` of the list, as `n + k`, and a coordinate of that
constraint's scope that the shape does not have; and the constraints before the place `k` are
well-scoped. -/
theorem scopeErrorFrom_eq_some (S : RecordShape) : ∀ (cs : List LocalConstraint) (n : Nat)
    {e : ScopeError}, S.scopeErrorFrom cs n = some e →
      ∃ k c, e.constraint = n + k ∧ cs[k]? = some c ∧ e.coordinate ∈ c.scope ∧
        S.arity ≤ e.coordinate ∧ ∀ j, j < k → ∀ d, cs[j]? = some d → d.WellScoped S
  | [], _, _, h => nomatch h
  | c :: cs, n, e, h => by
      cases hf : c.scope.find? fun i => decide (S.arity ≤ i) with
      | some i =>
          rw [S.scopeErrorFrom_cons_some cs n hf] at h
          obtain rfl := Option.some.inj h
          have hle : S.arity ≤ i :=
            of_decide_eq_true (List.find?_some (p := fun i => decide (S.arity ≤ i)) hf)
          exact ⟨0, c, rfl, rfl, List.mem_of_find?_eq_some hf, hle,
            fun j hj => absurd hj (Nat.not_lt_zero j)⟩
      | none =>
          rw [S.scopeErrorFrom_cons_none cs n hf] at h
          obtain ⟨k, d, hk, hd, hmem, hle, hbefore⟩ := scopeErrorFrom_eq_some S cs (n + 1) h
          refine ⟨k + 1, d, ?_, List.getElem?_cons_succ.trans hd, hmem, hle, fun j hj d' hd' => ?_⟩
          · rw [hk, Nat.add_assoc, Nat.add_comm 1 k]
          · cases j with
            | zero =>
                have hcd : c = d' := Option.some.inj (List.getElem?_cons_zero.symm.trans hd')
                rw [← hcd]
                exact (S.find_outside_eq_none_iff c).mp hf
            | succ j =>
                exact hbefore j (Nat.lt_of_succ_lt_succ hj) d'
                  (List.getElem?_cons_succ.symm.trans hd')

/-- **A system has no scope error iff every constraint is well-scoped** (support; ledger
L.encoding): `scopeErrorFrom_eq_none_iff` from the place `0`. -/
theorem firstScopeError_eq_none_iff (S : RecordShape) (cs : List LocalConstraint) :
    S.firstScopeError cs = none ↔ ∀ c ∈ cs, c.WellScoped S :=
  S.scopeErrorFrom_eq_none_iff cs 0

/-- **The first scope error of a system is a witness, and the first** (support; ledger
L.encoding; the review of #530, item 3): it names a constraint of the list, by its place, and a
coordinate of that constraint's scope that the shape does not have; and every constraint before it
is well-scoped. -/
theorem firstScopeError_eq_some (S : RecordShape) {cs : List LocalConstraint} {e : ScopeError}
    (h : S.firstScopeError cs = some e) :
    (∃ c, cs[e.constraint]? = some c ∧ e.coordinate ∈ c.scope ∧ S.arity ≤ e.coordinate) ∧
      ∀ n, n < e.constraint → ∀ c, cs[n]? = some c → c.WellScoped S := by
  obtain ⟨k, c, hk, hc, hmem, hle, hbefore⟩ := S.scopeErrorFrom_eq_some cs 0 h
  rw [Nat.zero_add] at hk
  rw [hk]
  exact ⟨⟨c, hc, hmem, hle⟩, hbefore⟩

/-- **Without a scope error the checked compiler returns the compiled family** (support; ledger
S0.pres). -/
theorem compileChecked_of_none {S : RecordShape} {cs : List LocalConstraint}
    (h : S.firstScopeError cs = none) : S.compileChecked cs = .ok (S.compile cs) := by
  show (match S.firstScopeError cs with
    | some e => Except.error e
    | none => Except.ok (S.compile cs)) = _
  rw [h]

/-- **With a scope error the checked compiler returns it** (support; ledger S0.pres). -/
theorem compileChecked_of_some {S : RecordShape} {cs : List LocalConstraint} {e : ScopeError}
    (h : S.firstScopeError cs = some e) : S.compileChecked cs = .error e := by
  show (match S.firstScopeError cs with
    | some e => Except.error e
    | none => Except.ok (S.compile cs)) = _
  rw [h]

/-- **The checked compiler returns a family iff the constraints are well-scoped and the family is
`RecordShape.compile`'s** (support; ledger S0.pres; the review of #530, item 3, "an iff for
success"). No axiom of choice. -/
theorem compileChecked_eq_ok_iff (S : RecordShape) (cs : List LocalConstraint)
    (F : List Cylinder) :
    S.compileChecked cs = .ok F ↔ (∀ c ∈ cs, c.WellScoped S) ∧ F = S.compile cs := by
  cases h : S.firstScopeError cs with
  | none =>
      rw [compileChecked_of_none h]
      exact ⟨fun h' => ⟨(S.firstScopeError_eq_none_iff cs).mp h, (Except.ok.inj h').symm⟩,
        fun h' => by rw [h'.2]⟩
  | some e =>
      rw [compileChecked_of_some h]
      refine ⟨fun h' => (nomatch h'), fun h' => ?_⟩
      have hnone := (S.firstScopeError_eq_none_iff cs).mpr h'.1
      rw [h] at hnone
      exact nomatch hnone

end RecordShape

/-- **The admitted values of a well-scoped system are its satisfying values** (support; ledger
S0.pres; #58 record 7342327667, H8-15a, l. 9): #530's exact admission
(`constraintCompiler_admitted_iff_holds`), whose hypothesis is the structure's field. No axiom of
choice. -/
theorem WellScopedSystem.admitted_iff (A : WellScopedSystem) (v : Term signature) :
    A.Admitted v ↔ A.Satisfies v :=
  (constraintCompiler_admitted_iff_holds A.shape A.constraints A.wellScoped).1 v

/-- **An admitted value is a value of the object's sort** (support; ledger S0.pres). Moved here
from `CaseTyped.ConstraintCompilerCategoryProofs`, unchanged (the review of #535, review
6166690965, item 8: "Move Admitted.isValue and exists_isValue to the lower checked/system layer;
these do not need ArrowCategory"). -/
theorem WellScopedSystem.Admitted.isValue {A : WellScopedSystem} {v : Term signature}
    (h : A.Admitted v) : IsValue genSignature A.sort v :=
  h.1

/-- **The sort of an object is inhabited** (support; ledger S0.pres; H8-15c, l. 31, "generated
ambient target is inhabited"): it has the value of every record (#530's
`RecordShape.isValue_value`), whatever the constraints and whether or not any value is admitted.
No axiom of choice. Moved here from `CaseTyped.ConstraintCompilerCategoryProofs`, unchanged (the
review of #535, item 8). -/
theorem WellScopedSystem.exists_isValue (A : WellScopedSystem) :
    ∃ v, IsValue genSignature A.sort v :=
  ⟨A.shape.value fun _ => 0, A.shape.isValue_value _⟩

/-! ## 3. The statements -/

/-- **1. The validation decides well-scopedness, proved** (generated; ledger G1.rel, given S0.*
and L.encoding; the review of #530, item 3): `constraintCompiler_validate_iff`, by
`RecordShape.validate_iff`. No axiom of choice. -/
theorem constraintCompiler_validate_iff_holds : constraintCompiler_validate_iff :=
  RecordShape.validate_iff

/-- **2. The checked compiler succeeds iff the input is valid, proved** (generated; ledger G1.rel,
given S0.* and L.encoding; the review of #530, item 3): `constraintCompiler_checked_success`. The
checked compiler returns a family iff the constraints are well-scoped and the family is
`RecordShape.compile`'s (`RecordShape.compileChecked_eq_ok_iff`), and the constraints are
well-scoped iff the validation is `true` (`RecordShape.validate_iff`). A well-scoped system's
constraints are well-scoped by its field. No axiom of choice. -/
theorem constraintCompiler_checked_success_holds : constraintCompiler_checked_success :=
  ⟨fun S cs =>
    ⟨fun F => (S.compileChecked_eq_ok_iff cs F).trans
        (and_congr (S.validate_iff cs).symm Iff.rfl),
      ⟨fun ⟨F, hF⟩ => ((S.compileChecked_eq_ok_iff cs F).mp hF).1,
        fun h => ⟨S.compile cs, (S.compileChecked_eq_ok_iff cs _).mpr ⟨h, rfl⟩⟩⟩⟩,
    fun A => (A.shape.compileChecked_eq_ok_iff A.constraints A.compile).mpr ⟨A.wellScoped, rfl⟩⟩

/-- **3. The checked compiler rejects only ill-scoped input, with a witness, proved** (generated;
ledger G1.rel, given S0.* and L.encoding; the review of #530, item 3):
`constraintCompiler_checked_failure`. The checked compiler returns an error iff there is a scope
error (`RecordShape.compileChecked_of_some`, `RecordShape.compileChecked_of_none`), iff some
constraint is not well-scoped (`RecordShape.firstScopeError_eq_none_iff`), iff the validation is
`false` (`RecordShape.validate_iff`); and the error is the first scope error, a witness
(`RecordShape.firstScopeError_eq_some`). No axiom of choice. -/
theorem constraintCompiler_checked_failure_holds : constraintCompiler_checked_failure := by
  intro S cs
  refine ⟨?_, fun e he => ?_⟩
  · rw [Bool.eq_false_iff]
    constructor
    · rintro ⟨e, he⟩ hvalid
      have hok := (S.compileChecked_eq_ok_iff cs (S.compile cs)).mpr
        ⟨(S.validate_iff cs).mp hvalid, rfl⟩
      rw [he] at hok
      exact nomatch hok
    · intro hnot
      cases h : S.firstScopeError cs with
      | none =>
          exact absurd ((S.validate_iff cs).mpr ((S.firstScopeError_eq_none_iff cs).mp h)) hnot
      | some e => exact ⟨e, RecordShape.compileChecked_of_some h⟩
  · cases h : S.firstScopeError cs with
    | none =>
        rw [RecordShape.compileChecked_of_none h] at he
        exact nomatch he
    | some e' =>
        rw [RecordShape.compileChecked_of_some h] at he
        obtain rfl := Except.error.inj he
        exact S.firstScopeError_eq_some h

/-- **4. On success, exact admission, proved** (generated; ledger G1.rel, given S0.* and
L.encoding; #58 record 7342327667, H8-15a, l. 9; the review of #530, item 3):
`constraintCompiler_checked_admitted`. A success gives well-scoped constraints and
`RecordShape.compile`'s family (`RecordShape.compileChecked_eq_ok_iff`), whose guards are
`RecordShape.guards`; then #530's `constraintCompiler_admitted_iff_holds` applies. On a
well-scoped system, `WellScopedSystem.admitted_iff`. No axiom of choice. -/
theorem constraintCompiler_checked_admitted_holds : constraintCompiler_checked_admitted :=
  ⟨fun S cs F hF => by
    obtain ⟨hcs, rfl⟩ := (S.compileChecked_eq_ok_iff cs F).mp hF
    exact constraintCompiler_admitted_iff_holds S cs hcs,
    WellScopedSystem.admitted_iff⟩

/-- **5. On success, the classification of #530, proved** (generated; ledger G1.rel, given S0.*
and L.encoding; #58 record 7342327667, H8-15a, ll. 9 and 11; the review of #530, item 4):
`constraintCompiler_checked_classification`. A success gives well-scoped constraints and
`RecordShape.compile`'s family (`RecordShape.compileChecked_eq_ok_iff`); then #530's
`constraintCompiler_classification_holds` applies. *What the pole gives is #520's*, through #530;
it uses `Classical.choice`, as they do. -/
theorem constraintCompiler_checked_classification_holds :
    constraintCompiler_checked_classification := by
  intro S cs F hF o
  obtain ⟨hcs, rfl⟩ := (S.compileChecked_eq_ok_iff cs F).mp hF
  exact constraintCompiler_classification_holds S cs hcs o

end TranscendentalSyntax.MLL.CaseTyped
