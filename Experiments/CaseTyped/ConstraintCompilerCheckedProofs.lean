import Experiments.CaseTyped.ConstraintCompilerChecked
import Experiments.CaseTyped.ConstraintCompilerProofs

/-!
# R_c⁺: the checked entry point of the finite local constraint compiler, proved

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module proves the nine statements of the statement-first
specification `CaseTyped.ConstraintCompilerChecked`, each by its `_holds` theorem, in the
specification's order: the five of the checked entry point that the review of #530 asks for
(review 6164795280, item 3), and the four of the checked constructor and the validated pullback
that the review of #535 names (review 6166690965, items 1 and 5). No Gate 0 definition, base
target, existing statement or checker changes, and no proof uses `HMGU`. The three fixtures are
proved in `CaseTyped.ConstraintCompilerCalibration`.

**Two things are kept apart,** as in the specification.
- *The supplied validation*: sections 1 and 2 are about lists of scopes, and so is section 4, on
  the checked constructor. They mention no value, no test, no pole and no behaviour, and use no
  axiom of choice. Section 5, on the validated pullback, is about lists of constraints and, through
  #530's exact admission and substitution, about admitted values: no test, no pole, no behaviour
  and no axiom of choice either.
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
6. *The checked constructor* (`constraintCompiler_checkedSystem_holds`): with a scope error it
   returns it, and on well-scoped constraints their system (`RecordShape.systemChecked_of_some`,
   `RecordShape.systemChecked_of_wellScoped`), the validation being `true` there, so that the
   definition's last case does not occur. So it returns a system iff the constraints are
   well-scoped and the system is the input's (`RecordShape.systemChecked_eq_ok_iff`), and its
   errors are the checked compiler's (`RecordShape.systemChecked_eq_error_iff`). A well-scoped
   system is its shape and its constraints (`WellScopedSystem.eq_of_shape_of_constraints`).
7. *The validated pullback admits exactly the preimage* (`constraintCompiler_pullback_holds`):
   #530's `constraintCompiler_substitution_holds`, read on a system
   (`WellScopedSystem.pullback_admitted_value_iff`, `WellScopedSystem.pullback_admitted_iff`).
8. *It respects the composition of maps* (`constraintCompiler_pullback_comp_holds`): an equality
   of systems (`WellScopedSystem.pullback_pullback`), from #530's
   `constraintCompiler_substitution_comp_holds` and #535's `RecordShape.ReadsFrom.comp`.
9. *Along the identity map* (`constraintCompiler_pullback_identity_holds`): the same compiled
   family and the same admitted values (`WellScopedSystem.pullback_identity_compile`,
   `WellScopedSystem.pullback_identity_admitted_iff`), the system itself when the rows have their
   scopes' lengths (`WellScopedSystem.pullback_identity_of_lengths`), and a strict unit on
   pulled-back systems (`WellScopedSystem.pullback_pullback_identity`,
   `WellScopedSystem.pullback_identity_pullback`), from #535's identity laws on
   `LocalConstraint.pull`.

**Source contract.** As in `CaseTyped.ConstraintCompilerChecked`: the review of #530 (review
6164795280), item 3, "make the safe entry point take a well-scoped system (e.g. subtype/structure
with proof), or return an explicit validation error … Ideally add decidable validation and an iff
for success"; H8-15 (#58 record 7342327667), §a, l. 7, "scope J⊆I", l. 9 and l. 11; and #530's
theorems, used as stated. For statements 6 to 9: the review of #535 (review 6166690965), item 1,
"a checked constructor returning WellScopedSystem … Do not impose extra row-validity policy on this
API", and item 5, "use well-length normalized data or semantic equivalence rather than silently
claiming identity on raw malformed lists. A validated pullback returning WellScopedSystem is a
useful next interface"; H8-15 (#58 record 7342327667), §c, l. 31, "exact preimage at the level of
closed codes … strict composition of restrictions on record values"; and #530's and #535's theorems
on substitution and on the identity map, used as stated.

**What is not claimed.**
- Anything about the pole beyond #530's theorems, which are used as stated.
- Any policy on the allowed relations: no proof here reads one.
- That the pullback along the identity map of records is the system: what is proved of every
  system is the same compiled family and the same admitted values, and the equality of systems
  under a hypothesis on the rows' lengths.
- A function between the admitted values of a pullback and of its system, a structure of typed
  record maps, or a checked pullback that decides `RecordShape.ReadsFrom`.
- Anything of H8-15b, of the arrow category, or of dependent or higher types.

**Choices made here.**
- *The scope error is found by a recursion on the list*, with the constraints numbered from any
  `n`; the statements are the case `n = 0`.
- *Arithmetic is by named lemmas*, not `omega`, so that the validation's proofs use no axiom of
  choice.
- *An equality of well-scoped systems is proved on the two data fields*, the shape by definition
  and the list of constraints by a `List.map` congruence; the third field is a proof.
- *The identity's admitted values are read off the compiled family*, which is the same list, and
  not off exact admission.

**Choice.** One theorem uses `Classical.choice`:
`constraintCompiler_checked_classification_holds`, through #530's classification, which uses it
through #520's theorems on the pole. Every other declaration uses at most `propext` and
`Quot.sound`, the lemmas and the four theorems on the checked constructor and the validated
pullback among them.

**Ledger** (plan §4). Scope: base. Generated here: the nine `_holds` theorems, each with its
statement's row, which is now proved (G1.rel, given S0.* and L.encoding). Support, proved: the
lemmas on the validation, the scope error and the checked compiler (L.encoding, S0.pres), on the
checked constructor and on the equalities of pulled-back systems (L.encoding), and on the
pullback's admitted values and compiled family (S0.pres); `WellScopedSystem.admitted_iff`
(S0.pres); and the two lemmas on a system's sort (S0.pres), whose rows changed module only.
Supplied here: nothing.

**Imports.** `CaseTyped.ConstraintCompilerChecked`, for the statements and the supplied
definitions; `CaseTyped.ConstraintCompilerProofs`, for #530's
`constraintCompiler_admitted_iff_holds`, `constraintCompiler_classification_holds`,
`RecordShape.isValue_value`, and, for the pullback, `constraintCompiler_substitution_holds`,
`constraintCompiler_substitution_comp_holds`, `RecordShape.exists_value_of_isValue`,
`RecordShape.ReadsFrom.comp` and #535's identity laws (`RecordShape.compile_map_pull_identity`,
`LocalConstraint.pull_identity_of_lengths`, `LocalConstraint.pull_pull_identity`,
`LocalConstraint.pull_identity_pull`). No calibration module is imported, and nothing of the arrow
category.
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

/-! ## 4. The checked constructor (the review of #535, item 1)

The checked constructor returns the first scope error when there is one, and otherwise the
well-scoped system of its input. Both cases are read off the two lemmas of section 2 on the first
scope error; the validation enters through `validate_iff`, which shows that the definition's last
case does not occur. Lists of scopes only: no value, no test, no pole and no axiom of choice. -/

namespace RecordShape

/-- **With a scope error the checked constructor returns it** (support; ledger L.encoding): the
definition's first case. -/
theorem systemChecked_of_some {S : RecordShape} {cs : List LocalConstraint} {e : ScopeError}
    (h : S.firstScopeError cs = some e) : S.systemChecked cs = .error e := by
  unfold systemChecked
  rw [h]

/-- **On well-scoped constraints the checked constructor returns their system** (support; ledger
L.encoding; the review of #535, item 1): there is no scope error
(`firstScopeError_eq_none_iff`) and the validation is `true` (`validate_iff`), so the definition's
second case applies, and its last case does not occur. The system is the one with this shape and
these constraints, whatever proof it carries. -/
theorem systemChecked_of_wellScoped {S : RecordShape} {cs : List LocalConstraint}
    (hcs : ∀ c ∈ cs, c.WellScoped S) : S.systemChecked cs = .ok ⟨S, cs, hcs⟩ := by
  unfold systemChecked
  rw [(S.firstScopeError_eq_none_iff cs).mpr hcs]
  exact dite_eq_left ((S.validate_iff cs).mpr hcs)

end RecordShape

/-- **A well-scoped system is its shape and its constraints** (support; ledger L.encoding): two
systems with the same shape and the same list of constraints are equal, the third field being a
proof. *An equality of well-scoped systems* is thus an equality of shapes and of lists of
constraints, scope by scope and row by row. -/
theorem WellScopedSystem.eq_of_shape_of_constraints : ∀ {A B : WellScopedSystem},
    A.shape = B.shape → A.constraints = B.constraints → A = B
  | ⟨_, _, _⟩, ⟨_, _, _⟩, rfl, rfl => rfl

namespace RecordShape

/-- **The checked constructor returns a system iff the constraints are well-scoped and the system
is the input's** (support; ledger L.encoding; the review of #535, item 1): it returns `A` iff every
constraint is well-scoped, `A`'s shape is the shape and `A`'s constraints are the constraints,
*equalities of a shape and of a list*. No axiom of choice. -/
theorem systemChecked_eq_ok_iff (S : RecordShape) (cs : List LocalConstraint)
    (A : WellScopedSystem) :
    S.systemChecked cs = .ok A ↔
      (∀ c ∈ cs, c.WellScoped S) ∧ A.shape = S ∧ A.constraints = cs := by
  cases h : S.firstScopeError cs with
  | none =>
      have hcs := (S.firstScopeError_eq_none_iff cs).mp h
      rw [systemChecked_of_wellScoped hcs]
      constructor
      · intro h'
        rw [← Except.ok.inj h']
        exact ⟨hcs, rfl, rfl⟩
      · rintro ⟨-, hs, hc⟩
        exact congrArg Except.ok
          (WellScopedSystem.eq_of_shape_of_constraints (B := A) hs.symm hc.symm)
  | some e =>
      rw [systemChecked_of_some h]
      refine ⟨fun h' => (nomatch h'), fun h' => ?_⟩
      have hnone := (S.firstScopeError_eq_none_iff cs).mpr h'.1
      rw [h] at hnone
      exact nomatch hnone

/-- **The checked constructor's errors are the checked compiler's** (support; ledger L.encoding;
the review of #535, item 1): it returns an error iff `RecordShape.compileChecked` returns that
error. With a scope error both return it; with none, neither returns an error, the constraints
being well-scoped. *An equality of errors*, under `Except.error`. No axiom of choice. -/
theorem systemChecked_eq_error_iff (S : RecordShape) (cs : List LocalConstraint)
    (e : ScopeError) : S.systemChecked cs = .error e ↔ S.compileChecked cs = .error e := by
  cases h : S.firstScopeError cs with
  | none =>
      rw [systemChecked_of_wellScoped ((S.firstScopeError_eq_none_iff cs).mp h),
        compileChecked_of_none h]
      exact ⟨fun h' => (nomatch h'), fun h' => (nomatch h')⟩
  | some e' =>
      rw [systemChecked_of_some h, compileChecked_of_some h]
      exact ⟨fun h' => by rw [Except.error.inj h'], fun h' => by rw [Except.error.inj h']⟩

end RecordShape

/-- **6. The checked constructor, proved** (generated; ledger G1.rel, given S0.* and L.encoding;
the review of #535, review 6166690965, item 1): `constraintCompiler_checkedSystem`. It returns a
system iff the constraints are well-scoped and the system is the input's
(`RecordShape.systemChecked_eq_ok_iff`), and the constraints are well-scoped iff the validation is
`true` (`RecordShape.validate_iff`); its errors are the checked compiler's
(`RecordShape.systemChecked_eq_error_iff`); on success the checked compiler returns the system's
compiled family (`RecordShape.compileChecked_eq_ok_iff`); and on a well-scoped system's own shape
and constraints it returns that system (`RecordShape.systemChecked_of_wellScoped`). No allowed
relation is read. No axiom of choice. -/
theorem constraintCompiler_checkedSystem_holds : constraintCompiler_checkedSystem := by
  refine ⟨fun S cs => ⟨?_, fun A hA => ((S.systemChecked_eq_ok_iff cs A).mp hA).2,
    S.systemChecked_eq_error_iff cs, fun A hA => ?_⟩, fun A => ?_⟩
  · rw [S.validate_iff cs]
    exact ⟨fun ⟨A, hA⟩ => ((S.systemChecked_eq_ok_iff cs A).mp hA).1,
      fun h => ⟨⟨S, cs, h⟩, RecordShape.systemChecked_of_wellScoped h⟩⟩
  · obtain ⟨hcs, hs, hc⟩ := (S.systemChecked_eq_ok_iff cs A).mp hA
    refine (S.compileChecked_eq_ok_iff cs A.compile).mpr ⟨hcs, ?_⟩
    show A.shape.compile A.constraints = S.compile cs
    rw [hs, hc]
  · exact RecordShape.systemChecked_of_wellScoped A.wellScoped

/-! ## 5. The validated pullback (the review of #535, item 5)

The pullback of a well-scoped system along a map of records is #530's substitution, read on
systems: its admitted values are `constraintCompiler_substitution_holds`'s preimage, and its
composition and its identity are equalities of lists of constraints, from
`constraintCompiler_substitution_comp_holds` and #535's identity laws on `LocalConstraint.pull`.
Nothing about the pole is proved here, and no axiom of choice is used. -/

namespace WellScopedSystem

/-- **The pullback admits a record's value iff the record is allowed and its image is admitted**
(support; ledger S0.pres; #58 record 7342327667, H8-15c, l. 31, "exact preimage at the level of
closed codes"): #530's `constraintCompiler_substitution_holds`, at the system's shape and
constraints, its two hypotheses being the map's and the system's field. *The same admitted values,
along the map.* -/
theorem pullback_admitted_value_iff (B : WellScopedSystem) {S : RecordShape}
    {ρ : Nat → FieldSource} (hρ : B.shape.ReadsFrom S ρ) (a : Nat → Nat) :
    (B.pullback S ρ hρ).Admitted (S.value a) ↔
      (∀ i, i < S.arity → a i < S.size i) ∧ B.Admitted (B.shape.value (readThrough ρ a)) :=
  (constraintCompiler_substitution_holds S B.shape ρ B.constraints hρ B.wellScoped).2 a

/-- **The admitted values of the pullback are the values of the allowed records whose image is
admitted** (support; ledger S0.pres; H8-15c, l. 31): an admitted value is a value of the shape's
sort (`Admitted.isValue`), so a record's value (#530's `RecordShape.exists_value_of_isValue`), to
which `pullback_admitted_value_iff` applies. -/
theorem pullback_admitted_iff (B : WellScopedSystem) {S : RecordShape}
    {ρ : Nat → FieldSource} (hρ : B.shape.ReadsFrom S ρ) (v : Term signature) :
    (B.pullback S ρ hρ).Admitted v ↔
      ∃ a : Nat → Nat, v = S.value a ∧ (∀ i, i < S.arity → a i < S.size i) ∧
        B.Admitted (B.shape.value (readThrough ρ a)) := by
  constructor
  · intro hv
    obtain ⟨a, rfl⟩ := S.exists_value_of_isValue hv.isValue
    exact ⟨a, rfl, (B.pullback_admitted_value_iff hρ a).mp hv⟩
  · rintro ⟨a, rfl, h⟩
    exact (B.pullback_admitted_value_iff hρ a).mpr h

/-- **Pulling back along two maps is pulling back along their composite** (support; ledger
L.encoding; H8-15c, l. 31, "strict composition of restrictions on record values"), for any proof
that the composite is a map of records: *an equality of well-scoped systems*. The shapes are the
same by definition, and the lists of constraints by #530's
`constraintCompiler_substitution_comp_holds`, constraint by constraint. -/
theorem pullback_pullback (C : WellScopedSystem) {T S : RecordShape} {ρ ρ' : Nat → FieldSource}
    (hρ : C.shape.ReadsFrom T ρ) (hρ' : T.ReadsFrom S ρ')
    (h : C.shape.ReadsFrom S (composeSources ρ ρ')) :
    (C.pullback T ρ hρ).pullback S ρ' hρ' = C.pullback S (composeSources ρ ρ') h := by
  refine eq_of_shape_of_constraints rfl ?_
  show (C.constraints.map (LocalConstraint.pull ρ)).map (LocalConstraint.pull ρ') =
    C.constraints.map (LocalConstraint.pull (composeSources ρ ρ'))
  rw [List.map_map]
  exact List.map_congr_left fun c _ => (constraintCompiler_substitution_comp_holds ρ ρ').2 c

/-- **The pullback along the identity map has the same compiled family** (support; ledger S0.pres;
the review of #535, item 5, "semantic equivalence"), *as lists*, whatever the rows of the system's
relations: #535's `RecordShape.compile_map_pull_identity`. The lists of constraints may differ. -/
theorem pullback_identity_compile (B : WellScopedSystem)
    (h : B.shape.ReadsFrom B.shape FieldSource.coord) :
    (B.pullback B.shape FieldSource.coord h).compile = B.compile :=
  B.shape.compile_map_pull_identity B.constraints

/-- **The pullback along the identity map has the same admitted values** (support; ledger S0.pres;
the review of #535, item 5), whatever the rows: its compiled family is the system's
(`pullback_identity_compile`), so its guards are. -/
theorem pullback_identity_admitted_iff (B : WellScopedSystem)
    (h : B.shape.ReadsFrom B.shape FieldSource.coord) (v : Term signature) :
    (B.pullback B.shape FieldSource.coord h).Admitted v ↔ B.Admitted v := by
  show GuardAdmitted B.shape.sort
      ((B.pullback B.shape FieldSource.coord h).compile.map Cylinder.guard) v ↔
    GuardAdmitted B.shape.sort (B.compile.map Cylinder.guard) v
  rw [B.pullback_identity_compile h]

/-- **The pullback along the identity map is the system, when the rows have their scopes'
lengths** (support; ledger L.encoding; the review of #535, item 5, "well-length normalized data"):
*an equality of well-scoped systems*. Each constraint is then pulled back to itself (#535's
`LocalConstraint.pull_identity_of_lengths`). Without the hypothesis the equality fails: a row of
another length is dropped (`Fixtures.fixtureCheckedSystem`). -/
theorem pullback_identity_of_lengths (B : WellScopedSystem)
    (h : B.shape.ReadsFrom B.shape FieldSource.coord)
    (hlen : ∀ c ∈ B.constraints, ∀ t ∈ c.allowed, t.length = c.scope.length) :
    B.pullback B.shape FieldSource.coord h = B := by
  refine eq_of_shape_of_constraints rfl ?_
  show B.constraints.map (LocalConstraint.pull FieldSource.coord) = B.constraints
  exact (List.map_congr_left fun c hc =>
    LocalConstraint.pull_identity_of_lengths (hlen c hc)).trans (List.map_id' _)

/-- **The identity map is a right unit on pulled-back systems** (support; ledger L.encoding; the
review of #535, item 5): pulling a pullback back along the identity changes nothing, *an equality
of well-scoped systems*, since the rows of a pulled-back constraint have its scope's length
(#535's `LocalConstraint.pull_pull_identity`). -/
theorem pullback_pullback_identity (B : WellScopedSystem) {S : RecordShape}
    {ρ : Nat → FieldSource} (hρ : B.shape.ReadsFrom S ρ)
    (h' : S.ReadsFrom S FieldSource.coord) :
    (B.pullback S ρ hρ).pullback S FieldSource.coord h' = B.pullback S ρ hρ := by
  refine eq_of_shape_of_constraints rfl ?_
  show (B.constraints.map (LocalConstraint.pull ρ)).map (LocalConstraint.pull FieldSource.coord) =
    B.constraints.map (LocalConstraint.pull ρ)
  rw [List.map_map]
  exact List.map_congr_left fun c _ => c.pull_pull_identity ρ

/-- **The identity map is a left unit on pullbacks** (support; ledger L.encoding; the review of
#535, item 5): pulling the identity's pullback back along a map is pulling the system back along
the map, *an equality of well-scoped systems*, whatever the rows (#535's
`LocalConstraint.pull_identity_pull`): the rows that the identity drops are dropped by any
pullback. -/
theorem pullback_identity_pullback (B : WellScopedSystem) {S : RecordShape}
    {ρ : Nat → FieldSource} (h : B.shape.ReadsFrom B.shape FieldSource.coord)
    (hρ : B.shape.ReadsFrom S ρ) :
    (B.pullback B.shape FieldSource.coord h).pullback S ρ hρ = B.pullback S ρ hρ := by
  refine eq_of_shape_of_constraints rfl ?_
  show (B.constraints.map (LocalConstraint.pull FieldSource.coord)).map (LocalConstraint.pull ρ) =
    B.constraints.map (LocalConstraint.pull ρ)
  rw [List.map_map]
  exact List.map_congr_left fun c _ => c.pull_identity_pull ρ

end WellScopedSystem

/-- **7. The validated pullback admits exactly the preimage, proved** (generated; ledger G1.rel,
given S0.* and L.encoding; the review of #535, item 5; #58 record 7342327667, H8-15c, l. 31):
`constraintCompiler_pullback`. The shape and the list of constraints are the definition's; the
admitted values are `WellScopedSystem.pullback_admitted_value_iff`, which is #530's
`constraintCompiler_substitution_holds`, and `WellScopedSystem.pullback_admitted_iff`. *The same
admitted values, along the map.* No axiom of choice. -/
theorem constraintCompiler_pullback_holds : constraintCompiler_pullback :=
  fun B _ _ hρ => ⟨rfl, rfl, B.pullback_admitted_value_iff hρ, B.pullback_admitted_iff hρ⟩

/-- **8. The validated pullback respects the composition of maps, proved** (generated; ledger
G1.rel, given S0.* and L.encoding; the review of #535, item 5; H8-15c, l. 31):
`constraintCompiler_pullback_comp`. The composite is a map of records by #535's
`RecordShape.ReadsFrom.comp`, and the two systems are equal by
`WellScopedSystem.pullback_pullback`: *an equality of well-scoped systems*. No axiom of choice. -/
theorem constraintCompiler_pullback_comp_holds : constraintCompiler_pullback_comp :=
  fun C _ _ _ _ hρ hρ' => ⟨hρ.comp hρ', C.pullback_pullback hρ hρ' _⟩

/-- **9. The validated pullback along the identity map, proved** (generated; ledger G1.rel, given
S0.* and L.encoding; the review of #535, item 5): `constraintCompiler_pullback_identity`. The same
compiled family, as lists (`WellScopedSystem.pullback_identity_compile`), hence the same admitted
values (`WellScopedSystem.pullback_identity_admitted_iff`); the system itself when the rows have
their scopes' lengths (`WellScopedSystem.pullback_identity_of_lengths`); and a strict unit on
pulled-back systems (`WellScopedSystem.pullback_pullback_identity`,
`WellScopedSystem.pullback_identity_pullback`). That the pullback along the identity is the system
is not proved, and is false. No axiom of choice. -/
theorem constraintCompiler_pullback_identity_holds : constraintCompiler_pullback_identity :=
  fun B h => ⟨B.pullback_identity_compile h, B.pullback_identity_admitted_iff h,
    B.pullback_identity_of_lengths h,
    fun _ _ hρ h' => ⟨B.pullback_pullback_identity hρ h', B.pullback_identity_pullback h hρ⟩⟩

end TranscendentalSyntax.MLL.CaseTyped
