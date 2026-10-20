import TranscendentalSyntax.IndependentMLLSourceBridge
import TranscendentalSyntax.RayDuality
import TranscendentalSyntax.ScopedReification

/-!
# Computational c-ray matching and occurrence scope (Track C2)

A source-level matching calibration, not execution adequacy.

The Eng--Seiller source Dual predicate independently freshens the two
ray variables before first-order unification. This module checks that
the literal +c(p_v(X)) and -c(p_v(X)) rays produced by the independent
MLL bridge satisfy that predicate, by constructing an explicit joint
substitution (odd variable 1 goes to even variable 0).

The source root variable X is not a global shared mathematical variable
between different stellar star occurrences. The ScopedTerm and ScopeCode
lemmas record that distinction separately. No diagram, fusion, or MGU
admissibility theorem is asserted here.
-/

namespace TranscendentalSyntax.IndependentMLL

/-- Select both signed rays of the *computational c family*, and no
other colour. This is intentionally independent of the testing
constellation's t colour. -/
def computationalSelected (_pol : Bool) (symbol : Nat) : Prop :=
  symbol = 0

/-- The same conclusion's computational root rays have the required
source Dual witness, with independently freshened variables. -/
theorem matching_root_dual {n : Nat} (v : Fin n) :
    SourceStellar.Dual computationalSelected
      (ComputationalPolarity.positive.colourSource
        (⟨v, .root⟩ : LocatedPathTerm n))
      (ComputationalPolarity.negative.colourSource
        (⟨v, .root⟩ : LocatedPathTerm n)) := by
  refine ⟨Or.inl rfl, Or.inl rfl, ?_⟩
  refine ⟨(fun x => if x = 1 then
      (SourceStellar.Term.var 0 : SourceStellar.Term computationalSignature)
      else .var x), ?_⟩
  rfl

/-- Binary path terms have precisely the root variable X (number 0).
Any substitution fixing X fixes the entire uncoloured path, including
every left/right constructor and its argument ordering. -/
private theorem path_subst_fixed
    (θ : Nat → SourceStellar.Term computationalSignature)
    (h0 : θ 0 = .var 0) :
    ∀ path : PathTerm,
      SourceStellar.Term.subst θ path.toSource = path.toSource := by
  intro path
  induction path with
  | root =>
      simpa [PathTerm.toSource, SourceStellar.Term.subst] using h0
  | left tail ih =>
      simp only [PathTerm.toSource, SourceStellar.Term.subst]
      apply congrArg (SourceStellar.Term.app (.plain 2))
      funext i
      change Fin 2 at i
      by_cases hi : i.val = 0
      · simp [hi, Branch.sourceConstant, SourceStellar.Term.subst,
          computationalSignature, SourceStellar.Head.arity]
        all_goals
          apply congrArg (SourceStellar.Term.app (.plain 3))
          funext j
          exact nomatch j
      · simpa [hi] using ih
  | right tail ih =>
      simp only [PathTerm.toSource, SourceStellar.Term.subst]
      apply congrArg (SourceStellar.Term.app (.plain 2))
      funext i
      change Fin 2 at i
      by_cases hi : i.val = 0
      · simp [hi, Branch.sourceConstant, SourceStellar.Term.subst,
          computationalSignature, SourceStellar.Head.arity]
        all_goals
          apply congrArg (SourceStellar.Term.app (.plain 4))
          funext j
          exact nomatch j
      · simpa [hi] using ih

/-- A nontrivial source matching witness: an axiom ray at any finite
left/right address p_v(path(X)) is dual to the negative *root* cut
ray -c(p_v(X)). The joint unifier binds the independently freshened
negative variable X_right to the full positive path term.

This only establishes the existential source Dual judgment; it does
not identify the particular principal MGU or certify a whole stellar
interaction diagram. -/
theorem matching_path_to_root_dual {n : Nat}
    (v : Fin n) (path : PathTerm) :
    SourceStellar.Dual computationalSelected
      (ComputationalPolarity.positive.colourSource
        (⟨v, path⟩ : LocatedPathTerm n))
      (ComputationalPolarity.negative.colourSource
        (⟨v, .root⟩ : LocatedPathTerm n)) := by
  let θ : Nat → SourceStellar.Term computationalSignature :=
    fun x => if x = 1 then path.toSource else .var x
  have hzero : θ 0 = .var 0 := rfl
  have hpath :
      SourceStellar.Term.subst θ
        (SourceStellar.Term.rename (fun x => 2 * x)
          path.toSource) = path.toSource := by
    rw [SourceStellar.Term.subst_rename]
    exact path_subst_fixed (fun x => θ (2 * x))
      (by simpa using hzero) path
  refine ⟨Or.inl rfl, Or.inl rfl, θ, ?_⟩
  simp only [ComputationalPolarity.colourSource,
    ComputationalPolarity.toBool, LocatedPathTerm.toSource,
    SourceStellar.Term.subst, SourceStellar.Term.rename,
    SourceStellar.Term.opposite, SourceStellar.Head.opposite]
  apply congrArg (SourceStellar.Term.app (.colour true 0 (Or.inl rfl)))
  funext i
  apply congrArg (SourceStellar.Term.app (.plain (5 + v.val)))
  funext j
  simpa [PathTerm.toSource, SourceStellar.Term.subst,
    SourceStellar.Term.rename, SourceStellar.Term.opposite, θ]
    using hpath

/-- Read the rigid, uncoloured location-head symbol directly from a
source computational c-ray. The argument of the p_v symbol need not
be normalised or ground for this observation. This probe is only a
structural invariant used in a *negative* matching proof, not an
alternative definition of source Dual or of stellar execution. -/
private def sourceCRayLocation? :
    SourceStellar.Term computationalSignature → Option Nat
  | .app (.colour _ 0 _) args =>
      match args (0 : Fin 1) with
      | .app (.plain f) _ => some f
      | _ => none
  | _ => none

/-- Freshening and arbitrary source substitution do not change the
outer rigid location symbol of a positive axiom ray. -/
private theorem source_positive_location_stable {n : Nat}
    (v : Fin n) (path : PathTerm)
    (θ : Nat → SourceStellar.Term computationalSignature) :
    sourceCRayLocation?
      (SourceStellar.Term.subst θ
        (SourceStellar.Term.rename (fun x => 2 * x)
          (ComputationalPolarity.positive.colourSource
            (⟨v, path⟩ : LocatedPathTerm n)))) =
      some (5 + v.val) := by
  rfl

/-- The same rigid location head survives the source's independent
odd-variable freshening and opposite-ray normalisation for -c. -/
private theorem source_negative_location_stable {n : Nat}
    (w : Fin n) (path : PathTerm)
    (θ : Nat → SourceStellar.Term computationalSignature) :
    sourceCRayLocation?
      (SourceStellar.Term.subst θ
        (SourceStellar.Term.opposite
          (SourceStellar.Term.rename (fun x => 2 * x + 1)
            (ComputationalPolarity.negative.colourSource
              (⟨w, path⟩ : LocatedPathTerm n))))) =
      some (5 + w.val) := by
  rfl

/-- Different source conclusion occurrences have *different rigid
location function symbols*. Hence no first-order substitution can
make their c-rays Dual, regardless of either ray's left/right paths.

The conclusion identity is the source occurrence index; equal-valued
formula labels at different indices do not change this obstruction. -/
theorem mismatched_locations_not_dual {n : Nat}
    (v w : Fin n) (hv : v ≠ w)
    (axiomPath cutPath : PathTerm) :
    ¬ SourceStellar.Dual computationalSelected
      (ComputationalPolarity.positive.colourSource
        (⟨v, axiomPath⟩ : LocatedPathTerm n))
      (ComputationalPolarity.negative.colourSource
        (⟨w, cutPath⟩ : LocatedPathTerm n)) := by
  intro h
  obtain ⟨_, _, θ, hEq⟩ := h
  have hTags := congrArg sourceCRayLocation? hEq
  rw [source_positive_location_stable v axiomPath θ,
      source_negative_location_stable w cutPath θ] at hTags
  have hval : v.val = w.val := by
    have hnum : 5 + v.val = 5 + w.val := Option.some.inj hTags
    omega
  exact hv (Fin.ext hval)

/-- Rigid-location stability for a negative computational ray on
the LEFT of the freshly scoped Dual equation. -/
private theorem source_negative_even_location_stable {n : Nat}
    (v : Fin n) (path : PathTerm)
    (θ : Nat → SourceStellar.Term computationalSignature) :
    sourceCRayLocation?
      (SourceStellar.Term.subst θ
        (SourceStellar.Term.rename (fun x => 2 * x)
          (ComputationalPolarity.negative.colourSource
            (⟨v, path⟩ : LocatedPathTerm n)))) =
      some (5 + v.val) := by
  rfl

/-- Rigid-location stability for a positive computational ray on
the RIGHT, after the source Dual polarity reversal. -/
private theorem source_positive_odd_location_stable {n : Nat}
    (w : Fin n) (path : PathTerm)
    (θ : Nat → SourceStellar.Term computationalSignature) :
    sourceCRayLocation?
      (SourceStellar.Term.subst θ
        (SourceStellar.Term.opposite
          (SourceStellar.Term.rename (fun x => 2 * x + 1)
            (ComputationalPolarity.positive.colourSource
              (⟨w, path⟩ : LocatedPathTerm n))))) =
      some (5 + w.val) := by
  rfl

/-- Dual matching cannot cross distinct rigid location symbols when
the negative ray is on the LEFT and the positive ray on the RIGHT.
This reverse orientation is needed because an undirected dependency
edge may be represented with either source/target orientation. -/
theorem mismatched_locations_not_dual_reversed {n : Nat}
    (v w : Fin n) (hv : v ≠ w)
    (leftPath rightPath : PathTerm) :
    ¬ SourceStellar.Dual computationalSelected
      (ComputationalPolarity.negative.colourSource
        (⟨v, leftPath⟩ : LocatedPathTerm n))
      (ComputationalPolarity.positive.colourSource
        (⟨w, rightPath⟩ : LocatedPathTerm n)) := by
  intro h
  obtain ⟨_, _, θ, hEq⟩ := h
  have hTags := congrArg sourceCRayLocation? hEq
  rw [source_negative_even_location_stable v leftPath θ,
      source_positive_odd_location_stable w rightPath θ] at hTags
  have hval : v.val = w.val := by
    have hnum : 5 + v.val = 5 + w.val := Option.some.inj hTags
    omega
  exact hv (Fin.ext hval)

/-- Exact source matching classification for the computational
axiom-versus-root-cut interface: an addressed +c axiom ray can match
a -c root-cut ray if and only if they name the *same* source
conclusion occurrence. The path itself is arbitrary, because its
prefix may be assigned to the independently freshened cut variable.

This is a one-ray existence criterion only, not a certified
stellar diagram or a statement about joint matching of all rays. -/
theorem path_root_dual_iff_same_location {n : Nat}
    (v w : Fin n) (path : PathTerm) :
    SourceStellar.Dual computationalSelected
      (ComputationalPolarity.positive.colourSource
        (⟨v, path⟩ : LocatedPathTerm n))
      (ComputationalPolarity.negative.colourSource
        (⟨w, .root⟩ : LocatedPathTerm n)) ↔
      v = w := by
  constructor
  · intro h
    by_cases heq : v = w
    · exact heq
    · exact False.elim
        ((mismatched_locations_not_dual v w heq path .root) h)
  · intro h
    subst w
    exact matching_path_to_root_dual v path

/-- Two positive computational c-rays can never be source-Dual:
the source Dual equation reverses the polarity of the *second* ray,
leaving incompatible rigid outer signed colour heads. This holds for
arbitrary addresses, locations, and independently freshened variables.

Consequently, any extra dependency edge attached to a free positive
ray must use a negative c-ray at its opposite endpoint. -/
theorem positive_positive_not_dual {n : Nat}
    (v w : Fin n) (a b : PathTerm) :
    ¬ SourceStellar.Dual computationalSelected
      (ComputationalPolarity.positive.colourSource
        (⟨v, a⟩ : LocatedPathTerm n))
      (ComputationalPolarity.positive.colourSource
        (⟨w, b⟩ : LocatedPathTerm n)) := by
  intro h
  obtain ⟨_, _, θ, heq⟩ := h
  simp only [ComputationalPolarity.colourSource,
    ComputationalPolarity.toBool,
    SourceStellar.Term.subst,
    SourceStellar.Term.rename,
    SourceStellar.Term.opposite,
    SourceStellar.Head.opposite] at heq
  cases heq

/-- Two negative computational c-rays cannot be source-Dual,
independently of addresses and freshened variables. Together with
positive_positive_not_dual, this rules out all same-sign candidate
dependency edges in the computational input. -/
theorem negative_negative_not_dual {n : Nat}
    (v w : Fin n) (a b : PathTerm) :
    ¬ SourceStellar.Dual computationalSelected
      (ComputationalPolarity.negative.colourSource
        (⟨v, a⟩ : LocatedPathTerm n))
      (ComputationalPolarity.negative.colourSource
        (⟨w, b⟩ : LocatedPathTerm n)) := by
  intro h
  obtain ⟨_, _, θ, heq⟩ := h
  simp only [ComputationalPolarity.colourSource,
    ComputationalPolarity.toBool,
    SourceStellar.Term.subst,
    SourceStellar.Term.rename,
    SourceStellar.Term.opposite,
    SourceStellar.Head.opposite] at heq
  cases heq

/-- In particular, the same-sign obstruction remains valid for
independent bijective alpha-renamings of BOTH negative ray templates,
as used in the diagram-quotient representative comparison. -/
theorem negative_negative_not_dual_renamed {n : Nat}
    (v w : Fin n) (a b : PathTerm)
    (ρ τ : SourceStellar.VariablePermutation) :
    ¬ SourceStellar.Dual computationalSelected
      (SourceStellar.Term.rename ρ.forward
        (ComputationalPolarity.negative.colourSource
          (⟨v, a⟩ : LocatedPathTerm n)))
      (SourceStellar.Term.rename τ.forward
        (ComputationalPolarity.negative.colourSource
          (⟨w, b⟩ : LocatedPathTerm n))) := by
  intro h
  exact negative_negative_not_dual v w a b
    ((SourceStellar.dual_rename_iff computationalSelected
      (ComputationalPolarity.negative.colourSource
        (⟨v, a⟩ : LocatedPathTerm n))
      (ComputationalPolarity.negative.colourSource
        (⟨w, b⟩ : LocatedPathTerm n)) ρ τ).mp h)

/-- A negative root ray and a positive root ray from the SAME
conclusion index are source-Dual in the REVERSE orientation too. -/
theorem matching_root_dual_reversed {n : Nat} (v : Fin n) :
    SourceStellar.Dual computationalSelected
      (ComputationalPolarity.negative.colourSource
        (⟨v, .root⟩ : LocatedPathTerm n))
      (ComputationalPolarity.positive.colourSource
        (⟨v, .root⟩ : LocatedPathTerm n)) := by
  refine ⟨Or.inl rfl, Or.inl rfl, ?_⟩
  refine ⟨(fun x => if x = 1 then
      (SourceStellar.Term.var 0 : SourceStellar.Term computationalSignature)
      else .var x), ?_⟩
  rfl

/-- EXACT root-ray Dual criterion, for BOTH source edge orientations:
the colours must be opposite and the rigid conclusion-location
indices identical. Neither signed colour compatibility alone nor
single-ray first-order unifiability without the rigid location head
is sufficient. -/
theorem root_dual_iff_opposite_same_location {n : Nat}
    (a b : ComputationalPolarity) (v w : Fin n) :
    SourceStellar.Dual computationalSelected
      (a.colourSource (⟨v, .root⟩ : LocatedPathTerm n))
      (b.colourSource (⟨w, .root⟩ : LocatedPathTerm n)) ↔
      a ≠ b ∧ v = w := by
  cases a with
  | positive =>
      cases b with
      | positive =>
          constructor
          · intro h
            exact False.elim
              ((positive_positive_not_dual v w .root .root) h)
          · rintro ⟨h, _⟩
            exact False.elim (h rfl)
      | negative =>
          simpa using (path_root_dual_iff_same_location v w .root)
  | negative =>
      cases b with
      | positive =>
          constructor
          · intro h
            have hv : v = w := by
              by_cases heq : v = w
              · exact heq
              · exact False.elim
                  ((mismatched_locations_not_dual_reversed
                    v w heq .root .root) h)
            exact ⟨by decide, hv⟩
          · rintro ⟨_, rfl⟩
            exact matching_root_dual_reversed v
      | negative =>
          constructor
          · intro h
            exact False.elim
              ((negative_negative_not_dual v w .root .root) h)
          · rintro ⟨h, _⟩
            exact False.elim (h rfl)

/-- Distinct left and right address routes both admit the SAME
negative root-cut ray as an individual source Dual match.

This is the precise obstruction to inferring deterministic diagram
choice from ray-level Dual alone: the two mathematical derivations
of duality use potentially different substitutions. No claim of
simultaneous/joint solvability is made. -/
theorem branching_root_cut_has_two_candidate_matches {n : Nat}
    (v : Fin n) :
    SourceStellar.Dual computationalSelected
      (ComputationalPolarity.positive.colourSource
        (⟨v, .left .root⟩ : LocatedPathTerm n))
      (ComputationalPolarity.negative.colourSource
        (⟨v, .root⟩ : LocatedPathTerm n)) ∧
    SourceStellar.Dual computationalSelected
      (ComputationalPolarity.positive.colourSource
        (⟨v, .right .root⟩ : LocatedPathTerm n))
      (ComputationalPolarity.negative.colourSource
        (⟨v, .root⟩ : LocatedPathTerm n)) := by
  exact ⟨matching_path_to_root_dual v (.left .root),
         matching_path_to_root_dual v (.right .root)⟩

/-- These are genuinely different *syntactic address routes* even
though both separately match the same negative root-cut template. -/
theorem left_right_addresses_distinct :
    (PathTerm.left PathTerm.root) ≠
      (PathTerm.right PathTerm.root) := by
  decide

/-- The source is not allowed to conflate X of two different star
occurrences merely because each template uses local variable 0. -/
theorem independent_template_variables {m : Nat}
    (left right : Fin m) (h : left ≠ right) :
    (SourceStellar.ScopedTerm.var left 0 :
      SourceStellar.ScopedTerm computationalSignature (Fin m)) ≠
    SourceStellar.ScopedTerm.var right 0 :=
  SourceStellar.ScopedTerm.variables_disjoint h

/-- The existing arithmetic source-code injection gives two distinct
global names to the *same* local variable under different occurrences.
This is about source variable allocation, not equality of ray values. -/
theorem distinct_reified_variable_names {m : Nat}
    (left right : Fin m) (h : left ≠ right) :
    (SourceStellar.ScopeCode.forFin m).encode left 0 ≠
      (SourceStellar.ScopeCode.forFin m).encode right 0 := by
  intro heq
  exact h ((SourceStellar.ScopeCode.forFin m).injective heq).1

end TranscendentalSyntax.IndependentMLL
