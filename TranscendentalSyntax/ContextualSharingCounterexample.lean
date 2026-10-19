import TranscendentalSyntax.ScopedGroundUnification

/-!
# Contextual adequacy: correlations between open ports matter

This is a **source-term-equation observation experiment** for Issue #64
and Issue #58 B1.2/D. It uses the same occurrence-scoped, arbitrary-arity
first-order syntax and satisfiability notion as source diagram link
equations, not the finite binary model.

The test is JOINT source-equation solvability under a shared substitution.
It is not ES2022 Definition 5.1's execution-based orthogonality, whose
witness quotient and multiplicity are under independent investigation.

Two open equation systems have the same two literal boundary rays and
exactly the same possible values at each port *separately*, yet a single
context requesting two distinct ground outputs is compatible with only
one. The lost information is variable sharing across the two ports.
-/

namespace TranscendentalSyntax.SourceStellar

namespace ContextualSharing

variable {σ : Signature}

/-- An open source-equation model with two ordered exposed terms and
one hidden equation. Both the exterior test and the hidden constraint
are interpreted under *one* scoped substitution. -/
structure OpenPair (σ : Signature) where
  exposed : Bool → ScopedTerm σ Unit
  interior : ScopedEquation σ Unit

private def first : ScopedTerm σ Unit := .var () 0
private def second : ScopedTerm σ Unit := .var () 1

/-- The same literal boundary in both systems: X and Y are separate
variables, with no hidden constraint tying them together. -/
def independent (σ : Signature) : OpenPair σ where
  exposed := fun side => if side then second else first
  interior := ⟨first, first⟩

/-- Same literal boundary X,Y, but the interior equation X=Y
forces the two outputs to agree under any common solution. -/
def shared (σ : Signature) : OpenPair σ where
  exposed := fun side => if side then second else first
  interior := ⟨first, second⟩

/-- The naive interface observes exposed terms but deliberately omits
hidden equations and any correlation between allowed substitutions. -/
def boundaryOnly (p : OpenPair σ) := p.exposed

theorem same_boundary :
    boundaryOnly (independent σ) = boundaryOnly (shared σ) := rfl

/-- All output values available *individually* at a boundary port.
The existential substitution may vary independently for each query;
that existential is exactly where cross-port dependence is lost. -/
def PortValue (p : OpenPair σ) (port : Bool)
    (value : ScopedTerm σ Unit) : Prop :=
  ∃ θ : Unit → Nat → ScopedTerm σ Unit,
    ScopedEquation.Satisfied θ p.interior ∧
    ScopedTerm.subst θ (p.exposed port) = value

/-- Every term, including terms with open variables, occurs as a
possible value of either port of the independent system. -/
theorem independent_all_marginals
    (port : Bool) (value : ScopedTerm σ Unit) :
    PortValue (independent σ) port value := by
  refine ⟨fun _ _ => value, ?_, ?_⟩
  · rfl
  · cases port <;> rfl

/-- The shared system has *exactly the same unary port values*.
For each individual query, assigning both X and Y the queried term
solves X=Y. Those choices cannot be made independently in a joint test. -/
theorem shared_all_marginals
    (port : Bool) (value : ScopedTerm σ Unit) :
    PortValue (shared σ) port value := by
  refine ⟨fun _ _ => value, ?_, ?_⟩
  · rfl
  · cases port <;> rfl

/-- The systems cannot be distinguished by any independent, per-port
possible-value query, even if such queries range over *all* source
terms rather than a finite collection of probes. -/
theorem identical_marginal_observations :
    ∀ port value,
      PortValue (independent σ) port value ↔
      PortValue (shared σ) port value := by
  intro port value
  exact ⟨fun _ => shared_all_marginals port value,
    fun _ => independent_all_marginals port value⟩

/-- A genuine two-port *joint* source-equation test, requiring one
common substitution for the hidden constraints and both exposed
equations. This is a model of an admissible symbolic open context,
not an asserted stellar-execution orthogonality. -/
def JointTest (p : OpenPair σ)
    (left right : ScopedTerm σ Unit) : Prop :=
  ∃ θ : Unit → Nat → ScopedTerm σ Unit,
    ScopedEquation.Satisfied θ p.interior ∧
    ScopedTerm.subst θ (p.exposed false) =
      ScopedTerm.subst θ left ∧
    ScopedTerm.subst θ (p.exposed true) =
      ScopedTerm.subst θ right

/-- Independent variables can pass a context assigning distinct
*ground* terms to the two exposed ports. -/
theorem independent_accepts_ground_pair
    (a b : ScopedTerm σ Unit)
    (ha : ScopedTerm.Ground a)
    (hb : ScopedTerm.Ground b) :
    JointTest (independent σ) a b := by
  let θ : Unit → Nat → ScopedTerm σ Unit :=
    fun _ x => if x = 0 then a else b
  refine ⟨θ, ?_, ?_, ?_⟩
  · rfl
  · change θ () 0 = ScopedTerm.subst θ a
    rw [ScopedTerm.subst_ground θ a ha]
    rfl
  · change θ () 1 = ScopedTerm.subst θ b
    rw [ScopedTerm.subst_ground θ b hb]
    rfl

/-- A shared-variable constraint prohibits joint testing at two
different ground values: equal outputs must follow from the *same*
substitution that solves the interior equation. -/
theorem shared_rejects_distinct_ground_pair
    (a b : ScopedTerm σ Unit)
    (ha : ScopedTerm.Ground a)
    (hb : ScopedTerm.Ground b)
    (hne : a ≠ b) :
    ¬ JointTest (shared σ) a b := by
  rintro ⟨θ, heq, hleft, hright⟩
  have hh : a = b := by
    calc
      a = ScopedTerm.subst θ a :=
        (ScopedTerm.subst_ground θ a ha).symm
      _ = ScopedTerm.subst θ first := hleft.symm
      _ = ScopedTerm.subst θ second := heq
      _ = ScopedTerm.subst θ b := hright
      _ = b := ScopedTerm.subst_ground θ b hb
  exact hne hh

/-- Counterexample theorem: even the full *pair of unary sets of
reachable source terms*, together with the exact displayed boundary,
cannot determine all permissible joint first-order interactions. -/
theorem unary_interface_not_contextually_adequate
    (a b : ScopedTerm σ Unit)
    (ha : ScopedTerm.Ground a)
    (hb : ScopedTerm.Ground b)
    (hne : a ≠ b) :
    boundaryOnly (independent σ) = boundaryOnly (shared σ) ∧
    (∀ port value,
      PortValue (independent σ) port value ↔
      PortValue (shared σ) port value) ∧
    JointTest (independent σ) a b ∧
    ¬ JointTest (shared σ) a b := by
  exact ⟨same_boundary, identical_marginal_observations,
    independent_accepts_ground_pair a b ha hb,
    shared_rejects_distinct_ground_pair a b ha hb hne⟩

/-! ## Explicit source signature and fully closed distinguishing test -/

/-- Two separate nullary plain symbols (0 and 1); no colours are
needed to observe the sharing obstruction, and no syntactic MGU
selection is built into the fixture. -/
def twoConstants : Signature where
  arity := fun _ => 0
  colourable := fun _ => False

def a : ScopedTerm twoConstants Unit :=
  .app (.plain 0) (fun i => Fin.elim0 i)

def b : ScopedTerm twoConstants Unit :=
  .app (.plain 1) (fun i => Fin.elim0 i)

theorem a_ground : ScopedTerm.Ground a := by
  intro i
  exact Fin.elim0 i

theorem b_ground : ScopedTerm.Ground b := by
  intro i
  exact Fin.elim0 i

theorem a_ne_b : a ≠ b := by
  simp [a, b]

/-- A concrete counterexample with two different closed output
symbols and exactly two exposed scoped-variable terms. -/
theorem two_constants_distinguish :
    boundaryOnly (independent twoConstants) =
        boundaryOnly (shared twoConstants) ∧
    (∀ port value,
      PortValue (independent twoConstants) port value ↔
      PortValue (shared twoConstants) port value) ∧
    JointTest (independent twoConstants) a b ∧
    ¬ JointTest (shared twoConstants) a b :=
  unary_interface_not_contextually_adequate a b a_ground b_ground a_ne_b

/-- A minimal interface capable of recording the missing correlation
is the *joint* relation itself. This is a mathematical specification,
not a compact computable representation or claim of stellar completeness. -/
def JointBehaviour (p : OpenPair σ) :
    ScopedTerm σ Unit → ScopedTerm σ Unit → Prop :=
  fun left right => JointTest p left right

theorem jointBehaviour_contextual_sound
    (p q : OpenPair σ)
    (h : JointBehaviour p = JointBehaviour q)
    (left right : ScopedTerm σ Unit) :
    JointTest p left right ↔ JointTest q left right := by
  have heq : JointTest p left right = JointTest q left right :=
    congrFun (congrFun h left) right
  constructor
  · intro hp
    exact heq ▸ hp
  · intro hq
    exact heq.symm ▸ hq

end ContextualSharing

end TranscendentalSyntax.SourceStellar
