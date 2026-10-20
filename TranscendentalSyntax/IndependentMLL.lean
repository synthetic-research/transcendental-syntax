/-!
# Independent MLL syntax and sequent rules (Track C1)

This is a source-side specification, NOT the stellar calculus and NOT
a proof of the Eng--Seiller 2022 correctness or cut-simulation results.

A one-sided, negation-normal-form presentation of multiplicative
linear logic. The MLL/MIX distinction is explicit; the next steps are
independent proof structures, Danos--Regnier switchings and genuine
cut reduction. No stellar module is imported here.

Source target: Eng--Seiller (2022) section 4; Issue #63.
-/

namespace TranscendentalSyntax.IndependentMLL

/-- Multiplicative linear logic formulas in negation-normal form,
with separate positive and negative atoms. -/
inductive Formula where
  | pos (name : Nat)
  | neg (name : Nat)
  | tensor (left right : Formula)
  | par (left right : Formula)
  deriving DecidableEq, Repr

namespace Formula

/-- Syntactic connective depth, independent of occurrence numbering.
Every tensor/par principal is deeper than either premise. -/
def height : Formula → Nat
  | .pos _ => 0
  | .neg _ => 0
  | .tensor a b => max a.height b.height + 1
  | .par a b => max a.height b.height + 1


/-- Linear negation as a syntactic involution. -/
def dual : Formula → Formula
  | .pos n => .neg n
  | .neg n => .pos n
  | .tensor a b => .par (dual a) (dual b)
  | .par a b => .tensor (dual a) (dual b)

@[simp] theorem dual_dual (a : Formula) : dual (dual a) = a := by
  induction a with
  | pos _ => rfl
  | neg _ => rfl
  | tensor a b iha ihb =>
      simp [dual, iha, ihb]
  | par a b iha ihb =>
      simp [dual, iha, ihb]

theorem dual_injective {a b : Formula} (h : dual a = dual b) : a = b := by
  calc
    a = dual (dual a) := (dual_dual a).symm
    _ = dual (dual b) := congrArg dual h
    _ = b := dual_dual b

@[simp] theorem dual_tensor (a b : Formula) :
    dual (.tensor a b) = .par (dual a) (dual b) := rfl

@[simp] theorem dual_par (a b : Formula) :
    dual (.par a b) = .tensor (dual a) (dual b) := rfl

end Formula

/-- One-sided sequents are finite lists with explicit exchange.
Occurrence multiplicity is retained; we do not quotient by sets. -/
abbrev Sequent := List Formula

/-- Source-side sequent derivability for MLL (`mixAllowed = false`)
and MLL+MIX (`mixAllowed = true`).

This is *not* a Danos--Regnier proof-net correctness predicate: that
requires a separate independent proof-structure definition. -/
inductive Derivation (mixAllowed : Bool) : Sequent → Type where
  | ax (name : Nat) : Derivation mixAllowed [.pos name, .neg name]
  | tensor {Γ Δ : Sequent} {a b : Formula}
      (left : Derivation mixAllowed (a :: Γ))
      (right : Derivation mixAllowed (b :: Δ)) :
      Derivation mixAllowed (.tensor a b :: (Γ ++ Δ))
  | par {Γ : Sequent} {a b : Formula}
      (premise : Derivation mixAllowed (a :: b :: Γ)) :
      Derivation mixAllowed (.par a b :: Γ)
  | exchange {Γ Δ : Sequent}
      (permutation : List.Perm Γ Δ)
      (premise : Derivation mixAllowed Γ) :
      Derivation mixAllowed Δ
  | cut {Γ Δ : Sequent} (a : Formula)
      (left : Derivation mixAllowed (a :: Γ))
      (right : Derivation mixAllowed (a.dual :: Δ)) :
      Derivation mixAllowed (Γ ++ Δ)
  | mix {Γ Δ : Sequent}
      (permission : mixAllowed = true)
      (left : Derivation mixAllowed Γ)
      (right : Derivation mixAllowed Δ) :
      Derivation mixAllowed (Γ ++ Δ)

/-- The source specification can express a non-atomic multiplicative
proof from two independent axiom sequents without stellar execution. -/
def twoAxiomsTensor (a b : Nat) :
    Derivation false
      [.tensor (.pos a) (.pos b), .neg a, .neg b] := by
  exact .tensor (.ax a) (.ax b)

/-- Mix is available only in the explicit MLL+MIX source system. -/
def twoAxiomsMix (a b : Nat) :
    Derivation true
      [.pos a, .neg a, .pos b, .neg b] := by
  exact .mix rfl (.ax a) (.ax b)

end TranscendentalSyntax.IndependentMLL
