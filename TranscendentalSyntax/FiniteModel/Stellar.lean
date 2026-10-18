import TranscendentalSyntax.FiniteModel.Term

/-!
# Stellar syntax and occurrence-wise ray injectivity

Study 20's correction: different occurrences of a reusable star have fresh
identities; a *ray occurrence* may participate in at most one link. This file
records syntax only: the existence of a Diagram value is not a correctness
or a saturation certificate.
-/

namespace TranscendentalSyntax

universe u

structure Ray (Symbol : Type u) where
  color : Nat
  positive : Bool
  address : Term Symbol
  deriving DecidableEq, Repr

abbrev Star (Symbol : Type u) := List (Ray Symbol)

structure Port where
  occurrence : Nat
  ray : Nat
  deriving DecidableEq, Repr

structure Link where
  left : Port
  right : Port
  deriving DecidableEq, Repr

structure Diagram (Symbol : Type u) where
  occurrences : List (Star Symbol)
  links : List Link

namespace Link

/-- Two edges do not reuse the same port in either direction. -/
def Disjoint (e f : Link) : Prop :=
  e.left ≠ f.left ∧ e.left ≠ f.right ∧
  e.right ≠ f.left ∧ e.right ≠ f.right

end Link

namespace Diagram

variable {Symbol : Type u}

/-- This is an occurrence-wise injectivity condition, not the 2022 paper's
    weaker requirement that a ray-link graph be simple. -/
def RayInjective (d : Diagram Symbol) : Prop :=
  d.links.Pairwise Link.Disjoint ∧
  ∀ e ∈ d.links, e.left ≠ e.right

/-- Lookup of a ray by occurrence and position is partial. -/
def rayAt (d : Diagram Symbol) (p : Port) : Option (Ray Symbol) :=
  (d.occurrences[p.occurrence]?).bind (fun s => s[p.ray]?)

end Diagram
end TranscendentalSyntax
