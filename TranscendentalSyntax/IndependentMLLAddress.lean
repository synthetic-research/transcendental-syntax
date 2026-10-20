import TranscendentalSyntax.IndependentMLLProofNet

/-!
# Occurrence-indexed addresses for independent MLL proof structures

Track C, Issue #58 C2 / Issue #63 follow-on.
Eng--Seiller 2022, Definitions 4.8--4.11 and Figure 26.

Addresses are mathematical data, not yet stellar terms. They identify an
atom by its cut-free conclusion *occurrence* and the left/right route from
that conclusion through tensor/par links. The printed source uses the term
p_c(l · ... · r · X); we keep the conclusion c and its ordered path separate
until the source-side encoding is established.

All computations below ignore cut edges. In an arbitrary malformed
structure a directed cycle or ambiguous parent can occur; we use bounded
fuel and report None when the budget is exhausted. A future totality theorem
must derive sufficient fuel and uniqueness from appropriate well-formedness.
-/

namespace TranscendentalSyntax.IndependentMLL

variable {n : Nat}

/-- Left/right choice at an introduction link, relative to its principal. -/
inductive Branch where
  | left
  | right
  deriving DecidableEq, Repr, BEq

/-- The identity of the cut-free root occurrence and the ordered path
from that root down to the selected atom. -/
structure AtomAddress (n : Nat) where
  conclusion : Fin n
  path : List Branch
  deriving DecidableEq, Repr

namespace ProofStructure

/-- The introducing connective, if any, that consumes occurrence v.
A formula occurrence has at most one such consumer in well-formed nets. -/
def binaryParent? (links : List (BinaryLink n)) (v : Fin n) :
    Option (Fin n × Branch) :=
  match links.find? (fun l => l.left == v || l.right == v) with
  | none => none
  | some link =>
      if link.left == v then some (link.principal, .left)
      else some (link.principal, .right)

/-- Deliberately ignores cuts: the source address is computed in S
with cut links removed. -/
def connectiveParent? (p : ProofStructure n) (v : Fin n) :
    Option (Fin n × Branch) :=
  match binaryParent? p.tensors v with
  | some parent => some parent
  | none => binaryParent? p.pars v

/-- Follow introduction links toward a cut-free conclusion.
Each step prepends its branch, so the list reads from root to atom. -/
def ascendAddress? (p : ProofStructure n) :
    Nat → Fin n → List Branch → Option (AtomAddress n)
  | 0, v, path =>
      match p.connectiveParent? v with
      | none => some ⟨v, path⟩
      | some _ => none
  | fuel + 1, v, path =>
      match p.connectiveParent? v with
      | none => some ⟨v, path⟩
      | some (parent, direction) =>
          ascendAddress? p fuel parent (direction :: path)

/-- Address of an atomic occurrence. The optional result makes
unresolved or cyclic malformed inputs explicit instead of silently
inventing a root. -/
def atomAddress? (p : ProofStructure n) (v : Fin n) :
    Option (AtomAddress n) :=
  if (p.label v).isAtom then p.ascendAddress? (n + 1) v []
  else none

/-- Changing only the cuts leaves source atomic addresses unchanged.
This is the literal cut-free aspect of Definition 4.9, before any
claim about fusion or stellar execution. -/
theorem atomAddress_ignoresCuts (p : ProofStructure n)
    (newCuts : List (Edge n)) (v : Fin n) :
    ({ p with cuts := newCuts }).atomAddress? v = p.atomAddress? v := by
  rfl

/-- A formula occurrence's address is independent of its cut consumer,
including whether that occurrence is itself a cut endpoint. -/
theorem ascendAddress_ignoresCuts (p : ProofStructure n)
    (newCuts : List (Edge n)) (fuel : Nat)
    (v : Fin n) (path : List Branch) :
    ({ p with cuts := newCuts }).ascendAddress? fuel v path =
      p.ascendAddress? fuel v path := by
  rfl

end ProofStructure

namespace AddressExamples

/-- The tensor net from C1 has two atoms under the tensor conclusion
and two atoms that are already conclusions. -/
example :
    ProofStructure.atomAddress? Examples.tensorNet 0 =
      some ⟨4, [.left]⟩ := by decide

example :
    ProofStructure.atomAddress? Examples.tensorNet 2 =
      some ⟨4, [.right]⟩ := by decide

example :
    ProofStructure.atomAddress? Examples.tensorNet 1 =
      some ⟨1, []⟩ := by decide

/-- The tensor/par net has two independent conclusion roots, and the
same left/right addresses before and after adding a cut between them. -/
example :
    ProofStructure.atomAddress? Examples.tensorParProof 1 =
      some ⟨5, [.left]⟩ := by decide

example :
    ProofStructure.atomAddress? Examples.tensorParProof 3 =
      some ⟨5, [.right]⟩ := by decide

example :
    ProofStructure.atomAddress? Examples.cyclicSwitching 1 =
      ProofStructure.atomAddress? Examples.tensorParProof 1 := by
  exact ProofStructure.atomAddress_ignoresCuts
    Examples.tensorParProof [(4, 5)] 1

/-- The entire address remains occurrence-sensitive even if the
formula labels of two leaves happen to be syntactically equal. -/
example : (⟨(0 : Fin 4), []⟩ : AtomAddress 4) ≠
    (⟨(1 : Fin 4), []⟩ : AtomAddress 4) := by decide

end AddressExamples
end TranscendentalSyntax.IndependentMLL
