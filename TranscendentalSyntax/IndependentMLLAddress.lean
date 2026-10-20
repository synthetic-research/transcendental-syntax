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

/-- First-order *shape* of the path argument in ES2022 Definition 4.9.
This is independent of the stellar source signature; its constructors
represent the path symbols l and r and the shared variable X. -/
inductive PathTerm where
  | root
  | left (tail : PathTerm)
  | right (tail : PathTerm)
  deriving DecidableEq, Repr

namespace PathTerm

/-- A root-to-atom path as nested left/right constructors. -/
def encode : List Branch → PathTerm
  | [] => .root
  | .left :: bs => .left (encode bs)
  | .right :: bs => .right (encode bs)

/-- The inverse on precisely this path-term grammar. -/
def decode : PathTerm → List Branch
  | .root => []
  | .left tail => .left :: decode tail
  | .right tail => .right :: decode tail

theorem decode_encode (bs : List Branch) :
    decode (encode bs) = bs := by
  induction bs with
  | nil => rfl
  | cons direction tail ih =>
      cases direction <;> simp [encode, decode, ih]

end PathTerm

/-- Abstract source term p_c(path(X)), retaining the identity of the
conclusion occurrence c until source-template scoping is resolved. -/
structure LocatedPathTerm (n : Nat) where
  conclusion : Fin n
  argument : PathTerm
  deriving DecidableEq, Repr

namespace AtomAddress

def encode (a : AtomAddress n) : LocatedPathTerm n :=
  ⟨a.conclusion, PathTerm.encode a.path⟩

end AtomAddress

namespace LocatedPathTerm

def decode (t : LocatedPathTerm n) : AtomAddress n :=
  ⟨t.conclusion, PathTerm.decode t.argument⟩

theorem decode_encode (a : AtomAddress n) :
    decode (AtomAddress.encode a) = a := by
  cases a with
  | mk conclusion path =>
      simp [decode, AtomAddress.encode, PathTerm.decode_encode]

/-- The abstraction faithfully records occurrence identities and route
positions; no quotient by formula label or output value is involved. -/
theorem addressEncoding_injective :
    Function.Injective (AtomAddress.encode (n := n)) := by
  intro a b h
  have h' := congrArg decode h
  simpa [decode_encode] using h'

end LocatedPathTerm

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

/-- Ignore the cut inventory while computing the address tree. -/
def withoutCuts (p : ProofStructure n) : ProofStructure n :=
  { p with cuts := [] }

/-- An index-independent, finite fuel budget: sum of the positive
syntactic heights of every possible occurrence position.

The budget deliberately depends only on the formula labels, not on
the choice/order of connective links or the presence of cuts. This
makes the cut-insensitivity of addresses definitional. -/
def heightBudget (p : ProofStructure n) : Nat :=
  ((List.finRange n).map (fun v => (p.label v).height + 1)).sum

/-- Address of an atomic occurrence. The optional result makes
unresolved or cyclic malformed inputs explicit instead of silently
inventing a root. -/
def atomAddress? (p : ProofStructure n) (v : Fin n) :
    Option (AtomAddress n) :=
  if v ∈ p.live then
    if (p.label v).isAtom then p.withoutCuts.ascendAddress? p.heightBudget v []
    else none
  else none

/-- A removed or never-live position cannot produce an atomic address,
even if its stored formula label is an atom. -/
theorem atomAddress_none_of_not_live (p : ProofStructure n)
    (v : Fin n) (h : v ∉ p.live) :
    p.atomAddress? v = none := by
  simp [atomAddress?, h]

/-- A deliberately explicit well-founded fragment: every connective
parent has a strictly greater occurrence index than its premise.
This is a topological *presentation condition*, not a consequence
already established from Danos--Regnier switching correctness. -/
def IndexRanked (p : ProofStructure n) : Prop :=
  ∀ v w direction,
    p.connectiveParent? v = some (w, direction) →
    v.val < w.val

/-- The finite address walk terminates with sufficient fuel when the
connective-parent relation follows increasing occurrence indices.
This proof never consults stellar execution, cut edges or formula values. -/
private theorem ascendAddress_some_of_indexRanked
    (p : ProofStructure n) (hRank : p.IndexRanked) :
    ∀ fuel (v : Fin n) (path : List Branch),
      n - v.val ≤ fuel →
      ∃ a, p.ascendAddress? fuel v path = some a := by
  intro fuel
  induction fuel with
  | zero =>
      intro v path hbound
      have hv := v.isLt
      omega
  | succ fuel ih =>
      intro v path hbound
      cases hp : p.connectiveParent? v with
      | none =>
          exact ⟨⟨v, path⟩, by simp [ascendAddress?, hp]⟩
      | some parent =>
          rcases parent with ⟨w, direction⟩
          have hlt : v.val < w.val := hRank v w direction hp
          have hbound' : n - w.val ≤ fuel := by
            have hv := v.isLt
            have hw := w.isLt
            omega
          obtain ⟨a, ha⟩ := ih w (direction :: path) hbound'
          exact ⟨a, by simpa [ascendAddress?, hp] using ha⟩

/-- Address existence in the topologically indexed atomic fragment.
The chosen fuel n+1 suffices because no parent chain can repeat
an occurrence while its indices strictly increase. -/
theorem atomAddress_exists_of_indexRanked
    (p : ProofStructure n) (hRank : p.IndexRanked)
    (v : Fin n) (hLive : v ∈ p.live)
    (hAtom : (p.label v).isAtom = true) :
    ∃ a, p.atomAddress? v = some a := by
  have hWithout : p.withoutCuts.IndexRanked := hRank
  obtain ⟨a, ha⟩ :=
    ascendAddress_some_of_indexRanked p.withoutCuts hWithout
      (n + 1) v [] (by have hv := v.isLt; omega)
  exact ⟨a, by simpa [atomAddress?, hLive, hAtom] using ha⟩

/-- Functional address uniqueness does not require stellar semantics:
whenever this specified traversal produces an address, it produces
exactly one for the selected atom occurrence. -/
theorem atomAddress_unique
    (p : ProofStructure n) (v : Fin n) (a b : AtomAddress n)
    (ha : p.atomAddress? v = some a)
    (hb : p.atomAddress? v = some b) : a = b :=
  Option.some.inj (ha.symm.trans hb)

/-- Changing only the cuts leaves source atomic addresses unchanged.
This is the literal cut-free aspect of Definition 4.9, before any
claim about fusion or stellar execution. -/
theorem atomAddress_ignoresCuts (p : ProofStructure n)
    (newCuts : List (Edge n)) (v : Fin n) :
    ({ p with cuts := newCuts }).atomAddress? v = p.atomAddress? v := by
  rfl


end ProofStructure

namespace AddressExamples

/-- The address in Figure-26 style retains the conclusion and
the left/right nesting, rather than only the path's length. -/
example : (AtomAddress.encode (⟨(4 : Fin 5), [.left, .right]⟩)) =
    ⟨(4 : Fin 5), .left (.right .root)⟩ := by rfl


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
      ProofStructure.atomAddress? Examples.tensorParProof 1 := by decide

/-- The entire address remains occurrence-sensitive even if the
formula labels of two leaves happen to be syntactically equal. -/
example : (⟨(0 : Fin 4), []⟩ : AtomAddress 4) ≠
    (⟨(1 : Fin 4), []⟩ : AtomAddress 4) := by decide

/-- Deleted positions are not available for re-addressing. -/
example : ProofStructure.atomAddress? Examples.axiomCutReduced 0 = none := by decide

end AddressExamples
end TranscendentalSyntax.IndependentMLL
