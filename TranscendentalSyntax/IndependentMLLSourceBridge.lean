import TranscendentalSyntax.IndependentMLLVehicle
import TranscendentalSyntax.Syntax

/-!
# Source-exact computational ray grammar for independent MLL (Track C2)

Eng--Seiller 2022, Section 4.2, Definitions 4.9, 4.11, 4.17.

This is a bridge from independent, occurrence-indexed MLL proof structures
to the *actual source* stellar grammar. It does not import the finite
model or define validity by stellar execution.

The paper's path uses a binary composition symbol, with nullary
direction symbols l/r: l · (r · X), not unary l(r(X)). Each addressed
atom carries a unary, uncoloured location p_v; the whole ray is
wrapped in the signed unary interaction colour +c or -c.

Our natural-number symbol allocation is an injective naming convention:
  0 = c, 1 = t, 2 = path-composition, 3 = l, 4 = r,
  5 + v.val = location p_v.
Colour t is reserved but unused in this computational translation.
All rays use source variable X = 0 as a *template*: SourceStellar's
diagram machinery separately scopes variables by star occurrence.
No quotient of repeated star values or occurrence indices occurs here.

This bridge by itself asserts neither an execution property nor
theorem 4.18/4.19; those require a separate diagram/fusion proof.
-/

namespace TranscendentalSyntax.IndependentMLL

/-- The source paper's computational sub-signature, with a tagged,
arity-respecting location symbol for every occurrence position. -/
def computationalSignature : SourceStellar.Signature where
  arity := fun f =>
    if f = 2 then 2 else if f = 3 ∨ f = 4 then 0 else 1
  colourable := fun f => f = 0 ∨ f = 1

/-- The left or right nullary direction constructor. -/
def Branch.sourceConstant : Branch → SourceStellar.Term computationalSignature
  | .left => .app (.plain 3) (fun i => nomatch i)
  | .right => .app (.plain 4) (fun i => nomatch i)

/-- Binary source path term: l · (r · X), with X represented by var 0.
The ordering is from root-conclusion toward the selected atom. -/
def PathTerm.toSource : PathTerm → SourceStellar.Term computationalSignature
  | .root => .var 0
  | .left tail =>
      .app (.plain 2) (fun i =>
        if i.val = 0 then Branch.left.sourceConstant
        else tail.toSource)
  | .right tail =>
      .app (.plain 2) (fun i =>
        if i.val = 0 then Branch.right.sourceConstant
        else tail.toSource)

/-- Literal address p_v(path) in the arity-checked source signature. -/
def LocatedPathTerm.toSource {n : Nat} (a : LocatedPathTerm n) :
    SourceStellar.Term computationalSignature :=
  .app (.plain (5 + a.conclusion.val)) (fun _ => a.argument.toSource)

/-- The signed c colour of the source computational translation. -/
def ComputationalPolarity.toBool : ComputationalPolarity → Bool
  | .positive => true
  | .negative => false

/-- An actual source stellar ray, with signed unary colour as prefix. -/
def ComputationalPolarity.colourSource {n : Nat}
    (pol : ComputationalPolarity) (a : LocatedPathTerm n) :
    SourceStellar.Term computationalSignature :=
  .app (.colour pol.toBool 0 (Or.inl rfl))
    (fun _ => a.toSource)

/-- Each symbolic computational link becomes a BINARY indexed source
star; repeated, equal-valued rays remain distinct Fin 2 positions. -/
def ComputationalStar.toSource {n : Nat} (s : ComputationalStar n) :
    SourceStellar.RawStar computationalSignature :=
  ⟨2, fun i =>
    if i.val = 0 then s.polarity.colourSource s.first
    else s.polarity.colourSource s.second⟩

theorem ComputationalStar.toSource_arity {n : Nat}
    (s : ComputationalStar n) : s.toSource.1 = 2 := rfl

theorem ComputationalStar.toSource_first {n : Nat}
    (s : ComputationalStar n) :
    s.toSource.2 (0 : Fin 2) =
      s.polarity.colourSource s.first := rfl

theorem ComputationalStar.toSource_second {n : Nat}
    (s : ComputationalStar n) :
    s.toSource.2 (1 : Fin 2) =
      s.polarity.colourSource s.second := rfl

/-- Occurrence-indexed, finite-support source constellation represented
inside the paper's countably indexed RawConstellation carrier.

The kth source star exists exactly when the kth symbolic link exists.
The list is NOT converted to a set. -/
def sourceComputationalConstellation {n : Nat}
    (stars : List (ComputationalStar n)) :
    SourceStellar.RawConstellation computationalSignature :=
  fun k => (stars[k]?).map ComputationalStar.toSource

/-- The source's countable-index constellation has EXACTLY the
star-occurrence positions of its input list. Equality of the stars'
term values never identifies two distinct indices. -/
theorem sourceComputationalConstellation_occurs_iff {n : Nat}
    (stars : List (ComputationalStar n)) (k : Nat) :
    SourceStellar.Occurs (sourceComputationalConstellation stars) k ↔
      k < stars.length := by
  simp [SourceStellar.Occurs, sourceComputationalConstellation]

/-- A well-formed MLL proof structure first yields its complete
symbolic content; then the source terms are reified losslessly as
ordered, binary source stars. Failure here reports source-side
well-formedness/translation problems, not stellar execution failure. -/
def ProofStructure.sourceComputational? {n : Nat}
    (p : ProofStructure n) :
    Option (SourceStellar.RawConstellation computationalSignature) :=
  p.computationalContent?.map sourceComputationalConstellation

/-- The source-grammar bridge is total on independently well-formed
proof structures, with no MLL switchings and no stellar evaluation. -/
theorem ProofStructure.sourceComputational_exists_of_wellFormed {n : Nat}
    (p : ProofStructure n) (hWF : p.WellFormed = true) :
    ∃ Φ, p.sourceComputational? = some Φ := by
  obtain ⟨stars, hstars, _⟩ :=
    p.computationalContent_complete_of_wellFormed hWF
  exact ⟨sourceComputationalConstellation stars,
    by simp [sourceComputational?, hstars]⟩

/-- The source-typed computational translation is total, with an
EXACT, contiguous indexed support of size axiom links plus cut links.
This is stronger than cardinality agreement: no gaps, no quotient
by values, and no invented extra star positions. -/
theorem ProofStructure.sourceComputational_support_of_wellFormed {n : Nat}
    (p : ProofStructure n) (hWF : p.WellFormed = true) :
    ∃ Φ, p.sourceComputational? = some Φ ∧
      ∀ k, SourceStellar.Occurs Φ k ↔
        k < p.axioms.length + p.cuts.length := by
  obtain ⟨stars, hstars, hlen⟩ :=
    p.computationalContent_complete_of_wellFormed hWF
  refine ⟨sourceComputationalConstellation stars, ?_, ?_⟩
  · simp [sourceComputational?, hstars]
  · intro k
    simpa [hlen] using
      (sourceComputationalConstellation_occurs_iff stars k)

namespace SourceBridgeExamples

private def duplicated : ComputationalStar 2 :=
  { polarity := .positive
    first := ⟨0, .root⟩
    second := ⟨1, .root⟩ }

/-- Equal-valued stars at indices 0 and 1 remain DISTINCT occurrences. -/
example :
    sourceComputationalConstellation [duplicated, duplicated] 0 =
      some duplicated.toSource := by rfl

example :
    sourceComputationalConstellation [duplicated, duplicated] 1 =
      some duplicated.toSource := by rfl

example :
    sourceComputationalConstellation [duplicated, duplicated] 2 =
      none := by rfl

end SourceBridgeExamples

end TranscendentalSyntax.IndependentMLL
