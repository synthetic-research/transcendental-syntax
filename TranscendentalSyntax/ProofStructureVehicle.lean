import TranscendentalSyntax.ProofStructures
import TranscendentalSyntax.Syntax

/-!
# Addresses and the vehicle of a proof-structure

ES2022 §4.2: the address of an atom (Defs 4.8 and 4.9), and the translation of
a proof-structure's computational content into constellations (Defs 4.16 and
4.17): the vehicle `+c.Φ^ax_S`, the cuts `−c.Φ^cut_S`, and their disjoint union
`Φ^comp_S`.

**Terms.** The terms are over ES2022's basis for this translation (p. 34), coded
as one signature (`signature`): the colour `c`, the binary `·`, the constants `l`
and `r`, and a unary `p_v` for each position `v`. ES2022 lists `p_A` for
formulas `A` in that basis, but its addresses (Def 4.9, Example 4.10) and the
vehicle (Def 4.17) index `p` by positions, as here.

**Addresses.** The path address of an atom (Def 4.9) is the route of left and
right premises from the conclusion that the atom lies above (Def 4.8), in the
structure without its cuts, down to the atom. Its address is `p_c(path · X)` for
that conclusion `c`. It is computed by climbing from the atom, at most `n`
steps, so it is `none` on a directed cycle of tensor and par links, which Def 4.1
does not exclude but Remark 4.7's inductive reading does.

**The vehicle** has one star `[+c.addr(e⃖), +c.addr(e⃗)]` for each axiom `e`, and
the cuts one star `[−c.p_{e⃖}(X), −c.p_{e⃗}(X)]` for each cut, its two rays sharing
the variable `X`. Stars are indexed by the positions of their links in the link
lists, so equal links stay distinct stars. The disjoint union `⊎`
(`RawConstellation.disjointUnion`) interleaves two constellations' indices.

Adapted from #65 (Track C2), which kept addresses and stars as abstract data;
here they are terms and constellations of the stellar syntax. Not here: Lemma
4.18 and Theorem 4.19, that the execution simulates cut elimination.
-/

namespace TranscendentalSyntax.MLL

open SourceStellar

/-- A premise of a tensor or par link: its left or its right one. -/
inductive Branch where
  | left
  | right
  deriving DecidableEq, Repr

variable {n : Nat}

namespace ProofStructure

/-- The tensor or par link of which `v` is a premise, and on which side. Cuts are
ignored: Def 4.9 works in the structure without its cuts. -/
def parent? (p : ProofStructure n) (v : Fin n) : Option (Fin n × Branch) :=
  match (p.tensors ++ p.pars).find? (fun l => l.left == v || l.right == v) with
  | none => none
  | some l => some (l.principal, if l.left == v then .left else .right)

/-- Climb from `v` to the conclusion it lies above, collecting the route from that
conclusion down to `v`. -/
def climb (p : ProofStructure n) : Nat → Fin n → List Branch → Option (Fin n × List Branch)
  | 0, v, path =>
      match p.parent? v with
      | none => some (v, path)
      | some _ => none
  | fuel + 1, v, path =>
      match p.parent? v with
      | none => some (v, path)
      | some (w, b) => p.climb fuel w (b :: path)

/-- The **address** of an atom (ES2022 Def 4.9): the conclusion it lies above
(Def 4.8), and the route from that conclusion down to it. -/
def address? (p : ProofStructure n) (v : Fin n) : Option (Fin n × List Branch) :=
  if p.IsAtom v then p.climb n v [] else none

end ProofStructure

/-- The signature of ES2022's translation of proofs (p. 34): the colour `c`
(symbol `0`, unary), the binary `·` (`1`), the constants `l` (`2`) and `r` (`3`),
and a unary `p_v` (symbol `4 + v`) for each position `v`. -/
def signature : Signature where
  arity := fun f => if f = 1 then 2 else if f = 2 ∨ f = 3 then 0 else 1
  colourable := fun f => f = 0

/-- The variable `X`. -/
def X : Term signature := .var 0

/-- `t · u`. -/
def dot (t u : Term signature) : Term signature :=
  .app (.plain 1) (fun i => if i.val = 0 then t else u)

/-- `l` or `r`. -/
def branchTerm : Branch → Term signature
  | .left => .app (.plain 2) Fin.elim0
  | .right => .app (.plain 3) Fin.elim0

/-- A route as the term `b₁ · (b₂ · (… · X))` of a path address. -/
def pathTerm : List Branch → Term signature
  | [] => X
  | b :: bs => dot (branchTerm b) (pathTerm bs)

/-- `p_v(t)`. -/
def located (v : Fin n) (t : Term signature) : Term signature :=
  .app (.plain (4 + v.val)) (fun _ => t)

/-- `+c.t` or `−c.t` (ES2022 Notation 4.12). -/
def coloured (positive : Bool) (t : Term signature) : Term signature :=
  .app (.colour positive 0 rfl) (fun _ => t)

/-- The star `[t, u]`. -/
def binaryStar (t u : Term signature) : RawStar signature :=
  ⟨2, fun i => if i.val = 0 then t else u⟩

/-- A list of stars as a constellation, indexed by their positions in the list. -/
def _root_.TranscendentalSyntax.SourceStellar.RawConstellation.ofList {σ : Signature}
    (stars : List (RawStar σ)) : RawConstellation σ :=
  fun i => stars[i]?

/-- The **disjoint union** `Φ ⊎ Ψ` of two constellations, interleaving their
indices. -/
def _root_.TranscendentalSyntax.SourceStellar.RawConstellation.disjointUnion {σ : Signature}
    (Φ Ψ : RawConstellation σ) : RawConstellation σ :=
  fun k => if k % 2 = 0 then Φ (k / 2) else Ψ (k / 2)

namespace ProofStructure

/-- The star of the axiom `e`: `[+c.addr(e⃖), +c.addr(e⃗)]`, when both ends have
addresses. -/
def axiomStar? (p : ProofStructure n) (e : Edge n) : Option (RawStar signature) := do
  let (c₁, π₁) ← p.address? e.1
  let (c₂, π₂) ← p.address? e.2
  pure (binaryStar (coloured true (located c₁ (pathTerm π₁)))
    (coloured true (located c₂ (pathTerm π₂))))

/-- The star of the cut `e`: `[−c.p_{e⃖}(X), −c.p_{e⃗}(X)]`. -/
def cutStar (e : Edge n) : RawStar signature :=
  binaryStar (coloured false (located e.1 X)) (coloured false (located e.2 X))

/-- **The vehicle** `+c.Φ^ax_S` (ES2022 Def 4.17, with Def 4.16's colouration):
one star for each axiom, when every atom has an address. -/
def vehicle? (p : ProofStructure n) : Option (RawConstellation signature) :=
  (p.axioms.mapM p.axiomStar?).map RawConstellation.ofList

/-- **The cuts** `−c.Φ^cut_S` (ES2022 Def 4.17): one star for each cut. -/
def cutConstellation (p : ProofStructure n) : RawConstellation signature :=
  RawConstellation.ofList (p.cuts.map cutStar)

/-- **The computational content** `Φ^comp_S = +c.Φ^ax_S ⊎ −c.Φ^cut_S`
(ES2022 Def 4.17). -/
def computationalContent? (p : ProofStructure n) : Option (RawConstellation signature) :=
  p.vehicle?.map (fun Φ => RawConstellation.disjointUnion Φ p.cutConstellation)

end ProofStructure

end TranscendentalSyntax.MLL
