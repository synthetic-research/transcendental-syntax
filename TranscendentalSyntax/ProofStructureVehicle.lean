import TranscendentalSyntax.ConstellationUnion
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
vehicle (Def 4.17) index `p` by positions, as here. The signature also has what
§4.3's tests use (`ProofStructureTests`): the colour `t`, for testing, and the
constant `g`; a colour for each cut key, which `ProofStructurePerCut` uses to
colour each cut apart; and a unary symbol for each vertex of a sequent's syntax
tree, which `SequentTests` uses for ES2022 Def 5.4's tests of a sequent. From `6`
on, positions take the even symbols `6 + 2v` (`positionSymbol`), cut colours the
symbols `7 + 4k`, and sequent vertices the symbols `9 + 4m`.

**Addresses.** The path address of an atom (Def 4.9) is the route of left and
right premises from the conclusion that the atom lies above (Def 4.8), in the
structure without its cuts, down to the atom. Its address is `p_c(path · X)` for
that conclusion `c`. It is computed by climbing from the atom, at most `n`
steps, so it is `none` on a directed cycle of tensor and par links, which Def 4.1
does not exclude but Remark 4.7's inductive reading does.

**The vehicle** has one star `[+c.addr(e⃖), +c.addr(e⃗)]` for each axiom `e`, and
the cuts one star `[−c.p_{e⃖}(X), −c.p_{e⃗}(X)]` for each cut, its two rays sharing
the variable `X`. Def 4.16's full colouration with another colour gives the
vehicle `+t.Φ^ax_S` that §4.3's tests face (`ProofStructure.vehicleWith?`). Stars are indexed by the positions of their links in the link
lists, so equal links stay distinct stars. The disjoint union `⊎`
(`RawConstellation.disjointUnion`, in `ConstellationUnion`) interleaves two
constellations' indices.

Adapted from #65 (Track C2), which kept addresses and stars as abstract data;
here they are terms and constellations of the stellar syntax. Lemma 4.18 and
Theorem 4.19, that the execution simulates cut elimination, are proved from these
translations in `ProofStructureAxiomCut`, `ProofStructureTensorPar` and
`ProofStructureCutElimination` (#212–#214), for the ray-injective execution under
`hMGU`. Lemma 4.18's ax/cut case and Theorem 4.19 hold as sets of entries, its ⊗/⅋
case as an equivalence of presentations. Theorem 4.19 holds for a given reduction
to a cut-free structure, and its vehicle is `+c.Φ^ax_S`: the printed statement
omits the colour `+c`.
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
the colour `t` (`4`, unary) and the constant `g` (`5`) of §4.3's tests, a unary
`p_v` (symbol `6 + 2v`) for each position `v`, a unary colour (symbol `7 + 4k`)
for each `k`, which `ProofStructurePerCut` gives to the cut keyed by the position
`k`, and a unary `q_m` (symbol `9 + 4m`) for each `m`, which `SequentTests` gives
to the vertex of a sequent's syntax tree coded by `m`. -/
def signature : Signature where
  arity := fun f => if f = 1 then 2 else if f = 2 ∨ f = 3 ∨ f = 5 then 0 else 1
  colourable := fun f => f = 0 ∨ f = 4 ∨ (7 ≤ f ∧ f % 4 = 3)

/-- The two colours of ES2022 §4: `c`, for computation (symbol `0`), and `t`, for
testing (symbol `4`, §4.3). -/
inductive Colour where
  | c
  | t
  deriving DecidableEq, Repr

/-- The symbol of a colour. -/
def Colour.symbol : Colour → Nat
  | .c => 0
  | .t => 4

theorem Colour.colourable : ∀ k : Colour, signature.colourable k.symbol
  | .c => Or.inl rfl
  | .t => Or.inr (Or.inl rfl)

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

/-- The symbol `6 + 2v` of the position `v`. -/
def positionSymbol (v : Nat) : Nat := 6 + 2 * v

/-- `p_v(t)`. -/
def located (v : Fin n) (t : Term signature) : Term signature :=
  .app (.plain (6 + 2 * v.val)) (fun _ => t)

/-- `p_v` is the position's symbol. -/
theorem located_eq (v : Fin n) (t : Term signature) :
    located v t = .app (.plain (positionSymbol v.val)) (fun _ => t) := rfl

/-- The symbol `p_w` is unary. -/
theorem arity_located (w : Fin n) : signature.arity (6 + 2 * w.val) = 1 := by
  show (if 6 + 2 * w.val = 1 then 2 else if 6 + 2 * w.val = 2 ∨ 6 + 2 * w.val = 3 ∨
    6 + 2 * w.val = 5 then 0 else 1) = 1
  rw [ite_eq_right_iff.mpr (fun h => absurd h (by omega)),
    ite_eq_right_iff.mpr (fun h => absurd h (by omega))]

/-- `+k.t` or `−k.t` (ES2022 Notation 4.12), for the colour `k`. -/
def colouredWith (k : Colour) (positive : Bool) (t : Term signature) : Term signature :=
  .app (.colour positive k.symbol k.colourable) (fun _ => t)

/-- `+c.t` or `−c.t` (ES2022 Notation 4.12). -/
def coloured (positive : Bool) (t : Term signature) : Term signature :=
  colouredWith .c positive t

/-- The symbol at the head of a term, colour or not; `0` for a variable. Terms with
different head symbols differ. -/
def headSymbol : Term signature → Nat
  | .app h _ => h.underlying
  | .var _ => 0

/-- The star `[t, u]`. -/
def binaryStar (t u : Term signature) : RawStar signature :=
  ⟨2, fun i => if i.val = 0 then t else u⟩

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

/-! ## The vehicle with either colour -/

/-- The star of the axiom `e` with the colour `k`: `[+k.addr(e⃖), +k.addr(e⃗)]`,
when both ends have addresses. -/
def axiomStarWith? (k : Colour) (p : ProofStructure n) (e : Edge n) :
    Option (RawStar signature) := do
  let (c₁, π₁) ← p.address? e.1
  let (c₂, π₂) ← p.address? e.2
  pure (binaryStar (colouredWith k true (located c₁ (pathTerm π₁)))
    (colouredWith k true (located c₂ (pathTerm π₂))))

/-- It is the star with the colour `c`. -/
theorem axiomStar?_eq_axiomStarWith? (p : ProofStructure n) (e : Edge n) :
    p.axiomStar? e = p.axiomStarWith? .c e := rfl

/-- **The vehicle with the colour `k`**, `+k.Φ^ax_S` (ES2022 Def 4.17, with Def
4.16's full colouration by `k`): one star for each axiom, when every atom has an
address. With `t`, it is the vehicle that §4.3's tests face. -/
def vehicleWith? (k : Colour) (p : ProofStructure n) : Option (RawConstellation signature) :=
  (p.axioms.mapM (p.axiomStarWith? k)).map RawConstellation.ofList

/-- It is the vehicle with the colour `c`. -/
theorem vehicle?_eq_vehicleWith? (p : ProofStructure n) : p.vehicle? = p.vehicleWith? .c := rfl

end ProofStructure

end TranscendentalSyntax.MLL
