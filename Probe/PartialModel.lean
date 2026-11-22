/-!
# Probe: one-class orthogonality with partial members (sites left out, and `∅`)

A variant of `PartitionModel` closer to `𝒰_L`, whose members may leave sites out and include `∅`.
A member on `n` sites gives each site label `0` (no ray there) or a block `k ≥ 1` (a ray in star
`k`). Orthogonality: the incidence graph (stars as vertices, sites used by both sides as edges) is
a nonempty tree. Still a finite abstraction: no inert stars, no star with both signs, at most one
ray per site and side.
-/

namespace PartialProbe

/-- Labels: `0` absent, else a block; next fresh block `k`. -/
def gen : Nat → Nat → List (List Nat)
  | 0, _ => [[]]
  | n + 1, k => (List.range (k + 1)).flatMap fun b =>
      (gen n (if b = k then k + 1 else k)).map (b :: ·)

/-- All members on `n` sites: canonical, blocks numbered from 1 in first-occurrence order. -/
def members (n : Nat) : List (List Nat) := gen n 1

def bound (p : List Nat) : Nat := p.foldl (fun m b => max m b) 0

def canonGo : List Nat → List (Nat × Nat) → List Nat
  | [], _ => []
  | b :: bs, m =>
    if b = 0 then 0 :: canonGo bs m else
    match m.lookup b with
    | some c => c :: canonGo bs m
    | none => (m.length + 1) :: canonGo bs (m ++ [(b, m.length + 1)])

def canon (p : List Nat) : List Nat := canonGo p []

def spread (es : List (Nat × Nat)) (r : List Bool) : List Bool :=
  es.foldl (fun r e =>
    if r.getD e.1 false || r.getD e.2 false then (r.set e.1 true).set e.2 true else r) r

def reachAll (v : Nat) (es : List (Nat × Nat)) : Bool :=
  (Nat.repeat (spread es) v ((List.replicate v false).set 0 true)).all id

/-- Blocks `1..a` of `p` are vertices `0..a-1`; blocks of `q` follow. -/
def edges (p q : List Nat) : List (Nat × Nat) :=
  ((p.zip q).filter fun (x, y) => x != 0 && y != 0).map fun (x, y) => (x - 1, bound p + y - 1)

def tree (p q : List Nat) : Bool :=
  let v := bound p + bound q
  v != 0 && (edges p q).length + 1 == v && reachAll v (edges p q)

def orth (n : Nat) (A : List (List Nat)) : List (List Nat) :=
  (members n).filter fun q => A.all fun p => tree p q

def pretensor (A B : List (List Nat)) : List (List Nat) :=
  A.flatMap fun p => B.map fun q => p ++ q.map (fun y => if y = 0 then 0 else y + bound p)

inductive Sk | atom (pos : Bool) | tensor (a b : Sk) | par (a b : Sk)
  deriving DecidableEq, Repr

def Sk.leaves : Sk → Nat
  | .atom _ => 1
  | .tensor a b => a.leaves + b.leaves
  | .par a b => a.leaves + b.leaves

def Sk.dual : Sk → Sk
  | .atom b => .atom (!b)
  | .tensor a b => .par a.dual b.dual
  | .par a b => .tensor a.dual b.dual

/-- The atom `X`: the bi-orthogonal of the one-ray star `[+s_x]`; `X^⊥` is its orthogonal. -/
def atomX : List (List Nat) := orth 1 (orth 1 [[1]])

def interp : Sk → List (List Nat)
  | .atom true => atomX
  | .atom false => orth 1 atomX
  | .tensor a b => orth (a.leaves + b.leaves) (orth (a.leaves + b.leaves)
      (pretensor (interp a) (interp b)))
  | .par a b => orth (a.leaves + b.leaves)
      (pretensor (orth a.leaves (interp a)) (orth b.leaves (interp b)))

def sw : Sk → List (List Nat × Nat)
  | .atom _ => [([1], 1)]
  | .tensor a b => (sw a).flatMap fun (p, ra) => (sw b).map fun (q, rb) =>
      (p ++ q.map (fun x => if x = rb then ra else x + bound p), ra)
  | .par a b => (sw a).flatMap fun (p, ra) => (sw b).flatMap fun (q, rb) =>
      [(p ++ q.map (· + bound p), ra), (p ++ q.map (· + bound p), rb + bound p)]

def tests (F : Sk) : List (List Nat) := (sw F).map fun t => canon t.1

/-- `Tests(F)^⊥`: blind to the polarity of atoms, as `StrictOne` is (`strictOne_skeleton`). -/
def strict (F : Sk) : List (List Nat) := orth F.leaves (tests F)

def sameSet (A B : List (List Nat)) : Bool := A.all B.contains && B.all A.contains

def X : Sk := .atom true
def Xn : Sk := .atom false

def sk1 : List Sk := [X, Xn]
def sk2 : List Sk := sk1.flatMap fun a => sk1.flatMap fun b => [.tensor a b, .par a b]
def sk3 : List Sk := sk1.flatMap fun a => sk2.flatMap fun b =>
  [.tensor a b, .par a b, .tensor b a, .par b a]
def upTo3 : List Sk := sk1 ++ sk2 ++ sk3

/-- Rank: the number of stars, `bound`. -/
def ranks (A : List (List Nat)) : List Nat := (A.map bound).eraseDups

/-! ## Checks -/

/-- **No rank**: `⟦X⟧ = {[+s_x]}`; `⟦X^⊥⟧ = ⟦X⟧^⊥` holds `∅` (no ray) and `[−s_x]`. -/
theorem atoms : atomX = [[1]] ∧ interp Xn = [[0], [1]] := by decide +kernel

/-- **Partial members**: `⟦X^⊥ ⊗ X^⊥⟧` holds `∅` and members with one star, beside the two-star
member; so its members have 0, 1 and 2 stars. -/
theorem partial_members : (interp (.tensor Xn Xn)).contains [0, 0] = true ∧
    ranks (interp (.tensor Xn Xn)) = [0, 1, 2] := by decide +kernel

/-- **Duality**: `⟦F⟧^⊥ = ⟦F^⊥⟧`, at most 3 atoms, both polarities. -/
theorem duality : upTo3.all (fun F => sameSet (orth F.leaves (interp F)) (interp F.dual)) = true := by
  decide +kernel

/-- **Lemma 6.8's analogue**: `⟦F⟧ ⊆ Tests(F)^⊥`, at most 3 atoms. -/
theorem interp_subset_strict : upTo3.all (fun F => (interp F).all (strict F).contains) = true := by
  decide +kernel

/-- **(b) against (a)**: up to 3 atoms, `⟦F⟧ = Tests(F)^⊥` except at the lone positive atom, where
`Tests(⊢ X)^⊥ = {∅, [+s_x]}` (polarity-blind) and `⟦X⟧ = {[+s_x]}`. Partial members (`∅`, a star
missing a site) are in both: `⟦X ⊗ X⟧` has four members. -/
theorem interp_vs_strict : upTo3.all (fun F => sameSet (interp F) (strict F) || F == X) = true ∧
    strict X = [[0], [1]] ∧ interp (.tensor X X) = [[0, 0], [0, 1], [1, 0], [1, 2]] := by
  decide +kernel

/-- **No MIX**: `⟦A ⊗ B⟧ ∩ ⟦A ⅋ B⟧ = ∅`, at most 3 atoms. -/
theorem no_mix : upTo3.all (fun F => match F with
    | .tensor a b => (interp (.tensor a b)).all (fun p => !(interp (.par a b)).contains p)
    | _ => true) = true := by decide +kernel

/-- **Associativity** of `⊗` and `⅋` at three atoms of any polarity. -/
theorem assoc : sk1.all (fun a => sk1.all fun b => sk1.all fun c =>
    sameSet (interp (.tensor (.tensor a b) c)) (interp (.tensor a (.tensor b c))) &&
    sameSet (interp (.par (.par a b) c)) (interp (.par a (.par b c)))) = true := by
  decide +kernel

/-! ## Cut as composition, now with closed components possible -/

/-- Compose `V` on the sites of `G, A` with `W` on those of `A^⊥, D`. Returns the number of
closed components (stars of `V ⊎ W` reaching no site of `G` or `D`) and the result. Absent
sites stay absent. -/
def compose (lg la ld : Nat) (V W : List Nat) : Nat × List Nat :=
  let bv := bound V
  let v := bv + bound W
  let es := ((List.range la).filter fun j => V.getD (lg + j) 0 != 0 && W.getD j 0 != 0).map
    fun j => (V.getD (lg + j) 0 - 1, bv + W.getD j 0 - 1)
  let l := Nat.repeat (fun l => es.foldl (fun l e =>
    let m := min (l.getD e.1 0) (l.getD e.2 0)
    (l.set e.1 m).set e.2 m) l) v (List.range v)
  let lab (x : Nat) : Nat := if x = 0 then 0 else l.getD (x - 1) 0 + 1
  let out := (List.range lg).map (fun i => lab (V.getD i 0)) ++
    (List.range ld).map (fun j => let w := W.getD (la + j) 0; if w = 0 then 0 else lab (bv + w))
  let roots := (List.range v).filter fun i => l.getD i 0 == i
  ((roots.filter fun r => !out.contains (r + 1)).length, canon out)

def cutCases : List (Sk × Sk × Sk) :=
  (sk1 ++ sk2).flatMap fun g => (sk1 ++ sk2).flatMap fun a => (sk1 ++ sk2).flatMap fun d =>
    if g.leaves + a.leaves ≤ 3 ∧ a.leaves + d.leaves ≤ 3 then [(g, a, d)] else []

/-- **Cut, with partial members**: for `V ∈ ⟦G ⅋ A⟧` and `W ∈ ⟦A^⊥ ⅋ D⟧`, the composite has no
closed component and lies in `⟦G ⅋ D⟧`, at most 3 atoms on each side. -/
theorem cut : cutCases.all (fun (g, a, d) =>
    (interp (.par g a)).all fun V => (interp (.par a.dual d)).all fun W =>
      let c := compose g.leaves a.leaves d.leaves V W
      c.1 == 0 && (interp (.par g d)).contains c.2) = true := by
  decide +kernel

end PartialProbe

#print axioms PartialProbe.cut
#print axioms PartialProbe.duality
