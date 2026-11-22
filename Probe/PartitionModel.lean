/-!
# Probe: the exact partition model of one-class orthogonality

A finite abstraction, not the library's constellations. A vehicle or test on `n` sites, with every
site carrying exactly one ray of its sign, is a partition of the sites (one block per star). The
union of a positive and a negative one is the bipartite incidence graph (stars as vertices, sites
as edges). One correct saturated class with no cycle (the library's `SingleClass` inside the
linear base, by `AtMostOnePartner.singleClass_iff`) is: this graph is a nonempty tree, i.e.
connected with `#blocks p + #blocks q = n + 1` (Danos–Regnier's partition orthogonality).
-/

namespace PartitionProbe

/-- Restricted growth strings of length `n` with next fresh label `k`: the partitions. -/
def gen : Nat → Nat → List (List Nat)
  | 0, _ => [[]]
  | n + 1, k => (List.range (k + 1)).flatMap fun b =>
      (gen n (if b = k then k + 1 else k)).map (b :: ·)

def parts (n : Nat) : List (List Nat) := gen n 0

/-- A bound on labels (max + 1). -/
def bound (p : List Nat) : Nat := p.foldl (fun m b => max m (b + 1)) 0

/-- Canonical relabelling by first occurrence. -/
def canonGo : List Nat → List (Nat × Nat) → List Nat
  | [], _ => []
  | b :: bs, m =>
    match m.lookup b with
    | some c => c :: canonGo bs m
    | none => m.length :: canonGo bs (m ++ [(b, m.length)])

def canon (p : List Nat) : List Nat := canonGo p []

/-- Reachability from vertex 0 in a graph with `v` vertices and edge list `es`, by `v` rounds. -/
def spread (es : List (Nat × Nat)) (r : List Bool) : List Bool :=
  es.foldl (fun r e =>
    if r.getD e.1 false || r.getD e.2 false then (r.set e.1 true).set e.2 true else r) r

def reachAll (v : Nat) (es : List (Nat × Nat)) : Bool :=
  let r0 := (List.replicate v false).set 0 true
  (Nat.repeat (spread es) v r0).all id

/-- Number of connected components, by repeated labelling (min label propagation). -/
def relabel (es : List (Nat × Nat)) (l : List Nat) : List Nat :=
  es.foldl (fun l e =>
    let m := min (l.getD e.1 0) (l.getD e.2 0)
    (l.set e.1 m).set e.2 m) l

def labels (v : Nat) (es : List (Nat × Nat)) : List Nat :=
  Nat.repeat (relabel es) v (List.range v)

def components (v : Nat) (es : List (Nat × Nat)) : Nat :=
  ((List.range v).filter fun i => (labels v es).getD i 0 == i).length

/-- The incidence graph of `p` (blocks `0..a-1`) and `q` (blocks `a..a+b-1`). -/
def edges (p q : List Nat) : List (Nat × Nat) :=
  (p.zip q).map fun (x, y) => (x, bound p + y)

/-- **One-class orthogonality**: the incidence graph is a nonempty tree. -/
def tree (p q : List Nat) : Bool :=
  bound p + bound q == p.length + 1 && reachAll (bound p + bound q) (edges p q)

/-- **Forest orthogonality** (the MIX pole): no cycle, i.e. `#edges = #vertices − #components`. -/
def forest (p q : List Nat) : Bool :=
  p.length + components (bound p + bound q) (edges p q) == bound p + bound q

abbrev Rel := List Nat → List Nat → Bool

/-- The orthogonal of `A` among the partitions of `n` sites. -/
def orth (O : Rel) (n : Nat) (A : List (List Nat)) : List (List Nat) :=
  (parts n).filter fun q => A.all fun p => O p q

/-- The pre-tensor: disjoint union of a partition of the first sites and one of the next. -/
def pretensor (A B : List (List Nat)) : List (List Nat) :=
  A.flatMap fun p => B.map fun q => p ++ q.map (· + bound p)

inductive Sk | leaf | tensor (a b : Sk) | par (a b : Sk)
  deriving DecidableEq, Repr

def Sk.leaves : Sk → Nat
  | .leaf => 1
  | .tensor a b => a.leaves + b.leaves
  | .par a b => a.leaves + b.leaves

def Sk.tensors : Sk → Nat
  | .leaf => 0
  | .tensor a b => a.tensors + b.tensors + 1
  | .par a b => a.tensors + b.tensors

def Sk.dual : Sk → Sk
  | .leaf => .leaf
  | .tensor a b => .par a.dual b.dual
  | .par a b => .tensor a.dual b.dual

/-- **The compositional interpretation** (candidate (b)): atoms the one-block partition,
`A ⊗ B = (A ⊙ B)^⊥⊥`, `A ⅋ B = (A^⊥ ⊙ B^⊥)^⊥`, orthogonals among the partitions of the sites. -/
def interp (O : Rel) : Sk → List (List Nat)
  | .leaf => [[0]]
  | .tensor a b =>
      orth O (a.leaves + b.leaves) (orth O (a.leaves + b.leaves) (pretensor (interp O a) (interp O b)))
  | .par a b =>
      orth O (a.leaves + b.leaves)
        (pretensor (orth O a.leaves (interp O a)) (orth O b.leaves (interp O b)))

/-- Switchings: leaf partitions of the switched syntax tree, roots erased, with the root block. -/
def sw : Sk → List (List Nat × Nat)
  | .leaf => [([0], 0)]
  | .tensor a b => (sw a).flatMap fun (p, ra) => (sw b).map fun (q, rb) =>
      (p ++ q.map (fun x => if x = rb then ra else x + bound p), ra)
  | .par a b => (sw a).flatMap fun (p, ra) => (sw b).flatMap fun (q, rb) =>
      [(p ++ q.map (· + bound p), ra), (p ++ q.map (· + bound p), rb + bound p)]

def tests (F : Sk) : List (List Nat) := (sw F).map fun t => canon t.1

/-- **The strict interpretation** (candidate (a)): `Tests(F)^⊥`. -/
def strict (O : Rel) (F : Sk) : List (List Nat) := orth O F.leaves (tests F)

def sameSet (A B : List (List Nat)) : Bool := A.all B.contains && B.all A.contains

/-- All skeletons with exactly `n` leaves (`n ≤ 4` here). -/
def sks : Nat → List Sk
  | 0 => []
  | 1 => [.leaf]
  | 2 => [.tensor .leaf .leaf, .par .leaf .leaf]
  | n + 1 => (List.range n).flatMap fun i =>
      let ls := sksUpTo (i + 1)
      let rs := sksUpTo (n - i)
      ls.flatMap fun a => rs.flatMap fun b =>
        if a.leaves = i + 1 ∧ b.leaves = n - i then [.tensor a b, .par a b] else []
where sksUpTo : Nat → List Sk
  | 0 => []
  | 1 => [.leaf]
  | 2 => [.leaf, .tensor .leaf .leaf, .par .leaf .leaf]
  | 3 => [.leaf, .tensor .leaf .leaf, .par .leaf .leaf] ++
      ([Sk.leaf].flatMap fun a => [Sk.tensor .leaf .leaf, .par .leaf .leaf].flatMap fun b =>
        [Sk.tensor a b, .par a b, .tensor b a, .par b a])
  | _ => []

def upTo4 : List Sk := sks 1 ++ sks 2 ++ sks 3 ++ sks 4

/-! ## Checks -/

/-- The enumeration has 1, 2, 8 and 40 skeletons with 1–4 leaves. -/
theorem count_sks : (sks 1).length = 1 ∧ (sks 2).length = 2 ∧ (sks 3).length = 8 ∧
    (sks 4).length = 40 := by decide +kernel

/-- **(a) = (b)**: for every skeleton with at most 4 leaves, the compositional one-class
interpretation equals the strict interpretation `Tests(F)^⊥`. -/
theorem interp_eq_strict : upTo4.all (fun F => sameSet (interp tree F) (strict tree F)) = true := by
  decide +kernel

/-- **Proper**: every interpretation and its orthogonal are nonempty. -/
theorem proper : upTo4.all (fun F => !(interp tree F).isEmpty &&
    !(orth tree F.leaves (interp tree F)).isEmpty) = true := by decide +kernel

/-- **Duality**: `⟦F⟧^⊥ = ⟦F^⊥⟧` (sites in the same order). -/
theorem duality : upTo4.all (fun F =>
    sameSet (orth tree F.leaves (interp tree F)) (interp tree F.dual)) = true := by decide +kernel

/-- **Rank** (Danos–Regnier counting): every member of `⟦F⟧` has `#⊗ + 1` blocks, i.e.
`#leaves − #⅋` blocks. -/
theorem rank : upTo4.all (fun F => (interp tree F).all (fun p => bound p == F.tensors + 1)) = true := by
  decide +kernel

/-- **No MIX**: `⟦A ⊗ B⟧` and `⟦A ⅋ B⟧` are disjoint whenever `A ⊗ B` has at most 4 leaves. -/
theorem no_mix : (sks 4 ++ sks 3 ++ sks 2).all (fun F => match F with
    | .tensor a b => (interp tree (.tensor a b)).all (fun p => !(interp tree (.par a b)).contains p)
    | _ => true) = true := by decide +kernel

/-- **MIX in the forest model**: there `⟦A ⊗ B⟧ ⊆ ⟦A ⅋ B⟧`, on the same instances. -/
theorem mix_forest : (sks 4 ++ sks 3 ++ sks 2).all (fun F => match F with
    | .tensor a b => (interp forest (.tensor a b)).all (interp forest (.par a b)).contains
    | _ => true) = true := by decide +kernel

/-- `mixAxioms`' linking on `⊢ X₀, X₀^⊥, X₁, X₁^⊥` (read as `(X ⅋ X) ⅋ (X ⅋ X)`): the partition
`{0,1}{2,3}` is in the forest interpretation and not in the one-class one. -/
def mixF : Sk := .par (.par .leaf .leaf) (.par .leaf .leaf)

theorem mixAxioms_partition :
    (interp forest mixF).contains [0, 0, 1, 1] = true ∧
      (interp tree mixF).contains [0, 0, 1, 1] = false := by decide +kernel

/-- **Associativity** of `⊗` and of `⅋`, for all `A`, `B`, `C` with 3 or 4 leaves in total. -/
def triples : List (Sk × Sk × Sk) :=
  (sks 1 ++ sks 2).flatMap fun a => (sks 1 ++ sks 2).flatMap fun b => (sks 1 ++ sks 2).flatMap
    fun c => if a.leaves + b.leaves + c.leaves ≤ 4 then [(a, b, c)] else []

theorem assoc : triples.all (fun (a, b, c) =>
    sameSet (interp tree (.tensor (.tensor a b) c)) (interp tree (.tensor a (.tensor b c))) &&
    sameSet (interp tree (.par (.par a b) c)) (interp tree (.par a (.par b c)))) = true := by
  decide +kernel

/-! ## Cut as composition -/

/-- Compose `V` on the sites of `G, A` with `W` on the sites of `A^⊥, D`, identifying the `j`-th
site of `A` with the `j`-th of `A^⊥`. Returns the number of closed components (no site of `G` or
`D`) and the partition of the sites of `G, D`. -/
def compose (lg la ld : Nat) (V W : List Nat) : Nat × List Nat :=
  let bv := bound V
  let v := bv + bound W
  let es := (List.range la).map fun j => (V.getD (lg + j) 0, bv + W.getD j 0)
  let l := labels v es
  let out := (List.range lg).map (fun i => l.getD (V.getD i 0) 0) ++
    (List.range ld).map (fun j => l.getD (bv + W.getD (la + j) 0) 0)
  let roots := (List.range v).filter fun i => l.getD i 0 == i
  ((roots.filter fun r => !out.contains r).length, canon out)

/-- **Cut**: for `V ∈ ⟦G ⅋ A⟧` and `W ∈ ⟦A^⊥ ⅋ D⟧`, the composite has no closed component and
lies in `⟦G ⅋ D⟧`, whenever `G ⅋ A` and `A^⊥ ⅋ D` have at most 4 leaves. -/
def cutCases : List (Sk × Sk × Sk) :=
  (sks 1 ++ sks 2 ++ sks 3).flatMap fun g => (sks 1 ++ sks 2 ++ sks 3).flatMap fun a =>
    (sks 1 ++ sks 2 ++ sks 3).flatMap fun d =>
      if g.leaves + a.leaves ≤ 4 ∧ a.leaves + d.leaves ≤ 4 then [(g, a, d)] else []

theorem cut : cutCases.all (fun (g, a, d) =>
    (interp tree (.par g a)).all fun V => (interp tree (.par a.dual d)).all fun W =>
      let c := compose g.leaves a.leaves d.leaves V W
      c.1 == 0 && (interp tree (.par g d)).contains c.2) = true := by
  decide +kernel

/-! ## Candidate (c): the MIX interpretation refined by the strict predicate -/

def tensorWith (O : Rel) (n : Nat) (A B : List (List Nat)) : List (List Nat) :=
  orth O n (orth O n (pretensor A B))

def parWith (O : Rel) (na nb : Nat) (A B : List (List Nat)) : List (List Nat) :=
  orth O (na + nb) (pretensor (orth O na A) (orth O nb B))

/-- The two-level interpretation: forest connectives, then intersect with `Tests(F)^{⊥¹}`. -/
def refined : Sk → List (List Nat)
  | .leaf => [[0]]
  | .tensor a b => (tensorWith forest (a.leaves + b.leaves) (refined a) (refined b)).filter
      (strict tree (.tensor a b)).contains
  | .par a b => (parWith forest a.leaves b.leaves (refined a) (refined b)).filter
      (strict tree (.par a b)).contains

/-- **The two-level interpretation is (b)** on these instances (`≤ 4` leaves). -/
theorem refined_eq : upTo4.all (fun F => sameSet (refined F) (interp tree F)) = true := by
  decide +kernel

/-- **The predicate does not commute with `⅋`**: the forest `⅋` of the refined atoms holds the
MIX vehicle `{x}{y}`, which fails `Tests(⊢ X ⅋ Y)^{⊥¹}`; so the refinement must be re-imposed
after each `⅋`. -/
theorem par_not_commute :
    (parWith forest 1 1 (refined .leaf) (refined .leaf)).contains [0, 1] = true ∧
      (strict tree (.par .leaf .leaf)).contains [0, 1] = false := by decide +kernel

/-- **Nor with `⊗`, once a `⅋` is inside**: at `(X ⅋ Y) ⊗ Z`, the forest tensor of the refined
operands is not inside `Tests^{⊥¹}`. -/
theorem tensor_not_commute :
    ((tensorWith forest 3 (refined (.par .leaf .leaf)) (refined .leaf)).all
      (strict tree (.tensor (.par .leaf .leaf) .leaf)).contains) = false := by decide +kernel

/-! ## Raw unions and units -/

/-- **Raw composition can make a cycle**: one star on both sides of a two-site cut is two
parallel links, so not a tree; untyped single-class unions do not compose. -/
theorem raw_cut_cycle : tree [0, 0] [0, 0] = false ∧ tree [0, 0] [0, 1] = true := by decide +kernel

/-- **Units on no site**: the only partition of `∅` is not orthogonal to itself, so the two
behaviours there are `∅` and `{∅-partition}`, each the other's orthogonal. -/
theorem units : orth tree 0 [[]] = [] ∧ orth tree 0 [] = [[]] := by decide +kernel

end PartitionProbe

#print axioms PartitionProbe.interp_eq_strict
#print axioms PartitionProbe.cut
#print axioms PartitionProbe.refined_eq
#print axioms PartitionProbe.raw_cut_cycle
