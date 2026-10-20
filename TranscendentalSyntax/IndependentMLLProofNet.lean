import TranscendentalSyntax.IndependentMLL

/-!
# Independent MLL proof structures, switchings, and cut steps

Track C1 (#63; #58 Gate C1). This file only imports the independent MLL
reference syntax. None of the predicates below use stellar execution.

A proof structure is a finite family of *formula occurrences* with
labelled axiom, tensor, par and cut links. The carrier retains occurrence
identity even when formula labels coincide.

For a par link, each switching keeps exactly one premise edge. A
Danos--Regnier switching is correct for MLL if its undirected graph is
a tree; for MLL+MIX the graph need only be a forest.

The graph predicates below give finite decidable characterisations:
- connectivity by the absence of a nontrivial edge-free vertex cut;
- acyclicity by the leaf property of every nonempty induced subgraph.
The latter counts self-loops twice and parallel edges separately.

The reduction relation removes consumed formula occurrences. These are
local proof-structure reductions, not stellar fusion or a proof of
cut-elimination closure for *all* correct proof nets.
-/

namespace TranscendentalSyntax.IndependentMLL

/-- Undirected edge on two distinct *occurrence positions* (or a loop). -/
abbrev Edge (n : Nat) := Fin n × Fin n

/-- A binary connective with its principal occurrence and two premises. -/
structure BinaryLink (n : Nat) where
  principal : Fin n
  left : Fin n
  right : Fin n
  deriving DecidableEq, Repr

/-- An independent finite proof structure, with an explicit live carrier.

The total index type remains fixed during reduction; erased positions
are no longer live. This avoids renumbering unrelated occurrences. -/
structure ProofStructure (n : Nat) where
  live : List (Fin n)
  label : Fin n → Formula
  axioms : List (Edge n)
  tensors : List (BinaryLink n)
  pars : List (BinaryLink n)
  cuts : List (Edge n)

/-- An atomic formula can introduce an axiom conclusion. -/
def Formula.isAtom : Formula → Bool
  | .pos _ => true
  | .neg _ => true
  | _ => false

/-- A graph contains only live vertices; its edges retain multiplicity. -/
structure SwitchingGraph (n : Nat) where
  vertices : List (Fin n)
  edges : List (Edge n)


variable {n : Nat}

namespace SwitchingGraph

/-- A graph's edges are contained in its explicit vertex inventory. -/
def edgeScopedB (g : SwitchingGraph n) : Bool :=
  g.edges.all (fun e =>
    decide (e.1 ∈ g.vertices ∧ e.2 ∈ g.vertices))

/-- Enumerate every subset of a finite list. -/
def allSubsets {α : Type} : List α → List (List α)
  | [] => [[]]
  | x :: xs =>
      let tails := allSubsets xs
      tails ++ tails.map (x :: ·)

/-- No nontrivial partition of the vertices has an empty edge cut. -/
def connectedB (g : SwitchingGraph n) : Bool :=
  (allSubsets g.vertices).all (fun S =>
    S.isEmpty ||
    (g.vertices.filter (fun v => !S.contains v)).isEmpty ||
    g.edges.any (fun e =>
      decide ((e.1 ∈ S ∧ e.2 ∉ S) ∨
        (e.2 ∈ S ∧ e.1 ∉ S))))

/-- Degree in an induced subgraph; loops count twice and parallel
edge occurrences are never identified. -/
def degreeInside (g : SwitchingGraph n) (S : List (Fin n))
    (v : Fin n) : Nat :=
  g.edges.foldl (fun count e =>
    count + (if e.1 ∈ S ∧ e.2 ∈ S then
      (if e.1 = v then 1 else 0) + (if e.2 = v then 1 else 0)
    else 0)) 0

/-- Finite acyclicity: every nonempty induced subgraph admits a leaf
(or isolated vertex). -/
def forestB (g : SwitchingGraph n) : Bool :=
  g.edgeScopedB &&
  (allSubsets g.vertices).all (fun S =>
    S.isEmpty ||
    S.any (fun v => decide (g.degreeInside S v ≤ 1)))

/-- Nonempty connected multigraph with exactly |V|-1 edges. -/
def treeB (g : SwitchingGraph n) : Bool :=
  g.edgeScopedB && !g.vertices.isEmpty &&
  g.connectedB && decide (g.edges.length + 1 = g.vertices.length)

def Forest (g : SwitchingGraph n) : Bool := g.forestB
def Tree (g : SwitchingGraph n) : Bool := g.treeB

end SwitchingGraph

namespace ProofStructure

/-- Number of introduction links whose conclusion is occurrence v.
An axiom introduces each of its two atomic conclusions. -/
def introCount (p : ProofStructure n) (v : Fin n) : Nat :=
  (p.axioms.filter (fun e => decide (e.1 = v ∨ e.2 = v))).length +
  (p.tensors.filter (fun l => decide (l.principal = v))).length +
  (p.pars.filter (fun l => decide (l.principal = v))).length

/-- Number of consumers of occurrence v: connective premises or cuts. -/
def useCount (p : ProofStructure n) (v : Fin n) : Nat :=
  p.tensors.foldl (fun s l =>
    s + (if l.left = v then 1 else 0) +
      (if l.right = v then 1 else 0)) 0 +
  p.pars.foldl (fun s l =>
    s + (if l.left = v then 1 else 0) +
      (if l.right = v then 1 else 0)) 0 +
  p.cuts.foldl (fun s e =>
    s + (if e.1 = v then 1 else 0) +
      (if e.2 = v then 1 else 0)) 0

/-- Noncircular, purely logical well-formedness.

Each live occurrence has one introducing link and at most one consuming
link; introductions have the required formula labels; every link
endpoint is live. Distinct occurrences may carry equal formulae. -/
private def nodupB : List (Fin n) → Bool
  | [] => true
  | x :: xs => !xs.contains x && nodupB xs

/-- Computable independent source well-formedness. -/
def wellFormedB (p : ProofStructure n) : Bool :=
  nodupB p.live &&
  p.axioms.all (fun e =>
    decide (e.1 ∈ p.live ∧ e.2 ∈ p.live ∧
      (p.label e.1).isAtom = true ∧
      p.label e.2 = (p.label e.1).dual)) &&
  p.tensors.all (fun l =>
    decide (l.principal ∈ p.live ∧ l.left ∈ p.live ∧ l.right ∈ p.live ∧
      p.label l.principal =
        .tensor (p.label l.left) (p.label l.right))) &&
  p.pars.all (fun l =>
    decide (l.principal ∈ p.live ∧ l.left ∈ p.live ∧ l.right ∈ p.live ∧
      p.label l.principal =
        .par (p.label l.left) (p.label l.right))) &&
  p.cuts.all (fun e =>
    decide (e.1 ∈ p.live ∧ e.2 ∈ p.live ∧
      p.label e.2 = (p.label e.1).dual)) &&
  p.live.all (fun v =>
    decide (p.introCount v = 1 ∧ p.useCount v ≤ 1))

def WellFormed (p : ProofStructure n) : Bool :=
  p.wellFormedB

/-- All choices of one retained premise per par link. -/
def allChoices : Nat → List (List Bool)
  | 0 => [[]]
  | k + 1 =>
      ((allChoices k).map (false :: ·)) ++
      ((allChoices k).map (true :: ·))

/-- Preserve the axiom, tensor, and cut edges, and select exactly one
premise edge for each par. -/
def switching (p : ProofStructure n) (choices : List Bool) :
    SwitchingGraph n :=
  { vertices := p.live
    edges :=
      p.axioms ++
      p.tensors.flatMap (fun l =>
        [(l.principal, l.left), (l.principal, l.right)]) ++
      (List.zip p.pars choices).map (fun (l, right) =>
        if right then (l.principal, l.right) else (l.principal, l.left)) ++
      p.cuts }

/-- Danos--Regnier correctness for MLL, including the connectedness
condition absent from MIX. -/
def CorrectMLL (p : ProofStructure n) : Bool :=
  p.WellFormed &&
  (allChoices p.pars.length).all (fun selection =>
    (p.switching selection).Tree)

/-- Danos--Regnier correctness for MLL+MIX: every switching is acyclic,
but need not be connected. -/
def CorrectMIX (p : ProofStructure n) : Bool :=
  p.WellFormed &&
  (allChoices p.pars.length).all (fun selection =>
    (p.switching selection).Forest)

/-- The boundary sequent of a proof structure is its unused formula
occurrences, preserving multiplicity and occurrence order. It does not
quotient equal-valued conclusions into a set. -/
def conclusions (p : ProofStructure n) : List (Fin n) :=
  p.live.filter (fun v => p.useCount v == 0)

/-- Formula labels at the ordered conclusion occurrences. -/
def conclusionFormulas (p : ProofStructure n) : List Formula :=
  (p.conclusions).map p.label

/-- Edge membership is symmetric for the undirected incidence graph,
even though the stored representation chooses an endpoint order. -/
def hasUndirectedEdge (es : List (Edge n)) (a b : Fin n) : Bool :=
  es.contains (a, b) || es.contains (b, a)

/-- The stored endpoint order does not affect undirected incidence. -/
theorem hasUndirectedEdge_symm (es : List (Edge n)) (a b : Fin n) :
    hasUndirectedEdge es a b = hasUndirectedEdge es b a := by
  simp only [hasUndirectedEdge]
  exact Bool.or_comm _ _

/-- Remove exactly one edge with the specified unordered endpoints. -/
def eraseUndirectedEdge (es : List (Edge n)) (a b : Fin n) :
    List (Edge n) :=
  if es.contains (a, b) then es.erase (a, b)
  else es.erase (b, a)

/-- Atomic axiom-cut reduction. The cut's two selected axiom
conclusions are removed, and their dual partners are joined by an
axiom link. No other occurrences are renumbered. -/
def reduceAxiom (p : ProofStructure n)
    (x u y v : Fin n) : ProofStructure n :=
  { p with
    live := (p.live.erase x).erase y
    axioms := (eraseUndirectedEdge (eraseUndirectedEdge p.axioms x u) y v) ++ [(u, v)]
    cuts := p.cuts.erase (x, y) }

/-- Principal tensor/par cut: delete the two principal occurrences and
their connective links, replacing the original cut with two cuts on
the corresponding premises. -/
def reduceTensorPar (p : ProofStructure n)
    (t q : BinaryLink n) : ProofStructure n :=
  { p with
    live := (p.live.erase t.principal).erase q.principal
    tensors := p.tensors.erase t
    pars := p.pars.erase q
    cuts := (eraseUndirectedEdge p.cuts t.principal q.principal) ++
      [(t.left, q.left), (t.right, q.right)] }

end ProofStructure

/-- Genuine local reductions on an independently specified proof
structure; membership and formula preconditions prevent fabricated
redexes. This relation does not presuppose stellar validity. -/
inductive CutStep : ProofStructure n → ProofStructure n → Prop where
  | axiom (p : ProofStructure n) (x u y v : Fin n)
      (hWF : p.WellFormed = true)
      (hLeft : ProofStructure.hasUndirectedEdge p.axioms x u = true)
      (hRight : ProofStructure.hasUndirectedEdge p.axioms y v = true)
      (hCut : ProofStructure.hasUndirectedEdge p.cuts x y = true)
      (hDual : p.label y = (p.label x).dual)
      (hDistinct : x ≠ y) :
      CutStep p (p.reduceAxiom x u y v)
  | tensorPar (p : ProofStructure n) (t q : BinaryLink n)
      (hWF : p.WellFormed = true)
      (hTensor : t ∈ p.tensors)
      (hPar : q ∈ p.pars)
      (hCut : ProofStructure.hasUndirectedEdge p.cuts t.principal q.principal = true)
      (hDual : p.label q.principal =
        (p.label t.principal).dual) :
      CutStep p (p.reduceTensorPar t q)

/-- Every admitted local cut step begins in a well-formed independent
proof structure. Preservation of correctness in the target is a
separate, stronger obligation. -/
theorem CutStep.sourceWellFormed {p q : ProofStructure n}
    (h : CutStep p q) : p.WellFormed = true := by
  cases h with
  | axiom _ _ _ _ _ hWF _ _ _ _ _ => exact hWF
  | tensorPar _ _ _ hWF _ _ _ _ => exact hWF

namespace Examples

/-- Two axiom links connected by a tensor. Five distinct formula
occurrences; a valid connected tree (without relying on stellar proof). -/
def tensorNet : ProofStructure 5 :=
  { live := List.finRange 5
    label := fun i =>
      if i.val = 0 then .pos 0
      else if i.val = 1 then .neg 0
      else if i.val = 2 then .pos 1
      else if i.val = 3 then .neg 1
      else .tensor (.pos 0) (.pos 1)
    axioms := [(0, 1), (2, 3)]
    tensors := [{ principal := 4, left := 0, right := 2 }]
    pars := []
    cuts := [] }

example : tensorNet.CorrectMLL = true := by decide
example : tensorNet.CorrectMIX = true := by decide

/-- Two unrelated axiom components are admitted by MIX, not MLL. -/
def mixOnly : ProofStructure 4 :=
  { live := List.finRange 4
    label := fun i =>
      if i.val = 0 then .pos 0
      else if i.val = 1 then .neg 0
      else if i.val = 2 then .pos 1
      else .neg 1
    axioms := [(0, 1), (2, 3)]
    tensors := []
    pars := []
    cuts := [] }

example : mixOnly.CorrectMIX = true := by decide
example : mixOnly.CorrectMLL = false := by decide

/-- Two axiom links joined by a cut; cut elimination removes exactly
the two consumed formula occurrences. -/
def axiomCut : ProofStructure 4 :=
  { live := List.finRange 4
    label := fun i => if i.val = 0 ∨ i.val = 3 then .pos 0 else .neg 0
    axioms := [(0, 1), (2, 3)]
    tensors := []
    pars := []
    cuts := [(0, 2)] }

def axiomCutReduced : ProofStructure 4 :=
  axiomCut.reduceAxiom 0 1 2 3

example : axiomCut.CorrectMLL = true := by decide
example : axiomCutReduced.CorrectMLL = true := by decide
theorem axiomCut_cutStep : CutStep axiomCut axiomCutReduced := by
  exact .axiom axiomCut 0 1 2 3
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

/-- Regression: link storage orientation must not affect atomic cut
reduction or graph switching correctness. -/
def reversedAxiomCut : ProofStructure 4 :=
  { axiomCut with axioms := [(1, 0), (3, 2)], cuts := [(2, 0)] }

def reversedAxiomCutReduced : ProofStructure 4 :=
  reversedAxiomCut.reduceAxiom 0 1 2 3

theorem reversedAxiomCut_correct : reversedAxiomCut.CorrectMLL = true := by decide
theorem reversedAxiomCut_reduced_correct :
    reversedAxiomCutReduced.CorrectMLL = true := by decide
theorem reversedAxiomCut_step :
    CutStep reversedAxiomCut reversedAxiomCutReduced := by
  exact .axiom reversedAxiomCut 0 1 2 3
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

/-- A multiplicative tensor/par cut reduces to two premise cuts.
The example is independently typed; it uses MIX because the second
pair of axioms need not be connected before the reduction. -/
def multiplicativeCut : ProofStructure 10 :=
  { live := List.finRange 10
    label := fun i =>
      if i.val = 0 then .pos 0
      else if i.val = 1 then .neg 0
      else if i.val = 2 then .pos 1
      else if i.val = 3 then .neg 1
      else if i.val = 4 then .tensor (.pos 0) (.pos 1)
      else if i.val = 5 then .neg 0
      else if i.val = 6 then .pos 0
      else if i.val = 7 then .neg 1
      else if i.val = 8 then .pos 1
      else .par (.neg 0) (.neg 1)
    axioms := [(0, 1), (2, 3), (5, 6), (7, 8)]
    tensors := [{ principal := 4, left := 0, right := 2 }]
    pars := [{ principal := 9, left := 5, right := 7 }]
    cuts := [(4, 9)] }

def multiplicativeReduced : ProofStructure 10 :=
  multiplicativeCut.reduceTensorPar
    { principal := 4, left := 0, right := 2 }
    { principal := 9, left := 5, right := 7 }

theorem multiplicativeCut_cutStep : CutStep multiplicativeCut multiplicativeReduced := by
  exact .tensorPar multiplicativeCut
    { principal := 4, left := 0, right := 2 }
    { principal := 9, left := 5, right := 7 }
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Regression: reversing a stored undirected principal cut does not
prevent multiplicative reduction. -/
def reversedMultiplicativeCut : ProofStructure 10 :=
  { multiplicativeCut with cuts := [(9, 4)] }

def reversedMultiplicativeReduced : ProofStructure 10 :=
  reversedMultiplicativeCut.reduceTensorPar
    { principal := 4, left := 0, right := 2 }
    { principal := 9, left := 5, right := 7 }

theorem reversedMultiplicativeCut_step :
    CutStep reversedMultiplicativeCut reversedMultiplicativeReduced := by
  exact .tensorPar reversedMultiplicativeCut
    { principal := 4, left := 0, right := 2 }
    { principal := 9, left := 5, right := 7 }
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- A well-formed structure with an actual switching cycle:
two axioms support a tensor and a par, and a cut joins their dual
principals. Every switching is connected but has an extra edge. -/
def cyclicSwitching : ProofStructure 6 :=
  { live := List.finRange 6
    label := fun i =>
      if i.val = 0 then .pos 0
      else if i.val = 1 then .neg 0
      else if i.val = 2 then .pos 1
      else if i.val = 3 then .neg 1
      else if i.val = 4 then .tensor (.pos 0) (.pos 1)
      else .par (.neg 0) (.neg 1)
    axioms := [(0, 1), (2, 3)]
    tensors := [{ principal := 4, left := 0, right := 2 }]
    pars := [{ principal := 5, left := 1, right := 3 }]
    cuts := [(4, 5)] }

example : cyclicSwitching.WellFormed = true := by decide
theorem cyclicSwitching_not_correctMLL : cyclicSwitching.CorrectMLL = false := by decide
theorem cyclicSwitching_not_correctMIX : cyclicSwitching.CorrectMIX = false := by decide


/-- Removing the cut from the preceding tensor/par configuration gives
a genuine, well-formed MLL proof net: both par switchings are trees. -/
def tensorParProof : ProofStructure 6 :=
  { cyclicSwitching with cuts := [] }

example : tensorParProof.WellFormed = true := by decide
theorem tensorParProof_correctMLL : tensorParProof.CorrectMLL = true := by decide

/-- The multiplicative redex and its contracted target are both
well-formed independent proof structures. This checks the link and
resource accounting separately from the cut-step constructor. -/
example : multiplicativeCut.WellFormed = true := by decide
example : multiplicativeReduced.WellFormed = true := by decide

/-- A full switching check for the nontrivial multiplicative cut fixture. -/
theorem multiplicativeCut_correctMIX : multiplicativeCut.CorrectMIX = true := by decide
theorem multiplicativeReduced_correctMIX : multiplicativeReduced.CorrectMIX = true := by decide

/-- Independently specified cut reduction preserves the displayed
conclusion occurrences in this atomic-redex fixture. -/
theorem axiomCut_conclusions_preserved : axiomCut.conclusions = axiomCutReduced.conclusions := by decide
example :
    axiomCut.conclusionFormulas = axiomCutReduced.conclusionFormulas := by decide

/-- The multiplicative redex is a valid MIX proof net and reduces to
another valid MIX proof net without changing its boundary sequent. -/
theorem multiplicativeCut_conclusions_preserved : multiplicativeCut.conclusions =
    multiplicativeReduced.conclusions := by decide
example : multiplicativeCut.conclusionFormulas =
    multiplicativeReduced.conclusionFormulas := by decide

/-- The nontrivial multiplicative reduction strictly reduces the live
formula-occurrence count, and deletes one cut while introducing two
smaller cuts on the corresponding premises. -/
example : multiplicativeCut.live.length = 10 := by decide
example : multiplicativeReduced.live.length = 8 := by decide
example : multiplicativeCut.cuts.length = 1 := by decide
example : multiplicativeReduced.cuts.length = 2 := by decide

end Examples
end TranscendentalSyntax.IndependentMLL
