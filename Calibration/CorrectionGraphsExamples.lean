import Calibration.ProofStructureTestExamples
import Calibration.SequentTestsExamples
import Calibration.TestMembershipExamples
import TranscendentalSyntax.CorrectionGraphsCuts

/-!
# Correction graphs and the structural realisation of tests

A calibration of `SwitchingGraphWalks` and `CorrectionGraphs` (ES2022 Defs 4.23–4.24 and
Lemma 4.28) on two cut-free structures, `⊢ X⊥ ⅋ X` and ES2022 Figure 29's incorrect one.

- **`⊢ X⊥ ⅋ X`** (`ProofStructureTestExecutionExamples.parAxiom`: the axiom `(0, 1)` and the par
  `2 = 0 ⅋ 1`) is MLL- and MLL+MIX-correct (`parAxiom_correctMLL`, `parAxiom_correctMIX`): both
  switching graphs are forests and connected, so neither has a cycle (`parAxiom_not_hasCycle`).
  By Lemma 4.28, for both switchings the dependency graph of the test beside the vehicle is
  acyclic and connected (`parAxiom_dependency`), and through the criterion
  (`correctMLL_iff_dependency`) the same follows from `CorrectMLL` with nothing computed on the
  constellations (`parAxiom_dependency_of_correctMLL`).
- **Figure 29** (`ProofStructureTestExamples.figure29`: the axiom `(1, 2)` and the tensor
  `3 = 1 ⊗ 2`) is not MLL-correct (`figure29_not_correctMLL`): its one switching graph is
  connected (`figure29_connected`) but has the cycle `1 → 2 → 3 → 1` along the axiom and the
  tensor's two edges (`figure29_hasCycle`). By Lemma 4.28 the cycle lifts to a closed
  non-backtracking walk of the dependency graph of the test beside the vehicle
  (`figure29_dependencyCycle`), Figure 29's "computational cycle (a loop in a program)", so the
  dependency graph is not acyclic (`figure29_not_dependencyAcyclic`), though it is connected
  (`figure29_linkConnected`).
- **An independent census** (#234's review). For `⊢ X⊥ ⅋ X` and either switching, #225's
  classification of the rays of the test beside the vehicle gives every link directly
  (`census_links`, `censusLinks`), with no use of Lemma 4.28. Compared with the switching graph
  (`parAxiom_switching_edges`), every link passes through the vehicle's star from an end of the
  axiom, joins the stars of the ends of the par's kept edge, or hangs off a leaf, the par's
  detached star or the conclusion's; and every edge is realised, the axiom's by two links
  through the vehicle's star (`census_matches_switching`).
-/

namespace TranscendentalSyntax.MLL.CorrectionGraphsExamples

open SourceStellar ProofStructure

/-! ## `⊢ X⊥ ⅋ X` -/

open ProofStructureTestExecutionExamples in
/-- **`⊢ X⊥ ⅋ X` is correct for MLL.** -/
theorem parAxiom_correctMLL : parAxiom.CorrectMLL = true := by decide

open ProofStructureTestExecutionExamples in
/-- **And for MLL+MIX.** -/
theorem parAxiom_correctMIX : parAxiom.CorrectMIX = true := by decide

open ProofStructureTestExecutionExamples in
/-- Both switching graphs are forests. -/
theorem parAxiom_forest (b : Bool) : (parAxiom.switching [b]).forest = true := by
  cases b <;> decide

open ProofStructureTestExecutionExamples in
/-- Both switching graphs are connected. -/
theorem parAxiom_connected (b : Bool) : (parAxiom.switching [b]).connected = true := by
  cases b <;> decide

open ProofStructureTestExecutionExamples in
/-- **Neither switching graph has a cycle.** -/
theorem parAxiom_not_hasCycle (b : Bool) : ¬ (parAxiom.switching [b]).HasCycle :=
  ((parAxiom.switching [b]).forest_eq_true_iff.mp (parAxiom_forest b)).2

open ProofStructureTestExecutionExamples in
/-- **Lemma 4.28 for `⊢ X⊥ ⅋ X`**: for both switchings, the dependency graph of the test beside
the vehicle is acyclic and connected. -/
theorem parAxiom_dependency (b : Bool) {R V : RawConstellation signature}
    (hR : parAxiom.test? [b] = some R) (hV : parAxiom.testVehicle? = some V) :
    DependencyAcyclic (R.disjointUnion V) selectCT ∧
      (R.disjointUnion V).LinkConnected selectCT :=
  ⟨(dependencyAcyclic_iff_forest SequentTestsExamples.parAxiom_wellFormed rfl hR hV).mpr
      (parAxiom_forest b),
    (linkConnected_iff_connected SequentTestsExamples.parAxiom_wellFormed rfl hR hV).mpr
      (parAxiom_connected b)⟩

open ProofStructureTestExecutionExamples in
/-- **The same through the criterion**, from `CorrectMLL` alone. -/
theorem parAxiom_dependency_of_correctMLL :
    ∀ (choices : List Bool) (R V : RawConstellation signature),
      parAxiom.test? choices = some R → parAxiom.testVehicle? = some V →
        DependencyAcyclic (R.disjointUnion V) selectCT ∧
          (R.disjointUnion V).LinkConnected selectCT :=
  ((correctMLL_iff_dependency SequentTestsExamples.parAxiom_wellFormed rfl
    SequentTestsExamples.parAxiom_wellTyped.1).mp parAxiom_correctMLL).2

/-! ## Figure 29 -/

open ProofStructureTestExamples in
theorem figure29_wellFormed : figure29.WellFormed = true := by decide

open ProofStructureTestExamples in
/-- **Figure 29's structure is not correct for MLL.** -/
theorem figure29_not_correctMLL : figure29.CorrectMLL = false := by decide

open ProofStructureTestExamples in
/-- Its switching graph is connected. -/
theorem figure29_connected : (figure29.switching []).connected = true := by decide

open ProofStructureTestExamples in
/-- But it is not a forest. -/
theorem figure29_not_forest : (figure29.switching []).forest = false := by decide

open ProofStructureTestExamples in
/-- **The cycle of Figure 29's switching graph**: along the axiom from `1` to `2`, back along
the tensor's edge from `2` to `3`, and along its edge from `3` to `1`. Its edges are the axiom
`(1, 2)` and the tensor's `(3, 1)` and `(3, 2)`. -/
theorem figure29_hasCycle : (figure29.switching []).HasCycle :=
  ⟨(⟨0, by decide⟩, false), (⟨1, by decide⟩, false),
    .cons (d' := (⟨2, by decide⟩, true)) (by decide) (by decide)
      (.cons (by decide) (by decide) (.single _)), by decide⟩

open ProofStructureTestExamples in
/-- **Lemma 4.28 turns the cycle into a cycle of the dependency graph** of Figure 29's test beside
its vehicle: a closed non-backtracking walk. -/
theorem figure29_dependencyCycle :
    ∃ t l : DependencyDart ((RawConstellation.ofList
        [binaryStar (colouredWith .t false (located (3 : Fin 4) (pathTerm [.left])))
            (coloured true (located (1 : Fin 4) gX)),
          binaryStar (colouredWith .t false (located (3 : Fin 4) (pathTerm [.right])))
            (coloured true (located (2 : Fin 4) gX)),
          ternaryStar (coloured false (located (1 : Fin 4) gX))
            (coloured false (located (2 : Fin 4) gX)) (coloured true (located (3 : Fin 4) gX)),
          binaryStar (coloured false (located (3 : Fin 4) gX))
            (located (3 : Fin 4) X)]).disjointUnion
        (RawConstellation.ofList
          [binaryStar (colouredWith .t true (located (3 : Fin 4) (pathTerm [.left])))
            (colouredWith .t true (located (3 : Fin 4) (pathTerm [.right])))])) selectCT,
      DependencyWalk t l ∧ l.head = t.tail :=
  exists_dependencyCycle_of_hasCycle figure29_wellFormed rfl figure29_test figure29_testVehicle
    figure29_hasCycle

open ProofStructureTestExamples in
/-- **So its dependency graph is not acyclic.** -/
theorem figure29_not_dependencyAcyclic {R V : RawConstellation signature}
    (hR : figure29.test? [] = some R) (hV : figure29.testVehicle? = some V) :
    ¬ DependencyAcyclic (R.disjointUnion V) selectCT := by
  rw [dependencyAcyclic_iff_forest figure29_wellFormed rfl hR hV, figure29_not_forest]
  exact Bool.false_ne_true

open ProofStructureTestExamples in
/-- **It is connected**, as the switching graph is. -/
theorem figure29_linkConnected {R V : RawConstellation signature}
    (hR : figure29.test? [] = some R) (hV : figure29.testVehicle? = some V) :
    (R.disjointUnion V).LinkConnected selectCT :=
  (linkConnected_iff_connected figure29_wellFormed rfl hR hV).mpr figure29_connected

/-! ## An independent census for `⊢ X⊥ ⅋ X` -/

section Census

open ProofStructureTestExecutionExamples TestMembershipExamples

/-- **The switching graph of `⊢ X⊥ ⅋ X`**: the axiom's edge `(0, 1)`, and the edge from the
par `2` to the premise the switching keeps. -/
theorem parAxiom_switching_edges (b : Bool) :
    (parAxiom.switching [b]).edges = [(0, 1), (2, if b then 1 else 0)] := by
  cases b <;> rfl

/-- **The links of `⊢ X⊥ ⅋ X`'s test beside its vehicle**, for the switching `b`, as
`(star, position, star, position)`, each in both orientations: the atoms' address rays to the
vehicle's star `1`, the atoms' `+c` rays to the par's two stars, and the par's `+c.p₂` to the
conclusion's star `8`. -/
def censusLinks : Bool → List (Nat × Nat × Nat × Nat)
  | false => [(0, 0, 1, 0), (1, 0, 0, 0), (1, 1, 2, 0), (2, 0, 1, 1), (0, 1, 4, 0), (4, 0, 0, 1),
      (2, 1, 6, 0), (6, 0, 2, 1), (4, 1, 8, 0), (8, 0, 4, 1)]
  | true => [(0, 0, 1, 0), (1, 0, 0, 0), (1, 1, 2, 0), (2, 0, 1, 1), (0, 1, 4, 0), (4, 0, 0, 1),
      (2, 1, 6, 0), (6, 0, 2, 1), (6, 1, 8, 0), (8, 0, 6, 1)]

set_option synthInstance.maxSize 4096 in
/-- The census against #225's table of links, by `decide`. The nested bounded quantifiers need
a larger instance search. -/
private theorem census_check (b : Bool) : ∀ i < 9, ∀ n < 2, ∀ j < 9, ∀ m < 2,
    RayKind b i n → RayKind b j m → (linkB i n j m = true ↔ (i, n, j, m) ∈ censusLinks b) := by
  cases b <;> decide

/-- **Every link of the union, by direct case analysis** (#234's review): two rays are linked
exactly when they form one of the census's oriented pairs. This reads #225's classification of
the union's rays and links (`TestMembershipExamples.ray_cases`, `dual_iff'`), not Lemma 4.28. -/
theorem census_links (b : Bool) {i j : Nat} (r : IndexedRay (U b) i) (s : IndexedRay (U b) j) :
    Dual selectCT r.value s.value ↔ (i, r.index.val, j, s.index.val) ∈ censusLinks b := by
  rw [dual_iff' r s]
  have hr := (ray_cases r).1
  have hs := (ray_cases s).1
  have hr' := hr.anyRay
  have hs' := hs.anyRay
  unfold AnyRay at hr' hs'
  exact census_check b i (by omega) r.index.val hr'.2 j (by omega) s.index.val hs'.2 hr hs

/-- The position of `S^ϕ` that a star of the union stands for: the atoms' stars `0` and `2` for
`0` and `1`, and the par's star with `+c.p₂` for `2`. The vehicle's star `1` carries the axiom's
edge; the par's detached star and the conclusion's star `8` are leaves. -/
def starPosition : Bool → Nat → Option Nat
  | _, 0 => some 0
  | _, 2 => some 1
  | false, 4 => some 2
  | true, 6 => some 2
  | _, _ => none

/-- An end of the axiom `(0, 1)`. -/
def axiomEnd (u : Nat) : Bool := u == 0 || u == 1

/-- A link matches `S^ϕ` when it joins the vehicle's star to the star of an end of the axiom,
joins the stars of the two ends of another edge of the switching graph, or joins a position's
star to a leaf. -/
def linkMatches (b : Bool) (l : Nat × Nat × Nat × Nat) : Bool :=
  if l.1 == 1 then (starPosition b l.2.2.1).any axiomEnd
  else if l.2.2.1 == 1 then (starPosition b l.1).any axiomEnd
  else match starPosition b l.1, starPosition b l.2.2.1 with
    | some u, some w => ((parAxiom.switching [b]).edges.filter (· != (0, 1))).any fun e =>
        (e.1.val == u && e.2.val == w) || (e.1.val == w && e.2.val == u)
    | some _, none => true
    | none, some _ => true
    | none, none => false

/-- An edge of `S^ϕ` is realised: the axiom's by links from the stars of both its ends to the
vehicle's star, another by a link between the stars of its ends. -/
def edgeRealised (b : Bool) (e : Edge 3) : Bool :=
  if e == (0, 1) then
    (censusLinks b).any (fun l => l.2.2.1 == 1 && starPosition b l.1 == some 0) &&
      (censusLinks b).any (fun l => l.2.2.1 == 1 && starPosition b l.1 == some 1)
  else (censusLinks b).any fun l =>
    starPosition b l.1 == some e.1.val && starPosition b l.2.2.1 == some e.2.val

/-- **The census matches the switching graph** (Lemma 4.28 on this instance, checked
independently): every link of the union passes through the vehicle's star from an end of the
axiom, joins the ends of another edge of `S^ϕ`, or hangs off a leaf; and every edge of `S^ϕ` is
realised, the axiom's by its two links through the vehicle's star. -/
theorem census_matches_switching (b : Bool) :
    (censusLinks b).all (linkMatches b) = true ∧
      (parAxiom.switching [b]).edges.all (edgeRealised b) = true := by
  cases b <;> decide

end Census

end TranscendentalSyntax.MLL.CorrectionGraphsExamples
