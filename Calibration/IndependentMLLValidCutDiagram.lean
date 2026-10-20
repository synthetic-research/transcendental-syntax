import TranscendentalSyntax.IndependentMLLSourceMatching
import TranscendentalSyntax.DiagramCorrectness
import TranscendentalSyntax.DiagramAdmissibility
import TranscendentalSyntax.RayInjectiveSaturation
import TranscendentalSyntax.FinitePrincipalMGUExistence
import TranscendentalSyntax.PermissiveSaturation

/-!
# Switching-correct atomic MLL cut: source-diagram calibration (Track C2)

Unlike the parallel-edge counterexample in IndependentMLLJointDiagram,
this constellation is the EXACT source translation of the independently
Danos--Regnier-correct axiom/cut proof net in IndependentMLLProofNet.

Two distinct axiom stars and one cut star form a three-vertex,
two-edge dependency diagram. The edges use different cut-star rays.
We establish source Dual matching, connectedness, simple ray links,
simultaneous equation solvability, and the exact two free-ray values
in the independently translated reduct.

This establishes restricted ray-injective saturation while separately
refuting permissive saturation. It does not establish the full source
execution output or its witness multiplicity, nor ES2022 Theorem 4.19.
-/

namespace TranscendentalSyntax.IndependentMLL.ValidAtomicCutDiagram

open SourceStellar

/-- The first axiom occurrence (0, 1) in the independently valid net. -/
private def plus0 : ComputationalStar 4 :=
  { polarity := .positive
    first := ⟨0, .root⟩
    second := ⟨1, .root⟩ }

/-- The second axiom occurrence (2, 3); distinct source star identity. -/
private def plus1 : ComputationalStar 4 :=
  { polarity := .positive
    first := ⟨2, .root⟩
    second := ⟨3, .root⟩ }

/-- The cut (0, 2) consumes one conclusion from each axiom. -/
private def minus : ComputationalStar 4 :=
  { polarity := .negative
    first := ⟨0, .root⟩
    second := ⟨2, .root⟩ }

/-- Atomic cut elimination retains exactly the two other axiom rays. -/
private def reductStar : ComputationalStar 4 :=
  { polarity := .positive
    first := ⟨1, .root⟩
    second := ⟨3, .root⟩ }

/-- The independent MLL validity test is a TREE test, not MIX. -/
theorem correctMLL : Examples.axiomCut.CorrectMLL = true := by decide

theorem correctReducedMLL :
    Examples.axiomCutReduced.CorrectMLL = true := by decide

/-- Actual independent axiom-cut reduction, before any stellar reading. -/
theorem cutStep :
    CutStep Examples.axiomCut Examples.axiomCutReduced :=
  Examples.axiomCut_cutStep

/-- Exact indexed output of the independently defined computational
translation, not a constellation chosen to fit a desired diagram. -/
theorem originalSymbolic :
    Examples.axiomCut.computationalContent? =
      some [plus0, plus1, minus] := by decide

theorem reducedSymbolic :
    Examples.axiomCutReduced.computationalContent? =
      some [reductStar] := by decide

/-- The actual source-grammar computational constellation. -/
def Φ : RawConstellation computationalSignature :=
  sourceComputationalConstellation [plus0, plus1, minus]

def Φreduced : RawConstellation computationalSignature :=
  sourceComputationalConstellation [reductStar]

theorem originalSource :
    Examples.axiomCut.sourceComputational? = some Φ := by
  simp [ProofStructure.sourceComputational?, originalSymbolic, Φ]

theorem reducedSource :
    Examples.axiomCutReduced.sourceComputational? = some Φreduced := by
  simp [ProofStructure.sourceComputational?, reducedSymbolic, Φreduced]

private def pos0 : IndexedRay Φ 0 where
  count := 2
  star := plus0.toSource.2
  found := rfl
  index := 0

private def pos1 : IndexedRay Φ 1 where
  count := 2
  star := plus1.toSource.2
  found := rfl
  index := 0

private def neg0 : IndexedRay Φ 2 where
  count := 2
  star := minus.toSource.2
  found := rfl
  index := 0

private def neg1 : IndexedRay Φ 2 where
  count := 2
  star := minus.toSource.2
  found := rfl
  index := 1

private theorem dual0 :
    Dual computationalSelected pos0.value neg0.value := by
  exact matching_root_dual (0 : Fin 4)

private theorem dual1 :
    Dual computationalSelected pos1.value neg1.value := by
  exact matching_root_dual (2 : Fin 4)

private def link0 : DependencyEdge Φ computationalSelected where
  source := 0
  target := 2
  left := pos0
  right := neg0
  dual := dual0

private def link1 : DependencyEdge Φ computationalSelected where
  source := 1
  target := 2
  left := pos1
  right := neg1
  dual := dual1

/-- Path graph 0--2--1: unlike the cyclic one-axiom cut control,
the two incident edges have DIFFERENT axiom-star origins. -/
private def graph : FiniteMultigraph where
  vertexCount := 3
  edgeCount := 2
  source := fun e => if e.val = 0 then 0 else 1
  target := fun _ => 2

private def edgeMap : Fin 2 → DependencyEdge Φ computationalSelected :=
  fun e => if e.val = 0 then link0 else link1

private def graphMap : GraphHomomorphism Φ computationalSelected graph where
  vertex := fun v => v.val
  vertexDefined := by
    intro v
    change Fin 3 at v
    change Occurs
      (sourceComputationalConstellation [plus0, plus1, minus]) v.val
    exact (sourceComputationalConstellation_occurs_iff
      [plus0, plus1, minus] v.val).2 (by simp)
  edge := edgeMap
  preservesSource := by
    intro e
    by_cases h : e.val = 0
    · simp [edgeMap, graph, h, link0]
    · simp [edgeMap, graph, h, link1]
  preservesTarget := by
    intro e
    by_cases h : e.val = 0
    · simp [edgeMap, graph, h, link0]
    · simp [edgeMap, graph, h, link1]

private theorem graphConnected : graph.Connected := by
  constructor
  · decide
  · intro u v
    change Fin 3 at u v
    have split (w : Fin 3) :
        w = 0 ∨ w = 1 ∨ w = 2 := by
      have hw := w.isLt
      change w.val < 3 at hw
      by_cases h0 : w.val = 0
      · exact Or.inl (Fin.ext h0)
      · by_cases h1 : w.val = 1
        · exact Or.inr (Or.inl (Fin.ext h1))
        · exact Or.inr (Or.inr (Fin.ext (by omega)))
    have toCut (w : Fin 3) : FiniteMultigraph.Walk graph w (2 : Fin 3) := by
      rcases split w with h | h | h
      · subst w
        exact .step (0 : Fin 2) (Or.inl ⟨rfl, rfl⟩) (.refl _)
      · subst w
        exact .step (1 : Fin 2) (Or.inl ⟨rfl, rfl⟩) (.refl _)
      · subst w
        exact .refl _
    exact (toCut u).trans ((toCut v).symm)

private def presentation : DiagramPresentation Φ computationalSelected :=
  ⟨graph, graphMap⟩

/-- No loops and no repeated unordered pair of ray ports. -/
private theorem simple : SimpleRayLinks presentation := by
  letI : DecidableEq (RayPort presentation.graph) := inferInstance
  unfold SimpleRayLinks
  decide

/-- Genuine, three-star source diagram over a CORRECT MLL redex. -/
def diagram : PresentedDiagram Φ computationalSelected :=
  { presentation := presentation
    connected := graphConnected
    rayLinksSimple := simple }

def δ : DiagramOver (quotientOfRaw Φ) computationalSelected :=
  presentedDiagramOver diagram

/-- One vertex-scoped assignment solves BOTH equations simultaneously.
It is a witness to source equation solvability, not a principal MGU. -/
private def μ : Fin 3 → Nat →
    ScopedTerm computationalSignature (Fin 3) :=
  fun _ x => .var (0 : Fin 3) x

theorem jointEquationsSolvable : δ.equationsSolvable := by
  refine ⟨μ, ?_⟩
  intro e
  change Fin 2 at e
  by_cases h : e.val = 0
  · have he : e = (0 : Fin 2) := Fin.ext h
    subst e
    rfl
  · have he : e = (1 : Fin 2) := by
      apply Fin.ext
      have hb := e.isLt
      omega
    subst e
    rfl

/-- Both indexed source equations constrain the free axiom-star
template variables through the SAME cut-star root. Every common
solution therefore identifies the two scopes, not just a chosen
candidate substitution. This is the variable-coherence obligation
needed before comparing a residual two-ray STAR to the independently
translated one-star reduct. -/
theorem allSolutionsShareCutRoots
    (θ : Fin 3 → Nat → ScopedTerm computationalSignature (Fin 3))
    (hθ : ∀ e, ScopedEquation.Satisfied θ (δ.underlyingEquation e)) :
    θ (0 : Fin 3) 0 = θ (2 : Fin 3) 0 ∧
    θ (1 : Fin 3) 0 = θ (2 : Fin 3) 0 := by
  have h0 := hθ (0 : Fin 2)
  have h1 := hθ (1 : Fin 2)
  change
    ScopedTerm.app (.plain 0) (fun (_ : Fin 1) =>
      ScopedTerm.app (.plain 5)
        (fun (_ : Fin 1) => θ (0 : Fin 3) 0)) =
    ScopedTerm.app (.plain 0) (fun (_ : Fin 1) =>
      ScopedTerm.app (.plain 5)
        (fun (_ : Fin 1) => θ (2 : Fin 3) 0)) at h0
  change
    ScopedTerm.app (.plain 0) (fun (_ : Fin 1) =>
      ScopedTerm.app (.plain 7)
        (fun (_ : Fin 1) => θ (1 : Fin 3) 0)) =
    ScopedTerm.app (.plain 0) (fun (_ : Fin 1) =>
      ScopedTerm.app (.plain 7)
        (fun (_ : Fin 1) => θ (2 : Fin 3) 0)) at h1
  have h0' : θ (0 : Fin 3) 0 = θ (2 : Fin 3) 0 := by
    have hOuter :
        (fun (_ : Fin 1) =>
          ScopedTerm.app (.plain 5)
            (fun (_ : Fin 1) => θ (0 : Fin 3) 0)) =
        (fun (_ : Fin 1) =>
          ScopedTerm.app (.plain 5)
            (fun (_ : Fin 1) => θ (2 : Fin 3) 0)) := by
      injection h0 with hf
    have hInner := congrFun hOuter (0 : Fin 1)
    have hArgs :
        (fun (_ : Fin 1) => θ (0 : Fin 3) 0) =
        (fun (_ : Fin 1) => θ (2 : Fin 3) 0) := by
      injection hInner with hf
    exact congrFun hArgs (0 : Fin 1)
  have h1' : θ (1 : Fin 3) 0 = θ (2 : Fin 3) 0 := by
    have hOuter :
        (fun (_ : Fin 1) =>
          ScopedTerm.app (.plain 7)
            (fun (_ : Fin 1) => θ (1 : Fin 3) 0)) =
        (fun (_ : Fin 1) =>
          ScopedTerm.app (.plain 7)
            (fun (_ : Fin 1) => θ (2 : Fin 3) 0)) := by
      injection h1 with hf
    have hInner := congrFun hOuter (0 : Fin 1)
    have hArgs :
        (fun (_ : Fin 1) => θ (1 : Fin 3) 0) =
        (fun (_ : Fin 1) => θ (2 : Fin 3) 0) := by
      injection hInner with hf
    exact congrFun hArgs (0 : Fin 1)
  exact ⟨h0', h1'⟩

/-- The two free axiom occurrences have the same instantiated root
under every simultaneous source-equation solution. -/
theorem allSolutionsShareRoot
    (θ : Fin 3 → Nat → ScopedTerm computationalSignature (Fin 3))
    (hθ : ∀ e, ScopedEquation.Satisfied θ (δ.underlyingEquation e)) :
    θ (0 : Fin 3) 0 = θ (1 : Fin 3) 0 := by
  obtain ⟨h02, h12⟩ := allSolutionsShareCutRoots θ hθ
  exact h02.trans h12.symm

/-- Principal substitution for the two root-cut equations: only the
three occurrence-local X variables are identified. Every other
source-local variable is untouched and therefore unconstrained. -/
private def atomicRootSubst :
    Fin 3 → Nat → ScopedTerm computationalSignature (Fin 3) :=
  fun v x => if x = 0 then .var (0 : Fin 3) 0 else .var v x

private theorem atomicRootSubst_solves :
    ∀ e, ScopedEquation.Satisfied atomicRootSubst
      (δ.underlyingEquation e) := by
  intro e
  change Fin 2 at e
  by_cases h : e.val = 0
  · have he : e = (0 : Fin 2) := Fin.ext h
    subst e
    rfl
  · have he : e = (1 : Fin 2) := by
      apply Fin.ext
      have hb := e.isLt
      omega
    subst e
    rfl

/-- An unconditional, *constructively exhibited* whole-diagram
principal solution for the switching-correct atomic MLL cut.
Unlike a joint matching witness, every solution factors through it.
Only the two cut equations are needed; no binary-solver bridge,
classical choice, or additional singleton MGU hypothesis is used. -/
def explicitPrincipalSolution : δ.PrincipalProblemSolution where
  substitution := atomicRootSubst
  solves := atomicRootSubst_solves
  principal := by
    intro η hη
    obtain ⟨h02, h12⟩ := allSolutionsShareCutRoots η hη
    refine ⟨η, ?_⟩
    intro v x
    by_cases hx : x = 0
    · subst x
      change η v 0 = η (0 : Fin 3) 0
      have split (w : Fin 3) :
          w = 0 ∨ w = 1 ∨ w = 2 := by
        have hb := w.isLt
        change w.val < 3 at hb
        by_cases h0 : w.val = 0
        · exact Or.inl (Fin.ext h0)
        · by_cases h1 : w.val = 1
          · exact Or.inr (Or.inl (Fin.ext h1))
          · exact Or.inr (Or.inr (Fin.ext (by omega)))
      rcases split v with rfl | rfl | rfl
      · rfl
      · exact h12.trans h02.symm
      · exact h02.symm
    · simp [atomicRootSubst, hx, ScopedTerm.subst]

/-- No premise about the existence of first-order MGUs is needed
to obtain a principal solution of THIS atomic MLL source diagram. -/
theorem principalExistsUnconditionally :
    Nonempty δ.PrincipalProblemSolution :=
  ⟨explicitPrincipalSolution⟩

/-- Source-2022 correctness means jointly solvable diagram equations.
It does NOT imply saturation or that this diagram is an execution. -/
theorem correct2022 : δ.correct2022 := jointEquationsSolvable

/-- The free positive ray of the first axiom is exactly the first
source ray of the independently reduced axiom. -/
theorem firstResidualRay :
    plus0.toSource.2 (1 : Fin 2) =
      reductStar.toSource.2 (0 : Fin 2) := rfl

/-- Likewise for the second axiom. This is a raw-ray interface
identity, not a computation of stellar fusion/actualisation. -/
theorem secondResidualRay :
    plus1.toSource.2 (1 : Fin 2) =
      reductStar.toSource.2 (1 : Fin 2) := rfl

/-- The complete TWO-equation problem has a principal solution
whenever this scoped signature satisfies the mathematical
single-equation MGU existence contract. The independent calibration
does not import the separate certified binary/finite-model bridge. -/
theorem principalProblemSolution
    (hMGU : ScopedEquation.SingleEquationMGUExists
      computationalSignature (Fin 3)) :
    Nonempty δ.PrincipalProblemSolution :=
  δ.principalProblemSolution_exists_of_singleMGU correct2022 hMGU

/-- Exact occurrence-wise incidence: the two dependency edges use
different ports of the negative cut star, and originate in different
axiom stars. This is the stricter 2020/thesis admissibility contract,
not a consequence of permissive 2022 SimpleRayLinks alone. -/
theorem rayInjective : DiagramRayInjective δ := by
  intro p e f he hf
  change Fin 2 at e
  change Fin 2 at f
  by_cases h : e = f
  · exact h
  · have hne : e.val ≠ f.val := by
      intro hv
      exact h (Fin.ext hv)
    have hcases :
        (e = (0 : Fin 2) ∧ f = (1 : Fin 2)) ∨
        (e = (1 : Fin 2) ∧ f = (0 : Fin 2)) := by
      have heBound := e.isLt
      have hfBound := f.isLt
      change e.val < 2 at heBound
      change f.val < 2 at hfBound
      rcases Nat.eq_zero_or_pos e.val with hzero | hpos
      · left
        constructor
        · exact Fin.ext hzero
        · apply Fin.ext
          omega
      · right
        constructor
        · apply Fin.ext
          omega
        · apply Fin.ext
          omega
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · change
        ((⟨(0 : Fin 3), 0⟩ : RayPort graph) = p ∨
         (⟨(2 : Fin 3), 0⟩ : RayPort graph) = p) at he
      change
        ((⟨(1 : Fin 3), 0⟩ : RayPort graph) = p ∨
         (⟨(2 : Fin 3), 1⟩ : RayPort graph) = p) at hf
      rcases he with h0 | h0 <;> rcases hf with h1 | h1
      all_goals have bad := h0.trans h1.symm
      all_goals cases bad
    · change
        ((⟨(1 : Fin 3), 0⟩ : RayPort graph) = p ∨
         (⟨(2 : Fin 3), 1⟩ : RayPort graph) = p) at he
      change
        ((⟨(0 : Fin 3), 0⟩ : RayPort graph) = p ∨
         (⟨(2 : Fin 3), 0⟩ : RayPort graph) = p) at hf
      rcases he with h1 | h1 <;> rcases hf with h0 | h0
      all_goals have bad := h1.trans h0.symm
      all_goals cases bad

/-- The unused second ray of the first axiom is an actual free
ray OCCURRENCE of this source diagram, not just a term of the
independently translated reduct. -/
theorem firstFreePort :
    FreePort δ (⟨(0 : Fin 3), 1⟩ : RayPort graph) := by
  constructor
  · refine ⟨alphaClassOfRaw plus0.toSource, rfl, ?_⟩
    decide
  · rintro ⟨e, he⟩
    change Fin 2 at e
    have heq : e = 0 ∨ e = 1 := by
      have hb := e.isLt
      change e.val < 2 at hb
      by_cases h : e.val = 0
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Fin.ext (by omega))
    rcases heq with rfl | rfl
    · change
        ((⟨(0 : Fin 3), 0⟩ : RayPort graph) =
           (⟨(0 : Fin 3), 1⟩ : RayPort graph) ∨
         (⟨(2 : Fin 3), 0⟩ : RayPort graph) =
           (⟨(0 : Fin 3), 1⟩ : RayPort graph)) at he
      rcases he with h | h <;> cases h
    · change
        ((⟨(1 : Fin 3), 0⟩ : RayPort graph) =
           (⟨(0 : Fin 3), 1⟩ : RayPort graph) ∨
         (⟨(2 : Fin 3), 1⟩ : RayPort graph) =
           (⟨(0 : Fin 3), 1⟩ : RayPort graph)) at he
      rcases he with h | h <;> cases h

/-- The second axiom's surviving ray is separately free. Equal ray
values would still not identify these different graph-vertex ports. -/
theorem secondFreePort :
    FreePort δ (⟨(1 : Fin 3), 1⟩ : RayPort graph) := by
  constructor
  · refine ⟨alphaClassOfRaw plus1.toSource, rfl, ?_⟩
    decide
  · rintro ⟨e, he⟩
    change Fin 2 at e
    have heq : e = 0 ∨ e = 1 := by
      have hb := e.isLt
      change e.val < 2 at hb
      by_cases h : e.val = 0
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Fin.ext (by omega))
    rcases heq with rfl | rfl
    · change
        ((⟨(0 : Fin 3), 0⟩ : RayPort graph) =
           (⟨(1 : Fin 3), 1⟩ : RayPort graph) ∨
         (⟨(2 : Fin 3), 0⟩ : RayPort graph) =
           (⟨(1 : Fin 3), 1⟩ : RayPort graph)) at he
      rcases he with h | h <;> cases h
    · change
        ((⟨(1 : Fin 3), 0⟩ : RayPort graph) =
           (⟨(1 : Fin 3), 1⟩ : RayPort graph) ∨
         (⟨(2 : Fin 3), 1⟩ : RayPort graph) =
           (⟨(1 : Fin 3), 1⟩ : RayPort graph)) at he
      rcases he with h | h <;> cases h

/-- The two free port witnesses have different occurrence identities. -/
theorem residualPortsDistinct :
    (⟨(0 : Fin 3), 1⟩ : RayPort graph) ≠
      (⟨(1 : Fin 3), 1⟩ : RayPort graph) := by
  decide

/-- Every star occurrence in this particular computational vehicle
has exactly two ray positions. This bounds the entire source free-port
carrier, including positions not already known to be incident. -/
private theorem availablePositionBound
    (p : RayPort graph) (hp : PortAvailable δ p) :
    p.position < 2 := by
  obtain ⟨s, hs, hlt⟩ := hp
  have split (v : Fin 3) :
      v = 0 ∨ v = 1 ∨ v = 2 := by
    have hb := v.isLt
    change v.val < 3 at hb
    by_cases h0 : v.val = 0
    · exact Or.inl (Fin.ext h0)
    · by_cases h1 : v.val = 1
      · exact Or.inr (Or.inl (Fin.ext h1))
      · exact Or.inr (Or.inr (Fin.ext (by omega)))
  rcases split p.vertex with hv | hv | hv
  · rw [hv] at hs
    change some (alphaClassOfRaw plus0.toSource) = some s at hs
    have hcount : s.1 = 2 := by
      rw [← Option.some.inj hs]
      rfl
    simpa [hcount] using hlt
  · rw [hv] at hs
    change some (alphaClassOfRaw plus1.toSource) = some s at hs
    have hcount : s.1 = 2 := by
      rw [← Option.some.inj hs]
      rfl
    simpa [hcount] using hlt
  · rw [hv] at hs
    change some (alphaClassOfRaw minus.toSource) = some s at hs
    have hcount : s.1 = 2 := by
      rw [← Option.some.inj hs]
      rfl
    simpa [hcount] using hlt

/-- Complete finite ray inventory of the EXACT independent source
translation: the two positive axiom stars and the one negative cut
star, each with two indexed ray positions. This is a raw canonical
presentation, not an assertion about arbitrarily alpha-renamed copies. -/
private def canonicalCatalogRay (v : Fin 3) (i : Fin 2) :
    SourceStellar.Term computationalSignature :=
  if v.val = 0 then plus0.toSource.2 i
  else if v.val = 1 then plus1.toSource.2 i
  else minus.toSource.2 i

/-- The rigid source colour attached to each of the THREE
computational input-star templates, independently of local ray index. -/
private def catalogPolarity (v : Fin 3) : ComputationalPolarity :=
  if v.val = 2 then .negative else .positive

/-- The EXACT conclusion-location of each of the SIX source rays.
It records the unconsumed axioms at locations 1 and 3 separately
from the two matched cut locations 0 and 2. -/
private def catalogLocation (v : Fin 3) (i : Fin 2) : Fin 4 :=
  if v.val = 0 then (if i.val = 0 then 0 else 1)
  else if v.val = 1 then (if i.val = 0 then 2 else 3)
  else if i.val = 0 then 0 else 2

/-- The explicit catalogue is not a separate fake ray language:
every entry is LITERALLY the specified positive or negative source
root ray at its source conclusion-location. -/
theorem canonicalCatalogRay_as_signedRoot
    (v : Fin 3) (i : Fin 2) :
    canonicalCatalogRay v i =
      (catalogPolarity v).colourSource
        (⟨catalogLocation v i, .root⟩ : LocatedPathTerm 4) := by
  have split3 (w : Fin 3) : w = 0 ∨ w = 1 ∨ w = 2 := by
    have hb := w.isLt
    change w.val < 3 at hb
    by_cases h0 : w.val = 0
    · exact Or.inl (Fin.ext h0)
    · by_cases h1 : w.val = 1
      · exact Or.inr (Or.inl (Fin.ext h1))
      · exact Or.inr (Or.inr (Fin.ext (by omega)))
  have split2 (j : Fin 2) : j = 0 ∨ j = 1 := by
    have hb := j.isLt
    change j.val < 2 at hb
    by_cases h0 : j.val = 0
    · exact Or.inl (Fin.ext h0)
    · exact Or.inr (Fin.ext (by omega))
  rcases split3 v with rfl | rfl | rfl
  all_goals rcases split2 i with rfl | rfl
  all_goals rfl

/-- EXACT matching criterion for any two of the SIX source input
rays, including reverse edge orientation. All prospective dependency
edges are characterized by opposite signs AND identical rigid
conclusion location. This is a source Dual equivalence, rather than
a syntactic guess based solely on colours. -/
theorem canonicalCatalogDual_iff
    (v w : Fin 3) (i j : Fin 2) :
    Dual computationalSelected (canonicalCatalogRay v i)
      (canonicalCatalogRay w j) ↔
    catalogPolarity v ≠ catalogPolarity w ∧
      catalogLocation v i = catalogLocation w j := by
  rw [canonicalCatalogRay_as_signedRoot,
      canonicalCatalogRay_as_signedRoot]
  exact root_dual_iff_opposite_same_location _ _ _ _

/-- Exactly FOUR ordered catalogue ray-pairs represent the TWO
physical computational matches (each with both edge orientations).
Ray values alone are not used as positions: all four equalities
refer to indexed source star/ray occurrences. -/
private def LegalCatalogueEdge
    (v : Fin 3) (i : Fin 2) (w : Fin 3) (j : Fin 2) : Prop :=
  (v = 0 ∧ i = 0 ∧ w = 2 ∧ j = 0) ∨
  (v = 2 ∧ i = 0 ∧ w = 0 ∧ j = 0) ∨
  (v = 1 ∧ i = 0 ∧ w = 2 ∧ j = 1) ∨
  (v = 2 ∧ i = 1 ∧ w = 1 ∧ j = 0)

/-- A complete 36-case kernel-checked finite classification. No
unification procedure, graph-connectivity assumption, or semantic
hypothesis is used to enumerate the legal catalogue ports: the
result follows from the exact source root-Dual predicate already
proved above. -/
theorem canonicalCatalogDual_iff_legalEdge
    (v w : Fin 3) (i j : Fin 2) :
    Dual computationalSelected (canonicalCatalogRay v i)
      (canonicalCatalogRay w j) ↔
      LegalCatalogueEdge v i w j := by
  rw [canonicalCatalogDual_iff]
  have split3 (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
    have hb := x.isLt
    change x.val < 3 at hb
    by_cases h0 : x.val = 0
    · exact Or.inl (Fin.ext h0)
    · by_cases h1 : x.val = 1
      · exact Or.inr (Or.inl (Fin.ext h1))
      · exact Or.inr (Or.inr (Fin.ext (by omega)))
  have split2 (x : Fin 2) : x = 0 ∨ x = 1 := by
    have hb := x.isLt
    change x.val < 2 at hb
    by_cases h0 : x.val = 0
    · exact Or.inl (Fin.ext h0)
    · exact Or.inr (Fin.ext (by omega))
  rcases split3 v with rfl | rfl | rfl
  all_goals rcases split3 w with rfl | rfl | rfl
  all_goals rcases split2 i with rfl | rfl
  all_goals rcases split2 j with rfl | rfl
  all_goals simp [catalogPolarity, catalogLocation, LegalCatalogueEdge]

/-- Neither of the two surviving atom locations (1 and 3) equals
either cut location (0 or 2). -/
private theorem freeLocation_neCut
    (v : Fin 4) (hv : v = 1 ∨ v = 3) :
    v ≠ 0 ∧ v ≠ 2 := by
  rcases hv with rfl | rfl <;> decide

/-- All SIX rays of the unaltered input constellation have been
checked, in BOTH dependency-edge orientations. Neither of the two
unused +c locations can interact with ANY ray from this canonical
source catalogue: other +c rays fail by rigid signed polarity, and
both -c cut rays fail by rigid unequal location.

This does not assume (or establish) that an arbitrary new diagram
occurrence has the canonical raw variable names. Lifting the result
through the alpha quotient is the separate next saturation gate. -/
theorem freeCannotMatchCanonicalCatalog
    (loc : Fin 4) (hFree : loc = 1 ∨ loc = 3)
    (v : Fin 3) (i : Fin 2) :
    (¬ Dual computationalSelected
      (ComputationalPolarity.positive.colourSource
        (⟨loc, .root⟩ : LocatedPathTerm 4))
      (canonicalCatalogRay v i)) ∧
    (¬ Dual computationalSelected (canonicalCatalogRay v i)
      (ComputationalPolarity.positive.colourSource
        (⟨loc, .root⟩ : LocatedPathTerm 4))) := by
  obtain ⟨hne0, hne2⟩ := freeLocation_neCut loc hFree
  have vcases (w : Fin 3) : w = 0 ∨ w = 1 ∨ w = 2 := by
    have hw := w.isLt
    change w.val < 3 at hw
    by_cases h0 : w.val = 0
    · exact Or.inl (Fin.ext h0)
    · by_cases h1 : w.val = 1
      · exact Or.inr (Or.inl (Fin.ext h1))
      · exact Or.inr (Or.inr (Fin.ext (by omega)))
  have icases (j : Fin 2) : j = 0 ∨ j = 1 := by
    have hj := j.isLt
    change j.val < 2 at hj
    by_cases h0 : j.val = 0
    · exact Or.inl (Fin.ext h0)
    · exact Or.inr (Fin.ext (by omega))
  rcases vcases v with rfl | rfl | rfl
  all_goals rcases icases i with rfl | rfl
  all_goals constructor
  all_goals first
    | exact positive_positive_not_dual loc (0 : Fin 4) .root .root
    | exact positive_positive_not_dual loc (1 : Fin 4) .root .root
    | exact positive_positive_not_dual loc (2 : Fin 4) .root .root
    | exact positive_positive_not_dual loc (3 : Fin 4) .root .root
    | exact mismatched_locations_not_dual loc (0 : Fin 4)
        hne0 .root .root
    | exact mismatched_locations_not_dual loc (2 : Fin 4)
        hne2 .root .root
    | exact positive_positive_not_dual (0 : Fin 4) loc .root .root
    | exact positive_positive_not_dual (1 : Fin 4) loc .root .root
    | exact positive_positive_not_dual (2 : Fin 4) loc .root .root
    | exact positive_positive_not_dual (3 : Fin 4) loc .root .root
    | exact mismatched_locations_not_dual_reversed
        (0 : Fin 4) loc hne0.symm .root .root
    | exact mismatched_locations_not_dual_reversed
        (2 : Fin 4) loc hne2.symm .root .root

/-- The complete finite exclusion is stable when EACH of the
two candidate star occurrences is independently alpha-renamed.
This uses the source's actual \`Dual\` alpha-invariance theorem:
no shared variable namespace is assumed for the two rays. -/
theorem freeCannotMatchRenamedCatalog
    (ρ τ : VariablePermutation)
    (loc : Fin 4) (hFree : loc = 1 ∨ loc = 3)
    (v : Fin 3) (i : Fin 2) :
    (¬ Dual computationalSelected
      (SourceStellar.Term.rename ρ.forward
        (ComputationalPolarity.positive.colourSource
          (⟨loc, .root⟩ : LocatedPathTerm 4)))
      (SourceStellar.Term.rename τ.forward
        (canonicalCatalogRay v i))) ∧
    (¬ Dual computationalSelected
      (SourceStellar.Term.rename τ.forward
        (canonicalCatalogRay v i))
      (SourceStellar.Term.rename ρ.forward
        (ComputationalPolarity.positive.colourSource
          (⟨loc, .root⟩ : LocatedPathTerm 4)))) := by
  obtain ⟨hForward, hReverse⟩ :=
    freeCannotMatchCanonicalCatalog loc hFree v i
  constructor
  · intro h
    exact hForward ((SourceStellar.dual_rename_iff
      computationalSelected
      (ComputationalPolarity.positive.colourSource
        (⟨loc, .root⟩ : LocatedPathTerm 4))
      (canonicalCatalogRay v i) ρ τ).mp h)
  · intro h
    exact hReverse ((SourceStellar.dual_rename_iff
      computationalSelected (canonicalCatalogRay v i)
      (ComputationalPolarity.positive.colourSource
        (⟨loc, .root⟩ : LocatedPathTerm 4)) τ ρ).mp h)

/-- The six rays of every separately renamed canonical input star
are exactly the separately renamed rays of the original catalogue,
with unchanged occurrence/port indices. In particular, the closure
test above is about the actual raw source constellation, not an
unrelated hand-built list of candidate ray terms. -/
theorem renamedCatalogRayInventory
    (ρ : Nat → VariablePermutation)
    (v : Fin 3) :
    (renameRawConstellation ρ Φ) v.val =
      some ⟨2, fun i : Fin 2 =>
        SourceStellar.Term.rename (ρ v.val).forward
          (canonicalCatalogRay v i)⟩ := by
  have split (w : Fin 3) : w = 0 ∨ w = 1 ∨ w = 2 := by
    have hb := w.isLt
    change w.val < 3 at hb
    by_cases h0 : w.val = 0
    · exact Or.inl (Fin.ext h0)
    · by_cases h1 : w.val = 1
      · exact Or.inr (Or.inl (Fin.ext h1))
      · exact Or.inr (Or.inr (Fin.ext (by omega)))
  rcases split v with rfl | rfl | rfl <;> rfl

/-- Every raw presentation of the SAME alpha-quotient input
constellation has EXACTLY the three original star-occurrence indices.
This follows from the source's representative comparison theorem,
not from assuming a canonical choice of variable names. -/
theorem anyRepresentativeSupport
    (ε : DiagramOver (quotientOfRaw Φ) computationalSelected)
    (i : Nat) :
    Occurs ε.raw i ↔ i < 3 := by
  obtain ⟨ρ, hρ⟩ := diagramOver_raw_renaming δ ε
  change renameRawConstellation ρ Φ = ε.raw at hρ
  rw [← hρ]
  exact (occurs_rename_iff Φ ρ i).trans (by
    simpa [Φ] using
      (sourceComputationalConstellation_occurs_iff
        [plus0, plus1, minus] i))

/-- Alpha-equivalent raw representatives also retain precisely TWO
ray positions at each existing source star index. This rules out
arbitrary additional ports even when an extension selects different
fresh variable names for every star occurrence. -/
theorem anyRepresentativeBinaryStar
    (ε : DiagramOver (quotientOfRaw Φ) computationalSelected)
    (i n : Nat)
    (star : SourceStellar.Star computationalSignature n)
    (h : ε.raw i = some ⟨n, star⟩) :
    n = 2 := by
  have hi : i < 3 :=
    (anyRepresentativeSupport ε i).mp (by simp [Occurs, h])
  let v : Fin 3 := ⟨i, hi⟩
  obtain ⟨ρ, hρ⟩ := diagramOver_raw_renaming δ ε
  change renameRawConstellation ρ Φ = ε.raw at hρ
  have hinv := renamedCatalogRayInventory ρ v
  have hraw :
      (renameRawConstellation ρ Φ) i = some ⟨n, star⟩ := by
    rw [hρ]
    exact h
  have hstar :
      (⟨2, fun j : Fin 2 =>
          SourceStellar.Term.rename (ρ i).forward
            (canonicalCatalogRay v j)⟩ :
        SourceStellar.RawStar computationalSignature) =
      ⟨n, star⟩ :=
    Option.some.inj (hinv.symm.trans hraw)
  exact (congrArg Sigma.fst hstar).symm

/-- Every actual indexed ray of ANY alpha-equivalent presentation
is an independently bijectively renamed ray of one of the six
canonical source occurrences. This bridges the quotient's arbitrary
raw representatives to the exhaustive polarity/location obstruction,
without identifying equal ray values or guessing a representative. -/
theorem anyRepresentativeIndexedRay
    (ε : DiagramOver (quotientOfRaw Φ) computationalSelected)
    (k : Nat) (r : IndexedRay ε.raw k) :
    ∃ v : Fin 3, v.val = k ∧
      ∃ i : Fin 2, i.val = r.index.val ∧
        ∃ τ : VariablePermutation,
          r.value =
            SourceStellar.Term.rename τ.forward
              (canonicalCatalogRay v i) := by
  obtain ⟨n, star, hfound, index⟩ := r
  have hk : k < 3 :=
    (anyRepresentativeSupport ε k).mp (by simp [Occurs, hfound])
  let v : Fin 3 := ⟨k, hk⟩
  obtain ⟨ρ, hρ⟩ := diagramOver_raw_renaming δ ε
  change renameRawConstellation ρ Φ = ε.raw at hρ
  have hraw :
      (renameRawConstellation ρ Φ) k = some ⟨n, star⟩ := by
    rw [hρ]
    exact hfound
  have hn : n = 2 :=
    anyRepresentativeBinaryStar ε k n star hfound
  subst n
  have hinv := renamedCatalogRayInventory ρ v
  have hsigma :
      (⟨2, fun j : Fin 2 =>
          SourceStellar.Term.rename (ρ k).forward
            (canonicalCatalogRay v j)⟩ :
        SourceStellar.RawStar computationalSignature) =
      ⟨2, star⟩ :=
    Option.some.inj (hinv.symm.trans hraw)
  have hfun :
      (fun j : Fin 2 =>
        SourceStellar.Term.rename (ρ k).forward
          (canonicalCatalogRay v j)) = star := by
    injection hsigma with _ hf
  refine ⟨v, rfl, index, rfl, ρ k, ?_⟩
  exact (congrFun hfun index).symm

/-- Every dependency edge in ANY raw presentation of the fixed
alpha-quotient atomic MLL constellation is one of the four directed
catalogue edges described by LegalCatalogueEdge. This is a GLOBAL
classification of the dependency multigraph's available edge pairs:
we retain both distinct star indices and both actual ray indices,
and quantify over all independent alpha-equivalent representatives.

It deliberately classifies dependency-edge labels, not connected
diagrams or execution witnesses. -/
theorem anyPresentationDependencyEdge_legal
    (ε : DiagramOver (quotientOfRaw Φ) computationalSelected)
    (e : DependencyEdge ε.raw computationalSelected) :
    ∃ (v w : Fin 3) (i j : Fin 2),
      v.val = e.source ∧ w.val = e.target ∧
      i.val = e.left.index.val ∧ j.val = e.right.index.val ∧
      LegalCatalogueEdge v i w j := by
  obtain ⟨v, hv, i, hi, ρ, hl⟩ :=
    anyRepresentativeIndexedRay ε e.source e.left
  obtain ⟨w, hw, j, hj, τ, hr⟩ :=
    anyRepresentativeIndexedRay ε e.target e.right
  have hDual :
      Dual computationalSelected (canonicalCatalogRay v i)
        (canonicalCatalogRay w j) := by
    apply (SourceStellar.dual_rename_iff computationalSelected
      (canonicalCatalogRay v i) (canonicalCatalogRay w j) ρ τ).mp
    rw [← hl, ← hr]
    exact e.dual
  exact ⟨v, w, i, j, hv, hw, hi, hj,
    (canonicalCatalogDual_iff_legalEdge v w i j).mp hDual⟩

/-- The exact ordered ray-port PAIRS for EVERY actual source
dependency edge of the atomic input, including arbitrary independent
alpha representatives. The four alternatives are two physical
axiom/cut links and the two corresponding reverse orientations.

No link can involve the other two positive axiom outputs; no
positive/positive or negative/negative edge exists. -/
theorem anyPresentationDependencyEdge_fourCases
    (ε : DiagramOver (quotientOfRaw Φ) computationalSelected)
    (e : DependencyEdge ε.raw computationalSelected) :
    (e.source = 0 ∧ e.target = 2 ∧
      e.left.index.val = 0 ∧ e.right.index.val = 0) ∨
    (e.source = 2 ∧ e.target = 0 ∧
      e.left.index.val = 0 ∧ e.right.index.val = 0) ∨
    (e.source = 1 ∧ e.target = 2 ∧
      e.left.index.val = 0 ∧ e.right.index.val = 1) ∨
    (e.source = 2 ∧ e.target = 1 ∧
      e.left.index.val = 1 ∧ e.right.index.val = 0) := by
  obtain ⟨v, w, i, j, hv, hw, hi, hj, hlegal⟩ :=
    anyPresentationDependencyEdge_legal ε e
  rcases hlegal with h0 | h1 | h2 | h3
  · rcases h0 with ⟨rfl, rfl, rfl, rfl⟩
    exact Or.inl ⟨hv.symm, hw.symm, hi.symm, hj.symm⟩
  · rcases h1 with ⟨rfl, rfl, rfl, rfl⟩
    exact Or.inr (Or.inl ⟨hv.symm, hw.symm, hi.symm, hj.symm⟩)
  · rcases h2 with ⟨rfl, rfl, rfl, rfl⟩
    exact Or.inr (Or.inr (Or.inl ⟨hv.symm, hw.symm, hi.symm, hj.symm⟩))
  · rcases h3 with ⟨rfl, rfl, rfl, rfl⟩
    exact Or.inr (Or.inr (Or.inr ⟨hv.symm, hw.symm, hi.symm, hj.symm⟩))

/-- An arbitrary alpha-renamed input cannot have an edge between
occurrences with the same ambient SOURCE STAR identity. Distinct
diagram occurrences of that same template are not made dual by
variable renaming. -/
theorem anyPresentationDependencyEdge_distinctTemplate
    (ε : DiagramOver (quotientOfRaw Φ) computationalSelected)
    (e : DependencyEdge ε.raw computationalSelected) :
    e.source ≠ e.target := by
  rcases anyPresentationDependencyEdge_fourCases ε e with
    ⟨h, h', _, _⟩ | ⟨h, h', _, _⟩ |
    ⟨h, h', _, _⟩ | ⟨h, h', _, _⟩
  all_goals rw [h, h']
  all_goals decide

/-- Every vertex of every presented diagram over the atomic
quotient constellation references one of the three source star
templates. Copies of a template remain DISTINCT diagram vertices;
this theorem does not prohibit repetitions. -/
theorem anyPresentationVertexTemplate
    (ε : DiagramOver (quotientOfRaw Φ) computationalSelected)
    (v : Fin ε.diagram.presentation.graph.vertexCount) :
    ε.diagram.presentation.map.vertex v < 3 := by
  exact (anyRepresentativeSupport ε
    (ε.diagram.presentation.map.vertex v)).mp
      (ε.diagram.presentation.map.vertexDefined v)

/-- The actual dependency-edge rigidity proves that NO diagram
over this alpha-quotient input can have a graph self-loop. Even
two different local ray positions of a single copied star cannot
be dual, because the source dependency requires distinct
ambient templates at the edge's ends. This does not rely
on the separate SimpleRayLinks premise. -/
theorem anyPresentationGraph_noLoops
    (ε : DiagramOver (quotientOfRaw Φ) computationalSelected)
    (e : Fin ε.diagram.presentation.graph.edgeCount) :
    ε.diagram.presentation.graph.source e ≠
      ε.diagram.presentation.graph.target e := by
  intro h
  apply anyPresentationDependencyEdge_distinctTemplate ε
    (ε.diagram.presentation.map.edge e)
  calc
    (ε.diagram.presentation.map.edge e).source =
        ε.diagram.presentation.map.vertex
          (ε.diagram.presentation.graph.source e) :=
      ε.diagram.presentation.map.preservesSource e
    _ = ε.diagram.presentation.map.vertex
          (ε.diagram.presentation.graph.target e) := by rw [h]
    _ = (ε.diagram.presentation.map.edge e).target :=
      (ε.diagram.presentation.map.preservesTarget e).symm

/-- Any dependency edge emanating from an AXIOM source template
must use its ray position 0. Position 1 is an unmatched output,
not an alternative interaction port. -/
theorem anyPresentationAxiomLeftPortZero
    (ε : DiagramOver (quotientOfRaw Φ) computationalSelected)
    (e : DependencyEdge ε.raw computationalSelected)
    (h : e.source = 0 ∨ e.source = 1) :
    e.left.index.val = 0 := by
  rcases anyPresentationDependencyEdge_fourCases ε e with
    ⟨hs, _, hi, _⟩ | ⟨hs, _, hi, _⟩ |
    ⟨hs, _, hi, _⟩ | ⟨hs, _, hi, _⟩
  all_goals omega

/-- The same structural restriction for an axiom at the target
endpoint of a dependency edge. -/
theorem anyPresentationAxiomRightPortZero
    (ε : DiagramOver (quotientOfRaw Φ) computationalSelected)
    (e : DependencyEdge ε.raw computationalSelected)
    (h : e.target = 0 ∨ e.target = 1) :
    e.right.index.val = 0 := by
  rcases anyPresentationDependencyEdge_fourCases ε e with
    ⟨_, ht, _, hi⟩ | ⟨_, ht, _, hi⟩ |
    ⟨_, ht, _, hi⟩ | ⟨_, ht, _, hi⟩
  all_goals omega

/-- In an arbitrary alpha-equivalent presented diagram, every
edge incident to a positive axiom-star vertex uses exactly its
zero ray port, in EITHER graph orientation. -/
theorem anyPresentationAxiomIncidentUsesZero
    (ε : DiagramOver (quotientOfRaw Φ) computationalSelected)
    (v : Fin ε.diagram.presentation.graph.vertexCount)
    (hv : ε.diagram.presentation.map.vertex v = 0 ∨
      ε.diagram.presentation.map.vertex v = 1)
    (e : Fin ε.diagram.presentation.graph.edgeCount)
    (hIncident : ε.diagram.presentation.graph.source e = v ∨
      ε.diagram.presentation.graph.target e = v) :
    PortUsedBy ε ⟨v, 0⟩ e := by
  rcases hIncident with hs | ht
  · have hSource :
        (ε.diagram.presentation.map.edge e).source = 0 ∨
        (ε.diagram.presentation.map.edge e).source = 1 := by
      rw [ε.diagram.presentation.map.preservesSource e, hs]
      exact hv
    have hi := anyPresentationAxiomLeftPortZero ε
      (ε.diagram.presentation.map.edge e) hSource
    exact Or.inl (by
      change (⟨ε.diagram.presentation.graph.source e,
          (ε.diagram.presentation.map.edge e).left.index.val⟩ :
        RayPort ε.diagram.presentation.graph) = ⟨v, 0⟩
      rw [hs, hi])
  · have hTarget :
        (ε.diagram.presentation.map.edge e).target = 0 ∨
        (ε.diagram.presentation.map.edge e).target = 1 := by
      rw [ε.diagram.presentation.map.preservesTarget e, ht]
      exact hv
    have hi := anyPresentationAxiomRightPortZero ε
      (ε.diagram.presentation.map.edge e) hTarget
    exact Or.inr (by
      change (⟨ε.diagram.presentation.graph.target e,
          (ε.diagram.presentation.map.edge e).right.index.val⟩ :
        RayPort ε.diagram.presentation.graph) = ⟨v, 0⟩
      rw [ht, hi])

/-- Every positive axiom-star diagram vertex is a LEAF in every
ray-injective diagram over the atomic input: any two incident
edges are the SAME edge. This is independent of the number of
repeated positive axiom templates in the diagram, and provides
the incidence bound needed to classify all connected execution
witnesses, rather than just the exhibited saturated one. -/
theorem anyRayInjectiveAxiomVertex_atMostOneEdge
    (ε : DiagramOver (quotientOfRaw Φ) computationalSelected)
    (hi : DiagramRayInjective ε)
    (v : Fin ε.diagram.presentation.graph.vertexCount)
    (hv : ε.diagram.presentation.map.vertex v = 0 ∨
      ε.diagram.presentation.map.vertex v = 1)
    (e f : Fin ε.diagram.presentation.graph.edgeCount)
    (he : ε.diagram.presentation.graph.source e = v ∨
      ε.diagram.presentation.graph.target e = v)
    (hf : ε.diagram.presentation.graph.source f = v ∨
      ε.diagram.presentation.graph.target f = v) : e = f :=
  hi ⟨v, 0⟩ e f
    (anyPresentationAxiomIncidentUsesZero ε v hv e he)
    (anyPresentationAxiomIncidentUsesZero ε v hv f hf)

/-- Every edge goes between one negative cut template (source
label 2) and one positive axiom template (source label 0 or 1).
This orientation-independent statement applies to arbitrary
alpha-equivalent raw presentations, not just the displayed fixture. -/
private theorem anyEdge_cut_source_axiom_target
    (ε : DiagramOver (quotientOfRaw Φ) computationalSelected)
    (e : Fin ε.diagram.presentation.graph.edgeCount)
    (hc : ε.diagram.presentation.map.vertex
        (ε.diagram.presentation.graph.source e) = 2) :
    ε.diagram.presentation.map.vertex
        (ε.diagram.presentation.graph.target e) = 0 ∨
      ε.diagram.presentation.map.vertex
        (ε.diagram.presentation.graph.target e) = 1 := by
  have hs :
      (ε.diagram.presentation.map.edge e).source = 2 := by
    rw [ε.diagram.presentation.map.preservesSource e]
    exact hc
  have ht := ε.diagram.presentation.map.preservesTarget e
  rcases anyPresentationDependencyEdge_fourCases ε
      (ε.diagram.presentation.map.edge e) with
    ⟨h, h', _, _⟩ | ⟨h, h', _, _⟩ |
    ⟨h, h', _, _⟩ | ⟨h, h', _, _⟩
  all_goals rw [← ht]
  all_goals omega

private theorem anyEdge_cut_target_axiom_source
    (ε : DiagramOver (quotientOfRaw Φ) computationalSelected)
    (e : Fin ε.diagram.presentation.graph.edgeCount)
    (hc : ε.diagram.presentation.map.vertex
        (ε.diagram.presentation.graph.target e) = 2) :
    ε.diagram.presentation.map.vertex
        (ε.diagram.presentation.graph.source e) = 0 ∨
      ε.diagram.presentation.map.vertex
        (ε.diagram.presentation.graph.source e) = 1 := by
  have ht :
      (ε.diagram.presentation.map.edge e).target = 2 := by
    rw [ε.diagram.presentation.map.preservesTarget e]
    exact hc
  have hs := ε.diagram.presentation.map.preservesSource e
  rcases anyPresentationDependencyEdge_fourCases ε
      (ε.diagram.presentation.map.edge e) with
    ⟨h, h', _, _⟩ | ⟨h, h', _, _⟩ |
    ⟨h, h', _, _⟩ | ⟨h, h', _, _⟩
  all_goals rw [← hs]
  all_goals omega

/-- An occurrence lies in the radius-one star around the given
negative cut vertex. This is defined by real finite graph edges,
not by star-template names or equality of ray values. -/
private def WithinCutStar
    (ε : DiagramOver (quotientOfRaw Φ) computationalSelected)
    (c v : Fin ε.diagram.presentation.graph.vertexCount) : Prop :=
  v = c ∨ ∃ e : Fin ε.diagram.presentation.graph.edgeCount,
    (ε.diagram.presentation.graph.source e = c ∧
      ε.diagram.presentation.graph.target e = v) ∨
    (ε.diagram.presentation.graph.target e = c ∧
      ε.diagram.presentation.graph.source e = v)

/-- An actual neighbour of a negative cut occurrence is positive. -/
private theorem cutNeighbour_positive
    (ε : DiagramOver (quotientOfRaw Φ) computationalSelected)
    (c v : Fin ε.diagram.presentation.graph.vertexCount)
    (hc : ε.diagram.presentation.map.vertex c = 2)
    (e : Fin ε.diagram.presentation.graph.edgeCount)
    (h : (ε.diagram.presentation.graph.source e = c ∧
       ε.diagram.presentation.graph.target e = v) ∨
      (ε.diagram.presentation.graph.target e = c ∧
       ε.diagram.presentation.graph.source e = v)) :
    ε.diagram.presentation.map.vertex v = 0 ∨
      ε.diagram.presentation.map.vertex v = 1 := by
  rcases h with ⟨hs, ht⟩ | ⟨ht, hs⟩
  · have hh := anyEdge_cut_source_axiom_target ε e
      (by rw [hs]; exact hc)
    rw [ht] at hh
    exact hh
  · have hh := anyEdge_cut_target_axiom_source ε e
      (by rw [ht]; exact hc)
    rw [hs] at hh
    exact hh

/-- A walk cannot escape the radius-one star around a negative
cut occurrence: an axiom vertex has only one incident edge and
must immediately return to the cut if traversed again. -/
private theorem withinCutStar_step
    (ε : DiagramOver (quotientOfRaw Φ) computationalSelected)
    (hi : DiagramRayInjective ε)
    (c : Fin ε.diagram.presentation.graph.vertexCount)
    (hc : ε.diagram.presentation.map.vertex c = 2)
    {u v : Fin ε.diagram.presentation.graph.vertexCount}
    (hu : WithinCutStar ε c u)
    (e : Fin ε.diagram.presentation.graph.edgeCount)
    (adj : (u = ε.diagram.presentation.graph.source e ∧
            v = ε.diagram.presentation.graph.target e) ∨
           (u = ε.diagram.presentation.graph.target e ∧
            v = ε.diagram.presentation.graph.source e)) :
    WithinCutStar ε c v := by
  rcases hu with huc | ⟨f, hf⟩
  · subst u
    exact Or.inr ⟨e, by
      rcases adj with ⟨hs, ht⟩ | ⟨ht, hs⟩
      · exact Or.inl ⟨hs.symm, ht.symm⟩
      · exact Or.inr ⟨ht.symm, hs.symm⟩⟩
  · have hpos := cutNeighbour_positive ε c u hc f hf
    have hne : u ≠ c := by
      intro h
      rw [h] at hpos
      rcases hpos with h0 | h1
      · rw [hc] at h0
        cases h0
      · rw [hc] at h1
        cases h1
    have hfIncident :
        ε.diagram.presentation.graph.source f = u ∨
        ε.diagram.presentation.graph.target f = u := by
      rcases hf with ⟨_, ht⟩ | ⟨_, hs⟩
      · exact Or.inr ht
      · exact Or.inl hs
    have heIncident :
        ε.diagram.presentation.graph.source e = u ∨
        ε.diagram.presentation.graph.target e = u := by
      rcases adj with ⟨hs, _⟩ | ⟨ht, _⟩
      · exact Or.inl hs.symm
      · exact Or.inr ht.symm
    have heq := anyRayInjectiveAxiomVertex_atMostOneEdge
      ε hi u hpos e f heIncident hfIncident
    subst e
    left
    rcases hf with ⟨hcs, huv⟩ | ⟨hct, huv⟩
    · rcases adj with ⟨huSource, hvTarget⟩ |
        ⟨huTarget, hvSource⟩
      · exact False.elim (hne (huSource.trans hcs))
      · exact hvSource.trans hcs
    · rcases adj with ⟨huSource, hvTarget⟩ |
        ⟨huTarget, hvSource⟩
      · exact hvTarget.trans hct
      · exact False.elim (hne (huTarget.trans hct))

/-- The radius-one cut component is closed under EVERY finite graph
walk, including arbitrarily long walks and duplicated axiom stars. -/
private theorem withinCutStar_walk
    (ε : DiagramOver (quotientOfRaw Φ) computationalSelected)
    (hi : DiagramRayInjective ε)
    (c : Fin ε.diagram.presentation.graph.vertexCount)
    (hc : ε.diagram.presentation.map.vertex c = 2)
    {u v : Fin ε.diagram.presentation.graph.vertexCount}
    (p : FiniteMultigraph.Walk ε.diagram.presentation.graph u v)
    (hu : WithinCutStar ε c u) :
    WithinCutStar ε c v := by
  induction p with
  | refl _ => exact hu
  | step e adj tail ih =>
      exact ih (withinCutStar_step ε hi c hc hu e adj)

/-- GLOBAL GRAPH EXHAUSTION, first decisive bound:
in any connected ray-injective diagram over the real atomic-cut
constellation there can be AT MOST ONE occurrence of the negative
cut-star template, even though the ambient raw constellation allows
arbitrarily repeated occurrences of that template in the diagram.

Every graph vertex is reached from a fixed cut vertex; by the
walk-closure theorem it is either that cut vertex or an adjacent
positive axiom LEAF. A second cut occurrence cannot be a leaf.
This is not a bounded search over small graphs. -/
theorem anyRayInjectiveCutOccurrence_unique
    (ε : DiagramOver (quotientOfRaw Φ) computationalSelected)
    (hi : DiagramRayInjective ε)
    (c d : Fin ε.diagram.presentation.graph.vertexCount)
    (hc : ε.diagram.presentation.map.vertex c = 2)
    (hd : ε.diagram.presentation.map.vertex d = 2) :
    c = d := by
  have walk := ε.diagram.connected.2 c d
  have reachable := withinCutStar_walk ε hi c hc walk (Or.inl rfl)
  rcases reachable with h | ⟨e, he⟩
  · exact h.symm
  · have hp := cutNeighbour_positive ε c d hc e he
    rcases hp with h0 | h1
    · rw [hd] at h0
      cases h0
    · rw [hd] at h1
      cases h1

/-- Each edge from the negative cut vertex to a positive axiom
template uses the *exact matching cut port*: position 0 for
axiom template 0, position 1 for axiom template 1. The assertion
covers both graph edge orientations and any source alpha presentation. -/
private theorem cutAxiomIncident_port
    (ε : DiagramOver (quotientOfRaw Φ) computationalSelected)
    (c a : Fin ε.diagram.presentation.graph.vertexCount)
    (hc : ε.diagram.presentation.map.vertex c = 2)
    (ha : ε.diagram.presentation.map.vertex a = 0 ∨
      ε.diagram.presentation.map.vertex a = 1)
    (e : Fin ε.diagram.presentation.graph.edgeCount)
    (h : (ε.diagram.presentation.graph.source e = c ∧
       ε.diagram.presentation.graph.target e = a) ∨
      (ε.diagram.presentation.graph.target e = c ∧
       ε.diagram.presentation.graph.source e = a)) :
    PortUsedBy ε
      ⟨c, if ε.diagram.presentation.map.vertex a = 0
        then 0 else 1⟩ e := by
  have classify := anyPresentationDependencyEdge_fourCases ε
    (ε.diagram.presentation.map.edge e)
  rcases h with ⟨hs, ht⟩ | ⟨ht, hs⟩
  · have hSrc :
        (ε.diagram.presentation.map.edge e).source = 2 := by
      rw [ε.diagram.presentation.map.preservesSource e, hs]
      exact hc
    have hDst :
        (ε.diagram.presentation.map.edge e).target =
          ε.diagram.presentation.map.vertex a := by
      rw [ε.diagram.presentation.map.preservesTarget e, ht]
    have hIndex :
        (ε.diagram.presentation.map.edge e).left.index.val =
          (if ε.diagram.presentation.map.vertex a = 0
            then 0 else 1) := by
      rcases ha with h0 | h1
      · simp only [h0, ite_true]
        rcases classify with ⟨x, y, z, w⟩ |
          ⟨x, y, z, w⟩ | ⟨x, y, z, w⟩ |
          ⟨x, y, z, w⟩ <;> omega
      · have hne : ε.diagram.presentation.map.vertex a ≠ 0 := by
          rw [h1]
          decide
        simp only [hne, ite_false]
        rcases classify with ⟨x, y, z, w⟩ |
          ⟨x, y, z, w⟩ | ⟨x, y, z, w⟩ |
          ⟨x, y, z, w⟩ <;> omega
    exact Or.inl (by
      change (⟨ε.diagram.presentation.graph.source e,
          (ε.diagram.presentation.map.edge e).left.index.val⟩ :
        RayPort ε.diagram.presentation.graph) =
        ⟨c, if ε.diagram.presentation.map.vertex a = 0 then 0 else 1⟩
      rw [hs, hIndex])
  · have hDst :
        (ε.diagram.presentation.map.edge e).target = 2 := by
      rw [ε.diagram.presentation.map.preservesTarget e, ht]
      exact hc
    have hSrc :
        (ε.diagram.presentation.map.edge e).source =
          ε.diagram.presentation.map.vertex a := by
      rw [ε.diagram.presentation.map.preservesSource e, hs]
    have hIndex :
        (ε.diagram.presentation.map.edge e).right.index.val =
          (if ε.diagram.presentation.map.vertex a = 0
            then 0 else 1) := by
      rcases ha with h0 | h1
      · simp only [h0, ite_true]
        rcases classify with ⟨x, y, z, w⟩ |
          ⟨x, y, z, w⟩ | ⟨x, y, z, w⟩ |
          ⟨x, y, z, w⟩ <;> omega
      · have hne : ε.diagram.presentation.map.vertex a ≠ 0 := by
          rw [h1]
          decide
        simp only [hne, ite_false]
        rcases classify with ⟨x, y, z, w⟩ |
          ⟨x, y, z, w⟩ | ⟨x, y, z, w⟩ |
          ⟨x, y, z, w⟩ <;> omega
    exact Or.inr (by
      change (⟨ε.diagram.presentation.graph.target e,
          (ε.diagram.presentation.map.edge e).right.index.val⟩ :
        RayPort ε.diagram.presentation.graph) =
        ⟨c, if ε.diagram.presentation.map.vertex a = 0 then 0 else 1⟩
      rw [ht, hIndex])

/-- No two different axiom occurrences of the SAME label can be
adjacent to a negative cut occurrence in a ray-injective diagram.
Their edges would use the same cut ray position, violating ray
injectivity; equality of the edge then forces equality of their
non-cut endpoints because a cut-to-axiom graph loop is impossible. -/
private theorem cutNeighbours_sameAxiom_unique
    (ε : DiagramOver (quotientOfRaw Φ) computationalSelected)
    (hi : DiagramRayInjective ε)
    (c a b : Fin ε.diagram.presentation.graph.vertexCount)
    (hc : ε.diagram.presentation.map.vertex c = 2)
    (ha : ε.diagram.presentation.map.vertex a = 0 ∨
      ε.diagram.presentation.map.vertex a = 1)
    (hb : ε.diagram.presentation.map.vertex a =
      ε.diagram.presentation.map.vertex b)
    (e f : Fin ε.diagram.presentation.graph.edgeCount)
    (he : (ε.diagram.presentation.graph.source e = c ∧
       ε.diagram.presentation.graph.target e = a) ∨
      (ε.diagram.presentation.graph.target e = c ∧
       ε.diagram.presentation.graph.source e = a))
    (hf : (ε.diagram.presentation.graph.source f = c ∧
       ε.diagram.presentation.graph.target f = b) ∨
      (ε.diagram.presentation.graph.target f = c ∧
       ε.diagram.presentation.graph.source f = b)) :
    a = b := by
  have hbpos :
      ε.diagram.presentation.map.vertex b = 0 ∨
      ε.diagram.presentation.map.vertex b = 1 := by
    rw [← hb]
    exact ha
  have hePort := cutAxiomIncident_port ε c a hc ha e he
  have hfPort := cutAxiomIncident_port ε c b hc hbpos f hf
  have hportEq :
      (⟨c, if ε.diagram.presentation.map.vertex a = 0 then 0 else 1⟩ :
        RayPort ε.diagram.presentation.graph) =
      ⟨c, if ε.diagram.presentation.map.vertex b = 0 then 0 else 1⟩ := by
    rw [← hb]
  have hEdge : e = f := hi _ e f hePort (hportEq.symm ▸ hfPort)
  subst f
  have hne := anyPresentationGraph_noLoops ε e
  rcases he with ⟨hcs, hta⟩ | ⟨hct, hsa⟩
  · rcases hf with ⟨hcs', htb⟩ | ⟨hct', hsb⟩
    · exact hta.symm.trans htb
    · exact False.elim (hne (hcs.trans hct'.symm))
  · rcases hf with ⟨hcs', htb⟩ | ⟨hct', hsb⟩
    · exact False.elim (hne (hcs'.trans hct.symm))
    · exact hsa.symm.trans hsb

/-- For a connected ray-injective diagram that contains a cut,
repeated copies of the SAME positive axiom template also cannot
occur. The proof first uses walk closure to show every non-cut
vertex is attached to the SAME cut; each axiom location uses a
distinct one of the cut's two ports. -/
theorem anyRayInjectiveAxiomOccurrence_unique_of_cut
    (ε : DiagramOver (quotientOfRaw Φ) computationalSelected)
    (hi : DiagramRayInjective ε)
    (c a b : Fin ε.diagram.presentation.graph.vertexCount)
    (hc : ε.diagram.presentation.map.vertex c = 2)
    (ha : ε.diagram.presentation.map.vertex a = 0 ∨
      ε.diagram.presentation.map.vertex a = 1)
    (hb : ε.diagram.presentation.map.vertex a =
      ε.diagram.presentation.map.vertex b) :
    a = b := by
  have haNot : a ≠ c := by
    intro h
    rcases ha with h0 | h1
    · rw [h, hc] at h0
      cases h0
    · rw [h, hc] at h1
      cases h1
  have hbNot : b ≠ c := by
    intro h
    have hbc : ε.diagram.presentation.map.vertex b = 2 := by
      rw [h]
      exact hc
    rw [← hb] at hbc
    rcases ha with h0 | h1
    · rw [h0] at hbc
      cases hbc
    · rw [h1] at hbc
      cases hbc
  have he := withinCutStar_walk ε hi c hc
    (ε.diagram.connected.2 c a) (Or.inl rfl)
  have hf := withinCutStar_walk ε hi c hc
    (ε.diagram.connected.2 c b) (Or.inl rfl)
  rcases he with h | ⟨e, he⟩
  · exact False.elim (haNot h)
  rcases hf with h | ⟨f, hf⟩
  · exact False.elim (hbNot h)
  exact cutNeighbours_sameAxiom_unique
    ε hi c a b hc ha hb e f he hf

/-- With any negative cut vertex present, the ambient three-star
template labelling map is INJECTIVE on diagram vertices. The proof
combines one-cut uniqueness with the distinct axiom-port leaf laws,
so it excludes ALL repeated template occurrences in arbitrarily
large connected ray-injective diagrams, not merely repeated edges. -/
theorem anyRayInjectiveVertexLabels_injective_of_cut
    (ε : DiagramOver (quotientOfRaw Φ) computationalSelected)
    (hi : DiagramRayInjective ε)
    (c : Fin ε.diagram.presentation.graph.vertexCount)
    (hc : ε.diagram.presentation.map.vertex c = 2) :
    Function.Injective ε.diagram.presentation.map.vertex := by
  intro a b hab
  have haBound := anyPresentationVertexTemplate ε a
  have hSplit :
      ε.diagram.presentation.map.vertex a = 0 ∨
      ε.diagram.presentation.map.vertex a = 1 ∨
      ε.diagram.presentation.map.vertex a = 2 := by omega
  rcases hSplit with h0 | h1 | h2
  · exact anyRayInjectiveAxiomOccurrence_unique_of_cut
      ε hi c a b hc (Or.inl h0) hab
  · exact anyRayInjectiveAxiomOccurrence_unique_of_cut
      ε hi c a b hc (Or.inr h1) hab
  · have hb2 : ε.diagram.presentation.map.vertex b = 2 := by
      rw [← hab]
      exact h2
    exact (anyRayInjectiveCutOccurrence_unique ε hi a b h2 hb2)

/-- EVERY graph edge in the computational input has a cut-labelled
endpoint. Thus a diagram whose vertices use only positive axiom
templates is forced to have NO graph edges. -/
private theorem anyPresentationEdge_hasCutEnd
    (ε : DiagramOver (quotientOfRaw Φ) computationalSelected)
    (e : Fin ε.diagram.presentation.graph.edgeCount) :
    ε.diagram.presentation.map.vertex
        (ε.diagram.presentation.graph.source e) = 2 ∨
      ε.diagram.presentation.map.vertex
        (ε.diagram.presentation.graph.target e) = 2 := by
  have hs := ε.diagram.presentation.map.preservesSource e
  have ht := ε.diagram.presentation.map.preservesTarget e
  rcases anyPresentationDependencyEdge_fourCases ε
      (ε.diagram.presentation.map.edge e) with
    ⟨h, h', _, _⟩ | ⟨h, h', _, _⟩ |
    ⟨h, h', _, _⟩ | ⟨h, h', _, _⟩
  all_goals rw [← hs, ← ht] at *
  all_goals omega

/-- Exact global connected-graph resource linearity for the atomic
MLL source constellation: the source star-template labelling
function is injective for EVERY connected ray-injective diagram.

If a cut-star vertex exists, both positive and negative duplicates
are eliminated by the cut-centred walk proof above. If none exists,
the exact source dependency matching classification makes the graph
edgeless; connectedness then forces a singleton diagram. No global
finite-vertex bound or enumeration of candidate diagrams is assumed. -/
theorem anyRayInjectiveVertexLabels_injective
    (ε : DiagramOver (quotientOfRaw Φ) computationalSelected)
    (hi : DiagramRayInjective ε) :
    Function.Injective ε.diagram.presentation.map.vertex := by
  by_cases hc : ∃ c : Fin ε.diagram.presentation.graph.vertexCount,
      ε.diagram.presentation.map.vertex c = 2
  · obtain ⟨c, hc⟩ := hc
    exact anyRayInjectiveVertexLabels_injective_of_cut ε hi c hc
  · have noEdge (e : Fin ε.diagram.presentation.graph.edgeCount) :
        False := by
      rcases anyPresentationEdge_hasCutEnd ε e with hs | ht
      · exact hc ⟨ε.diagram.presentation.graph.source e, hs⟩
      · exact hc ⟨ε.diagram.presentation.graph.target e, ht⟩
    intro a b _
    have walk := ε.diagram.connected.2 a b
    cases walk with
    | refl _ => rfl
    | step e _ _ => exact (noEdge e).elim

/-- The global source-template label injection yields an EXACT
UNBOUNDED graph-size consequence: every connected ray-injective
diagram over the valid atomic MLL cut has at most THREE vertices.
In particular, any attempted repetition of an input template
cannot yield an arbitrarily larger execution witness.

We prove the elementary 4-to-3 pigeonhole argument directly, so
the graph-size bound is a theorem rather than a search cutoff. -/
theorem anyRayInjectiveVertexCount_le_three
    (ε : DiagramOver (quotientOfRaw Φ) computationalSelected)
    (hi : DiagramRayInjective ε) :
    ε.diagram.presentation.graph.vertexCount ≤ 3 := by
  apply Classical.byContradiction
  intro h
  have h4 : 4 ≤ ε.diagram.presentation.graph.vertexCount := by omega
  let v0 : Fin ε.diagram.presentation.graph.vertexCount :=
    ⟨0, by omega⟩
  let v1 : Fin ε.diagram.presentation.graph.vertexCount :=
    ⟨1, by omega⟩
  let v2 : Fin ε.diagram.presentation.graph.vertexCount :=
    ⟨2, by omega⟩
  let v3 : Fin ε.diagram.presentation.graph.vertexCount :=
    ⟨3, by omega⟩
  have hinj := anyRayInjectiveVertexLabels_injective ε hi
  have hb0 := anyPresentationVertexTemplate ε v0
  have hb1 := anyPresentationVertexTemplate ε v1
  have hb2 := anyPresentationVertexTemplate ε v2
  have hb3 := anyPresentationVertexTemplate ε v3
  have dne (a b : Fin ε.diagram.presentation.graph.vertexCount)
      (hab : a.val ≠ b.val) :
      ε.diagram.presentation.map.vertex a ≠
        ε.diagram.presentation.map.vertex b := by
    intro heq
    exact hab (congrArg Fin.val (hinj heq))
  have h01 := dne v0 v1 (by simp [v0, v1])
  have h02 := dne v0 v2 (by simp [v0, v2])
  have h03 := dne v0 v3 (by simp [v0, v3])
  have h12 := dne v1 v2 (by simp [v1, v2])
  have h13 := dne v1 v3 (by simp [v1, v3])
  have h23 := dne v2 v3 (by simp [v2, v3])
  omega

/-- Given the unique negative cut occurrence, EVERY edge of
a connected ray-injective diagram must consume one of its TWO
different local ray positions. No new positive source template,
alpha-renaming or copied occurrence can supply another cut port. -/
theorem anyRayInjectiveEdge_usesOneCutPort
    (ε : DiagramOver (quotientOfRaw Φ) computationalSelected)
    (hi : DiagramRayInjective ε)
    (c : Fin ε.diagram.presentation.graph.vertexCount)
    (hc : ε.diagram.presentation.map.vertex c = 2)
    (e : Fin ε.diagram.presentation.graph.edgeCount) :
    PortUsedBy ε ⟨c, 0⟩ e ∨
      PortUsedBy ε ⟨c, 1⟩ e := by
  obtain ⟨a, he⟩ :
      ∃ a : Fin ε.diagram.presentation.graph.vertexCount,
        (ε.diagram.presentation.graph.source e = c ∧
         ε.diagram.presentation.graph.target e = a) ∨
        (ε.diagram.presentation.graph.target e = c ∧
         ε.diagram.presentation.graph.source e = a) := by
    rcases anyPresentationEdge_hasCutEnd ε e with hs | ht
    · have hcut := anyRayInjectiveCutOccurrence_unique
        ε hi c (ε.diagram.presentation.graph.source e) hc hs
      exact ⟨ε.diagram.presentation.graph.target e,
        Or.inl ⟨hcut.symm, rfl⟩⟩
    · have hcut := anyRayInjectiveCutOccurrence_unique
        ε hi c (ε.diagram.presentation.graph.target e) hc ht
      exact ⟨ε.diagram.presentation.graph.source e,
        Or.inr ⟨hcut.symm, rfl⟩⟩
  have ha := cutNeighbour_positive ε c a hc e he
  have hp := cutAxiomIncident_port ε c a hc ha e he
  rcases ha with h0 | h1
  · left
    simpa only [h0, ite_true] using hp
  · right
    have hne : ε.diagram.presentation.map.vertex a ≠ 0 := by
      rw [h1]
      decide
    simpa only [hne, ite_false] using hp

/-- The exact graph-size cutoff follows from mathematical incidence
linearity: because all edges touch the unique cut vertex, and it
has precisely TWO available positions, no connected ray-injective
diagram over the atomic MLL source can contain three or more edges.
This is proved with the actual edge identities, rather than counted
ray values or a bounded search assumption. -/
theorem anyRayInjectiveEdgeCount_le_two
    (ε : DiagramOver (quotientOfRaw Φ) computationalSelected)
    (hi : DiagramRayInjective ε) :
    ε.diagram.presentation.graph.edgeCount ≤ 2 := by
  apply Classical.byContradiction
  intro h
  have h3 : 3 ≤ ε.diagram.presentation.graph.edgeCount := by omega
  let e0 : Fin ε.diagram.presentation.graph.edgeCount :=
    ⟨0, by omega⟩
  let e1 : Fin ε.diagram.presentation.graph.edgeCount :=
    ⟨1, by omega⟩
  let e2 : Fin ε.diagram.presentation.graph.edgeCount :=
    ⟨2, by omega⟩
  have h01 : e0 ≠ e1 := by simp [e0, e1]
  have h02 : e0 ≠ e2 := by simp [e0, e2]
  have h12 : e1 ≠ e2 := by simp [e1, e2]
  obtain ⟨c, hc⟩ :
      ∃ c : Fin ε.diagram.presentation.graph.vertexCount,
        ε.diagram.presentation.map.vertex c = 2 := by
    rcases anyPresentationEdge_hasCutEnd ε e0 with hs | ht
    · exact ⟨ε.diagram.presentation.graph.source e0, hs⟩
    · exact ⟨ε.diagram.presentation.graph.target e0, ht⟩
  have hp0 := anyRayInjectiveEdge_usesOneCutPort ε hi c hc e0
  have hp1 := anyRayInjectiveEdge_usesOneCutPort ε hi c hc e1
  have hp2 := anyRayInjectiveEdge_usesOneCutPort ε hi c hc e2
  rcases hp0 with p00 | p01
  · rcases hp1 with p10 | p11
    · exact h01 (hi ⟨c, 0⟩ e0 e1 p00 p10)
    · rcases hp2 with p20 | p21
      · exact h02 (hi ⟨c, 0⟩ e0 e2 p00 p20)
      · exact h12 (hi ⟨c, 1⟩ e1 e2 p11 p21)
  · rcases hp1 with p10 | p11
    · rcases hp2 with p20 | p21
      · exact h12 (hi ⟨c, 0⟩ e1 e2 p10 p20)
      · exact h02 (hi ⟨c, 1⟩ e0 e2 p01 p21)
    · exact h01 (hi ⟨c, 1⟩ e0 e1 p01 p11)

/-- Candidate canonical label map into the three vertices of
the independently translated complete atomic-cut diagram.
The target index is justified by the SOURCE support theorem. -/
private def vertexToComplete
    (ε : DiagramOver (quotientOfRaw Φ) computationalSelected)
    (v : Fin ε.diagram.presentation.graph.vertexCount) : Fin 3 :=
  ⟨ε.diagram.presentation.map.vertex v,
    anyPresentationVertexTemplate ε v⟩

/-- Candidate canonical edge slot, determined by WHICH positive
axiom template participates, with either link orientation allowed. -/
private def edgeToComplete
    (ε : DiagramOver (quotientOfRaw Φ) computationalSelected)
    (e : Fin ε.diagram.presentation.graph.edgeCount) : Fin 2 :=
  if (ε.diagram.presentation.map.edge e).source = 0 ∨
       (ε.diagram.presentation.map.edge e).target = 0
    then 0 else 1

/-- The canonical edge slot is literally the used ray position
at a cut-labelled occurrence. Arbitrary graph orientation and
independent alpha-renaming do not alter that identity. -/
private theorem edgeToComplete_incidentCut
    (ε : DiagramOver (quotientOfRaw Φ) computationalSelected)
    (e : Fin ε.diagram.presentation.graph.edgeCount) :
    ∃ c : Fin ε.diagram.presentation.graph.vertexCount,
      ε.diagram.presentation.map.vertex c = 2 ∧
      PortUsedBy ε ⟨c, (edgeToComplete ε e).val⟩ e := by
  have hs := ε.diagram.presentation.map.preservesSource e
  have ht := ε.diagram.presentation.map.preservesTarget e
  rcases anyPresentationDependencyEdge_fourCases ε
      (ε.diagram.presentation.map.edge e) with
      ⟨hSrc, hTgt, hLeft, hRight⟩ |
      ⟨hSrc, hTgt, hLeft, hRight⟩ |
      ⟨hSrc, hTgt, hLeft, hRight⟩ |
      ⟨hSrc, hTgt, hLeft, hRight⟩
  · refine ⟨ε.diagram.presentation.graph.target e, ?_, ?_⟩
    · exact ht.symm.trans hTgt
    · right
      change (⟨ε.diagram.presentation.graph.target e,
        (ε.diagram.presentation.map.edge e).right.index.val⟩ :
          RayPort ε.diagram.presentation.graph) =
          ⟨ε.diagram.presentation.graph.target e,
            (edgeToComplete ε e).val⟩
      simp [edgeToComplete, hSrc, hRight]
  · refine ⟨ε.diagram.presentation.graph.source e, ?_, ?_⟩
    · exact hs.symm.trans hSrc
    · left
      change (⟨ε.diagram.presentation.graph.source e,
        (ε.diagram.presentation.map.edge e).left.index.val⟩ :
          RayPort ε.diagram.presentation.graph) =
          ⟨ε.diagram.presentation.graph.source e,
            (edgeToComplete ε e).val⟩
      simp [edgeToComplete, hTgt, hLeft]
  · refine ⟨ε.diagram.presentation.graph.target e, ?_, ?_⟩
    · exact ht.symm.trans hTgt
    · right
      change (⟨ε.diagram.presentation.graph.target e,
        (ε.diagram.presentation.map.edge e).right.index.val⟩ :
          RayPort ε.diagram.presentation.graph) =
          ⟨ε.diagram.presentation.graph.target e,
            (edgeToComplete ε e).val⟩
      simp [edgeToComplete, hSrc, hTgt, hRight]
  · refine ⟨ε.diagram.presentation.graph.source e, ?_, ?_⟩
    · exact hs.symm.trans hSrc
    · left
      change (⟨ε.diagram.presentation.graph.source e,
        (ε.diagram.presentation.map.edge e).left.index.val⟩ :
          RayPort ε.diagram.presentation.graph) =
          ⟨ε.diagram.presentation.graph.source e,
            (edgeToComplete ε e).val⟩
      simp [edgeToComplete, hSrc, hTgt, hLeft]

/-- Canonical edge slots are INJECTIVE, because equal slots force
two edges to consume the same one of the unique cut vertex's two
ports. This is a theorem over arbitrary graph-size inputs, not
a consequence of their separately established cardinality bound. -/
private theorem edgeToComplete_injective
    (ε : DiagramOver (quotientOfRaw Φ) computationalSelected)
    (hi : DiagramRayInjective ε) :
    Function.Injective (edgeToComplete ε) := by
  intro e f hef
  obtain ⟨c, hc, hp⟩ := edgeToComplete_incidentCut ε e
  obtain ⟨d, hd, hq⟩ := edgeToComplete_incidentCut ε f
  have hcd : c = d :=
    anyRayInjectiveVertexLabels_injective ε hi (hc.trans hd.symm)
  have hport :
      (⟨c, (edgeToComplete ε e).val⟩ :
        RayPort ε.diagram.presentation.graph) =
      ⟨d, (edgeToComplete ε f).val⟩ := by
    rw [hcd, hef]
  exact hi _ e f hp (hport ▸ hq)

/-- Source-label-preserving canonical embedding's edge-link obligation.
All four orientations of the two allowed source links are checked
against the ACTUAL positions of the independent atomic-cut diagram. -/
private theorem edgeToComplete_preservesLink
    (ε : DiagramOver (quotientOfRaw Φ) computationalSelected)
    (e : Fin ε.diagram.presentation.graph.edgeCount) :
    SameUndirectedLink
      (mapPortBy (vertexToComplete ε)
        (ε.diagram.presentation.leftPort e))
      (mapPortBy (vertexToComplete ε)
        (ε.diagram.presentation.rightPort e))
      (δ.diagram.presentation.leftPort (edgeToComplete ε e))
      (δ.diagram.presentation.rightPort (edgeToComplete ε e)) := by
  have hs := ε.diagram.presentation.map.preservesSource e
  have ht := ε.diagram.presentation.map.preservesTarget e
  have hSource (k : Nat)
      (h : (ε.diagram.presentation.map.edge e).source = k)
      (hk : k < 3) :
      vertexToComplete ε (ε.diagram.presentation.graph.source e) =
        (⟨k, hk⟩ : Fin 3) := by
    apply Fin.ext
    change ε.diagram.presentation.map.vertex
      (ε.diagram.presentation.graph.source e) = k
    exact hs.symm.trans h
  have hTarget (k : Nat)
      (h : (ε.diagram.presentation.map.edge e).target = k)
      (hk : k < 3) :
      vertexToComplete ε (ε.diagram.presentation.graph.target e) =
        (⟨k, hk⟩ : Fin 3) := by
    apply Fin.ext
    change ε.diagram.presentation.map.vertex
      (ε.diagram.presentation.graph.target e) = k
    exact ht.symm.trans h
  change SameUndirectedLink
    (⟨vertexToComplete ε
      (ε.diagram.presentation.graph.source e),
      (ε.diagram.presentation.map.edge e).left.index.val⟩ :
        RayPort graph)
    (⟨vertexToComplete ε
      (ε.diagram.presentation.graph.target e),
      (ε.diagram.presentation.map.edge e).right.index.val⟩ :
        RayPort graph)
    (presentation.leftPort (edgeToComplete ε e))
    (presentation.rightPort (edgeToComplete ε e))
  rcases anyPresentationDependencyEdge_fourCases ε
      (ε.diagram.presentation.map.edge e) with
      ⟨hSrc, hTgt, hLeft, hRight⟩ |
      ⟨hSrc, hTgt, hLeft, hRight⟩ |
      ⟨hSrc, hTgt, hLeft, hRight⟩ |
      ⟨hSrc, hTgt, hLeft, hRight⟩
  · have hvs := hSource 0 hSrc (by decide)
    have hvt := hTarget 2 hTgt (by decide)
    have he : edgeToComplete ε e = 0 := by
      simp [edgeToComplete, hSrc]
    exact Or.inl ⟨by
      rw [hvs, hLeft, he]
      rfl,
      by
      rw [hvt, hRight, he]
      rfl⟩
  · have hvs := hSource 2 hSrc (by decide)
    have hvt := hTarget 0 hTgt (by decide)
    have he : edgeToComplete ε e = 0 := by
      simp [edgeToComplete, hTgt]
    exact Or.inr ⟨by
      rw [hvs, hLeft, he]
      rfl,
      by
      rw [hvt, hRight, he]
      rfl⟩
  · have hvs := hSource 1 hSrc (by decide)
    have hvt := hTarget 2 hTgt (by decide)
    have he : edgeToComplete ε e = 1 := by
      simp [edgeToComplete, hSrc, hTgt]
    exact Or.inl ⟨by
      rw [hvs, hLeft, he]
      rfl,
      by
      rw [hvt, hRight, he]
      rfl⟩
  · have hvs := hSource 2 hSrc (by decide)
    have hvt := hTarget 1 hTgt (by decide)
    have he : edgeToComplete ε e = 1 := by
      simp [edgeToComplete, hSrc, hTgt]
    exact Or.inr ⟨by
      rw [hvs, hLeft, he]
      rfl,
      by
      rw [hvt, hRight, he]
      rfl⟩

/-- Every connected ray-injective source diagram embeds as a
labelled occurrence/port-preserving subdiagram of the independently
translated FULL atomic-cut path. No graph cardinality bounds are
assumed in this proof, only previously established label and cut-
port injectivity. -/
def anyRayInjectiveEmbedsComplete
    (ε : DiagramOver (quotientOfRaw Φ) computationalSelected)
    (hi : DiagramRayInjective ε) :
    DiagramEmbedding ε δ where
  vertex := ⟨vertexToComplete ε, by
    intro u v h
    apply anyRayInjectiveVertexLabels_injective ε hi
    exact congrArg Fin.val h⟩
  edge := ⟨edgeToComplete ε,
    edgeToComplete_injective ε hi⟩
  starLabel := by
    intro v
    rfl
  rayLink := edgeToComplete_preservesLink ε

/-- NO dependency edge can use a remaining positive axiom port
(index 1 of star occurrence 0 or 1) in ANY raw presentation of
the fixed alpha-quotient input constellation, on EITHER edge side.

This is the semantic frontier needed for restricted saturation:
the two rays range over an ARBITRARY shared raw representative,
not merely the canonical six-ray catalogue or a chosen renaming.
Occurrence identities and ray positions are retained by the
preceding indexed-ray transport theorem. -/
theorem freePortNoDualInAnyPresentation
    (ε : DiagramOver (quotientOfRaw Φ) computationalSelected)
    (k : Nat) (free : IndexedRay ε.raw k)
    (hStar : k = 0 ∨ k = 1)
    (hPosition : free.index.val = 1)
    (otherIndex : Nat) (other : IndexedRay ε.raw otherIndex) :
    (¬ Dual computationalSelected free.value other.value) ∧
    (¬ Dual computationalSelected other.value free.value) := by
  obtain ⟨v, hv, i, hi, ρ, hFreeValue⟩ :=
    anyRepresentativeIndexedRay ε k free
  obtain ⟨w, _, j, _, τ, hOtherValue⟩ :=
    anyRepresentativeIndexedRay ε otherIndex other
  have hI : i = (1 : Fin 2) :=
    Fin.ext (hi.trans hPosition)
  subst i
  rcases hStar with h0 | h1
  · have hV : v = (0 : Fin 3) := Fin.ext (hv.trans h0)
    subst v
    rw [hFreeValue, hOtherValue]
    exact freeCannotMatchRenamedCatalog
      ρ τ (1 : Fin 4) (Or.inl rfl) w j
  · have hV : v = (1 : Fin 3) := Fin.ext (hv.trans h1)
    subst v
    rw [hFreeValue, hOtherValue]
    exact freeCannotMatchRenamedCatalog
      ρ τ (3 : Fin 4) (Or.inr rfl) w j

/-- EXHAUSTIVE free-ray census for the independently switching-correct
atomic MLL cut diagram. No other vertex/position pair is free;
particularly both cut-star positions are consumed, and the first
position of each axiom star is consumed. The result characterises
all source free-ray OCCURRENCES, not just their values. -/
theorem freePort_iff (p : RayPort graph) :
    FreePort δ p ↔
      p = ⟨(0 : Fin 3), 1⟩ ∨ p = ⟨(1 : Fin 3), 1⟩ := by
  constructor
  · intro hp
    have hk : p.position < 2 := availablePositionBound p hp.1
    obtain ⟨v, k⟩ := p
    change k < 2 at hk
    have split (w : Fin 3) :
        w = 0 ∨ w = 1 ∨ w = 2 := by
      have hb := w.isLt
      change w.val < 3 at hb
      by_cases h0 : w.val = 0
      · exact Or.inl (Fin.ext h0)
      · by_cases h1 : w.val = 1
        · exact Or.inr (Or.inl (Fin.ext h1))
        · exact Or.inr (Or.inr (Fin.ext (by omega)))
    rcases split v with hv | hv | hv
    · subst v
      by_cases h0 : k = 0
      · subst k
        exfalso
        apply hp.2
        refine ⟨(0 : Fin 2), Or.inl ?_⟩
        rfl
      · have h1 : k = 1 := by omega
        subst k
        exact Or.inl rfl
    · subst v
      by_cases h0 : k = 0
      · subst k
        exfalso
        apply hp.2
        refine ⟨(1 : Fin 2), Or.inl ?_⟩
        rfl
      · have h1 : k = 1 := by omega
        subst k
        exact Or.inr rfl
    · subst v
      exfalso
      by_cases h0 : k = 0
      · subst k
        apply hp.2
        refine ⟨(0 : Fin 2), Or.inr ?_⟩
        rfl
      · have h1 : k = 1 := by omega
        subst k
        apply hp.2
        refine ⟨(1 : Fin 2), Or.inr ?_⟩
        rfl
  · rintro (rfl | rfl)
    · exact firstFreePort
    · exact secondFreePort

/-- An exact occurrence-level census without a quotient by ray term
values and without yet claiming an execution output count. -/
theorem freePort_unique_pair (p : RayPort graph) (hp : FreePort δ p) :
    p = ⟨(0 : Fin 3), 1⟩ ∨ p = ⟨(1 : Fin 3), 1⟩ :=
  (freePort_iff p).mp hp

/-- No ray-injective source extension can introduce a NEW edge whose
source is an old diagram vertex. A new edge would consume one of the
two old free positive ports (source graph lemma); its other ray is
still in the SAME alpha-quotient input constellation and therefore
cannot be source-Dual to that free positive ray. -/
private theorem extensionLeftEdgeIsOld
    {ε : DiagramOver (quotientOfRaw Φ) computationalSelected}
    (f : DiagramEmbedding δ ε)
    (hi : DiagramRayInjective ε)
    (v : Fin δ.diagram.presentation.graph.vertexCount)
    (e : Fin ε.diagram.presentation.graph.edgeCount)
    (hSrc : ε.diagram.presentation.graph.source e =
      f.vertex.forward v) :
    ∃ t, f.edge.forward t = e := by
  apply Classical.byContradiction
  intro hn
  have hNew : ∀ t, f.edge.forward t ≠ e := by
    intro t ht
    exact hn ⟨t, ht⟩
  have hf := new_left_edge_forces_free_port f hi v e hSrc hNew
  have hc := (freePort_iff
    (⟨v, (ε.diagram.presentation.leftPort e).position⟩ :
      RayPort graph)).mp hf
  have hv : v = (0 : Fin 3) ∨ v = (1 : Fin 3) := by
    rcases hc with h0 | h1
    · exact Or.inl (congrArg RayPort.vertex h0)
    · exact Or.inr (congrArg RayPort.vertex h1)
  have hp :
      (ε.diagram.presentation.map.edge e).left.index.val = 1 := by
    rcases hc with h0 | h1
    · exact congrArg RayPort.position h0
    · exact congrArg RayPort.position h1
  let rayEdge := ε.diagram.presentation.map.edge e
  have hIndex : rayEdge.source = v.val := by
    calc
      rayEdge.source =
          ε.diagram.presentation.map.vertex
            (ε.diagram.presentation.graph.source e) :=
        ε.diagram.presentation.map.preservesSource e
      _ = ε.diagram.presentation.map.vertex (f.vertex.forward v) := by
        rw [hSrc]
      _ = δ.diagram.presentation.map.vertex v :=
        (f.starLabel v).symm
      _ = v.val := rfl
  have hStar : rayEdge.source = 0 ∨ rayEdge.source = 1 := by
    rw [hIndex]
    rcases hv with h0 | h1
    · exact Or.inl (congrArg Fin.val h0)
    · exact Or.inr (congrArg Fin.val h1)
  have hForbidden :=
    (freePortNoDualInAnyPresentation ε
      rayEdge.source rayEdge.left hStar hp
      rayEdge.target rayEdge.right).1
  exact hForbidden rayEdge.dual

/-- Symmetric gate for the target end of a new edge. The source's
Dual witness is ordered, so this uses the proved REVERSE-orientation
matching obstruction rather than implicitly reversing that witness. -/
private theorem extensionRightEdgeIsOld
    {ε : DiagramOver (quotientOfRaw Φ) computationalSelected}
    (f : DiagramEmbedding δ ε)
    (hi : DiagramRayInjective ε)
    (v : Fin δ.diagram.presentation.graph.vertexCount)
    (e : Fin ε.diagram.presentation.graph.edgeCount)
    (hDst : ε.diagram.presentation.graph.target e =
      f.vertex.forward v) :
    ∃ t, f.edge.forward t = e := by
  apply Classical.byContradiction
  intro hn
  have hNew : ∀ t, f.edge.forward t ≠ e := by
    intro t ht
    exact hn ⟨t, ht⟩
  have hf := new_right_edge_forces_free_port f hi v e hDst hNew
  have hc := (freePort_iff
    (⟨v, (ε.diagram.presentation.rightPort e).position⟩ :
      RayPort graph)).mp hf
  have hv : v = (0 : Fin 3) ∨ v = (1 : Fin 3) := by
    rcases hc with h0 | h1
    · exact Or.inl (congrArg RayPort.vertex h0)
    · exact Or.inr (congrArg RayPort.vertex h1)
  have hp :
      (ε.diagram.presentation.map.edge e).right.index.val = 1 := by
    rcases hc with h0 | h1
    · exact congrArg RayPort.position h0
    · exact congrArg RayPort.position h1
  let rayEdge := ε.diagram.presentation.map.edge e
  have hIndex : rayEdge.target = v.val := by
    calc
      rayEdge.target =
          ε.diagram.presentation.map.vertex
            (ε.diagram.presentation.graph.target e) :=
        ε.diagram.presentation.map.preservesTarget e
      _ = ε.diagram.presentation.map.vertex (f.vertex.forward v) := by
        rw [hDst]
      _ = δ.diagram.presentation.map.vertex v :=
        (f.starLabel v).symm
      _ = v.val := rfl
  have hStar : rayEdge.target = 0 ∨ rayEdge.target = 1 := by
    rw [hIndex]
    rcases hv with h0 | h1
    · exact Or.inl (congrArg Fin.val h0)
    · exact Or.inr (congrArg Fin.val h1)
  have hForbidden :=
    (freePortNoDualInAnyPresentation ε
      rayEdge.target rayEdge.right hStar hp
      rayEdge.source rayEdge.left).2
  exact hForbidden rayEdge.dual

/-- The source-valid atomic cut diagram as a member of the
independently defined restricted (ray-injective) diagram domain. -/
def restrictedDiagram :
    RayInjectiveDiagram (quotientOfRaw Φ) computationalSelected :=
  ⟨sourceDiagramOf δ, rayInjective⟩

/-- ACTUAL RESTRICTED SATURATION of the switching-correct atomic
MLL cut diagram. For any ray-injective extension, every new edge
would have to cross one of the two unused positive axiom ports. The
source's exact duality and rigid location constraints prohibit both
edge orientations, EVEN AFTER arbitrary independent alpha-renaming
of all occurrence-local variables. Therefore every extension
embedding is an isomorphism, hence the quotient diagram is maximal
in the explicitly restricted ray-injective source domain.

This does NOT prove permissive structural saturation (indeed that
fails), a unique execution candidate, a fused output star, or any
execution witness multiplicity. -/
theorem restrictedSaturated : RayInjectiveSaturated restrictedDiagram := by
  intro next hExtension
  have hExt := hExtension
  obtain ⟨old, new, hOld, hNew, ⟨f₀⟩⟩ := hExt
  have hInjective : DiagramRayInjective new := by
    have h : (sourceDiagramOf new).rayInjective := by
      rw [hNew]
      exact next.property
    exact h
  obtain ⟨f⟩ : Nonempty (DiagramEmbedding δ new) :=
    sourceExtension_all_presentations
      hExtension δ new rfl hNew
  obtain ⟨iso⟩ := incidence_complete_embedding_is_iso f
    (extensionLeftEdgeIsOld f hInjective)
    (extensionRightEdgeIsOld f hInjective)
  have heq : next.val = restrictedDiagram.val := by
    calc
      next.val = sourceDiagramOf new := hNew.symm
      _ = sourceDiagramOf δ := (sourceDiagram_eq_of_iso iso).symm
      _ = restrictedDiagram.val := rfl
  change SourceExtension next.val restrictedDiagram.val
  rw [← heq]
  exact sourceExtension_refl next.val

/-- Sufficient structural rigidity for uniqueness of saturated
ray-injective diagrams: every diagram embeds into the independent
three-vertex path, and this path is saturated in the RESTRICTED
source domain. Thus any other restricted saturated diagram must
be the SAME source-diagram quotient class by mutual extensions.
This statement is about the source diagram CLASS, not execution
multiplicity across other correctness filters/carriers. -/
theorem restrictedSaturated_unique
    (d : RayInjectiveDiagram (quotientOfRaw Φ) computationalSelected)
    (hd : RayInjectiveSaturated d) :
    d.val = restrictedDiagram.val := by
  obtain ⟨ε, hε⟩ :
      ∃ ε : DiagramOver (quotientOfRaw Φ) computationalSelected,
        sourceDiagramOf ε = d.val := by
    refine Quotient.inductionOn d.val (fun ε => ?_) 
    exact ⟨ε, rfl⟩
  have hi : DiagramRayInjective ε := by
    have h := d.property
    rw [← hε] at h
    exact h
  have ext : RayInjectiveExtension d restrictedDiagram := by
    change SourceExtension d.val (sourceDiagramOf δ)
    exact ⟨ε, δ, hε, rfl,
      ⟨anyRayInjectiveEmbedsComplete ε hi⟩⟩
  have back := hd restrictedDiagram ext
  obtain ⟨δ₀, ε₀, hOld, hNew, ⟨f⟩⟩ := back
  have iso : Nonempty (DiagramOverIso δ ε₀) := by
    obtain ⟨b⟩ : Nonempty (DiagramEmbedding δ δ₀) :=
      sourceExtension_all_presentations
        (sourceExtension_refl (sourceDiagramOf δ)) δ δ₀ rfl hOld
    have composite : DiagramEmbedding δ ε₀ := b.trans f
    have hε0 : DiagramRayInjective ε₀ := by
      have h : (sourceDiagramOf ε₀).rayInjective := by
        rw [hNew]
        exact d.property
      exact h
    exact incidence_complete_embedding_is_iso composite
      (extensionLeftEdgeIsOld composite hε0)
      (extensionRightEdgeIsOld composite hε0)
  obtain ⟨isomorphism⟩ := iso
  calc
    d.val = sourceDiagramOf ε₀ := hNew.symm
    _ = sourceDiagramOf δ :=
      (sourceDiagram_eq_of_iso isomorphism).symm
    _ = restrictedDiagram.val := rfl

/-- A complete classification of saturation, not just a proof
that the exhibited atomic path is saturated: a restricted diagram is
saturated IFF it represents the very same SOURCE quotient class as
the independent three-star/two-link atomic-cut path. -/
theorem restrictedSaturated_iff_complete
    (d : RayInjectiveDiagram (quotientOfRaw Φ) computationalSelected) :
    RayInjectiveSaturated d ↔
      d.val = restrictedDiagram.val := by
  constructor
  · exact restrictedSaturated_unique d
  · intro h
    have heq : d = restrictedDiagram := Subtype.ext h
    rw [heq]
    exact restrictedSaturated

/-- EXACTLY ONE maximal source-diagram quotient class exists in the
ray-injective fragment of this atomic MLL input. This quantifies
over arbitrary connected finite graphs and arbitrary alpha-equivalent
presentations. It counts quotient classes, not raw graph enumerations
or the paper's unrestricted 2022 execution witnesses. -/
theorem exactlyOneRestrictedSaturated :
    ∃ d : RayInjectiveDiagram (quotientOfRaw Φ) computationalSelected,
      RayInjectiveSaturated d ∧
      ∀ e, RayInjectiveSaturated e → e = d := by
  refine ⟨restrictedDiagram, restrictedSaturated, ?_⟩
  intro d hd
  exact Subtype.ext (restrictedSaturated_unique d hd)

/-- An arbitrary representative of the UNIQUE restricted saturated
diagram is a genuine labelled graph isomorph of the independently
constructed complete atomic-cut path; this preserves vertices,
both edge identities, source-star labels and ray port identities. -/
theorem anyRestrictedSaturated_isomorphic
    (ε : DiagramOver (quotientOfRaw Φ) computationalSelected)
    (hi : DiagramRayInjective ε)
    (hs : RayInjectiveSaturated
      ⟨sourceDiagramOf ε, hi⟩) :
    Nonempty (DiagramOverIso ε δ) := by
  have h := restrictedSaturated_unique
    (⟨sourceDiagramOf ε, hi⟩ :
      RayInjectiveDiagram (quotientOfRaw Φ) computationalSelected) hs
  exact Quotient.exact h

/-- The free-port proofs can be packaged as genuine indexed
source free-ray witnesses, including exact raw star lookup and ray
position—not just coincidentally equal ray expressions. -/
private def firstWitness : δ.FreeRayWitness where
  port := ⟨(0 : Fin 3), 1⟩
  ray := {
    count := 2
    star := plus0.toSource.2
    found := rfl
    index := 1
  }
  position_eq := rfl
  free := firstFreePort

private def secondWitness : δ.FreeRayWitness where
  port := ⟨(1 : Fin 3), 1⟩
  ray := {
    count := 2
    star := plus1.toSource.2
    found := rfl
    index := 1
  }
  position_eq := rfl
  free := secondFreePort

/-- At any principal solution, actualisation of the first surviving
source occurrence is exactly the substituted corresponding raw ray of
the independently translated MLL reduct, with its original vertex
scope. This is not yet equality of executed constellations. -/
theorem actualisationFirst (u : δ.PrincipalProblemSolution) :
    u.actualisation ⟨firstWitness.port, firstWitness.free⟩ =
      ScopedTerm.subst u.substitution
        (ScopedTerm.fromTerm (0 : Fin 3)
          (reductStar.toSource.2 (0 : Fin 2))) := by
  rw [u.actualisation_witness firstWitness]
  unfold DiagramOver.PrincipalProblemSolution.actualiseAt
    DiagramOver.FreeRayWitness.scopedTerm
  exact congrArg (ScopedTerm.subst u.substitution)
    (congrArg (ScopedTerm.fromTerm (0 : Fin 3)) firstResidualRay)

/-- The second surviving occurrence stays independent at the level
of port identity; it is actualised by the same whole-diagram MGU. -/
theorem actualisationSecond (u : δ.PrincipalProblemSolution) :
    u.actualisation ⟨secondWitness.port, secondWitness.free⟩ =
      ScopedTerm.subst u.substitution
        (ScopedTerm.fromTerm (1 : Fin 3)
          (reductStar.toSource.2 (1 : Fin 2))) := by
  rw [u.actualisation_witness secondWitness]
  unfold DiagramOver.PrincipalProblemSolution.actualiseAt
    DiagramOver.FreeRayWitness.scopedTerm
  exact congrArg (ScopedTerm.subst u.substitution)
    (congrArg (ScopedTerm.fromTerm (1 : Fin 3)) secondResidualRay)

/-- Exhaustive ACTUALISATION census over every free source ray,
not merely two exhibited representatives. Every output port has
exactly one of the two independently reduced axiom-ray origins,
and both actualisations use the SAME principal substitution.

The equality is per occurrence and retains original vertex scopes;
this is not yet stellar execution completeness or maximality. -/
theorem actualisationCensus (u : δ.PrincipalProblemSolution)
    (p : {p : RayPort graph // FreePort δ p}) :
    (p.val = (⟨(0 : Fin 3), 1⟩ : RayPort graph) ∧
      u.actualisation p =
        ScopedTerm.subst u.substitution
          (ScopedTerm.fromTerm (0 : Fin 3)
            (reductStar.toSource.2 (0 : Fin 2)))) ∨
    (p.val = (⟨(1 : Fin 3), 1⟩ : RayPort graph) ∧
      u.actualisation p =
        ScopedTerm.subst u.substitution
          (ScopedTerm.fromTerm (1 : Fin 3)
            (reductStar.toSource.2 (1 : Fin 2)))) := by
  rcases (freePort_iff p.val).mp p.property with h | h
  · left
    refine ⟨h, ?_⟩
    have heq : p =
        (⟨⟨(0 : Fin 3), 1⟩, firstFreePort⟩ :
          {p : RayPort graph // FreePort δ p}) := Subtype.ext h
    rw [heq]
    exact actualisationFirst u
  · right
    refine ⟨h, ?_⟩
    have heq : p =
        (⟨⟨(1 : Fin 3), 1⟩, secondFreePort⟩ :
          {p : RayPort graph // FreePort δ p}) := Subtype.ext h
    rw [heq]
    exact actualisationSecond u

/-- The complete residual output positions, indexed independently by
the two concrete free source ray occurrences. Unlike a set of ray
values, this is an ordered two-element occurrence carrier. -/
private def outputPort (i : Fin 2) :
    {p : RayPort graph // FreePort δ p} :=
  if i.val = 0 then ⟨⟨(0 : Fin 3), 1⟩, firstFreePort⟩
  else ⟨⟨(1 : Fin 3), 1⟩, secondFreePort⟩

/-- Reification of the first actualised free ray under the explicit
whole-diagram principal unifier agrees LITERALLY with the first
source-grammar ray of the independent MLL reduct. ScopeCode 0,0
encodes to the original source X=0, so no output alpha quotient
or arbitrary variable-identification certificate is needed. -/
theorem explicitActualisationFirstSource :
    (explicitPrincipalSolution.actualisation
      ⟨firstWitness.port, firstWitness.free⟩).toSource
        (ScopeCode.forFin 3) =
      reductStar.toSource.2 (0 : Fin 2) := by
  rw [actualisationFirst]
  rfl

/-- The second free-ray actualisation has the SAME original source
root variable X=0 after reification by the shared principal MGU. -/
theorem explicitActualisationSecondSource :
    (explicitPrincipalSolution.actualisation
      ⟨secondWitness.port, secondWitness.free⟩).toSource
        (ScopeCode.forFin 3) =
      reductStar.toSource.2 (1 : Fin 2) := by
  rw [actualisationSecond]
  rfl

/-- The independently indexed FULL actualisation is pointwise equal
to the independently translated one-star reduct's source ray family,
including both positions and signed colours. -/
theorem explicitOutputRay_eq_reduct (i : Fin 2) :
    (explicitPrincipalSolution.actualisation (outputPort i)).toSource
        (ScopeCode.forFin 3) =
      reductStar.toSource.2 i := by
  have h : i = 0 ∨ i = 1 := by
    have hb := i.isLt
    change i.val < 2 at hb
    by_cases h0 : i.val = 0
    · exact Or.inl (Fin.ext h0)
    · exact Or.inr (Fin.ext (by omega))
  rcases h with rfl | rfl
  · have heq : outputPort (0 : Fin 2) =
        ⟨firstWitness.port, firstWitness.free⟩ := by
      apply Subtype.ext
      rfl
    rw [heq]
    exact explicitActualisationFirstSource
  · have heq : outputPort (1 : Fin 2) =
        ⟨secondWitness.port, secondWitness.free⟩ := by
      apply Subtype.ext
      rfl
    rw [heq]
    exact explicitActualisationSecondSource

/-- An actual source-typed RawStar constructed by:
(1) the exact FreePort census,
(2) the explicit PRINCIPAL whole-problem solution,
(3) the source definition of actualisation, and
(4) the verified occurrence-local-to-source variable coding.

This is the raw output STAR of the chosen saturated diagram's
actualisation. It is NOT yet a theorem that the paper's execution
selects precisely this diagram or emits it with multiplicity one. -/
noncomputable def explicitActualisationStar :
    RawStar computationalSignature :=
  ⟨2, fun i => (explicitPrincipalSolution.actualisation
    (outputPort i)).toSource (ScopeCode.forFin 3)⟩

/-- A literal, occurrence-indexed SOURCE-STAR correspondence for the
independently verified atomic MLL reduction, no MGU-existence premise
and no quotient by term values. The source computation is performed by
the actual principal-solution actualisation definition rather than
declaring the reduct to be the output.

Full stellar execution-output correspondence across all selected
diagrams and witness multiplicity are deliberately not inferred. -/
theorem explicitActualisationStar_eq_independentReduct :
    explicitActualisationStar = reductStar.toSource := by
  change
    (⟨2, fun i : Fin 2 =>
      (explicitPrincipalSolution.actualisation
        (outputPort i)).toSource (ScopeCode.forFin 3)⟩ :
        RawStar computationalSignature) =
    (⟨2, reductStar.toSource.2⟩ :
        RawStar computationalSignature)
  apply congrArg (Sigma.mk 2)
  funext i
  exact explicitOutputRay_eq_reduct i

/-- Principal representatives need not be literally identical.
Nevertheless, ALL TWO residual occurrences of an arbitrary principal
solution and those of the explicitly constructed one are mutual
instances through ONE common scoped substitution in each direction.
No separate per-ray post-substitutions or arbitrary reorderings
are allowed. This is stronger than a collection of pointwise
existential observations, and is exactly the source's invariant
principal-actualisation comparison. -/
theorem anyPrincipalOutputMutualInstances (u : δ.PrincipalProblemSolution) :
    (∃ θ : Fin 3 → Nat → ScopedTerm computationalSignature (Fin 3),
      ∀ i : Fin 2,
        ScopedTerm.subst θ
          (explicitPrincipalSolution.actualisation (outputPort i)) =
        u.actualisation (outputPort i)) ∧
    (∃ θ : Fin 3 → Nat → ScopedTerm computationalSignature (Fin 3),
      ∀ i : Fin 2,
        ScopedTerm.subst θ (u.actualisation (outputPort i)) =
        explicitPrincipalSolution.actualisation (outputPort i)) := by
  obtain ⟨⟨θ, hθ⟩, ⟨η, hη⟩⟩ :=
    explicitPrincipalSolution.actualisations_mutual_instances u
  exact ⟨⟨θ, fun i => hθ (outputPort i)⟩,
    ⟨η, fun i => hη (outputPort i)⟩⟩

/-- Explicit one-occurrence SOURCE-CONSTELLATION candidate obtained
by putting the fully checked two-ray principal-actualisation star
at the usual reduct occurrence index 0, not by inserting the
independently translated reduct as an arbitrary definition. -/
noncomputable def explicitActualisationConstellation :
    RawConstellation computationalSignature :=
  fun k => if k = 0 then some explicitActualisationStar else none

/-- Exact equality between the canonically indexed candidate
actualisation constellation and the independent MLL reduct's
computational constellation. Both sides retain star occurrence
multiplicity at the level of this constructed candidate.

This is NOT equality with the complete stellar Ex output, which
may enumerate additional selected diagrams/witnesses. -/
theorem explicitActualisationConstellation_eq_reduced :
    explicitActualisationConstellation = Φreduced := by
  funext k
  by_cases h : k = 0
  · subst k
    simp only [explicitActualisationConstellation, Φreduced,
      sourceComputationalConstellation, List.getElem?_cons_zero,
      ite_true]
    exact congrArg some explicitActualisationStar_eq_independentReduct
  · simp [explicitActualisationConstellation, Φreduced,
      sourceComputationalConstellation, h]

/-- Under the explicit mathematical single-equation MGU existence
contract, one principal source solution handles BOTH witnessed free
rays simultaneously (not unrelated substitutions per residual). -/
theorem witnessedPrincipalResiduals
    (hMGU : ScopedEquation.SingleEquationMGUExists
      computationalSignature (Fin 3)) :
    ∃ u : δ.PrincipalProblemSolution,
      u.actualisation ⟨firstWitness.port, firstWitness.free⟩ =
        ScopedTerm.subst u.substitution
          (ScopedTerm.fromTerm (0 : Fin 3)
            (reductStar.toSource.2 (0 : Fin 2))) ∧
      u.actualisation ⟨secondWitness.port, secondWitness.free⟩ =
        ScopedTerm.subst u.substitution
          (ScopedTerm.fromTerm (1 : Fin 3)
            (reductStar.toSource.2 (1 : Fin 2))) := by
  obtain ⟨u⟩ := principalProblemSolution hMGU
  exact ⟨u, actualisationFirst u, actualisationSecond u⟩

/-- A NEGATIVE control: the same correct, connected source diagram
cannot be maximal under the unrestricted/permissive structural
extension semantics. Any source diagram with an edge admits an
extension by a fresh copy of the target star. Thus a theorem
identifying permissive structural saturation with the required
execution selection would fail even on this VALID atomic MLL net.
This says nothing against saturation in the ray-injective fragment. -/
theorem notPermissivelySaturated :
    ¬ StructurallySaturated (sourceDiagramOf δ) :=
  not_structurallySaturated_of_edge δ (0 : Fin 2)

/-- This independently switching-correct MLL atomic cut is source-correct
and saturated under ray-injective extension, but not under unrestricted
structural extension. This does not assert execution result equality. -/
theorem independentAtomicCutSaturationSeparation :
    Examples.axiomCut.CorrectMLL = true ∧
    δ.correct2022 ∧
    RayInjectiveSaturated restrictedDiagram ∧
    ¬ StructurallySaturated (sourceDiagramOf δ) := by
  exact ⟨correctMLL, correct2022,
    restrictedSaturated, notPermissivelySaturated⟩

/-- Precisely what the valid atomic MLL redex establishes about
source execution *interfaces*, prior to selecting a saturated
execution diagram: dual edges are jointly correct and ray-injective,
the two surviving axiom ports are genuinely free, and the same
two-edge diagram is NOT maximal in the unrestricted permissive class.

This keeps the 2022 permissive and the 2020/thesis ray-injective
selection contracts apart. There is no claim of a full execution
normal-form equality or exhaustive residual census here. -/
theorem atomicCutSourceBoundary :
    δ.correct2022 ∧ DiagramRayInjective δ ∧
    FreePort δ (⟨(0 : Fin 3), 1⟩ : RayPort graph) ∧
    FreePort δ (⟨(1 : Fin 3), 1⟩ : RayPort graph) ∧
    ¬ StructurallySaturated (sourceDiagramOf δ) := by
  exact ⟨correct2022, rayInjective, firstFreePort,
    secondFreePort, notPermissivelySaturated⟩

/-- One source-separated, checked atomic C2 calibration: the redex is
switching-correct MLL, admits a genuine independent cut step, has the
exact reified computational input and output, and supplies a connected,
jointly solvable source diagram whose two unused axiom rays equal the
two raw rays of the translated reduct.

This conjunction is NOT an execution theorem: principality, diagram
saturation, fusion/actualisation, multiplicity and witness equality
remain separate proof obligations. -/
theorem independentAtomicCutSourceGate :
    Examples.axiomCut.CorrectMLL = true ∧
    CutStep Examples.axiomCut Examples.axiomCutReduced ∧
    Examples.axiomCut.sourceComputational? = some Φ ∧
    δ.correct2022 ∧
    Examples.axiomCutReduced.sourceComputational? = some Φreduced ∧
    plus0.toSource.2 (1 : Fin 2) = reductStar.toSource.2 (0 : Fin 2) ∧
    plus1.toSource.2 (1 : Fin 2) = reductStar.toSource.2 (1 : Fin 2) := by
  exact ⟨correctMLL, cutStep, originalSource, correct2022,
    reducedSource, firstResidualRay, secondResidualRay⟩

end TranscendentalSyntax.IndependentMLL.ValidAtomicCutDiagram
