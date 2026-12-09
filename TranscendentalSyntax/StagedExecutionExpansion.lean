import TranscendentalSyntax.BlockExpansion
import TranscendentalSyntax.ExecutionSplitting
import TranscendentalSyntax.ExecutionUnion
import TranscendentalSyntax.StagedExecution

/-!
# Expanding a staged diagram

A diagram over the staged constellation `Ψ′ ⊎ Ex(Ψ)` (`StagedExecution`) expands into one over
the union `Ψ′ ⊎ Ψ`: each star of `Ex(Ψ)` is replaced by the representative of its class, each
star of `Ψ′` stays, and each edge is attached at the corresponding free ports (agent CMP's note on
#58, record 7523996610, §1.2, as corrected by records 7524947836 and 7525354140). This module
proves the expansion lift, `StagedExpansionLift`, from (L1) and (L2) alone
(`stagedExpansionLift_holds`):
- **Expanding along blocks**, for any constellations `R` and `Φ`, is in `BlockExpansion`, moved
  there by #58 record 7540818610: a ray-injective diagram `Δ` over `R` with a block for each star
  (`StarBlock`) glues into a diagram over `Φ` (`BlockExpansion.expanded`) that is ray-injective,
  correct when `Δ` is, saturated when `Δ` is and the blocks' linkable free ports come from
  linkable rays of their stars, and that keeps the entry
  (`BlockExpansion.rayInjectiveExecution_expanded`).
- **The staged blocks** (`stagedBlock`). A star of `Ψ′`, at an even index, keeps the one-vertex
  diagram on it (`StagedExpansion.evenBlock`). A star of `Ex(Ψ)`, at an odd index, gets the
  representative of its class (`StagedExpansion.oddBlock`, `StagedExpansion.oddBlock_diagram`):
  the class's aligned presentation, moved to the odd indices of the union
  (`StagedExpansion.classMap`), attached through `execPort`
  (`StagedExpansion.oddBlock_port_forward_val`) and renamed by `execVariant`. The saturation
  condition holds by (L1) at the blocks of stars of `Ex(Ψ)`, whose classes are saturated in `Ψ`,
  and by (L2) at the stars of `Ψ′` (`stagedBlock_linkable`).
- **The staged expansion** (`stagedExpansion`) is ray-injective and correct with no hypothesis
  (`stagedExpansion_rayInjective`, `stagedExpansion_correct`), saturated under (L1) and (L2)
  (`stagedExpansion_saturated`), and keeps the entry with no hypothesis
  (`rayInjectiveExecution_stagedExpansion`).
- **Its blocks can be recovered.** No edge of a diagram over `Ψ′ ⊎ Ex(Ψ)` joins two stars of
  `Ex(Ψ)` (`StagedExpansion.dependencyEdge_even`, by `rayInjectiveExecutionRaw_no_dependencyEdge`),
  so no link of the expansion joins two stars of `Ψ` (`stagedExpansion_not_innerEdge_linkEdge`),
  while every edge of a block does (`stagedExpansion_innerEdge_embedEdge`). So the blocks are
  exactly the components of the expansion's edges between stars of `Ψ` (`StagedExpansion.InnerEdge`,
  `stagedExpansion_innerWalk_iff`, `stagedExpansion_component_eq_iff`).
- **The lift.** The expansion of a class's presentation on the raw constellation
  (`RayInjectiveCorrectSaturatedDiagram.onRaw`) is a correct saturated class over the union
  (`stagedExpansionClass`) with the class's entry (`rayInjectiveExecution_stagedExpansionClass`).
  That gives the lift under (L1) and (L2) (`stagedExpansionLift_of_conditions`), and so the target
  (`stagedExpansionLift_holds`).

**Interface for the later steps.** Two later steps of the plan for Theorem A1 build on this
module: M6, the round trip with the contraction and the surjection, and M7, the expansion on
isomorphism classes. The docstrings of the declarations they use say so (the `StarBlock` and
`BlockExpansion` declarations are now in `BlockExpansion`):
- the correspondence of `Δ`'s vertices with the expansion's blocks: `BlockExpansion.gluing_part`,
  `GluingData.embed` and `Gluing.vertexPart`, with the links at the blocks' free ports
  (`BlockExpansion.linkEnd_eq`, `BlockExpansion.linkEnd_of_port`);
- the correspondence of a star's rays with its block's free ports: `StarBlock.port`, through
  `execPort` for a star of `Ex(Ψ)` (`StagedExpansion.oddBlock_port_forward_val`), and of `Δ`'s free
  ports with the expansion's (`BlockExpansion.freePorts`, `BlockExpansion.blockPort`);
- the representative of each class, named once (`StagedExpansion.classMap`), and the blocks as the
  components of the edges between stars of `Ψ` (`stagedExpansion_component_eq_iff`);
- the entry (`BlockExpansion.rayInjectiveExecution_expanded`,
  `rayInjectiveExecution_stagedExpansion`) and the expansion of a class (`stagedExpansionClass`).

**Not claimed.** That isomorphic diagrams over `Ψ′ ⊎ Ex(Ψ)` have isomorphic expansions (M7); that
the expansion on classes is onto, or inverse to the contraction (M6, which needs (Sep)); that it
is injective when the blocks have only trivial automorphisms; anything about multiplicities.

**Choices.**
- Blocks are data (`StarBlock`, in `BlockExpansion`). The staged block at a vertex depends only
  on the vertex's occurrence.
- The representative of a class is its aligned presentation
  (`RayInjectiveCorrectSaturatedDiagram.aligned`, built from the library's one chosen presentation
  of each class), named once, moved into the union, as `StagedExpansion.classMap`. No use site
  chooses again.
- A star of `Ψ′` gets the one-vertex diagram on it, renamed by the identity.
- On classes, the expansion takes the class's presentation on the raw constellation
  (`RayInjectiveCorrectSaturatedDiagram.onRaw`), one for each class.
- An edge between two stars of `Ψ` is read off the parity of its ends' labels
  (`StagedExpansion.InnerEdge`), as `RawConstellation.disjointUnion` puts `Ψ` at the odd indices.
- Each lemma takes only the hypotheses it uses. Objectivity and `OpClosed S`, which
  `StagedExpansionLift` carries, are used nowhere.

**`Classical.choice`.** Every declaration depends on it except `IndexBijection.finCast`,
`RawStar.ray_cast` and `StagedExpansion.InnerEdge`. It enters through the library's notions the
declarations mention: `presentedDiagramOver`, the ray at a free port (`DiagramOver.freeRay`), the
classes and their presentations, the execution, and the expansion along blocks, whose own uses
(`BlockExpansion.portPosition`, `BlockExpansion.expansion_output_instance`) moved with it to
`BlockExpansion`. The representative of a class, and the identification of a star of `Ex(Ψ)`
with it, come from the library's choices (`RayInjectiveCorrectSaturatedDiagram.aligned`,
`execClass`, `execVariant`, `execPort`).

Scope: the ray-injective reconstruction of ES2022's execution (Def 2.27), with ES2022's
correctness and saturation as maximality (`rayInjectiveSaturated_iff_freePort_not_linkable`),
under `hMGU`. The union is #174's `RawConstellation.disjointUnion`, with `Ψ′` at the even indices
and `Ψ` at the odd ones, and entries are α-classes of stars up to reindexing. The results are
original, not a source's claim (#58 record 7523996610).
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature}

/-! ## Helpers -/

/-- **The positions of two stars with as many rays**, matched by `Fin.cast`. -/
def IndexBijection.finCast {n m : Nat} (h : n = m) : IndexBijection (Fin n) (Fin m) where
  forward := Fin.cast h
  backward := Fin.cast h.symm
  leftInv _ := rfl
  rightInv _ := rfl

/-- **Equal stars have equal rays at matched positions.** -/
theorem RawStar.ray_cast {s t : RawStar σ} (h : s = t) (k : Fin s.1) :
    t.2 (Fin.cast (congrArg Sigma.fst h) k) = s.2 k := by
  subst h
  rfl

/-! ## The blocks of the staged constellation -/

namespace StagedExpansion

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
  {Ψ Ψ' : RawConstellation σ} {S : Bool → Nat → Prop}

/-- At an even index, the union `Ψ′ ⊎ Ψ` and the staged constellation `Ψ′ ⊎ Ex(Ψ)` both have
the star of `Ψ′`. -/
theorem union_eq_staged_of_even {k : Nat} (h : k % 2 = 0) :
    Ψ'.disjointUnion Ψ k = Ψ'.disjointUnion (rayInjectiveExecutionRaw hMGU Ψ S) k :=
  (RawConstellation.disjointUnion_of_even Ψ' Ψ h).trans
    (RawConstellation.disjointUnion_of_even Ψ' _ h).symm

/-- The union's occurrence at an even occurrence of the staged constellation: the same
index. -/
def unionOcc (o : (Ψ'.disjointUnion (rayInjectiveExecutionRaw hMGU Ψ S)).Occurrence)
    (h : o.val % 2 = 0) : (Ψ'.disjointUnion Ψ).Occurrence :=
  ⟨o.val, (congrArg Option.isSome (union_eq_staged_of_even hMGU h)).trans o.property⟩

theorem unionOcc_starAt (o : (Ψ'.disjointUnion (rayInjectiveExecutionRaw hMGU Ψ S)).Occurrence)
    (h : o.val % 2 = 0) :
    (Ψ'.disjointUnion Ψ).starAt (unionOcc hMGU o h) =
      (Ψ'.disjointUnion (rayInjectiveExecutionRaw hMGU Ψ S)).starAt o :=
  Option.get_of_eq_some _
    ((union_eq_staged_of_even hMGU h).trans (Option.some_get o.property).symm)

/-- The occurrence of `Ex(Ψ)` at an odd occurrence of the staged constellation: half the
index. -/
def execOcc (o : (Ψ'.disjointUnion (rayInjectiveExecutionRaw hMGU Ψ S)).Occurrence)
    (h : o.val % 2 = 1) : (rayInjectiveExecutionRaw hMGU Ψ S).Occurrence :=
  ⟨o.val / 2,
    (congrArg Option.isSome (RawConstellation.disjointUnion_of_odd Ψ' _ h)).symm.trans o.property⟩

theorem execOcc_starAt (o : (Ψ'.disjointUnion (rayInjectiveExecutionRaw hMGU Ψ S)).Occurrence)
    (h : o.val % 2 = 1) :
    (rayInjectiveExecutionRaw hMGU Ψ S).starAt (execOcc hMGU o h) =
      (Ψ'.disjointUnion (rayInjectiveExecutionRaw hMGU Ψ S)).starAt o :=
  Option.get_of_eq_some _
    ((RawConstellation.disjointUnion_of_odd Ψ' _ h).symm.trans (Option.some_get o.property).symm)

/-- **The block of a star of `Ψ′`**: the one-vertex diagram on the same star of the union,
with no equation to solve, its positions as free ports, and no renaming. -/
noncomputable def evenBlock
    (o : (Ψ'.disjointUnion (rayInjectiveExecutionRaw hMGU Ψ S)).Occurrence) (h : o.val % 2 = 0) :
    StarBlock (Ψ'.disjointUnion Ψ) S
      ((Ψ'.disjointUnion (rayInjectiveExecutionRaw hMGU Ψ S)).starAt o) where
  diagram := PresentedDiagram.single S (unionOcc hMGU o h)
  rayInjective := DiagramOver.single_rayInjective _
  solution := DiagramOver.PrincipalProblemSolution.ofNoEdges _ rfl
  port := (IndexBijection.finCast (congrArg Sigma.fst (unionOcc_starAt hMGU o h)).symm).trans
    (PresentedDiagram.singleFreePorts S (unionOcc hMGU o h))
  permutation := VariablePermutation.identity
  value k := by
    let D := presentedDiagramOver (PresentedDiagram.single S (unionOcc hMGU o h))
    let q := (PresentedDiagram.singleFreePorts S (unionOcc hMGU o h)).forward
      (Fin.cast (congrArg Sigma.fst (unionOcc_starAt hMGU o h)).symm k)
    have hray : D.freeRayTerm q = ScopedTerm.fromTerm q.val.vertex
        ((Ψ'.disjointUnion (rayInjectiveExecutionRaw hMGU Ψ S)).starAt o |>.2 k) :=
      DiagramOver.freeRayTerm_witness (δ := D)
        ⟨q.val, ((Ψ'.disjointUnion (rayInjectiveExecutionRaw hMGU Ψ S)).rayAt o k).relabel
          (union_eq_staged_of_even hMGU h), rfl, q.property⟩
    show Term.rename id ((Ψ'.disjointUnion (rayInjectiveExecutionRaw hMGU Ψ S)).starAt o |>.2 k) =
      ScopedTerm.toSource (ScopeCode.forFin _)
        ((DiagramOver.PrincipalProblemSolution.ofNoEdges D rfl).actualisation q)
    refine Eq.trans ?_ (congrArg (ScopedTerm.toSource (ScopeCode.forFin _))
      ((DiagramOver.PrincipalProblemSolution.ofNoEdges_actualisation D rfl q).trans hray)).symm
    refine Eq.trans ?_ (ScopedTerm.toSource_fromTerm _ _ _).symm
    exact congrArg (fun f => Term.rename f _) (funext fun x => by
      show x = 1 * x + 0
      omega)

variable (Ψ') in
/-- **The representative of a class of `Ψ`, moved into the union** (M7's interface): the
class's aligned presentation (`RayInjectiveCorrectSaturatedDiagram.alignedDiagram`, one for
each class, chosen once by `RayInjectiveCorrectSaturatedDiagram.chosenPresentation`), with each
label `i` moved to `2i + 1`, where `Ψ′ ⊎ Ψ` has the same star. As a diagram it is
`(d.alignedDiagram hMGU).inr Ψ'` (`classMap_diagram`). -/
noncomputable def classMap (d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Ψ) S) :
    (d.alignedDiagram hMGU).PortMap (Ψ'.disjointUnion Ψ) S :=
  (d.alignedDiagram hMGU).relabelMap (fun i => 2 * i + 1)
    fun _ => RawConstellation.disjointUnion_odd Ψ' Ψ _

theorem classMap_diagram (d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Ψ) S) :
    (classMap hMGU Ψ' d).diagram = (d.alignedDiagram hMGU).inr Ψ' :=
  rfl

/-- Moving the representative keeps its equations. -/
theorem classMap_sameSolutions (d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Ψ) S) :
    (classMap hMGU Ψ' d).SameSolutions :=
  fun _ _ => Iff.rfl

variable (Ψ') in
/-- The principal solution of the moved representative: the representative's. -/
noncomputable def classSolution (d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Ψ) S) :
    (presentedDiagramOver (classMap hMGU Ψ' d).diagram).PrincipalProblemSolution :=
  (classMap hMGU Ψ' d).principalProblemSolution (classMap_sameSolutions hMGU d)
    (d.aligned hMGU).solution

/-- **The moved representative has the representative's output** at each free port. -/
theorem classSolution_actualisation (d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Ψ) S)
    (q : {p // FreePort (d.aligned hMGU).diagram p}) :
    (classSolution hMGU Ψ' d).actualisation
        ((classMap hMGU Ψ' d).freePortBijection.symm.forward q) =
      (d.aligned hMGU).output q :=
  congrArg (ScopedTerm.subst (d.aligned hMGU).solution.substitution)
    (PresentedDiagram.relabelMap_freeRayTerm _ _ _ q.val q.property _)

/-- **The block of a star of `Ex(Ψ)`** (M7's interface): the representative of its class,
moved into the union (`classMap`), with its principal solution, attached through the
identification of the star's positions with the representative's free ports (`execPort`), and
renamed by the variant of the star (`execVariant`). -/
noncomputable def oddBlock
    (o : (Ψ'.disjointUnion (rayInjectiveExecutionRaw hMGU Ψ S)).Occurrence) (h : o.val % 2 = 1) :
    StarBlock (Ψ'.disjointUnion Ψ) S
      ((Ψ'.disjointUnion (rayInjectiveExecutionRaw hMGU Ψ S)).starAt o) where
  diagram := (classMap hMGU Ψ' (execClass hMGU (execOcc hMGU o h))).diagram
  rayInjective := (classMap hMGU Ψ' _).rayInjective_iff.mpr
    ((execClass hMGU (execOcc hMGU o h)).aligned_rayInjective hMGU)
  solution := classSolution hMGU Ψ' (execClass hMGU (execOcc hMGU o h))
  port := (IndexBijection.finCast (congrArg Sigma.fst (execOcc_starAt hMGU o h)).symm).trans
    ((execPort hMGU (execOcc hMGU o h)).trans (classMap hMGU Ψ' _).freePortBijection.symm)
  permutation := (execVariant hMGU (execOcc hMGU o h)).permutation
  value k := by
    rw [← RawStar.ray_cast (execOcc_starAt hMGU o h).symm k, execPort_value]
    exact congrArg (ScopedTerm.toSource (ScopeCode.forFin _))
      (classSolution_actualisation hMGU _ _).symm

/-- **The block of a star of `Ex(Ψ)` attaches the representative through `execPort`** (M7's
interface): the free port for a position of the star is the representative's free port that
`execPort` gives, moved into the union. -/
theorem oddBlock_port_forward_val
    (o : (Ψ'.disjointUnion (rayInjectiveExecutionRaw hMGU Ψ S)).Occurrence) (h : o.val % 2 = 1)
    (k : Fin ((Ψ'.disjointUnion (rayInjectiveExecutionRaw hMGU Ψ S)).starAt o).1) :
    ((oddBlock hMGU o h).port.forward k).val =
      ((execPort hMGU (execOcc hMGU o h)).forward
        (Fin.cast (congrArg Sigma.fst (execOcc_starAt hMGU o h)).symm k)).val :=
  rfl

/-- **The block of a star of `Ex(Ψ)` is the representative of its class** (M7's interface),
moved into the union: the class is the one at the star's occurrence of `Ex(Ψ)`
(`execClass`). -/
theorem oddBlock_diagram
    (o : (Ψ'.disjointUnion (rayInjectiveExecutionRaw hMGU Ψ S)).Occurrence) (h : o.val % 2 = 1) :
    (oddBlock hMGU o h).diagram =
      (classMap hMGU Ψ' (execClass hMGU (execOcc hMGU o h))).diagram :=
  rfl

/-! ### Linkable rays of the blocks -/

/-- **A ray of `Ψ′` linkable in the union is linkable in the staged constellation**, under
(L2): a partner in `Ψ′` stays; a partner in `Ψ` gives one in `Ex(Ψ)` when the ray has none in
`Ψ′`. -/
theorem rayLinkableAt_staged_of_even (hL2 : Ψ.PartnersSurvive hMGU Ψ' S) {k pos : Nat}
    (hk : k % 2 = 0) (hl : (Ψ'.disjointUnion Ψ).RayLinkableAt S k pos) :
    (Ψ'.disjointUnion (rayInjectiveExecutionRaw hMGU Ψ S)).RayLinkableAt S k pos := by
  obtain ⟨r, hr, k', s, hd⟩ := hl
  let r' : IndexedRay (Ψ'.disjointUnion (rayInjectiveExecutionRaw hMGU Ψ S)) k :=
    r.relabel (union_eq_staged_of_even hMGU hk).symm
  rcases Nat.mod_two_eq_zero_or_one k' with hk' | hk'
  · exact ⟨r', hr, k', s.relabel (union_eq_staged_of_even hMGU hk').symm, hd⟩
  · let r0 : IndexedRay Ψ' (k / 2) :=
      r.relabel (RawConstellation.disjointUnion_of_even Ψ' Ψ hk).symm
    by_cases hpart : ∃ (j : Nat) (t : IndexedRay Ψ' j), Dual S r0.value t.value
    · obtain ⟨j, t, ht⟩ := hpart
      exact ⟨r', hr, 2 * j, t.relabel (RawConstellation.disjointUnion_even Ψ' _ j), ht⟩
    · obtain ⟨j, e, he⟩ := hL2 r0 (fun t ht => hpart ⟨_, t, ht⟩)
        ⟨k' / 2, s.relabel (RawConstellation.disjointUnion_of_odd Ψ' Ψ hk').symm, hd⟩
      exact ⟨r', hr, 2 * j + 1, e.relabel (RawConstellation.disjointUnion_odd Ψ' _ j), he⟩

/-- **The block of a star of `Ψ′` meets the saturation condition** of
`BlockExpansion.expanded_saturated`, under (L2). -/
theorem evenBlock_linkable (hL2 : Ψ.PartnersSurvive hMGU Ψ' S)
    (o : (Ψ'.disjointUnion (rayInjectiveExecutionRaw hMGU Ψ S)).Occurrence) (h : o.val % 2 = 0)
    (q : {p // FreePort (presentedDiagramOver (evenBlock hMGU o h).diagram) p}) :
    (Ψ'.disjointUnion Ψ).RayLinkableAt S
        ((evenBlock hMGU o h).diagram.presentation.map.vertex q.val.vertex) q.val.position →
      (Ψ'.disjointUnion (rayInjectiveExecutionRaw hMGU Ψ S)).RayLinkableAt S o.val
        ((evenBlock hMGU o h).port.backward q).val :=
  rayLinkableAt_staged_of_even hMGU hL2 (k := o.val) (pos := q.val.position) h

/-- **The block of a star of `Ex(Ψ)` meets the saturation condition**, under (L1): a partner
in `Ψ` of the ray at a free port of the representative would extend its class, against
saturation; a partner in `Ψ′` gives, by (L1), a partner of the output there, which is the
star's ray, renamed (`execPort_value`, `dual_rename_iff`). -/
theorem oddBlock_linkable (hL1 : Ψ.ExposedLinkable Ψ' S)
    (o : (Ψ'.disjointUnion (rayInjectiveExecutionRaw hMGU Ψ S)).Occurrence) (h : o.val % 2 = 1)
    (q : {p // FreePort (presentedDiagramOver (oddBlock hMGU o h).diagram) p}) :
    (Ψ'.disjointUnion Ψ).RayLinkableAt S
        ((oddBlock hMGU o h).diagram.presentation.map.vertex q.val.vertex) q.val.position →
      (Ψ'.disjointUnion (rayInjectiveExecutionRaw hMGU Ψ S)).RayLinkableAt S o.val
        ((oddBlock hMGU o h).port.backward q).val := by
  rintro ⟨r, hr, k', s, hd⟩
  let oe := execOcc hMGU o h
  let d := execClass hMGU oe
  let P := d.aligned hMGU
  let q' : {p // FreePort P.diagram p} := (classMap hMGU Ψ' d).freePortBijection.forward q
  let r0 : IndexedRay P.diagram.raw (P.diagram.diagram.presentation.map.vertex q'.val.vertex) :=
    r.relabel (RawConstellation.disjointUnion_odd Ψ' Ψ _).symm
  rcases Nat.mod_two_eq_zero_or_one k' with hk' | hk'
  · let t : IndexedRay Ψ' (k' / 2) :=
      s.relabel (RawConstellation.disjointUnion_of_even Ψ' Ψ hk').symm
    obtain ⟨j, t', ht'⟩ := hL1 P q' r0 hr ⟨_, t, hd⟩
    let k0 := (execPort hMGU oe).backward q'
    have hout : (P.output q').toSource (ScopeCode.forFin _) =
        Term.rename (execVariant hMGU oe).permutation.forward
          (((rayInjectiveExecutionRaw hMGU Ψ S).starAt oe).2 k0) := by
      rw [execPort_value, (execPort hMGU oe).rightInv]
    rw [hout] at ht'
    have hdual : Dual S (((rayInjectiveExecutionRaw hMGU Ψ S).starAt oe).2 k0) t'.value := by
      have h' := (dual_rename_iff S (((rayInjectiveExecutionRaw hMGU Ψ S).starAt oe).2 k0)
        t'.value (execVariant hMGU oe).permutation VariablePermutation.identity).mp
      rw [show Term.rename VariablePermutation.identity.forward t'.value = t'.value from
        Term.rename_id _] at h'
      exact h' ht'
    refine ⟨(Ψ'.disjointUnion (rayInjectiveExecutionRaw hMGU Ψ S)).rayAt o
      ((oddBlock hMGU o h).port.backward q), rfl, 2 * j,
      t'.relabel (RawConstellation.disjointUnion_even Ψ' _ j), ?_⟩
    show Dual S (((Ψ'.disjointUnion (rayInjectiveExecutionRaw hMGU Ψ S)).starAt o).2
      (Fin.cast (congrArg Sigma.fst (execOcc_starAt hMGU o h)) k0)) t'.value
    rw [RawStar.ray_cast (execOcc_starAt hMGU o h) k0]
    exact hdual
  · exact absurd ((PresentedDiagram.linkable_iff (d.alignedDiagram hMGU) q'.val).mpr
      ⟨r0, hr, _, s.relabel (RawConstellation.disjointUnion_of_odd Ψ' Ψ hk').symm, hd⟩)
      ((rayInjectiveSaturated_iff_freePort_not_linkable P.diagram
        (d.aligned_rayInjective hMGU)).mp (d.aligned_saturated hMGU) q'.val q'.property)

/-! ### Edges of the two sides -/

/-- **No dependency edge joins two stars of `Ex(Ψ)`** (M7's interface): two rays of `Ex(Ψ)`
are never dual (`rayInjectiveExecutionRaw_no_dependencyEdge`). So each edge of a diagram over
`Ψ′ ⊎ Ex(Ψ)` has an end at a star of `Ψ′`, an even index. -/
theorem dependencyEdge_even
    (d : DependencyEdge (Ψ'.disjointUnion (rayInjectiveExecutionRaw hMGU Ψ S)) S) :
    d.source % 2 = 0 ∨ d.target % 2 = 0 := by
  rcases Nat.mod_two_eq_zero_or_one d.source with hs | hs
  · exact Or.inl hs
  rcases Nat.mod_two_eq_zero_or_one d.target with ht | ht
  · exact Or.inr ht
  exact (rayInjectiveExecutionRaw_no_dependencyEdge hMGU Ψ S
    { source := d.source / 2
      target := d.target / 2
      left := d.left.relabel (RawConstellation.disjointUnion_of_odd Ψ' _ hs).symm
      right := d.right.relabel (RawConstellation.disjointUnion_of_odd Ψ' _ ht).symm
      dual := d.dual }).elim

variable (Ψ Ψ' S) in
/-- **An edge between two stars of `Ψ`** in a diagram over `Ψ′ ⊎ Ψ` (M7's interface): both its
ends have odd labels. The blocks of a diagram over the union are the components of these edges
(`StagedExecution`). -/
def InnerEdge (D : PresentedDiagram (Ψ'.disjointUnion Ψ) S)
    (e : Fin D.presentation.graph.edgeCount) : Prop :=
  D.presentation.map.vertex (D.presentation.graph.source e) % 2 = 1 ∧
    D.presentation.map.vertex (D.presentation.graph.target e) % 2 = 1

end StagedExpansion

open StagedExpansion

/-! ## The staged blocks -/

section StagedBlocks

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
  {Ψ Ψ' : RawConstellation σ} {S : Bool → Nat → Prop}

/-- **The block of a star of the staged constellation** (M6's and M7's interface): at an even
occurrence, a star of `Ψ′`, the one-vertex diagram on it (`StagedExpansion.evenBlock`); at an
odd one, a star of `Ex(Ψ)`, the representative of its class (`StagedExpansion.oddBlock`). It
depends on the occurrence only, so isomorphic diagrams get the same blocks at corresponding
vertices. -/
noncomputable def stagedBlock
    (o : (Ψ'.disjointUnion (rayInjectiveExecutionRaw hMGU Ψ S)).Occurrence) :
    StarBlock (Ψ'.disjointUnion Ψ) S
      ((Ψ'.disjointUnion (rayInjectiveExecutionRaw hMGU Ψ S)).starAt o) :=
  if h : o.val % 2 = 0 then evenBlock hMGU o h else oddBlock hMGU o (by omega)

theorem stagedBlock_even
    (o : (Ψ'.disjointUnion (rayInjectiveExecutionRaw hMGU Ψ S)).Occurrence) (h : o.val % 2 = 0) :
    stagedBlock hMGU o = evenBlock hMGU o h := by
  unfold stagedBlock
  exact dite_eq_left h

theorem stagedBlock_odd
    (o : (Ψ'.disjointUnion (rayInjectiveExecutionRaw hMGU Ψ S)).Occurrence) (h : o.val % 2 = 1) :
    stagedBlock hMGU o = oddBlock hMGU o h := by
  unfold stagedBlock
  exact dite_eq_right (by omega)

/-- **Every block meets the saturation condition** of `BlockExpansion.expanded_saturated`,
under (L1) and (L2). -/
theorem stagedBlock_linkable (hL1 : Ψ.ExposedLinkable Ψ' S) (hL2 : Ψ.PartnersSurvive hMGU Ψ' S)
    (o : (Ψ'.disjointUnion (rayInjectiveExecutionRaw hMGU Ψ S)).Occurrence)
    (q : {p // FreePort (presentedDiagramOver (stagedBlock hMGU o).diagram) p}) :
    (Ψ'.disjointUnion Ψ).RayLinkableAt S
        ((stagedBlock hMGU o).diagram.presentation.map.vertex q.val.vertex) q.val.position →
      (Ψ'.disjointUnion (rayInjectiveExecutionRaw hMGU Ψ S)).RayLinkableAt S o.val
        ((stagedBlock hMGU o).port.backward q).val := by
  revert q
  rcases Nat.mod_two_eq_zero_or_one o.val with h | h
  · rw [stagedBlock_even hMGU o h]
    exact evenBlock_linkable hMGU hL2 o h
  · rw [stagedBlock_odd hMGU o h]
    exact oddBlock_linkable hMGU hL1 o h

/-- **The labels of a block have the parity of its occurrence.** -/
theorem stagedBlock_label
    (o : (Ψ'.disjointUnion (rayInjectiveExecutionRaw hMGU Ψ S)).Occurrence)
    (a : Fin (stagedBlock hMGU o).diagram.presentation.graph.vertexCount) :
    (stagedBlock hMGU o).diagram.presentation.map.vertex a % 2 = o.val % 2 := by
  revert a
  rcases Nat.mod_two_eq_zero_or_one o.val with h | h
  · rw [stagedBlock_even hMGU o h]
    intro _
    rfl
  · rw [stagedBlock_odd hMGU o h]
    intro _
    show (2 * _ + 1) % 2 = o.val % 2
    omega

/-- **The block of a star of `Ψ′` has no edge.** -/
theorem stagedBlock_edgeCount_even
    (o : (Ψ'.disjointUnion (rayInjectiveExecutionRaw hMGU Ψ S)).Occurrence) (h : o.val % 2 = 0) :
    (stagedBlock hMGU o).diagram.presentation.graph.edgeCount = 0 := by
  rw [stagedBlock_even hMGU o h]
  rfl

end StagedBlocks

/-! ## The staged expansion -/

section StagedExpansion

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
  {Ψ Ψ' : RawConstellation σ} {S : Bool → Nat → Prop}
  (δ : PresentedDiagram (Ψ'.disjointUnion (rayInjectiveExecutionRaw hMGU Ψ S)) S)
  (hi : DiagramRayInjective (presentedDiagramOver δ))

/-- **The staged expansion** (M6's and M7's interface): a ray-injective diagram `Δ` over
`Ψ′ ⊎ Ex(Ψ)`, with each star of `Ex(Ψ)` replaced by the representative of its class and each
star of `Ψ′` kept (`stagedBlock`), and `Δ`'s edges attached at the corresponding free ports
(`BlockExpansion.gluing`). -/
noncomputable def stagedExpansion : PresentedDiagram (Ψ'.disjointUnion Ψ) S :=
  BlockExpansion.expanded (stagedBlock hMGU) δ hi

/-- **It is ray-injective**, with no hypothesis. -/
theorem stagedExpansion_rayInjective :
    DiagramRayInjective (presentedDiagramOver (stagedExpansion hMGU δ hi)) :=
  BlockExpansion.expanded_rayInjective _ δ hi

/-- **It is correct when `Δ` is**, with no hypothesis. -/
theorem stagedExpansion_correct (hc : (presentedDiagramOver δ).correct2022) :
    (presentedDiagramOver (stagedExpansion hMGU δ hi)).correct2022 :=
  BlockExpansion.expanded_correct _ δ hi hc

/-- **It is saturated when `Δ` is**, under (L1) and (L2) only. -/
theorem stagedExpansion_saturated (hL1 : Ψ.ExposedLinkable Ψ' S)
    (hL2 : Ψ.PartnersSurvive hMGU Ψ' S)
    (hsat : RayInjectiveSaturated (⟨sourceDiagramOf (presentedDiagramOver δ), hi⟩ :
      RayInjectiveDiagram (quotientOfRaw (Ψ'.disjointUnion (rayInjectiveExecutionRaw hMGU Ψ S)))
        S)) :
    RayInjectiveSaturated (⟨sourceDiagramOf (presentedDiagramOver (stagedExpansion hMGU δ hi)),
      stagedExpansion_rayInjective hMGU δ hi⟩ :
        RayInjectiveDiagram (quotientOfRaw (Ψ'.disjointUnion Ψ)) S) :=
  BlockExpansion.expanded_saturated _ δ hi hsat (stagedBlock_linkable hMGU hL1 hL2)

/-- **It keeps the entry** (M6's and M7's interface), with no hypothesis: a class that `Δ`
presents and one that its staged expansion presents have the same entry in
`rayInjectiveExecution` (`BlockExpansion.rayInjectiveExecution_expanded`). -/
theorem rayInjectiveExecution_stagedExpansion
    {c : RayInjectiveCorrectSaturatedDiagram
      (quotientOfRaw (Ψ'.disjointUnion (rayInjectiveExecutionRaw hMGU Ψ S))) S}
    (hc : sourceDiagramOf (presentedDiagramOver δ) = c.val.val)
    {c' : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw (Ψ'.disjointUnion Ψ)) S}
    (hc' : sourceDiagramOf (presentedDiagramOver (stagedExpansion hMGU δ hi)) = c'.val.val) :
    rayInjectiveExecution hMGU c' = rayInjectiveExecution hMGU c :=
  BlockExpansion.rayInjectiveExecution_expanded (stagedBlock hMGU) δ hMGU hi hc hc'

/-! ### The blocks can be recovered -/

/-- The parity of a vertex's label in the staged expansion is that of its block's vertex in
`Δ`. -/
theorem stagedExpansion_label_embed (v : Fin δ.presentation.graph.vertexCount)
    (a : Fin (BlockExpansion.partSize (stagedBlock hMGU) δ v)) :
    (stagedExpansion hMGU δ hi).presentation.map.vertex
        ((BlockExpansion.gluing (stagedBlock hMGU) δ hi).embed v a) % 2 =
      δ.presentation.map.vertex v % 2 := by
  have h : (stagedExpansion hMGU δ hi).presentation.map.vertex
      ((BlockExpansion.gluing (stagedBlock hMGU) δ hi).embed v a) =
      (stagedBlock hMGU (BlockExpansion.occ δ v)).diagram.presentation.map.vertex a :=
    (BlockExpansion.gluing (stagedBlock hMGU) δ hi).label_embed v a
  rw [h]
  exact stagedBlock_label hMGU _ a

/-- **The edges of the blocks are between stars of `Ψ`**: a block of a star of `Ex(Ψ)` has odd
labels, and one of a star of `Ψ′` has no edge. -/
theorem stagedExpansion_innerEdge_embedEdge (v : Fin δ.presentation.graph.vertexCount)
    (f : Fin ((BlockExpansion.gluing (stagedBlock hMGU) δ hi).edgeCount v)) :
    InnerEdge Ψ Ψ' S (stagedExpansion hMGU δ hi)
      ((BlockExpansion.gluing (stagedBlock hMGU) δ hi).embedEdge v f) := by
  let G := BlockExpansion.gluing (stagedBlock hMGU) δ hi
  rcases Nat.mod_two_eq_zero_or_one (δ.presentation.map.vertex v) with h | h
  · exact absurd (Nat.lt_of_lt_of_eq f.isLt
      (stagedBlock_edgeCount_even hMGU (BlockExpansion.occ δ v) h)) (Nat.not_lt_zero _)
  · have hs : (stagedExpansion hMGU δ hi).presentation.graph.source (G.embedEdge v f) =
        G.embed v ((G.part v).presentation.graph.source f) := G.source_embedEdge v f
    have ht : (stagedExpansion hMGU δ hi).presentation.graph.target (G.embedEdge v f) =
        G.embed v ((G.part v).presentation.graph.target f) := G.target_embedEdge v f
    refine ⟨?_, ?_⟩
    · rw [hs]
      exact (stagedExpansion_label_embed hMGU δ hi v _).trans h
    · rw [ht]
      exact (stagedExpansion_label_embed hMGU δ hi v _).trans h

/-- **No link is between two stars of `Ψ`**: a link comes from an edge of `Δ`, which has an
end at a star of `Ψ′` (`StagedExpansion.dependencyEdge_even`), where the block is that star. -/
theorem stagedExpansion_not_innerEdge_linkEdge (g : Fin δ.presentation.graph.edgeCount) :
    ¬ InnerEdge Ψ Ψ' S (stagedExpansion hMGU δ hi)
      ((BlockExpansion.gluing (stagedBlock hMGU) δ hi).linkEdge g) := by
  rintro ⟨hs, ht⟩
  have hs : δ.presentation.map.vertex (δ.presentation.graph.source g) % 2 = 1 :=
    (stagedExpansion_label_embed hMGU δ hi (δ.presentation.graph.source g) _).symm.trans
      ((congrArg (fun x => (stagedExpansion hMGU δ hi).presentation.map.vertex x % 2)
        ((BlockExpansion.gluing (stagedBlock hMGU) δ hi).source_linkEdge g).symm).trans hs)
  have ht : δ.presentation.map.vertex (δ.presentation.graph.target g) % 2 = 1 :=
    (stagedExpansion_label_embed hMGU δ hi (δ.presentation.graph.target g) _).symm.trans
      ((congrArg (fun x => (stagedExpansion hMGU δ hi).presentation.map.vertex x % 2)
        ((BlockExpansion.gluing (stagedBlock hMGU) δ hi).target_linkEdge g).symm).trans ht)
  have hd := dependencyEdge_even hMGU (δ.presentation.map.edge g)
  rw [δ.presentation.map.preservesSource g, δ.presentation.map.preservesTarget g] at hd
  omega

/-- An edge between two stars of `Ψ` stays in one block. -/
theorem stagedExpansion_vertexPart_eq
    (e : Fin (stagedExpansion hMGU δ hi).presentation.graph.edgeCount)
    (he : InnerEdge Ψ Ψ' S (stagedExpansion hMGU δ hi) e) :
    (BlockExpansion.gluing (stagedBlock hMGU) δ hi).vertexPart
        ((stagedExpansion hMGU δ hi).presentation.graph.source e) =
      (BlockExpansion.gluing (stagedBlock hMGU) δ hi).vertexPart
        ((stagedExpansion hMGU δ hi).presentation.graph.target e) := by
  let G := BlockExpansion.gluing (stagedBlock hMGU) δ hi
  rcases G.edge_cases e with ⟨v, f, rfl⟩ | ⟨g, rfl⟩
  · have hs : (stagedExpansion hMGU δ hi).presentation.graph.source (G.embedEdge v f) =
        G.embed v ((G.part v).presentation.graph.source f) := G.source_embedEdge v f
    have ht : (stagedExpansion hMGU δ hi).presentation.graph.target (G.embedEdge v f) =
        G.embed v ((G.part v).presentation.graph.target f) := G.target_embedEdge v f
    rw [hs, ht, G.vertexPart_embed, G.vertexPart_embed]
  · exact absurd he (stagedExpansion_not_innerEdge_linkEdge hMGU δ hi g)

/-- A walk along edges between stars of `Ψ` stays in one block. -/
theorem stagedExpansion_vertexPart_eq_of_walk
    {u w : Fin (stagedExpansion hMGU δ hi).presentation.graph.vertexCount}
    (p : (stagedExpansion hMGU δ hi).presentation.graph.PWalk
      (InnerEdge Ψ Ψ' S (stagedExpansion hMGU δ hi)) u w) :
    (BlockExpansion.gluing (stagedBlock hMGU) δ hi).vertexPart u =
      (BlockExpansion.gluing (stagedBlock hMGU) δ hi).vertexPart w := by
  induction p with
  | refl => rfl
  | step e he adj _ ih =>
      rcases adj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (stagedExpansion_vertexPart_eq hMGU δ hi e he).trans ih
      · exact (stagedExpansion_vertexPart_eq hMGU δ hi e he).symm.trans ih

/-- Edges between stars of `Ψ` join any two vertices of one block: the block is connected. -/
theorem stagedExpansion_walk_of_block (v : Fin δ.presentation.graph.vertexCount)
    (a a' : Fin (BlockExpansion.partSize (stagedBlock hMGU) δ v)) :
    (stagedExpansion hMGU δ hi).presentation.graph.PWalk
      (InnerEdge Ψ Ψ' S (stagedExpansion hMGU δ hi))
      ((BlockExpansion.gluing (stagedBlock hMGU) δ hi).embed v a)
      ((BlockExpansion.gluing (stagedBlock hMGU) δ hi).embed v a') := by
  let G := BlockExpansion.gluing (stagedBlock hMGU) δ hi
  have key : ∀ {b b' : Fin (G.vertexCount v)}, (G.part v).presentation.graph.Walk b b' →
      (stagedExpansion hMGU δ hi).presentation.graph.PWalk
        (InnerEdge Ψ Ψ' S (stagedExpansion hMGU δ hi)) (G.embed v b) (G.embed v b') := by
    intro b b' w
    induction w with
    | refl b => exact .refl _
    | step f adj _ ih =>
        refine .step (G.embedEdge v f) (stagedExpansion_innerEdge_embedEdge hMGU δ hi v f) ?_ ih
        rw [G.source_embedEdge v f, G.target_embedEdge v f]
        rcases adj with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨congrArg (G.embed v) h1, congrArg (G.embed v) h2⟩
        · exact Or.inr ⟨congrArg (G.embed v) h1, congrArg (G.embed v) h2⟩
  exact key ((G.part v).connected.2 a a')

/-- **The blocks are the components of the edges between stars of `Ψ`** (M7's interface): two
vertices of the staged expansion are joined by such edges exactly when they lie in the block of
one vertex of `Δ`. The blocks of stars of `Ψ′` are single vertices. -/
theorem stagedExpansion_innerWalk_iff (v v' : Fin δ.presentation.graph.vertexCount)
    (a : Fin (BlockExpansion.partSize (stagedBlock hMGU) δ v))
    (a' : Fin (BlockExpansion.partSize (stagedBlock hMGU) δ v')) :
    (stagedExpansion hMGU δ hi).presentation.graph.PWalk
        (InnerEdge Ψ Ψ' S (stagedExpansion hMGU δ hi))
        ((BlockExpansion.gluing (stagedBlock hMGU) δ hi).embed v a)
        ((BlockExpansion.gluing (stagedBlock hMGU) δ hi).embed v' a') ↔ v = v' := by
  constructor
  · intro p
    exact (Gluing.vertexPart_embed (BlockExpansion.gluing (stagedBlock hMGU) δ hi) v a).symm.trans
      ((stagedExpansion_vertexPart_eq_of_walk hMGU δ hi p).trans
        (Gluing.vertexPart_embed (BlockExpansion.gluing (stagedBlock hMGU) δ hi) v' a'))
  · rintro rfl
    exact stagedExpansion_walk_of_block hMGU δ hi v a a'

/-- **So the components of those edges are the blocks** (`FiniteMultigraph.component`). -/
theorem stagedExpansion_component_eq_iff (v v' : Fin δ.presentation.graph.vertexCount)
    (a : Fin (BlockExpansion.partSize (stagedBlock hMGU) δ v))
    (a' : Fin (BlockExpansion.partSize (stagedBlock hMGU) δ v')) :
    (stagedExpansion hMGU δ hi).presentation.graph.component
        (InnerEdge Ψ Ψ' S (stagedExpansion hMGU δ hi))
        ((BlockExpansion.gluing (stagedBlock hMGU) δ hi).embed v a) =
      (stagedExpansion hMGU δ hi).presentation.graph.component
        (InnerEdge Ψ Ψ' S (stagedExpansion hMGU δ hi))
        ((BlockExpansion.gluing (stagedBlock hMGU) δ hi).embed v' a') ↔ v = v' :=
  FiniteMultigraph.component_eq_iff.trans (stagedExpansion_innerWalk_iff hMGU δ hi v v' a a')

end StagedExpansion

/-! ## The expansion lift -/

section Lift

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
  {Ψ Ψ' : RawConstellation σ} {S : Bool → Nat → Prop}

/-- **The staged expansion of a class** (M7's interface): the class of the staged expansion of
its presentation on the raw `Ψ′ ⊎ Ex(Ψ)` (`RayInjectiveCorrectSaturatedDiagram.onRaw`),
correct and, under (L1) and (L2), saturated. -/
noncomputable def stagedExpansionClass (hL1 : Ψ.ExposedLinkable Ψ' S)
    (hL2 : Ψ.PartnersSurvive hMGU Ψ' S)
    (e : RayInjectiveCorrectSaturatedDiagram
      (quotientOfRaw (Ψ'.disjointUnion (rayInjectiveExecutionRaw hMGU Ψ S))) S) :
    RayInjectiveCorrectSaturatedDiagram (quotientOfRaw (Ψ'.disjointUnion Ψ)) S :=
  RayInjectiveCorrectSaturatedDiagram.ofPresented
    (stagedExpansion hMGU e.onRaw e.onRaw_rayInjective)
    (stagedExpansion_rayInjective hMGU _ _)
    (stagedExpansion_saturated hMGU _ _ hL1 hL2 e.onRaw_saturated)
    (stagedExpansion_correct hMGU _ _ e.onRaw_correct)

/-- **It has the class's entry.** -/
theorem rayInjectiveExecution_stagedExpansionClass (hL1 : Ψ.ExposedLinkable Ψ' S)
    (hL2 : Ψ.PartnersSurvive hMGU Ψ' S)
    (e : RayInjectiveCorrectSaturatedDiagram
      (quotientOfRaw (Ψ'.disjointUnion (rayInjectiveExecutionRaw hMGU Ψ S))) S) :
    rayInjectiveExecution hMGU (stagedExpansionClass hMGU hL1 hL2 e) =
      rayInjectiveExecution hMGU e :=
  rayInjectiveExecution_stagedExpansion hMGU e.onRaw e.onRaw_rayInjective e.onRaw_class rfl

/-- **The expansion lift under (L1) and (L2) alone**: every correct saturated class over
`Ψ′ ⊎ Ex(Ψ)` has one over `Ψ′ ⊎ Ψ` with the same entry, its staged expansion. Neither
objectivity nor `OpClosed S` is used. -/
theorem stagedExpansionLift_of_conditions (hL1 : Ψ.ExposedLinkable Ψ' S)
    (hL2 : Ψ.PartnersSurvive hMGU Ψ' S)
    (e : RayInjectiveCorrectSaturatedDiagram
      (quotientOfRaw (Ψ'.disjointUnion (rayInjectiveExecutionRaw hMGU Ψ S))) S) :
    ∃ d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw (Ψ'.disjointUnion Ψ)) S,
      rayInjectiveExecution hMGU d = rayInjectiveExecution hMGU e :=
  ⟨stagedExpansionClass hMGU hL1 hL2 e, rayInjectiveExecution_stagedExpansionClass hMGU hL1 hL2 e⟩

end Lift

/-- **The expansion lift holds** (`StagedExpansionLift`, PR 590's target), by
`stagedExpansionLift_of_conditions`: the target's objectivity and `OpClosed S` are not used. -/
theorem stagedExpansionLift_holds : StagedExpansionLift := by
  intro _ hMGU _ _ _ _ _ _ hL1 hL2 e
  exact stagedExpansionLift_of_conditions hMGU hL1 hL2 e

end TranscendentalSyntax.SourceStellar
