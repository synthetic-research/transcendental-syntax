import TranscendentalSyntax.AcyclicConstellation
import TranscendentalSyntax.Execution

/-!
# An acyclic constellation with infinitely many correct saturated classes

ES2022 Lemma 3.11 says an acyclic constellation (Def 3.9) has finitely many
correct saturated diagrams. Its proof goes from injectivity on vertices (the
forest lemma, `DiagramOver.vertex_injective_of_acyclic`) to "there are only
finitely many graphs", which needs finitely many stars. Def 2.6 allows a
countably infinite support, and then the conclusion fails.

`infinitelyVariable` has the uncoloured one-ray star `[X]` at every index. For
every signature and every selection of colours:
- an uncoloured ray has no selected colour, so no presentation of the
  constellation has a dependency edge (`no_dependencyEdge`), and the dependency
  graph is acyclic (`acyclic`), vacuously;
- the one-vertex diagram on each index is ray-injective and correct (it has no
  equations) and saturated among ray-injective diagrams: an extension has no
  edge, so it is the same one vertex (`single_saturated`);
- diagrams on different indices are different classes (`singleClass_injective`),
  so the correct saturated classes are infinite: no numbering of them by a
  finite set is injective (`classes_not_finite`).

Scope: the classes are those of the ray-injective domain
(`RayInjectiveCorrectSaturatedDiagram`, ES2020 Def 18 and thesis §49.16), with
ES2022's correctness, as in `Execution`. The forest lemma itself needs no finite
support. A continuation of Lemma 3.11 needs finitely many stars, or another proven
finiteness hypothesis.
-/

namespace TranscendentalSyntax.SourceStellar.InfiniteAcyclic

variable {σ : Signature} {A : Bool → Nat → Prop}

/-- `[X]` at every index. -/
def infinitelyVariable (σ : Signature) : RawConstellation σ :=
  fun _ => some ⟨1, fun _ => .var 0⟩

/-! ## No dependency edges -/

/-- A raw constellation whose rays are all variables has no dependency edge: a
link joins two rays with selected colours. -/
private theorem no_edge_of_vars {R : RawConstellation σ}
    (h : ∀ {i : Nat} (r : IndexedRay R i), ∃ x, r.value = .var x)
    (d : DependencyEdge R A) : False := by
  obtain ⟨x, hx⟩ := h d.left
  have hsel := d.dual.1
  rw [hx] at hsel
  simp [HasSelectedColour] at hsel

/-- Every ray of every presentation of the constellation is a variable: a
presentation renames each star's variables. -/
private theorem ray_var (ε : DiagramOver (quotientOfRaw (infinitelyVariable σ)) A) {i : Nat}
    (r : IndexedRay ε.raw i) : ∃ x, r.value = .var x := by
  obtain ⟨ρ, hρ⟩ := (quotientOfRaw_eq_iff_renaming (infinitelyVariable σ) ε.raw).mp
    ε.identifies.symm
  obtain ⟨count, star, found, index⟩ := r
  rw [← hρ] at found
  change some (renameRawStar (ρ i) ⟨1, fun _ => .var 0⟩) = some ⟨count, star⟩ at found
  injection found with h
  injection h with hc hs
  subst hc
  cases hs
  exact ⟨(ρ i).forward 0, rfl⟩

/-- **No presentation of the constellation has a dependency edge.** -/
theorem no_dependencyEdge (ε : DiagramOver (quotientOfRaw (infinitelyVariable σ)) A)
    (d : DependencyEdge ε.raw A) : False :=
  no_edge_of_vars (ray_var ε) d

/-- **The dependency graph is acyclic** (ES2022 Def 3.9), having no links. -/
theorem acyclic : DependencyAcyclic (infinitelyVariable σ) A := fun t _ _ =>
  (no_edge_of_vars (fun r => by
    obtain ⟨count, star, found, index⟩ := r
    change some (⟨1, fun _ => .var 0⟩ : RawStar σ) = some ⟨count, star⟩ at found
    injection found with h
    injection h with hc hs
    subst hc
    cases hs
    exact ⟨0, rfl⟩) t.link).elim

/-! ## One class at each index -/

/-- The one-vertex diagram on the index `n`. -/
def single (n : Nat) : DiagramOver (quotientOfRaw (infinitelyVariable σ)) A :=
  presentedDiagramOver
    { presentation :=
        { graph := ⟨1, 0, Fin.elim0, Fin.elim0⟩
          map :=
            { vertex := fun _ => n
              vertexDefined := fun _ => rfl
              edge := Fin.elim0
              preservesSource := fun f => Fin.elim0 f
              preservesTarget := fun f => Fin.elim0 f } }
      connected := FiniteMultigraph.singleton_connected
      rayLinksSimple := ⟨fun f => Fin.elim0 f, fun f => Fin.elim0 f⟩ }

theorem single_rayInjective (n : Nat) : DiagramRayInjective (single (σ := σ) (A := A) n) :=
  fun _ f => Fin.elim0 f

/-- **It is correct**: it has no equations. -/
theorem single_correct (n : Nat) : (single (σ := σ) (A := A) n).correct2022 :=
  ⟨fun v x => .var v x, fun f => Fin.elim0 f⟩

/-- **It is saturated** among ray-injective diagrams: an extension has no edge, so
every edge of it at the embedded vertex lifts, vacuously, and it is isomorphic. -/
theorem single_saturated (n : Nat) :
    RayInjectiveSaturated (⟨sourceDiagramOf (single (σ := σ) (A := A) n), single_rayInjective n⟩ :
      RayInjectiveDiagram (quotientOfRaw (infinitelyVariable σ)) A) := by
  intro e hext
  have hextCopy := hext
  obtain ⟨_, ε, _, he, _⟩ := hext
  obtain ⟨f⟩ := sourceExtension_all_presentations hextCopy (single n) ε rfl he
  obtain ⟨iso⟩ := incidence_complete_embedding_is_iso f
    (fun _ g _ => (no_dependencyEdge ε (ε.diagram.presentation.map.edge g)).elim)
    (fun _ g _ => (no_dependencyEdge ε (ε.diagram.presentation.map.edge g)).elim)
  change SourceExtension e.val (sourceDiagramOf (single n))
  rw [← he, ← sourceDiagram_eq_of_iso iso]
  exact sourceExtension_refl _

/-- The correct saturated class of the one-vertex diagram on the index `n`. -/
def singleClass (n : Nat) :
    RayInjectiveCorrectSaturatedDiagram (quotientOfRaw (infinitelyVariable σ)) A :=
  ⟨⟨sourceDiagramOf (single n), single_rayInjective n⟩, single_saturated n, single_correct n⟩

/-- **Different indices give different classes**: an isomorphism keeps each
vertex's index. -/
theorem singleClass_injective :
    Function.Injective (singleClass (σ := σ) (A := A)) := by
  intro n m h
  have h' : sourceDiagramOf (single (σ := σ) (A := A) n) = sourceDiagramOf (single m) :=
    congrArg (fun d => d.val.val) h
  obtain ⟨iso⟩ := Quotient.exact h'
  exact iso.starLabel ⟨0, Nat.zero_lt_one⟩

/-- **The correct saturated classes are infinite**, although the constellation is
acyclic: no numbering of them by a finite set is injective. -/
theorem classes_not_finite :
    ¬ ∃ k : Nat, ∃ g : RayInjectiveCorrectSaturatedDiagram
        (quotientOfRaw (infinitelyVariable σ)) A → Fin k, Function.Injective g := by
  rintro ⟨k, g, hg⟩
  exact no_injection_fin_succ k (fun i => g (singleClass i.val))
    fun i j h => Fin.ext (singleClass_injective (hg h))

end TranscendentalSyntax.SourceStellar.InfiniteAcyclic
