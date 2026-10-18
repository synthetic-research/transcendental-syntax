import TranscendentalSyntax.FiniteModel.CorrectnessReindexing

/-!
# Study 21 — Solution-sensitive residual correspondence

Study 20 proved the extensional incidence equivalence of a fully reindexed
source and a generated tree-and-chord diagram. Here we preserve more of the
*open* computation: every fixed family of occurrence-local substitutions
solves the same links, and every free port presents the same instantiated
ray under that family.

This is a pointwise, provenance-sensitive result. It does not choose an MGU,
quotient substitutions by generality, identify original and reindexed
occurrence indices, or count execution witnesses.
-/

namespace TranscendentalSyntax
namespace ResidualCorrespondence

/-- A particular occurrence-local substitution family satisfies all links.
    The existential quantification in `JointlyCorrect` is deliberately
    omitted to retain the identity of this solution. -/
def Solves {Symbol : Type}
    (catalog : List (Star Symbol)) (d : OccurrenceDiagram)
    (ρ : Nat → Nat → Term Symbol) : Prop :=
  ∀ edge ∈ d.wiring,
    UndirectedSemantics.Satisfies catalog d ρ edge.left edge.right

/-- A free, indexed port gives this instantiated residual ray under `ρ`.
    The port is retained, so repeated equal rays at distinct ports are not
    collapsed into one observation. -/
def FreeRayAt {Symbol : Type}
    (catalog : List (Star Symbol)) (d : OccurrenceDiagram)
    (ρ : Nat → Nat → Term Symbol) (p : Port) (r : Ray Symbol) : Prop :=
  d.Free p ∧
    ∃ raw, occurrenceRay catalog d p = some raw ∧
      r = { raw with address := Term.subst (ρ p.occurrence) raw.address }

/-- `Solves` is exactly the witness predicate underlying global
    correctness, with the witness kept visible. -/
theorem jointlyCorrect_iff_exists_solves {Symbol : Type}
    (catalog : List (Star Symbol)) (d : OccurrenceDiagram) :
    JointlyCorrect catalog d ↔ ∃ ρ, Solves catalog d ρ := by
  rfl

/-- Every *individual* solution transports across undirected incidence
    equivalence, not merely the existence of a solution. -/
theorem solves_iff {Symbol : Type}
    (catalog : List (Star Symbol))
    {d e : OccurrenceDiagram} (h : UndirectedSemantics.Equivalent d e)
    (ρ : Nat → Nat → Term Symbol) :
    Solves catalog d ρ ↔ Solves catalog e ρ := by
  constructor
  · intro hd edge he
    have hp : UndirectedSemantics.PairLinked d edge.left edge.right :=
      (h.incidence edge.left edge.right).mpr
        ⟨edge, he, Or.inl ⟨rfl, rfl⟩⟩
    obtain ⟨link, hm, hor⟩ := hp
    have hs : UndirectedSemantics.Satisfies catalog d ρ
        link.left link.right := hd link hm
    have ht : UndirectedSemantics.Satisfies catalog d ρ
        edge.left edge.right := by
      rcases hor with ⟨hl, hr⟩ | ⟨hl, hr⟩
      · simpa [hl, hr] using hs
      · simpa [hl, hr] using
          (UndirectedSemantics.satisfies_symm catalog d ρ _ _).mp hs
    exact (UndirectedSemantics.satisfies_transport catalog h ρ _ _).mp ht
  · intro he edge hd
    have hp : UndirectedSemantics.PairLinked e edge.left edge.right :=
      (h.incidence edge.left edge.right).mp
        ⟨edge, hd, Or.inl ⟨rfl, rfl⟩⟩
    obtain ⟨link, hm, hor⟩ := hp
    have hs : UndirectedSemantics.Satisfies catalog e ρ
        link.left link.right := he link hm
    have ht : UndirectedSemantics.Satisfies catalog e ρ
        edge.left edge.right := by
      rcases hor with ⟨hl, hr⟩ | ⟨hl, hr⟩
      · simpa [hl, hr] using hs
      · simpa [hl, hr] using
          (UndirectedSemantics.satisfies_symm catalog e ρ _ _).mp hs
    exact (UndirectedSemantics.satisfies_transport catalog h ρ _ _).mpr ht

/-- At a fixed port, the free/used decision and the fully substituted ray
    are invariant under equivalent incident link graphs. -/
theorem free_ray_iff {Symbol : Type}
    (catalog : List (Star Symbol))
    {d e : OccurrenceDiagram} (h : UndirectedSemantics.Equivalent d e)
    (ρ : Nat → Nat → Term Symbol) (p : Port) (r : Ray Symbol) :
    FreeRayAt catalog d ρ p r ↔ FreeRayAt catalog e ρ p r := by
  constructor
  · rintro ⟨hf, raw, hr, hresult⟩
    refine ⟨(UndirectedSemantics.free_iff h p).mp hf, raw, ?_, hresult⟩
    simpa [occurrenceRay, h.templates] using hr
  · rintro ⟨hf, raw, hr, hresult⟩
    refine ⟨(UndirectedSemantics.free_iff h p).mpr hf, raw, ?_, hresult⟩
    simpa [occurrenceRay, h.templates] using hr

/-- A common fixed solution yields identical indexed residual views,
    and exactly the same fixed families of substitutions are solutions. -/
theorem solution_and_residual_profile {Symbol : Type}
    (catalog : List (Star Symbol))
    {d e : OccurrenceDiagram} (h : UndirectedSemantics.Equivalent d e)
    (ρ : Nat → Nat → Term Symbol) :
    (Solves catalog d ρ ↔ Solves catalog e ρ) ∧
    (∀ p r, FreeRayAt catalog d ρ p r ↔
      FreeRayAt catalog e ρ p r) := by
  exact ⟨solves_iff catalog h ρ, fun p r => free_ray_iff catalog h ρ p r⟩

/-- The certified finite generation of Study 20 preserves an entire
    solution-sensitive residual profile relative to the **fully reindexed**
    original. This does not yet identify that profile with a canonical MGU
    actualization of the original unreindexed diagram. -/
theorem finite_generated_residual_profile {Symbol : Type}
    (catalog : List (Star Symbol)) (source : OccurrenceDiagram)
    (hconnected : OccurrenceGraph.Connected source)
    (hvalid : OccurrenceBounds.ValidIndices source)
    (hlocal : SpanningExtraction.LocallyCompatible catalog source)
    (hinjective : OccurrenceLinearity.RayInjective source)
    (hbetween : ∀ e ∈ source.wiring,
      e.left.occurrence ≠ e.right.occurrence) :
    ∃ (cert : TreeGeneration.SpanningCertificate Symbol)
      (order : List Nat),
      cert.templates = catalog ∧
      TreeGeneration.Reachable catalog
        (Generation.seed cert.root) cert.diagram ∧
      (∀ ρ, Solves catalog (FullSourceReindexing.diagram source order) ρ ↔
        Solves catalog cert.diagram ρ) ∧
      (∀ ρ p r,
        FreeRayAt catalog (FullSourceReindexing.diagram source order) ρ p r ↔
        FreeRayAt catalog cert.diagram ρ p r) := by
  obtain ⟨cert, order, hcatalog, _, _, hequiv, hreachable⟩ :=
    Study20Completeness.finite_connected_diagram_generates
      catalog source hconnected hvalid hlocal hinjective hbetween
  refine ⟨cert, order, hcatalog, hreachable, ?_, ?_⟩
  · intro ρ
    exact solves_iff catalog hequiv ρ
  · intro ρ p r
    exact free_ray_iff catalog hequiv ρ p r

end ResidualCorrespondence
end TranscendentalSyntax
