import TranscendentalSyntax.CorrectnessReindexing
import TranscendentalSyntax.Residual

/-!
# Study 20 — Pointwise instantiated-residual transport

The generative-completeness theorem compares a generated diagram with
the *completely reindexed* independent source up to unordered,
unoriented ray-pair incidence. Such equivalence preserves which ports
are free, as well as the catalog rays at those ports.

We make that consequence precise for the residual observation at one
port, under a fixed, explicitly supplied family of occurrence-local
substitutions. We also prove that further uniform substitution acts on
the residual terms as expected.

This is deliberately not canonical stellar actualization: no
general-system MGU, alpha-quotient, saturation witness correspondence,
or indexed execution multiplicity is claimed here.
-/

namespace TranscendentalSyntax
namespace ResidualTransport

/-- A free ray's instantiated observation, retaining its occurrence
and port index externally as `p`. This is the pointwise counterpart
of `OccurrenceResidual.residualWith`, before collecting observations
into a list. -/
def InstantiatedAt {Symbol : Type}
    (catalog : List (Star Symbol))
    (d : OccurrenceDiagram)
    (ρ : Nat → Nat → Term Symbol)
    (p : Port) (output : Ray Symbol) : Prop :=
  ∃ raw : Ray Symbol,
    occurrenceRay catalog d p = some raw ∧
    d.Free p ∧
    output = ⟨raw.color, raw.positive,
      Term.subst (ρ p.occurrence) raw.address⟩

/-- Undirected incidence equivalence transports each free residual ray
under the *same* occurrence-local substitution assignment. This
theorem does not depend on the existence of an MGU. -/
theorem equivalent_instantiatedAt_iff {Symbol : Type}
    (catalog : List (Star Symbol))
    {d e : OccurrenceDiagram}
    (h : UndirectedSemantics.Equivalent d e)
    (ρ : Nat → Nat → Term Symbol)
    (p : Port) (output : Ray Symbol) :
    InstantiatedAt catalog d ρ p output ↔
      InstantiatedAt catalog e ρ p output := by
  have hlookup :
      occurrenceRay catalog e p = occurrenceRay catalog d p := by
    simp [occurrenceRay, ← h.templates]
  constructor
  · rintro ⟨raw, hray, hfree, houtput⟩
    exact ⟨raw, hlookup.trans hray,
      (UndirectedSemantics.free_iff h p).mp hfree, houtput⟩
  · rintro ⟨raw, hray, hfree, houtput⟩
    exact ⟨raw, hlookup.symm.trans hray,
      (UndirectedSemantics.free_iff h p).mpr hfree, houtput⟩

/-- Apply a single global substitution to the shared residual variables
of every occurrence, after the occurrence-local assignment. -/
def postcompose {Symbol : Type}
    (ρ : Nat → Nat → Term Symbol)
    (σ : Nat → Term Symbol) : Nat → Nat → Term Symbol :=
  fun occurrence x => Term.subst σ (ρ occurrence x)

/-- Instantiated residuals commute with further uniform substitution:
the surviving port, color, and polarity stay fixed, and its address
is substituted. This is a consequence of ordinary term-substitution
composition, not a claim about saturation or MGU uniqueness. -/
theorem instantiatedAt_postcompose {Symbol : Type}
    (catalog : List (Star Symbol))
    (d : OccurrenceDiagram)
    (ρ : Nat → Nat → Term Symbol)
    (σ : Nat → Term Symbol)
    (p : Port) (output : Ray Symbol)
    (h : InstantiatedAt catalog d ρ p output) :
    ∃ output' : Ray Symbol,
      InstantiatedAt catalog d (postcompose ρ σ) p output' ∧
      output'.color = output.color ∧
      output'.positive = output.positive ∧
      output'.address = Term.subst σ output.address := by
  obtain ⟨raw, hray, hfree, houtput⟩ := h
  subst output
  refine ⟨⟨raw.color, raw.positive,
    Term.subst (postcompose ρ σ p.occurrence) raw.address⟩,
    ⟨raw, hray, hfree, rfl⟩, rfl, rfl, ?_⟩
  exact (Term.subst_comp (ρ p.occurrence) σ raw.address).symm

/-- Every finite connected, index-valid, ray-injective, locally
compatible, distinct-occurrence source has a reachable generated
diagram with *identical pointwise instantiated residual
observations* after the source is reindexed into discovery order.

Note that a separate source-to-reindexed residual transport theorem
is required to express this directly using the source's original
port identifiers. -/
theorem finite_generated_instantiatedAt_iff {Symbol : Type}
    (catalog : List (Star Symbol)) (source : OccurrenceDiagram)
    (hconnected : OccurrenceGraph.Connected source)
    (hvalid : OccurrenceBounds.ValidIndices source)
    (hlocal : SpanningExtraction.LocallyCompatible catalog source)
    (hinjective : OccurrenceLinearity.RayInjective source)
    (hbetween : ∀ edge ∈ source.wiring,
      edge.left.occurrence ≠ edge.right.occurrence) :
    ∃ (cert : TreeGeneration.SpanningCertificate Symbol)
      (order : List Nat),
      cert.templates = catalog ∧
      TreeGeneration.Reachable catalog
        (Generation.seed cert.root) cert.diagram ∧
      ∀ (ρ : Nat → Nat → Term Symbol) (p : Port) (output : Ray Symbol),
        InstantiatedAt catalog
          (FullSourceReindexing.diagram source order) ρ p output ↔
        InstantiatedAt catalog cert.diagram ρ p output := by
  obtain ⟨cert, order, hcatalog, _hnodup, _hcomplete,
    hequiv, hreachable⟩ :=
    Study20Completeness.finite_connected_diagram_generates
      catalog source hconnected hvalid hlocal hinjective hbetween
  refine ⟨cert, order, hcatalog, hreachable, ?_⟩
  intro ρ p output
  exact equivalent_instantiatedAt_iff catalog hequiv ρ p output

end ResidualTransport
end TranscendentalSyntax
