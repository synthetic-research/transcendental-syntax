import TranscendentalSyntax.TrackBSourceContextSwap
import TranscendentalSyntax.DiagramExtension

/-!
# Track B — source-index permutation on the full alpha-quotient

Previous transport fixed one raw presentation pointwise. A different
alpha-equivalent representative need not have equal raw stars at
permuted slots, even if its quotient constellation is fixed.

Instead, reindex the WHOLE raw family: Γ^π(i)=Γ(π i).
For an involution π, an old source occurrence i becomes π i, and
the old exact raw ray is still available at the new index.
If Ψ(π i)=Ψ i at the alpha-quotient level, this defines an action
on *every* DiagramOver Ψ A, respects DiagramOverIsomorphism, and descends
to SourceDiagram Ψ A without selecting a canonical raw representative.

The source diagram extension preorder, and its maximality predicate
StructurallySaturated, are consequently preserved and reflected.

This is a theorem about the unrestricted source-extension relation.
It is NOT a published 2022 Ex multiplicity or orthogonality theorem;
the unrestricted saturation carrier has a known repeated-occurrence
degeneracy. Separate admissibility-specific saturation is required.
-/

namespace TranscendentalSyntax.SourceStellar.TrackBWitnessMultiplicity

/-- Reindex the raw *representation itself*, rather than
requiring two equal source stars to have identical raw variables. -/
def permutedRaw {τ : Signature}
    (π : Nat → Nat) (Γ : RawConstellation τ) : RawConstellation τ :=
  fun i => Γ (π i)

def IndexedRay.permuteRaw
    {τ : Signature} {Γ : RawConstellation τ}
    (π : Nat → Nat) (hinv : ∀ i, π (π i) = i)
    {i : Nat} (r : IndexedRay Γ i) :
    IndexedRay (permutedRaw π Γ) (π i) where
  count := r.count
  star := r.star
  found := by
    change Γ (π (π i)) = some ⟨r.count, r.star⟩
    rw [hinv]
    exact r.found
  index := r.index

@[simp] theorem IndexedRay.permuteRaw_value
    {τ : Signature} {Γ : RawConstellation τ}
    (π : Nat → Nat) (hinv : ∀ i, π (π i) = i)
    {i : Nat} (r : IndexedRay Γ i) :
    (IndexedRay.permuteRaw π hinv r).value = r.value := rfl

def DependencyEdge.permuteRaw
    {τ : Signature} {Γ : RawConstellation τ}
    {A : Bool → Nat → Prop}
    (π : Nat → Nat) (hinv : ∀ i, π (π i) = i)
    (d : DependencyEdge Γ A) :
    DependencyEdge (permutedRaw π Γ) A where
  source := π d.source
  target := π d.target
  left := IndexedRay.permuteRaw π hinv d.left
  right := IndexedRay.permuteRaw π hinv d.right
  dual := by
    simpa only [IndexedRay.permuteRaw_value] using d.dual

def GraphHomomorphism.permuteRaw
    {τ : Signature} {Γ : RawConstellation τ}
    {A : Bool → Nat → Prop} {g : FiniteMultigraph}
    (π : Nat → Nat) (hinv : ∀ i, π (π i) = i)
    (h : GraphHomomorphism Γ A g) :
    GraphHomomorphism (permutedRaw π Γ) A g where
  vertex := fun v => π (h.vertex v)
  vertexDefined := by
    intro v
    change (Γ (π (π (h.vertex v)))).isSome
    rw [hinv]
    exact h.vertexDefined v
  edge := fun e => DependencyEdge.permuteRaw π hinv (h.edge e)
  preservesSource := by
    intro e
    exact congrArg π (h.preservesSource e)
  preservesTarget := by
    intro e
    exact congrArg π (h.preservesTarget e)

def PresentedDiagram.permuteRaw
    {τ : Signature} {Γ : RawConstellation τ}
    {A : Bool → Nat → Prop}
    (π : Nat → Nat) (hinv : ∀ i, π (π i) = i)
    (d : PresentedDiagram Γ A) :
    PresentedDiagram (permutedRaw π Γ) A where
  presentation := {
    graph := d.presentation.graph
    map := GraphHomomorphism.permuteRaw π hinv d.presentation.map
  }
  connected := d.connected
  rayLinksSimple := by
    change SimpleRayLinks d.presentation
    exact d.rayLinksSimple

/-- For any RAW representative, the quotient source is unchanged
provided the *quotient* constellation is invariant under π. -/
def DiagramOver.permuteRaw
    {τ : Signature} {Ψ : Constellation τ}
    {A : Bool → Nat → Prop}
    (π : Nat → Nat) (hinv : ∀ i, π (π i) = i)
    (hΨ : ∀ i, Ψ (π i) = Ψ i)
    (d : DiagramOver Ψ A) : DiagramOver Ψ A where
  raw := permutedRaw π d.raw
  identifies := by
    funext i
    have hi := congrArg (fun f : Constellation τ => f (π i))
      d.identifies
    change (d.raw (π i)).map alphaClassOfRaw = Ψ (π i) at hi
    exact hi.trans (hΨ i)
  diagram := PresentedDiagram.permuteRaw π hinv d.diagram

/-- Every diagram isomorphism survives *simultaneous reindexing* of
different raw representatives, not just those individually fixed
by π. Diagram graph vertices and edges are still renamed only by
the original DiagramOverIsomorphism maps. -/
def DiagramOverIsomorphism.permuteRaw
    {τ : Signature} {Ψ : Constellation τ}
    {A : Bool → Nat → Prop} {d e : DiagramOver Ψ A}
    (π : Nat → Nat) (hinv : ∀ i, π (π i) = i)
    (hΨ : ∀ i, Ψ (π i) = Ψ i)
    (h : DiagramOverIsomorphism d e) :
    DiagramOverIsomorphism
      (DiagramOver.permuteRaw π hinv hΨ d)
      (DiagramOver.permuteRaw π hinv hΨ e) where
  vertex := h.vertex
  edge := h.edge
  starLabel := by
    intro v
    exact congrArg π (h.starLabel v)
  rayLink := by
    intro edge
    exact h.rayLink edge

/-- A well-defined permutation of the actual diagram isomorphism
quotient. No classical raw-representative selection occurs. -/
def sourceDiagramPermute
    {τ : Signature} {Ψ : Constellation τ}
    {A : Bool → Nat → Prop}
    (π : Nat → Nat) (hinv : ∀ i, π (π i) = i)
    (hΨ : ∀ i, Ψ (π i) = Ψ i) :
    SourceDiagram Ψ A → SourceDiagram Ψ A :=
  fun q => Quotient.liftOn q
    (fun d => sourceDiagramOf (DiagramOver.permuteRaw π hinv hΨ d))
    (by
      intro d e h
      obtain ⟨iso⟩ := h
      exact sourceDiagram_eq_of_iso
        (DiagramOverIsomorphism.permuteRaw π hinv hΨ iso))

/-- Applying the permutation twice returns the *same labelled
source-diagram quotient class*, even when raw representatives are
alpha-renamed independently at every source slot. -/
theorem sourceDiagramPermute_involutive
    {τ : Signature} {Ψ : Constellation τ}
    {A : Bool → Nat → Prop}
    (π : Nat → Nat) (hinv : ∀ i, π (π i) = i)
    (hΨ : ∀ i, Ψ (π i) = Ψ i)
    (q : SourceDiagram Ψ A) :
    sourceDiagramPermute π hinv hΨ
      (sourceDiagramPermute π hinv hΨ q) = q := by
  induction q using Quotient.inductionOn with
  | _ d =>
      apply sourceDiagram_eq_of_iso
      exact {
        vertex := IndexBijection.identity _
        edge := IndexBijection.identity _
        starLabel := by
          intro v
          change π (π (d.diagram.presentation.map.vertex v)) =
            d.diagram.presentation.map.vertex v
          exact hinv _
        rayLink := by
          intro e
          exact SameUndirectedLink.refl _ _
      }

/-- Transport *arbitrary proper diagram embeddings* over different
raw representatives of the same alpha source. -/
def DiagramEmbedding.permuteRaw
    {τ : Signature} {Ψ : Constellation τ}
    {A : Bool → Nat → Prop} {d e : DiagramOver Ψ A}
    (π : Nat → Nat) (hinv : ∀ i, π (π i) = i)
    (hΨ : ∀ i, Ψ (π i) = Ψ i)
    (f : DiagramEmbedding d e) :
    DiagramEmbedding
      (DiagramOver.permuteRaw π hinv hΨ d)
      (DiagramOver.permuteRaw π hinv hΨ e) where
  vertex := f.vertex
  edge := f.edge
  starLabel := by
    intro v
    exact congrArg π (f.starLabel v)
  rayLink := by
    intro edge
    exact f.rayLink edge

/-- The source extension relation is preserved by the quotient
action, without a bound on diagram size and without assuming
identical raw representatives. -/
theorem sourceExtension_permute
    {τ : Signature} {Ψ : Constellation τ}
    {A : Bool → Nat → Prop}
    (π : Nat → Nat) (hinv : ∀ i, π (π i) = i)
    (hΨ : ∀ i, Ψ (π i) = Ψ i)
    {q r : SourceDiagram Ψ A}
    (h : SourceExtension q r) :
    SourceExtension (sourceDiagramPermute π hinv hΨ q)
      (sourceDiagramPermute π hinv hΨ r) := by
  obtain ⟨d, e, hd, he, ⟨f⟩⟩ := h
  refine ⟨DiagramOver.permuteRaw π hinv hΨ d,
    DiagramOver.permuteRaw π hinv hΨ e, ?_, ?_, ?_⟩
  · exact congrArg (sourceDiagramPermute π hinv hΨ) hd
  · exact congrArg (sourceDiagramPermute π hinv hΨ) he
  · exact ⟨DiagramEmbedding.permuteRaw π hinv hΨ f⟩

theorem sourceExtension_permute_iff
    {τ : Signature} {Ψ : Constellation τ}
    {A : Bool → Nat → Prop}
    (π : Nat → Nat) (hinv : ∀ i, π (π i) = i)
    (hΨ : ∀ i, Ψ (π i) = Ψ i)
    (q r : SourceDiagram Ψ A) :
    SourceExtension (sourceDiagramPermute π hinv hΨ q)
      (sourceDiagramPermute π hinv hΨ r) ↔ SourceExtension q r := by
  constructor
  · intro h
    have hh := sourceExtension_permute π hinv hΨ h
    simpa only [sourceDiagramPermute_involutive] using hh
  · exact sourceExtension_permute π hinv hΨ

/-- Full structural maximality is invariant under the quotient
action, with ALL raw representatives and ALL source diagrams
covered. Separate ray-injective / template-simple admissibility
restrictions are not asserted here. -/
theorem structurallySaturated_permute_iff
    {τ : Signature} {Ψ : Constellation τ}
    {A : Bool → Nat → Prop}
    (π : Nat → Nat) (hinv : ∀ i, π (π i) = i)
    (hΨ : ∀ i, Ψ (π i) = Ψ i)
    (q : SourceDiagram Ψ A) :
    StructurallySaturated (sourceDiagramPermute π hinv hΨ q) ↔
      StructurallySaturated q := by
  constructor
  · intro hs r hqr
    have hp := sourceExtension_permute π hinv hΨ hqr
    have rev := hs _ hp
    have back := sourceExtension_permute π hinv hΨ rev
    simpa only [sourceDiagramPermute_involutive] using back
  · intro hs r hqr
    have hp := sourceExtension_permute π hinv hΨ hqr
    have rev := hs _ (by
      simpa only [sourceDiagramPermute_involutive] using hp)
    have back := sourceExtension_permute π hinv hΨ rev
    simpa only [sourceDiagramPermute_involutive] using back

/-- On the fixed ground example with ANY adjoined star, the
full quotient action is defined and involutive even if the
chosen raw representative changes all its star variables. -/
theorem context_full_sourceDiagram_permutation
    (context : RawStar σ) :
    ∃ (hΨ : ∀ i,
       (quotientOfRaw (sourceIndicesWithFusedStar Φ context))
          (swapUnderContext i) =
       (quotientOfRaw (sourceIndicesWithFusedStar Φ context)) i),
      ∀ (q : SourceDiagram
        (quotientOfRaw (sourceIndicesWithFusedStar Φ context)) C),
        sourceDiagramPermute swapUnderContext
          swapUnderContext_involutive hΨ
          (sourceDiagramPermute swapUnderContext
            swapUnderContext_involutive hΨ q) = q := by
  have hΨ : ∀ i,
      (quotientOfRaw (sourceIndicesWithFusedStar Φ context))
        (swapUnderContext i) =
      (quotientOfRaw (sourceIndicesWithFusedStar Φ context)) i := by
    intro i
    change ((sourceIndicesWithFusedStar Φ context)
      (swapUnderContext i)).map alphaClassOfRaw =
      ((sourceIndicesWithFusedStar Φ context) i).map alphaClassOfRaw
    rw [swapUnderContext_preserves_raw]
  exact ⟨hΨ, sourceDiagramPermute_involutive
    swapUnderContext swapUnderContext_involutive hΨ⟩

end TranscendentalSyntax.SourceStellar.TrackBWitnessMultiplicity
