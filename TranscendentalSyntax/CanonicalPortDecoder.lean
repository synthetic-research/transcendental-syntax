import TranscendentalSyntax.CertifiedObjectivePrefixReduction

/-!
# Decode genuine canonical source-ray POSITIONS back into old occurrence ports

A source ray term is not an occurrence identity. Canonical fusion can
contain equal terms at distinct positions, so value provenance alone
does not imply the simple-link condition of a contracted diagram.

This file defines a single partial left inverse to the source-ray
position bookkeeping, independently of ray terms or substitutions.
Its domain is the *actual* new Fin-indexed graph's ray ports:
- an untouched contracted vertex decodes to that same old occurrence
  with its old local ray index;
- fused positions decode using the inverse of the proved canonical
  nonloop two-star or self-loop one-star index isomorphism;
- indices outside the fused source ray count are rejected.

The decoder never compares mathematical terms. Applying it to equal
new edge-end ports is the intended proof of old-port reflection.
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature} {Ψ : Constellation σ} {A : Bool → Nat → Prop}

/-- Partial left inverse on the contracted source ray *ports*. Its
input is a new diagram occurrence vertex and a NATURAL source-ray
position; it returns the corresponding original occurrence and old
ray position if and only if that index is valid at the fused star
or belongs to a preserved occurrence. -/
noncomputable def DiagramOver.canonicalPortDecode
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (indices : δ.diagram.presentation.graph.ContractionFinIndex e₀)
    (p : RayPort indices.toFiniteMultigraph) :
    Option (RayPort δ.diagram.presentation.graph) := by
  classical
  let v := indices.vertex.forward p.vertex
  cases v with
  | inl old =>
      exact some ⟨old.val, p.position⟩
  | inr unit =>
      by_cases hloop : δ.diagram.presentation.graph.source e₀ =
          δ.diagram.presentation.graph.target e₀
      · if hj : p.position < δ.loopFusionRayCount e₀ then
          let q := (δ.loopFusionIndex e₀ hloop).forward
            ⟨p.position, hj⟩
          exact some (δ.loopFusedOriginalPort e₀ hloop q)
        else
          exact none
      · if hj : p.position < δ.nonloopFusionRayCount e₀ then
          let q := (δ.nonloopFusionIndex e₀).forward ⟨p.position, hj⟩
          exact some (δ.fusedStarOriginalPort e₀ q)
        else
          exact none

/-- A fused-vertex source ray indexed by the canonical two-star
finite bijection decodes to EXACTLY its old source occurrence port.
Different old rays with coincident terms are still decoded apart. -/
theorem DiagramOver.canonicalPortDecode_nonloopFusion
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (indices : δ.diagram.presentation.graph.ContractionFinIndex e₀)
    (hne : δ.diagram.presentation.graph.source e₀ ≠
      δ.diagram.presentation.graph.target e₀)
    (q : δ.FusedStarPositions e₀) :
    δ.canonicalPortDecode e₀ indices
      ⟨indices.vertex.backward (.inr ()),
        ((δ.nonloopFusionIndex e₀).backward q).val⟩ =
      some (δ.fusedStarOriginalPort e₀ q) := by
  classical
  simp [DiagramOver.canonicalPortDecode,
    indices.vertex.rightInv, hne,
    (δ.nonloopFusionIndex e₀).rightInv]

/-- Canonical one-star/two-deletion self-loop fusion has the same
exact original-ray inverse, with no duplicated occurrence. -/
theorem DiagramOver.canonicalPortDecode_loopFusion
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (indices : δ.diagram.presentation.graph.ContractionFinIndex e₀)
    (hloop : δ.diagram.presentation.graph.source e₀ =
      δ.diagram.presentation.graph.target e₀)
    (q : δ.LoopFusedPositions e₀ hloop) :
    δ.canonicalPortDecode e₀ indices
      ⟨indices.vertex.backward (.inr ()),
        ((δ.loopFusionIndex e₀ hloop).backward q).val⟩ =
      some (δ.loopFusedOriginalPort e₀ hloop q) := by
  classical
  simp [DiagramOver.canonicalPortDecode,
    indices.vertex.rightInv, hloop,
    (δ.loopFusionIndex e₀ hloop).rightInv]

/-- At an untouched contracted graph vertex the decoder keeps the
original occurrence and the original Nat ray index unchanged.
The original source template may have been used by many occurrences:
the decoder must use the occurrence vertex, not its template. -/
theorem DiagramOver.canonicalPortDecode_untouched
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (indices : δ.diagram.presentation.graph.ContractionFinIndex e₀)
    (v : {old : Fin δ.diagram.presentation.graph.vertexCount //
       old ≠ δ.diagram.presentation.graph.source e₀ ∧
       old ≠ δ.diagram.presentation.graph.target e₀})
    (j : Nat) :
    δ.canonicalPortDecode e₀ indices
      ⟨indices.vertex.backward (.inl v), j⟩ =
      some (⟨v.val, j⟩ : RayPort δ.diagram.presentation.graph) := by
  classical
  simp [DiagramOver.canonicalPortDecode, indices.vertex.rightInv]

/-- The actual source-ray port decoder reflects equality of new
ports into equality of OLD occurrence ports as soon as both ports
have been shown to decode to those old ports. This proof does not
need a term equality, a substitution, or a chosen source MGU. -/
theorem DiagramOver.canonicalPortDecode_reflects
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (indices : δ.diagram.presentation.graph.ContractionFinIndex e₀)
    (p q : RayPort indices.toFiniteMultigraph)
    (oldP oldQ : RayPort δ.diagram.presentation.graph)
    (hp : δ.canonicalPortDecode e₀ indices p = some oldP)
    (hq : δ.canonicalPortDecode e₀ indices q = some oldQ)
    (heq : p = q) :
    oldP = oldQ := by
  rw [heq] at hp
  exact Option.some.inj (hp.symm.trans hq)

end TranscendentalSyntax.SourceStellar
