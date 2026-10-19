import TranscendentalSyntax.Paper2022UntouchedFreePorts

/-!
# Unique decoding of actual canonical residual ray positions

The decoder is not total on arbitrary Nat positions; outside the
finite fused star it returns none. But when it returns a valid old
occurrence port, its preimage is unique, even when two ray terms are
equal or several old vertices carry a single source-star template.

This is a fact about the finite ray position isomorphisms, not about
coloured term content, unification, or principal solutions.
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature} {Ψ : Constellation σ} {A : Bool → Nat → Prop}

/-- The old and new occurrence indices are injectively paired on
every *decodable* contracted port. This holds for selected self-loops
and non-loops and includes untouched vertices. -/
theorem DiagramOver.canonicalPortDecode_injective_on_some
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (indices : δ.diagram.presentation.graph.ContractionFinIndex e₀)
    (q r : RayPort indices.toFiniteMultigraph)
    (p : RayPort δ.diagram.presentation.graph)
    (hq : δ.canonicalPortDecode e₀ indices q = some p)
    (hr : δ.canonicalPortDecode e₀ indices r = some p) :
    q = r := by
  classical
  cases hqv : indices.vertex.forward q.vertex with
  | inl oldQ =>
      cases hrv : indices.vertex.forward r.vertex with
      | inl oldR =>
          have hq' : (⟨oldQ.val, q.position⟩ :
              RayPort δ.diagram.presentation.graph) = p := by
            have hx := hq
            simp [DiagramOver.canonicalPortDecode, hqv] at hx
            exact hx
          have hr' : (⟨oldR.val, r.position⟩ :
              RayPort δ.diagram.presentation.graph) = p := by
            have hx := hr
            simp [DiagramOver.canonicalPortDecode, hrv] at hx
            exact hx
          have hov : oldQ.val = oldR.val :=
            congrArg RayPort.vertex (hq'.trans hr'.symm)
          have hsub : oldQ = oldR := Subtype.ext hov
          have hvr : q.vertex = r.vertex := by
            have hh : indices.vertex.forward q.vertex =
                indices.vertex.forward r.vertex := by
              rw [hqv, hrv, hsub]
            have hh' := congrArg indices.vertex.backward hh
            calc
              q.vertex = indices.vertex.backward (indices.vertex.forward q.vertex) :=
                (indices.vertex.leftInv q.vertex).symm
              _ = indices.vertex.backward (indices.vertex.forward r.vertex) := hh'
              _ = r.vertex := indices.vertex.leftInv r.vertex
          have hpos : q.position = r.position :=
            congrArg (fun z : RayPort δ.diagram.presentation.graph => z.position)
              (hq'.trans hr'.symm)
          exact rayPort_eq_parts q r hvr hpos
      | inr unitR =>
          cases unitR
          have hq' : (⟨oldQ.val, q.position⟩ :
              RayPort δ.diagram.presentation.graph) = p := by
            have hx := hq
            simp [DiagramOver.canonicalPortDecode, hqv] at hx
            exact hx
          by_cases hloop : δ.diagram.presentation.graph.source e₀ =
              δ.diagram.presentation.graph.target e₀
          · by_cases hj : r.position < δ.loopFusionRayCount e₀
            · have hr' :
                δ.loopFusedOriginalPort e₀ hloop
                  ((δ.loopFusionIndex e₀ hloop).forward ⟨r.position, hj⟩) = p := by
                have hx := hr
                simp [DiagramOver.canonicalPortDecode, hrv, hloop, hj] at hx
                exact hx
              have hv := congrArg RayPort.vertex (hq'.trans hr'.symm)
              exact False.elim (oldQ.property.1 (hv.trans
                (by rfl)))
            · have hx := hr
              simp [DiagramOver.canonicalPortDecode, hrv, hloop, hj] at hx
          · by_cases hj : r.position < δ.nonloopFusionRayCount e₀
            · have hr' :
                δ.fusedStarOriginalPort e₀
                  ((δ.nonloopFusionIndex e₀).forward ⟨r.position, hj⟩) = p := by
                have hx := hr
                simp [DiagramOver.canonicalPortDecode, hrv, hloop, hj] at hx
                exact hx
              have hs := δ.fusedStarOriginalPort_local e₀
                ((δ.nonloopFusionIndex e₀).forward ⟨r.position, hj⟩)
              rcases hs with ⟨hsrc, _, _⟩ | ⟨htgt, _, _⟩
              · exact False.elim (oldQ.property.1
                  ((congrArg RayPort.vertex (hq'.trans hr'.symm)).trans hsrc))
              · exact False.elim (oldQ.property.2
                  ((congrArg RayPort.vertex (hq'.trans hr'.symm)).trans htgt))
            · have hx := hr
              simp [DiagramOver.canonicalPortDecode, hrv, hloop, hj] at hx
  | inr unitQ =>
      cases unitQ
      cases hrv : indices.vertex.forward r.vertex with
      | inl oldR =>
          have hr' : (⟨oldR.val, r.position⟩ :
              RayPort δ.diagram.presentation.graph) = p := by
            have hx := hr
            simp [DiagramOver.canonicalPortDecode, hrv] at hx
            exact hx
          by_cases hloop : δ.diagram.presentation.graph.source e₀ =
              δ.diagram.presentation.graph.target e₀
          · by_cases hj : q.position < δ.loopFusionRayCount e₀
            · have hq' :
                δ.loopFusedOriginalPort e₀ hloop
                  ((δ.loopFusionIndex e₀ hloop).forward ⟨q.position, hj⟩) = p := by
                have hx := hq
                simp [DiagramOver.canonicalPortDecode, hqv, hloop, hj] at hx
                exact hx
              have hv := congrArg RayPort.vertex (hr'.trans hq'.symm)
              exact False.elim (oldR.property.1 (hv.trans (by rfl)))
            · have hx := hq
              simp [DiagramOver.canonicalPortDecode, hqv, hloop, hj] at hx
          · by_cases hj : q.position < δ.nonloopFusionRayCount e₀
            · have hq' :
                δ.fusedStarOriginalPort e₀
                  ((δ.nonloopFusionIndex e₀).forward ⟨q.position, hj⟩) = p := by
                have hx := hq
                simp [DiagramOver.canonicalPortDecode, hqv, hloop, hj] at hx
                exact hx
              have hs := δ.fusedStarOriginalPort_local e₀
                ((δ.nonloopFusionIndex e₀).forward ⟨q.position, hj⟩)
              rcases hs with ⟨hsrc, _, _⟩ | ⟨htgt, _, _⟩
              · exact False.elim (oldR.property.1
                  ((congrArg RayPort.vertex (hr'.trans hq'.symm)).trans hsrc))
              · exact False.elim (oldR.property.2
                  ((congrArg RayPort.vertex (hr'.trans hq'.symm)).trans htgt))
            · have hx := hq
              simp [DiagramOver.canonicalPortDecode, hqv, hloop, hj] at hx
      | inr unitR =>
          cases unitR
          have hvr : q.vertex = r.vertex := by
            have hh : indices.vertex.forward q.vertex =
                indices.vertex.forward r.vertex := by rw [hqv, hrv]
            have hh' := congrArg indices.vertex.backward hh
            calc
              q.vertex = indices.vertex.backward (indices.vertex.forward q.vertex) :=
                (indices.vertex.leftInv q.vertex).symm
              _ = indices.vertex.backward (indices.vertex.forward r.vertex) := hh'
              _ = r.vertex := indices.vertex.leftInv r.vertex
          by_cases hloop : δ.diagram.presentation.graph.source e₀ =
              δ.diagram.presentation.graph.target e₀
          · by_cases hjq : q.position < δ.loopFusionRayCount e₀
            · by_cases hjr : r.position < δ.loopFusionRayCount e₀
              · have hq' : δ.loopFusedOriginalPort e₀ hloop
                    ((δ.loopFusionIndex e₀ hloop).forward ⟨q.position, hjq⟩) = p := by
                  have hx := hq
                  simp [DiagramOver.canonicalPortDecode, hqv, hloop, hjq] at hx
                  exact hx
                have hr' : δ.loopFusedOriginalPort e₀ hloop
                    ((δ.loopFusionIndex e₀ hloop).forward ⟨r.position, hjr⟩) = p := by
                  have hx := hr
                  simp [DiagramOver.canonicalPortDecode, hrv, hloop, hjr] at hx
                  exact hx
                have hz := δ.loopFusedOriginalPort_injective e₀ hloop
                  (hq'.trans hr'.symm)
                have hfin : (⟨q.position, hjq⟩ : Fin (δ.loopFusionRayCount e₀)) =
                  ⟨r.position, hjr⟩ :=
                  by
                    have h := congrArg (δ.loopFusionIndex e₀ hloop).backward hz
                    simpa only [(δ.loopFusionIndex e₀ hloop).leftInv] using h
                exact rayPort_eq_parts q r hvr (congrArg Fin.val hfin)
              · have hx := hr
                simp [DiagramOver.canonicalPortDecode, hrv, hloop, hjr] at hx
            · have hx := hq
              simp [DiagramOver.canonicalPortDecode, hqv, hloop, hjq] at hx
          · by_cases hjq : q.position < δ.nonloopFusionRayCount e₀
            · by_cases hjr : r.position < δ.nonloopFusionRayCount e₀
              · have hq' : δ.fusedStarOriginalPort e₀
                    ((δ.nonloopFusionIndex e₀).forward ⟨q.position, hjq⟩) = p := by
                  have hx := hq
                  simp [DiagramOver.canonicalPortDecode, hqv, hloop, hjq] at hx
                  exact hx
                have hr' : δ.fusedStarOriginalPort e₀
                    ((δ.nonloopFusionIndex e₀).forward ⟨r.position, hjr⟩) = p := by
                  have hx := hr
                  simp [DiagramOver.canonicalPortDecode, hrv, hloop, hjr] at hx
                  exact hx
                have hz := δ.fusedStarOriginalPort_injective e₀ hloop
                  (hq'.trans hr'.symm)
                have hfin : (⟨q.position, hjq⟩ : Fin (δ.nonloopFusionRayCount e₀)) =
                  ⟨r.position, hjr⟩ :=
                  by
                    have h := congrArg (δ.nonloopFusionIndex e₀).backward hz
                    simpa only [(δ.nonloopFusionIndex e₀).leftInv] using h
                exact rayPort_eq_parts q r hvr (congrArg Fin.val hfin)
              · have hx := hr
                simp [DiagramOver.canonicalPortDecode, hrv, hloop, hjr] at hx
            · have hx := hq
              simp [DiagramOver.canonicalPortDecode, hqv, hloop, hjq] at hx

end TranscendentalSyntax.SourceStellar
