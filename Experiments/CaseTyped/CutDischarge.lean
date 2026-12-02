import Experiments.CaseTyped.Composition

/-!
# R_c⁺: cut discharge (H3c, exit item 2)

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. (The full module docstring is written with the last step.)
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

/-! ## Cut discharge (H3c.1) -/

section Discharge

variable {X : RawConstellation signature} {R : LinkRelation}

/-- **`δ` discharges the cut at `Lcut`** (H3c.1; supplied; ledger S0.exec; #58 record 7327471280,
H3c.1: "CutDischarged(K,δ) := for every q in δ.freePorts, if the ray at q is a located site ray
at ℓ then ℓ is not a cut site"): no free port of `δ` carries a site ray at a cut site. The ray of
a port is its original label, the star's own ray at that position, before `outputRay` or freezing.
A site ray at `ℓ` is read with any sign and any payload (`SiteRayAt`). -/
def LinkDiagram.CutDischarged (δ : LinkDiagram X R) (Lcut : StableSite → Prop) : Prop :=
  ∀ q ∈ δ.freePorts, ∀ (b : Bool) (ℓ : StableSite), SiteRayAt (δ.starAt q.1) q.2 b ℓ → ¬ Lcut ℓ

/-- **The statement: cut discharge is invariant under diagram isomorphism** (H3c.1; stated before
its proof, `cutDischargedIsoInvariant_holds`; #58 record 7327471280, H3c.1: "This predicate is
invariant under LinkDiagram.Iso (preservation of star labels/positions and used ports); it needs
neither sorted grounding nor a choice of MGU"): over any constellation, any link relation and any
set of cut sites, two diagrams in one diagram class both discharge the cut or neither does. -/
def cutDischargedIsoInvariant : Prop :=
  ∀ (X : RawConstellation signature) (R : LinkRelation) (Lcut : StableSite → Prop)
    (δ ε : LinkDiagram X R), δ.IsoRel ε → (δ.CutDischarged Lcut ↔ ε.CutDischarged Lcut)

namespace LinkDiagram

variable (δ : LinkDiagram X R)

/-- **A ray of a vertex's star is at a position of that star** (support; ledger S0.psh). -/
theorem lt_of_rayRef_vertex {v : Fin δ.graph.vertexCount} {p : Nat} {x : Term signature}
    (h : X.rayRef (δ.map.vertex v) p = some x) : p < (δ.starAt v).1 := by
  obtain ⟨r, hr, -⟩ := RawConstellation.exists_ray_of_rayRef h
  have hs : δ.starAt v = ⟨r.count, r.star⟩ := Option.get_of_eq_some _ r.found
  rw [hs, ← hr]
  exact r.index.isLt

/-- **Cut discharge, read through the constellation's rays** (support; ledger S0.exec): no port
that ends no edge carries a site ray at a cut site. -/
theorem cutDischarged_iff (Lcut : StableSite → Prop) :
    δ.CutDischarged Lcut ↔ ∀ (v : Fin δ.graph.vertexCount) (p : Nat) (b : Bool) (ℓ : StableSite)
      (t : Term signature), X.rayRef (δ.map.vertex v) p = some (LocalisedStellar.siteRay b ℓ t) →
        ¬ δ.PortUsed v p → ¬ Lcut ℓ := by
  constructor
  · intro h v p b ℓ t hr hnu
    have hp := δ.lt_of_rayRef_vertex hr
    have hray : (δ.starAt v).2 ⟨p, hp⟩ = LocalisedStellar.siteRay b ℓ t := by
      have e := δ.rayRef_starAt v ⟨p, hp⟩
      rw [hr] at e
      exact (Option.some.inj e).symm
    exact h ⟨v, ⟨p, hp⟩⟩ (δ.mem_freePorts.mpr hnu) b ℓ ⟨t, hray⟩
  · intro h q hq b ℓ ⟨t, ht⟩
    have e := δ.rayRef_starAt q.1 q.2
    rw [ht] at e
    exact h q.1 q.2.val b ℓ t e (δ.mem_freePorts.mp hq)

variable {δ}

/-- **An isomorphism carries the used ports** (support; ledger S0.psh): a port ends an edge iff its
image, the same position at the image vertex, does. -/
theorem Iso.portUsed_iff {ε : LinkDiagram X R} (i : δ.Iso ε) (v : Fin δ.graph.vertexCount)
    (p : Nat) : δ.PortUsed v p ↔ ε.PortUsed (i.vertex.forward v) p := by
  constructor
  · rintro ⟨e, b, he⟩
    have hm : mapRayPort i.vertex (δ.map.endPort e b) = ⟨i.vertex.forward v, p⟩ := by
      rw [he]
      rfl
    rcases i.rayLink e with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> cases b
    · exact ⟨i.edge.forward e, false, h₁.symm.trans hm⟩
    · exact ⟨i.edge.forward e, true, h₂.symm.trans hm⟩
    · exact ⟨i.edge.forward e, true, h₁.symm.trans hm⟩
    · exact ⟨i.edge.forward e, false, h₂.symm.trans hm⟩
  · rintro ⟨e', c, he'⟩
    have hl := i.rayLink (i.edge.backward e')
    rw [i.edge.rightInv] at hl
    have key : ∃ b, mapRayPort i.vertex (δ.map.endPort (i.edge.backward e') b) =
        ε.map.endPort e' c := by
      rcases hl with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> cases c
      · exact ⟨false, h₁⟩
      · exact ⟨true, h₂⟩
      · exact ⟨true, h₂⟩
      · exact ⟨false, h₁⟩
    obtain ⟨b, hb⟩ := key
    rw [he'] at hb
    have hv : i.vertex.forward (δ.map.endPort (i.edge.backward e') b).vertex =
        i.vertex.forward v := congrArg RayPort.vertex hb
    have hp : (δ.map.endPort (i.edge.backward e') b).position = p := congrArg RayPort.position hb
    refine ⟨i.edge.backward e', b, ?_⟩
    have hv' := congrArg i.vertex.backward hv
    rw [i.vertex.leftInv, i.vertex.leftInv] at hv'
    rw [← hv', ← hp]

/-- **An isomorphism keeps cut discharge** (support; ledger S0.exec): the two diagrams have the
same stars at corresponding vertices, and the same used ports. -/
theorem Iso.cutDischarged_iff {ε : LinkDiagram X R} (i : δ.Iso ε) (Lcut : StableSite → Prop) :
    δ.CutDischarged Lcut ↔ ε.CutDischarged Lcut := by
  rw [δ.cutDischarged_iff, ε.cutDischarged_iff]
  constructor
  · intro h v' p b ℓ t hr hnu
    refine h (i.vertex.backward v') p b ℓ t ?_ fun hu => hnu ?_
    · rw [i.starLabel, i.vertex.rightInv]
      exact hr
    · have := (i.portUsed_iff (i.vertex.backward v') p).mp hu
      rwa [i.vertex.rightInv] at this
  · intro h v p b ℓ t hr hnu
    refine h (i.vertex.forward v) p b ℓ t ?_ fun hu => hnu ((i.portUsed_iff v p).mpr hu)
    rw [← i.starLabel]
    exact hr

end LinkDiagram

/-- **Cut discharge is invariant under diagram isomorphism** (H3c.1; generated; ledger G1.comp,
given S0.exec; the statement `cutDischargedIsoInvariant`). No typing, no grounding and no most
general unifier enter: the proof reads the isomorphism's star labels and used ports
(`LinkDiagram.Iso.cutDischarged_iff`). -/
theorem cutDischargedIsoInvariant_holds : cutDischargedIsoInvariant :=
  fun _ _ Lcut _ _ ⟨i⟩ => i.cutDischarged_iff Lcut

end Discharge

end TranscendentalSyntax.MLL.CaseTyped
