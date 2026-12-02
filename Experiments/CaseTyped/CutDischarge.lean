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

/-! ## The factors of the cut, either possibly empty (H3c.1) -/

section Factors

/-- **A factor of the wired cut** (support; ledger S0.sequent; #58 record 7327471280, H3c.1:
"Assume only the per-occurrence two-site arrow shape and plain payloads/pads for the factors …
either factor may be empty. ArrowShape alone is insufficient to constrain non-site rays, so
explicitly assume plain pads and plain site payloads"): the per-star arrow shape at the arrows'
placement (`ArrowShape (rootSite 0) (rootSite 1)`), and every ray a site ray with a plain payload
or a plain pad. No star is asked for, so the empty constellation is one
(`plainArrowShape_empty`), and neither typing nor finite support is asked. -/
structure PlainArrowShape (f : RawConstellation signature) : Prop where
  /-- The per-star arrow shape. -/
  shape : ArrowShape (rootSite 0) (rootSite 1) f
  /-- Every ray is a site ray with a plain payload, or a plain pad. -/
  plain : ∀ {k p : Nat} {x : Term signature}, f.rayRef k p = some x →
    PlainTerm x ∨ ∃ (c : Bool) (ℓ : StableSite) (t : Term signature),
      x = LocalisedStellar.siteRay c ℓ t ∧ PlainTerm t

variable {f : RawConstellation signature}

/-- **The rays of a factor** (support; ledger S0.sequent): `+i(π)` at the input, `−o(t)` at the
output, each payload plain, or a plain pad. -/
theorem PlainArrowShape.ray_cases (hf : PlainArrowShape f) {k p : Nat} {x : Term signature}
    (h : f.rayRef k p = some x) :
    (∃ π, x = LocalisedStellar.siteRay true (rootSite 0) π ∧ PlainTerm π) ∨
      (∃ t, x = LocalisedStellar.siteRay false (rootSite 1) t ∧ PlainTerm t) ∨ PlainTerm x := by
  rcases hf.plain h with hp | ⟨c, ℓ, t, rfl, ht⟩
  · exact .inr (.inr hp)
  · rcases hf.shape.sign h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .inl ⟨t, rfl, ht⟩
    · exact .inr (.inl ⟨t, rfl, ht⟩)

/-- **The empty constellation is a factor** (support; ledger S0.sequent): it has no ray. -/
theorem plainArrowShape_empty : PlainArrowShape (emptyConstellation signature) where
  shape :=
    { sign := fun h => by cases h
      input := fun _ hk => absurd hk (not_occurs_empty signature _)
      output := fun _ hk => absurd hk (not_occurs_empty signature _)
      uniq := fun h _ => by cases h }
  plain h := by cases h

/-- **An R_c-shaped arrow is a factor** (support; ledger S0.sequent): its shape and its rays
(`arrowShape_of_rcShaped`, `arrow_rays`). -/
theorem PlainArrowShape.of_rcShaped {S : SortSignature} {κ : Nat → Option (CaseSort S.Base)}
    {a b : Nat} {A B : CaseSort S.Base} (ha : κ a = some A) (hb : κ b = some B)
    (hf : RcShaped κ (arrowPlacement a b) f) : PlainArrowShape f where
  shape := arrowShape_of_rcShaped ha hb hf
  plain h := by
    rcases arrow_rays ha hf h with ⟨π, rfl, hπ⟩ | ⟨t, rfl, ht⟩ | hp
    · exact .inr ⟨true, _, π, rfl, hπ⟩
    · exact .inr ⟨false, _, t, rfl, ht⟩
    · exact .inl hp

/-- **The rays of a relocated factor** (support; ledger S0.sequent): its input and output, moved
to the relocated sites, and its pads; `relocate_arrow_rays` for a factor that need not be
R_c-shaped. -/
theorem PlainArrowShape.relocate_ray_cases (hf : PlainArrowShape f) (ρ : SiteRelocation)
    {j p : Nat} {x : Term signature} (h : (ρ.relocate f).rayRef j p = some x) :
    (∃ π, x = LocalisedStellar.siteRay true (ρ.map (rootSite 0)) π ∧
        f.rayRef j p = some (LocalisedStellar.siteRay true (rootSite 0) π) ∧ PlainTerm π) ∨
      (∃ t, x = LocalisedStellar.siteRay false (ρ.map (rootSite 1)) t ∧
        f.rayRef j p = some (LocalisedStellar.siteRay false (rootSite 1) t) ∧ PlainTerm t) ∨
      (PlainTerm x ∧ f.rayRef j p = some x) := by
  change (f.mapRays ρ.ray).rayRef j p = some x at h
  rw [RawConstellation.rayRef_mapRays] at h
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp h
  rcases hf.ray_cases hy with ⟨π, rfl, hπ⟩ | ⟨t, rfl, ht⟩ | hp
  · exact .inl ⟨π, LocalisedStellar.relocate_siteRay ρ true _ π, hy, hπ⟩
  · exact .inr (.inl ⟨t, LocalisedStellar.relocate_siteRay ρ false _ t, hy, ht⟩)
  · exact .inr (.inr ⟨by rw [ρ.ray_plain hp]; exact hp, by rw [ρ.ray_plain hp]; exact hy⟩)

end Factors

/-! ## The wired-cut union with factors that may be empty, ray by ray -/

section Union

variable {b : Nat} {ρ₀ ρ₁ : SiteRelocation} {f g : RawConstellation signature}

/-- **The cut sites of the union** (support; ledger S0.exec): the roots `2` and `3`, where `f`'s
output and `g`'s input are moved. -/
theorem cutUnion_cutSites_iff {ℓ : StableSite} :
    cutSites (.negAtom b) (2, []) (3, []) ℓ ↔ ℓ = rootSite 2 ∨ ℓ = rootSite 3 :=
  Iff.rfl

/-- **The rays of the cut union of two factors** (support; ledger S0.exec):
`compositeUnion_rayRef_cases`, for factors that need not be R_c-shaped or nonempty. At the
multiples of four, `f`'s input, its output moved to `(2, [])`, and its pads; at `2`, the wire
`[+(2)(X), −(3)(X)]`; at the odd indices, `g`'s input moved to `(3, [])`, its output, and its
pads. -/
theorem cutUnion_ray_cases (hρ : CompositeRelocations ρ₀ ρ₁) (hf : PlainArrowShape f)
    (hg : PlainArrowShape g) {k p : Nat} {x : Term signature}
    (h : (compositeUnion b ρ₀ ρ₁ f g).rayRef k p = some x) :
    (k % 4 = 0 ∧ ((∃ π, x = LocalisedStellar.siteRay true (rootSite 0) π ∧
          f.rayRef (k / 4) p = some (LocalisedStellar.siteRay true (rootSite 0) π) ∧
          PlainTerm π) ∨
        (∃ t, x = LocalisedStellar.siteRay false (rootSite 2) t ∧
          f.rayRef (k / 4) p = some (LocalisedStellar.siteRay false (rootSite 1) t) ∧
          PlainTerm t) ∨
        (PlainTerm x ∧ f.rayRef (k / 4) p = some x))) ∨
      (k = 2 ∧ ((p = 0 ∧ x = LocalisedStellar.siteRay true (rootSite 2) X) ∨
        (p = 1 ∧ x = LocalisedStellar.siteRay false (rootSite 3) X))) ∨
      (k % 2 = 1 ∧ ((∃ u, x = LocalisedStellar.siteRay true (rootSite 3) u ∧
          g.rayRef (k / 2) p = some (LocalisedStellar.siteRay true (rootSite 0) u) ∧
          PlainTerm u) ∨
        (∃ s, x = LocalisedStellar.siteRay false (rootSite 1) s ∧
          g.rayRef (k / 2) p = some (LocalisedStellar.siteRay false (rootSite 1) s) ∧
          PlainTerm s) ∨
        (PlainTerm x ∧ g.rayRef (k / 2) p = some x))) := by
  obtain ⟨h00, h01, h10, h11⟩ := hρ
  unfold compositeUnion at h
  rw [cutUnion_rayRef] at h
  by_cases h₁ : k % 2 = 1
  · rw [ite_eq_left h₁] at h
    refine .inr (.inr ⟨h₁, ?_⟩)
    rcases hg.relocate_ray_cases ρ₁ h with ⟨u, rfl, hu, hpu⟩ | ⟨s, rfl, hs, hps⟩ | ⟨hp, hr⟩
    · exact .inl ⟨u, by rw [h10], hu, hpu⟩
    · exact .inr (.inl ⟨s, by rw [h11], hs, hps⟩)
    · exact .inr (.inr ⟨hp, hr⟩)
  · rw [ite_eq_right h₁] at h
    by_cases h₂ : k % 4 = 0
    · rw [ite_eq_left h₂] at h
      refine .inl ⟨h₂, ?_⟩
      rcases hf.relocate_ray_cases ρ₀ h with ⟨π, rfl, hπ, hpπ⟩ | ⟨t, rfl, ht, hpt⟩ | ⟨hp, hr⟩
      · exact .inl ⟨π, by rw [h00], hπ, hpπ⟩
      · exact .inr (.inl ⟨t, by rw [h01], ht, hpt⟩)
      · exact .inr (.inr ⟨hp, hr⟩)
    · rw [ite_eq_right h₂] at h
      obtain ⟨hj, hp⟩ := wire_negAtom_rayRef b (2, []) (3, []) h
      exact .inr (.inl ⟨by omega, hp⟩)

/-- **The site rays of the cut union, by site** (support; ledger S0.exec): each payload is plain;
at the root `0` only `f`'s inputs, `+`; at the root `1` only `g`'s outputs, `−`; at the cut site
`(2, [])` `f`'s outputs, `−`, and the wire's port `0`, `+`; at the cut site `(3, [])` the wire's
port `1`, `−`, and `g`'s inputs, `+`. -/
theorem cutUnion_siteRay_cases (hρ : CompositeRelocations ρ₀ ρ₁) (hf : PlainArrowShape f)
    (hg : PlainArrowShape g) {k p : Nat} {c : Bool} {ℓ : StableSite} {t : Term signature}
    (h : (compositeUnion b ρ₀ ρ₁ f g).rayRef k p = some (LocalisedStellar.siteRay c ℓ t)) :
    PlainTerm t ∧ ((ℓ = rootSite 0 ∧ c = true ∧ k % 4 = 0) ∨
      (ℓ = rootSite 1 ∧ c = false ∧ k % 2 = 1) ∨ (ℓ = rootSite 2 ∧ c = false ∧ k % 4 = 0) ∨
      (ℓ = rootSite 2 ∧ c = true ∧ k = 2 ∧ p = 0) ∨ (ℓ = rootSite 3 ∧ c = false ∧ k = 2 ∧ p = 1) ∨
      (ℓ = rootSite 3 ∧ c = true ∧ k % 2 = 1)) := by
  rcases cutUnion_ray_cases hρ hf hg h with
    ⟨h₄, ⟨π, he, -, hπ⟩ | ⟨t', he, -, ht'⟩ | ⟨hp, -⟩⟩ | ⟨rfl, ⟨rfl, he⟩ | ⟨rfl, he⟩⟩ |
      ⟨h₂, ⟨u, he, -, hu⟩ | ⟨s, he, -, hs⟩ | ⟨hp, -⟩⟩
  · obtain ⟨rfl, rfl, rfl⟩ := LocalisedStellar.siteRay_inj he
    exact ⟨hπ, .inl ⟨rfl, rfl, h₄⟩⟩
  · obtain ⟨rfl, rfl, rfl⟩ := LocalisedStellar.siteRay_inj he
    exact ⟨ht', .inr (.inr (.inl ⟨rfl, rfl, h₄⟩))⟩
  · exact absurd hp LocalisedStellar.siteRay_not_plain
  · obtain ⟨rfl, rfl, rfl⟩ := LocalisedStellar.siteRay_inj he
    exact ⟨.var 0, .inr (.inr (.inr (.inl ⟨rfl, rfl, rfl, rfl⟩)))⟩
  · obtain ⟨rfl, rfl, rfl⟩ := LocalisedStellar.siteRay_inj he
    exact ⟨.var 0, .inr (.inr (.inr (.inr (.inl ⟨rfl, rfl, rfl, rfl⟩))))⟩
  · obtain ⟨rfl, rfl, rfl⟩ := LocalisedStellar.siteRay_inj he
    exact ⟨hu, .inr (.inr (.inr (.inr (.inr ⟨rfl, rfl, h₂⟩))))⟩
  · obtain ⟨rfl, rfl, rfl⟩ := LocalisedStellar.siteRay_inj he
    exact ⟨hs, .inr (.inl ⟨rfl, rfl, h₂⟩)⟩
  · exact absurd hp LocalisedStellar.siteRay_not_plain

/-- **One ray of each sign and site per star of the cut union** (support; ledger S0.exec): from
the factors' arrow shape (`ArrowShape.uniq`), and the wire's two rays at two sites. -/
theorem cutUnion_ray_unique (hf : PlainArrowShape f) (hg : PlainArrowShape g) {k p p' : Nat} {c : Bool} {ℓ : StableSite} {t t' : Term signature}
    (h : (compositeUnion b ρ₀ ρ₁ f g).rayRef k p = some (LocalisedStellar.siteRay c ℓ t))
    (h' : (compositeUnion b ρ₀ ρ₁ f g).rayRef k p' = some (LocalisedStellar.siteRay c ℓ t')) :
    p = p' := by
  unfold compositeUnion at h h'
  rw [cutUnion_rayRef] at h h'
  by_cases h₁ : k % 2 = 1
  · rw [ite_eq_left h₁] at h h'
    rcases hg.relocate_ray_cases ρ₁ h with ⟨u, he, hu, -⟩ | ⟨s, he, hs, -⟩ | ⟨hp, -⟩ <;>
      rcases hg.relocate_ray_cases ρ₁ h' with ⟨u', he', hu', -⟩ | ⟨s', he', hs', -⟩ | ⟨hp', -⟩
    · exact hg.shape.uniq hu hu'
    · exact absurd ((LocalisedStellar.siteRay_inj he).1.symm.trans
        (LocalisedStellar.siteRay_inj he').1) (by decide)
    · exact absurd hp' LocalisedStellar.siteRay_not_plain
    · exact absurd ((LocalisedStellar.siteRay_inj he).1.symm.trans
        (LocalisedStellar.siteRay_inj he').1) (by decide)
    · exact hg.shape.uniq hs hs'
    · exact absurd hp' LocalisedStellar.siteRay_not_plain
    all_goals exact absurd hp LocalisedStellar.siteRay_not_plain
  · rw [ite_eq_right h₁] at h h'
    by_cases h₂ : k % 4 = 0
    · rw [ite_eq_left h₂] at h h'
      rcases hf.relocate_ray_cases ρ₀ h with ⟨π, he, hπ, -⟩ | ⟨s, he, hs, -⟩ | ⟨hp, -⟩ <;>
        rcases hf.relocate_ray_cases ρ₀ h' with ⟨π', he', hπ', -⟩ | ⟨s', he', hs', -⟩ | ⟨hp', -⟩
      · exact hf.shape.uniq hπ hπ'
      · exact absurd ((LocalisedStellar.siteRay_inj he).1.symm.trans
          (LocalisedStellar.siteRay_inj he').1) (by decide)
      · exact absurd hp' LocalisedStellar.siteRay_not_plain
      · exact absurd ((LocalisedStellar.siteRay_inj he).1.symm.trans
          (LocalisedStellar.siteRay_inj he').1) (by decide)
      · exact hf.shape.uniq hs hs'
      · exact absurd hp' LocalisedStellar.siteRay_not_plain
      all_goals exact absurd hp LocalisedStellar.siteRay_not_plain
    · rw [ite_eq_right h₂] at h h'
      obtain ⟨-, ⟨rfl, he⟩ | ⟨rfl, he⟩⟩ := wire_negAtom_rayRef b (2, []) (3, []) h <;>
        obtain ⟨-, ⟨rfl, he'⟩ | ⟨rfl, he'⟩⟩ := wire_negAtom_rayRef b (2, []) (3, []) h'
      · rfl
      · exact absurd ((LocalisedStellar.siteRay_inj he).1.symm.trans
          (LocalisedStellar.siteRay_inj he').1) (by decide)
      · exact absurd ((LocalisedStellar.siteRay_inj he).1.symm.trans
          (LocalisedStellar.siteRay_inj he').1) (by decide)
      · rfl

/-- **Every link of the cut union joins a factor's cut port to the wire** (support; ledger
S0.exec; H3c.1: "plain pads cannot link, external ports have no opposite sign partner"): `f`'s
output at `(2, [])` to the wire's port `0`, or the wire's port `1` to `g`'s input at `(3, [])`, in
either orientation. -/
theorem cutUnion_link_cases (hρ : CompositeRelocations ρ₀ ρ₁) (hf : PlainArrowShape f)
    (hg : PlainArrowShape g) (d : LinkEdge (compositeUnion b ρ₀ ρ₁ f g) DualD) :
    (d.source % 4 = 0 ∧ (∃ t, d.left.value = LocalisedStellar.siteRay false (rootSite 2) t) ∧
        d.target = 2 ∧ d.right.index.val = 0) ∨
      (d.source = 2 ∧ d.left.index.val = 0 ∧ d.target % 4 = 0 ∧
        ∃ t, d.right.value = LocalisedStellar.siteRay false (rootSite 2) t) ∨
      (d.source = 2 ∧ d.left.index.val = 1 ∧ d.target % 2 = 1 ∧
        ∃ u, d.right.value = LocalisedStellar.siteRay true (rootSite 3) u) ∨
      (d.source % 2 = 1 ∧ (∃ u, d.left.value = LocalisedStellar.siteRay true (rootSite 3) u) ∧
        d.target = 2 ∧ d.right.index.val = 1) := by
  have hl := d.left.rayRef_eq
  have hr := d.right.rayRef_eq
  have hd := d.link
  have site : ∀ {k p : Nat} {x : Term signature},
      (compositeUnion b ρ₀ ρ₁ f g).rayRef k p = some x → ¬ PlainTerm x →
        ∃ c ℓ t, x = LocalisedStellar.siteRay c ℓ t := by
    intro k p x h hnp
    rcases cutUnion_ray_cases hρ hf hg h with
      ⟨-, ⟨π, he, -⟩ | ⟨t, he, -⟩ | ⟨hp, -⟩⟩ | ⟨-, ⟨-, he⟩ | ⟨-, he⟩⟩ |
        ⟨-, ⟨u, he, -⟩ | ⟨s, he, -⟩ | ⟨hp, -⟩⟩
    all_goals first | exact ⟨_, _, _, he⟩ | exact absurd hp hnp
  obtain ⟨c, ℓ, t, hx⟩ := site hl fun hp => LocalisedStellar.not_dual_plain_left hp hd
  obtain ⟨c', ℓ', u, hy⟩ := site hr fun hp => LocalisedStellar.not_dual_plain_right hp hd
  rw [hx] at hl hd
  rw [hy] at hr hd
  obtain ⟨ht, hcl⟩ := cutUnion_siteRay_cases hρ hf hg hl
  obtain ⟨hu, hcr⟩ := cutUnion_siteRay_cases hρ hf hg hr
  obtain ⟨hc, rfl, -⟩ := (LocalisedStellar.dual_siteRay_iff ht hu).mp hd
  rcases hcl with ⟨rfl, rfl, h1⟩ | ⟨rfl, rfl, h1⟩ | ⟨rfl, rfl, h1⟩ | ⟨rfl, rfl, h1, hp1⟩ |
      ⟨rfl, rfl, h1, hp1⟩ | ⟨rfl, rfl, h1⟩ <;>
    rcases hcr with ⟨hℓ, rfl, h2⟩ | ⟨hℓ, rfl, h2⟩ | ⟨hℓ, rfl, h2⟩ | ⟨hℓ, rfl, h2, hp2⟩ |
      ⟨hℓ, rfl, h2, hp2⟩ | ⟨hℓ, rfl, h2⟩
  all_goals first
    | exact absurd hℓ (by decide)
    | exact absurd hc (by decide)
    | exact .inl ⟨h1, ⟨t, hx⟩, h2, hp2⟩
    | exact .inr (.inl ⟨h1, hp1, h2, ⟨u, hy⟩⟩)
    | exact .inr (.inr (.inl ⟨h1, hp1, h2, ⟨u, hy⟩⟩))
    | exact .inr (.inr (.inr ⟨h1, ⟨t, hx⟩, h2, hp2⟩))

/-- **Every edge of a diagram of the cut union joins the wire to a factor's cut port** (support;
ledger S0.exec): one end, `c`, is at a vertex of the wire `2`, at its port `0` with the other end
at a cut ray `−(2)(t)` of a star of `f`, or at its port `1` with the other end at a cut ray
`+(3)(u)` of a star of `g`. -/
theorem cutUnion_edge_cases (hρ : CompositeRelocations ρ₀ ρ₁) (hf : PlainArrowShape f)
    (hg : PlainArrowShape g) (δ : LinkDiagram (compositeUnion b ρ₀ ρ₁ f g) DualD)
    (e : Fin δ.graph.edgeCount) :
    ∃ c : Bool, δ.map.vertex (δ.map.endPort e c).vertex = 2 ∧
      (((δ.map.endPort e c).position = 0 ∧ δ.map.vertex (δ.map.endPort e (!c)).vertex % 4 = 0 ∧
          ∃ t, (compositeUnion b ρ₀ ρ₁ f g).rayRef (δ.map.vertex (δ.map.endPort e (!c)).vertex)
            (δ.map.endPort e (!c)).position =
              some (LocalisedStellar.siteRay false (rootSite 2) t)) ∨
        ((δ.map.endPort e c).position = 1 ∧ δ.map.vertex (δ.map.endPort e (!c)).vertex % 2 = 1 ∧
          ∃ u, (compositeUnion b ρ₀ ρ₁ f g).rayRef (δ.map.vertex (δ.map.endPort e (!c)).vertex)
            (δ.map.endPort e (!c)).position =
              some (LocalisedStellar.siteRay true (rootSite 3) u))) := by
  have hs : δ.map.vertex (δ.map.endPort e false).vertex = (δ.map.edge e).source :=
    (δ.map.preservesSource e).symm
  have ht : δ.map.vertex (δ.map.endPort e true).vertex = (δ.map.edge e).target :=
    (δ.map.preservesTarget e).symm
  have rs := δ.rayRef_endPort e false
  have rt := δ.rayRef_endPort e true
  rcases cutUnion_link_cases hρ hf hg (δ.map.edge e) with
    ⟨h1, ⟨t, hx⟩, h2, hp2⟩ | ⟨h1, hp1, h2, ⟨t, hy⟩⟩ | ⟨h1, hp1, h2, ⟨u, hy⟩⟩ |
      ⟨h1, ⟨u, hx⟩, h2, hp2⟩
  · refine ⟨true, by rw [ht, h2], .inl ⟨hp2, by rw [Bool.not_true, hs]; exact h1, t, ?_⟩⟩
    rw [Bool.not_true, rs]
    exact congrArg some hx
  · refine ⟨false, by rw [hs, h1], .inl ⟨hp1, by rw [Bool.not_false, ht]; exact h2, t, ?_⟩⟩
    rw [Bool.not_false, rt]
    exact congrArg some hy
  · refine ⟨false, by rw [hs, h1], .inr ⟨hp1, by rw [Bool.not_false, ht]; exact h2, u, ?_⟩⟩
    rw [Bool.not_false, rt]
    exact congrArg some hy
  · refine ⟨true, by rw [ht, h2], .inr ⟨hp2, by rw [Bool.not_true, hs]; exact h1, u, ?_⟩⟩
    rw [Bool.not_true, rs]
    exact congrArg some hx

/-- **An end of an edge at the wire** (support; ledger S0.exec): it is the wire's port `0` and the
other end an `f` star's cut ray, or its port `1` and the other end a `g` star's cut ray. -/
theorem cutUnion_wire_end (hρ : CompositeRelocations ρ₀ ρ₁) (hf : PlainArrowShape f)
    (hg : PlainArrowShape g) (δ : LinkDiagram (compositeUnion b ρ₀ ρ₁ f g) DualD)
    (e : Fin δ.graph.edgeCount) (c : Bool) (hc : δ.map.vertex (δ.map.endPort e c).vertex = 2) :
    ((δ.map.endPort e c).position = 0 ∧ δ.map.vertex (δ.map.endPort e (!c)).vertex % 4 = 0 ∧
        ∃ t, (compositeUnion b ρ₀ ρ₁ f g).rayRef (δ.map.vertex (δ.map.endPort e (!c)).vertex)
          (δ.map.endPort e (!c)).position =
            some (LocalisedStellar.siteRay false (rootSite 2) t)) ∨
      ((δ.map.endPort e c).position = 1 ∧ δ.map.vertex (δ.map.endPort e (!c)).vertex % 2 = 1 ∧
        ∃ u, (compositeUnion b ρ₀ ρ₁ f g).rayRef (δ.map.vertex (δ.map.endPort e (!c)).vertex)
          (δ.map.endPort e (!c)).position =
            some (LocalisedStellar.siteRay true (rootSite 3) u)) := by
  obtain ⟨c', hc', hcase⟩ := cutUnion_edge_cases hρ hf hg δ e
  by_cases hcc : c' = c
  · subst hcc
    exact hcase
  · have hnc : c = !c' := by cases c <;> cases c' <;> simp_all
    subst hnc
    rcases hcase with ⟨-, h4, -⟩ | ⟨-, h2, -⟩ <;> omega

/-- **An end of an edge off the wire** (support; ledger S0.exec): the other end is at the wire, and
this end is an `f` star's cut ray, facing the wire's port `0`, or a `g` star's cut ray, facing its
port `1`. -/
theorem cutUnion_factor_end (hρ : CompositeRelocations ρ₀ ρ₁) (hf : PlainArrowShape f)
    (hg : PlainArrowShape g) (δ : LinkDiagram (compositeUnion b ρ₀ ρ₁ f g) DualD)
    (e : Fin δ.graph.edgeCount) (c : Bool) (hc : δ.map.vertex (δ.map.endPort e c).vertex ≠ 2) :
    δ.map.vertex (δ.map.endPort e (!c)).vertex = 2 ∧
      (((δ.map.endPort e (!c)).position = 0 ∧ δ.map.vertex (δ.map.endPort e c).vertex % 4 = 0 ∧
          ∃ t, (compositeUnion b ρ₀ ρ₁ f g).rayRef (δ.map.vertex (δ.map.endPort e c).vertex)
            (δ.map.endPort e c).position = some (LocalisedStellar.siteRay false (rootSite 2) t)) ∨
        ((δ.map.endPort e (!c)).position = 1 ∧ δ.map.vertex (δ.map.endPort e c).vertex % 2 = 1 ∧
          ∃ u, (compositeUnion b ρ₀ ρ₁ f g).rayRef (δ.map.vertex (δ.map.endPort e c).vertex)
            (δ.map.endPort e c).position = some (LocalisedStellar.siteRay true (rootSite 3) u))) := by
  obtain ⟨c', hc', hcase⟩ := cutUnion_edge_cases hρ hf hg δ e
  by_cases hcc : c' = c
  · subst hcc
    exact absurd hc' hc
  · have hnc : c' = !c := by cases c <;> cases c' <;> simp_all
    subst hnc
    rw [Bool.not_not] at hcase
    exact ⟨hc', hcase⟩

/-- **Every vertex is the wire or joined to it** (support; ledger S0.exec; H3c.1: "Each attached
factor is a leaf, so the wire and its neighbors exhaust the connected graph"): in a diagram of the
cut union with a wire vertex `w`, every other vertex is a factor's star, joined to `w` by an edge.
By connectivity: a factor's star has one linkable port, so one edge. -/
theorem cutUnion_joined (hρ : CompositeRelocations ρ₀ ρ₁) (hf : PlainArrowShape f)
    (hg : PlainArrowShape g) (δ : LinkDiagram (compositeUnion b ρ₀ ρ₁ f g) DualD)
    {w : Fin δ.graph.vertexCount} (hw : δ.map.vertex w = 2) (v : Fin δ.graph.vertexCount) :
    v = w ∨ ∃ (e : Fin δ.graph.edgeCount) (c : Bool), (δ.map.endPort e c).vertex = w ∧
      (δ.map.endPort e (!c)).vertex = v ∧ δ.map.vertex v ≠ 2 := by
  let J : Fin δ.graph.vertexCount → Prop := fun x => x = w ∨
    ∃ (e : Fin δ.graph.edgeCount) (c : Bool), (δ.map.endPort e c).vertex = w ∧
      (δ.map.endPort e (!c)).vertex = x ∧ δ.map.vertex x ≠ 2
  have step : ∀ (e : Fin δ.graph.edgeCount) (u u' : Fin δ.graph.vertexCount),
      ((u = δ.graph.source e ∧ u' = δ.graph.target e) ∨
        (u = δ.graph.target e ∧ u' = δ.graph.source e)) → J u → J u' := by
    intro e u u' hadj hu
    obtain ⟨c₁, hc₁, hc₁'⟩ : ∃ c₁, (δ.map.endPort e c₁).vertex = u ∧
        (δ.map.endPort e (!c₁)).vertex = u' := by
      rcases hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨false, rfl, rfl⟩
      · exact ⟨true, rfl, rfl⟩
    rcases hu with rfl | ⟨e₀, c₀, he₀, he₀', hne⟩
    · have hwire : δ.map.vertex (δ.map.endPort e c₁).vertex = 2 := by rw [hc₁]; exact hw
      refine .inr ⟨e, c₁, hc₁, hc₁', ?_⟩
      rw [← hc₁']
      rcases cutUnion_wire_end hρ hf hg δ e c₁ hwire with ⟨-, h4, -⟩ | ⟨-, h2, -⟩ <;> omega
    · have hu₁ : δ.map.vertex (δ.map.endPort e c₁).vertex ≠ 2 := by rw [hc₁]; exact hne
      have hu₀ : δ.map.vertex (δ.map.endPort e₀ (!c₀)).vertex ≠ 2 := by rw [he₀']; exact hne
      obtain ⟨-, hcase₁⟩ := cutUnion_factor_end hρ hf hg δ e c₁ hu₁
      obtain ⟨-, hcase₀⟩ := cutUnion_factor_end hρ hf hg δ e₀ (!c₀) hu₀
      rw [hc₁] at hcase₁
      rw [he₀'] at hcase₀
      have hpos : (δ.map.endPort e c₁).position = (δ.map.endPort e₀ (!c₀)).position := by
        rcases hcase₁ with ⟨-, h4, t, ht⟩ | ⟨-, h2, t, ht⟩ <;>
          rcases hcase₀ with ⟨-, h4', t', ht'⟩ | ⟨-, h2', t', ht'⟩
        · exact cutUnion_ray_unique hf hg ht ht'
        · omega
        · omega
        · exact cutUnion_ray_unique hf hg ht ht'
      have hport : δ.map.endPort e c₁ = δ.map.endPort e₀ (!c₀) :=
        RayPort.ext (hc₁.trans he₀'.symm) hpos
      obtain ⟨rfl, hcc⟩ := δ.rayInjective e e₀ c₁ (!c₀) hport
      left
      rw [← hc₁', hcc, Bool.not_not]
      exact he₀
  have hwalk : ∀ {a a' : Fin δ.graph.vertexCount}, FiniteMultigraph.Walk δ.graph a a' →
      J a → J a' := by
    intro a a' hwk
    induction hwk with
    | refl _ => exact id
    | step e hadj _ ih => exact fun ha => ih (step e _ _ hadj ha)
  exact hwalk (δ.connected.2 w v) (.inl rfl)

/-- **The slot of a star of the cut union** (support; ledger S0.exec): `0` for `f`'s stars, `1` for
the wire, `2` for `g`'s stars (`oneCutSlot`, from the copy law's one-cut composites). -/
theorem cutUnion_slot_cases {k : Nat} (h : (compositeUnion b ρ₀ ρ₁ f g k).isSome = true) :
    (oneCutSlot k = 0 ↔ k % 4 = 0) ∧ (oneCutSlot k = 1 ↔ k = 2) ∧
      (oneCutSlot k = 2 ↔ k % 2 = 1) := by
  rcases compositeUnion_slot_of_isSome h with ⟨h0, h₄, -⟩ | ⟨h1, rfl⟩ | ⟨h2, h₁, -⟩
  · rw [h0]
    exact ⟨⟨fun _ => h₄, fun _ => rfl⟩, ⟨fun h => absurd h (by decide), fun h => by omega⟩,
      ⟨fun h => absurd h (by decide), fun h => by omega⟩⟩
  · exact ⟨⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩, ⟨fun _ => rfl,
      fun _ => rfl⟩, ⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩⟩
  · rw [h2]
    exact ⟨⟨fun h => absurd h (by decide), fun h => by omega⟩, ⟨fun h => absurd h (by decide),
      fun h => by omega⟩, ⟨fun _ => h₁, fun _ => rfl⟩⟩

/-- **One vertex per slot, in every diagram of the cut union** (support; ledger S0.exec; H3c.1:
"the diagram contains exactly one wire vertex and at most one f and at most one g vertex"): two
vertices whose stars are in one slot are one. With a wire vertex, every other vertex is joined to
it (`cutUnion_joined`), an `f` star at its port `0` and a `g` star at its port `1`, one edge each by
ray-injectivity; without one there is no edge, so one vertex. Saturation is not needed. -/
theorem cutUnion_vertex_eq_of_slot (hρ : CompositeRelocations ρ₀ ρ₁) (hf : PlainArrowShape f)
    (hg : PlainArrowShape g) (δ : LinkDiagram (compositeUnion b ρ₀ ρ₁ f g) DualD)
    {v v' : Fin δ.graph.vertexCount}
    (h : oneCutSlot (δ.map.vertex v) = oneCutSlot (δ.map.vertex v')) : v = v' := by
  have sv := cutUnion_slot_cases (δ.map.vertexDefined v)
  have sv' := cutUnion_slot_cases (δ.map.vertexDefined v')
  by_cases hw : ∃ w, δ.map.vertex w = 2
  · obtain ⟨w, hw⟩ := hw
    -- the port of `w` at which a joined vertex hangs is fixed by its slot
    have port : ∀ x, x ≠ w → ∃ (e : Fin δ.graph.edgeCount) (c : Bool),
        δ.map.endPort e c = ⟨w, if δ.map.vertex x % 4 = 0 then 0 else 1⟩ ∧
          (δ.map.endPort e (!c)).vertex = x := by
      intro x hx
      rcases cutUnion_joined hρ hf hg δ hw x with h' | ⟨e, c, he, he', hne⟩
      · exact absurd h' hx
      · have hwire : δ.map.vertex (δ.map.endPort e c).vertex = 2 := by rw [he]; exact hw
        refine ⟨e, c, RayPort.ext he ?_, he'⟩
        rcases cutUnion_wire_end hρ hf hg δ e c hwire with ⟨hp, h4, -⟩ | ⟨hp, h2, -⟩
        · rw [he'] at h4
          rw [hp, ite_eq_left h4]
        · rw [he'] at h2
          rw [hp, ite_eq_right (show ¬ δ.map.vertex x % 4 = 0 by omega)]
    have isw : ∀ x, δ.map.vertex x = 2 → x = w := fun x hx => by
      rcases cutUnion_joined hρ hf hg δ hw x with h' | ⟨-, -, -, -, hne⟩
      · exact h'
      · exact absurd hx hne
    by_cases hv2 : δ.map.vertex v = 2
    · have hv'2 : δ.map.vertex v' = 2 := sv'.2.1.mp (h ▸ sv.2.1.mpr hv2)
      rw [isw v hv2, isw v' hv'2]
    · have hv'2 : δ.map.vertex v' ≠ 2 := fun h' => hv2 (sv.2.1.mp (h.symm ▸ sv'.2.1.mpr h'))
      have hvw : v ≠ w := fun h' => hv2 (h' ▸ hw)
      have hv'w : v' ≠ w := fun h' => hv'2 (h' ▸ hw)
      obtain ⟨e, c, he, he'⟩ := port v hvw
      obtain ⟨e', c', hd, hd'⟩ := port v' hv'w
      have hidx : (if δ.map.vertex v % 4 = 0 then 0 else 1) =
          (if δ.map.vertex v' % 4 = 0 then 0 else 1) := by
        by_cases h4 : δ.map.vertex v % 4 = 0
        · rw [ite_eq_left h4, ite_eq_left (sv'.1.mp (h ▸ sv.1.mpr h4))]
        · rw [ite_eq_right h4,
            ite_eq_right fun h4' => h4 (sv.1.mp (h.symm ▸ sv'.1.mpr h4'))]
      rw [hidx] at he
      obtain ⟨rfl, rfl⟩ := δ.rayInjective e e' c c' (he.trans hd.symm)
      exact he'.symm.trans hd'
  · -- no wire vertex: no edge, so the walk from `v` to `v'` is trivial
    have hnoedge : δ.graph.edgeCount = 0 := by
      refine Nat.eq_zero_of_not_pos fun hpos => hw ?_
      obtain ⟨c, hc, -⟩ := cutUnion_edge_cases hρ hf hg δ ⟨0, hpos⟩
      exact ⟨_, hc⟩
    cases δ.connected.2 v v' with
    | refl _ => rfl
    | step e _ _ => exact absurd e.isLt (by omega)

/-- **The rays of a star of `f` in the cut union** (support; ledger S0.exec): its input `+(0)(π)`
and its cut ray, its output moved to `−(2)(t)`. -/
theorem cutUnion_first_rays (hρ : CompositeRelocations ρ₀ ρ₁) (hf : PlainArrowShape f) {k : Nat}
    (hk : Occurs f k) :
    (∃ p π, (compositeUnion b ρ₀ ρ₁ f g).rayRef (4 * k) p =
        some (LocalisedStellar.siteRay true (rootSite 0) π)) ∧
      ∃ p t, (compositeUnion b ρ₀ ρ₁ f g).rayRef (4 * k) p =
        some (LocalisedStellar.siteRay false (rootSite 2) t) := by
  obtain ⟨p, π, hp⟩ := hf.shape.input k hk
  obtain ⟨q, t, hq⟩ := hf.shape.output k hk
  refine ⟨⟨p, π, ?_⟩, ⟨q, t, ?_⟩⟩
  · rw [compositeUnion_rayRef_first, ← hρ.1]
    exact relocate_rayRef_siteRay ρ₀ hp
  · rw [compositeUnion_rayRef_first, ← hρ.2.1]
    exact relocate_rayRef_siteRay ρ₀ hq

/-- **The rays of a star of `g` in the cut union** (support; ledger S0.exec): its cut ray, its input
moved to `+(3)(u)`, and its output `−(1)(s)`. -/
theorem cutUnion_second_rays (hρ : CompositeRelocations ρ₀ ρ₁) (hg : PlainArrowShape g) {j : Nat}
    (hj : Occurs g j) :
    (∃ q u, (compositeUnion b ρ₀ ρ₁ f g).rayRef (2 * j + 1) q =
        some (LocalisedStellar.siteRay true (rootSite 3) u)) ∧
      ∃ q s, (compositeUnion b ρ₀ ρ₁ f g).rayRef (2 * j + 1) q =
        some (LocalisedStellar.siteRay false (rootSite 1) s) := by
  obtain ⟨p, u, hp⟩ := hg.shape.input j hj
  obtain ⟨q, s, hq⟩ := hg.shape.output j hj
  refine ⟨⟨p, u, ?_⟩, ⟨q, s, ?_⟩⟩
  · rw [compositeUnion_rayRef_second, ← hρ.2.2.1]
    exact relocate_rayRef_siteRay ρ₁ hp
  · rw [compositeUnion_rayRef_second, ← hρ.2.2.2]
    exact relocate_rayRef_siteRay ρ₁ hq

/-- **A link of two rays of the cut union is a linkable port** (support; ledger S0.psh): the end
`out` of an edge of the dependency multigraph at the vertex's star and position. -/
theorem cutUnion_linkable_of_rays (δ : LinkDiagram (compositeUnion b ρ₀ ρ₁ f g) DualD)
    {v : Fin δ.graph.vertexCount} {p k' p' : Nat} {x y : Term signature}
    (hx : (compositeUnion b ρ₀ ρ₁ f g).rayRef (δ.map.vertex v) p = some x)
    (hy : (compositeUnion b ρ₀ ρ₁ f g).rayRef k' p' = some y) (hd : DualD x y) :
    δ.Linkable ⟨v, p⟩ := by
  obtain ⟨r₁, hr₁, hv₁⟩ := RawConstellation.exists_ray_of_rayRef hx
  obtain ⟨r₂, -, hv₂⟩ := RawConstellation.exists_ray_of_rayRef hy
  exact ⟨true, ⟨_, _, r₁, r₂, by rw [hv₁, hv₂]; exact hd⟩, rfl, hr₁⟩

/-- **A factor's cut ray is linkable** (support; ledger S0.exec; H3c.1: "each factor's cut port has
the wire's variable as a unifiable partner"): at a factor's star, off the wire, a ray at a cut
site is `−(2)(t)`, which faces the wire's `+(2)(X)`, or `+(3)(u)`, which faces its `−(3)(X)`,
whatever `t` and `u`, since `X` unifies with every payload. -/
theorem cutUnion_linkable_cutRay (hρ : CompositeRelocations ρ₀ ρ₁) (hf : PlainArrowShape f)
    (hg : PlainArrowShape g) (δ : LinkDiagram (compositeUnion b ρ₀ ρ₁ f g) DualD)
    {v : Fin δ.graph.vertexCount} (hv : δ.map.vertex v ≠ 2) {p : Nat} {c : Bool}
    {ℓ : StableSite} {t : Term signature}
    (h : (compositeUnion b ρ₀ ρ₁ f g).rayRef (δ.map.vertex v) p =
      some (LocalisedStellar.siteRay c ℓ t)) (hℓ : ℓ = rootSite 2 ∨ ℓ = rootSite 3) :
    δ.Linkable ⟨v, p⟩ := by
  obtain ⟨ht, hcases⟩ := cutUnion_siteRay_cases hρ hf hg h
  rcases hcases with ⟨rfl, -, -⟩ | ⟨rfl, -, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, hk, -⟩ |
      ⟨rfl, rfl, hk, -⟩ | ⟨rfl, rfl, -⟩
  · exact absurd hℓ (by decide)
  · exact absurd hℓ (by decide)
  · exact cutUnion_linkable_of_rays δ h compositeUnion_rayRef_wire_zero
      ((LocalisedStellar.dual_siteRay_iff ht (.var 0)).mpr
        ⟨rfl, rfl, (LocalisedStellar.unifiable_X t).symm⟩)
  · exact absurd hk hv
  · exact absurd hk hv
  · exact cutUnion_linkable_of_rays δ h compositeUnion_rayRef_wire_one
      ((LocalisedStellar.dual_siteRay_iff ht (.var 0)).mpr
        ⟨rfl, rfl, (LocalisedStellar.unifiable_X t).symm⟩)

/-- **The wire's port `0` is linkable when `f` has a star, and its port `1` when `g` has one**
(support; ledger S0.exec; H3c.1: "If a side is nonempty its wire port has a static partner and
must be used, whether or not the two equations are jointly solvable"). -/
theorem cutUnion_linkable_wire (hρ : CompositeRelocations ρ₀ ρ₁) (hf : PlainArrowShape f)
    (hg : PlainArrowShape g) (δ : LinkDiagram (compositeUnion b ρ₀ ρ₁ f g) DualD)
    {w : Fin δ.graph.vertexCount} (hw : δ.map.vertex w = 2) :
    ((∃ k, Occurs f k) → δ.Linkable ⟨w, 0⟩) ∧ ((∃ j, Occurs g j) → δ.Linkable ⟨w, 1⟩) := by
  refine ⟨fun ⟨k, hk⟩ => ?_, fun ⟨j, hj⟩ => ?_⟩
  · obtain ⟨-, q, t, hq⟩ := cutUnion_first_rays (b := b) (g := g) hρ hf hk
    have ht := (cutUnion_siteRay_cases hρ hf hg hq).1
    refine cutUnion_linkable_of_rays δ (by rw [hw]; exact compositeUnion_rayRef_wire_zero) hq
      ((LocalisedStellar.dual_siteRay_iff (.var 0) ht).mpr ⟨rfl, rfl, LocalisedStellar.unifiable_X t⟩)
  · obtain ⟨⟨q, u, hq⟩, -⟩ := cutUnion_second_rays (b := b) (f := f) hρ hg hj
    have hu := (cutUnion_siteRay_cases hρ hf hg hq).1
    refine cutUnion_linkable_of_rays δ (by rw [hw]; exact compositeUnion_rayRef_wire_one) hq
      ((LocalisedStellar.dual_siteRay_iff (.var 0) hu).mpr ⟨rfl, rfl, LocalisedStellar.unifiable_X u⟩)

/-- **The linkable ports of the cut union** (support; ledger S0.exec): a factor's cut ray, or the
wire's port `0` when `f` has a star, or its port `1` when `g` has one. The external rays and the
pads have no partner. -/
theorem cutUnion_linkable_cases (hρ : CompositeRelocations ρ₀ ρ₁) (hf : PlainArrowShape f)
    (hg : PlainArrowShape g) (δ : LinkDiagram (compositeUnion b ρ₀ ρ₁ f g) DualD)
    {v : Fin δ.graph.vertexCount} {p : Nat} (h : δ.Linkable ⟨v, p⟩) :
    (∃ t, (compositeUnion b ρ₀ ρ₁ f g).rayRef (δ.map.vertex v) p =
        some (LocalisedStellar.siteRay false (rootSite 2) t)) ∨
      (∃ u, (compositeUnion b ρ₀ ρ₁ f g).rayRef (δ.map.vertex v) p =
        some (LocalisedStellar.siteRay true (rootSite 3) u)) ∨
      (δ.map.vertex v = 2 ∧ p = 0 ∧ ∃ k, Occurs f k) ∨
      (δ.map.vertex v = 2 ∧ p = 1 ∧ ∃ j, Occurs g j) := by
  obtain ⟨out, d, hv, hp⟩ := h
  have occF : ∀ {k : Nat}, k % 4 = 0 → Occurs (compositeUnion b ρ₀ ρ₁ f g) k →
      ∃ k', Occurs f k' := fun {k} h4 hk => by
    rcases compositeUnion_isSome hk with ⟨-, hk'⟩ | rfl | ⟨h1, -⟩
    · exact ⟨_, hk'⟩
    · exact absurd h4 (by decide)
    · omega
  have occG : ∀ {k : Nat}, k % 2 = 1 → Occurs (compositeUnion b ρ₀ ρ₁ f g) k →
      ∃ j', Occurs g j' := fun {k} h1 hk => by
    rcases compositeUnion_isSome hk with ⟨h4, -⟩ | rfl | ⟨-, hk'⟩
    · omega
    · exact absurd h1 (by decide)
    · exact ⟨_, hk'⟩
  have hl := d.left.rayRef_eq
  have hr := d.right.rayRef_eq
  rcases cutUnion_link_cases hρ hf hg d with
    ⟨h1, ⟨t, hx⟩, h2, hp2⟩ | ⟨h1, hp1, h2, ⟨t, hy⟩⟩ | ⟨h1, hp1, h2, ⟨u, hy⟩⟩ |
      ⟨h1, ⟨u, hx⟩, h2, hp2⟩ <;> cases out <;> simp only [cond] at hv hp
  · exact .inr (.inr (.inl ⟨by rw [← hv, h2], by rw [← hp, hp2],
      occF h1 (LinkDiagram.occurs_of_indexedRay d.left)⟩))
  · refine .inl ⟨t, ?_⟩
    rw [← hv, ← hp, ← hx]
    exact hl
  · refine .inl ⟨t, ?_⟩
    rw [← hv, ← hp, ← hy]
    exact hr
  · exact .inr (.inr (.inl ⟨by rw [← hv, h1], by rw [← hp, hp1],
      occF h2 (LinkDiagram.occurs_of_indexedRay d.right)⟩))
  · refine .inr (.inl ⟨u, ?_⟩)
    rw [← hv, ← hp, ← hy]
    exact hr
  · exact .inr (.inr (.inr ⟨by rw [← hv, h1], by rw [← hp, hp1],
      occG h2 (LinkDiagram.occurs_of_indexedRay d.right)⟩))
  · exact .inr (.inr (.inr ⟨by rw [← hv, h2], by rw [← hp, hp2],
      occG h1 (LinkDiagram.occurs_of_indexedRay d.left)⟩))
  · refine .inr (.inl ⟨u, ?_⟩)
    rw [← hv, ← hp, ← hx]
    exact hl

/-- **The used ports of a diagram of the cut union** (support; ledger S0.exec): a factor's cut
ray, or one of the wire's two ports. -/
theorem cutUnion_portUsed_cases (hρ : CompositeRelocations ρ₀ ρ₁) (hf : PlainArrowShape f)
    (hg : PlainArrowShape g) (δ : LinkDiagram (compositeUnion b ρ₀ ρ₁ f g) DualD)
    {v : Fin δ.graph.vertexCount} {p : Nat} (h : δ.PortUsed v p) :
    (∃ t, (compositeUnion b ρ₀ ρ₁ f g).rayRef (δ.map.vertex v) p =
        some (LocalisedStellar.siteRay false (rootSite 2) t)) ∨
      (∃ u, (compositeUnion b ρ₀ ρ₁ f g).rayRef (δ.map.vertex v) p =
        some (LocalisedStellar.siteRay true (rootSite 3) u)) ∨
      (δ.map.vertex v = 2 ∧ (p = 0 ∨ p = 1)) := by
  obtain ⟨e, c, he⟩ := h
  by_cases hc : δ.map.vertex (δ.map.endPort e c).vertex = 2
  · rcases cutUnion_wire_end hρ hf hg δ e c hc with ⟨hp, -⟩ | ⟨hp, -⟩
    · rw [he] at hc hp
      exact .inr (.inr ⟨hc, .inl hp⟩)
    · rw [he] at hc hp
      exact .inr (.inr ⟨hc, .inr hp⟩)
  · obtain ⟨-, ⟨-, -, t, ht⟩ | ⟨-, -, u, hu⟩⟩ := cutUnion_factor_end hρ hf hg δ e c hc
    · rw [he] at ht
      exact .inl ⟨t, ht⟩
    · rw [he] at hu
      exact .inr (.inl ⟨u, hu⟩)

/-- **A saturated diagram of the cut union has a wire vertex** (support; ledger S0.exec; H3c.1:
"Any factor vertex therefore reaches a wire"): a vertex at a factor's star has its cut ray, which
is linkable, so used, by an edge whose other end is at the wire. -/
theorem cutUnion_exists_wire (hρ : CompositeRelocations ρ₀ ρ₁) (hf : PlainArrowShape f)
    (hg : PlainArrowShape g) {δ : LinkDiagram (compositeUnion b ρ₀ ρ₁ f g) DualD}
    (hsat : δ.Saturated) : ∃ w, δ.map.vertex w = 2 := by
  let v₀ : Fin δ.graph.vertexCount := ⟨0, δ.connected.1⟩
  by_cases h2 : δ.map.vertex v₀ = 2
  · exact ⟨v₀, h2⟩
  · obtain ⟨p, c, ℓ, t, hr, hℓ⟩ : ∃ p c ℓ t, (compositeUnion b ρ₀ ρ₁ f g).rayRef
        (δ.map.vertex v₀) p = some (LocalisedStellar.siteRay c ℓ t) ∧
          (ℓ = rootSite 2 ∨ ℓ = rootSite 3) := by
      rcases compositeUnion_isSome (δ.map.vertexDefined v₀) with ⟨h4, hk⟩ | h | ⟨h1, hk⟩
      · obtain ⟨-, p, t, hp⟩ := cutUnion_first_rays (b := b) (g := g) hρ hf hk
        rw [show 4 * (δ.map.vertex v₀ / 4) = δ.map.vertex v₀ by omega] at hp
        exact ⟨p, false, _, t, hp, .inl rfl⟩
      · exact absurd h h2
      · obtain ⟨⟨q, u, hq⟩, -⟩ := cutUnion_second_rays (b := b) (f := f) hρ hg hk
        rw [show 2 * (δ.map.vertex v₀ / 2) + 1 = δ.map.vertex v₀ by omega] at hq
        exact ⟨q, true, _, u, hq, .inr rfl⟩
    obtain ⟨e, c', he⟩ := hsat ⟨v₀, p⟩ (cutUnion_linkable_cutRay hρ hf hg δ h2 hr hℓ)
    have hne : δ.map.vertex (δ.map.endPort e c').vertex ≠ 2 := by rw [he]; exact h2
    exact ⟨_, (cutUnion_factor_end hρ hf hg δ e c' hne).1⟩

/-- **An `f` vertex iff `f` has a star, a `g` vertex iff `g` has one** (support; ledger S0.exec;
H3c.1: "it contains an f vertex iff f has an occurrence, likewise g"), in a saturated diagram: a
star of `f` makes the wire's port `0` linkable (`cutUnion_linkable_wire`), so used, by an edge to an
`f` vertex. -/
theorem cutUnion_exists_factor_iff (hρ : CompositeRelocations ρ₀ ρ₁) (hf : PlainArrowShape f)
    (hg : PlainArrowShape g) {δ : LinkDiagram (compositeUnion b ρ₀ ρ₁ f g) DualD}
    (hsat : δ.Saturated) :
    ((∃ v, δ.map.vertex v % 4 = 0) ↔ ∃ k, Occurs f k) ∧
      ((∃ v, δ.map.vertex v % 2 = 1) ↔ ∃ j, Occurs g j) := by
  obtain ⟨w, hw⟩ := cutUnion_exists_wire hρ hf hg hsat
  have hlw := cutUnion_linkable_wire hρ hf hg δ hw
  refine ⟨⟨fun ⟨v, hv⟩ => ?_, fun hk => ?_⟩, ⟨fun ⟨v, hv⟩ => ?_, fun hj => ?_⟩⟩
  · rcases compositeUnion_isSome (δ.map.vertexDefined v) with ⟨-, hk⟩ | h | ⟨h1, -⟩
    · exact ⟨_, hk⟩
    · rw [h] at hv; cases hv
    · omega
  · obtain ⟨e, c, he⟩ := hsat ⟨w, 0⟩ (hlw.1 hk)
    have hwire : δ.map.vertex (δ.map.endPort e c).vertex = 2 := by rw [he]; exact hw
    rcases cutUnion_wire_end hρ hf hg δ e c hwire with ⟨-, h4, -⟩ | ⟨hp, -⟩
    · exact ⟨_, h4⟩
    · rw [he] at hp; cases hp
  · rcases compositeUnion_isSome (δ.map.vertexDefined v) with ⟨h4, -⟩ | h | ⟨-, hj⟩
    · omega
    · rw [h] at hv; cases hv
    · exact ⟨_, hj⟩
  · obtain ⟨e, c, he⟩ := hsat ⟨w, 1⟩ (hlw.2 hj)
    have hwire : δ.map.vertex (δ.map.endPort e c).vertex = 2 := by rw [he]; exact hw
    rcases cutUnion_wire_end hρ hf hg δ e c hwire with ⟨hp, -⟩ | ⟨-, h1, -⟩
    · rw [he] at hp; cases hp
    · exact ⟨_, h1⟩

end Union

/-! ## The structural theorem (H3c.1)

Stated first (`cutUnionVertices`, `cutUnionDischarge`), then proved, directly on the diagrams of
the union, with no `SiteChain`: a site chain asks a star in every slot (`SiteChain.nonempty`), which
an empty factor does not have. For nonempty R_c-shaped factors the free ports are #496's
`composite_mem_freePorts`, through `compositeChain`; the theorem here holds for every factor in the
fragment, empty or not, and needs no typing, no closed guards, no exhaustiveness, no functionality
and no inhabitance, so it holds when the wire's sort is itself empty. -/

/-- **The statement: the vertices of a saturated diagram of the cut union** (H3c.1 (i); stated
before its proof, `cutUnionVertices_holds`; #58 record 7327471280, H3c.1: "for every saturated
DualD diagram in this fragment, (i) the diagram contains exactly one wire vertex and at most one f
and at most one g vertex; it contains an f vertex iff f has an occurrence, likewise g"): for
factors `f` and `g` in the fragment, either possibly empty, at the relocations of a composite,
every saturated `D`-diagram of the cut union has its vertices at `f`'s stars (`4k`), the wire
(`2`) or `g`'s stars (`2j + 1`); exactly one wire vertex; at most one `f` vertex and at most one `g`
vertex; an `f` vertex iff `f` has a star, a `g` vertex iff `g` has one. -/
def cutUnionVertices : Prop :=
  ∀ (b : Nat) (ρ₀ ρ₁ : SiteRelocation) (f g : RawConstellation signature),
    CompositeRelocations ρ₀ ρ₁ → PlainArrowShape f → PlainArrowShape g →
    ∀ δ : LinkDiagram (compositeUnion b ρ₀ ρ₁ f g) DualD, δ.Saturated →
      (∀ v, δ.map.vertex v % 4 = 0 ∨ δ.map.vertex v = 2 ∨ δ.map.vertex v % 2 = 1) ∧
      (∃ w, δ.map.vertex w = 2) ∧
      (∀ w w', δ.map.vertex w = 2 → δ.map.vertex w' = 2 → w = w') ∧
      (∀ v v', δ.map.vertex v % 4 = 0 → δ.map.vertex v' % 4 = 0 → v = v') ∧
      (∀ v v', δ.map.vertex v % 2 = 1 → δ.map.vertex v' % 2 = 1 → v = v') ∧
      ((∃ v, δ.map.vertex v % 4 = 0) ↔ ∃ k, Occurs f k) ∧
      ((∃ v, δ.map.vertex v % 2 = 1) ↔ ∃ j, Occurs g j)

/-- **The statement: three equivalent conditions on a saturated diagram of the cut union** (H3c.1
(ii); stated before its proof, `cutUnionDischarge_holds`; #58 record 7327471280, H3c.1: "(ii) all
three of the following are equivalent: contains all three slots; both external located ports occur
in the free boundary; CutDischarged"): for factors in the fragment, either possibly empty, and
every saturated `D`-diagram `δ` of the cut union, these are equivalent:
- `δ` has a vertex in each of the three slots, `f`'s, the wire's and `g`'s;
- both external ports are free: a free port carries a `+` ray at the input `(0, [])`, and one a
  `−` ray at the output `(1, [])`;
- `δ` discharges the cut (`LinkDiagram.CutDischarged`, at the cut sites `(2, [])` and `(3, [])`);

and they hold iff both factors have a star. -/
def cutUnionDischarge : Prop :=
  ∀ (b : Nat) (ρ₀ ρ₁ : SiteRelocation) (f g : RawConstellation signature),
    CompositeRelocations ρ₀ ρ₁ → PlainArrowShape f → PlainArrowShape g →
    ∀ δ : LinkDiagram (compositeUnion b ρ₀ ρ₁ f g) DualD, δ.Saturated →
      (((∃ v, δ.map.vertex v % 4 = 0) ∧ (∃ v, δ.map.vertex v = 2) ∧
          (∃ v, δ.map.vertex v % 2 = 1)) ↔
        ((∃ q ∈ δ.freePorts, SiteRayAt (δ.starAt q.1) q.2 true (rootSite 0)) ∧
          ∃ q ∈ δ.freePorts, SiteRayAt (δ.starAt q.1) q.2 false (rootSite 1))) ∧
      (((∃ q ∈ δ.freePorts, SiteRayAt (δ.starAt q.1) q.2 true (rootSite 0)) ∧
          ∃ q ∈ δ.freePorts, SiteRayAt (δ.starAt q.1) q.2 false (rootSite 1)) ↔
        δ.CutDischarged (cutSites (.negAtom b) (2, []) (3, []))) ∧
      (δ.CutDischarged (cutSites (.negAtom b) (2, []) (3, [])) ↔
        (∃ k, Occurs f k) ∧ ∃ j, Occurs g j)

section Structure

variable {b : Nat} {ρ₀ ρ₁ : SiteRelocation} {f g : RawConstellation signature}

/-- **A free input iff an `f` vertex** (support; ledger S0.exec): a `+` ray at `(0, [])` is an
input of a star of `f`, which no edge uses. No saturation is needed. -/
theorem cutUnion_freeInput_iff (hρ : CompositeRelocations ρ₀ ρ₁) (hf : PlainArrowShape f)
    (hg : PlainArrowShape g) (δ : LinkDiagram (compositeUnion b ρ₀ ρ₁ f g) DualD) :
    (∃ q ∈ δ.freePorts, SiteRayAt (δ.starAt q.1) q.2 true (rootSite 0)) ↔
      ∃ v, δ.map.vertex v % 4 = 0 := by
  constructor
  · rintro ⟨q, -, t, ht⟩
    have e := δ.rayRef_starAt q.1 q.2
    rw [ht] at e
    obtain ⟨-, hcases⟩ := cutUnion_siteRay_cases hρ hf hg e
    rcases hcases with ⟨-, -, h4⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
    · exact ⟨q.1, h4⟩
    all_goals exact absurd h (by decide)
  · rintro ⟨v, hv⟩
    have hk : Occurs f (δ.map.vertex v / 4) := by
      rcases compositeUnion_isSome (δ.map.vertexDefined v) with ⟨-, hk⟩ | h | ⟨h1, -⟩
      · exact hk
      · rw [h] at hv; cases hv
      · omega
    obtain ⟨⟨p, π, hp⟩, -⟩ := cutUnion_first_rays (b := b) (g := g) hρ hf hk
    rw [show 4 * (δ.map.vertex v / 4) = δ.map.vertex v by omega] at hp
    have hlt := δ.lt_of_rayRef_vertex hp
    refine ⟨⟨v, ⟨p, hlt⟩⟩, δ.mem_freePorts.mpr fun hu => ?_, π, ?_⟩
    · rcases cutUnion_portUsed_cases hρ hf hg δ hu with ⟨t, ht⟩ | ⟨u, hu'⟩ | ⟨h2, -⟩
      · rw [hp] at ht
        exact absurd (LocalisedStellar.siteRay_inj (Option.some.inj ht)).1 (by decide)
      · rw [hp] at hu'
        exact absurd (LocalisedStellar.siteRay_inj (Option.some.inj hu')).2.1 (by decide)
      · rw [h2] at hv; cases hv
    · have e := δ.rayRef_starAt v ⟨p, hlt⟩
      rw [hp] at e
      exact (Option.some.inj e).symm

/-- **A free output iff a `g` vertex** (support; ledger S0.exec): a `−` ray at `(1, [])` is an
output of a star of `g`, which no edge uses. No saturation is needed. -/
theorem cutUnion_freeOutput_iff (hρ : CompositeRelocations ρ₀ ρ₁) (hf : PlainArrowShape f)
    (hg : PlainArrowShape g) (δ : LinkDiagram (compositeUnion b ρ₀ ρ₁ f g) DualD) :
    (∃ q ∈ δ.freePorts, SiteRayAt (δ.starAt q.1) q.2 false (rootSite 1)) ↔
      ∃ v, δ.map.vertex v % 2 = 1 := by
  constructor
  · rintro ⟨q, -, t, ht⟩
    have e := δ.rayRef_starAt q.1 q.2
    rw [ht] at e
    obtain ⟨-, hcases⟩ := cutUnion_siteRay_cases hρ hf hg e
    rcases hcases with ⟨h, -⟩ | ⟨-, -, h1⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
    · exact absurd h (by decide)
    · exact ⟨q.1, h1⟩
    all_goals exact absurd h (by decide)
  · rintro ⟨v, hv⟩
    have hj : Occurs g (δ.map.vertex v / 2) := by
      rcases compositeUnion_isSome (δ.map.vertexDefined v) with ⟨h4, -⟩ | h | ⟨-, hj⟩
      · omega
      · rw [h] at hv; cases hv
      · exact hj
    obtain ⟨-, ⟨q, s, hq⟩⟩ := cutUnion_second_rays (b := b) (f := f) hρ hg hj
    rw [show 2 * (δ.map.vertex v / 2) + 1 = δ.map.vertex v by omega] at hq
    have hlt := δ.lt_of_rayRef_vertex hq
    refine ⟨⟨v, ⟨q, hlt⟩⟩, δ.mem_freePorts.mpr fun hu => ?_, s, ?_⟩
    · rcases cutUnion_portUsed_cases hρ hf hg δ hu with ⟨t, ht⟩ | ⟨u, hu'⟩ | ⟨h2, -⟩
      · rw [hq] at ht
        exact absurd (LocalisedStellar.siteRay_inj (Option.some.inj ht)).2.1 (by decide)
      · rw [hq] at hu'
        exact absurd (LocalisedStellar.siteRay_inj (Option.some.inj hu')).1 (by decide)
      · rw [h2] at hv; cases hv
    · have e := δ.rayRef_starAt v ⟨q, hlt⟩
      rw [hq] at e
      exact (Option.some.inj e).symm

/-- **The wire's port `0` is used iff there is an `f` vertex, its port `1` iff a `g` vertex**
(support; ledger S0.exec; H3c.1: "If a side is empty the corresponding wire port is free"), in a
saturated diagram: an edge at the wire's port `0` ends at an `f` star, and an `f` vertex's cut ray,
linkable, is used by an edge to the one wire vertex. -/
theorem cutUnion_wirePort_used_iff (hρ : CompositeRelocations ρ₀ ρ₁) (hf : PlainArrowShape f)
    (hg : PlainArrowShape g) {δ : LinkDiagram (compositeUnion b ρ₀ ρ₁ f g) DualD}
    (hsat : δ.Saturated) {w : Fin δ.graph.vertexCount} (hw : δ.map.vertex w = 2) :
    (δ.PortUsed w 0 ↔ ∃ v, δ.map.vertex v % 4 = 0) ∧
      (δ.PortUsed w 1 ↔ ∃ v, δ.map.vertex v % 2 = 1) := by
  have hwire : ∀ e c, δ.map.endPort e c = ⟨w, 0⟩ ∨ δ.map.endPort e c = ⟨w, 1⟩ →
      δ.map.vertex (δ.map.endPort e c).vertex = 2 := fun e c h => by
    rcases h with h | h <;> rw [h] <;> exact hw
  -- an edge at a factor's cut ray reaches the wire `w` at the port of its slot
  have toWire : ∀ (v : Fin δ.graph.vertexCount) (p : Nat) (c : Bool) (ℓ : StableSite)
      (t : Term signature), δ.map.vertex v ≠ 2 →
      (compositeUnion b ρ₀ ρ₁ f g).rayRef (δ.map.vertex v) p =
        some (LocalisedStellar.siteRay c ℓ t) → (ℓ = rootSite 2 ∨ ℓ = rootSite 3) →
      δ.PortUsed w (if δ.map.vertex v % 4 = 0 then 0 else 1) := by
    intro v p c ℓ t hv hr hℓ
    obtain ⟨e, c', he⟩ := hsat ⟨v, p⟩ (cutUnion_linkable_cutRay hρ hf hg δ hv hr hℓ)
    have hne : δ.map.vertex (δ.map.endPort e c').vertex ≠ 2 := by rw [he]; exact hv
    obtain ⟨hw', hcase⟩ := cutUnion_factor_end hρ hf hg δ e c' hne
    have hx : (δ.map.endPort e (!c')).vertex = w :=
      cutUnion_vertex_eq_of_slot hρ hf hg δ (by rw [hw', hw])
    have hv' : (δ.map.endPort e c').vertex = v := congrArg RayPort.vertex he
    rw [hv'] at hcase
    rcases hcase with ⟨hp, h4, -⟩ | ⟨hp, h1, -⟩
    · exact ⟨e, !c', RayPort.ext hx (by rw [hp, ite_eq_left h4])⟩
    · exact ⟨e, !c', RayPort.ext hx
        (by rw [hp, ite_eq_right (show ¬ δ.map.vertex v % 4 = 0 by omega)])⟩
  refine ⟨⟨fun ⟨e, c, he⟩ => ?_, fun ⟨v, hv⟩ => ?_⟩, ⟨fun ⟨e, c, he⟩ => ?_, fun ⟨v, hv⟩ => ?_⟩⟩
  · rcases cutUnion_wire_end hρ hf hg δ e c (hwire e c (.inl he)) with ⟨-, h4, -⟩ | ⟨hp, -⟩
    · exact ⟨_, h4⟩
    · rw [he] at hp; cases hp
  · have hk : Occurs f (δ.map.vertex v / 4) := by
      rcases compositeUnion_isSome (δ.map.vertexDefined v) with ⟨-, hk⟩ | h | ⟨h1, -⟩
      · exact hk
      · rw [h] at hv; cases hv
      · omega
    obtain ⟨-, p, t, hp⟩ := cutUnion_first_rays (b := b) (g := g) hρ hf hk
    rw [show 4 * (δ.map.vertex v / 4) = δ.map.vertex v by omega] at hp
    have h := toWire v p false _ t (by omega) hp (.inl rfl)
    rwa [ite_eq_left hv] at h
  · rcases cutUnion_wire_end hρ hf hg δ e c (hwire e c (.inr he)) with ⟨hp, -⟩ | ⟨-, h1, -⟩
    · rw [he] at hp; cases hp
    · exact ⟨_, h1⟩
  · have hj : Occurs g (δ.map.vertex v / 2) := by
      rcases compositeUnion_isSome (δ.map.vertexDefined v) with ⟨h4, -⟩ | h | ⟨-, hj⟩
      · omega
      · rw [h] at hv; cases hv
      · exact hj
    obtain ⟨⟨q, u, hq⟩, -⟩ := cutUnion_second_rays (b := b) (f := f) hρ hg hj
    rw [show 2 * (δ.map.vertex v / 2) + 1 = δ.map.vertex v by omega] at hq
    have h := toWire v q true _ u (by omega) hq (.inr rfl)
    rwa [ite_eq_right (show ¬ δ.map.vertex v % 4 = 0 by omega)] at h

/-- **A saturated diagram discharges the cut iff it has an `f` vertex and a `g` vertex** (support;
ledger S0.exec; H3c.1: "Thus no free cut ray iff both sides are present in the diagram"): a free
site ray at a cut site is a wire port (a factor's cut ray, linkable, is used), and the wire's port
`0` is free iff there is no `f` vertex, its port `1` iff no `g` vertex
(`cutUnion_wirePort_used_iff`). -/
theorem cutUnion_cutDischarged_iff (hρ : CompositeRelocations ρ₀ ρ₁) (hf : PlainArrowShape f)
    (hg : PlainArrowShape g) {δ : LinkDiagram (compositeUnion b ρ₀ ρ₁ f g) DualD}
    (hsat : δ.Saturated) :
    δ.CutDischarged (cutSites (.negAtom b) (2, []) (3, [])) ↔
      (∃ v, δ.map.vertex v % 4 = 0) ∧ ∃ v, δ.map.vertex v % 2 = 1 := by
  obtain ⟨w, hw⟩ := cutUnion_exists_wire hρ hf hg hsat
  obtain ⟨used0, used1⟩ := cutUnion_wirePort_used_iff hρ hf hg hsat hw
  rw [δ.cutDischarged_iff]
  constructor
  · intro hD
    refine ⟨used0.mp (Classical.byContradiction fun hnu => hD w 0 true (rootSite 2) X
        (by rw [hw]; exact compositeUnion_rayRef_wire_zero) hnu (.inl rfl)),
      used1.mp (Classical.byContradiction fun hnu => hD w 1 false (rootSite 3) X
        (by rw [hw]; exact compositeUnion_rayRef_wire_one) hnu (.inr rfl))⟩
  · rintro ⟨hF, hG⟩ v p c ℓ t hr hnu hcut
    obtain ⟨-, hcases⟩ := cutUnion_siteRay_cases hρ hf hg hr
    rcases hcases with ⟨rfl, -, -⟩ | ⟨rfl, -, -⟩ | ⟨rfl, rfl, h4⟩ | ⟨rfl, rfl, h2, rfl⟩ |
        ⟨rfl, rfl, h2, rfl⟩ | ⟨rfl, rfl, h1⟩
    · rcases (cutUnion_cutSites_iff (b := b)).mp hcut with h | h <;> exact absurd h (by decide)
    · rcases (cutUnion_cutSites_iff (b := b)).mp hcut with h | h <;> exact absurd h (by decide)
    · exact hnu (hsat ⟨v, p⟩ (cutUnion_linkable_cutRay hρ hf hg δ (by omega) hr (.inl rfl)))
    · obtain rfl : v = w := cutUnion_vertex_eq_of_slot hρ hf hg δ (by rw [h2, hw])
      exact hnu (used0.mpr hF)
    · obtain rfl : v = w := cutUnion_vertex_eq_of_slot hρ hf hg δ (by rw [h2, hw])
      exact hnu (used1.mpr hG)
    · exact hnu (hsat ⟨v, p⟩ (cutUnion_linkable_cutRay hρ hf hg δ (by omega) hr (.inr rfl)))

end Structure

/-- **The vertices of a saturated diagram of the cut union** (H3c.1 (i); generated; ledger
G1.comp, given S0.exec; the statement `cutUnionVertices`): one vertex per slot in every diagram
(`cutUnion_vertex_eq_of_slot`, by connectivity and ray-injectivity), a wire vertex in every
saturated one (`cutUnion_exists_wire`), and a factor's vertex iff the factor has a star
(`cutUnion_exists_factor_iff`). -/
theorem cutUnionVertices_holds : cutUnionVertices := by
  intro b ρ₀ ρ₁ f g hρ hf hg δ hsat
  have slot := fun v => cutUnion_slot_cases (b := b) (ρ₀ := ρ₀) (ρ₁ := ρ₁) (f := f) (g := g)
    (δ.map.vertexDefined v)
  refine ⟨fun v => ?_, cutUnion_exists_wire hρ hf hg hsat, fun w w' hw hw' => ?_,
    fun v v' hv hv' => ?_, fun v v' hv hv' => ?_, (cutUnion_exists_factor_iff hρ hf hg hsat).1,
    (cutUnion_exists_factor_iff hρ hf hg hsat).2⟩
  · rcases compositeUnion_isSome (δ.map.vertexDefined v) with ⟨h4, -⟩ | h | ⟨h1, -⟩
    · exact .inl h4
    · exact .inr (.inl h)
    · exact .inr (.inr h1)
  · exact cutUnion_vertex_eq_of_slot hρ hf hg δ (by rw [(slot w).2.1.mpr hw, (slot w').2.1.mpr hw'])
  · exact cutUnion_vertex_eq_of_slot hρ hf hg δ (by rw [(slot v).1.mpr hv, (slot v').1.mpr hv'])
  · exact cutUnion_vertex_eq_of_slot hρ hf hg δ
      (by rw [(slot v).2.2.mpr hv, (slot v').2.2.mpr hv'])

/-- **Three equivalent conditions on a saturated diagram of the cut union** (H3c.1 (ii); generated;
ledger G1.comp, given S0.exec; the statement `cutUnionDischarge`): all three slots iff both
external ports are free (`cutUnion_freeInput_iff`, `cutUnion_freeOutput_iff`) iff the cut is
discharged (`cutUnion_cutDischarged_iff`), each iff both factors have a star
(`cutUnion_exists_factor_iff`). -/
theorem cutUnionDischarge_holds : cutUnionDischarge := by
  intro b ρ₀ ρ₁ f g hρ hf hg δ hsat
  have hw := cutUnion_exists_wire hρ hf hg hsat
  have hin := cutUnion_freeInput_iff hρ hf hg δ
  have hout := cutUnion_freeOutput_iff hρ hf hg δ
  have hD := cutUnion_cutDischarged_iff hρ hf hg hsat
  have hex := cutUnion_exists_factor_iff hρ hf hg hsat
  refine ⟨?_, ?_, ?_⟩
  · rw [hin, hout]
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hw, h.2⟩⟩
  · rw [hin, hout, hD]
  · rw [hD, hex.1, hex.2]

end TranscendentalSyntax.MLL.CaseTyped
