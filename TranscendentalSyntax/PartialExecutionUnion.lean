import TranscendentalSyntax.ExecutionUnion
import TranscendentalSyntax.PartialExecutionSets

/-!
# Partial execution with a second constellation that has no ray for `B`

ES2022 Lemma 3.17 states `Ex_{A∪B}(Ex_B(Φ) ⊎ Φ′) = Ex_{A∪B}(Φ ⊎ Φ′)` under Def
3.15's condition `Φ ⋒_{A∪B} Φ′ = ∅`, and thesis Lemma 64.9 under §64.7's condition
on shared rays. `PartialExecutionSets` (#191) proves the case `Φ′ = ∅` as sets of
entries, in #184's fragment under semantic separation (H1′, which H1 implies) and
normalisation (H2). This
module proves the case where no ray of `Φ′` has a colour in `B`
(`RawConstellation.NoSelectedRay`):
- **`Φ′` stays as it is.** Nothing links `Φ′` to `Φ` for `B`, and `Φ′` has no
  link of its own for `B` (`NoSelectedRay.noLinkAcross`,
  `NoSelectedRay.no_dependencyEdge`). So executing `Φ ⊎ Φ′` for `B` executes `Φ`
  and keeps `Φ′`, up to equivalence of presentations, multiplicities included
  (`rayInjectiveExecutionRaw_disjointUnion_noSelectedRay`, by `ExecutionUnion` and
  #179).
- **The hypotheses pass to the union.** Objectivity of `Φ` and `Φ′`, and H1′ and
  normalisation for `B` of `Φ`, give them for `Φ ⊎ Φ′`
  (`Objective.disjointUnion`, `RenamesSelected.disjointUnion`,
  `Normalising.disjointUnion`): the stars of `Φ′` have no ray for `B`, and each is
  a class on its own. For H1′, a class over the union lies on one side, as its
  links for `B` join stars of `Φ`: on `Φ′`'s, no link meets a free ray's vertex, so the ray is only
  renamed; on `Φ`'s, relabelled onto the even half of its raw presentation, it is a
  class over `Φ` with the same principal solution and outputs. H1 passes too
  (`Separated.disjointUnion`), and so does having no ray for `B`
  (`NoSelectedRay.of_quotient_eq`).
- **Lemma 3.17 with `Φ′`, as sets.** #191's theorems for `Φ ⊎ Φ′`, with equivalent
  presentations having the same entries, give `Ex_{A∪B}(Ex_B(Φ) ⊎ Φ′)` and
  `Ex_{A∪B}(Φ ⊎ Φ′)` the same set of entries
  (`rayInjectiveExecutionEntries_expansion_disjointUnion`), and
  `Ex_A(Ex_B(Φ) ⊎ Φ′)` too (`rayInjectiveExecutionEntries_stages_disjointUnion`).
- **The entries of a union** with no link across are those of its two sides
  (`rayInjectiveExecutionEntries_disjointUnion`).
- **Unions of selections.** A colour selected by `A ∪ B` is selected by one of them
  (`hasSelectedColour_or`). With no ray for `B`, adding `B` to a selection changes no
  link (`RawConstellation.NoSelectedRay.sameLinks_or`). A union of constellations with
  no ray for `B` has none (`RawConstellation.NoSelectedRay.disjointUnion`). These were
  moved here from `ProofStructureAxiomCut` (#212), next to `NoSelectedRay`.

Scope: the ray-injective reconstruction of ES2022's execution, under `hMGU`, in
#184's fragment (objective `Φ` and `Φ′`, disjoint selections closed under `op`),
with H1′ and H2 for `B` on `Φ`. The equalities are of sets of α-classes of stars up
to reindexing, so they do not compare multiplicities; only the first stage,
`Ex_B(Φ ⊎ Φ′)` against `Ex_B(Φ) ⊎ Φ′`, is an equivalence with multiplicities.
Def 3.15's condition is not assumed: `NoSelectedRay`, a different sufficient
condition, takes its place, since with no ray of `Φ′` coloured in `B`, executing `Φ`
for `B` first takes nothing that `Φ′` could link to. Neither implies the other: `Φ′`
may share variables with `Φ` through links for `A`, or have rays for `B` that link
nowhere. Nor is `NoSelectedRay` necessary: the first stage only uses that nothing
links `Φ′` to `Φ` for `B` and that `Φ′` has no link of its own for `B`
(`rayInjectiveExecutionRaw_disjointUnion_unlinked`). Not here: `Φ′` with rays
coloured in `B` that link to `Φ`, the case Lemma 5.2 uses with `B` all colours,
where Def 3.15's condition is not enough (#194); that is (P2) on #135, still open.
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature}

/-! ## A constellation with no ray for `B` -/

section NoRay

variable {Φ Φ' : RawConstellation σ} {A B : Bool → Nat → Prop}

/-- **No ray of `Φ'` has a colour in `B`.** -/
def RawConstellation.NoSelectedRay (Φ' : RawConstellation σ) (B : Bool → Nat → Prop) : Prop :=
  ∀ {j : Nat} (s : IndexedRay Φ' j), ¬ HasSelectedColour B s.value

/-- **Then nothing links `Φ'` to `Φ` for `B`**: a link needs a selected colour at
both ends. -/
theorem RawConstellation.NoSelectedRay.noLinkAcross (h : Φ'.NoSelectedRay B) :
    Φ.NoLinkAcross Φ' B :=
  fun _ s => ⟨fun hd => h s hd.2.1, fun hd => h s hd.1⟩

/-- **And `Φ'` has no link for `B`.** -/
theorem RawConstellation.NoSelectedRay.no_dependencyEdge (h : Φ'.NoSelectedRay B) :
    DependencyEdge Φ' B → False :=
  fun d => h d.left d.dual.1

/-- A ray of the union, at an even index, is a ray of `Φ`. -/
private def rayLeft {k : Nat} (r : IndexedRay (Φ.disjointUnion Φ') k) (hk : k % 2 = 0) :
    IndexedRay Φ (k / 2) :=
  r.relabel (RawConstellation.disjointUnion_of_even Φ Φ' hk).symm

/-- And at an odd index, a ray of `Φ'`. -/
private def rayRight {k : Nat} (r : IndexedRay (Φ.disjointUnion Φ') k) (hk : k % 2 = 1) :
    IndexedRay Φ' (k / 2) :=
  r.relabel (RawConstellation.disjointUnion_of_odd Φ Φ' hk).symm

/-- **The union of objective constellations is objective.** -/
theorem RawConstellation.Objective.disjointUnion (h : Φ.Objective) (h' : Φ'.Objective) :
    (Φ.disjointUnion Φ').Objective := by
  intro k r
  rcases Nat.mod_two_eq_zero_or_one k with hk | hk
  · exact h (rayLeft r hk)
  · exact h' (rayRight r hk)

/-- **Separation passes to the union** when `Φ'` has no ray for `B`: its stars have
no ray for `B` to share a variable with. -/
theorem RawConstellation.Separated.disjointUnion (h : Φ.Separated A B) (h' : Φ'.NoSelectedRay B) :
    (Φ.disjointUnion Φ').Separated A B := by
  intro k r s x hA hB hr
  rcases Nat.mod_two_eq_zero_or_one k with hk | hk
  · exact h (rayLeft r hk) (rayLeft s hk) x hA hB hr
  · exact (h' (rayRight s hk) hB).elim

/-- **No ray for `B` is a property of the constellation**: renaming variables keeps
colours. -/
theorem RawConstellation.NoSelectedRay.of_quotient_eq {R : RawConstellation σ}
    (h : Φ'.NoSelectedRay B) (hq : quotientOfRaw R = quotientOfRaw Φ') : R.NoSelectedRay B := by
  obtain ⟨e⟩ := RawConstellation.presentationEquivalent_of_quotient_eq hq
  intro j s hs
  apply h (e.ray s)
  rw [e.ray_value s]
  exact hs.rename _

/-- The union's constellation at an even index is `Φ`'s at half of it. -/
private theorem quotientOfRaw_disjointUnion_of_even {k : Nat} (hk : k % 2 = 0) :
    quotientOfRaw (Φ.disjointUnion Φ') k = quotientOfRaw Φ (k / 2) := by
  unfold quotientOfRaw
  rw [RawConstellation.disjointUnion_of_even Φ Φ' hk]

/-- The even half of a presentation of `Φ ⊎ Φ'` presents `Φ`. -/
private theorem quotient_evenHalf {R : RawConstellation σ}
    (hR : quotientOfRaw R = quotientOfRaw (Φ.disjointUnion Φ')) :
    quotientOfRaw (fun i => R (2 * i)) = quotientOfRaw Φ := by
  funext i
  have h := congrFun hR (2 * i)
  unfold quotientOfRaw at h ⊢
  rw [RawConstellation.disjointUnion_even] at h
  exact h

/-- And its odd half presents `Φ'`. -/
private theorem quotient_oddHalf {R : RawConstellation σ}
    (hR : quotientOfRaw R = quotientOfRaw (Φ.disjointUnion Φ')) :
    quotientOfRaw (fun i => R (2 * i + 1)) = quotientOfRaw Φ' := by
  funext i
  have h := congrFun hR (2 * i + 1)
  unfold quotientOfRaw at h ⊢
  rw [RawConstellation.disjointUnion_odd] at h
  exact h

/-- In a presentation of `Φ ⊎ Φ'`, a ray at an odd index has no colour in `B`, when
`Φ'` has none. -/
private theorem not_selected_of_odd {R : RawConstellation σ} (h' : Φ'.NoSelectedRay B)
    (hR : quotientOfRaw R = quotientOfRaw (Φ.disjointUnion Φ')) {k : Nat} (hk : k % 2 = 1)
    (s : IndexedRay R k) : ¬ HasSelectedColour B s.value := by
  have hodd : RawConstellation.NoSelectedRay (fun i => R (2 * i + 1)) B :=
    h'.of_quotient_eq (quotient_oddHalf hR)
  have hk' : (fun i => R (2 * i + 1)) (k / 2) = R k := by
    show R (2 * (k / 2) + 1) = R k
    congr 1
    omega
  exact hodd (s.relabel hk')

/-- So a link for `B` there joins two even indices. -/
private theorem dependencyEdge_even {R : RawConstellation σ} (h' : Φ'.NoSelectedRay B)
    (hR : quotientOfRaw R = quotientOfRaw (Φ.disjointUnion Φ')) (d : DependencyEdge R B) :
    d.source % 2 = 0 ∧ d.target % 2 = 0 := by
  constructor
  · rcases Nat.mod_two_eq_zero_or_one d.source with h | h
    · exact h
    · exact (not_selected_of_odd h' hR h d.left d.dual.1).elim
  · rcases Nat.mod_two_eq_zero_or_one d.target with h | h
    · exact h
    · exact (not_selected_of_odd h' hR h d.right d.dual.2.1).elim

/-- And a diagram for `B` with one even label has only even labels: it is connected,
and its edges join even labels. -/
private theorem labels_even {R : RawConstellation σ} (h' : Φ'.NoSelectedRay B)
    (hR : quotientOfRaw R = quotientOfRaw (Φ.disjointUnion Φ')) (δ : PresentedDiagram R B)
    {u : Fin δ.presentation.graph.vertexCount} (hu : δ.presentation.map.vertex u % 2 = 0)
    (v : Fin δ.presentation.graph.vertexCount) : δ.presentation.map.vertex v % 2 = 0 := by
  have key : ∀ a b, FiniteMultigraph.Walk δ.presentation.graph a b →
      δ.presentation.map.vertex a % 2 = 0 → δ.presentation.map.vertex b % 2 = 0 := by
    intro a b w
    induction w with
    | refl => exact id
    | step e adjacent _ ih =>
        intro _
        apply ih
        have he := dependencyEdge_even h' hR (δ.presentation.map.edge e)
        rw [δ.presentation.map.preservesSource e, δ.presentation.map.preservesTarget e] at he
        rcases adjacent with ⟨_, hv⟩ | ⟨_, hv⟩
        · rw [hv]
          exact he.2
        · rw [hv]
          exact he.1
  exact key u v (δ.connected.2 u v) hu

/-- **H1′ passes to the union** when `Φ'` has no ray for `B`. A class for `B` over
`Φ ⊎ Φ'` lies on one side. On `Φ'`'s side no link meets the free ray's vertex, so its
variables occur in no equation and it is only renamed
(`RayInjectiveCorrectSaturatedDiagram.Presentation.output_renamed_of_not_occurs`).
On `Φ`'s side, relabelled onto the even half of its raw presentation, it is a class
over `Φ` with the same principal solution and the same outputs, where H1′ applies. -/
theorem RawConstellation.RenamesSelected.disjointUnion (h : Φ.RenamesSelected A B)
    (h' : Φ'.NoSelectedRay B) : (Φ.disjointUnion Φ').RenamesSelected A B := by
  intro d P
  obtain ⟨⟨R, hR, δ⟩, hrep, u⟩ := P
  intro p r hr hA
  rcases Nat.mod_two_eq_zero_or_one (δ.presentation.map.vertex p.val.vertex) with hk | hk
  · -- `Φ`'s side: relabel onto the even half.
    have heven := labels_even h' hR δ hk
    let R₁ : RawConstellation σ := fun i => R (2 * i)
    have hg : ∀ v, R₁ (δ.presentation.map.vertex v / 2) = R (δ.presentation.map.vertex v) := by
      intro v
      show R (2 * (δ.presentation.map.vertex v / 2)) = R (δ.presentation.map.vertex v)
      congr 1
      have := heven v
      omega
    let D : DiagramOver (quotientOfRaw (Φ.disjointUnion Φ')) B := ⟨R, hR, δ⟩
    let D₁ : DiagramOver (quotientOfRaw Φ) B :=
      ⟨R₁, quotient_evenHalf hR, δ.relabel (fun k => k / 2) hg⟩
    have hiD : DiagramRayInjective D := by
      have h0 := d.val.property
      rw [← hrep] at h0
      exact h0
    have hcD : D.correct2022 := by
      have h0 := d.property.2
      rw [← hrep] at h0
      exact h0
    have hsat : RayInjectiveSaturated
        (⟨sourceDiagramOf D, hiD⟩ : RayInjectiveDiagram (quotientOfRaw (Φ.disjointUnion Φ')) B) :=
      (Subtype.ext hrep : (⟨sourceDiagramOf D, hiD⟩ :
        RayInjectiveDiagram (quotientOfRaw (Φ.disjointUnion Φ')) B) = d.val) ▸ d.property.1
    have hsD := (rayInjectiveSaturated_iff_freePort_not_linkable D hiD).mp hsat
    have hav : ∀ q, PortAvailable D₁ q ↔ PortAvailable D q := by
      intro q
      unfold PortAvailable
      change (∃ s : IndexedAlphaStar σ,
          quotientOfRaw Φ (δ.presentation.map.vertex q.vertex / 2) = some s ∧ q.position < s.1) ↔
        (∃ s : IndexedAlphaStar σ,
          quotientOfRaw (Φ.disjointUnion Φ') (δ.presentation.map.vertex q.vertex) = some s ∧
            q.position < s.1)
      rw [quotientOfRaw_disjointUnion_of_even (heven q.vertex)]
    have hlink : ∀ q, D₁.Linkable q → D.Linkable q := by
      rintro q ⟨out, e, he, hpos⟩
      refine ⟨out, e.relabel (fun i => 2 * i) rfl rfl, ?_, hpos⟩
      have hq := heven q.vertex
      cases out with
      | true =>
          change e.source = δ.presentation.map.vertex q.vertex / 2 at he
          change 2 * e.source = δ.presentation.map.vertex q.vertex
          omega
      | false =>
          change e.target = δ.presentation.map.vertex q.vertex / 2 at he
          change 2 * e.target = δ.presentation.map.vertex q.vertex
          omega
    have hiD₁ : DiagramRayInjective D₁ := hiD
    have hsD₁ : RayInjectiveSaturated
        (⟨sourceDiagramOf D₁, hiD₁⟩ : RayInjectiveDiagram (quotientOfRaw Φ) B) :=
      (rayInjectiveSaturated_iff_freePort_not_linkable D₁ hiD₁).mpr fun q hq hl =>
        hsD q ⟨(hav q).mp hq.1, hq.2⟩ (hlink q hl)
    let dΦ : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Φ) B :=
      ⟨⟨sourceDiagramOf D₁, hiD₁⟩, hsD₁, hcD⟩
    let PΦ : dΦ.Presentation := ⟨D₁, rfl, ⟨u.substitution, u.solves, u.principal⟩⟩
    let pΦ : {q : RayPort D₁.diagram.presentation.graph // FreePort D₁ q} :=
      ⟨p.val, (hav p.val).mpr p.property.1, p.property.2⟩
    let rΦ : IndexedRay R₁ (δ.presentation.map.vertex p.val.vertex / 2) :=
      r.relabel (hg p.val.vertex)
    obtain ⟨π, hπ⟩ := h PΦ pΦ rΦ hr hA
    refine ⟨π, ?_⟩
    have e₁ : D.freeRayTerm p = ScopedTerm.fromTerm p.val.vertex r.value :=
      DiagramOver.freeRayTerm_witness (δ := D) ⟨p.val, r, hr, p.property⟩
    have e₂ : D₁.freeRayTerm pΦ = ScopedTerm.fromTerm p.val.vertex r.value :=
      DiagramOver.freeRayTerm_witness (δ := D₁) ⟨p.val, rΦ, hr, pΦ.property⟩
    change (ScopedTerm.subst u.substitution (D.freeRayTerm p)).toSource _ = _
    rw [e₁, ← e₂]
    exact hπ
  · -- `Φ'`'s side: no link meets the vertex, so no equation mentions its variables.
    refine RayInjectiveCorrectSaturatedDiagram.Presentation.output_renamed_of_not_occurs
      (⟨⟨R, hR, δ⟩, hrep, u⟩ : d.Presentation) p r hr ?_
    rintro x - ⟨e, he⟩
    have hee := dependencyEdge_even h' hR (δ.presentation.map.edge e)
    rcases he with he | he
    · change (ScopedTerm.fromTerm (δ.presentation.graph.source e)
        (Term.underlying (δ.presentation.map.edge e).left.value)).HasVar _ _ at he
      obtain ⟨hv, -⟩ := ScopedTerm.HasVar.of_fromTerm he
      have h1 := hee.1
      rw [δ.presentation.map.preservesSource e, hv] at h1
      omega
    · change (ScopedTerm.fromTerm (δ.presentation.graph.target e)
        (Term.underlying (δ.presentation.map.edge e).right.value)).HasVar _ _ at he
      obtain ⟨hv, -⟩ := ScopedTerm.HasVar.of_fromTerm he
      have h1 := hee.2
      rw [δ.presentation.map.preservesTarget e, hv] at h1
      omega

/-- **And so does normalisation for `B`**: a star of `Φ` lies in a class of `Φ`,
moved to the union (`RayInjectiveCorrectSaturatedDiagram.inl`), and a star of `Φ'`
is a class on its own (#179). -/
theorem RawConstellation.Normalising.disjointUnion (h : Φ.Normalising B) (h' : Φ'.NoSelectedRay B) :
    (Φ.disjointUnion Φ').Normalising B := by
  intro o
  rcases Nat.mod_two_eq_zero_or_one o.val with hk | hk
  · have ho : (Φ (o.val / 2)).isSome := by
      have := o.property
      rwa [RawConstellation.disjointUnion_of_even Φ Φ' hk] at this
    obtain ⟨d, δ, hδ, v, hv⟩ := h ⟨o.val / 2, ho⟩
    obtain ⟨i⟩ := Quotient.exact (hδ.trans d.onRaw_class.symm)
    refine ⟨RayInjectiveCorrectSaturatedDiagram.inl Φ' h'.noLinkAcross d,
      presentedDiagramOver (d.onRaw.inl Φ'), rfl, i.vertex.forward v, ?_⟩
    change 2 * d.onRaw.presentation.map.vertex (i.vertex.forward v) = o.val
    have hl : δ.diagram.presentation.map.vertex v =
        d.onRaw.presentation.map.vertex (i.vertex.forward v) := i.starLabel v
    change δ.diagram.presentation.map.vertex v = o.val / 2 at hv
    omega
  · have ho : (Φ' (o.val / 2)).isSome := by
      have := o.property
      rwa [RawConstellation.disjointUnion_of_odd Φ Φ' hk] at this
    let o' : Φ'.Occurrence := ⟨o.val / 2, ho⟩
    refine ⟨RayInjectiveCorrectSaturatedDiagram.inr Φ h'.noLinkAcross
        (RayInjectiveCorrectSaturatedDiagram.single h'.no_dependencyEdge o'),
      presentedDiagramOver ((PresentedDiagram.single B o').inr Φ),
      (RayInjectiveCorrectSaturatedDiagram.inr_class h'.noLinkAcross _ _ rfl).symm,
      ⟨0, Nat.zero_lt_one⟩, ?_⟩
    change 2 * (o.val / 2) + 1 = o.val
    omega

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))

/-- **Executing `Φ ⊎ Φ'` for `B` executes `Φ` and keeps `Φ'`**, when `Φ'` has no ray
for `B`: up to equivalence of presentations, multiplicities included. -/
noncomputable def rayInjectiveExecutionRaw_disjointUnion_noSelectedRay (h' : Φ'.NoSelectedRay B) :
    (rayInjectiveExecutionRaw hMGU (Φ.disjointUnion Φ') B).PresentationEquiv
      ((rayInjectiveExecutionRaw hMGU Φ B).disjointUnion Φ') :=
  rayInjectiveExecutionRaw_disjointUnion_unlinked hMGU h'.noLinkAcross h'.no_dependencyEdge

end NoRay

/-! ## The entries of a union -/

section Entries

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
  {Ψ₁ Ψ₂ : RawConstellation σ} {S : Bool → Nat → Prop}

/-- **The entries of a union with no link across are those of its two sides.** -/
theorem rayInjectiveExecutionEntries_disjointUnion (h : Ψ₁.NoLinkAcross Ψ₂ S)
    (s : UnorderedAlphaStar σ) :
    rayInjectiveExecutionEntries hMGU (Ψ₁.disjointUnion Ψ₂) S s ↔
      rayInjectiveExecutionEntries hMGU Ψ₁ S s ∨ rayInjectiveExecutionEntries hMGU Ψ₂ S s := by
  constructor
  · rintro ⟨d, hd⟩
    have he := rayInjectiveExecution_split hMGU h d
    cases hs : d.split h with
    | inl c =>
        rw [hs] at he
        exact Or.inl ⟨c, he.trans hd⟩
    | inr c =>
        rw [hs] at he
        exact Or.inr ⟨c, he.trans hd⟩
  · rintro (⟨c, hc⟩ | ⟨c, hc⟩)
    · exact ⟨RayInjectiveCorrectSaturatedDiagram.inl Ψ₂ h c,
        (rayInjectiveExecution_inl hMGU h c).trans hc⟩
    · exact ⟨RayInjectiveCorrectSaturatedDiagram.inr Ψ₁ h c,
        (rayInjectiveExecution_inr hMGU h c).trans hc⟩

end Entries

/-! ## Lemma 3.17 with `Φ′`, as sets -/

section Lemma

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
  {Φ Φ' : RawConstellation σ} {A B : Bool → Nat → Prop}

/-- **ES2022 Lemma 3.17 with `Φ′`, as sets, when `Φ′` has no ray for `B`**: in the
fragment, under H1′ and H2 for `B` on `Φ`, `Ex_{A∪B}(Ex_B(Φ) ⊎ Φ′)` and
`Ex_{A∪B}(Φ ⊎ Φ′)` have the same set of entries, α-classes of stars up to
reindexing, without multiplicities. It is #191's case `Φ′ = ∅` applied to
`Φ ⊎ Φ′`, whose execution for `B` is `Ex_B(Φ) ⊎ Φ′`. -/
theorem rayInjectiveExecutionEntries_expansion_disjointUnion (hobj : Φ.Objective)
    (hobj' : Φ'.Objective) (hA : OpClosed A) (hB : OpClosed B) (hdisj : ∀ p f, A p f → ¬ B p f)
    (hren : Φ.RenamesSelected A B) (hnorm : Φ.Normalising B) (h' : Φ'.NoSelectedRay B) :
    rayInjectiveExecutionEntries hMGU ((rayInjectiveExecutionRaw hMGU Φ B).disjointUnion Φ')
        (fun p f => A p f ∨ B p f) =
      rayInjectiveExecutionEntries hMGU (Φ.disjointUnion Φ') (fun p f => A p f ∨ B p f) :=
  (rayInjectiveExecutionEntries_presentationEquiv hMGU
      (rayInjectiveExecutionRaw_disjointUnion_noSelectedRay hMGU h')).symm.trans
    (rayInjectiveExecutionEntries_expansion hMGU (hobj.disjointUnion hobj') hA hB hdisj
      (hren.disjointUnion h') (hnorm.disjointUnion h'))

/-- **And with `Ex_A` outside**: `Ex_A(Ex_B(Φ) ⊎ Φ′)` and `Ex_{A∪B}(Φ ⊎ Φ′)` have the
same set of entries. -/
theorem rayInjectiveExecutionEntries_stages_disjointUnion (hobj : Φ.Objective)
    (hobj' : Φ'.Objective) (hA : OpClosed A) (hB : OpClosed B) (hdisj : ∀ p f, A p f → ¬ B p f)
    (hren : Φ.RenamesSelected A B) (hnorm : Φ.Normalising B) (h' : Φ'.NoSelectedRay B) :
    rayInjectiveExecutionEntries hMGU ((rayInjectiveExecutionRaw hMGU Φ B).disjointUnion Φ') A =
      rayInjectiveExecutionEntries hMGU (Φ.disjointUnion Φ') (fun p f => A p f ∨ B p f) :=
  (rayInjectiveExecutionEntries_presentationEquiv hMGU
      (rayInjectiveExecutionRaw_disjointUnion_noSelectedRay hMGU h')).symm.trans
    (rayInjectiveExecutionEntries_stages hMGU (hobj.disjointUnion hobj') hA hB hdisj
      (hren.disjointUnion h') (hnorm.disjointUnion h'))

end Lemma

/-! ## Selections -/

section Selections

variable {A B : Bool → Nat → Prop}

/-- **A colour selected by a union of selections** is selected by one of them. -/
theorem hasSelectedColour_or :
    ∀ {t : Term σ}, HasSelectedColour (fun p f => A p f ∨ B p f) t ↔
      HasSelectedColour A t ∨ HasSelectedColour B t
  | .var _ => ⟨fun h => h.elim, fun h => h.elim (fun h => h) (fun h => h)⟩
  | .app (.plain _) args => by
      change (∃ i, HasSelectedColour (fun p f => A p f ∨ B p f) (args i)) ↔
        (∃ i, HasSelectedColour A (args i)) ∨ ∃ i, HasSelectedColour B (args i)
      constructor
      · rintro ⟨i, hi⟩
        rcases hasSelectedColour_or.mp hi with h | h
        · exact .inl ⟨i, h⟩
        · exact .inr ⟨i, h⟩
      · rintro (⟨i, h⟩ | ⟨i, h⟩)
        · exact ⟨i, hasSelectedColour_or.mpr (.inl h)⟩
        · exact ⟨i, hasSelectedColour_or.mpr (.inr h)⟩
  | .app (.colour p f _) args => by
      change ((A p f ∨ B p f) ∨ ∃ i, HasSelectedColour (fun p f => A p f ∨ B p f) (args i)) ↔
        (A p f ∨ ∃ i, HasSelectedColour A (args i)) ∨ (B p f ∨ ∃ i, HasSelectedColour B (args i))
      constructor
      · rintro ((h | h) | ⟨i, hi⟩)
        · exact .inl (.inl h)
        · exact .inr (.inl h)
        · rcases hasSelectedColour_or.mp hi with h | h
          · exact .inl (.inr ⟨i, h⟩)
          · exact .inr (.inr ⟨i, h⟩)
      · rintro ((h | ⟨i, h⟩) | (h | ⟨i, h⟩))
        · exact .inl (.inl h)
        · exact .inr ⟨i, hasSelectedColour_or.mpr (.inl h)⟩
        · exact .inl (.inr h)
        · exact .inr ⟨i, hasSelectedColour_or.mpr (.inr h)⟩

/-- **With no ray for `B`, adding `B` to a selection changes no link.** -/
theorem RawConstellation.NoSelectedRay.sameLinks_or {R : RawConstellation σ}
    (h : R.NoSelectedRay B) : R.SameLinks A (fun p f => A p f ∨ B p f) := by
  intro i j r s
  unfold Dual
  rw [hasSelectedColour_or, hasSelectedColour_or]
  constructor
  · rintro ⟨h₁, h₂, h₃⟩
    exact ⟨.inl h₁, .inl h₂, h₃⟩
  · rintro ⟨h₁, h₂, h₃⟩
    exact ⟨h₁.resolve_right (h r), h₂.resolve_right (h s), h₃⟩

/-- **A union of constellations with no ray for `B` has none.** -/
theorem RawConstellation.NoSelectedRay.disjointUnion {Φ Φ' : RawConstellation σ}
    (h : Φ.NoSelectedRay B) (h' : Φ'.NoSelectedRay B) : (Φ.disjointUnion Φ').NoSelectedRay B := by
  intro k r
  rcases Nat.mod_two_eq_zero_or_one k with hk | hk
  · exact h (r.relabel (RawConstellation.disjointUnion_of_even Φ Φ' hk).symm)
  · exact h' (r.relabel (RawConstellation.disjointUnion_of_odd Φ Φ' hk).symm)

end Selections

end TranscendentalSyntax.SourceStellar
