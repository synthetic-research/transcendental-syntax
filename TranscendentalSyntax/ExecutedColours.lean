import TranscendentalSyntax.ExecutionConstellation
import TranscendentalSyntax.ObjectiveFragment

/-!
# The execution uses up its colours

The proof of ES2022 Thm 3.18 (p. 29) says that `Ex_B(Φ)` "already uses all
colours in `B`". On the ray-injective domain this holds: the execution for `B`
has no link for `B` (`rayInjectiveExecutionRaw_no_dependencyEdge`), in any
presentation (`rayInjectiveExecution_no_dependencyEdge_of_equivalent`,
`rayInjectiveExecutionConstellation_no_dependencyEdge`). This is about links: a
free ray with a colour in `B` can remain in the execution, with no ray to link to.

The proof goes back from a ray of the execution to the ray it actualises:
- each ray of the execution is, up to renaming, the actualisation of a free ray
  of a presentation of its class (`rayInjectiveExecutionRaw_ray`): that free
  ray with the principal solution's terms substituted
  (`RayInjectiveCorrectSaturatedDiagram.Presentation.output_toSource`);
- those terms are plain (`DiagramOver.PrincipalProblemSolution.plain_substitution`),
  so they add no colour (`HasSelectedColour.of_subst_plain`), and `Dual` survives
  undoing the substitution (`SourceDualDescent.dual_of_subst`);
- so a link of the execution for `B` gives a link of the input at a free ray of a
  saturated class, which a new occurrence of a star could use
  (`not_rayInjectiveSaturated_of_linkable`).

**No colour is lost either.** Going back the same way, if every ray of `Φ` has a
colour in `C`, so does every ray of every entry of its execution, for any selection
(`rayInjectiveExecution_hasSelectedColour`): a presentation renames the variables of
each star of `Φ` (`DiagramOver.raw_hasSelectedColour`), and substitution and renaming
keep colours. So the execution of a constellation all of whose rays are coloured has
no uncoloured ray. `Calibration.SequentTestsLiteralExamples` uses this against
Prop 5.7 under a literal reading of ES2022 Def 5.4 (#250).

Scope: proved for the execution built with the library's `Dual`, where each of
the two rays has some colour in `B`, one reading of ES2022 Def 2.11. Duality with
a colour in `B` that both rays share asks for more, so this execution has no such
link either. An execution built with that duality has other diagrams, saturation
and entries; the same argument is expected to work for it, but that is not
formalised. It is on the ray-injective domain, with ES2022's correctness, under
`hMGU`. It does not give
the proof's next step, `Ex_{A∪B}(Ex_B(Φ)) = Ex_A(Ex_B(Φ))`: under the library's
reading, a ray coloured only in `A` and one coloured only in `B` can be
`(A∪B)`-dual, and `Calibration.ConfluenceCounterexample` (#175) shows that the
step fails. Of the proof's steps, only that no link for `B` remains is shown here.
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature}

/-! ## Plain substitution adds no colour -/

/-- A plain term has no selected colour. -/
theorem PlainTerm.not_hasSelectedColour {A : Bool → Nat → Prop} {t : Term σ}
    (h : PlainTerm t) : ¬ HasSelectedColour A t := by
  induction h with
  | var x => exact fun h => h
  | app f args _ ih => exact fun ⟨i, hi⟩ => ih i hi

/-- **Substituting plain terms adds no selected colour.** -/
theorem HasSelectedColour.of_subst_plain {A : Bool → Nat → Prop} {μ : Nat → Term σ}
    (hμ : ∀ x, PlainTerm (μ x)) {t : Term σ} (h : HasSelectedColour A (Term.subst μ t)) :
    HasSelectedColour A t := by
  induction t with
  | var x => exact (PlainTerm.not_hasSelectedColour (hμ x) h).elim
  | app head args ih =>
      cases head with
      | plain f =>
          obtain ⟨i, hi⟩ := h
          exact ⟨i, ih i hi⟩
      | colour p f hf =>
          rcases h with hp | ⟨i, hi⟩
          · exact Or.inl hp
          · exact Or.inr ⟨i, ih i hi⟩

/-! ## Rays of the execution -/

variable {Ψ : Constellation σ} {A : Bool → Nat → Prop}

/-- **An output ray is a plain instance of a free ray**: the ray at the free
port, with the principal solution's terms, which are plain, substituted. -/
theorem RayInjectiveCorrectSaturatedDiagram.Presentation.output_toSource
    {d : RayInjectiveCorrectSaturatedDiagram Ψ A} (P : d.Presentation)
    (p : {p : RayPort P.diagram.diagram.presentation.graph // FreePort P.diagram p}) :
    ∃ r : IndexedRay P.diagram.raw (P.diagram.diagram.presentation.map.vertex p.val.vertex),
      r.index.val = p.val.position ∧ ∃ μ : Nat → Term σ, (∀ x, PlainTerm (μ x)) ∧
        (P.output p).toSource (ScopeCode.forFin _) = Term.subst μ r.value :=
  ⟨Classical.choose (P.diagram.rawRayAtAvailablePort p.val p.property.1),
    Classical.choose_spec (P.diagram.rawRayAtAvailablePort p.val p.property.1),
    fun x => (P.solution.substitution p.val.vertex x).toSource (ScopeCode.forFin _),
    fun _ => PlainScopedTerm.toSource _ (P.solution.plain_substitution _ _),
    SourceDualDescent.toSource_subst_fromTerm _ _ _ _⟩

variable {Φ : RawConstellation σ}

/-- **A ray of the execution is a renamed plain instance of a free ray** of a
presentation of its class. -/
theorem rayInjectiveExecutionRaw_ray
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    {j : Nat} (r : IndexedRay (rayInjectiveExecutionRaw hMGU Φ A) j) :
    ∃ d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Φ) A, ∃ P : d.Presentation,
      ∃ p : {p : RayPort P.diagram.diagram.presentation.graph // FreePort P.diagram p},
      ∃ r' : IndexedRay P.diagram.raw (P.diagram.diagram.presentation.map.vertex p.val.vertex),
        r'.index.val = p.val.position ∧
        ∃ ρ : VariablePermutation, ∃ μ : Nat → Term σ, (∀ x, PlainTerm (μ x)) ∧
          Term.rename ρ.forward r.value = Term.subst μ r'.value := by
  let o : (rayInjectiveExecutionRaw hMGU Φ A).Occurrence := ⟨j, by rw [r.found]; rfl⟩
  let d := (rayInjectiveExecutionRaw_occurrences hMGU).forward o
  have hstar : (rayInjectiveExecutionRaw hMGU Φ A).starAt o = ⟨r.count, r.star⟩ :=
    Option.get_of_eq_some _ r.found
  have hq : (Quotient.mk _ (⟨r.count, r.star⟩ : RawStar σ) : UnorderedAlphaStar σ) =
      (d.chosenPresentation hMGU).outputStar := by
    rw [← hstar]
    exact rayInjectiveExecutionRaw_starAt hMGU o
  obtain ⟨π, ρ, hρ⟩ := Quotient.exact hq
  let P := d.chosenPresentation hMGU
  obtain ⟨r', hr', μ, hμ, hout⟩ := P.output_toSource (P.diagram.freePortOrder.forward (π.forward r.index))
  exact ⟨d, P, _, r', hr', ρ, μ, hμ, (hρ r.index).trans hout⟩

/-! ## No link for the executed colours -/

/-- **The execution for `B` has no link for `B`**: a link would join two rays
that actualise free rays of saturated classes; those free rays are dual, so a new
occurrence of a star could be linked at the first one, against saturation. -/
theorem rayInjectiveExecutionRaw_no_dependencyEdge
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    (Φ : RawConstellation σ) (B : Bool → Nat → Prop)
    (e : DependencyEdge (rayInjectiveExecutionRaw hMGU Φ B) B) : False := by
  obtain ⟨d₁, P₁, p₁, r₁, hr₁, ρ₁, μ₁, hμ₁, h₁⟩ := rayInjectiveExecutionRaw_ray hMGU e.left
  obtain ⟨_, P₂, p₂, r₂, _, ρ₂, μ₂, hμ₂, h₂⟩ := rayInjectiveExecutionRaw_ray hMGU e.right
  have hdual : Dual B (Term.subst μ₁ r₁.value) (Term.subst μ₂ r₂.value) := by
    rw [← h₁, ← h₂]
    exact dual_rename B _ _ ρ₁ ρ₂ e.dual
  have hsource : Dual B r₁.value r₂.value :=
    SourceDualDescent.dual_of_subst B μ₁ μ₂ _ _ (HasSelectedColour.of_subst_plain hμ₁ hdual.1)
      (HasSelectedColour.of_subst_plain hμ₂ hdual.2.1) hdual
  -- The far ray, carried into the first class's presentation.
  obtain ⟨ρ, hρ⟩ := (quotientOfRaw_eq_iff_renaming P₂.diagram.raw P₁.diagram.raw).mp
    (P₂.diagram.identifies.trans P₁.diagram.identifies.symm)
  let j₂ := P₂.diagram.diagram.presentation.map.vertex p₂.val.vertex
  let far : IndexedRay P₁.diagram.raw j₂ :=
    { count := r₂.count
      star := renameStar (ρ j₂).forward r₂.star
      found := hρ ▸ (r₂.rename P₂.diagram.raw ρ).found
      index := r₂.index }
  let link : DependencyEdge P₁.diagram.raw B :=
    { source := P₁.diagram.diagram.presentation.map.vertex p₁.val.vertex
      target := j₂
      left := r₁
      right := far
      dual := by
        have h := dual_rename B _ _ VariablePermutation.identity (ρ j₂) hsource
        rwa [show VariablePermutation.identity.forward = id from rfl, Term.rename_id] at h }
  have hi : DiagramRayInjective P₁.diagram := by
    have h := d₁.val.property
    rw [← P₁.represents] at h
    exact h
  have hsat : RayInjectiveSaturated
      (⟨sourceDiagramOf P₁.diagram, hi⟩ : RayInjectiveDiagram (quotientOfRaw Φ) B) := by
    have h := d₁.property.1
    rwa [show d₁.val = ⟨sourceDiagramOf P₁.diagram, hi⟩ from Subtype.ext P₁.represents.symm] at h
  refine not_rayInjectiveSaturated_of_linkable P₁.diagram hi p₁.val.vertex true link rfl ?_ hsat
  change ¬ PortIncident P₁.diagram ⟨p₁.val.vertex, r₁.index.val⟩
  rw [hr₁]
  exact p₁.property.2

/-- **In any presentation**: a presentation equivalent to the execution has no
link for `B` either. -/
theorem rayInjectiveExecution_no_dependencyEdge_of_equivalent
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    {B : Bool → Nat → Prop} {R : RawConstellation σ}
    (h : R.PresentationEquivalent (rayInjectiveExecutionRaw hMGU Φ B))
    (e : DependencyEdge R B) : False :=
  let ⟨f⟩ := h
  rayInjectiveExecutionRaw_no_dependencyEdge hMGU Φ B (f.edge e)

/-- **So no raw presentation of the execution as a constellation has a link for
`B`.** -/
theorem rayInjectiveExecutionConstellation_no_dependencyEdge
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    {B : Bool → Nat → Prop} {R : RawConstellation σ}
    (hR : quotientOfRaw R = rayInjectiveExecutionConstellation hMGU Φ B)
    (e : DependencyEdge R B) : False :=
  rayInjectiveExecution_no_dependencyEdge_of_equivalent hMGU
    (RawConstellation.presentationEquivalent_of_quotient_eq hR) e

/-! ## Colours kept -/

/-- **The rays of a presentation of `Φ` have a colour in `C` when those of `Φ` do**: the
presentation renames the variables of each star (`quotientOfRaw_eq_iff_renaming`), and
renaming keeps colours (`hasSelectedColour_rename`). -/
theorem DiagramOver.raw_hasSelectedColour {C : Bool → Nat → Prop}
    (hΦ : ∀ {i : Nat} (r : IndexedRay Φ i), HasSelectedColour C r.value)
    (δ : DiagramOver (quotientOfRaw Φ) A) {i : Nat} (r : IndexedRay δ.raw i) :
    HasSelectedColour C r.value := by
  obtain ⟨ρ, hρ⟩ := (quotientOfRaw_eq_iff_renaming δ.raw Φ).mp δ.identifies
  let renamed : IndexedRay Φ i :=
    { count := r.count
      star := renameStar (ρ i).forward r.star
      found := (congrFun hρ i).symm.trans (r.rename δ.raw ρ).found
      index := r.index }
  exact (hasSelectedColour_rename C (ρ i).forward r.value).mp (hΦ renamed)

/-- **If every ray of `Φ` has a colour in `C`, so does every ray of every entry of its
execution**, for any selection `A` and in every representative of the entry. A ray of an
entry is, up to renaming, a free ray of a presentation of its class with the principal
solution's terms substituted (`Presentation.output_toSource`), and substitution and renaming
keep colours (`HasSelectedColour.subst`, `hasSelectedColour_rename`). With `C` holding every
colour: if every ray of `Φ` is coloured, so is every ray of the execution. -/
theorem rayInjectiveExecution_hasSelectedColour
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n)) {C : Bool → Nat → Prop}
    (hΦ : ∀ {i : Nat} (r : IndexedRay Φ i), HasSelectedColour C r.value)
    (d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Φ) A) {a : RawStar σ}
    (ha : (Quotient.mk _ a : UnorderedAlphaStar σ) = rayInjectiveExecution hMGU d)
    (k : Fin a.1) : HasSelectedColour C (a.2 k) := by
  let P := d.chosenPresentation hMGU
  obtain ⟨π, ρ, hρ⟩ := Quotient.exact ha
  obtain ⟨r, -, μ, -, hout⟩ := P.output_toSource (P.diagram.freePortOrder.forward (π.forward k))
  refine (hasSelectedColour_rename C ρ.forward (a.2 k)).mp ?_
  rw [hρ k]
  change HasSelectedColour C ((P.output _).toSource (ScopeCode.forFin _))
  rw [hout]
  exact (DiagramOver.raw_hasSelectedColour hΦ P.diagram r).subst μ

end TranscendentalSyntax.SourceStellar
