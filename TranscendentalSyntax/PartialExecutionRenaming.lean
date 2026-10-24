import TranscendentalSyntax.PartialExecutionFragment

/-!
# A local sufficient condition for semantic separation

Semantic separation (H1′, `RawConstellation.RenamesSelected`, #197) says that
executing for `B` only renames each free ray with a colour in `A`. It quantifies
over every correct saturated class for `B` and every presentation of it, so it is
hard to check directly. This module gives a condition on the rays of the
constellation alone that implies it. It is sufficient, not necessary: it asks
about every pair of rays that could be linked for `B`, not only the links of the
classes that occur, so a constellation can fail it and still satisfy H1′.
- **Renaming links** (`RawConstellation.RenamingLinked`): any two rays dual for `B`
  have colour-erased terms that are variants, one the other renamed by a
  permutation, which is thesis §62.9's exactness: the colour-erased rays at each
  link are α-equivalent. It is not ES2022 Def 3.9's wording, which asks each
  induced equation to have the shape `t ?= t`. Read literally, on the stars' own
  terms, that is syntactic identity, which depends on the presentation and is
  stronger; the library follows the thesis. Then every diagram for `B` has a
  solution that only identifies variables (`DiagramOver.renamingSolution`,
  `DiagramOver.renamingSolution_solves`): each link's equation holds once the
  variables it matches are sent to one chosen representative.
- **Principality transfer**
  (`RayInjectiveCorrectSaturatedDiagram.Presentation.output_renamed_of_solution`,
  in `PartialExecutionFragment`): a solution that sends a free ray's variables to
  distinct variables factors through the principal one, which then does so too,
  and the ray is only renamed
  (`RayInjectiveCorrectSaturatedDiagram.Presentation.output_renamed_of_var_injective`).
- **The condition** (`RawConstellation.RenamingLinked.renamesSelected`): renaming
  links for `B`, and at most one variable in each ray with a colour in `A`
  (`RawConstellation.SelectedAtMostOneVariable`), imply H1′. Injectivity on one
  variable is automatic. Both conditions are properties of the constellation
  (`RawConstellation.RenamingLinked.of_quotient_eq`,
  `RawConstellation.SelectedAtMostOneVariable.of_quotient_eq`).

This condition does not imply H1 (`RawConstellation.Separated`): a star may share
a variable between a ray with a colour in `A` and one with a colour in `B`, as long
as the links for `B` only rename, and `RenamingSeparationExamples` (`Calibration`)
checks a constellation that meets this condition and H2 but not H1. With H1 ⇒ H1′
(#197), that makes H1′ strictly weaker than H1. That H1 does not imply this
condition is by inspection only, not formalised: #187's constellation
`[+a(X), +b(Y)] + [−b(0)] + [−a(Z)]` is separated, but its link `+b(Y)`, `−b(0)`
instantiates `Y`, so it is not renaming-linked.

The cut-free tests of ES2022 Def 4.27 meet it, with `A = {±t}` and `B = {±c}`
(#201, in `ProofStructureTestExecution`: `ProofStructure.test?_renamingLinked`,
`ProofStructure.test?_renamesSelected`): every link inside such a test unifies
`p_v(g·X)` with `p_v(g·X′)`, and every `t`-ray `−addr_S(v, X)` has one variable.
Tests with cuts do not: a cut star `[−c.p(X), −c.p(X)]` against `+c.p(g·X′)` is
not a renaming link, as its own variable is instantiated. That leaves the `t`-rays
renamed, and H1′ still holds there, by the weaker absorbed links of
`PartialExecutionAbsorption` (`ProofStructureTestCuts`).

Scope: the ray-injective reconstruction of ES2022's execution, as in
`PartialExecutionFragment`. Renaming links are a source notion, thesis §62.9's
exactness (not ES2022 Def 3.9's literal `t ?= t`, above), and that they make every
diagram correct
(`RawConstellation.RenamingLinked.diagramsCorrect`, in `PartialExecutionNormalisation`)
is thesis §62.14, for every diagram rather than only the saturated ones. New
mathematics: no source states H1′, nor that exactness with at most one variable in
each ray coloured in `A` implies it.
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature}

/-! ## The conditions -/

section Conditions

variable {Φ Φ' : RawConstellation σ} {A B : Bool → Nat → Prop}

/-- **Renaming links for `B`**: any two rays dual for `B` have colour-erased terms
that are variants, one the other renamed by a permutation. This is thesis §62.9's
exactness: the two colour-erased rays at each link of `D[Φ; B]` are α-equivalent.
ES2022 Def 3.9's literal `t ?= t`, syntactic identity in a fixed presentation, is
stronger. -/
def RawConstellation.RenamingLinked (Φ : RawConstellation σ) (B : Bool → Nat → Prop) : Prop :=
  ∀ {i j : Nat} (s : IndexedRay Φ i) (s' : IndexedRay Φ j), Dual B s.value s'.value →
    ∃ π : VariablePermutation,
      Term.underlying s'.value = Term.rename π.forward (Term.underlying s.value)

/-- **Each ray with a colour in `A` has at most one variable.** -/
def RawConstellation.SelectedAtMostOneVariable (Φ : RawConstellation σ)
    (A : Bool → Nat → Prop) : Prop :=
  ∀ {i : Nat} (r : IndexedRay Φ i), HasSelectedColour A r.value →
    ∀ x y, r.value.HasVar x → r.value.HasVar y → x = y

/-- **Renaming links do not depend on the presentation**: the rays of an
equivalent presentation are the original rays renamed, star by star, and
duality and colour erasure commute with renaming. -/
theorem RawConstellation.RenamingLinked.of_presentationEquiv (e : Φ.PresentationEquiv Φ')
    (h : Φ.RenamingLinked B) : Φ'.RenamingLinked B := by
  intro i j s s' hd
  let π := (e.symm.star s.occurrence).permutation
  let π' := (e.symm.star s'.occurrence).permutation
  have hs : (e.symm.ray s).value = Term.rename π.forward s.value := e.symm.ray_value s
  have hs' : (e.symm.ray s').value = Term.rename π'.forward s'.value := e.symm.ray_value s'
  have hd' : Dual B (e.symm.ray s).value (e.symm.ray s').value := by
    rw [hs, hs']
    exact (dual_rename_iff B _ _ π π').mpr hd
  obtain ⟨τ, hτ⟩ := h (e.symm.ray s) (e.symm.ray s') hd'
  rw [hs, hs', Term.underlying_rename, Term.underlying_rename, Term.rename_comp] at hτ
  refine ⟨(π.trans τ).trans π'.symm, ?_⟩
  calc Term.underlying s'.value
      = Term.rename π'.backward (Term.rename π'.forward (Term.underlying s'.value)) :=
        (Term.rename_backward_forward π' _).symm
    _ = Term.rename π'.backward (Term.rename (τ.forward ∘ π.forward)
          (Term.underlying s.value)) := by rw [hτ]
    _ = Term.rename ((π.trans τ).trans π'.symm).forward (Term.underlying s.value) := by
        rw [Term.rename_comp]
        rfl

/-- **Two presentations of one constellation have renaming links together.** -/
theorem RawConstellation.RenamingLinked.of_quotient_eq (h : Φ.RenamingLinked B)
    (hq : quotientOfRaw Φ = quotientOfRaw Φ') : Φ'.RenamingLinked B :=
  let ⟨e⟩ := RawConstellation.presentationEquivalent_of_quotient_eq hq
  h.of_presentationEquiv e

/-- **At most one variable per ray with a colour in `A` does not depend on the
presentation**: renaming by a permutation is injective on variables. -/
theorem RawConstellation.SelectedAtMostOneVariable.of_presentationEquiv
    (e : Φ.PresentationEquiv Φ') (h : Φ.SelectedAtMostOneVariable A) :
    Φ'.SelectedAtMostOneVariable A := by
  intro i r hA x y hx hy
  let π := (e.symm.star r.occurrence).permutation
  have hr : (e.symm.ray r).value = Term.rename π.forward r.value := e.symm.ray_value r
  have hA' : HasSelectedColour A (e.symm.ray r).value := by
    rw [hr]
    exact hA.rename _
  have hxy := h (e.symm.ray r) hA' (π.forward x) (π.forward y)
    (by rw [hr]; exact hx.rename _) (by rw [hr]; exact hy.rename _)
  have hb := congrArg π.backward hxy
  rwa [π.leftInv, π.leftInv] at hb

/-- **Two presentations of one constellation have at most one variable per ray
with a colour in `A` together.** -/
theorem RawConstellation.SelectedAtMostOneVariable.of_quotient_eq
    (h : Φ.SelectedAtMostOneVariable A) (hq : quotientOfRaw Φ = quotientOfRaw Φ') :
    Φ'.SelectedAtMostOneVariable A :=
  let ⟨e⟩ := RawConstellation.presentationEquivalent_of_quotient_eq hq
  h.of_presentationEquiv e

end Conditions

/-! ## A solution that only identifies variables -/

section Solution

variable {Ψ : Constellation σ} {B : Bool → Nat → Prop}

/-- A substitution solves `t = τ(t)`, scoped at `w` and `u`, when it sends each
variable `x` at `u` where it sends `τ x` at `w`. -/
private theorem subst_fromTerm_rename {ι : Type} (ρ : ι → Nat → ScopedTerm σ ι) (u w : ι)
    (τ : Nat → Nat) (t : Term σ) (h : ∀ x, ρ w (τ x) = ρ u x) :
    ScopedTerm.subst ρ (ScopedTerm.fromTerm w (Term.rename τ t)) =
      ScopedTerm.subst ρ (ScopedTerm.fromTerm u t) := by
  induction t with
  | var x => exact h x
  | app head args ih =>
      change ScopedTerm.app head
        (fun i => ScopedTerm.subst ρ (ScopedTerm.fromTerm w (Term.rename τ (args i)))) =
        ScopedTerm.app head (fun i => ScopedTerm.subst ρ (ScopedTerm.fromTerm u (args i)))
      exact congrArg (ScopedTerm.app head) (funext ih)

/-- The permutation chosen for an edge's link, when the links are renaming. -/
private noncomputable def linkPermutation (δ : DiagramOver Ψ B)
    (hlink : δ.raw.RenamingLinked B) (e : Fin δ.diagram.presentation.graph.edgeCount) :
    VariablePermutation :=
  Classical.choose (hlink (δ.diagram.presentation.map.edge e).left
    (δ.diagram.presentation.map.edge e).right (δ.diagram.presentation.map.edge e).dual)

private theorem linkPermutation_spec (δ : DiagramOver Ψ B) (hlink : δ.raw.RenamingLinked B)
    (e : Fin δ.diagram.presentation.graph.edgeCount) :
    Term.underlying (δ.diagram.presentation.map.edge e).right.value =
      Term.rename (linkPermutation δ hlink e).forward
        (Term.underlying (δ.diagram.presentation.map.edge e).left.value) :=
  Classical.choose_spec (hlink (δ.diagram.presentation.map.edge e).left
    (δ.diagram.presentation.map.edge e).right (δ.diagram.presentation.map.edge e).dual)

/-- The scoped variables the links match: at each edge, a variable at its source
vertex and its image under the link's permutation at its target vertex. -/
private def linkRel (δ : DiagramOver Ψ B) (hlink : δ.raw.RenamingLinked B)
    (a b : Fin δ.diagram.presentation.graph.vertexCount × Nat) : Prop :=
  ∃ e x, a = (δ.diagram.presentation.graph.source e, x) ∧
    b = (δ.diagram.presentation.graph.target e, (linkPermutation δ hlink e).forward x)

/-- A chosen representative of a class of matched variables. -/
private noncomputable def linkRep (δ : DiagramOver Ψ B) (hlink : δ.raw.RenamingLinked B)
    (q : Quot (linkRel δ hlink)) : Fin δ.diagram.presentation.graph.vertexCount × Nat :=
  Classical.choose (Quot.exists_rep q)

/-- **A solution that only identifies variables**: each scoped variable goes to
the chosen representative of the variables the links match it with. -/
noncomputable def DiagramOver.renamingSolution (δ : DiagramOver Ψ B)
    (hlink : δ.raw.RenamingLinked B) :
    Fin δ.diagram.presentation.graph.vertexCount → Nat →
      ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount) :=
  fun v x =>
    let a := linkRep δ hlink (Quot.mk _ (v, x))
    .var a.1 a.2

/-- **It is variable-valued.** -/
theorem DiagramOver.renamingSolution_var (δ : DiagramOver Ψ B) (hlink : δ.raw.RenamingLinked B)
    (v : Fin δ.diagram.presentation.graph.vertexCount) (x : Nat) :
    ∃ w y, δ.renamingSolution hlink v x = .var w y :=
  ⟨_, _, rfl⟩

/-- **It solves every link's equation**: the link's permutation turns its source
ray's colour-erased term into its target ray's, and the solution sends matched
variables to one representative. -/
theorem DiagramOver.renamingSolution_solves (δ : DiagramOver Ψ B)
    (hlink : δ.raw.RenamingLinked B) (e : Fin δ.diagram.presentation.graph.edgeCount) :
    ScopedEquation.Satisfied (δ.renamingSolution hlink) (δ.underlyingEquation e) := by
  change ScopedTerm.subst (δ.renamingSolution hlink)
      (ScopedTerm.fromTerm (δ.diagram.presentation.graph.source e)
        (Term.underlying (δ.diagram.presentation.map.edge e).left.value)) =
    ScopedTerm.subst (δ.renamingSolution hlink)
      (ScopedTerm.fromTerm (δ.diagram.presentation.graph.target e)
        (Term.underlying (δ.diagram.presentation.map.edge e).right.value))
  rw [linkPermutation_spec δ hlink e]
  refine (subst_fromTerm_rename _ _ _ _ _ fun x => ?_).symm
  have hq : (Quot.mk (linkRel δ hlink) (δ.diagram.presentation.graph.source e, x)) =
      Quot.mk _ (δ.diagram.presentation.graph.target e, (linkPermutation δ hlink e).forward x) :=
    Quot.sound ⟨e, x, rfl, rfl⟩
  change (let a := linkRep δ hlink (Quot.mk _ (δ.diagram.presentation.graph.target e,
      (linkPermutation δ hlink e).forward x)); ScopedTerm.var a.1 a.2) =
    (let a := linkRep δ hlink (Quot.mk _ (δ.diagram.presentation.graph.source e, x));
      ScopedTerm.var a.1 a.2)
  rw [hq]

end Solution

/-! ## The condition implies semantic separation -/

section Condition

variable {Φ : RawConstellation σ} {A B : Bool → Nat → Prop}

/-- **Renaming links for `B`, and at most one variable in each ray with a colour in
`A`, imply semantic separation** (H1′): at a presentation of a class for `B`, the
solution that only identifies variables (`DiagramOver.renamingSolution`) sends the
one variable of a free ray with a colour in `A` to a variable, so the principal
solution only renames the ray
(`RayInjectiveCorrectSaturatedDiagram.Presentation.output_renamed_of_solution`). -/
theorem RawConstellation.RenamingLinked.renamesSelected (hlink : Φ.RenamingLinked B)
    (hone : Φ.SelectedAtMostOneVariable A) : Φ.RenamesSelected A B := by
  intro d P p r hr hA
  have hlink' : P.diagram.raw.RenamingLinked B :=
    hlink.of_quotient_eq P.diagram.identifies.symm
  have hone' : P.diagram.raw.SelectedAtMostOneVariable A :=
    hone.of_quotient_eq P.diagram.identifies.symm
  exact P.output_renamed_of_solution p r hr (P.diagram.renamingSolution hlink')
    (P.diagram.renamingSolution_solves hlink')
    (fun x _ => P.diagram.renamingSolution_var hlink' p.val.vertex x)
    fun x x' hx hx' _ => hone' r hA x x' hx hx'

end Condition

end TranscendentalSyntax.SourceStellar
