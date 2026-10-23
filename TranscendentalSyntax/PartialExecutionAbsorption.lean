import TranscendentalSyntax.PartialExecutionNormalisation
import TranscendentalSyntax.PartialExecutionUnion

/-!
# Absorbed links: links that instantiate a star all of whose rays are linked

#199's renaming links (`RawConstellation.RenamingLinked`) give semantic separation (H1′)
and, with unique partners and bounded support, normalisation (H2, #202). ES2022 Def 4.27's
tests with cuts break them: a cut star `[−c.p_u(X), −c.p_w(X)]` links to a test's rays
`+c.p_u(g·X′)` and `+c.p_w(g·X″)`, and `X` against `g·X′` is no renaming. The cut star's
own variable is instantiated there, but the cut star has no other ray, so nothing it
instantiates reaches an output. This module gives a condition on the rays alone that
covers such links.

- **Absorbed links** (`RawConstellation.AbsorbedLinked`), for a predicate `absRay` on
  rays, closed under renaming, and a term `τ`:
  - the rays of one star are all absorbed or none is;
  - two rays dual for `B`, neither absorbed, are linked by a renaming, as in #199;
  - two rays dual for `B` are never both absorbed;
  - a link from an absorbed ray `s` to a ray `s′` that is not is a *matching*: the
    colour-erased term of `s′` is that of `s` with every variable replaced by `τ`, then
    renamed by a permutation.

  Renaming links are the case with no absorbed ray
  (`RawConstellation.RenamingLinked.absorbedLinked`). The condition is a property of the
  constellation (`RawConstellation.AbsorbedLinked.of_quotient_eq`).
- **A solution** (`DiagramOver.absorbedSolution`). At a vertex with no absorbed ray, each
  variable goes to a chosen representative of the variables matched with it: through a
  renaming link, or as the variables that two links absorbed at one vertex hit at their
  other ends. At a vertex where a link is absorbed, every variable goes to `τ`, renamed
  into that link's other end and solved there. It solves every link's equation
  (`DiagramOver.absorbedSolution_solves`) and is variable-valued at the vertices whose
  rays are not absorbed (`DiagramOver.absorbedSolution_var`).
- **Consequences.**
  - Every diagram is correct (`RawConstellation.AbsorbedLinked.diagramsCorrect`), so
    with bounded support and unique partners, H2 holds
    (`RawConstellation.AbsorbedLinked.normalising`, through #202's
    `RawConstellation.UniquePartners.normalising_of_diagramsCorrect`).
  - With at most one variable in each ray with a colour in `A`, and no absorbed ray with
    such a colour, H1′ holds (`RawConstellation.AbsorbedLinked.renamesSelected`).
  - The condition passes to a union with a constellation that has no ray for `B` and no
    absorbed ray (`RawConstellation.AbsorbedLinked.disjointUnion`).

The tests of ES2022 Def 4.27 with cuts meet it, with `B = {±c}`, the cut stars' rays
absorbed and `τ = g·X` (`ProofStructureTestCuts`).

Scope: the ray-injective reconstruction of ES2022's execution, as in
`PartialExecutionFragment`. New implementation mathematics: the sources state neither
H1′, H2 nor this condition. It is sufficient, not necessary.
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature}

/-! ## The condition -/

section Condition

variable {Φ Φ' : RawConstellation σ} {B : Bool → Nat → Prop} {absRay : Term σ → Prop}
  {τ : Term σ}

/-- **Absorbed links for `B`**, with absorbed rays `absRay`, closed under renaming, and the
term `τ`: the rays of one star are all absorbed or none is; two rays dual for `B` that are
not absorbed have colour-erased terms that are variants; and a link from an absorbed ray
`s` goes to a ray `s′` that is not, whose colour-erased term is that of `s` with every
variable replaced by `τ`, renamed by a permutation. -/
structure RawConstellation.AbsorbedLinked (Φ : RawConstellation σ) (B : Bool → Nat → Prop)
    (absRay : Term σ → Prop) (τ : Term σ) : Prop where
  rename_closed : ∀ (π : VariablePermutation) (t : Term σ), absRay t →
    absRay (Term.rename π.forward t)
  homogeneous : ∀ {i j : Nat}, i = j → ∀ (r : IndexedRay Φ i) (s : IndexedRay Φ j),
    absRay r.value → absRay s.value
  renamed : ∀ {i j : Nat} (s : IndexedRay Φ i) (s' : IndexedRay Φ j),
    Dual B s.value s'.value → ¬ absRay s.value → ¬ absRay s'.value →
      ∃ π : VariablePermutation,
        Term.underlying s'.value = Term.rename π.forward (Term.underlying s.value)
  absorbed : ∀ {i j : Nat} (s : IndexedRay Φ i) (s' : IndexedRay Φ j),
    Dual B s.value s'.value → absRay s.value → ¬ absRay s'.value ∧
      ∃ π : VariablePermutation, Term.underlying s'.value =
        Term.rename π.forward (Term.subst (fun _ => τ) (Term.underlying s.value))

/-- A renamed ray is absorbed exactly when the ray is. -/
theorem RawConstellation.AbsorbedLinked.absRay_rename_iff (h : Φ.AbsorbedLinked B absRay τ)
    (π : VariablePermutation) (t : Term σ) : absRay (Term.rename π.forward t) ↔ absRay t := by
  refine ⟨fun ht => ?_, h.rename_closed π t⟩
  have h' := h.rename_closed π.symm _ ht
  change absRay (Term.rename π.backward (Term.rename π.forward t)) at h'
  rwa [Term.rename_backward_forward] at h'

/-- **Renaming links are absorbed links with no absorbed ray.** -/
theorem RawConstellation.RenamingLinked.absorbedLinked (hlink : Φ.RenamingLinked B)
    (τ : Term σ) : Φ.AbsorbedLinked B (fun _ => False) τ where
  rename_closed _ _ h := h
  homogeneous _ _ _ h := h.elim
  renamed s s' hd _ _ := hlink s s' hd
  absorbed _ _ _ h := h.elim

/-- **Absorbed links do not depend on the presentation**: the rays of an equivalent
presentation are the original rays renamed, star by star, and absorption, duality and
colour erasure commute with renaming, while a constant substitution ignores it. -/
theorem RawConstellation.AbsorbedLinked.of_presentationEquiv (e : Φ.PresentationEquiv Φ')
    (h : Φ.AbsorbedLinked B absRay τ) : Φ'.AbsorbedLinked B absRay τ where
  rename_closed := h.rename_closed
  homogeneous := by
    intro i j hij r s hr
    subst hij
    have hr' : absRay (e.symm.ray r).value := by
      rw [e.symm.ray_value r]
      exact h.rename_closed _ _ hr
    have hs' : absRay (e.symm.ray s).value := h.homogeneous rfl _ _ hr'
    rw [e.symm.ray_value s] at hs'
    exact (h.absRay_rename_iff _ _).mp hs'
  renamed := by
    intro i j s s' hd hs hs'
    let π := (e.symm.star s.occurrence).permutation
    let π' := (e.symm.star s'.occurrence).permutation
    have hsv : (e.symm.ray s).value = Term.rename π.forward s.value := e.symm.ray_value s
    have hsv' : (e.symm.ray s').value = Term.rename π'.forward s'.value := e.symm.ray_value s'
    have hd' : Dual B (e.symm.ray s).value (e.symm.ray s').value := by
      rw [hsv, hsv']
      exact (dual_rename_iff B _ _ π π').mpr hd
    have hn : ¬ absRay (e.symm.ray s).value := by
      rw [hsv, h.absRay_rename_iff]
      exact hs
    have hn' : ¬ absRay (e.symm.ray s').value := by
      rw [hsv', h.absRay_rename_iff]
      exact hs'
    obtain ⟨ρ, hρ⟩ := h.renamed _ _ hd' hn hn'
    rw [hsv, hsv', Term.underlying_rename, Term.underlying_rename, Term.rename_comp] at hρ
    refine ⟨(π.trans ρ).trans π'.symm, ?_⟩
    calc Term.underlying s'.value
        = Term.rename π'.backward (Term.rename π'.forward (Term.underlying s'.value)) :=
          (Term.rename_backward_forward π' _).symm
      _ = Term.rename π'.backward (Term.rename (ρ.forward ∘ π.forward)
            (Term.underlying s.value)) := by rw [hρ]
      _ = Term.rename ((π.trans ρ).trans π'.symm).forward (Term.underlying s.value) := by
          rw [Term.rename_comp]
          rfl
  absorbed := by
    intro i j s s' hd hs
    let π := (e.symm.star s.occurrence).permutation
    let π' := (e.symm.star s'.occurrence).permutation
    have hsv : (e.symm.ray s).value = Term.rename π.forward s.value := e.symm.ray_value s
    have hsv' : (e.symm.ray s').value = Term.rename π'.forward s'.value := e.symm.ray_value s'
    have hd' : Dual B (e.symm.ray s).value (e.symm.ray s').value := by
      rw [hsv, hsv']
      exact (dual_rename_iff B _ _ π π').mpr hd
    have ha : absRay (e.symm.ray s).value := by
      rw [hsv]
      exact h.rename_closed _ _ hs
    obtain ⟨hn', ρ, hρ⟩ := h.absorbed _ _ hd' ha
    refine ⟨fun h' => hn' (by rw [hsv']; exact h.rename_closed _ _ h'), ρ.trans π'.symm, ?_⟩
    rw [hsv, hsv', Term.underlying_rename, Term.underlying_rename, Term.subst_rename] at hρ
    calc Term.underlying s'.value
        = Term.rename π'.backward (Term.rename π'.forward (Term.underlying s'.value)) :=
          (Term.rename_backward_forward π' _).symm
      _ = Term.rename π'.backward (Term.rename ρ.forward
            (Term.subst (fun _ => τ) (Term.underlying s.value))) := by rw [hρ]
      _ = Term.rename (ρ.trans π'.symm).forward
            (Term.subst (fun _ => τ) (Term.underlying s.value)) := by
          rw [Term.rename_comp]
          rfl

/-- **Two presentations of one constellation have absorbed links together.** -/
theorem RawConstellation.AbsorbedLinked.of_quotient_eq (h : Φ.AbsorbedLinked B absRay τ)
    (hq : quotientOfRaw Φ = quotientOfRaw Φ') : Φ'.AbsorbedLinked B absRay τ :=
  let ⟨e⟩ := RawConstellation.presentationEquivalent_of_quotient_eq hq
  h.of_presentationEquiv e

end Condition

/-! ## A solution for absorbed links -/

section Solution

variable {Ψ : Constellation σ} {B : Bool → Nat → Prop} {absRay : Term σ → Prop} {τ : Term σ}

/-- Substitutions that agree at a vertex agree on a term scoped there. -/
private theorem subst_fromTerm_congr {ι : Type} (θ θ' : ι → Nat → ScopedTerm σ ι) (v : ι)
    (h : ∀ x, θ v x = θ' v x) (t : Term σ) :
    ScopedTerm.subst θ (ScopedTerm.fromTerm v t) =
      ScopedTerm.subst θ' (ScopedTerm.fromTerm v t) := by
  induction t with
  | var x => exact h x
  | app head args ih =>
      change ScopedTerm.app head (fun i => ScopedTerm.subst θ (ScopedTerm.fromTerm v (args i))) =
        ScopedTerm.app head (fun i => ScopedTerm.subst θ' (ScopedTerm.fromTerm v (args i)))
      exact congrArg (ScopedTerm.app head) (funext ih)

/-- A substitution solves `t = τ(t)`, scoped at `w` and `u`, when it sends each variable
`x` at `u` where it sends `τ x` at `w`. -/
private theorem subst_fromTerm_rename {ι : Type} (ρ : ι → Nat → ScopedTerm σ ι) (u w : ι)
    (π : Nat → Nat) (t : Term σ) (h : ∀ x, ρ w (π x) = ρ u x) :
    ScopedTerm.subst ρ (ScopedTerm.fromTerm w (Term.rename π t)) =
      ScopedTerm.subst ρ (ScopedTerm.fromTerm u t) := by
  induction t with
  | var x => exact h x
  | app head args ih =>
      change ScopedTerm.app head
        (fun i => ScopedTerm.subst ρ (ScopedTerm.fromTerm w (Term.rename π (args i)))) =
        ScopedTerm.app head (fun i => ScopedTerm.subst ρ (ScopedTerm.fromTerm u (args i)))
      exact congrArg (ScopedTerm.app head) (funext ih)

/-- A term substituted, then scoped at `t` and solved, is the term scoped at any `s` and
solved with the substitution's images. -/
private theorem subst_fromTerm_subst {ι : Type} (θ : ι → Nat → ScopedTerm σ ι) (s t : ι)
    (μ : Nat → Term σ) (u : Term σ) :
    ScopedTerm.subst θ (ScopedTerm.fromTerm t (Term.subst μ u)) =
      ScopedTerm.subst (fun _ x => ScopedTerm.subst θ (ScopedTerm.fromTerm t (μ x)))
        (ScopedTerm.fromTerm s u) := by
  induction u with
  | var x => rfl
  | app head args ih =>
      change ScopedTerm.app head
        (fun i => ScopedTerm.subst θ (ScopedTerm.fromTerm t (Term.subst μ (args i)))) =
        ScopedTerm.app head (fun i => ScopedTerm.subst
          (fun _ x => ScopedTerm.subst θ (ScopedTerm.fromTerm t (μ x)))
          (ScopedTerm.fromTerm s (args i)))
      exact congrArg (ScopedTerm.app head) (funext ih)

/-- An edge is **absorbed at** a vertex when its ray there is absorbed. -/
private def AbsorbedAt (δ : DiagramOver Ψ B) (absRay : Term σ → Prop)
    (e : Fin δ.diagram.presentation.graph.edgeCount)
    (v : Fin δ.diagram.presentation.graph.vertexCount) : Prop :=
  (absRay (δ.diagram.presentation.map.edge e).left.value ∧
      δ.diagram.presentation.graph.source e = v) ∨
    (absRay (δ.diagram.presentation.map.edge e).right.value ∧
      δ.diagram.presentation.graph.target e = v)

open Classical in
/-- The other end of an edge: its target when its left ray is absorbed, its source
otherwise. -/
private noncomputable def otherEnd (δ : DiagramOver Ψ B) (absRay : Term σ → Prop)
    (e : Fin δ.diagram.presentation.graph.edgeCount) :
    Fin δ.diagram.presentation.graph.vertexCount :=
  if absRay (δ.diagram.presentation.map.edge e).left.value then
    δ.diagram.presentation.graph.target e
  else δ.diagram.presentation.graph.source e

open Classical in
/-- The permutation of an edge: the absorbed links' when one of its rays is absorbed, and
otherwise the renaming of its left ray's colour-erased term into its right one's. -/
private noncomputable def edgePermutation (δ : DiagramOver Ψ B)
    (hc : δ.raw.AbsorbedLinked B absRay τ) (e : Fin δ.diagram.presentation.graph.edgeCount) :
    VariablePermutation :=
  if hl : absRay (δ.diagram.presentation.map.edge e).left.value then
    Classical.choose (hc.absorbed _ _ (δ.diagram.presentation.map.edge e).dual hl).2
  else if hr : absRay (δ.diagram.presentation.map.edge e).right.value then
    Classical.choose (hc.absorbed _ _ (δ.diagram.presentation.map.edge e).dual.symm hr).2
  else Classical.choose (hc.renamed _ _ (δ.diagram.presentation.map.edge e).dual hl hr)

private theorem edgePermutation_left (δ : DiagramOver Ψ B) (hc : δ.raw.AbsorbedLinked B absRay τ)
    (e : Fin δ.diagram.presentation.graph.edgeCount)
    (hl : absRay (δ.diagram.presentation.map.edge e).left.value) :
    Term.underlying (δ.diagram.presentation.map.edge e).right.value =
      Term.rename (edgePermutation δ hc e).forward
        (Term.subst (fun _ => τ)
          (Term.underlying (δ.diagram.presentation.map.edge e).left.value)) := by
  unfold edgePermutation
  rw [dite_eq_left hl]
  exact Classical.choose_spec (hc.absorbed _ _ (δ.diagram.presentation.map.edge e).dual hl).2

private theorem edgePermutation_right (δ : DiagramOver Ψ B)
    (hc : δ.raw.AbsorbedLinked B absRay τ) (e : Fin δ.diagram.presentation.graph.edgeCount)
    (hl : ¬ absRay (δ.diagram.presentation.map.edge e).left.value)
    (hr : absRay (δ.diagram.presentation.map.edge e).right.value) :
    Term.underlying (δ.diagram.presentation.map.edge e).left.value =
      Term.rename (edgePermutation δ hc e).forward
        (Term.subst (fun _ => τ)
          (Term.underlying (δ.diagram.presentation.map.edge e).right.value)) := by
  unfold edgePermutation
  rw [dite_eq_right hl, dite_eq_left hr]
  exact Classical.choose_spec (hc.absorbed _ _ (δ.diagram.presentation.map.edge e).dual.symm hr).2

private theorem edgePermutation_renaming (δ : DiagramOver Ψ B)
    (hc : δ.raw.AbsorbedLinked B absRay τ) (e : Fin δ.diagram.presentation.graph.edgeCount)
    (hl : ¬ absRay (δ.diagram.presentation.map.edge e).left.value)
    (hr : ¬ absRay (δ.diagram.presentation.map.edge e).right.value) :
    Term.underlying (δ.diagram.presentation.map.edge e).right.value =
      Term.rename (edgePermutation δ hc e).forward
        (Term.underlying (δ.diagram.presentation.map.edge e).left.value) := by
  unfold edgePermutation
  rw [dite_eq_right hl, dite_eq_right hr]
  exact Classical.choose_spec (hc.renamed _ _ (δ.diagram.presentation.map.edge e).dual hl hr)

/-- **No edge is absorbed at a vertex whose star has a ray that is not absorbed**: the rays
of one star are all absorbed or none is. -/
private theorem not_absorbedAt (δ : DiagramOver Ψ B) (hc : δ.raw.AbsorbedLinked B absRay τ)
    {v : Fin δ.diagram.presentation.graph.vertexCount} {i : Nat}
    (hi : i = δ.diagram.presentation.map.vertex v) (r : IndexedRay δ.raw i)
    (hr : ¬ absRay r.value) (e : Fin δ.diagram.presentation.graph.edgeCount) :
    ¬ AbsorbedAt δ absRay e v := by
  rintro (⟨he, hs⟩ | ⟨he, ht⟩)
  · exact hr (hc.homogeneous (((δ.diagram.presentation.map.preservesSource e).trans
      (congrArg _ hs)).trans hi.symm) _ r he)
  · exact hr (hc.homogeneous (((δ.diagram.presentation.map.preservesTarget e).trans
      (congrArg _ ht)).trans hi.symm) _ r he)

/-- The scoped variables the links match: a variable at one end of a link between rays
that are not absorbed and its image at the other end; and, for two links absorbed at one
vertex, the variables they hit at their other ends. -/
private def absorbedRel (δ : DiagramOver Ψ B) (hc : δ.raw.AbsorbedLinked B absRay τ)
    (a b : Fin δ.diagram.presentation.graph.vertexCount × Nat) : Prop :=
  (∃ e x, ¬ absRay (δ.diagram.presentation.map.edge e).left.value ∧
      ¬ absRay (δ.diagram.presentation.map.edge e).right.value ∧
      a = (δ.diagram.presentation.graph.source e, x) ∧
      b = (δ.diagram.presentation.graph.target e, (edgePermutation δ hc e).forward x)) ∨
    ∃ e e' v y, AbsorbedAt δ absRay e v ∧ AbsorbedAt δ absRay e' v ∧
      a = (otherEnd δ absRay e, (edgePermutation δ hc e).forward y) ∧
      b = (otherEnd δ absRay e', (edgePermutation δ hc e').forward y)

/-- A chosen representative of a class of matched variables. -/
private noncomputable def absorbedRep (δ : DiagramOver Ψ B) (hc : δ.raw.AbsorbedLinked B absRay τ)
    (q : Quot (absorbedRel δ hc)) : Fin δ.diagram.presentation.graph.vertexCount × Nat :=
  Classical.choose (Quot.exists_rep q)

/-- Each scoped variable goes to the representative of its class. -/
private noncomputable def baseSolution (δ : DiagramOver Ψ B)
    (hc : δ.raw.AbsorbedLinked B absRay τ) :
    Fin δ.diagram.presentation.graph.vertexCount → Nat →
      ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount) :=
  fun v x =>
    let a := absorbedRep δ hc (Quot.mk _ (v, x))
    .var a.1 a.2

private theorem baseSolution_eq (δ : DiagramOver Ψ B) (hc : δ.raw.AbsorbedLinked B absRay τ)
    {a b : Fin δ.diagram.presentation.graph.vertexCount × Nat}
    (h : Quot.mk (absorbedRel δ hc) a = Quot.mk _ b) :
    baseSolution δ hc a.1 a.2 = baseSolution δ hc b.1 b.2 := by
  change (let c := absorbedRep δ hc (Quot.mk _ a); ScopedTerm.var c.1 c.2) =
    (let c := absorbedRep δ hc (Quot.mk _ b); ScopedTerm.var c.1 c.2)
  rw [h]

/-- The value at a vertex where the edge `e` is absorbed: `τ`, renamed by the edge's
permutation and scoped at its other end, solved there. -/
private noncomputable def absorbedValue (δ : DiagramOver Ψ B)
    (hc : δ.raw.AbsorbedLinked B absRay τ) (e : Fin δ.diagram.presentation.graph.edgeCount) :
    ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount) :=
  ScopedTerm.subst (baseSolution δ hc)
    (ScopedTerm.fromTerm (otherEnd δ absRay e) (Term.rename (edgePermutation δ hc e).forward τ))

/-- **Two edges absorbed at one vertex give it one value**: the variables they hit at
their other ends are matched. -/
private theorem absorbedValue_eq (δ : DiagramOver Ψ B) (hc : δ.raw.AbsorbedLinked B absRay τ)
    {e e' : Fin δ.diagram.presentation.graph.edgeCount}
    {v : Fin δ.diagram.presentation.graph.vertexCount}
    (he : AbsorbedAt δ absRay e v) (he' : AbsorbedAt δ absRay e' v) :
    absorbedValue δ hc e = absorbedValue δ hc e' := by
  have key : ∀ t : Term σ,
      ScopedTerm.subst (baseSolution δ hc)
          (ScopedTerm.fromTerm (otherEnd δ absRay e)
            (Term.rename (edgePermutation δ hc e).forward t)) =
        ScopedTerm.subst (baseSolution δ hc)
          (ScopedTerm.fromTerm (otherEnd δ absRay e')
            (Term.rename (edgePermutation δ hc e').forward t)) := by
    intro t
    induction t with
    | var y =>
        exact baseSolution_eq δ hc (Quot.sound (Or.inr ⟨e, e', v, y, he, he', rfl, rfl⟩))
    | app head args ih =>
        change ScopedTerm.app head (fun i => ScopedTerm.subst (baseSolution δ hc)
            (ScopedTerm.fromTerm (otherEnd δ absRay e)
              (Term.rename (edgePermutation δ hc e).forward (args i)))) =
          ScopedTerm.app head (fun i => ScopedTerm.subst (baseSolution δ hc)
            (ScopedTerm.fromTerm (otherEnd δ absRay e')
              (Term.rename (edgePermutation δ hc e').forward (args i))))
        exact congrArg (ScopedTerm.app head) (funext ih)
  exact key τ

open Classical in
/-- **A solution for absorbed links**: at a vertex where a link is absorbed, every
variable goes to that link's value (`τ` solved at its other end); elsewhere, each variable
goes to the representative of the variables matched with it. -/
noncomputable def DiagramOver.absorbedSolution (δ : DiagramOver Ψ B)
    (hc : δ.raw.AbsorbedLinked B absRay τ) :
    Fin δ.diagram.presentation.graph.vertexCount → Nat →
      ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount) :=
  fun v x =>
    if h : ∃ e, AbsorbedAt δ absRay e v then absorbedValue δ hc (Classical.choose h)
    else baseSolution δ hc v x

private theorem absorbedSolution_absorbed (δ : DiagramOver Ψ B)
    (hc : δ.raw.AbsorbedLinked B absRay τ) {e : Fin δ.diagram.presentation.graph.edgeCount}
    {v : Fin δ.diagram.presentation.graph.vertexCount} (he : AbsorbedAt δ absRay e v) (x : Nat) :
    δ.absorbedSolution hc v x = absorbedValue δ hc e := by
  have h : ∃ e', AbsorbedAt δ absRay e' v := ⟨e, he⟩
  unfold DiagramOver.absorbedSolution
  rw [dite_eq_left h]
  exact absorbedValue_eq δ hc (Classical.choose_spec h) he

private theorem absorbedSolution_base (δ : DiagramOver Ψ B)
    (hc : δ.raw.AbsorbedLinked B absRay τ) {v : Fin δ.diagram.presentation.graph.vertexCount}
    {i : Nat} (hi : i = δ.diagram.presentation.map.vertex v) (r : IndexedRay δ.raw i)
    (hr : ¬ absRay r.value) (x : Nat) :
    δ.absorbedSolution hc v x = baseSolution δ hc v x := by
  unfold DiagramOver.absorbedSolution
  exact dite_eq_right (fun ⟨e, he⟩ => not_absorbedAt δ hc hi r hr e he)

/-- **The solution solves every link's equation.** A link between rays that are not
absorbed is solved as in #199. A link from an absorbed ray solves, at its absorbed end, to
the value the solution gives every variable there; at its other end the matching gives
the same term. -/
theorem DiagramOver.absorbedSolution_solves (δ : DiagramOver Ψ B)
    (hc : δ.raw.AbsorbedLinked B absRay τ) (e : Fin δ.diagram.presentation.graph.edgeCount) :
    ScopedEquation.Satisfied (δ.absorbedSolution hc) (δ.underlyingEquation e) := by
  change ScopedTerm.subst (δ.absorbedSolution hc)
      (ScopedTerm.fromTerm (δ.diagram.presentation.graph.source e)
        (Term.underlying (δ.diagram.presentation.map.edge e).left.value)) =
    ScopedTerm.subst (δ.absorbedSolution hc)
      (ScopedTerm.fromTerm (δ.diagram.presentation.graph.target e)
        (Term.underlying (δ.diagram.presentation.map.edge e).right.value))
  by_cases hl : absRay (δ.diagram.presentation.map.edge e).left.value
  · have hr : ¬ absRay (δ.diagram.presentation.map.edge e).right.value :=
      (hc.absorbed _ _ (δ.diagram.presentation.map.edge e).dual hl).1
    have hother : otherEnd δ absRay e = δ.diagram.presentation.graph.target e := by
      unfold otherEnd
      simp [hl]
    rw [subst_fromTerm_congr _ (fun _ _ => absorbedValue δ hc e) _
        (absorbedSolution_absorbed δ hc (Or.inl ⟨hl, rfl⟩)),
      subst_fromTerm_congr _ (baseSolution δ hc) _
        (absorbedSolution_base δ hc (δ.diagram.presentation.map.preservesTarget e) _ hr),
      edgePermutation_left δ hc e hl, SourceDualDescent.rename_subst,
      subst_fromTerm_subst _ (δ.diagram.presentation.graph.source e)]
    unfold absorbedValue
    rw [hother]
  · by_cases hr : absRay (δ.diagram.presentation.map.edge e).right.value
    · have hother : otherEnd δ absRay e = δ.diagram.presentation.graph.source e := by
        unfold otherEnd
        simp [hl]
      rw [subst_fromTerm_congr _ (fun _ _ => absorbedValue δ hc e) _
          (absorbedSolution_absorbed δ hc (Or.inr ⟨hr, rfl⟩)),
        subst_fromTerm_congr _ (baseSolution δ hc) _
          (absorbedSolution_base δ hc (δ.diagram.presentation.map.preservesSource e) _ hl),
        edgePermutation_right δ hc e hl hr, SourceDualDescent.rename_subst,
        subst_fromTerm_subst _ (δ.diagram.presentation.graph.target e)]
      unfold absorbedValue
      rw [hother]
    · rw [subst_fromTerm_congr _ (baseSolution δ hc) _
          (absorbedSolution_base δ hc (δ.diagram.presentation.map.preservesSource e) _ hl),
        subst_fromTerm_congr _ (baseSolution δ hc) _
          (absorbedSolution_base δ hc (δ.diagram.presentation.map.preservesTarget e) _ hr),
        edgePermutation_renaming δ hc e hl hr]
      exact (subst_fromTerm_rename _ _ _ _ _ fun x =>
        (baseSolution_eq δ hc (Quot.sound (Or.inl ⟨e, x, hl, hr, rfl, rfl⟩))).symm).symm

/-- **The solution is variable-valued where the rays are not absorbed.** -/
theorem DiagramOver.absorbedSolution_var (δ : DiagramOver Ψ B)
    (hc : δ.raw.AbsorbedLinked B absRay τ) {v : Fin δ.diagram.presentation.graph.vertexCount}
    (r : IndexedRay δ.raw (δ.diagram.presentation.map.vertex v)) (hr : ¬ absRay r.value)
    (x : Nat) : ∃ w y, δ.absorbedSolution hc v x = .var w y := by
  rw [absorbedSolution_base δ hc rfl r hr x]
  exact ⟨_, _, rfl⟩

end Solution

/-! ## Consequences -/

section Consequences

variable {Φ : RawConstellation σ} {A B : Bool → Nat → Prop} {absRay : Term σ → Prop}
  {τ : Term σ}

/-- **Absorbed links make every diagram correct**, by `DiagramOver.absorbedSolution`. -/
theorem RawConstellation.AbsorbedLinked.diagramsCorrect (hc : Φ.AbsorbedLinked B absRay τ) :
    Φ.DiagramsCorrect B :=
  fun δ => ⟨_, (presentedDiagramOver δ).absorbedSolution_solves hc⟩

/-- **Unique partners and absorbed links give normalisation** (H2), with bounded support. -/
theorem RawConstellation.AbsorbedLinked.normalising {N : Nat} (hc : Φ.AbsorbedLinked B absRay τ)
    (hN : Φ.SupportBelow N) (hup : Φ.UniquePartners B) : Φ.Normalising B :=
  hup.normalising_of_diagramsCorrect hN hc.diagramsCorrect

/-- **Absorbed links, at most one variable in each ray with a colour in `A`, and no
absorbed ray with such a colour, imply semantic separation** (H1′): at a presentation of a
class for `B`, a free ray with a colour in `A` is not absorbed, so the solution
(`DiagramOver.absorbedSolution`) sends its variable to a variable, and the principal
solution only renames it
(`RayInjectiveCorrectSaturatedDiagram.Presentation.output_renamed_of_solution`). -/
theorem RawConstellation.AbsorbedLinked.renamesSelected (hc : Φ.AbsorbedLinked B absRay τ)
    (hone : Φ.SelectedAtMostOneVariable A) (hA : ∀ t, absRay t → ¬ HasSelectedColour A t) :
    Φ.RenamesSelected A B := by
  intro d P p r hr hAr
  have hc' : P.diagram.raw.AbsorbedLinked B absRay τ :=
    hc.of_quotient_eq P.diagram.identifies.symm
  have hone' : P.diagram.raw.SelectedAtMostOneVariable A :=
    hone.of_quotient_eq P.diagram.identifies.symm
  exact P.output_renamed_of_solution p r hr (P.diagram.absorbedSolution hc')
    (P.diagram.absorbedSolution_solves hc')
    (fun x _ => P.diagram.absorbedSolution_var hc' r (fun h => hA _ h hAr) x)
    fun x x' hx hx' _ => hone' r hAr x x' hx hx'

/-- A ray of the union with a colour in `B` is at an even index, when `Ψ` has none. -/
private theorem even_of_selected {Ψ : RawConstellation σ} (h' : Ψ.NoSelectedRay B) {k : Nat}
    (r : IndexedRay (Φ.disjointUnion Ψ) k) (hr : HasSelectedColour B r.value) : k % 2 = 0 := by
  rcases Nat.mod_two_eq_zero_or_one k with hk | hk
  · exact hk
  · exact (h' (r.relabel (RawConstellation.disjointUnion_of_odd Φ Ψ hk).symm) hr).elim

/-- **Absorbed links pass to the union** with a constellation that has no ray for `B` and
no absorbed ray: every link of the union for `B` is a link of `Φ`. -/
theorem RawConstellation.AbsorbedLinked.disjointUnion {Ψ : RawConstellation σ}
    (h : Φ.AbsorbedLinked B absRay τ) (h' : Ψ.NoSelectedRay B)
    (hΨ : ∀ {i : Nat} (r : IndexedRay Ψ i), ¬ absRay r.value) :
    (Φ.disjointUnion Ψ).AbsorbedLinked B absRay τ where
  rename_closed := h.rename_closed
  homogeneous := by
    intro i j hij r s hr
    subst hij
    rcases Nat.mod_two_eq_zero_or_one i with hi | hi
    · exact h.homogeneous rfl (r.relabel (RawConstellation.disjointUnion_of_even Φ Ψ hi).symm)
        (s.relabel (RawConstellation.disjointUnion_of_even Φ Ψ hi).symm) hr
    · exact (hΨ (r.relabel (RawConstellation.disjointUnion_of_odd Φ Ψ hi).symm) hr).elim
  renamed s s' hd hs hs' :=
    h.renamed
      (s.relabel (RawConstellation.disjointUnion_of_even Φ Ψ (even_of_selected h' s hd.1)).symm)
      (s'.relabel (RawConstellation.disjointUnion_of_even Φ Ψ
        (even_of_selected h' s' hd.2.1)).symm) hd hs hs'
  absorbed s s' hd hs :=
    h.absorbed
      (s.relabel (RawConstellation.disjointUnion_of_even Φ Ψ (even_of_selected h' s hd.1)).symm)
      (s'.relabel (RawConstellation.disjointUnion_of_even Φ Ψ
        (even_of_selected h' s' hd.2.1)).symm) hd hs

end Consequences

end TranscendentalSyntax.SourceStellar
