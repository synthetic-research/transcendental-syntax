import TranscendentalSyntax.ExecutedColours

/-!
# The fragment for partial execution

ES2022 says after Def 2.2 (p. 9) that it only uses rays with colours as prefix,
and thesis §48.7 calls a ray **objective** when it is uncoloured or a colour
applied to uncoloured arguments (`ObjectiveRay`, `PrefixRay`,
`RawConstellation.Objective`). The worked examples of both write selections as
colour names, both polarities included: selections closed under `op`
(`OpClosed`). This module gathers what the repaired partial execution of
ES2022 Lemma 3.17 proposed on #135 uses about that fragment:
- **objectivity is a property of the constellation**: it does not depend on the
  presentation (`RawConstellation.Objective.of_presentationEquiv`,
  `RawConstellation.Objective.of_quotient_eq`);
- **no mixed links**: with selections closed under `op`, a link for `A ∪ B`
  between objective rays is a link for `A` or for `B` (`prefix_dual_union`,
  `ObjectiveRay.dual_union`, #178), and with disjoint selections an objective
  ray with a colour in `A` has none in `B`
  (`ObjectiveRay.not_hasSelectedColour_of_disjoint`);
- **execution keeps the fragment** (`rayInjectiveExecutionRaw_objective`): its
  rays are renamed plain instances of free rays;
- **separation** (H1, `RawConstellation.Separated`): no star shares a variable
  between a ray with a colour in `A` and a ray with a colour in `B`. Under it,
  executing for `B` only renames the rays with a colour in `A`
  (`RayInjectiveCorrectSaturatedDiagram.Presentation.output_renamed`): their
  variables occur in no equation, and a principal solution sends such variables
  to distinct variables
  (`RayInjectiveCorrectSaturatedDiagram.Presentation.output_renamed_of_not_occurs`,
  `ScopedEquation.PrincipalFamilySolution.outside_var`,
  `ScopedEquation.PrincipalFamilySolution.outside_injective`,
  `DiagramOver.not_occursInFamily_of_separated`). One renaming serves all of a
  presentation's free rays with a colour in `A` at once, so shared variables
  stay shared (`RayInjectiveCorrectSaturatedDiagram.Presentation.output_variant_selected`);
- **semantic separation** (H1′, `RawConstellation.RenamesSelected`): executing for
  `B` only renames each free ray with a colour in `A`, which is all that the
  repaired partial execution uses. H1 implies it
  (`RawConstellation.Separated.renamesSelected`), and it is a property of the
  constellation (`RawConstellation.RenamesSelected.of_quotient_eq`). Each such ray
  has its own renaming: H1′ does not give one renaming shared by all of them, which
  `output_variant_selected` still needs H1 for. H1′ can hold without H1, when the
  links for `B` only rename: `PartialExecutionRenaming` gives such a condition, and
  `RenamingSeparationExamples` (`Calibration`) a constellation meeting it but not
  H1. ES2022 Def 4.27's cut-free test stars `[−addr_S(v, X), +c.p_v(g·X)]` share `X`
  between a `t`-ray and a `c`-ray, so they break H1 (by inspection), while every link
  inside such a test unifies `g·X` with `g·X′`: the tests are renaming-linked and meet
  H1′ (#201's `ProofStructure.test?_renamingLinked` and
  `ProofStructure.test?_renamesSelected`, in `ProofStructureTestExecution`). Under H1′,
  links for `A` survive the execution for `B` (`dual_rename_iff`,
  `RayInjectiveCorrectSaturatedDiagram.Presentation.output_dual_iff`), and a ray of
  the execution with a colour in `A` is a renamed free ray
  (`rayInjectiveExecutionRaw_ray_renamed`);
- **normalisation** (H2, `RawConstellation.Normalising`): every star lies in a
  correct saturated class for `B`. It is a property of the constellation
  (`RawConstellation.Normalising.of_quotient_eq`).

H1 (or H1′) and H2 are the hypotheses of the repair proposed on #135, which they
motivate: #180 shows that Lemma 3.17 fails for a constellation that is not
separated, where executing for `B` instantiates a ray with a colour in `A`, so H1′
fails too; and the hand example on #135 that it fails for one that is separated
but not normalising. In the fragment, H1′ and H2 for `B` give Lemma 3.17 with
`Φ′ = ∅` as sets of entries, and H1′ both ways with H2 for `A` and for `B` give
Thm 3.18 as sets of entries (`PartialExecutionSets`); with multiplicities both fail
(#192). Neither hypothesis is shown necessary beyond these examples. New mathematics:
the sources state neither hypothesis.
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature}

/-! ## The fragment -/

/-- A ray of the prefix-only fragment: a colour applied to plain arguments. -/
def PrefixRay (r : Term σ) : Prop :=
  ∃ (p : Bool) (f : Nat) (hf : σ.colourable f) (args : Fin (σ.arity f) → Term σ),
    r = .app (.colour p f hf) args ∧ ∀ i, PlainTerm (args i)

/-- An **objective ray** (thesis §48.7): uncoloured, or a colour applied to plain
arguments. -/
def ObjectiveRay (r : Term σ) : Prop :=
  PlainTerm r ∨ PrefixRay r

/-- An **objective raw constellation**: every ray of every star is objective. -/
def RawConstellation.Objective (Φ : RawConstellation σ) : Prop :=
  ∀ {i : Nat} (r : IndexedRay Φ i), ObjectiveRay r.value

/-- A selection **closed under `op`**: with a colour, it selects the opposite one,
as a selection of colour names does. -/
def OpClosed (A : Bool → Nat → Prop) : Prop :=
  ∀ p f, A p f → A (!p) f

/-- Renaming a term is substituting variables for its variables. -/
theorem Term.rename_eq_subst (ρ : Nat → Nat) (t : Term σ) :
    Term.rename ρ t = Term.subst (fun x => .var (ρ x)) t := by
  induction t with
  | var x => rfl
  | app head args ih =>
      change Term.app head (fun i => Term.rename ρ (args i)) =
        Term.app head (fun i => Term.subst (fun x => .var (ρ x)) (args i))
      exact congrArg (Term.app head) (funext ih)

/-- Renaming back undoes a renaming by a permutation. -/
theorem Term.rename_backward_forward (π : VariablePermutation) (t : Term σ) :
    Term.rename π.backward (Term.rename π.forward t) = t := by
  rw [Term.rename_comp]
  have h : π.backward ∘ π.forward = id := funext π.leftInv
  rw [h, Term.rename_id]

theorem PlainTerm.rename (ρ : Nat → Nat) {t : Term σ} (h : PlainTerm t) :
    PlainTerm (Term.rename ρ t) := by
  rw [Term.rename_eq_subst]
  exact h.subst_closed _ fun x => .var (ρ x)

theorem PrefixRay.subst_plain {r : Term σ} (h : PrefixRay r) {μ : Nat → Term σ}
    (hμ : ∀ x, PlainTerm (μ x)) : PrefixRay (Term.subst μ r) := by
  obtain ⟨p, f, hf, args, rfl, hargs⟩ := h
  exact ⟨p, f, hf, fun i => Term.subst μ (args i), rfl, fun i => (hargs i).subst_closed μ hμ⟩

theorem ObjectiveRay.subst_plain {r : Term σ} (h : ObjectiveRay r) {μ : Nat → Term σ}
    (hμ : ∀ x, PlainTerm (μ x)) : ObjectiveRay (Term.subst μ r) :=
  h.elim (fun h => .inl (h.subst_closed μ hμ)) (fun h => .inr (h.subst_plain hμ))

theorem ObjectiveRay.rename (ρ : Nat → Nat) {r : Term σ} (h : ObjectiveRay r) :
    ObjectiveRay (Term.rename ρ r) := by
  rw [Term.rename_eq_subst]
  exact h.subst_plain fun x => .var (ρ x)

/-- A ray renamed by a permutation is objective only if the ray is. -/
theorem ObjectiveRay.of_rename (π : VariablePermutation) {r : Term σ}
    (h : ObjectiveRay (Term.rename π.forward r)) : ObjectiveRay r := by
  have h' := h.rename π.backward
  rwa [Term.rename_backward_forward] at h'

/-- **Objectivity does not depend on the presentation**: an equivalent
presentation's rays are renamed rays of the original. -/
theorem RawConstellation.Objective.of_presentationEquiv {Φ Φ' : RawConstellation σ}
    (e : Φ.PresentationEquiv Φ') (h : Φ.Objective) : Φ'.Objective := by
  intro i r
  have hr := h (e.symm.ray r)
  rw [e.symm.ray_value] at hr
  exact hr.of_rename _

/-- **Two presentations of one constellation are objective together.** -/
theorem RawConstellation.Objective.of_quotient_eq {Φ Φ' : RawConstellation σ}
    (h : Φ.Objective) (hq : quotientOfRaw Φ = quotientOfRaw Φ') : Φ'.Objective :=
  let ⟨e⟩ := RawConstellation.presentationEquivalent_of_quotient_eq hq
  h.of_presentationEquiv e

/-! ## No mixed links -/

/-- **With selections closed under `op`, prefix rays have no mixed link**: a link
for `A ∪ B` between prefix rays joins `c(…)` and `op(c)(…)`, so it is a link for
`A` or for `B`. -/
theorem prefix_dual_union {A B : Bool → Nat → Prop} (hA : OpClosed A) (hB : OpClosed B)
    {r s : Term σ} (hr : PrefixRay r) (hs : PrefixRay s)
    (h : Dual (fun p f => A p f ∨ B p f) r s) : Dual A r s ∨ Dual B r s := by
  obtain ⟨p, f, hf, u, rfl, hu⟩ := hr
  obtain ⟨q, g, hg, v, rfl, -⟩ := hs
  obtain ⟨hcr, -, θ, heq⟩ := h
  have hhead := heq
  injection hhead with hhead
  injection hhead with hpq hfg
  subst hfg
  have hq : q = !p := by rw [hpq, Bool.not_not]
  subst hq
  have hrc : A p f ∨ B p f := by
    rcases hcr with hc | ⟨i, hi⟩
    · exact hc
    · exact (PlainTerm.not_hasSelectedColour (hu i) hi).elim
  rcases hrc with ha | hb
  · exact Or.inl ⟨Or.inl ha, Or.inl (hA p f ha), θ, heq⟩
  · exact Or.inr ⟨Or.inl hb, Or.inl (hB p f hb), θ, heq⟩

/-- **The same for objective rays**: an uncoloured ray has no link at all. -/
theorem ObjectiveRay.dual_union {A B : Bool → Nat → Prop} (hA : OpClosed A) (hB : OpClosed B)
    {r s : Term σ} (hr : ObjectiveRay r) (hs : ObjectiveRay s)
    (h : Dual (fun p f => A p f ∨ B p f) r s) : Dual A r s ∨ Dual B r s := by
  rcases hr with hr | hr
  · exact (PlainTerm.not_hasSelectedColour hr h.1).elim
  rcases hs with hs | hs
  · exact (PlainTerm.not_hasSelectedColour hs h.2.1).elim
  exact prefix_dual_union hA hB hr hs h

/-- **With disjoint selections, an objective ray with a colour in `A` has none in
`B`**: its only colour is its head. -/
theorem ObjectiveRay.not_hasSelectedColour_of_disjoint {A B : Bool → Nat → Prop}
    (hdisj : ∀ p f, A p f → ¬ B p f) {r : Term σ} (hr : ObjectiveRay r)
    (hA : HasSelectedColour A r) : ¬ HasSelectedColour B r := by
  rcases hr with hr | ⟨p, f, hf, args, rfl, hargs⟩
  · exact (PlainTerm.not_hasSelectedColour hr hA).elim
  intro hB
  rcases hA with ha | ⟨i, hi⟩
  · rcases hB with hb | ⟨i, hi⟩
    · exact hdisj p f ha hb
    · exact PlainTerm.not_hasSelectedColour (hargs i) hi
  · exact PlainTerm.not_hasSelectedColour (hargs i) hi

/-! ## Execution keeps the fragment -/

section Execution

variable {Φ : RawConstellation σ}

/-- **Execution keeps the fragment**: a ray of the execution is a renamed plain
instance of a free ray of a presentation of its class
(`rayInjectiveExecutionRaw_ray`), and plain instances of objective rays are
objective. -/
theorem rayInjectiveExecutionRaw_objective
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    {B : Bool → Nat → Prop} (hΦ : Φ.Objective) :
    (rayInjectiveExecutionRaw hMGU Φ B).Objective := by
  intro j r
  obtain ⟨_, P, _, r', _, ρ, μ, hμ, h⟩ := rayInjectiveExecutionRaw_ray hMGU r
  have hr' := (hΦ.of_quotient_eq P.diagram.identifies.symm r').subst_plain hμ
  rw [← h] at hr'
  exact hr'.of_rename ρ

end Execution

/-! ## Separation -/

/-- The variable `x` occurs in a term. -/
def Term.HasVar (x : Nat) : Term σ → Prop
  | .var y => y = x
  | .app _ args => ∃ i, Term.HasVar x (args i)

theorem Term.HasVar.rename (ρ : Nat → Nat) {x : Nat} {t : Term σ} (h : t.HasVar x) :
    (Term.rename ρ t).HasVar (ρ x) := by
  induction t with
  | var y =>
      change y = x at h
      subst h
      rfl
  | app head args ih =>
      obtain ⟨i, hi⟩ := h
      exact ⟨i, ih i hi⟩

/-- Colour erasure keeps the variables. -/
theorem Term.HasVar.of_underlying {x : Nat} {t : Term σ} (h : (Term.underlying t).HasVar x) :
    t.HasVar x := by
  induction t with
  | var y => exact h
  | app head args ih =>
      obtain ⟨i, hi⟩ := h
      exact ⟨i, ih i hi⟩

/-- Substitutions that agree on the variables of a term agree on it. -/
theorem Term.subst_congr_hasVar (θ η : Nat → Term σ) {t : Term σ}
    (h : ∀ x, t.HasVar x → θ x = η x) : Term.subst θ t = Term.subst η t := by
  induction t with
  | var y => exact h y rfl
  | app head args ih =>
      change Term.app head (fun i => Term.subst θ (args i)) =
        Term.app head (fun i => Term.subst η (args i))
      exact congrArg (Term.app head) (funext fun i => ih i fun x hx => h x ⟨i, hx⟩)

/-- The variables of a term, in order of occurrence. -/
def Term.varList : Term σ → List Nat
  | .var y => [y]
  | .app _ args => (List.finRange _).flatMap fun i => Term.varList (args i)

theorem Term.mem_varList {x : Nat} : ∀ {t : Term σ}, t.HasVar x → x ∈ t.varList
  | .var y, h => by
      change y = x at h
      subst h
      exact List.mem_singleton.mpr rfl
  | .app _ args, ⟨i, h⟩ => List.mem_flatMap.mpr ⟨i, List.mem_finRange i, Term.mem_varList h⟩

theorem Term.hasVar_of_mem_varList {x : Nat} : ∀ {t : Term σ}, x ∈ t.varList → t.HasVar x
  | .var y, h => (List.mem_singleton.mp h).symm
  | .app _ args, h => by
      obtain ⟨i, -, hi⟩ := List.mem_flatMap.mp h
      exact ⟨i, Term.hasVar_of_mem_varList hi⟩

theorem HasSelectedColour.rename {A : Bool → Nat → Prop} (ρ : Nat → Nat) {t : Term σ}
    (h : HasSelectedColour A t) : HasSelectedColour A (Term.rename ρ t) := by
  rw [Term.rename_eq_subst]
  exact h.subst _

/-- **Separation** (H1): in each star, no variable occurs both in a ray with a
colour in `A` and in a ray with a colour in `B`. -/
def RawConstellation.Separated (Φ : RawConstellation σ) (A B : Bool → Nat → Prop) : Prop :=
  ∀ {i : Nat} (r s : IndexedRay Φ i) (x : Nat), HasSelectedColour A r.value →
    HasSelectedColour B s.value → r.value.HasVar x → ¬ s.value.HasVar x

/-- **Separation does not depend on the presentation**: the rays of a star of an
equivalent presentation are rays of one star of the original, renamed by one
permutation. -/
theorem RawConstellation.Separated.of_presentationEquiv {Φ Φ' : RawConstellation σ}
    {A B : Bool → Nat → Prop} (e : Φ.PresentationEquiv Φ') (h : Φ.Separated A B) :
    Φ'.Separated A B := by
  intro i r s x hA hB hr hs
  have hr' := e.symm.ray_value r
  have hs' : (e.symm.ray s).value =
      Term.rename (e.symm.star r.occurrence).permutation.forward s.value :=
    e.symm.ray_value s
  apply h (e.symm.ray r) (e.symm.ray s : IndexedRay Φ (e.symm.occurrence.forward r.occurrence).val)
    ((e.symm.star r.occurrence).permutation.forward x)
  · rw [hr']
    exact hA.rename _
  · change HasSelectedColour B (e.symm.ray s).value
    rw [hs']
    exact hB.rename _
  · rw [hr']
    exact hr.rename _
  · change (e.symm.ray s).value.HasVar _
    rw [hs']
    exact hs.rename _

/-- **Two presentations of one constellation are separated together.** -/
theorem RawConstellation.Separated.of_quotient_eq {Φ Φ' : RawConstellation σ}
    {A B : Bool → Nat → Prop} (h : Φ.Separated A B) (hq : quotientOfRaw Φ = quotientOfRaw Φ') :
    Φ'.Separated A B :=
  let ⟨e⟩ := RawConstellation.presentationEquivalent_of_quotient_eq hq
  h.of_presentationEquiv e

/-! ## Principal solutions outside their equations -/

section Outside

variable {ι κ : Type}

/-- The scoped variable `(v, x)` occurs in some equation of a family. -/
def ScopedEquation.OccursInFamily (P : κ → ScopedEquation σ ι) (v : ι) (x : Nat) : Prop :=
  ∃ e, (P e).lhs.HasVar v x ∨ (P e).rhs.HasVar v x

/-- Substitutions that agree on the variables of a scoped term agree on it. -/
theorem ScopedTerm.subst_congr_hasVar (θ η : ι → Nat → ScopedTerm σ ι) {t : ScopedTerm σ ι}
    (h : ∀ v x, t.HasVar v x → θ v x = η v x) :
    ScopedTerm.subst θ t = ScopedTerm.subst η t := by
  induction t with
  | var v x => exact h v x ⟨rfl, rfl⟩
  | app head args ih =>
      change ScopedTerm.app head (fun i => ScopedTerm.subst θ (args i)) =
        ScopedTerm.app head (fun i => ScopedTerm.subst η (args i))
      exact congrArg (ScopedTerm.app head) (funext fun i => ih i fun v x hx => h v x ⟨i, hx⟩)

open Classical in
/-- A substitution kept on the variables of a family, and the identity elsewhere. -/
private noncomputable def keepOnFamily (θ : ι → Nat → ScopedTerm σ ι)
    (P : κ → ScopedEquation σ ι) : ι → Nat → ScopedTerm σ ι :=
  fun v x => if ScopedEquation.OccursInFamily P v x then θ v x else .var v x

private theorem keepOnFamily_solves {P : κ → ScopedEquation σ ι}
    (u : ScopedEquation.PrincipalFamilySolution P) (e : κ) :
    ScopedEquation.Satisfied (keepOnFamily u.substitution P) (P e) := by
  have hl : ScopedTerm.subst (keepOnFamily u.substitution P) (P e).lhs =
      ScopedTerm.subst u.substitution (P e).lhs :=
    ScopedTerm.subst_congr_hasVar _ _ fun v x hx => by
      have hocc : ScopedEquation.OccursInFamily P v x := ⟨e, .inl hx⟩
      simp [keepOnFamily, hocc]
  have hr : ScopedTerm.subst (keepOnFamily u.substitution P) (P e).rhs =
      ScopedTerm.subst u.substitution (P e).rhs :=
    ScopedTerm.subst_congr_hasVar _ _ fun v x hx => by
      have hocc : ScopedEquation.OccursInFamily P v x := ⟨e, .inr hx⟩
      simp [keepOnFamily, hocc]
  change ScopedTerm.subst _ (P e).lhs = ScopedTerm.subst _ (P e).rhs
  rw [hl, hr]
  exact u.solves e

/-- Outside its family, a principal solution is undone by one substitution. -/
theorem ScopedEquation.PrincipalFamilySolution.outside_factor {P : κ → ScopedEquation σ ι}
    (u : ScopedEquation.PrincipalFamilySolution P) :
    ∃ μ : ι → Nat → ScopedTerm σ ι, ∀ v x, ¬ ScopedEquation.OccursInFamily P v x →
      ScopedTerm.subst μ (u.substitution v x) = .var v x := by
  obtain ⟨μ, hμ⟩ := u.principal (keepOnFamily u.substitution P) (keepOnFamily_solves u)
  refine ⟨μ, fun v x hv => ?_⟩
  have h := hμ v x
  simp only [keepOnFamily, hv, ite_false] at h
  exact h.symm

/-- **Outside its family, a principal solution maps variables to variables.** -/
theorem ScopedEquation.PrincipalFamilySolution.outside_var {P : κ → ScopedEquation σ ι}
    (u : ScopedEquation.PrincipalFamilySolution P) {v : ι} {x : Nat}
    (hv : ¬ ScopedEquation.OccursInFamily P v x) :
    ∃ v' x', u.substitution v x = .var v' x' := by
  obtain ⟨μ, hμ⟩ := u.outside_factor
  have h := hμ v x hv
  cases hθ : u.substitution v x with
  | var v' x' => exact ⟨v', x', rfl⟩
  | app head args =>
      rw [hθ] at h
      cases h

/-- **…and does so injectively.** -/
theorem ScopedEquation.PrincipalFamilySolution.outside_injective {P : κ → ScopedEquation σ ι}
    (u : ScopedEquation.PrincipalFamilySolution P) {v₁ v₂ : ι} {x₁ x₂ : Nat}
    (h₁ : ¬ ScopedEquation.OccursInFamily P v₁ x₁)
    (h₂ : ¬ ScopedEquation.OccursInFamily P v₂ x₂)
    (heq : u.substitution v₁ x₁ = u.substitution v₂ x₂) : v₁ = v₂ ∧ x₁ = x₂ := by
  obtain ⟨μ, hμ⟩ := u.outside_factor
  have e₁ := hμ v₁ x₁ h₁
  rw [heq, hμ v₂ x₂ h₂] at e₁
  cases e₁
  exact ⟨rfl, rfl⟩

end Outside

/-! ## Executing for `B` renames the rays with a colour in `A` -/

section Renamed

variable {Φ : RawConstellation σ} {A B : Bool → Nat → Prop}

/-- A variable of a scoped copy of a term is scoped at the copy's vertex. -/
theorem ScopedTerm.HasVar.of_fromTerm {ι : Type} {w v : ι} {x : Nat} {t : Term σ}
    (h : (ScopedTerm.fromTerm w t).HasVar v x) : w = v ∧ t.HasVar x := by
  induction t with
  | var y => exact h
  | app head args ih =>
      obtain ⟨i, hi⟩ := h
      obtain ⟨hw, hx⟩ := ih i hi
      exact ⟨hw, i, hx⟩

/-- A ray at an index, under another name of the index. -/
private def IndexedRay.reindex {R : RawConstellation σ} {i j : Nat} (h : i = j)
    (r : IndexedRay R i) : IndexedRay R j :=
  { count := r.count, star := r.star, found := h ▸ r.found, index := r.index }

/-- **Under H1, the variables of a ray with a colour in `A` occur in no equation**
of a diagram for `B`, at the ray's vertex: every ray linked there has a colour in
`B`, and shares no variable with it. -/
theorem DiagramOver.not_occursInFamily_of_separated {R : RawConstellation σ}
    (δ : DiagramOver (quotientOfRaw R) B) (hsep : δ.raw.Separated A B)
    (v : Fin δ.diagram.presentation.graph.vertexCount)
    (r : IndexedRay δ.raw (δ.diagram.presentation.map.vertex v))
    (hA : HasSelectedColour A r.value) {x : Nat} (hx : r.value.HasVar x) :
    ¬ ScopedEquation.OccursInFamily (fun e => δ.underlyingEquation e) v x := by
  intro ⟨e, he⟩
  rcases he with he | he
  · change (ScopedTerm.fromTerm (δ.diagram.presentation.graph.source e)
      (Term.underlying (δ.diagram.presentation.map.edge e).left.value)).HasVar _ _ at he
    obtain ⟨hv, hx'⟩ := ScopedTerm.HasVar.of_fromTerm he
    have hidx : (δ.diagram.presentation.map.edge e).source =
        δ.diagram.presentation.map.vertex v := by
      rw [δ.diagram.presentation.map.preservesSource e, hv]
    exact hsep r ((δ.diagram.presentation.map.edge e).left.reindex hidx) x hA
      (δ.diagram.presentation.map.edge e).dual.1 hx hx'.of_underlying
  · change (ScopedTerm.fromTerm (δ.diagram.presentation.graph.target e)
      (Term.underlying (δ.diagram.presentation.map.edge e).right.value)).HasVar _ _ at he
    obtain ⟨hv, hx'⟩ := ScopedTerm.HasVar.of_fromTerm he
    have hidx : (δ.diagram.presentation.map.edge e).target =
        δ.diagram.presentation.map.vertex v := by
      rw [δ.diagram.presentation.map.preservesTarget e, hv]
    exact hsep r ((δ.diagram.presentation.map.edge e).right.reindex hidx) x hA
      (δ.diagram.presentation.map.edge e).dual.2.1 hx hx'.of_underlying

/-- **A free ray whose variables the principal solution sends to distinct
variables is only renamed** by the execution: that injection extends to a
permutation (`VariablePermutation.exists_extending`), and the output is the ray
with the principal solution substituted. -/
theorem RayInjectiveCorrectSaturatedDiagram.Presentation.output_renamed_of_var_injective
    {Ψ : Constellation σ} {S : Bool → Nat → Prop} {d : RayInjectiveCorrectSaturatedDiagram Ψ S}
    (P : d.Presentation)
    (p : {p : RayPort P.diagram.diagram.presentation.graph // FreePort P.diagram p})
    (r : IndexedRay P.diagram.raw (P.diagram.diagram.presentation.map.vertex p.val.vertex))
    (hr : r.index.val = p.val.position)
    (hvar : ∀ x, r.value.HasVar x →
      ∃ w y, P.solution.substitution p.val.vertex x = .var w y)
    (hinj : ∀ x x', r.value.HasVar x → r.value.HasVar x' →
      P.solution.substitution p.val.vertex x = P.solution.substitution p.val.vertex x' →
        x = x') :
    ∃ π : VariablePermutation,
      (P.output p).toSource (ScopeCode.forFin _) = Term.rename π.forward r.value := by
  classical
  -- The output is the ray with the principal solution substituted.
  let r₀ := Classical.choose (P.diagram.rawRayAtAvailablePort p.val p.property.1)
  have hr₀ : r₀.index.val = p.val.position :=
    Classical.choose_spec (P.diagram.rawRayAtAvailablePort p.val p.property.1)
  have hval : r₀.value = r.value := IndexedRay.value_eq_of_position r₀ r (hr₀.trans hr.symm)
  have hsub : (P.output p).toSource (ScopeCode.forFin _) =
      Term.subst (fun x => (P.solution.substitution p.val.vertex x).toSource
        (ScopeCode.forFin _)) r₀.value :=
    SourceDualDescent.toSource_subst_fromTerm _ _ _ _
  rw [hsub, hval]
  -- On the ray's variables, that substitution is an injective renaming.
  let c := ScopeCode.forFin P.diagram.diagram.presentation.graph.vertexCount
  let code : Nat → Nat := fun x =>
    match P.solution.substitution p.val.vertex x with
    | .var w y => c.encode w y
    | .app _ _ => 0
  let L : List (Nat × Nat) := r.value.varList.map fun x => (x, code x)
  have hL : ∀ a ∈ L, ∀ b ∈ L, a.1 = b.1 ↔ a.2 = b.2 := by
    intro a ha b hb
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
    obtain ⟨x', hx', rfl⟩ := List.mem_map.mp hb
    have hxv := Term.hasVar_of_mem_varList hx
    have hxv' := Term.hasVar_of_mem_varList hx'
    obtain ⟨w, y, hw⟩ := hvar x hxv
    obtain ⟨w', y', hw'⟩ := hvar x' hxv'
    constructor
    · intro h
      change x = x' at h
      subst h
      rfl
    · intro h
      change code x = code x' at h
      simp only [code, hw, hw'] at h
      obtain ⟨rfl, rfl⟩ := c.injective h
      exact hinj x x' hxv hxv' (hw.trans hw'.symm)
  obtain ⟨π, hπ⟩ := VariablePermutation.exists_extending L hL
  refine ⟨π, ?_⟩
  rw [Term.rename_eq_subst]
  apply Term.subst_congr_hasVar
  intro x hx
  obtain ⟨w, y, hw⟩ := hvar x hx
  have hπx : π.forward x = code x := hπ (x, code x) (List.mem_map.mpr ⟨x, Term.mem_varList hx, rfl⟩)
  change (P.solution.substitution p.val.vertex x).toSource c = .var (π.forward x)
  rw [hπx, hw]
  simp only [code, hw]
  rfl

/-- **A free ray whose variables occur in no equation is only renamed** by the
execution: the principal solution sends those variables to distinct variables
(`ScopedEquation.PrincipalFamilySolution.outside_var`, `outside_injective`), and
that renaming extends to a permutation
(`RayInjectiveCorrectSaturatedDiagram.Presentation.output_renamed_of_var_injective`). -/
theorem RayInjectiveCorrectSaturatedDiagram.Presentation.output_renamed_of_not_occurs
    {Ψ : Constellation σ} {S : Bool → Nat → Prop} {d : RayInjectiveCorrectSaturatedDiagram Ψ S}
    (P : d.Presentation)
    (p : {p : RayPort P.diagram.diagram.presentation.graph // FreePort P.diagram p})
    (r : IndexedRay P.diagram.raw (P.diagram.diagram.presentation.map.vertex p.val.vertex))
    (hr : r.index.val = p.val.position)
    (hout : ∀ x, r.value.HasVar x →
      ¬ ScopedEquation.OccursInFamily (fun e => P.diagram.underlyingEquation e)
        p.val.vertex x) :
    ∃ π : VariablePermutation,
      (P.output p).toSource (ScopeCode.forFin _) = Term.rename π.forward r.value := by
  let u : ScopedEquation.PrincipalFamilySolution (fun e => P.diagram.underlyingEquation e) :=
    { substitution := P.solution.substitution
      solves := P.solution.solves
      principal := P.solution.principal }
  exact P.output_renamed_of_var_injective p r hr (fun x hx => u.outside_var (hout x hx))
    fun x x' hx hx' h => (u.outside_injective (hout x hx) (hout x' hx') h).2

/-- **A solution that sends a free ray's variables to distinct variables makes the
principal solution do so**, so the ray is only renamed: the solution factors
through the principal one, a compound term stays compound under a substitution,
and equal images under the principal solution stay equal under the solution. -/
theorem RayInjectiveCorrectSaturatedDiagram.Presentation.output_renamed_of_solution
    {Ψ : Constellation σ} {S : Bool → Nat → Prop} {d : RayInjectiveCorrectSaturatedDiagram Ψ S}
    (P : d.Presentation)
    (p : {p : RayPort P.diagram.diagram.presentation.graph // FreePort P.diagram p})
    (r : IndexedRay P.diagram.raw (P.diagram.diagram.presentation.map.vertex p.val.vertex))
    (hr : r.index.val = p.val.position)
    (ρ : Fin P.diagram.diagram.presentation.graph.vertexCount → Nat →
      ScopedTerm σ (Fin P.diagram.diagram.presentation.graph.vertexCount))
    (hρ : ∀ e, ScopedEquation.Satisfied ρ (P.diagram.underlyingEquation e))
    (hvar : ∀ x, r.value.HasVar x → ∃ w y, ρ p.val.vertex x = .var w y)
    (hinj : ∀ x x', r.value.HasVar x → r.value.HasVar x' →
      ρ p.val.vertex x = ρ p.val.vertex x' → x = x') :
    ∃ π : VariablePermutation,
      (P.output p).toSource (ScopeCode.forFin _) = Term.rename π.forward r.value := by
  obtain ⟨μ, hμ⟩ := P.solution.principal ρ hρ
  refine P.output_renamed_of_var_injective p r hr (fun x hx => ?_)
    fun x x' hx hx' h => hinj x x' hx hx' ?_
  · obtain ⟨w, y, hw⟩ := hvar x hx
    have h := hμ p.val.vertex x
    rw [hw] at h
    cases hθ : P.solution.substitution p.val.vertex x with
    | var w' y' => exact ⟨w', y', rfl⟩
    | app head args =>
        rw [hθ] at h
        cases h
  · rw [hμ p.val.vertex x, hμ p.val.vertex x', h]

/-- **Executing for `B` only renames a free ray with a colour in `A`**, under H1:
its variables occur in no equation of the diagram, since the rays linked at its
vertex have colours in `B` (`DiagramOver.not_occursInFamily_of_separated`). -/
theorem RayInjectiveCorrectSaturatedDiagram.Presentation.output_renamed
    (hsep : Φ.Separated A B) {d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Φ) B}
    (P : d.Presentation)
    (p : {p : RayPort P.diagram.diagram.presentation.graph // FreePort P.diagram p})
    (r : IndexedRay P.diagram.raw (P.diagram.diagram.presentation.map.vertex p.val.vertex))
    (hr : r.index.val = p.val.position) (hA : HasSelectedColour A r.value) :
    ∃ π : VariablePermutation,
      (P.output p).toSource (ScopeCode.forFin _) = Term.rename π.forward r.value :=
  P.output_renamed_of_not_occurs p r hr fun _ hx =>
    P.diagram.not_occursInFamily_of_separated
      (hsep.of_quotient_eq P.diagram.identifies.symm) p.val.vertex r hA hx

/-- **Semantic separation** (H1′): executing for `B` only renames the free rays
with a colour in `A`. At every presentation of every correct saturated class for
`B`, the output at a free port whose ray has a colour in `A` is that ray, renamed.
It is what the repaired partial execution uses (`output_dual_iff`, and through it
the saturation of the expansion, #186). H1 implies it
(`RawConstellation.Separated.renamesSelected`). Each ray gets its own renaming;
no renaming common to all of them is asserted. It can hold without H1, when the
links for `B` only rename (`RawConstellation.RenamingLinked.renamesSelected`, with a
non-separated example in `RenamingSeparationExamples`). The cut-free tests of ES2022
Def 4.27 are such a case (#201's `ProofStructure.test?_renamesSelected`): their stars
`[−addr_S(v, X), +c.p_v(g·X)]` break H1, while every link inside them unifies `g·X`
with `g·X′`. -/
def RawConstellation.RenamesSelected (Φ : RawConstellation σ) (A B : Bool → Nat → Prop) :
    Prop :=
  ∀ {d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Φ) B} (P : d.Presentation)
    (p : {p : RayPort P.diagram.diagram.presentation.graph // FreePort P.diagram p})
    (r : IndexedRay P.diagram.raw (P.diagram.diagram.presentation.map.vertex p.val.vertex)),
    r.index.val = p.val.position → HasSelectedColour A r.value →
      ∃ π : VariablePermutation,
        (P.output p).toSource (ScopeCode.forFin _) = Term.rename π.forward r.value

/-- **H1 implies H1′** (`RayInjectiveCorrectSaturatedDiagram.Presentation.output_renamed`). -/
theorem RawConstellation.Separated.renamesSelected (h : Φ.Separated A B) :
    Φ.RenamesSelected A B :=
  fun P p r hr hA => P.output_renamed h p r hr hA

/-- **H1′ is a property of the constellation**: it only mentions classes over
`quotientOfRaw Φ`. -/
theorem RawConstellation.RenamesSelected.of_quotient_eq {Φ' : RawConstellation σ}
    (h : Φ.RenamesSelected A B) (hq : quotientOfRaw Φ = quotientOfRaw Φ') :
    Φ'.RenamesSelected A B := by
  unfold RawConstellation.RenamesSelected at h ⊢
  rw [← hq]
  exact h

/-- **A ray of the execution for `B` with a colour in `A` is a renamed free ray**
(under H1′): the free ray it actualises, at a presentation of its class, has the
same colour, and the actualisation only renames it. -/
theorem rayInjectiveExecutionRaw_ray_renamed
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    (hren : Φ.RenamesSelected A B) {j : Nat} (r : IndexedRay (rayInjectiveExecutionRaw hMGU Φ B) j)
    (hA : HasSelectedColour A r.value) :
    ∃ d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Φ) B, ∃ P : d.Presentation,
      ∃ p : {p : RayPort P.diagram.diagram.presentation.graph // FreePort P.diagram p},
      ∃ r' : IndexedRay P.diagram.raw (P.diagram.diagram.presentation.map.vertex p.val.vertex),
        r'.index.val = p.val.position ∧ HasSelectedColour A r'.value ∧
        ∃ π : VariablePermutation, r.value = Term.rename π.forward r'.value := by
  let o : (rayInjectiveExecutionRaw hMGU Φ B).Occurrence := ⟨j, by rw [r.found]; rfl⟩
  let d := (rayInjectiveExecutionRaw_occurrences hMGU).forward o
  have hstar : (rayInjectiveExecutionRaw hMGU Φ B).starAt o = ⟨r.count, r.star⟩ :=
    Option.get_of_eq_some _ r.found
  have hq : (Quotient.mk _ (⟨r.count, r.star⟩ : RawStar σ) : UnorderedAlphaStar σ) =
      (d.chosenPresentation hMGU).outputStar := by
    rw [← hstar]
    exact rayInjectiveExecutionRaw_starAt hMGU o
  obtain ⟨π₀, ρ, hρ⟩ := Quotient.exact hq
  let P := d.chosenPresentation hMGU
  let p := P.diagram.freePortOrder.forward (π₀.forward r.index)
  obtain ⟨r', hr', μ, hμ, hout⟩ := P.output_toSource p
  have hρr : Term.rename ρ.forward r.value = (P.output p).toSource (ScopeCode.forFin _) :=
    hρ r.index
  have hA' : HasSelectedColour A r'.value := by
    have h := hA.rename ρ.forward
    rw [hρr, hout] at h
    exact HasSelectedColour.of_subst_plain hμ h
  obtain ⟨π, hπ⟩ := hren P p r' hr' hA'
  refine ⟨d, P, p, r', hr', hA', π.trans ρ.symm, ?_⟩
  rw [← Term.rename_backward_forward ρ r.value, hρr, hπ, Term.rename_comp]
  rfl

/-- **Links survive the execution for `B`** (under H1′): the output rays of two free
rays with colours in `A` are dual, for any selection, exactly when the free rays
are. -/
theorem RayInjectiveCorrectSaturatedDiagram.Presentation.output_dual_iff
    (S : Bool → Nat → Prop) (hren : Φ.RenamesSelected A B)
    {d d' : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Φ) B}
    (P : d.Presentation) (P' : d'.Presentation)
    (p : {p : RayPort P.diagram.diagram.presentation.graph // FreePort P.diagram p})
    (p' : {p : RayPort P'.diagram.diagram.presentation.graph // FreePort P'.diagram p})
    (r : IndexedRay P.diagram.raw (P.diagram.diagram.presentation.map.vertex p.val.vertex))
    (hr : r.index.val = p.val.position)
    (r' : IndexedRay P'.diagram.raw (P'.diagram.diagram.presentation.map.vertex p'.val.vertex))
    (hr' : r'.index.val = p'.val.position)
    (hA : HasSelectedColour A r.value) (hA' : HasSelectedColour A r'.value) :
    Dual S ((P.output p).toSource (ScopeCode.forFin _))
        ((P'.output p').toSource (ScopeCode.forFin _)) ↔ Dual S r.value r'.value := by
  obtain ⟨π, hπ⟩ := hren P p r hr hA
  obtain ⟨π', hπ'⟩ := hren P' p' r' hr' hA'
  rw [hπ, hπ']
  exact dual_rename_iff S _ _ π π'

/-- The free ports of a presentation whose rays have a colour in `A`. -/
abbrev RayInjectiveCorrectSaturatedDiagram.Presentation.SelectedPort (A : Bool → Nat → Prop)
    {Ψ : Constellation σ} {d : RayInjectiveCorrectSaturatedDiagram Ψ B} (P : d.Presentation) :
    Type :=
  {p : {p : RayPort P.diagram.diagram.presentation.graph // FreePort P.diagram p} //
    ∃ r : IndexedRay P.diagram.raw (P.diagram.diagram.presentation.map.vertex p.val.vertex),
      r.index.val = p.val.position ∧ HasSelectedColour A r.value}

/-- **One renaming for every free ray with a colour in `A`** (under H1): restricted
to those free ports, the output is a variant of the free rays themselves, by the
principal solution, which renames their variables injectively, all at once. So
variables shared between these rays stay shared, and distinct ones distinct. -/
theorem RayInjectiveCorrectSaturatedDiagram.Presentation.output_variant_selected
    (hsep : Φ.Separated A B) {d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Φ) B}
    (P : d.Presentation) :
    OutputVariant (fun p : P.SelectedPort A => P.diagram.freeRayTerm p.val)
      (fun p : P.SelectedPort A => P.output p.val) := by
  classical
  have hsep' : P.diagram.raw.Separated A B := hsep.of_quotient_eq P.diagram.identifies.symm
  let u : ScopedEquation.PrincipalFamilySolution (fun e => P.diagram.underlyingEquation e) :=
    { substitution := P.solution.substitution
      solves := P.solution.solves
      principal := P.solution.principal }
  have hout : ∀ (p : P.SelectedPort A) v x,
      (P.diagram.freeRayTerm p.val).HasVar v x →
      ¬ ScopedEquation.OccursInFamily (fun e => P.diagram.underlyingEquation e) v x := by
    intro p v x hv
    obtain ⟨r, hr, hA⟩ := p.property
    let r₀ := Classical.choose (P.diagram.rawRayAtAvailablePort p.val.val p.val.property.1)
    have hr₀ : r₀.index.val = p.val.val.position :=
      Classical.choose_spec (P.diagram.rawRayAtAvailablePort p.val.val p.val.property.1)
    have hterm : P.diagram.freeRayTerm p.val =
        ScopedTerm.fromTerm p.val.val.vertex r.value := by
      change ScopedTerm.fromTerm p.val.val.vertex r₀.value = _
      rw [IndexedRay.value_eq_of_position r₀ r (hr₀.trans hr.symm)]
    rw [hterm] at hv
    obtain ⟨rfl, hx⟩ := ScopedTerm.HasVar.of_fromTerm hv
    exact P.diagram.not_occursInFamily_of_separated hsep' _ r hA hx
  refine ⟨IndexBijection.identity _, P.solution.substitution, fun p => ?_,
    fun p v x hv => u.outside_var (hout p v x hv),
    fun p p' v x v' x' hv hv' heq => u.outside_injective (hout p v x hv) (hout p' v' x' hv') heq⟩
  rw [ScopedTerm.substAcross_sameScope]
  rfl

end Renamed

/-! ## Normalisation -/

/-- **Normalisation** (H2): every star of `Φ` lies in a correct saturated class for
`B`, as the label of a vertex of a representative. -/
def RawConstellation.Normalising (Φ : RawConstellation σ) (B : Bool → Nat → Prop) : Prop :=
  ∀ o : Φ.Occurrence, ∃ d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Φ) B,
    ∃ δ : DiagramOver (quotientOfRaw Φ) B, sourceDiagramOf δ = d.val.val ∧
      ∃ v, δ.diagram.presentation.map.vertex v = o.val

/-- **Normalisation is a property of the constellation**: it holds for any raw
presentation of the same constellation. -/
theorem RawConstellation.Normalising.of_quotient_eq {Φ Φ' : RawConstellation σ}
    {B : Bool → Nat → Prop} (h : Φ.Normalising B) (hq : quotientOfRaw Φ = quotientOfRaw Φ') :
    Φ'.Normalising B := by
  have key : ∀ (Ψ : Constellation σ) (_ : quotientOfRaw Φ = Ψ) (i : Nat), (Φ i).isSome →
      ∃ d : RayInjectiveCorrectSaturatedDiagram Ψ B, ∃ δ : DiagramOver Ψ B,
        sourceDiagramOf δ = d.val.val ∧ ∃ v, δ.diagram.presentation.map.vertex v = i := by
    intro Ψ hΨ i hi
    subst hΨ
    exact h ⟨i, hi⟩
  intro o
  have hi : (Φ o.val).isSome := by
    have h' := congrFun hq o.val
    unfold quotientOfRaw at h'
    have := congrArg Option.isSome h'
    simp only [Option.isSome_map] at this
    exact this.trans o.property
  exact key _ hq o.val hi

end TranscendentalSyntax.SourceStellar
