import Experiments.LocalisedStellar.Freezing

/-!
# The localised stellar model: naturality of the contraction

A map of the rays that keeps the links commutes with the contraction as far as it commutes with
plain substitutions, in the localised stellar model ((V0) in #58, C3), under the library's
assumption on unification (`hMGU`). Like the rest of the model, this is an experimental alternative
in the blueprint's sense (role X), not ES2022 as printed; (c) stays the established reconstruction
in the main library.

**What it proves.**
- *Presentations, with the rays mapped.* Two constellations, each with its rays mapped, are
  equivalent presentations exactly when some bijection of their stars makes corresponding stars,
  with their rays mapped, variants (`presentationEquivalent_mapRays_iff`). A map that commutes with
  the renamings of variables respects presentations (`presentationEquivalent_mapRays`).
- *The contraction* (`contracted_mapRays`), over any signature. Let `R` and its image under `φ`
  correspond link for link, for the selections `B` and `B'`; let `g` commute with renamings, and let
  `g`, on every plain instance of `φ t`, be `f` on that instance of `t`. Then the contraction of the
  image, mapped by `g`, and that of `R`, mapped by `f`, are equivalent presentations.
  ```lean
  theorem contracted_mapRays
      (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
      (h : R.LinkCorrespondence (R.mapRays φ) B B')
      (hg : ∀ (π : VariablePermutation) t,
        Term.rename π.forward (g t) = g (Term.rename π.forward t))
      (hφ : ∀ α : Nat → Term σ, (∀ z, PlainTerm (α z)) →
        ∀ t, g (Term.subst α (φ t)) = f (Term.subst α t)) :
      ((contracted hMGU (R.mapRays φ) B').mapRays g).PresentationEquivalent
        ((contracted hMGU R B).mapRays f)
  ```
  No location, support, acyclicity or solvability is asked. With `g` the identity and `f = φ`, it
  says that the contraction commutes with `φ`.

**The proof** (#58 issuecomment-7130762144). Corresponding classes have one principal solution,
since the equations of corresponding links have the same solutions (the main library's
`RawConstellation.LinkCorrespondence`), and a free ray of the one is the image of a free ray of the
other, under the same substitution.

**Its contract here** (stated in full in `LocalisedStellar.Core`).
- Item 1 [H3]: the library's ray-injective execution, under `hMGU`, through its contraction, for any
  selection (item 3).
The other items are not used.

**Changes from the research proofs.** `contracted_mapRays` is the probe's `contracted_across`, for
the image of `R` under a map of its rays, which is the case that is used, with the condition on the
rays for every term. `presentationEquivalent_mapRays` is its `mapRays_equiv`, and
`presentationEquivalent_mapRays_iff` is new.

**Scope.** The library's ray-injective execution. Not ES2022 as printed, and no equivalence with
ES2022's semantics is claimed.

**Not here.** The maps to which this is applied: relocations
(`LocalisedStellar.ContractionRelocation`) and forgetting the sites of plain rays
(`LocalisedStellar.PlainSiteEquivalence`). Statements of the research probe
`Probe/FrozenCutRelocation.lean` (its contraction along a correspondence, and its mapped rays), of
branch `research/c3-v0-formula-associativity`, unchanged.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar

open SourceStellar

/-! ## Presentations, with the rays mapped -/

section Map

variable {σ : Signature} {Φ Φ' : RawConstellation σ} {f g : Term σ → Term σ}

/-- **The occurrences of a constellation** are those of the constellation with its rays mapped. -/
def mapRaysOccurrence (f : Term σ → Term σ) (Φ : RawConstellation σ) :
    IndexBijection Φ.Occurrence (Φ.mapRays f).Occurrence where
  forward o := ⟨o.val, (isSome_mapRays f Φ o.val).symm ▸ o.property⟩
  backward o := ⟨o.val, isSome_mapRays f Φ o.val ▸ o.property⟩
  leftInv _ := rfl
  rightInv _ := rfl

theorem starAt_mapRaysOccurrence (f : Term σ → Term σ) (Φ : RawConstellation σ)
    (o : Φ.Occurrence) :
    (Φ.mapRays f).starAt ((mapRaysOccurrence f Φ).forward o) = (Φ.starAt o).mapRays f :=
  Option.get_map

/-- **Two constellations with their rays mapped are equivalent presentations** exactly when some
bijection of their stars makes corresponding stars, with their rays mapped, variants. -/
theorem presentationEquivalent_mapRays_iff :
    (Φ.mapRays f).PresentationEquivalent (Φ'.mapRays g) ↔
      ∃ b : IndexBijection Φ.Occurrence Φ'.Occurrence, ∀ o,
        ((Φ.starAt o).mapRays f).Variant ((Φ'.starAt (b.forward o)).mapRays g) := by
  constructor
  · rintro ⟨e⟩
    refine ⟨(mapRaysOccurrence f Φ).trans (e.occurrence.trans (mapRaysOccurrence g Φ').symm),
      fun o => ?_⟩
    have h := (e.star ((mapRaysOccurrence f Φ).forward o)).variant
    rw [starAt_mapRaysOccurrence] at h
    rw [← starAt_mapRaysOccurrence g Φ']
    exact h
  · rintro ⟨b, hb⟩
    refine ⟨⟨(mapRaysOccurrence f Φ).symm.trans (b.trans (mapRaysOccurrence g Φ')), fun o => ?_⟩⟩
    have h := hb ((mapRaysOccurrence f Φ).backward o)
    rw [← starAt_mapRaysOccurrence f Φ, ← starAt_mapRaysOccurrence g Φ'] at h
    exact h.toVariantMap

/-- **Variant stars stay variants** under a map of the rays that commutes with the renamings of
variables. -/
theorem variant_mapRays
    (hg : ∀ (π : VariablePermutation) t, Term.rename π.forward (g t) = g (Term.rename π.forward t))
    {a b : RawStar σ} (h : a.Variant b) : (a.mapRays g).Variant (b.mapRays g) := by
  obtain ⟨π, ρ, hρ⟩ := h
  exact ⟨π, ρ, fun i => (hg ρ (a.2 i)).trans (congrArg g (hρ i))⟩

/-- **A map of the rays that commutes with the renamings of variables respects presentations.** -/
theorem presentationEquivalent_mapRays
    (hg : ∀ (π : VariablePermutation) t, Term.rename π.forward (g t) = g (Term.rename π.forward t))
    (h : Φ.PresentationEquivalent Φ') : (Φ.mapRays g).PresentationEquivalent (Φ'.mapRays g) := by
  obtain ⟨e⟩ := h
  exact presentationEquivalent_mapRays_iff.mpr ⟨e.occurrence, fun o =>
    variant_mapRays hg (e.star o).variant⟩

end Map

/-! ## The contraction, with the rays mapped -/

section Naturality

variable {σ : Signature} (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
  {R : RawConstellation σ} {B B' : Bool → Nat → Prop} {f g φ : Term σ → Term σ}

/-- **The contraction, with the rays mapped.** Let `R` and its image under `φ` correspond link for
link, for the selections `B` and `B'`; let `g` commute with the renamings of variables, and let `g`,
on every plain instance of `φ t`, be `f` on that instance of `t`. Then the contraction of the image,
mapped by `g`, and that of `R`, mapped by `f`, are equivalent presentations. Corresponding classes
have one principal solution, and the free rays of the one are the images of those of the other. -/
theorem contracted_mapRays (h : R.LinkCorrespondence (R.mapRays φ) B B')
    (hg : ∀ (π : VariablePermutation) t, Term.rename π.forward (g t) = g (Term.rename π.forward t))
    (hφ : ∀ α : Nat → Term σ, (∀ z, PlainTerm (α z)) →
      ∀ t, g (Term.subst α (φ t)) = f (Term.subst α t)) :
    ((contracted hMGU (R.mapRays φ) B').mapRays g).PresentationEquivalent
      ((contracted hMGU R B).mapRays f) := by
  have key : ∀ d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) B,
      ((contractedStar hMGU d).mapRays f).Variant
        ((contractedStar hMGU (d.across h)).mapRays g) := by
    intro d
    let δ' := presentedDiagramOver (d.onRaw.across h)
    let m := d.onRaw.acrossMap h
    -- the principal solution of `d`, moved across, is one of `d.across h`
    let u' : δ'.PrincipalProblemSolution := m.principalProblemSolution
      (PresentedDiagram.across_satisfied_iff (h := h)) (classSolution hMGU d)
    let P : (d.across h).Presentation := ⟨δ', rfl, u'⟩
    let Q : (d.across h).Presentation := ⟨presentedDiagramOver (d.across h).onRaw,
      (d.across h).onRaw_class, classSolution hMGU (d.across h)⟩
    have e₁ : (outputRawStar δ'.freePortOrder (ScopeCode.forFin _) u'.actualisation).Variant
        (contractedStar hMGU (d.across h)) := Quotient.exact (P.outputStar_eq Q)
    refine RawStar.Variant.trans ?_ (variant_mapRays hg e₁)
    refine ⟨(presentedDiagramOver d.onRaw).freePortOrder.trans
      (m.freePortBijection.symm.trans δ'.freePortOrder.symm), VariablePermutation.identity,
      fun q => ?_⟩
    -- the free port, its ray in `R`, and that ray's image
    let p := freePortAt d q
    let p' : {p // FreePort δ' p} := m.freePortBijection.backward p
    obtain ⟨r, hr⟩ := (presentedDiagramOver d.onRaw).rawRayAtAvailablePort p.val p.property.1
    have hv : (presentedDiagramOver d.onRaw).freeRayValue p = r.value :=
      (presentedDiagramOver d.onRaw).freeRayValue_eq p r hr
    have hv' : δ'.freeRayValue p' = φ r.value :=
      (δ'.freeRayValue_eq p' (r.across h.shape) hr).trans
        (RawConstellation.mapRays_value (r.across h.shape) r rfl)
    have hL : (contractedStar hMGU d).2 q =
        Term.subst (vertexSubst hMGU d p.val.vertex) r.value := by
      rw [contractedStar_ray hMGU d q, ← hv]
    have hR : (outputRawStar δ'.freePortOrder (ScopeCode.forFin _) u'.actualisation).2
        (δ'.freePortOrder.backward p') =
        Term.subst (vertexSubst hMGU d p.val.vertex) (φ r.value) := by
      have h₁ : (u'.actualisation (δ'.freePortOrder.forward
          (δ'.freePortOrder.backward p'))).toSource (ScopeCode.forFin _) =
          (u'.actualisation p').toSource (ScopeCode.forFin _) :=
        congrArg (fun x => (u'.actualisation x).toSource (ScopeCode.forFin _))
          (δ'.freePortOrder.rightInv p')
      have h₂ : (u'.actualisation p').toSource (ScopeCode.forFin _) =
          Term.subst (vertexSubst hMGU d p.val.vertex) (δ'.freeRayValue p') :=
        SourceDualDescent.toSource_subst_fromTerm _ _ _ _
      exact h₁.trans (h₂.trans (congrArg _ hv'))
    exact (Term.rename_id _).trans ((congrArg f hL).trans
      ((hφ _ (plainTerm_vertexSubst hMGU d _) r.value).symm.trans (congrArg g hR.symm)))
  unfold contracted
  rw [mapRays_ofFamily, mapRays_ofFamily]
  exact ⟨(RawConstellation.ofFamilyEquiv RayInjectiveCorrectSaturatedDiagram.natCode_injective
    RayInjectiveCorrectSaturatedDiagram.natCode_injective
    (RayInjectiveCorrectSaturatedDiagram.acrossBijection h) key).symm⟩

end Naturality

end TranscendentalSyntax.MLL.LocalisedStellar
