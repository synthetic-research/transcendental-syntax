import Probe.PolycategoryPaddedVehicle
import Probe.ArrowNormalisation
import Probe.ResidualAgreement
import TranscendentalSyntax.SwitchingTestObservation

/-!
# Probe (research only, #58 C3): erasing the plain rays commutes with the cuts (P9 d′, contexts)

Track P, stage P9 (d′), its contextual extension. `erasePlain Φ` (`E Φ`, track A) deletes the plain
rays of `Φ`; `SameErased` (`~E`) is the equality of `E Φ` and `E Φ'`. Every result is [Lean] and
asks for no membership, locatedness or linearity; `hMGU` appears where a contraction does, and it
is the contraction's own hypothesis.

**The lemma.**
- `erasePlain_contracted`: for every constellation `R` and every selection `S` of colours,
  `E (contracted R S)` presents `contracted (E R) S`. The classes of `R` are those of `R` with its
  plain rays sorted last (a presentation), and truncating them (`Truncation`, `truncation_keepRays`)
  gives a bijection of the classes. The star of a class of `R` is the star of the corresponding
  class of `E R` with some plain rays added: the two diagrams have the same graph, the same ports
  up to the dropped plain rays, the same equations (`SameSolutions`), so one principal solution
  serves both, and it takes plain values, so a plain ray stays plain and a ray that is not plain
  stays so (`starKeep_contractedStar_classUp`).
- `erasePlain_frozenContraction`, `erasePlain_frozenCut`: the freezing at `L` only adds plain rays
  and changes no other, so `E (frozenCut L X Y)` presents `E (frozenCut L (E X) (E Y))`, for all
  `X`, `Y` and `L`.
The statement is up to presentation, not an equality of constellations: the stars of a contraction
are numbered by the codes of its classes, which are diagrams over the constellation.

**The consequences.** `~E` is a congruence for the frozen cut and the frozen contraction, for the
wired cut (`sameErased_wiredCut`), hence for P8's naming and composition on representatives
(`sameErased_named`, `sameErased_compRep`), for relocation, for the disjoint union and for `N`
(`sameErased_norm`). Orthogonality to any test at any location, and membership in any placement, do
not see what `~E` erases (`orthogonal_sameErased_iff`, `placed_sameErased_iff`).

**Contexts** (`ContextStep`, `applyContext`): finite sequences of wired cuts and of frozen cuts with
fixed constellations, on either side and at any interface, of relocations, and of unions with fixed
constellations. `sameErased_context`: they respect `~E`. So, for every context, every `L` and every
`T`, `Orthogonal L T (C[Φ]) ↔ Orthogonal L T (C[Ψ t])`, for `Φ` the axiom vehicle and `Ψ t` the
padded one (`paddedVehicle_context_iff`): no context built from the model's own operations, tested
by orthogonality, separates the padded vehicle from the definable one.

**Scope.** A context is a composite of these operations, and not an arbitrary function of the
constellation. The tensor and the par of formulas are not operations on constellations in the
model; the steps that build them, the cut with the chosen universal arrows (P7) and the union, are.
The observation is `Orthogonal` (`Experiments/LocalisedStellar/Core.lean`). Nothing is claimed for
another observation, nor for an equality other than `~E`: `Ψ t` and `Φ` differ up to `~ps`
(`paddedVehicle_not_plainSite`), and up to `~N` [hand, from it and track A's
`kerNorm_iff_of_admissible`]. Scope: the localised stellar model, unchanged; MLL
without units.
-/

namespace TranscendentalSyntax.MLL.ProbeMultiplicative

open SourceStellar LocalisedStellar
open LocalisedStellar.TreeExecution (contracted contractedStar solutionOf freeze freezeRay
  siteColours)
open ProbeResidual (erasePlain keepRays Truncation sortRays sortRaysEquiv truncation_keepRays
  ofFn_listStar not_selected_of_not_not_plain rayRef_keepRays keepRays_eq sortRays_eq
  rayRef_of_listStar)
open LocalisedStellar.FrozenCutCoherence (contracted_equivalent frozenContraction frozenCut
  frozenContraction_equivalent)
open LocalisedStellar.FrozenCutRelocation (PlainSiteEquivalent plainTerm_forgetSite_iff forgetSite)
open ProbeResidual (ofFn_mapRays orthogonal_erasePlain_iff)

/-! ## Keeping some rays of a star, up to variants -/

section Keep

open Classical

/-- **A star with the rays that satisfy `P`**, in order: the star of `keepRays`. -/
noncomputable def starKeep (P : Term signature → Prop) (s : RawStar signature) :
    RawStar signature :=
  listStar ((List.ofFn s.2).filter fun t => decide (P t))

theorem keepRays_apply (P : Term signature → Prop) (Φ : RawConstellation signature) (k : Nat) :
    keepRays P Φ k = (Φ k).map (starKeep P) := rfl

/-- **Keeping the rays of variant stars gives variant stars**, when a renaming keeps `P`: the
bijection of rays restricts, and the renaming is kept. -/
theorem starKeep_variantMap {P : Term signature → Prop}
    (hP : ∀ (ρ : Nat → Nat) (t : Term signature), P (Term.rename ρ t) ↔ P t)
    {a b : RawStar signature} (f : a.VariantMap b) :
    Nonempty ((starKeep P a).VariantMap (starKeep P b)) := by
  let ρ := f.permutation.forward
  let l := (List.ofFn a.2).filter fun t => decide (P t)
  have hb : (List.ofFn b.2).Perm ((List.ofFn a.2).map (Term.rename ρ)) := by
    rw [List.map_ofFn]
    have : (Term.rename ρ ∘ a.2) = b.2 ∘ f.rays.forward := funext f.maps
    rw [this]
    exact (List.ofFn_comp_perm f.rays b.2).symm
  have hfilter : ((List.ofFn a.2).map (Term.rename ρ)).filter (fun t => decide (P t)) =
      l.map (Term.rename ρ) := by
    rw [List.filter_map]
    congr 1
    exact List.filter_congr fun t _ => decide_eq_decide.mpr (hP ρ t)
  have hperm : (List.ofFn (renameRawStar f.permutation (listStar l)).2).Perm
      (List.ofFn (starKeep P b).2) := by
    have e₁ : List.ofFn (renameRawStar f.permutation (listStar l)).2 = l.map (Term.rename ρ) := by
      change List.ofFn (fun i => Term.rename ρ ((listStar l).2 i)) = _
      conv => rhs; rw [← List.ofFn_getElem (xs := l)]
      rw [List.map_ofFn]
      rfl
    have e₂ : List.ofFn (starKeep P b).2 = (List.ofFn b.2).filter fun t => decide (P t) :=
      List.ofFn_getElem
    rw [e₁, e₂, ← hfilter]
    exact (hb.filter _).symm
  obtain ⟨g⟩ := RawStar.nonempty_variantMap_of_perm hperm
  exact ⟨(RawStar.VariantMap.rename f.permutation (listStar l)).trans g⟩

theorem keepRays_isSome (P : Term signature → Prop) (Φ : RawConstellation signature) (i : Nat) :
    (keepRays P Φ i).isSome = (Φ i).isSome := by
  rw [keepRays_apply]
  exact Option.isSome_map

theorem keepRays_starAt (P : Term signature → Prop) (Φ : RawConstellation signature)
    (o : (keepRays P Φ).Occurrence) :
    (keepRays P Φ).starAt o =
      starKeep P (Φ.starAt ⟨o.val, (keepRays_isSome P Φ o.val).symm.trans o.property⟩) :=
  Option.get_map

/-- **Keeping rays respects equivalence of presentations**, when a renaming keeps `P`. -/
theorem keepRays_presentationEquivalent {P : Term signature → Prop}
    (hP : ∀ (ρ : Nat → Nat) (t : Term signature), P (Term.rename ρ t) ↔ P t)
    {Φ Ψ : RawConstellation signature} (h : Φ.PresentationEquivalent Ψ) :
    (keepRays P Φ).PresentationEquivalent (keepRays P Ψ) := by
  obtain ⟨e⟩ := h
  let toΦ : (keepRays P Φ).Occurrence → Φ.Occurrence := fun o =>
    ⟨o.val, (keepRays_isSome P Φ o.val).symm.trans o.property⟩
  let ofΦ : Φ.Occurrence → (keepRays P Φ).Occurrence := fun o =>
    ⟨o.val, (keepRays_isSome P Φ o.val).trans o.property⟩
  let toΨ : (keepRays P Ψ).Occurrence → Ψ.Occurrence := fun o =>
    ⟨o.val, (keepRays_isSome P Ψ o.val).symm.trans o.property⟩
  let ofΨ : Ψ.Occurrence → (keepRays P Ψ).Occurrence := fun o =>
    ⟨o.val, (keepRays_isSome P Ψ o.val).trans o.property⟩
  let occ : IndexBijection (keepRays P Φ).Occurrence (keepRays P Ψ).Occurrence :=
    { forward := fun o => ofΨ (e.occurrence.forward (toΦ o))
      backward := fun o => ofΦ (e.occurrence.backward (toΨ o))
      leftInv := fun o => by
        have h := congrArg Subtype.val (e.occurrence.leftInv (toΦ o))
        exact Subtype.ext h
      rightInv := fun o => by
        have h := congrArg Subtype.val (e.occurrence.rightInv (toΨ o))
        exact Subtype.ext h }
  have hstar : ∀ o, Nonempty (((keepRays P Φ).starAt o).VariantMap
      ((keepRays P Ψ).starAt (occ.forward o))) := fun o => by
    rw [keepRays_starAt, keepRays_starAt]
    exact starKeep_variantMap hP (e.star (toΦ o))
  exact ⟨⟨occ, fun o => Classical.choice (hstar o)⟩⟩

/-- **Renaming keeps whether a ray is plain.** -/
theorem plainTerm_rename_iff (ρ : Nat → Nat) (t : Term signature) :
    PlainTerm (Term.rename ρ t) ↔ PlainTerm t := by
  constructor
  · intro h
    rw [Term.rename_eq_subst] at h
    exact PlainTerm.of_subst _ _ h
  · exact fun h => h.rename ρ

end Keep

/-! ## The output of a class, by the rays at its ports -/

section Output

open ProbeResidual (LoosePortMap)

variable {R : RawConstellation signature} {S : Bool → Nat → Prop}

theorem freePortList_nodup (δ : PresentedDiagram R S) :
    (presentedDiagramOver δ).freePortList.Nodup := by
  rw [List.Nodup, List.pairwise_iff_getElem]
  intro i j hi hj hij e
  have key : (presentedDiagramOver δ).freePortOrder.forward ⟨i, hi⟩ =
      (presentedDiagramOver δ).freePortOrder.forward ⟨j, hj⟩ := Subtype.ext e
  have := congrArg Fin.val ((presentedDiagramOver δ).freePortOrder.forward_injective key)
  simp at this
  omega

/-- **The ray of `R` at a port of a diagram.** -/
noncomputable def rawRayAt (δ : PresentedDiagram R S)
    (p : RayPort (presentedDiagramOver δ).graph) : Term signature :=
  (R.rayRef (δ.presentation.map.vertex p.vertex) p.position).getD (.var 0)

/-- **The instance at a port of a principal solution**: the raw ray there, under the solution's
values at its vertex, reified. -/
noncomputable def portTerm (δ : PresentedDiagram R S)
    (u : (presentedDiagramOver δ).PrincipalProblemSolution)
    (p : RayPort (presentedDiagramOver δ).graph) : Term signature :=
  Term.subst (fun x => (u.substitution p.vertex x).toSource (ScopeCode.forFin _))
    (rawRayAt δ p)

theorem portTerm_actualisation (δ : PresentedDiagram R S)
    (u : (presentedDiagramOver δ).PrincipalProblemSolution)
    (p : {p // FreePort (presentedDiagramOver δ) p}) :
    (u.actualisation p).toSource (ScopeCode.forFin _) = portTerm δ u p.val := by
  obtain ⟨r, hr⟩ := (presentedDiagramOver δ).rawRayAtAvailablePort p.val p.property.1
  have h₁ := DiagramOver.freeRayTerm_witness (δ := presentedDiagramOver δ)
    ⟨p.val, r, hr, p.property⟩
  have h₂ : rawRayAt δ p.val = r.value := by
    unfold rawRayAt
    have := r.rayRef_eq
    rw [hr] at this
    rw [show R.rayRef (δ.presentation.map.vertex p.val.vertex) p.val.position = some r.value
      from this]
    rfl
  unfold DiagramOver.PrincipalProblemSolution.actualisation portTerm
  rw [show (presentedDiagramOver δ).freeRayTerm p =
    (presentedDiagramOver δ).freeRayTerm ⟨p.val, p.property⟩ from rfl, h₁, h₂]
  exact SourceDualDescent.toSource_subst_fromTerm _ _ _ _

theorem ofFn_outputRawStar (δ : PresentedDiagram R S)
    (u : (presentedDiagramOver δ).PrincipalProblemSolution) :
    List.ofFn (outputRawStar (presentedDiagramOver δ).freePortOrder (ScopeCode.forFin _)
        u.actualisation).2 =
      (presentedDiagramOver δ).freePortList.map (portTerm δ u) := by
  refine List.ext_getElem (by simp [outputRawStar]) fun i h₁ h₂ => ?_
  rw [List.getElem_ofFn, List.getElem_map]
  exact portTerm_actualisation δ u _

theorem portAvailable_of_rayRef (δ : PresentedDiagram R S)
    (p : RayPort (presentedDiagramOver δ).graph) {x : Term signature}
    (hx : R.rayRef (δ.presentation.map.vertex p.vertex) p.position = some x) :
    PortAvailable (presentedDiagramOver δ) p := by
  obtain ⟨r, hr, -⟩ := RawConstellation.exists_ray_of_rayRef hx
  refine ((presentedDiagramOver δ).portAvailable_iff p).mpr ?_
  have hs : (presentedDiagramOver δ).raw.starAt
      (RawConstellation.PresentationEquiv.vertexOccurrence
        (presentedDiagramOver δ).diagram.presentation.map p.vertex) = ⟨r.count, r.star⟩ :=
    Option.get_of_eq_some _ r.found
  rw [hs]
  show p.position < r.count
  have := r.index.isLt
  omega

theorem rawRayAt_of_rayRef {δ : PresentedDiagram R S}
    {p : RayPort (presentedDiagramOver δ).graph} {x : Term signature}
    (hx : R.rayRef (δ.presentation.map.vertex p.vertex) p.position = some x) :
    rawRayAt δ p = x := by
  unfold rawRayAt
  rw [hx]
  rfl

/-- **The ray of `R` at an available port**, by reference. -/
theorem exists_rayRef_of_available {δ : PresentedDiagram R S}
    {p : RayPort (presentedDiagramOver δ).graph} (h : PortAvailable (presentedDiagramOver δ) p) :
    ∃ x, R.rayRef (δ.presentation.map.vertex p.vertex) p.position = some x := by
  obtain ⟨r, hr⟩ := (presentedDiagramOver δ).rawRayAtAvailablePort p h
  refine ⟨r.value, ?_⟩
  have := r.rayRef_eq
  rwa [hr] at this

end Output

/-! ## A class of a truncation, and its output -/

section Truncated

open ProbeResidual (LoosePortMap)

variable {R₁ R₂ : RawConstellation signature} {S : Bool → Nat → Prop}

/-- **A principal solution of `δ` is one of the moved diagram**, when the equations have the same
solutions (`LoosePortMap.SameSolutions`). -/
noncomputable def loosePrincipal {δ : PresentedDiagram R₁ S} (m : LoosePortMap δ R₂ S)
    (hsol : m.SameSolutions) (u : (presentedDiagramOver δ).PrincipalProblemSolution) :
    (presentedDiagramOver m.diagram).PrincipalProblemSolution where
  substitution := u.substitution
  solves e := (hsol _ e).mpr (u.solves e)
  principal η hη := u.principal η fun e => (hsol η e).mp (hη e)

variable (h : Truncation R₁ R₂ S)

/-- A truncation drops plain rays only, and keeps the others at the same positions. -/
structure PlainDrop (R₁ R₂ : RawConstellation signature) : Prop where
  nonplain : ∀ {k p : Nat} {x : Term signature}, R₁.rayRef k p = some x → ¬ PlainTerm x
  plain : ∀ {k p : Nat} {x : Term signature}, R₂.rayRef k p = some x →
    R₁.rayRef k p = none → PlainTerm x

variable {h} (hp : PlainDrop R₁ R₂) (δ : PresentedDiagram R₁ S)
  (u : (presentedDiagramOver δ).PrincipalProblemSolution)

include hp in
/-- The instance at a port of a moved diagram is not plain exactly at the ports of the truncation:
the principal solution is plain-valued, so the instance is plain exactly when the raw ray is. -/
theorem portTerm_moved_nonplain_iff {p : RayPort (presentedDiagramOver δ).graph}
    (hfree₂ : FreePort (presentedDiagramOver (h.upMap δ).diagram) p) :
    ¬ PlainTerm (portTerm (h.upMap δ).diagram (loosePrincipal (h.upMap δ)
        (h.upMap_sameSolutions δ) u) p) ↔ PortAvailable (presentedDiagramOver δ) p := by
  have hlabel : (h.upMap δ).diagram.presentation.map.vertex p.vertex =
      δ.presentation.map.vertex p.vertex := rfl
  have hplainvals : ∀ x, PlainTerm ((u.substitution p.vertex x).toSource (ScopeCode.forFin _)) :=
    fun x => PlainScopedTerm.toSource _ (u.plain_substitution _ _)
  obtain ⟨x₂, hx₂⟩ := exists_rayRef_of_available hfree₂.1
  have hval : portTerm (h.upMap δ).diagram
      (loosePrincipal (h.upMap δ) (h.upMap_sameSolutions δ) u) p =
      Term.subst (fun x => (u.substitution p.vertex x).toSource (ScopeCode.forFin _)) x₂ := by
    unfold portTerm
    rw [rawRayAt_of_rayRef hx₂]
    rfl
  rw [hval]
  constructor
  · intro hnp
    have hnone : R₁.rayRef (δ.presentation.map.vertex p.vertex) p.position ≠ none := fun hn =>
      hnp (PlainTerm.subst_closed (hp.plain hx₂ hn) _ hplainvals)
    obtain ⟨x₁, hx₁⟩ := Option.ne_none_iff_exists'.mp hnone
    exact portAvailable_of_rayRef δ p hx₁
  · intro hav hpl
    obtain ⟨x₁, hx₁⟩ := exists_rayRef_of_available hav
    have hx₁₂ := h.sub hx₁
    have : x₂ = x₁ := Option.some.inj (hx₂.symm.trans hx₁₂)
    subst this
    exact hp.nonplain hx₁ (PlainTerm.of_subst _ _ hpl)

include hp in
/-- **The free ports of the moved diagram with a non-plain instance are those of `δ`**, as a
permutation of lists: for any test `q` of being plain. -/
theorem freePortList_moved_perm {q : Term signature → Bool}
    (hq : ∀ t, q t = true ↔ ¬ PlainTerm t) :
    ((presentedDiagramOver (h.upMap δ).diagram).freePortList.filter fun p =>
        q (portTerm (h.upMap δ).diagram
          (loosePrincipal (h.upMap δ) (h.upMap_sameSolutions δ) u) p) :
      List (RayPort (presentedDiagramOver δ).graph)).Perm
      (presentedDiagramOver δ).freePortList := by
  refine (List.perm_ext_iff_of_nodup ((freePortList_nodup (h.upMap δ).diagram).filter _)
    (freePortList_nodup δ)).mpr fun p => ?_
  constructor
  · intro hm'
    have hm := (List.mem_filter (p := fun p => q (portTerm (h.upMap δ).diagram
      (loosePrincipal (h.upMap δ) (h.upMap_sameSolutions δ) u) p))).mp hm'
    have hf := (DiagramOver.mem_freePortList).mp hm.1
    exact (DiagramOver.mem_freePortList).mpr ⟨(portTerm_moved_nonplain_iff hp δ u hf).mp
      ((hq _).mp hm.2), fun hi => hf.2 (((h.upMap δ).portIncident_iff p).mpr hi)⟩
  · intro hm
    have hf := (DiagramOver.mem_freePortList).mp hm
    obtain ⟨x₁, hx₁⟩ := exists_rayRef_of_available hf.1
    have hf₂ : FreePort (presentedDiagramOver (h.upMap δ).diagram) p :=
      ⟨portAvailable_of_rayRef (h.upMap δ).diagram p (h.sub hx₁), fun hi =>
        hf.2 (((h.upMap δ).portIncident_iff p).mp hi)⟩
    exact (List.mem_filter (p := fun p => q (portTerm (h.upMap δ).diagram
      (loosePrincipal (h.upMap δ) (h.upMap_sameSolutions δ) u) p))).mpr
      ⟨(DiagramOver.mem_freePortList).mpr hf₂,
        (hq _).mpr ((portTerm_moved_nonplain_iff hp δ u hf₂).mpr hf.1)⟩

/-- **The instances agree** at the free ports of `δ`. -/
theorem portTerm_moved_eq {p : RayPort (presentedDiagramOver δ).graph}
    (hav : PortAvailable (presentedDiagramOver δ) p) :
    portTerm (h.upMap δ).diagram (loosePrincipal (h.upMap δ) (h.upMap_sameSolutions δ) u) p =
      portTerm δ u p := by
  obtain ⟨x₁, hx₁⟩ := exists_rayRef_of_available hav
  unfold portTerm
  rw [rawRayAt_of_rayRef (δ := δ) hx₁, rawRayAt_of_rayRef (δ := (h.upMap δ).diagram)
    (show R₂.rayRef ((h.upMap δ).diagram.presentation.map.vertex p.vertex) p.position = some x₁ from
      h.sub hx₁)]
  rfl

include hp in
/-- **The star of a class of the full constellation, with its plain rays dropped, is the star of the
class of the truncation**, up to variants. -/
theorem starKeep_contractedStar_classUp
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
    (c : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R₁) S) :
    RawStar.Variant (starKeep (fun t => ¬ PlainTerm t) (contractedStar hMGU (h.classUp c)))
      (contractedStar hMGU c) := by
  classical
  let δ := c.onRaw
  let u := solutionOf hMGU c
  let uΔ := loosePrincipal (h.upMap δ) (h.upMap_sameSolutions δ) u
  let d₂ := h.classUp c
  let P₂ : d₂.Presentation := ⟨presentedDiagramOver (h.upMap δ).diagram,
    (h.classUp_class c δ c.onRaw_class).symm, uΔ⟩
  let P₁ : d₂.Presentation := ⟨presentedDiagramOver d₂.onRaw, d₂.onRaw_class, solutionOf hMGU d₂⟩
  have v₁ : RawStar.Variant (contractedStar hMGU d₂)
      (outputRawStar (presentedDiagramOver (h.upMap δ).diagram).freePortOrder
        (ScopeCode.forFin _) uΔ.actualisation) :=
    Quotient.exact (P₁.outputStar_eq P₂)
  obtain ⟨g⟩ := starKeep_variantMap (P := fun t => ¬ PlainTerm t)
    (fun ρ t => not_congr (plainTerm_rename_iff ρ t)) v₁.toVariantMap
  refine g.variant.trans ?_
  obtain ⟨g'⟩ : Nonempty ((starKeep (fun t => ¬ PlainTerm t)
      (outputRawStar (presentedDiagramOver (h.upMap δ).diagram).freePortOrder
        (ScopeCode.forFin _) uΔ.actualisation)).VariantMap (contractedStar hMGU c)) := by
    refine RawStar.nonempty_variantMap_of_perm ?_
    have e₁ : List.ofFn (starKeep (fun t => ¬ PlainTerm t)
        (outputRawStar (presentedDiagramOver (h.upMap δ).diagram).freePortOrder
          (ScopeCode.forFin _) uΔ.actualisation)).2 =
        ((presentedDiagramOver (h.upMap δ).diagram).freePortList.map
          (portTerm (h.upMap δ).diagram uΔ)).filter
          fun t => @decide (¬ PlainTerm t) (Classical.propDecidable _) := by
      unfold starKeep
      rw [ofFn_listStar, ofFn_outputRawStar (h.upMap δ).diagram uΔ]
    have e₂ : List.ofFn (contractedStar hMGU c).2 =
        (presentedDiagramOver δ).freePortList.map (portTerm δ u) :=
      ofFn_outputRawStar δ u
    rw [e₁, e₂, List.filter_map]
    refine (List.Perm.map _ (freePortList_moved_perm hp δ u
      (q := fun t => @decide (¬ PlainTerm t) (Classical.propDecidable _))
      fun t => @decide_eq_true_iff _ (Classical.propDecidable _))).trans ?_
    refine List.Perm.of_eq (List.map_congr_left fun p hm => ?_)
    exact portTerm_moved_eq δ u ((DiagramOver.mem_freePortList).mp hm).1
  exact g'.variant

end Truncated

/-! ## Erasing plain rays and contracting -/

section Contracting

open Classical

/-- **Keeping rays of a placed family of stars** keeps them in each star. -/
theorem keepRays_ofFamily {ι : Type} (P : Term signature → Prop) (code : ι → Nat)
    (star : ι → RawStar signature) :
    keepRays P (RawConstellation.ofFamily code star) =
      RawConstellation.ofFamily code fun i => starKeep P (star i) := by
  funext k
  rw [keepRays_apply]
  unfold RawConstellation.ofFamily
  by_cases h : ∃ i, code i = k
  · simp [h]
  · simp [h]

theorem keepRays_contracted_truncation {R₁ R₂ : RawConstellation signature}
    {S : Bool → Nat → Prop} (hMGU : ∀ n, ScopedEquation.SingleEquationMGUExists signature (Fin n))
    (h : Truncation R₁ R₂ S) (hp : PlainDrop R₁ R₂) :
    (keepRays (fun t => ¬ PlainTerm t) (contracted hMGU R₂ S)).PresentationEquivalent
      (contracted hMGU R₁ S) := by
  unfold contracted
  rw [keepRays_ofFamily]
  exact ⟨RawConstellation.ofFamilyEquiv RayInjectiveCorrectSaturatedDiagram.natCode_injective
    RayInjectiveCorrectSaturatedDiagram.natCode_injective h.classBijection.symm fun d => by
      have := starKeep_contractedStar_classUp (h := h) hp hMGU (h.classDown d)
      rwa [h.classUp_classDown] at this⟩

/-- **The plain rays of a constellation, sorted last and dropped**: a `PlainDrop`. -/
theorem plainDrop_keepRays (R : RawConstellation signature) :
    PlainDrop (keepRays (fun t => ¬ PlainTerm t) R) (sortRays (fun t => ¬ PlainTerm t) R) where
  nonplain hx := (rayRef_keepRays hx).1
  plain {k p x} hx hnone := by
    cases hk : R k with
    | none =>
        rw [TreeExecution.rayRef_of_none (by unfold sortRays; rw [hk]; rfl)] at hx
        cases hx
    | some s =>
        rw [rayRef_of_listStar (sortRays_eq hk)] at hx
        rw [rayRef_of_listStar (keepRays_eq hk), List.getElem?_eq_none_iff] at hnone
        rw [List.getElem?_append_right hnone] at hx
        have hmem := (List.mem_filter.mp (List.mem_of_getElem? hx)).2
        simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_not] at hmem
        exact hmem

/-- **Erasing the plain rays commutes with the contraction**, up to presentation, for every
constellation and every selection of colours: the plain rays are free rays of every class, they
play no part in its equations, and they stay plain under its principal solution. -/
theorem erasePlain_contracted (hMGU : ∀ n, ScopedEquation.SingleEquationMGUExists signature (Fin n))
    (R : RawConstellation signature) (S : Bool → Nat → Prop) :
    (erasePlain (contracted hMGU R S)).PresentationEquivalent
      (contracted hMGU (erasePlain R) S) := by
  have h : Truncation (keepRays (fun t => ¬ PlainTerm t) R)
      (sortRays (fun t => ¬ PlainTerm t) R) S :=
    truncation_keepRays not_selected_of_not_not_plain R
  have e₁ := keepRays_contracted_truncation hMGU h (plainDrop_keepRays R)
  obtain ⟨e₂⟩ := contracted_equivalent hMGU (B := S) ⟨sortRaysEquiv (fun t => ¬ PlainTerm t) R⟩
  obtain ⟨e₃⟩ := keepRays_presentationEquivalent (P := fun t => ¬ PlainTerm t)
    (fun ρ t => not_congr (plainTerm_rename_iff ρ t)) ⟨e₂⟩
  obtain ⟨e₁⟩ := e₁
  exact ⟨e₃.trans e₁⟩

end Contracting

/-! ## Erasing plain rays, freezing, and the frozen cut -/

section Freezing

open Classical

/-- **Filtering again around a map that keeps what was dropped.** -/
theorem filter_map_filter {α : Type} {f : α → α} {q : α → Bool}
    (h : ∀ x, q x = false → q (f x) = false) (l : List α) :
    ((l.filter q).map f).filter q = (l.map f).filter q := by
  induction l with
  | nil => rfl
  | cons x l ih =>
      by_cases hx : q x = true
      · rw [List.filter_cons_of_pos hx, List.map_cons, List.map_cons]
        by_cases hfx : q (f x) = true
        · rw [List.filter_cons_of_pos hfx, List.filter_cons_of_pos hfx, ih]
        · rw [List.filter_cons_of_neg hfx, List.filter_cons_of_neg hfx, ih]
      · rw [List.filter_cons_of_neg hx, List.map_cons]
        rw [List.filter_cons_of_neg (by simpa using h x (by simpa using hx)), ih]

theorem starKeep_mapRays (P : Term signature → Prop) (f : Term signature → Term signature)
    (s : RawStar signature) :
    starKeep P (s.mapRays f) = listStar (((List.ofFn s.2).map f).filter fun t => decide (P t)) := by
  unfold starKeep
  rw [ofFn_mapRays]

/-- **Freezing, then erasing the plain rays, does not see what was erased first**: a plain ray stays
plain, so it is erased after the freezing too. -/
theorem erasePlain_freeze_erasePlain (L : StableSite → Prop) (Z : RawConstellation signature) :
    erasePlain (freeze L (erasePlain Z)) = erasePlain (freeze L Z) := by
  funext k
  show ((((Z k).map (starKeep fun t => ¬ PlainTerm t)).map fun s => s.mapRays (freezeRay L)).map
      (starKeep fun t => ¬ PlainTerm t)) = (((Z k).map fun s => s.mapRays (freezeRay L)).map
      (starKeep fun t => ¬ PlainTerm t))
  cases Z k with
  | none => rfl
  | some s =>
      simp only [Option.map_some]
      congr 1
      rw [starKeep_mapRays, starKeep_mapRays, show starKeep (fun t => ¬ PlainTerm t) s =
        listStar (List.filter (fun t => @decide (¬ PlainTerm t) (Classical.propDecidable _))
          (List.ofFn s.2)) from rfl, ofFn_listStar]
      congr 1
      refine filter_map_filter (fun x hx => ?_) _
      have hp : PlainTerm x := by simpa using hx
      have hf : freezeRay L x = x := TreeExecution.freezeRay_of_not
        (PlainTerm.not_hasSelectedColour hp)
      rw [hf]
      exact hx

/-- **Erasing the plain rays commutes with the frozen contraction**, up to presentation. -/
theorem erasePlain_frozenContraction
    (hMGU : ∀ n, ScopedEquation.SingleEquationMGUExists signature (Fin n))
    (L : StableSite → Prop) (X : RawConstellation signature) :
    (erasePlain (frozenContraction hMGU L X)).PresentationEquivalent
      (erasePlain (frozenContraction hMGU L (erasePlain X))) := by
  obtain ⟨e⟩ := erasePlain_contracted hMGU X (siteColours L)
  obtain ⟨e'⟩ := (keepRays_presentationEquivalent (P := fun t => ¬ PlainTerm t)
    (fun ρ t => not_congr (plainTerm_rename_iff ρ t))
      ⟨FrozenCutChecks.freeze_equiv L e⟩ :
      (erasePlain (freeze L (erasePlain
          (contracted hMGU X (siteColours L))))).PresentationEquivalent
        (erasePlain (freeze L (contracted hMGU (erasePlain X) (siteColours L)))))
  rw [← erasePlain_freeze_erasePlain]
  exact ⟨e'⟩

end Freezing

/-! ## The equality that erases the plain rays, and its congruences -/

section Erased

open Classical

open ProbeResidual (listStar_ofFn)
open ProbeFrozenCut (wiredCut)

variable {Φ Φ' Ψ Ψ' : RawConstellation signature}

theorem keepRays_disjointUnion (P : Term signature → Prop) (X Y : RawConstellation signature) :
    keepRays P (X.disjointUnion Y) = (keepRays P X).disjointUnion (keepRays P Y) := by
  funext k
  simp only [keepRays_apply, RawConstellation.disjointUnion]
  split <;> rfl

theorem starKeep_idem (P : Term signature → Prop) (s : RawStar signature) :
    starKeep P (starKeep P s) = starKeep P s := by
  unfold starKeep
  rw [ofFn_listStar, List.filter_filter]
  simp

theorem keepRays_idem (P : Term signature → Prop) (X : RawConstellation signature) :
    keepRays P (keepRays P X) = keepRays P X := by
  funext k
  rw [keepRays_apply, keepRays_apply]
  cases X k with
  | none => rfl
  | some s => simp only [Option.map_some, starKeep_idem]

/-- **Mapping the rays of a list star maps the list.** -/
theorem mapRays_listStar (f : Term signature → Term signature) (l : List (Term signature)) :
    (listStar l).mapRays f = listStar (l.map f) := by
  have h := listStar_ofFn ((listStar l).mapRays f)
  rw [ofFn_mapRays, ofFn_listStar] at h
  exact h.symm

/-- **Keeping rays commutes with a map of rays that keeps the predicate.** -/
theorem starKeep_mapRays_comm {P : Term signature → Prop} {f : Term signature → Term signature}
    (hP : ∀ t, P (f t) ↔ P t) (s : RawStar signature) :
    starKeep P (s.mapRays f) = (starKeep P s).mapRays f := by
  rw [starKeep_mapRays, show (starKeep P s).mapRays f = listStar
    (((List.ofFn s.2).filter fun t => decide (P t)).map f) from by
      unfold starKeep
      exact mapRays_listStar f _]
  congr 1
  rw [List.filter_map]
  congr 1
  exact List.filter_congr fun t _ => by simp [Function.comp, hP t]

theorem keepRays_mapRays_comm {P : Term signature → Prop} {f : Term signature → Term signature}
    (hP : ∀ t, P (f t) ↔ P t) (X : RawConstellation signature) :
    keepRays P (X.mapRays f) = (keepRays P X).mapRays f := by
  funext k
  show ((X k).map fun s => s.mapRays f).map (starKeep P) = ((X k).map (starKeep P)).map
    fun s => s.mapRays f
  cases X k with
  | none => rfl
  | some s => simp only [Option.map_some, starKeep_mapRays_comm hP]

/-- **`Φ` and `Φ'` agree once their plain rays are erased**, up to the equality of arrows. -/
def SameErased (Φ Φ' : RawConstellation signature) : Prop :=
  PlainSiteEquivalent (erasePlain Φ) (erasePlain Φ')

theorem SameErased.refl (Φ : RawConstellation signature) : SameErased Φ Φ :=
  PlainSiteEquivalent.refl _

theorem SameErased.symm (h : SameErased Φ Φ') : SameErased Φ' Φ :=
  PlainSiteEquivalent.symm h

theorem SameErased.trans (h : SameErased Φ Φ') (h' : SameErased Φ' Ψ) : SameErased Φ Ψ :=
  PlainSiteEquivalent.trans h h'

theorem SameErased.of_plainSite (h : PlainSiteEquivalent Φ Φ') : SameErased Φ Φ' := by
  obtain ⟨e⟩ := h
  have hP : ∀ t : Term signature, (¬ PlainTerm (forgetSite t)) ↔ ¬ PlainTerm t := fun t =>
    not_congr plainTerm_forgetSite_iff
  have key : ∀ X : RawConstellation signature,
      erasePlain (X.mapRays forgetSite) = (erasePlain X).mapRays forgetSite :=
    fun X => keepRays_mapRays_comm hP X
  show (PlainSiteEquivalent _ _)
  unfold PlainSiteEquivalent
  rw [← key, ← key]
  exact keepRays_presentationEquivalent (fun ρ t => not_congr (plainTerm_rename_iff ρ t)) ⟨e⟩

theorem SameErased.of_equivalent (h : Φ.PresentationEquivalent Φ') : SameErased Φ Φ' :=
  SameErased.of_plainSite (PlainSiteEquivalent.of_equivalent h)

theorem sameErased_erasePlain (Φ : RawConstellation signature) : SameErased Φ (erasePlain Φ) := by
  show PlainSiteEquivalent _ _
  have e : erasePlain (erasePlain Φ) = erasePlain Φ := keepRays_idem _ Φ
  rw [e]
  exact PlainSiteEquivalent.refl _

/-- **`~E` is a congruence for the frozen contraction.** -/
theorem sameErased_frozenContraction
    (hMGU : ∀ n, ScopedEquation.SingleEquationMGUExists signature (Fin n))
    {L : StableSite → Prop} (h : SameErased Φ Φ') :
    SameErased (frozenContraction hMGU L Φ) (frozenContraction hMGU L Φ') := by
  have a : PlainSiteEquivalent (erasePlain (frozenContraction hMGU L Φ))
      (erasePlain (frozenContraction hMGU L (erasePlain Φ))) :=
    PlainSiteEquivalent.of_equivalent (erasePlain_frozenContraction hMGU L Φ)
  have b : PlainSiteEquivalent (erasePlain (frozenContraction hMGU L Φ'))
      (erasePlain (frozenContraction hMGU L (erasePlain Φ'))) :=
    PlainSiteEquivalent.of_equivalent (erasePlain_frozenContraction hMGU L Φ')
  have c : PlainSiteEquivalent (erasePlain (frozenContraction hMGU L (erasePlain Φ)))
      (erasePlain (frozenContraction hMGU L (erasePlain Φ'))) :=
    SameErased.of_plainSite (PlainSiteEquivalent.frozenContraction hMGU h)
  exact a.trans (c.trans b.symm)

/-- **Erasing the plain rays of a union erases them in both parts.** -/
theorem erasePlain_disjointUnion (X Y : RawConstellation signature) :
    erasePlain (X.disjointUnion Y) = (erasePlain X).disjointUnion (erasePlain Y) :=
  keepRays_disjointUnion _ X Y

/-- **Erasing the plain rays commutes with the frozen cut**, up to presentation and up to what the
freezing left plain: for all constellations `X`, `Y` and every interface `L`. No membership,
locatedness or linearity is asked; `hMGU` is the hypothesis of the contraction itself. -/
theorem erasePlain_frozenCut (hMGU : ∀ n, ScopedEquation.SingleEquationMGUExists signature (Fin n))
    (L : StableSite → Prop) (X Y : RawConstellation signature) :
    (erasePlain (frozenCut hMGU L X Y)).PresentationEquivalent
      (erasePlain (frozenCut hMGU L (erasePlain X) (erasePlain Y))) := by
  have h := erasePlain_frozenContraction hMGU L (X.disjointUnion Y)
  rwa [erasePlain_disjointUnion] at h

/-- **`~E` is a congruence for the disjoint union.** -/
theorem sameErased_disjointUnion (h : SameErased Φ Φ') (h' : SameErased Ψ Ψ') :
    SameErased (Φ.disjointUnion Ψ) (Φ'.disjointUnion Ψ') := by
  show PlainSiteEquivalent _ _
  rw [erasePlain_disjointUnion, erasePlain_disjointUnion]
  exact PlainSiteEquivalent.disjointUnion h h'

/-- **And for the frozen cut.** -/
theorem sameErased_frozenCut
    (hMGU : ∀ n, ScopedEquation.SingleEquationMGUExists signature (Fin n))
    {L : StableSite → Prop} (h : SameErased Φ Φ') (h' : SameErased Ψ Ψ') :
    SameErased (frozenCut hMGU L Φ Ψ) (frozenCut hMGU L Φ' Ψ') :=
  sameErased_frozenContraction hMGU (sameErased_disjointUnion h h')

/-- **And for the wired cut** (the composition of P8): two frozen cuts. -/
theorem sameErased_wiredCut
    (hMGU : ∀ n, ScopedEquation.SingleEquationMGUExists signature (Fin n))
    {A : Formula} {w w' : SequentVertex} (h : SameErased Φ Φ') (h' : SameErased Ψ Ψ') :
    SameErased (wiredCut hMGU A w w' Φ Ψ) (wiredCut hMGU A w w' Φ' Ψ') :=
  sameErased_frozenCut hMGU (sameErased_frozenCut hMGU h (SameErased.refl _)) h'

theorem plainTerm_ray_iff (ρ : SiteRelocation) (t : Term signature) :
    PlainTerm (ρ.ray t) ↔ PlainTerm t := by
  constructor
  · intro h
    cases t with
    | var x => exact .var x
    | app head args =>
        cases head with
        | plain f => exact h
        | colour b f hf =>
            exact absurd h fun h' => by cases h'
  · intro h
    rw [ρ.ray_plain h]
    exact h

/-- **And for relocation.** -/
theorem sameErased_relocate (ρ : SiteRelocation) (h : SameErased Φ Φ') :
    SameErased (ρ.relocate Φ) (ρ.relocate Φ') := by
  show PlainSiteEquivalent _ _
  have e : ∀ X : RawConstellation signature,
      erasePlain (ρ.relocate X) = ρ.relocate (erasePlain X) :=
    fun X => keepRays_mapRays_comm (fun t => not_congr (plainTerm_ray_iff ρ t)) X
  rw [e, e]
  exact PlainSiteEquivalent.relocate ρ h

end Erased

/-! ## P8's operations, contexts, and orthogonality -/

section Contexts

open ProbeFrozenCut (wiredCut)

variable {Φ Φ' : RawConstellation signature}

theorem sameErased_named {Q : List (Formula × Nat)} (h : SameErased Φ Φ') :
    SameErased (named Q Φ) (named Q Φ') :=
  sameErased_relocate _ h

/-- **`~E` is a congruence for P8's composition on representatives**: the wired cut after naming. -/
theorem sameErased_compRep
    (hMGU : ∀ n, ScopedEquation.SingleEquationMGUExists signature (Fin n))
    {A : Formula} {Ψ₁ Ψ₂ Δ₁ Δ₂ : List Formula} {g g' f f' : RawConstellation signature}
    (hg : SameErased g g') (hf : SameErased f f') :
    SameErased (compRep hMGU A Ψ₁ Ψ₂ Δ₁ Δ₂ g f) (compRep hMGU A Ψ₁ Ψ₂ Δ₁ Δ₂ g' f') :=
  sameErased_wiredCut hMGU (sameErased_named hf) (sameErased_named hg)

/-- **Orthogonality to any test, at any location, does not see what `~E` erases.** -/
theorem orthogonal_sameErased_iff (h : SameErased Φ Φ') (L : StableSite → Prop)
    (T : RawConstellation signature) : Orthogonal L T Φ ↔ Orthogonal L T Φ' :=
  (orthogonal_erasePlain_iff L T Φ).trans
    ((PlainSiteEquivalent.orthogonal_iff h).trans (orthogonal_erasePlain_iff L T Φ').symm)

/-- **Membership of a placement does not either.** -/
theorem placed_sameErased_iff (h : SameErased Φ Φ') (Θ : Placement) : placed Θ Φ ↔ placed Θ Φ' :=
  (ProbeResidual.placed_erasePlain_iff Θ Φ).trans
    ((PlainSiteEquivalent.placed_iff h).trans (ProbeResidual.placed_erasePlain_iff Θ Φ').symm)

/-- **`N` at an entry is such a composite**, and so is `N`: the normal form of an arrow, with its
plain rays erased, depends on the arrow with its plain rays erased. -/
theorem sameErased_normAt
    (hMGU : ∀ n, ScopedEquation.SingleEquationMGUExists signature (Fin n)) {n : Nat} {C : Formula}
    {w : SequentVertex} (h : SameErased Φ Φ') :
    SameErased (ProbeNormalisation.normAt hMGU n C w Φ)
      (ProbeNormalisation.normAt hMGU n C w Φ') :=
  sameErased_relocate _ (sameErased_wiredCut hMGU h (SameErased.refl _))

theorem sameErased_normList
    (hMGU : ∀ n, ScopedEquation.SingleEquationMGUExists signature (Fin n)) {n : Nat}
    {Θ : Placement} (h : SameErased Φ Φ') :
    SameErased (ProbeNormalisation.normList hMGU n Θ Φ)
      (ProbeNormalisation.normList hMGU n Θ Φ') := by
  induction Θ generalizing Φ Φ' with
  | nil => exact h
  | cons c Θ ih => exact ih (sameErased_normAt hMGU h)

theorem sameErased_norm (hMGU : ∀ n, ScopedEquation.SingleEquationMGUExists signature (Fin n))
    {Θ : Placement} (h : SameErased Φ Φ') :
    SameErased (ProbeNormalisation.norm hMGU Θ Φ) (ProbeNormalisation.norm hMGU Θ Φ') :=
  sameErased_normList hMGU h

/-- **A step of a context built from the model's operations**: a wired cut with a fixed
constellation, on either side and at any addresses; a frozen cut with a fixed constellation, on
either side and at any interface; a relocation; a union with a fixed constellation. The fixed
constellations are arbitrary: no placement, apartness or membership is asked. -/
inductive ContextStep : Type
  | cutLeft (A : Formula) (w v : SequentVertex) (g : RawConstellation signature)
  | cutRight (A : Formula) (w v : SequentVertex) (g : RawConstellation signature)
  | frozenLeft (L : StableSite → Prop) (g : RawConstellation signature)
  | frozenRight (L : StableSite → Prop) (g : RawConstellation signature)
  | relocate (ρ : SiteRelocation)
  | unionLeft (g : RawConstellation signature)
  | unionRight (g : RawConstellation signature)

/-- **The step, applied.** `cutLeft` cuts the hole with `g`, the hole on the left of the cut;
`cutRight` on the right. -/
noncomputable def ContextStep.apply
    (hMGU : ∀ n, ScopedEquation.SingleEquationMGUExists signature (Fin n)) :
    ContextStep → RawConstellation signature → RawConstellation signature
  | .cutLeft A w v g, X => wiredCut hMGU A w v X g
  | .cutRight A w v g, X => wiredCut hMGU A w v g X
  | .frozenLeft L g, X => frozenCut hMGU L X g
  | .frozenRight L g, X => frozenCut hMGU L g X
  | .relocate ρ, X => ρ.relocate X
  | .unionLeft g, X => g.disjointUnion X
  | .unionRight g, X => X.disjointUnion g

/-- **A context**: steps applied in turn, the first one innermost. -/
noncomputable def applyContext
    (hMGU : ∀ n, ScopedEquation.SingleEquationMGUExists signature (Fin n))
    (steps : List ContextStep) (X : RawConstellation signature) : RawConstellation signature :=
  steps.foldl (fun Y s => s.apply hMGU Y) X

theorem sameErased_step (hMGU : ∀ n, ScopedEquation.SingleEquationMGUExists signature (Fin n))
    (s : ContextStep) (h : SameErased Φ Φ') : SameErased (s.apply hMGU Φ) (s.apply hMGU Φ') := by
  cases s with
  | cutLeft A w v g => exact sameErased_wiredCut hMGU h (SameErased.refl g)
  | cutRight A w v g => exact sameErased_wiredCut hMGU (SameErased.refl g) h
  | frozenLeft L g => exact sameErased_frozenCut hMGU h (SameErased.refl g)
  | frozenRight L g => exact sameErased_frozenCut hMGU (SameErased.refl g) h
  | relocate ρ => exact sameErased_relocate ρ h
  | unionLeft g => exact sameErased_disjointUnion (SameErased.refl g) h
  | unionRight g => exact sameErased_disjointUnion h (SameErased.refl g)

/-- **`~E` is a congruence for every context built from wired cuts, relocations and unions.** -/
theorem sameErased_context (hMGU : ∀ n, ScopedEquation.SingleEquationMGUExists signature (Fin n))
    (steps : List ContextStep) (h : SameErased Φ Φ') :
    SameErased (applyContext hMGU steps Φ) (applyContext hMGU steps Φ') := by
  induction steps generalizing Φ Φ' with
  | nil => exact h
  | cons s steps ih => exact ih (sameErased_step hMGU s h)

/-- **No context of this kind, tested by orthogonality, sees what `~E` erases**: for every context,
every location `L` and every test `T`, the two composites are orthogonal to `T` together. -/
theorem orthogonal_context_iff
    (hMGU : ∀ n, ScopedEquation.SingleEquationMGUExists signature (Fin n))
    (steps : List ContextStep) (h : SameErased Φ Φ') (L : StableSite → Prop)
    (T : RawConstellation signature) :
    Orthogonal L T (applyContext hMGU steps Φ) ↔ Orthogonal L T (applyContext hMGU steps Φ') :=
  orthogonal_sameErased_iff (sameErased_context hMGU steps h) L T

end Contexts

/-! ## The padded axiom vehicle, in every context -/

section Padded

open Classical

variable {t : Term signature}

/-- **The axiom vehicle has no plain ray**: erasing them changes nothing. -/
theorem erasePlain_wire : erasePlain (wire (0, []) (1, [])) = wire (0, []) (1, []) := by
  funext k
  cases k with
  | zero =>
      have h₀ : ¬ PlainTerm (stableRay true (.address ((0, []) : SequentVertex)) :
        Term signature) := siteRay_not_plain
      have h₁ : ¬ PlainTerm (stableRay false (.address ((1, []) : SequentVertex)) :
        Term signature) := siteRay_not_plain
      show Option.map _ (some _) = some (oneLinkStar (0, []) (1, []))
      rw [show (some (oneLinkStar ((0, []) : SequentVertex) (1, []))) =
        some (listStar [stableRay true (.address ((0, []) : SequentVertex)),
          stableRay false (.address ((1, []) : SequentVertex))]) from by
            rw [listStar_pair]; rfl]
      simp only [Option.map_some]
      rw [ofFn_listStar]
      simp [h₀, h₁]
  | succ k => rfl

/-- **The axiom vehicle and the padded one agree once their plain rays are erased.** -/
theorem sameErased_paddedVehicle (ht : PlainTerm t) :
    SameErased (wire (0, []) (1, [])) (paddedVehicle t) := by
  show PlainSiteEquivalent _ _
  rw [erasePlain_wire, erasePlain_paddedVehicle ht]
  exact PlainSiteEquivalent.refl _

/-- **No context, tested by orthogonality, separates the two**: for every context built from the
model's cuts, relocations and unions, and every test. -/
theorem paddedVehicle_context_iff
    (hMGU : ∀ n, ScopedEquation.SingleEquationMGUExists signature (Fin n))
    (ht : PlainTerm t) (steps : List ContextStep) (L : StableSite → Prop)
    (T : RawConstellation signature) :
    Orthogonal L T (applyContext hMGU steps (wire (0, []) (1, []))) ↔
      Orthogonal L T (applyContext hMGU steps (paddedVehicle t)) :=
  orthogonal_context_iff hMGU steps (sameErased_paddedVehicle ht) L T

end Padded

end TranscendentalSyntax.MLL.ProbeMultiplicative
