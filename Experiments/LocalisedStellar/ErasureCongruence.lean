import Experiments.LocalisedStellar.PlainRayErasure
import Experiments.LocalisedStellar.ArrowNormalisation
import Experiments.LocalisedStellar.ArrowStarPolycategory
import TranscendentalSyntax.SwitchingTestObservation

/-!
# The localised stellar model: the equality up to the plain rays, and its congruences

`ErasedEquivalent Φ Φ'` (`~E`): `Φ` and `Φ'` agree once their plain rays are erased, that is, `E Φ`
and `E Φ'` (`erasePlain`, `LocalisedStellar.PlainRayErasure`) are equivalent up to the sites of
plain rays (`PlainSiteEquivalent`, `~ps`). It is an equivalence (`ErasedEquivalent.refl`,
`ErasedEquivalent.symm`, `ErasedEquivalent.trans`), coarser than `~ps` and than the equivalence of
presentations (`ErasedEquivalent.of_plainSite`, `ErasedEquivalent.of_equivalent`), and every
constellation is `~E` to its erasure (`erasedEquivalent_erasePlain`). `~ps` stays the reference
equality of the model's definability (`LocalisedStellar.DefinableArrows`); the congruences here are
those of `~E`, and are stated as such. In the localised stellar model ((V0) in #58, C3). Like the
rest of the model, this is an experimental alternative in the blueprint's sense (role X), not ES2022
as printed; (c) stays the established reconstruction in the main library.

**Erasing commutes with the contraction.** For every constellation `R` and every selection `S`,
`E (contracted R S)` and `contracted (E R) S` are equivalent presentations
(`erasePlain_contracted`). The classes of `R` are those of `R` with its plain rays sorted last, a
change of presentation, and erasing truncates that (`truncation_keepRays`), which gives a bijection
of the classes (the main library's `RawConstellation.Truncation.classBijection`). Two corresponding
classes have the same graph, the same ports up to the deleted plain rays, and equations with the
same solutions, so one principal solution serves both (`loosePrincipal`); it takes plain values, so
a plain ray stays plain and a ray that is not plain stays so (`PlainDrop`,
`starKeep_contractedStar_classUp`). Freezing at `L` only adds plain rays and changes no other, so
`E (frozenCut L X Y)` and `E (frozenCut L (E X) (E Y))` are equivalent presentations, for all `X`,
`Y` and `L` (`erasePlain_frozenContraction`, `erasePlain_frozenCut`). Both statements are up to
presentation, not equalities of constellations: the stars of a contraction are numbered by the codes
of its classes.

**The congruences.** `~E` is a congruence for the frozen contraction and the frozen cut
(`erasedEquivalent_frozenContraction`, `erasedEquivalent_frozenCut`), for the wired cut
(`erasedEquivalent_wiredCut`), hence for naming and for the composition of representatives of
`LocalisedStellar.ArrowStarPolycategory` (`erasedEquivalent_named`, `erasedEquivalent_repComp`), for
relocation (`erasedEquivalent_relocate`), for the disjoint union (`erasedEquivalent_disjointUnion`)
and for normalisation (`erasedEquivalent_normAt`, `erasedEquivalent_normList`,
`erasedEquivalent_norm`). Orthogonality to any test at any location, and membership of any
placement, do not see what `~E` erases (`orthogonal_erasedEquivalent_iff`,
`placed_erasedEquivalent_iff`).

**Contexts** (`ContextStep`, `applyContext`): finite sequences of wired cuts and frozen cuts with
fixed constellations, on either side and at any interface, of relocations, and of unions with fixed
constellations. They respect `~E` (`erasedEquivalent_step`, `erasedEquivalent_context`). So, for
every context, every `L` and every test `T`, two constellations that are `~E` give composites that
are orthogonal to `T` together (`orthogonal_context_iff`).

**What it does not say.** A context is a composite of these operations, not an arbitrary function of
the constellation. The tensor and the par of formulas are not operations on constellations in the
model; the steps that build them, the cut with chosen arrows and the union, are. The observation is
`Orthogonal` (`LocalisedStellar.Core`); nothing is claimed for another observation, nor for an
equality other than `~E`. `hMGU` is the first explicit argument of the 17 declarations that take it,
those with a contraction, a frozen or wired cut, normalisation or a context: it is the contraction's
own hypothesis.

**Its contract here** (stated in full in `LocalisedStellar.Core`).
- Item 1 [H3]: the library's ray-injective execution, under `hMGU`, through its contraction, for any
  selection (item 3).
- Item 2 [H4]: the plain rays, which link with nothing and stay plain under a principal solution.
- Item 4 [H3, H4] and item 5 [H3]: the universe and orthogonality, through
  `LocalisedStellar.PlainRayErasure`.
- Item 9: membership of a placement, likewise.
Item 10 enters only through the polarised wiring, in `wiredCut`.

**Changes from the research proofs.** The statements and proofs of the probe
`Probe/PolycategoryErasedCut.lean`, of branch `research/c3-v0-profiles` at 2a1c06f (the same file at
`research/c3-v0-multiplicative` 97f7640), but for its section on the padded vehicle, which is in
`LocalisedStellar.PaddedVehicle`, unchanged but for the names. `SameErased` is `ErasedEquivalent`,
to match `PlainSiteEquivalent` and `PresentationEquivalent`, and `sameErased` is `erasedEquivalent`
in the names of its lemmas. The composition of representatives is `repComp` on `main` (the probe's
`compRep`), so `sameErased_compRep` is `erasedEquivalent_repComp`. One statement changes, in the
order of its arguments only: `starKeep_contractedStar_classUp` takes `hMGU` first, then the
`PlainDrop` hypothesis, which the probe took first. `ErasedEquivalent.symm`,
`ErasedEquivalent.trans`, `ErasedEquivalent.of_equivalent`, `erasedEquivalent_erasePlain`,
`starKeep_idem` and `keepRays_idem` are ported with their section, though only later layers of the
promotion use them.

**Scope.** The localised, restricted reconstruction of `LocalisedStellar.Core`: counting classes, on
the library's ray-injective execution, #292's linear base and stable sites. Not ES2022 as printed,
and no equivalence with ES2022's semantics is claimed. MLL without units.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar

open SourceStellar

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

variable {R₁ R₂ : RawConstellation signature} {S : Bool → Nat → Prop}

/-- **A principal solution of `δ` is one of the moved diagram**, when the equations have the same
solutions (`PresentedDiagram.LoosePortMap.SameSolutions`). -/
noncomputable def loosePrincipal {δ : PresentedDiagram R₁ S} (m : δ.LoosePortMap R₂ S)
    (hsol : m.SameSolutions) (u : (presentedDiagramOver δ).PrincipalProblemSolution) :
    (presentedDiagramOver m.diagram).PrincipalProblemSolution where
  substitution := u.substitution
  solves e := (hsol _ e).mpr (u.solves e)
  principal η hη := u.principal η fun e => (hsol η e).mp (hη e)

variable (h : RawConstellation.Truncation R₁ R₂ S)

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

/-- **The star of a class of the full constellation, with its plain rays dropped, is the star of the
class of the truncation**, up to variants. -/
theorem starKeep_contractedStar_classUp
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
    (hp : PlainDrop R₁ R₂) (c : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R₁) S) :
    RawStar.Variant (starKeep (fun t => ¬ PlainTerm t) (contractedStar hMGU (h.classUp c)))
      (contractedStar hMGU c) := by
  classical
  let δ := c.onRaw
  let u := classSolution hMGU c
  let uΔ := loosePrincipal (h.upMap δ) (h.upMap_sameSolutions δ) u
  let d₂ := h.classUp c
  let P₂ : d₂.Presentation := ⟨presentedDiagramOver (h.upMap δ).diagram,
    (h.classUp_class c δ c.onRaw_class).symm, uΔ⟩
  let P₁ : d₂.Presentation := ⟨presentedDiagramOver d₂.onRaw, d₂.onRaw_class, classSolution hMGU d₂⟩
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
    (h : RawConstellation.Truncation R₁ R₂ S) (hp : PlainDrop R₁ R₂) :
    (keepRays (fun t => ¬ PlainTerm t) (contracted hMGU R₂ S)).PresentationEquivalent
      (contracted hMGU R₁ S) := by
  unfold contracted
  rw [keepRays_ofFamily]
  exact ⟨RawConstellation.ofFamilyEquiv RayInjectiveCorrectSaturatedDiagram.natCode_injective
    RayInjectiveCorrectSaturatedDiagram.natCode_injective h.classBijection.symm fun d => by
      have := starKeep_contractedStar_classUp (h := h) hMGU hp (h.classDown d)
      rwa [h.classUp_classDown] at this⟩

/-- **The plain rays of a constellation, sorted last and dropped**: a `PlainDrop`. -/
theorem plainDrop_keepRays (R : RawConstellation signature) :
    PlainDrop (keepRays (fun t => ¬ PlainTerm t) R) (sortRays (fun t => ¬ PlainTerm t) R) where
  nonplain hx := (rayRef_keepRays hx).1
  plain {k p x} hx hnone := by
    cases hk : R k with
    | none =>
        rw [rayRef_of_eq_none (by unfold sortRays; rw [hk]; rfl)] at hx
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
  have h : RawConstellation.Truncation (keepRays (fun t => ¬ PlainTerm t) R)
      (sortRays (fun t => ¬ PlainTerm t) R) S :=
    truncation_keepRays not_selected_of_not_not_plain R
  have e₁ := keepRays_contracted_truncation hMGU h (plainDrop_keepRays R)
  obtain ⟨e₂⟩ := contracted_congr hMGU (B := S) ⟨sortRaysEquiv (fun t => ¬ PlainTerm t) R⟩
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
      have hf : freezeRay L x = x := freezeRay_of_not_selected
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
      ⟨freeze_presentationEquiv L e⟩ :
      (erasePlain (freeze L (erasePlain
          (contracted hMGU X (siteColours L))))).PresentationEquivalent
        (erasePlain (freeze L (contracted hMGU (erasePlain X) (siteColours L)))))
  rw [← erasePlain_freeze_erasePlain]
  exact ⟨e'⟩

end Freezing

/-! ## The equality that erases the plain rays, and its congruences -/

section Erased

open Classical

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
def ErasedEquivalent (Φ Φ' : RawConstellation signature) : Prop :=
  PlainSiteEquivalent (erasePlain Φ) (erasePlain Φ')

theorem ErasedEquivalent.refl (Φ : RawConstellation signature) : ErasedEquivalent Φ Φ :=
  PlainSiteEquivalent.refl _

theorem ErasedEquivalent.symm (h : ErasedEquivalent Φ Φ') : ErasedEquivalent Φ' Φ :=
  PlainSiteEquivalent.symm h

theorem ErasedEquivalent.trans (h : ErasedEquivalent Φ Φ') (h' : ErasedEquivalent Φ' Ψ) :
    ErasedEquivalent Φ Ψ :=
  PlainSiteEquivalent.trans h h'

theorem ErasedEquivalent.of_plainSite (h : PlainSiteEquivalent Φ Φ') : ErasedEquivalent Φ Φ' := by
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

theorem ErasedEquivalent.of_equivalent (h : Φ.PresentationEquivalent Φ') : ErasedEquivalent Φ Φ' :=
  ErasedEquivalent.of_plainSite (PlainSiteEquivalent.of_equivalent h)

theorem erasedEquivalent_erasePlain (Φ : RawConstellation signature) :
    ErasedEquivalent Φ (erasePlain Φ) := by
  show PlainSiteEquivalent _ _
  have e : erasePlain (erasePlain Φ) = erasePlain Φ := keepRays_idem _ Φ
  rw [e]
  exact PlainSiteEquivalent.refl _

/-- **`~E` is a congruence for the frozen contraction.** -/
theorem erasedEquivalent_frozenContraction
    (hMGU : ∀ n, ScopedEquation.SingleEquationMGUExists signature (Fin n))
    {L : StableSite → Prop} (h : ErasedEquivalent Φ Φ') :
    ErasedEquivalent (frozenContraction hMGU L Φ) (frozenContraction hMGU L Φ') := by
  have a : PlainSiteEquivalent (erasePlain (frozenContraction hMGU L Φ))
      (erasePlain (frozenContraction hMGU L (erasePlain Φ))) :=
    PlainSiteEquivalent.of_equivalent (erasePlain_frozenContraction hMGU L Φ)
  have b : PlainSiteEquivalent (erasePlain (frozenContraction hMGU L Φ'))
      (erasePlain (frozenContraction hMGU L (erasePlain Φ'))) :=
    PlainSiteEquivalent.of_equivalent (erasePlain_frozenContraction hMGU L Φ')
  have c : PlainSiteEquivalent (erasePlain (frozenContraction hMGU L (erasePlain Φ)))
      (erasePlain (frozenContraction hMGU L (erasePlain Φ'))) :=
    ErasedEquivalent.of_plainSite (PlainSiteEquivalent.frozenContraction hMGU h)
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
theorem erasedEquivalent_disjointUnion (h : ErasedEquivalent Φ Φ') (h' : ErasedEquivalent Ψ Ψ') :
    ErasedEquivalent (Φ.disjointUnion Ψ) (Φ'.disjointUnion Ψ') := by
  show PlainSiteEquivalent _ _
  rw [erasePlain_disjointUnion, erasePlain_disjointUnion]
  exact PlainSiteEquivalent.disjointUnion h h'

/-- **And for the frozen cut.** -/
theorem erasedEquivalent_frozenCut
    (hMGU : ∀ n, ScopedEquation.SingleEquationMGUExists signature (Fin n))
    {L : StableSite → Prop} (h : ErasedEquivalent Φ Φ') (h' : ErasedEquivalent Ψ Ψ') :
    ErasedEquivalent (frozenCut hMGU L Φ Ψ) (frozenCut hMGU L Φ' Ψ') :=
  erasedEquivalent_frozenContraction hMGU (erasedEquivalent_disjointUnion h h')

/-- **And for the wired cut** (the composition of P8): two frozen cuts. -/
theorem erasedEquivalent_wiredCut
    (hMGU : ∀ n, ScopedEquation.SingleEquationMGUExists signature (Fin n))
    {A : Formula} {w w' : SequentVertex} (h : ErasedEquivalent Φ Φ') (h' : ErasedEquivalent Ψ Ψ') :
    ErasedEquivalent (wiredCut hMGU A w w' Φ Ψ) (wiredCut hMGU A w w' Φ' Ψ') :=
  erasedEquivalent_frozenCut hMGU (erasedEquivalent_frozenCut hMGU h (ErasedEquivalent.refl _)) h'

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
theorem erasedEquivalent_relocate (ρ : SiteRelocation) (h : ErasedEquivalent Φ Φ') :
    ErasedEquivalent (ρ.relocate Φ) (ρ.relocate Φ') := by
  show PlainSiteEquivalent _ _
  have e : ∀ X : RawConstellation signature,
      erasePlain (ρ.relocate X) = ρ.relocate (erasePlain X) :=
    fun X => keepRays_mapRays_comm (fun t => not_congr (plainTerm_ray_iff ρ t)) X
  rw [e, e]
  exact PlainSiteEquivalent.relocate ρ h

end Erased

/-! ## Naming, composition, normalisation, contexts, and orthogonality -/

section Contexts

variable {Φ Φ' : RawConstellation signature}

theorem erasedEquivalent_named {Q : List (Formula × Nat)} (h : ErasedEquivalent Φ Φ') :
    ErasedEquivalent (named Q Φ) (named Q Φ') :=
  erasedEquivalent_relocate _ h

/-- **`~E` is a congruence for P8's composition on representatives**: the wired cut after naming. -/
theorem erasedEquivalent_repComp
    (hMGU : ∀ n, ScopedEquation.SingleEquationMGUExists signature (Fin n))
    {A : Formula} {Ψ₁ Ψ₂ Δ₁ Δ₂ : List Formula} {g g' f f' : RawConstellation signature}
    (hg : ErasedEquivalent g g') (hf : ErasedEquivalent f f') :
    ErasedEquivalent (repComp hMGU A Ψ₁ Ψ₂ Δ₁ Δ₂ g f) (repComp hMGU A Ψ₁ Ψ₂ Δ₁ Δ₂ g' f') :=
  erasedEquivalent_wiredCut hMGU (erasedEquivalent_named hf) (erasedEquivalent_named hg)

/-- **Orthogonality to any test, at any location, does not see what `~E` erases.** -/
theorem orthogonal_erasedEquivalent_iff (h : ErasedEquivalent Φ Φ') (L : StableSite → Prop)
    (T : RawConstellation signature) : Orthogonal L T Φ ↔ Orthogonal L T Φ' :=
  (orthogonal_erasePlain_iff L T Φ).trans
    ((PlainSiteEquivalent.orthogonal_iff h).trans (orthogonal_erasePlain_iff L T Φ').symm)

/-- **Membership of a placement does not either.** -/
theorem placed_erasedEquivalent_iff (h : ErasedEquivalent Φ Φ') (Θ : Placement) :
    placed Θ Φ ↔ placed Θ Φ' :=
  (placed_erasePlain_iff Θ Φ).trans
    ((PlainSiteEquivalent.placed_iff h).trans (placed_erasePlain_iff Θ Φ').symm)

/-- **`N` at an entry is such a composite**, and so is `N`: the normal form of an arrow, with its
plain rays erased, depends on the arrow with its plain rays erased. -/
theorem erasedEquivalent_normAt
    (hMGU : ∀ n, ScopedEquation.SingleEquationMGUExists signature (Fin n)) {n : Nat} {C : Formula}
    {w : SequentVertex} (h : ErasedEquivalent Φ Φ') :
    ErasedEquivalent (normAt hMGU n C w Φ)
      (normAt hMGU n C w Φ') :=
  erasedEquivalent_relocate _ (erasedEquivalent_wiredCut hMGU h (ErasedEquivalent.refl _))

theorem erasedEquivalent_normList
    (hMGU : ∀ n, ScopedEquation.SingleEquationMGUExists signature (Fin n)) {n : Nat}
    {Θ : Placement} (h : ErasedEquivalent Φ Φ') :
    ErasedEquivalent (normList hMGU n Θ Φ)
      (normList hMGU n Θ Φ') := by
  induction Θ generalizing Φ Φ' with
  | nil => exact h
  | cons c Θ ih => exact ih (erasedEquivalent_normAt hMGU h)

theorem erasedEquivalent_norm (hMGU : ∀ n, ScopedEquation.SingleEquationMGUExists signature (Fin n))
    {Θ : Placement} (h : ErasedEquivalent Φ Φ') :
    ErasedEquivalent (norm hMGU Θ Φ) (norm hMGU Θ Φ') :=
  erasedEquivalent_normList hMGU h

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

theorem erasedEquivalent_step (hMGU : ∀ n, ScopedEquation.SingleEquationMGUExists signature (Fin n))
    (s : ContextStep) (h : ErasedEquivalent Φ Φ') :
    ErasedEquivalent (s.apply hMGU Φ) (s.apply hMGU Φ') := by
  cases s with
  | cutLeft A w v g => exact erasedEquivalent_wiredCut hMGU h (ErasedEquivalent.refl g)
  | cutRight A w v g => exact erasedEquivalent_wiredCut hMGU (ErasedEquivalent.refl g) h
  | frozenLeft L g => exact erasedEquivalent_frozenCut hMGU h (ErasedEquivalent.refl g)
  | frozenRight L g => exact erasedEquivalent_frozenCut hMGU (ErasedEquivalent.refl g) h
  | relocate ρ => exact erasedEquivalent_relocate ρ h
  | unionLeft g => exact erasedEquivalent_disjointUnion (ErasedEquivalent.refl g) h
  | unionRight g => exact erasedEquivalent_disjointUnion h (ErasedEquivalent.refl g)

/-- **`~E` is a congruence for every context built from wired cuts, relocations and unions.** -/
theorem erasedEquivalent_context
    (hMGU : ∀ n, ScopedEquation.SingleEquationMGUExists signature (Fin n))
    (steps : List ContextStep) (h : ErasedEquivalent Φ Φ') :
    ErasedEquivalent (applyContext hMGU steps Φ) (applyContext hMGU steps Φ') := by
  induction steps generalizing Φ Φ' with
  | nil => exact h
  | cons s steps ih => exact ih (erasedEquivalent_step hMGU s h)

/-- **No context of this kind, tested by orthogonality, sees what `~E` erases**: for every context,
every location `L` and every test `T`, the two composites are orthogonal to `T` together. -/
theorem orthogonal_context_iff
    (hMGU : ∀ n, ScopedEquation.SingleEquationMGUExists signature (Fin n))
    (steps : List ContextStep) (h : ErasedEquivalent Φ Φ') (L : StableSite → Prop)
    (T : RawConstellation signature) :
    Orthogonal L T (applyContext hMGU steps Φ) ↔ Orthogonal L T (applyContext hMGU steps Φ') :=
  orthogonal_erasedEquivalent_iff (erasedEquivalent_context hMGU steps h) L T

end Contexts

end TranscendentalSyntax.MLL.LocalisedStellar
