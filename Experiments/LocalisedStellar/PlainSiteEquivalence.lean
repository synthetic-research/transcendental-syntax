import Experiments.LocalisedStellar.ContractionRelocation
import Experiments.LocalisedStellar.WiredCut
import TranscendentalSyntax.ContractionIteration

/-!
# The localised stellar model: equality up to the sites of plain rays

Two constellations are equivalent up to the sites of plain rays when they are equivalent
presentations with the site symbols at the heads of their plain rays forgotten, in the localised
stellar model ((V0) in #58, C3). The operations of the model respect this equivalence, and the model
does not see it: it is the equality of semantic composites that #58 adopted
(issuecomment-7130981762). Like the rest of the model, this is an experimental alternative in the
blueprint's sense (role X), not ES2022 as printed; (c) stays the established reconstruction in the
main library.

**What it defines and proves.**
- *Forgetting a site* (`forgetSite`). A plain site ray is a plain ray `ℓ(u)` with a site's symbol at
  its head, as freezing makes of a site ray `±ℓ(u)` (`PlainSiteRay`); it becomes `anySite(u)`,
  whatever the site `ℓ`. Every other ray is kept, the site rays among them. Two rays agree with
  their sites forgotten exactly when they are one ray, or `ℓ(u)` and `ℓ'(u)`, plain, for one payload
  `u` and two sites (`SameRayUpToSite`, `forgetSite_eq_iff`).
- *The equivalence* (`PlainSiteEquivalent`), which equivalent presentations have
  (`PlainSiteEquivalent.of_equivalent`). In words of rays:
  ```lean
  theorem plainSiteEquivalent_iff : PlainSiteEquivalent Φ Φ' ↔
      ∃ b : IndexBijection Φ.Occurrence Φ'.Occurrence, ∀ o : Φ.Occurrence,
        ∃ (π : IndexBijection (Fin (Φ.starAt o).1) (Fin (Φ'.starAt (b.forward o)).1))
          (ν : VariablePermutation), ∀ i : Fin (Φ.starAt o).1,
            SameRayUpToSite (Term.rename ν.forward ((Φ.starAt o).2 i))
              ((Φ'.starAt (b.forward o)).2 (π.forward i))
  ```
  So it keeps the stars, empty ones included, every site ray, the number of plain rays of a star,
  their payloads, and the variables that the rays of a star share.
- *Congruence* (`PlainSiteEquivalent.disjointUnion`, `.relocate`, `.freeze`; and under `hMGU`
  `.contracted`, for every selection, `.frozenContraction`, `.frozenCut`, `.wiredCut`,
  `.frozenExecution` and `.exWiredCut`). More generally a map of the rays that keeps the plain ones
  and commutes with renamings respects it (`.mapRays`).
- *The model does not see it* (`.universe_iff`, `.singleClass_iff`, `.orthogonal_iff`, `.neg_iff`,
  `.placed_iff`, `.interp_iff`): not the universe, the count of classes, orthogonality, nor
  membership of a negation, of a placement or of a formula. No `hMGU` is used.

**What is not claimed.** That the equivalence is complete, so that constellations that the model
cannot tell apart are equivalent, or that it is the coarsest with these properties. No quotient is
taken.

**The proof** (#58 issuecomment-7130762144). A plain ray has no partner, so a constellation
corresponds link for link to itself with its plain sites forgotten
(`linkCorrespondence_forgetSite`), for every selection. Forgetting commutes with renamings, and a
plain instance of a ray does not see, up to forgetting, whether its site was forgotten
(`forgetSite_subst`), so the naturality of the contraction applies (`contracted_mapRays`).

**Its contract here** (stated in full in `LocalisedStellar.Core`).
- Item 1 [H3]: the library's ray-injective execution, under `hMGU`, through its contraction, for any
  selection (item 3), in the congruence of what executes.
- Item 2 [H4]: the plain rays, which have no partner, and located rays.
- Item 4 [H3, H4] and item 5 [H3]: the universe and orthogonality, which do not see it.
- Items 6–8 [H1, H2] and item 9: the interpretation of formulas and of placements, likewise.
Item 10 enters only through the polarised wiring, in `.wiredCut` and `.exWiredCut`.

**Changes from the research proofs.** The statements are those of the probe.
`plainSiteEquivalent_iff` comes from `presentationEquivalent_mapRays_iff`. `.frozenExecution` and
`.exWiredCut` are new, and `.wiredCut` is for the staged wired cut of `LocalisedStellar.WiredCut`,
where the probe has it for the frozen contraction of the two members and the wiring.

**Scope.** The localised, restricted reconstruction of `LocalisedStellar.Core`: counting classes, on
the library's ray-injective execution, #292's linear base and stable sites. Not ES2022 as printed,
and no equivalence with ES2022's semantics is claimed.

**Not here.** What it is for: the cuts at other addresses (`LocalisedStellar.CutRelocation`,
`LocalisedStellar.AddressIndependence`). Statements of the research probe
`Probe/FrozenCutRelocation.lean` (its equivalence), of branch
`research/c3-v0-formula-associativity`, unchanged.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar

open SourceStellar

/-! ## Forgetting the site of a plain ray -/

section Forget

variable {t t' : Term signature}

theorem plainTerm_unaryApp {f : Nat} (ht : PlainTerm t) : PlainTerm (unaryApp f t) :=
  .app f _ fun _ => ht

theorem unaryApp_site_inj {ℓ ℓ' : StableSite} {u u' : Term signature}
    (h : unaryApp ℓ.colour u = unaryApp ℓ'.colour u') : ℓ = ℓ' ∧ u = u' := by
  unfold unaryApp at h
  injection h with hh ha
  injection hh with hc
  have hℓ := StableSite.colour_injective hc
  subst hℓ
  exact ⟨rfl, congrFun (eq_of_heq ha) ⟨0, arity_site ℓ⟩⟩

/-- **A term with a plain site symbol at its head** is the symbol over one term. -/
theorem app_site_eq_unaryApp (ℓ : StableSite)
    (args : Fin (Head.plain (σ := signature) ℓ.colour).arity → Term signature) :
    Term.app (.plain ℓ.colour) args = unaryApp ℓ.colour (args ⟨0, arity_site ℓ⟩) := by
  unfold unaryApp
  congr 1
  funext i
  congr 1
  apply Fin.ext
  have hi : i.val < signature.arity ℓ.colour := i.isLt
  rw [arity_of_colourable ℓ.colour_colourable] at hi
  show i.val = 0
  omega

/-- **A plain site ray**: the plain ray `ℓ(u)`, with a site's symbol at its head and a plain
payload, as freezing makes of a site ray `±ℓ(u)`. -/
def PlainSiteRay (t : Term signature) : Prop :=
  ∃ (ℓ : StableSite) (u : Term signature), PlainTerm u ∧ t = unaryApp ℓ.colour u

theorem PlainSiteRay.plainTerm (h : PlainSiteRay t) : PlainTerm t := by
  obtain ⟨ℓ, u, hu, rfl⟩ := h
  exact plainTerm_unaryApp hu

/-- **A renaming of variables reflects plain site rays.** -/
theorem PlainSiteRay.of_rename {π : Nat → Nat} (h : PlainSiteRay (Term.rename π t)) :
    PlainSiteRay t := by
  have hp : PlainTerm t := PlainTerm.of_subst (fun x => .var (π x)) t (by
    rw [← Term.rename_eq_subst]
    exact h.plainTerm)
  obtain ⟨ℓ, u, -, e⟩ := h
  cases hp with
  | var x => cases e
  | app f args ha =>
      injection e with hh
      injection hh with hf
      subst hf
      exact ⟨ℓ, _, ha _, app_site_eq_unaryApp ℓ args⟩

/-- The site whose symbol stands for every site, in a plain site ray whose site is forgotten. -/
abbrev anySite : StableSite := .address (0, [])

open Classical in
/-- **A ray, its site forgotten if it is a plain site ray**: the plain ray `ℓ(u)` becomes
`anySite(u)`, whatever the site `ℓ`; every other ray is kept, the site rays `±ℓ(u)` among them. -/
noncomputable def forgetSite (t : Term signature) : Term signature :=
  if h : PlainSiteRay t then unaryApp anySite.colour h.choose_spec.choose else t

theorem forgetSite_unaryApp (ℓ : StableSite) {u : Term signature} (hu : PlainTerm u) :
    forgetSite (unaryApp ℓ.colour u) = unaryApp anySite.colour u := by
  have h : PlainSiteRay (unaryApp ℓ.colour u) := ⟨ℓ, u, hu, rfl⟩
  unfold forgetSite
  rw [dite_eq_left h, ← (unaryApp_site_inj h.choose_spec.choose_spec.2).2]

theorem forgetSite_of_not (h : ¬ PlainSiteRay t) : forgetSite t = t :=
  dite_eq_right h

/-- **Only plain rays change.** -/
theorem forgetSite_of_not_plain (h : ¬ PlainTerm t) : forgetSite t = t :=
  forgetSite_of_not fun h' => h h'.plainTerm

/-- **A ray is plain exactly when it is plain with its site forgotten.** -/
theorem plainTerm_forgetSite_iff : PlainTerm (forgetSite t) ↔ PlainTerm t := by
  by_cases h : PlainSiteRay t
  · obtain ⟨ℓ, u, hu, rfl⟩ := h
    rw [forgetSite_unaryApp ℓ hu]
    exact iff_of_true (plainTerm_unaryApp hu) (plainTerm_unaryApp hu)
  · rw [forgetSite_of_not h]

/-- **Forgetting commutes with the renamings of variables.** -/
theorem rename_forgetSite (π : Nat → Nat) (t : Term signature) :
    Term.rename π (forgetSite t) = forgetSite (Term.rename π t) := by
  by_cases h : PlainSiteRay t
  · obtain ⟨ℓ, u, hu, rfl⟩ := h
    rw [forgetSite_unaryApp ℓ hu]
    exact (forgetSite_unaryApp ℓ (PlainTerm.rename π hu)).symm
  · rw [forgetSite_of_not h, forgetSite_of_not fun h' => h h'.of_rename]

/-- **A plain instance of a ray does not see**, up to forgetting, whether the ray's site was
forgotten. -/
theorem forgetSite_subst {α : Nat → Term signature} (hα : ∀ z, PlainTerm (α z))
    (t : Term signature) :
    forgetSite (Term.subst α (forgetSite t)) = forgetSite (Term.subst α t) := by
  by_cases h : PlainSiteRay t
  · obtain ⟨ℓ, u, hu, rfl⟩ := h
    rw [forgetSite_unaryApp ℓ hu]
    exact (forgetSite_unaryApp anySite (hu.subst_closed α hα)).trans
      (forgetSite_unaryApp ℓ (hu.subst_closed α hα)).symm
  · rw [forgetSite_of_not h]

/-- **A map of rays that keeps the plain rays does not see**, up to forgetting, whether a site was
forgotten. -/
theorem forgetSite_comp {F : Term signature → Term signature} (hF : ∀ t, PlainTerm t → F t = t)
    (t : Term signature) : forgetSite (F (forgetSite t)) = forgetSite (F t) := by
  by_cases h : PlainSiteRay t
  · obtain ⟨ℓ, u, hu, rfl⟩ := h
    rw [forgetSite_unaryApp ℓ hu, hF _ (plainTerm_unaryApp hu), hF _ (plainTerm_unaryApp hu),
      forgetSite_unaryApp anySite hu, forgetSite_unaryApp ℓ hu]
  · rw [forgetSite_of_not h]

/-- **One ray, up to the site of a plain ray**: the same ray, or `ℓ(u)` and `ℓ'(u)`, plain, for one
payload `u` and two sites. -/
def SameRayUpToSite (t t' : Term signature) : Prop :=
  t = t' ∨ ∃ (ℓ ℓ' : StableSite) (u : Term signature), PlainTerm u ∧ t = unaryApp ℓ.colour u ∧
    t' = unaryApp ℓ'.colour u

/-- **Two rays agree with their sites forgotten** exactly when they are one ray, up to the site of a
plain ray. -/
theorem forgetSite_eq_iff : forgetSite t = forgetSite t' ↔ SameRayUpToSite t t' := by
  constructor
  · intro h
    by_cases ht : PlainSiteRay t <;> by_cases ht' : PlainSiteRay t'
    · obtain ⟨ℓ, u, hu, rfl⟩ := ht
      obtain ⟨ℓ', u', hu', rfl⟩ := ht'
      rw [forgetSite_unaryApp ℓ hu, forgetSite_unaryApp ℓ' hu'] at h
      obtain ⟨-, rfl⟩ := unaryApp_site_inj h
      exact .inr ⟨ℓ, ℓ', u, hu, rfl, rfl⟩
    · obtain ⟨ℓ, u, hu, rfl⟩ := ht
      rw [forgetSite_unaryApp ℓ hu, forgetSite_of_not ht'] at h
      exact absurd ⟨anySite, u, hu, h.symm⟩ ht'
    · obtain ⟨ℓ', u', hu', rfl⟩ := ht'
      rw [forgetSite_unaryApp ℓ' hu', forgetSite_of_not ht] at h
      exact absurd ⟨anySite, u', hu', h⟩ ht
    · rw [forgetSite_of_not ht, forgetSite_of_not ht'] at h
      exact .inl h
  · rintro (rfl | ⟨ℓ, ℓ', u, hu, rfl, rfl⟩)
    · rfl
    · rw [forgetSite_unaryApp ℓ hu, forgetSite_unaryApp ℓ' hu]

end Forget

/-! ## Equivalence up to the sites of plain rays -/

section Equivalent

variable {Φ Φ' Φ'' Ψ Ψ' : RawConstellation signature}

/-- **Two constellations are equivalent up to the sites of plain rays** when, with the sites of
their plain site rays forgotten, they are equivalent presentations: star by star, a bijection of the
rays and one permutation of the variables, under which corresponding rays are one ray, or `ℓ(u)` and
`ℓ'(u)`, plain, for one payload `u` (`plainSiteEquivalent_iff`). -/
def PlainSiteEquivalent (Φ Φ' : RawConstellation signature) : Prop :=
  (Φ.mapRays forgetSite).PresentationEquivalent (Φ'.mapRays forgetSite)

/-- **The equivalence, star by star.** -/
theorem plainSiteEquivalent_iff : PlainSiteEquivalent Φ Φ' ↔
    ∃ b : IndexBijection Φ.Occurrence Φ'.Occurrence, ∀ o : Φ.Occurrence,
      ∃ (π : IndexBijection (Fin (Φ.starAt o).1) (Fin (Φ'.starAt (b.forward o)).1))
        (ν : VariablePermutation), ∀ i : Fin (Φ.starAt o).1,
          SameRayUpToSite (Term.rename ν.forward ((Φ.starAt o).2 i))
            ((Φ'.starAt (b.forward o)).2 (π.forward i)) := by
  refine presentationEquivalent_mapRays_iff.trans (exists_congr fun b => forall_congr' fun o =>
    exists_congr fun π => exists_congr fun ν => forall_congr' fun i => ?_)
  rw [← forgetSite_eq_iff, ← rename_forgetSite]
  exact Iff.rfl

namespace PlainSiteEquivalent

theorem refl (Φ : RawConstellation signature) : PlainSiteEquivalent Φ Φ :=
  ⟨RawConstellation.PresentationEquiv.refl _⟩

theorem symm (h : PlainSiteEquivalent Φ Φ') : PlainSiteEquivalent Φ' Φ :=
  let ⟨e⟩ := h; ⟨e.symm⟩

theorem trans (h : PlainSiteEquivalent Φ Φ') (h' : PlainSiteEquivalent Φ' Φ'') :
    PlainSiteEquivalent Φ Φ'' :=
  let ⟨e⟩ := h; let ⟨e'⟩ := h'; ⟨e.trans e'⟩

/-- **Equivalent presentations are equivalent up to the sites of plain rays.** -/
theorem of_equivalent (h : Φ.PresentationEquivalent Φ') : PlainSiteEquivalent Φ Φ' :=
  presentationEquivalent_mapRays (fun π => rename_forgetSite π.forward) h

/-- **A union of equivalent constellations is equivalent.** -/
theorem disjointUnion (h : PlainSiteEquivalent Φ Φ') (h' : PlainSiteEquivalent Ψ Ψ') :
    PlainSiteEquivalent (Φ.disjointUnion Ψ) (Φ'.disjointUnion Ψ') := by
  obtain ⟨e⟩ := h
  obtain ⟨e'⟩ := h'
  unfold PlainSiteEquivalent
  rw [RawConstellation.mapRays_disjointUnion, RawConstellation.mapRays_disjointUnion]
  exact ⟨e.disjointUnion e'⟩

/-- **A map of the rays that keeps the plain ones and commutes with renamings respects the
equivalence.** -/
theorem mapRays {F : Term signature → Term signature} (hF : ∀ t, PlainTerm t → F t = t)
    (hr : ∀ (π : VariablePermutation) t, Term.rename π.forward (F t) = F (Term.rename π.forward t))
    (h : PlainSiteEquivalent Φ Φ') : PlainSiteEquivalent (Φ.mapRays F) (Φ'.mapRays F) := by
  have key : ∀ X : RawConstellation signature, (X.mapRays F).mapRays forgetSite =
      (X.mapRays forgetSite).mapRays fun t => forgetSite (F t) := fun X => by
    rw [SiteRelocation.mapRays_mapRays, SiteRelocation.mapRays_mapRays]
    exact RawConstellation.mapRays_congr fun r => (forgetSite_comp hF r.value).symm
  unfold PlainSiteEquivalent
  rw [key, key]
  exact presentationEquivalent_mapRays (fun π t => by rw [rename_forgetSite, hr]) h

/-- **Relocation respects the equivalence.** -/
theorem relocate (ρ : SiteRelocation) (h : PlainSiteEquivalent Φ Φ') :
    PlainSiteEquivalent (ρ.relocate Φ) (ρ.relocate Φ') :=
  h.mapRays (fun _ ht => ρ.ray_plain ht) fun π => rename_relocateRay π.forward

/-- **Freezing respects the equivalence.** -/
theorem freeze (L : StableSite → Prop) (h : PlainSiteEquivalent Φ Φ') :
    PlainSiteEquivalent (freeze L Φ) (freeze L Φ') :=
  h.mapRays (fun _ ht => freezeRay_of_not_selected (PlainTerm.not_hasSelectedColour ht))
    fun π => rename_freezeRay L π.forward

end PlainSiteEquivalent

/-- **A constellation corresponds link for link to itself with its plain sites forgotten**, for
every selection: a plain ray has no partner. -/
theorem linkCorrespondence_forgetSite (S : Bool → Nat → Prop) (Φ : RawConstellation signature) :
    Φ.LinkCorrespondence (Φ.mapRays forgetSite) S S where
  shape := RawConstellation.mapRays_shape _ _
  dual_iff r s r' s' hr hs := by
    rw [RawConstellation.mapRays_value r' r hr.symm, RawConstellation.mapRays_value s' s hs.symm]
    by_cases h : PlainTerm r.value
    · exact iff_of_false (not_dual_plain_left h)
        (not_dual_plain_left (plainTerm_forgetSite_iff.mpr h))
    · by_cases h' : PlainTerm s.value
      · exact iff_of_false (not_dual_plain_right h')
          (not_dual_plain_right (plainTerm_forgetSite_iff.mpr h'))
      · rw [forgetSite_of_not_plain h, forgetSite_of_not_plain h']
  solutions r s r' s' hr hs hd := by
    rw [RawConstellation.mapRays_value r' r hr.symm, RawConstellation.mapRays_value s' s hs.symm,
      forgetSite_of_not_plain fun h => not_dual_plain_left h hd,
      forgetSite_of_not_plain fun h => not_dual_plain_right h hd]
    exact SameLinkSolutions.of_underlying rfl rfl

/-! ## The operations respect the equivalence -/

namespace PlainSiteEquivalent

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {L : StableSite → Prop} {A : Formula} {w w' : SequentVertex}

include hMGU in
/-- **The contraction respects the equivalence**, for every selection. -/
theorem contracted {B : Bool → Nat → Prop} (h : PlainSiteEquivalent Φ Φ') :
    PlainSiteEquivalent (contracted hMGU Φ B) (contracted hMGU Φ' B) := by
  have key : ∀ X, PlainSiteEquivalent (LocalisedStellar.contracted hMGU (X.mapRays forgetSite) B)
      (LocalisedStellar.contracted hMGU X B) := fun X =>
    contracted_mapRays hMGU (linkCorrespondence_forgetSite B X)
      (fun π => rename_forgetSite π.forward) fun _ hα t => forgetSite_subst hα t
  exact ((key Φ).symm.trans (of_equivalent (contracted_congr hMGU h))).trans (key Φ')

include hMGU in
/-- **So does the frozen contraction.** -/
theorem frozenContraction (h : PlainSiteEquivalent Φ Φ') :
    PlainSiteEquivalent (frozenContraction hMGU L Φ) (frozenContraction hMGU L Φ') :=
  (h.contracted hMGU).freeze L

include hMGU in
/-- **And the frozen cut**, in both arguments. -/
theorem frozenCut (h : PlainSiteEquivalent Φ Φ') (h' : PlainSiteEquivalent Ψ Ψ') :
    PlainSiteEquivalent (frozenCut hMGU L Φ Ψ) (frozenCut hMGU L Φ' Ψ') :=
  (h.disjointUnion h').frozenContraction hMGU

include hMGU in
/-- **And the wired cut**, in both arguments. -/
theorem wiredCut (h : PlainSiteEquivalent Φ Φ') (h' : PlainSiteEquivalent Ψ Ψ') :
    PlainSiteEquivalent (wiredCut hMGU A w w' Φ Ψ) (wiredCut hMGU A w w' Φ' Ψ') :=
  (h.frozenCut hMGU (refl _)).frozenCut hMGU h'

include hMGU in
/-- **And the frozen execution.** -/
theorem frozenExecution (h : PlainSiteEquivalent Φ Φ') :
    PlainSiteEquivalent (frozenExecution hMGU L Φ) (frozenExecution hMGU L Φ') := by
  have e : ∀ X, PlainSiteEquivalent (rayInjectiveExecutionRaw hMGU X selectStable)
      (LocalisedStellar.contracted hMGU X selectStable) :=
    fun _ => of_equivalent (execution_equiv_contracted hMGU)
  exact ((e Φ).trans ((h.contracted hMGU).trans (e Φ').symm)).freeze L

include hMGU in
/-- **And the executed wired cut**, in both arguments. -/
theorem exWiredCut (h : PlainSiteEquivalent Φ Φ') (h' : PlainSiteEquivalent Ψ Ψ') :
    PlainSiteEquivalent (exWiredCut hMGU A w w' Φ Ψ) (exWiredCut hMGU A w w' Φ' Ψ') :=
  ((h.disjointUnion (refl _)).disjointUnion h').frozenExecution hMGU

end PlainSiteEquivalent

end Equivalent

/-! ## The model does not see the sites of plain rays -/

section Invisible

variable {L : StableSite → Prop} {Φ Φ' T : RawConstellation signature}

theorem located_forgetSite_iff : Located L (Φ.mapRays forgetSite) ↔ Located L Φ := by
  have key : ∀ t : Term signature, LocatedRay L (forgetSite t) ↔ LocatedRay L t := fun t => by
    by_cases h : PlainTerm t
    · exact iff_of_true (.inr (plainTerm_forgetSite_iff.mpr h)) (.inr h)
    · rw [forgetSite_of_not_plain h]
  constructor
  · intro h k p x hx
    exact (key x).mp (h k p (forgetSite x) (by rw [RawConstellation.rayRef_mapRays, hx]; rfl))
  · intro h k p x hx
    rw [RawConstellation.rayRef_mapRays] at hx
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp hx
    exact (key y).mpr (h k p y hy)

/-- **The universe does not see the plain sites forgotten.** -/
theorem universe_forgetSite_iff : Universe L (Φ.mapRays forgetSite) ↔ Universe L Φ := by
  have lc := linkCorrespondence_forgetSite selectStable Φ
  refine and_congr ⟨fun ⟨⟨N, hN⟩, hone, hf⟩ => ⟨⟨N, SiteRelocation.supportBelow_mapRays_iff.mp hN⟩,
      lc.symm.atMostOnePartner hone, lc.symm.finiteClasses hf⟩,
    fun ⟨⟨N, hN⟩, hone, hf⟩ => ⟨⟨N, SiteRelocation.supportBelow_mapRays_iff.mpr hN⟩,
      lc.atMostOnePartner hone, lc.finiteClasses hf⟩⟩ located_forgetSite_iff

namespace PlainSiteEquivalent

/-- **The universe does not see the sites of plain rays.** -/
theorem universe_iff (h : PlainSiteEquivalent Φ Φ') : Universe L Φ ↔ Universe L Φ' := by
  obtain ⟨e⟩ := h
  rw [← universe_forgetSite_iff, ← universe_forgetSite_iff (Φ := Φ')]
  exact ⟨fun h => h.of_equiv (fun _ h => h) e, fun h => h.of_equiv (fun _ h => h) e.symm⟩

/-- **Nor does the count of classes.** -/
theorem singleClass_iff (h : PlainSiteEquivalent Φ Φ') :
    Φ.SingleClass selectStable ↔ Φ'.SingleClass selectStable := by
  obtain ⟨e⟩ := h
  have lc := fun X => linkCorrespondence_forgetSite selectStable X
  exact ⟨fun hs => (lc Φ').symm.singleClass (.of_presentationEquiv e ((lc Φ).singleClass hs)),
    fun hs => (lc Φ).symm.singleClass (.of_presentationEquiv e.symm ((lc Φ').singleClass hs))⟩

/-- **Nor does orthogonality.** -/
theorem orthogonal_iff (h : PlainSiteEquivalent Φ Φ') : Orthogonal L T Φ ↔ Orthogonal L T Φ' :=
  have hu := (PlainSiteEquivalent.refl T).disjointUnion h
  and_congr hu.universe_iff hu.singleClass_iff

/-- **Nor does membership of a negation.** -/
theorem neg_iff (h : PlainSiteEquivalent Φ Φ') {A : PreBehaviour signature} :
    neg L A Φ ↔ neg L A Φ' :=
  and_congr h.universe_iff (forall_congr' fun _ => imp_congr_right fun _ => h.orthogonal_iff)

/-- **Nor does membership of the interpretation of a placement.** -/
theorem placed_iff (h : PlainSiteEquivalent Φ Φ') {Θ : Placement} : placed Θ Φ ↔ placed Θ Φ' :=
  h.neg_iff

/-- **Nor does membership of the interpretation of a formula.** -/
theorem interp_iff (h : PlainSiteEquivalent Φ Φ') {C : Formula} {w : SequentVertex} :
    interp C w Φ ↔ interp C w Φ' := by
  rw [← neg_neg_interp C w]
  exact h.neg_iff

end PlainSiteEquivalent

end Invisible

end TranscendentalSyntax.MLL.LocalisedStellar
