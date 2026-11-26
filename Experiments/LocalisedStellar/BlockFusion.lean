import Experiments.LocalisedStellar.SignTestedCut

/-!
# The localised stellar model: the wired cut of two members fuses their blocks

A relational description of the executed composite: what the stars of a wired cut are, read off
the frozen contraction that the cut performs. Nothing here builds a composite without execution.

**The setting.** `R` is a solvable forest for a selection `B` of stable colours (`SolvableForest`).
Every ray of `R` is a site ray with a variable for payload (`SiteVariableRays`); the cut's wires
are (`siteVariableRays_wiring`), and so are the stars of G-nets (`LocalisedStellar.GNetFusion`).
Two variables of stars are **linked** when rays with them for payloads are partners
(`VariableLink`). **Merged** is the equivalence that a relation generates (`Merged`). These
definitions are static.

**The principal substitutions merge exactly the linked variables.**
- Each sends a variable to a variable (`principalSubst_var`): the constant solution factors through
  it.
- In one component, two variables have one image exactly when they are merged
  (`principalSubst_eq_iff_merged`). The links force one image (`principalSubst_eq_of_merged`, from
  `principalSubst_solves`). Conversely, the solution that separates one merged class from the
  others factors through the principal one (`exists_factor_principalSubst`).

**The star of a component** (`contracted_star_rays`): the star of the contraction
`contracted hMGU R B` at a component has one ray for each ray of the component with no partner for
`B`, each once, and that ray is the component's ray under the class's principal solution at its
star (`vertexSubst`).

**The wired cut of two members is one contraction** (`wiredCut_contraction`). Let `X` have `A` at
`w` and `Y` have `A^⊥` at `w'`, all apart. The union of `X`, the cut's wires and `Y` (`cutUnion`)
is a solvable forest for the colours of the interface (`cutSites`), and the wired cut is a
presentation of its frozen contraction there (`two_cuts_oneClassTree`, `two_cuts_coherent`).

**The stars of the composite are the fused blocks** (`wiredCut_fusedBlocks`), up to presentation:
- **one star per component** of the union (`contracted_one_star_per_component`). The components are
  the trees of blocks joined through the wires, which are the atomic cuts left by the
  multiplicative steps;
- **its rays**: one for each ray of its blocks outside the interface, with its sign and site, its
  variable replaced by the principal one (`frozenContraction_free_ray`). Every ray of the star is
  the frozen image of a ray of the component with no partner (`frozenContraction_ray_origin`);
- **its variables are merged exactly along the cut links** (`principalSubst_var`,
  `principalSubst_eq_iff_merged`).

That every ray at the interface has a partner, when both members are G-nets, is
`LocalisedStellar.GNetFusion`'s coverage.

`hMGU` is an argument from the principal substitutions on: every statement about them, the
contraction or the wired cut. It is the first explicit argument. `contracted_star_rays` takes it
for any signature.

In the localised stellar model ((V0) in #58, C3). Like the rest of the model, this is an
experimental alternative in the blueprint's sense (role X), not ES2022 as printed; (c) stays the
established reconstruction in the main library.

**The proof** (#58 issuecomment-7161472947). The wired cut is the frozen contraction of the union
by the model's two-cut theorems; that contraction has one star per component, with the free rays
of the component under the principal solution; and a solution constant on a class of merged
variables factors through the principal one.

**Its contract here** (stated in full in `LocalisedStellar.Core`): that of
`LocalisedStellar.ForestContraction`, `LocalisedStellar.SignTestedCut`, `LocalisedStellar.WiredCut`,
`LocalisedStellar.TwoCuts` and `LocalisedStellar.TwoCutTrees`, through their theorems.

**Changes from the research proofs.** The statements and proofs of the probe
`Probe/PolycategoryFusedBlocks.lean`, of branch `research/c3-v0-multiplicative` at d10a4f5, but for
`siteVarRays_gStar`, which no promoted result uses, and `contracted_star_rays` of the probe
`Probe/TreeExecutionStructure.lean` (the same branch), which the earlier packages did not port.
They are unchanged but for these:
- the names: `SiteVarRays` and `VarLink` are `SiteVariableRays` and `VariableLink` (and so in the
  names of their lemmas), and `theta_eq_of_merged`, `theta_var` and `theta_eq_iff_merged` are
  `principalSubst_eq_of_merged`, `principalSubst_var` and `principalSubst_eq_iff_merged`; the
  probes' names for the contraction are the library's (`principalSubst` for `theta`, `forestClass`
  for `classOf`, `freeRayRef` for `portRef`, `freePortCount` for `freeCount`, and the others of the
  rename map), and `three_members_oneClassTree` is `main`'s `two_cuts_oneClassTree`;
- the argument order of `principalSubst`: the probes' `theta` takes `hMGU` before the forest's
  implicit arguments, `main`'s `principalSubst` after them, so the statements that mention it
  (`principalSubst_eq_of_merged`, `principalSubst_var`, `principalSubst_eq_iff_merged`,
  `frozenContraction_free_ray`, `frozenContraction_ray_origin`, `wiredCut_fusedBlocks`) are the
  probe's with the arguments of `principalSubst` in `main`'s order;
- the statements of `contracted_star_rays` are those of the probe in the model's namespace;
- one docstring no longer names a research task; eleven lines are rewrapped.

**Scope.** The localised, restricted reconstruction of `LocalisedStellar.Core`: counting classes,
on the library's ray-injective execution, #292's linear base and stable sites. Not ES2022 as
printed, and no equivalence with ES2022's semantics is claimed. MLL without units. The stars of the
composite are described up to presentation, and relationally: through the executed contraction.
Not stated here: a fusion of blocks built without execution, and the identification with Shulman's
composition on hom-sets.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar

open SourceStellar

/-! ## Site rays with variables, and the links between their variables -/

section Links

/-- **Every ray is a site ray with a variable for payload.** -/
def SiteVariableRays (R : RawConstellation signature) : Prop :=
  ∀ {k p : Nat} {x : Term signature}, R.rayRef k p = some x → ∃ b ℓ z, x = siteRay b ℓ (.var z)

/-- **Two variables of stars are linked**: rays with them for payloads, in their stars, are
partners. -/
def VariableLink (R : RawConstellation signature) (B : Bool → Nat → Prop) (a c : Nat × Nat) :
    Prop :=
  ∃ (p q : Nat) (b b' : Bool) (ℓ ℓ' : StableSite),
    R.rayRef a.1 p = some (siteRay b ℓ (.var a.2)) ∧
      R.rayRef c.1 q = some (siteRay b' ℓ' (.var c.2)) ∧
        Dual B (siteRay b ℓ (.var a.2)) (siteRay b' ℓ' (.var c.2))

/-- **The equivalence that a relation generates.** -/
inductive Merged (r : Nat × Nat → Nat × Nat → Prop) : Nat × Nat → Nat × Nat → Prop
  | rel {a c : Nat × Nat} : r a c → Merged r a c
  | refl (a : Nat × Nat) : Merged r a a
  | symm {a c : Nat × Nat} : Merged r a c → Merged r c a
  | trans {a c e : Nat × Nat} : Merged r a c → Merged r c e → Merged r a e

variable {X Y : RawConstellation signature}

theorem siteVariableRays_disjointUnion (h₁ : SiteVariableRays X) (h₂ : SiteVariableRays Y) :
    SiteVariableRays (X.disjointUnion Y) := by
  intro k p x hx
  rw [RawConstellation.rayRef_disjointUnion] at hx
  split at hx
  · exact h₁ hx
  · exact h₂ hx

/-- **The cut's wires are site rays with a variable**, `X`. -/
theorem siteVariableRays_wiring (A : Formula) (w w' : SequentVertex) :
    SiteVariableRays (wiring A w w') := by
  intro k p x hx
  obtain ⟨π, -, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ := rayRef_wiring.mp hx
  · exact ⟨_, _, 0, rfl⟩
  · exact ⟨_, _, 0, rfl⟩

/-- **The equation of a link** between site rays with variables for payloads: the images of the two
variables agree. -/
theorem subst_link {θ θ' : Nat → Term signature} {b b' : Bool} {ℓ ℓ' : StableSite} {z z' : Nat}
    (h : Term.subst θ (Term.underlying (siteRay b ℓ (.var z))) =
      Term.subst θ' (Term.underlying (siteRay b' ℓ' (.var z')))) : θ z = θ' z' := by
  rw [subst_underlying_siteRay θ b ℓ (.var z), subst_underlying_siteRay θ' b' ℓ' (.var z')] at h
  injection h with hh ha
  injection hh with hc
  have hℓ := StableSite.colour_injective hc
  subst hℓ
  exact congrFun (eq_of_heq ha) ⟨0, arity_site ℓ⟩

/-- **Two partners are at one site**, for a selection of stable colours. -/
theorem site_eq_of_dual {B : Bool → Nat → Prop} (hB : ∀ p f, B p f → selectStable p f)
    {b b' : Bool} {ℓ ℓ' : StableSite} {z z' : Nat}
    (hd : Dual B (siteRay b ℓ (.var z)) (siteRay b' ℓ' (.var z'))) : ℓ = ℓ' :=
  ((dual_siteRay_iff (.var z) (.var z')).mp ⟨hd.1.mono hB, hd.2.1.mono hB, hd.2.2⟩).2.1

end Links

/-! ## The principal substitutions merge exactly the linked variables -/

section Theta

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {R : RawConstellation signature} {B : Bool → Nat → Prop} {N : Nat} (H : SolvableForest R B N)

/-- **The links force the merged variables to one image.** -/
theorem principalSubst_eq_of_merged {a c : Nat × Nat} (h : Merged (VariableLink R B) a c) :
    principalSubst hMGU H a.1 a.2 = principalSubst hMGU H c.1 c.2 := by
  induction h with
  | rel h =>
      obtain ⟨p, q, b, b', ℓ, ℓ', ha, hc, hd⟩ := h
      exact subst_link (principalSubst_solves hMGU H (a := (_, p)) (b := (_, q)) ha hc hd)
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'

/-- A substitution family constant on the classes of a relation solves the links, when every ray is
a site ray with a variable and the selection is of stable colours. -/
theorem linksSolved_of_constant (hR : SiteVariableRays R) (hB : ∀ p f, B p f → selectStable p f)
    {κ : Nat → Nat → Term signature}
    (hκ : ∀ a c : Nat × Nat, VariableLink R B a c → κ a.1 a.2 = κ c.1 c.2) :
    R.LinksSolvedBySubstitutions B κ :=
  linksSolvedBySubstitutions_of_refs fun a c v v' ha hc hd => by
    obtain ⟨b, ℓ, z, rfl⟩ := hR ha
    obtain ⟨b', ℓ', z', rfl⟩ := hR hc
    have hl : VariableLink R B (a.1, z) (c.1, z') := ⟨a.2, c.2, b, b', ℓ, ℓ', ha, hc, hd⟩
    obtain rfl := site_eq_of_dual hB hd
    rw [subst_underlying_siteRay _ b ℓ (.var z), subst_underlying_siteRay _ b' ℓ (.var z')]
    show Term.app _ (fun _ => κ a.1 z) = Term.app _ (fun _ => κ c.1 z')
    rw [hκ _ _ hl]

/-- **The principal substitutions send variables to variables**: the constant solution factors
through them. -/
theorem principalSubst_var (hR : SiteVariableRays R) (hB : ∀ p f, B p f → selectStable p f)
    (o : R.Occurrence) (z : Nat) : ∃ y, principalSubst hMGU H o.val z = .var y := by
  obtain ⟨τ, hτ⟩ := exists_factor_principalSubst hMGU H
    (linksSolved_of_constant hR hB (κ := fun _ _ => .var 0) fun _ _ _ => rfl) o
  have h := hτ o rfl z
  cases ht : principalSubst hMGU H o.val z with
  | var y => exact ⟨y, rfl⟩
  | app f args =>
      rw [ht] at h
      cases h

/-- **In one component, two variables have one image exactly when they are merged.** -/
theorem principalSubst_eq_iff_merged (hR : SiteVariableRays R)
    (hB : ∀ p f, B p f → selectStable p f) {o o' : R.Occurrence} (hr : R.LinkReach B o.val o'.val)
    (u u' : Nat) :
    principalSubst hMGU H o.val u = principalSubst hMGU H o'.val u' ↔
      Merged (VariableLink R B) (o.val, u) (o'.val, u') := by
  refine ⟨fun he => ?_, fun h => principalSubst_eq_of_merged hMGU H h⟩
  classical
  refine Classical.byContradiction fun hn => ?_
  let κ : Nat → Nat → Term signature := fun k z =>
    if Merged (VariableLink R B) (o.val, u) (k, z) then .var 0 else .var 1
  have hκ : ∀ a c : Nat × Nat, VariableLink R B a c → κ a.1 a.2 = κ c.1 c.2 := fun a c hl => by
    by_cases h₁ : Merged (VariableLink R B) (o.val, u) (a.1, a.2)
    · simp only [κ, h₁, h₁.trans (.rel hl), ↓reduceIte]
    · have h₂ : ¬ Merged (VariableLink R B) (o.val, u) (c.1, c.2) := fun h₂ =>
        h₁ (h₂.trans (.symm (.rel hl)))
      simp only [κ, h₁, h₂, ↓reduceIte]
  obtain ⟨τ, hτ⟩ := exists_factor_principalSubst hMGU H (linksSolved_of_constant hR hB hκ) o
  have h₁ := hτ o rfl u
  have h₂ := hτ o' ((forestClass_eq_iff H o o').mpr hr).symm u'
  rw [he, h₂] at h₁
  simp only [κ, Merged.refl, hn, ↓reduceIte] at h₁
  cases h₁

end Theta

/-! ## The star of a component -/

section Component

variable {σ : Signature} {R : RawConstellation σ} {B : Bool → Nat → Prop} {N : Nat}
  (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n)) (H : SolvableForest R B N)

/-- **The star of a component in the contraction** `contracted hMGU R B`. For the class `d` of
`o`'s component:
- its rays are its free ports, the `q`-th the ray of `R` at `freeRayRef d q` under the class's
  principal solution at that ray's star (and nothing beyond them);
- each free port's ray is a ray of the component with no partner for `B`;
- every ray of the component with no partner is at exactly one free port. -/
theorem contracted_star_rays (o : R.Occurrence) :
    (∀ q : Fin (freePortCount (forestClass H o)),
      (contracted hMGU R B).rayRef (forestClass H o).val.val.natCode q.val =
        (R.rayRef (freeRayRef (forestClass H o) q).1 (freeRayRef (forestClass H o) q).2).map
          (Term.subst
            (vertexSubst hMGU (forestClass H o) (freePortAt (forestClass H o) q).val.vertex))) ∧
    (∀ p, freePortCount (forestClass H o) ≤ p →
      (contracted hMGU R B).rayRef (forestClass H o).val.val.natCode p = none) ∧
    (∀ q : Fin (freePortCount (forestClass H o)),
      R.LinkReach B o.val (freeRayRef (forestClass H o) q).1 ∧
      ∀ (b : Nat × Nat) (x y : Term σ),
        R.rayRef (freeRayRef (forestClass H o) q).1 (freeRayRef (forestClass H o) q).2 = some x →
        R.rayRef b.1 b.2 = some y → ¬ Dual B x y) ∧
    (∀ (a : Nat × Nat) (x : Term σ), R.rayRef a.1 a.2 = some x → R.LinkReach B o.val a.1 →
      (∀ (b : Nat × Nat) (y : Term σ), R.rayRef b.1 b.2 = some y → ¬ Dual B x y) →
      ∃ q, freeRayRef (forestClass H o) q = a ∧
        ∀ q', freeRayRef (forestClass H o) q' = a → q' = q) := by
  refine ⟨fun q => ?_, fun p hp => ?_, fun q => ⟨?_, fun b x y hx hy => ?_⟩, ?_⟩
  · rw [rayRef_freeRayRef]
    exact (contracted_rayRef_iff hMGU).mpr ⟨_, q, rfl, rfl, rfl⟩
  · cases h : (contracted hMGU R B).rayRef (forestClass H o).val.val.natCode p with
    | none => rfl
    | some y =>
        obtain ⟨d, q, hd, hq, -⟩ := (contracted_rayRef_iff hMGU).mp h
        have := RayInjectiveCorrectSaturatedDiagram.natCode_injective hd
        subst this
        omega
  · obtain ⟨v, hv⟩ : ∃ v, (forestClass H o).onRaw.presentation.map.vertex v = o.val :=
      (forestClass_hasVertexAt H o).of_class (presentedDiagramOver (forestClass H o).onRaw)
        (forestClass H o).onRaw_class
    have := linkReach_of_onRaw_vertices H.support (forestClass H o) v
      (freePortAt (forestClass H o) q).val.vertex
    rwa [hv] at this
  · exact not_dual_freeRayRef _ q hx hy
  · intro a x hx hreach hno
    have hcl : forestClass H o = forestClass H ⟨a.1, RawConstellation.isSome_of_rayRef hx⟩ :=
      (forestClass_eq_iff H o ⟨a.1, RawConstellation.isSome_of_rayRef hx⟩).mpr hreach
    have hv : (forestClass H o).HasVertexAt a.1 := by
      rw [hcl]
      exact forestClass_hasVertexAt H _
    obtain ⟨q, hq⟩ := exists_freeRayRef_of_hasVertexAt H hx hv hno
    exact ⟨q, hq, fun q' hq' => Fin.ext (freeRayRef_inj H (hq'.trans hq.symm)).2⟩

end Component

/-! ## The stars of a frozen contraction -/

section Frozen

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {R : RawConstellation signature} {L : StableSite → Prop} {N : Nat}
  (H : SolvableForest R (siteColours L) N)

/-- **A ray outside the interface has no partner.** -/
theorem not_dual_of_not_mem {b : Bool} {ℓ : StableSite} {z : Nat} (hℓ : ¬ L ℓ)
    (y : Term signature) : ¬ Dual (siteColours L) (siteRay b ℓ (.var z)) y :=
  fun hd => hℓ ((hasSelectedColour_siteRay_iff (.var z)).mp hd.1)

/-- **A ray of `R` outside the interface is a ray of the frozen contraction**, in the star of its
component, with its sign and site, and its variable replaced by the principal one. -/
theorem frozenContraction_free_ray {a : Nat × Nat} {b : Bool} {ℓ : StableSite} {z : Nat}
    (hx : R.rayRef a.1 a.2 = some (siteRay b ℓ (.var z))) (hℓ : ¬ L ℓ) :
    ∃ p, (frozenContraction hMGU L R).rayRef
        (forestClass H ⟨a.1, RawConstellation.isSome_of_rayRef hx⟩).val.val.natCode p =
      some (siteRay b ℓ (principalSubst hMGU H a.1 z)) := by
  obtain ⟨d, q, -, rfl, hq⟩ := contracted_rayRef_of_free hMGU H hx
    fun _ y _ hd => not_dual_of_not_mem hℓ y hd
  refine ⟨q.val, ?_⟩
  rw [frozenContraction_rayRef hMGU, hq]
  exact congrArg some (freezeRay_of_not_selected fun hs =>
    hℓ ((hasSelectedColour_siteRay_iff (plainTerm_principalSubst hMGU H a.1 z)).mp hs))

/-- **Every ray of the frozen contraction is a free ray of the component of its star**: a ray of `R`
in that component with no partner, under the principal substitution of its star, frozen. -/
theorem frozenContraction_ray_origin {k p : Nat} {y : Term signature}
    (hy : (frozenContraction hMGU L R).rayRef k p = some y) :
    ∃ (o : R.Occurrence) (a : Nat × Nat) (x : Term signature),
      (forestClass H o).val.val.natCode = k ∧ R.LinkReach (siteColours L) o.val a.1 ∧
        R.rayRef a.1 a.2 = some x ∧
        (∀ (c : Nat × Nat) (x' : Term signature), R.rayRef c.1 c.2 = some x' →
          ¬ Dual (siteColours L) x x') ∧
        y = freezeRay L (Term.subst (principalSubst hMGU H a.1) x) := by
  rw [frozenContraction_rayRef hMGU] at hy
  obtain ⟨y₀, hy₀, rfl⟩ := Option.map_eq_some_iff.mp hy
  obtain ⟨d, q, x, rfl, rfl, hx, rfl, hfree⟩ := exists_freeRayRef_of_contracted_rayRef hMGU H hy₀
  obtain ⟨o, rfl⟩ := exists_eq_forestClass H d
  exact ⟨o, _, x, rfl, ((contracted_star_rays hMGU H o).2.2.1 q).1, hx, hfree, rfl⟩

end Frozen

/-! ## The wired cut of two members: one contraction, whose stars are the fused blocks -/

section Wired

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {A : Formula} {w w' : SequentVertex} {Γ Δ : Placement} {X Y : RawConstellation signature}

/-- **The interface of the wired cut**: the sites of `A` at `w` and at `w'`. -/
abbrev cutSites (A : Formula) (w w' : SequentVertex) : StableSite → Prop :=
  sitesUnion (formulaSites A w) (formulaSites A w')

/-- **The union that the wired cut contracts**: the first member, the cut's wires, the second. -/
noncomputable abbrev cutUnion (A : Formula) (w w' : SequentVertex)
    (X Y : RawConstellation signature) : RawConstellation signature :=
  (X.disjointUnion (wiring A w w')).disjointUnion Y

/-- **The wired cut of two members is one contraction**: the union with the cut's wires is a
solvable forest for the colours of the interface, and the wired cut is a presentation of its
frozen contraction there. -/
theorem wiredCut_contraction (hap : PlacedApart ((A, w) :: (A, w') :: (Γ ++ Δ)))
    (hX : placed ((A, w) :: Γ) X) (hY : placed ((A.dual, w') :: Δ) Y) :
    (∃ N, SolvableForest (cutUnion A w w' X Y) (siteColours (cutSites A w w')) N) ∧
      (wiredCut hMGU A w w' X Y).PresentationEquivalent
        (frozenContraction hMGU (cutSites A w w') (cutUnion A w w' X Y)) := by
  have hap' : PlacedApart ((A, w) :: (A, w') :: (Γ ++ ([] ++ Δ))) := by
    rw [List.nil_append]
    exact hap
  obtain ⟨T, hT⟩ := exists_placedTests (Γ ++ ([] ++ Δ))
  exact ⟨solvableForest_of_oneClassTree
      (two_cuts_oneClassTree hMGU hap' hX (placed_wiring hap) hY hT),
    (two_cuts_coherent hMGU hap' hX (placed_wiring hap) hY).1⟩

/-- **The stars of the wired cut of two members are the fused blocks**, up to presentation. With
`R = X ⊎ K ⊎ Y` and `L` the interface, for a solvable-forest witness `H`:
- the wired cut is a presentation of the frozen contraction of `R` at `L`;
- its stars are the components of `R`, one each, two stars of `R` in one exactly when they reach
  each other;
- a ray of a block outside the interface is a ray of the star of its component, with its sign and
  site and the principal image of its variable; every ray of a star is the frozen image of a free
  ray of its component;
- the principal images are variables, and in one component two variables have one image exactly
  when the cut links merge them. -/
theorem wiredCut_fusedBlocks (hap : PlacedApart ((A, w) :: (A, w') :: (Γ ++ Δ)))
    (hX : placed ((A, w) :: Γ) X) (hY : placed ((A.dual, w') :: Δ) Y)
    (hXv : SiteVariableRays X) (hYv : SiteVariableRays Y) :
    ∃ (N : Nat) (H : SolvableForest (cutUnion A w w' X Y) (siteColours (cutSites A w w')) N),
      (wiredCut hMGU A w w' X Y).PresentationEquivalent
          (frozenContraction hMGU (cutSites A w w') (cutUnion A w w' X Y)) ∧
        (∀ o' : (contracted hMGU (cutUnion A w w' X Y) (siteColours (cutSites A w w'))).Occurrence,
          ∃ o, contractedOccurrence hMGU (forestClass H o) = o') ∧
        (∀ o o' : (cutUnion A w w' X Y).Occurrence,
          contractedOccurrence hMGU (forestClass H o) =
              contractedOccurrence hMGU (forestClass H o') ↔
            (cutUnion A w w' X Y).LinkReach (siteColours (cutSites A w w')) o.val o'.val) ∧
        (∀ {a : Nat × Nat} {b : Bool} {ℓ : StableSite} {z : Nat}
          (hx : (cutUnion A w w' X Y).rayRef a.1 a.2 = some (siteRay b ℓ (.var z))),
          ¬ cutSites A w w' ℓ → ∃ p,
            (frozenContraction hMGU (cutSites A w w') (cutUnion A w w' X Y)).rayRef
                (forestClass H ⟨a.1, RawConstellation.isSome_of_rayRef hx⟩).val.val.natCode p =
              some (siteRay b ℓ (principalSubst hMGU H a.1 z))) ∧
        (∀ {k p : Nat} {y : Term signature},
          (frozenContraction hMGU (cutSites A w w') (cutUnion A w w' X Y)).rayRef k p = some y →
            ∃ (o : (cutUnion A w w' X Y).Occurrence) (a : Nat × Nat) (x : Term signature),
              (forestClass H o).val.val.natCode = k ∧
              (cutUnion A w w' X Y).LinkReach (siteColours (cutSites A w w')) o.val a.1 ∧
              (cutUnion A w w' X Y).rayRef a.1 a.2 = some x ∧
              (∀ (c : Nat × Nat) (x' : Term signature),
                (cutUnion A w w' X Y).rayRef c.1 c.2 = some x' →
                  ¬ Dual (siteColours (cutSites A w w')) x x') ∧
              y = freezeRay (cutSites A w w') (Term.subst (principalSubst hMGU H a.1) x)) ∧
        (∀ (o : (cutUnion A w w' X Y).Occurrence) (z : Nat),
          ∃ y, principalSubst hMGU H o.val z = .var y) ∧
        ∀ {o o' : (cutUnion A w w' X Y).Occurrence},
          (cutUnion A w w' X Y).LinkReach (siteColours (cutSites A w w')) o.val o'.val →
            ∀ u u', principalSubst hMGU H o.val u = principalSubst hMGU H o'.val u' ↔
              Merged (VariableLink (cutUnion A w w' X Y) (siteColours (cutSites A w w')))
                (o.val, u) (o'.val, u') := by
  obtain ⟨⟨N, H⟩, e⟩ := wiredCut_contraction hMGU hap hX hY
  have hR : SiteVariableRays (cutUnion A w w' X Y) :=
    siteVariableRays_disjointUnion
      (siteVariableRays_disjointUnion hXv (siteVariableRays_wiring A w w')) hYv
  have hB := siteColours_le_selectStable (cutSites A w w')
  exact ⟨N, H, e, (contracted_one_star_per_component hMGU H).1,
    (contracted_one_star_per_component hMGU H).2,
    fun hx hℓ => frozenContraction_free_ray hMGU H hx hℓ,
    fun hy => frozenContraction_ray_origin hMGU H hy, principalSubst_var hMGU H hR hB,
    fun hr u u' => principalSubst_eq_iff_merged hMGU H hR hB hr u u'⟩

end Wired

end TranscendentalSyntax.MLL.LocalisedStellar
