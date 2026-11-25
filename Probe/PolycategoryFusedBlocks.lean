import Probe.PolycategoryGenProvability

/-!
# Probe (research only, #58 C3): the wired cut of two nets fuses their blocks (P9 d′, step 11)

Track P. Every result is [Lean]. What it gives for Conjecture A, and the obstruction to item 2, are
in the note `promo/c/sequentialisation-note.md`.

**The setting.** `R` is a solvable forest for a selection `B` of stable colours (`SolvableForest`).
Every ray of `R` is a site ray with a variable for payload (`SiteVarRays`): the stars of G-nets
(`siteVarRays_gStar`) and the cut's wires (`siteVarRays_wiring`) are. Two variables of stars are
**linked** when rays with them for payloads are partners (`VarLink`). **Merged** is the equivalence
that a relation generates (`Merged`).

**The principal substitutions merge exactly the linked variables.**
- Each sends a variable to a variable (`theta_var`): the constant solution factors through it.
- In one component, two variables have one image exactly when they are merged
  (`theta_eq_iff_merged`). The links force one image (`theta_solves`). Conversely, the solution
  that separates one merged class from the others factors through the principal one
  (`theta_factor`).

**The wired cut of two members is one contraction** (`wiredCut_contraction`). Let `X` have `A` at
`w` and `Y` have `A^⊥` at `w'`, all apart. The union of `X`, the cut's wires `K` and `Y` is a
solvable forest for the colours of the interface, and the wired cut is a presentation of its frozen
contraction there (`three_members_oneClassTree`, `two_cuts_coherent`).

**The stars of the composite are the fused blocks** (`wiredCut_fusedBlocks`), up to presentation:
- **one star per component** of `X ⊎ K ⊎ Y` (`contracted_one_star_per_component`). The components
  are the trees of blocks joined through the wires, which are the atomic cuts left by the
  multiplicative steps;
- **its rays**: one for each ray of its blocks outside the interface, with its sign and site, its
  variable replaced by the principal one (`frozenContraction_free_ray`). Every ray of the star is
  the frozen image of a ray of the component with no partner (`frozenContraction_ray_origin`);
- **its variables are merged exactly along the cut links** (`theta_var`, `theta_eq_iff_merged`).

Not here:
- that every ray at the interface has a partner. This holds when both members hold every leaf of
  the cut formula, as the stars of G-nets do; it is by hand, in the note;
- the identification with Shulman's composition on hom-sets. That is `compRep_renamed` [Lean], up
  to `~ps`.

Scope: the localised stellar model, unchanged; `hMGU` throughout.
-/

namespace TranscendentalSyntax.MLL.ProbeMultiplicative

open SourceStellar LocalisedStellar
open LocalisedStellar.TreeExecution (SolvableForest siteColours contracted classOf classOf_eq_iff
  freezeRay freezeRay_of_not hasSelectedColour_siteRay siteColours_le contractedOccurrence
  contracted_one_star_per_component contracted_star_rays exists_eq_classOf)
open LocalisedStellar.FrozenCutStages (theta theta_solves theta_factor theta_plain siteOr
  contracted_ray_of_free contracted_ray_origin)
open LocalisedStellar.FrozenCutCoherence (frozenContraction)
open ProbeFrozenCut (wiring placed_wiring rayRef_wiring two_cuts_coherent
  three_members_oneClassTree)
open ProbeFormulaAssociativity (solvableForest_of_oneClassTree)
open ProbeBlockDecomposition (placedTests_inhabited)

/-! ## Site rays with variables, and the links between their variables -/

section Links

/-- **Every ray is a site ray with a variable for payload.** -/
def SiteVarRays (R : RawConstellation signature) : Prop :=
  ∀ {k p : Nat} {x : Term signature}, R.rayRef k p = some x → ∃ b ℓ z, x = siteRay b ℓ (.var z)

/-- **Two variables of stars are linked**: rays with them for payloads, in their stars, are
partners. -/
def VarLink (R : RawConstellation signature) (B : Bool → Nat → Prop) (a c : Nat × Nat) : Prop :=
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

theorem siteVarRays_disjointUnion (h₁ : SiteVarRays X) (h₂ : SiteVarRays Y) :
    SiteVarRays (X.disjointUnion Y) := by
  intro k p x hx
  rw [RawConstellation.rayRef_disjointUnion] at hx
  split at hx
  · exact h₁ hx
  · exact h₂ hx

/-- **The cut's wires are site rays with a variable**, `X`. -/
theorem siteVarRays_wiring (A : Formula) (w w' : SequentVertex) : SiteVarRays (wiring A w w') := by
  intro k p x hx
  obtain ⟨π, -, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ := rayRef_wiring.mp hx
  · exact ⟨_, _, 0, rfl⟩
  · exact ⟨_, _, 0, rfl⟩

/-- **The star of a generalised axiom is site rays with variables.** -/
theorem siteVarRays_gStar (e : List GEntry) : SiteVarRays (gStar e) := by
  intro k p x hx
  obtain ⟨-, hp, rfl⟩ := gStar_rayRef.mp hx
  exact ⟨_, _, _, rfl⟩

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
theorem theta_eq_of_merged {a c : Nat × Nat} (h : Merged (VarLink R B) a c) :
    theta hMGU H a.1 a.2 = theta hMGU H c.1 c.2 := by
  induction h with
  | rel h =>
      obtain ⟨p, q, b, b', ℓ, ℓ', ha, hc, hd⟩ := h
      exact subst_link (theta_solves hMGU H (a := (_, p)) (b := (_, q)) ha hc hd)
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'

/-- A substitution family constant on the classes of a relation solves the links, when every ray is
a site ray with a variable and the selection is of stable colours. -/
theorem linksSolved_of_constant (hR : SiteVarRays R) (hB : ∀ p f, B p f → selectStable p f)
    {κ : Nat → Nat → Term signature}
    (hκ : ∀ a c : Nat × Nat, VarLink R B a c → κ a.1 a.2 = κ c.1 c.2) :
    R.LinksSolvedBySubstitutions B κ :=
  LocalisedStellar.TreeExecution.LinksSolved.of_refs fun a c v v' ha hc hd => by
    obtain ⟨b, ℓ, z, rfl⟩ := hR ha
    obtain ⟨b', ℓ', z', rfl⟩ := hR hc
    have hl : VarLink R B (a.1, z) (c.1, z') := ⟨a.2, c.2, b, b', ℓ, ℓ', ha, hc, hd⟩
    obtain rfl := site_eq_of_dual hB hd
    rw [subst_underlying_siteRay _ b ℓ (.var z), subst_underlying_siteRay _ b' ℓ (.var z')]
    show Term.app _ (fun _ => κ a.1 z) = Term.app _ (fun _ => κ c.1 z')
    rw [hκ _ _ hl]

/-- **The principal substitutions send variables to variables**: the constant solution factors
through them. -/
theorem theta_var (hR : SiteVarRays R) (hB : ∀ p f, B p f → selectStable p f) (o : R.Occurrence)
    (z : Nat) : ∃ y, theta hMGU H o.val z = .var y := by
  obtain ⟨τ, hτ⟩ := theta_factor hMGU H
    (linksSolved_of_constant hR hB (κ := fun _ _ => .var 0) fun _ _ _ => rfl) o
  have h := hτ o rfl z
  cases ht : theta hMGU H o.val z with
  | var y => exact ⟨y, rfl⟩
  | app f args =>
      rw [ht] at h
      cases h

/-- **In one component, two variables have one image exactly when they are merged.** -/
theorem theta_eq_iff_merged (hR : SiteVarRays R) (hB : ∀ p f, B p f → selectStable p f)
    {o o' : R.Occurrence} (hr : R.LinkReach B o.val o'.val) (u u' : Nat) :
    theta hMGU H o.val u = theta hMGU H o'.val u' ↔
      Merged (VarLink R B) (o.val, u) (o'.val, u') := by
  refine ⟨fun he => ?_, fun h => theta_eq_of_merged hMGU H h⟩
  classical
  refine Classical.byContradiction fun hn => ?_
  let κ : Nat → Nat → Term signature := fun k z =>
    if Merged (VarLink R B) (o.val, u) (k, z) then .var 0 else .var 1
  have hκ : ∀ a c : Nat × Nat, VarLink R B a c → κ a.1 a.2 = κ c.1 c.2 := fun a c hl => by
    by_cases h₁ : Merged (VarLink R B) (o.val, u) (a.1, a.2)
    · simp only [κ, h₁, h₁.trans (.rel hl), ↓reduceIte]
    · have h₂ : ¬ Merged (VarLink R B) (o.val, u) (c.1, c.2) := fun h₂ =>
        h₁ (h₂.trans (.symm (.rel hl)))
      simp only [κ, h₁, h₂, ↓reduceIte]
  obtain ⟨τ, hτ⟩ := theta_factor hMGU H (linksSolved_of_constant hR hB hκ) o
  have h₁ := hτ o rfl u
  have h₂ := hτ o' ((classOf_eq_iff H o o').mpr hr).symm u'
  rw [he, h₂] at h₁
  simp only [κ, Merged.refl, hn, ↓reduceIte] at h₁
  cases h₁

end Theta

/-! ## The stars of a frozen contraction -/

section Frozen

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {R : RawConstellation signature} {L : StableSite → Prop} {N : Nat}
  (H : SolvableForest R (siteColours L) N)

/-- **A ray outside the interface has no partner.** -/
theorem not_dual_of_not_mem {b : Bool} {ℓ : StableSite} {z : Nat} (hℓ : ¬ L ℓ)
    (y : Term signature) : ¬ Dual (siteColours L) (siteRay b ℓ (.var z)) y :=
  fun hd => hℓ ((hasSelectedColour_siteRay (.var z)).mp hd.1)

/-- **A ray of `R` outside the interface is a ray of the frozen contraction**, in the star of its
component, with its sign and site, and its variable replaced by the principal one. -/
theorem frozenContraction_free_ray {a : Nat × Nat} {b : Bool} {ℓ : StableSite} {z : Nat}
    (hx : R.rayRef a.1 a.2 = some (siteRay b ℓ (.var z))) (hℓ : ¬ L ℓ) :
    ∃ p, (frozenContraction hMGU L R).rayRef
        (classOf H ⟨a.1, RawConstellation.isSome_of_rayRef hx⟩).val.val.natCode p =
      some (siteRay b ℓ (theta hMGU H a.1 z)) := by
  obtain ⟨d, q, -, rfl, hq⟩ := contracted_ray_of_free hMGU H hx
    fun _ y _ hd => not_dual_of_not_mem hℓ y hd
  refine ⟨q.val, ?_⟩
  rw [frozenContraction_rayRef hMGU, hq]
  exact congrArg some (freezeRay_of_not fun hs =>
    hℓ ((hasSelectedColour_siteRay (theta_plain hMGU H a.1 z)).mp hs))

/-- **Every ray of the frozen contraction is a free ray of the component of its star**: a ray of `R`
in that component with no partner, under the principal substitution of its star, frozen. -/
theorem frozenContraction_ray_origin {k p : Nat} {y : Term signature}
    (hy : (frozenContraction hMGU L R).rayRef k p = some y) :
    ∃ (o : R.Occurrence) (a : Nat × Nat) (x : Term signature),
      (classOf H o).val.val.natCode = k ∧ R.LinkReach (siteColours L) o.val a.1 ∧
        R.rayRef a.1 a.2 = some x ∧
        (∀ (c : Nat × Nat) (x' : Term signature), R.rayRef c.1 c.2 = some x' →
          ¬ Dual (siteColours L) x x') ∧
        y = freezeRay L (Term.subst (theta hMGU H a.1) x) := by
  rw [frozenContraction_rayRef hMGU] at hy
  obtain ⟨y₀, hy₀, rfl⟩ := Option.map_eq_some_iff.mp hy
  obtain ⟨d, q, x, rfl, rfl, hx, rfl, hfree⟩ := contracted_ray_origin hMGU H hy₀
  obtain ⟨o, rfl⟩ := exists_eq_classOf H d
  exact ⟨o, _, x, rfl, ((contracted_star_rays hMGU H o).2.2.1 q).1, hx, hfree, rfl⟩

end Frozen

/-! ## The wired cut of two members: one contraction, whose stars are the fused blocks -/

section Wired

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {A : Formula} {w w' : SequentVertex} {Γ Δ : Placement} {X Y : RawConstellation signature}

/-- **The interface of the wired cut**: the sites of `A` at `w` and at `w'`. -/
abbrev cutSites (A : Formula) (w w' : SequentVertex) : StableSite → Prop :=
  siteOr (formulaSites A w) (formulaSites A w')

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
      (ProbeFrozenCut.wiredCut hMGU A w w' X Y).PresentationEquivalent
        (frozenContraction hMGU (cutSites A w w') (cutUnion A w w' X Y)) := by
  have hap' : PlacedApart ((A, w) :: (A, w') :: (Γ ++ ([] ++ Δ))) := by
    rw [List.nil_append]
    exact hap
  obtain ⟨T, hT⟩ := placedTests_inhabited (Γ ++ ([] ++ Δ))
  exact ⟨solvableForest_of_oneClassTree
      (three_members_oneClassTree hMGU hap' hX (placed_wiring hap) hY hT),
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
    (hXv : SiteVarRays X) (hYv : SiteVarRays Y) :
    ∃ (N : Nat) (H : SolvableForest (cutUnion A w w' X Y) (siteColours (cutSites A w w')) N),
      (ProbeFrozenCut.wiredCut hMGU A w w' X Y).PresentationEquivalent
          (frozenContraction hMGU (cutSites A w w') (cutUnion A w w' X Y)) ∧
        (∀ o' : (contracted hMGU (cutUnion A w w' X Y) (siteColours (cutSites A w w'))).Occurrence,
          ∃ o, contractedOccurrence hMGU (classOf H o) = o') ∧
        (∀ o o' : (cutUnion A w w' X Y).Occurrence,
          contractedOccurrence hMGU (classOf H o) = contractedOccurrence hMGU (classOf H o') ↔
            (cutUnion A w w' X Y).LinkReach (siteColours (cutSites A w w')) o.val o'.val) ∧
        (∀ {a : Nat × Nat} {b : Bool} {ℓ : StableSite} {z : Nat}
          (hx : (cutUnion A w w' X Y).rayRef a.1 a.2 = some (siteRay b ℓ (.var z))),
          ¬ cutSites A w w' ℓ → ∃ p,
            (frozenContraction hMGU (cutSites A w w') (cutUnion A w w' X Y)).rayRef
                (classOf H ⟨a.1, RawConstellation.isSome_of_rayRef hx⟩).val.val.natCode p =
              some (siteRay b ℓ (theta hMGU H a.1 z))) ∧
        (∀ {k p : Nat} {y : Term signature},
          (frozenContraction hMGU (cutSites A w w') (cutUnion A w w' X Y)).rayRef k p = some y →
            ∃ (o : (cutUnion A w w' X Y).Occurrence) (a : Nat × Nat) (x : Term signature),
              (classOf H o).val.val.natCode = k ∧
              (cutUnion A w w' X Y).LinkReach (siteColours (cutSites A w w')) o.val a.1 ∧
              (cutUnion A w w' X Y).rayRef a.1 a.2 = some x ∧
              (∀ (c : Nat × Nat) (x' : Term signature),
                (cutUnion A w w' X Y).rayRef c.1 c.2 = some x' →
                  ¬ Dual (siteColours (cutSites A w w')) x x') ∧
              y = freezeRay (cutSites A w w') (Term.subst (theta hMGU H a.1) x)) ∧
        (∀ (o : (cutUnion A w w' X Y).Occurrence) (z : Nat), ∃ y, theta hMGU H o.val z = .var y) ∧
        ∀ {o o' : (cutUnion A w w' X Y).Occurrence},
          (cutUnion A w w' X Y).LinkReach (siteColours (cutSites A w w')) o.val o'.val →
            ∀ u u', theta hMGU H o.val u = theta hMGU H o'.val u' ↔
              Merged (VarLink (cutUnion A w w' X Y) (siteColours (cutSites A w w')))
                (o.val, u) (o'.val, u') := by
  obtain ⟨⟨N, H⟩, e⟩ := wiredCut_contraction hMGU hap hX hY
  have hR : SiteVarRays (cutUnion A w w' X Y) :=
    siteVarRays_disjointUnion (siteVarRays_disjointUnion hXv (siteVarRays_wiring A w w')) hYv
  have hB := siteColours_le (cutSites A w w')
  exact ⟨N, H, e, (contracted_one_star_per_component hMGU H).1,
    (contracted_one_star_per_component hMGU H).2,
    fun hx hℓ => frozenContraction_free_ray hMGU H hx hℓ,
    fun hy => frozenContraction_ray_origin hMGU H hy, theta_var hMGU H hR hB,
    fun hr u u' => theta_eq_iff_merged hMGU H hR hB hr u u'⟩

end Wired

end TranscendentalSyntax.MLL.ProbeMultiplicative
