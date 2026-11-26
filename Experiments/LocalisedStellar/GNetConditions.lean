import Experiments.LocalisedStellar.GNetCells
import Experiments.LocalisedStellar.SwitchingWitnesses
import Experiments.LocalisedStellar.Recognition

/-!
# The localised stellar model: the conditions of a G-net, presented otherwise, and condition (e)

**Presentation invariance, statically.** An equivalence of presentations (`PresentationEquiv`)
changes the indices of the star occurrences, the order of each star's rays, and each star's
variables, by a permutation. Read by reference (`presentationEquiv_refMap`): the star `k` moves to
the star `κ k`, its position `p` to `β k p`, and its rays are renamed by `π k`; distinct stars move
to distinct stars, and every star and every ray of the new presentation is reached. Renaming
changes only the payload of a site ray, so each condition of a G-net transfers:
- the star partition (`starPartition_presentationEquivalent`), and so condition (e), the tree
  condition (`TreeCondition.of_presentationEquiv`);
- (a) (`vehicleSide_presentationEquivalent`, `cover_presentationEquivalent`), (b)
  (`VariablePayloads.of_presentationEquivalent`), (d) (`holds_presentationEquivalent`) and finite
  support (`support_presentationEquivalent`), so `VariableSide`
  (`VariableSide.of_presentationEquivalent`);
- (c) (`VariableClasses.of_presentationEquivalent`): two rays of one star with one variable come
  from two rays of one star with one variable, since the permutation is injective, and equal
  positions there give equal positions;
- polar conflicts (`PolarConflict.of_presentationEquivalent`) and having no plain ray
  (`erasePlain_eq_of_presentationEquivalent`), since a renamed plain ray is plain.

Each condition is invariant both ways (`gnetConditions_presentationEquivalent_iff`). So a G-net's
conditions hold of any presentation of its stars: `GNet.ofPresentationEquivalent` is that G-net,
and its stars are the presentation (`GNet.ofPresentationEquivalent_stars`). No condition fails to
be invariant.

**Condition (e), the tree condition, and the G-nets among G-shaped constellations.**
`TreeCondition Θ Ψ` is condition (e) of a G-net, as in `VariableSide.tree`: for every bound of the
keys of the leaves, the star partition is a tree with every member of the family of dual witnesses
(`DualWitFamily`). `SwitchingTreeCondition Θ Ψ` is the tree condition against the switchings of the
placement only (`PlacedSwitchPart`).
- The stars of G-nets are exactly the G-shaped constellations (`GShape`, every condition but (e))
  with the tree condition (`gnet_iff`; `GNet.ofShape`, `GNet.toGShape`, `GNet.treeCondition`), and
  two G-nets with the same stars are equal (`GNet.ext_stars`).
- The tree condition gives it against the switchings (`switchingTreeCondition_of_treeCondition`, by
  Lemma Sw through `placedSwitchPart_dualWitFamily`). The converse, for G-shaped constellations on
  root placements, is in `LocalisedStellar.GStaticCorrectness`.
- `GShape` and the tree condition do not depend on the presentation (`GShape.of_presentationEquiv`,
  `TreeCondition.of_presentationEquiv`).

Everything here is static: conditions on a constellation and a placement, with no execution and
no `hMGU`. The module has no stellar interpretation of its own.

In the localised stellar model ((V0) in #58, C3). Like the rest of the model, this is an
experimental alternative in the blueprint's sense (role X), not ES2022 as printed; (c) stays the
established reconstruction in the main library. The conditions are the model's.

**The proof** (#58 issuecomment-7175241881, the design of static correctness; promotion package
7's plan, issuecomment-7176418038, measures the Lean proofs).

**Its contract here** (stated in full in `LocalisedStellar.Core`): that of
`LocalisedStellar.GNetCells`, `LocalisedStellar.SwitchingWitnesses` and
`LocalisedStellar.Recognition`, through their theorems.

**Changes from the research proofs.** The statements and proofs of the probe
`Probe/PolycategoryStaticNet.lean`, of branch `research/c3-v0-multiplicative` at d10a4f5, but for
its part that defines `GShape` (in `LocalisedStellar.GNetCells`), unchanged but for these:
- `VarSide`, `VarClasses` and `VarPayloads` are `VariableSide`, `VariableClasses` and
  `VariablePayloads`, also in the names `VariableSide.of_presentationEquivalent`,
  `VariableClasses.of_presentationEquivalent` and `VariablePayloads.of_presentationEquivalent`;
- `rayRef_starAt` is not ported: it is `main`'s `MLL.rayRef_starAt`, with the same statement;
- the probe's `erasePlain_eq_of_noPlain` is the model's `erasePlain_eq_self_of_not_plain`, whose
  hypothesis binds its variables explicitly; the one proof that uses it binds them so;
- the names of condition (e), as decision 4(d) of package 7's plan sets them: `CondE` and `CondSw`
  are `TreeCondition` and `SwitchingTreeCondition`, and so `condSw_of_condE`, `GNet.condE` and
  `CondE.of_presentationEquiv` are `switchingTreeCondition_of_treeCondition`, `GNet.treeCondition`
  and `TreeCondition.of_presentationEquiv`;
- not ported, as no promoted result uses it: `GNet.ofShape_stars`;
- the docstrings of `TreeCondition`, `SwitchingTreeCondition` and the lemmas about them name
  condition (e) in words; the docstring of `support_presentationEquivalent` and three statements are
  rewrapped, and the header is new;
- since promotion package 8's PR 8A′, it imports `LocalisedStellar.Recognition` directly: it
  reached it through `LocalisedStellar.DerivationNets`, which `LocalisedStellar.GCellDerivations` no
  longer imports.

`GNet.ofPresentationEquivalent_stars`, which package 7's plan left out as unused, is ported: the
approved plan of promotion package 8 uses it.

**Scope.** Constellations and G-nets of the localised stellar model on any placement; the library's
equivalence of presentations (`ConstellationIdentity`); the star partition as a relation, by
`funext` and `propext`; no `hMGU`. MLL without units.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar

open SourceStellar
open SitePartition (Orth Tree DualWitFamily)

/-! ## The rays of an equivalent presentation -/

section Presentation

variable {Φ Φ' : RawConstellation signature}

theorem rename_forward_backward (π : VariablePermutation) (t : Term signature) :
    Term.rename π.forward (Term.rename π.backward t) = t :=
  Term.rename_backward_forward π.symm t

/-- **The rays of an equivalent presentation, by reference.** The occurrence bijection moves the
star `k` to `κ k`, the star's ray bijection moves its position `p` to `β k p`, and the star's
permutation `π k` renames its rays. Distinct stars move to distinct stars, and every star and every
ray of `Φ'` is reached. -/
theorem presentationEquiv_refMap (e : Φ.PresentationEquiv Φ') :
    ∃ (κ : Nat → Nat) (β : Nat → Nat → Nat) (π : Nat → VariablePermutation),
      (∀ {k p : Nat} {x : Term signature}, Φ.rayRef k p = some x →
        Φ'.rayRef (κ k) (β k p) = some (Term.rename (π k).forward x)) ∧
      (∀ {k₁ k₂ : Nat}, (Φ k₁).isSome → (Φ k₂).isSome → κ k₁ = κ k₂ → k₁ = k₂) ∧
      (∀ {k' p' : Nat} {x' : Term signature}, Φ'.rayRef k' p' = some x' →
        ∃ k p, κ k = k' ∧ β k p = p' ∧ Φ.rayRef k p = some (Term.rename (π k).backward x')) ∧
      (∀ {k' : Nat}, (Φ' k').isSome → ∃ k, (Φ k).isSome ∧ κ k = k') := by
  let κ : Nat → Nat := fun k =>
    if h : (Φ k).isSome then (e.occurrence.forward ⟨k, h⟩).val else 0
  let β : Nat → Nat → Nat := fun k p =>
    if h : (Φ k).isSome then
      if hp : p < (Φ.starAt ⟨k, h⟩).1 then ((e.star ⟨k, h⟩).rays.forward ⟨p, hp⟩).val else 0
    else 0
  let π : Nat → VariablePermutation := fun k =>
    if h : (Φ k).isSome then (e.star ⟨k, h⟩).permutation else VariablePermutation.identity
  have hκ : ∀ k (h : (Φ k).isSome), κ k = (e.occurrence.forward ⟨k, h⟩).val := fun k h => by
    show (if h : (Φ k).isSome then (e.occurrence.forward ⟨k, h⟩).val else 0) = _
    rw [dite_eq_left h]
  have hβ : ∀ k (h : (Φ k).isSome) p (hp : p < (Φ.starAt ⟨k, h⟩).1),
      β k p = ((e.star ⟨k, h⟩).rays.forward ⟨p, hp⟩).val := fun k h p hp => by
    show (if h : (Φ k).isSome then
      if hp : p < (Φ.starAt ⟨k, h⟩).1 then ((e.star ⟨k, h⟩).rays.forward ⟨p, hp⟩).val else 0
      else 0) = _
    rw [dite_eq_left h, dite_eq_left hp]
  have hπ : ∀ k (h : (Φ k).isSome), π k = (e.star ⟨k, h⟩).permutation := fun k h => by
    show (if h : (Φ k).isSome then (e.star ⟨k, h⟩).permutation
      else VariablePermutation.identity) = _
    rw [dite_eq_left h]
  refine ⟨κ, β, π, fun {k p x} hx => ?_, fun {k₁ k₂} h₁ h₂ h => ?_, fun {k' p' x'} hx' => ?_,
    fun {k'} hk' => ?_⟩
  · have hk := RawConstellation.isSome_of_rayRef hx
    obtain ⟨hp, hxe⟩ := (rayRef_starAt_iff ⟨k, hk⟩).mp hx
    have h' := rayRef_starAt (e.occurrence.forward ⟨k, hk⟩)
      ((e.star ⟨k, hk⟩).rays.forward ⟨p, hp⟩)
    rw [← (e.star ⟨k, hk⟩).maps, hxe] at h'
    rw [hκ k hk, hβ k hk p hp, hπ k hk]
    exact h'
  · have e₁ : e.occurrence.forward ⟨k₁, h₁⟩ = e.occurrence.forward ⟨k₂, h₂⟩ :=
      Subtype.ext ((hκ k₁ h₁).symm.trans (h.trans (hκ k₂ h₂)))
    have e₂ := congrArg e.occurrence.backward e₁
    rw [e.occurrence.leftInv, e.occurrence.leftInv] at e₂
    exact congrArg Subtype.val e₂
  · have hk' := RawConstellation.isSome_of_rayRef hx'
    have hr := e.occurrence.rightInv ⟨k', hk'⟩
    generalize e.occurrence.backward ⟨k', hk'⟩ = o at hr
    obtain ⟨k, hk⟩ := o
    have hv : (e.occurrence.forward ⟨k, hk⟩).val = k' := congrArg Subtype.val hr
    have hx'' : Φ'.rayRef (e.occurrence.forward ⟨k, hk⟩).val p' = some x' := by
      rw [hv]
      exact hx'
    obtain ⟨hp', hxe⟩ := (rayRef_starAt_iff _).mp hx''
    have hq := (e.star ⟨k, hk⟩).rays.rightInv ⟨p', hp'⟩
    have hm := (e.star ⟨k, hk⟩).maps ((e.star ⟨k, hk⟩).rays.backward ⟨p', hp'⟩)
    rw [hq, hxe] at hm
    refine ⟨k, ((e.star ⟨k, hk⟩).rays.backward ⟨p', hp'⟩).val, (hκ k hk).trans hv,
      (hβ k hk _ (Fin.isLt _)).trans (congrArg Fin.val hq), ?_⟩
    rw [hπ k hk, ← hm, Term.rename_backward_forward]
    exact rayRef_starAt ⟨k, hk⟩ _
  · have hr := e.occurrence.rightInv ⟨k', hk'⟩
    generalize e.occurrence.backward ⟨k', hk'⟩ = o at hr
    obtain ⟨k, hk⟩ := o
    exact ⟨k, hk, (hκ k hk).trans (congrArg Subtype.val hr)⟩

theorem presentationEquivalent_symm (h : Φ.PresentationEquivalent Φ') :
    Φ'.PresentationEquivalent Φ :=
  let ⟨e⟩ := h
  ⟨e.symm⟩

end Presentation

/-! ## The conditions of a G-net do not depend on the presentation -/

section Invariance

variable {Θ : Placement} {Ψ Ψ' : RawConstellation signature}

/-- **The star partition does not depend on the presentation**: a star holding two sites moves to a
star holding them, and two rays of one star of `Ψ'` come from one star of `Ψ`. -/
theorem starPartition_presentationEquivalent (h : Ψ.PresentationEquivalent Ψ')
    (s : StableSite → Bool) : starPartition Ψ' s = starPartition Ψ s := by
  obtain ⟨e⟩ := h
  obtain ⟨κ, β, π, hf, hinj, hb, -⟩ := presentationEquiv_refMap e
  have pull : ∀ {k' : Nat} {ℓ : StableSite}, HoldsSite Ψ' s k' ℓ →
      ∃ k, (Ψ k).isSome ∧ κ k = k' ∧ HoldsSite Ψ s k ℓ := fun {k' ℓ} ⟨p', t', h'⟩ => by
    obtain ⟨k, p, hk, -, hr⟩ := hb h'
    exact ⟨k, RawConstellation.isSome_of_rayRef hr, hk, p, Term.rename (π k).backward t', hr⟩
  funext x y
  apply propext
  constructor
  · rintro ⟨k', hx, hy⟩
    obtain ⟨k₁, h₁, e₁, hx₁⟩ := pull hx
    obtain ⟨k₂, h₂, e₂, hy₂⟩ := pull hy
    obtain rfl := hinj h₁ h₂ (e₁.trans e₂.symm)
    exact ⟨k₁, hx₁, hy₂⟩
  · rintro ⟨k, ⟨p, t, hx⟩, ⟨q, u, hy⟩⟩
    exact ⟨κ k, ⟨β k p, Term.rename (π k).forward t, hf hx⟩,
      ⟨β k q, Term.rename (π k).forward u, hf hy⟩⟩

/-- **(a), the side, does not depend on the presentation**: a ray of `Ψ'` is a site ray of `Ψ`,
renamed, at the same site, with the same sign and a renamed plain payload. -/
theorem vehicleSide_presentationEquivalent {S : StableSite → Prop} {σ : StableSite → Bool}
    (h : VehicleSide Ψ S σ) (he : Ψ.PresentationEquivalent Ψ') : VehicleSide Ψ' S σ := by
  obtain ⟨e⟩ := he
  obtain ⟨κ, β, π, -, -, hb, -⟩ := presentationEquiv_refMap e
  have pull : ∀ {k' p' : Nat} {x' : Term signature}, Ψ'.rayRef k' p' = some x' →
      ∃ k p ℓ w, κ k = k' ∧ β k p = p' ∧ S ℓ ∧ PlainTerm w ∧
        Ψ.rayRef k p = some (siteRay (σ ℓ) ℓ w) ∧
          x' = siteRay (σ ℓ) ℓ (Term.rename (π k).forward w) := fun {k' p' x'} hx' => by
    obtain ⟨k, p, hk, hp, hr⟩ := hb hx'
    obtain ⟨ℓ, w, hℓ, hw, e₁⟩ := h.isSiteRay hr
    refine ⟨k, p, ℓ, w, hk, hp, hℓ, hw, e₁ ▸ hr, ?_⟩
    rw [← rename_forward_backward (π k) x', e₁]
    rfl
  refine ⟨fun {k' p' x'} hx' => ?_, fun {ℓ k₁ p₁ k₂ p₂ w₁ w₂} h₁ h₂ => ?_⟩
  · obtain ⟨k, p, ℓ, w, -, -, hℓ, hw, -, rfl⟩ := pull hx'
    exact ⟨ℓ, _, hℓ, hw.rename _, rfl⟩
  · obtain ⟨k, p, ℓ₁, w₁', rfl, rfl, -, -, hr₁, e₁⟩ := pull h₁
    obtain ⟨k', p', ℓ₂, w₂', rfl, rfl, -, -, hr₂, e₂⟩ := pull h₂
    obtain ⟨-, rfl, -⟩ := siteRay_inj e₁
    obtain ⟨-, rfl, -⟩ := siteRay_inj e₂
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (h.uniq hr₁ hr₂)
    rfl

/-- **(b) does not depend on the presentation**: a renamed variable is a variable. -/
theorem VariablePayloads.of_presentationEquivalent (h : VariablePayloads Ψ)
    (he : Ψ.PresentationEquivalent Ψ') : VariablePayloads Ψ' := by
  obtain ⟨e⟩ := he
  obtain ⟨κ, β, π, -, -, hb, -⟩ := presentationEquiv_refMap e
  intro k' p' b ℓ t hx'
  obtain ⟨k, p, -, -, hr⟩ := hb hx'
  obtain ⟨z, hz⟩ := h (show Ψ.rayRef k p = some (siteRay b ℓ (Term.rename (π k).backward t))
    from hr)
  exact ⟨(π k).forward z, by rw [← rename_forward_backward (π k) t, hz]; rfl⟩

/-- **Finite support does not depend on the presentation**
(`SupportBelow.exists_of_presentationEquiv`). -/
theorem support_presentationEquivalent (h : ∃ N, Ψ.SupportBelow N)
    (he : Ψ.PresentationEquivalent Ψ') : ∃ N, Ψ'.SupportBelow N :=
  let ⟨_, hN⟩ := h
  let ⟨e⟩ := he
  RawConstellation.SupportBelow.exists_of_presentationEquiv e hN

/-- **Every site is held, whatever the presentation**: a star holding a site moves to one. -/
theorem cover_presentationEquivalent {S : StableSite → Prop} {s : StableSite → Bool}
    (h : ∀ ℓ, S ℓ → ∃ k, HoldsSite Ψ s k ℓ) (he : Ψ.PresentationEquivalent Ψ') :
    ∀ ℓ, S ℓ → ∃ k, HoldsSite Ψ' s k ℓ := by
  obtain ⟨e⟩ := he
  obtain ⟨κ, β, π, hf, -, -, -⟩ := presentationEquiv_refMap e
  intro ℓ hℓ
  obtain ⟨k, p, t, hr⟩ := h ℓ hℓ
  exact ⟨κ k, β k p, Term.rename (π k).forward t, hf hr⟩

/-- **(d) does not depend on the presentation**: every star of `Ψ'` comes from a star of `Ψ`. -/
theorem holds_presentationEquivalent {s : StableSite → Bool}
    (h : ∀ k, (Ψ k).isSome → ∃ ℓ, HoldsSite Ψ s k ℓ) (he : Ψ.PresentationEquivalent Ψ') :
    ∀ k, (Ψ' k).isSome → ∃ ℓ, HoldsSite Ψ' s k ℓ := by
  obtain ⟨e⟩ := he
  obtain ⟨κ, β, π, hf, -, -, hs⟩ := presentationEquiv_refMap e
  intro k' hk'
  obtain ⟨k, hk, rfl⟩ := hs hk'
  obtain ⟨ℓ, p, t, hr⟩ := h k hk
  exact ⟨ℓ, β k p, Term.rename (π k).forward t, hf hr⟩

/-- **(a), (b), (d) and (e) do not depend on the presentation.** (e) is a statement about the star
partition, which does not (`starPartition_presentationEquivalent`). -/
theorem VariableSide.of_presentationEquivalent (h : VariableSide Θ Ψ)
    (he : Ψ.PresentationEquivalent Ψ') : VariableSide Θ Ψ' where
  support := support_presentationEquivalent h.support he
  side := vehicleSide_presentationEquivalent h.side he
  cover := cover_presentationEquivalent h.cover he
  vars := VariablePayloads.of_presentationEquivalent h.vars he
  holds := holds_presentationEquivalent h.holds he
  tree N hN := by
    rw [starPartition_presentationEquivalent he]
    exact h.tree N hN

/-- **(c) does not depend on the presentation**: two rays of one star of `Ψ'` with one variable come
from two rays of one star of `Ψ` with one variable, its preimage, at the same sites and with the
same signs; equal positions there give equal positions in `Ψ'`. -/
theorem VariableClasses.of_presentationEquivalent (h : VariableClasses Θ Ψ)
    (he : Ψ.PresentationEquivalent Ψ') : VariableClasses Θ Ψ' := by
  obtain ⟨e⟩ := he
  obtain ⟨κ, β, π, -, hinj, hb, -⟩ := presentationEquiv_refMap e
  intro k' p₁ p₂ b b' ℓ ℓ' z h₁ h₂
  obtain ⟨k, q₁, rfl, rfl, hr₁⟩ := hb h₁
  obtain ⟨k₂, q₂, e₂, rfl, hr₂⟩ := hb h₂
  obtain rfl := hinj (RawConstellation.isSome_of_rayRef hr₂)
    (RawConstellation.isSome_of_rayRef hr₁) e₂
  obtain ⟨hi, hp⟩ := h
    (show Ψ.rayRef k₂ q₁ = some (siteRay b ℓ (.var ((π k₂).backward z))) from hr₁)
    (show Ψ.rayRef k₂ q₂ = some (siteRay b' ℓ' (.var ((π k₂).backward z))) from hr₂)
  exact ⟨hi, fun hb hb' => by rw [hp hb hb']⟩

/-- **Polar conflicts do not depend on the presentation**: the polar pair of a star of `Ψ` moves to
a polar pair, with its variable renamed. -/
theorem PolarConflict.of_presentationEquivalent (h : PolarConflict Ψ)
    (he : Ψ.PresentationEquivalent Ψ') : PolarConflict Ψ' := by
  obtain ⟨e⟩ := he
  obtain ⟨κ, β, π, hf, -, -, hs⟩ := presentationEquiv_refMap e
  intro k' hk'
  obtain ⟨k, hk, rfl⟩ := hs hk'
  obtain ⟨p, p', b, ℓ, ℓ', z, h₁, h₂⟩ := h k hk
  exact ⟨β k p, β k p', b, ℓ, ℓ', (π k).forward z, hf h₁, hf h₂⟩

/-- **Having no plain ray does not depend on the presentation**: a renamed plain ray is plain. -/
theorem erasePlain_eq_of_presentationEquivalent (h : erasePlain Ψ = Ψ)
    (he : Ψ.PresentationEquivalent Ψ') : erasePlain Ψ' = Ψ' := by
  obtain ⟨e⟩ := he
  obtain ⟨κ, β, π, -, -, hb, -⟩ := presentationEquiv_refMap e
  refine erasePlain_eq_self_of_not_plain fun k' p' x' hx' hpl => ?_
  obtain ⟨k, p, -, -, hr⟩ := hb hx'
  rw [← h] at hr
  exact (rayRef_keepRays hr).1 (hpl.rename _)

/-- **The conditions of a G-net do not depend on the presentation**: no plain ray, (a), (b), (d)
and (e) (`VariableSide`), (c) (`VariableClasses`), and polar conflicts. -/
theorem gnetConditions_presentationEquivalent_iff (h : Ψ.PresentationEquivalent Ψ') :
    (erasePlain Ψ = Ψ ↔ erasePlain Ψ' = Ψ') ∧ (VariableSide Θ Ψ ↔ VariableSide Θ Ψ') ∧
      (VariableClasses Θ Ψ ↔ VariableClasses Θ Ψ') ∧ (PolarConflict Ψ ↔ PolarConflict Ψ') :=
  have h' := presentationEquivalent_symm h
  ⟨⟨fun e => erasePlain_eq_of_presentationEquivalent e h,
      fun e => erasePlain_eq_of_presentationEquivalent e h'⟩,
    ⟨fun s => s.of_presentationEquivalent h, fun s => s.of_presentationEquivalent h'⟩,
    ⟨fun c => VariableClasses.of_presentationEquivalent c h,
      fun c => VariableClasses.of_presentationEquivalent c h'⟩,
    ⟨fun c => PolarConflict.of_presentationEquivalent c h,
      fun c => PolarConflict.of_presentationEquivalent c h'⟩⟩

/-- **A G-net, presented otherwise**: the same conditions hold of any equivalent presentation of
its stars. -/
def GNet.ofPresentationEquivalent (N : GNet Θ) (h : N.stars.PresentationEquivalent Ψ) :
    GNet Θ where
  stars := Ψ
  erased := erasePlain_eq_of_presentationEquivalent N.erased h
  side := N.side.of_presentationEquivalent h
  classes := VariableClasses.of_presentationEquivalent N.classes h
  polar := PolarConflict.of_presentationEquivalent N.polar h

theorem GNet.ofPresentationEquivalent_stars (N : GNet Θ) (h : N.stars.PresentationEquivalent Ψ) :
    (N.ofPresentationEquivalent h).stars = Ψ := rfl

end Invariance

/-! ## Every condition but (e) -/

section Shape

variable {Θ : Placement} {Ψ Ψ' : RawConstellation signature}

/-- **The tree condition, condition (e) of a G-net**, as in `VariableSide.tree`: for every bound `N`
of the keys of the leaves, the star partition is a tree with every union of witness partitions of
the duals. -/
def TreeCondition (Θ : Placement) (Ψ : RawConstellation signature) : Prop :=
  ∀ N, (∀ ℓ, placedSites Θ ℓ → ℓ.key < N) →
    Orth N (DualWitFamily Θ) (starPartition Ψ (placedSign Θ))

/-- **The tree condition against the switchings only**: condition (e) with the switching partitions
of the placement in place of the unions of witness partitions of the duals. For every bound `N` of
the keys of the leaves, the star partition is a tree with every switching partition. -/
def SwitchingTreeCondition (Θ : Placement) (Ψ : RawConstellation signature) : Prop :=
  ∀ N, (∀ ℓ, placedSites Θ ℓ → ℓ.key < N) →
    ∀ S, PlacedSwitchPart Θ S → Tree N S (starPartition Ψ (placedSign Θ))

/-- **The tree condition gives it against the switchings** (Lemma Sw): every switching partition is
a union of witness partitions of the duals (`placedSwitchPart_dualWitFamily`). -/
theorem switchingTreeCondition_of_treeCondition (h : TreeCondition Θ Ψ) :
    SwitchingTreeCondition Θ Ψ :=
  fun N hN _ hS => h N hN _ (placedSwitchPart_dualWitFamily hS)

/-- **A G-shaped constellation with the tree condition is a G-net.** -/
def GNet.ofShape (h : GShape Θ Ψ) (he : TreeCondition Θ Ψ) : GNet Θ where
  stars := Ψ
  erased := h.erased
  side := ⟨h.support, h.side, h.cover, h.vars, h.holds, he⟩
  classes := h.classes
  polar := h.polar

/-- **A G-net satisfies the tree condition, condition (e).** -/
theorem GNet.treeCondition (N : GNet Θ) : TreeCondition Θ N.stars := N.side.tree

/-- **Two G-nets with the same stars are equal**: the rest are proofs. -/
theorem GNet.ext_stars {N N' : GNet Θ} (h : N.stars = N'.stars) : N = N' := by
  cases N
  cases N'
  cases h
  rfl

/-- **The stars of G-nets are the G-shaped constellations with the tree condition.** -/
theorem gnet_iff (Θ : Placement) (Ψ : RawConstellation signature) :
    (∃ N : GNet Θ, N.stars = Ψ) ↔ GShape Θ Ψ ∧ TreeCondition Θ Ψ := by
  constructor
  · rintro ⟨N, rfl⟩
    exact ⟨N.toGShape, N.treeCondition⟩
  · rintro ⟨h, he⟩
    exact ⟨GNet.ofShape h he, rfl⟩

/-- **Being G-shaped does not depend on the presentation.** -/
theorem GShape.of_presentationEquiv (h : GShape Θ Ψ) (e : Ψ.PresentationEquiv Ψ') :
    GShape Θ Ψ' where
  erased := erasePlain_eq_of_presentationEquivalent h.erased ⟨e⟩
  support := support_presentationEquivalent h.support ⟨e⟩
  side := vehicleSide_presentationEquivalent h.side ⟨e⟩
  cover := cover_presentationEquivalent h.cover ⟨e⟩
  vars := VariablePayloads.of_presentationEquivalent h.vars ⟨e⟩
  holds := holds_presentationEquivalent h.holds ⟨e⟩
  classes := VariableClasses.of_presentationEquivalent h.classes ⟨e⟩
  polar := PolarConflict.of_presentationEquivalent h.polar ⟨e⟩

/-- **The tree condition does not depend on the presentation**: it is a statement about the star
partition (`starPartition_presentationEquivalent`). -/
theorem TreeCondition.of_presentationEquiv (h : TreeCondition Θ Ψ) (e : Ψ.PresentationEquiv Ψ') :
    TreeCondition Θ Ψ' :=
  fun N hN => by
    rw [starPartition_presentationEquivalent ⟨e⟩]
    exact h N hN

end Shape

end TranscendentalSyntax.MLL.LocalisedStellar
