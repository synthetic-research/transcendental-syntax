import Experiments.LocalisedStellar.ErasureCongruence
import Experiments.LocalisedStellar.DefinableArrows

/-!
# The localised stellar model: a padded axiom vehicle that no test separates

On `⊢ Xᵢ, Xᵢ^⊥`, a provable sequent (`axiomSequent_provable`: the axiom, with no MIX), two
inhabitants: the axiom vehicle `Φ`, the one wire `[+0(X), −1(X)]` (`wire (0, []) (1, [])`), and the
padded vehicle `Ψ t` (`paddedVehicle t`), the same star with a plain ray `t` appended,
`[+0(X), −1(X), t]`. In the localised stellar model ((V0) in #58, C3). Like the rest of the model,
this is an experimental alternative in the blueprint's sense (role X), not ES2022 as printed; (c)
stays the established reconstruction in the main library.

**Results**, for every plain term `t`.
- Both are members of `⟦⊢ Xᵢ, Xᵢ^⊥⟧ᵒ` (`axiomVehicle_mem_sequent`, `paddedVehicle_mem`) and
  admissible arrows over its root placement (`axiomVehicle_definable`,
  `paddedVehicle_isAdmissibleArrow`).
- `Φ` is a definable arrow there, the canonical identity (`axiomVehicle_definable`). `Ψ t` is not
  definable over any placement, nor is anything equal to it up to `~ps`: its star has three rays,
  so it is not wire-shaped (`paddedVehicle_not_wireShaped`, `paddedVehicle_not_definable`,
  `paddedVehicle_plainSite_not_definable`).
- Erasing its plain ray gives `Φ` back, as an equality of constellations
  (`erasePlain_paddedVehicle`), so for every `L` and `T`, `Orthogonal L T Φ ↔ Orthogonal L T (Ψ t)`
  (`orthogonal_paddedVehicle_iff`).

**No family of tests separates the definable inhabitants** (`not_separatesDefinable`): under the
model's orthogonality, a family of tests that every definable inhabitant passes is passed by
`Ψ (.var 1)` too, which is admissible and not definable. A test is a site predicate `L` with a
constellation `T`, passed by `Φ` when `Orthogonal L T Φ`; the families are arbitrary
(`SeparatesDefinable`).

**Nor does any context**, under `hMGU` (`paddedVehicle_context_iff`): `Φ` has no plain ray
(`erasePlain_wire`), so `Φ` and `Ψ t` are `~E` (`erasedEquivalent_paddedVehicle`), and the contexts
of `LocalisedStellar.ErasureCongruence`, tested by orthogonality, do not separate them.

**What the obstruction concerns.** The model's orthogonality, which does not see plain rays, and
definability up to `~ps`, which does. Up to `~ps` the two vehicles differ: `Φ` is definable and
nothing equal to `Ψ t` up to `~ps` is (`axiomVehicle_definable`,
`paddedVehicle_plainSite_not_definable`). Up to `~E` they are one. `~ps` stays the reference
equality of definability.

**What it does not say.** Only `Orthogonal` of `LocalisedStellar.Core` is considered. Nothing is
claimed for another orthogonality, for instance one that sees plain rays, nor for another sequent
or another padding.

**Its contract here** (stated in full in `LocalisedStellar.Core`): that of
`LocalisedStellar.PlainRayErasure`, `LocalisedStellar.ErasureCongruence` and
`LocalisedStellar.DefinableArrows`, through their theorems.

**Changes from the research proofs.** The statements of the sections `Padded` and `Separation` of
the probe `Probe/PolycategoryPaddedVehicle.lean` and of the section on the padded vehicle of
`Probe/PolycategoryErasedCut.lean`, of branch `research/c3-v0-profiles` at 2a1c06f (the same files
at `research/c3-v0-multiplicative` 97f7640), unchanged but for the names. The probe's
`axiomVehicle_mem` is `axiomVehicle_mem_sequent`, as the main library has an `axiomVehicle_mem`,
and `sameErased_paddedVehicle` is `erasedEquivalent_paddedVehicle`. The probe's `listStar_pair` is
dropped for the main library's, which states the same. `axiomVehicle_definable` is proved by
`etaWires_isDefinableArrow`, as the probe's `etaWires_roots_definable` is not on `main`. The probe's
section on admissibility and the plain rays is in `LocalisedStellar.PlainRayErasure`. Not ported, as
no promoted result uses them: `oneVehicle_ax`, `paddedVehicle_not_plainSite` and
`orthogonal_paddedVehicle_iff_left`. `axiomVehicle_mem_sequent`, `paddedVehicle_mem` and
`paddedVehicle_plainSite_not_definable` are ported here, though only a later layer of the promotion
uses them.

**Scope.** The localised, restricted reconstruction of `LocalisedStellar.Core`: counting classes, on
the library's ray-injective execution, #292's linear base and stable sites. Not ES2022 as printed,
and no equivalence with ES2022's semantics is claimed. MLL without units.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar

open SourceStellar

/-! ## The axiom vehicle and the padded one -/

section Padded

variable (i : Nat) {t : Term signature}

/-- **The axiom vehicle is a member of `⟦⊢ Xᵢ, Xᵢ^⊥⟧ᵒ`** (`oneVehicle_mem_sequent`; the axiom has
no MIX). -/
theorem axiomVehicle_mem_sequent : sequent [.atom i, .negAtom i] (wire (0, []) (1, [])) :=
  oneVehicle_mem_sequent (Derivation.ax i) trivial

/-- **And a definable arrow over its root placement**: it is the canonical identity of `Xᵢ` at the
roots (`etaWires_isDefinableArrow`). -/
theorem axiomVehicle_definable :
    IsDefinableArrow (rootPlacement [.atom i, .negAtom i] 0) (wire (0, []) (1, [])) :=
  etaWires_isDefinableArrow (.negAtom i) (x := (0, [])) (y := (1, [])) (apart_of_index (by decide))

/-- **The padded vehicle**: the axiom star with the plain ray `t` appended, `[+0(X), −1(X), t]`. -/
noncomputable def paddedVehicle (t : Term signature) : RawConstellation signature :=
  RawConstellation.ofList
    [listStar [stableRay true (.address (0, [])), stableRay false (.address (1, [])), t]]

/-- **Erasing its plain ray gives the axiom vehicle back**, as an equality of constellations. -/
theorem erasePlain_paddedVehicle (ht : PlainTerm t) :
    erasePlain (paddedVehicle t) = wire (0, []) (1, []) := by
  funext k
  cases k with
  | zero =>
      have h₀ : ¬ PlainTerm (stableRay true (.address ((0, []) : SequentVertex)) :
        Term signature) := siteRay_not_plain
      have h₁ : ¬ PlainTerm (stableRay false (.address ((1, []) : SequentVertex)) :
        Term signature) := siteRay_not_plain
      show Option.map _ (some _) = some (oneLinkStar (0, []) (1, []))
      simp only [Option.map_some, ofFn_listStar, List.filter_cons, List.filter_nil, h₀, h₁, ht,
        decide_true, decide_false, not_true_eq_false, not_false_eq_true, ite_true, ite_false,
        Bool.false_eq_true, listStar_pair]
      rfl
  | succ k => rfl

/-- **The padded vehicle is a member of `⟦⊢ Xᵢ, Xᵢ^⊥⟧ᵒ`**: membership does not see the plain
rays. -/
theorem paddedVehicle_mem (ht : PlainTerm t) : sequent [.atom i, .negAtom i] (paddedVehicle t) :=
  (placed_erasePlain_iff _ _).mpr
    (by rw [erasePlain_paddedVehicle ht]; exact axiomVehicle_mem_sequent i)

/-- **And an admissible arrow over its root placement.** -/
theorem paddedVehicle_isAdmissibleArrow (ht : PlainTerm t) :
    IsAdmissibleArrow (rootPlacement [.atom i, .negAtom i] 0) (paddedVehicle t) :=
  isAdmissibleArrow_erasePlain_iff.mp
    (by rw [erasePlain_paddedVehicle ht]; exact (axiomVehicle_definable i).admissible)

/-- **It is not wire-shaped**: its star has three rays. -/
theorem paddedVehicle_not_wireShaped (t : Term signature) : ¬ WireShaped (paddedVehicle t) := by
  intro h
  obtain ⟨b, ℓ, ℓ', x, hs⟩ := h 0 _ rfl
  exact absurd (congrArg Sigma.fst hs) (by simp [listStar, binaryStar])

/-- **So it is not a definable arrow**, over any placement. -/
theorem paddedVehicle_not_definable {Θ : Placement} (t : Term signature) :
    ¬ IsDefinableArrow Θ (paddedVehicle t) :=
  fun h => paddedVehicle_not_wireShaped t h.wires

/-- **Nor is anything equal to it up to the sites of plain rays** (`wireShaped_plainSite`). -/
theorem paddedVehicle_plainSite_not_definable {Θ : Placement} {Φ' : RawConstellation signature}
    (e : PlainSiteEquivalent (paddedVehicle t) Φ') : ¬ IsDefinableArrow Θ Φ' :=
  fun h => paddedVehicle_not_wireShaped t ((wireShaped_plainSite e).mpr h.wires)

/-- **No test tells them apart**: for every `L` and `T`, the axiom vehicle is orthogonal to `T`
exactly when the padded one is (`orthogonal_erasePlain_iff`). -/
theorem orthogonal_paddedVehicle_iff (ht : PlainTerm t) (L : StableSite → Prop)
    (T : RawConstellation signature) :
    Orthogonal L T (wire (0, []) (1, [])) ↔ Orthogonal L T (paddedVehicle t) := by
  rw [orthogonal_erasePlain_iff L T (paddedVehicle t), erasePlain_paddedVehicle ht]

end Padded

/-! ## No family of tests separates the definable inhabitants -/

section Separation

/-- **A family of tests `𝒯` separates the definable inhabitants of `Θ`** from its admissible,
non-definable ones, under the existing orthogonality: every definable arrow over `Θ` passes every
test of `𝒯`, and every admissible arrow over `Θ` that is not definable fails one. A test is a site
predicate `L` with a constellation `T`; `Φ` passes it when `Orthogonal L T Φ`. -/
def SeparatesDefinable (Θ : Placement)
    (𝒯 : (StableSite → Prop) → RawConstellation signature → Prop) : Prop :=
  (∀ Φ, IsDefinableArrow Θ Φ → ∀ L T, 𝒯 L T → Orthogonal L T Φ) ∧
    ∀ Ψ, IsAdmissibleArrow Θ Ψ → ¬ IsDefinableArrow Θ Ψ → ∃ L T, 𝒯 L T ∧ ¬ Orthogonal L T Ψ

/-- **The sequent is provable, without MIX**: the axiom. -/
theorem axiomSequent_provable (i : Nat) : ∃ d : Derivation [.atom i, .negAtom i], d.MixFree :=
  ⟨.ax i, trivial⟩

/-- **The conclusion of P9 (d′)**: under the existing orthogonality, no family of tests separates
the definable inhabitants of `⊢ Xᵢ, Xᵢ^⊥` from its admissible, non-definable ones. The padded
vehicle `[+0(X), −1(X), Y]` is admissible and not definable, and passes every test that the
axiom vehicle passes. -/
theorem not_separatesDefinable (i : Nat)
    (𝒯 : (StableSite → Prop) → RawConstellation signature → Prop) :
    ¬ SeparatesDefinable (rootPlacement [.atom i, .negAtom i] 0) 𝒯 := by
  rintro ⟨hdef, hsep⟩
  obtain ⟨L, T, hT, hn⟩ := hsep (paddedVehicle (.var 1))
    (paddedVehicle_isAdmissibleArrow i (.var 1)) (paddedVehicle_not_definable _)
  exact hn ((orthogonal_paddedVehicle_iff (.var 1) L T).mp
    (hdef _ (axiomVehicle_definable i) L T hT))

end Separation

/-! ## The padded axiom vehicle, in every context -/

section Contexts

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
theorem erasedEquivalent_paddedVehicle (ht : PlainTerm t) :
    ErasedEquivalent (wire (0, []) (1, [])) (paddedVehicle t) := by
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
  orthogonal_context_iff hMGU steps (erasedEquivalent_paddedVehicle ht) L T

end Contexts

end TranscendentalSyntax.MLL.LocalisedStellar
