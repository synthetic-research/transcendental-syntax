import Probe.PolycategoryStar
import Probe.ResidualErasure

/-!
# Probe (research only, #58 C3): a padded axiom vehicle that no test tells apart (P9 d′)

Track P, stage P9 (d′). On `⊢ Xᵢ, Xᵢ^⊥`, a provable sequent (the axiom `Derivation.ax i`, with no
MIX), two inhabitants:
- `Φ`, the axiom vehicle `wire (0, []) (1, [])`: the one-wire star `[+0(X), −1(X)]`;
- `Ψ t` (`paddedVehicle t`): the same star with one plain ray `t` appended, `[+0(X), −1(X), t]`.

**Results** [Lean], for every plain term `t`:
- both are members of `⟦⊢ Xᵢ, Xᵢ^⊥⟧ᵒ` (`axiomVehicle_mem`, `paddedVehicle_mem`) and admissible
  arrows over its root placement (`axiomVehicle_definable`, `paddedVehicle_isAdmissibleArrow`);
- `Φ` is definable (`axiomVehicle_definable`, from P8's `etaWires_roots_definable`); `Ψ t` is not,
  since its star has three rays and so is not wire-shaped (`paddedVehicle_not_wireShaped`,
  `paddedVehicle_not_definable`);
- `erasePlain (Ψ t) = Φ`, an equality of constellations (`erasePlain_paddedVehicle`);
- for every `L` and `T`, `Orthogonal L T Φ ↔ Orthogonal L T (Ψ t)` (`orthogonal_paddedVehicle_iff`,
  from track A's `orthogonal_erasePlain_iff`), and the same with the test second
  (`orthogonal_paddedVehicle_iff_left`).
The membership and admissibility of `Ψ t` are those of `Φ`, read through `erasePlain`: membership
by track A's `placed_erasePlain_iff`, admissibility because it asks for site rays only, and a site
ray is not plain (`admissibleAt_erasePlain_iff`, `isAdmissibleArrow_erasePlain_iff`).

**Conclusion** (`not_separatesDefinable`) [Lean]. Under the existing orthogonality, no family of
tests separates the definable inhabitants of `⊢ Xᵢ, Xᵢ^⊥` from its admissible, non-definable ones,
although the sequent is provable: a family of tests that every definable inhabitant passes is
passed by `Ψ t` too. A test is a site predicate `L` with a constellation `T`, passed by `Φ` when
`Orthogonal L T Φ`; the families are arbitrary (`SeparatesDefinable`).

**What the obstruction concerns.** Up to an equality that erases plain rays, the padded vehicle is
identified with the definable one: `erasePlain (Ψ t) = Φ`. So the obstruction concerns the current
orthogonality, which does not see plain rays, and definability up to `~ps` (`PlainSiteEquivalent`,
the equality of P7, P8 and P10), which does: up to `~ps`, `Ψ t` and `Φ` are different
(`paddedVehicle_not_plainSite`), and nothing equal to `Ψ t` is definable
(`paddedVehicle_plainSite_not_definable`).

**Not claimed.** Only `Orthogonal` of `Experiments/LocalisedStellar/Core.lean` is considered: the
universe at `L`, and exactly one correct saturated class of `T ⊎ Φ`. Nothing is claimed for another
orthogonality, for instance one that sees plain rays, nor for another sequent or another padding.
Scope: the localised stellar model of `Experiments/LocalisedStellar`, unchanged; MLL without units.
No `hMGU`.
-/

namespace TranscendentalSyntax.MLL.ProbeMultiplicative

open SourceStellar LocalisedStellar
open LocalisedStellar.FrozenCutRelocation (PlainSiteEquivalent)
open ProbeDerivations (WireShaped)
open ProbeFrozenCut (AdmissibleAt HasSiteRay leafCoverage)
open ProbeResidual (erasePlain keepRays orthogonal_erasePlain_iff orthogonal_erasePlain_iff_left
  placed_erasePlain_iff hasSiteRay_keepRays_notPlain ofFn_listStar)

/-! ## Arrows, admissibility and the plain rays -/

section Erase

variable {Θ : Placement} {Φ : RawConstellation signature} {C : Formula} {w : SequentVertex}

/-- **Admissibility at an entry does not see the plain rays**: it asks for site rays, and a site ray
is not plain (`hasSiteRay_keepRays_notPlain`). -/
theorem admissibleAt_erasePlain_iff : AdmissibleAt C w (erasePlain Φ) ↔ AdmissibleAt C w Φ := by
  constructor
  · intro h
    exact ⟨fun π hπ => And.intro hπ (hasSiteRay_keepRays_notPlain.mp (h.complete π hπ).2),
      fun π hπ hr => h.rightSigns π hπ (hasSiteRay_keepRays_notPlain.mpr hr)⟩
  · intro h
    exact ⟨fun π hπ => And.intro hπ (hasSiteRay_keepRays_notPlain.mpr (h.complete π hπ).2),
      fun π hπ hr => h.rightSigns π hπ (hasSiteRay_keepRays_notPlain.mp hr)⟩

/-- **Nor does being an arrow** (`placed_erasePlain_iff`). -/
theorem isArrow_erasePlain_iff : IsArrow Θ (erasePlain Φ) ↔ IsArrow Θ Φ :=
  ⟨fun h => ⟨h.apart, (placed_erasePlain_iff Θ Φ).mpr h.mem⟩,
    fun h => ⟨h.apart, (placed_erasePlain_iff Θ Φ).mp h.mem⟩⟩

/-- **Nor being an admissible arrow.** -/
theorem isAdmissibleArrow_erasePlain_iff :
    IsAdmissibleArrow Θ (erasePlain Φ) ↔ IsAdmissibleArrow Θ Φ :=
  ⟨fun h => ⟨isArrow_erasePlain_iff.mp h.arrow,
      fun c hc => admissibleAt_erasePlain_iff.mp (h.admissible c hc)⟩,
    fun h => ⟨isArrow_erasePlain_iff.mpr h.arrow,
      fun c hc => admissibleAt_erasePlain_iff.mpr (h.admissible c hc)⟩⟩

end Erase

/-! ## The axiom vehicle and the padded one -/

section Padded

variable (i : Nat) {t : Term signature}

/-- **The axiom vehicle is the one wire** `[+0(X), −1(X)]`. -/
theorem oneVehicle_ax : (Derivation.ax i).oneVehicle = wire (0, []) (1, []) := rfl

/-- **The axiom vehicle is a member of `⟦⊢ Xᵢ, Xᵢ^⊥⟧ᵒ`** (`oneVehicle_mem_sequent`; the axiom has
no MIX). -/
theorem axiomVehicle_mem : sequent [.atom i, .negAtom i] (wire (0, []) (1, [])) :=
  oneVehicle_mem_sequent (Derivation.ax i) trivial

/-- **And a definable arrow over its root placement**: it is the canonical identity of `Xᵢ` at the
roots (P8's `etaWires_roots_definable`). -/
theorem axiomVehicle_definable :
    IsDefinableArrow (rootPlacement [.atom i, .negAtom i] 0) (wire (0, []) (1, [])) :=
  etaWires_roots_definable (.atom i)

/-- **The padded vehicle**: the axiom star with the plain ray `t` appended, `[+0(X), −1(X), t]`. -/
noncomputable def paddedVehicle (t : Term signature) : RawConstellation signature :=
  RawConstellation.ofList
    [listStar [stableRay true (.address (0, [])), stableRay false (.address (1, [])), t]]

/-- **A two-ray list star is the binary star.** -/
theorem listStar_pair (a b : Term signature) : listStar [a, b] = binaryStar a b := by
  show (⟨2, fun p => [a, b][p]⟩ : RawStar signature) = ⟨2, fun p => if p.val = 0 then a else b⟩
  congr 1
  funext p
  match p with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl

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
  (placed_erasePlain_iff _ _).mpr (by rw [erasePlain_paddedVehicle ht]; exact axiomVehicle_mem i)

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

/-- **So up to `~ps` the padded vehicle and the axiom vehicle are different.** -/
theorem paddedVehicle_not_plainSite :
    ¬ PlainSiteEquivalent (paddedVehicle t) (wire (0, []) (1, [])) :=
  fun e => paddedVehicle_plainSite_not_definable e (axiomVehicle_definable 0)

/-- **No test tells them apart**: for every `L` and `T`, the axiom vehicle is orthogonal to `T`
exactly when the padded one is (`orthogonal_erasePlain_iff`). -/
theorem orthogonal_paddedVehicle_iff (ht : PlainTerm t) (L : StableSite → Prop)
    (T : RawConstellation signature) :
    Orthogonal L T (wire (0, []) (1, [])) ↔ Orthogonal L T (paddedVehicle t) := by
  rw [orthogonal_erasePlain_iff L T (paddedVehicle t), erasePlain_paddedVehicle ht]

/-- **The same with the test second** (`orthogonal_erasePlain_iff_left`). -/
theorem orthogonal_paddedVehicle_iff_left (ht : PlainTerm t) (L : StableSite → Prop)
    (T : RawConstellation signature) :
    Orthogonal L (wire (0, []) (1, [])) T ↔ Orthogonal L (paddedVehicle t) T := by
  rw [orthogonal_erasePlain_iff_left L (paddedVehicle t) T, erasePlain_paddedVehicle ht]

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

end TranscendentalSyntax.MLL.ProbeMultiplicative
