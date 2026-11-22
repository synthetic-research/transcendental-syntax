import Calibration.MatchingExamples
import TranscendentalSyntax.ExecutionIdempotence
import TranscendentalSyntax.WireFusion

/-!
# Fusing a cut star into its partner

Calibrations of `WireFusion`, on `MatchingExamples`' path
`ΦK g₁ g₂ = [a(X), +c(p(g₁(X)))] + [−c(p(X)), −c(q(X))] + [+c(q(g₂(X))), b(X)]` for `{±c}`.
Its middle star is a wire: two rays with the one variable `X`, each with one partner. Fusing
it into its left partner, along `X = g₁(X)`, gives
`ΦF g₁ g₂ = [a(X), −c(q(g₁(X)))] + [+c(q(g₂(X))), b(X)]` (`ΦF`, by `fuseWireAt`).

- **Every condition of a fusion but the identification holds**, for any `g₁` and `g₂`: the
  identification is the only hypothesis left (`wireFusion_of_identification`). It asks that the
  ray `+c(q(g₂(X)))` dual to `y = −c(q(X))` be dual to `y′ = −c(q(g₁(X)))`, which holds exactly
  when `g₁ = g₂` (`identification_iff`).
- **With one symbol `g`**, the cut star's case, the fusion holds (`cutStar_wireFusion`), so the
  correct saturated classes of `ΦK g g` and `ΦF g g` correspond one to one
  (`cutStar_classBijection`).
- **With two symbols, the classes change** (`mismatch_changes_classes`): `ΦK g₁ g₂` has no
  correct saturated class (`MatchingExamples.mismatch_no_diagram`, its two links being jointly
  inconsistent), while `ΦF g₁ g₂` has no link at all, so each of its two stars is a class
  (`ExecutionIdempotence`'s `unlinkedCensus`). So a fusion does not keep the classes without
  the identification, and `WireFusion` cannot drop it.

Scope: the ray-injective reconstruction of ES2022's execution, counting classes, with no MGU
hypothesis.
-/

namespace TranscendentalSyntax.SourceStellar.WireFusionExamples

open MatchingExamples

/-- The wire's ray at `px = 0`, `x = −c(p(X))`. -/
abbrev xK : Term σ := col false (sym 5 X)

/-- The wire's ray at `py = 1`, `y = −c(q(X))`. -/
abbrev yK : Term σ := col false (sym 6 X)

/-- The partner of `x`, `z = +c(p(g₁(X)))`, at the position `1` of the star `0`. -/
abbrev zK (g₁ : Nat) : Term σ := col true (sym 5 (sym g₁ X))

/-- The ray put in place of `z`, `y′ = y[X := g₁(X)] = −c(q(g₁(X)))`. -/
abbrev yF (g₁ : Nat) : Term σ := wireFusedRay yK (sym g₁ X)

theorem yF_eq (g₁ : Nat) : yF g₁ = col false (sym 6 (sym g₁ X)) := rfl

/-- **The fused constellation** `[a(X), −c(q(g₁(X)))] + [+c(q(g₂(X))), b(X)]`: the wire at `1`
removed, its partner at `0` with `y′` at the position `1`. -/
abbrev ΦF (g₁ g₂ : Nat) : RawConstellation σ := (ΦK g₁ g₂).fuseWireAt 1 0 1 (yF g₁)

variable {g₁ g₂ : Nat}

/-- The ray of `ΦK` at a star and a position. -/
theorem ΦK_ref (i n : Nat) (hi : i < 3) (hn : n < 2) :
    (ΦK g₁ g₂).rayRef i n = some (rayK g₁ g₂ i n) :=
  (canon 3 (rayK g₁ g₂) i n hi hn).rayRef_eq

/-- **The identification for this wire**: every ray dual to `y` is dual to `y′`. -/
def Identification (g₁ g₂ : Nat) : Prop :=
  ∀ {j : Nat} (s : IndexedRay (ΦK g₁ g₂) j), Dual Sel yK s.value → Dual Sel (yF g₁) s.value

/-- **Every condition of `WireFusion` holds but the identification**, which is the hypothesis. -/
theorem wireFusion_of_identification (hid : Identification g₁ g₂) :
    (ΦK g₁ g₂).WireFusion (ΦF g₁ g₂) Sel 1 0 1 0 1 0 xK yK (zK g₁) (sym g₁ X) :=
  RawConstellation.WireFusion.of_fuseWireAt (by decide) (by decide) rfl
    (ΦK_ref 1 0 (by decide) (by decide)) (ΦK_ref 1 1 (by decide) (by decide))
    (ΦK_ref 0 1 (by decide) (by decide)) dualKp.symm cut_uniquePartners.atMostOnePartner
    (hasVar_col.mpr (hasVar_sym.mpr (hasVar_X.mpr rfl)))
    (fun _ h => hasVar_X.mp (hasVar_sym.mp (hasVar_col.mp h)))
    (fun _ h => hasVar_X.mp (hasVar_sym.mp (hasVar_col.mp h)))
    (PlainTerm.app _ _ fun _ => PlainTerm.var 0) rfl hid

/-- `−c(q(g₁(X)))` and `+c(q(g₂(X)))` are dual exactly when `g₁ = g₂`. -/
theorem dual_yF_iff :
    Dual Sel (yF g₁) (col true (sym 6 (sym g₂ X))) ↔ g₁ = g₂ := by
  constructor
  · rintro ⟨-, -, θ, hθ⟩
    have h1 := congrFun (eq_of_heq (Term.app.inj hθ).2) ⟨0, Nat.zero_lt_one⟩
    have h2 := congrFun (eq_of_heq (Term.app.inj h1).2) ⟨0, Nat.zero_lt_one⟩
    have hh := (Term.app.inj h2).1
    change Head.plain g₁ = Head.plain g₂ at hh
    injection hh
  · rintro rfl
    exact ⟨Or.inl rfl, Or.inl rfl, fun _ => X, rfl⟩

/-- **The identification holds exactly when the two symbols are one**: the only ray dual to `y`
is `+c(q(g₂(X)))`. -/
theorem identification_iff : Identification g₁ g₂ ↔ g₁ = g₂ := by
  constructor
  · intro hid
    exact dual_yF_iff.mp (hid _ (dualKq_canon (g₁ := g₁) (g₂ := g₂)))
  · rintro rfl
    intro j s hd
    obtain ⟨hj, hm, hv⟩ := ray_cases s
    rw [hv] at hd ⊢
    have hk := (dual_iff_linkKindK (i := 1) (n := 1) (by decide) ⟨hj, hm⟩).mp hd
    unfold LinkKindK at hk
    obtain ⟨rfl, hq⟩ : j = 2 ∧ s.index.val = 0 := by omega
    rw [hq]
    exact dual_yF_iff.mpr rfl

/-- **With one symbol `g`, the cut star fuses into its partner.** -/
theorem cutStar_wireFusion (g : Nat) :
    (ΦK g g).WireFusion (ΦF g g) Sel 1 0 1 0 1 0 xK yK (zK g) (sym g X) :=
  wireFusion_of_identification (identification_iff.mpr rfl)

/-- **So the correct saturated classes of `ΦK g g` and of `ΦF g g` correspond one to one.** -/
noncomputable def cutStar_classBijection (g : Nat) :
    IndexBijection (RayInjectiveCorrectSaturatedDiagram (quotientOfRaw (ΦK g g)) Sel)
      (RayInjectiveCorrectSaturatedDiagram (quotientOfRaw (ΦF g g)) Sel) :=
  (cutStar_wireFusion g).classBijection

/-- **The rays of `ΦF`**: `a(X)` and `−c(q(g₁(X)))` at the star `0`, `+c(q(g₂(X)))` and `b(X)`
at the star `2`. -/
theorem ΦF_ref {j q : Nat} {v : Term σ} (h : (ΦF g₁ g₂).rayRef j q = some v) :
    v = sym 7 X ∨ v = yF g₁ ∨ v = col true (sym 6 (sym g₂ X)) ∨ v = sym 8 X := by
  rw [RawConstellation.rayRef_fuseWireAt _ _ _ (by decide)] at h
  by_cases hj : j = 1
  · rw [ite_eq_left hj] at h
    cases h
  · rw [ite_eq_right hj] at h
    by_cases hm : j = 0 ∧ q = 1
    · rw [ite_eq_left hm, ΦK_ref 0 1 (by decide) (by decide)] at h
      exact .inr (.inl (Option.some.inj h).symm)
    · rw [ite_eq_right hm] at h
      obtain ⟨r, hr, rfl⟩ := RawConstellation.exists_ray_of_rayRef h
      obtain ⟨hi, hn, hv⟩ := ray_cases r
      rw [hv, hr]
      obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by omega
      · obtain rfl : q = 0 := by omega
        exact .inl rfl
      · exact (hj rfl).elim
      · obtain rfl | rfl : q = 0 ∨ q = 1 := by omega
        · exact .inr (.inr (.inl rfl))
        · exact .inr (.inr (.inr rfl))

/-- **With two symbols, `ΦF` has no link**: its two coloured rays do not unify. -/
theorem ΦF_unlinked (hg : g₁ ≠ g₂) : DependencyEdge (ΦF g₁ g₂) Sel → False := by
  intro d
  have hd := d.dual
  rcases ΦF_ref d.left.rayRef_eq with hl | hl | hl | hl <;>
    rcases ΦF_ref d.right.rayRef_eq with hr | hr | hr | hr <;> rw [hl, hr] at hd
  all_goals first
    | exact not_selected_sym _ hd.1
    | exact not_selected_sym _ hd.2.1
    | exact not_dual_self Sel _ hd
    | exact hg (dual_yF_iff.mp hd)
    | exact hg (dual_yF_iff.mp hd.symm)

/-- **Without the identification, a fusion changes the classes**: for `g₁ ≠ g₂`, `ΦK g₁ g₂` has
no correct saturated class, its two links being jointly inconsistent, but `ΦF g₁ g₂` has one for
each of its stars, having no link. Every other condition of `WireFusion` holds
(`wireFusion_of_identification`); the identification fails (`identification_iff`). -/
theorem mismatch_changes_classes (hg : g₁ ≠ g₂) :
    ¬ Identification g₁ g₂ ∧ (ΦK g₁ g₂).NoClass Sel ∧ ¬ (ΦF g₁ g₂).NoClass Sel :=
  ⟨fun hid => hg (identification_iff.mp hid), mismatch_no_diagram hg,
    fun hno => hno ((unlinkedCensus (ΦF_unlinked hg)).backward ⟨0, rfl⟩)⟩

end TranscendentalSyntax.SourceStellar.WireFusionExamples
