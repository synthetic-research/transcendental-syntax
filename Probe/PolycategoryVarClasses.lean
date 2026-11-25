import Probe.PolycategoryVarMembers
import Probe.BlockTrees
import Probe.BlockDecomposition

/-!
# Probe (research only, #58 C3): the variable classes of a sign-tested member (track D)

Track D. Every result is [Lean].

**The theorem** (`varClasses_of_signTested`). For every nonempty apart placement `Θ`, every
sign-tested member satisfies track C's condition (c), `VarClasses`: in each star, two site rays with
one variable for payload sit at leaves of one atom index, and they are not both positive unless they
are one ray. So track C's characterisation holds without (c) as a hypothesis
(`signTested_iff_varSide_varClasses`):

  `SignTested Θ Φ ↔ VarSide Θ (E Φ) ∧ VarClasses Θ (E Φ) ∧ PolarConflict (E Φ)`,

for every apart `Θ`, `E` erasing the plain rays.

**The proof.** The patterned test of a placement (`exists_patternedTest`) puts side by side, for
each formula `C` of `Θ`, the patterned witness of `C^⊥` (`exists_formulaWitness_patterned`), a test
of `C` by `interp_dual`. At every leaf it has a ray of the tests' sign (`Interface.witness_cover`);
at a leaf of `Xᵢ` its payload is the ground `i·g ℓ`, for any ground plain `g` chosen per leaf, and
at a leaf of `Xᵢ^⊥` it is `i·y`, `y` a variable. A sign-tested member `Ψ` and this test make a
one-class tree (`oneClassTree_placed`), so one substitution per star solves its links
(`exists_linksSolvedBySubstitutions_of_singleClass`). Every payload of `Ψ` is a variable, so every
ray of `Ψ` is linked to the test's ray at its leaf, and the substitution of a star of `Ψ` sends its
variable `z` to `i·u`, for the index `i` of each leaf where `z` sits, with `u = g ℓ` at a positive
leaf `ℓ`. Two indices of `z` are then one; and with `g` equal to `l·r` at one leaf `ℓ` of `z` and to
`r` elsewhere, a second positive leaf `ℓ'` of `z` would give `g ℓ = g ℓ'`.

Scope: the localised stellar model of `Experiments/LocalisedStellar`, unchanged; MLL without units.
No `hMGU`.
-/

namespace TranscendentalSyntax.MLL.ProbeVarClasses

open SourceStellar LocalisedStellar
open ProbeMultiplicative (VarClasses VarSide PolarConflict SignTested varSide_of_signTested
  signTested_of_varSide isAdmissibleArrow_of_signTest sign_of_admissible not_signTested_nil
  sameErased_erasePlain placed_sameErased_iff orthogonal_sameErased_iff)
open ProbeResidual (erasePlain)
open ProbeBlockDecomposition (oneClassTree_placed placedTests_universe)
open ProbeFormulaAssociativity (placed_memberSign_unique)

/-! ## The patterned test of a placement -/

section Patterned

variable {g : StableSite → Term signature}

/-- **A patterned test of a placement**: the patterned witnesses of the duals of its formulas, side
by side. At every leaf it has a ray of the tests' sign; each of its site rays is at a leaf of a
formula `C` of the placement, with the payload pattern of the leaf's literal in `C^⊥`: `i·g ℓ` at a
leaf of `Xᵢ` in `C` (of `Xᵢ^⊥` in `C^⊥`), and `i·y`, `y` a variable, at a leaf of `Xᵢ^⊥`. -/
theorem exists_patternedTest (hg : ∀ ℓ, Term.Ground (g ℓ)) (hgp : ∀ ℓ, PlainTerm (g ℓ)) :
    ∀ Θ : Placement, PlacedApart Θ → ∃ T, placedTests Θ T ∧
      (∀ ℓ, placedSites Θ ℓ → ∃ k p x, T.rayRef k p = some (siteRay (!placedSign Θ ℓ) ℓ x)) ∧
      ∀ {k p : Nat} {b : Bool} {ℓ : StableSite} {x : Term signature},
        T.rayRef k p = some (siteRay b ℓ x) →
          ∃ C w L v, (C, w) ∈ Θ ∧ LiteralAt C.dual w ℓ L v ∧ PayloadPattern g ℓ L x
  | [], _ => ⟨emptyConstellation signature, rfl, fun _ ⟨_, hc, _⟩ => absurd hc List.not_mem_nil,
      fun {k p b ℓ x} hr => by
        have := RawConstellation.isSome_of_rayRef hr
        simp [emptyConstellation] at this⟩
  | (C, w) :: Θ, h => by
      obtain ⟨T', hT', hcov', hpat'⟩ := exists_patternedTest hg hgp Θ h.tail
      have hσ := hasLeafSigns_dual C w
      have I := interface_interp_of_hasLeafSigns C.dual w hσ
      obtain ⟨W, G, hw, hpat⟩ := exists_formulaWitness_patterned hg hgp C.dual w hσ
      have mW : tests C w W := by rw [← interp_dual]; exact (I.member hw).1
      refine ⟨W.disjointUnion T', ⟨W, T', mW, hT', rfl⟩, fun ℓ hℓ => ?_,
        fun {k p b ℓ x} hr => ?_⟩
      · rw [placedSites_cons] at hℓ
        rcases hℓ with hℓ | hℓ
        · obtain ⟨k, p, x, hx⟩ := I.witness_cover hw (by rw [formulaSites_dual]; exact hℓ)
          refine ⟨2 * k, p, x, ?_⟩
          rw [placedSign_eq_leafSign h List.mem_cons_self hℓ]
          exact ProofStructure.rayRef_even hx
        · obtain ⟨k, p, x, hx⟩ := hcov' ℓ hℓ
          refine ⟨2 * k + 1, p, x, ?_⟩
          rw [placedSign_cons_of_placedSites h hℓ]
          exact rayRef_odd hx
      · rw [RawConstellation.rayRef_disjointUnion] at hr
        split at hr
        · obtain ⟨L, v, hl, hpp⟩ := hpat hr
          exact ⟨C, w, L, v, List.mem_cons_self, hl, hpp⟩
        · obtain ⟨C', w', L, v, hc, hl, hpp⟩ := hpat' hr
          exact ⟨C', w', L, v, List.mem_cons_of_mem _ hc, hl, hpp⟩

end Patterned

/-! ## The variable classes -/

section Classes

variable {Θ : Placement} {Ψ Φ : RawConstellation signature}

/-- **The value of a variable against a patterned test.** Let a sign-tested member `Ψ` and a
patterned test `T` be solved by one substitution `κ` per star. A ray of the star `k` of `Ψ` at a
leaf `x` with the variable `z` makes `κ (2k) z` an index payload `i·u`, `i` the index of `x`, and
`u = g x` when the ray is positive. -/
theorem value_of_patterned {g : StableSite → Term signature} (hg : ∀ ℓ, Term.Ground (g ℓ))
    (hΘ : PlacedApart Θ) (h : SignTested Θ Ψ) {T : RawConstellation signature}
    (hT : placedTests Θ T)
    (hcov : ∀ ℓ, placedSites Θ ℓ → ∃ k p x, T.rayRef k p = some (siteRay (!placedSign Θ ℓ) ℓ x))
    (hpat : ∀ {k p : Nat} {b : Bool} {ℓ : StableSite} {x : Term signature},
      T.rayRef k p = some (siteRay b ℓ x) →
        ∃ C w L v, (C, w) ∈ Θ ∧ LiteralAt C.dual w ℓ L v ∧ PayloadPattern g ℓ L x)
    {κ : Nat → Nat → Term signature}
    (hκ : (Ψ.disjointUnion T).LinksSolvedBySubstitutions selectStable κ)
    {k q z : Nat} {c : Bool} {x : StableSite} (hq : Ψ.rayRef k q = some (siteRay c x (.var z))) :
    ∃ i u, PlacedAtom Θ x i ∧ κ (2 * k) z = dot (indexTerm i) u ∧ (c = true → u = g x) := by
  have ha := isAdmissibleArrow_of_signTest hΘ h.1 h.2
  obtain ⟨hc, hx⟩ := sign_of_admissible hΘ ha hq
  obtain ⟨j, q', t, ht⟩ := hcov x hx
  obtain ⟨C, w, L, v, hC, hl, hpp⟩ := hpat ht
  have pt : PlainTerm t := ((placedTests_located Θ hT).rayRef_siteRay ht).1
  rw [← hc] at ht
  -- the link of the ray with the test's ray at its leaf
  have hd : Dual selectStable (siteRay c x (.var z)) (siteRay (!c) x t) :=
    dual_siteRay_not_right (.var z) pt (unifiable_var z t)
  have hq₂ : (Ψ.disjointUnion T).rayRef (2 * k) q = some (siteRay c x (.var z)) :=
    ProofStructure.rayRef_even hq
  have ht₂ : (Ψ.disjointUnion T).rayRef (2 * j + 1) q' = some (siteRay (!c) x t) :=
    rayRef_odd ht
  obtain ⟨r, -, hrv⟩ := RawConstellation.exists_ray_of_rayRef hq₂
  obtain ⟨s, -, hsv⟩ := RawConstellation.exists_ray_of_rayRef ht₂
  have e := hκ r s (by rw [hrv, hsv]; exact hd)
  rw [hrv, hsv] at e
  have e' : κ (2 * k) z = Term.subst (κ (2 * j + 1)) t :=
    subst_underlying_siteRay_inj (.var z) pt e
  -- the literal of the leaf in `Θ`, and the test's payload there
  have hl' : LiteralAt C w x L.dual v := by
    have := literalAt_dual hl
    rwa [Formula.dual_dual] at this
  cases L with
  | atom i =>
      obtain ⟨y, rfl⟩ := hpp
      refine ⟨i, κ (2 * j + 1) y, .inr ⟨(C, w), hC, v, hl'⟩, ?_, fun hct => ?_⟩
      · rw [e', subst_dot, subst_indexTerm]
        rfl
      · have hs := placedSign_eq_literalSign hΘ ⟨(C, w), hC, v, hl'⟩
        rw [← hc, hct] at hs
        cases hs
  | negAtom i =>
      refine ⟨i, g x, .inl ⟨(C, w), hC, v, hl'⟩, ?_, fun _ => rfl⟩
      rw [e', hpp, subst_eq_self_of_ground (ground_dot_indexTerm i (hg x))]
  | tensor _ _ => exact hpp.elim
  | par _ _ => exact hpp.elim

/-- **Every sign-tested member satisfies (c)**: two rays of a star with one variable sit at leaves
of one atom index, and are one ray if both are positive. -/
theorem varClasses_of_signTested (hΘ : PlacedApart Θ) (hne : Θ ≠ []) (h : SignTested Θ Ψ) :
    VarClasses Θ Ψ := by
  classical
  intro k p p' b b' ℓ ℓ' z hr hr'
  let g : StableSite → Term signature := fun x => if x = ℓ then indexTerm 1 else indexTerm 0
  have hg : ∀ x, Term.Ground (g x) := fun x => by
    show Term.Ground (if x = ℓ then _ else _)
    split <;> exact ground_indexTerm _
  have hgp : ∀ x, PlainTerm (g x) := fun x => by
    show PlainTerm (if x = ℓ then _ else _)
    split <;> exact plainTerm_indexTerm _
  obtain ⟨T, hT, hcov, hpat⟩ := exists_patternedTest hg hgp Θ hΘ
  have O := oneClassTree_placed hΘ hne h.1 hT
  obtain ⟨M, hM⟩ := h.1.1.1.1
  obtain ⟨MT, hMT⟩ := (placedTests_universe hΘ hT).1.1
  obtain ⟨κ, hκ⟩ :=
    RawConstellation.AtMostOnePartner.exists_linksSolvedBySubstitutions_of_singleClass
      (ProofStructure.supportBelow_disjointUnion hM hMT) O.partner O.acyclic O.single O.connected
  obtain ⟨i, u, hi, e, hu⟩ := value_of_patterned hg hΘ h hT hcov hpat hκ hr
  obtain ⟨i', u', hi', e', hu'⟩ := value_of_patterned hg hΘ h hT hcov hpat hκ hr'
  obtain ⟨e₁, e₂⟩ := dot_inj (e.symm.trans e')
  obtain rfl := indexTerm_injective e₁
  refine ⟨⟨i, hi, hi'⟩, fun hb hb' => ?_⟩
  have hgg : g ℓ = g ℓ' := (hu hb).symm.trans (e₂.trans (hu' hb'))
  by_cases hℓ : ℓ' = ℓ
  · subst hℓ hb hb'
    have ha := isAdmissibleArrow_of_signTest hΘ h.1 h.2
    have hs := (sign_of_admissible hΘ ha hr).1
    rw [hs] at hr hr'
    exact congrArg Prod.snd (placed_memberSign_unique hΘ h.1 hr hr')
  · have h₁ : g ℓ = indexTerm 1 := by
      show (if ℓ = ℓ then _ else _) = _
      rw [ite_eq_left rfl]
    have h₂ : g ℓ' = indexTerm 0 := by
      show (if ℓ' = ℓ then _ else _) = _
      rw [ite_eq_right hℓ]
    rw [h₁, h₂] at hgg
    exact absurd (indexTerm_injective hgg) (by decide)

/-- **(c) for the member with its plain rays erased.** -/
theorem varClasses_erasePlain (hΘ : PlacedApart Θ) (hne : Θ ≠ []) (h : SignTested Θ Φ) :
    VarClasses Θ (erasePlain Φ) := by
  have e := sameErased_erasePlain Φ
  have h' : SignTested Θ (erasePlain Φ) :=
    ⟨(placed_sameErased_iff e Θ).mp h.1, (orthogonal_sameErased_iff e _ _).mp h.2⟩
  exact @varClasses_of_signTested Θ (erasePlain Φ) hΘ hne h'

/-- **The sign-tested members, with no hypothesis**: `Φ` is a member that passes the sign test
exactly when `E Φ` satisfies (a), (b), (d) and (e) (`VarSide`), (c) (`VarClasses`), and its stars
are polar conflicts. Every apart placement; on the empty one both sides fail. -/
theorem signTested_iff_varSide_varClasses (hΘ : PlacedApart Θ) :
    SignTested Θ Φ ↔
      VarSide Θ (erasePlain Φ) ∧ VarClasses Θ (erasePlain Φ) ∧ PolarConflict (erasePlain Φ) := by
  constructor
  · intro h
    have hne : Θ ≠ [] := by
      rintro rfl
      exact not_signTested_nil h
    obtain ⟨hv, hp⟩ := varSide_of_signTested hΘ h
    exact ⟨hv, varClasses_erasePlain hΘ hne h, hp⟩
  · rintro ⟨hv, hc, hp⟩
    exact signTested_of_varSide hΘ hv hc hp

end Classes

end TranscendentalSyntax.MLL.ProbeVarClasses
