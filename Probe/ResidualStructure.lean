import Probe.ResidualKernel
import Probe.ResidualAgreement

/-!
# Probe (research only, #58 C3): what `N` does at an entry, without execution (R2, step 5)

The normalisation `N` of `Probe/ArrowNormalisation.lean` cuts an arrow with the canonical identity
at each entry and relocates the entry back. Here it is described with no execution.

**The structural form at an entry** (`structAt`). For an arrow `Φ` with the entry `(B, w)`:
- every star of `Φ` is kept, with its plain rays, its rays at the other entries, and its rays of the
  member sign at the leaves of `B`;
- each ray of the tests' sign at a leaf of `B` (a *wrong-sign* ray) becomes a plain residual: it is
  frozen in place (`freezeBy (wrongColours B w)`);
- for each leaf of `B` where `Φ` has no ray of the member sign (a *missing* leaf, `Covered`), one
  star is added: the wire of that leaf, from `w` to `w` (`wiring B w w`), its ray of the tests' sign
  frozen. It holds a plain residual and the active designated ray at the leaf, which share the one
  variable `X`.
The residuals are the colour-erased rays at their own sites (`Term.underlying`), which
`PlainSiteEquivalent` does not distinguish from any other choice of plain-site symbol.

**The theorem.** `N` at an entry is the structural form, as a presentation (`normAt_structural`),
for every arrow; so `N` at a list of entries, and `N` itself, are the structural form at each entry
in turn (`normList_structural`, `norm_structural`). The core is the frozen cut of a member with one
wiring, with no admissibility (`frozenCut_wiring_structural`), which generalises the I3 lemma
`frozenCut_wiring_equivalent` (the admissible case: nothing is wrong and nothing is missing). The
argument is I3's (`Attached`), made partial (`Covering`):
- *The links* (`Covering.linked`): a wire attaches to the ray of the member sign at its leaf, when
  there is one; a wrong-sign ray links with nothing, since the wire's ray at the leaf has the same
  sign and the member-sign ray there does not unify with it (stage 1's `placed_memberSign_free`).
- *The classes*: the stars of `Φ`, each with the wires of the leaves that it holds, and the wires of
  the missing leaves, alone (`Covering.owner`).
- *The stars*: a star of `Φ` contracts to itself with its member-sign rays at `B` moved to the far
  end of their wires (`relocMember`), its other rays, wrong-sign ones included, unchanged
  (`Covering.star_variant`); a wire alone contracts to itself (`Covering.wire_variant`). Payloads
  and variable sharing are those of `Φ` up to a renaming of each star: the principal solution of the
  class and the explicit one (the identity on `Φ`, the payload of the ray on each attached wire)
  factor through each other.
- *Freezing* then turns the wrong-sign rays and the wires' rays at `w` into plain residuals.
- *Two wirings are one wiring* (`frozenCut_wiring_wiring`, with
  `canonicalIdentity_equivalent_wiring`), and the relocation back undoes the move to the far end.

**Corollaries.**
- The kernel of `N` is the equality of structural forms (`norm_same_iff_structural`).
- The stars of `N` at an entry are those of `Φ` and one per missing leaf there
  (`occurrence_normAt`), and those of `N Φ` are those of `Φ` and one per missing leaf of each entry
  (`occurrence_norm`): `N` adds exactly `d` stars, `d` the number of missing designated leaves. The
  structural form at one entry keeps the coverage of the others (`covered_structAt`).

The equality is a presentation throughout, stronger than the `PlainSiteEquivalent` that was asked
for: the residuals that `N` leaves are the colour-erased rays at the entry's own sites, which is
what `structAt` writes.

Scope: the localised stellar model of `Experiments/LocalisedStellar`, unchanged; MLL without units.
`hMGU` is an argument of the composites.
-/

namespace TranscendentalSyntax.MLL.ProbeResidual

open SourceStellar LocalisedStellar ProbeFrozenCut
open LocalisedStellar.CutWiring (litNeg etaWires)
open LocalisedStellar.TreeExecution (SolvableForest siteColours siteColours_le
  hasSelectedColour_siteRay rayRef_mapRays rayRef_union_even rayRef_union_odd rayRef_union_of_even
  rayRef_union_of_odd isSome_union_of_even isSome_union_of_odd isSome_mapRays contracted
  contractedStar freeCount freePortAt portRef rayRef_portRef noPartner_portRef portRef_inj
  exists_portRef_of_hasVertexAt classOf classOf_eq_iff classOf_hasVertexAt exists_eq_classOf
  eq_classOf linked_of_refs LinksSolved.of_refs freeze freezeRay)
open LocalisedStellar.FrozenCutStages (theta theta_solves theta_factor contractedStar_theta
  rawStar_variant_of_mutual)
open LocalisedStellar.FrozenCutCoherence (frozenCut frozenContraction_equivalent)
open LocalisedStellar.FrozenCutRelocation (PlainSiteEquivalent Moves exists_moves_head)

/-! ## Covered leaves, and the rays of a member at the leaves of a formula -/

section Covering

variable {B : Formula} {w w' : SequentVertex} {Φ : RawConstellation signature}
  {S : StableSite → Prop}

/-- **The leaf numbered `q` of `B` at `w` is covered by `Φ`**: `Φ` has a ray of the member sign
there. -/
def Covered (B : Formula) (w : SequentVertex) (Φ : RawConstellation signature) (q : Nat) : Prop :=
  ∃ π, B.leafRoutes[q]? = some π ∧ HasSiteRay Φ (!litNeg B π) (.address (w.1, w.2 ++ π))

/-- **The rays of `Φ` at the leaves of `B`**, with no admissibility: at a covered leaf, the one ray
of the member sign, its star, position and payload; the rays of the member sign are those; and a ray
of the member sign does not unify with a ray of the tests' sign at the same leaf. -/
structure Covering (B : Formula) (w : SequentVertex) (Φ : RawConstellation signature) where
  star : Nat → Nat
  pos : Nat → Nat
  val : Nat → Term signature
  ray : ∀ {q : Nat} {π : List Branch}, B.leafRoutes[q]? = some π → Covered B w Φ q →
    Φ.rayRef (star q) (pos q) = some (siteRay (!litNeg B π) (.address (w.1, w.2 ++ π)) (val q))
  only : ∀ {q : Nat} {π : List Branch} {k p : Nat} {t : Term signature},
    B.leafRoutes[q]? = some π →
    Φ.rayRef k p = some (siteRay (!litNeg B π) (.address (w.1, w.2 ++ π)) t) →
      Covered B w Φ q ∧ k = star q ∧ p = pos q
  free : ∀ {q : Nat} {π : List Branch} {k p k' p' : Nat} {t t' : Term signature},
    B.leafRoutes[q]? = some π →
    Φ.rayRef k p = some (siteRay (!litNeg B π) (.address (w.1, w.2 ++ π)) t) →
    Φ.rayRef k' p' = some (siteRay (litNeg B π) (.address (w.1, w.2 ++ π)) t') →
      ¬ Unifiable t t'

/-- **Every member has these rays**, at each of its formulas: stage 1's uniqueness of the
member-sign ray at a site, and its freedom from the rays of the other sign there. -/
theorem exists_covering {Θ : Placement} (hΘ : PlacedApart Θ) (hΦ : placed Θ Φ)
    (hc : (B, w) ∈ Θ) : Nonempty (Covering B w Φ) := by
  classical
  have key : ∀ q : Nat, ∃ r : Nat × Nat × Term signature, ∀ π, B.leafRoutes[q]? = some π →
      Covered B w Φ q →
        Φ.rayRef r.1 r.2.1 = some (siteRay (!litNeg B π) (.address (w.1, w.2 ++ π)) r.2.2) := by
    intro q
    by_cases hcov : Covered B w Φ q
    · obtain ⟨π, hπ, k, p, t, ht⟩ := hcov
      refine ⟨(k, p, t), fun π' hπ' _ => ?_⟩
      rw [hπ] at hπ'
      obtain rfl := Option.some.inj hπ'
      exact ht
    · exact ⟨(0, 0, X), fun _ _ h => absurd h hcov⟩
  obtain ⟨r, hr⟩ := Classical.axiomOfChoice key
  have hsign : ∀ {q : Nat} {π : List Branch}, B.leafRoutes[q]? = some π →
      placedSign Θ (.address (w.1, w.2 ++ π)) = !litNeg B π := fun hq => by
    rw [placedSign_eq_leafSign hΘ hc (formulaSites_of_route B w (List.mem_of_getElem? hq)),
      leafSign_route B w (List.mem_of_getElem? hq)]
  refine ⟨⟨fun q => (r q).1, fun q => (r q).2.1, fun q => (r q).2.2,
    fun hq hcov => hr _ _ hq hcov, ?_, ?_⟩⟩
  · intro q π k p t hq hray
    have hcov : Covered B w Φ q := ⟨π, hq, k, p, t, hray⟩
    have hu := ProbeFormulaAssociativity.placed_memberSign_unique hΘ hΦ
      (ℓ := .address (w.1, w.2 ++ π)) (by rw [hsign hq]; exact hray)
      (by rw [hsign hq]; exact hr q π hq hcov)
    exact ⟨hcov, congrArg Prod.fst hu, congrArg Prod.snd hu⟩
  · intro q π k p k' p' t t' hq hray hwrong
    exact ProbeFormulaAssociativity.placed_memberSign_free hΘ hΦ (ℓ := .address (w.1, w.2 ++ π))
      (by rw [hsign hq]; exact hray) (by rw [hsign hq, Bool.not_not]; exact hwrong)

/-- **The links of `Φ ⊎ wiring`** at the sites of `B` at `w` join the first ray of the wire of a
covered leaf with the ray of `Φ` of the member sign there, and there are no others. -/
theorem Covering.linked (D : Covering B w Φ) (hΦ : Located S Φ)
    (hap : MLL.Apart (Below w) (Below w')) {a b : Nat × Nat} {x y : Term signature}
    (ha : (Φ.disjointUnion (wiring B w w')).rayRef a.1 a.2 = some x)
    (hb : (Φ.disjointUnion (wiring B w w')).rayRef b.1 b.2 = some y)
    (hd : Dual (siteColours (formulaSites B w)) x y) :
    ∃ q π, B.leafRoutes[q]? = some π ∧ Covered B w Φ q ∧
      ((a = (2 * D.star q, D.pos q) ∧ b = (2 * q + 1, 0) ∧
          x = siteRay (!litNeg B π) (.address (w.1, w.2 ++ π)) (D.val q) ∧
          y = siteRay (litNeg B π) (.address (w.1, w.2 ++ π)) X) ∨
        (b = (2 * D.star q, D.pos q) ∧ a = (2 * q + 1, 0) ∧
          y = siteRay (!litNeg B π) (.address (w.1, w.2 ++ π)) (D.val q) ∧
          x = siteRay (litNeg B π) (.address (w.1, w.2 ++ π)) X)) := by
  -- a ray of `Φ` linked with a ray of the wiring
  have main : ∀ {a b : Nat × Nat} {x y : Term signature} {i q : Nat}, a.1 = 2 * i →
      Φ.rayRef i a.2 = some x → b.1 = 2 * q + 1 → (wiring B w w').rayRef q b.2 = some y →
      Dual (siteColours (formulaSites B w)) x y →
      ∃ π, B.leafRoutes[q]? = some π ∧ Covered B w Φ q ∧ a = (2 * D.star q, D.pos q) ∧
          b = (2 * q + 1, 0) ∧
          x = siteRay (!litNeg B π) (.address (w.1, w.2 ++ π)) (D.val q) ∧
          y = siteRay (litNeg B π) (.address (w.1, w.2 ++ π)) X := by
    intro a b x y i q ha₁ hx hb₁ hy hd
    obtain ⟨π, hπ, ⟨hp, rfl⟩ | ⟨-, rfl⟩⟩ := rayRef_wiring.mp hy
    · obtain ⟨s, ℓ, t, rfl, ht, -, -⟩ := siteRay_of_selected (hΦ _ _ _ hx) hd.1
      obtain ⟨-, rfl, rfl, -⟩ := (dual_siteColours_iff ht plainTerm_X).mp hd
      obtain ⟨hcov, hk, hp'⟩ := D.only hπ hx
      have hv := D.ray hπ hcov
      rw [← hk, ← hp', hx] at hv
      exact ⟨π, hπ, hcov, Prod.ext (by rw [ha₁, hk]) hp', Prod.ext hb₁ hp, Option.some.inj hv,
        rfl⟩
    · exact absurd ((hasSelectedColour_siteRay plainTerm_X).mp hd.2.1)
        (not_formulaSites_of_apart hap π)
  rcases rayRef_union_wiring ha with ⟨i, hi, hx⟩ | ⟨q, hq, hx⟩ <;>
    rcases rayRef_union_wiring hb with ⟨j, hj, hy⟩ | ⟨q', hq', hy⟩
  · -- both in `Φ`: one of the member sign, one of the tests' sign, which do not unify
    exfalso
    obtain ⟨s, ℓ, t, rfl, ht, -, hℓ⟩ := siteRay_of_selected (hΦ _ _ _ hx) hd.1
    obtain ⟨s', ℓ', t', rfl, ht', -, -⟩ := siteRay_of_selected (hΦ _ _ _ hy) hd.2.1
    obtain ⟨-, hs, rfl, hu⟩ := (dual_siteColours_iff ht ht').mp hd
    obtain ⟨π, hπ, rfl⟩ := (formulaSites_iff_route B w).mp hℓ
    obtain ⟨n, hn⟩ := List.getElem?_of_mem hπ
    by_cases hsd : s = !litNeg B π
    · rw [hsd] at hs hx
      have hs' : s' = litNeg B π := (Bool.not_inj hs).symm
      rw [hs'] at hy
      exact D.free hn hx hy hu
    · have hs₁ : s = litNeg B π := Classical.byContradiction fun h => hsd (Bool.eq_not.mpr h)
      have hs₂ : s' = !litNeg B π := by
        rw [hs₁] at hs
        rw [hs, Bool.not_not]
      rw [hs₁] at hx
      rw [hs₂] at hy
      exact D.free hn hy hx hu.symm
  · obtain ⟨π, hπ, hcov, h₁, h₂, h₃, h₄⟩ := main hi hx hq' hy hd
    exact ⟨q', π, hπ, hcov, .inl ⟨h₁, h₂, h₃, h₄⟩⟩
  · obtain ⟨π, hπ, hcov, h₁, h₂, h₃, h₄⟩ := main hj hy hq hx hd.symm
    exact ⟨q, π, hπ, hcov, .inr ⟨h₁, h₂, h₃, h₄⟩⟩
  · -- both in the wiring: the two rays have one sign
    exfalso
    obtain ⟨π, hπ, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ := rayRef_wiring.mp hx
    · obtain ⟨π', hπ', ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ := rayRef_wiring.mp hy
      · obtain ⟨-, hs, hℓ, -⟩ := (dual_siteColours_iff plainTerm_X plainTerm_X).mp hd
        rw [route_eq_of_address hℓ] at hs
        exact Bool.eq_not.mp hs rfl
      · exact absurd ((hasSelectedColour_siteRay plainTerm_X).mp hd.2.1)
          (not_formulaSites_of_apart hap π')
    · exact absurd ((hasSelectedColour_siteRay plainTerm_X).mp hd.1)
        (not_formulaSites_of_apart hap π)

/-- **The link of the wire of a covered leaf**: its first ray with the ray of `Φ` there. -/
theorem Covering.dual (D : Covering B w Φ) (hΦ : Located S Φ) {q : Nat} {π : List Branch}
    (hπ : B.leafRoutes[q]? = some π) (hcov : Covered B w Φ q) :
    (Φ.disjointUnion (wiring B w w')).rayRef (2 * D.star q) (D.pos q) =
        some (siteRay (!litNeg B π) (.address (w.1, w.2 ++ π)) (D.val q)) ∧
      (Φ.disjointUnion (wiring B w w')).rayRef (2 * q + 1) 0 =
        some (siteRay (litNeg B π) (.address (w.1, w.2 ++ π)) X) ∧
      PlainTerm (D.val q) ∧
      Dual (siteColours (formulaSites B w))
        (siteRay (!litNeg B π) (.address (w.1, w.2 ++ π)) (D.val q))
        (siteRay (litNeg B π) (.address (w.1, w.2 ++ π)) X) := by
  have hv : PlainTerm (D.val q) := (hΦ.rayRef_siteRay (D.ray hπ hcov)).1
  refine ⟨by rw [rayRef_union_even]; exact D.ray hπ hcov, ?_, hv, ?_⟩
  · rw [rayRef_union_odd]
    exact rayRef_wiring.mpr ⟨π, hπ, .inl ⟨rfl, rfl⟩⟩
  · exact (dual_siteColours_iff hv plainTerm_X).mpr
      ⟨formulaSites_of_route B w (List.mem_of_getElem? hπ), rfl, rfl, (unifiable_X _).symm⟩

/-- **The wire of a missing leaf links with nothing**: neither of its rays has a partner. -/
theorem Covering.wire_unlinked (hΦ : Located S Φ) (hap : MLL.Apart (Below w) (Below w'))
    {q : Nat} (hq : ¬ Covered B w Φ q) {p : Nat} {x : Term signature}
    (hx : (Φ.disjointUnion (wiring B w w')).rayRef (2 * q + 1) p = some x) (b : Nat × Nat)
    (y : Term signature) (hy : (Φ.disjointUnion (wiring B w w')).rayRef b.1 b.2 = some y) :
    ¬ Dual (siteColours (formulaSites B w)) x y := by
  intro hd
  rw [rayRef_union_odd] at hx
  obtain ⟨π, hπ, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ := rayRef_wiring.mp hx
  · rcases rayRef_union_wiring hy with ⟨j, -, hy⟩ | ⟨q', -, hy⟩
    · obtain ⟨s, ℓ, t, rfl, ht, -, -⟩ := siteRay_of_selected (hΦ _ _ _ hy) hd.2.1
      obtain ⟨-, hs, rfl, -⟩ := (dual_siteColours_iff plainTerm_X ht).mp hd
      have hs' : s = !litNeg B π := by rw [hs, Bool.not_not]
      exact hq ⟨π, hπ, _, _, t, by rw [← hs']; exact hy⟩
    · obtain ⟨π', hπ', ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ := rayRef_wiring.mp hy
      · obtain ⟨-, hs, hℓ, -⟩ := (dual_siteColours_iff plainTerm_X plainTerm_X).mp hd
        rw [route_eq_of_address hℓ] at hs
        exact Bool.eq_not.mp hs rfl
      · exact absurd ((hasSelectedColour_siteRay plainTerm_X).mp hd.2.1)
          (not_formulaSites_of_apart hap π')
  · exact absurd ((hasSelectedColour_siteRay plainTerm_X).mp hd.1)
      (not_formulaSites_of_apart hap π)

end Covering

/-! ## Moving the member-sign rays at the leaves of a formula -/

section Member

/-- **The colours of the member sign at the leaves of `B` at `w`.** -/
def memberColours (B : Formula) (w : SequentVertex) : Bool → Nat → Prop :=
  fun b f => ∃ π, π ∈ B.leafRoutes ∧ b = !litNeg B π ∧
    f = (StableSite.address (w.1, w.2 ++ π)).colour

/-- **The colours of the tests' sign there**, those of the wrong-sign rays of a member. -/
def wrongColours (B : Formula) (w : SequentVertex) : Bool → Nat → Prop :=
  fun b f => ∃ π, π ∈ B.leafRoutes ∧ b = litNeg B π ∧
    f = (StableSite.address (w.1, w.2 ++ π)).colour

theorem hasSelectedColour_memberColours {B : Formula} {w : SequentVertex} {s : Bool}
    {ℓ : StableSite} {t : Term signature} (ht : PlainTerm t) :
    HasSelectedColour (memberColours B w) (siteRay s ℓ t) ↔
      ∃ π, π ∈ B.leafRoutes ∧ s = !litNeg B π ∧ ℓ = .address (w.1, w.2 ++ π) := by
  unfold siteRay
  rw [hasSelectedColour_colouredBy_iff ht]
  exact exists_congr fun π => and_congr Iff.rfl (and_congr Iff.rfl
    ⟨StableSite.colour_injective, fun h => by rw [h]⟩)

theorem hasSelectedColour_wrongColours {B : Formula} {w : SequentVertex} {s : Bool}
    {ℓ : StableSite} {t : Term signature} (ht : PlainTerm t) :
    HasSelectedColour (wrongColours B w) (siteRay s ℓ t) ↔
      ∃ π, π ∈ B.leafRoutes ∧ s = litNeg B π ∧ ℓ = .address (w.1, w.2 ++ π) := by
  unfold siteRay
  rw [hasSelectedColour_colouredBy_iff ht]
  exact exists_congr fun π => and_congr Iff.rfl (and_congr Iff.rfl
    ⟨StableSite.colour_injective, fun h => by rw [h]⟩)

open Classical in
/-- **The member-sign rays at the leaves of `B` at `w` moved by `ρ`**, the other rays kept. -/
noncomputable def relocMember (ρ : SiteRelocation) (B : Formula) (w : SequentVertex)
    (t : Term signature) : Term signature :=
  if HasSelectedColour (memberColours B w) t then ρ.ray t else t

theorem relocMember_of_not {ρ : SiteRelocation} {B : Formula} {w : SequentVertex}
    {t : Term signature} (h : ¬ HasSelectedColour (memberColours B w) t) :
    relocMember ρ B w t = t := by
  unfold relocMember
  rw [ite_eq_right h]

theorem relocMember_of_sel {ρ : SiteRelocation} {B : Formula} {w : SequentVertex}
    {t : Term signature} (h : HasSelectedColour (memberColours B w) t) :
    relocMember ρ B w t = ρ.ray t := by
  unfold relocMember
  rw [ite_eq_left h]

end Member

/-! ## The contraction of `Φ ⊎ wiring`, with no admissibility -/

section Contract

variable {B : Formula} {w w' : SequentVertex} {Φ : RawConstellation signature}
  {S : StableSite → Prop} {ρ : SiteRelocation} {N : Nat}

open Classical in
/-- **The explicit solution** of the links of `Φ ⊎ wiring`: the identity on the stars of `Φ` and on
the wires of the missing leaves, and on the wire of a covered leaf the payload of the ray there. -/
noncomputable def Covering.solution (D : Covering B w Φ) (n : Nat) : Nat → Term signature :=
  if n % 2 = 0 then Term.var else if Covered B w Φ (n / 2) then fun _ => D.val (n / 2) else Term.var

theorem Covering.solution_even (D : Covering B w Φ) (i : Nat) : D.solution (2 * i) = Term.var := by
  unfold Covering.solution
  rw [ite_eq_left (by omega)]

theorem Covering.solution_odd_cov (D : Covering B w Φ) {q : Nat} (hq : Covered B w Φ q) :
    D.solution (2 * q + 1) = fun _ => D.val q := by
  unfold Covering.solution
  rw [ite_eq_right (by omega), show (2 * q + 1) / 2 = q by omega, ite_eq_left hq]

theorem Covering.solution_odd_miss (D : Covering B w Φ) {q : Nat} (hq : ¬ Covered B w Φ q) :
    D.solution (2 * q + 1) = Term.var := by
  unfold Covering.solution
  rw [ite_eq_right (by omega), show (2 * q + 1) / 2 = q by omega, ite_eq_right hq]

theorem Covering.solution_solves (D : Covering B w Φ) (hΦ : Located S Φ)
    (hap : MLL.Apart (Below w) (Below w')) :
    (Φ.disjointUnion (wiring B w w')).LinksSolvedBySubstitutions (siteColours (formulaSites B w))
      D.solution :=
  LinksSolved.of_refs fun a b x y hx hy hd => by
    obtain ⟨q, π, hπ, hcov, ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩⟩ :=
      D.linked hΦ hap hx hy hd
    all_goals
      have hv := (D.dual (w' := w') hΦ hπ hcov).2.2.1
      simp only [D.solution_even, D.solution_odd_cov hcov]
      rw [subst_underlying_siteRay _ _ _ hv, subst_underlying_siteRay _ _ _ plainTerm_X,
        Term.subst_var]
      rfl

open Classical in
/-- **The star of `Φ ⊎ wiring` that owns a star**: a star of `Φ` owns itself, the wire of a covered
leaf is owned by the star of `Φ` that holds the ray there, and the wire of a missing leaf owns
itself. -/
noncomputable def Covering.owner (D : Covering B w Φ) (n : Nat) : Nat :=
  if n % 2 = 0 then n else if Covered B w Φ (n / 2) then 2 * D.star (n / 2) else n

theorem Covering.owner_even (D : Covering B w Φ) (i : Nat) : D.owner (2 * i) = 2 * i := by
  unfold Covering.owner
  rw [ite_eq_left (by omega)]

theorem Covering.owner_odd_cov (D : Covering B w Φ) {q : Nat} (hq : Covered B w Φ q) :
    D.owner (2 * q + 1) = 2 * D.star q := by
  unfold Covering.owner
  rw [ite_eq_right (by omega), show (2 * q + 1) / 2 = q by omega, ite_eq_left hq]

theorem Covering.owner_odd_miss (D : Covering B w Φ) {q : Nat} (hq : ¬ Covered B w Φ q) :
    D.owner (2 * q + 1) = 2 * q + 1 := by
  unfold Covering.owner
  rw [ite_eq_right (by omega), show (2 * q + 1) / 2 = q by omega, ite_eq_right hq]

/-- **Linked stars have one owner.** -/
theorem Covering.owner_eq_of_reach (D : Covering B w Φ) (hΦ : Located S Φ)
    (hap : MLL.Apart (Below w) (Below w')) {i j : Nat}
    (h : (Φ.disjointUnion (wiring B w w')).LinkReach (siteColours (formulaSites B w)) i j) :
    D.owner i = D.owner j := by
  refine RawConstellation.LinkReach.img_eq (img := D.owner) (fun i j hl => ?_) h
  obtain ⟨r, s, hd⟩ := hl
  obtain ⟨q, π, hπ, hcov, ⟨ha, hb, -, -⟩ | ⟨hb, ha, -, -⟩⟩ := D.linked hΦ hap
    (a := (i, r.index.val)) (b := (j, s.index.val)) r.rayRef_eq s.rayRef_eq hd
  · rw [(Prod.mk.inj ha).1, (Prod.mk.inj hb).1, D.owner_even, D.owner_odd_cov hcov]
  · rw [(Prod.mk.inj ha).1, (Prod.mk.inj hb).1, D.owner_even, D.owner_odd_cov hcov]

/-- **A star is linked to its owner.** -/
theorem Covering.reach_owner (D : Covering B w Φ) (hΦ : Located S Φ) {n : Nat}
    (hn : ((Φ.disjointUnion (wiring B w w')) n).isSome) :
    (Φ.disjointUnion (wiring B w w')).LinkReach (siteColours (formulaSites B w)) n
      (D.owner n) := by
  rcases Nat.mod_two_eq_zero_or_one n with e | e
  · obtain ⟨i, rfl⟩ : ∃ i, n = 2 * i := ⟨n / 2, by omega⟩
    rw [D.owner_even]
    exact .refl
  · obtain ⟨q, rfl⟩ : ∃ q, n = 2 * q + 1 := ⟨n / 2, by omega⟩
    by_cases hcov : Covered B w Φ q
    · rw [D.owner_odd_cov hcov]
      rw [isSome_union_of_odd e, show (2 * q + 1) / 2 = q by omega] at hn
      obtain ⟨π, hπ⟩ := exists_route_of_wiring hn
      obtain ⟨h₁, h₂, -, hd⟩ := D.dual (w' := w') hΦ hπ hcov
      exact RawConstellation.LinkReach.single (linked_of_refs (a := (2 * q + 1, 0))
        (b := (2 * D.star q, D.pos q)) h₂ h₁ hd.symm)
    · rw [D.owner_odd_miss hcov]
      exact .refl

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **The class of a star of `Φ` contracts to the star, with its member-sign rays at `B` moved to
the far end.** Its free rays are the rays of the star off its member-sign rays at `B`, wrong-sign
rays included, and the second rays of the wires attached to those, at the leaves below `w'`. Under
the principal solution they are the star's rays with the member-sign ones relocated, under one
substitution; and the explicit solution gives a substitution back. -/
theorem Covering.star_variant (D : Covering B w Φ) (hΦ : Located S Φ)
    (hap : MLL.Apart (Below w) (Below w'))
    (H : SolvableForest (Φ.disjointUnion (wiring B w w')) (siteColours (formulaSites B w)) N)
    (hmove : ρ.MovesBelow w w') {i : Nat}
    (hi : ((Φ.disjointUnion (wiring B w w')) (2 * i)).isSome) {st : RawStar signature}
    (hst : Φ.mapRays (relocMember ρ B w) i = some st) :
    (contractedStar hMGU (classOf H ⟨2 * i, hi⟩)).Variant st := by
  let d := classOf H ⟨2 * i, hi⟩
  let θ := theta hMGU H (2 * i)
  let g := relocMember ρ B w
  have hrel : ∀ p, (Φ.mapRays g).rayRef i p = (Φ.rayRef i p).map g := fun p =>
    rayRef_mapRays _ _ _ _
  have hst' : ∀ p, (Φ.mapRays g).rayRef i p =
      if h : p < st.1 then some (st.2 ⟨p, h⟩) else none :=
    LocalisedStellar.TreeExecution.rayRef_of_eq hst
  have hpos : ∀ {p : Nat} {x : Term signature}, Φ.rayRef i p = some x →
      ∃ h : p < st.1, st.2 ⟨p, h⟩ = g x := by
    intro p x hx
    have h := hrel p
    rw [hst', hx] at h
    by_cases hp : p < st.1
    · rw [dite_eq_left hp] at h
      exact ⟨hp, Option.some.inj h⟩
    · rw [dite_eq_right hp] at h
      cases h
  -- a free port is at the star `i`, or at the second ray of the wire of a leaf that it covers
  have hport : ∀ g' : Fin (freeCount d), (portRef d g').1 = 2 * i ∨
      ∃ q π, B.leafRoutes[q]? = some π ∧ Covered B w Φ q ∧ portRef d g' = (2 * q + 1, 1) ∧
        D.star q = i := by
    intro g'
    have hocc : ((Φ.disjointUnion (wiring B w w')) (portRef d g').1).isSome :=
      d.onRaw.presentation.map.vertexDefined _
    have hcl : classOf H ⟨(portRef d g').1, hocc⟩ = d :=
      (eq_classOf H (d := d) (o := ⟨(portRef d g').1, hocc⟩)
        ⟨presentedDiagramOver d.onRaw, d.onRaw_class, (freePortAt d g').val.vertex, rfl⟩).symm
    have hown : D.owner (portRef d g').1 = 2 * i := by
      have := D.owner_eq_of_reach hΦ hap ((classOf_eq_iff H _ _).mp hcl)
      rwa [D.owner_even] at this
    rcases rayRef_union_wiring (rayRef_portRef d g') with ⟨j, hj, -⟩ | ⟨q, hq, hx⟩
    · rw [hj, D.owner_even] at hown
      exact .inl (by rw [hj, hown])
    · by_cases hcov : Covered B w Φ q
      · rw [hq, D.owner_odd_cov hcov] at hown
        have hsq : D.star q = i := by omega
        obtain ⟨π, hπ, ⟨hp, -⟩ | ⟨hp, -⟩⟩ := rayRef_wiring.mp hx
        · exfalso
          obtain ⟨h₁, h₂, -, hd⟩ := D.dual (w' := w') hΦ hπ hcov
          have e : portRef d g' = (2 * q + 1, 0) := Prod.ext hq hp
          exact noPartner_portRef d g' (b := (2 * D.star q, D.pos q)) (by rw [e]; exact h₂) h₁
            hd.symm
        · exact .inr ⟨q, π, hπ, hcov, Prod.ext hq hp, hsq⟩
      · rw [hq, D.owner_odd_miss hcov] at hown
        omega
  -- the position of the star that a free port stands for
  let G : Fin (freeCount d) → Nat := fun g' =>
    if (portRef d g').1 % 2 = 0 then (portRef d g').2 else D.pos ((portRef d g').1 / 2)
  have hGe : ∀ g', (portRef d g').1 = 2 * i → G g' = (portRef d g').2 := fun g' h => by
    show (if _ then _ else _) = _
    rw [ite_eq_left (by omega)]
  have hGo : ∀ g' q, portRef d g' = (2 * q + 1, 1) → G g' = D.pos q := fun g' q h => by
    show (if _ then _ else _) = _
    rw [h, ite_eq_right (by omega)]
    show D.pos ((2 * q + 1) / 2) = _
    rw [show (2 * q + 1) / 2 = q by omega]
  -- the ray at that position, and the ray of the class there
  have hG : ∀ g', ∃ x, Φ.rayRef i (G g') = some x ∧
      (contractedStar hMGU d).2 g' = Term.subst θ (g x) := by
    intro g'
    rcases hport g' with he | ⟨q, π, hπ, hcov, he, hq⟩
    · have hx := rayRef_portRef d g'
      rw [he, rayRef_union_even, ← hGe g' he] at hx
      refine ⟨_, hx, ?_⟩
      have hx' : (Φ.disjointUnion (wiring B w w')).rayRef (portRef d g').1 (portRef d g').2 =
          some _ := rayRef_portRef d g'
      -- a free ray of the star is not a member-sign ray at `B`: those are linked
      have hfixed : g ((presentedDiagramOver d.onRaw).freeRayValue (freePortAt d g')) =
          (presentedDiagramOver d.onRaw).freeRayValue (freePortAt d g') := by
        refine relocMember_of_not fun hsel => ?_
        rcases hΦ _ _ _ hx with ⟨s, ℓ, t, -, ht, e⟩ | hp
        · rw [e] at hsel
          obtain ⟨π', hπ', rfl, rfl⟩ := (hasSelectedColour_memberColours ht).mp hsel
          obtain ⟨q', hq'⟩ := List.getElem?_of_mem hπ'
          rw [e] at hx hx'
          obtain ⟨hcov', hk, hp⟩ := D.only hq' hx
          obtain ⟨h₁, h₂, -, hd⟩ := D.dual (w' := w') hΦ hq' hcov'
          have hv := D.ray hq' hcov'
          rw [← hk, ← hp, hx] at hv
          rw [Option.some.inj hv] at hx'
          exact noPartner_portRef d g' hx' (b := (2 * q' + 1, 0)) h₂ hd
        · exact PlainTerm.not_hasSelectedColour hp hsel
      rw [hfixed, contractedStar_theta hMGU H d g' hx', he]
    · rw [hGo g' q he]
      refine ⟨_, hq ▸ D.ray hπ hcov, ?_⟩
      obtain ⟨h₁, h₂, hv, hd⟩ := D.dual (w' := w') hΦ hπ hcov
      have hy : (Φ.disjointUnion (wiring B w w')).rayRef (portRef d g').1 (portRef d g').2 =
          some (siteRay (!litNeg B π) (.address (w'.1, w'.2 ++ π)) X) := by
        rw [he, rayRef_union_odd]
        exact rayRef_wiring.mpr ⟨π, hπ, .inr ⟨rfl, rfl⟩⟩
      have hθ := subst_underlying_siteRay_inj hv plainTerm_X
        (theta_solves hMGU H (a := (2 * D.star q, D.pos q)) (b := (2 * q + 1, 0)) h₁ h₂ hd)
      have hsel : HasSelectedColour (memberColours B w)
          (siteRay (!litNeg B π) (.address (w.1, w.2 ++ π)) (D.val q)) :=
        (hasSelectedColour_memberColours hv).mpr ⟨π, List.mem_of_getElem? hπ, rfl, rfl⟩
      have hg : g (siteRay (!litNeg B π) (.address (w.1, w.2 ++ π)) (D.val q)) =
          ρ.ray (siteRay (!litNeg B π) (.address (w.1, w.2 ++ π)) (D.val q)) :=
        relocMember_of_sel hsel
      rw [contractedStar_theta hMGU H d g' hy, he, hg, relocate_siteRay, hmove π]
      show siteRay _ _ (Term.subst (theta hMGU H (2 * q + 1)) X) =
        siteRay _ _ (Term.subst θ (D.val q))
      rw [← hθ]
      show siteRay _ _ (Term.subst (theta hMGU H (2 * D.star q)) (D.val q)) = _
      rw [hq]
  -- the correspondence of the rays
  let F : Fin (freeCount d) → Fin st.1 := fun g' =>
    ⟨G g', (hpos (Classical.choose_spec (hG g')).1).1⟩
  have hF : ∀ g', (contractedStar hMGU d).2 g' = Term.subst θ (st.2 (F g')) := by
    intro g'
    obtain ⟨hx, hc⟩ := Classical.choose_spec (hG g')
    rw [hc, ← (hpos hx).2]
  have hlink : ∀ g' q π, B.leafRoutes[q]? = some π → Covered B w Φ q →
      portRef d g' ≠ (2 * D.star q, D.pos q) := by
    intro g' q π hπ hcov e
    obtain ⟨h₁, h₂, -, hd⟩ := D.dual (w' := w') hΦ hπ hcov
    exact noPartner_portRef d g' (b := (2 * q + 1, 0)) (by rw [e]; exact h₁) h₂ hd
  have hinj : Function.Injective F := by
    intro g₁ g₂ e
    have e' : G g₁ = G g₂ := congrArg Fin.val e
    refine Fin.ext (portRef_inj H ?_).2
    rcases hport g₁ with h | ⟨q, π, hπ, hcov, h, hq⟩ <;>
      rcases hport g₂ with h' | ⟨q', π', hπ', hcov', h', hq'⟩
    · rw [hGe g₁ h, hGe g₂ h'] at e'
      exact Prod.ext (h.trans h'.symm) e'
    · rw [hGe g₁ h, hGo g₂ q' h'] at e'
      exact absurd (Prod.ext (by rw [h, hq']) e') (hlink g₁ q' π' hπ' hcov')
    · rw [hGo g₁ q h, hGe g₂ h'] at e'
      exact absurd (Prod.ext (by rw [h', hq]) e'.symm) (hlink g₂ q π hπ hcov)
    · rw [hGo g₁ q h, hGo g₂ q' h'] at e'
      have hr := D.ray hπ hcov
      rw [hq, e', ← hq', D.ray hπ' hcov'] at hr
      have hππ := route_eq_of_address (siteRay_inj (Option.some.inj hr)).2.1
      subst hππ
      have hqq : q' = q :=
        (List.Nodup.getElem?_inj (List.getElem?_eq_some_iff.mp hπ').1
          (Formula.leafRoutes_nodup B)).mp (hπ'.trans hπ.symm)
      rw [h, h', hqq]
  have hsurj : ∀ p : Fin st.1, ∃ g', F g' = p := by
    intro p
    have hp := hst' p.val
    rw [dite_eq_left p.isLt, hrel] at hp
    obtain ⟨x, hx, -⟩ := Option.map_eq_some_iff.mp hp
    by_cases hatt : ∃ q π, B.leafRoutes[q]? = some π ∧ Covered B w Φ q ∧ D.star q = i ∧
        D.pos q = p.val
    · obtain ⟨q, π, hπ, hcov, hq, hqp⟩ := hatt
      have hy : (Φ.disjointUnion (wiring B w w')).rayRef (2 * q + 1) 1 =
          some (siteRay (!litNeg B π) (.address (w'.1, w'.2 ++ π)) X) := by
        rw [rayRef_union_odd]
        exact rayRef_wiring.mpr ⟨π, hπ, .inr ⟨rfl, rfl⟩⟩
      have hno : ∀ (b : Nat × Nat) (z : Term signature),
          (Φ.disjointUnion (wiring B w w')).rayRef b.1 b.2 = some z →
            ¬ Dual (siteColours (formulaSites B w))
              (siteRay (!litNeg B π) (.address (w'.1, w'.2 ++ π)) X) z := fun _ _ _ hd =>
        not_formulaSites_of_apart hap π ((hasSelectedColour_siteRay plainTerm_X).mp hd.1)
      have hocc := RawConstellation.isSome_of_rayRef hy
      have hcl : classOf H ⟨2 * q + 1, hocc⟩ = d := by
        refine (classOf_eq_iff H _ _).mpr ?_
        have := D.reach_owner hΦ hocc
        rwa [D.owner_odd_cov hcov, hq] at this
      have hv : d.HasVertexAt (2 * q + 1) := hcl ▸ classOf_hasVertexAt H ⟨2 * q + 1, hocc⟩
      obtain ⟨g', hg⟩ := exists_portRef_of_hasVertexAt H (a := (2 * q + 1, 1)) hy hv hno
      exact ⟨g', Fin.ext ((hGo g' q hg).trans hqp)⟩
    · have hx' : (Φ.disjointUnion (wiring B w w')).rayRef (2 * i) p.val = some x := by
        rw [rayRef_union_even]
        exact hx
      have hno : ∀ (b : Nat × Nat) (z : Term signature),
          (Φ.disjointUnion (wiring B w w')).rayRef b.1 b.2 = some z →
            ¬ Dual (siteColours (formulaSites B w)) x z := by
        intro b z hz hd
        obtain ⟨q, π, hπ, hcov, ⟨ha, -, -, -⟩ | ⟨-, ha, -, -⟩⟩ :=
          D.linked hΦ hap (a := (2 * i, p.val)) hx' hz hd
        · have h₁ := (Prod.mk.inj ha).1
          exact hatt ⟨q, π, hπ, hcov, by omega, (Prod.mk.inj ha).2.symm⟩
        · have h₁ := (Prod.mk.inj ha).1
          omega
      obtain ⟨g', hg⟩ := exists_portRef_of_hasVertexAt H (a := (2 * i, p.val)) hx'
        (classOf_hasVertexAt H ⟨2 * i, hi⟩) hno
      refine ⟨g', Fin.ext ?_⟩
      show G g' = p.val
      rw [hGe g' (by rw [hg]), hg]
  let πb : IndexBijection (Fin (freeCount d)) (Fin st.1) := IndexBijection.ofBijective F hinj hsurj
  -- the two substitutions
  obtain ⟨τ, hτ⟩ := theta_factor hMGU H (D.solution_solves hΦ hap) ⟨2 * i, hi⟩
  have h : ∀ g', Term.subst τ ((contractedStar hMGU d).2 g') = st.2 (πb.forward g') := by
    intro g'
    rw [hF g', SourceDualDescent.subst_subst]
    have hid : (fun z => Term.subst τ (θ z)) = Term.var := funext fun z => by
      rw [hτ ⟨2 * i, hi⟩ rfl z, D.solution_even]
    rw [hid, Term.subst_var]
    rfl
  have h' : ∀ p, Term.subst θ (st.2 p) = (contractedStar hMGU d).2 (πb.backward p) := by
    intro p
    rw [hF (πb.backward p)]
    show _ = Term.subst θ (st.2 (πb.forward (πb.backward p)))
    rw [πb.rightInv p]
  exact rawStar_variant_of_mutual (a := fun g' : Fin (freeCount d) => (contractedStar hMGU d).2 g')
    (b := st.2) πb h h'

/-- **The wire of a missing leaf is a class alone, and contracts to itself.** -/
theorem Covering.wire_variant (D : Covering B w Φ) (hΦ : Located S Φ)
    (hap : MLL.Apart (Below w) (Below w'))
    (H : SolvableForest (Φ.disjointUnion (wiring B w w')) (siteColours (formulaSites B w)) N)
    {q : Nat} (hq : ¬ Covered B w Φ q)
    (hi : ((Φ.disjointUnion (wiring B w w')) (2 * q + 1)).isSome) {st : RawStar signature}
    (hst : wiring B w w' q = some st) :
    (contractedStar hMGU (classOf H ⟨2 * q + 1, hi⟩)).Variant st := by
  let d := classOf H ⟨2 * q + 1, hi⟩
  let θ := theta hMGU H (2 * q + 1)
  have hst' : ∀ p, (wiring B w w').rayRef q p =
      if h : p < st.1 then some (st.2 ⟨p, h⟩) else none :=
    LocalisedStellar.TreeExecution.rayRef_of_eq hst
  -- every free port is at the wire
  have hport : ∀ g' : Fin (freeCount d), (portRef d g').1 = 2 * q + 1 := by
    intro g'
    have hocc : ((Φ.disjointUnion (wiring B w w')) (portRef d g').1).isSome :=
      d.onRaw.presentation.map.vertexDefined _
    have hcl : classOf H ⟨(portRef d g').1, hocc⟩ = d :=
      (eq_classOf H (d := d) (o := ⟨(portRef d g').1, hocc⟩)
        ⟨presentedDiagramOver d.onRaw, d.onRaw_class, (freePortAt d g').val.vertex, rfl⟩).symm
    have hown : D.owner (portRef d g').1 = 2 * q + 1 := by
      have := D.owner_eq_of_reach hΦ hap ((classOf_eq_iff H _ _).mp hcl)
      rwa [D.owner_odd_miss hq] at this
    rcases Nat.mod_two_eq_zero_or_one (portRef d g').1 with e | e
    · obtain ⟨j, hj⟩ : ∃ j, (portRef d g').1 = 2 * j := ⟨(portRef d g').1 / 2, by omega⟩
      rw [hj, D.owner_even] at hown
      omega
    · obtain ⟨q', hq'⟩ : ∃ q', (portRef d g').1 = 2 * q' + 1 := ⟨(portRef d g').1 / 2, by omega⟩
      by_cases hc : Covered B w Φ q'
      · rw [hq', D.owner_odd_cov hc] at hown
        omega
      · rw [hq', D.owner_odd_miss hc] at hown
        rw [hq', hown]
  -- the ray of the wire at each free port
  have hray : ∀ g', ∃ h : (portRef d g').2 < st.1,
      (Φ.disjointUnion (wiring B w w')).rayRef (portRef d g').1 (portRef d g').2 =
        some (st.2 ⟨(portRef d g').2, h⟩) := by
    intro g'
    have hx := rayRef_portRef d g'
    rw [hport g', rayRef_union_odd, hst'] at hx
    by_cases hp : (portRef d g').2 < st.1
    · refine ⟨hp, ?_⟩
      rw [hport g', rayRef_union_odd, hst', dite_eq_left hp]
    · rw [dite_eq_right hp] at hx
      cases hx
  let F : Fin (freeCount d) → Fin st.1 := fun g' => ⟨(portRef d g').2, (hray g').1⟩
  have hF : ∀ g', (contractedStar hMGU d).2 g' = Term.subst θ (st.2 (F g')) := by
    intro g'
    rw [contractedStar_theta hMGU H d g' (hray g').2, hport g']
  have hinj : Function.Injective F := fun g₁ g₂ e =>
    Fin.ext (portRef_inj H (Prod.ext ((hport g₁).trans (hport g₂).symm)
      (congrArg Fin.val e))).2
  have hsurj : ∀ p : Fin st.1, ∃ g', F g' = p := by
    intro p
    have hy : (Φ.disjointUnion (wiring B w w')).rayRef (2 * q + 1) p.val = some (st.2 p) := by
      rw [rayRef_union_odd, hst', dite_eq_left p.isLt]
    obtain ⟨g', hg⟩ := exists_portRef_of_hasVertexAt H (a := (2 * q + 1, p.val)) hy
      (classOf_hasVertexAt H ⟨2 * q + 1, hi⟩)
      fun b z hz => Covering.wire_unlinked hΦ hap hq hy b z hz
    exact ⟨g', Fin.ext (by show (portRef d g').2 = p.val; rw [hg])⟩
  let πb : IndexBijection (Fin (freeCount d)) (Fin st.1) := IndexBijection.ofBijective F hinj hsurj
  obtain ⟨τ, hτ⟩ := theta_factor hMGU H (D.solution_solves hΦ hap) ⟨2 * q + 1, hi⟩
  have h : ∀ g', Term.subst τ ((contractedStar hMGU d).2 g') = st.2 (πb.forward g') := by
    intro g'
    rw [hF g', SourceDualDescent.subst_subst]
    have hid : (fun z => Term.subst τ (θ z)) = Term.var := funext fun z => by
      rw [hτ ⟨2 * q + 1, hi⟩ rfl z, D.solution_odd_miss hq]
    rw [hid, Term.subst_var]
    rfl
  have h' : ∀ p, Term.subst θ (st.2 p) = (contractedStar hMGU d).2 (πb.backward p) := by
    intro p
    rw [hF (πb.backward p)]
    show _ = Term.subst θ (st.2 (πb.forward (πb.backward p)))
    rw [πb.rightInv p]
  exact rawStar_variant_of_mutual (a := fun g' : Fin (freeCount d) => (contractedStar hMGU d).2 g')
    (b := st.2) πb h h'

/-- **The presentation of the contraction**: `Φ` with its member-sign rays at `B` moved to the far
end, beside the wires of the missing leaves. -/
noncomputable abbrev contractTarget (ρ : SiteRelocation) (B : Formula) (w w' : SequentVertex)
    (Φ : RawConstellation signature) : RawConstellation signature :=
  (Φ.mapRays (relocMember ρ B w)).disjointUnion
    (keepStars (fun q _ => ¬ Covered B w Φ q) (wiring B w w'))

theorem disjointUnion_even {σ : Signature} (X Y : RawConstellation σ) (i : Nat) :
    X.disjointUnion Y (2 * i) = X i := by
  unfold RawConstellation.disjointUnion
  rw [ite_eq_left (by omega), show 2 * i / 2 = i by omega]

theorem disjointUnion_odd {σ : Signature} (X Y : RawConstellation σ) (q : Nat) :
    X.disjointUnion Y (2 * q + 1) = Y q := by
  unfold RawConstellation.disjointUnion
  rw [ite_eq_right (by omega), show (2 * q + 1) / 2 = q by omega]

theorem keepStars_isSome {K : Nat → RawStar signature → Prop} {Ψ : RawConstellation signature}
    {k : Nat} : (keepStars K Ψ k).isSome ↔ ∃ s, Ψ k = some s ∧ K k s := by
  classical
  unfold keepStars
  cases hk : Ψ k with
  | none => simp
  | some s =>
      simp only
      constructor
      · intro h
        by_cases hK : K k s
        · exact ⟨s, rfl, hK⟩
        · rw [ite_eq_right hK] at h
          cases h
      · rintro ⟨s', hs', hK'⟩
        obtain rfl := Option.some.inj hs'
        rw [ite_eq_left hK']
        rfl

theorem keepStars_of_keep {K : Nat → RawStar signature → Prop} {Ψ : RawConstellation signature}
    {k : Nat} {s : RawStar signature} (hk : Ψ k = some s) (hK : K k s) :
    keepStars K Ψ k = some s := by
  classical
  unfold keepStars
  rw [hk]
  simp only
  rw [ite_eq_left hK]

/-- The occurrences of the presentation are occurrences of `Φ ⊎ wiring`. -/
theorem isSome_of_contractTarget {n : Nat} (h : (contractTarget ρ B w w' Φ n).isSome) :
    ((Φ.disjointUnion (wiring B w w')) n).isSome := by
  rcases Nat.mod_two_eq_zero_or_one n with e | e
  · rw [isSome_union_of_even e] at h ⊢
    rwa [isSome_mapRays] at h
  · rw [isSome_union_of_odd e] at h ⊢
    obtain ⟨s, hs, -⟩ := keepStars_isSome.mp h
    rw [hs]
    rfl

/-- **An occurrence of the presentation owns itself.** -/
theorem Covering.owner_of_contractTarget (D : Covering B w Φ) {n : Nat}
    (h : (contractTarget ρ B w w' Φ n).isSome) : D.owner n = n := by
  rcases Nat.mod_two_eq_zero_or_one n with e | e
  · obtain ⟨i, rfl⟩ : ∃ i, n = 2 * i := ⟨n / 2, by omega⟩
    exact D.owner_even i
  · obtain ⟨q, rfl⟩ : ∃ q, n = 2 * q + 1 := ⟨n / 2, by omega⟩
    rw [isSome_union_of_odd e, show (2 * q + 1) / 2 = q by omega] at h
    obtain ⟨-, -, hK⟩ := keepStars_isSome.mp h
    exact D.owner_odd_miss hK

/-- **The owner of a star is an occurrence of the presentation.** -/
theorem Covering.contractTarget_owner (D : Covering B w Φ) {n : Nat}
    (hn : ((Φ.disjointUnion (wiring B w w')) n).isSome) :
    (contractTarget ρ B w w' Φ (D.owner n)).isSome := by
  rcases Nat.mod_two_eq_zero_or_one n with e | e
  · obtain ⟨i, rfl⟩ : ∃ i, n = 2 * i := ⟨n / 2, by omega⟩
    rw [D.owner_even, isSome_union_of_even (by omega), isSome_mapRays]
    rwa [isSome_union_of_even e] at hn
  · obtain ⟨q, rfl⟩ : ∃ q, n = 2 * q + 1 := ⟨n / 2, by omega⟩
    rw [isSome_union_of_odd e, show (2 * q + 1) / 2 = q by omega] at hn
    by_cases hcov : Covered B w Φ q
    · rw [D.owner_odd_cov hcov, isSome_union_of_even (by omega), isSome_mapRays,
        show 2 * D.star q / 2 = D.star q by omega]
      obtain ⟨π, hπ⟩ := exists_route_of_wiring hn
      exact RawConstellation.isSome_of_rayRef (D.ray hπ hcov)
    · rw [D.owner_odd_miss hcov, isSome_union_of_odd e, show (2 * q + 1) / 2 = q by omega]
      obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hn
      rw [keepStars_of_keep hs hcov]
      rfl

/-- **The contraction of `Φ ⊎ wiring`** at the leaves of `B` at `w`, with no admissibility: `Φ`
with its member-sign rays at `B` moved to the far end, beside the wires of the missing leaves. -/
theorem Covering.contracted_equivalent (D : Covering B w Φ) (hΦ : Located S Φ)
    (hap : MLL.Apart (Below w) (Below w'))
    (H : SolvableForest (Φ.disjointUnion (wiring B w w')) (siteColours (formulaSites B w)) N)
    (hmove : ρ.MovesBelow w w') :
    (contracted hMGU (Φ.disjointUnion (wiring B w w'))
      (siteColours (formulaSites B w))).PresentationEquivalent (contractTarget ρ B w w' Φ) := by
  let T := contractTarget ρ B w w' Φ
  have hocc : ∀ o : T.Occurrence, ((Φ.disjointUnion (wiring B w w')) o.val).isSome := fun o =>
    isSome_of_contractTarget o.property
  let f : T.Occurrence → RayInjectiveCorrectSaturatedDiagram
      (quotientOfRaw (Φ.disjointUnion (wiring B w w'))) (siteColours (formulaSites B w)) :=
    fun o => classOf H ⟨o.val, hocc o⟩
  have hinj : Function.Injective f := fun o o' e => Subtype.ext (by
    have := D.owner_eq_of_reach hΦ hap ((classOf_eq_iff H _ _).mp e)
    rwa [D.owner_of_contractTarget o.property, D.owner_of_contractTarget o'.property] at this)
  have hsurj : ∀ d, ∃ o, f o = d := by
    intro d
    obtain ⟨o, rfl⟩ := exists_eq_classOf H d
    have ho : (T (D.owner o.val)).isSome := D.contractTarget_owner o.property
    exact ⟨⟨D.owner o.val, ho⟩,
      ((classOf_eq_iff H o ⟨D.owner o.val, hocc ⟨D.owner o.val, ho⟩⟩).mpr
        (D.reach_owner hΦ o.property)).symm⟩
  let b := IndexBijection.ofBijective f hinj hsurj
  -- the star of each class
  have hvar : ∀ o : T.Occurrence, (contractedStar hMGU (f o)).Variant (T.starAt o) := by
    intro o
    have hT : T o.val = some (T.starAt o) := (Option.some_get o.property).symm
    rcases Nat.mod_two_eq_zero_or_one o.val with e | e
    · obtain ⟨i, hi⟩ : ∃ i, o.val = 2 * i := ⟨o.val / 2, by omega⟩
      have hi' : ((Φ.disjointUnion (wiring B w w')) (2 * i)).isSome := hi ▸ hocc o
      have hst : Φ.mapRays (relocMember ρ B w) i = some (T.starAt o) := by
        have h : (Φ.mapRays (relocMember ρ B w)).disjointUnion
            (keepStars (fun q _ => ¬ Covered B w Φ q) (wiring B w w')) (2 * i) =
              some (T.starAt o) := by
          rw [← hi]
          exact hT
        rwa [disjointUnion_even] at h
      have hcl : f o = classOf H ⟨2 * i, hi'⟩ := congrArg (classOf H) (Subtype.ext hi)
      rw [hcl]
      exact D.star_variant hMGU hΦ hap H hmove hi' hst
    · obtain ⟨q, hq⟩ : ∃ q, o.val = 2 * q + 1 := ⟨o.val / 2, by omega⟩
      have hq' : ((Φ.disjointUnion (wiring B w w')) (2 * q + 1)).isSome := hq ▸ hocc o
      have hst : keepStars (fun q _ => ¬ Covered B w Φ q) (wiring B w w') q =
          some (T.starAt o) := by
        have h : (Φ.mapRays (relocMember ρ B w)).disjointUnion
            (keepStars (fun q _ => ¬ Covered B w Φ q) (wiring B w w')) (2 * q + 1) =
              some (T.starAt o) := by
          rw [← hq]
          exact hT
        rwa [disjointUnion_odd] at h
      have hmiss : ¬ Covered B w Φ q := by
        have h := keepStars_isSome.mp (show (keepStars (fun q _ => ¬ Covered B w Φ q)
          (wiring B w w') q).isSome by rw [hst]; rfl)
        obtain ⟨-, -, hK⟩ := h
        exact hK
      have hW : wiring B w w' q = some (T.starAt o) := by
        classical
        unfold keepStars at hst
        cases hk : wiring B w w' q with
        | none => rw [hk] at hst; cases hst
        | some s =>
            rw [hk] at hst
            simp only at hst
            rw [ite_eq_left hmiss] at hst
            exact hst
      have hcl : f o = classOf H ⟨2 * q + 1, hq'⟩ := congrArg (classOf H) (Subtype.ext hq)
      rw [hcl]
      exact D.wire_variant hMGU hΦ hap H hmiss hq' hW
  have e : (contracted hMGU (Φ.disjointUnion (wiring B w w'))
      (siteColours (formulaSites B w))).PresentationEquivalent (RawConstellation.ofFamily
        (fun o : T.Occurrence => o.val) T.starAt) := by
    refine ⟨RawConstellation.ofFamilyEquiv RayInjectiveCorrectSaturatedDiagram.natCode_injective
      (fun _ _ h => Subtype.ext h) b.symm fun d => ?_⟩
    have hv := hvar (b.backward d)
    have hd : f (b.backward d) = d := b.rightInv d
    rw [hd] at hv
    exact hv
  rwa [ofFamily_occurrences] at e

end Contract

/-! ## The structural form at an entry, and the frozen cut with one wiring -/

section Structure

open Classical in
/-- **Freezing a ray with a colour of `A`**: colour-erased if it has one, unchanged otherwise. -/
noncomputable def freezeSel (A : Bool → Nat → Prop) (t : Term signature) : Term signature :=
  if HasSelectedColour A t then Term.underlying t else t

theorem freezeSel_of_not {A : Bool → Nat → Prop} {t : Term signature}
    (h : ¬ HasSelectedColour A t) : freezeSel A t = t := by
  unfold freezeSel
  rw [ite_eq_right h]

theorem freezeSel_of_sel {A : Bool → Nat → Prop} {t : Term signature}
    (h : HasSelectedColour A t) : freezeSel A t = Term.underlying t := by
  unfold freezeSel
  rw [ite_eq_left h]

/-- **Freezing the rays with a colour of `A`**, wherever they are. -/
noncomputable def freezeBy (A : Bool → Nat → Prop) (Φ : RawConstellation signature) :
    RawConstellation signature :=
  Φ.mapRays (freezeSel A)

/-- **The structural form of `Φ` at the entry `(B, w)`**: `Φ` beside one wire from `w` to `w` for
each leaf of `B` that it misses, and then every ray of the tests' sign at the leaves of `B` frozen:
the wrong-sign rays of `Φ`, and the first ray of each added wire. -/
noncomputable def structAt (B : Formula) (w : SequentVertex) (Φ : RawConstellation signature) :
    RawConstellation signature :=
  freezeBy (wrongColours B w)
    (Φ.disjointUnion (keepStars (fun q _ => ¬ Covered B w Φ q) (wiring B w w)))

/-- **Keeping stars by their index commutes with mapping the rays.** -/
theorem keepStars_mapRays {P : Nat → Prop} (f : Term signature → Term signature)
    (Ψ : RawConstellation signature) :
    (keepStars (fun q _ => P q) Ψ).mapRays f = keepStars (fun q _ => P q) (Ψ.mapRays f) := by
  classical
  funext k
  unfold keepStars RawConstellation.mapRays
  rcases hk : Ψ k with _ | s
  · simp [hk]
  · by_cases hP : P k <;> simp [hk, hP]

/-- The two signed sites of the wire of a leaf route. -/
theorem wirePairAt_eq (A : Formula) (w w' : SequentVertex) (π : List Branch) :
    LocalisedStellar.CutWiring.wirePairAt A w w' π =
      ((litNeg A π, .address (w.1, w.2 ++ π)), (!litNeg A π, .address (w'.1, w'.2 ++ π))) := by
  unfold LocalisedStellar.CutWiring.wirePairAt
  cases litNeg A π <;> simp

variable {B : Formula} {w w' : SequentVertex} {Φ : RawConstellation signature}
  {ρ : SiteRelocation}

/-- **The wiring frozen at `w` is the wiring from `w` to `w`, its first rays frozen, relocated.** -/
theorem freeze_wiring (hap : MLL.Apart (Below w) (Below w')) (hmove : ρ.MovesBelow w w') :
    (wiring B w w').mapRays (freezeRay (formulaSites B w)) =
      ((wiring B w w).mapRays (freezeSel (wrongColours B w))).mapRays ρ.ray := by
  show (ofPairs (LocalisedStellar.CutWiring.cutWirePairs B w w')).mapRays _ =
    ((ofPairs (LocalisedStellar.CutWiring.cutWirePairs B w w)).mapRays _).mapRays _
  rw [← LocalisedStellar.CutWiring.cutWirePairs_eq_map,
    ← LocalisedStellar.CutWiring.cutWirePairs_eq_map]
  unfold ofPairs
  rw [RawConstellation.mapRays_ofList, RawConstellation.mapRays_ofList,
    RawConstellation.mapRays_ofList]
  simp only [List.map_map]
  congr 1
  refine List.map_congr_left fun π hπ => ?_
  simp only [Function.comp, wirePairAt_eq, pairStar, mapRays_binaryStar]
  have hπL : formulaSites B w (.address (w.1, w.2 ++ π)) := formulaSites_of_route B w hπ
  have h₁ : HasSelectedColour (siteColours (formulaSites B w))
      (siteRay (litNeg B π) (.address (w.1, w.2 ++ π)) X) :=
    (hasSelectedColour_siteRay plainTerm_X).mpr hπL
  have h₂ : ¬ HasSelectedColour (siteColours (formulaSites B w))
      (siteRay (!litNeg B π) (.address (w'.1, w'.2 ++ π)) X) := fun h =>
    not_formulaSites_of_apart hap π ((hasSelectedColour_siteRay plainTerm_X).mp h)
  have h₃ : HasSelectedColour (wrongColours B w)
      (siteRay (litNeg B π) (.address (w.1, w.2 ++ π)) X) :=
    (hasSelectedColour_wrongColours plainTerm_X).mpr ⟨π, hπ, rfl, rfl⟩
  have h₄ : ¬ HasSelectedColour (wrongColours B w)
      (siteRay (!litNeg B π) (.address (w.1, w.2 ++ π)) X) := fun h => by
    obtain ⟨π', -, hs, hℓ⟩ := (hasSelectedColour_wrongColours plainTerm_X).mp h
    rw [← route_eq_of_address hℓ] at hs
    exact Bool.eq_not.mp hs.symm rfl
  show binaryStar (freezeRay _ (siteRay _ _ X)) (freezeRay _ (siteRay _ _ X)) =
    binaryStar (ρ.ray (freezeSel _ (siteRay _ _ X))) (ρ.ray (freezeSel _ (siteRay _ _ X)))
  rw [TreeExecution.freezeRay_of_sel h₁, TreeExecution.freezeRay_of_not h₂, freezeSel_of_sel h₃,
    freezeSel_of_not h₄, ρ.ray_plain (PlainTerm.underlying_is_plain _), relocate_siteRay, hmove π]

/-- **Freezing the presentation of the contraction is relocating the structural form.** -/
theorem freeze_contractTarget {Γ : Placement} (hΦ : Located (placedSites ((B, w) :: Γ)) Φ)
    (hap : MLL.Apart (Below w) (Below w')) (hmove : ρ.MovesBelow w w')
    (hfix : ∀ ℓ, placedSites Γ ℓ → ρ.map ℓ = ℓ)
    (hBΓ : MLL.Apart (formulaSites B w) (placedSites Γ)) :
    freeze (formulaSites B w) (contractTarget ρ B w w' Φ) = ρ.relocate (structAt B w Φ) := by
  unfold freeze contractTarget structAt freezeBy SiteRelocation.relocate
  rw [TreeExecution.mapRays_disjointUnion, TreeExecution.mapRays_disjointUnion,
    TreeExecution.mapRays_disjointUnion, keepStars_mapRays, keepStars_mapRays, keepStars_mapRays,
    freeze_wiring hap hmove]
  simp only [FrozenCutRelocation.mapRays_comp]
  congr 1
  refine FrozenCutRelocation.mapRays_congr_ref fun k p x hx => ?_
  rcases hΦ k p x hx with ⟨s, ℓ, t, hℓ, ht, rfl⟩ | hp
  · rw [placedSites_cons] at hℓ
    rcases hℓ with hℓ | hℓ
    · obtain ⟨π, hπ, rfl⟩ := (formulaSites_iff_route B w).mp hℓ
      by_cases hs : s = !litNeg B π
      · -- a member-sign ray: moved to the far end
        subst hs
        have hm : HasSelectedColour (memberColours B w)
            (siteRay (!litNeg B π) (.address (w.1, w.2 ++ π)) t) :=
          (hasSelectedColour_memberColours ht).mpr ⟨π, hπ, rfl, rfl⟩
        have hw : ¬ HasSelectedColour (wrongColours B w)
            (siteRay (!litNeg B π) (.address (w.1, w.2 ++ π)) t) := fun h => by
          obtain ⟨π', -, hs, hℓ'⟩ := (hasSelectedColour_wrongColours ht).mp h
          rw [← route_eq_of_address hℓ'] at hs
          exact Bool.eq_not.mp hs.symm rfl
        rw [relocMember_of_sel hm, freezeSel_of_not hw, relocate_siteRay, hmove π,
          TreeExecution.freezeRay_of_not fun h =>
            not_formulaSites_of_apart hap π ((hasSelectedColour_siteRay ht).mp h)]
      · -- a wrong-sign ray: frozen in place
        have hs' : s = litNeg B π := Classical.byContradiction fun h => hs (Bool.eq_not.mpr h)
        subst hs'
        have hm : ¬ HasSelectedColour (memberColours B w)
            (siteRay (litNeg B π) (.address (w.1, w.2 ++ π)) t) := fun h => by
          obtain ⟨π', -, hs₁, hℓ'⟩ := (hasSelectedColour_memberColours ht).mp h
          rw [← route_eq_of_address hℓ'] at hs₁
          exact Bool.eq_not.mp hs₁ rfl
        have hw : HasSelectedColour (wrongColours B w)
            (siteRay (litNeg B π) (.address (w.1, w.2 ++ π)) t) :=
          (hasSelectedColour_wrongColours ht).mpr ⟨π, hπ, rfl, rfl⟩
        rw [relocMember_of_not hm, freezeSel_of_sel hw,
          TreeExecution.freezeRay_of_sel ((hasSelectedColour_siteRay ht).mpr hℓ),
          ρ.ray_plain (PlainTerm.underlying_is_plain _)]
    · -- a ray at another entry: kept
      have hnB : ¬ formulaSites B w ℓ := fun h => hBΓ ℓ h hℓ
      have hm : ¬ HasSelectedColour (memberColours B w) (siteRay s ℓ t) := fun h => by
        obtain ⟨π, hπ, -, rfl⟩ := (hasSelectedColour_memberColours ht).mp h
        exact hnB (formulaSites_of_route B w hπ)
      have hw : ¬ HasSelectedColour (wrongColours B w) (siteRay s ℓ t) := fun h => by
        obtain ⟨π, hπ, -, rfl⟩ := (hasSelectedColour_wrongColours ht).mp h
        exact hnB (formulaSites_of_route B w hπ)
      rw [relocMember_of_not hm, freezeSel_of_not hw, relocate_siteRay, hfix ℓ hℓ,
        TreeExecution.freezeRay_of_not fun h => hnB ((hasSelectedColour_siteRay ht).mp h)]
  · -- a plain ray: kept
    rw [relocMember_of_not (PlainTerm.not_hasSelectedColour hp),
      freezeSel_of_not (PlainTerm.not_hasSelectedColour hp),
      TreeExecution.freezeRay_of_not (PlainTerm.not_hasSelectedColour hp), ρ.ray_plain hp]

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **The frozen cut of a member with one wiring, with no admissibility.** Let `Φ` be a member of
`⊢ B, Γ`, with `B` at `w`, and `w'` an address apart from `w` and from `Γ`. The frozen cut of `Φ`
with the wiring from `B` at `w` to `B` at `w'` is the structural form of `Φ` at `(B, w)`, relocated
from `w` to `w'`, as a presentation. When `Φ` is admissible at `B` the structural form is `Φ`, and
this is I3's `frozenCut_wiring_equivalent`. -/
theorem frozenCut_wiring_structural {Γ : Placement} (hap : PlacedApart ((B, w) :: (B, w') :: Γ))
    (hΦ : placed ((B, w) :: Γ) Φ) (hρ : Moves ρ ((B, w) :: Γ) ((B, w') :: Γ)) :
    (frozenCut hMGU (formulaSites B w) Φ (wiring B w w')).PresentationEquivalent
      (ρ.relocate (structAt B w Φ)) := by
  have hΦap : PlacedApart ((B, w) :: Γ) := placedApart_of_snd_sublist (by
    simp only [List.map_cons]
    exact .cons_cons w (.cons w' (List.Sublist.refl _))) hap
  have hΨap : PlacedApart ((B.dual, w) :: [(B, w')]) := placedApart_of_snd_sublist (by
    simp only [List.map_cons, List.map_nil]
    exact .cons_cons w (.cons_cons w' (List.nil_sublist _))) hap
  have hΓap : PlacedApart (Γ ++ [(B, w')]) :=
    placedApart_perm (List.perm_append_singleton (B, w') Γ).symm hap.tail
  have hww' : MLL.Apart (Below w) (Below w') := hap.head (B, w') List.mem_cons_self
  have hBΓ : MLL.Apart (formulaSites B w) (placedSites Γ) := formulaSites_apart_placed hΦap.head
  obtain ⟨D⟩ := exists_covering hΦap hΦ List.mem_cons_self
  obtain ⟨N, H⟩ := cut_solvableForest hMGU hΦap hΨap hΓap hΦ (placed_wiring hap)
  cases hρ with
  | cons _ hmove hΓ =>
    obtain ⟨e⟩ := D.contracted_equivalent hMGU hΦ.1.2 hww' H hmove
    have e' := LocalisedStellar.FrozenCutChecks.freeze_equiv (formulaSites B w) e
    rw [freeze_contractTarget hΦ.1.2 hww' hmove (fun ℓ hℓ => map_eq_of_moves_self hΓ hℓ) hBΓ]
      at e'
    exact ⟨e'⟩

end Structure

/-! ## `N` at an entry, at a list of entries, and at all of them -/

section Normalise

open ProbeNormalisation (normAt normList norm IndexLt placedApart_normAt moves_back
  normList_congr_equivalent normAt_isArrow indexLt_append_nil indexLt_freshIndex isArrow_append_nil)
open ProbeMultiplicative (IsArrow)
open LocalisedStellar.BlockFacts (swapReloc)

/-- **The structural form is located where the arrow is.** -/
theorem located_structAt {C : Formula} {w : SequentVertex} {Γ : Placement}
    {f : RawConstellation signature} (hf : Located (placedSites ((C, w) :: Γ)) f) :
    Located (placedSites ((C, w) :: Γ)) (structAt C w f) := by
  intro k p x hx
  have hx' : ((f.disjointUnion (keepStars (fun q _ => ¬ Covered C w f q) (wiring C w w))).rayRef
      k p).map (freezeSel (wrongColours C w)) = some x := by
    rw [← rayRef_mapRays]
    exact hx
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp hx'
  have hyloc : LocatedRay (placedSites ((C, w) :: Γ)) y := by
    rcases Nat.mod_two_eq_zero_or_one k with e | e
    · rw [rayRef_union_of_even e] at hy
      exact hf _ _ _ hy
    · rw [rayRef_union_of_odd e] at hy
      obtain ⟨k', p', hw⟩ := raysAmong_keepStars _ _ _ _ _ hy
      obtain ⟨π, hπ, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ := rayRef_wiring.mp hw
      all_goals
        exact .inl ⟨_, _, X, by
          rw [placedSites_cons]
          exact .inl (formulaSites_of_route C w (List.mem_of_getElem? hπ)), plainTerm_X, rfl⟩
  by_cases hsel : HasSelectedColour (wrongColours C w) y
  · rw [freezeSel_of_sel hsel]
    exact .inr (PlainTerm.underlying_is_plain y)
  · rw [freezeSel_of_not hsel]
    exact hyloc

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {n : Nat} {C : Formula} {w : SequentVertex} {Γ Θ : Placement} {f g : RawConstellation signature}

/-- **R2 step 5: `N` at an entry is the structural form there**, as a presentation, for every arrow.
The canonical identity is a wiring, two wirings are one, the frozen cut with one wiring is the
structural form relocated (`frozenCut_wiring_structural`), and the relocation back undoes the
move. -/
theorem normAt_structural (hn : IndexLt n ((C, w) :: Γ)) (hf : IsArrow ((C, w) :: Γ) f) :
    (normAt hMGU n C w f).PresentationEquivalent (structAt C w f) := by
  have hap₀ := placedApart_normAt hn hf.apart
  obtain ⟨e₁⟩ := canonicalIdentity_equivalent_wiring C (n, []) (n + 1, [])
  obtain ⟨e₂⟩ := frozenContraction_equivalent hMGU (L := formulaSites C (n, []))
    ⟨(RawConstellation.PresentationEquiv.refl
      (frozenCut hMGU (formulaSites C w) f (wiring C w (n, [])))).disjointUnion e₁⟩
  obtain ⟨e₃⟩ := frozenCut_wiring_wiring hMGU hap₀ hf.mem
  have hap₁ : PlacedApart ((C, w) :: (C, (n + 1, [])) :: Γ) := placedApart_of_snd_sublist (by
    simp only [List.map_cons]
    exact .cons_cons w (.cons _ (.cons_cons _ (List.Sublist.refl _)))) hap₀
  obtain ⟨ρ, hρ⟩ := exists_moves_head (C := C) (w := w) (w' := (n + 1, [])) (Γ := Γ)
    (hap₁.sublist (.cons_cons _ (.cons _ (List.Sublist.refl _)))) hap₁.tail
  obtain ⟨e₄⟩ := frozenCut_wiring_structural hMGU hap₁ hf.mem hρ
  have e' := FrozenCutRelocation.mapRays_equiv
    (g := (swapReloc ((n + 1, []) : SequentVertex) w).ray)
    (fun π t => FrozenCutRelocation.rename_ray π.forward t) ((e₂.trans e₃).trans e₄)
  have hback : Moves (swapReloc ((n + 1, []) : SequentVertex) w) ((C, (n + 1, [])) :: Γ)
      ((C, w) :: Γ) := .cons C (moves_back hap₀).2 (moves_back hap₀).1
  have hid : Moves (SiteRelocation.reindex (fun n => n) fun h => h) ((C, w) :: Γ) ((C, w) :: Γ) :=
    Moves.of_fixed fun _ _ _ => rfl
  have hloc := located_structAt hf.mem.1.2
  have hr : (swapReloc ((n + 1, []) : SequentVertex) w).relocate
      (ρ.relocate (structAt C w f)) = structAt C w f :=
    (relocate_eq_of_moves hρ hback hid hloc).trans
      (FrozenCutRelocation.relocate_fixed hloc hid.map_fixed)
  have e'' : (normAt hMGU n C w f).PresentationEquiv
      ((swapReloc ((n + 1, []) : SequentVertex) w).relocate (ρ.relocate (structAt C w f))) := e'
  rw [hr] at e''
  exact ⟨e''⟩

/-- **The structural form at a list of entries**, one after the other. -/
noncomputable def structList : Placement → RawConstellation signature → RawConstellation signature
  | [], f => f
  | c :: cs, f => structList cs (structAt c.1 c.2 f)

/-- **`N` at a list of entries is the structural form at them**, as a presentation. -/
theorem normList_structural : ∀ (cs : Placement) {Γ : Placement} {f : RawConstellation signature},
    IndexLt n (cs ++ Γ) → IsArrow (cs ++ Γ) f →
      (normList hMGU n cs f).PresentationEquivalent (structList cs f)
  | [], _, _, _, _ => ⟨RawConstellation.PresentationEquiv.refl _⟩
  | (C, w) :: cs, Γ, f, hn, hf => by
      have p : (cs ++ (C, w) :: Γ).Perm ((C, w) :: (cs ++ Γ)) := List.perm_middle
      obtain ⟨e₁⟩ := normAt_structural hMGU hn hf
      obtain ⟨e₂⟩ := normList_congr_equivalent hMGU cs (n := n) ⟨e₁⟩
      have hS : IsArrow (cs ++ (C, w) :: Γ) (structAt C w f) :=
        (⟨(normAt_isArrow hMGU hn hf).apart, placed_of_equiv (normAt_isArrow hMGU hn hf).mem e₁⟩ :
          IsArrow ((C, w) :: (cs ++ Γ)) (structAt C w f)).perm p.symm
      obtain ⟨e₃⟩ := normList_structural cs (hn.perm p.symm) hS
      exact ⟨e₂.trans e₃⟩

/-- **R2 step 5: `N` is the structural form at each entry in turn**, as a presentation, for every
arrow. -/
theorem norm_structural (hf : IsArrow Θ f) :
    (norm hMGU Θ f).PresentationEquivalent (structList Θ f) :=
  normList_structural hMGU Θ (indexLt_append_nil (indexLt_freshIndex Θ)) (isArrow_append_nil hf)

/-- **The kernel of `N` is the equality of structural forms.** -/
theorem norm_same_iff_structural (hf : IsArrow Θ f) (hg : IsArrow Θ g) :
    PlainSiteEquivalent (norm hMGU Θ f) (norm hMGU Θ g) ↔
      PlainSiteEquivalent (structList Θ f) (structList Θ g) := by
  have ef := PlainSiteEquivalent.of_equivalent (norm_structural hMGU hf)
  have eg := PlainSiteEquivalent.of_equivalent (norm_structural hMGU hg)
  exact ⟨fun h => ef.symm.trans (h.trans eg), fun h => ef.trans (h.trans eg.symm)⟩

end Normalise

/-! ## The stars of `N`: those of the arrow, and one per missing leaf -/

section Count

open ProbeNormalisation (normAt normList norm IndexLt indexLt_append_nil indexLt_freshIndex
  isArrow_append_nil)
open ProbeMultiplicative (IsArrow)

/-- **The leaves of `B` at `w` that `f` misses.** -/
abbrev MissingLeaf (B : Formula) (w : SequentVertex) (f : RawConstellation signature) : Type :=
  {q : Nat // q < B.leafRoutes.length ∧ ¬ Covered B w f q}

theorem isSome_wiring {A : Formula} {w w' : SequentVertex} {q : Nat} :
    ((wiring A w w') q).isSome ↔ q < A.leafRoutes.length := by
  show ((ofPairs (LocalisedStellar.CutWiring.cutWirePairs A w w')) q).isSome ↔ _
  rw [← LocalisedStellar.CutWiring.cutWirePairs_eq_map]
  unfold ofPairs
  rw [RawConstellation.ofList_isSome_iff, List.length_map, List.length_map]

theorem isSome_structAt_even {B : Formula} {w : SequentVertex} {f : RawConstellation signature}
    (i : Nat) : ((structAt B w f) (2 * i)).isSome = (f i).isSome := by
  unfold structAt freezeBy
  rw [isSome_mapRays, disjointUnion_even]

theorem isSome_structAt_odd {B : Formula} {w : SequentVertex} {f : RawConstellation signature}
    (q : Nat) : ((structAt B w f) (2 * q + 1)).isSome ↔
      q < B.leafRoutes.length ∧ ¬ Covered B w f q := by
  unfold structAt freezeBy
  rw [isSome_mapRays, disjointUnion_odd, keepStars_isSome]
  constructor
  · rintro ⟨s, hs, hK⟩
    exact ⟨isSome_wiring.mp (by rw [hs]; rfl), hK⟩
  · rintro ⟨hq, hK⟩
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp (isSome_wiring (w := w) (w' := w) |>.mpr hq)
    exact ⟨s, hs, hK⟩

/-- **The stars of the structural form at an entry** are those of `f` and one per missing leaf. -/
noncomputable def occurrence_structAt (B : Formula) (w : SequentVertex)
    (f : RawConstellation signature) :
    IndexBijection (structAt B w f).Occurrence (f.Occurrence ⊕ MissingLeaf B w f) := by
  refine IndexBijection.ofBijective (fun o => if h : o.val % 2 = 0 then
      .inl ⟨o.val / 2, by
        have := o.property
        rwa [show o.val = 2 * (o.val / 2) by omega, isSome_structAt_even] at this⟩
    else .inr ⟨o.val / 2, (isSome_structAt_odd (o.val / 2)).mp (by
        have := o.property
        rwa [show o.val = 2 * (o.val / 2) + 1 by omega] at this)⟩) ?_ ?_
  · intro o o' e
    dsimp only at e
    apply Subtype.ext
    by_cases h : o.val % 2 = 0 <;> by_cases h' : o'.val % 2 = 0
    · rw [dite_eq_left h, dite_eq_left h'] at e
      have := congrArg Subtype.val (Sum.inl.inj e)
      simp only at this
      omega
    · rw [dite_eq_left h, dite_eq_right h'] at e
      cases e
    · rw [dite_eq_right h, dite_eq_left h'] at e
      cases e
    · rw [dite_eq_right h, dite_eq_right h'] at e
      have := congrArg Subtype.val (Sum.inr.inj e)
      simp only at this
      omega
  · rintro (i | q)
    · refine ⟨⟨2 * i.val, by rw [isSome_structAt_even]; exact i.property⟩, ?_⟩
      dsimp only
      rw [dite_eq_left (show 2 * i.val % 2 = 0 by omega)]
      exact congrArg Sum.inl (Subtype.ext (by simp only; omega))
    · refine ⟨⟨2 * q.val + 1, (isSome_structAt_odd q.val).mpr q.property⟩, ?_⟩
      dsimp only
      rw [dite_eq_right (show ¬ (2 * q.val + 1) % 2 = 0 by omega)]
      exact congrArg Sum.inr (Subtype.ext (by simp only; omega))

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {n : Nat} {C : Formula} {w : SequentVertex} {Γ : Placement} {f : RawConstellation signature}

/-- **The stars of `N` at an entry** are those of the arrow and one per missing leaf there. -/
theorem occurrence_normAt (hn : IndexLt n ((C, w) :: Γ)) (hf : IsArrow ((C, w) :: Γ) f) :
    Nonempty (IndexBijection (normAt hMGU n C w f).Occurrence
      (f.Occurrence ⊕ MissingLeaf C w f)) := by
  obtain ⟨e⟩ := normAt_structural hMGU hn hf
  exact ⟨e.occurrence.trans (occurrence_structAt C w f)⟩

/-- **The structural form at an entry keeps the active rays off the entry's leaves.** -/
theorem hasSiteRay_structAt {L : StableSite → Prop} {B : Formula} {w : SequentVertex}
    {f : RawConstellation signature} (hf : Located L f) {s : Bool} {ℓ : StableSite}
    (hℓ : ¬ formulaSites B w ℓ) : HasSiteRay (structAt B w f) s ℓ ↔ HasSiteRay f s ℓ := by
  constructor
  · rintro ⟨k, p, t, hx⟩
    have hx' : ((f.disjointUnion (keepStars (fun q _ => ¬ Covered B w f q)
        (wiring B w w))).rayRef k p).map (freezeSel (wrongColours B w)) =
          some (siteRay s ℓ t) := by
      rw [← rayRef_mapRays]
      exact hx
    obtain ⟨y, hy, hye⟩ := Option.map_eq_some_iff.mp hx'
    by_cases hsel : HasSelectedColour (wrongColours B w) y
    · rw [freezeSel_of_sel hsel] at hye
      exact absurd (hye ▸ PlainTerm.underlying_is_plain y) siteRay_not_plain
    · rw [freezeSel_of_not hsel] at hye
      subst hye
      rcases Nat.mod_two_eq_zero_or_one k with e | e
      · rw [rayRef_union_of_even e] at hy
        exact ⟨_, _, t, hy⟩
      · exfalso
        rw [rayRef_union_of_odd e] at hy
        obtain ⟨k', p', hw⟩ := raysAmong_keepStars _ _ _ _ _ hy
        obtain ⟨π, hπ, ⟨-, he⟩ | ⟨-, he⟩⟩ := rayRef_wiring.mp hw
        all_goals
          exact hℓ ((siteRay_inj he).2.1 ▸ formulaSites_of_route B w (List.mem_of_getElem? hπ))
  · rintro ⟨k, p, t, hx⟩
    have ht : PlainTerm t := by
      rcases hf _ _ _ hx with ⟨b, ℓ', t', -, ht', e⟩ | hp
      · rw [(siteRay_inj e).2.2]
        exact ht'
      · exact absurd hp siteRay_not_plain
    have hns : ¬ HasSelectedColour (wrongColours B w) (siteRay s ℓ t) := fun h => by
      obtain ⟨π, hπ, -, rfl⟩ := (hasSelectedColour_wrongColours ht).mp h
      exact hℓ (formulaSites_of_route B w hπ)
    refine ⟨2 * k, p, t, ?_⟩
    show ((f.disjointUnion (keepStars (fun q _ => ¬ Covered B w f q) (wiring B w w))).mapRays
      (freezeSel (wrongColours B w))).rayRef (2 * k) p = _
    rw [rayRef_mapRays, rayRef_union_even, hx]
    show some (freezeSel _ _) = _
    rw [freezeSel_of_not hns]

/-- **So it keeps the coverage of the other entries.** -/
theorem covered_structAt {L : StableSite → Prop} {B B' : Formula} {w w' : SequentVertex}
    {f : RawConstellation signature} (hf : Located L f)
    (hap : MLL.Apart (formulaSites B w) (formulaSites B' w')) (q : Nat) :
    Covered B' w' (structAt B w f) q ↔ Covered B' w' f q :=
  exists_congr fun _ => and_congr_right fun hπ => hasSiteRay_structAt hf fun h =>
    hap _ h (formulaSites_of_route B' w' (List.mem_of_getElem? hπ))

/-- A union with a sum of bijections. -/
def bijSum {α β γ δ : Type} (e : IndexBijection α β) (e' : IndexBijection γ δ) :
    IndexBijection (α ⊕ γ) (β ⊕ δ) where
  forward := Sum.map e.forward e'.forward
  backward := Sum.map e.backward e'.backward
  leftInv := by rintro (a | c) <;> simp [e.leftInv, e'.leftInv]
  rightInv := by rintro (b | d) <;> simp [e.rightInv, e'.rightInv]

/-- The sum, reassociated. -/
def bijSumAssoc (α β γ : Type) : IndexBijection ((α ⊕ β) ⊕ γ) (α ⊕ (β ⊕ γ)) where
  forward
    | .inl (.inl a) => .inl a
    | .inl (.inr b) => .inr (.inl b)
    | .inr c => .inr (.inr c)
  backward
    | .inl a => .inl (.inl a)
    | .inr (.inl b) => .inl (.inr b)
    | .inr (.inr c) => .inr c
  leftInv := by rintro ((a | b) | c) <;> rfl
  rightInv := by rintro (a | (b | c)) <;> rfl

/-- A sum with nothing. -/
def bijSumEmpty (α : Type) : IndexBijection α (α ⊕ Empty) where
  forward := Sum.inl
  backward
    | .inl a => a
    | .inr e => e.elim
  leftInv _ := rfl
  rightInv := by
    rintro (a | e)
    · rfl
    · exact e.elim

/-- Subtypes of equivalent predicates. -/
def bijSubtype {α : Type} {P Q : α → Prop} (h : ∀ a, P a ↔ Q a) :
    IndexBijection {a // P a} {a // Q a} where
  forward x := ⟨x.val, (h x.val).mp x.property⟩
  backward y := ⟨y.val, (h y.val).mpr y.property⟩
  leftInv _ := rfl
  rightInv _ := rfl

/-- **The missing leaves of a list of entries**, entry by entry. -/
def MissingList : Placement → RawConstellation signature → Type
  | [], _ => Empty
  | c :: cs, f => MissingLeaf c.1 c.2 f ⊕ MissingList cs f

/-- **The structural form at an entry keeps the missing leaves of the others.** -/
noncomputable def missingList_structAt {L : StableSite → Prop} {B : Formula} {w : SequentVertex} :
    ∀ (cs : Placement) {f : RawConstellation signature}, Located L f →
      (∀ c ∈ cs, MLL.Apart (formulaSites B w) (formulaSites c.1 c.2)) →
        IndexBijection (MissingList cs (structAt B w f)) (MissingList cs f)
  | [], _, _, _ => IndexBijection.identity _
  | c :: cs, _, hf, hap =>
      bijSum (bijSubtype fun q => and_congr_right fun _ =>
          not_congr (covered_structAt hf (hap c List.mem_cons_self) q))
        (missingList_structAt cs hf fun c' hc' => hap c' (List.mem_cons_of_mem _ hc'))

/-- **The stars of the structural form at a list of entries** are those of `f` and one per missing
leaf of each entry. -/
noncomputable def occurrence_structList : ∀ (cs : Placement) {Γ : Placement}
    {f : RawConstellation signature}, PlacedApart (cs ++ Γ) → Located (placedSites (cs ++ Γ)) f →
      IndexBijection (structList cs f).Occurrence (f.Occurrence ⊕ MissingList cs f)
  | [], _, _, _, _ => bijSumEmpty _
  | (C, w) :: cs, Γ, f, hap, hf =>
      have p : (cs ++ (C, w) :: Γ).Perm ((C, w) :: (cs ++ Γ)) := List.perm_middle
      have hS : Located (placedSites (cs ++ (C, w) :: Γ)) (structAt C w f) :=
        (located_structAt hf).mono fun _ ⟨c, hc, hℓ⟩ => ⟨c, p.mem_iff.mpr hc, hℓ⟩
      have hapS : ∀ c ∈ cs, MLL.Apart (formulaSites C w) (formulaSites c.1 c.2) :=
        fun c hc ℓ h h' => hap.head c (List.mem_append_left _ hc) ℓ (formulaSites_below _ _ h)
          (formulaSites_below _ _ h')
      ((occurrence_structList cs (placedApart_perm p.symm hap) hS).trans
        (bijSum (occurrence_structAt C w f) (missingList_structAt cs hf hapS))).trans
        (bijSumAssoc _ _ _)

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **The stars of `N f`** are those of `f` and one per missing leaf of each entry: `N` adds exactly
`d` stars, `d` the number of missing designated leaves. -/
theorem occurrence_norm {Θ : Placement} {f : RawConstellation signature} (hf : IsArrow Θ f) :
    Nonempty (IndexBijection (norm hMGU Θ f).Occurrence (f.Occurrence ⊕ MissingList Θ f)) := by
  obtain ⟨e⟩ := norm_structural hMGU hf
  have hap : PlacedApart (Θ ++ []) := by rw [List.append_nil]; exact hf.apart
  have hloc : Located (placedSites (Θ ++ [])) f := by rw [List.append_nil]; exact hf.mem.1.2
  exact ⟨e.occurrence.trans (occurrence_structList Θ hap hloc)⟩

end Count

end TranscendentalSyntax.MLL.ProbeResidual
