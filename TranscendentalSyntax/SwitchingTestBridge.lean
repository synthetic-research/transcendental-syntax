import TranscendentalSyntax.LocatedSwitchingLinearity
import TranscendentalSyntax.StellarCorrectness

/-!
# The source-faithful switching test and the located switching test, per switching

Item (iii)(b) of #58's C3 source-correspondence scoping note: a per-switching relation between the
library's source-faithful stellar test (#240, a reading of ES2022 Def 4.27's test `Φ_S^{test(ϕ)}`
beside the vehicle `+t.Φ^ax_S`, and of the first point of ES2022 Cor 4.32) and the reconstruction's
located switching test (#307's `switchingTest Γ ϕ`, beside the stable vehicle `V`, at #319's leaf
sites). The relation is in the counting-classes reading, on the library's ray-injective execution,
which ES2022 Def 2.16 does not ask for, and it goes through dependency graphs only: there is no
execution correspondence between the two tests. This module is a reconstruction (#58's evidence
label 6), not an instance of a printed result.

**The result** (`ProofStructure.orthogonalFinClasses_iff_orthogonalLinearAt`). For a well-formed,
well-typed, cut-free structure `p` with conclusions labelled `Γ`, stable vehicle `V`, vehicle `Ψ`
(`testVehicle?`) and a located switching `ϕ : SequentVertex → Bool`, with `R` the library's test at
the list switching `p.switchingOf ϕ`, `OrthogonalFinClasses selectCT R Ψ` (`R ⊥^fin Ψ`, counting
classes) holds exactly when `stableLocations.OrthogonalLinearAt selectStable (leafSites Γ) V
(switchingTest Γ ϕ)` does. The source test is indexed by `List Bool` on `p.pars`, the located one
by `SequentVertex → Bool`; the theorem compares them along #314's `switchingOf`. No hypothesis on
`ϕ` is needed, and no list switching is missed: every list of the right length is some `p.switchingOf ϕ` (#314's
`exists_switchingOf`), so `ProofStructure.exists_switchingOf_orthogonalFinClasses_iff` restates
the result for every list switching `c` with a `ϕ` such that `p.switchingOf ϕ = c`.

**The proof**, every step an existing result:
- the source union has finitely many classes exactly when `S^ϕ` is a forest (#240's
  `forest_iff_orthogonalFinClasses`), that is when it has no cycle (`forest_eq_true_iff` with
  `switching_edgesScoped`);
- no cycle exactly when the located union `V ⊎ Test(⊢ Γ)^ϕ` is acyclic
  (`ProofStructure.switchingTest_acyclic_iff_not_hasCycle`): one way is #314's
  `not_hasCycle_of_switchingTest`; the other is the body of #316's
  `switchingTest_acyclic_of_correctMIX` for one switching (Lemma 4.28's
  `dependencyAcyclic_iff_not_hasCycle`, #294's `stable_union` with `RayStable.dual_iff`, and #314's
  `stable_contraction` read backwards with #316's `stable_lifts` and `stable_connected`);
- acyclic exactly when orthogonal at `leafSites Γ`
  (`Locations.orthogonalLinearAt_iff_dependencyAcyclic`), whose linearity hypotheses are #319's
  `stableVehicle_linearAt`, `switchingTest_linearAt` and `union_atMostOnePartner`.

**Over all switchings**
(`ProofStructure.forall_orthogonalFinClasses_iff_forall_orthogonalLinearAt`), item (iii)(a), from
the per-switching result: the source test passes at every list switching exactly when the located
test passes at every `ϕ`. Both sides are `CorrectMIX` (#240's
`correctMIX_iff_orthogonalFinClasses`, #319's `correctMIX_iff_orthogonalLinearAt_leafSites`), so
the corollary says nothing beyond them; the per-switching statement is the new content.

**Scope and what is not claimed.**
- Counting classes only. On sets of entries the per-switching first point of Cor 4.32 fails
  (#240's `StellarCorrectnessExamples.cor4_32_first_point_fails_on_sets`: a switched par detaches a
  sub-net with a cycle in a closed component, which gives finitely many entries), so the source
  side here cannot be read on sets.
- No execution correspondence (item (iii)(c), open): nothing says that executing the source test
  on the position-site colours presents the located test.
- Not Thm 4.31's MLL root star: located tests have no roots, so `⊥^1`, `⊥^R` and connectedness
  have no counterpart here. `CorrectMIX` is acyclicity of every switching graph (MLL+MIX).
- Not membership of `V` in `⟦⊢ Γ⟧`, not soundness (ES2022 Thm 6.7), and not the source's
  unrestricted orthogonality: `O_L` is #292's relation, `⊥^fin` counting classes restricted to
  linear unions located at `L`.
-/

namespace TranscendentalSyntax.MLL

open SourceStellar

namespace ProofStructure

variable {n : Nat} {p : ProofStructure n}

/-- **The located test is acyclic exactly when the switching graph has no cycle**, for one
switching: for a well-formed, well-typed, cut-free structure with conclusions `Γ` and stable vehicle
`V`, `V ⊎ Test(⊢ Γ)^ϕ` is acyclic exactly when the switching graph of `p.switchingOf ϕ` has no
cycle. One way is #314's `not_hasCycle_of_switchingTest`; the other is #316's proof of
`switchingTest_acyclic_of_correctMIX` for one switching. Dependency graphs only. -/
theorem switchingTest_acyclic_iff_not_hasCycle (hwf : p.WellFormed = true) (hcut : p.cuts = [])
    {label : Fin n → Formula} (hty : p.WellTyped label = true) {Γ : List Formula}
    (hΓ : p.conclusions.map label = Γ) {V : RawConstellation signature}
    (hV : p.stableVehicle? = some V) (ϕ : Switching) :
    DependencyAcyclic (V.disjointUnion (switchingTest Γ ϕ)) selectStable ↔
      ¬ (p.switching (p.switchingOf ϕ)).HasCycle := by
  refine ⟨not_hasCycle_of_switchingTest hwf hcut hty hΓ ϕ hV, fun hno => ?_⟩
  obtain ⟨Φ, hΦ⟩ := Option.isSome_iff_exists.mp (test?_isSome hwf hty (switchingOf_length ϕ))
  obtain ⟨Ψ, hΨ⟩ := Option.isSome_iff_exists.mp (testVehicle?_isSome hwf hty)
  obtain ⟨Φ', hΦ', -⟩ := stableTest?_of_test? hwf hcut hΦ
  have hnamed := named_of_wellTyped hwf hty
  have hrel := (stable_union hwf hcut hΦ hΨ hΦ' hV).2.2
  have hCT : DependencyAcyclic (Φ.disjointUnion Ψ) selectCT :=
    (dependencyAcyclic_iff_not_hasCycle hwf hcut hΦ hΨ).mpr hno
  have hstable : DependencyAcyclic (Φ'.disjointUnion V) selectStable := by
    refine DependencyAcyclic.of_linkedRefs (fun a b v' w' ha hb hd => ?_) hCT
    rcases rayRef_raysRelated hrel a.1 a.2 with ⟨-, h⟩ | ⟨v, v₁, hv, hv₁, hrv⟩
    · rw [h] at ha; cases ha
    rcases rayRef_raysRelated hrel b.1 b.2 with ⟨-, h⟩ | ⟨w, w₁, hw, hw₁, hrw⟩
    · rw [h] at hb; cases hb
    rw [ha] at hv₁
    cases hv₁
    rw [hb] at hw₁
    cases hw₁
    exact ⟨v, w, hv, hw, (RayStable.dual_iff hwf hcut hnamed hrv hrw).mpr hd⟩
  exact (stable_contraction hwf hcut hty hΓ ϕ hΦ hΨ hΦ' hV).dependencyAcyclic_of_lifts
    (stable_lifts ϕ hΦ' hV) (stable_connected hwf hcut hty hΓ ϕ hΦ hΨ hΦ' hV) hstable

/-- **The source-faithful test and the located test, per switching** (item (iii)(b) of #58's C3
scoping note): for a well-formed, well-typed, cut-free structure with conclusions `Γ`, vehicle `Ψ`
and stable vehicle `V`, and a located switching `ϕ`, the library's test `R` at `p.switchingOf ϕ`
(#240's reading of ES2022 Def 4.27 and Cor 4.32's first point) has `R ⊥^fin Ψ` counting classes
exactly when `V` is orthogonal (#292's `O_L`) to the located test `Test(⊢ Γ)^ϕ` at the leaf sites
of `Γ` (#319). Through dependency graphs, without an execution correspondence; counting classes
only, since on sets of entries the source side fails per switching
(`cor4_32_first_point_fails_on_sets`). -/
theorem orthogonalFinClasses_iff_orthogonalLinearAt (hwf : p.WellFormed = true)
    (hcut : p.cuts = []) {label : Fin n → Formula} (hty : p.WellTyped label = true)
    {Γ : List Formula} (hΓ : p.conclusions.map label = Γ) {V : RawConstellation signature}
    (hV : p.stableVehicle? = some V) (ϕ : Switching) {R Ψ : RawConstellation signature}
    (hR : p.test? (p.switchingOf ϕ) = some R) (hΨ : p.testVehicle? = some Ψ) :
    OrthogonalFinClasses selectCT R Ψ ↔
      stableLocations.OrthogonalLinearAt selectStable (leafSites Γ) V (switchingTest Γ ϕ) := by
  rw [← forest_iff_orthogonalFinClasses hwf hcut hR hΨ, SwitchingGraph.forest_eq_true_iff,
    Locations.orthogonalLinearAt_iff_dependencyAcyclic (stableVehicle_linearAt hwf hcut hty hΓ hV)
      (switchingTest_linearAt Γ ϕ),
    switchingTest_acyclic_iff_not_hasCycle hwf hcut hty hΓ hV ϕ]
  exact ⟨fun h => ⟨union_atMostOnePartner hwf hcut hty hΓ hV ϕ, h.2⟩,
    fun h => ⟨switching_edgesScoped hwf _, h.2⟩⟩

/-- **Every list switching is covered**: for a well-formed, well-typed, cut-free structure, every
list switching `c` of the right length is `p.switchingOf ϕ` for a located switching `ϕ` (#314's
`exists_switchingOf`), at which the source-faithful test passes, counting classes, exactly when
the located one does. -/
theorem exists_switchingOf_orthogonalFinClasses_iff (hwf : p.WellFormed = true)
    (hcut : p.cuts = []) {label : Fin n → Formula} (hty : p.WellTyped label = true)
    {Γ : List Formula} (hΓ : p.conclusions.map label = Γ) {V : RawConstellation signature}
    (hV : p.stableVehicle? = some V) {c : List Bool} (hc : c.length = p.pars.length)
    {R Ψ : RawConstellation signature} (hR : p.test? c = some R) (hΨ : p.testVehicle? = some Ψ) :
    ∃ ϕ : Switching, p.switchingOf ϕ = c ∧ (OrthogonalFinClasses selectCT R Ψ ↔
      stableLocations.OrthogonalLinearAt selectStable (leafSites Γ) V (switchingTest Γ ϕ)) := by
  obtain ⟨ϕ, rfl⟩ := exists_switchingOf hwf hcut hty hc
  exact ⟨ϕ, rfl, orthogonalFinClasses_iff_orthogonalLinearAt hwf hcut hty hΓ hV ϕ hR hΨ⟩

/-- **Over all switchings** (item (iii)(a) of #58's C3 scoping note), from the per-switching
result: for a well-formed, well-typed, cut-free structure with conclusions `Γ` and stable vehicle
`V`, the source-faithful test passes counting classes at every list switching exactly when `V` is
orthogonal to every located switching test at the leaf sites of `Γ`. Both sides are equivalent to
`CorrectMIX` (#240's `correctMIX_iff_orthogonalFinClasses`, #319's
`correctMIX_iff_orthogonalLinearAt_leafSites`), so this says nothing beyond them. -/
theorem forall_orthogonalFinClasses_iff_forall_orthogonalLinearAt (hwf : p.WellFormed = true)
    (hcut : p.cuts = []) {label : Fin n → Formula} (hty : p.WellTyped label = true)
    {Γ : List Formula} (hΓ : p.conclusions.map label = Γ) {V : RawConstellation signature}
    (hV : p.stableVehicle? = some V) :
    (∀ (c : List Bool) (R Ψ : RawConstellation signature),
        p.test? c = some R → p.testVehicle? = some Ψ → OrthogonalFinClasses selectCT R Ψ) ↔
      ∀ ϕ : Switching,
        stableLocations.OrthogonalLinearAt selectStable (leafSites Γ) V (switchingTest Γ ϕ) := by
  refine ⟨fun h ϕ => ?_, fun h c R Ψ hR hΨ => ?_⟩
  · obtain ⟨R, hR⟩ := Option.isSome_iff_exists.mp (test?_isSome hwf hty (switchingOf_length ϕ))
    obtain ⟨Ψ, hΨ⟩ := Option.isSome_iff_exists.mp (testVehicle?_isSome hwf hty)
    exact (orthogonalFinClasses_iff_orthogonalLinearAt hwf hcut hty hΓ hV ϕ hR hΨ).mp
      (h _ R Ψ hR hΨ)
  · have hc : c.length = p.pars.length := by
      unfold test? at hR
      split at hR
      · assumption
      · cases hR
    obtain ⟨ϕ, -, hiff⟩ := exists_switchingOf_orthogonalFinClasses_iff hwf hcut hty hΓ hV hc hR hΨ
    exact hiff.mpr (h ϕ)

end ProofStructure

end TranscendentalSyntax.MLL
