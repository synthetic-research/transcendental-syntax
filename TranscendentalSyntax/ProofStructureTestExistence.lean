import TranscendentalSyntax.ProofStructureCutElimination
import TranscendentalSyntax.SequentTestCorrespondence

/-!
# The tests, adapters and vehicles of a typed cut-free structure

ES2022 Prop 5.7 reads: "Let S be a cut-free proof-structure. For all switching ϕ of S, there
exists an MLL sequent ⊢ Γ and a constellation of adapters Φ such that
Ex(Φ_S^{test(ϕ)}) = Ex(Test(⊢ Γ)^ϕ ⊎ Φ)". `SequentTestCorrespondence` (#217) proves it up to
the renaming of roots, and Lemma 5.2 in Prop 5.9's instance (i), for constellations that it
assumes constructed: the test `Φ_S^{test(ϕ)}` (`ProofStructure.test?`), the adapters
(`ProofStructure.adapters?`) and the vehicle `+t.Φ^ax_S` (`ProofStructure.testVehicle?`). This
module shows that they are constructed for every well-formed, well-typed, cut-free structure,
and states #217's results with nothing assumed about them.

- **Addresses exist** (`ProofStructure.address?_isSome_of_wellTyped`): in a well-typed
  structure the climb of Def 4.9 from a live atom ends within its fuel, since labels grow
  strictly along it (#216's `name?_isSome`). So every end of an axiom has an address
  (`ProofStructure.axiom_address?_isSome`).
- **So the constellations are constructed:**
  - the vehicles with either colour, `+c.Φ^ax_S` and `+t.Φ^ax_S`
    (`ProofStructure.vehicleWith?_isSome`, `ProofStructure.vehicle?_isSome`,
    `ProofStructure.testVehicle?_isSome`), and the computational content of Def 4.17
    (`ProofStructure.computationalContent?_isSome_of_wellTyped`);
  - the test of every switching with one choice for each par link
    (`ProofStructure.test?_isSome`), in particular of the switching that a switching of the
    sequent gives (`ProofStructure.switchingOf_length`);
  - the adapters (`ProofStructure.adapters?_isSome`).
- **Every switching of the structure comes from one of its sequent**
  (`ProofStructure.exists_switchingOf`): a structure's par links have distinct conclusions,
  each the conclusion of one link (Def 4.1), and distinct conclusions have distinct names
  (#216). So Prop 5.7's quantifier over the structure's switchings can be read through the
  sequent's, as #217's statements do.
- **ES2022 Prop 5.7's existential form, restricted to well-typed cut-free structures and up
  to the renaming of roots** (`ProofStructure.exists_sequentTest_entries`): for every
  switching of the structure there are a switching `ϕ` of the sequent `⊢ Γ` of its
  conclusions' labels that gives it, and the adapters `Φ`, adapters in Def 5.6's sense for the
  vehicle beside the sequent's test, such that the entries of `Ex(Test(⊢ Γ)^ϕ ⊎ Φ)` are those
  of `Ex(Φ_S^{test(ϕ)})`, renamed by #217's `μ`.
- **Lemma 5.2 in Prop 5.9's instance (i), with nothing assumed**
  (`ProofStructure.sequentTest_vehicle_entries_of_wellTyped`, and the orthogonality
  statements `ProofStructure.sequentTest_vehicle_orthogonalFin_of_wellTyped`,
  `ProofStructure.sequentTest_vehicle_orthogonalOne_of_wellTyped`,
  `ProofStructure.sequentTest_test_orthogonalFin_of_wellTyped`,
  `ProofStructure.sequentTest_test_orthogonalOne_of_wellTyped`).

Scope: the ray-injective reconstruction of ES2022's execution, under `hMGU`, for cut-free
well-formed proof-structures, well typed with their conclusions labelled by `Γ`. That is a
restriction of Prop 5.7's domain: ES2022's Prop 5.7 assumes only "a cut-free
proof-structure". The typing excludes the cycles of tensor and par links that Def 4.1 allows
and that would leave an atom without an address. So Prop 5.7 holds here with the source's
existential witnesses, on that restricted domain.

**The reading of Def 5.4** (`SequentTests`) is a reconstruction between two editions.
- ES2022's Def 5.4 excludes the atomic vertices' translations.
- The thesis's §69.15 (tel-04179276v2) indexes the test by every vertex, `Test[v] := v⋆`,
  and its §69.20 says the atomic translations correspond to adapters.
- `SequentTests` moves the atoms' stars to the adapters and keeps every conclusion star,
  atomic or not. Neither edition states exactly this convention, and #219 shows the
  literal 2022 reading breaks Prop 5.7.

As in #217, the equality is of sets of entries, up to the renaming of roots, and the
orthogonality relations are `⊥^fin` and `⊥^1` read on sets.
-/

namespace TranscendentalSyntax.MLL

open SourceStellar

variable {n : Nat}

namespace ProofStructure

variable {p : ProofStructure n}

/-! ## Addresses -/

/-- An end of an axiom is an atom. -/
theorem isAtom_of_mem_axioms {e : Edge n} (he : e ∈ p.axioms) {v : Fin n}
    (hv : e.1 = v ∨ e.2 = v) : p.IsAtom v = true := by
  unfold IsAtom
  refine List.any_eq_true.mpr ⟨e, he, ?_⟩
  rcases hv with rfl | rfl <;> simp

/-- In a well-formed structure, an end of an axiom is live. -/
theorem mem_live_of_mem_axioms (hwf : p.WellFormed = true) {e : Edge n} (he : e ∈ p.axioms)
    {v : Fin n} (hv : e.1 = v ∨ e.2 = v) : v ∈ p.live := by
  have hlive := ((wellFormed_iff p).mp hwf).2.1 e he
  rcases hv with rfl | rfl
  · exact hlive.1
  · exact hlive.2

/-- **In a well-typed structure every live atom has an address**: the climb of Def 4.9 ends
within its fuel, since labels grow strictly along it (#216's `name?_isSome`). -/
theorem address?_isSome_of_wellTyped (hwf : p.WellFormed = true) {label : Fin n → Formula}
    (hty : p.WellTyped label = true) {v : Fin n} (hv : v ∈ p.live) (ha : p.IsAtom v = true) :
    (p.address? v).isSome := by
  have h := name?_isSome hwf hty hv
  unfold name? at h
  unfold address?
  simp only [ha, ↓reduceIte]
  cases hc : p.climb n v [] with
  | none => rw [hc] at h; cases h
  | some cρ => rfl

/-- **Every end of an axiom of a well-typed structure has an address.** -/
theorem axiom_address?_isSome (hwf : p.WellFormed = true) {label : Fin n → Formula}
    (hty : p.WellTyped label = true) {e : Edge n} (he : e ∈ p.axioms) :
    (p.address? e.1).isSome ∧ (p.address? e.2).isSome :=
  ⟨address?_isSome_of_wellTyped hwf hty (mem_live_of_mem_axioms hwf he (.inl rfl))
      (isAtom_of_mem_axioms he (.inl rfl)),
    address?_isSome_of_wellTyped hwf hty (mem_live_of_mem_axioms hwf he (.inr rfl))
      (isAtom_of_mem_axioms he (.inr rfl))⟩

/-- An end of an axiom, listed as `test?` and `adapters?` list the atoms. -/
theorem exists_axiom_of_mem_ends {v : Fin n} (hv : v ∈ p.axioms.flatMap fun e => [e.1, e.2]) :
    ∃ e ∈ p.axioms, e.1 = v ∨ e.2 = v := by
  obtain ⟨e, he, hv⟩ := List.mem_flatMap.mp hv
  refine ⟨e, he, ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl
  · exact .inl rfl
  · exact .inr rfl

/-- **Every listed atom of a well-typed structure has an address.** -/
theorem end_address?_isSome (hwf : p.WellFormed = true) {label : Fin n → Formula}
    (hty : p.WellTyped label = true) {v : Fin n}
    (hv : v ∈ p.axioms.flatMap fun e => [e.1, e.2]) : (p.address? v).isSome := by
  obtain ⟨e, he, hev⟩ := exists_axiom_of_mem_ends hv
  exact address?_isSome_of_wellTyped hwf hty (mem_live_of_mem_axioms hwf he hev)
    (isAtom_of_mem_axioms he hev)

/-! ## The vehicles and the computational content -/

/-- An axiom's star with the colour `k` exists when both its ends have addresses. -/
theorem axiomStarWith?_isSome (k : Colour) {e : Edge n} (h₁ : (p.address? e.1).isSome)
    (h₂ : (p.address? e.2).isSome) : (p.axiomStarWith? k e).isSome := by
  obtain ⟨⟨c₁, π₁⟩, h₁⟩ := Option.isSome_iff_exists.mp h₁
  obtain ⟨⟨c₂, π₂⟩, h₂⟩ := Option.isSome_iff_exists.mp h₂
  simp [axiomStarWith?, h₁, h₂]

/-- **The vehicle with either colour of a well-typed structure is constructed.** -/
theorem vehicleWith?_isSome (hwf : p.WellFormed = true) {label : Fin n → Formula}
    (hty : p.WellTyped label = true) (k : Colour) : (p.vehicleWith? k).isSome := by
  obtain ⟨M, hM⟩ := Option.isSome_iff_exists.mp (List.mapM_isSome_of_forall fun e he =>
    axiomStarWith?_isSome k (axiom_address?_isSome hwf hty he).1
      (axiom_address?_isSome hwf hty he).2)
  simp [vehicleWith?, hM]

/-- **The vehicle `+c.Φ^ax_S` of a well-typed structure is constructed.** -/
theorem vehicle?_isSome (hwf : p.WellFormed = true) {label : Fin n → Formula}
    (hty : p.WellTyped label = true) : p.vehicle?.isSome :=
  vehicleWith?_isSome hwf hty .c

/-- **The vehicle `+t.Φ^ax_S` that the tests face is constructed.** -/
theorem testVehicle?_isSome (hwf : p.WellFormed = true) {label : Fin n → Formula}
    (hty : p.WellTyped label = true) : p.testVehicle?.isSome :=
  vehicleWith?_isSome hwf hty .t

/-- **The computational content of Def 4.17 of a well-typed structure is constructed.** -/
theorem computationalContent?_isSome_of_wellTyped (hwf : p.WellFormed = true)
    {label : Fin n → Formula} (hty : p.WellTyped label = true) :
    p.computationalContent?.isSome :=
  computationalContent?_isSome_iff.mpr fun _ he => axiom_address?_isSome hwf hty he

/-! ## The tests and the adapters -/

/-- An atom's test star exists when it has an address. -/
theorem atomTestStar?_isSome {v : Fin n} (h : (p.address? v).isSome) :
    (p.atomTestStar? v).isSome := by
  obtain ⟨⟨c, π⟩, h⟩ := Option.isSome_iff_exists.mp h
  simp [atomTestStar?, h]

/-- **The test of a well-typed structure is constructed for every switching with one choice
for each par link.** -/
theorem test?_isSome (hwf : p.WellFormed = true) {label : Fin n → Formula}
    (hty : p.WellTyped label = true) {choices : List Bool}
    (hlen : choices.length = p.pars.length) : (p.test? choices).isSome := by
  obtain ⟨atoms, hatoms⟩ := Option.isSome_iff_exists.mp (List.mapM_isSome_of_forall fun _ hv =>
    atomTestStar?_isSome (end_address?_isSome hwf hty hv))
  simp [test?, hlen, hatoms]

/-- The switching of a structure's par links that a switching of its sequent gives has one
choice for each par link. -/
theorem switchingOf_length (ϕ : SequentVertex → Bool) :
    (p.switchingOf ϕ).length = p.pars.length := by
  simp [switchingOf]

/-- An atom's adapter exists when it has an address. -/
theorem adapter?_isSome {v : Fin n} (h : (p.address? v).isSome) : (p.adapter? v).isSome := by
  obtain ⟨⟨c, π⟩, h⟩ := Option.isSome_iff_exists.mp h
  simp [adapter?, h]

/-- **The adapters of a well-typed structure are constructed.** -/
theorem adapters?_isSome (hwf : p.WellFormed = true) {label : Fin n → Formula}
    (hty : p.WellTyped label = true) : p.adapters?.isSome := by
  obtain ⟨M, hM⟩ := Option.isSome_iff_exists.mp (List.mapM_isSome_of_forall fun _ hv =>
    adapter?_isSome (end_address?_isSome hwf hty hv))
  simp [adapters?, hM]

/-! ## Every switching of the structure comes from one of its sequent -/

/-- Two entries at distinct indices that satisfy a test make the filter at least two long. -/
private theorem two_le_length_filter {α : Type} {P : α → Bool} :
    ∀ {l : List α} {i j : Nat} (hi : i < l.length) (hj : j < l.length), i < j →
      P l[i] = true → P l[j] = true → 2 ≤ (l.filter P).length
  | [], _, _, hi, _, _, _, _ => absurd hi (Nat.not_lt_zero _)
  | _ :: _, 0, 0, _, _, h, _, _ => absurd h (Nat.lt_irrefl 0)
  | _ :: _, _ + 1, 0, _, _, h, _, _ => absurd h (Nat.not_lt_zero _)
  | a :: l, 0, j + 1, _, hj, _, hPi, hPj => by
      rw [List.getElem_cons_succ] at hPj
      have hj' : j < l.length := by simp only [List.length_cons] at hj; omega
      have h1 : 0 < (l.filter P).length :=
        List.length_filter_pos_iff.mpr ⟨l[j]'hj', List.getElem_mem hj', hPj⟩
      simp only [List.getElem_cons_zero] at hPi
      simp only [List.filter_cons, hPi, ite_true, List.length_cons]
      omega
  | a :: l, i + 1, j + 1, hi, hj, hij, hPi, hPj => by
      rw [List.getElem_cons_succ] at hPi hPj
      have ih := two_le_length_filter (l := l) (i := i) (j := j)
        (by simp only [List.length_cons] at hi; omega)
        (by simp only [List.length_cons] at hj; omega) (by omega) hPi hPj
      cases hPa : P a
      · simp only [List.filter_cons, hPa, Bool.false_eq_true, ite_false]
        exact ih
      · simp only [List.filter_cons, hPa, ite_true, List.length_cons]
        omega

/-- **A structure's par links at distinct indices have distinct conclusions**, under Def 4.1:
each live position is the conclusion of exactly one link. -/
theorem pars_principal_inj (hwf : p.WellFormed = true) {i j : Nat} (hi : i < p.pars.length)
    (hj : j < p.pars.length) (h : p.pars[i].principal = p.pars[j].principal) : i = j := by
  refine Classical.byContradiction fun hne => ?_
  have hmem : p.pars[i] ∈ p.tensors ++ p.pars := List.mem_append_right _ (List.getElem_mem _)
  have hlive : p.pars[i].principal ∈ p.live := (((wellFormed_iff p).mp hwf).2.2.1 _ hmem).1
  have hc := (((wellFormed_iff p).mp hwf).2.2.2.2 _ hlive).1
  have h2 : 2 ≤ (p.pars.filter fun l => l.principal == p.pars[i].principal).length := by
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · exact two_le_length_filter hi hj hlt (by simp) (by simp [h])
    · exact two_le_length_filter hj hi hlt (by simp [h]) (by simp)
  unfold introCount at hc
  omega

/-- **Distinct live positions of a cut-free well-typed structure have distinct names** (#216). -/
theorem nameOf_inj (hwf : p.WellFormed = true) (hcf : p.cuts = []) {label : Fin n → Formula}
    (hty : p.WellTyped label = true) {v v' : Fin n} (hv : v ∈ p.live) (hv' : v' ∈ p.live)
    (h : p.nameOf v = p.nameOf v') : v = v' := by
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (name?_isSome hwf hty hv)
  obtain ⟨w', hw'⟩ := Option.isSome_iff_exists.mp (name?_isSome hwf hty hv')
  have hww : w = w' := (nameOf_eq hw).symm.trans (h.trans (nameOf_eq hw'))
  subst hww
  exact name?_injective hwf hcf hv hv' hw hw'

/-- **Every switching of a cut-free well-typed structure comes from a switching of its
sequent**: a choice for each par link is the choice that some switching of the sequent's par
vertices makes at that link's name. The par links have distinct conclusions, with distinct
names. -/
theorem exists_switchingOf (hwf : p.WellFormed = true) (hcf : p.cuts = [])
    {label : Fin n → Formula} (hty : p.WellTyped label = true) {choices : List Bool}
    (hlen : choices.length = p.pars.length) :
    ∃ ϕ : SequentVertex → Bool, p.switchingOf ϕ = choices := by
  refine ⟨fun w => if h : ∃ i : Fin p.pars.length, p.nameOf (p.pars[i.val]'i.isLt).principal = w
    then choices[(Classical.choose h).val]'(by have := (Classical.choose h).isLt; omega)
    else false, ?_⟩
  unfold switchingOf
  refine List.ext_getElem (by rw [List.length_map, hlen]) fun k h₁ h₂ => ?_
  rw [List.getElem_map]
  have hk : k < p.pars.length := by rw [List.length_map] at h₁; exact h₁
  have hex : ∃ i : Fin p.pars.length, p.nameOf (p.pars[i.val]'i.isLt).principal =
      p.nameOf (p.pars[k]'hk).principal := ⟨⟨k, hk⟩, rfl⟩
  dsimp only
  split
  · rename_i h
    have hspec := Classical.choose_spec h
    have hc := (Classical.choose h).isLt
    have hlive : ∀ {m : Nat} (hm : m < p.pars.length), (p.pars[m]'hm).principal ∈ p.live :=
      fun hm => (((wellFormed_iff p).mp hwf).2.2.1 _
        (List.mem_append_right _ (List.getElem_mem hm))).1
    have hidx : (Classical.choose h).val = k :=
      pars_principal_inj hwf hc hk (nameOf_inj hwf hcf hty (hlive hc) (hlive hk) hspec)
    simp only [hidx]
  · rename_i h
    exact absurd hex h

/-! ## ES2022 Prop 5.7 and Prop 5.9's instance (i), with nothing assumed constructed -/

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **ES2022 Prop 5.7's existential form, restricted to well-typed cut-free structures and up
to the renaming of roots**: for every switching of a cut-free well-typed structure, with its
conclusions labelled by `Γ`, there are a switching `ϕ` of the sequent `⊢ Γ` that gives it, the
structure's test `Φ_S^{test(ϕ)}`, and its adapters `Φ`, adapters in Def 5.6's sense for the
vehicle `+t.Φ^ax_S` beside `Test(⊢ Γ)^ϕ`, such that the entries of `Ex(Test(⊢ Γ)^ϕ ⊎ Φ)` are
those of `Ex(Φ_S^{test(ϕ)})`, renamed by #217's `μ`. -/
theorem exists_sequentTest_entries (hwf : p.WellFormed = true) (hcf : p.cuts = [])
    {label : Fin n → Formula} (hty : p.WellTyped label = true) {Γ : List Formula}
    (hΓ : p.conclusions.map label = Γ) {choices : List Bool}
    (hlen : choices.length = p.pars.length) :
    ∃ (ϕ : SequentVertex → Bool) (R A V : RawConstellation signature),
      p.switchingOf ϕ = choices ∧ p.test? choices = some R ∧ p.adapters? = some A ∧
      p.testVehicle? = some V ∧
      (∀ {i : Nat} {s : RawStar signature}, A i = some s →
        (V.disjointUnion (sequentTest Γ ϕ)).IsAdapter s) ∧
      ∀ s, rayInjectiveExecutionEntries hMGU ((sequentTest Γ ϕ).disjointUnion A) selectCT s ↔
        ∃ t, rayInjectiveExecutionEntries hMGU R selectCT t ∧
          UnorderedAlphaStar.mapHeads (testRenaming hwf hcf) t = s := by
  obtain ⟨ϕ, hϕ⟩ := exists_switchingOf hwf hcf hty hlen
  obtain ⟨R, hR⟩ := Option.isSome_iff_exists.mp (test?_isSome hwf hty hlen)
  obtain ⟨A, hA⟩ := Option.isSome_iff_exists.mp (adapters?_isSome hwf hty)
  obtain ⟨V, hV⟩ := Option.isSome_iff_exists.mp (testVehicle?_isSome hwf hty)
  have hR' : p.test? (p.switchingOf ϕ) = some R := by rw [hϕ]; exact hR
  exact ⟨ϕ, R, A, V, hϕ, hR, hA, hV,
    fun hs => adapters_isAdapter_of_typed hwf hcf hty hΓ hV hA ϕ hs,
    sequentTest_entries hMGU hwf hcf hty hΓ ϕ hR' hA⟩

/-- **Lemma 5.2's identity in Prop 5.9's instance (i), as sets, with nothing assumed
constructed**: for a cut-free well-typed structure, with its conclusions labelled by `Γ`, and a
switching `ϕ` of `ST(⊢ Γ)`, its adapters `Φ` and its vehicle `Ψ = +t.Φ^ax_S` exist, and
`Ex(Ex(Test(⊢ Γ)^ϕ ⊎ Φ) ⊎ Ψ)` and `Ex(Test(⊢ Γ)^ϕ ⊎ Φ ⊎ Ψ)` have the same entries. -/
theorem sequentTest_vehicle_entries_of_wellTyped (hwf : p.WellFormed = true) (hcf : p.cuts = [])
    {label : Fin n → Formula} (hty : p.WellTyped label = true) {Γ : List Formula}
    (hΓ : p.conclusions.map label = Γ) (ϕ : SequentVertex → Bool) :
    ∃ A V : RawConstellation signature, p.adapters? = some A ∧ p.testVehicle? = some V ∧
      rayInjectiveExecutionEntries hMGU
          ((rayInjectiveExecutionRaw hMGU ((sequentTest Γ ϕ).disjointUnion A) selectCT).disjointUnion
            V) selectCT =
        rayInjectiveExecutionEntries hMGU (((sequentTest Γ ϕ).disjointUnion A).disjointUnion V)
          selectCT := by
  obtain ⟨R, hR⟩ := Option.isSome_iff_exists.mp (test?_isSome hwf hty (switchingOf_length ϕ))
  obtain ⟨A, hA⟩ := Option.isSome_iff_exists.mp (adapters?_isSome hwf hty)
  obtain ⟨V, hV⟩ := Option.isSome_iff_exists.mp (testVehicle?_isSome hwf hty)
  exact ⟨A, V, hA, hV, sequentTest_vehicle_entries hMGU hwf hcf hty hΓ ϕ hR hA hV⟩

/-- **Lemma 5.2 for `⊥^fin` in Prop 5.9's instance (i), on sets, with nothing assumed
constructed**: `Test(⊢ Γ)^ϕ ⊎ Φ ⊥^fin Ψ` exactly when `Ex(Test(⊢ Γ)^ϕ ⊎ Φ) ⊥^fin Ψ`. -/
theorem sequentTest_vehicle_orthogonalFin_of_wellTyped (hwf : p.WellFormed = true)
    (hcf : p.cuts = []) {label : Fin n → Formula} (hty : p.WellTyped label = true)
    {Γ : List Formula} (hΓ : p.conclusions.map label = Γ) (ϕ : SequentVertex → Bool) :
    ∃ A V : RawConstellation signature, p.adapters? = some A ∧ p.testVehicle? = some V ∧
      (OrthogonalFin hMGU selectCT ((sequentTest Γ ϕ).disjointUnion A) V ↔
        OrthogonalFin hMGU selectCT
          (rayInjectiveExecutionRaw hMGU ((sequentTest Γ ϕ).disjointUnion A) selectCT) V) := by
  obtain ⟨R, hR⟩ := Option.isSome_iff_exists.mp (test?_isSome hwf hty (switchingOf_length ϕ))
  obtain ⟨A, hA⟩ := Option.isSome_iff_exists.mp (adapters?_isSome hwf hty)
  obtain ⟨V, hV⟩ := Option.isSome_iff_exists.mp (testVehicle?_isSome hwf hty)
  exact ⟨A, V, hA, hV, sequentTest_vehicle_orthogonalFin_iff hMGU hwf hcf hty hΓ ϕ hR hA hV⟩

/-- **Lemma 5.2 for `⊥^1` in Prop 5.9's instance (i), on sets, with nothing assumed
constructed.** -/
theorem sequentTest_vehicle_orthogonalOne_of_wellTyped (hwf : p.WellFormed = true)
    (hcf : p.cuts = []) {label : Fin n → Formula} (hty : p.WellTyped label = true)
    {Γ : List Formula} (hΓ : p.conclusions.map label = Γ) (ϕ : SequentVertex → Bool) :
    ∃ A V : RawConstellation signature, p.adapters? = some A ∧ p.testVehicle? = some V ∧
      (OrthogonalOne hMGU selectCT ((sequentTest Γ ϕ).disjointUnion A) V ↔
        OrthogonalOne hMGU selectCT
          (rayInjectiveExecutionRaw hMGU ((sequentTest Γ ϕ).disjointUnion A) selectCT) V) := by
  obtain ⟨R, hR⟩ := Option.isSome_iff_exists.mp (test?_isSome hwf hty (switchingOf_length ϕ))
  obtain ⟨A, hA⟩ := Option.isSome_iff_exists.mp (adapters?_isSome hwf hty)
  obtain ⟨V, hV⟩ := Option.isSome_iff_exists.mp (testVehicle?_isSome hwf hty)
  exact ⟨A, V, hA, hV, sequentTest_vehicle_orthogonalOne_iff hMGU hwf hcf hty hΓ ϕ hR hA hV⟩

/-- **Instance (i) against instance (ii) for `⊥^fin`, with nothing assumed constructed**: the
structure's test, its adapters and its vehicle exist, and `Test(⊢ Γ)^ϕ ⊎ Φ` is `⊥^fin` to the
vehicle exactly when the structure's test `Φ_S^{test(ϕ)}` is. -/
theorem sequentTest_test_orthogonalFin_of_wellTyped (hwf : p.WellFormed = true)
    (hcf : p.cuts = []) {label : Fin n → Formula} (hty : p.WellTyped label = true)
    {Γ : List Formula} (hΓ : p.conclusions.map label = Γ) (ϕ : SequentVertex → Bool) :
    ∃ R A V : RawConstellation signature, p.test? (p.switchingOf ϕ) = some R ∧
      p.adapters? = some A ∧ p.testVehicle? = some V ∧
      (OrthogonalFin hMGU selectCT ((sequentTest Γ ϕ).disjointUnion A) V ↔
        OrthogonalFin hMGU selectCT R V) := by
  obtain ⟨R, hR⟩ := Option.isSome_iff_exists.mp (test?_isSome hwf hty (switchingOf_length ϕ))
  obtain ⟨A, hA⟩ := Option.isSome_iff_exists.mp (adapters?_isSome hwf hty)
  obtain ⟨V, hV⟩ := Option.isSome_iff_exists.mp (testVehicle?_isSome hwf hty)
  exact ⟨R, A, V, hR, hA, hV, sequentTest_test_orthogonalFin_iff hMGU hwf hcf hty hΓ ϕ hR hA hV⟩

/-- **Instance (i) against instance (ii) for `⊥^1`, with nothing assumed constructed.** -/
theorem sequentTest_test_orthogonalOne_of_wellTyped (hwf : p.WellFormed = true)
    (hcf : p.cuts = []) {label : Fin n → Formula} (hty : p.WellTyped label = true)
    {Γ : List Formula} (hΓ : p.conclusions.map label = Γ) (ϕ : SequentVertex → Bool) :
    ∃ R A V : RawConstellation signature, p.test? (p.switchingOf ϕ) = some R ∧
      p.adapters? = some A ∧ p.testVehicle? = some V ∧
      (OrthogonalOne hMGU selectCT ((sequentTest Γ ϕ).disjointUnion A) V ↔
        OrthogonalOne hMGU selectCT R V) := by
  obtain ⟨R, hR⟩ := Option.isSome_iff_exists.mp (test?_isSome hwf hty (switchingOf_length ϕ))
  obtain ⟨A, hA⟩ := Option.isSome_iff_exists.mp (adapters?_isSome hwf hty)
  obtain ⟨V, hV⟩ := Option.isSome_iff_exists.mp (testVehicle?_isSome hwf hty)
  exact ⟨R, A, V, hR, hA, hV, sequentTest_test_orthogonalOne_iff hMGU hwf hcf hty hΓ ϕ hR hA hV⟩

end ProofStructure

end TranscendentalSyntax.MLL
