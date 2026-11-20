import TranscendentalSyntax.LocatedProofLikeCompleteness
import TranscendentalSyntax.LocatedSwitchingConverse

/-!
# The stable vehicle and the located switching tests meet #316's linearity hypotheses

The gate that #316's review (section 1) set in #58's C3 programme: do the actual stable vehicle
`V` of a structure and #307's located switching tests `Test(⊢ Γ)^ϕ` satisfy, with no further
hypothesis, the three conditions that #316's `ProofStructure.correctMIX_iff_orthogonalLinearAt`
assumed? They do, at the leaf sites of `⊢ Γ`. This module is a reconstruction (#58's evidence
label 6), on the library's ray-injective execution, which ES2022 Def 2.16 does not ask for, at the
stable sites (`stableLocations`, `selectStable`), in #292's linear base (finite support, at most
one partner for each ray, finitely many correct saturated classes; the counting-classes reading).
It is not the sources' semantics, and not an instance of a printed result.

**The sites** (`leafSites Γ`): the address sites `s_x` of the leaves `x` of `Γ`'s syntax trees
(#314's `IsLeaf`). No position site is among them.

**The three hypotheses, proved.** For a well-formed, well-typed, cut-free structure with
conclusions `Γ` and stable vehicle `V`:
- **`V ∈ 𝒰_L`** (`ProofStructure.stableVehicle_linearAt`). Every ray of `V` is `+s_x(X)` at the
  address site of a leaf `x` of `Γ` (`ProofStructure.stableVehicle_oneSign`): an axiom's end is an
  atom, named by a vertex of `⊢ Γ` with its atomic formula (#314's `nameOf_isVertex`). All its rays
  are positive, so `V` has no link at all: at most one partner, acyclic, and so finitely many
  classes, with finite support and located at `L`.
- **`Test(⊢ Γ)^ϕ ∈ 𝒰_L`** (`switchingTest_linearAt`). Every ray of the test is `−s_x(X)` at a leaf
  `x` (#316's `switchingTest_ref`): all negative, so no link either.
- **At most one partner in `V ⊎ Test(⊢ Γ)^ϕ`** (`ProofStructure.union_atMostOnePartner`). A link
  joins a ray `+s_x(X)` of `V` to a ray `−s_x(X)` of the test, at one leaf `x`. The test holds
  `−s_x(X)` at one place only (#316's `switchingTest_ref_leafRay`). `V` holds `+s_x(X)` at one
  place only (`ProofStructure.stableVehicle_unique`): its atom's star in the stable test holds
  `−s_x(X)` (#316's `stableVehicle_address`), and the stable test beside `V` has at most one partner
  for each ray (#294's `stable_linearPair`), so two places of `+s_x(X)` in `V` would be two partners
  of that ray. The general fact used for the first two is `OneSignAt.linearAt`: a constellation
  whose rays are all of one sign at sites of `L` lies in `𝒰_L`.

**The unconditional corollary** (`ProofStructure.correctMIX_iff_orthogonalLinearAt_leafSites`):
for such a structure, `CorrectMIX` holds exactly when `V ⊎ Test(⊢ Γ)^ϕ ∈ 𝒰_L` for every switching
`ϕ`, that is when `V` is orthogonal for #292's `O_L` to every located switching test, with
`L = leafSites Γ`. #316's three hypotheses are dropped. For #315's linkings
(`correctMIX_iff_orthogonalLinearAt_of_linking`): for a linking `L` of the leaves of `Γ` and any
presentation `Φ` of its vehicle, `structureOf Γ L` is `CorrectMIX` exactly when `Φ` is orthogonal
to every located switching test of `⊢ Γ`, at `Γ`'s leaf sites. The structure is typed there by
#315's `typedSequent Γ L`, whose leaves (`leafSites_eq_of_skeleton`) and tests (#314's
`switchingTest_skeleton`) are `Γ`'s.

**What this is not.** It is orthogonality to the located switching tests only: not membership of
`V` in `⟦⊢ Γ⟧`, whose orthogonal holds far more tests than the switching tests, and not soundness
(ES2022 Thm 6.7). The located tests are #307's reconstruction, not a proved translation of ES2022
Def 5.4's tests; `O_L` is `⊥^fin` counting classes restricted to linear unions located at `L`, not
the source's unrestricted orthogonality, `⊥^1` or `⊥^R`. `CorrectMIX` is acyclicity of every
switching graph (MLL+MIX), not MLL's connectedness. Typing is used, as in #314, to name the
structure's positions. The calibration (`LocatedSwitchingLinearityExamples`) checks Example 6.10's
two linkings.
-/

namespace TranscendentalSyntax.MLL

open SourceStellar ProofLikeStructure

/-! ## The leaf sites of a sequent -/

/-- **The leaf sites of `⊢ Γ`**: the address sites `s_x` of the leaves `x` of `Γ`'s syntax trees. -/
def leafSites (Γ : List Formula) : StableSite → Prop := fun ℓ => ∃ x, IsLeaf Γ x ∧ ℓ = .address x

theorem Formula.at?_skeleton :
    ∀ (B : Formula) (π : List Branch), B.skeleton.at? π = (B.at? π).map Formula.skeleton
  | B, [] => by simp
  | .atom _, _ :: _ => rfl
  | .negAtom _, _ :: _ => rfl
  | .tensor a _, .left :: π => Formula.at?_skeleton a π
  | .tensor _ b, .right :: π => Formula.at?_skeleton b π
  | .par a _, .left :: π => Formula.at?_skeleton a π
  | .par _ b, .right :: π => Formula.at?_skeleton b π

theorem Formula.isAtomic_dual (a : Formula) : a.dual.IsAtomic = a.IsAtomic := by
  cases a <;> rfl

theorem Formula.isAtomic_skeleton (C : Formula) : C.skeleton.IsAtomic = C.IsAtomic := by
  cases C <;> rfl

/-- **A leaf of the skeleton is a leaf**: replacing the atoms changes no leaf. -/
theorem isLeaf_map_skeleton (Γ : List Formula) (x : SequentVertex) :
    IsLeaf (Γ.map Formula.skeleton) x ↔ IsLeaf Γ x := by
  constructor
  · rintro ⟨C, ⟨B, hB, hC⟩, hat⟩
    rw [List.getElem?_map] at hB
    cases hB₀ : Γ[x.1]? with
    | none => rw [hB₀] at hB; cases hB
    | some B₀ =>
    rw [hB₀] at hB
    cases hB
    rw [Formula.at?_skeleton] at hC
    cases hC₀ : B₀.at? x.2 with
    | none => rw [hC₀] at hC; cases hC
    | some C₀ =>
    rw [hC₀] at hC
    cases hC
    exact ⟨C₀, ⟨B₀, hB₀, hC₀⟩, by rwa [Formula.isAtomic_skeleton] at hat⟩
  · rintro ⟨C, ⟨B, hB, hC⟩, hat⟩
    exact ⟨C.skeleton, ⟨B.skeleton, by rw [List.getElem?_map, hB]; rfl,
      by rw [Formula.at?_skeleton, hC]; rfl⟩, by rwa [Formula.isAtomic_skeleton]⟩

/-- **Two sequents with one skeleton have the same leaf sites.** -/
theorem leafSites_eq_of_skeleton {Γ Δ : List Formula}
    (h : Γ.map Formula.skeleton = Δ.map Formula.skeleton) : leafSites Γ = leafSites Δ := by
  have e : ∀ x, IsLeaf Γ x ↔ IsLeaf Δ x := fun x => by
    rw [← isLeaf_map_skeleton Γ, ← isLeaf_map_skeleton Δ, h]
  funext ℓ
  exact propext ⟨fun ⟨x, hx, hℓ⟩ => ⟨x, (e x).mp hx, hℓ⟩, fun ⟨x, hx, hℓ⟩ => ⟨x, (e x).mpr hx, hℓ⟩⟩

/-! ## Rays of one sign: no link -/

section OneSign

variable {Φ : RawConstellation signature} {L : StableSite → Prop} {b : Bool}

/-- **Every ray of `Φ` is `±ℓ(X)` with the one sign `b`, at a site `ℓ` of `L`.** -/
def OneSignAt (b : Bool) (L : StableSite → Prop) (Φ : RawConstellation signature) : Prop :=
  ∀ i t v, Φ.rayRef i t = some v → ∃ ℓ, L ℓ ∧ v = stableRay b ℓ

/-- **Two rays of one sign are never dual.** -/
theorem OneSignAt.not_dual (h : OneSignAt b L Φ) {i j : Nat} (r : IndexedRay Φ i)
    (s : IndexedRay Φ j) : ¬ Dual selectStable r.value s.value := by
  obtain ⟨ℓ, -, hr⟩ := h i _ _ r.rayRef_eq
  obtain ⟨ℓ', -, hs⟩ := h j _ _ s.rayRef_eq
  rw [hr, hs, dual_stableRay_iff]
  rintro ⟨-, -, hb, -⟩
  cases b <;> exact absurd hb (by decide)

theorem OneSignAt.atMostOnePartner (h : OneSignAt b L Φ) : Φ.AtMostOnePartner selectStable :=
  fun r s _ hs _ => absurd hs (h.not_dual r s)

theorem OneSignAt.dependencyAcyclic (h : OneSignAt b L Φ) : DependencyAcyclic Φ selectStable :=
  fun t _ _ => absurd t.link.dual (h.not_dual _ _)

theorem OneSignAt.locatedAt (h : OneSignAt b L Φ) : stableLocations.LocatedAt L selectStable Φ :=
  Locations.locatedAt_iff_refs.mpr fun a v ha _ =>
    let ⟨ℓ, hℓ, hv⟩ := h a.1 a.2 v ha
    ⟨ℓ, hℓ, hv ▸ stableRay_at b ℓ⟩

/-- **A constellation of one sign at sites of `L`, with finite support, lies in `𝒰_L`**: it has
no link, so at most one partner, no cycle, and so finitely many classes. -/
theorem OneSignAt.linearAt (h : OneSignAt b L Φ) {N : Nat} (hN : Φ.SupportBelow N) :
    stableLocations.LinearAt selectStable L Φ :=
  have hl : stableLocations.LocatedAt L selectStable Φ := h.locatedAt
  ⟨⟨⟨N, hN⟩, h.atMostOnePartner,
    (RawConstellation.AtMostOnePartner.finiteClasses_iff_dependencyAcyclic hN h.atMostOnePartner
      (Locations.LocatedAt.renamingLinked hl)).mpr h.dependencyAcyclic⟩, hl⟩

end OneSign

/-! ## The located switching test lies in `𝒰_L` -/

theorem supportBelow_ofList (l : List (RawStar signature)) :
    (RawConstellation.ofList l).SupportBelow l.length := fun i hi =>
  Nat.lt_of_not_le fun hle => by
    change (l[i]?).isSome = true at hi
    rw [List.getElem?_eq_none hle] at hi
    cases hi

theorem supportBelow_empty : (emptyConstellation signature).SupportBelow 0 := fun i hi => by
  simp [emptyConstellation] at hi

theorem testRest_supportBelow (ϕ : Switching) :
    ∀ (A : Formula) (w : SequentVertex), ∃ N, (testRest ϕ A w).SupportBelow N
  | .atom _, _ => ⟨0, supportBelow_empty⟩
  | .negAtom _, _ => ⟨0, supportBelow_empty⟩
  | .tensor a b, w => by
      obtain ⟨_, h₁⟩ := testRest_supportBelow ϕ a (child w .left)
      obtain ⟨_, h₂⟩ := testRest_supportBelow ϕ b (child w .right)
      exact ⟨_, h₁.disjointUnion h₂⟩
  | .par a b, w => by
      obtain ⟨_, h₁⟩ := testRest_supportBelow ϕ a (child w .left)
      obtain ⟨_, h₂⟩ := testRest_supportBelow ϕ b (child w .right)
      simp only [testRest]
      split
      · exact ⟨_, ((supportBelow_ofList _).disjointUnion h₁).disjointUnion h₂⟩
      · exact ⟨_, h₁.disjointUnion ((supportBelow_ofList _).disjointUnion h₂)⟩

theorem conclusionsTest_supportBelow (ϕ : Switching) :
    ∀ Γ : List (Formula × Nat), ∃ N, (conclusionsTest ϕ Γ).SupportBelow N
  | [] => ⟨0, supportBelow_empty⟩
  | (C, k) :: Γ => by
      obtain ⟨_, h₁⟩ := testRest_supportBelow ϕ C (k, [])
      obtain ⟨_, h₂⟩ := conclusionsTest_supportBelow ϕ Γ
      exact ⟨_, ((supportBelow_ofList _).disjointUnion h₁).disjointUnion h₂⟩

/-- **Every ray of `Test(⊢ Γ)^ϕ` is negative, at a leaf site of `Γ`** (#316's
`switchingTest_ref`). -/
theorem switchingTest_oneSign (Γ : List Formula) (ϕ : Switching) :
    OneSignAt false (leafSites Γ) (switchingTest Γ ϕ) := fun _ _ _ h =>
  let ⟨x, hx, hu, _⟩ := switchingTest_ref ϕ h
  ⟨.address x, ⟨x, hx, rfl⟩, hu⟩

/-- **The located switching test lies in `𝒰_L`**, at the leaf sites of `Γ`, for every switching:
its rays are all negative, so it has no link. #316's hypothesis `hTL`, proved. -/
theorem switchingTest_linearAt (Γ : List Formula) (ϕ : Switching) :
    stableLocations.LinearAt selectStable (leafSites Γ) (switchingTest Γ ϕ) :=
  let ⟨_, hN⟩ := conclusionsTest_supportBelow ϕ (LocatedBasis.indexed Γ 0)
  (switchingTest_oneSign Γ ϕ).linearAt hN

/-! ## The stable vehicle lies in `𝒰_L` -/

theorem rayRef_odd {Φ Ψ : RawConstellation signature} {m k : Nat} {v : Term signature}
    (h : Ψ.rayRef m k = some v) : (Φ.disjointUnion Ψ).rayRef (2 * m + 1) k = some v := by
  rw [RawConstellation.rayRef_disjointUnion]
  simp only [show (2 * m + 1) % 2 ≠ 0 by omega, show (2 * m + 1) / 2 = m by omega, ↓reduceIte]
  exact h

namespace ProofStructure

variable {n : Nat} {p : ProofStructure n}

/-- **The stable vehicle has finite support**: it is a list of stars. -/
theorem stableVehicle_supportBelow {V : RawConstellation signature}
    (hV : p.stableVehicle? = some V) : ∃ N, V.SupportBelow N := by
  unfold stableVehicle? at hV
  cases hm : p.axioms.mapM p.stableAxiomStar? with
  | none => rw [hm] at hV; cases hV
  | some L =>
  rw [hm] at hV
  simp only [Option.map_some, Option.some.injEq] at hV
  subst hV
  exact ⟨_, supportBelow_ofList L⟩

section Vehicle

variable (hwf : p.WellFormed = true) (hcut : p.cuts = []) {label : Fin n → Formula}
  (hty : p.WellTyped label = true) {Γ : List Formula} (hΓ : p.conclusions.map label = Γ)
  {V : RawConstellation signature} (hV : p.stableVehicle? = some V)

include hwf hcut hty hΓ hV in
/-- **Every ray of the stable vehicle is positive, at a leaf site of `Γ`**: an axiom's end is an
atom with an atomic formula, named by a vertex of `⊢ Γ` with that formula. -/
theorem stableVehicle_oneSign : OneSignAt true (leafSites Γ) V := by
  intro i t v h
  obtain ⟨s, hs, k, -, hk⟩ := rayRef_some h
  unfold stableVehicle? at hV
  cases hm : p.axioms.mapM p.stableAxiomStar? with
  | none => rw [hm] at hV; cases hV
  | some L =>
  rw [hm] at hV
  simp only [Option.map_some, Option.some.injEq] at hV
  subst hV
  obtain ⟨e, he, hse⟩ := List.mem_of_mapM_some hm (List.mem_of_getElem? hs)
  have key : ∀ (u c : Fin n) (π : List Branch), (label u).IsAtomic = true →
      p.address? u = some (c, π) → leafSites Γ (p.addressSiteOf c π) := by
    intro u c π hat ha
    have hv := nameOf_isVertex hwf hcut hty hΓ (live_of_address hwf ha)
    rw [nameOf_eq (name?_of_address ha)] at hv
    exact ⟨_, ⟨label u, hv, hat⟩, rfl⟩
  have hty' := ((wellTyped_iff p label).mp hty).1 e he
  unfold stableAxiomStar? at hse
  cases h₁ : p.address? e.1 with
  | none => rw [h₁] at hse; cases hse
  | some cπ₁ =>
  cases h₂ : p.address? e.2 with
  | none => rw [h₁, h₂] at hse; cases hse
  | some cπ₂ =>
  obtain ⟨c₁, π₁⟩ := cπ₁
  obtain ⟨c₂, π₂⟩ := cπ₂
  rw [h₁, h₂] at hse
  simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at hse
  subst hse
  revert hk
  show (if k.val = 0 then _ else _) = _ → _
  split
  · intro hk
    exact ⟨_, key e.1 c₁ π₁ hty'.1 h₁, hk.symm⟩
  · intro hk
    exact ⟨_, key e.2 c₂ π₂ (by rw [hty'.2, Formula.isAtomic_dual]; exact hty'.1) h₂, hk.symm⟩

include hwf hcut hty hΓ hV in
/-- **The stable vehicle lies in `𝒰_L`**, at the leaf sites of `Γ`: its rays are all positive, so
it has no link. #316's hypothesis `hVL`, proved. -/
theorem stableVehicle_linearAt : stableLocations.LinearAt selectStable (leafSites Γ) V :=
  let ⟨_, hN⟩ := stableVehicle_supportBelow hV
  (stableVehicle_oneSign hwf hcut hty hΓ hV).linearAt hN

include hwf hcut hty hV in
/-- **The stable vehicle holds `+s_x(X)` at one place at most**: its atom's star in the stable
test holds `−s_x(X)` (#316's `stableVehicle_address`), which has at most one partner beside the
vehicle (#294's `stable_linearPair`). -/
theorem stableVehicle_unique {i i' k k' : Nat} {x : SequentVertex}
    (h : V.rayRef i k = some (stableRay true (.address x)))
    (h' : V.rayRef i' k' = some (stableRay true (.address x))) : i = i' ∧ k = k' := by
  let ϕ : Switching := fun _ => false
  obtain ⟨Φ, hΦ⟩ := Option.isSome_iff_exists.mp (test?_isSome hwf hty (switchingOf_length (p := p) ϕ))
  obtain ⟨Ψ, hΨ⟩ := Option.isSome_iff_exists.mp (testVehicle?_isSome hwf hty)
  obtain ⟨Φ', hΦ', -⟩ := stableTest?_of_test? hwf hcut hΦ
  have hlin : (Φ'.disjointUnion V).AtMostOnePartner selectStable := (stable_linearPair hwf hcut (named_of_wellTyped hwf hty) hΦ hΨ hΦ' hV).linear
  obtain ⟨m, hm⟩ := stableVehicle_address ϕ hΦ' hV h
  obtain ⟨r, -, hrv⟩ := RawConstellation.exists_ray_of_rayRef (rayRef_even (Ψ := V) hm)
  obtain ⟨s, hs, hsv⟩ := RawConstellation.exists_ray_of_rayRef (rayRef_odd (Φ := Φ') h)
  obtain ⟨s', hs', hsv'⟩ := RawConstellation.exists_ray_of_rayRef (rayRef_odd (Φ := Φ') h')
  have hd : Dual selectStable (stableRay false (.address x)) (stableRay true (.address x)) :=
    dual_stableRay_iff.mpr ⟨⟨_, rfl⟩, ⟨_, rfl⟩, rfl, rfl⟩
  obtain ⟨h₁, h₂⟩ := hlin r s s' (by rw [hrv, hsv]; exact hd) (by rw [hrv, hsv']; exact hd)
  exact ⟨by omega, by rw [← hs, ← hs']; exact h₂⟩

include hwf hcut hty hΓ hV in
/-- **At most one partner in `V ⊎ Test(⊢ Γ)^ϕ`**, for every switching: a link joins `+s_x(X)` in
`V` to `−s_x(X)` in the test at one leaf `x`, and each side holds its ray at one place. #316's
hypothesis `hone`, proved. -/
theorem union_atMostOnePartner (ϕ : Switching) :
    (V.disjointUnion (switchingTest Γ ϕ)).AtMostOnePartner selectStable := by
  have hVs := stableVehicle_oneSign hwf hcut hty hΓ hV
  have ref : ∀ {a : Nat} (u : IndexedRay (V.disjointUnion (switchingTest Γ ϕ)) a),
      (a % 2 = 0 ∧ ∃ x, u.value = stableRay true (.address x) ∧
          V.rayRef (a / 2) u.index.val = some u.value) ∨
        (a % 2 = 1 ∧ ∃ x, u.value = stableRay false (.address x) ∧
          (switchingTest Γ ϕ).rayRef (a / 2) u.index.val = some u.value) := by
    intro a u
    have h := u.rayRef_eq
    rw [RawConstellation.rayRef_disjointUnion] at h
    by_cases ha : a % 2 = 0
    · simp only [ha, ↓reduceIte] at h
      obtain ⟨ℓ, ⟨x, -, rfl⟩, hv⟩ := hVs _ _ _ h
      exact .inl ⟨ha, x, hv, h⟩
    · simp only [ha, ↓reduceIte] at h
      obtain ⟨x, -, hv, -⟩ := switchingTest_ref ϕ h
      exact .inr ⟨by omega, x, hv, h⟩
  intro k j j' r s s' hs hs'
  rcases ref r with ⟨hk, x, hr, -⟩ | ⟨hk, x, hr, -⟩ <;>
    rcases ref s with ⟨hj, y, hy, hsr⟩ | ⟨hj, y, hy, hsr⟩ <;>
    rcases ref s' with ⟨hj', y', hy', hsr'⟩ | ⟨hj', y', hy', hsr'⟩ <;>
    rw [hr, hy] at hs <;> rw [hr, hy'] at hs' <;>
    obtain ⟨-, -, hb, he⟩ := dual_stableRay_iff.mp hs <;>
    obtain ⟨-, -, hb', he'⟩ := dual_stableRay_iff.mp hs' <;>
    first
      | exact absurd hb (by decide)
      | exact absurd hb' (by decide)
      | skip
  · -- `r` in `V`, its partners in the test
    cases he
    cases he'
    rw [hy] at hsr
    rw [hy'] at hsr'
    obtain ⟨e₁, e₂⟩ := switchingTest_ref_leafRay ϕ hsr
    obtain ⟨e₁', e₂'⟩ := switchingTest_ref_leafRay ϕ hsr'
    exact ⟨by omega, e₂.trans e₂'.symm⟩
  · -- `r` in the test, its partners in `V`
    cases he
    cases he'
    rw [hy] at hsr
    rw [hy'] at hsr'
    obtain ⟨e₁, e₂⟩ := stableVehicle_unique hwf hcut hty hV hsr hsr'
    exact ⟨by omega, e₂⟩

include hwf hcut hty hΓ hV in
/-- **`CorrectMIX` exactly when orthogonal to every located switching test, unconditionally**:
for a well-formed, well-typed, cut-free structure with conclusions `Γ` and stable vehicle `V`,
`CorrectMIX` holds exactly when `V ⊎ Test(⊢ Γ)^ϕ` lies in #292's `𝒰_L` (`O_L`) for every
switching `ϕ`, at the leaf sites `L` of `Γ`. #316's `correctMIX_iff_orthogonalLinearAt` with its
three hypotheses proved. Orthogonality to the located switching tests only: not membership of `V`
in `⟦⊢ Γ⟧`, and not soundness. -/
theorem correctMIX_iff_orthogonalLinearAt_leafSites :
    p.CorrectMIX = true ↔ ∀ ϕ : Switching,
      stableLocations.OrthogonalLinearAt selectStable (leafSites Γ) V (switchingTest Γ ϕ) :=
  correctMIX_iff_orthogonalLinearAt hwf hcut hty hΓ hV
    (stableVehicle_linearAt hwf hcut hty hΓ hV) (switchingTest_linearAt Γ)
    (union_atMostOnePartner hwf hcut hty hΓ hV)

end Vehicle

end ProofStructure

/-! ## #315's linkings -/

/-- **`O_L` does not see the presentation of its left side.** -/
theorem orthogonalLinearAt_congr {L : StableSite → Prop} {X X' Y : RawConstellation signature}
    (e : X.PresentationEquiv X') :
    stableLocations.OrthogonalLinearAt selectStable L X Y ↔
      stableLocations.OrthogonalLinearAt selectStable L X' Y := by
  have f := e.disjointUnion (RawConstellation.PresentationEquiv.refl Y)
  exact ⟨fun h => ⟨((baseUniverse_linearConstellations selectStable).congr f).mp h.1,
      Locations.LocatedAt.of_presentationEquiv f h.2⟩,
    fun h => ⟨((baseUniverse_linearConstellations selectStable).congr f).mpr h.1,
      Locations.LocatedAt.of_presentationEquiv f.symm h.2⟩⟩

/-- **For #315's linkings**: for a linking `L` of the leaves of `Γ` and a presentation `Φ` of its
vehicle (#315's `LocatedProofLike`, with its witness), `structureOf Γ L` is `CorrectMIX` exactly
when `Φ` is orthogonal (`O_L`) to every located switching test of `⊢ Γ`, at `Γ`'s leaf sites. No
basis and no typing of `Γ` is assumed: the structure is typed by #315's `typedSequent Γ L`, whose
leaves and tests are `Γ`'s. Not membership in `⟦⊢ Γ⟧`. -/
theorem correctMIX_iff_orthogonalLinearAt_of_linking {Γ : List Formula}
    {L : List (SequentVertex × SequentVertex)} (hL : IsLinking Γ L) {Φ : RawConstellation signature}
    (hΦ : Φ.PresentationEquivalent (linkingVehicle L)) :
    (structureOf Γ L).CorrectMIX = true ↔ ∀ ϕ : Switching,
      stableLocations.OrthogonalLinearAt selectStable (leafSites Γ) Φ (switchingTest Γ ϕ) := by
  obtain ⟨hty, hlab⟩ := wellTyped_typedSequent hL
  obtain ⟨e⟩ := hΦ
  rw [ProofStructure.correctMIX_iff_orthogonalLinearAt_leafSites (wellFormed hL) cuts_eq hty hlab
    (stableVehicle_structureOf hL), leafSites_eq_of_skeleton skeleton_typedSequent]
  exact forall_congr' fun ϕ => by
    rw [switchingTest_skeleton ϕ skeleton_typedSequent]
    exact (orthogonalLinearAt_congr e).symm

end TranscendentalSyntax.MLL
