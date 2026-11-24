import Probe.ResidualStructure
import Probe.ResidualStarDeletion

/-!
# Probe (research only, #58 C3): the structural projection against the kernel of `N` (R2, step 4)

Small witnesses for the design note of R2. The **structural projection** `P_Θ` (`projP`) keeps, in
every star of an arrow over the placement `Θ`, the correctly signed active rays only: the site rays
at the sites of `Θ` with the member sign there (`CorrectRay`). Every star is kept, with the payloads
and the variable sharing of the surviving rays. `f ~P g` when `P_Θ f` and `P_Θ g` are the same,
`PlainSiteEquivalent` (`SameP`). By step 5, `f ~N g` when the structural forms `S f` and `S g` are
the same (`norm_same_iff_structural`). The two equalities are incomparable.

- **Plain rays** (`sameP_not_kerNorm_plain`): `[+w(X)]` and `[+w(X), Y]`, with a plain ray `Y`, are
  admissible members of `⊢ Xᵢ` at `w` with one projection; `N` fixes both, and they differ by the
  plain ray, which `S` keeps.
- **Frozen payloads** (`sameP_not_kerNorm_frozen`): `[+u(X), −v(j·r)]` and the star with an inert
  ray `[+u(X), −v(j·r), +v(l)]`, members of `⊢ Xᵢ, Xⱼ^⊥`, have one projection; `N` fixes the
  first, and freezes the inert ray of the second into a plain residual, with its payload, which `S`
  keeps.
- **Missing leaves** (`kerNorm_not_sameP_missing`): `∅` is a member of `⊢ Xᵢ^⊥` at `w`, the same as
  `N ∅` under `~N` (`N` is idempotent), and `N ∅` has one star, the completion star of the missing
  leaf, while `∅` has none; the projection keeps every star, so `∅` and `N ∅` differ under `~P`.

On admissible arrows `~N` is the equality of arrows (`kerNorm_iff_of_admissible`), so there it is
strictly finer than `~P`, by the first witness.

The invariants used: under `PlainSiteEquivalent`, having a plain ray (`hasPlainRay_of_plainSite`)
and having a star (`occurs_of_plainSite`).

Scope: the localised stellar model of `Experiments/LocalisedStellar`, unchanged; MLL without units.
`hMGU` is an argument of `N`.
-/

namespace TranscendentalSyntax.MLL.ProbeResidual

open SourceStellar LocalisedStellar ProbeFrozenCut
open LocalisedStellar.CutWiring (litNeg)
open LocalisedStellar.FrozenCutRelocation (PlainSiteEquivalent forgetSite plainTerm_forgetSite_iff
  exists_ray_of_equivalent)
open ProbeNormalisation (norm norm_equivalent norm_idem)
open ProbeMultiplicative (IsArrow IsAdmissibleArrow)

/-! ## The structural projection -/

section Projection

/-- **A correctly signed active ray of the placement `Θ`**: a site ray at a site of `Θ`, with the
member sign there. -/
def CorrectRay (Θ : Placement) (t : Term signature) : Prop :=
  ∃ (b : Bool) (ℓ : StableSite) (u : Term signature),
    t = siteRay b ℓ u ∧ placedSites Θ ℓ ∧ b = placedSign Θ ℓ

/-- **The structural projection `P_Θ`**: every star, with its correctly signed active rays only. -/
noncomputable def projP (Θ : Placement) (Φ : RawConstellation signature) :
    RawConstellation signature :=
  keepRays (CorrectRay Θ) Φ

/-- **`f ~P g`**: the projections are the same. -/
def SameP (Θ : Placement) (Φ Ψ : RawConstellation signature) : Prop :=
  PlainSiteEquivalent (projP Θ Φ) (projP Θ Ψ)

end Projection

/-! ## Two invariants of the equality of arrows -/

section Invariants

/-- **A constellation with a plain ray.** -/
def HasPlainRay (Φ : RawConstellation signature) : Prop :=
  ∃ (k p : Nat) (x : Term signature), Φ.rayRef k p = some x ∧ PlainTerm x

theorem hasPlainRay_of_equivalent {Φ Φ' : RawConstellation signature}
    (e : Φ.PresentationEquivalent Φ') (h : HasPlainRay Φ) : HasPlainRay Φ' := by
  obtain ⟨k, p, x, hx, hp⟩ := h
  obtain ⟨k', p', π, h'⟩ := exists_ray_of_equivalent e hx
  exact ⟨k', p', _, h', hp.rename π⟩

theorem hasPlainRay_forgetSite {Φ : RawConstellation signature} :
    HasPlainRay (Φ.mapRays forgetSite) ↔ HasPlainRay Φ := by
  constructor
  · rintro ⟨k, p, x, hx, hp⟩
    rw [TreeExecution.rayRef_mapRays] at hx
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp hx
    exact ⟨k, p, y, hy, plainTerm_forgetSite_iff.mp hp⟩
  · rintro ⟨k, p, x, hx, hp⟩
    refine ⟨k, p, forgetSite x, ?_, plainTerm_forgetSite_iff.mpr hp⟩
    rw [TreeExecution.rayRef_mapRays, hx]
    rfl

/-- **Having a plain ray does not see the equality of arrows.** -/
theorem hasPlainRay_of_plainSite {Φ Φ' : RawConstellation signature}
    (e : PlainSiteEquivalent Φ Φ') : HasPlainRay Φ ↔ HasPlainRay Φ' :=
  ⟨fun h => hasPlainRay_forgetSite.mp (hasPlainRay_of_equivalent e (hasPlainRay_forgetSite.mpr h)),
    fun h => hasPlainRay_forgetSite.mp (hasPlainRay_of_equivalent ⟨(Classical.choice e).symm⟩
      (hasPlainRay_forgetSite.mpr h))⟩

/-- **Nor does having a star.** -/
theorem occurs_of_plainSite {Φ Φ' : RawConstellation signature} (e : PlainSiteEquivalent Φ Φ')
    (h : ∃ k, (Φ k).isSome) : ∃ k, (Φ' k).isSome := by
  obtain ⟨e⟩ := e
  obtain ⟨k, hk⟩ := h
  have hk' : ((Φ.mapRays forgetSite) k).isSome := by
    rw [TreeExecution.isSome_mapRays]
    exact hk
  let o' := e.occurrence.forward ⟨k, hk'⟩
  refine ⟨o'.val, ?_⟩
  have := o'.property
  rwa [TreeExecution.isSome_mapRays] at this

end Invariants

/-! ## One-star constellations given by their rays -/

section OneStar

open Classical in
/-- **Keeping rays in a one-star constellation filters its list.** -/
theorem keepRays_ofList_listStar (P : Term signature → Prop) (l : List (Term signature)) :
    keepRays P (RawConstellation.ofList [listStar l]) =
      RawConstellation.ofList [listStar (l.filter fun t => decide (P t))] := by
  classical
  funext k
  cases k with
  | zero =>
      show (some (listStar l)).map _ = some _
      simp only [Option.map_some, ofFn_listStar]
  | succ k => rfl

/-- **Adding a ray to a one-star constellation appends it.** -/
theorem addRay_ofList_listStar (l : List (Term signature)) (x : Term signature) :
    addRay (RawConstellation.ofList [listStar l]) 0 x =
      RawConstellation.ofList [listStar (l ++ [x])] := by
  have key : ∀ (m : Nat) (hm : m = (l ++ [x]).length) (g : Fin m → Term signature),
      (∀ i : Fin m, g i = (l ++ [x])[i.val]'(hm ▸ i.isLt)) →
        (⟨m, g⟩ : RawStar signature) = listStar (l ++ [x]) := by
    intro m hm g hg
    subst hm
    exact congrArg (Sigma.mk _) (funext fun i => hg i)
  funext k
  unfold addRay
  by_cases hk : k = 0
  · subst hk
    rw [ite_eq_left rfl]
    show (some (listStar l)).map _ = some _
    simp only [Option.map_some]
    congr 1
    refine key _ (by simp [listStar]) _ fun i => ?_
    split
    · rename_i h
      exact (List.getElem_append_left (as := l) (bs := [x]) h).symm
    · rename_i h
      have hlt : i.val < l.length + 1 := i.isLt
      have h0 : i.val - l.length = 0 := by
        have : ¬ i.val < l.length := h
        omega
      have hge : l.length ≤ i.val := by
        have : ¬ i.val < l.length := h
        omega
      rw [List.getElem_append_right hge]
      simp [h0]
  · rw [ite_eq_right hk]
    cases k with
    | zero => exact absurd rfl hk
    | succ k => rfl

/-- **The site rays of a one-star constellation** are the site rays of its list. -/
theorem hasSiteRay_ofList_listStar {l : List (Term signature)} {s : Bool} {ℓ : StableSite} :
    HasSiteRay (RawConstellation.ofList [listStar l]) s ℓ ↔ ∃ t, siteRay s ℓ t ∈ l := by
  constructor
  · rintro ⟨k, p, t, h⟩
    rw [rayRef_ofList_listStar] at h
    split at h
    · exact ⟨t, List.mem_of_getElem? h⟩
    · cases h
  · rintro ⟨t, ht⟩
    obtain ⟨p, hp⟩ := List.getElem?_of_mem ht
    exact ⟨0, p, t, by rw [rayRef_ofList_listStar, ite_eq_left rfl]; exact hp⟩

end OneStar

/-! ## The witnesses -/

section Witnesses

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **An entry with one positive atom**: the admissibility of a member, from its site rays. -/
theorem admissibleAt_atom_of {i : Nat} {w : SequentVertex} {Φ : RawConstellation signature}
    (h : ∀ s, HasSiteRay Φ s (.address w) ↔ s = true) : AdmissibleAt (.atom i) w Φ :=
  admissibleAt_iff_leafSign.mpr fun ℓ hℓ s => by
    have hℓ' : ℓ = .address w := hℓ
    subst hℓ'
    exact h s

/-- **And with one negative atom.** -/
theorem admissibleAt_negAtom_of {j : Nat} {w : SequentVertex} {Φ : RawConstellation signature}
    (h : ∀ s, HasSiteRay Φ s (.address w) ↔ s = false) : AdmissibleAt (.negAtom j) w Φ :=
  admissibleAt_iff_leafSign.mpr fun ℓ hℓ s => by
    have hℓ' : ℓ = .address w := hℓ
    subst hℓ'
    have hσ : leafSign (.negAtom j) w (.address w) = false := by
      have := leafSign_route (Formula.negAtom j) w (π := []) (by simp [Formula.leafRoutes])
      simpa [litNeg] using this
    rw [hσ]
    exact h s

/-- **Plain rays: `~P` identifies what `~N` keeps apart.** `[+w(X)]` and `[+w(X), Y]`, with the
plain ray `Y`, are admissible arrows over `⊢ Xᵢ` at `w`, with one projection; `N` fixes both up to
presentation, and the second has a plain ray, the first none. -/
theorem sameP_not_kerNorm_plain (i : Nat) (w : SequentVertex) :
    let f := RawConstellation.ofList [listStar [siteRay true (.address w) X]]
    let f' := RawConstellation.ofList [listStar [siteRay true (.address w) X, Term.var 1]]
    IsAdmissibleArrow [(.atom i, w)] f ∧ IsAdmissibleArrow [(.atom i, w)] f' ∧
      SameP [(.atom i, w)] f f' ∧ ¬ KerNorm hMGU [(.atom i, w)] f f' := by
  intro f f'
  have hap : PlacedApart [((Formula.atom i), w)] := List.pairwise_singleton _ _
  have ha : siteRay true (.address w) X ∉ ({ } : List (Term signature)) := List.not_mem_nil
  -- the plain-erased forms are equal
  have hE : erasePlain f' = erasePlain f := by
    show keepRays _ _ = keepRays _ _
    rw [keepRays_ofList_listStar, keepRays_ofList_listStar]
    congr 3
    rw [List.filter_cons_of_pos (by simpa using siteRay_not_plain),
      List.filter_cons_of_neg (by simpa using PlainTerm.var 1), List.filter_nil,
      List.filter_cons_of_pos (by simpa using siteRay_not_plain), List.filter_nil]
  have hf : placed [(.atom i, w)] f := by
    have h := (ProbeDerivations.oneRay_admissible_atom i w).1
    rwa [oneRay, ← listStar_singleton] at h
  have hf' : placed [(.atom i, w)] f' := by
    rw [placed_erasePlain_iff, hE, ← placed_erasePlain_iff]
    exact hf
  -- the site rays at `w`
  have hsite : ∀ s, HasSiteRay f s (.address w) ↔ s = true := fun s => by
    rw [hasSiteRay_ofList_listStar]
    constructor
    · rintro ⟨t, ht⟩
      rw [List.mem_singleton] at ht
      exact (siteRay_inj ht).1
    · rintro rfl
      exact ⟨X, List.mem_singleton_self _⟩
  have hsite' : ∀ s, HasSiteRay f' s (.address w) ↔ s = true := fun s => by
    rw [← hasSiteRay_keepRays_notPlain]
    show HasSiteRay (erasePlain f') s _ ↔ _
    rw [hE, hasSiteRay_keepRays_notPlain]
    exact hsite s
  have hA : IsAdmissibleArrow [(.atom i, w)] f :=
    ⟨⟨hap, hf⟩, fun c hc => by
      rw [List.mem_singleton.mp hc]
      exact admissibleAt_atom_of hsite⟩
  have hA' : IsAdmissibleArrow [(.atom i, w)] f' :=
    ⟨⟨hap, hf'⟩, fun c hc => by
      rw [List.mem_singleton.mp hc]
      exact admissibleAt_atom_of hsite'⟩
  -- one projection
  have hcorrect : CorrectRay [(.atom i, w)] (siteRay true (.address w) X) :=
    ⟨true, .address w, X, rfl, ⟨_, List.mem_cons_self, rfl⟩,
      ((placedSign_eq_leafSign hap List.mem_cons_self (rfl : formulaSites (.atom i) w
        (.address w))).trans rfl).symm⟩
  have hnot : ¬ CorrectRay [(.atom i, w)] (Term.var 1) := fun ⟨b, ℓ, u, h, _⟩ =>
    siteRay_not_plain (h ▸ PlainTerm.var 1)
  have hP : projP [(.atom i, w)] f' = projP [(.atom i, w)] f := by
    unfold projP
    rw [keepRays_ofList_listStar, keepRays_ofList_listStar]
    congr 3
    rw [List.filter_cons_of_pos (by simpa using hcorrect),
      List.filter_cons_of_neg (by simpa using hnot), List.filter_nil,
      List.filter_cons_of_pos (by simpa using hcorrect), List.filter_nil]
  refine ⟨hA, hA', ?_, fun e => ?_⟩
  · unfold SameP
    rw [hP]
    exact PlainSiteEquivalent.refl _
  · -- `N` fixes both, and only the second has a plain ray
    have e₁ := PlainSiteEquivalent.of_equivalent (norm_equivalent hMGU hA)
    have e₂ := PlainSiteEquivalent.of_equivalent (norm_equivalent hMGU hA')
    have e' := (e₁.symm.trans e).trans e₂
    have hp' : HasPlainRay f' :=
      ⟨0, 1, Term.var 1, by rw [rayRef_ofList_listStar, ite_eq_left rfl]; rfl, PlainTerm.var 1⟩
    obtain ⟨k, p, x, hx, hp⟩ := (hasPlainRay_of_plainSite e').mpr hp'
    rw [rayRef_ofList_listStar] at hx
    split at hx
    · have hm := List.mem_of_getElem? hx
      rw [List.mem_singleton] at hm
      exact siteRay_not_plain (hm ▸ hp)
    · cases hx

/-- **A ray of the structural form at an even index**: the ray of the arrow, frozen if it has a
wrong sign at the entry. -/
theorem structAt_rayRef_even {B : Formula} {w : SequentVertex} {f : RawConstellation signature}
    {k p : Nat} {x : Term signature} (h : f.rayRef k p = some x) :
    (structAt B w f).rayRef (2 * k) p = some (freezeSel (wrongColours B w) x) := by
  unfold structAt freezeBy
  rw [TreeExecution.rayRef_mapRays, TreeExecution.rayRef_union_even, h]
  rfl

/-- **A one-star constellation of site rays has no plain ray.** -/
theorem not_hasPlainRay_ofList {l : List (Term signature)}
    (h : ∀ x ∈ l, ∃ b ℓ t, x = siteRay b ℓ t) :
    ¬ HasPlainRay (RawConstellation.ofList [listStar l]) := by
  rintro ⟨k, p, x, hx, hp⟩
  rw [rayRef_ofList_listStar] at hx
  split at hx
  · obtain ⟨b, ℓ, t, rfl⟩ := h x (List.mem_of_getElem? hx)
    exact siteRay_not_plain hp
  · cases hx

/-- **Frozen payloads: `~P` identifies what `~N` keeps apart.** `[+u(X), −v(j·r)]` and the star with
an inert ray `[+u(X), −v(j·r), +v(l)]` are arrows over `⊢ Xᵢ, Xⱼ^⊥`, the first admissible, with one
projection; `N` fixes the first, and its structural form of the second keeps the inert ray as a
plain residual. -/
theorem sameP_not_kerNorm_frozen {i j : Nat} {u v : SequentVertex}
    (hΘ : PlacedApart [(Formula.atom i, u), (Formula.negAtom j, v)]) :
    IsAdmissibleArrow [(.atom i, u), (.negAtom j, v)] (closedTwoRay u v j) ∧
      IsArrow [(.atom i, u), (.negAtom j, v)] (inertStar u v j) ∧
      SameP [(.atom i, u), (.negAtom j, v)] (closedTwoRay u v j) (inertStar u v j) ∧
      ¬ KerNorm hMGU [(.atom i, u), (.negAtom j, v)] (closedTwoRay u v j) (inertStar u v j) := by
  have huv : u ≠ v := ne_of_placedApart hΘ
  have hne : StableSite.address u ≠ .address v := fun e => huv (StableSite.address.inj e)
  -- the two stars as lists of rays
  have hf : closedTwoRay u v j = RawConstellation.ofList [listStar [siteRay true (.address u) X,
      siteRay false (.address v) (closedPayload j)]] := by
    rw [listStar_pair]
  have hf' : inertStar u v j = RawConstellation.ofList [listStar [siteRay true (.address u) X,
      siteRay false (.address v) (closedPayload j),
      siteRay true (.address v) (branchTerm .left)]] := by
    unfold inertStar
    rw [hf, addRay_ofList_listStar]
    rfl
  -- the member signs at the two leaves
  have hσu : placedSign [(Formula.atom i, u), (Formula.negAtom j, v)] (.address u) = true :=
    (placedSign_eq_leafSign hΘ List.mem_cons_self
      (rfl : formulaSites (.atom i) u (.address u))).trans rfl
  have hσv : placedSign [(Formula.atom i, u), (Formula.negAtom j, v)] (.address v) = false := by
    rw [placedSign_eq_leafSign hΘ (List.mem_cons_of_mem _ List.mem_cons_self)
      (rfl : formulaSites (.negAtom j) v (.address v))]
    have := leafSign_route (Formula.negAtom j) v (π := []) (by simp [Formula.leafRoutes])
    simpa [litNeg] using this
  -- admissibility of the first
  have hA : IsAdmissibleArrow [(.atom i, u), (.negAtom j, v)] (closedTwoRay u v j) := by
    refine ⟨⟨hΘ, closedTwoRay_mem huv i j⟩, fun c hc => ?_⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · refine admissibleAt_atom_of fun s => ?_
      rw [hf, hasSiteRay_ofList_listStar]
      constructor
      · rintro ⟨t, ht⟩
        rcases List.mem_cons.mp ht with ht | ht
        · exact (siteRay_inj ht).1
        · rw [List.mem_singleton] at ht
          exact absurd (siteRay_inj ht).2.1 hne
      · rintro rfl
        exact ⟨X, List.mem_cons_self⟩
    · rw [List.mem_singleton.mp hc]
      refine admissibleAt_negAtom_of fun s => ?_
      rw [hf, hasSiteRay_ofList_listStar]
      constructor
      · rintro ⟨t, ht⟩
        rcases List.mem_cons.mp ht with ht | ht
        · exact absurd (siteRay_inj ht).2.1.symm hne
        · rw [List.mem_singleton] at ht
          exact (siteRay_inj ht).1
      · rintro rfl
        exact ⟨closedPayload j, List.mem_cons_of_mem _ (List.mem_singleton_self _)⟩
  have hB : IsArrow [(.atom i, u), (.negAtom j, v)] (inertStar u v j) := ⟨hΘ, inertStar_mem hΘ⟩
  -- one projection: the inert ray is not correctly signed
  have ca : CorrectRay [(.atom i, u), (.negAtom j, v)] (siteRay true (.address u) X) :=
    ⟨true, _, X, rfl, ⟨_, List.mem_cons_self, rfl⟩, hσu.symm⟩
  have cb : CorrectRay [(.atom i, u), (.negAtom j, v)]
      (siteRay false (.address v) (closedPayload j)) :=
    ⟨false, _, _, rfl, ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩, hσv.symm⟩
  have cc : ¬ CorrectRay [(.atom i, u), (.negAtom j, v)]
      (siteRay true (.address v) (branchTerm .left)) := fun ⟨b, ℓ, t, h, _, hb⟩ => by
    obtain ⟨rfl, rfl, -⟩ := siteRay_inj h
    rw [hσv] at hb
    exact Bool.noConfusion hb
  have hP : projP [(.atom i, u), (.negAtom j, v)] (inertStar u v j) =
      projP [(.atom i, u), (.negAtom j, v)] (closedTwoRay u v j) := by
    unfold projP
    rw [hf, hf', keepRays_ofList_listStar, keepRays_ofList_listStar]
    congr 3
    rw [List.filter_cons_of_pos (by simpa using ca), List.filter_cons_of_pos (by simpa using cb),
      List.filter_cons_of_neg (by simpa using cc), List.filter_nil,
      List.filter_cons_of_pos (by simpa using ca), List.filter_cons_of_pos (by simpa using cb),
      List.filter_nil]
  refine ⟨hA, hB, ?_, fun e => ?_⟩
  · unfold SameP
    rw [hP]
    exact PlainSiteEquivalent.refl _
  · -- `N` fixes the first; the structural form of the second has the frozen inert ray
    have e₁ := PlainSiteEquivalent.of_equivalent (norm_equivalent hMGU hA)
    have e₂ := PlainSiteEquivalent.of_equivalent (norm_structural hMGU hB)
    have e' := (e₁.symm.trans e).trans e₂
    have hplain : HasPlainRay (structList [(.atom i, u), (.negAtom j, v)] (inertStar u v j)) := by
      have h₀ : (inertStar u v j).rayRef 0 2 =
          some (siteRay true (.address v) (branchTerm .left)) := by
        rw [hf', rayRef_ofList_listStar, ite_eq_left rfl]
        rfl
      have hn : ¬ HasSelectedColour (wrongColours (.atom i) u)
          (siteRay true (.address v) (branchTerm .left)) := fun h => by
        obtain ⟨π, -, hs, -⟩ := (hasSelectedColour_wrongColours (plainTerm_branchTerm _)).mp h
        cases π <;> simp [litNeg] at hs
      have hs : HasSelectedColour (wrongColours (.negAtom j) v)
          (siteRay true (.address v) (branchTerm .left)) :=
        (hasSelectedColour_wrongColours (plainTerm_branchTerm _)).mpr
          ⟨[], by simp [Formula.leafRoutes], by simp [litNeg], by simp⟩
      have h₁ := structAt_rayRef_even (B := .atom i) (w := u) h₀
      rw [freezeSel_of_not hn] at h₁
      have h₂ := structAt_rayRef_even (B := .negAtom j) (w := v) h₁
      rw [freezeSel_of_sel hs] at h₂
      exact ⟨_, _, _, h₂, PlainTerm.underlying_is_plain _⟩
    have hno : ¬ HasPlainRay (closedTwoRay u v j) := by
      rw [hf]
      refine not_hasPlainRay_ofList fun x hx => ?_
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨_, _, _, rfl⟩
      · rw [List.mem_singleton.mp hx]
        exact ⟨_, _, _, rfl⟩
    exact hno ((hasPlainRay_of_plainSite e').mpr hplain)

/-- **Missing leaves: `~N` identifies what `~P` keeps apart.** `∅` is an arrow over `⊢ Xᵢ^⊥` at `w`,
the same as `N ∅` under `~N`, and `N ∅` has a star, the completion star of the missing leaf, while
`∅` has none: the projection keeps every star. -/
theorem kerNorm_not_sameP_missing (i : Nat) (w : SequentVertex) :
    IsArrow [(.negAtom i, w)] (emptyConstellation signature) ∧
      KerNorm hMGU [(.negAtom i, w)] (emptyConstellation signature)
        (norm hMGU [(.negAtom i, w)] (emptyConstellation signature)) ∧
      ¬ SameP [(.negAtom i, w)] (emptyConstellation signature)
        (norm hMGU [(.negAtom i, w)] (emptyConstellation signature)) := by
  have hf : IsArrow [(.negAtom i, w)] (emptyConstellation signature) :=
    ⟨List.pairwise_singleton _ _, empty_placed_negAtom i w⟩
  refine ⟨hf, (PlainSiteEquivalent.of_equivalent (norm_idem hMGU hf)).symm, fun e => ?_⟩
  -- `N ∅` has a star: the missing leaf
  obtain ⟨b⟩ := occurrence_norm hMGU hf
  have hmiss : ¬ Covered (.negAtom i) w (emptyConstellation signature) 0 := by
    rintro ⟨π, -, k, p, t, h⟩
    cases h
  let m : MissingList [(.negAtom i, w)] (emptyConstellation signature) :=
    .inl ⟨0, by simp [Formula.leafRoutes], hmiss⟩
  let o := b.backward (.inr m)
  have ho : (projP [(.negAtom i, w)] (norm hMGU [(.negAtom i, w)]
      (emptyConstellation signature)) o.val).isSome := by
    unfold projP keepRays
    rw [Option.isSome_map]
    exact o.property
  obtain ⟨k, hk⟩ := occurs_of_plainSite e.symm ⟨_, ho⟩
  unfold projP keepRays at hk
  rw [Option.isSome_map] at hk
  cases hk

/-- **On admissible arrows `~N` is the equality of arrows**: `N` fixes them up to presentation. -/
theorem kerNorm_iff_of_admissible {Θ : Placement} {f g : RawConstellation signature}
    (hf : IsAdmissibleArrow Θ f) (hg : IsAdmissibleArrow Θ g) :
    KerNorm hMGU Θ f g ↔ PlainSiteEquivalent f g := by
  have ef := PlainSiteEquivalent.of_equivalent (norm_equivalent hMGU hf)
  have eg := PlainSiteEquivalent.of_equivalent (norm_equivalent hMGU hg)
  exact ⟨fun h => ef.symm.trans (h.trans eg), fun h => ef.trans (h.trans eg.symm)⟩

end Witnesses

end TranscendentalSyntax.MLL.ProbeResidual
