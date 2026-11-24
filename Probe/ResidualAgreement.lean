import Probe.ResidualErasure
import Probe.SequentLiteral
import Probe.CanonicalRetraction

/-!
# Probe (research only, #58 C3): the policies agree on admissible cut interfaces (R2, step 6)

The three residual policies at a cut (`Probe/ResidualDeletion.lean`): freezing the rays left at the
cut (the reference), deleting them (`dropRaysAt`), deleting the stars that hold them
(`dropStarsAt`). Here they are compared when the two members are admissible at the consumed
interface: `Φ` at `A`, `Ψ` at `A^⊥`, and nothing is asked at their other entries.

**They coincide, as raw constellations** (`policies_agree_of_admissible`): the three cuts are the
contraction of `Φ ⊎ Ψ` itself. The reason is that the contraction leaves no ray with a colour of the
cut.
- *Right-sign pairs at a cut unify* (`cut_unifiable`): at each leaf of `A`, the ray of `Φ` of its
  member sign and the ray of `Ψ` of its member sign unify. This is (A4*)
  (`placed_unifiable_of_literalAt`) twice, as in the library's `unifiable_rightSign_pair`, but for
  two members of complementary placements: at a positive leaf `Xᵢ`, `Ψ`'s payload unifies with
  `i·Y` (forced by the basis member `[+ℓ(i·Y)]`, a test of `Xᵢ^⊥`), so `[−ℓ(t)]` is a test of `Xᵢ`
  and forces `Φ`'s payload; at a negative leaf the roles swap. No admissibility is used here.
- *With admissibility on both sides, every ray at the cut has a partner* (`cut_partner`): such a ray
  has its member sign, and the other member has the ray of the opposite sign at the same leaf.
- *Then the contraction has no ray at the cut* (`noSelectedRay_contracted_of_partner`): a free ray
  of a class has no partner at all, by saturation (`noPartner_portRef`), and the contraction's rays
  are plain instances of free rays.
- *Then each policy is the identity* (`freeze_eq_self`, `dropRaysAt_eq_self`,
  `dropStarsAt_eq_self`).

**The wired cut** (`wiredPolicies_agree_of_admissible`): for `X` admissible at `A` at `w` and `Y`
admissible at `A^⊥` at `w'`, the two staged cuts with ray deletion or star deletion are the wired
cut. The first stage is the single-address case with the wiring, which is admissible at both ends;
its result is the frozen cut, `X` relocated (`frozenCut_wiring_equivalent`), so admissible at the
intermediate interface, and the second stage is the single-address case again.

**What is used, and what is not.** The agreement needs saturation and (A4*) only. The
contextual-tree and solvable-forest results (`cut_oneClassTree`, `cut_solvableForest`) are not
used: a cyclic class still has no free ray with a partner, and an unsolvable component has no class,
so it contributes nothing under any of the three policies alike. Those results say more about the
common value (no star of a member is lost), which the agreement does not need.

**So the policies differ only through non-admissible cut interfaces**: the counterexamples of R1 and
of step 2 (`starDeletion_not_closed`, `starDeletion_not_closed_context`) cut a member with `∅`,
which misses the leaf of `Xᵢ^⊥`.

Scope: the localised stellar model of `Experiments/LocalisedStellar`, unchanged; MLL without units.
`hMGU` appears where an execution does.
-/

namespace TranscendentalSyntax.MLL.ProbeResidual

open SourceStellar LocalisedStellar ProbeFrozenCut
open TreeExecution (siteColours freeze contracted)
open LocalisedStellar.FrozenCutRelocation (PlainSiteEquivalent Moves)
open LocalisedStellar.FrozenCutCoherence (frozenCut)
open ProbeFormulaAssociativity (placed_unifiable_of_literalAt)

/-! ## Right-sign pairs at a cut unify -/

section Unify

/-- **The site of a literal leaf is the literal's address.** -/
theorem site_eq_of_literalAt : ∀ {C : Formula} {w : SequentVertex} {ℓ : StableSite} {L : Formula}
    {v : SequentVertex}, LiteralAt C w ℓ L v → ℓ = .address v
  | .atom _, _, _, _, _, ⟨_, rfl, h⟩ => h
  | .negAtom _, _, _, _, _, ⟨_, rfl, h⟩ => h
  | .tensor _ _, _, _, _, _, h => h.elim site_eq_of_literalAt site_eq_of_literalAt
  | .par _ _, _, _, _, _, h => h.elim site_eq_of_literalAt site_eq_of_literalAt

variable {A : Formula} {w : SequentVertex} {Γ Δ : Placement} {Φ Ψ : RawConstellation signature}

/-- **At a positive leaf of the cut formula, the two members' rays unify.** `Ψ`'s payload is a test
payload of `Xᵢ` (forced by the basis member `[+ℓ(i·Y)]`, a test of `Xᵢ^⊥`), so `[−ℓ(t)]` is a test
of `Xᵢ`, which forces `Φ`'s payload. -/
theorem cut_unifiable_atom (hapΦ : PlacedApart ((A, w) :: Γ))
    (hapΨ : PlacedApart ((A.dual, w) :: Δ)) (hΦ : placed ((A, w) :: Γ) Φ)
    (hΨ : placed ((A.dual, w) :: Δ) Ψ) {ℓ : StableSite} {i : Nat} {v : SequentVertex}
    (hl : LiteralAt A w ℓ (.atom i) v) {k p k' p' : Nat} {s t : Term signature}
    (hs : Φ.rayRef k p = some (siteRay true ℓ s))
    (ht : Ψ.rayRef k' p' = some (siteRay false ℓ t)) : Unifiable t s := by
  have hℓ : formulaSites A w ℓ := formulaSites_of_literalAt hl
  have hσ : leafSign A w ℓ = true := by rw [leafSign, isNegativeLeaf_of_literalAt hl]; rfl
  have hℓv : ℓ = .address v := site_eq_of_literalAt hl
  have hsΦ : placedSign ((A, w) :: Γ) ℓ = true :=
    (placedSign_eq_leafSign hapΦ List.mem_cons_self hℓ).trans hσ
  have hsΨ : placedSign ((A.dual, w) :: Δ) ℓ = false := by
    rw [placedSign_eq_leafSign hapΨ (c := (A.dual, w)) List.mem_cons_self
      (by rw [formulaSites_dual]; exact hℓ), leafSign_dual A w hℓ, hσ]
    rfl
  -- `Ψ`'s payload is a test payload of `Xᵢ`
  have hti : Unifiable (dot (indexTerm i) X) t :=
    placed_unifiable_of_literalAt hapΨ hΨ List.mem_cons_self (literalAt_dual hl)
      (plainTerm_indexX i)
      (show tests (Formula.atom i).dual v (oneRay true ℓ (dot (indexTerm i) X)) by
        rw [tests_dual, hℓv]
        exact generators_mem _ (.inr rfl))
      (by rw [hsΨ]; exact ht)
  have pt : PlainTerm t := (hΨ.1.2.rayRef_siteRay ht).1
  -- so `[−ℓ(t)]` is a test of `Xᵢ`, which forces `Φ`'s payload
  exact placed_unifiable_of_literalAt hapΦ hΦ List.mem_cons_self hl pt
    (show tests (Formula.atom i) v (oneRay false ℓ t) by
      rw [← interp_dual, hℓv]
      exact oneRay_test pt hti.symm)
    (by rw [hsΦ]; exact hs)

/-- **Right-sign pairs at a cut unify**: at each leaf of `A`, the ray of `Φ` of its member sign and
the ray of `Ψ` of its member sign unify. No admissibility is asked. -/
theorem cut_unifiable (hapΦ : PlacedApart ((A, w) :: Γ)) (hapΨ : PlacedApart ((A.dual, w) :: Δ))
    (hΦ : placed ((A, w) :: Γ) Φ) (hΨ : placed ((A.dual, w) :: Δ) Ψ) {ℓ : StableSite}
    (hℓ : formulaSites A w ℓ) {k p k' p' : Nat} {s t : Term signature}
    (hs : Φ.rayRef k p = some (siteRay (leafSign A w ℓ) ℓ s))
    (ht : Ψ.rayRef k' p' = some (siteRay (!leafSign A w ℓ) ℓ t)) : Unifiable s t := by
  obtain ⟨L, v, hl⟩ := exists_literalAt A w ℓ hℓ
  rcases atom_or_negAtom_of_literalAt hl with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · have hσ : leafSign A w ℓ = true := by rw [leafSign, isNegativeLeaf_of_literalAt hl]; rfl
    rw [hσ] at hs ht
    exact (cut_unifiable_atom hapΦ hapΨ hΦ hΨ hl hs ht).symm
  · -- at a negative leaf the roles swap, with `A^⊥^⊥ = A`
    have hσ : leafSign A w ℓ = false := by rw [leafSign, isNegativeLeaf_of_literalAt hl]; rfl
    rw [hσ] at hs ht
    have hl' : LiteralAt A.dual w ℓ (.atom i) v := literalAt_dual hl
    have hapΦ' : PlacedApart ((A.dual.dual, w) :: Γ) := by rw [Formula.dual_dual]; exact hapΦ
    have hΦ' : placed ((A.dual.dual, w) :: Γ) Φ := by rw [Formula.dual_dual]; exact hΦ
    exact cut_unifiable_atom hapΨ hapΦ' hΨ hΦ' hl' ht hs

/-- **With both members admissible at the cut, every ray at the cut has a partner**: it has its
member sign, and the other member holds the ray of the opposite sign at the same leaf. -/
theorem cut_partner (hapΦ : PlacedApart ((A, w) :: Γ)) (hapΨ : PlacedApart ((A.dual, w) :: Δ))
    (hΦ : placed ((A, w) :: Γ) Φ) (hΨ : placed ((A.dual, w) :: Δ) Ψ)
    (hA : AdmissibleAt A w Φ) (hA' : AdmissibleAt A.dual w Ψ) {a : Nat × Nat} {x : Term signature}
    (hx : (Φ.disjointUnion Ψ).rayRef a.1 a.2 = some x)
    (hsel : HasSelectedColour (siteColours (formulaSites A w)) x) :
    ∃ (b : Nat × Nat) (y : Term signature), (Φ.disjointUnion Ψ).rayRef b.1 b.2 = some y ∧
      Dual (siteColours (formulaSites A w)) x y := by
  have hdualSites : formulaSites A.dual w = formulaSites A w := formulaSites_dual A w
  rcases Nat.mod_two_eq_zero_or_one a.1 with e | e
  · -- a ray of `Φ`: the partner is `Ψ`'s ray at the leaf
    rw [TreeExecution.rayRef_union_of_even e] at hx
    obtain ⟨s, ℓ, u, rfl, hu, -, hℓ⟩ := siteRay_of_selected (hΦ.1.2 _ _ _ hx) hsel
    have hs : s = leafSign A w ℓ := (admissibleAt_iff_leafSign.mp hA ℓ hℓ s).mp ⟨_, _, u, hx⟩
    subst hs
    obtain ⟨k', p', t, ht⟩ := (admissibleAt_iff_leafSign.mp hA' ℓ (by rw [hdualSites]; exact hℓ)
      (leafSign A.dual w ℓ)).mpr rfl
    rw [leafSign_dual A w hℓ] at ht
    have pt : PlainTerm t := (hΨ.1.2.rayRef_siteRay ht).1
    have hU := cut_unifiable hapΦ hapΨ hΦ hΨ hℓ hx ht
    refine ⟨(2 * k' + 1, p'), _, by rw [TreeExecution.rayRef_union_odd]; exact ht,
      (dual_siteColours_iff hu pt).mpr ⟨hℓ, by rw [Bool.not_not], rfl, hU⟩⟩
  · -- a ray of `Ψ`: the partner is `Φ`'s ray at the leaf
    rw [TreeExecution.rayRef_union_of_odd e] at hx
    obtain ⟨s, ℓ, u, rfl, hu, -, hℓ⟩ := siteRay_of_selected (hΨ.1.2 _ _ _ hx) hsel
    have hℓ' : formulaSites A.dual w ℓ := by rw [hdualSites]; exact hℓ
    have hs : s = leafSign A.dual w ℓ := (admissibleAt_iff_leafSign.mp hA' ℓ hℓ' s).mp ⟨_, _, u, hx⟩
    rw [leafSign_dual A w hℓ] at hs
    subst hs
    obtain ⟨k', p', t, ht⟩ := (admissibleAt_iff_leafSign.mp hA ℓ hℓ (leafSign A w ℓ)).mpr rfl
    have pt : PlainTerm t := (hΦ.1.2.rayRef_siteRay ht).1
    have hU := cut_unifiable hapΦ hapΨ hΦ hΨ hℓ ht hx
    refine ⟨(2 * k', p'), _, by rw [TreeExecution.rayRef_union_even]; exact ht,
      (dual_siteColours_iff hu pt).mpr ⟨hℓ, rfl, rfl, hU.symm⟩⟩

end Unify

/-! ## No ray at the cut after contraction, and the policies on such a constellation -/

section NoRay

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **If every ray with a selected colour has a partner, the contraction has none**: a free ray of a
class has no partner at all (saturation), and the contraction's rays are plain instances of free
rays. -/
theorem noSelectedRay_contracted_of_partner {R : RawConstellation signature}
    {B : Bool → Nat → Prop}
    (h : ∀ {a : Nat × Nat} {x : Term signature}, R.rayRef a.1 a.2 = some x →
      HasSelectedColour B x → ∃ (b : Nat × Nat) (y : Term signature),
        R.rayRef b.1 b.2 = some y ∧ Dual B x y) :
    (contracted hMGU R B).NoSelectedRay B := by
  intro j s hs
  obtain ⟨x, α, hα, hx, he⟩ := TreeExecution.freeRay_rayRef_of_contracted hMGU s.rayRef_eq
  obtain ⟨d, q, -, -, rfl⟩ := TreeExecution.freeRay_rayRef_iff.mp hx
  have hsel : HasSelectedColour B
      ((presentedDiagramOver d.onRaw).freeRayValue (TreeExecution.freePortAt d q)) :=
    HasSelectedColour.of_subst_plain hα (he ▸ hs)
  obtain ⟨b, y, hy, hd⟩ := h (a := TreeExecution.portRef d q) (TreeExecution.rayRef_portRef d q)
    hsel
  exact TreeExecution.noPartner_portRef d q (TreeExecution.rayRef_portRef d q) hy hd

/-- **A star given by the list of its rays is the star.** -/
theorem listStar_ofFn (s : RawStar signature) : listStar (List.ofFn s.2) = s := by
  obtain ⟨n, f⟩ := s
  have key : ∀ (m : Nat) (hm : m = n) (g : Fin m → Term signature),
      (∀ i : Fin m, g i = f ⟨i.val, hm ▸ i.isLt⟩) → (⟨m, g⟩ : RawStar signature) = ⟨n, f⟩ := by
    intro m hm g hg
    subst hm
    exact congrArg (Sigma.mk m) (funext fun i => hg i)
  exact key _ List.length_ofFn _ fun i => List.getElem_ofFn _

variable {L : StableSite → Prop} {R : RawConstellation signature}

/-- **Deleting the rays at the cut changes nothing when there are none.** -/
theorem dropRaysAt_eq_self (h : R.NoSelectedRay (siteColours L)) : dropRaysAt L R = R := by
  classical
  funext k
  show (R k).map _ = R k
  cases hk : R k with
  | none => rfl
  | some s =>
      show some (listStar ((List.ofFn s.2).filter _)) = some s
      rw [List.filter_eq_self.mpr, listStar_ofFn]
      intro t ht
      obtain ⟨q, rfl⟩ := List.mem_ofFn.mp ht
      have hr : R.rayRef k q.val = some (s.2 q) := by
        rw [rayRef_of_some hk, dite_eq_left q.isLt]
      exact (decide_iff_of_instance _).mpr (TreeExecution.NoSelectedRay.rayRef h hr)

/-- **Nor does deleting the stars that hold one.** -/
theorem dropStarsAt_eq_self (h : R.NoSelectedRay (siteColours L)) : dropStarsAt L R = R := by
  classical
  funext k
  unfold dropStarsAt keepStars
  cases hk : R k with
  | none => rfl
  | some s =>
      simp only
      split
      · rfl
      · rename_i hn
        exact absurd (fun q => TreeExecution.NoSelectedRay.rayRef h
          (by rw [rayRef_of_some hk, dite_eq_left q.isLt] : R.rayRef k q.val = some (s.2 q))) hn

end NoRay

/-! ## The policies agree on admissible interfaces -/

section Agree

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {A : Formula} {w w' : SequentVertex} {Γ Δ Δ₀ : Placement} {Φ Ψ X Y : RawConstellation signature}

/-- **R2 step 6, at one address: on admissible interfaces the three policies coincide.** For a
member `Φ` of `⊢ A, Γ` admissible at `A`, and a member `Ψ` of `⊢ A^⊥, Δ` admissible at `A^⊥` (one
address `w`), the cuts that freeze, delete the rays and delete the stars at the cut are all the
contraction of `Φ ⊎ Ψ`, as raw constellations. Nothing is asked at the other entries. -/
theorem policies_agree_of_admissible (hapΦ : PlacedApart ((A, w) :: Γ))
    (hapΨ : PlacedApart ((A.dual, w) :: Δ)) (hΦ : placed ((A, w) :: Γ) Φ)
    (hΨ : placed ((A.dual, w) :: Δ) Ψ) (hA : AdmissibleAt A w Φ) (hA' : AdmissibleAt A.dual w Ψ) :
    policyCut hMGU freeze (formulaSites A w) Φ Ψ =
        contracted hMGU (Φ.disjointUnion Ψ) (siteColours (formulaSites A w)) ∧
      policyCut hMGU dropRaysAt (formulaSites A w) Φ Ψ =
        contracted hMGU (Φ.disjointUnion Ψ) (siteColours (formulaSites A w)) ∧
      policyCut hMGU dropStarsAt (formulaSites A w) Φ Ψ =
        contracted hMGU (Φ.disjointUnion Ψ) (siteColours (formulaSites A w)) := by
  have h : (contracted hMGU (Φ.disjointUnion Ψ) (siteColours (formulaSites A w))).NoSelectedRay
      (siteColours (formulaSites A w)) :=
    noSelectedRay_contracted_of_partner hMGU fun hx hsel =>
      cut_partner hapΦ hapΨ hΦ hΨ hA hA' hx hsel
  exact ⟨FrozenCutCoherence.freeze_eq_self h, dropRaysAt_eq_self h, dropStarsAt_eq_self h⟩

/-- **The wiring is admissible at its first end.** -/
theorem admissibleAt_wiring_first (hww : MLL.Apart (Below w') (Below w)) :
    AdmissibleAt A.dual w (wiring A w w') :=
  (admissibleAt_plainSite (PlainSiteEquivalent.of_equivalent (wiring_dual_equivalent A w w'))).mp
    (admissibleAt_wiring (B := A.dual) hww)

/-- **R2 step 6, for the wired cut**: for `X` admissible at `A` at `w` and `Y` admissible at `A^⊥`
at `w'`, the staged cuts that delete the rays, or the stars, at each stage are the wired cut, as raw
constellations. The first stage is the single-address case with the wiring, admissible at both
ends; its result is `X` relocated, so admissible at the intermediate interface, and the second stage
is the single-address case again. -/
theorem wiredPolicies_agree_of_admissible (hap : PlacedApart ((A, w) :: (A, w') :: (Γ ++ Δ₀)))
    (hX : placed ((A, w) :: Γ) X) (hY : placed ((A.dual, w') :: Δ₀) Y)
    (hAX : AdmissibleAt A w X) (hAY : AdmissibleAt A.dual w' Y) :
    wiredPolicyCut hMGU dropRaysAt A w w' X Y = wiredCut hMGU A w w' X Y ∧
      wiredPolicyCut hMGU dropStarsAt A w w' X Y = wiredCut hMGU A w w' X Y := by
  have I := cutInterface (A := A) (B := A) (w := w) (v := w') (Γ := Γ) (Δ' := []) (Δ := Δ₀)
    (by rw [List.nil_append]; exact hap)
  have hww' : MLL.Apart (Below w) (Below w') := hap.head (A, w') List.mem_cons_self
  -- the first stage, at `w`, with the wiring
  have hW : placed ((A.dual, w) :: [(A, w')]) (wiring A w w') := placed_wiring hap
  have hapW : PlacedApart ((A.dual, w) :: [(A, w')]) := I.hΨ
  have h₁ := policies_agree_of_admissible hMGU I.hΦ hapW hX hW hAX
    (admissibleAt_wiring_first (FrozenCutRelocation.apart_comm hww'))
  -- its result: a member of `⊢ A, Γ` at `w'`, admissible there
  have hapΓ : PlacedApart ((A, w) :: (A, w') :: Γ) := placedApart_of_snd_sublist (by
    simp only [List.map_cons, List.map_append]
    exact .cons_cons w (.cons_cons w' (List.sublist_append_left _ _))) hap
  obtain ⟨ρ, hρ⟩ := FrozenCutRelocation.exists_moves_head (C := A) (w := w) (w' := w') (Γ := Γ)
    (hapΓ.sublist (.cons_cons _ (.cons _ (List.Sublist.refl _)))) hapΓ.tail
  have hmove : ρ.MovesBelow w w' := by
    cases hρ with
    | cons _ hm _ => exact hm
  have e := frozenCut_wiring_equivalent hMGU hapΓ hX hAX hρ
  have hZ : placed ((A, w') :: Γ) (frozenCut hMGU (formulaSites A w) X (wiring A w w')) :=
    placed_of_equiv ((Moves.placed_iff hρ).mpr hX) (Classical.choice e).symm
  have hAZ : AdmissibleAt A w' (frozenCut hMGU (formulaSites A w) X (wiring A w w')) :=
    (admissibleAt_plainSite (PlainSiteEquivalent.of_equivalent e)).mpr
      ((admissibleAt_relocate hX.1.2 hmove).mpr hAX)
  -- the second stage, at `w'`
  have hapZ : PlacedApart ((A, w') :: Γ) := hapΓ.tail
  have hapY : PlacedApart ((A.dual, w') :: Δ₀) := placedApart_of_snd_sublist (by
    simp only [List.map_cons, List.map_append]
    exact .cons w (.cons_cons w' (List.sublist_append_right _ _))) hap
  have h₂ := policies_agree_of_admissible hMGU hapZ hapY hZ hY hAZ hAY
  have e₁ : policyCut hMGU dropRaysAt (formulaSites A w) X (wiring A w w') =
      frozenCut hMGU (formulaSites A w) X (wiring A w w') := h₁.2.1.trans h₁.1.symm
  have e₂ : policyCut hMGU dropStarsAt (formulaSites A w) X (wiring A w w') =
      frozenCut hMGU (formulaSites A w) X (wiring A w w') := h₁.2.2.trans h₁.1.symm
  refine ⟨?_, ?_⟩
  · show policyCut hMGU dropRaysAt (formulaSites A w')
      (policyCut hMGU dropRaysAt (formulaSites A w) X (wiring A w w')) Y = _
    rw [e₁]
    exact h₂.2.1.trans h₂.1.symm
  · show policyCut hMGU dropStarsAt (formulaSites A w')
      (policyCut hMGU dropStarsAt (formulaSites A w) X (wiring A w w')) Y = _
    rw [e₂]
    exact h₂.2.2.trans h₂.1.symm

end Agree

end TranscendentalSyntax.MLL.ProbeResidual
