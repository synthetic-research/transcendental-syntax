import Probe.V0Experiment
import TranscendentalSyntax.ContextualFreshening

/-!
# Probe (experiment only, #58 C3, gate 1 for (V0)): the tests of `Ω'_i` are not the hand shapes

Same setting as `Probe/V0Experiment.lean`: the instance universe `IU`, `IOneAt`, `ineg`, the basis
`Ω'_i = {[+ℓ(X)], [+ℓ(i·Y)]}^⊥⊥`, the wire `W_{u,v} = [+s_u(X), −s_v(X)]` and `axiomPar'`.

`InstanceAt ℓ r` asks only that the *underlying* term of `r` be an instance of `ℓ(X)`. So the ray
`ℓ°(±ℓ(t))`, whose head is the *plain* symbol of `ℓ` and whose argument carries the selected colour
`±ℓ`, is located at `ℓ` (`pray_instanceAt`). Two such rays of opposite inner signs are linked
(`pray_dual_iff`), and neither is linked to any `±ℓ(t)` (`not_dual_pray_ray`).

- **A ghost test** (`ghost_mem_tests`): `G = [ℓ°(+ℓ(l·X)), ℓ°(−ℓ(X·r))]`, one star whose two rays are
  each other's partner, has no correct saturated class (`ghost_noClass`): every vertex at `G` is
  linked at both rays, which forces its `X` to be both `r` and `l`. So `[+ℓ(X)] ⊎ G` and
  `[+ℓ(i·Y)] ⊎ G` have exactly the generator's class, and `G` is a test of `Ω'_i`. It is non-empty,
  and none of its rays is linked to `+ℓ(X)` (`ghost_no_negative`), against the hand classification
  ("without a negative ray the test is `∅`").
- **The wire still passes it** (`ghost_passes_generators`), against both generators: `G` adds no
  class to `G ⊎ (W ⊎ [+s_v(s)])`.

Counting classes, ray-injective execution, stable sites with instance payloads; not ES2022
Def 6.1 or Thm 6.14 as printed.
-/

namespace TranscendentalSyntax.MLL.ProbeV0

open SourceStellar AtomSeparationExamples ProbeB2 LocatedOneClassConnectivesExamples
  LocatedOneClassSoundnessExamples

/-! ## Rays with a plain head and a selected colour inside -/

/-- **`ℓ°(±ℓ(t))`**: the plain symbol of `ℓ` at the head, the ray `±ℓ(t)` as its argument. -/
def pray (b : Bool) (ℓ : StableSite) (t : Term signature) : Term signature :=
  .app (.plain ℓ.colour) (fun _ => ray b ℓ t)

theorem pray_selected (b : Bool) (ℓ : StableSite) (t : Term signature) :
    HasSelectedColour selectStable (pray b ℓ t) :=
  ⟨⟨0, arity_site ℓ⟩, Or.inl ⟨ℓ, rfl⟩⟩

/-- **`ℓ°(±ℓ(t))` is located at `ℓ` by instances**: its underlying term is `ℓ(ℓ(t))`. -/
theorem pray_instanceAt (b : Bool) (ℓ : StableSite) {t : Term signature} (ht : PlainTerm t) :
    InstanceAt ℓ (pray b ℓ t) := by
  refine ⟨fun _ => .app (.plain ℓ.colour) (fun _ => t), ?_⟩
  show Term.app (.plain ℓ.colour) (fun _ => Term.app (.plain ℓ.colour)
      (fun _ => Term.underlying t)) = Term.app (.plain ℓ.colour) (fun _ => Term.app _ _)
  rw [PlainTerm.underlying_eq ht]

theorem subst_underlying_pray (θ : Nat → Term signature) (b : Bool) (ℓ : StableSite)
    {t : Term signature} (ht : PlainTerm t) :
    Term.subst θ (Term.underlying (pray b ℓ t)) =
      .app (.plain ℓ.colour) (fun _ => .app (.plain ℓ.colour) (fun _ => Term.subst θ t)) := by
  show Term.app (.plain ℓ.colour) (fun _ => Term.app (.plain ℓ.colour)
      (fun _ => Term.subst θ (Term.underlying t))) = _
  rw [PlainTerm.underlying_eq ht]

theorem opposite_rename_pray (ρ : Nat → Nat) (b : Bool) (ℓ : StableSite) {t : Term signature}
    (ht : PlainTerm t) :
    Term.opposite (Term.rename ρ (pray b ℓ t)) = pray (!b) ℓ (Term.rename ρ t) := by
  show Term.app (.plain ℓ.colour) (fun _ => Term.app (.colour (!b) ℓ.colour ℓ.colour_colourable)
      (fun _ => Term.opposite (Term.rename ρ t))) = _
  rw [PlainTerm.opposite_eq (PlainTerm.rename ρ ht)]
  rfl

theorem opposite_rename_ray (ρ : Nat → Nat) (b : Bool) (ℓ : StableSite) {t : Term signature}
    (ht : PlainTerm t) :
    Term.opposite (Term.rename ρ (ray b ℓ t)) = ray (!b) ℓ (Term.rename ρ t) := by
  show Term.app (.colour (!b) ℓ.colour ℓ.colour_colourable)
      (fun _ => Term.opposite (Term.rename ρ t)) = _
  rw [PlainTerm.opposite_eq (PlainTerm.rename ρ ht)]
  rfl

/-- **Two rays `ℓ°(±ℓ(t))`, `ℓ°(±ℓ(s))` are linked exactly when their inner signs are opposite and
`t`, `s` unify.** -/
theorem pray_dual_iff {b b' : Bool} {ℓ : StableSite} {t s : Term signature} (hs : PlainTerm s) :
    Dual selectStable (pray b ℓ t) (pray b' ℓ s) ↔ b = !b' ∧ Unif t s := by
  unfold Dual
  rw [opposite_rename_pray _ _ _ hs]
  have h0 : 0 < signature.arity ℓ.colour := arity_site ℓ
  constructor
  · rintro ⟨-, -, θ, hθ⟩
    change Term.app (.plain ℓ.colour) (fun _ => Term.app (.colour b ℓ.colour ℓ.colour_colourable)
        (fun _ => Term.subst θ (Term.rename (fun x => 2 * x) t))) =
      Term.app (.plain ℓ.colour) (fun _ => Term.app (.colour (!b') ℓ.colour ℓ.colour_colourable)
        (fun _ => Term.subst θ (Term.rename (fun x => 2 * x + 1) s))) at hθ
    have h1 := unary_arg_inj h0 hθ
    injection h1 with hh ha
    injection hh with hb
    have e := congrFun ha ⟨0, h0⟩
    rw [Term.subst_rename, Term.subst_rename] at e
    exact ⟨hb, fun x => θ (2 * x), fun x => θ (2 * x + 1), e⟩
  · rintro ⟨rfl, α, β, e⟩
    refine ⟨pray_selected _ _ _, pray_selected _ _ _,
      fun x => if x % 2 = 0 then α (x / 2) else β (x / 2), ?_⟩
    have e' : Term.subst (fun x => if x % 2 = 0 then α (x / 2) else β (x / 2))
          (Term.rename (fun x => 2 * x) t) =
        Term.subst (fun x => if x % 2 = 0 then α (x / 2) else β (x / 2))
          (Term.rename (fun x => 2 * x + 1) s) := by
      rw [Term.subst_rename, Term.subst_rename]
      have h1 : (fun x => (fun x => if x % 2 = 0 then α (x / 2) else β (x / 2)) (2 * x)) = α :=
        funext fun x => by
          show (if 2 * x % 2 = 0 then α (2 * x / 2) else β (2 * x / 2)) = α x
          simp only [show 2 * x % 2 = 0 by omega, ↓reduceIte, show 2 * x / 2 = x by omega]
      have h2 : (fun x => (fun x => if x % 2 = 0 then α (x / 2) else β (x / 2)) (2 * x + 1)) = β :=
        funext fun x => by
          show (if (2 * x + 1) % 2 = 0 then α ((2 * x + 1) / 2) else β ((2 * x + 1) / 2)) = β x
          simp only [show ¬ (2 * x + 1) % 2 = 0 by omega, ↓reduceIte,
            show (2 * x + 1) / 2 = x by omega]
      rw [h1, h2]
      exact e
    show Term.app (.plain ℓ.colour) (fun _ => Term.app (.colour (!b') ℓ.colour ℓ.colour_colourable)
        (fun _ => Term.subst _ (Term.rename (fun x => 2 * x) t))) =
      Term.app (.plain ℓ.colour) (fun _ => Term.app (.colour (!b') ℓ.colour ℓ.colour_colourable)
        (fun _ => Term.subst _ (Term.rename (fun x => 2 * x + 1) s)))
    rw [e']

/-- **No `ℓ°(±ℓ(t))` is linked to a `±ℓ'(s)`**: a plain head and a coloured one never unify. -/
theorem not_dual_pray_ray {b b' : Bool} {ℓ ℓ' : StableSite} {t s : Term signature}
    (hs : PlainTerm s) : ¬ Dual selectStable (pray b ℓ t) (ray b' ℓ' s) := by
  rintro ⟨-, -, θ, hθ⟩
  rw [opposite_rename_ray _ _ _ hs] at hθ
  injection hθ with hh
  cases hh

theorem not_dual_ray_pray {b b' : Bool} {ℓ ℓ' : StableSite} {t s : Term signature}
    (hs : PlainTerm s) : ¬ Dual selectStable (ray b' ℓ' s) (pray b ℓ t) :=
  fun h => not_dual_pray_ray hs h.symm

/-! ## The ghost `G = [ℓ°(+ℓ(l·X)), ℓ°(−ℓ(X·r))]` -/

/-- `l·X`. -/
abbrev gL : Term signature := dot (branchTerm .left) X
/-- `X·r`. -/
abbrev gR : Term signature := dot X (branchTerm .right)

theorem plainTerm_gL : PlainTerm gL := plainTerm_dot (plainTerm_branchTerm _) plainTerm_X
theorem plainTerm_gR : PlainTerm gR := plainTerm_dot plainTerm_X (plainTerm_branchTerm _)

/-- **The ghost** `G = [ℓ°(+ℓ(l·X)), ℓ°(−ℓ(X·r))]`: one star, two rays sharing `X`. -/
def ghost (ℓ : StableSite) : RawConstellation signature :=
  RawConstellation.ofList [binaryStar (pray true ℓ gL) (pray false ℓ gR)]

theorem ghost_rayRef {ℓ : StableSite} {k p : Nat} {x : Term signature}
    (h : (ghost ℓ).rayRef k p = some x) :
    k = 0 ∧ ((p = 0 ∧ x = pray true ℓ gL) ∨ (p = 1 ∧ x = pray false ℓ gR)) := by
  obtain ⟨rfl, hp, rfl⟩ := rayRef_single h
  have : p < 2 := hp
  rcases (by omega : p = 0 ∨ p = 1) with rfl | rfl
  · exact ⟨rfl, .inl ⟨rfl, rfl⟩⟩
  · exact ⟨rfl, .inr ⟨rfl, rfl⟩⟩

theorem unif_gL_gR : Unif gL gR :=
  ⟨fun _ => branchTerm .right, fun _ => branchTerm .left, by
    rw [subst_dot, subst_dot, subst_branchTerm, subst_branchTerm]; rfl⟩

/-- **The two rays of `G` are each other's partner.** -/
theorem ghost_dual : Dual selectStable (pray true ℓ gL) (pray false ℓ gR) :=
  (pray_dual_iff plainTerm_gR).mpr ⟨rfl, unif_gL_gR⟩

theorem ghost_not_dual_same (b : Bool) {t s : Term signature}
    (hs : PlainTerm s) : ¬ Dual selectStable (pray b ℓ t) (pray b ℓ s) := by
  rw [pray_dual_iff hs]
  rintro ⟨h, -⟩
  cases b <;> cases h

theorem branch_ne : (branchTerm .right : Term signature) ≠ branchTerm .left := by
  intro h
  unfold branchTerm at h
  injection h with hh
  injection hh with hf
  omega

/-- **`G` has no correct saturated class.** A saturated diagram has a vertex at `G`. Its ray
`ℓ°(+ℓ(l·X))` can be linked, so it is linked, to a vertex at `G` by `ℓ°(−ℓ(X·r))`: that equation
puts `X := r` at the first vertex. Its ray `ℓ°(−ℓ(X·r))` is linked in the same way, which puts
`X := l` at it. -/
theorem ghost_noClass (ℓ : StableSite) : (ghost ℓ).NoClass selectStable := by
  intro D
  obtain ⟨θ, hθ⟩ := D.onRaw_correct
  have hsat := (rayInjectiveSaturated_iff_not_linkable _ D.onRaw_rayInjective).mp
    D.onRaw_saturated
  let v₀ : Fin D.onRaw.presentation.graph.vertexCount := ⟨0, D.onRaw.connected.1⟩
  have hv : D.onRaw.presentation.map.vertex v₀ = 0 :=
    one_star_occ _ (D.onRaw.presentation.map.vertexDefined v₀)
  let r0 : IndexedRay (ghost ℓ) (D.onRaw.presentation.map.vertex v₀) :=
    ⟨2, (binaryStar (pray true ℓ gL) (pray false ℓ gR)).2, by rw [hv]; rfl, ⟨0, by decide⟩⟩
  let r1 : IndexedRay (ghost ℓ) (D.onRaw.presentation.map.vertex v₀) :=
    ⟨2, (binaryStar (pray true ℓ gL) (pray false ℓ gR)).2, by rw [hv]; rfl, ⟨1, by decide⟩⟩
  let g0 : IndexedRay (ghost ℓ) 0 :=
    ⟨2, (binaryStar (pray true ℓ gL) (pray false ℓ gR)).2, rfl, ⟨0, by decide⟩⟩
  let g1 : IndexedRay (ghost ℓ) 0 :=
    ⟨2, (binaryStar (pray true ℓ gL) (pray false ℓ gR)).2, rfl, ⟨1, by decide⟩⟩
  have hr0 : r0.value = pray true ℓ gL := rfl
  have hr1 : r1.value = pray false ℓ gR := rfl
  have hd : Dual selectStable (pray true ℓ gL) (pray false ℓ gR) := ghost_dual
  obtain ⟨w, q, hdq, eq⟩ := edge_at_port D.onRaw hθ r0
    (incident_of_dual D.onRaw hsat r0 g1 (by rw [hr0]; exact hd))
  obtain ⟨w', q', hdq', eq'⟩ := edge_at_port D.onRaw hθ r1
    (incident_of_dual D.onRaw hsat r1 g0 (by rw [hr1]; exact hd.symm))
  -- the partner of `r0` is `ℓ°(−ℓ(X·r))`, that of `r1` is `ℓ°(+ℓ(l·X))`
  have hq : q.value = pray false ℓ gR := by
    rcases (ghost_rayRef q.rayRef_eq).2 with ⟨-, h⟩ | ⟨-, h⟩
    · rw [hr0, h] at hdq
      rcases hdq with hdq | hdq <;>
        exact absurd hdq (ghost_not_dual_same true plainTerm_gL)
    · exact h
  have hq' : q'.value = pray true ℓ gL := by
    rcases (ghost_rayRef q'.rayRef_eq).2 with ⟨-, h⟩ | ⟨-, h⟩
    · exact h
    · rw [hr1, h] at hdq'
      rcases hdq' with hdq' | hdq' <;>
        exact absurd hdq' (ghost_not_dual_same false plainTerm_gR)
  have f := (forget_subst_fromTerm θ v₀ _).symm.trans
    ((congrArg forget eq).trans (forget_subst_fromTerm θ w _))
  have f' := (forget_subst_fromTerm θ v₀ _).symm.trans
    ((congrArg forget eq').trans (forget_subst_fromTerm θ w' _))
  rw [hr0, hq, subst_underlying_pray _ _ _ plainTerm_gL, subst_underlying_pray _ _ _ plainTerm_gR]
    at f
  rw [hr1, hq', subst_underlying_pray _ _ _ plainTerm_gR, subst_underlying_pray _ _ _ plainTerm_gL]
    at f'
  have e := unary_arg_inj (arity_site ℓ) (unary_arg_inj (arity_site ℓ) f)
  have e' := unary_arg_inj (arity_site ℓ) (unary_arg_inj (arity_site ℓ) f')
  rw [subst_dot, subst_dot, subst_branchTerm, subst_branchTerm] at e e'
  -- `X` at `v₀` is `r` (from `e`) and `l` (from `e'`)
  have hR := (dot_inj e).2
  have hL := (dot_inj e').1
  exact branch_ne (hR.symm.trans hL)

/-- **The rays of `G`**: neither is linked to any `±ℓ'(t)`, in particular not to `+ℓ(X)`: `G` has
no negative ray at `ℓ`. -/
theorem ghost_no_negative {ℓ ℓ' : StableSite} {b : Bool} {t : Term signature} (ht : PlainTerm t)
    {k p : Nat} {x : Term signature} (h : (ghost ℓ).rayRef k p = some x) :
    ¬ Dual selectStable (ray b ℓ' t) x ∧ ¬ Dual selectStable x (ray b ℓ' t) := by
  rcases (ghost_rayRef h).2 with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;>
    exact ⟨not_dual_ray_pray ht, not_dual_pray_ray ht⟩

theorem ghost_nonempty (ℓ : StableSite) : ((ghost ℓ) 0).isSome := rfl

theorem ghost_atMostOnePartner (ℓ : StableSite) : (ghost ℓ).AtMostOnePartner selectStable :=
  RawConstellation.atMostOnePartner_iff_refs.mpr fun a b c v w w' ha hb hc hd hd' => by
    obtain ⟨a1, a2⟩ := a
    obtain ⟨b1, b2⟩ := b
    obtain ⟨c1, c2⟩ := c
    rcases ghost_rayRef ha with ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
      rcases ghost_rayRef hb with ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
      rcases ghost_rayRef hc with ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
      first
        | rfl
        | exact absurd hd (ghost_not_dual_same _ plainTerm_gL)
        | exact absurd hd (ghost_not_dual_same _ plainTerm_gR)
        | exact absurd hd' (ghost_not_dual_same _ plainTerm_gL)
        | exact absurd hd' (ghost_not_dual_same _ plainTerm_gR)

/-- **`G` is in `𝒰ⁱ_ℓ`**: one star, at most one partner for each ray, no class (so finitely many),
located at `ℓ` by instances. -/
theorem ghost_iu (ℓ : StableSite) : IU (· = ℓ) (ghost ℓ) :=
  ⟨⟨⟨1, fun j hj => by rw [one_star_occ j hj]; omega⟩, ghost_atMostOnePartner ℓ,
      ⟨[], fun d => (ghost_noClass ℓ d).elim⟩⟩,
    instanceLocatedAt_iff_refs.mpr fun a x ha _ => by
      rcases (ghost_rayRef ha).2 with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · exact ⟨ℓ, rfl, pray_instanceAt _ _ plainTerm_gL⟩
      · exact ⟨ℓ, rfl, pray_instanceAt _ _ plainTerm_gR⟩⟩

/-- **No link between `G` and a constellation of rays `±ℓ'(t)`.** -/
theorem noLinkAcross_ghost {ℓ : StableSite} {Ψ : RawConstellation signature}
    (hΨ : ∀ k p x, Ψ.rayRef k p = some x → ∃ b ℓ' t, PlainTerm t ∧ x = ray b ℓ' t) :
    Ψ.NoLinkAcross (ghost ℓ) selectStable := by
  intro i j r s
  obtain ⟨b, ℓ', t, ht, e⟩ := hΨ _ _ _ r.rayRef_eq
  rw [e]
  exact ghost_no_negative ht s.rayRef_eq

theorem noLinkAcross_ghost_left {ℓ : StableSite} {Ψ : RawConstellation signature}
    (hΨ : ∀ k p x, Ψ.rayRef k p = some x → ∃ b ℓ' t, PlainTerm t ∧ x = ray b ℓ' t) :
    (ghost ℓ).NoLinkAcross Ψ selectStable := fun r s =>
  ⟨(noLinkAcross_ghost hΨ s r).2, (noLinkAcross_ghost hΨ s r).1⟩

theorem supportBelow_union {X Y : RawConstellation signature} {N M : Nat} (hX : X.SupportBelow N)
    (hY : Y.SupportBelow M) : ∃ K, (X.disjointUnion Y).SupportBelow K :=
  ⟨_, RawConstellation.SupportBelow.disjointUnion hX hY⟩

/-- **A union with `G` and no link across**: in `𝒰ⁱ_L` with one class exactly when the other
side is; `G` adds a star and no class. -/
theorem iOneAt_ghost_right {L : StableSite → Prop} {ℓ : StableSite} (hℓ : L ℓ)
    {Ψ : RawConstellation signature} (hno : Ψ.NoLinkAcross (ghost ℓ) selectStable)
    (hΨ : IU L Ψ) (h1 : Ψ.SingleClass selectStable) : IOneAt L Ψ (ghost ℓ) := by
  obtain ⟨⟨⟨N, hN⟩, hone, hfin⟩, hloc⟩ := hΨ
  obtain ⟨⟨⟨M, hM⟩, hone', hfin'⟩, hloc'⟩ := ghost_iu ℓ
  refine ⟨⟨⟨supportBelow_union hN hM, RawConstellation.AtMostOnePartner.disjointUnion hno hone hone',
      (finiteClasses_disjointUnion_iff hno).mpr ⟨hfin, hfin'⟩⟩,
      instanceLocatedAt_iff_refs.mpr fun a x ha hs => ?_⟩,
    (singleClass_disjointUnion_iff hno).mpr (.inl ⟨h1, ghost_noClass ℓ⟩)⟩
  rw [RawConstellation.rayRef_disjointUnion] at ha
  by_cases hk : a.1 % 2 = 0
  · simp only [hk, ↓reduceIte] at ha
    exact (instanceLocatedAt_iff_refs.mp hloc) (a.1 / 2, a.2) x ha hs
  · simp only [hk, ↓reduceIte] at ha
    obtain ⟨ℓ', rfl, hat⟩ := (instanceLocatedAt_iff_refs.mp hloc') (a.1 / 2, a.2) x ha hs
    exact ⟨ℓ', hℓ, hat⟩

theorem iOneAt_ghost_left {L : StableSite → Prop} {ℓ : StableSite} (hℓ : L ℓ)
    {Ψ : RawConstellation signature} (hno : Ψ.NoLinkAcross (ghost ℓ) selectStable)
    (hΨ : IU L Ψ) (h1 : Ψ.SingleClass selectStable) : IOneAt L (ghost ℓ) Ψ :=
  iOneAt_symm (iOneAt_ghost_right hℓ hno hΨ h1)

/-! ## `G` is a test of `Ω'_i` -/

theorem posS_rays {ℓ : StableSite} {s : Term signature} (hs : PlainTerm s) :
    ∀ k p x, (posS ℓ s).rayRef k p = some x → ∃ b ℓ' t, PlainTerm t ∧ x = ray b ℓ' t :=
  fun _ _ _ h => ⟨true, ℓ, s, hs, (unary_rayRef h).2.2⟩

/-- **`G` is a test of the generators**: `[+ℓ(X)] ⊎ G` and `[+ℓ(i·Y)] ⊎ G` are in `𝒰ⁱ_ℓ` with
exactly the generator's class. -/
theorem ghost_gensTest (i : Nat) (ℓ : StableSite) : ineg (· = ℓ) (gens i ℓ) (ghost ℓ) := by
  refine ⟨ghost_iu ℓ, fun ψ hψ => ?_⟩
  have one : ∀ {s : Term signature}, PlainTerm s → IOneAt (· = ℓ) (posS ℓ s) (ghost ℓ) := by
    intro s hs
    have h := linear_single_of_noDual (Φ := posS ℓ s) one_star_occ rfl
      fun a c x y ha hc => by
        obtain ⟨-, -, rfl⟩ := unary_rayRef ha
        obtain ⟨-, -, rfl⟩ := unary_rayRef hc
        exact not_dual_same_sign hs hs
    exact iOneAt_ghost_right (L := fun x => x = ℓ) (Ψ := posS ℓ s) rfl
      (noLinkAcross_ghost (posS_rays hs)) (oneStar_iu true ℓ hs) h.2
  rcases hψ with rfl | rfl
  · exact one plainTerm_X
  · exact one (plainTerm_idxX i)

/-- **Gate 1, the classification: `G` is a test of `Ω'_i`**, for every index `i`. It is a non-empty
star none of whose rays is linked to `+ℓ(X)` (`ghost_no_negative`, `ghost_nonempty`). -/
theorem ghost_mem_tests (i : Nat) (ℓ : StableSite) : ineg (· = ℓ) (Ω' i ℓ) (ghost ℓ) :=
  test_of_gensTest (ghost_gensTest i ℓ)

/-! ## The wire passes `G` against both generators -/

section Wire

variable {u v : SequentVertex}

/-- `W_{u,v} ⊎ [+s_v(s)]`. -/
abbrev wireGen (u v : SequentVertex) (s : Term signature) : RawConstellation signature :=
  (wire u v).disjointUnion (posS (.address v) s)

theorem wireGen_rayRef {s : Term signature} {k p : Nat} {x : Term signature}
    (h : (wireGen u v s).rayRef k p = some x) :
    (k = 0 ∧ p = 0 ∧ x = ray true (.address u) X) ∨
      (k = 0 ∧ p = 1 ∧ x = ray false (.address v) X) ∨
      (k = 1 ∧ p = 0 ∧ x = ray true (.address v) s) := by
  rw [RawConstellation.rayRef_disjointUnion] at h
  by_cases hk : k % 2 = 0
  · simp only [hk, ↓reduceIte] at h
    obtain ⟨h0, hp, rfl⟩ := rayRef_single (s := oneLinkStar u v) h
    have hp2 : p < 2 := hp
    rcases (by omega : p = 0 ∨ p = 1) with rfl | rfl
    · exact .inl ⟨by omega, rfl, rfl⟩
    · exact .inr (.inl ⟨by omega, rfl, rfl⟩)
  · simp only [hk, ↓reduceIte] at h
    obtain ⟨h0, rfl, rfl⟩ := unary_rayRef h
    exact .inr (.inr ⟨by omega, rfl, rfl⟩)

theorem wireGen_isSome {s : Term signature} {k : Nat} (h : (wireGen u v s k).isSome) :
    k = 0 ∨ k = 1 := by
  replace h : (((wire u v).disjointUnion (posS (.address v) s)) k).isSome := h
  unfold RawConstellation.disjointUnion at h
  by_cases hk : k % 2 = 0
  · simp only [hk, ↓reduceIte] at h
    have := RawConstellation.ofList_isSome_iff.mp h
    simp at this
    omega
  · simp only [hk, ↓reduceIte] at h
    have := RawConstellation.ofList_isSome_iff.mp h
    simp at this
    omega

/-- The one link of `W ⊎ [+s_v(s)]`: `−s_v(X)` with `+s_v(s)`. -/
def wgLink (a b : Nat × Nat) : Prop := (a = (0, 1) ∧ b = (1, 0)) ∨ (a = (1, 0) ∧ b = (0, 1))

theorem wireGen_dual_iff (huv : u ≠ v) {s : Term signature} (hs : PlainTerm s)
    {a b : Nat × Nat} {x y : Term signature}
    (ha : (wireGen u v s).rayRef a.1 a.2 = some x) (hb : (wireGen u v s).rayRef b.1 b.2 = some y) :
    Dual selectStable x y ↔ wgLink a b := by
  have hne : StableSite.address u ≠ .address v := fun e => huv (StableSite.address.inj e)
  have hX := plainTerm_X
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  rcases wireGen_rayRef ha with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    rcases wireGen_rayRef hb with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    (first
      | rw [dual_ray_iff hX hX] | rw [dual_ray_iff hX hs] | rw [dual_ray_iff hs hX]
      | rw [dual_ray_iff hs hs]) <;>
    simp [wgLink, hne, hne.symm, unif_X, unif_X_right]

/-- **`W ⊎ [+s_v(X)]` is acyclic**: it is the right side of the stable proxy of `proxy_facts`. -/
theorem wireGen_X_acyclic (huv : u ≠ v) : DependencyAcyclic (wireGen u v X) selectStable := by
  obtain ⟨-, -, -, hac, -⟩ := proxy_facts huv
  exact DependencyAcyclic.left_of_disjointUnion (T := negS (.address u) X)
    (DependencyAcyclic.of_presentationEquiv (RawConstellation.disjointUnion_comm _ _) hac)

theorem oneVar_subst_X {s : Term signature} (hs : OneVar s) : Term.subst (fun _ => X) s = s := by
  rw [Term.subst_congr_hasVar (fun _ => X) (fun x => .var x) (fun x hx => by rw [hs.2.2 x hx]; rfl),
    subst_var_self]

/-- **`W_{u,v} ⊎ [+s_v(s)]` is in `𝒰ⁱ_{u,v}` with one class**, for `s` with the one variable `0`:
one link, `−s_v(X)`–`+s_v(s)`, solved by `s` at the wire and `X` at the generator. -/
theorem wireGen_facts (huv : u ≠ v) {s : Term signature} (hs : OneVar s) :
    IU (sitesUnion (addressSite u) (addressSite v)) (wireGen u v s) ∧
      (wireGen u v s).SingleClass selectStable := by
  have hp : (wireGen u v s).LinkPattern (wireGen u v X) selectStable selectStable :=
    linkPattern_of (shape_disjointUnion (fun _ => rfl) (unary_shape _ _))
      (wireGen_dual_iff huv hs.1) (wireGen_dual_iff huv plainTerm_X)
  have hac := DependencyAcyclic.of_linkPattern hp (wireGen_X_acyclic huv)
  have hN : (wireGen u v s).SupportBelow 2 := fun k hk => by
    rcases wireGen_isSome hk with rfl | rfl <;> omega
  have hone : (wireGen u v s).AtMostOnePartner selectStable :=
    RawConstellation.atMostOnePartner_iff_refs.mpr fun a b c x y y' ha hb hc hd hd' => by
      have h1 := (wireGen_dual_iff huv hs.1 ha hb).mp hd
      have h2 := (wireGen_dual_iff huv hs.1 ha hc).mp hd'
      rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2 with ⟨h, rfl⟩ | ⟨h, rfl⟩ <;>
        first | rfl | cases h
  have hU : (wireGen u v s).OneVariable := fun r => by
    rcases wireGen_rayRef r.rayRef_eq with ⟨-, -, h⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩ <;> rw [h]
    · exact ray_oneVar oneVar_X
    · exact ray_oneVar oneVar_X
    · exact ray_oneVar hs
  let κ : Nat → Term signature := fun k => if k = 0 then s else X
  have hκ : (wireGen u v s).LinksSolvedBy selectStable κ := by
    intro i j r q hd
    have hl := (wireGen_dual_iff huv hs.1 (a := (i, r.index.val)) (b := (j, q.index.val))
      r.rayRef_eq q.rayRef_eq).mp hd
    rcases wireGen_rayRef r.rayRef_eq with ⟨hi, hri, hrv⟩ | ⟨hi, hri, hrv⟩ | ⟨hi, hri, hrv⟩ <;>
      rcases wireGen_rayRef q.rayRef_eq with ⟨hj, hqi, hqv⟩ | ⟨hj, hqi, hqv⟩ | ⟨hj, hqi, hqv⟩ <;>
      subst hi hj <;> rw [hri, hqi] at hl <;> (try simp [wgLink] at hl) <;> rw [hrv, hqv]
    · rw [subst_underlying_ray _ _ _ plainTerm_X, subst_underlying_ray _ _ _ hs.1]
      show Term.app _ (fun _ => s) = Term.app _ (fun _ => Term.subst (fun _ => X) s)
      rw [oneVar_subst_X hs]
    · rw [subst_underlying_ray _ _ _ plainTerm_X, subst_underlying_ray _ _ _ hs.1]
      show Term.app _ (fun _ => Term.subst (fun _ => X) s) = Term.app _ (fun _ => s)
      rw [oneVar_subst_X hs]
  have hfin := finiteClasses_of_acyclic hN hone hU hκ hac
  have hd01 : Dual selectStable (ray false (.address v) X) (ray true (.address v) s) :=
    (dual_ray_iff plainTerm_X hs.1).mpr ⟨rfl, rfl, unif_X s⟩
  let w1 : IndexedRay (wireGen u v s) 0 := ⟨2, (oneLinkStar u v).2, rfl, ⟨1, by decide⟩⟩
  let g0 : IndexedRay (wireGen u v s) 1 := ⟨1, (unaryStar (ray true (.address v) s)).2, rfl, 0⟩
  have reach : ∀ j k : Nat, (j = 0 ∨ j = 1) → (k = 0 ∨ k = 1) →
      (wireGen u v s).LinkReach selectStable j k := by
    rintro j k (rfl | rfl) (rfl | rfl)
    · exact .refl
    · exact .tail .refl ⟨w1, g0, hd01⟩
    · exact .tail .refl ⟨g0, w1, hd01.symm⟩
    · exact .refl
  refine ⟨⟨⟨⟨2, hN⟩, hone, hfin⟩, instanceLocatedAt_iff_refs.mpr fun a x ha _ => ?_⟩,
    (singleClass_iff hN hone hU hκ hac).mpr ⟨⟨⟨0, rfl⟩⟩, fun o o' =>
      reach _ _ (by have := hN _ o.property; omega) (by have := hN _ o'.property; omega)⟩⟩
  rcases wireGen_rayRef ha with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩
  · exact ⟨_, .inl rfl, ray_instanceAt _ _ plainTerm_X⟩
  · exact ⟨_, .inr rfl, ray_instanceAt _ _ plainTerm_X⟩
  · exact ⟨_, .inr rfl, ray_instanceAt _ _ hs.1⟩

theorem wireGen_rays {s : Term signature} (hs : PlainTerm s) :
    ∀ k p x, (wireGen u v s).rayRef k p = some x → ∃ b ℓ' t, PlainTerm t ∧ x = ray b ℓ' t := by
  intro k p x h
  rcases wireGen_rayRef h with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩
  · exact ⟨_, _, _, plainTerm_X, rfl⟩
  · exact ⟨_, _, _, plainTerm_X, rfl⟩
  · exact ⟨_, _, _, hs, rfl⟩

/-- **Gate 1 against `G`: the typed axiom passes the test `G ⊎ ([+s_v(s)] ⊎ ∅)`** for both
generators `s = X`, `s = i·Y` at `v`: `G ⊎ (W ⊎ [+s_v(s)])` has `W ⊎ [+s_v(s)]`'s one class and
`G`'s none. The test pairs a test of `Xᵢ` at `u` (`ghost_mem_tests`) with a member of `Ω'_i` at
`v` (`gen_mem_testsNeg'`). -/
theorem ghost_passes_generators (huv : u ≠ v) (i : Nat) {s : Term signature}
    (hs : s = X ∨ s = dot (idxTerm i) X) :
    tests' i u (ghost (.address u)) ∧ testsNeg' i v (posS (.address v) s) ∧
    IOneAt (placedSites [(.atom i, u), (.negAtom i, v)])
      ((ghost (.address u)).disjointUnion
        ((posS (.address v) s).disjointUnion (emptyConstellation signature))) (wire u v) := by
  have hs1 : OneVar s := by rcases hs with rfl | rfl; exact oneVar_X; exact oneVar_idx i
  obtain ⟨hiu, h1⟩ := wireGen_facts huv hs1
  have h : IOneAt (sitesUnion (addressSite u) (addressSite v)) (ghost (.address u))
      (wireGen u v s) :=
    iOneAt_ghost_left (.inl rfl) (noLinkAcross_ghost (wireGen_rays hs1.1)) hiu h1
  exact ⟨ghost_mem_tests i _, gen_mem_testsNeg' (by rcases hs with rfl | rfl; exact .inl rfl; exact .inr rfl),
    IOneAt.of_equiv (axiomEquiv _ _ _).symm placed_of_union h⟩

end Wire

end TranscendentalSyntax.MLL.ProbeV0

#print axioms TranscendentalSyntax.MLL.ProbeV0.pray_dual_iff
#print axioms TranscendentalSyntax.MLL.ProbeV0.ghost_noClass
#print axioms TranscendentalSyntax.MLL.ProbeV0.ghost_no_negative
#print axioms TranscendentalSyntax.MLL.ProbeV0.ghost_mem_tests
#print axioms TranscendentalSyntax.MLL.ProbeV0.wireGen_facts
#print axioms TranscendentalSyntax.MLL.ProbeV0.ghost_passes_generators
