import Probe.V0Objective

/-!
# Probe (experiment only, #58 C3): associativity of (V0)'s connectives, scoping

Whether closure at a formula's sites extends to a larger location in the reconstructed
objective-instance universe `𝒰ᵒ` (`ProbeV0Obj.OU`), and what that means for associativity of the
one-class connectives and for `osequent`. Note: `research/c3/notes/c3-v0-associativity.md`.

- **A black hole** (`hole w k`): the star `[+w(X), +k(l·X), −k(X·r)]`. Its two rays at `k` are
  each other's only partners, and the two link equations put `X := r` and `X := l` at every copy
  of it (as `ProbeV0.ghost_noClass`). So no correct saturated diagram has a vertex at it
  (`no_vertex_at_hole`): it has no class (`hole_noClass`), and it swallows a test of `Xⱼ` whose
  ray `−w(t)` links to its `+w(X)` (`hole_side_noClass`).
- **Closure does not extend** (`closure_not_extend`): for `A ∋ [+v(X)]` whose members are sides at
  `v` and `B ∋ [−w(X)]` whose members are sides at `w`, the closure of `A ⊙ B` at `S = {v, w}`
  contains `∅`, and its closure at any `L ⊇ S ∪ {k}`, `k ∉ S`, does not.
  - At `S`: the generic `[+v(X)] ⊎ [−w(X)]` grabs every ray of the other sign, so a test has no
    internal link, and one class with it makes the test one star (`test_one_star`).
  - At `L`: `hole w k` is a test of `A ⊙ B` (`hole_test`): it swallows the `B` part, the `A` part
    stays one class alone, and `∅` fails it.
- **The formula behaviours** (`tensor_closure_not_local`, `hBC_fails`): `⟦Xᵢ ⊗ Xⱼ^⊥⟧` contains `∅`
  at its sites and not when its pre-tensor is closed one site further; and for every sequent
  `⊢ C₁, Xᵢ^⊥, Xⱼ`, the tests of `Xᵢ^⊥ ⅋ Xⱼ` closed at their sites are not in their closure at the
  sequent's sites: the library's hypothesis `hBC` fails. The `𝒰ᵒ` form of `SitesEliminable` would
  extend closures (`extend_of_eliminable`), so it fails (`not_eliminable`,
  `closure_extension_fails`).
- **What holds** (`right_subset_osequent`, `left_subset_osequent`, `osequent_two`): both
  bracketings of the local par of three conclusions lie in `osequent`, and for two conclusions
  `osequent` is the local par.
- **Associativity fails on behaviours** (`tensor_not_assoc`, `par_not_assoc`): with
  `{∅}^⊥⊥` at `k` (`emptyB`, whose members have no star, `emptyB_none`) as third operand, the black
  hole has room at `k`, and the two bracketings differ. The members of the inner tensor at
  `{w, k}` are tests of `Xⱼ` (`inner_tensor_sides`): `[+w(X), +k(X)] ⊎ [−k(X)]` leaves no partner
  to a ray at `k`.

Counting classes, the library's ray-injective execution, #292's linear base, stable sites. A
reconstruction (#58's label 6), not ES2022 Prop 5.17 or Def 6.2 as printed. Associativity on the
formula behaviours (`ointerp`, `oitests`) is not decided here.
-/

namespace TranscendentalSyntax.MLL.ProbeV0Assoc

open SourceStellar AtomSeparationExamples ProbeB2 ProbeV0 ProbeV0Obj
  LocatedOneClassConnectivesExamples LocatedOneClassSoundnessExamples

/-! ## A. The black hole -/

section Hole

/-- **The black hole** `[+w(X), +k(l·X), −k(X·r)]`. -/
def hole (w k : StableSite) : RawConstellation signature :=
  RawConstellation.ofList [listStar [ray true w X, ray true k gL, ray false k gR]]

theorem hole_rayRef {w k : StableSite} {n p : Nat} {x : Term signature}
    (h : (hole w k).rayRef n p = some x) :
    n = 0 ∧ ((p = 0 ∧ x = ray true w X) ∨ (p = 1 ∧ x = ray true k gL) ∨
      (p = 2 ∧ x = ray false k gR)) := by
  obtain ⟨rfl, hp, rfl⟩ := rayRef_single h
  have : p < 3 := hp
  rcases (by omega : p = 0 ∨ p = 1 ∨ p = 2) with rfl | rfl | rfl
  · exact ⟨rfl, .inl ⟨rfl, rfl⟩⟩
  · exact ⟨rfl, .inr (.inl ⟨rfl, rfl⟩)⟩
  · exact ⟨rfl, .inr (.inr ⟨rfl, rfl⟩)⟩

theorem hole_ref0 {w k : StableSite} : (hole w k).rayRef 0 0 = some (ray true w X) := rfl
theorem hole_ref1 {w k : StableSite} : (hole w k).rayRef 0 1 = some (ray true k gL) := rfl
theorem hole_ref2 {w k : StableSite} : (hole w k).rayRef 0 2 = some (ray false k gR) := rfl

theorem hole_dual (k : StableSite) : Dual selectStable (ray true k gL) (ray false k gR) :=
  (dual_ray_iff plainTerm_gL plainTerm_gR).mpr ⟨rfl, rfl, unif_gL_gR⟩

/-- **No correct saturated diagram has a vertex at a star carrying `+k(l·X)` and `−k(X·r)`**,
when every ray linked to either of them is the other one. At such a vertex the first ray is
linked, by saturation, to a copy of `−k(X·r)`, which puts `X := r` there; the second, to a copy of
`+k(l·X)`, which puts `X := l`. -/
theorem no_vertex_at_hole {Ψ : RawConstellation signature} {k : StableSite} {i p q : Nat}
    (hp : Ψ.rayRef i p = some (ray true k gL)) (hq : Ψ.rayRef i q = some (ray false k gR))
    (hpart : ∀ j p' x, Ψ.rayRef j p' = some x → Dual selectStable (ray true k gL) x ∨
      Dual selectStable x (ray true k gL) → x = ray false k gR)
    (hpart' : ∀ j p' x, Ψ.rayRef j p' = some x → Dual selectStable (ray false k gR) x ∨
      Dual selectStable x (ray false k gR) → x = ray true k gL)
    (D : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Ψ) selectStable)
    (v : Fin D.onRaw.presentation.graph.vertexCount)
    (hv : D.onRaw.presentation.map.vertex v = i) : False := by
  obtain ⟨θ, hθ⟩ := D.onRaw_correct
  have hsat := (rayInjectiveSaturated_iff_not_linkable _ D.onRaw_rayInjective).mp
    D.onRaw_saturated
  rw [← hv] at hp hq
  obtain ⟨r1, -, hr1⟩ := RawConstellation.exists_ray_of_rayRef hp
  obtain ⟨r2, -, hr2⟩ := RawConstellation.exists_ray_of_rayRef hq
  obtain ⟨w, s, hds, eq⟩ := edge_at_port D.onRaw hθ r1
    (incident_of_dual D.onRaw hsat r1 r2 (by rw [hr1, hr2]; exact hole_dual k))
  obtain ⟨w', s', hds', eq'⟩ := edge_at_port D.onRaw hθ r2
    (incident_of_dual D.onRaw hsat r2 r1 (by rw [hr1, hr2]; exact (hole_dual k).symm))
  have hs : s.value = ray false k gR := hpart _ _ _ s.rayRef_eq (by rw [← hr1]; exact hds)
  have hs' : s'.value = ray true k gL := hpart' _ _ _ s'.rayRef_eq (by rw [← hr2]; exact hds')
  have f := (forget_subst_fromTerm θ v _).symm.trans
    ((congrArg forget eq).trans (forget_subst_fromTerm θ w _))
  have f' := (forget_subst_fromTerm θ v _).symm.trans
    ((congrArg forget eq').trans (forget_subst_fromTerm θ w' _))
  rw [hr1, hs, subst_underlying_ray _ _ _ plainTerm_gL, subst_underlying_ray _ _ _ plainTerm_gR]
    at f
  rw [hr2, hs', subst_underlying_ray _ _ _ plainTerm_gR, subst_underlying_ray _ _ _ plainTerm_gL]
    at f'
  have e := unary_arg_inj (arity_site k) f
  have e' := unary_arg_inj (arity_site k) f'
  rw [subst_dot, subst_dot, subst_branchTerm, subst_branchTerm] at e e'
  -- `X` at `v` is `r` (from `e`) and `l` (from `e'`)
  exact branch_ne ((dot_inj e).2.symm.trans (dot_inj e').1)

/-- **The black hole alone has no class.** -/
theorem hole_noClass (w k : StableSite) (hwk : w ≠ k) : (hole w k).NoClass selectStable := by
  intro D
  have hv : D.onRaw.presentation.map.vertex ⟨0, D.onRaw.connected.1⟩ = 0 :=
    one_star_occ _ (D.onRaw.presentation.map.vertexDefined _)
  refine no_vertex_at_hole hole_ref1 hole_ref2 (fun j p' x hx hd => ?_) (fun j p' x hx hd => ?_)
    D _ hv
  · obtain ⟨-, (⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩)⟩ := hole_rayRef hx
    · rcases hd with hd | hd <;>
        exact absurd ((dual_ray_iff (by first | exact plainTerm_gL | exact plainTerm_X)
          (by first | exact plainTerm_gL | exact plainTerm_X)).mp hd).1 (by decide)
    · rcases hd with hd | hd <;>
        exact absurd ((dual_ray_iff plainTerm_gL plainTerm_gL).mp hd).1 (by decide)
    · rfl
  · obtain ⟨-, (⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩)⟩ := hole_rayRef hx
    · rcases hd with hd | hd
      · exact absurd ((dual_ray_iff plainTerm_gR plainTerm_X).mp hd).2.1 (Ne.symm hwk)
      · exact absurd ((dual_ray_iff plainTerm_X plainTerm_gR).mp hd).2.1 hwk
    · rfl
    · rcases hd with hd | hd <;>
        exact absurd ((dual_ray_iff plainTerm_gR plainTerm_gR).mp hd).1 (by decide)

end Hole

/-! ## B. The black hole swallows a test of `Xⱼ` -/

section Swallow

variable {w k : StableSite} {n : RawConstellation signature} {t : Term signature}
  {r : Nat × Nat}

/-- The rays of `n ⊎ hole w k`: `n`'s at even indices, the hole's at `1`. -/
theorem sw_ref {a p : Nat} {x : Term signature}
    (h : (n.disjointUnion (hole w k)).rayRef a p = some x) :
    (a % 2 = 0 ∧ n.rayRef (a / 2) p = some x) ∨
      (a = 1 ∧ ((p = 0 ∧ x = ray true w X) ∨ (p = 1 ∧ x = ray true k gL) ∨
        (p = 2 ∧ x = ray false k gR))) := by
  rw [RawConstellation.rayRef_disjointUnion] at h
  by_cases ha : a % 2 = 0
  · simp only [ha, ↓reduceIte] at h
    exact .inl ⟨ha, h⟩
  · simp only [ha, ↓reduceIte] at h
    obtain ⟨h0, hc⟩ := hole_rayRef h
    exact .inr ⟨by omega, hc⟩

theorem sw_refHole (p : Nat) :
    (n.disjointUnion (hole w k)).rayRef 1 p = (hole w k).rayRef 0 p := by
  rw [RawConstellation.rayRef_disjointUnion]
  rfl

theorem sw_refN (a p : Nat) : (n.disjointUnion (hole w k)).rayRef (2 * a) p = n.rayRef a p := by
  rw [RawConstellation.rayRef_disjointUnion]
  simp only [show 2 * a % 2 = 0 by omega, show 2 * a / 2 = a by omega, ↓reduceIte]

theorem sw_occ {a : Nat} (h : ((n.disjointUnion (hole w k)) a).isSome) :
    (a % 2 = 0 ∧ (n (a / 2)).isSome) ∨ a = 1 := by
  change ((n.disjointUnion (hole w k)) a).isSome = true at h
  unfold RawConstellation.disjointUnion at h
  by_cases ha : a % 2 = 0
  · simp only [ha, ↓reduceIte] at h
    exact .inl ⟨ha, h⟩
  · simp only [ha, ↓reduceIte] at h
    have := one_star_occ _ h
    exact .inr (by omega)

/-- **The links of `n ⊎ hole w k`**, for a side `n` at `w` with special ray `−w(t)`: the special
ray with the hole's `+w(X)`, and the hole's two rays at `k` with each other. -/
theorem sw_links (hS : Side n w false t r) (hwk : w ≠ k) {a b : Nat × Nat} {x y : Term signature}
    (hx : (n.disjointUnion (hole w k)).rayRef a.1 a.2 = some x)
    (hy : (n.disjointUnion (hole w k)).rayRef b.1 b.2 = some y) (hd : Dual selectStable x y) :
    (a = (2 * r.1, r.2) ∧ b = (1, 0)) ∨ (a = (1, 0) ∧ b = (2 * r.1, r.2)) ∨
      (a = (1, 1) ∧ b = (1, 2)) ∨ (a = (1, 2) ∧ b = (1, 1)) := by
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  rcases sw_ref hx with ⟨ha, hx⟩ | ⟨rfl, hx⟩ <;> rcases sw_ref hy with ⟨hb, hy⟩ | ⟨rfl, hy⟩
  · exact absurd hd (side_internal hS hx hy)
  · rcases hy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain ⟨hq, -, -⟩ := side_mid (c := true) hS plainTerm_X hx hd
      exact .inl ⟨pair_of hq ha, rfl⟩
    · exact absurd (side_mid (c := true) hS plainTerm_gL hx hd).2.2 (Ne.symm hwk)
    · exact absurd (side_site hS plainTerm_gR hx hd) (Ne.symm hwk)
  · rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain ⟨hq, -, -⟩ := side_mid (c := true) hS plainTerm_X hy hd.symm
      exact .inr (.inl ⟨rfl, pair_of hq hb⟩)
    · exact absurd (side_mid (c := true) hS plainTerm_gL hy hd.symm).2.2 (Ne.symm hwk)
    · exact absurd (side_site hS plainTerm_gR hy hd.symm) (Ne.symm hwk)
  · rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    all_goals first
      | exact .inr (.inr (.inl ⟨rfl, rfl⟩))
      | exact .inr (.inr (.inr ⟨rfl, rfl⟩))
      | exact absurd ((dual_ray_iff plainTerm_X plainTerm_X).mp hd).1 (by decide)
      | exact absurd ((dual_ray_iff plainTerm_X plainTerm_gL).mp hd).1 (by decide)
      | exact absurd ((dual_ray_iff plainTerm_gL plainTerm_X).mp hd).1 (by decide)
      | exact absurd ((dual_ray_iff plainTerm_gL plainTerm_gL).mp hd).1 (by decide)
      | exact absurd ((dual_ray_iff plainTerm_gR plainTerm_gR).mp hd).1 (by decide)
      | exact absurd ((dual_ray_iff plainTerm_X plainTerm_gR).mp hd).2.1 hwk
      | exact absurd ((dual_ray_iff plainTerm_gR plainTerm_X).mp hd).2.1 (Ne.symm hwk)

theorem sw_atMostOnePartner (hS : Side n w false t r) (hwk : w ≠ k) :
    (n.disjointUnion (hole w k)).AtMostOnePartner selectStable :=
  RawConstellation.atMostOnePartner_iff_refs.mpr fun a b c v w' w'' ha hb hc hd hd' => by
    rcases sw_links hS hwk ha hb hd with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rcases sw_links hS hwk ha hc hd' with ⟨h1', h2'⟩ | ⟨h1', h2'⟩ | ⟨h1', h2'⟩ | ⟨h1', h2'⟩ <;>
      rw [h2, h2'] <;> rw [h1] at h1' <;> simp only [Prod.mk.injEq] at h1' ⊢ <;> omega

/-- **The only partner of `+k(l·X)` in `n ⊎ hole w k` is `−k(X·r)`, and conversely.** -/
theorem sw_part (hS : Side n w false t r) (hwk : w ≠ k) :
    (∀ j p' x, (n.disjointUnion (hole w k)).rayRef j p' = some x →
      Dual selectStable (ray true k gL) x ∨ Dual selectStable x (ray true k gL) →
        x = ray false k gR) ∧
    (∀ j p' x, (n.disjointUnion (hole w k)).rayRef j p' = some x →
      Dual selectStable (ray false k gR) x ∨ Dual selectStable x (ray false k gR) →
        x = ray true k gL) := by
  have r1 : (n.disjointUnion (hole w k)).rayRef 1 1 = some (ray true k gL) :=
    (sw_refHole 1).trans hole_ref1
  have r2 : (n.disjointUnion (hole w k)).rayRef 1 2 = some (ray false k gR) :=
    (sw_refHole 2).trans hole_ref2
  constructor
  · intro j p' x hx hd
    rcases hd with hd | hd
    · rcases sw_links (a := (1, 1)) (b := (j, p')) hS hwk r1 hx hd with
        ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp only [Prod.mk.injEq] at h1 h2 <;>
        first
          | omega
          | (obtain ⟨rfl, rfl⟩ := h2; exact Option.some.inj (hx.symm.trans r2))
    · rcases sw_links (a := (j, p')) (b := (1, 1)) hS hwk hx r1 hd with
        ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp only [Prod.mk.injEq] at h1 h2 <;>
        first
          | omega
          | (obtain ⟨rfl, rfl⟩ := h1; exact Option.some.inj (hx.symm.trans r2))
  · intro j p' x hx hd
    rcases hd with hd | hd
    · rcases sw_links (a := (1, 2)) (b := (j, p')) hS hwk r2 hx hd with
        ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp only [Prod.mk.injEq] at h1 h2 <;>
        first
          | omega
          | (obtain ⟨rfl, rfl⟩ := h2; exact Option.some.inj (hx.symm.trans r1))
    · rcases sw_links (a := (j, p')) (b := (1, 2)) hS hwk hx r2 hd with
        ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp only [Prod.mk.injEq] at h1 h2 <;>
        first
          | omega
          | (obtain ⟨rfl, rfl⟩ := h1; exact Option.some.inj (hx.symm.trans r1))

/-- **The black hole swallows a test of `Xⱼ`**: for a side `n` at `w` with special ray `−w(t)`,
`n ⊎ hole w k` has no class. A diagram at `n`'s star reaches the hole through the link of `−w(t)`
with `+w(X)`, and no diagram has a vertex at the hole. -/
theorem hole_side_noClass (hS : Side n w false t r) (hwk : w ≠ k) :
    (n.disjointUnion (hole w k)).NoClass selectStable := by
  intro D
  obtain ⟨hpart, hpart'⟩ := sw_part hS hwk
  have r1 : (n.disjointUnion (hole w k)).rayRef 1 1 = some (ray true k gL) :=
    (sw_refHole 1).trans hole_ref1
  have r2 : (n.disjointUnion (hole w k)).rayRef 1 2 = some (ray false k gR) :=
    (sw_refHole 2).trans hole_ref2
  have r0 : (n.disjointUnion (hole w k)).rayRef 1 0 = some (ray true w X) :=
    (sw_refHole 0).trans hole_ref0
  have v₀ : Fin D.onRaw.presentation.graph.vertexCount := ⟨0, D.onRaw.connected.1⟩
  rcases sw_occ (D.onRaw.presentation.map.vertexDefined v₀) with ⟨ha, hn⟩ | hv
  · -- a vertex at `n`'s star: its special ray `−w(t)` is linked to the hole's `+w(X)`
    obtain ⟨θ, hθ⟩ := D.onRaw_correct
    have hsat := (rayInjectiveSaturated_iff_not_linkable _ D.onRaw_rayInjective).mp
      D.onRaw_saturated
    have hr := hS.occ _ hn
    have hsp := hS.special (by rw [← hr]; exact hn)
    have hv : D.onRaw.presentation.map.vertex v₀ = 2 * r.1 := by omega
    have hx : (n.disjointUnion (hole w k)).rayRef (D.onRaw.presentation.map.vertex v₀) r.2 =
        some (ray false w t) := by rw [hv, sw_refN]; exact hsp
    obtain ⟨q0, -, hq0⟩ := RawConstellation.exists_ray_of_rayRef hx
    obtain ⟨g, -, hg⟩ := RawConstellation.exists_ray_of_rayRef r0
    have hd : Dual selectStable (ray false w t) (ray true w X) :=
      (dual_ray_iff hS.plain plainTerm_X).mpr ⟨rfl, rfl, (unif_X t).symm⟩
    obtain ⟨u, s, hds, -⟩ := edge_at_port D.onRaw hθ q0
      (incident_of_dual D.onRaw hsat q0 g (by rw [hq0, hg]; exact hd))
    have hu : D.onRaw.presentation.map.vertex u = 1 := by
      rw [hq0] at hds
      rcases hds with hds | hds
      · rcases sw_links (a := (_, r.2)) (b := (_, s.index.val)) hS hwk hx s.rayRef_eq hds with
          ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          obtain ⟨h11, -⟩ := Prod.mk.inj h1 <;> obtain ⟨h21, -⟩ := Prod.mk.inj h2 <;>
          first
            | exact h21
            | (have h' : D.onRaw.presentation.map.vertex v₀ = 1 := h11; omega)
      · rcases sw_links (a := (_, s.index.val)) (b := (_, r.2)) hS hwk s.rayRef_eq hx hds with
          ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          obtain ⟨h11, -⟩ := Prod.mk.inj h1 <;> obtain ⟨h21, -⟩ := Prod.mk.inj h2 <;>
          first
            | exact h11
            | (have h' : D.onRaw.presentation.map.vertex v₀ = 1 := h21; omega)
    exact no_vertex_at_hole r1 r2 hpart hpart' D u hu
  · -- a vertex at the hole
    exact no_vertex_at_hole r1 r2 hpart hpart' D v₀ hv

end Swallow

/-! ## C. The black hole is a test at the larger location -/

section Test

variable {v w k : StableSite} {L : StableSite → Prop}

/-- **The empty constellation is a side**, with no star. -/
theorem side_emptyC (w : StableSite) : Side (emptyConstellation signature) w false X (0, 0) where
  plain := plainTerm_X
  loc := fun _ _ _ h => absurd (occ_of_rayRef h) (by simp [emptyConstellation])
  occ := fun _ h => absurd h (by simp [emptyConstellation])
  special := fun h => absurd h (by simp [emptyConstellation])
  uniq := fun _ _ _ h => absurd (occ_of_rayRef h) (by simp [emptyConstellation])
  free := fun _ _ _ h => absurd (occ_of_rayRef h) (by simp [emptyConstellation])

theorem sw_loc {n : RawConstellation signature} {t : Term signature} {r : Nat × Nat}
    (hS : Side n w false t r) : OLocated (fun ℓ => ℓ = w ∨ ℓ = k) (n.disjointUnion (hole w k)) :=
  fun a p x hx => by
    rcases sw_ref hx with ⟨-, hx⟩ | ⟨-, (⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩)⟩
    · exact (hS.loc _ _ _ hx).mono fun _ h => .inl h
    · exact .inl ⟨_, _, _, .inl rfl, plainTerm_X, rfl⟩
    · exact .inl ⟨_, _, _, .inr rfl, plainTerm_gL, rfl⟩
    · exact .inl ⟨_, _, _, .inr rfl, plainTerm_gR, rfl⟩

/-- **`n ⊎ hole w k` is in `𝒰ᵒ_{w,k}`**, with no class. -/
theorem sw_OU {n : RawConstellation signature} {t : Term signature} {r : Nat × Nat}
    (hS : Side n w false t r) (hU : OU (· = w) n) (hwk : w ≠ k) :
    OU (fun ℓ => ℓ = w ∨ ℓ = k) (n.disjointUnion (hole w k)) := by
  obtain ⟨⟨N, hN⟩, -, -⟩ := hU.1
  have hM : (hole w k).SupportBelow 1 := fun a ha => by
    have := one_star_occ _ ha; omega
  exact ⟨⟨supportBelow_union hN hM, sw_atMostOnePartner hS hwk,
    ⟨[], fun d => (hole_side_noClass hS hwk d).elim⟩⟩, sw_loc hS⟩

/-- **The black hole is in `𝒰ᵒ_L`** when `L` holds `w` and `k`. -/
theorem hole_OU (hwk : w ≠ k) (hL : ∀ ℓ, ℓ = w ∨ ℓ = k → L ℓ) : OU L (hole w k) :=
  OU.of_equiv hL ((RawConstellation.disjointUnion_comm _ _).trans
    (RawConstellation.disjointUnion_empty_right _)) (sw_OU (side_emptyC w) (empty_OU _) hwk)

/-- **A side at `v` with a star is one class**: one star, no link inside. -/
theorem side_single {m : RawConstellation signature} {s : Term signature} {r : Nat × Nat}
    (hS : Side m v true s r) (hne : (m r.1).isSome) (hU : OU (· = v) m) :
    m.SingleClass selectStable := by
  obtain ⟨⟨N, hN⟩, -, -⟩ := hU.1
  exact ((noLinks_facts hN fun a b x y hx hy => side_internal hS hx hy).2).mpr
    ⟨⟨⟨r.1, hne⟩⟩, fun o o' => (hS.occ _ o.2).trans (hS.occ _ o'.2).symm⟩

/-- **A member of `A` and the black hole after a member of `B`**: one class, the member's. -/
theorem hole_meets {m n : RawConstellation signature} {s t : Term signature} {r r' : Nat × Nat}
    (hSm : Side m v true s r) (hne : (m r.1).isSome) (hUm : OU (· = v) m)
    (hSn : Side n w false t r') (hUn : OU (· = w) n) (hvw : v ≠ w) (hvk : v ≠ k)
    (hwk : w ≠ k) (hL : ∀ ℓ, ℓ = v ∨ ℓ = w ∨ ℓ = k → L ℓ) :
    OOneAt L (m.disjointUnion n) (hole w k) := by
  have hR := sw_OU hSn hUn hwk
  have hno : m.NoLinkAcross (n.disjointUnion (hole w k)) selectStable := fun q q' => by
    have hx := hUm.2 _ _ _ q.rayRef_eq
    have hy := hR.2 _ _ _ q'.rayRef_eq
    refine ⟨fun hd => ?_, fun hd => ?_⟩
    · obtain ⟨-, ℓ, -, -, h1, h2, -⟩ := dual_obj hx hy hd
      subst h1
      exact h2.elim hvw hvk
    · obtain ⟨-, ℓ, -, -, h2, h1, -⟩ := dual_obj hy hx hd
      subst h1
      exact h2.elim hvw hvk
  have hsc : (m.disjointUnion (n.disjointUnion (hole w k))).SingleClass selectStable :=
    (singleClass_disjointUnion_iff hno).mpr
      (.inl ⟨side_single hSm hne hUm, hole_side_noClass hSn hwk⟩)
  obtain ⟨⟨N, hN⟩, hone, -⟩ := hUm.1
  obtain ⟨⟨N', hN'⟩, hone', -⟩ := hR.1
  have hQ : OOneAt L m (n.disjointUnion (hole w k)) := by
    refine ⟨⟨⟨supportBelow_union hN hN', hone.disjointUnion hno hone', ?_⟩, fun a p x hx => ?_⟩,
      hsc⟩
    · obtain ⟨d, hd⟩ := hsc
      exact ⟨[d], fun d' => by rw [hd d']; exact List.mem_singleton_self d⟩
    · rw [RawConstellation.rayRef_disjointUnion] at hx
      by_cases ha : a % 2 = 0
      · simp only [ha, ↓reduceIte] at hx
        exact (hUm.2 _ _ _ hx).mono fun ℓ h => hL ℓ (.inl h)
      · simp only [ha, ↓reduceIte] at hx
        exact (hR.2 _ _ _ hx).mono fun ℓ h => hL ℓ (.inr h)
  exact OOneAt.of_equiv (RawConstellation.disjointUnion_assoc m n (hole w k)).symm
    (fun _ h => h) hQ

/-- **The black hole is a test of `A ⊙ B` at `L`**, for `A` whose members are sides at `v` with a
star and a special `+v` ray, and `B` whose members are sides at `w` with special `−w` ray. -/
theorem hole_test {A B : PreBehaviour signature}
    (hA : ∀ m, A m → OU (· = v) m ∧ ∃ s r, Side m v true s r ∧ (m r.1).isSome)
    (hB : ∀ n, B n → OU (· = w) n ∧ ∃ t r, Side n w false t r) (hvw : v ≠ w) (hvk : v ≠ k)
    (hwk : w ≠ k) (hL : ∀ ℓ, ℓ = v ∨ ℓ = w ∨ ℓ = k → L ℓ) :
    oneg L (A.pretensor B) (hole w k) := by
  refine ⟨hole_OU hwk fun ℓ h => hL ℓ (.inr h), ?_⟩
  rintro _ ⟨m, n, hm, hn, rfl⟩
  obtain ⟨hUm, s, r, hSm, hne⟩ := hA m hm
  obtain ⟨hUn, t, r', hSn⟩ := hB n hn
  exact hole_meets hSm hne hUm hSn hUn hvw hvk hwk hL

/-- **`∅` is not in the closure at `L`**: it fails the black hole. -/
theorem empty_not_closure {A B : PreBehaviour signature}
    (hA : ∀ m, A m → OU (· = v) m ∧ ∃ s r, Side m v true s r ∧ (m r.1).isSome)
    (hB : ∀ n, B n → OU (· = w) n ∧ ∃ t r, Side n w false t r) (hvw : v ≠ w) (hvk : v ≠ k)
    (hwk : w ≠ k) (hL : ∀ ℓ, ℓ = v ∨ ℓ = w ∨ ℓ = k → L ℓ) :
    ¬ oneg L (oneg L (A.pretensor B)) (emptyConstellation signature) := fun h => by
  obtain ⟨d, -⟩ := RawConstellation.SingleClass.of_presentationEquiv
    (RawConstellation.disjointUnion_empty_right _) (h.2 _ (hole_test hA hB hvw hvk hwk hL)).2
  exact hole_noClass w k hwk d

end Test

/-! ## D. At the formula's own sites, every test is one star -/

section OneStar

variable {v w : StableSite} {S : StableSite → Prop} {σ : RawConstellation signature}

/-- `[+v(X)] ⊎ [−w(X)]`: the generic member of the pre-tensor. -/
abbrev gen (v w : StableSite) : RawConstellation signature :=
  (one true v X).disjointUnion (one false w X)

theorem pg_ref {a p : Nat} {x : Term signature}
    (h : ((gen v w).disjointUnion σ).rayRef a p = some x) :
    (a = 0 ∧ p = 0 ∧ x = ray true v X) ∨ (a = 2 ∧ p = 0 ∧ x = ray false w X) ∨
      (a % 2 = 1 ∧ σ.rayRef (a / 2) p = some x) := by
  rw [RawConstellation.rayRef_disjointUnion] at h
  by_cases ha : a % 2 = 0
  · simp only [ha, ↓reduceIte] at h
    rw [RawConstellation.rayRef_disjointUnion] at h
    by_cases hb : a / 2 % 2 = 0
    · simp only [hb, ↓reduceIte] at h
      obtain ⟨h0, rfl, rfl⟩ := unary_rayRef h
      exact .inl ⟨by omega, rfl, rfl⟩
    · simp only [hb, ↓reduceIte] at h
      obtain ⟨h0, rfl, rfl⟩ := unary_rayRef h
      exact .inr (.inl ⟨by omega, rfl, rfl⟩)
  · simp only [ha, ↓reduceIte] at h
    exact .inr (.inr ⟨by omega, h⟩)

theorem pg_ref0 : ((gen v w).disjointUnion σ).rayRef 0 0 = some (ray true v X) := by
  rw [RawConstellation.rayRef_disjointUnion]; rfl

theorem pg_ref2 : ((gen v w).disjointUnion σ).rayRef 2 0 = some (ray false w X) := by
  rw [RawConstellation.rayRef_disjointUnion]; rfl

theorem pg_refσ (b p : Nat) : ((gen v w).disjointUnion σ).rayRef (2 * b + 1) p = σ.rayRef b p := by
  rw [RawConstellation.rayRef_disjointUnion]
  simp only [show (2 * b + 1) % 2 = 1 by omega, show (2 * b + 1) / 2 = b by omega]
  rfl

theorem pg_occ0 : (((gen v w).disjointUnion σ) 0).isSome := rfl
theorem pg_occ2 : (((gen v w).disjointUnion σ) 2).isSome := rfl

theorem pg_occσ {b : Nat} (h : (σ b).isSome) :
    (((gen v w).disjointUnion σ) (2 * b + 1)).isSome := by
  unfold RawConstellation.disjointUnion
  simp only [show (2 * b + 1) % 2 = 1 by omega, show (2 * b + 1) / 2 = b by omega]
  exact h

variable (hS : ∀ ℓ, S ℓ → ℓ = v ∨ ℓ = w) (hvw : v ≠ w) (hσ : OU S σ)
  (h : OOneAt S (gen v w) σ)
include hS hvw hσ h

/-- **No link inside the test**: a link of `σ` at `v` gives its negative ray a second partner,
the generic `+v(X)`; one at `w`, its positive ray, the generic `−w(X)`. -/
theorem pg_noLink {a b : Nat × Nat} {x y : Term signature} (hx : σ.rayRef a.1 a.2 = some x)
    (hy : σ.rayRef b.1 b.2 = some y) : ¬ Dual selectStable x y := fun hd => by
  have hone := RawConstellation.atMostOnePartner_iff_refs.mp h.1.1.2.1
  have hx' : ((gen v w).disjointUnion σ).rayRef (2 * a.1 + 1) a.2 = some x := by
    rw [pg_refσ]; exact hx
  have hy' : ((gen v w).disjointUnion σ).rayRef (2 * b.1 + 1) b.2 = some y := by
    rw [pg_refσ]; exact hy
  obtain ⟨c, ℓ, t1, t2, hℓ, -, ht1, ht2, rfl, rfl, -⟩ :=
    dual_obj (hσ.2 _ _ _ hx) (hσ.2 _ _ _ hy) hd
  have dv : ∀ {t}, PlainTerm t → Dual selectStable (ray false v t) (ray true v X) := fun ht =>
    (dual_ray_iff ht plainTerm_X).mpr ⟨rfl, rfl, (unif_X _).symm⟩
  have dw : ∀ {t}, PlainTerm t → Dual selectStable (ray true w t) (ray false w X) := fun ht =>
    (dual_ray_iff ht plainTerm_X).mpr ⟨rfl, rfl, (unif_X _).symm⟩
  rcases hS ℓ hℓ with rfl | rfl <;> cases c
  · have := hone (2 * a.1 + 1, a.2) (2 * b.1 + 1, b.2) (0, 0) _ _ _ hx' hy' pg_ref0 hd (dv ht1)
    simp only [Prod.mk.injEq] at this; omega
  · have := hone (2 * b.1 + 1, b.2) (2 * a.1 + 1, a.2) (0, 0) _ _ _ hy' hx' pg_ref0 hd.symm
      (dv ht2)
    simp only [Prod.mk.injEq] at this; omega
  · have := hone (2 * b.1 + 1, b.2) (2 * a.1 + 1, a.2) (2, 0) _ _ _ hy' hx' pg_ref2 hd.symm
      (dw ht2)
    simp only [Prod.mk.injEq] at this; omega
  · have := hone (2 * a.1 + 1, a.2) (2 * b.1 + 1, b.2) (2, 0) _ _ _ hx' hy' pg_ref2 hd (dw ht1)
    simp only [Prod.mk.injEq] at this; omega

/-- **The links of `[+v(X)] ⊎ [−w(X)] ⊎ σ`**: between the generic `+v(X)` and a negative ray of
`σ` at `v`, or the generic `−w(X)` and a positive ray of `σ` at `w`. -/
theorem pg_links {a b : Nat × Nat} {x y : Term signature}
    (hx : ((gen v w).disjointUnion σ).rayRef a.1 a.2 = some x)
    (hy : ((gen v w).disjointUnion σ).rayRef b.1 b.2 = some y) (hd : Dual selectStable x y) :
    (a = (0, 0) ∧ b.1 % 2 = 1 ∧ ∃ t, PlainTerm t ∧ y = ray false v t) ∨
      (b = (0, 0) ∧ a.1 % 2 = 1 ∧ ∃ t, PlainTerm t ∧ x = ray false v t) ∨
      (a = (2, 0) ∧ b.1 % 2 = 1 ∧ ∃ t, PlainTerm t ∧ y = ray true w t) ∨
      (b = (2, 0) ∧ a.1 % 2 = 1 ∧ ∃ t, PlainTerm t ∧ x = ray true w t) := by
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  have obj : ∀ {c p z}, σ.rayRef c p = some z → (∃ (e : Bool) (ℓ : StableSite) (t : Term signature),
      (ℓ = v ∨ ℓ = w) ∧ PlainTerm t ∧ z = ray e ℓ t) ∨ PlainTerm z := fun hz => by
    rcases hσ.2 _ _ _ hz with ⟨e, ℓ, t, hℓ, ht, rfl⟩ | hp
    · exact .inl ⟨e, ℓ, t, hS ℓ hℓ, ht, rfl⟩
    · exact .inr hp
  rcases pg_ref hx with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨ha, hx⟩ <;>
    rcases pg_ref hy with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨hb, hy⟩
  · exact absurd ((dual_ray_iff plainTerm_X plainTerm_X).mp hd).1 (by decide)
  · exact absurd ((dual_ray_iff plainTerm_X plainTerm_X).mp hd).2.1 hvw
  · rcases obj hy with ⟨e, ℓ, t, -, ht, rfl⟩ | hp
    · obtain ⟨he, rfl, -⟩ := (dual_ray_iff plainTerm_X ht).mp hd
      cases e
      · exact .inl ⟨rfl, hb, t, ht, rfl⟩
      · exact absurd he (by decide)
    · exact absurd hd (not_dual_plain_right hp)
  · exact absurd ((dual_ray_iff plainTerm_X plainTerm_X).mp hd).2.1 (Ne.symm hvw)
  · exact absurd ((dual_ray_iff plainTerm_X plainTerm_X).mp hd).1 (by decide)
  · rcases obj hy with ⟨e, ℓ, t, -, ht, rfl⟩ | hp
    · obtain ⟨he, rfl, -⟩ := (dual_ray_iff plainTerm_X ht).mp hd
      cases e
      · exact absurd he (by decide)
      · exact .inr (.inr (.inl ⟨rfl, hb, t, ht, rfl⟩))
    · exact absurd hd (not_dual_plain_right hp)
  · rcases obj hx with ⟨e, ℓ, t, -, ht, rfl⟩ | hp
    · obtain ⟨he, rfl, -⟩ := (dual_ray_iff ht plainTerm_X).mp hd
      cases e
      · exact .inr (.inl ⟨rfl, ha, t, ht, rfl⟩)
      · exact absurd he (by decide)
    · exact absurd hd (not_dual_plain_left hp)
  · rcases obj hx with ⟨e, ℓ, t, -, ht, rfl⟩ | hp
    · obtain ⟨he, rfl, -⟩ := (dual_ray_iff ht plainTerm_X).mp hd
      cases e
      · exact absurd he (by decide)
      · exact .inr (.inr (.inr ⟨rfl, ha, t, ht, rfl⟩))
    · exact absurd hd (not_dual_plain_left hp)
  · exact absurd hd (pg_noLink hS hvw hσ h (a := (a1 / 2, a2)) (b := (b1 / 2, b2)) hx hy)

end OneStar

section OneStarClass

variable {v w : StableSite} {S : StableSite → Prop} {σ : RawConstellation signature}

theorem plain_of_obj {L : StableSite → Prop} {b : Bool} {ℓ : StableSite} {t : Term signature}
    (h : ObjAt L (ray b ℓ t)) : PlainTerm t := by
  rcases h with ⟨b', ℓ', t', -, ht', he⟩ | hp
  · rw [(ray_inj he).2.2]; exact ht'
  · exact absurd hp ray_not_plain

/-- The payload of a ray `±ℓ(t)` of `σ` with the given sign and site, if there is one. -/
noncomputable def pay (σ : RawConstellation signature) (b : Bool) (ℓ : StableSite) :
    Term signature := by
  classical
  exact if h : ∃ a p t, σ.rayRef a p = some (ray b ℓ t) then h.choose_spec.choose_spec.choose
    else X

/-- **`σ` has a ray of sign `b` at `ℓ` in its star `a`.** -/
def Has (σ : RawConstellation signature) (b : Bool) (ℓ : StableSite) (a : Nat) : Prop :=
  ∃ p t, σ.rayRef a p = some (ray b ℓ t)

variable (hS : ∀ ℓ, S ℓ → ℓ = v ∨ ℓ = w) (hvw : v ≠ w) (hσ : OU S σ)
  (h : OOneAt S (gen v w) σ)
include hS hvw hσ h

/-- **The partner of a generic ray is unique**: two negative rays of `σ` at `v`, or two positive
ones at `w`, are one ray. -/
theorem pg_unique {b : Bool} {ℓ : StableSite} (hb : (b = false ∧ ℓ = v) ∨ (b = true ∧ ℓ = w))
    {a p a' p' : Nat} {t t' : Term signature} (ht : σ.rayRef a p = some (ray b ℓ t))
    (ht' : σ.rayRef a' p' = some (ray b ℓ t')) : a = a' ∧ p = p' ∧ t = t' := by
  have hone := RawConstellation.atMostOnePartner_iff_refs.mp h.1.1.2.1
  have hx : ((gen v w).disjointUnion σ).rayRef (2 * a + 1) p = some (ray b ℓ t) := by
    rw [pg_refσ]; exact ht
  have hx' : ((gen v w).disjointUnion σ).rayRef (2 * a' + 1) p' = some (ray b ℓ t') := by
    rw [pg_refσ]; exact ht'
  have pt := plain_of_obj (hσ.2 _ _ _ ht)
  have pt' := plain_of_obj (hσ.2 _ _ _ ht')
  have e : (2 * a + 1, p) = (2 * a' + 1, p') := by
    rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hone (0, 0) _ _ _ _ _ pg_ref0 hx hx'
        ((dual_ray_iff plainTerm_X pt).mpr ⟨rfl, rfl, unif_X _⟩)
        ((dual_ray_iff plainTerm_X pt').mpr ⟨rfl, rfl, unif_X _⟩)
    · exact hone (2, 0) _ _ _ _ _ pg_ref2 hx hx'
        ((dual_ray_iff plainTerm_X pt).mpr ⟨rfl, rfl, unif_X _⟩)
        ((dual_ray_iff plainTerm_X pt').mpr ⟨rfl, rfl, unif_X _⟩)
  simp only [Prod.mk.injEq] at e
  obtain ⟨e1, rfl⟩ := e
  obtain rfl : a = a' := by omega
  exact ⟨rfl, rfl, (ray_inj (Option.some.inj (ht.symm.trans ht'))).2.2⟩

theorem pay_spec {b : Bool} {ℓ : StableSite} (hb : (b = false ∧ ℓ = v) ∨ (b = true ∧ ℓ = w))
    {a p : Nat} {t : Term signature} (ht : σ.rayRef a p = some (ray b ℓ t)) : pay σ b ℓ = t := by
  unfold pay
  split
  · next hex => exact (pg_unique hS hvw hσ h hb hex.choose_spec.choose_spec.choose_spec ht).2.2
  · next hn => exact absurd ⟨a, p, t, ht⟩ hn

/-- **The links are solved by one substitution per star**: the generic `X` takes the payload of
its partner, `σ`'s stars keep theirs. -/
theorem pg_solved : LinksSolvedByS ((gen v w).disjointUnion σ) selectStable
    (fun n => if n = 0 then fun _ => pay σ false v else if n = 2 then fun _ => pay σ true w
      else Term.var) := by
  intro i j q q' hd
  have toσ : ∀ {j : Nat} (q' : IndexedRay ((gen v w).disjointUnion σ) j), j % 2 = 1 →
      σ.rayRef (j / 2) q'.index.val = some q'.value := fun {j} q' hj => by
    rw [← pg_refσ (v := v) (w := w), show 2 * (j / 2) + 1 = j by omega]; exact q'.rayRef_eq
  rcases pg_links hS hvw hσ h (a := (i, q.index.val)) (b := (j, q'.index.val)) q.rayRef_eq
      q'.rayRef_eq hd with
    ⟨ha, hb, t, ht, hy⟩ | ⟨hb, ha, t, ht, hx⟩ | ⟨ha, hb, t, ht, hy⟩ | ⟨hb, ha, t, ht, hx⟩
  · rw [val_of q ha pg_ref0, hy, subst_underlying_ray _ _ _ plainTerm_X,
      subst_underlying_ray _ _ _ ht]
    obtain ⟨rfl, -⟩ := Prod.mk.inj ha
    simp only [show j ≠ 0 by omega, show j ≠ 2 by omega, ↓reduceIte, subst_var_self]
    rw [pay_spec hS hvw hσ h (.inl ⟨rfl, rfl⟩) ((toσ q' hb).trans (congrArg some hy))]
    rfl
  · rw [val_of q' hb pg_ref0, hx, subst_underlying_ray _ _ _ plainTerm_X,
      subst_underlying_ray _ _ _ ht]
    obtain ⟨rfl, -⟩ := Prod.mk.inj hb
    simp only [show i ≠ 0 by omega, show i ≠ 2 by omega, ↓reduceIte, subst_var_self]
    rw [pay_spec hS hvw hσ h (.inl ⟨rfl, rfl⟩) ((toσ q ha).trans (congrArg some hx))]
    rfl
  · rw [val_of q ha pg_ref2, hy, subst_underlying_ray _ _ _ plainTerm_X,
      subst_underlying_ray _ _ _ ht]
    obtain ⟨rfl, -⟩ := Prod.mk.inj ha
    simp only [show j ≠ 0 by omega, show j ≠ 2 by omega, show (2 : Nat) ≠ 0 by omega, ↓reduceIte,
      subst_var_self]
    rw [pay_spec hS hvw hσ h (.inr ⟨rfl, rfl⟩) ((toσ q' hb).trans (congrArg some hy))]
    rfl
  · rw [val_of q' hb pg_ref2, hx, subst_underlying_ray _ _ _ plainTerm_X,
      subst_underlying_ray _ _ _ ht]
    obtain ⟨rfl, -⟩ := Prod.mk.inj hb
    simp only [show i ≠ 0 by omega, show i ≠ 2 by omega, show (2 : Nat) ≠ 0 by omega, ↓reduceIte,
      subst_var_self]
    rw [pay_spec hS hvw hσ h (.inr ⟨rfl, rfl⟩) ((toσ q ha).trans (congrArg some hx))]
    rfl

/-- **The links between stars.** -/
theorem pg_linked {i j : Nat} (hl : ((gen v w).disjointUnion σ).Linked selectStable i j) :
    (i = 0 ∧ j % 2 = 1 ∧ Has σ false v (j / 2)) ∨ (j = 0 ∧ i % 2 = 1 ∧ Has σ false v (i / 2)) ∨
      (i = 2 ∧ j % 2 = 1 ∧ Has σ true w (j / 2)) ∨ (j = 2 ∧ i % 2 = 1 ∧ Has σ true w (i / 2)) := by
  obtain ⟨q, q', hd⟩ := hl
  have toσ : ∀ {j : Nat} (q' : IndexedRay ((gen v w).disjointUnion σ) j), j % 2 = 1 →
      σ.rayRef (j / 2) q'.index.val = some q'.value := fun {j} q' hj => by
    rw [← pg_refσ (v := v) (w := w), show 2 * (j / 2) + 1 = j by omega]; exact q'.rayRef_eq
  rcases pg_links hS hvw hσ h (a := (i, q.index.val)) (b := (j, q'.index.val)) q.rayRef_eq
      q'.rayRef_eq hd with
    ⟨ha, hb, t, -, hy⟩ | ⟨hb, ha, t, -, hx⟩ | ⟨ha, hb, t, -, hy⟩ | ⟨hb, ha, t, -, hx⟩
  · exact .inl ⟨(Prod.mk.inj ha).1, hb, _, t, (toσ q' hb).trans (congrArg some hy)⟩
  · exact .inr (.inl ⟨(Prod.mk.inj hb).1, ha, _, t, (toσ q ha).trans (congrArg some hx)⟩)
  · exact .inr (.inr (.inl ⟨(Prod.mk.inj ha).1, hb, _, t, (toσ q' hb).trans (congrArg some hy)⟩))
  · exact .inr (.inr (.inr ⟨(Prod.mk.inj hb).1, ha, _, t, (toσ q ha).trans (congrArg some hx)⟩))

/-- **Every test at the formula's sites is one star with no link inside**, so it has one class
alone. The generic member reaches `σ` only through its two rays, each with one partner; one class
makes everything reachable from `+v(X)`, which forces one star holding both partners. -/
theorem test_one_star : σ.SingleClass selectStable := by
  obtain ⟨⟨⟨N, hN⟩, hone, -⟩, -⟩ := h.1
  have hκ : LinksSolvedByS ((gen v w).disjointUnion σ) selectStable _ :=
    fun q q' hd => pg_solved hS hvw hσ h q q' hd
  have hsc := h.2
  have hac := acyclic_of_singleClassS hN hone hκ hsc
  have reach := ((singleClass_iffS hN hone hκ hac).mp hsc).2
  have uniqV : ∀ {a a'}, Has σ false v a → Has σ false v a' → a = a' :=
    fun ⟨_, _, ha⟩ ⟨_, _, ha'⟩ => (pg_unique hS hvw hσ h (.inl ⟨rfl, rfl⟩) ha ha').1
  have uniqW : ∀ {a a'}, Has σ true w a → Has σ true w a' → a = a' :=
    fun ⟨_, _, ha⟩ ⟨_, _, ha'⟩ => (pg_unique hS hvw hσ h (.inr ⟨rfl, rfl⟩) ha ha').1
  -- what `+v(X)` reaches
  let J : Nat → Prop := fun n => n = 0 ∨ (n % 2 = 1 ∧ Has σ false v (n / 2)) ∨
    (n = 2 ∧ ∃ a, Has σ false v a ∧ Has σ true w a)
  have closed : ∀ {n}, ((gen v w).disjointUnion σ).LinkReach selectStable 0 n → J n := by
    intro n hr
    induction hr with
    | refl => exact .inl rfl
    | @tail j m _ hl ih =>
        rcases ih with rfl | ⟨hj, hv⟩ | ⟨rfl, a, hva, hwa⟩ <;>
          rcases pg_linked hS hvw hσ h hl with
            ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
        all_goals first
          | omega
          | exact .inl h1
          | exact .inr (.inl ⟨h2, h3⟩)
          | exact .inr (.inr ⟨h1, _, hv, h3⟩)
          | exact .inr (.inl ⟨h2, by rw [uniqW h3 hwa]; exact hva⟩)
  obtain ⟨a, hva, -⟩ : ∃ a, Has σ false v a ∧ Has σ true w a := by
    have r2 : ((gen v w).disjointUnion σ).LinkReach selectStable 0 2 :=
      reach ⟨0, pg_occ0⟩ ⟨2, pg_occ2⟩
    rcases closed r2 with h0 | ⟨h0, -⟩ | ⟨-, ha⟩
    · omega
    · omega
    · exact ha
  have only : ∀ b, (σ b).isSome → b = a := fun b hb => by
    have rb : ((gen v w).disjointUnion σ).LinkReach selectStable 0 (2 * b + 1) :=
      reach ⟨0, pg_occ0⟩ ⟨2 * b + 1, pg_occσ hb⟩
    rcases closed rb with h0 | ⟨-, hv⟩ | ⟨h0, -⟩
    · omega
    · rw [show (2 * b + 1) / 2 = b by omega] at hv
      exact uniqV hv hva
    · omega
  obtain ⟨p, t, hpt⟩ := hva
  obtain ⟨⟨M, hM⟩, -, -⟩ := hσ.1
  exact ((noLinks_facts hM fun a b x y hx hy => pg_noLink hS hvw hσ h hx hy).2).mpr
    ⟨⟨⟨a, occ_of_rayRef hpt⟩⟩, fun o o' => (only _ o.2).trans (only _ o'.2).symm⟩

end OneStarClass

/-! ## E. Closure at a formula's sites does not extend -/

section Extend

/-- **Closure at `S = {v, w}` does not extend to `L ⊇ S ∪ {k}`**: for `A ∋ [+v(X)]` whose
members are sides at `v` with a star and a special `+v` ray, and `B ∋ [−w(X)]` whose members are
sides at `w` with special `−w` ray, `∅` is in the closure of `A ⊙ B` at `S` and not in its closure
at `L`. -/
theorem closure_not_extend {S L : StableSite → Prop} {v w k : StableSite}
    (hS : ∀ ℓ, S ℓ ↔ ℓ = v ∨ ℓ = w) (hvw : v ≠ w) (hk : ¬ S k) (hSL : ∀ ℓ, S ℓ → L ℓ)
    (hLk : L k) {A B : PreBehaviour signature} (hA₀ : A (one true v X)) (hB₀ : B (one false w X))
    (hA : ∀ m, A m → OU (· = v) m ∧ ∃ s r, Side m v true s r ∧ (m r.1).isSome)
    (hB : ∀ n, B n → OU (· = w) n ∧ ∃ t r, Side n w false t r) :
    oneg S (oneg S (A.pretensor B)) (emptyConstellation signature) ∧
      ¬ oneg L (oneg L (A.pretensor B)) (emptyConstellation signature) := by
  refine ⟨⟨empty_OU S, fun σ hσ => ?_⟩, empty_not_closure hA hB hvw
    (fun e => hk ((hS k).mpr (.inl e.symm))) (fun e => hk ((hS k).mpr (.inr e.symm)))
    fun ℓ hℓ => hℓ.elim (fun e => hSL ℓ ((hS ℓ).mpr (.inl e)))
      fun hℓ => hℓ.elim (fun e => hSL ℓ ((hS ℓ).mpr (.inr e))) fun e => e ▸ hLk⟩
  have hsing := test_one_star (fun ℓ hℓ => (hS ℓ).mp hℓ) hvw hσ.1
    (hσ.2 _ ⟨_, _, hA₀, hB₀, rfl⟩)
  exact ⟨hσ.1.of_equiv (fun _ h => h) (RawConstellation.disjointUnion_empty_right σ).symm,
    RawConstellation.SingleClass.of_presentationEquiv
      (RawConstellation.disjointUnion_empty_right σ).symm hsing⟩

end Extend

/-! ## F. The formula behaviours -/

section Formulas

theorem sites_nonempty : ∀ (C : Formula) (w : SequentVertex), ∃ ℓ, formulaSites C w ℓ
  | .atom _, w => ⟨.address w, rfl⟩
  | .negAtom _, w => ⟨.address w, rfl⟩
  | .tensor a _, w => let ⟨ℓ, h⟩ := sites_nonempty a (child w .left); ⟨ℓ, .inl h⟩
  | .par a _, w => let ⟨ℓ, h⟩ := sites_nonempty a (child w .left); ⟨ℓ, .inl h⟩

/-- **Formulas at distinct roots have apart sites.** -/
theorem roots_apart (C D : Formula) {a b : Nat} (hab : a ≠ b) :
    Apart (formulaSites C (a, [])) (formulaSites D (b, [])) := fun ℓ h₁ h₂ => by
  obtain ⟨ρ, rfl⟩ := formulaSites_below C (a, []) h₁
  obtain ⟨ρ', e⟩ := formulaSites_below D (b, []) h₂
  exact hab (Prod.mk.inj (StableSite.address.inj e)).1

theorem child_address_ne (w : SequentVertex) (b : Branch) :
    StableSite.address (child w b) ≠ .address w := fun e => by
  have := congrArg (fun x : SequentVertex => x.2.length) (StableSite.address.inj e)
  simp [child] at this

/-- **A union of members of `𝒰ᵒ` at apart sites is in `𝒰ᵒ` at the union.** -/
theorem OU_union {L₁ L₂ : StableSite → Prop} (hap : Apart L₁ L₂) {Φ Ψ : RawConstellation signature}
    (hΦ : OU L₁ Φ) (hΨ : OU L₂ Ψ) : OU (sitesUnion L₁ L₂) (Φ.disjointUnion Ψ) := by
  have across : Φ.NoLinkAcross Ψ selectStable := fun r s => by
    have h1 := hΦ.2 _ _ _ r.rayRef_eq
    have h2 := hΨ.2 _ _ _ s.rayRef_eq
    exact ⟨fun hd => by
      obtain ⟨-, ℓ, -, -, hℓ, hℓ', -⟩ := dual_obj h1 h2 hd
      exact hap ℓ hℓ hℓ', fun hd => by
      obtain ⟨-, ℓ, -, -, hℓ, hℓ', -⟩ := dual_obj h2 h1 hd
      exact hap ℓ hℓ' hℓ⟩
  refine ⟨(baseUniverse_linearConstellations selectStable).disjointUnion across hΦ.1 hΨ.1,
    fun n p x hx => ?_⟩
  rw [RawConstellation.rayRef_disjointUnion] at hx
  by_cases hn : n % 2 = 0
  · simp only [hn, ↓reduceIte] at hx
    exact (hΦ.2 _ _ _ hx).mono fun _ h => .inl h
  · simp only [hn, ↓reduceIte] at hx
    exact (hΨ.2 _ _ _ hx).mono fun _ h => .inr h

/-- **`⟦Xᵢ ⊗ Xⱼ^⊥⟧` changes when its closure is taken at a larger location.** At its own sites
`S = {w·l, w·r}` it contains `∅`; the closure of its pre-tensor `⟦Xᵢ⟧ ⊙ ⟦Xⱼ^⊥⟧` at `S` and one
more site `k` does not. -/
theorem tensor_closure_not_local (i j : Nat) (w₀ : SequentVertex) {k : StableSite}
    (hk : ¬ formulaSites (.tensor (.atom i) (.negAtom j)) w₀ k) :
    ointerp (.tensor (.atom i) (.negAtom j)) w₀ (emptyConstellation signature) ∧
      ¬ oneg (fun ℓ => formulaSites (.tensor (.atom i) (.negAtom j)) w₀ ℓ ∨ ℓ = k)
          (oneg (fun ℓ => formulaSites (.tensor (.atom i) (.negAtom j)) w₀ ℓ ∨ ℓ = k)
            ((ointerp (.atom i) (child w₀ .left)).pretensor
              (ointerp (.negAtom j) (child w₀ .right))))
        (emptyConstellation signature) :=
  closure_not_extend (S := formulaSites (.tensor (.atom i) (.negAtom j)) w₀)
    (L := fun ℓ => formulaSites (.tensor (.atom i) (.negAtom j)) w₀ ℓ ∨ ℓ = k)
    (v := .address (child w₀ .left)) (w := .address (child w₀ .right))
    (A := ointerp (.atom i) (child w₀ .left)) (B := ointerp (.negAtom j) (child w₀ .right))
    (fun _ => Iff.rfl) (formulaSites_apart (.atom i) (.negAtom j) w₀ _ rfl) hk
    (fun _ h => .inl h) (.inr rfl) (gens_memO _ (.inl rfl)) (negS_testO plainTerm_X (unif_X _))
    (fun _ hm => let ⟨s, r, hS, hne, _⟩ := member_sideΩ hm; ⟨hm.1, s, r, hS, hne⟩)
    (fun _ hn => let ⟨t, r, hS, _⟩ := test_side hn; ⟨hn.1, t, r, hS⟩)

/-- **The same with `k` the tensor's own address**, a site of no leaf. -/
theorem tensor_closure_not_local_here (i j : Nat) (w₀ : SequentVertex) :
    ointerp (.tensor (.atom i) (.negAtom j)) w₀ (emptyConstellation signature) ∧
      ¬ oneg (fun ℓ => formulaSites (.tensor (.atom i) (.negAtom j)) w₀ ℓ ∨ ℓ = .address w₀)
          (oneg (fun ℓ => formulaSites (.tensor (.atom i) (.negAtom j)) w₀ ℓ ∨ ℓ = .address w₀)
            ((ointerp (.atom i) (child w₀ .left)).pretensor
              (ointerp (.negAtom j) (child w₀ .right))))
        (emptyConstellation signature) :=
  tensor_closure_not_local i j w₀ fun h =>
    h.elim (fun e => child_address_ne w₀ .left e.symm) (fun e => child_address_ne w₀ .right e.symm)

/-- **The library's `hBC` fails for (V0)'s sequent par**: for every sequent `⊢ C₁, Xᵢ^⊥, Xⱼ` at its
root placement, `∅` is in the closure of `T₂ ⊙ T₃` (the tests of `Xᵢ^⊥` and `Xⱼ`) at their sites,
which is the tests of `⟦Xᵢ^⊥⟧ ⅋ ⟦Xⱼ⟧`, and not in its closure at the sequent's sites. -/
theorem hBC_fails (C₁ : Formula) (i j : Nat) :
    oneg (sitesUnion (formulaSites (.negAtom i) (1, [])) (formulaSites (.atom j) (2, [])))
        (oneg (sitesUnion (formulaSites (.negAtom i) (1, [])) (formulaSites (.atom j) (2, [])))
          ((oitests (.negAtom i) (1, [])).pretensor (oitests (.atom j) (2, []))))
        (emptyConstellation signature) ∧
      ¬ oneg (placedSites (rootPlacement [C₁, .negAtom i, .atom j] 0))
          (oneg (placedSites (rootPlacement [C₁, .negAtom i, .atom j] 0))
            ((oitests (.negAtom i) (1, [])).pretensor (oitests (.atom j) (2, []))))
        (emptyConstellation signature) := by
  obtain ⟨k, hk⟩ := sites_nonempty C₁ (0, [])
  have hnk : ¬ (k = .address (1, []) ∨ k = .address (2, [])) := fun h =>
    h.elim (fun e => roots_apart C₁ (.negAtom i) (by decide) k hk e)
      (fun e => roots_apart C₁ (.atom j) (by decide) k hk e)
  exact closure_not_extend
    (S := sitesUnion (formulaSites (.negAtom i) (1, [])) (formulaSites (.atom j) (2, [])))
    (L := placedSites (rootPlacement [C₁, .negAtom i, .atom j] 0))
    (v := .address (1, [])) (w := .address (2, [])) (k := k)
    (A := oitests (.negAtom i) (1, [])) (B := oitests (.atom j) (2, []))
    (fun _ => Iff.rfl) (by decide) hnk
    (fun ℓ h => h.elim (fun h => ⟨(.negAtom i, (1, [])), by simp [rootPlacement], h⟩)
      (fun h => ⟨(.atom j, (2, [])), by simp [rootPlacement], h⟩))
    ⟨(C₁, (0, [])), by simp [rootPlacement], hk⟩
    (PreBehaviour.subset_biorthogonalIn (fun _ _ => OOneAt.symm) (fun _ h => h.1) _
      (gens_memO _ (.inl rfl)))
    (negS_testO plainTerm_X (unif_X _))
    (fun _ hm => let ⟨s, r, hS, hne, _⟩ := member_side hm; ⟨hm.1, s, r, hS, hne⟩)
    (fun _ hn => let ⟨t, r, hS, _⟩ := test_side hn; ⟨hn.1, t, r, hS⟩)

/-- **Foreign sites eliminable for (V0)'s pole**: the one-class, `𝒰ᵒ` form of the library's
`SitesEliminable`. Every member `τ` of `𝒰ᵒ_L` has a member `σ` of `𝒰ᵒ_M` that every member of
`𝒰ᵒ_M` meets as it meets `τ`. -/
def OSitesEliminable (M L : StableSite → Prop) : Prop :=
  ∀ τ, OU L τ → ∃ σ, OU M σ ∧ ∀ Φ, OU M Φ → (OOneAt L Φ τ ↔ OOneAt M Φ σ)

/-- **It would extend closures**, as the library's `biorthogonalIn_extend`. -/
theorem extend_of_eliminable {M L : StableSite → Prop} (hE : OSitesEliminable M L)
    (hML : ∀ ℓ, M ℓ → L ℓ) {X : PreBehaviour signature} (hX : ∀ Φ, X Φ → OU M Φ)
    {Φ : RawConstellation signature} (h : oneg M (oneg M X) Φ) : oneg L (oneg L X) Φ := by
  refine ⟨h.1.of_equiv hML (RawConstellation.PresentationEquiv.refl Φ), fun τ hτ => ?_⟩
  obtain ⟨σ, hσ, hiff⟩ := hE τ hτ.1
  have hσX : oneg M X σ := ⟨hσ, fun x hx => (hiff x (hX x hx)).mp (hτ.2 x hx)⟩
  exact ((hiff Φ h.1).mpr (h.2 σ hσX).symm).symm

/-- **So foreign sites are not eliminable in `𝒰ᵒ`**: not from a tensor's sites and its own
address to its sites. -/
theorem not_eliminable (i j : Nat) (w₀ : SequentVertex) :
    ¬ OSitesEliminable (formulaSites (.tensor (.atom i) (.negAtom j)) w₀)
      (fun ℓ => formulaSites (.tensor (.atom i) (.negAtom j)) w₀ ℓ ∨ ℓ = .address w₀) :=
  fun hE => (tensor_closure_not_local_here i j w₀).2
    (extend_of_eliminable hE (fun _ h => .inl h)
      (fun _ ⟨_, _, hm, hn, e⟩ => e ▸ OU_union (formulaSites_apart (.atom i) (.negAtom j) w₀)
        hm.1 hn.1)
      (tensor_closure_not_local_here i j w₀).1)

/-- **Closure extension fails in `𝒰ᵒ`**: the one-class companion of the library's
`biorthogonalIn_extend_oneAt` (for (c)) is false for (V0). -/
theorem closure_extension_fails :
    ¬ ∀ (M L : StableSite → Prop) (X : PreBehaviour signature), (∀ ℓ, M ℓ → L ℓ) →
      (∀ Φ, X Φ → OU M Φ) → ∀ Φ, oneg M (oneg M X) Φ → oneg L (oneg L X) Φ := fun H =>
  (tensor_closure_not_local_here 0 0 (0, [])).2
    (H _ _ _ (fun _ h => .inl h)
      (fun _ ⟨_, _, hm, hn, e⟩ => e ▸ OU_union (formulaSites_apart (.atom 0) (.negAtom 0) (0, []))
        hm.1 hn.1)
      _ (tensor_closure_not_local_here 0 0 (0, [])).1)

end Formulas

/-! ## G. What holds: the iterated local par lies in `osequent` -/

section Positive

/-- **(V0)'s local par** on behaviours at `L₁` and `L₂`: `ointerp`'s ⅋ clause, each operand negated
at its own sites, the rest at `L₁ ∪ L₂`. -/
def opar (L₁ L₂ : StableSite → Prop) (P Q : PreBehaviour signature) : PreBehaviour signature :=
  oneg (sitesUnion L₁ L₂) (oitensor L₁ L₂ (oneg L₁ P) (oneg L₂ Q))

theorem ointerp_par (a b : Formula) (w : SequentVertex) :
    ointerp (.par a b) w = opar (formulaSites a (child w .left)) (formulaSites b (child w .right))
      (ointerp a (child w .left)) (ointerp b (child w .right)) := rfl

variable (C₁ C₂ C₃ : Formula)

/-- **The right-nested par lies in `osequent`**: `⟦C₁⟧ ⅋ (⟦C₂⟧ ⅋ ⟦C₃⟧) ⊆ ⟦⊢ C₁, C₂, C₃⟧ᵒ`. Each
inner closure holds its pre-tensor, so the right-nested tests hold `T₁ ⊙ T₂ ⊙ T₃`. -/
theorem right_subset_osequent :
    ∀ Φ, opar (formulaSites C₁ (0, []))
        (sitesUnion (formulaSites C₂ (1, [])) (formulaSites C₃ (2, []))) (ointerp C₁ (0, []))
        (opar (formulaSites C₂ (1, [])) (formulaSites C₃ (2, [])) (ointerp C₂ (1, []))
          (ointerp C₃ (2, []))) Φ →
      osequent [C₁, C₂, C₃] Φ := by
  intro Φ hΦ
  have a12 := roots_apart C₁ C₂ (a := 0) (b := 1) (by decide)
  have a13 := roots_apart C₁ C₃ (a := 0) (b := 2) (by decide)
  have a23 := roots_apart C₂ C₃ (a := 1) (b := 2) (by decide)
  have hsites : ∀ ℓ, sitesUnion (formulaSites C₁ (0, []))
      (sitesUnion (formulaSites C₂ (1, [])) (formulaSites C₃ (2, []))) ℓ →
      placedSites (rootPlacement [C₁, C₂, C₃] 0) ℓ := fun ℓ h =>
    h.elim (fun h => ⟨(C₁, (0, [])), by simp [rootPlacement], h⟩) fun h =>
      h.elim (fun h => ⟨(C₂, (1, [])), by simp [rootPlacement], h⟩)
        fun h => ⟨(C₃, (2, [])), by simp [rootPlacement], h⟩
  refine ⟨hΦ.1.of_equiv hsites (RawConstellation.PresentationEquiv.refl Φ), ?_⟩
  rintro _ ⟨t₁, _, h₁, ⟨t₂, _, h₂, ⟨t₃, _, h₃, rfl, rfl⟩, rfl⟩, rfl⟩
  have h23 := OU_union a23 h₂.1 h₃.1
  have hin : oneg (sitesUnion (formulaSites C₂ (1, [])) (formulaSites C₃ (2, [])))
      (opar (formulaSites C₂ (1, [])) (formulaSites C₃ (2, [])) (ointerp C₂ (1, []))
        (ointerp C₃ (2, []))) (t₂.disjointUnion t₃) :=
    mem_biorthO h23 (mem_biorthO (A := (oitests C₂ (1, [])).pretensor (oitests C₃ (2, []))) h23
      ⟨t₂, t₃, h₂, h₃, rfl⟩)
  have h123 := OU_union (fun ℓ h₁' h => h.elim (a12 ℓ h₁') (a13 ℓ h₁')) h₁.1 h23
  exact (hΦ.2 _ (mem_biorthO h123 ⟨t₁, _, h₁, hin, rfl⟩)).of_equiv
    (((RawConstellation.PresentationEquiv.refl t₁).disjointUnion
      ((RawConstellation.PresentationEquiv.refl t₂).disjointUnion
        (RawConstellation.disjointUnion_empty_right t₃).symm)).disjointUnion
      (RawConstellation.PresentationEquiv.refl Φ)) hsites

/-- **The left-nested par lies in `osequent`**: `(⟦C₁⟧ ⅋ ⟦C₂⟧) ⅋ ⟦C₃⟧ ⊆ ⟦⊢ C₁, C₂, C₃⟧ᵒ`. -/
theorem left_subset_osequent :
    ∀ Φ, opar (sitesUnion (formulaSites C₁ (0, [])) (formulaSites C₂ (1, [])))
        (formulaSites C₃ (2, []))
        (opar (formulaSites C₁ (0, [])) (formulaSites C₂ (1, [])) (ointerp C₁ (0, []))
          (ointerp C₂ (1, [])))
        (ointerp C₃ (2, [])) Φ →
      osequent [C₁, C₂, C₃] Φ := by
  intro Φ hΦ
  have a12 := roots_apart C₁ C₂ (a := 0) (b := 1) (by decide)
  have a13 := roots_apart C₁ C₃ (a := 0) (b := 2) (by decide)
  have a23 := roots_apart C₂ C₃ (a := 1) (b := 2) (by decide)
  have hsites : ∀ ℓ, sitesUnion (sitesUnion (formulaSites C₁ (0, [])) (formulaSites C₂ (1, [])))
      (formulaSites C₃ (2, [])) ℓ → placedSites (rootPlacement [C₁, C₂, C₃] 0) ℓ := fun ℓ h =>
    h.elim (fun h => h.elim (fun h => ⟨(C₁, (0, [])), by simp [rootPlacement], h⟩)
        fun h => ⟨(C₂, (1, [])), by simp [rootPlacement], h⟩)
      fun h => ⟨(C₃, (2, [])), by simp [rootPlacement], h⟩
  refine ⟨hΦ.1.of_equiv hsites (RawConstellation.PresentationEquiv.refl Φ), ?_⟩
  rintro _ ⟨t₁, _, h₁, ⟨t₂, _, h₂, ⟨t₃, _, h₃, rfl, rfl⟩, rfl⟩, rfl⟩
  have h12 := OU_union a12 h₁.1 h₂.1
  have hin : oneg (sitesUnion (formulaSites C₁ (0, [])) (formulaSites C₂ (1, [])))
      (opar (formulaSites C₁ (0, [])) (formulaSites C₂ (1, [])) (ointerp C₁ (0, []))
        (ointerp C₂ (1, []))) (t₁.disjointUnion t₂) :=
    mem_biorthO h12 (mem_biorthO (A := (oitests C₁ (0, [])).pretensor (oitests C₂ (1, []))) h12
      ⟨t₁, t₂, h₁, h₂, rfl⟩)
  have h123 := OU_union (fun ℓ h h₃' => h.elim (fun h₁' => a13 ℓ h₁' h₃') fun h₂' => a23 ℓ h₂' h₃')
    h12 h₃.1
  exact (hΦ.2 _ (mem_biorthO h123 ⟨_, t₃, hin, h₃, rfl⟩)).of_equiv
    (((RawConstellation.disjointUnion_assoc t₁ t₂ t₃).trans
      ((RawConstellation.PresentationEquiv.refl t₁).disjointUnion
        ((RawConstellation.PresentationEquiv.refl t₂).disjointUnion
          (RawConstellation.disjointUnion_empty_right t₃).symm))).disjointUnion
      (RawConstellation.PresentationEquiv.refl Φ)) hsites

/-- **For two conclusions `osequent` is the local par**: `⟦⊢ C₁, C₂⟧ᵒ = ⟦C₁⟧ ⅋ ⟦C₂⟧`, by
`A^⊥⊥⊥ = A^⊥` in `𝒰ᵒ` (`PreBehaviour.triorthogonalIn`). -/
theorem osequent_two :
    osequent [C₁, C₂] = opar (formulaSites C₁ (0, [])) (formulaSites C₂ (1, []))
      (ointerp C₁ (0, [])) (ointerp C₂ (1, [])) := by
  have a12 := roots_apart C₁ C₂ (a := 0) (b := 1) (by decide)
  have hY : ∀ Φ, ((oitests C₁ (0, [])).pretensor (oitests C₂ (1, []))) Φ →
      OU (sitesUnion (formulaSites C₁ (0, [])) (formulaSites C₂ (1, []))) Φ :=
    fun _ ⟨_, _, h₁, h₂, e⟩ => e ▸ OU_union a12 h₁.1 h₂.1
  have tri : opar (formulaSites C₁ (0, [])) (formulaSites C₂ (1, [])) (ointerp C₁ (0, []))
      (ointerp C₂ (1, [])) = oneg (sitesUnion (formulaSites C₁ (0, [])) (formulaSites C₂ (1, [])))
        ((oitests C₁ (0, [])).pretensor (oitests C₂ (1, []))) :=
    PreBehaviour.triorthogonalIn (fun _ _ => OOneAt.symm) hY
  have hsites : ∀ ℓ, placedSites (rootPlacement [C₁, C₂] 0) ℓ ↔
      sitesUnion (formulaSites C₁ (0, [])) (formulaSites C₂ (1, [])) ℓ := fun ℓ =>
    ⟨fun ⟨c, hc, h⟩ => by
      simp only [rootPlacement, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact .inl h
      · exact .inr h,
    fun h => h.elim (fun h => ⟨(C₁, (0, [])), by simp [rootPlacement], h⟩)
      fun h => ⟨(C₂, (1, [])), by simp [rootPlacement], h⟩⟩
  rw [tri]
  funext Φ
  apply propext
  constructor
  · intro h
    refine ⟨h.1.of_equiv (fun ℓ => (hsites ℓ).mp) (RawConstellation.PresentationEquiv.refl Φ), ?_⟩
    rintro _ ⟨t₁, t₂, h₁, h₂, rfl⟩
    exact (h.2 _ ⟨t₁, _, h₁, ⟨t₂, _, h₂, rfl, rfl⟩, rfl⟩).of_equiv
      (((RawConstellation.PresentationEquiv.refl t₁).disjointUnion
        (RawConstellation.disjointUnion_empty_right t₂)).disjointUnion
        (RawConstellation.PresentationEquiv.refl Φ)) fun ℓ => (hsites ℓ).mp
  · intro h
    refine ⟨h.1.of_equiv (fun ℓ => (hsites ℓ).mpr) (RawConstellation.PresentationEquiv.refl Φ), ?_⟩
    rintro _ ⟨t₁, _, h₁, ⟨t₂, _, h₂, rfl, rfl⟩, rfl⟩
    exact (h.2 _ ⟨t₁, t₂, h₁, h₂, rfl⟩).of_equiv
      (((RawConstellation.PresentationEquiv.refl t₁).disjointUnion
        (RawConstellation.disjointUnion_empty_right t₂).symm).disjointUnion
        (RawConstellation.PresentationEquiv.refl Φ)) fun ℓ => (hsites ℓ).mpr

end Positive

/-! ## H. Associativity fails on behaviours at apart sites -/

section NotAssoc

variable {v w k : StableSite}

/-- **A constellation with no link and a star has a class**: each star is one. -/
theorem class_of_noLinks {Φ : RawConstellation signature} {N : Nat} (hN : Φ.SupportBelow N)
    (hnd : ∀ (a b : Nat × Nat) (x y : Term signature), Φ.rayRef a.1 a.2 = some x →
      Φ.rayRef b.1 b.2 = some y → ¬ Dual selectStable x y) {i : Nat} (hi : (Φ i).isSome) :
    ¬ Φ.NoClass selectStable := by
  have hnd' : ∀ {i j : Nat} (r : IndexedRay Φ i) (s : IndexedRay Φ j),
      ¬ Dual selectStable r.value s.value := fun r s =>
    hnd (_, r.index.val) (_, s.index.val) _ _ r.rayRef_eq s.rayRef_eq
  have hone : Φ.AtMostOnePartner selectStable := fun r s _ hd _ => absurd hd (hnd' r s)
  have hκ : LinksSolvedByS Φ selectStable (fun _ => Term.var) :=
    fun r s hd => absurd hd (hnd' r s)
  have hac : DependencyAcyclic Φ selectStable := fun d _ _ _ => by
    obtain ⟨x, y, hx, hy, hd⟩ := d.linkedRefs
    exact hnd _ _ _ _ hx hy hd
  obtain ⟨f, -, -⟩ := classes_componentsS hN hone hκ hac
  exact fun h => h (f ⟨i, hi⟩)

/-- **`{∅}^⊥⊥` at `k`**, a behaviour at `k`. -/
def emptyB (k : StableSite) : PreBehaviour signature :=
  oneg (· = k) (oneg (· = k) fun Φ => Φ = emptyConstellation signature)

/-- `[t₁, t₂]` as a one-star constellation. -/
abbrev two (t₁ t₂ : Term signature) : RawConstellation signature :=
  RawConstellation.ofList [listStar [t₁, t₂]]

theorem two_rayRef {t₁ t₂ : Term signature} {n p : Nat} {x : Term signature}
    (h : (two t₁ t₂).rayRef n p = some x) : n = 0 ∧ ((p = 0 ∧ x = t₁) ∨ (p = 1 ∧ x = t₂)) := by
  obtain ⟨rfl, hp, rfl⟩ := rayRef_single h
  have : p < 2 := hp
  rcases (by omega : p = 0 ∨ p = 1) with rfl | rfl
  · exact ⟨rfl, .inl ⟨rfl, rfl⟩⟩
  · exact ⟨rfl, .inr ⟨rfl, rfl⟩⟩

/-- **A star with no link is in `{∅}^⊥`**: one class alone. -/
theorem lone_test {Φ : RawConstellation signature} (hU : OU (· = k) Φ) (h1 : (Φ 0).isSome)
    (h0 : ∀ i, (Φ i).isSome → i = 0)
    (hnd : ∀ (a b : Nat × Nat) (x y : Term signature), Φ.rayRef a.1 a.2 = some x →
      Φ.rayRef b.1 b.2 = some y → ¬ Dual selectStable x y) :
    oneg (· = k) (fun Φ => Φ = emptyConstellation signature) Φ := by
  refine ⟨hU, ?_⟩
  rintro _ rfl
  obtain ⟨⟨N, hN⟩, -, -⟩ := hU.1
  have hsc : Φ.SingleClass selectStable := ((noLinks_facts hN hnd).2).mpr
    ⟨⟨⟨0, h1⟩⟩, fun o o' => (h0 _ o.2).trans (h0 _ o'.2).symm⟩
  have e : ((emptyConstellation signature).disjointUnion Φ).PresentationEquiv Φ :=
    (RawConstellation.disjointUnion_comm _ _).trans (RawConstellation.disjointUnion_empty_right _)
  exact ⟨hU.of_equiv (fun _ h => h) e.symm,
    RawConstellation.SingleClass.of_presentationEquiv e.symm hsc⟩

/-- **The members of `{∅}^⊥⊥` at `k` have no star.** The two-ray stars `[±k(X), ±k(X)]` are
tests, so a member has no ray at `k` (its partner there would have two); the padding star `[X]`
is a test, so a member has no class, hence no star. -/
theorem emptyB_none {y : RawConstellation signature} (hy : emptyB k y) : ∀ i, ¬ (y i).isSome := by
  have occ2 : ∀ {t₁ t₂ : Term signature} i, ((two t₁ t₂) i).isSome → i = 0 := fun i h =>
    one_star_occ _ h
  have hN2 : ∀ {t₁ t₂ : Term signature}, (two t₁ t₂).SupportBelow 1 := fun i h => by
    have := one_star_occ _ h; omega
  -- `[ck(X), ck(X)]` is a test, and a ray of `y` at `k` of the other sign would have two partners
  have nok : ∀ c : Bool, ∀ a p t, y.rayRef a p ≠ some (ray (!c) k t) := by
    intro c a p t hr
    have hnd : ∀ (a b : Nat × Nat) (x y : Term signature),
        (two (ray c k X) (ray c k X)).rayRef a.1 a.2 = some x →
        (two (ray c k X) (ray c k X)).rayRef b.1 b.2 = some y → ¬ Dual selectStable x y := by
      intro a b x y hx hy hd
      obtain ⟨-, (⟨-, rfl⟩ | ⟨-, rfl⟩)⟩ := two_rayRef hx <;>
        obtain ⟨-, (⟨-, rfl⟩ | ⟨-, rfl⟩)⟩ := two_rayRef hy <;>
        exact bool_ne_not c ((dual_ray_iff plainTerm_X plainTerm_X).mp hd).1
    have hU : OU (· = k) (two (ray c k X) (ray c k X)) := by
      refine ⟨(noLinks_facts hN2 hnd).1, fun n p' x hx => ?_⟩
      obtain ⟨-, (⟨-, rfl⟩ | ⟨-, rfl⟩)⟩ := two_rayRef hx <;>
        exact .inl ⟨_, _, _, rfl, plainTerm_X, rfl⟩
    have ht := hy.2 _ (lone_test hU rfl occ2 hnd)
    have hone := RawConstellation.atMostOnePartner_iff_refs.mp ht.1.1.2.1
    have pt := plain_of_obj (hy.1.2 _ _ _ hr)
    have hr' : ((two (ray c k X) (ray c k X)).disjointUnion y).rayRef (2 * a + 1) p =
        some (ray (!c) k t) := by
      rw [RawConstellation.rayRef_disjointUnion]
      simp only [show (2 * a + 1) % 2 = 1 by omega, show (2 * a + 1) / 2 = a by omega]
      exact hr
    have r0 : ((two (ray c k X) (ray c k X)).disjointUnion y).rayRef 0 0 = some (ray c k X) := by
      rw [RawConstellation.rayRef_disjointUnion]; rfl
    have r1 : ((two (ray c k X) (ray c k X)).disjointUnion y).rayRef 0 1 = some (ray c k X) := by
      rw [RawConstellation.rayRef_disjointUnion]; rfl
    have hd : Dual selectStable (ray (!c) k t) (ray c k X) :=
      (dual_ray_iff pt plainTerm_X).mpr ⟨by simp, rfl, (unif_X t).symm⟩
    have := hone (2 * a + 1, p) (0, 0) (0, 1) _ _ _ hr' r0 r1 hd hd
    simp at this
  -- so every ray of `y` is padding, and `y` has no link
  have pad : ∀ a p x, y.rayRef a p = some x → PlainTerm x := fun a p x hx => by
    rcases hy.1.2 _ _ _ hx with ⟨b, ℓ, t, rfl, -, rfl⟩ | hp
    · cases b
      · exact absurd hx (nok true a p t)
      · exact absurd hx (nok false a p t)
    · exact hp
  have hnd : ∀ (a b : Nat × Nat) (x z : Term signature), y.rayRef a.1 a.2 = some x →
      y.rayRef b.1 b.2 = some z → ¬ Dual selectStable x z := fun a b x z hx _ hd =>
    not_dual_plain_left (pad _ _ _ hx) hd
  -- the padding star `[X]` is a test, alone in the union: `y` has no class
  have hXU : OU (· = k) (RawConstellation.ofList [unaryStar X]) := by
    have hN1 : (RawConstellation.ofList [unaryStar (X : Term signature)]).SupportBelow 1 :=
      fun i h => by have := one_star_occ _ h; omega
    refine ⟨(noLinks_facts hN1 fun a b x z hx _ hd => ?_).1, fun n p x hx => ?_⟩
    · obtain ⟨-, -, rfl⟩ := unary_rayRef hx; exact not_dual_plain_left plainTerm_X hd
    · obtain ⟨-, -, rfl⟩ := unary_rayRef hx; exact .inr plainTerm_X
  have hX := hy.2 _ (lone_test hXU rfl (fun i h => one_star_occ _ h) fun a b x z hx _ hd => by
    obtain ⟨-, -, rfl⟩ := unary_rayRef hx; exact not_dual_plain_left plainTerm_X hd)
  have hno : (RawConstellation.ofList [unaryStar X]).NoLinkAcross y selectStable := fun r s => by
    have hr := r.rayRef_eq
    obtain ⟨-, -, he⟩ := unary_rayRef hr
    rw [he]
    exact ⟨not_dual_plain_left plainTerm_X, not_dual_plain_right plainTerm_X⟩
  have hXone : (RawConstellation.ofList [unaryStar (X : Term signature)]).SingleClass
      selectStable :=
    ((noLinks_facts (N := 1) (fun i h => by have := one_star_occ _ h; omega)
      fun a b x z hx _ hd => by
        obtain ⟨-, -, rfl⟩ := unary_rayRef hx; exact not_dual_plain_left plainTerm_X hd).2).mpr
      ⟨⟨⟨0, rfl⟩⟩, fun o o' => (one_star_occ _ o.2).trans (one_star_occ _ o'.2).symm⟩
  have hyno : y.NoClass selectStable := by
    rcases (singleClass_disjointUnion_iff hno).mp hX.2 with ⟨-, h⟩ | ⟨h, -⟩
    · exact h
    · exact absurd hXone (fun ⟨d, _⟩ => h d)
  obtain ⟨⟨N, hN⟩, -, -⟩ := hy.1.1
  exact fun i hi => class_of_noLinks hN hnd hi hyno

theorem emptyB_eq {y : RawConstellation signature} (hy : emptyB k y) :
    y = emptyConstellation signature :=
  funext fun i => Option.not_isSome_iff_eq_none.mp (emptyB_none hy i)

theorem empty_emptyB : emptyB k (emptyConstellation signature) :=
  ⟨empty_OU _, fun _ hσ => (hσ.2 _ rfl).symm⟩

/-- The test `[+w(X), +k(X)] ⊎ [−k(X)]`: its internal link at `k` leaves no partner to a ray of a
member at `k`. -/
abbrev kTest (w k : StableSite) : RawConstellation signature :=
  (mid true w X true k X).disjointUnion (one false k X)

theorem side_negOne (k : StableSite) : Side (one false k X) k false X (0, 0) where
  plain := plainTerm_X
  loc := fun _ _ _ h => by
    obtain ⟨-, -, rfl⟩ := unary_rayRef h; exact .inl ⟨_, _, _, rfl, plainTerm_X, rfl⟩
  occ := fun _ h => one_star_occ _ h
  special := fun _ => rfl
  uniq := fun _ _ _ h => by obtain ⟨rfl, rfl, -⟩ := unary_rayRef h; rfl
  free := fun _ _ _ h => by
    obtain ⟨-, -, he⟩ := unary_rayRef h; exact absurd (ray_inj he).1 (by decide)

/-- **`kTest` meets every side at `w` with special `−w(t)` in one class** (`glue_oneClass`). -/
theorem kTest_meets (hwk : w ≠ k) {n : RawConstellation signature} {t : Term signature}
    {r : Nat × Nat} (hS : Side n w false t r) (hU : OU (· = w) n) :
    OOneAt (sitesUnion (· = w) (· = k)) n (kTest w k) := by
  obtain ⟨⟨N, hN⟩, -, -⟩ := hU.1
  exact glue_oneClass (c₁ := true) (c₂ := true) hS (side_negOne k) rfl hwk plainTerm_X plainTerm_X
    hN (NB := 1) (fun i h => by have := one_star_occ _ h; omega) (α := Term.var) (μ := fun _ => t)
    (β := fun _ => t) ⟨subst_var_self t, rfl⟩

/-- **The members of `⟦Xⱼ^⊥⟧ ⊗ {∅}^⊥⊥` at `{w, k}` are tests of `Xⱼ`**: `kTest` excludes every ray
at `k`, and then the closure at `{w, k}` restricted to `w` is the closure at `w`. -/
theorem inner_tensor_sides (hwk : w ≠ k) (j : Nat) {y : RawConstellation signature}
    (hy : oitensor (· = w) (· = k) (oneg (· = w) (OΩ j w)) (emptyB k) y) :
    OU (· = w) y ∧ ∃ t r, Side y w false t r := by
  -- `kTest` is a test of the pre-tensor
  have hT : oneg (sitesUnion (· = w) (· = k)) ((oneg (· = w) (OΩ j w)).pretensor (emptyB k))
      (kTest w k) := by
    have h0 := kTest_meets hwk (side_emptyC w) (empty_OU _)
    refine ⟨h0.1.of_equiv (fun _ h => h) ((RawConstellation.disjointUnion_comm _ _).trans
      (RawConstellation.disjointUnion_empty_right _)), ?_⟩
    rintro _ ⟨n, e, hn, he, rfl⟩
    rw [emptyB_eq he]
    obtain ⟨t, r, hS, -⟩ := test_side hn
    exact (kTest_meets hwk hS hn.1).of_equiv
      (((RawConstellation.disjointUnion_empty_right n).symm).disjointUnion
        (RawConstellation.PresentationEquiv.refl _)) (fun _ h => h)
  have hk := hy.2 _ hT
  have hone := RawConstellation.atMostOnePartner_iff_refs.mp hk.1.1.2.1
  have r1 : ((kTest w k).disjointUnion y).rayRef 0 1 = some (ray true k X) := by
    rw [RawConstellation.rayRef_disjointUnion]; rfl
  have r2 : ((kTest w k).disjointUnion y).rayRef 2 0 = some (ray false k X) := by
    rw [RawConstellation.rayRef_disjointUnion]; rfl
  have dk : Dual selectStable (ray true k X) (ray false k X) :=
    (dual_ray_iff plainTerm_X plainTerm_X).mpr ⟨rfl, rfl, unif_X _⟩
  -- no ray of `y` at `k`
  have loc : OLocated (· = w) y := fun a p x hx => by
    have hx' : ((kTest w k).disjointUnion y).rayRef (2 * a + 1) p = some x := by
      rw [RawConstellation.rayRef_disjointUnion]
      simp only [show (2 * a + 1) % 2 = 1 by omega, show (2 * a + 1) / 2 = a by omega]
      exact hx
    rcases hy.1.2 _ _ _ hx with ⟨b, ℓ, t, hℓ, ht, rfl⟩ | hp
    · rcases hℓ with rfl | rfl
      · exact .inl ⟨b, _, t, rfl, ht, rfl⟩
      · cases b
        · have := hone (0, 1) (2 * a + 1, p) (2, 0) _ _ _ r1 hx' r2
            ((dual_ray_iff plainTerm_X ht).mpr ⟨rfl, rfl, unif_X _⟩) dk
          simp only [Prod.mk.injEq] at this; omega
        · have := hone (2, 0) (2 * a + 1, p) (0, 1) _ _ _ r2 hx' r1
            ((dual_ray_iff plainTerm_X ht).mpr ⟨rfl, rfl, unif_X _⟩) dk.symm
          simp only [Prod.mk.injEq] at this; omega
    · exact .inr hp
  have hyU : OU (· = w) y := ⟨hy.1.1, loc⟩
  -- the closure at `{w, k}` restricted to `w` lies in the closure at `w`, which is `⟦Xⱼ^⊥⟧`
  have hcl : oneg (· = w) (oneg (· = w) (oneg (· = w) (OΩ j w))) y := by
    refine ⟨hyU, fun σ hσ => ?_⟩
    have hσ' : oneg (sitesUnion (· = w) (· = k)) ((oneg (· = w) (OΩ j w)).pretensor (emptyB k))
        σ := by
      refine ⟨hσ.1.of_equiv (fun _ h => .inl h) (RawConstellation.PresentationEquiv.refl _), ?_⟩
      rintro _ ⟨n, e, hn, he, rfl⟩
      rw [emptyB_eq he]
      exact (hσ.2 n hn).of_equiv
        (((RawConstellation.disjointUnion_empty_right n).symm).disjointUnion
          (RawConstellation.PresentationEquiv.refl _)) (fun _ h => .inl h)
    have h2 := hy.2 σ hσ'
    refine ⟨⟨h2.1.1, fun a p x hx => ?_⟩, h2.2⟩
    rw [RawConstellation.rayRef_disjointUnion] at hx
    by_cases ha : a % 2 = 0
    · simp only [ha, ↓reduceIte] at hx; exact hσ.1.2 _ _ _ hx
    · simp only [ha, ↓reduceIte] at hx; exact loc _ _ _ hx
  have tri : oneg (· = w) (oneg (· = w) (oneg (· = w) (OΩ j w))) = oneg (· = w) (OΩ j w) :=
    PreBehaviour.triorthogonalIn (fun _ _ h => h.symm) (fun _ h => h.1)
  rw [tri] at hcl
  obtain ⟨t, r, hS, -⟩ := test_side hcl
  exact ⟨hyU, t, r, hS⟩

theorem oneg_of_equiv {L : StableSite → Prop} {Y : PreBehaviour signature}
    {Φ Φ' : RawConstellation signature} (e : Φ.PresentationEquiv Φ') (h : oneg L Y Φ) :
    oneg L Y Φ' :=
  ⟨h.1.of_equiv (fun _ h => h) e, fun x hx =>
    (h.2 x hx).of_equiv ((RawConstellation.PresentationEquiv.refl x).disjointUnion e)
      (fun _ h => h)⟩

/-- **(V0)'s tensor is not associative on behaviours at apart sites**: for the behaviours
`⟦Xᵢ⟧ = Ωᵒ_i` at `v`, `⟦Xⱼ^⊥⟧` at `w` and `{∅}^⊥⊥` at `k`, the two bracketings differ at `∅`.
It lies in `(⟦Xᵢ⟧ ⊗ ⟦Xⱼ^⊥⟧) ⊗ {∅}^⊥⊥`, as `∅` lies in the inner tensor (`closure_not_extend`);
it is not in `⟦Xᵢ⟧ ⊗ (⟦Xⱼ^⊥⟧ ⊗ {∅}^⊥⊥)`, which the black hole at `k` tests. -/
theorem tensor_not_assoc (i j : Nat) (hvw : v ≠ w) (hvk : v ≠ k) (hwk : w ≠ k) :
    oitensor (· = v) (sitesUnion (· = w) (· = k)) (OΩ i v)
        (oitensor (· = w) (· = k) (oneg (· = w) (OΩ j w)) (emptyB k)) ≠
      oitensor (sitesUnion (· = v) (· = w)) (· = k)
        (oitensor (· = v) (· = w) (OΩ i v) (oneg (· = w) (OΩ j w))) (emptyB k) := by
  intro e
  have hA : ∀ m, OΩ i v m → OU (· = v) m ∧ ∃ s r, Side m v true s r ∧ (m r.1).isSome :=
    fun _ hm => let ⟨s, r, hS, hne, _⟩ := member_sideΩ hm; ⟨hm.1, s, r, hS, hne⟩
  have hB : ∀ n, oneg (· = w) (OΩ j w) n → OU (· = w) n ∧ ∃ t r, Side n w false t r :=
    fun _ hn => let ⟨t, r, hS, _⟩ := test_side hn; ⟨hn.1, t, r, hS⟩
  -- `∅` is in the inner tensor at `{v, w}`
  have h12 := (closure_not_extend (S := sitesUnion (· = v) (· = w))
    (L := sitesUnion (sitesUnion (· = v) (· = w)) (· = k))
    (k := k) (fun _ => Iff.rfl) hvw (fun h => h.elim (fun e => hvk e.symm) fun e => hwk e.symm)
    (fun _ h => .inl h) (.inr rfl) (gens_memO _ (.inl rfl)) (negS_testO plainTerm_X (unif_X _)) hA
    hB).1
  -- so `∅ ⊎ ∅` is in the right bracketing
  have hU0 : OU (sitesUnion (sitesUnion (· = v) (· = w)) (· = k))
      ((emptyConstellation signature).disjointUnion (emptyConstellation signature)) :=
    (empty_OU _).of_equiv (fun _ h => h) (RawConstellation.disjointUnion_empty_right _).symm
  have hR : oitensor (sitesUnion (· = v) (· = w)) (· = k)
      (oitensor (· = v) (· = w) (OΩ i v) (oneg (· = w) (OΩ j w))) (emptyB k)
      ((emptyConstellation signature).disjointUnion (emptyConstellation signature)) :=
    mem_biorthO hU0 ⟨_, _, h12, empty_emptyB, rfl⟩
  rw [← e] at hR
  -- and not in the left one: the black hole at `k` is a test of `⟦Xᵢ⟧ ⊙ (⟦Xⱼ^⊥⟧ ⊗ {∅}^⊥⊥)`
  exact empty_not_closure (L := sitesUnion (· = v) (sitesUnion (· = w) (· = k))) hA
    (fun y hy => inner_tensor_sides hwk j hy) hvw hvk hwk (fun ℓ h => h)
    (oneg_of_equiv (RawConstellation.disjointUnion_empty_right _) hR)


/-- **(V0)'s local par is not associative on behaviours at apart sites**: for `¬⟦Xᵢ⟧` at `v`,
`⟦Xⱼ⟧` at `w` and `¬{∅}^⊥⊥` at `k`, the black hole lies in the right bracketing and not in the left
one. Their tests are the operands of `tensor_not_assoc`. -/
theorem par_not_assoc (i j : Nat) (hvw : v ≠ w) (hvk : v ≠ k) (hwk : w ≠ k) :
    opar (· = v) (sitesUnion (· = w) (· = k)) (oneg (· = v) (OΩ i v))
        (opar (· = w) (· = k) (OΩ j w) (oneg (· = k) (emptyB k))) ≠
      opar (sitesUnion (· = v) (· = w)) (· = k)
        (opar (· = v) (· = w) (oneg (· = v) (OΩ i v)) (OΩ j w)) (oneg (· = k) (emptyB k)) := by
  intro e
  -- the operands' negations
  have n1 : oneg (· = v) (oneg (· = v) (OΩ i v)) = OΩ i v :=
    PreBehaviour.triorthogonalIn (fun _ _ h => h.symm) (fun _ h => h.1)
  have n3 : oneg (· = k) (oneg (· = k) (emptyB k)) = emptyB k :=
    PreBehaviour.triorthogonalIn (fun _ _ h => h.symm) (fun _ h => h.1)
  have inner : oneg (sitesUnion (· = w) (· = k)) (opar (· = w) (· = k) (OΩ j w)
      (oneg (· = k) (emptyB k))) = oitensor (· = w) (· = k) (oneg (· = w) (OΩ j w)) (emptyB k) := by
    unfold opar
    rw [n3]
    exact PreBehaviour.triorthogonalIn (fun _ _ h => h.symm) (fun _ h => h.1)
  have hA : ∀ m, OΩ i v m → OU (· = v) m ∧ ∃ s r, Side m v true s r ∧ (m r.1).isSome :=
    fun _ hm => let ⟨s, r, hS, hne, _⟩ := member_sideΩ hm; ⟨hm.1, s, r, hS, hne⟩
  have hB : ∀ n, oneg (· = w) (OΩ j w) n → OU (· = w) n ∧ ∃ t r, Side n w false t r :=
    fun _ hn => let ⟨t, r, hS, _⟩ := test_side hn; ⟨hn.1, t, r, hS⟩
  -- the black hole is in the right bracketing
  have hR : opar (· = v) (sitesUnion (· = w) (· = k)) (oneg (· = v) (OΩ i v))
      (opar (· = w) (· = k) (OΩ j w) (oneg (· = k) (emptyB k))) (hole w k) := by
    have ht := hole_test (L := sitesUnion (· = v) (sitesUnion (· = w) (· = k))) hA
      (fun y hy => inner_tensor_sides hwk j hy) hvw hvk hwk (fun ℓ h => h)
    show oneg (sitesUnion (· = v) (sitesUnion (· = w) (· = k)))
      (oitensor (· = v) (sitesUnion (· = w) (· = k)) (oneg (· = v) (oneg (· = v) (OΩ i v)))
        (oneg (sitesUnion (· = w) (· = k)) (opar (· = w) (· = k) (OΩ j w)
          (oneg (· = k) (emptyB k))))) (hole w k)
    rw [n1, inner]
    exact PreBehaviour.subset_biorthogonalIn (fun _ _ h => h.symm)
      PreBehaviour.orthogonalIn_subset_universe _ ht
  rw [e] at hR
  -- and not in the left one: `∅ ⊎ ∅` is among its tests
  have hS0 := (closure_not_extend (S := sitesUnion (· = v) (· = w))
    (L := sitesUnion (sitesUnion (· = v) (· = w)) (· = k))
    (k := k) (fun _ => Iff.rfl) hvw (fun h => h.elim (fun e => hvk e.symm) fun e => hwk e.symm)
    (fun _ h => .inl h) (.inr rfl) (gens_memO _ (.inl rfl)) (negS_testO plainTerm_X (unif_X _)) hA
    hB).1
  have tri12 : oneg (sitesUnion (· = v) (· = w)) (opar (· = v) (· = w) (oneg (· = v) (OΩ i v))
      (OΩ j w)) = oitensor (· = v) (· = w) (OΩ i v) (oneg (· = w) (OΩ j w)) := by
    unfold opar
    rw [n1]
    exact PreBehaviour.triorthogonalIn (fun _ _ h => h.symm) (fun _ h => h.1)
  have h0 : (oneg (sitesUnion (· = v) (· = w)) (opar (· = v) (· = w) (oneg (· = v) (OΩ i v))
      (OΩ j w))).pretensor (oneg (· = k) (oneg (· = k) (emptyB k)))
      ((emptyConstellation signature).disjointUnion (emptyConstellation signature)) := by
    rw [tri12, n3]
    exact ⟨_, _, hS0, empty_emptyB, rfl⟩
  have hU0 : OU (sitesUnion (sitesUnion (· = v) (· = w)) (· = k))
      ((emptyConstellation signature).disjointUnion (emptyConstellation signature)) :=
    (empty_OU _).of_equiv (fun _ h => h) (RawConstellation.disjointUnion_empty_right _).symm
  have hm := hR.2 _ (mem_biorthO hU0 h0)
  obtain ⟨d, -⟩ := RawConstellation.SingleClass.of_presentationEquiv
    ((((RawConstellation.disjointUnion_empty_right _)).disjointUnion
      (RawConstellation.PresentationEquiv.refl _)).trans
      ((RawConstellation.disjointUnion_comm _ _).trans
        (RawConstellation.disjointUnion_empty_right _))) hm.2
  exact hole_noClass w k hwk d

end NotAssoc

end TranscendentalSyntax.MLL.ProbeV0Assoc
