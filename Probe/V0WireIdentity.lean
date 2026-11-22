import Probe.V0Contraction
import TranscendentalSyntax.WireFusion

/-!
# Probe (experiment only, #58 C3): identity soundness without joint solvability, by fusing wires

`V0Contraction` proved identity soundness for every `C` given `JointlySolved C r₀`, a family of
star substitutions solving the links of `M ⊎ T` (`identity_osequent`). Here the hypothesis is
dropped (`identity_osequent_fused`): the wires of `V_C` are fused away one by one with the
library's `WireFusion`, which keeps the correct saturated classes one to one, and the result is
compared with `M ⊎ T` link for link.

- **A. Independent wires, one after another** (`WireData`, `WireData.Valid`, `WireData.stage`):
  wires with their partners, links `X = t` and identifications, all checked in the first
  constellation, fuse one after another when no wire is another's partner, the partner rays
  are different and no two `y`s are dual. Each step is a `WireFusion` (`WireData.stage_fusion`);
  at most one partner per ray is kept along the way (`WireData.stage_atMostOnePartner`). So the
  classes of the first and of the last stage correspond (`WireData.singleClass_iff`,
  `WireData.finiteClasses_iff`). Rays that no link uses can be changed without changing the
  classes (`linkCorrespondence_of_unlinkable`, through #205's `LinkCorrespondence`).
- **B. The wires of a frame** (`wireData`, `wireData_valid`). In `wire_glue`'s frame, the wire at
  `ℓ` is fused into `B` when `M` has a ray `σℓ ℓ(s)`, whose relocation `σℓ (r ℓ)(s)` is its
  partner: `y′` is then `M`'s ray, and the identification is `right_links`. Otherwise it is
  fused into `T`'s ray `!σℓ ℓ(t)`, which coverage provides: `y′ = !σℓ (r ℓ)(t)`, and the
  identification is empty, `y` having no partner. The last stage differs from `T ⊎ M` only in
  test-sign rays, `T`'s moved to `r ℓ` and `B`'s left there, which have no partner on either
  side (`last_unlinked`, `psi_unlinked_T`, `psi_unlinked_M`, the last by Part A), so the two
  correspond link for link (`last_correspondence`).
- **C. Soundness** (`wire_glue_fused`, `identity_glue_fused`, `identity_osequent_fused`):
  `wire_glue`'s conclusion without its solving family, then identity soundness for every `C`,
  and `V0Nested`'s `nested_osequent` again through `idVehicle_FL` (`nested_osequent_fused`).

Scope: the reconstructed objective-instance universe `𝒰ᵒ` (`ProbeV0Obj.OU`, site-only
selection), narrower than ES2022's objective fragment after Def 2.2; counting classes, the
library's ray-injective execution, #292's linear base, stable sites. A reconstruction, not
ES2022 Def 6.1, Def 6.13 or Thm 6.14 as printed.
-/

namespace TranscendentalSyntax.MLL.ProbeV0WireIdentity

open SourceStellar AtomSeparationExamples ProbeB2 ProbeV0 ProbeV0Obj ProbeV0C ProbeV0Tree
  ProbeV0Nested ProbeV0Generic ProbeV0Transport ProbeV0Ident LocatedOneClassConnectivesExamples
  LocatedOneClassSoundnessExamples ProbeV0Contraction

/-! ## A. Fusing independent wires one after another

A family of wires `k < N` of a constellation `Φ`, each with its partner, its link `X = t`, and
its identification, all checked in `Φ`, fuse one after another when they are independent: the
wires are different stars and no partner; the partner rays are different; and no two of their
`y`s are dual. The `n`-th stage is `Φ` with the wires `0, …, n - 1` fused (`WireData.stage`); each
step is a `WireFusion` (`WireData.stage_fusion`), so the classes of `Φ` and of the last stage
correspond (`WireData.singleClass_iff`, `WireData.finiteClasses_iff`). -/

section Iterated

variable {σ : Signature} {S : Bool → Nat → Prop}

/-- **The data of a family of wires**, indexed by `k`: the wire at `iw k` with `x k` at `px k` and
`y k` at `py k`, its partner at `ik k` with `z k` at `pz k`, and the link `X k = t k`. -/
structure WireData (σ : Signature) where
  iw : Nat → Nat
  px : Nat → Nat
  py : Nat → Nat
  ik : Nat → Nat
  pz : Nat → Nat
  X : Nat → Nat
  x : Nat → Term σ
  y : Nat → Term σ
  z : Nat → Term σ
  t : Nat → Term σ

namespace WireData

variable (D : WireData σ)

/-- The ray put in place of the partner of the wire `k`. -/
abbrev fused (k : Nat) : Term σ := wireFusedRay (D.y k) (D.t k)

/-- **The `n`-th stage**: `Φ` with the wires `0, …, n - 1` fused. -/
def stage (Φ : RawConstellation σ) : Nat → RawConstellation σ
  | 0 => Φ
  | n + 1 => (stage Φ n).fuseWireAt (D.iw n) (D.ik n) (D.pz n) (D.fused n)

/-- **The conditions on the family, for `k < N`, in `Φ`**: each wire's conditions of
`WireFusion`, checked in `Φ`, and independence. -/
structure Valid (Φ : RawConstellation σ) (S : Bool → Nat → Prop) (N : Nat) : Prop where
  ne : ∀ k, k < N → D.iw k ≠ D.ik k
  pxy : ∀ k, k < N → D.px k ≠ D.py k
  wire_two : ∀ k, k < N → (Φ (D.iw k)).map Sigma.fst = some 2
  x_ref : ∀ k, k < N → Φ.rayRef (D.iw k) (D.px k) = some (D.x k)
  y_ref : ∀ k, k < N → Φ.rayRef (D.iw k) (D.py k) = some (D.y k)
  z_ref : ∀ k, k < N → Φ.rayRef (D.ik k) (D.pz k) = some (D.z k)
  link : ∀ k, k < N → Dual S (D.x k) (D.z k)
  atMostOnePartner : Φ.AtMostOnePartner S
  x_hasVar : ∀ k, k < N → (D.x k).HasVar (D.X k)
  x_vars : ∀ k, k < N → ∀ v, (D.x k).HasVar v → v = D.X k
  y_vars : ∀ k, k < N → ∀ v, (D.y k).HasVar v → v = D.X k
  plain : ∀ k, k < N → PlainTerm (D.t k)
  link_eq : ∀ k, k < N →
    Term.underlying (D.z k) = Term.subst (fun _ => D.t k) (Term.underlying (D.x k))
  identification : ∀ k, k < N → ∀ {j : Nat} (s : IndexedRay Φ j), Dual S (D.y k) s.value →
    Dual S (D.fused k) s.value
  /-- The wires are different stars. -/
  iw_inj : ∀ k k', k < N → k' < N → D.iw k = D.iw k' → k = k'
  /-- No wire is a partner. -/
  iw_ne_ik : ∀ k k', k < N → k' < N → D.iw k ≠ D.ik k'
  /-- The partner rays are different. -/
  partner_inj : ∀ k k', k < N → k' < N → D.ik k = D.ik k' → D.pz k = D.pz k' → k = k'
  /-- No two `y`s are dual. -/
  y_apart : ∀ k k', k < N → k' < N → k ≠ k' → ¬ Dual S (D.y k) (D.y k')

variable {D} {Φ : RawConstellation σ} {N : Nat}

/-- **The rays of a stage**: a fused wire has none, a fused partner ray is `y′`, and every other
ray is `Φ`'s. -/
theorem stage_ref_cases (hD : D.Valid Φ S N) {n : Nat} (hn : n ≤ N) {j q : Nat} {v : Term σ}
    (hv : (D.stage Φ n).rayRef j q = some v) :
    (∃ k, k < n ∧ j = D.ik k ∧ q = D.pz k ∧ v = D.fused k) ∨
      ((∀ k, k < n → j ≠ D.iw k) ∧ (∀ k, k < n → ¬ (j = D.ik k ∧ q = D.pz k)) ∧
        Φ.rayRef j q = some v) := by
  induction n generalizing v with
  | zero => exact .inr ⟨fun _ h => absurd h (Nat.not_lt_zero _),
      fun _ h => absurd h (Nat.not_lt_zero _), hv⟩
  | succ n ih =>
      have hv' := hv
      change ((D.stage Φ n).fuseWireAt (D.iw n) (D.ik n) (D.pz n) (D.fused n)).rayRef j q = _
        at hv'
      rw [RawConstellation.rayRef_fuseWireAt _ _ _ (hD.ne n (by omega))] at hv'
      by_cases hj : j = D.iw n
      · rw [ite_eq_left hj] at hv'
        cases hv'
      · rw [ite_eq_right hj] at hv'
        by_cases hm : j = D.ik n ∧ q = D.pz n
        · rw [ite_eq_left hm] at hv'
          obtain ⟨u, -, rfl⟩ := Option.map_eq_some_iff.mp hv'
          exact .inl ⟨n, by omega, hm.1, hm.2, rfl⟩
        · rw [ite_eq_right hm] at hv'
          rcases ih (by omega) hv' with ⟨k, hk, h1, h2, h3⟩ | ⟨h1, h2, h3⟩
          · exact .inl ⟨k, by omega, h1, h2, h3⟩
          · refine .inr ⟨fun k hk => ?_, fun k hk => ?_, h3⟩
            · rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
              · exact h1 k hk
              · exact hj
            · rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
              · exact h2 k hk
              · exact hm

/-- **A ray of `Φ` away from the fused wires and partner rays is a ray of the stage.** -/
theorem stage_ref_other (hD : D.Valid Φ S N) {n : Nat} (hn : n ≤ N) {j q : Nat}
    (hj : ∀ k, k < n → j ≠ D.iw k) (hq : ∀ k, k < n → ¬ (j = D.ik k ∧ q = D.pz k)) :
    (D.stage Φ n).rayRef j q = Φ.rayRef j q := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change ((D.stage Φ n).fuseWireAt (D.iw n) (D.ik n) (D.pz n) (D.fused n)).rayRef j q = _
      rw [RawConstellation.rayRef_fuseWireAt _ _ _ (hD.ne n (by omega)),
        ite_eq_right (hj n (by omega)), ite_eq_right (hq n (by omega))]
      exact ih (by omega) (fun k hk => hj k (by omega)) (fun k hk => hq k (by omega))

/-- **A fused partner ray is `y′`.** -/
theorem stage_ref_partner (hD : D.Valid Φ S N) {n : Nat} (hn : n ≤ N) {k : Nat} (hk : k < n) :
    (D.stage Φ n).rayRef (D.ik k) (D.pz k) = some (D.fused k) := by
  induction n with
  | zero => exact absurd hk (Nat.not_lt_zero _)
  | succ n ih =>
      change ((D.stage Φ n).fuseWireAt (D.iw n) (D.ik n) (D.pz n) (D.fused n)).rayRef
        (D.ik k) (D.pz k) = _
      rw [RawConstellation.rayRef_fuseWireAt _ _ _ (hD.ne n (by omega)),
        ite_eq_right (fun e => hD.iw_ne_ik n k (by omega) (by omega) e.symm)]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk' | rfl
      · rw [ite_eq_right (fun hc => by
          have := hD.partner_inj k n (by omega) (by omega) hc.1 hc.2
          omega)]
        exact ih (by omega) hk'
      · rw [ite_eq_left ⟨rfl, rfl⟩, stage_ref_other hD (by omega)
          (fun k' _ e => hD.iw_ne_ik k' k (by omega) (by omega) e.symm)
          (fun k' hk' hc => by
            have := hD.partner_inj k k' (by omega) (by omega) hc.1 hc.2
            omega), hD.z_ref k (by omega)]
        rfl

/-- **The shape of a stage**: no star at a fused wire, every other star's number of rays kept. -/
theorem stage_shape (n j : Nat) :
    (D.stage Φ n j).map Sigma.fst = if ∃ k, k < n ∧ j = D.iw k then none else (Φ j).map Sigma.fst := by
  induction n with
  | zero =>
      rw [ite_eq_right (fun ⟨_, hk, _⟩ => absurd hk (Nat.not_lt_zero _))]
      rfl
  | succ n ih =>
      change (((D.stage Φ n).fuseWireAt (D.iw n) (D.ik n) (D.pz n) (D.fused n)) j).map Sigma.fst = _
      unfold RawConstellation.fuseWireAt
      by_cases hj : j = D.iw n
      · rw [ite_eq_left hj, ite_eq_left ⟨n, by omega, hj⟩]
        rfl
      · rw [ite_eq_right hj]
        have hkeep : (if j = D.ik n then (D.stage Φ n (D.ik n)).map (fun s : RawStar σ =>
            (⟨s.1, fun q => if q.val = D.pz n then D.fused n else s.2 q⟩ : RawStar σ))
            else D.stage Φ n j).map Sigma.fst = (D.stage Φ n j).map Sigma.fst := by
          by_cases hk : j = D.ik n
          · rw [ite_eq_left hk, hk]
            cases D.stage Φ n (D.ik n) <;> rfl
          · rw [ite_eq_right hk]
        rw [hkeep, ih]
        by_cases hex : ∃ k, k < n ∧ j = D.iw k
        · rw [ite_eq_left hex, ite_eq_left (by obtain ⟨k, hk, e⟩ := hex; exact ⟨k, by omega, e⟩)]
        · rw [ite_eq_right hex, ite_eq_right (fun ⟨k, hk, e⟩ => by
            rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
            · exact hex ⟨k, hk, e⟩
            · exact hj e)]

/-- **Each step is a fusion**, given at most one partner per ray at the stage. -/
theorem stage_fusion_of (hD : D.Valid Φ S N) {n : Nat} (hn : n < N)
    (hone : (D.stage Φ n).AtMostOnePartner S) :
    (D.stage Φ n).WireFusion (D.stage Φ (n + 1)) S (D.iw n) (D.px n) (D.py n) (D.ik n) (D.pz n)
      (D.X n) (D.x n) (D.y n) (D.z n) (D.t n) := by
  have wire_not : ∀ k, k < n → D.iw n ≠ D.iw k := fun k hk e => by
    have := hD.iw_inj n k hn (by omega) e
    omega
  have wire_kept : ∀ q, (D.stage Φ n).rayRef (D.iw n) q = Φ.rayRef (D.iw n) q := fun q =>
    stage_ref_other hD (by omega) wire_not (fun k hk hc => hD.iw_ne_ik n k hn (by omega) hc.1)
  refine RawConstellation.WireFusion.of_fuseWireAt (hD.ne n hn) (hD.pxy n hn) ?_ ?_ ?_ ?_
    (hD.link n hn) hone (hD.x_hasVar n hn) (hD.x_vars n hn) (hD.y_vars n hn) (hD.plain n hn)
    (hD.link_eq n hn) ?_
  · rw [stage_shape, ite_eq_right (fun ⟨k, hk, e⟩ => wire_not k hk e)]
    exact hD.wire_two n hn
  · rw [wire_kept]
    exact hD.x_ref n hn
  · rw [wire_kept]
    exact hD.y_ref n hn
  · rw [stage_ref_other hD (by omega)
      (fun k _ e => hD.iw_ne_ik k n (by omega) hn e.symm)
      (fun k hk hc => by
        have := hD.partner_inj n k hn (by omega) hc.1 hc.2
        omega)]
    exact hD.z_ref n hn
  · intro j s hd
    rcases stage_ref_cases hD (by omega) s.rayRef_eq with ⟨k, hk, -, -, hv⟩ | ⟨-, -, hv⟩
    · rw [hv] at hd
      have hy : HasSelectedColour S (D.y k) :=
        HasSelectedColour.of_subst_plain (fun _ => hD.plain k (by omega)) hd.2.1
      have hd' : Dual S (Term.subst Term.var (D.y n)) (Term.subst (fun _ => D.t k) (D.y k)) := by
        rw [Term.subst_var]
        exact hd
      exact (hD.y_apart n k hn (by omega) (by omega)
        (SourceDualDescent.dual_of_subst S _ _ _ _ hd.1 hy hd')).elim
    · obtain ⟨r, -, hr⟩ := RawConstellation.exists_ray_of_rayRef hv
      rw [← hr] at hd ⊢
      exact hD.identification n hn r hd

/-- **Every stage has at most one partner per ray**, as `Φ` has: a fusion keeps it. -/
theorem stage_atMostOnePartner (hD : D.Valid Φ S N) : ∀ {n : Nat}, n ≤ N →
    (D.stage Φ n).AtMostOnePartner S
  | 0, _ => hD.atMostOnePartner
  | n + 1, hn => (stage_fusion_of hD (by omega) (stage_atMostOnePartner hD (by omega))).atMostOnePartner_fused

/-- **Each step is a fusion.** -/
theorem stage_fusion (hD : D.Valid Φ S N) {n : Nat} (hn : n < N) :
    (D.stage Φ n).WireFusion (D.stage Φ (n + 1)) S (D.iw n) (D.px n) (D.py n) (D.ik n) (D.pz n)
      (D.X n) (D.x n) (D.y n) (D.z n) (D.t n) :=
  stage_fusion_of hD hn (stage_atMostOnePartner hD (by omega))

/-- **One class at every stage exactly when in `Φ`.** -/
theorem singleClass_iff (hD : D.Valid Φ S N) : ∀ {n : Nat}, n ≤ N →
    (Φ.SingleClass S ↔ (D.stage Φ n).SingleClass S)
  | 0, _ => Iff.rfl
  | n + 1, hn => (singleClass_iff hD (by omega)).trans (stage_fusion hD (by omega)).singleClass_iff

/-- **Finitely many classes at every stage exactly when in `Φ`.** -/
theorem finiteClasses_iff (hD : D.Valid Φ S N) : ∀ {n : Nat}, n ≤ N →
    (Φ.FiniteClasses S ↔ (D.stage Φ n).FiniteClasses S)
  | 0, _ => Iff.rfl
  | n + 1, hn =>
      (finiteClasses_iff hD (by omega)).trans (stage_fusion hD (by omega)).finiteClasses_iff

end WireData

/-- **Changing rays that no link uses keeps the links**: two constellations of one shape whose
rays at each position are equal, or unlinkable in both, correspond link for link. -/
theorem linkCorrespondence_of_unlinkable {R R' : RawConstellation σ}
    (shape : ∀ i, (R i).map Sigma.fst = (R' i).map Sigma.fst)
    (h : ∀ i p v v', R.rayRef i p = some v → R'.rayRef i p = some v' → v = v' ∨
      ((∀ (b : Nat × Nat) (w : Term σ), R.rayRef b.1 b.2 = some w → ¬ Dual S v w) ∧
        (∀ (b : Nat × Nat) (w : Term σ), R'.rayRef b.1 b.2 = some w → ¬ Dual S v' w))) :
    R.LinkCorrespondence R' S S := by
  have key : ∀ {i j : Nat} (r : IndexedRay R i) (s : IndexedRay R j) (r' : IndexedRay R' i)
      (s' : IndexedRay R' j), r.index.val = r'.index.val → s.index.val = s'.index.val →
      (Dual S r.value s.value ↔ Dual S r'.value s'.value) ∧
        (Dual S r.value s.value → r.value = r'.value ∧ s.value = s'.value) := by
    intro i j r s r' s' hr hs
    have hr' : R'.rayRef i r.index.val = some r'.value := hr ▸ r'.rayRef_eq
    have hs' : R'.rayRef j s.index.val = some s'.value := hs ▸ s'.rayRef_eq
    rcases h i _ _ _ r.rayRef_eq hr' with e1 | ⟨u1, u1'⟩ <;>
      rcases h j _ _ _ s.rayRef_eq hs' with e2 | ⟨u2, u2'⟩
    · rw [e1, e2]
      exact ⟨Iff.rfl, fun _ => ⟨rfl, rfl⟩⟩
    · refine ⟨⟨fun hd => (u2 (i, _) _ r.rayRef_eq hd.symm).elim,
        fun hd => (u2' (i, _) _ hr' hd.symm).elim⟩, fun hd => (u2 (i, _) _ r.rayRef_eq hd.symm).elim⟩
    · refine ⟨⟨fun hd => (u1 (j, _) _ s.rayRef_eq hd).elim,
        fun hd => (u1' (j, _) _ hs' hd).elim⟩, fun hd => (u1 (j, _) _ s.rayRef_eq hd).elim⟩
    · refine ⟨⟨fun hd => (u1 (j, _) _ s.rayRef_eq hd).elim,
        fun hd => (u1' (j, _) _ hs' hd).elim⟩, fun hd => (u1 (j, _) _ s.rayRef_eq hd).elim⟩
  refine ⟨shape, fun r s r' s' hr hs => (key r s r' s' hr hs).1,
    fun r s r' s' hr hs hd => ?_⟩
  obtain ⟨e1, e2⟩ := (key r s r' s' hr hs).2 hd
  exact SameLinkSolutions.of_underlying (congrArg _ e1) (congrArg _ e2)

/-- **Classes along a link-for-link correspondence**: one class on one side exactly when on the
other. -/
theorem singleClass_iff_of_linkCorrespondence {R R' : RawConstellation σ}
    (hc : R.LinkCorrespondence R' S S) : R.SingleClass S ↔ R'.SingleClass S := by
  constructor
  · rintro ⟨d, hd⟩
    let b := RayInjectiveCorrectSaturatedDiagram.acrossBijection hc
    exact ⟨b.forward d, fun d' => by rw [← b.rightInv d', hd (b.backward d')]⟩
  · rintro ⟨d, hd⟩
    let b := RayInjectiveCorrectSaturatedDiagram.acrossBijection hc
    exact ⟨b.backward d, fun d' => by rw [← b.leftInv d', hd (b.forward d')]⟩

theorem finiteClasses_iff_of_linkCorrespondence {R R' : RawConstellation σ}
    (hc : R.LinkCorrespondence R' S S) : R.FiniteClasses S ↔ R'.FiniteClasses S := by
  let b := RayInjectiveCorrectSaturatedDiagram.acrossBijection hc
  constructor
  · rintro ⟨L, hL⟩
    exact ⟨L.map b.forward, fun d => by rw [← b.rightInv d]; exact List.mem_map_of_mem (hL _)⟩
  · rintro ⟨L, hL⟩
    exact ⟨L.map b.backward, fun d => by rw [← b.leftInv d]; exact List.mem_map_of_mem (hL _)⟩

end Iterated

/-! ## B. The wires of a wire frame, fused one after another

In the frame of `V0Contraction`'s `wire_glue` (`WireFrame`: wires `[σℓ ℓ(X), !σℓ (r ℓ)(X)]`, a test
side `T` at `S₁`, and `B`, a member `M` relocated to `S₂`), the wire at `ℓ` is fused into `B` when
`M` has a ray of the member sign at `ℓ`, whose relocation is the wire's partner in `B`, and into
`T` otherwise, where coverage gives it a partner (`partnerChoice`, `wireData`). Fused into `B`, `y`
is `σℓ ℓ(X)` and `y′` is `M`'s ray `σℓ ℓ(s)`: the identification is `right_links`. Fused into `T`,
`y` is `!σℓ (r ℓ)(X)`, which has no partner: the identification is empty. -/

section Wires

variable {S₁ S₂ : StableSite → Prop} {σ : StableSite → Bool} {r : StableSite → StableSite}
  {V T B M : RawConstellation signature}

theorem hasVar_ray_X {b : Bool} {ℓ : StableSite} {v : Nat} : (ray b ℓ X).HasVar v ↔ v = 0 :=
  ⟨fun ⟨_, h⟩ => h.symm, fun h => ⟨⟨0, arity_site ℓ⟩, h.symm⟩⟩

/-- `y[X := t]` for `y = ±ℓ(X)` is `±ℓ(t)`. -/
theorem fusedRay_ray (b : Bool) (ℓ : StableSite) (t : Term signature) :
    wireFusedRay (ray b ℓ X) t = ray b ℓ t := rfl

/-- **The link of `±ℓ(X)` with `∓ℓ(t)` is `X = t`.** -/
theorem link_eq_ray (b b' : Bool) (ℓ : StableSite) {t : Term signature} (ht : PlainTerm t) :
    Term.underlying (ray b' ℓ t) = Term.subst (fun _ => t) (Term.underlying (ray b ℓ X)) := by
  show Term.app (.plain ℓ.colour) (fun _ => Term.underlying t) =
    Term.app (.plain ℓ.colour) (fun _ => t)
  rw [PlainTerm.underlying_eq ht]

/-- The wire at `wsite k` is the star `k`. -/
theorem wsite_spec (F : WireFrame V T B M S₁ S₂ σ r) {k : Nat} (hk : (V k).isSome) :
    WireStar V S₁ σ r k (wsite V S₁ σ r k) := by
  obtain ⟨ℓ, hw⟩ := F.wires k hk
  rw [wsite_eq hw]
  exact hw

/-- **Two wires at one site are one wire.** -/
theorem wsite_inj (F : WireFrame V T B M S₁ S₂ σ r) {k k' : Nat} (hk : (V k).isSome)
    (hk' : (V k').isSome) (e : wsite V S₁ σ r k = wsite V S₁ σ r k') : k = k' := by
  have h1 := (wsite_spec F hk).2.1
  have h2 := (wsite_spec F hk').2.1
  rw [e] at h1
  exact congrArg Prod.fst (F.vside.uniq h1 h2)

/-- A wire has two rays. -/
theorem wireStar_two {k : Nat} {ℓ : StableSite} (hw : WireStar V S₁ σ r k ℓ) :
    (V k).map Sigma.fst = some 2 := by
  obtain ⟨-, h0, h1, h2⟩ := hw
  obtain ⟨r1, hr1, -⟩ := RawConstellation.exists_ray_of_rayRef h1
  cases hv : V k with
  | none => rw [r1.found] at hv; cases hv
  | some s =>
      have hc : r1.count = s.1 := r1.count_eq_of_found hv
      have hlt : 1 < s.1 := by rw [← hc, ← hr1]; exact r1.index.isLt
      have hle : s.1 ≤ 2 := by
        rcases Nat.lt_or_ge 2 s.1 with hgt | hle
        · have h2' := h2 2 (Nat.le_refl 2)
          unfold RawConstellation.rayRef at h2'
          rw [hv] at h2'
          simp only at h2'
          rw [dite_eq_left hgt] at h2'
          cases h2'
        · exact hle
      show some s.1 = some 2
      congr 1
      omega

open Classical in
/-- **The partner chosen for the wire at `ℓ`**: `M`'s ray of the member sign at `ℓ` when there
is one (`true`), else `T`'s ray of the test sign at `ℓ`; with its star, position and payload. -/
noncomputable def partnerChoice (T M : RawConstellation signature) (σ : StableSite → Bool)
    (ℓ : StableSite) : Bool × Nat × Nat × Term signature :=
  if h : ∃ j q s, M.rayRef j q = some (ray (σ ℓ) ℓ s) then
    (true, h.choose, h.choose_spec.choose, h.choose_spec.choose_spec.choose)
  else if h' : ∃ j q t, T.rayRef j q = some (ray (!σ ℓ) ℓ t) then
    (false, h'.choose, h'.choose_spec.choose, h'.choose_spec.choose_spec.choose)
  else (false, 0, 0, X)

theorem partnerChoice_M {ℓ : StableSite} (h : ∃ j q s, M.rayRef j q = some (ray (σ ℓ) ℓ s)) :
    (partnerChoice T M σ ℓ).1 = true ∧
      M.rayRef (partnerChoice T M σ ℓ).2.1 (partnerChoice T M σ ℓ).2.2.1 =
        some (ray (σ ℓ) ℓ (partnerChoice T M σ ℓ).2.2.2) := by
  unfold partnerChoice
  rw [dite_eq_left h]
  exact ⟨rfl, h.choose_spec.choose_spec.choose_spec⟩

theorem partnerChoice_T {ℓ : StableSite} (h : ¬ ∃ j q s, M.rayRef j q = some (ray (σ ℓ) ℓ s))
    (h' : ∃ j q t, T.rayRef j q = some (ray (!σ ℓ) ℓ t)) :
    (partnerChoice T M σ ℓ).1 = false ∧
      T.rayRef (partnerChoice T M σ ℓ).2.1 (partnerChoice T M σ ℓ).2.2.1 =
        some (ray (!σ ℓ) ℓ (partnerChoice T M σ ℓ).2.2.2) := by
  unfold partnerChoice
  rw [dite_eq_right h, dite_eq_left h']
  exact ⟨rfl, h'.choose_spec.choose_spec.choose_spec⟩

/-- The partner chosen for the wire `k`. -/
noncomputable abbrev wc (V T M : RawConstellation signature) (S₁ : StableSite → Prop)
    (σ : StableSite → Bool) (r : StableSite → StableSite) (k : Nat) :
    Bool × Nat × Nat × Term signature :=
  partnerChoice T M σ (wsite V S₁ σ r k)

/-- **The wires of the frame, as a family to fuse**: the wire `k` is the star `2k` of
`V ⊎ (T ⊎ B)`. Into `B` (the star `4j + 3`): `x = !σℓ (r ℓ)(X)` at `1`, `y = σℓ ℓ(X)` at `0`,
`z = σℓ (r ℓ)(s)`. Into `T` (the star `4j + 1`): `x = σℓ ℓ(X)` at `0`, `y = !σℓ (r ℓ)(X)` at `1`,
`z = !σℓ ℓ(t)`. -/
noncomputable def wireData (V T M : RawConstellation signature) (S₁ : StableSite → Prop)
    (σ : StableSite → Bool) (r : StableSite → StableSite) : WireData signature where
  iw k := 2 * k
  px k := if (wc V T M S₁ σ r k).1 then 1 else 0
  py k := if (wc V T M S₁ σ r k).1 then 0 else 1
  ik k := if (wc V T M S₁ σ r k).1 then 4 * (wc V T M S₁ σ r k).2.1 + 3
    else 4 * (wc V T M S₁ σ r k).2.1 + 1
  pz k := (wc V T M S₁ σ r k).2.2.1
  X _ := 0
  x k := if (wc V T M S₁ σ r k).1 then
      ray (!σ (wsite V S₁ σ r k)) (r (wsite V S₁ σ r k)) X
    else ray (σ (wsite V S₁ σ r k)) (wsite V S₁ σ r k) X
  y k := if (wc V T M S₁ σ r k).1 then ray (σ (wsite V S₁ σ r k)) (wsite V S₁ σ r k) X
    else ray (!σ (wsite V S₁ σ r k)) (r (wsite V S₁ σ r k)) X
  z k := if (wc V T M S₁ σ r k).1 then
      ray (σ (wsite V S₁ σ r k)) (r (wsite V S₁ σ r k)) (wc V T M S₁ σ r k).2.2.2
    else ray (!σ (wsite V S₁ σ r k)) (wsite V S₁ σ r k) (wc V T M S₁ σ r k).2.2.2
  t k := (wc V T M S₁ σ r k).2.2.2

/-- **The two cases of the choice**, for a wire whose site is covered: into `B`, `M` having the
member-sign ray; into `T`, `M` having none, and `T` its test-sign ray. -/
theorem wc_cases (hcov : ∀ ℓ, S₁ ℓ → (∃ k p t, T.rayRef k p = some (ray (!σ ℓ) ℓ t)) ∨
      ∃ k p s, M.rayRef k p = some (ray (σ ℓ) ℓ s)) (k : Nat) (hℓ : S₁ (wsite V S₁ σ r k)) :
    ((wc V T M S₁ σ r k).1 = true ∧
      M.rayRef (wc V T M S₁ σ r k).2.1 (wc V T M S₁ σ r k).2.2.1 =
        some (ray (σ (wsite V S₁ σ r k)) (wsite V S₁ σ r k) (wc V T M S₁ σ r k).2.2.2)) ∨
    ((wc V T M S₁ σ r k).1 = false ∧
      T.rayRef (wc V T M S₁ σ r k).2.1 (wc V T M S₁ σ r k).2.2.1 =
        some (ray (!σ (wsite V S₁ σ r k)) (wsite V S₁ σ r k) (wc V T M S₁ σ r k).2.2.2) ∧
      ¬ ∃ j q s, M.rayRef j q = some (ray (σ (wsite V S₁ σ r k)) (wsite V S₁ σ r k) s)) := by
  by_cases hm : ∃ j q s, M.rayRef j q = some (ray (σ (wsite V S₁ σ r k)) (wsite V S₁ σ r k) s)
  · exact .inl (partnerChoice_M hm)
  · have ht := (hcov _ hℓ).resolve_right hm
    obtain ⟨h1, h2⟩ := partnerChoice_T hm ht
    exact .inr ⟨h1, h2, hm⟩

end Wires

/-! ### The family is valid -/

section Valid

variable {S₁ S₂ : StableSite → Prop} {σ : StableSite → Bool} {r : StableSite → StableSite}
  {V T B M : RawConstellation signature}

theorem wireData_B {k : Nat} (hc : (wc V T M S₁ σ r k).1 = true) :
    (wireData V T M S₁ σ r).px k = 1 ∧ (wireData V T M S₁ σ r).py k = 0 ∧
      (wireData V T M S₁ σ r).ik k = 4 * (wc V T M S₁ σ r k).2.1 + 3 ∧
      (wireData V T M S₁ σ r).x k = ray (!σ (wsite V S₁ σ r k)) (r (wsite V S₁ σ r k)) X ∧
      (wireData V T M S₁ σ r).y k = ray (σ (wsite V S₁ σ r k)) (wsite V S₁ σ r k) X ∧
      (wireData V T M S₁ σ r).z k =
        ray (σ (wsite V S₁ σ r k)) (r (wsite V S₁ σ r k)) (wc V T M S₁ σ r k).2.2.2 := by
  simp only [wireData, hc, ↓reduceIte, and_self]

theorem wireData_T {k : Nat} (hc : (wc V T M S₁ σ r k).1 = false) :
    (wireData V T M S₁ σ r).px k = 0 ∧ (wireData V T M S₁ σ r).py k = 1 ∧
      (wireData V T M S₁ σ r).ik k = 4 * (wc V T M S₁ σ r k).2.1 + 1 ∧
      (wireData V T M S₁ σ r).x k = ray (σ (wsite V S₁ σ r k)) (wsite V S₁ σ r k) X ∧
      (wireData V T M S₁ σ r).y k = ray (!σ (wsite V S₁ σ r k)) (r (wsite V S₁ σ r k)) X ∧
      (wireData V T M S₁ σ r).z k =
        ray (!σ (wsite V S₁ σ r k)) (wsite V S₁ σ r k) (wc V T M S₁ σ r k).2.2.2 := by
  simp only [wireData, hc, Bool.false_eq_true, ↓reduceIte, and_self]

/-- The rays of `T ⊎ B` in the wired union, by kind. -/
theorem gl_ref_cases {n p : Nat} {v : Term signature}
    (h : (Gl V (T.disjointUnion B)).rayRef n p = some v) :
    (n % 2 = 0 ∧ V.rayRef (n / 2) p = some v) ∨ (n % 4 = 1 ∧ T.rayRef (n / 4) p = some v) ∨
      (n % 4 = 3 ∧ B.rayRef (n / 4) p = some v) := by
  rcases gl_ref h with ⟨hn, h⟩ | ⟨hn, h⟩
  · exact .inl ⟨hn, h⟩
  · rcases gl_ref (V := T) (T := B) h with ⟨hn', h⟩ | ⟨hn', h⟩
    · exact .inr (.inl ⟨by omega, by rw [show n / 4 = n / 2 / 2 by omega]; exact h⟩)
    · exact .inr (.inr ⟨by omega, by rw [show n / 4 = n / 2 / 2 by omega]; exact h⟩)

/-- **The wires of the frame form a valid family**: each meets `WireFusion`'s conditions in
`V ⊎ (T ⊎ B)`, its identification being `right_links` (into `B`) or empty (into `T`); and
they are independent, their partner rays and their `y`s being at their own sites. -/
theorem wireData_valid (F : WireFrame V T B M S₁ S₂ σ r) {NV : Nat}
    (hall : ∀ k, k < NV → (V k).isSome)
    (hA' : ∀ ℓ k p t k' p' s, S₁ ℓ → T.rayRef k p = some (ray (!σ ℓ) ℓ t) →
      M.rayRef k' p' = some (ray (σ ℓ) ℓ s) → Unif t s)
    (hcov : ∀ ℓ, S₁ ℓ → (∃ k p t, T.rayRef k p = some (ray (!σ ℓ) ℓ t)) ∨
      ∃ k p s, M.rayRef k p = some (ray (σ ℓ) ℓ s)) :
    (wireData V T M S₁ σ r).Valid (Gl V (T.disjointUnion B)) selectStable NV := by
  have hY : PreTest (T.disjointUnion B) (sitesUnion S₁ S₂) σ :=
    PreTest.union F.test F.btest (fun ℓ h₁ h₂ => F.apart ℓ h₁ h₂) fun _ h => h
  have hw : ∀ k, k < NV → WireStar V S₁ σ r k (wsite V S₁ σ r k) := fun k hk =>
    wsite_spec F (hall k hk)
  have cases := fun k (hk : k < NV) => wc_cases (V := V) (r := r) hcov k (hw k hk).1
  -- the partner's ray, in the wired union
  have zref : ∀ k, k < NV → (Gl V (T.disjointUnion B)).rayRef ((wireData V T M S₁ σ r).ik k)
      ((wireData V T M S₁ σ r).pz k) = some ((wireData V T M S₁ σ r).z k) := by
    intro k hk
    rcases cases k hk with ⟨hc, hm⟩ | ⟨hc, ht, -⟩
    · obtain ⟨-, -, hik, -, -, hz⟩ := wireData_B hc
      rw [hik, hz, refB]
      exact (F.reloc _ _ _ _ _ (hw k hk).1).mpr hm
    · obtain ⟨-, -, hik, -, -, hz⟩ := wireData_T hc
      rw [hik, hz, refT]
      exact ht
  -- the site of the partner's ray
  have zsite : ∀ k, k < NV → ∃ b u, (wireData V T M S₁ σ r).z k = ray b
      (if (wc V T M S₁ σ r k).1 then r (wsite V S₁ σ r k) else wsite V S₁ σ r k) u := by
    intro k hk
    rcases cases k hk with ⟨hc, -⟩ | ⟨hc, -⟩
    · obtain ⟨-, -, -, -, -, hz⟩ := wireData_B hc
      rw [hz, hc]
      exact ⟨_, _, rfl⟩
    · obtain ⟨-, -, -, -, -, hz⟩ := wireData_T hc
      rw [hz, hc]
      exact ⟨_, _, rfl⟩
  have ysite : ∀ k, k < NV → ∃ b, (wireData V T M S₁ σ r).y k = ray b
      (if (wc V T M S₁ σ r k).1 then wsite V S₁ σ r k else r (wsite V S₁ σ r k)) X := by
    intro k hk
    rcases cases k hk with ⟨hc, -⟩ | ⟨hc, -⟩
    · obtain ⟨-, -, -, -, hy, -⟩ := wireData_B hc
      rw [hy, hc]
      exact ⟨_, rfl⟩
    · obtain ⟨-, -, -, -, hy, -⟩ := wireData_T hc
      rw [hy, hc]
      exact ⟨_, rfl⟩
  -- two wires with their chosen ends at one site are one wire
  have site_inj : ∀ k k', k < NV → k' < NV →
      (if (wc V T M S₁ σ r k).1 then r (wsite V S₁ σ r k) else wsite V S₁ σ r k) =
        (if (wc V T M S₁ σ r k').1 then r (wsite V S₁ σ r k') else wsite V S₁ σ r k') → k = k' := by
    intro k k' hk hk' e
    have h1 := (hw k hk).1
    have h2 := (hw k' hk').1
    cases hc : (wc V T M S₁ σ r k).1 <;> cases hc' : (wc V T M S₁ σ r k').1 <;>
      rw [hc, hc'] at e <;> simp only [Bool.false_eq_true, ↓reduceIte] at e
    · exact wsite_inj F (hall k hk) (hall k' hk') e
    · exact (F.apart _ (e ▸ h1) (F.rS _ h2)).elim
    · exact (F.apart _ (e.symm ▸ h2) (F.rS _ h1)).elim
    · exact wsite_inj F (hall k hk) (hall k' hk') (F.rinj _ _ h1 h2 e)
  have site_inj' : ∀ k k', k < NV → k' < NV →
      (if (wc V T M S₁ σ r k).1 then wsite V S₁ σ r k else r (wsite V S₁ σ r k)) =
        (if (wc V T M S₁ σ r k').1 then wsite V S₁ σ r k' else r (wsite V S₁ σ r k')) → k = k' := by
    intro k k' hk hk' e
    have h1 := (hw k hk).1
    have h2 := (hw k' hk').1
    cases hc : (wc V T M S₁ σ r k).1 <;> cases hc' : (wc V T M S₁ σ r k').1 <;>
      rw [hc, hc'] at e <;> simp only [Bool.false_eq_true, ↓reduceIte] at e
    · exact wsite_inj F (hall k hk) (hall k' hk') (F.rinj _ _ h1 h2 e)
    · exact (F.apart _ (e.symm ▸ h2) (F.rS _ h1)).elim
    · exact (F.apart _ (e ▸ h1) (F.rS _ h2)).elim
    · exact wsite_inj F (hall k hk) (hall k' hk') e
  refine ⟨fun k hk => ?_, fun k hk => ?_, fun k hk => ?_, fun k hk => ?_, fun k hk => ?_, zref,
    fun k hk => ?_, gl_partner F.vside hY, fun k hk => ?_, fun k hk => ?_, fun k hk => ?_,
    fun k hk => ?_, fun k hk => ?_, fun k hk => ?_, fun k k' _ _ e => ?_, fun k k' _ _ => ?_,
    fun k k' hk hk' e e' => ?_, fun k k' hk hk' hne hd => ?_⟩
  · -- ne
    show 2 * k ≠ _
    rcases cases k hk with ⟨hc, -⟩ | ⟨hc, -⟩
    · rw [(wireData_B hc).2.2.1]; omega
    · rw [(wireData_T hc).2.2.1]; omega
  · -- pxy
    rcases cases k hk with ⟨hc, -⟩ | ⟨hc, -⟩
    · rw [(wireData_B hc).1, (wireData_B hc).2.1]; decide
    · rw [(wireData_T hc).1, (wireData_T hc).2.1]; decide
  · -- wire_two
    show (if (2 * k) % 2 = 0 then V ((2 * k) / 2) else (T.disjointUnion B) ((2 * k) / 2)).map
      Sigma.fst = some 2
    rw [ite_eq_left (by omega), show 2 * k / 2 = k by omega]
    exact wireStar_two (hw k hk)
  · -- x_ref
    show (Gl V (T.disjointUnion B)).rayRef (2 * k) _ = _
    rw [gl_refV]
    rcases cases k hk with ⟨hc, -⟩ | ⟨hc, -⟩
    · rw [(wireData_B hc).1, (wireData_B hc).2.2.2.1]
      exact (hw k hk).2.2.1
    · rw [(wireData_T hc).1, (wireData_T hc).2.2.2.1]
      exact (hw k hk).2.1
  · -- y_ref
    show (Gl V (T.disjointUnion B)).rayRef (2 * k) _ = _
    rw [gl_refV]
    rcases cases k hk with ⟨hc, -⟩ | ⟨hc, -⟩
    · rw [(wireData_B hc).2.1, (wireData_B hc).2.2.2.2.1]
      exact (hw k hk).2.1
    · rw [(wireData_T hc).2.1, (wireData_T hc).2.2.2.2.1]
      exact (hw k hk).2.2.1
  · -- link
    rcases cases k hk with ⟨hc, hm⟩ | ⟨hc, ht, -⟩
    · rw [(wireData_B hc).2.2.2.1, (wireData_B hc).2.2.2.2.2]
      exact (dual_ray_iff plainTerm_X (loc_ray F.member.loc hm).1).mpr ⟨rfl, rfl, unif_X _⟩
    · rw [(wireData_T hc).2.2.2.1, (wireData_T hc).2.2.2.2.2]
      exact (dual_ray_iff plainTerm_X (loc_ray F.test.loc ht).1).mpr
        ⟨(Bool.not_not _).symm, rfl, unif_X _⟩
  · -- x_hasVar
    rcases cases k hk with ⟨hc, -⟩ | ⟨hc, -⟩
    · rw [(wireData_B hc).2.2.2.1]; exact hasVar_ray_X.mpr rfl
    · rw [(wireData_T hc).2.2.2.1]; exact hasVar_ray_X.mpr rfl
  · -- x_vars
    intro v hv
    rcases cases k hk with ⟨hc, -⟩ | ⟨hc, -⟩
    · rw [(wireData_B hc).2.2.2.1] at hv; exact hasVar_ray_X.mp hv
    · rw [(wireData_T hc).2.2.2.1] at hv; exact hasVar_ray_X.mp hv
  · -- y_vars
    intro v hv
    rcases cases k hk with ⟨hc, -⟩ | ⟨hc, -⟩
    · rw [(wireData_B hc).2.2.2.2.1] at hv; exact hasVar_ray_X.mp hv
    · rw [(wireData_T hc).2.2.2.2.1] at hv; exact hasVar_ray_X.mp hv
  · -- plain
    rcases cases k hk with ⟨-, hm⟩ | ⟨-, ht, -⟩
    · exact (loc_ray F.member.loc hm).1
    · exact (loc_ray F.test.loc ht).1
  · -- link_eq
    rcases cases k hk with ⟨hc, hm⟩ | ⟨hc, ht, -⟩
    · rw [(wireData_B hc).2.2.2.1, (wireData_B hc).2.2.2.2.2]
      exact link_eq_ray _ _ _ (loc_ray F.member.loc hm).1
    · rw [(wireData_T hc).2.2.2.1, (wireData_T hc).2.2.2.2.2]
      exact link_eq_ray _ _ _ (loc_ray F.test.loc ht).1
  · -- identification
    intro j s hd
    have hyref : (Gl V (T.disjointUnion B)).rayRef (2 * k) ((wireData V T M S₁ σ r).py k) =
        some ((wireData V T M S₁ σ r).y k) := by
      rw [gl_refV]
      rcases cases k hk with ⟨hc, -⟩ | ⟨hc, -⟩
      · rw [(wireData_B hc).2.1, (wireData_B hc).2.2.2.2.1]
        exact (hw k hk).2.1
      · rw [(wireData_T hc).2.1, (wireData_T hc).2.2.2.2.1]
        exact (hw k hk).2.2.1
    rcases gl_links F.vside hY (a := (2 * k, (wireData V T M S₁ σ r).py k))
      (b := (j, s.index.val)) ⟨_, _, hyref, s.rayRef_eq, hd⟩ with H | H
    · obtain ⟨ℓ', k₀, p₀, k', p', w, t', hv0, hy0, hu, e1, e2⟩ := H
      simp only [Prod.mk.injEq] at e1 e2
      obtain ⟨hk0, hp0⟩ := e1
      obtain ⟨hj, hp'⟩ := e2
      have hk0' : k = k₀ := by omega
      subst hk0'
      rw [← hp0] at hv0
      have hs : s.value = ray (!σ ℓ') ℓ' t' := by
        have h1 : (Gl V (T.disjointUnion B)).rayRef (2 * k' + 1) p' = some s.value := by
          rw [← hj, ← hp']
          exact s.rayRef_eq
        rw [gl_refT, hy0] at h1
        exact (Option.some.inj h1).symm
      rcases cases k hk with ⟨hc, hm⟩ | ⟨hc, -, hnm⟩
      · rw [(wireData_B hc).2.1, (hw k hk).2.1] at hv0
        obtain ⟨-, rfl, rfl⟩ := ray_inj (Option.some.inj hv0)
        rcases gl_ref (V := T) (T := B) hy0 with ⟨-, hT0⟩ | ⟨-, hB0⟩
        · rw [hs]
          show Dual selectStable (wireFusedRay ((wireData V T M S₁ σ r).y k) (wc V T M S₁ σ r k).2.2.2) _
          rw [(wireData_B hc).2.2.2.2.1, fusedRay_ray]
          exact (dual_ray_iff (loc_ray F.member.loc hm).1 (loc_ray F.test.loc hT0).1).mpr
            ⟨(Bool.not_not _).symm, rfl, (hA' _ _ _ _ _ _ _ (hw k hk).1 hT0 hm).symm⟩
        · exact (F.apart _ (hw k hk).1 (loc_ray F.btest.loc hB0).2).elim
      · rw [(wireData_T hc).2.1, (hw k hk).2.2.1] at hv0
        obtain ⟨hσ, hℓ', -⟩ := ray_inj (Option.some.inj hv0)
        subst hℓ'
        rcases gl_ref (V := T) (T := B) hy0 with ⟨-, hT0⟩ | ⟨-, hB0⟩
        · exact (F.apart _ (loc_ray F.test.loc hT0).2 (F.rS _ (hw k hk).1)).elim
        · rw [← hσ, Bool.not_not] at hB0
          exact (hnm ⟨_, _, _, (F.reloc _ _ _ _ _ (hw k hk).1).mp hB0⟩).elim
    · exact absurd (vt_parity H).2 (by simp only; omega)
  · -- iw_inj
    change 2 * k = 2 * k' at e
    omega
  · -- iw_ne_ik
    show 2 * k ≠ _
    rcases cases k' (by assumption) with ⟨hc, -⟩ | ⟨hc, -⟩
    · rw [(wireData_B hc).2.2.1]; omega
    · rw [(wireData_T hc).2.2.1]; omega
  · -- partner_inj
    have h1 := zref k hk
    rw [e, e'] at h1
    have hz := Option.some.inj (h1.symm.trans (zref k' hk'))
    obtain ⟨b, u, hzk⟩ := zsite k hk
    obtain ⟨b', u', hzk'⟩ := zsite k' hk'
    rw [hzk, hzk'] at hz
    exact site_inj k k' hk hk' (ray_inj hz).2.1
  · -- y_apart
    obtain ⟨b, hyk⟩ := ysite k hk
    obtain ⟨b', hyk'⟩ := ysite k' hk'
    rw [hyk, hyk'] at hd
    exact hne (site_inj' k k' hk hk' ((dual_ray_iff plainTerm_X plainTerm_X).mp hd).2.1)

end Valid

/-! ### The last stage and `T ⊎ M` -/

section Final

variable {S₁ S₂ : StableSite → Prop} {σ : StableSite → Bool} {r : StableSite → StableSite}
  {V T B M : RawConstellation signature}

/-- The rays of `∅ ⊎ (T ⊎ M)`, by kind. -/
theorem psi_ref_cases {n p : Nat} {v : Term signature}
    (h : (Gl (emptyConstellation signature) (T.disjointUnion M)).rayRef n p = some v) :
    (n % 4 = 1 ∧ T.rayRef (n / 4) p = some v) ∨ (n % 4 = 3 ∧ M.rayRef (n / 4) p = some v) := by
  rcases gl_ref h with ⟨-, h⟩ | ⟨hn, h⟩
  · cases h
  · rcases gl_ref (V := T) (T := M) h with ⟨hn', h⟩ | ⟨hn', h⟩
    · exact .inl ⟨by omega, by rw [show n / 4 = n / 2 / 2 by omega]; exact h⟩
    · exact .inr ⟨by omega, by rw [show n / 4 = n / 2 / 2 by omega]; exact h⟩

theorem psiT (j q : Nat) :
    (Gl (emptyConstellation signature) (T.disjointUnion M)).rayRef (4 * j + 1) q = T.rayRef j q :=
  refT (V := emptyConstellation signature) (T := T) (B := M) j q

theorem psiM (j q : Nat) :
    (Gl (emptyConstellation signature) (T.disjointUnion M)).rayRef (4 * j + 3) q = M.rayRef j q :=
  refB (V := emptyConstellation signature) (T := T) (B := M) j q

/-- **The wire chosen at the site of a member-sign ray of `M` is fused into it**: `M` has at most
one such ray at a site. -/
theorem chosen_of_member (F : WireFrame V T B M S₁ S₂ σ r) {NV : Nat} (hNV : V.SupportBelow NV)
    (hcov : ∀ ℓ, S₁ ℓ → (∃ k p t, T.rayRef k p = some (ray (!σ ℓ) ℓ t)) ∨
      ∃ k p s, M.rayRef k p = some (ray (σ ℓ) ℓ s))
    {ℓ : StableSite} (hℓ : S₁ ℓ) {j p : Nat} {u : Term signature}
    (hm : M.rayRef j p = some (ray (σ ℓ) ℓ u)) :
    ∃ k, k < NV ∧ (wireData V T M S₁ σ r).ik k = 4 * j + 3 ∧ (wireData V T M S₁ σ r).pz k = p := by
  obtain ⟨k, hw⟩ := F.cover ℓ hℓ
  have hk : k < NV := hNV k (occ_of_rayRef hw.2.1)
  have hs : wsite V S₁ σ r k = ℓ := wsite_eq hw
  refine ⟨k, hk, ?_⟩
  rcases wc_cases (V := V) (r := r) hcov k (hs ▸ hℓ) with ⟨hc, hm'⟩ | ⟨-, -, hnm⟩
  · rw [hs] at hm'
    have e := F.member.uniq (ℓ := ℓ) (by rw [Bool.not_not]; exact hm')
      (by rw [Bool.not_not]; exact hm)
    simp only [Prod.mk.injEq] at e
    rw [(wireData_B hc).2.2.1]
    exact ⟨by rw [e.1], e.2⟩
  · rw [hs] at hnm
    exact (hnm ⟨_, _, _, hm⟩).elim

/-- **In the last stage, a ray of the test sign at a relocated site has no partner**: the rays
of the member sign there were `B`'s, and are fused back to their sites. -/
theorem last_unlinked (F : WireFrame V T B M S₁ S₂ σ r) {NV : Nat} (hNV : V.SupportBelow NV)
    (hall : ∀ k, k < NV → (V k).isSome) (g : Term signature → Term signature)
    (hBg : B = M.mapRays g) (hg_ray : ∀ b ℓ t, S₁ ℓ → g (ray b ℓ t) = ray b (r ℓ) t)
    (hg_plain : ∀ p, PlainTerm p → g p = p)
    (hA' : ∀ ℓ k p t k' p' s, S₁ ℓ → T.rayRef k p = some (ray (!σ ℓ) ℓ t) →
      M.rayRef k' p' = some (ray (σ ℓ) ℓ s) → Unif t s)
    (hcov : ∀ ℓ, S₁ ℓ → (∃ k p t, T.rayRef k p = some (ray (!σ ℓ) ℓ t)) ∨
      ∃ k p s, M.rayRef k p = some (ray (σ ℓ) ℓ s))
    {ℓ : StableSite} (hℓ : S₁ ℓ) {u : Term signature} (hu : PlainTerm u)
    (b : Nat × Nat) (w : Term signature)
    (hw : ((wireData V T M S₁ σ r).stage (Gl V (T.disjointUnion B)) NV).rayRef b.1 b.2 = some w) :
    ¬ Dual selectStable (ray (!σ ℓ) (r ℓ) u) w := by
  have hD := wireData_valid F hall hA' hcov
  have hwk : ∀ k, k < NV → WireStar V S₁ σ r k (wsite V S₁ σ r k) := fun k hk =>
    wsite_spec F (hall k hk)
  intro hd
  rcases WireData.stage_ref_cases hD (Nat.le_refl _) hw with ⟨k, hk, -, -, rfl⟩ | ⟨hnw, hnz, hv⟩
  · rcases wc_cases (V := V) (r := r) hcov k (hwk k hk).1 with ⟨hc, hm⟩ | ⟨hc, ht, -⟩
    · rw [WireData.fused, (wireData_B hc).2.2.2.2.1, fusedRay_ray] at hd
      have := ((dual_ray_iff hu (loc_ray F.member.loc hm).1).mp hd).2.1
      exact F.apart _ (this ▸ (hwk k hk).1) (F.rS ℓ hℓ)
    · rw [WireData.fused, (wireData_T hc).2.2.2.2.1, fusedRay_ray] at hd
      obtain ⟨hb, hs, -⟩ := (dual_ray_iff hu (loc_ray F.test.loc ht).1).mp hd
      have hℓk := F.rinj _ _ hℓ (hwk k hk).1 hs
      rw [hℓk, Bool.not_not] at hb
      exact bool_ne_not _ hb.symm
  · rcases gl_ref_cases hv with ⟨hn, hV⟩ | ⟨-, hT⟩ | ⟨hn, hB⟩
    · have hk : b.1 / 2 < NV := hNV _ (occ_of_rayRef hV)
      exact hnw (b.1 / 2) hk (show b.1 = 2 * (b.1 / 2) by omega)
    · rcases F.test.loc _ _ _ hT with ⟨b', ℓ', u', hℓ', hu', rfl⟩ | hp
      · have := ((dual_ray_iff hu hu').mp hd).2.1
        exact F.apart _ (this ▸ hℓ') (F.rS ℓ hℓ)
      · exact not_dual_plain_right hp hd
    · rw [hBg, rayRef_mapRays] at hB
      obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.mp hB
      rcases F.member.loc _ _ _ hm with ⟨b', ℓ', u', hℓ', hu', rfl⟩ | hp
      · rw [hg_ray _ _ _ hℓ'] at hd
        obtain ⟨hb, hs, -⟩ := (dual_ray_iff hu hu').mp hd
        have hℓe := F.rinj _ _ hℓ hℓ' hs
        subst hℓe
        have hb' : b' = σ ℓ := by rw [← Bool.not_not b', ← hb, Bool.not_not]
        subst hb'
        obtain ⟨k, hk, hik, hpz⟩ := chosen_of_member F hNV hcov hℓ hm
        exact hnz k hk ⟨by rw [hik]; omega, hpz.symm⟩
      · rw [hg_plain _ hp] at hd
        exact not_dual_plain_right hp hd

/-- **In `∅ ⊎ (T ⊎ M)`, `T`'s ray of the test sign at a site where `M` has no ray of the member
sign has no partner**: `T`'s own rays of the member sign there do not unify with it. -/
theorem psi_unlinked_T (F : WireFrame V T B M S₁ S₂ σ r) {ℓ : StableSite}
    (hnm : ¬ ∃ j q s, M.rayRef j q = some (ray (σ ℓ) ℓ s)) {j q : Nat} {t : Term signature}
    (ht : T.rayRef j q = some (ray (!σ ℓ) ℓ t)) (b : Nat × Nat) (w : Term signature)
    (hw : (Gl (emptyConstellation signature) (T.disjointUnion M)).rayRef b.1 b.2 = some w) :
    ¬ Dual selectStable (ray (!σ ℓ) ℓ t) w := by
  intro hd
  have pt := (loc_ray F.test.loc ht).1
  rcases psi_ref_cases hw with ⟨-, hT⟩ | ⟨-, hM⟩
  · rcases F.test.loc _ _ _ hT with ⟨b', ℓ', u, -, hu, rfl⟩ | hp
    · obtain ⟨hb, rfl, hun⟩ := (dual_ray_iff pt hu).mp hd
      have hb' : b' = σ ℓ := by rw [← Bool.not_not b', ← hb, Bool.not_not]
      subst hb'
      exact F.test.free ht hT hun
    · exact not_dual_plain_right hp hd
  · rcases F.member.loc _ _ _ hM with ⟨b', ℓ', u, -, hu, rfl⟩ | hp
    · obtain ⟨hb, rfl, -⟩ := (dual_ray_iff pt hu).mp hd
      have hb' : b' = σ ℓ := by rw [← Bool.not_not b', ← hb, Bool.not_not]
      subst hb'
      exact hnm ⟨_, _, _, hM⟩
    · exact not_dual_plain_right hp hd

/-- **In `∅ ⊎ (T ⊎ M)`, `M`'s ray of the test sign has no partner**: `T` has no ray of the member
sign beside it (Part A), and `M`'s own rays of the member sign do not unify with it. -/
theorem psi_unlinked_M (F : WireFrame V T B M S₁ S₂ σ r)
    (hA : ∀ ℓ k p t k' p' s, S₁ ℓ → T.rayRef k p = some (ray (σ ℓ) ℓ t) →
      M.rayRef k' p' = some (ray (!σ ℓ) ℓ s) → False)
    {ℓ : StableSite} (hℓ : S₁ ℓ) {j q : Nat} {t : Term signature}
    (hm : M.rayRef j q = some (ray (!σ ℓ) ℓ t)) (b : Nat × Nat) (w : Term signature)
    (hw : (Gl (emptyConstellation signature) (T.disjointUnion M)).rayRef b.1 b.2 = some w) :
    ¬ Dual selectStable (ray (!σ ℓ) ℓ t) w := by
  intro hd
  have pt := (loc_ray F.member.loc hm).1
  rcases psi_ref_cases hw with ⟨-, hT⟩ | ⟨-, hM⟩
  · rcases F.test.loc _ _ _ hT with ⟨b', ℓ', u, -, hu, rfl⟩ | hp
    · obtain ⟨hb, rfl, -⟩ := (dual_ray_iff pt hu).mp hd
      have hb' : b' = σ ℓ := by rw [← Bool.not_not b', ← hb, Bool.not_not]
      subst hb'
      exact hA ℓ _ _ _ _ _ _ hℓ hT hm
    · exact not_dual_plain_right hp hd
  · rcases F.member.loc _ _ _ hM with ⟨b', ℓ', u, -, hu, rfl⟩ | hp
    · obtain ⟨hb, rfl, hun⟩ := (dual_ray_iff pt hu).mp hd
      have hb' : b' = σ ℓ := by rw [← Bool.not_not b', ← hb, Bool.not_not]
      subst hb'
      exact F.member.free (ℓ := ℓ) (by rw [Bool.not_not]; exact hM) hm hun.symm
    · exact not_dual_plain_right hp hd

/-- **The last stage corresponds link for link to `∅ ⊎ (T ⊎ M)`**: at each position the rays are
equal, except a test-sign ray, of `T` fused to a relocated site or of `B` left at one, which has
no partner on either side. -/
theorem last_correspondence (F : WireFrame V T B M S₁ S₂ σ r) {NV : Nat}
    (hNV : V.SupportBelow NV) (hall : ∀ k, k < NV → (V k).isSome)
    (g : Term signature → Term signature) (hBg : B = M.mapRays g)
    (hg_ray : ∀ b ℓ t, S₁ ℓ → g (ray b ℓ t) = ray b (r ℓ) t)
    (hg_plain : ∀ p, PlainTerm p → g p = p)
    (hA : ∀ ℓ k p t k' p' s, S₁ ℓ → T.rayRef k p = some (ray (σ ℓ) ℓ t) →
      M.rayRef k' p' = some (ray (!σ ℓ) ℓ s) → False)
    (hA' : ∀ ℓ k p t k' p' s, S₁ ℓ → T.rayRef k p = some (ray (!σ ℓ) ℓ t) →
      M.rayRef k' p' = some (ray (σ ℓ) ℓ s) → Unif t s)
    (hcov : ∀ ℓ, S₁ ℓ → (∃ k p t, T.rayRef k p = some (ray (!σ ℓ) ℓ t)) ∨
      ∃ k p s, M.rayRef k p = some (ray (σ ℓ) ℓ s)) :
    ((wireData V T M S₁ σ r).stage (Gl V (T.disjointUnion B)) NV).LinkCorrespondence
      (Gl (emptyConstellation signature) (T.disjointUnion M)) selectStable selectStable := by
  have hD := wireData_valid F hall hA' hcov
  have hwk : ∀ k, k < NV → WireStar V S₁ σ r k (wsite V S₁ σ r k) := fun k hk =>
    wsite_spec F (hall k hk)
  refine linkCorrespondence_of_unlinkable (fun n => ?_) (fun n p v v' hv hv' => ?_)
  · -- the shapes
    rw [WireData.stage_shape]
    show _ = (if n % 2 = 0 then emptyConstellation signature (n / 2)
      else (T.disjointUnion M) (n / 2)).map Sigma.fst
    by_cases hn : n % 2 = 0
    · rw [ite_eq_left hn]
      by_cases hk : n / 2 < NV
      · rw [ite_eq_left ⟨n / 2, hk, show n = 2 * (n / 2) by omega⟩]
        rfl
      · rw [ite_eq_right (fun ⟨k, hk', e⟩ => hk (by
          have e' : n = 2 * k := e
          omega))]
        show (if n % 2 = 0 then V (n / 2) else (T.disjointUnion B) (n / 2)).map Sigma.fst = _
        rw [ite_eq_left hn]
        cases hVn : V (n / 2) with
        | none => rfl
        | some _ => exact absurd (hNV _ (by rw [hVn]; rfl)) hk
    · rw [ite_eq_right hn, ite_eq_right (fun ⟨k, _, e⟩ => hn (by
        have e' : n = 2 * k := e
        omega))]
      show (if n % 2 = 0 then V (n / 2) else (T.disjointUnion B) (n / 2)).map Sigma.fst = _
      rw [ite_eq_right hn]
      show (if n / 2 % 2 = 0 then T (n / 2 / 2) else B (n / 2 / 2)).map Sigma.fst =
        (if n / 2 % 2 = 0 then T (n / 2 / 2) else M (n / 2 / 2)).map Sigma.fst
      by_cases hm : n / 2 % 2 = 0
      · rw [ite_eq_left hm, ite_eq_left hm]
      · rw [ite_eq_right hm, ite_eq_right hm, hBg]
        show (Option.map (RawStar.mapRays g) (M (n / 2 / 2))).map Sigma.fst = _
        cases M (n / 2 / 2) <;> rfl
  · -- the rays
    rcases WireData.stage_ref_cases hD (Nat.le_refl _) hv with ⟨k, hk, hik, hpz, rfl⟩ |
      ⟨hnw, hnz, hΦ⟩
    · rcases wc_cases (V := V) (r := r) hcov k (hwk k hk).1 with ⟨hc, hm⟩ | ⟨hc, ht, hnm⟩
      · left
        rw [(wireData_B hc).2.2.1] at hik
        rw [hik, hpz, psiM] at hv'
        rw [WireData.fused, (wireData_B hc).2.2.2.2.1, fusedRay_ray]
        exact (Option.some.inj (hm.symm.trans hv'))
      · right
        rw [(wireData_T hc).2.2.1] at hik
        rw [hik, hpz, psiT] at hv'
        have hv'' := Option.some.inj (ht.symm.trans hv')
        subst hv''
        rw [WireData.fused, (wireData_T hc).2.2.2.2.1, fusedRay_ray]
        exact ⟨last_unlinked F hNV hall g hBg hg_ray hg_plain hA' hcov (hwk k hk).1
          (loc_ray F.test.loc ht).1, psi_unlinked_T F hnm ht⟩
    · rcases gl_ref_cases hΦ with ⟨hn, hV⟩ | ⟨hn, hT⟩ | ⟨hn, hB⟩
      · exact (hnw (n / 2) (hNV _ (occ_of_rayRef hV)) (show n = 2 * (n / 2) by omega)).elim
      · left
        rw [show n = 4 * (n / 4) + 1 by omega, psiT] at hv'
        exact Option.some.inj (hT.symm.trans hv')
      · rw [show n = 4 * (n / 4) + 3 by omega, psiM] at hv'
        rw [hBg, rayRef_mapRays, hv'] at hB
        have hvg := (Option.some.inj hB).symm
        subst hvg
        rcases F.member.loc _ _ _ hv' with ⟨b', ℓ', u', hℓ', hu', rfl⟩ | hp
        · rw [hg_ray _ _ _ hℓ']
          cases hb : b' == σ ℓ' with
          | true =>
              have hb' : b' = σ ℓ' := beq_iff_eq.mp hb
              subst hb'
              obtain ⟨k, hk, hik, hpz⟩ := chosen_of_member F hNV hcov hℓ' hv'
              exact (hnz k hk ⟨by rw [hik]; omega, hpz.symm⟩).elim
          | false =>
              have hb' : b' = !σ ℓ' := by
                cases b' <;> cases h : σ ℓ' <;> simp_all
              subst hb'
              right
              exact ⟨last_unlinked F hNV hall g hBg hg_ray hg_plain hA' hcov hℓ' hu',
                psi_unlinked_M F hA hℓ' hv'⟩
        · left
          exact hg_plain _ hp

end Final

/-! ## C. Identity soundness, without joint solvability -/

section Soundness

variable {S₁ S₂ : StableSite → Prop} {σ : StableSite → Bool} {r : StableSite → StableSite}
  {V T B M : RawConstellation signature}

/-- **Wire elimination keeps one class, with no solving family** (`wire_glue` without its `κ`).
With the wires of a frame, `T` a test side at `S₁` and `B` the relocation of `M` at `S₂`: if
`M ⊎ T` is in `𝒰ᵒ` with one class, no wrong-sign pair coexists (`hA`, Part A), the right-sign
pairs unify (`hA'`, `right_links`) and every wire has a partner (`hcov`, coverage), then
`V ⊎ (T ⊎ B)` is in `𝒰ᵒ` with one class. The wires are fused one after another
(`wireData_valid`, `WireData.singleClass_iff`), each by the library's `WireFusion`, and the last
stage corresponds link for link to `T ⊎ M` up to positions (`last_correspondence`). -/
theorem wire_glue_fused (F : WireFrame V T B M S₁ S₂ σ r) {NV : Nat} (hNV : V.SupportBelow NV)
    (hall : ∀ k, k < NV → (V k).isSome) (g : Term signature → Term signature)
    (hBg : B = M.mapRays g) (hg_ray : ∀ b ℓ t, S₁ ℓ → g (ray b ℓ t) = ray b (r ℓ) t)
    (hg_plain : ∀ p, PlainTerm p → g p = p)
    (hUT : OU S₁ T) (hUB : OU S₂ B) (hMT : OOneAt S₁ M T)
    (hA : ∀ ℓ k p t k' p' s, S₁ ℓ → T.rayRef k p = some (ray (σ ℓ) ℓ t) →
      M.rayRef k' p' = some (ray (!σ ℓ) ℓ s) → False)
    (hA' : ∀ ℓ k p t k' p' s, S₁ ℓ → T.rayRef k p = some (ray (!σ ℓ) ℓ t) →
      M.rayRef k' p' = some (ray (σ ℓ) ℓ s) → Unif t s)
    (hcov : ∀ ℓ, S₁ ℓ → (∃ k p t, T.rayRef k p = some (ray (!σ ℓ) ℓ t)) ∨
      ∃ k p s, M.rayRef k p = some (ray (σ ℓ) ℓ s)) :
    OU (sitesUnion S₁ S₂) (Gl V (T.disjointUnion B)) ∧
      (Gl V (T.disjointUnion B)).SingleClass selectStable := by
  have hY : PreTest (T.disjointUnion B) (sitesUnion S₁ S₂) σ :=
    PreTest.union F.test F.btest (fun ℓ h₁ h₂ => F.apart ℓ h₁ h₂) fun _ h => h
  have hD := wireData_valid F hall hA' hcov
  have hcorr := last_correspondence F hNV hall g hBg hg_ray hg_plain hA hA' hcov
  have e : (Gl (emptyConstellation signature) (T.disjointUnion M)).PresentationEquiv
      (M.disjointUnion T) :=
    (RawConstellation.disjointUnion_comm _ _).trans
      ((RawConstellation.disjointUnion_empty_right _).trans
        (RawConstellation.disjointUnion_comm _ _))
  have hsc : (Gl V (T.disjointUnion B)).SingleClass selectStable :=
    (WireData.singleClass_iff hD (Nat.le_refl _)).mpr
      ((singleClass_iff_of_linkCorrespondence hcorr).mpr
        (hMT.2.of_presentationEquiv e.symm))
  have hfin : (Gl V (T.disjointUnion B)).FiniteClasses selectStable :=
    (WireData.finiteClasses_iff hD (Nat.le_refl _)).mpr
      ((finiteClasses_iff_of_linkCorrespondence hcorr).mpr
        (hMT.1.1.2.2.of_presentationEquiv e.symm))
  obtain ⟨NT, hNT⟩ := hUT.1.1
  obtain ⟨NB, hNB⟩ := hUB.1.1
  exact ⟨⟨⟨⟨_, supp_union hNV (supp_union hNT hNB)⟩, gl_partner F.vside hY, hfin⟩,
    gl_loc F.vside hY⟩, hsc⟩

/-- **The identity's gluing against one test of each side, with no joint solvability**:
`identity_glue` without `JointlySolved`. `B` is a relocated member `M` (`oitests_dual_reloc`);
Part A (`no_new_links`), `right_links` and signed coverage
(`ProbeV0Coverage.identity_coverage`) are the hypotheses of `wire_glue_fused`. -/
theorem identity_glue_fused (C : Formula) {w w' : SequentVertex} {ρ : SiteRelocation}
    (h : Moves ρ w w') (hww : ∀ ℓ, Below w ℓ → ¬ Below w' ℓ)
    {T B : RawConstellation signature} (hT : oitests C w T) (hB : oitests C.dual w' B) :
    OU (sitesUnion (formulaSites C w) (formulaSites C.dual w'))
        (Gl (idVehicle C w ρ) (T.disjointUnion B)) ∧
      (Gl (idVehicle C w ρ) (T.disjointUnion B)).SingleClass selectStable := by
  have hB' := hB
  rw [oitests_dual_reloc C h] at hB'
  obtain ⟨M, hM, rfl⟩ := hB'
  have F := id_frame C h hww hT hM hB
  refine wire_glue_fused F (idVehicle_support C w ρ)
    (fun k hk => (idVehicle_occ k).mpr ⟨_, List.getElem?_eq_getElem hk⟩) ρ.ray rfl
    (fun b ℓ t _ => reloc_ray ρ b ℓ t) (fun p hp => ρ.ray_plain hp) hT.1 hB.1 (hT.2 M hM) ?_ ?_ ?_
  · intro ℓ k p t k' p' s hℓ ht hs
    rw [idSign_left hℓ] at ht hs
    exact no_new_links C w hT hM hℓ ht hs
  · intro ℓ k p t k' p' s hℓ ht hs
    rw [idSign_left hℓ] at ht hs
    exact right_links C w hT hM hℓ ht hs
  · intro ℓ hℓ
    rw [idSign_left hℓ]
    rcases ProbeV0Coverage.identity_coverage C h hℓ hT hB with ⟨k, p, t, ht⟩ | hB2
    · exact .inl ⟨k, p, t, ht⟩
    · rw [ProbeV0Coverage.sg_dual_reloc h hℓ] at hB2
      obtain ⟨k, p, s, hs⟩ :=
        (ProbeV0Coverage.hasSignedRayAt_relocate (ρ := ρ) (ointerp_sub C w M hM).2 _ ℓ).mp hB2
      exact .inr ⟨k, p, s, hs⟩

/-- **Identity soundness for every formula** (`identity_osequent` without `JointlySolved`): the
identity vehicle `V_C`, one wire per leaf, is in `⟦⊢ C, C^⊥⟧ᵒ` (`osequent`), in the reconstructed
universe `𝒰ᵒ`. -/
theorem identity_osequent_fused (C : Formula) :
    osequent [C, C.dual] (idVehicle C r₀ (swapRel 0 1)) := by
  have hS : ∀ ℓ, sitesUnion (formulaSites C r₀) (formulaSites C.dual r₁) ℓ →
      placedSites (rootPlacement [C, C.dual] 0) ℓ := fun ℓ h => h.elim
    (fun h => ⟨(C, r₀), List.mem_cons_self, h⟩)
    (fun h => ⟨(C.dual, r₁), List.mem_cons_of_mem _ List.mem_cons_self, h⟩)
  refine ⟨(OU_vside (idVehicle_vside C moves_swap below_root_apart)
    (idVehicle_support C r₀ (swapRel 0 1))).of_equiv hS (.refl _), ?_⟩
  rintro _ ⟨T, _, hT, ⟨B, _, hB, rfl, rfl⟩, rfl⟩
  have hg := identity_glue_fused C moves_swap below_root_apart hT hB
  exact (show OOneAt _ (idVehicle C r₀ (swapRel 0 1)) (T.disjointUnion B) from hg).of_equiv
    ((RawConstellation.disjointUnion_comm (idVehicle C r₀ (swapRel 0 1)) (T.disjointUnion B)).trans
      (((RawConstellation.PresentationEquiv.refl T).disjointUnion
          (RawConstellation.disjointUnion_empty_right B).symm).disjointUnion
        (RawConstellation.PresentationEquiv.refl _))) hS

/-- **`V0Nested`'s `nested_osequent`, again**: the identity vehicle of `FL = (X₀ ⊗ X₁) ⅋ X₂` is
`typedN` (`idVehicle_FL`), so `⊢ Γn` holds of it by `identity_osequent_fused`. -/
theorem nested_osequent_fused : osequent Γn typedN :=
  idVehicle_FL ▸ identity_osequent_fused FL

end Soundness

end TranscendentalSyntax.MLL.ProbeV0WireIdentity
