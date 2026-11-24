import Probe.TreeExecutionStructure
import TranscendentalSyntax.DependencyContractionLift
import TranscendentalSyntax.ProofStructureTestClasses

/-!
# Probe (#58, C3, track C): the contraction of `R ⊎ u` to `Fr ⊎ u`

Research probe, never merged. In the model's located setting: `R` and `u` located, `B₁` the
colours of a set `L₁` of sites (`siteColours L₁`), `u` with no ray of `B₁`, and `R` a solvable
forest for `B₁` (`SolvableForest`). Write `F = R ⊎ u`, `Fr = R.freeRayExecution B₁` (the library's
free-ray presentation: at each class, the free rays of `R` themselves), `Hc = Fr ⊎ u`, and
`G = Ψ ⊎ u` for the contracted constellation `Ψ = contracted hMGU R B₁` of C1.

- **`F` contracts to `Hc`** (`contraction`): the internal colours are `B₁`, each class's tree of
  internal links goes to its star, and each external ray to its free ray (`refF`, `starF`). Every
  link of `Hc` lifts (`lifts`) and each class is connected (`connected`), so the library's
  `Contraction.dependencyAcyclic_iff` makes `F` acyclic exactly when `Hc` is (`acyclic_iff`).
- **Partners and reach pass along the contraction**: at most one partner from `F` to `Hc`
  (`hc_atMostOnePartner`) and back, given at most one partner of `R` for `B₁`
  (`f_atMostOnePartner`); reach both ways (`hc_linkReach`, `f_linkReach`).
- **`G` and `Hc` have rays at the same references, those of `G` plain instances of those of `Hc`**
  (`g_rayRef_of_hc`, `hc_rayRef_of_g`, `isSome_g_iff`), so every link of `G` is one of `Hc`
  (`hc_linkedRefs_of_g`). Links included at the same references carry at most one partner, reach
  and acyclicity (`atMostOnePartner_of_linkedRefs`, `linkReach_of_linkedRefs`,
  `dependencyAcyclic_of_linkedRefs`).
- **No lost link from connectivity and acyclicity** (`linkedRefs_of_connected_of_acyclic`): if the
  links of `G` are links of an acyclic `Hc` at the same references, and `G` is connected, every link
  of `Hc` is one of `G`: a missing one would close a cycle of `Hc` (the library's
  `DependencyAcyclic.not_linkReach_of_omitted_link`).
- **The principal instances** (`thetaF`, `g_rayRef_refF`): an external ray of `R ⊎ u` has in `G`,
  at its contracted reference, its instance under its star's principal substitution; plain instances
  of linked located rays are linked when they unify (`dual_subst_of_unify`).
- **One class bounds the support** (`supportBelow_of_singleClass`), with at most one partner and
  connectivity.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar.TreeExecution

open SourceStellar

/-! ## Unions, by reference -/

section Union

variable {σ : Signature} {Φ Ψ : RawConstellation σ}

theorem rayRef_union_even (i p : Nat) : (Φ.disjointUnion Ψ).rayRef (2 * i) p = Φ.rayRef i p := by
  rw [RawConstellation.rayRef_disjointUnion, ite_eq_left (by omega), show 2 * i / 2 = i by omega]

theorem rayRef_union_odd (k p : Nat) : (Φ.disjointUnion Ψ).rayRef (2 * k + 1) p = Ψ.rayRef k p := by
  rw [RawConstellation.rayRef_disjointUnion, ite_eq_right (by omega), show (2 * k + 1) / 2 = k by omega]

theorem rayRef_union_of_even {k p : Nat} (h : k % 2 = 0) :
    (Φ.disjointUnion Ψ).rayRef k p = Φ.rayRef (k / 2) p := by
  rw [RawConstellation.rayRef_disjointUnion, ite_eq_left h]

theorem rayRef_union_of_odd {k p : Nat} (h : k % 2 = 1) :
    (Φ.disjointUnion Ψ).rayRef k p = Ψ.rayRef (k / 2) p := by
  rw [RawConstellation.rayRef_disjointUnion, ite_eq_right (by omega)]

theorem isSome_union_of_even {k : Nat} (h : k % 2 = 0) :
    ((Φ.disjointUnion Ψ) k).isSome = (Φ (k / 2)).isSome := by
  rw [RawConstellation.disjointUnion_of_even _ _ h]

theorem isSome_union_of_odd {k : Nat} (h : k % 2 = 1) :
    ((Φ.disjointUnion Ψ) k).isSome = (Ψ (k / 2)).isSome := by
  rw [RawConstellation.disjointUnion_of_odd _ _ h]

/-- Linked references give linked stars. -/
theorem linked_of_refs {S : Bool → Nat → Prop} {a b : Nat × Nat} {v w : Term σ}
    (ha : Φ.rayRef a.1 a.2 = some v) (hb : Φ.rayRef b.1 b.2 = some w) (hd : Dual S v w) :
    Φ.Linked S a.1 b.1 := by
  obtain ⟨r, -, rfl⟩ := RawConstellation.exists_ray_of_rayRef ha
  obtain ⟨s, -, rfl⟩ := RawConstellation.exists_ray_of_rayRef hb
  exact ⟨r, s, hd⟩

/-- A union with bounded supports has bounded support. -/
theorem supportBelow_union {N N' : Nat} (hΦ : Φ.SupportBelow N) (hΨ : Ψ.SupportBelow N') :
    (Φ.disjointUnion Ψ).SupportBelow (2 * (N + N')) := by
  intro k hk
  rcases Nat.mod_two_eq_zero_or_one k with h | h
  · rw [RawConstellation.disjointUnion_of_even _ _ h] at hk
    have := hΦ _ hk
    omega
  · rw [RawConstellation.disjointUnion_of_odd _ _ h] at hk
    have := hΨ _ hk
    omega

theorem supportBelow_left {N : Nat} (h : (Φ.disjointUnion Ψ).SupportBelow N) : Φ.SupportBelow N :=
  fun i hi => by
    have := h (2 * i) (by rwa [RawConstellation.disjointUnion_even])
    omega

theorem supportBelow_right {N : Nat} (h : (Φ.disjointUnion Ψ).SupportBelow N) : Ψ.SupportBelow N :=
  fun i hi => by
    have := h (2 * i + 1) (by rwa [RawConstellation.disjointUnion_odd])
    omega

end Union

/-! ## Families with finitely many indices have bounded support -/

section Support

variable {σ : Signature}

theorem le_foldr_max_of_mem : ∀ {l : List Nat} {x : Nat}, x ∈ l → x ≤ l.foldr max 0
  | a :: l, x, h => by
      rcases List.mem_cons.mp h with rfl | h
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (le_foldr_max_of_mem h) (Nat.le_max_right _ _)

theorem supportBelow_ofFamily {ι : Type} {code : ι → Nat} {star : ι → RawStar σ} {l : List ι}
    (hl : ∀ i, i ∈ l) : (RawConstellation.ofFamily code star).SupportBelow ((l.map code).foldr max 0 + 1) := by
  intro k hk
  have hex : ∃ i, code i = k := by
    unfold RawConstellation.ofFamily at hk
    split at hk
    · assumption
    · exact absurd hk (by simp)
  obtain ⟨i, rfl⟩ := hex
  exact Nat.lt_succ_of_le (le_foldr_max_of_mem (List.mem_map_of_mem (hl i)))

/-- **One class, at most one partner and connectivity bound the support**: every star is reached
from a vertex of the class's representative, so it is at a vertex of it (saturation), and the
representative has finitely many vertices. -/
theorem supportBelow_of_singleClass {Φ : RawConstellation σ} {S : Bool → Nat → Prop}
    (hone : Φ.AtMostOnePartner S) (hsc : Φ.SingleClass S)
    (hconn : ∀ o o' : Φ.Occurrence, Φ.LinkReach S o.val o'.val) : ∃ N, Φ.SupportBelow N := by
  obtain ⟨d, -⟩ := hsc
  obtain ⟨⟨θ, hθ⟩, hsat⟩ := onRaw_facts d
  let v₀ : Fin d.onRaw.presentation.graph.vertexCount := ⟨0, d.onRaw.connected.1⟩
  refine ⟨((List.finRange d.onRaw.presentation.graph.vertexCount).map
    d.onRaw.presentation.map.vertex).foldr max 0 + 1, fun j hj => ?_⟩
  obtain ⟨v, hv⟩ : ∃ v, d.onRaw.presentation.map.vertex v = j :=
    PresentedDiagram.exists_vertex_of_reach hone d.onRaw hθ hsat rfl
      (hconn ⟨_, d.onRaw.presentation.map.vertexDefined v₀⟩ ⟨j, hj⟩)
  rw [← hv]
  exact Nat.lt_succ_of_le (le_foldr_max_of_mem (List.mem_map_of_mem (List.mem_finRange v)))

end Support

/-! ## The maps of the contraction -/

section Maps

variable {σ : Signature} {R : RawConstellation σ} {B : Bool → Nat → Prop} {N : Nat}

open Classical in
/-- **The reference of `Fr` of a free ray of `R`**: at the code of its class, at its free port
(and the reference itself elsewhere, unused). -/
noncomputable def refR (R : RawConstellation σ) (B : Bool → Nat → Prop) (a : Nat × Nat) : Nat × Nat :=
  if h : ∃ (d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) B) (q : Fin (freeCount d)),
      portRef d q = a then
    ((Classical.choose h).val.val.natCode, (Classical.choose (Classical.choose_spec h)).val)
  else a

/-- **The star of `Fr` of a star of `R`**: the code of its class. -/
noncomputable def starR (H : SolvableForest R B N) (i : Nat) : Nat :=
  if h : (R i).isSome then (classOf H ⟨i, h⟩).val.val.natCode else 0

/-- **The reference of `Fr ⊎ u` of a reference of `R ⊎ u`**: a free ray of `R` goes to its free
ray, a ray of `u` stays. -/
noncomputable def refF (R : RawConstellation σ) (B : Bool → Nat → Prop) (a : Nat × Nat) : Nat × Nat :=
  if a.1 % 2 = 0 then (2 * (refR R B (a.1 / 2, a.2)).1, (refR R B (a.1 / 2, a.2)).2) else a

/-- **The star of `Fr ⊎ u` of a star of `R ⊎ u`.** -/
noncomputable def starOcc (H : SolvableForest R B N) (i : Nat) : Nat :=
  if i % 2 = 0 then 2 * starR H (i / 2) else i

/-- **The star of `Fr ⊎ u` of a reference of `R ⊎ u`.** -/
noncomputable def starF (H : SolvableForest R B N) (a : Nat × Nat) : Nat := starOcc H a.1

variable (H : SolvableForest R B N)

include H in
theorem refR_portRef (d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) B)
    (q : Fin (freeCount d)) : refR R B (portRef d q) = (d.val.val.natCode, q.val) := by
  have h : ∃ (d' : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) B) (q' : Fin (freeCount d')),
      portRef d' q' = portRef d q := ⟨d, q, rfl⟩
  unfold refR
  rw [dite_eq_left h]
  obtain ⟨e₁, e₂⟩ := portRef_inj H (Classical.choose_spec (Classical.choose_spec h))
  exact Prod.ext (congrArg (fun d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) B =>
    d.val.val.natCode) e₁) e₂

theorem starR_eq (o : R.Occurrence) : starR H o.val = (classOf H o).val.val.natCode := by
  unfold starR
  rw [dite_eq_left o.property]

/-- **A ray of `R` with no partner is the ray of `Fr` at its reference there**, at the code of its
star's class. -/
theorem refR_of_free {a : Nat × Nat} {x : Term σ} (hx : R.rayRef a.1 a.2 = some x)
    (hno : ∀ (b : Nat × Nat) (y : Term σ), R.rayRef b.1 b.2 = some y → ¬ Dual B x y) :
    (refR R B a).1 = starR H a.1 ∧ (R.freeRayExecution B).rayRef (refR R B a).1 (refR R B a).2 = some x := by
  obtain ⟨q, hq⟩ := exists_portRef H hx hno
  rw [← hq, refR_portRef H]
  refine ⟨(starR_eq H ⟨_, RawConstellation.isSome_of_rayRef hx⟩).symm.trans
    (congrArg (starR H) (congrArg Prod.fst hq).symm), ?_⟩
  rw [freeRay_rayRef_iff]
  refine ⟨_, q, rfl, rfl, ?_⟩
  have := rayRef_portRef (classOf H ⟨a.1, RawConstellation.isSome_of_rayRef hx⟩) q
  rw [hq, hx] at this
  exact Option.some.inj this

end Maps

/-! ## The contraction -/

section Contraction

variable {L₁ L L' : StableSite → Prop} {R u : RawConstellation signature} {N : Nat}
  (H : SolvableForest R (siteColours L₁) N) (hR : Located L R) (hu : Located L' u)
  (hu₁ : u.NoSelectedRay (siteColours L₁))

/-- **An external ray of `R ⊎ u` is at its reference in `Fr ⊎ u`, at its star.** -/
theorem refF_external {a : Nat × Nat} {v : Term signature}
    (ha : (R.disjointUnion u).rayRef a.1 a.2 = some v)
    (hvI : ¬ HasSelectedColour (siteColours L₁) v) :
    (refF R (siteColours L₁) a).1 = starF H a ∧
      ((R.freeRayExecution (siteColours L₁)).disjointUnion u).rayRef (refF R (siteColours L₁) a).1
        (refF R (siteColours L₁) a).2 = some v := by
  unfold refF starF starOcc
  rcases Nat.mod_two_eq_zero_or_one a.1 with h | h
  · rw [ite_eq_left h, ite_eq_left h]
    rw [rayRef_union_of_even h] at ha
    obtain ⟨e₁, e₂⟩ := refR_of_free H (a := (a.1 / 2, a.2)) ha fun b y _ hd => hvI hd.1
    refine ⟨by rw [e₁], ?_⟩
    rw [rayRef_union_even]
    exact e₂
  · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    exact ⟨rfl, by rw [rayRef_union_of_odd h] at ha ⊢; exact ha⟩

include hu₁ in
/-- **A ray of `R ⊎ u` with a colour of `B₁` is a ray of `R`.** -/
theorem internal_even {a : Nat × Nat} {v : Term signature}
    (ha : (R.disjointUnion u).rayRef a.1 a.2 = some v)
    (hv : HasSelectedColour (siteColours L₁) v) :
    a.1 % 2 = 0 ∧ R.rayRef (a.1 / 2) a.2 = some v := by
  rw [RawConstellation.rayRef_disjointUnion] at ha
  split at ha
  · exact ⟨by assumption, ha⟩
  · exact absurd hv (NoSelectedRay.rayRef hu₁ ha)

/-- **Reach for `B₁` in `R` is internal joining in `R ⊎ u`.** -/
theorem internallyJoined_of_reach {i j : Nat} (h : R.LinkReach (siteColours L₁) i j) :
    InternallyJoined (R.disjointUnion u) selectStable (siteColours L₁) (2 * i) (2 * j) := by
  induction h with
  | refl => exact .refl _
  | @tail j k _ hl ih =>
      obtain ⟨r, s, hd⟩ := hl
      refine ih.trans (.single ⟨(2 * j, r.index.val), (2 * k, s.index.val), r.value, s.value, rfl,
        rfl, ?_, ?_, Dual.mono (siteColours_le L₁) hd, hd.1⟩)
      · rw [rayRef_union_even]; exact r.rayRef_eq
      · rw [rayRef_union_even]; exact s.rayRef_eq

include hR hu hu₁ in
/-- **`R ⊎ u` contracts to `Fr ⊎ u`**: the library's `Contraction`, with the internal colours
`B₁`. -/
theorem contraction :
    Contraction (R.disjointUnion u) selectStable (siteColours L₁)
      ((R.freeRayExecution (siteColours L₁)).disjointUnion u) selectStable
      (refF R (siteColours L₁)) (starF H) where
  closed a b v w ha hb hd hv :=
    siteColours_closed (Located.disjointUnion hR hu _ _ _ ha) (Located.disjointUnion hR hu _ _ _ hb)
      hd hv
  internal_acyclic := DependencyAcyclic.disjointUnion H.acyclic hu₁
  link a b v w ha hb hd hvI := by
    have hwI : ¬ HasSelectedColour (siteColours L₁) w := fun hw => hvI
      (siteColours_closed (Located.disjointUnion hR hu _ _ _ hb)
        (Located.disjointUnion hR hu _ _ _ ha) hd.symm hw)
    exact ⟨v, w, (refF_external H ha hvI).2, (refF_external H hb hwI).2, hd⟩
  star a v ha _ hvI := (refF_external H ha hvI).1
  same a b v w _ _ _ _ hab := by
    unfold starF
    rw [hab]
  inside a b v w ha hb hd hv := by
    have hw := siteColours_closed (Located.disjointUnion hR hu _ _ _ ha)
      (Located.disjointUnion hR hu _ _ _ hb) hd hv
    obtain ⟨ea, ha'⟩ := internal_even hu₁ ha hv
    obtain ⟨eb, hb'⟩ := internal_even hu₁ hb hw
    have hreach : R.LinkReach (siteColours L₁) (a.1 / 2) (b.1 / 2) :=
      RawConstellation.LinkReach.single (linked_of_refs (a := (a.1 / 2, a.2)) (b := (b.1 / 2, b.2))
        ha' hb' ⟨hv, hw, hd.2.2⟩)
    have hcl := (classOf_eq_iff H ⟨a.1 / 2, RawConstellation.isSome_of_rayRef ha'⟩
      ⟨b.1 / 2, RawConstellation.isSome_of_rayRef hb'⟩).mpr hreach
    unfold starF starOcc
    rw [ite_eq_left ea, ite_eq_left eb, starR_eq H ⟨a.1 / 2, RawConstellation.isSome_of_rayRef ha'⟩,
      starR_eq H ⟨b.1 / 2, RawConstellation.isSome_of_rayRef hb'⟩, hcl]
  inj a b a₀ b₀ v w v₀ w₀ ha hb _ _ _ _ hvI hwI heq := by
    unfold refF at heq
    rcases Nat.mod_two_eq_zero_or_one a.1 with h | h <;>
      rcases Nat.mod_two_eq_zero_or_one b.1 with h' | h'
    · rw [ite_eq_left h, ite_eq_left h'] at heq
      rw [rayRef_union_of_even h] at ha
      rw [rayRef_union_of_even h'] at hb
      obtain ⟨q, hq⟩ := exists_portRef H (a := (a.1 / 2, a.2)) ha fun _ _ _ hd => hvI hd.1
      obtain ⟨q', hq'⟩ := exists_portRef H (a := (b.1 / 2, b.2)) hb fun _ _ _ hd => hwI hd.1
      have e : refR R (siteColours L₁) (a.1 / 2, a.2) = refR R (siteColours L₁) (b.1 / 2, b.2) := by
        simp only [Prod.mk.injEq] at heq
        exact Prod.ext (by omega) heq.2
      rw [← hq, ← hq', refR_portRef H, refR_portRef H] at e
      simp only [Prod.mk.injEq] at e
      have ed := RayInjectiveCorrectSaturatedDiagram.natCode_injective e.1
      generalize hda : classOf H ⟨a.1 / 2, RawConstellation.isSome_of_rayRef ha⟩ = da at q hq ed e
      generalize hdb : classOf H ⟨b.1 / 2, RawConstellation.isSome_of_rayRef hb⟩ = db at q' hq' ed e
      subst ed
      have eq : q = q' := Fin.ext e.2
      subst eq
      have := hq.symm.trans hq'
      simp only [Prod.mk.injEq] at this
      exact Prod.ext (by omega) this.2
    · rw [ite_eq_left h, ite_eq_right (by omega)] at heq
      have := congrArg Prod.fst heq
      simp only at this
      omega
    · rw [ite_eq_right (by omega), ite_eq_left h'] at heq
      have := congrArg Prod.fst heq
      simp only at this
      omega
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)] at heq
      exact heq

include H in
/-- **The free rays of `Fr ⊎ u` come from rays of `R ⊎ u`**, at the references `refF` sends to
them. -/
theorem exists_origin {c : Nat × Nat} {x : Term signature}
    (hc : ((R.freeRayExecution (siteColours L₁)).disjointUnion u).rayRef c.1 c.2 = some x) :
    ∃ a : Nat × Nat, (R.disjointUnion u).rayRef a.1 a.2 = some x ∧ refF R (siteColours L₁) a = c ∧
      (c.1 % 2 = 0 → a.1 % 2 = 0 ∧ ∃ (d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R)
        (siteColours L₁)) (q : Fin (freeCount d)), portRef d q = (a.1 / 2, a.2)) := by
  rcases Nat.mod_two_eq_zero_or_one c.1 with h | h
  · rw [rayRef_union_of_even h] at hc
    obtain ⟨d, q, hd, hq, rfl⟩ := freeRay_rayRef_iff.mp hc
    refine ⟨(2 * (portRef d q).1, (portRef d q).2), ?_, ?_, fun _ => ⟨by omega, d, q, ?_⟩⟩
    · rw [rayRef_union_even]
      exact rayRef_portRef d q
    · unfold refF
      rw [ite_eq_left (by simp), show 2 * (portRef d q).1 / 2 = (portRef d q).1 by omega]
      rw [show ((portRef d q).1, (portRef d q).2) = portRef d q from rfl, refR_portRef H]
      exact Prod.ext (by simp only; omega) hq
    · simp only [show 2 * (portRef d q).1 / 2 = (portRef d q).1 by omega]
  · refine ⟨c, ?_, ?_, fun h' => absurd h' (by omega)⟩
    · rw [rayRef_union_of_odd h] at hc ⊢
      exact hc
    · unfold refF
      rw [ite_eq_right (by omega)]

include H hR hu hu₁ in
/-- **Every link of `Fr ⊎ u` lifts** to a link of `R ⊎ u` between external rays: its rays are free
rays of `R` or rays of `u`, and a ray of `B₁` among them would have no partner. -/
theorem lifts :
    Contraction.Lifts (R.disjointUnion u) selectStable (siteColours L₁)
      ((R.freeRayExecution (siteColours L₁)).disjointUnion u) selectStable
      (refF R (siteColours L₁)) := by
  intro a' b' v' w' ha' hb' hd'
  obtain ⟨a, ha, hfa, hea⟩ := exists_origin H ha'
  obtain ⟨b, hb, hfb, heb⟩ := exists_origin H hb'
  refine ⟨a, b, v', w', ha, hb, hd', fun hv => ?_, hfa, hfb⟩
  have hw := siteColours_closed (Located.disjointUnion hR hu _ _ _ ha)
    (Located.disjointUnion hR hu _ _ _ hb) hd' hv
  obtain ⟨ea, ha₂⟩ := internal_even hu₁ ha hv
  obtain ⟨eb, hb₂⟩ := internal_even hu₁ hb hw
  have ea' : a'.1 % 2 = 0 := by
    rw [← hfa]; unfold refF; rw [ite_eq_left ea]; simp only; omega
  obtain ⟨-, d, q, hq⟩ := hea ea'
  have ha₃ : R.rayRef (portRef d q).1 (portRef d q).2 = some v' := by
    rw [hq]
    exact ha₂
  exact noPartner_portRef d q ha₃ (b := (b.1 / 2, b.2)) hb₂ ⟨hv, hw, hd'.2.2⟩

/-- **Each class is connected**: two external rays whose stars go to one star of `Fr ⊎ u` are at
stars joined by internal links. -/
theorem connected :
    Contraction.Connected (R.disjointUnion u) selectStable (siteColours L₁) (starF H) := by
  intro a b v w ha hb _ _ _ _ hc
  unfold starF starOcc at hc
  rcases Nat.mod_two_eq_zero_or_one a.1 with h | h <;>
    rcases Nat.mod_two_eq_zero_or_one b.1 with h' | h'
  · rw [ite_eq_left h, ite_eq_left h'] at hc
    rw [rayRef_union_of_even h] at ha
    rw [rayRef_union_of_even h'] at hb
    have hc' : starR H (a.1 / 2) = starR H (b.1 / 2) := by omega
    rw [starR_eq H ⟨_, RawConstellation.isSome_of_rayRef ha⟩,
      starR_eq H ⟨_, RawConstellation.isSome_of_rayRef hb⟩] at hc'
    have hreach := (classOf_eq_iff H _ _).mp
      (RayInjectiveCorrectSaturatedDiagram.natCode_injective hc')
    have := internallyJoined_of_reach (u := u) hreach
    rwa [show 2 * (a.1 / 2) = a.1 by omega, show 2 * (b.1 / 2) = b.1 by omega] at this
  · rw [ite_eq_left h, ite_eq_right (by omega)] at hc
    omega
  · rw [ite_eq_right (by omega), ite_eq_left h'] at hc
    omega
  · rw [ite_eq_right (by omega), ite_eq_right (by omega)] at hc
    rw [hc]
    exact .refl _

include H hR hu hu₁ in
/-- **`R ⊎ u` is acyclic exactly when `Fr ⊎ u` is** (the library's
`Contraction.dependencyAcyclic_iff`). -/
theorem acyclic_iff :
    DependencyAcyclic (R.disjointUnion u) selectStable ↔
      DependencyAcyclic ((R.freeRayExecution (siteColours L₁)).disjointUnion u) selectStable :=
  (contraction H hR hu hu₁).dependencyAcyclic_iff (lifts H hR hu hu₁) (connected H)

/-! ## Partners and reach along the contraction -/

include H hR hu hu₁ in
/-- **At most one partner passes from `R ⊎ u` to `Fr ⊎ u`**: two partners of a ray of `Fr ⊎ u`
lift to two partners of one external ray of `R ⊎ u` (`Contraction.inj`). -/
theorem hc_atMostOnePartner (h : (R.disjointUnion u).AtMostOnePartner selectStable) :
    ((R.freeRayExecution (siteColours L₁)).disjointUnion u).AtMostOnePartner selectStable := by
  have C := contraction H hR hu hu₁
  rw [RawConstellation.atMostOnePartner_iff_refs] at h ⊢
  intro a b c v w w' ha hb hc hd hd'
  obtain ⟨a₁, b₁, v₁, w₁, ha₁, hb₁, hd₁, hI₁, hfa₁, hfb₁⟩ := lifts H hR hu hu₁ _ _ _ _ ha hb hd
  obtain ⟨a₂, c₂, v₂, w₂, ha₂, hc₂, hd₂, hI₂, hfa₂, hfc₂⟩ := lifts H hR hu hu₁ _ _ _ _ ha hc hd'
  have e : a₁ = a₂ := C.inj a₁ a₂ b₁ c₂ v₁ v₂ w₁ w₂ ha₁ ha₂ hb₁ hc₂ hd₁ hd₂ hI₁ hI₂
    (hfa₁.trans hfa₂.symm)
  subst e
  have ev : v₂ = v₁ := Option.some.inj (ha₂.symm.trans ha₁)
  subst ev
  rw [← hfb₁, ← hfc₂, h a₁ b₁ c₂ v₂ w₁ w₂ ha₁ hb₁ hc₂ hd₁ hd₂]

include H hR hu hu₁ in
/-- **At most one partner passes back from `Fr ⊎ u` to `R ⊎ u`**, with at most one partner of `R`
for `B₁`: an internal ray's partners are internal, links of `R` for `B₁`; an external ray's
partners go to partners of its image, and distinct external rays with partners go to distinct
rays. -/
theorem f_atMostOnePartner
    (h : ((R.freeRayExecution (siteColours L₁)).disjointUnion u).AtMostOnePartner selectStable) :
    (R.disjointUnion u).AtMostOnePartner selectStable := by
  have C := contraction H hR hu hu₁
  rw [RawConstellation.atMostOnePartner_iff_refs] at h ⊢
  intro a b c v w w' ha hb hc hd hd'
  by_cases hvI : HasSelectedColour (siteColours L₁) v
  · have hw := C.closed _ _ _ _ ha hb hd hvI
    have hw' := C.closed _ _ _ _ ha hc hd' hvI
    obtain ⟨ea, ha₂⟩ := internal_even hu₁ ha hvI
    obtain ⟨eb, hb₂⟩ := internal_even hu₁ hb hw
    obtain ⟨ec, hc₂⟩ := internal_even hu₁ hc hw'
    have e := (RawConstellation.atMostOnePartner_iff_refs.mp H.partner) (a.1 / 2, a.2)
      (b.1 / 2, b.2) (c.1 / 2, c.2) v w w' ha₂ hb₂ hc₂ ⟨hvI, hw, hd.2.2⟩ ⟨hvI, hw', hd'.2.2⟩
    simp only [Prod.mk.injEq] at e
    exact Prod.ext (by omega) e.2
  · obtain ⟨v₁, w₁, ha₁, hb₁, hd₁⟩ := C.link _ _ _ _ ha hb hd hvI
    obtain ⟨v₂, w₂, ha₂, hc₁, hd₂⟩ := C.link _ _ _ _ ha hc hd' hvI
    have ev : v₂ = v₁ := Option.some.inj (ha₂.symm.trans ha₁)
    subst ev
    have e := h _ _ _ v₂ w₁ w₂ ha₁ hb₁ hc₁ hd₁ hd₂
    have hwI : ¬ HasSelectedColour (siteColours L₁) w := fun hw =>
      hvI (C.closed _ _ _ _ hb ha hd.symm hw)
    have hwI' : ¬ HasSelectedColour (siteColours L₁) w' := fun hw =>
      hvI (C.closed _ _ _ _ hc ha hd'.symm hw)
    exact C.inj b c a a w w' v v hb hc ha ha hd.symm hd'.symm hwI hwI' e

theorem starOcc_even (i : Nat) (h : ((R.disjointUnion u) (2 * i)).isSome) :
    starOcc H (2 * i) = 2 * (classOf H ⟨i, by rwa [RawConstellation.disjointUnion_even] at h⟩).val.val.natCode := by
  unfold starOcc
  rw [ite_eq_left (by omega), show 2 * i / 2 = i by omega,
    starR_eq H ⟨i, by rwa [RawConstellation.disjointUnion_even] at h⟩]

include hR hu hu₁ in
/-- **Reach passes from `R ⊎ u` to `Fr ⊎ u`**: an internal link stays at one star, an external
link goes to a link. -/
theorem hc_linkReach {i j : Nat} (h : (R.disjointUnion u).LinkReach selectStable i j) :
    ((R.freeRayExecution (siteColours L₁)).disjointUnion u).LinkReach selectStable
      (starOcc H i) (starOcc H j) := by
  have C := contraction H hR hu hu₁
  induction h with
  | refl => exact .refl
  | @tail j k _ hl ih =>
      obtain ⟨r, s, hd⟩ := hl
      by_cases hvI : HasSelectedColour (siteColours L₁) r.value
      · have := C.inside (j, r.index.val) (k, s.index.val) _ _ r.rayRef_eq s.rayRef_eq hd hvI
        unfold starF at this
        rw [← this]
        exact ih
      · obtain ⟨v', w', ha, hb, hd'⟩ := C.link (j, r.index.val) (k, s.index.val) _ _ r.rayRef_eq
          s.rayRef_eq hd hvI
        have hsa := C.star (j, r.index.val) _ r.rayRef_eq hd.1 hvI
        have hwI : ¬ HasSelectedColour (siteColours L₁) s.value := fun hw =>
          hvI (C.closed (k, s.index.val) (j, r.index.val) _ _ s.rayRef_eq r.rayRef_eq hd.symm hw)
        have hsb := C.star (k, s.index.val) _ s.rayRef_eq hd.2.1 hwI
        have hl := linked_of_refs ha hb hd'
        rw [hsa, hsb] at hl
        exact ih.tail hl

omit H in
/-- **Internal joining is reach.** -/
theorem linkReach_of_internallyJoined {σ : Signature} {Φ : RawConstellation σ}
    {S I : Bool → Nat → Prop} {i j : Nat} (h : InternallyJoined Φ S I i j) : Φ.LinkReach S i j := by
  induction h with
  | refl => exact .refl
  | step hs _ ih =>
      obtain ⟨a, b, v, w, ha, hb, hv, hw, hd, -⟩ := hs
      rw [← ha]
      exact (RawConstellation.LinkReach.single (linked_of_refs hv hw hd)).trans (hb ▸ ih)

/-- **Stars of `R ⊎ u` with one star of `Fr ⊎ u` reach each other.** -/
theorem linkReach_of_starOcc {i j : Nat} (hi : ((R.disjointUnion u) i).isSome)
    (hj : ((R.disjointUnion u) j).isSome) (h : starOcc H i = starOcc H j) :
    (R.disjointUnion u).LinkReach selectStable i j := by
  unfold starOcc at h
  rcases Nat.mod_two_eq_zero_or_one i with ei | ei <;> rcases Nat.mod_two_eq_zero_or_one j with ej | ej
  · rw [ite_eq_left ei, ite_eq_left ej] at h
    rw [isSome_union_of_even ei] at hi
    rw [isSome_union_of_even ej] at hj
    have h' : starR H (i / 2) = starR H (j / 2) := by omega
    rw [starR_eq H ⟨_, hi⟩, starR_eq H ⟨_, hj⟩] at h'
    have hreach := (classOf_eq_iff H _ _).mp (RayInjectiveCorrectSaturatedDiagram.natCode_injective h')
    have := internallyJoined_of_reach (u := u) hreach
    rw [show 2 * (i / 2) = i by omega, show 2 * (j / 2) = j by omega] at this
    exact linkReach_of_internallyJoined this
  · rw [ite_eq_left ei, ite_eq_right (by omega)] at h
    omega
  · rw [ite_eq_right (by omega), ite_eq_left ej] at h
    omega
  · rw [ite_eq_right (by omega), ite_eq_right (by omega)] at h
    rw [h]
    exact .refl

include hR hu hu₁ in
/-- **Reach passes back from `Fr ⊎ u` to `R ⊎ u`**: each link of `Fr ⊎ u` lifts to a link of
`R ⊎ u` between stars that go to its two stars, and the stars that go to one star reach each
other. -/
theorem f_linkReach {k k' : Nat}
    (h : ((R.freeRayExecution (siteColours L₁)).disjointUnion u).LinkReach selectStable k k')
    {i j : Nat} (hi : ((R.disjointUnion u) i).isSome) (hj : ((R.disjointUnion u) j).isSome)
    (hik : starOcc H i = k) (hjk : starOcc H j = k') :
    (R.disjointUnion u).LinkReach selectStable i j := by
  have C := contraction H hR hu hu₁
  induction h generalizing j with
  | refl => exact linkReach_of_starOcc H hi hj (hik.trans hjk.symm)
  | @tail m n _ hl ih =>
      obtain ⟨r, s, hd⟩ := hl
      obtain ⟨a, b, v, w, ha, hb, hd', hvI, hfa, hfb⟩ :=
        lifts H hR hu hu₁ (m, r.index.val) (n, s.index.val) _ _ r.rayRef_eq s.rayRef_eq hd
      have hwI : ¬ HasSelectedColour (siteColours L₁) w := fun hw =>
        hvI (C.closed _ _ _ _ hb ha hd'.symm hw)
      have hsa : starOcc H a.1 = m := by
        have := C.star a v ha hd'.1 hvI
        rw [hfa] at this
        exact this.symm
      have hsb : starOcc H b.1 = n := by
        have := C.star b w hb hd'.2.1 hwI
        rw [hfb] at this
        exact this.symm
      have h₁ := ih (RawConstellation.isSome_of_rayRef ha) hsa
      have h₂ : (R.disjointUnion u).LinkReach selectStable a.1 b.1 :=
        RawConstellation.LinkReach.single (linked_of_refs ha hb hd')
      exact (h₁.trans h₂).trans
        (linkReach_of_starOcc H (RawConstellation.isSome_of_rayRef hb) hj (hsb.trans hjk.symm))

/-- **The stars of `Fr ⊎ u` are those of `R ⊎ u`, contracted.** -/
theorem exists_starOcc {k : Nat}
    (hk : (((R.freeRayExecution (siteColours L₁)).disjointUnion u) k).isSome) :
    ∃ i, ((R.disjointUnion u) i).isSome ∧ starOcc H i = k := by
  rcases Nat.mod_two_eq_zero_or_one k with e | e
  · rw [isSome_union_of_even e] at hk
    have hcode : ∃ d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) (siteColours L₁),
        d.val.val.natCode = k / 2 := by
      refine Classical.byContradiction fun hne => ?_
      rw [show R.freeRayExecution (siteColours L₁) (k / 2) = none from
        ofFamily_none fun d hd => hne ⟨d, hd⟩] at hk
      cases hk
    obtain ⟨d, hd⟩ := hcode
    obtain ⟨o, rfl⟩ := exists_eq_classOf H d
    have ho : ((R.disjointUnion u) (2 * o.val)).isSome := by
      rw [RawConstellation.disjointUnion_even]; exact o.property
    refine ⟨2 * o.val, ho, ?_⟩
    rw [starOcc_even H o.val ho]
    show 2 * (classOf H o).val.val.natCode = k
    omega
  · refine ⟨k, by rw [isSome_union_of_odd e] at hk ⊢; exact hk, ?_⟩
    unfold starOcc
    rw [ite_eq_right (by omega)]

/-- **A star of `R ⊎ u` goes to a star of `Fr ⊎ u`.** -/
theorem isSome_starOcc {i : Nat} (hi : ((R.disjointUnion u) i).isSome) :
    (((R.freeRayExecution (siteColours L₁)).disjointUnion u) (starOcc H i)).isSome := by
  rcases Nat.mod_two_eq_zero_or_one i with e | e
  · obtain ⟨i', rfl⟩ : ∃ i', i = 2 * i' := ⟨i / 2, by omega⟩
    rw [starOcc_even H i' hi, RawConstellation.disjointUnion_even, freeRay_code]
    rfl
  · unfold starOcc
    rw [ite_eq_right (by omega)]
    rw [isSome_union_of_odd e] at hi ⊢
    exact hi

end Contraction

/-! ## Constellations with the same links -/

section SameLinks

variable {σ : Signature} {Φ Ψ : RawConstellation σ} {S : Bool → Nat → Prop}

theorem linked_of_linkedRefs {a b : Nat × Nat} (h : Φ.LinkedRefs S a b) : Φ.Linked S a.1 b.1 :=
  let ⟨_, _, ha, hb, hd⟩ := h
  linked_of_refs ha hb hd

theorem linkedRefs_of_linked {i j : Nat} (h : Φ.Linked S i j) :
    ∃ p q, Φ.LinkedRefs S (i, p) (j, q) :=
  let ⟨r, s, hd⟩ := h
  ⟨r.index.val, s.index.val, _, _, r.rayRef_eq, s.rayRef_eq, hd⟩

/-- **Links included at the same references give at most one partner back.** -/
theorem atMostOnePartner_of_linkedRefs (h : ∀ a b, Φ.LinkedRefs S a b → Ψ.LinkedRefs S a b)
    (hΨ : Ψ.AtMostOnePartner S) : Φ.AtMostOnePartner S := by
  rw [RawConstellation.atMostOnePartner_iff_linked] at hΨ ⊢
  exact fun a b c hb hc => hΨ a b c (h a b hb) (h a c hc)

/-- **Links included at the same references give reach.** -/
theorem linkReach_of_linkedRefs (h : ∀ a b, Φ.LinkedRefs S a b → Ψ.LinkedRefs S a b) {i j : Nat}
    (hr : Φ.LinkReach S i j) : Ψ.LinkReach S i j :=
  RawConstellation.LinkReach.mono_linked (fun i j hl => by
    obtain ⟨p, q, hl'⟩ := linkedRefs_of_linked hl
    exact linked_of_linkedRefs (a := (i, p)) (b := (j, q)) (h _ _ hl')) hr

/-- **Acyclicity is reflected along links included at the same references.** -/
theorem dependencyAcyclic_of_linkedRefs (h : ∀ a b, Φ.LinkedRefs S a b → Ψ.LinkedRefs S a b)
    (hΨ : DependencyAcyclic Ψ S) : DependencyAcyclic Φ S :=
  DependencyAcyclic.of_linkedRefs (fun a b v w ha hb hd => h a b ⟨v, w, ha, hb, hd⟩) hΨ

/-- **No lost link, from connectivity and acyclicity.** If every link of `Φ` is a link of an
acyclic `Ψ` at the same references, `Φ` has a ray wherever `Ψ` has one, and every two stars of `Φ`
reach each other, then every link of `Ψ` is a link of `Φ`: a link of `Ψ` missing from `Φ`, closed by
a path of `Φ` between its ends, would be a cycle of `Ψ` (the library's
`DependencyAcyclic.not_linkReach_of_omitted_link`), or a loop. -/
theorem linkedRefs_of_connected_of_acyclic (hsub : ∀ a b, Φ.LinkedRefs S a b → Ψ.LinkedRefs S a b)
    (href : ∀ (a : Nat × Nat) (x : Term σ), Ψ.rayRef a.1 a.2 = some x →
      ∃ y, Φ.rayRef a.1 a.2 = some y)
    (hacyc : DependencyAcyclic Ψ S)
    (hconn : ∀ i j, (Φ i).isSome → (Φ j).isSome → Φ.LinkReach S i j) :
    ∀ a b, Ψ.LinkedRefs S a b → Φ.LinkedRefs S a b := by
  rintro a b ⟨x, y, ha, hb, hd⟩
  refine Classical.byContradiction fun hnot => ?_
  by_cases hab : a.1 = b.1
  · obtain ⟨t, ht, ht'⟩ := DependencyDart.exists_of_linked ha hb hd
    exact hacyc t t (.single t) (by
      show t.headRef.1 = t.tailRef.1
      rw [ht, ht', hab])
  · obtain ⟨x', hx'⟩ := href a x ha
    obtain ⟨y', hy'⟩ := href b y hb
    refine DependencyAcyclic.not_linkReach_of_omitted_link hacyc
      (fun a₀ b₀ v w ha₀ hb₀ hd₀ => hsub a₀ b₀ ⟨v, w, ha₀, hb₀, hd₀⟩) ha hb hd hab ?_
      (hconn a.1 b.1 (RawConstellation.isSome_of_rayRef hx') (RawConstellation.isSome_of_rayRef hy'))
    intro a₀ b₀ v w ha₀ hb₀ hd₀
    refine ⟨fun ⟨e₁, e₂⟩ => hnot ?_, fun ⟨e₁, e₂⟩ => hnot ?_⟩
    · subst e₁ e₂
      exact ⟨v, w, ha₀, hb₀, hd₀⟩
    · subst e₁ e₂
      exact ⟨w, v, hb₀, ha₀, hd₀.symm⟩

end SameLinks

/-! ## `G = Ψ ⊎ u` against `Hc = Fr ⊎ u` -/

section Instances

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {B : Bool → Nat → Prop} {R u : RawConstellation signature}

/-- **At each ray of `Hc`, `G` has a plain instance of it.** -/
theorem g_rayRef_of_hc {a : Nat × Nat} {x : Term signature}
    (h : ((R.freeRayExecution B).disjointUnion u).rayRef a.1 a.2 = some x) :
    ∃ α : Nat → Term signature, (∀ z, PlainTerm (α z)) ∧
      ((contracted hMGU R B).disjointUnion u).rayRef a.1 a.2 = some (Term.subst α x) := by
  rw [RawConstellation.rayRef_disjointUnion] at h ⊢
  split
  · rename_i e
    rw [ite_eq_left e] at h
    exact contracted_rayRef_of_freeRay hMGU h
  · rename_i e
    rw [ite_eq_right e] at h
    exact ⟨Term.var, fun z => PlainTerm.var z, by rw [Term.subst_var]; exact h⟩

/-- **Each ray of `G` is a plain instance of the ray of `Hc` at its reference.** -/
theorem hc_rayRef_of_g {a : Nat × Nat} {y : Term signature}
    (h : ((contracted hMGU R B).disjointUnion u).rayRef a.1 a.2 = some y) :
    ∃ (x : Term signature) (α : Nat → Term signature), (∀ z, PlainTerm (α z)) ∧
      ((R.freeRayExecution B).disjointUnion u).rayRef a.1 a.2 = some x ∧ y = Term.subst α x := by
  rw [RawConstellation.rayRef_disjointUnion] at h ⊢
  split
  · rename_i e
    rw [ite_eq_left e] at h
    exact freeRay_rayRef_of_contracted hMGU h
  · rename_i e
    rw [ite_eq_right e] at h
    exact ⟨y, Term.var, fun z => PlainTerm.var z, h, (Term.subst_var y).symm⟩

/-- **Every link of `G` is a link of `Hc`**, at the same references: instances that unify have
originals that unify. -/
theorem hc_linkedRefs_of_g {a b : Nat × Nat}
    (h : ((contracted hMGU R B).disjointUnion u).LinkedRefs selectStable a b) :
    ((R.freeRayExecution B).disjointUnion u).LinkedRefs selectStable a b := by
  obtain ⟨v, w, ha, hb, hd⟩ := h
  obtain ⟨x, α, hα, hx, rfl⟩ := hc_rayRef_of_g hMGU ha
  obtain ⟨y, β, hβ, hy, rfl⟩ := hc_rayRef_of_g hMGU hb
  exact ⟨x, y, hx, hy, dual_of_subst_plain hα hβ hd⟩

omit hMGU in
theorem isSome_ofFamily_iff {ι : Type} {code : ι → Nat} {star : ι → RawStar signature} {k : Nat} :
    (RawConstellation.ofFamily code star k).isSome ↔ ∃ i, code i = k := by
  unfold RawConstellation.ofFamily
  constructor
  · intro h
    split at h
    · assumption
    · cases h
  · intro h
    rw [dite_eq_left h]
    rfl

/-- **`G` and `Hc` have the same stars.** -/
theorem isSome_g_iff (k : Nat) :
    (((contracted hMGU R B).disjointUnion u) k).isSome ↔
      (((R.freeRayExecution B).disjointUnion u) k).isSome := by
  rcases Nat.mod_two_eq_zero_or_one k with e | e
  · rw [isSome_union_of_even e, isSome_union_of_even e]
    exact isSome_ofFamily_iff.trans isSome_ofFamily_iff.symm
  · rw [isSome_union_of_odd e, isSome_union_of_odd e]

end Instances

/-! ## Instances that unify are linked, for located rays -/

section Unify

/-- **Colour erasure commutes with a plain substitution.** -/
theorem underlying_subst_plain {α : Nat → Term signature} (hα : ∀ z, PlainTerm (α z))
    (t : Term signature) : Term.underlying (Term.subst α t) = Term.subst α (Term.underlying t) := by
  rw [Term.underlying_subst]
  congr 1
  funext z
  exact (hα z).underlying_eq

/-- **Plain instances of two linked located rays are linked when their colour-erased terms unify**,
with variables kept apart: the instances stay at the same site with the same signs, and their
payloads unify. -/
theorem dual_subst_of_unify {L L' : StableSite → Prop} {x y : Term signature}
    (hx : LocatedRay L x) (hy : LocatedRay L' y) (hd : Dual selectStable x y)
    {α β τ τ' : Nat → Term signature} (hα : ∀ z, PlainTerm (α z)) (hβ : ∀ z, PlainTerm (β z))
    (he : Term.subst τ (Term.underlying (Term.subst α x)) =
      Term.subst τ' (Term.underlying (Term.subst β y))) :
    Dual selectStable (Term.subst α x) (Term.subst β y) := by
  obtain ⟨c, ℓ, t, s, -, -, ht, hs, rfl, rfl, -⟩ := dual_located hx hy hd
  have hαt : PlainTerm (Term.subst α t) := ht.subst_closed α hα
  have hβs : PlainTerm (Term.subst β s) := hs.subst_closed β hβ
  change Dual selectStable (siteRay c ℓ (Term.subst α t)) (siteRay (!c) ℓ (Term.subst β s))
  change Term.subst τ (Term.underlying (siteRay c ℓ (Term.subst α t))) =
    Term.subst τ' (Term.underlying (siteRay (!c) ℓ (Term.subst β s))) at he
  rw [subst_underlying_siteRay _ _ _ hαt, subst_underlying_siteRay _ _ _ hβs] at he
  injection he with _ hargs
  have := congrFun hargs ⟨0, arity_site ℓ⟩
  exact (dual_siteRay_iff hαt hβs).mpr ⟨by simp, rfl, τ, τ', this⟩

end Unify

/-! ## The principal substitutions of the stars of `R ⊎ u` -/

section Theta

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {L₁ L L' : StableSite → Prop} {R u : RawConstellation signature} {N : Nat}
  (H : SolvableForest R (siteColours L₁) N)

/-- **The substitution of a star of `R ⊎ u`**: for a star of `R`, its class's principal solution at
its vertex; for a star of `u`, the identity. -/
noncomputable def thetaF (i : Nat) : Nat → Term signature :=
  if h : i % 2 = 0 ∧ (R (i / 2)).isSome then
    vertexSubst hMGU (classOf H ⟨i / 2, h.2⟩) (vertexOf H ⟨i / 2, h.2⟩)
  else Term.var

theorem thetaF_plain (i z : Nat) : PlainTerm (thetaF hMGU H i z) := by
  unfold thetaF
  split
  · exact plainTerm_vertexSubst hMGU _ _ _
  · exact PlainTerm.var z

theorem thetaF_even (o : R.Occurrence) :
    thetaF hMGU H (2 * o.val) = vertexSubst hMGU (classOf H o) (vertexOf H o) := by
  have h : 2 * o.val % 2 = 0 ∧ (R (2 * o.val / 2)).isSome := ⟨by omega, by
    rw [show 2 * o.val / 2 = o.val by omega]; exact o.property⟩
  unfold thetaF
  rw [dite_eq_left h]
  have e : (⟨2 * o.val / 2, h.2⟩ : R.Occurrence) = o := Subtype.ext (by simp only; omega)
  rw [e]

theorem thetaF_odd {i : Nat} (h : i % 2 = 1) : thetaF hMGU H i = Term.var := by
  unfold thetaF
  rw [dite_eq_right (fun h' => by omega)]

/-- **An external ray of `R ⊎ u` has, in `G`, its principal instance at its contracted
reference.** -/
theorem g_rayRef_refF {a : Nat × Nat} {v : Term signature}
    (ha : (R.disjointUnion u).rayRef a.1 a.2 = some v)
    (hvI : ¬ HasSelectedColour (siteColours L₁) v) :
    ((contracted hMGU R (siteColours L₁)).disjointUnion u).rayRef (refF R (siteColours L₁) a).1
      (refF R (siteColours L₁) a).2 = some (Term.subst (thetaF hMGU H a.1) v) := by
  unfold refF
  rcases Nat.mod_two_eq_zero_or_one a.1 with h | h
  · rw [ite_eq_left h]
    rw [rayRef_union_of_even h] at ha
    let o : R.Occurrence := ⟨a.1 / 2, RawConstellation.isSome_of_rayRef ha⟩
    obtain ⟨q, hq⟩ := exists_portRef H (a := (a.1 / 2, a.2)) ha fun _ _ _ hd => hvI hd.1
    have hq' : portRef (classOf H o) q = (a.1 / 2, a.2) := hq
    rw [← hq', refR_portRef H, rayRef_union_even]
    have hval : (presentedDiagramOver (classOf H o).onRaw).freeRayValue (freePortAt (classOf H o) q)
        = v := by
      have := rayRef_portRef (classOf H o) q
      rw [hq'] at this
      exact Option.some.inj (this.symm.trans ha)
    have hθ : vertexSubst hMGU (classOf H o) (freePortAt (classOf H o) q).val.vertex =
        thetaF hMGU H a.1 := by
      rw [show a.1 = 2 * o.val by simp only [o]; omega, thetaF_even hMGU H o]
      exact eq_vertexOf H (fun d w => vertexSubst hMGU d w) (congrArg Prod.fst hq')
    rw [(contracted_rayRef_iff hMGU).mpr ⟨_, q, rfl, rfl, rfl⟩, hval, hθ]
  · rw [ite_eq_right (by omega), thetaF_odd hMGU H h, Term.subst_var]
    rw [rayRef_union_of_odd h] at ha ⊢
    exact ha

end Theta

end TranscendentalSyntax.MLL.LocalisedStellar.TreeExecution
