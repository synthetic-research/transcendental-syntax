import Probe.IdentityAdmissible

/-!
# Probe (research only, #58 C3): pendant stars contract to nothing new

A *pendant star* of `R`, at the sites `L` (`Pendants`), holds two rays with one variable: a plain
residue `ℓ(X)`, at a site `ℓ` of `L`, and an active ray `±ℓ(X)` there. Its active ray links with one
ray `∓ℓ(t)` of `R`. Nothing else is asked of the pendants.

**The theorem** (`Pendants.frozenContraction_equivalent`). Let `Q` be pendant stars of `R` and
`R ⊎ Q` a solvable forest for the colours of `L`. Then the frozen contraction of `R ⊎ Q` at `L` is
that of `R`, **up to presentation**.

**Why.** A ray has at most one partner in a solvable forest. So the ray `∓ℓ(t)` is alone in `R`: in
`R` it is left over, and frozen it is the plain ray `ℓ(t)`, under the principal substitution of its
star. In `R ⊎ Q` it is consumed by the pendant star, which is merged with its star, and whose
residue `ℓ(X)` is, by the equation of the link, the same plain ray. Everything else is the same:
- the links of `R ⊎ Q` are those of `R` and the pendant ones (`Pendants.linked`), so the classes of
  the two correspond (`Pendants.img`, the star of `R` that a star belongs to);
- the free rays of corresponding classes correspond (`Pendants.back`: the residue of a pendant star
  stands for the ray of `R` that its active ray consumes);
- the principal substitutions of one, restricted or extended along the pendant links, solve the
  links of the other, so the two stars, frozen, are each a substitution of the other.

No membership, no location and no formula occur here; `hMGU` is the argument of the contractions.

Scope: the localised stellar model of `Experiments/LocalisedStellar`, unchanged; MLL without units.
-/

namespace TranscendentalSyntax.MLL.ProbeRawCut

open SourceStellar LocalisedStellar ProbeFrozenCut
open LocalisedStellar.TreeExecution (SolvableForest siteColours contracted contractedStar freeCount
  freePortAt portRef rayRef_portRef noPartner_portRef portRef_inj exists_portRef_of_hasVertexAt
  classOf classOf_eq_iff classOf_hasVertexAt exists_eq_classOf eq_classOf linked_of_refs
  LinksSolved.of_refs freeze freezeRay freezeRay_of_sel freezeRay_of_not rayRef_union_even
  rayRef_union_odd rayRef_union_of_even rayRef_union_of_odd isSome_union_of_even
  isSome_union_of_odd hasSelectedColour_siteRay underlying_subst_plain)
open LocalisedStellar.FrozenCutStages (theta theta_solves theta_factor theta_plain
  contractedStar_theta rawStar_variant_of_mutual mapRays_ofFamily)
open LocalisedStellar.FrozenCutCoherence (frozenContraction SolvableForest.left)

/-! ## Freezing and substitutions -/

/-- **Freezing commutes with plain substitutions.** -/
theorem freezeRay_subst {L : StableSite → Prop} {α : Nat → Term signature}
    (hα : ∀ z, PlainTerm (α z)) (t : Term signature) :
    freezeRay L (Term.subst α t) = Term.subst α (freezeRay L t) := by
  by_cases h : HasSelectedColour (siteColours L) t
  · rw [freezeRay_of_sel h, freezeRay_of_sel (h.subst α), underlying_subst_plain hα]
  · rw [freezeRay_of_not h, freezeRay_of_not fun h' => h (HasSelectedColour.of_subst_plain hα h')]

/-! ## Pendant stars -/

section Pendant

variable {L : StableSite → Prop} {R Q : RawConstellation signature}

/-- **`Q` is made of pendant stars of `R`**, at sites of `L`. The star of `Q` at `q` has two rays: a
plain residue, at the site `site q`, and the active ray of sign `sign q` there, with one variable.
Its active ray is dual to the ray of `R` at `ref q`, of the opposite sign and payload `val q`. -/
structure Pendants (L : StableSite → Prop) (R Q : RawConstellation signature) where
  ref : Nat → Nat × Nat
  site : Nat → StableSite
  sign : Nat → Bool
  val : Nat → Term signature
  site_mem : ∀ {q : Nat}, (Q q).isSome → L (site q)
  val_plain : ∀ {q : Nat}, (Q q).isSome → PlainTerm (val q)
  residue : ∀ {q : Nat}, (Q q).isSome →
    Q.rayRef q 0 = some (Term.underlying (siteRay (sign q) (site q) X))
  active : ∀ {q : Nat}, (Q q).isSome → Q.rayRef q 1 = some (siteRay (sign q) (site q) X)
  pos : ∀ {q p : Nat} {x : Term signature}, Q.rayRef q p = some x → p = 0 ∨ p = 1
  ray : ∀ {q : Nat}, (Q q).isSome →
    R.rayRef (ref q).1 (ref q).2 = some (siteRay (!sign q) (site q) (val q))

variable {N : Nat} (D : Pendants L R Q)

/-- **The pendant link.** -/
theorem Pendants.dual {q : Nat} (hq : (Q q).isSome) :
    Dual (siteColours L) (siteRay (D.sign q) (D.site q) X)
      (siteRay (!D.sign q) (D.site q) (D.val q)) :=
  (dual_siteColours_iff plainTerm_X (D.val_plain hq)).mpr
    ⟨D.site_mem hq, (Bool.not_not _).symm, rfl, unifiable_X _⟩

theorem Pendants.active_union {q : Nat} (hq : (Q q).isSome) :
    (R.disjointUnion Q).rayRef (2 * q + 1) 1 = some (siteRay (D.sign q) (D.site q) X) := by
  rw [rayRef_union_odd]
  exact D.active hq

theorem Pendants.ray_union {q : Nat} (hq : (Q q).isSome) :
    (R.disjointUnion Q).rayRef (2 * (D.ref q).1) (D.ref q).2 =
      some (siteRay (!D.sign q) (D.site q) (D.val q)) := by
  rw [rayRef_union_even]
  exact D.ray hq

/-- **The active ray of a pendant star has one partner.** -/
theorem Pendants.partner (H : SolvableForest (R.disjointUnion Q) (siteColours L) N) {q : Nat}
    (hq : (Q q).isSome) {a : Nat × Nat} {y : Term signature}
    (ha : (R.disjointUnion Q).rayRef a.1 a.2 = some y)
    (hd : Dual (siteColours L) (siteRay (D.sign q) (D.site q) X) y) :
    a = (2 * (D.ref q).1, (D.ref q).2) :=
  RawConstellation.atMostOnePartner_iff_refs.mp H.partner (2 * q + 1, 1) a
    (2 * (D.ref q).1, (D.ref q).2) _ _ _ (D.active_union hq) ha (D.ray_union hq) hd (D.dual hq)

/-- **The ray that it consumes has one partner.** -/
theorem Pendants.alone (H : SolvableForest (R.disjointUnion Q) (siteColours L) N) {q : Nat}
    (hq : (Q q).isSome) {a : Nat × Nat} {y : Term signature}
    (ha : (R.disjointUnion Q).rayRef a.1 a.2 = some y)
    (hd : Dual (siteColours L) (siteRay (!D.sign q) (D.site q) (D.val q)) y) :
    a = (2 * q + 1, 1) :=
  RawConstellation.atMostOnePartner_iff_refs.mp H.partner (2 * (D.ref q).1, (D.ref q).2) a
    (2 * q + 1, 1) _ _ _ (D.ray_union hq) ha (D.active_union hq) hd (D.dual hq).symm

/-- **Distinct pendant stars consume distinct rays.** -/
theorem Pendants.ref_inj (H : SolvableForest (R.disjointUnion Q) (siteColours L) N) {q q' : Nat}
    (hq : (Q q).isSome) (hq' : (Q q').isSome) (h : D.ref q = D.ref q') : q = q' := by
  have h₁ := D.ray hq
  have h₂ := D.ray hq'
  rw [h, h₂] at h₁
  have e := D.alone H hq (a := (2 * q' + 1, 1)) (D.active_union hq') (by
    rw [← Option.some.inj h₁]
    exact (D.dual hq').symm)
  have := (Prod.mk.inj e).1
  omega

/-- **The links of `R ⊎ Q`** are those of `R` and the pendant ones. -/
theorem Pendants.linked (H : SolvableForest (R.disjointUnion Q) (siteColours L) N) {a b : Nat × Nat}
    {x y : Term signature} (ha : (R.disjointUnion Q).rayRef a.1 a.2 = some x)
    (hb : (R.disjointUnion Q).rayRef b.1 b.2 = some y) (hd : Dual (siteColours L) x y) :
    (∃ i j, a.1 = 2 * i ∧ b.1 = 2 * j ∧ R.rayRef i a.2 = some x ∧ R.rayRef j b.2 = some y) ∨
      ∃ q, (Q q).isSome ∧
        ((a = (2 * q + 1, 1) ∧ b = (2 * (D.ref q).1, (D.ref q).2) ∧
            x = siteRay (D.sign q) (D.site q) X) ∨
          (b = (2 * q + 1, 1) ∧ a = (2 * (D.ref q).1, (D.ref q).2) ∧
            y = siteRay (D.sign q) (D.site q) X)) := by
  -- a ray of `Q` with a partner is the active ray of a pendant star
  have key : ∀ {c : Nat × Nat} {z v : Term signature}, c.1 % 2 = 1 →
      (R.disjointUnion Q).rayRef c.1 c.2 = some z → Dual (siteColours L) z v →
      ∃ q, (Q q).isSome ∧ c = (2 * q + 1, 1) ∧ z = siteRay (D.sign q) (D.site q) X := by
    intro c z v e hc hdz
    rw [rayRef_union_of_odd e] at hc
    have hq : (Q (c.1 / 2)).isSome := RawConstellation.isSome_of_rayRef hc
    rcases D.pos hc with hp | hp
    · exfalso
      rw [hp, D.residue hq] at hc
      rw [← Option.some.inj hc] at hdz
      exact PlainTerm.not_hasSelectedColour (PlainTerm.underlying_is_plain _) hdz.1
    · rw [hp, D.active hq] at hc
      exact ⟨c.1 / 2, hq, Prod.ext (by show c.1 = 2 * (c.1 / 2) + 1; omega) hp,
        (Option.some.inj hc).symm⟩
  rcases Nat.mod_two_eq_zero_or_one a.1 with ea | ea
  · rcases Nat.mod_two_eq_zero_or_one b.1 with eb | eb
    · rw [rayRef_union_of_even ea] at ha
      rw [rayRef_union_of_even eb] at hb
      exact .inl ⟨a.1 / 2, b.1 / 2, by omega, by omega, ha, hb⟩
    · obtain ⟨q, hq, hbq, rfl⟩ := key eb hb hd.symm
      exact .inr ⟨q, hq, .inr ⟨hbq, D.partner H hq ha hd.symm, rfl⟩⟩
  · obtain ⟨q, hq, haq, rfl⟩ := key ea ha hd
    exact .inr ⟨q, hq, .inl ⟨haq, D.partner H hq hb hd, rfl⟩⟩

/-- **The star of `R` that a star of `R ⊎ Q` belongs to**: itself, or the star of `R` that the
pendant star is linked with. -/
def Pendants.img (n : Nat) : Nat := if n % 2 = 0 then n / 2 else (D.ref (n / 2)).1

theorem Pendants.img_even (i : Nat) : D.img (2 * i) = i := by
  unfold Pendants.img
  rw [ite_eq_left (by omega), show 2 * i / 2 = i by omega]

theorem Pendants.img_odd (q : Nat) : D.img (2 * q + 1) = (D.ref q).1 := by
  unfold Pendants.img
  rw [ite_eq_right (by omega), show (2 * q + 1) / 2 = q by omega]

theorem Pendants.img_isSome {n : Nat} (hn : ((R.disjointUnion Q) n).isSome) :
    (R (D.img n)).isSome := by
  rcases Nat.mod_two_eq_zero_or_one n with e | e
  · obtain ⟨i, rfl⟩ : ∃ i, n = 2 * i := ⟨n / 2, by omega⟩
    rw [isSome_union_of_even e, show 2 * i / 2 = i by omega] at hn
    rwa [D.img_even]
  · obtain ⟨q, rfl⟩ : ∃ q, n = 2 * q + 1 := ⟨n / 2, by omega⟩
    rw [isSome_union_of_odd e, show (2 * q + 1) / 2 = q by omega] at hn
    rw [D.img_odd]
    exact RawConstellation.isSome_of_rayRef (D.ray hn)

/-- **Reach in `R ⊎ Q` is reach in `R`.** -/
theorem Pendants.reach_img (H : SolvableForest (R.disjointUnion Q) (siteColours L) N) {n m : Nat}
    (h : (R.disjointUnion Q).LinkReach (siteColours L) n m) :
    R.LinkReach (siteColours L) (D.img n) (D.img m) := by
  induction h with
  | refl => exact .refl
  | @tail j k _ hl ih =>
    obtain ⟨r, s, hd⟩ := hl
    rcases D.linked H (a := (j, r.index.val)) (b := (k, s.index.val)) r.rayRef_eq s.rayRef_eq hd
      with ⟨i, i', hi, hi', hx, hy⟩ | ⟨q, -, ⟨ha, hb, -⟩ | ⟨hb, ha, -⟩⟩
    · obtain rfl : j = 2 * i := hi
      obtain rfl : k = 2 * i' := hi'
      rw [D.img_even] at ih ⊢
      exact ih.tail (linked_of_refs (a := (i, _)) (b := (i', _)) hx hy hd)
    · have hj := (Prod.mk.inj ha).1
      have hk := (Prod.mk.inj hb).1
      subst hj hk
      rw [D.img_odd] at ih
      rwa [D.img_even]
    · have hj := (Prod.mk.inj ha).1
      have hk := (Prod.mk.inj hb).1
      subst hj hk
      rw [D.img_even] at ih
      rwa [D.img_odd]

/-- **Reach in `R` is reach in `R ⊎ Q`.** -/
theorem reach_double {i j : Nat} (h : R.LinkReach (siteColours L) i j) :
    (R.disjointUnion Q).LinkReach (siteColours L) (2 * i) (2 * j) := by
  refine RawConstellation.LinkReach.lift (fun n => 2 * n) (fun i j hl => ?_) h
  obtain ⟨r, s, hd⟩ := hl
  exact linked_of_refs (a := (2 * i, r.index.val)) (b := (2 * j, s.index.val))
    (by rw [rayRef_union_even]; exact r.rayRef_eq) (by rw [rayRef_union_even]; exact s.rayRef_eq) hd

/-- **A star is linked to the star that it belongs to.** -/
theorem Pendants.reach_two_img {n : Nat} (hn : ((R.disjointUnion Q) n).isSome) :
    (R.disjointUnion Q).LinkReach (siteColours L) n (2 * D.img n) := by
  rcases Nat.mod_two_eq_zero_or_one n with e | e
  · obtain ⟨i, rfl⟩ : ∃ i, n = 2 * i := ⟨n / 2, by omega⟩
    rw [D.img_even]
    exact .refl
  · obtain ⟨q, rfl⟩ : ∃ q, n = 2 * q + 1 := ⟨n / 2, by omega⟩
    rw [isSome_union_of_odd e, show (2 * q + 1) / 2 = q by omega] at hn
    rw [D.img_odd]
    exact RawConstellation.LinkReach.single (linked_of_refs (a := (2 * q + 1, 1))
      (b := (2 * (D.ref q).1, (D.ref q).2)) (D.active_union hn) (D.ray_union hn) (D.dual hn))

/-- **The ray of `R` that a ray of `R ⊎ Q` stands for**: itself, or, for a ray of a pendant star,
the ray of `R` that the star consumes. -/
def Pendants.back (a : Nat × Nat) : Nat × Nat :=
  if a.1 % 2 = 0 then (a.1 / 2, a.2) else D.ref (a.1 / 2)

theorem Pendants.back_even (i p : Nat) : D.back (2 * i, p) = (i, p) := by
  unfold Pendants.back
  rw [ite_eq_left (by show 2 * i % 2 = 0; omega)]
  exact Prod.ext (by show 2 * i / 2 = i; omega) rfl

theorem Pendants.back_odd (q p : Nat) : D.back (2 * q + 1, p) = D.ref q := by
  unfold Pendants.back
  rw [ite_eq_right (by show ¬ (2 * q + 1) % 2 = 0; omega)]
  show D.ref ((2 * q + 1) / 2) = _
  rw [show (2 * q + 1) / 2 = q by omega]

theorem Pendants.back_fst (a : Nat × Nat) : (D.back a).1 = D.img a.1 := by
  unfold Pendants.back Pendants.img
  split <;> rfl

end Pendant

/-! ## The contraction beside pendant stars -/

section Contract

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {L : StableSite → Prop} {R Q : RawConstellation signature} {N : Nat}

/-- **The principal substitutions of `R ⊎ Q` solve the links of `R`.** -/
theorem theta_double_solves (H : SolvableForest (R.disjointUnion Q) (siteColours L) N) :
    R.LinksSolvedBySubstitutions (siteColours L) fun n => theta hMGU H (2 * n) :=
  LinksSolved.of_refs (κ := fun n => theta hMGU H (2 * n)) fun a b _ _ ha hb hd =>
    theta_solves hMGU H (a := (2 * a.1, a.2)) (b := (2 * b.1, b.2))
      (by rw [rayRef_union_even]; exact ha) (by rw [rayRef_union_even]; exact hb) hd

/-- **A solution of the links of `R`, extended to the pendant stars**: the variable of a pendant
star is sent to the payload of the ray that the star consumes. -/
noncomputable def Pendants.extend (D : Pendants L R Q) (κ : Nat → Nat → Term signature) (n : Nat) :
    Nat → Term signature :=
  if n % 2 = 0 then κ (n / 2) else fun _ => Term.subst (κ (D.ref (n / 2)).1) (D.val (n / 2))

theorem Pendants.extend_even (D : Pendants L R Q) (κ : Nat → Nat → Term signature) (i : Nat) :
    D.extend κ (2 * i) = κ i := by
  unfold Pendants.extend
  rw [ite_eq_left (by omega), show 2 * i / 2 = i by omega]

theorem Pendants.extend_odd (D : Pendants L R Q) (κ : Nat → Nat → Term signature) (q : Nat) :
    D.extend κ (2 * q + 1) = fun _ => Term.subst (κ (D.ref q).1) (D.val q) := by
  unfold Pendants.extend
  rw [ite_eq_right (by omega), show (2 * q + 1) / 2 = q by omega]

/-- **The extension solves the links of `R ⊎ Q`.** -/
theorem Pendants.extend_solves (D : Pendants L R Q)
    (H : SolvableForest (R.disjointUnion Q) (siteColours L) N) {κ : Nat → Nat → Term signature}
    (hκ : R.LinksSolvedBySubstitutions (siteColours L) κ) :
    (R.disjointUnion Q).LinksSolvedBySubstitutions (siteColours L) (D.extend κ) := by
  -- the equation of a pendant link
  have key : ∀ {q : Nat}, (Q q).isSome →
      Term.subst (D.extend κ (2 * q + 1)) (Term.underlying (siteRay (D.sign q) (D.site q) X)) =
        Term.subst (D.extend κ (2 * (D.ref q).1))
          (Term.underlying (siteRay (!D.sign q) (D.site q) (D.val q))) := by
    intro q hq
    rw [subst_underlying_siteRay _ _ _ plainTerm_X,
      subst_underlying_siteRay _ _ _ (D.val_plain hq), D.extend_odd, D.extend_even]
    rfl
  have links : ∀ (a b : Nat × Nat) (x y : Term signature),
      (R.disjointUnion Q).rayRef a.1 a.2 = some x → (R.disjointUnion Q).rayRef b.1 b.2 = some y →
      Dual (siteColours L) x y →
        Term.subst (D.extend κ a.1) (Term.underlying x) =
          Term.subst (D.extend κ b.1) (Term.underlying y) := by
    intro a b x y ha hb hd
    rcases D.linked H ha hb hd with
      ⟨i, j, hi, hj, hx, hy⟩ | ⟨q, hq, ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩⟩
    · rw [hi, hj, D.extend_even, D.extend_even]
      exact LocalisedStellar.TreeExecution.LinksSolved.refs hκ (a := (i, a.2)) (b := (j, b.2)) hx hy
        hd
    · rw [D.ray_union hq] at hb
      obtain rfl := Option.some.inj hb
      exact key hq
    · rw [D.ray_union hq] at ha
      obtain rfl := Option.some.inj ha
      exact (key hq).symm
  intro i j r s hd
  exact links (i, r.index.val) (j, s.index.val) _ _ r.rayRef_eq s.rayRef_eq hd

/-- **Corresponding classes have one star, frozen**: the class of a star of `R` in `R ⊎ Q` and its
class in `R`. -/
theorem Pendants.star_variant (D : Pendants L R Q)
    (H' : SolvableForest (R.disjointUnion Q) (siteColours L) N) (o : R.Occurrence)
    (ho : ((R.disjointUnion Q) (2 * o.val)).isSome) :
    ((contractedStar hMGU (classOf H' ⟨2 * o.val, ho⟩)).mapRays (freezeRay L)).Variant
      ((contractedStar hMGU (classOf (SolvableForest.left H') o)).mapRays (freezeRay L)) := by
  let H : SolvableForest R (siteColours L) N := SolvableForest.left H'
  let d := classOf H o
  let d' := classOf H' ⟨2 * o.val, ho⟩
  -- the star of a free port of `d'` belongs to a star of the class `d`
  have hreach : ∀ g' : Fin (freeCount d'),
      R.LinkReach (siteColours L) o.val (D.img (portRef d' g').1) := by
    intro g'
    have hocc : ((R.disjointUnion Q) (portRef d' g').1).isSome :=
      d'.onRaw.presentation.map.vertexDefined _
    have hcl : classOf H' ⟨2 * o.val, ho⟩ = classOf H' ⟨(portRef d' g').1, hocc⟩ :=
      eq_classOf H' (d := d') (o := ⟨(portRef d' g').1, hocc⟩)
        ⟨presentedDiagramOver d'.onRaw, d'.onRaw_class, (freePortAt d' g').val.vertex, rfl⟩
    have := D.reach_img H' ((classOf_eq_iff H' _ _).mp hcl)
    rwa [D.img_even] at this
  -- the ray that a free port of `d'` stands for, and the ray of the class there
  have hG : ∀ g' : Fin (freeCount d'), ∃ x,
      R.rayRef (D.back (portRef d' g')).1 (D.back (portRef d' g')).2 = some x ∧
        (∀ (b : Nat × Nat) (y : Term signature), R.rayRef b.1 b.2 = some y →
          ¬ Dual (siteColours L) x y) ∧
        freezeRay L ((contractedStar hMGU d').2 g') =
          Term.subst (theta hMGU H' (2 * (D.back (portRef d' g')).1)) (freezeRay L x) := by
    intro g'
    have hx := rayRef_portRef d' g'
    rcases Nat.mod_two_eq_zero_or_one (portRef d' g').1 with e | e
    · -- a ray of `R`
      obtain ⟨i, p, hip⟩ : ∃ i p, portRef d' g' = (2 * i, p) :=
        ⟨(portRef d' g').1 / 2, (portRef d' g').2, Prod.ext (by
          show _ = 2 * ((portRef d' g').1 / 2)
          omega) rfl⟩
      have hstar := contractedStar_theta hMGU H' d' g' hx
      rw [hip] at hx hstar
      rw [hip, D.back_even]
      have hxR := hx
      rw [rayRef_union_even] at hxR
      refine ⟨_, hxR, fun b y hy hd => ?_, ?_⟩
      · refine noPartner_portRef d' g' (b := (2 * b.1, b.2)) (by rw [hip]; exact hx) ?_ hd
        rw [rayRef_union_even]
        exact hy
      · rw [hstar, freezeRay_subst (theta_plain hMGU H' _)]
    · -- a ray of a pendant star: its residue
      obtain ⟨q, p, hqp⟩ : ∃ q p, portRef d' g' = (2 * q + 1, p) :=
        ⟨(portRef d' g').1 / 2, (portRef d' g').2, Prod.ext (by
          show _ = 2 * ((portRef d' g').1 / 2) + 1
          omega) rfl⟩
      have hstar := contractedStar_theta hMGU H' d' g' hx
      rw [hqp] at hx hstar
      have hxQ := hx
      rw [rayRef_union_odd] at hxQ
      have hq : (Q q).isSome := RawConstellation.isSome_of_rayRef hxQ
      rcases D.pos hxQ with rfl | rfl
      · rw [hqp, D.back_odd]
        refine ⟨_, D.ray hq, fun b y hy hd => ?_, ?_⟩
        · have := D.alone H' hq (a := (2 * b.1, b.2)) (by rw [rayRef_union_even]; exact hy) hd
          have := (Prod.mk.inj this).1
          omega
        · rw [D.residue hq] at hxQ
          have hθ := theta_solves hMGU H' (a := (2 * q + 1, 1))
            (b := (2 * (D.ref q).1, (D.ref q).2)) (D.active_union hq) (D.ray_union hq) (D.dual hq)
          rw [hstar, ← Option.some.inj hxQ, freezeRay_subst (theta_plain hMGU H' _),
            FrozenCutRelocation.freezeRay_plain (PlainTerm.underlying_is_plain _),
            freezeRay_of_sel ((hasSelectedColour_siteRay (D.val_plain hq)).mpr (D.site_mem hq))]
          exact hθ
      · exfalso
        rw [D.active hq] at hxQ
        exact noPartner_portRef d' g' (b := (2 * (D.ref q).1, (D.ref q).2))
          (by rw [hqp]; exact D.active_union hq) (D.ray_union hq) (D.dual hq)
  -- the correspondence of the free ports
  have hF : ∀ g' : Fin (freeCount d'), ∃ g : Fin (freeCount d),
      portRef d g = D.back (portRef d' g') := by
    intro g'
    obtain ⟨x, hx, hno, -⟩ := hG g'
    have hocc : (R (D.back (portRef d' g')).1).isSome := RawConstellation.isSome_of_rayRef hx
    have hcl : classOf H ⟨(D.back (portRef d' g')).1, hocc⟩ = d := by
      refine ((classOf_eq_iff H o ⟨(D.back (portRef d' g')).1, hocc⟩).mpr ?_).symm
      show R.LinkReach (siteColours L) o.val (D.back (portRef d' g')).1
      rw [D.back_fst]
      exact hreach g'
    have hv : d.HasVertexAt (D.back (portRef d' g')).1 :=
      hcl ▸ classOf_hasVertexAt H ⟨(D.back (portRef d' g')).1, hocc⟩
    exact exists_portRef_of_hasVertexAt H hx hv hno
  let F : Fin (freeCount d') → Fin (freeCount d) := fun g' => Classical.choose (hF g')
  have hFs : ∀ g', portRef d (F g') = D.back (portRef d' g') := fun g' =>
    Classical.choose_spec (hF g')
  -- a free port at a pendant star is at its residue, and the ray consumed is not a free ray
  have hres : ∀ (g' : Fin (freeCount d')) {q p : Nat}, portRef d' g' = (2 * q + 1, p) →
      (Q q).isSome ∧ p = 0 := by
    intro g' q p h
    have hx := rayRef_portRef d' g'
    rw [h, rayRef_union_odd] at hx
    have hq : (Q q).isSome := RawConstellation.isSome_of_rayRef hx
    rcases D.pos hx with hp | hp
    · exact ⟨hq, hp⟩
    · subst hp
      exact absurd (D.dual hq) (noPartner_portRef d' g' (b := (2 * (D.ref q).1, (D.ref q).2))
        (by rw [h]; exact D.active_union hq) (D.ray_union hq))
  have hfree : ∀ (g' : Fin (freeCount d')) {q : Nat}, (Q q).isSome →
      portRef d' g' ≠ (2 * (D.ref q).1, (D.ref q).2) := by
    intro g' q hq h
    exact noPartner_portRef d' g' (b := (2 * q + 1, 1)) (by rw [h]; exact D.ray_union hq)
      (D.active_union hq) (D.dual hq).symm
  have hinj : Function.Injective F := by
    intro g₁ g₂ e
    have hb : D.back (portRef d' g₁) = D.back (portRef d' g₂) := by rw [← hFs g₁, ← hFs g₂, e]
    refine Fin.ext (portRef_inj H' ?_).2
    have split : ∀ g' : Fin (freeCount d'), (∃ i p, portRef d' g' = (2 * i, p)) ∨
        ∃ q, (Q q).isSome ∧ portRef d' g' = (2 * q + 1, 0) := by
      intro g'
      rcases Nat.mod_two_eq_zero_or_one (portRef d' g').1 with e | e
      · exact .inl ⟨(portRef d' g').1 / 2, (portRef d' g').2, Prod.ext (by
          show _ = 2 * ((portRef d' g').1 / 2)
          omega) rfl⟩
      · have h : portRef d' g' = (2 * ((portRef d' g').1 / 2) + 1, (portRef d' g').2) :=
          Prod.ext (by show _ = 2 * ((portRef d' g').1 / 2) + 1; omega) rfl
        obtain ⟨hq, hp⟩ := hres g' h
        rw [hp] at h
        exact .inr ⟨_, hq, h⟩
    rcases split g₁ with ⟨i, p, h₁⟩ | ⟨q, hq, h₁⟩ <;>
      rcases split g₂ with ⟨j, p', h₂⟩ | ⟨q', hq', h₂⟩
    · rw [h₁, h₂, D.back_even, D.back_even] at hb
      rw [h₁, h₂, (Prod.mk.inj hb).1, (Prod.mk.inj hb).2]
    · rw [h₁, h₂, D.back_even, D.back_odd] at hb
      exact absurd (by rw [h₁, ← hb]) (hfree g₁ hq')
    · rw [h₁, h₂, D.back_even, D.back_odd] at hb
      exact absurd (by rw [h₂, hb]) (hfree g₂ hq)
    · rw [h₁, h₂, D.back_odd, D.back_odd] at hb
      rw [h₁, h₂, D.ref_inj H' hq hq' hb]
  have hsurj : ∀ g : Fin (freeCount d), ∃ g', F g' = g := by
    intro g
    have hx := rayRef_portRef d g
    have hocc : (R (portRef d g).1).isSome := d.onRaw.presentation.map.vertexDefined _
    have hcl : classOf H o = classOf H ⟨(portRef d g).1, hocc⟩ :=
      eq_classOf H (d := d) (o := ⟨(portRef d g).1, hocc⟩)
        ⟨presentedDiagramOver d.onRaw, d.onRaw_class, (freePortAt d g).val.vertex, rfl⟩
    have hr : (R.disjointUnion Q).LinkReach (siteColours L) (2 * o.val) (2 * (portRef d g).1) :=
      reach_double ((classOf_eq_iff H _ _).mp hcl)
    have hocc₂ : ((R.disjointUnion Q) (2 * (portRef d g).1)).isSome := by
      rw [isSome_union_of_even (by omega), show 2 * (portRef d g).1 / 2 = (portRef d g).1 by omega]
      exact hocc
    have hv : d'.HasVertexAt (2 * (portRef d g).1) := by
      have := classOf_hasVertexAt H' ⟨2 * (portRef d g).1, hocc₂⟩
      rwa [← (classOf_eq_iff H' ⟨2 * o.val, ho⟩ ⟨2 * (portRef d g).1, hocc₂⟩).mpr hr] at this
    -- it is enough to find a free port that stands for this one
    have hfin : ∀ g' : Fin (freeCount d'), D.back (portRef d' g') = portRef d g → F g' = g :=
      fun g' h => Fin.ext (portRef_inj H ((hFs g').trans h)).2
    by_cases hq : ∃ q, (Q q).isSome ∧ D.ref q = portRef d g
    · obtain ⟨q, hq, hqg⟩ := hq
      have hocc₃ : ((R.disjointUnion Q) (2 * q + 1)).isSome := by
        rw [isSome_union_of_odd (by omega), show (2 * q + 1) / 2 = q by omega]
        exact hq
      have hr₃ : (R.disjointUnion Q).LinkReach (siteColours L) (2 * q + 1)
          (2 * (portRef d g).1) := by
        have := D.reach_two_img hocc₃
        rwa [D.img_odd, hqg] at this
      have hv₃ : d'.HasVertexAt (2 * q + 1) := by
        have h₁ := (classOf_eq_iff H' ⟨2 * q + 1, hocc₃⟩ ⟨_, hocc₂⟩).mpr hr₃
        have h₂ := (classOf_eq_iff H' ⟨2 * o.val, ho⟩ ⟨_, hocc₂⟩).mpr hr
        have := classOf_hasVertexAt H' ⟨2 * q + 1, hocc₃⟩
        rw [h₁, ← h₂] at this
        exact this
      obtain ⟨g', hg'⟩ := exists_portRef_of_hasVertexAt H' (a := (2 * q + 1, 0))
        (by rw [rayRef_union_odd]; exact D.residue hq) hv₃ fun _ _ _ hd =>
          PlainTerm.not_hasSelectedColour (PlainTerm.underlying_is_plain _) hd.1
      exact ⟨g', hfin g' (by rw [hg', D.back_odd, hqg])⟩
    · obtain ⟨g', hg'⟩ := exists_portRef_of_hasVertexAt H'
        (a := (2 * (portRef d g).1, (portRef d g).2))
        (by rw [rayRef_union_even]; exact hx) hv fun b y hy hd => by
          rcases D.linked H' (a := (2 * (portRef d g).1, (portRef d g).2))
            (by rw [rayRef_union_even]; exact hx) hy hd with
            ⟨i, j, -, -, -, hyR⟩ | ⟨q, hqs, ⟨ha, -, -⟩ | ⟨-, ha, -⟩⟩
          · exact noPartner_portRef d g (b := (j, b.2)) hx hyR hd
          · have := (Prod.mk.inj ha).1
            omega
          · have h₁ := (Prod.mk.inj ha).1
            have h₂ := (Prod.mk.inj ha).2
            exact hq ⟨q, hqs, Prod.ext (by omega) h₂.symm⟩
      exact ⟨g', hfin g' (by rw [hg', D.back_even])⟩
  let πb : IndexBijection (Fin (freeCount d')) (Fin (freeCount d)) :=
    IndexBijection.ofBijective F hinj hsurj
  -- the two substitutions
  obtain ⟨τ, hτ⟩ := theta_factor hMGU H (theta_double_solves hMGU H') o
  obtain ⟨σ, hσ⟩ := theta_factor hMGU H' (D.extend_solves H'
    (FrozenCutStages.theta_solvesRefs hMGU H)) ⟨2 * o.val, ho⟩
  have hclass : ∀ g' : Fin (freeCount d'), ∃ hocc : (R (D.back (portRef d' g')).1).isSome,
      classOf H ⟨(D.back (portRef d' g')).1, hocc⟩ = classOf H o := by
    intro g'
    obtain ⟨x, hx, -, -⟩ := hG g'
    have hocc : (R (D.back (portRef d' g')).1).isSome := RawConstellation.isSome_of_rayRef hx
    refine ⟨hocc, ((classOf_eq_iff H o ⟨(D.back (portRef d' g')).1, hocc⟩).mpr ?_).symm⟩
    show R.LinkReach (siteColours L) o.val (D.back (portRef d' g')).1
    rw [D.back_fst]
    exact hreach g'
  -- the frozen rays of the two stars
  have hB : ∀ (g' : Fin (freeCount d')) {x : Term signature},
      R.rayRef (D.back (portRef d' g')).1 (D.back (portRef d' g')).2 = some x →
      freezeRay L ((contractedStar hMGU d).2 (F g')) =
        Term.subst (theta hMGU H (D.back (portRef d' g')).1) (freezeRay L x) := by
    intro g' x hx
    rw [contractedStar_theta hMGU H d (F g') (by rw [hFs g']; exact hx), hFs g',
      freezeRay_subst (theta_plain hMGU H _)]
  have h : ∀ g', Term.subst σ (freezeRay L ((contractedStar hMGU d').2 g')) =
      freezeRay L ((contractedStar hMGU d).2 (πb.forward g')) := by
    intro g'
    obtain ⟨x, hx, -, hA⟩ := hG g'
    obtain ⟨hocc, hcl⟩ := hclass g'
    show _ = freezeRay L ((contractedStar hMGU d).2 (F g'))
    rw [hA, hB g' hx, SourceDualDescent.subst_subst]
    have hocc₂ : ((R.disjointUnion Q) (2 * (D.back (portRef d' g')).1)).isSome := by
      rw [isSome_union_of_even (by omega),
        show 2 * (D.back (portRef d' g')).1 / 2 = (D.back (portRef d' g')).1 by omega]
      exact hocc
    congr 1
    funext z
    have hcl' : classOf H' ⟨2 * (D.back (portRef d' g')).1, hocc₂⟩ =
        classOf H' ⟨2 * o.val, ho⟩ :=
      (classOf_eq_iff H' _ _).mpr (reach_double ((classOf_eq_iff H _ _).mp hcl))
    rw [hσ ⟨2 * (D.back (portRef d' g')).1, hocc₂⟩ hcl' z, D.extend_even]
  have h' : ∀ g, Term.subst τ (freezeRay L ((contractedStar hMGU d).2 g)) =
      freezeRay L ((contractedStar hMGU d').2 (πb.backward g)) := by
    intro g
    obtain ⟨g', rfl⟩ := hsurj g
    obtain ⟨x, hx, -, hA⟩ := hG g'
    obtain ⟨hocc, hcl⟩ := hclass g'
    rw [show πb.backward (F g') = g' from πb.leftInv g', hA, hB g' hx,
      SourceDualDescent.subst_subst]
    congr 1
    funext z
    exact hτ ⟨(D.back (portRef d' g')).1, hocc⟩ hcl z
  exact rawStar_variant_of_mutual
    (a := fun g' : Fin (freeCount d') => freezeRay L ((contractedStar hMGU d').2 g'))
    (b := fun g : Fin (freeCount d) => freezeRay L ((contractedStar hMGU d).2 g)) πb h h'

/-- **Pendant stars contract to nothing new**, up to presentation: the frozen contraction of
`R ⊎ Q` at `L`, for `Q` pendant stars of `R`, is that of `R`. -/
theorem Pendants.frozenContraction_equivalent (D : Pendants L R Q)
    (H' : SolvableForest (R.disjointUnion Q) (siteColours L) N) :
    (frozenContraction hMGU L (R.disjointUnion Q)).PresentationEquivalent
      (frozenContraction hMGU L R) := by
  let H : SolvableForest R (siteColours L) N := SolvableForest.left H'
  have h2 : ∀ o : R.Occurrence, ((R.disjointUnion Q) (2 * o.val)).isSome := fun o => by
    rw [isSome_union_of_even (by omega), show 2 * o.val / 2 = o.val by omega]
    exact o.property
  -- the correspondence of the classes
  let f : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) (siteColours L) →
      RayInjectiveCorrectSaturatedDiagram (quotientOfRaw (R.disjointUnion Q)) (siteColours L) :=
    fun d => classOf H' ⟨2 * (Classical.choose (exists_eq_classOf H d)).val, h2 _⟩
  have hfo : ∀ o : R.Occurrence, f (classOf H o) = classOf H' ⟨2 * o.val, h2 o⟩ := fun o =>
    (classOf_eq_iff H' _ _).mpr (reach_double ((classOf_eq_iff H _ _).mp
      (Classical.choose_spec (exists_eq_classOf H (classOf H o))).symm))
  have hinj : Function.Injective f := by
    intro d₁ d₂ e
    obtain ⟨o₁, rfl⟩ := exists_eq_classOf H d₁
    obtain ⟨o₂, rfl⟩ := exists_eq_classOf H d₂
    rw [hfo, hfo] at e
    have := D.reach_img H' ((classOf_eq_iff H' _ _).mp e)
    rw [D.img_even, D.img_even] at this
    exact (classOf_eq_iff H _ _).mpr this
  have hsurj : ∀ d', ∃ d, f d = d' := by
    intro d'
    obtain ⟨o', rfl⟩ := exists_eq_classOf H' d'
    let o : R.Occurrence := ⟨D.img o'.val, D.img_isSome o'.property⟩
    refine ⟨classOf H o, ?_⟩
    rw [hfo]
    exact ((classOf_eq_iff H' o' ⟨2 * o.val, h2 o⟩).mpr (D.reach_two_img o'.property)).symm
  let b := IndexBijection.ofBijective f hinj hsurj
  show ((contracted hMGU (R.disjointUnion Q) (siteColours L)).mapRays
    (freezeRay L)).PresentationEquivalent
      ((contracted hMGU R (siteColours L)).mapRays (freezeRay L))
  rw [show (contracted hMGU (R.disjointUnion Q) (siteColours L)).mapRays (freezeRay L) = _ from
      mapRays_ofFamily _,
    show (contracted hMGU R (siteColours L)).mapRays (freezeRay L) = _ from mapRays_ofFamily _]
  refine ⟨RawConstellation.ofFamilyEquiv RayInjectiveCorrectSaturatedDiagram.natCode_injective
    RayInjectiveCorrectSaturatedDiagram.natCode_injective b.symm fun d' => ?_⟩
  obtain ⟨d, rfl⟩ := hsurj d'
  rw [show b.symm.forward (f d) = d from b.leftInv d]
  obtain ⟨o, rfl⟩ := exists_eq_classOf H d
  rw [hfo]
  exact D.star_variant hMGU H' o (h2 o)

end Contract

end TranscendentalSyntax.MLL.ProbeRawCut
