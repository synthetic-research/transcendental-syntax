import Experiments.LocalisedStellar.WiringRelocation

/-!
# The localised stellar model: pendant stars contract to nothing new

A *pendant star* of `R`, at the sites `L` (`Pendants`), holds two rays with one variable: a plain
residue `ℓ(X)`, at a site `ℓ` of `L`, and an active ray `±ℓ(X)` there. Its active ray links with
one ray `∓ℓ(t)` of `R`. Nothing else is asked of the pendants. In the localised stellar model ((V0)
in #58, C3), under the library's assumption on unification (`hMGU`). Like the rest of the model,
this is an experimental alternative in the blueprint's sense (role X), not ES2022 as printed; (c)
stays the established reconstruction in the main library.

**The theorem** (`Pendants.frozenContraction_equivalent`). Let `Q` be pendant stars of `R`, and
`R ⊎ Q` a solvable forest for the colours of `L`. Then the frozen contraction of `R ⊎ Q` at `L` is
that of `R`, up to presentation. `LocalisedStellar.RawCut` applies it to the stars that the
structural form of `LocalisedStellar.StructuralNormalisation` adds.

**The proof.** A ray has at most one partner in a solvable forest, so the ray `∓ℓ(t)` is alone in
`R`: there it is left over, and frozen it is the plain ray `ℓ(t)`, under the principal substitution
of its star. In `R ⊎ Q` it is consumed by the pendant star, which joins the class of its star, and
whose residue `ℓ(X)` is, by the equation of the link, the same plain ray. Everything else is the
same:
- the links of `R ⊎ Q` are those of `R` and the pendant ones (`Pendants.linked`), so the classes of
  the two correspond (`Pendants.img`, the star of `R` whose class a star joins);
- the free rays of corresponding classes correspond (`Pendants.back`: the residue of a pendant star
  stands for the ray of `R` that its active ray consumes);
- the principal substitutions of the one, restricted or extended along the pendant links, solve the
  links of the other (`principalSubst_double_solves`, `Pendants.extend_solves`), so the two
  contracted stars, frozen, are each an instance of the other, hence variants
  (`Pendants.star_variant`).

No membership, no location and no formula occur here; `hMGU` is the argument of the contractions.

**Its contract here** (stated in full in `LocalisedStellar.Core`).
- Item 1 [H3]: the library's ray-injective execution, under `hMGU`, and the contraction of solvable
  forests: their classes, principal substitutions and free rays.
- Item 2 [H4]: site rays and their links, frozen at `L`.
Item 3 (the selection) is the colours of the sites of `L`. No universe, orthogonality, behaviour or
test enters.

**Changes from the research proofs.** The statements and proofs of the probe
`Probe/PendantStars.lean`, of branch `research/c3-v0-formula-associativity` at e950331 (the only
branch that has it), are unchanged but for the names of the library: `principalSubst` for `theta`,
so `principalSubst_double_solves` for `theta_double_solves`; `forestClass` for `classOf`,
`freeRayRef` and `freePortCount` for `portRef` and `freeCount`, `not_dual_freeRayRef` for
`noPartner_portRef`, `RawConstellation.linked_of_rayRef` for `linked_of_refs`, `unionContraction`
for `contraction`, and the others of the rename map. A supporting lemma, from a probe that the
earlier packages promoted but did not port it from, is here: `SolvableForest.left`
(`Probe/FrozenCutCoherence.lean`).

**Scope.** The localised, restricted reconstruction of `LocalisedStellar.Core`: counting classes, on
the library's ray-injective execution, #292's linear base and stable sites. Not ES2022 as printed,
and no equivalence with ES2022's semantics is claimed. MLL without units.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar

open SourceStellar

/-! ## Supporting lemmas -/

section Support

variable {σ : Signature} {X Y : RawConstellation σ} {B : Bool → Nat → Prop} {N : Nat}

/-- **The left side of a solvable forest is one.** -/
theorem SolvableForest.left (H : SolvableForest (X.disjointUnion Y) B N) :
    SolvableForest X B N := by
  obtain ⟨κ, hκ⟩ := H.solvable
  exact ⟨supportBelow_left H.support, (RawConstellation.RayEmbedding.inl X Y).atMostOnePartner
    H.partner, DependencyAcyclic.left_of_disjointUnion H.acyclic, fun i => κ (2 * i),
    fun s s' hd => hκ (s.relabel (RawConstellation.disjointUnion_even X Y _))
      (s'.relabel (RawConstellation.disjointUnion_even X Y _)) hd⟩

end Support

/-! ## Freezing and substitutions -/

/-- **Freezing commutes with plain substitutions.** -/
theorem freezeRay_subst {L : StableSite → Prop} {α : Nat → Term signature}
    (hα : ∀ z, PlainTerm (α z)) (t : Term signature) :
    freezeRay L (Term.subst α t) = Term.subst α (freezeRay L t) := by
  by_cases h : HasSelectedColour (siteColours L) t
  · rw [freezeRay_of_selected h, freezeRay_of_selected (h.subst α), underlying_subst_plain hα]
  · rw [freezeRay_of_not_selected h, freezeRay_of_not_selected fun h' => h
      (HasSelectedColour.of_subst_plain hα h')]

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
  rw [rayRef_disjointUnion_odd]
  exact D.active hq

theorem Pendants.ray_union {q : Nat} (hq : (Q q).isSome) :
    (R.disjointUnion Q).rayRef (2 * (D.ref q).1) (D.ref q).2 =
      some (siteRay (!D.sign q) (D.site q) (D.val q)) := by
  rw [rayRef_disjointUnion_even]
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
    rw [rayRef_disjointUnion_of_odd e] at hc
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
    · rw [rayRef_disjointUnion_of_even ea] at ha
      rw [rayRef_disjointUnion_of_even eb] at hb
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
    rw [isSome_disjointUnion_of_even e, show 2 * i / 2 = i by omega] at hn
    rwa [D.img_even]
  · obtain ⟨q, rfl⟩ : ∃ q, n = 2 * q + 1 := ⟨n / 2, by omega⟩
    rw [isSome_disjointUnion_of_odd e, show (2 * q + 1) / 2 = q by omega] at hn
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
      exact ih.tail (RawConstellation.linked_of_rayRef (a := (i, _)) (b := (i', _)) hx hy hd)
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
  exact RawConstellation.linked_of_rayRef (a := (2 * i, r.index.val)) (b := (2 * j, s.index.val))
    (by rw [rayRef_disjointUnion_even]; exact r.rayRef_eq)
        (by rw [rayRef_disjointUnion_even]; exact s.rayRef_eq) hd

/-- **A star is linked to the star that it belongs to.** -/
theorem Pendants.reach_two_img {n : Nat} (hn : ((R.disjointUnion Q) n).isSome) :
    (R.disjointUnion Q).LinkReach (siteColours L) n (2 * D.img n) := by
  rcases Nat.mod_two_eq_zero_or_one n with e | e
  · obtain ⟨i, rfl⟩ : ∃ i, n = 2 * i := ⟨n / 2, by omega⟩
    rw [D.img_even]
    exact .refl
  · obtain ⟨q, rfl⟩ : ∃ q, n = 2 * q + 1 := ⟨n / 2, by omega⟩
    rw [isSome_disjointUnion_of_odd e, show (2 * q + 1) / 2 = q by omega] at hn
    rw [D.img_odd]
    exact RawConstellation.LinkReach.single (RawConstellation.linked_of_rayRef (a := (2 * q + 1, 1))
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
theorem principalSubst_double_solves (H : SolvableForest (R.disjointUnion Q) (siteColours L) N) :
    R.LinksSolvedBySubstitutions (siteColours L) fun n => principalSubst hMGU H (2 * n) :=
  linksSolvedBySubstitutions_of_refs (κ := fun n => principalSubst hMGU H (2 * n)) fun a b _ _ ha hb
      hd =>
    principalSubst_solves hMGU H (a := (2 * a.1, a.2)) (b := (2 * b.1, b.2))
      (by rw [rayRef_disjointUnion_even]; exact ha) (by rw [rayRef_disjointUnion_even]; exact hb) hd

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
      exact linksSolvedBySubstitutions_refs hκ (a := (i, a.2)) (b := (j, b.2)) hx hy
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
    ((contractedStar hMGU (forestClass H' ⟨2 * o.val, ho⟩)).mapRays (freezeRay L)).Variant
      ((contractedStar hMGU (forestClass (SolvableForest.left H') o)).mapRays (freezeRay L)) := by
  let H : SolvableForest R (siteColours L) N := SolvableForest.left H'
  let d := forestClass H o
  let d' := forestClass H' ⟨2 * o.val, ho⟩
  -- the star of a free port of `d'` belongs to a star of the class `d`
  have hreach : ∀ g' : Fin (freePortCount d'),
      R.LinkReach (siteColours L) o.val (D.img (freeRayRef d' g').1) := by
    intro g'
    have hocc : ((R.disjointUnion Q) (freeRayRef d' g').1).isSome :=
      d'.onRaw.presentation.map.vertexDefined _
    have hcl : forestClass H' ⟨2 * o.val, ho⟩ = forestClass H' ⟨(freeRayRef d' g').1, hocc⟩ :=
      eq_forestClass H' (d := d') (o := ⟨(freeRayRef d' g').1, hocc⟩)
        ⟨presentedDiagramOver d'.onRaw, d'.onRaw_class, (freePortAt d' g').val.vertex, rfl⟩
    have := D.reach_img H' ((forestClass_eq_iff H' _ _).mp hcl)
    rwa [D.img_even] at this
  -- the ray that a free port of `d'` stands for, and the ray of the class there
  have hG : ∀ g' : Fin (freePortCount d'), ∃ x,
      R.rayRef (D.back (freeRayRef d' g')).1 (D.back (freeRayRef d' g')).2 = some x ∧
        (∀ (b : Nat × Nat) (y : Term signature), R.rayRef b.1 b.2 = some y →
          ¬ Dual (siteColours L) x y) ∧
        freezeRay L ((contractedStar hMGU d').2 g') =
          Term.subst (principalSubst hMGU H' (2 * (D.back (freeRayRef d' g')).1)) (freezeRay L x) :=
              by
    intro g'
    have hx := rayRef_freeRayRef d' g'
    rcases Nat.mod_two_eq_zero_or_one (freeRayRef d' g').1 with e | e
    · -- a ray of `R`
      obtain ⟨i, p, hip⟩ : ∃ i p, freeRayRef d' g' = (2 * i, p) :=
        ⟨(freeRayRef d' g').1 / 2, (freeRayRef d' g').2, Prod.ext (by
          show _ = 2 * ((freeRayRef d' g').1 / 2)
          omega) rfl⟩
      have hstar := contractedStar_freeRayRef hMGU H' d' g' hx
      rw [hip] at hx hstar
      rw [hip, D.back_even]
      have hxR := hx
      rw [rayRef_disjointUnion_even] at hxR
      refine ⟨_, hxR, fun b y hy hd => ?_, ?_⟩
      · refine not_dual_freeRayRef d' g' (b := (2 * b.1, b.2)) (by rw [hip]; exact hx) ?_ hd
        rw [rayRef_disjointUnion_even]
        exact hy
      · rw [hstar, freezeRay_subst (plainTerm_principalSubst hMGU H' _)]
    · -- a ray of a pendant star: its residue
      obtain ⟨q, p, hqp⟩ : ∃ q p, freeRayRef d' g' = (2 * q + 1, p) :=
        ⟨(freeRayRef d' g').1 / 2, (freeRayRef d' g').2, Prod.ext (by
          show _ = 2 * ((freeRayRef d' g').1 / 2) + 1
          omega) rfl⟩
      have hstar := contractedStar_freeRayRef hMGU H' d' g' hx
      rw [hqp] at hx hstar
      have hxQ := hx
      rw [rayRef_disjointUnion_odd] at hxQ
      have hq : (Q q).isSome := RawConstellation.isSome_of_rayRef hxQ
      rcases D.pos hxQ with rfl | rfl
      · rw [hqp, D.back_odd]
        refine ⟨_, D.ray hq, fun b y hy hd => ?_, ?_⟩
        · have := D.alone H' hq (a := (2 * b.1, b.2)) (by rw [rayRef_disjointUnion_even]; exact hy)
            hd
          have := (Prod.mk.inj this).1
          omega
        · rw [D.residue hq] at hxQ
          have hθ := principalSubst_solves hMGU H' (a := (2 * q + 1, 1))
            (b := (2 * (D.ref q).1, (D.ref q).2)) (D.active_union hq) (D.ray_union hq) (D.dual hq)
          rw [hstar, ← Option.some.inj hxQ, freezeRay_subst (plainTerm_principalSubst hMGU H' _),
            freezeRay_of_not_selected (PlainTerm.not_hasSelectedColour
                (PlainTerm.underlying_is_plain _)),
            freezeRay_of_selected ((hasSelectedColour_siteRay_iff (D.val_plain hq)).mpr
                (D.site_mem hq))]
          exact hθ
      · exfalso
        rw [D.active hq] at hxQ
        exact not_dual_freeRayRef d' g' (b := (2 * (D.ref q).1, (D.ref q).2))
          (by rw [hqp]; exact D.active_union hq) (D.ray_union hq) (D.dual hq)
  -- the correspondence of the free ports
  have hF : ∀ g' : Fin (freePortCount d'), ∃ g : Fin (freePortCount d),
      freeRayRef d g = D.back (freeRayRef d' g') := by
    intro g'
    obtain ⟨x, hx, hno, -⟩ := hG g'
    have hocc : (R (D.back (freeRayRef d' g')).1).isSome := RawConstellation.isSome_of_rayRef hx
    have hcl : forestClass H ⟨(D.back (freeRayRef d' g')).1, hocc⟩ = d := by
      refine ((forestClass_eq_iff H o ⟨(D.back (freeRayRef d' g')).1, hocc⟩).mpr ?_).symm
      show R.LinkReach (siteColours L) o.val (D.back (freeRayRef d' g')).1
      rw [D.back_fst]
      exact hreach g'
    have hv : d.HasVertexAt (D.back (freeRayRef d' g')).1 :=
      hcl ▸ forestClass_hasVertexAt H ⟨(D.back (freeRayRef d' g')).1, hocc⟩
    exact exists_freeRayRef_of_hasVertexAt H hx hv hno
  let F : Fin (freePortCount d') → Fin (freePortCount d) := fun g' => Classical.choose (hF g')
  have hFs : ∀ g', freeRayRef d (F g') = D.back (freeRayRef d' g') := fun g' =>
    Classical.choose_spec (hF g')
  -- a free port at a pendant star is at its residue, and the ray consumed is not a free ray
  have hres : ∀ (g' : Fin (freePortCount d')) {q p : Nat}, freeRayRef d' g' = (2 * q + 1, p) →
      (Q q).isSome ∧ p = 0 := by
    intro g' q p h
    have hx := rayRef_freeRayRef d' g'
    rw [h, rayRef_disjointUnion_odd] at hx
    have hq : (Q q).isSome := RawConstellation.isSome_of_rayRef hx
    rcases D.pos hx with hp | hp
    · exact ⟨hq, hp⟩
    · subst hp
      exact absurd (D.dual hq) (not_dual_freeRayRef d' g' (b := (2 * (D.ref q).1, (D.ref q).2))
        (by rw [h]; exact D.active_union hq) (D.ray_union hq))
  have hfree : ∀ (g' : Fin (freePortCount d')) {q : Nat}, (Q q).isSome →
      freeRayRef d' g' ≠ (2 * (D.ref q).1, (D.ref q).2) := by
    intro g' q hq h
    exact not_dual_freeRayRef d' g' (b := (2 * q + 1, 1)) (by rw [h]; exact D.ray_union hq)
      (D.active_union hq) (D.dual hq).symm
  have hinj : Function.Injective F := by
    intro g₁ g₂ e
    have hb : D.back (freeRayRef d' g₁) = D.back (freeRayRef d' g₂) := by rw [← hFs g₁, ← hFs g₂, e]
    refine Fin.ext (freeRayRef_inj H' ?_).2
    have split : ∀ g' : Fin (freePortCount d'), (∃ i p, freeRayRef d' g' = (2 * i, p)) ∨
        ∃ q, (Q q).isSome ∧ freeRayRef d' g' = (2 * q + 1, 0) := by
      intro g'
      rcases Nat.mod_two_eq_zero_or_one (freeRayRef d' g').1 with e | e
      · exact .inl ⟨(freeRayRef d' g').1 / 2, (freeRayRef d' g').2, Prod.ext (by
          show _ = 2 * ((freeRayRef d' g').1 / 2)
          omega) rfl⟩
      · have h : freeRayRef d' g' = (2 * ((freeRayRef d' g').1 / 2) + 1, (freeRayRef d' g').2) :=
          Prod.ext (by show _ = 2 * ((freeRayRef d' g').1 / 2) + 1; omega) rfl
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
  have hsurj : ∀ g : Fin (freePortCount d), ∃ g', F g' = g := by
    intro g
    have hx := rayRef_freeRayRef d g
    have hocc : (R (freeRayRef d g).1).isSome := d.onRaw.presentation.map.vertexDefined _
    have hcl : forestClass H o = forestClass H ⟨(freeRayRef d g).1, hocc⟩ :=
      eq_forestClass H (d := d) (o := ⟨(freeRayRef d g).1, hocc⟩)
        ⟨presentedDiagramOver d.onRaw, d.onRaw_class, (freePortAt d g).val.vertex, rfl⟩
    have hr : (R.disjointUnion Q).LinkReach (siteColours L) (2 * o.val) (2 * (freeRayRef d g).1) :=
      reach_double ((forestClass_eq_iff H _ _).mp hcl)
    have hocc₂ : ((R.disjointUnion Q) (2 * (freeRayRef d g).1)).isSome := by
      rw [isSome_disjointUnion_of_even (by omega), show 2 * (freeRayRef d g).1 / 2 =
          (freeRayRef d g).1 by omega]
      exact hocc
    have hv : d'.HasVertexAt (2 * (freeRayRef d g).1) := by
      have := forestClass_hasVertexAt H' ⟨2 * (freeRayRef d g).1, hocc₂⟩
      rwa [← (forestClass_eq_iff H' ⟨2 * o.val, ho⟩ ⟨2 * (freeRayRef d g).1, hocc₂⟩).mpr hr] at this
    -- it is enough to find a free port that stands for this one
    have hfin : ∀ g' : Fin (freePortCount d'), D.back (freeRayRef d' g') = freeRayRef d g → F g' = g
        :=
      fun g' h => Fin.ext (freeRayRef_inj H ((hFs g').trans h)).2
    by_cases hq : ∃ q, (Q q).isSome ∧ D.ref q = freeRayRef d g
    · obtain ⟨q, hq, hqg⟩ := hq
      have hocc₃ : ((R.disjointUnion Q) (2 * q + 1)).isSome := by
        rw [isSome_disjointUnion_of_odd (by omega), show (2 * q + 1) / 2 = q by omega]
        exact hq
      have hr₃ : (R.disjointUnion Q).LinkReach (siteColours L) (2 * q + 1)
          (2 * (freeRayRef d g).1) := by
        have := D.reach_two_img hocc₃
        rwa [D.img_odd, hqg] at this
      have hv₃ : d'.HasVertexAt (2 * q + 1) := by
        have h₁ := (forestClass_eq_iff H' ⟨2 * q + 1, hocc₃⟩ ⟨_, hocc₂⟩).mpr hr₃
        have h₂ := (forestClass_eq_iff H' ⟨2 * o.val, ho⟩ ⟨_, hocc₂⟩).mpr hr
        have := forestClass_hasVertexAt H' ⟨2 * q + 1, hocc₃⟩
        rw [h₁, ← h₂] at this
        exact this
      obtain ⟨g', hg'⟩ := exists_freeRayRef_of_hasVertexAt H' (a := (2 * q + 1, 0))
        (by rw [rayRef_disjointUnion_odd]; exact D.residue hq) hv₃ fun _ _ _ hd =>
          PlainTerm.not_hasSelectedColour (PlainTerm.underlying_is_plain _) hd.1
      exact ⟨g', hfin g' (by rw [hg', D.back_odd, hqg])⟩
    · obtain ⟨g', hg'⟩ := exists_freeRayRef_of_hasVertexAt H'
        (a := (2 * (freeRayRef d g).1, (freeRayRef d g).2))
        (by rw [rayRef_disjointUnion_even]; exact hx) hv fun b y hy hd => by
          rcases D.linked H' (a := (2 * (freeRayRef d g).1, (freeRayRef d g).2))
            (by rw [rayRef_disjointUnion_even]; exact hx) hy hd with
            ⟨i, j, -, -, -, hyR⟩ | ⟨q, hqs, ⟨ha, -, -⟩ | ⟨-, ha, -⟩⟩
          · exact not_dual_freeRayRef d g (b := (j, b.2)) hx hyR hd
          · have := (Prod.mk.inj ha).1
            omega
          · have h₁ := (Prod.mk.inj ha).1
            have h₂ := (Prod.mk.inj ha).2
            exact hq ⟨q, hqs, Prod.ext (by omega) h₂.symm⟩
      exact ⟨g', hfin g' (by rw [hg', D.back_even])⟩
  let πb : IndexBijection (Fin (freePortCount d')) (Fin (freePortCount d)) :=
    IndexBijection.ofBijective F hinj hsurj
  -- the two substitutions
  obtain ⟨τ, hτ⟩ := exists_factor_principalSubst hMGU H (principalSubst_double_solves hMGU H') o
  obtain ⟨σ, hσ⟩ := exists_factor_principalSubst hMGU H' (D.extend_solves H'
    (principalSubst_linksSolved hMGU H)) ⟨2 * o.val, ho⟩
  have hclass : ∀ g' : Fin (freePortCount d'), ∃ hocc : (R (D.back (freeRayRef d' g')).1).isSome,
      forestClass H ⟨(D.back (freeRayRef d' g')).1, hocc⟩ = forestClass H o := by
    intro g'
    obtain ⟨x, hx, -, -⟩ := hG g'
    have hocc : (R (D.back (freeRayRef d' g')).1).isSome := RawConstellation.isSome_of_rayRef hx
    refine ⟨hocc, ((forestClass_eq_iff H o ⟨(D.back (freeRayRef d' g')).1, hocc⟩).mpr ?_).symm⟩
    show R.LinkReach (siteColours L) o.val (D.back (freeRayRef d' g')).1
    rw [D.back_fst]
    exact hreach g'
  -- the frozen rays of the two stars
  have hB : ∀ (g' : Fin (freePortCount d')) {x : Term signature},
      R.rayRef (D.back (freeRayRef d' g')).1 (D.back (freeRayRef d' g')).2 = some x →
      freezeRay L ((contractedStar hMGU d).2 (F g')) =
        Term.subst (principalSubst hMGU H (D.back (freeRayRef d' g')).1) (freezeRay L x) := by
    intro g' x hx
    rw [contractedStar_freeRayRef hMGU H d (F g') (by rw [hFs g']; exact hx), hFs g',
      freezeRay_subst (plainTerm_principalSubst hMGU H _)]
  have h : ∀ g', Term.subst σ (freezeRay L ((contractedStar hMGU d').2 g')) =
      freezeRay L ((contractedStar hMGU d).2 (πb.forward g')) := by
    intro g'
    obtain ⟨x, hx, -, hA⟩ := hG g'
    obtain ⟨hocc, hcl⟩ := hclass g'
    show _ = freezeRay L ((contractedStar hMGU d).2 (F g'))
    rw [hA, hB g' hx, SourceDualDescent.subst_subst]
    have hocc₂ : ((R.disjointUnion Q) (2 * (D.back (freeRayRef d' g')).1)).isSome := by
      rw [isSome_disjointUnion_of_even (by omega),
        show 2 * (D.back (freeRayRef d' g')).1 / 2 = (D.back (freeRayRef d' g')).1 by omega]
      exact hocc
    congr 1
    funext z
    have hcl' : forestClass H' ⟨2 * (D.back (freeRayRef d' g')).1, hocc₂⟩ =
        forestClass H' ⟨2 * o.val, ho⟩ :=
      (forestClass_eq_iff H' _ _).mpr (reach_double ((forestClass_eq_iff H _ _).mp hcl))
    rw [hσ ⟨2 * (D.back (freeRayRef d' g')).1, hocc₂⟩ hcl' z, D.extend_even]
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
    exact hτ ⟨(D.back (freeRayRef d' g')).1, hocc⟩ hcl z
  exact rawStar_variant_of_mutual_instances
    (a := fun g' : Fin (freePortCount d') => freezeRay L ((contractedStar hMGU d').2 g'))
    (b := fun g : Fin (freePortCount d) => freezeRay L ((contractedStar hMGU d).2 g)) πb h h'

/-- **Pendant stars contract to nothing new**, up to presentation: the frozen contraction of
`R ⊎ Q` at `L`, for `Q` pendant stars of `R`, is that of `R`. -/
theorem Pendants.frozenContraction_equivalent (D : Pendants L R Q)
    (H' : SolvableForest (R.disjointUnion Q) (siteColours L) N) :
    (frozenContraction hMGU L (R.disjointUnion Q)).PresentationEquivalent
      (frozenContraction hMGU L R) := by
  let H : SolvableForest R (siteColours L) N := SolvableForest.left H'
  have h2 : ∀ o : R.Occurrence, ((R.disjointUnion Q) (2 * o.val)).isSome := fun o => by
    rw [isSome_disjointUnion_of_even (by omega), show 2 * o.val / 2 = o.val by omega]
    exact o.property
  -- the correspondence of the classes
  let f : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) (siteColours L) →
      RayInjectiveCorrectSaturatedDiagram (quotientOfRaw (R.disjointUnion Q)) (siteColours L) :=
    fun d => forestClass H' ⟨2 * (Classical.choose (exists_eq_forestClass H d)).val, h2 _⟩
  have hfo : ∀ o : R.Occurrence, f (forestClass H o) = forestClass H' ⟨2 * o.val, h2 o⟩ := fun o =>
    (forestClass_eq_iff H' _ _).mpr (reach_double ((forestClass_eq_iff H _ _).mp
      (Classical.choose_spec (exists_eq_forestClass H (forestClass H o))).symm))
  have hinj : Function.Injective f := by
    intro d₁ d₂ e
    obtain ⟨o₁, rfl⟩ := exists_eq_forestClass H d₁
    obtain ⟨o₂, rfl⟩ := exists_eq_forestClass H d₂
    rw [hfo, hfo] at e
    have := D.reach_img H' ((forestClass_eq_iff H' _ _).mp e)
    rw [D.img_even, D.img_even] at this
    exact (forestClass_eq_iff H _ _).mpr this
  have hsurj : ∀ d', ∃ d, f d = d' := by
    intro d'
    obtain ⟨o', rfl⟩ := exists_eq_forestClass H' d'
    let o : R.Occurrence := ⟨D.img o'.val, D.img_isSome o'.property⟩
    refine ⟨forestClass H o, ?_⟩
    rw [hfo]
    exact ((forestClass_eq_iff H' o' ⟨2 * o.val, h2 o⟩).mpr (D.reach_two_img o'.property)).symm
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
  obtain ⟨o, rfl⟩ := exists_eq_forestClass H d
  rw [hfo]
  exact D.star_variant hMGU H' o (h2 o)

end Contract

end TranscendentalSyntax.MLL.LocalisedStellar
