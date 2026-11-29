import Experiments.LocalisedStellar.Core
import TranscendentalSyntax.TermVariables

/-!
# The localised stellar model: test frames

The frames in which the soundness proof of the localised stellar model ((V0) in #58, C3) tests a
vehicle: a vehicle side and a test side at the sites `S`, with the signs `σ`, glued into one
constellation, and the payload facts that the proof uses on them. Like the rest of the model, this
is an experimental alternative in the blueprint's sense (role X), not ES2022 as printed; (c) stays
the established reconstruction in the main library.

**What it provides to the soundness proof.**
- The two sides. A vehicle side `V` (`VehicleSide V S σ`) has only site rays `σℓ ℓ(w)`, at sites
  `ℓ` of `S`, with plain payloads `w`, at most one at each site. A test side `T`
  (`TestSide T S σ`) is located at `S`, has at most one ray of the opposite sign `!σℓ` at each
  site `ℓ`, and that ray unifies with none of `T`'s rays of sign `σℓ` at `ℓ`.
- The frame `V ⊎ T` (`frame`: `V`'s stars at even indices, `T`'s at odd ones). Its links are
  exactly the pairs of `V`'s ray at a site and `T`'s opposite ray there with unifiable payloads
  (`FrameLink`, `frameLink_of_linkedRefs`, `frame_linked`), and every ray has at most one partner
  (`frame_atMostOnePartner`). One substitution per star that equates the payloads of these pairs
  solves the frame's links (`frame_linksSolvedBySubstitutions`); with it, one class gives
  connectivity and no cycle (`frame_linkReach_of_singleClass`,
  `frame_dependencyAcyclic_of_singleClass`).
- What a generic vehicle forces. If `V` has, at every site of `S`, a ray whose payload unifies with
  every payload, then every `T` located at `S` with at most one partner per ray in `V ⊎ T` is a test
  side (`testSide_of_atMostOnePartner`). Test sides at disjoint sites make one (`TestSide.union`),
  a test side depends on the signs only at its sites (`TestSide.congr`), and a vehicle side of
  bounded support lies in `𝒰ᵒ_S`, having no link (`VehicleSide.universe`).
- Payloads. The plain part of a term (`plainPart`: its coloured subterms replaced by `X`) and its
  ground plain part (`groundPlainPart`: then every variable `r`); ground terms (`Term.Ground`) and
  the index payloads `i·g`; the payloads of two site rays from their substituted underlying terms
  (`subst_underlying_siteRay_inj`); the links of two site rays of opposite signs at one site
  (`dual_siteRay_not_right`, `dual_siteRay_not_left`).

**Its contract here** (stated in full in `LocalisedStellar.Core`).
- Item 1 [H3]: correct saturated classes of the library's ray-injective execution, read through one
  substitution per star (`RawConstellation.LinksSolvedBySubstitutions`) and the library's lemmas on
  them.
- Item 2 [H4]: site rays and located rays, and their links (`dual_siteRay_iff`, `dual_located`).
- Item 4 [H3, H4]: the universe `𝒰ᵒ_S`, in `VehicleSide.universe`.
Negation, the basis and relocation are not used here, so neither are H1 and H2.

**Changes from the research proofs.** The statements are those of the probes, under new names,
with one change of form. A ground term is the library's structural `Term.Ground` (no variable
anywhere), not the probes' `Ground g := ∀ θ, Term.subst θ g = g`. The two notions agree on every
term of the model's signature (`ground_iff_forall_subst_eq`), so the four statements that mention
them (`ground_subst_const`, `ground_indexTerm`, `ground_dot_indexTerm`, `ground_groundPlainPart`)
change form, not content. The other changes are in proofs only:
- the probes' lemmas on the rays and stars of a union give way to the library's
  `RawConstellation.rayRef_disjointUnion`, `ProofStructure.rayRef_even` and `rayRef_odd`;
- the probes' union of two members of the universe at apart sites is #367's `Universe.union`, with
  its arguments in another order, and is not repeated here.

**Scope.** The localised, restricted reconstruction of `LocalisedStellar.Core`: counting classes, on
the library's ray-injective execution, #292's linear base and stable sites. Not ES2022 as printed,
and no equivalence with ES2022's semantics is claimed.

**Not here.** Soundness itself (`LocalisedStellar.Soundness`, through the star partitions of
`LocalisedStellar.StarPartitions`), and the interfaces that supply the frame's payload-level
solutions: `LocalisedStellar.Interface` gives them for the atoms and the `⊗` step, and
`LocalisedStellar.FormulaInterfaces` for the `⅋` step, so for every formula. Nor one class from a
rank on the frame, the probe's `gl_glue`, which the promotion does not use. Statements of the
research probes `Probe/V0Nested.lean` (its frame), `Probe/V0Tree.lean` (its terms) and
`Probe/V0Contraction.lean` (branch `research/c3-v0-completeness`, unchanged), under the names
here.

**Moved here.** `unifiable_var_right` (every payload unifies with a variable, on the right) and
`located_frame` (the frame of two constellations located at `L` is located at `L`) come from the
probe `Probe/AdmissibleSeparation.lean` (branch `research/c3-r00-products` at 408998d), through
Theorem D2's module `LocalisedStellar.AdmissibleSeparation` (PR E2). PR E4 of the R00 promotion
(#58, C3) moved them here unchanged, beside `unifiable_var` and `frame`, since the proofs of D4
use them without D2.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar

open SourceStellar

/-! ## Payloads -/

section Payloads

/-- **The plain part of a term**: its coloured subterms replaced by `X`. -/
def plainPart : Term signature → Term signature
  | .var x => .var x
  | .app (.plain f) args => .app (.plain f) (fun i => plainPart (args i))
  | .app (.colour _ _ _) _ => X

theorem plainTerm_plainPart : ∀ t : Term signature, PlainTerm (plainPart t)
  | .var x => .var x
  | .app (.plain f) args => .app f _ (fun i => plainTerm_plainPart (args i))
  | .app (.colour _ _ _) _ => plainTerm_X

theorem plainPart_subst {t : Term signature} (ht : PlainTerm t) (α : Nat → Term signature) :
    plainPart (Term.subst α t) = Term.subst (fun x => plainPart (α x)) t := by
  induction ht with
  | var x => rfl
  | app f args _ ih =>
      change Term.app (.plain f) (fun i => plainPart (Term.subst α (args i))) =
        Term.app (.plain f) (fun i => Term.subst _ (args i))
      exact congrArg _ (funext ih)

theorem plainPart_of_plain {t : Term signature} (ht : PlainTerm t) : plainPart t = t := by
  induction ht with
  | var x => rfl
  | app f args _ ih =>
      change Term.app (.plain f) (fun i => plainPart (args i)) = Term.app (.plain f) args
      exact congrArg _ (funext ih)

/-- **A ground term is fixed by every substitution.** -/
theorem subst_eq_self_of_ground : ∀ {t : Term signature}, Term.Ground t →
    ∀ θ : Nat → Term signature, Term.subst θ t = t
  | .var _, h, _ => h.elim
  | .app f args, h, θ => by
      show Term.app f (fun i => Term.subst θ (args i)) = Term.app f args
      congr 1
      funext i
      exact subst_eq_self_of_ground (h i) θ

/-- **Substituting one ground term for every variable gives a ground term.** -/
theorem ground_subst_const {c : Term signature} (hc : Term.Ground c) (t : Term signature) :
    Term.Ground (Term.subst (fun _ => c) t) := by
  induction t with
  | var _ => exact hc
  | app f args ih => exact fun i => ih i

/-- **A term is ground exactly when every substitution fixes it**: the library's structural
`Term.Ground` is the research probes' notion of a ground term, on the model's signature. -/
theorem ground_iff_forall_subst_eq (g : Term signature) :
    Term.Ground g ↔ ∀ θ : Nat → Term signature, Term.subst θ g = g := by
  refine ⟨fun h θ => subst_eq_self_of_ground h θ, fun h => ?_⟩
  have hc : Term.Ground (branchTerm .left : Term signature) := by
    unfold branchTerm; intro i; exact i.elim0
  have := ground_subst_const hc g
  rwa [h] at this

theorem ground_indexTerm (n : Nat) : Term.Ground (indexTerm n : Term signature) :=
  (ground_iff_forall_subst_eq _).mpr fun θ => subst_indexTerm θ n

/-- **The index payload `i·g` is ground when `g` is.** -/
theorem ground_dot_indexTerm (i : Nat) {g : Term signature} (hg : Term.Ground g) :
    Term.Ground (dot (indexTerm i) g) :=
  (ground_iff_forall_subst_eq _).mpr fun θ => by
    rw [subst_dot, subst_indexTerm, subst_eq_self_of_ground hg]

/-- **The ground plain part of a term**: its plain part, with every variable the ground `r`. -/
def groundPlainPart (u : Term signature) : Term signature :=
  Term.subst (fun _ => indexTerm 0) (plainPart u)

theorem ground_groundPlainPart (u : Term signature) : Term.Ground (groundPlainPart u) :=
  ground_subst_const (ground_indexTerm 0) _

theorem plainTerm_groundPlainPart (u : Term signature) : PlainTerm (groundPlainPart u) :=
  PlainTerm.subst_closed (plainTerm_plainPart u) _ fun _ => plainTerm_indexTerm 0

theorem subst_indexX (θ : Nat → Term signature) (i : Nat) :
    Term.subst θ (dot (indexTerm i) X) = dot (indexTerm i) (θ 0) := by
  rw [subst_dot, subst_indexTerm]; rfl

/-- **The index payload `i·g` is plain when `g` is.** -/
theorem plainTerm_dot_indexTerm (i : Nat) {g : Term signature} (hg : PlainTerm g) :
    PlainTerm (dot (indexTerm i) g) :=
  plainTerm_dot (plainTerm_indexTerm i) hg

/-- **Equal underlying site rays have equal substituted payloads.** -/
theorem subst_underlying_siteRay_inj {α β : Nat → Term signature} {b b' : Bool}
    {ℓ ℓ' : StableSite} {t s : Term signature} (ht : PlainTerm t) (hs : PlainTerm s)
    (h : Term.subst α (Term.underlying (siteRay b ℓ t)) =
      Term.subst β (Term.underlying (siteRay b' ℓ' s))) :
    Term.subst α t = Term.subst β s := by
  rw [subst_underlying_siteRay _ _ _ ht, subst_underlying_siteRay _ _ _ hs] at h
  injection h with hh ha
  injection hh with hc
  have hℓ := StableSite.colour_injective hc
  subst hℓ
  exact congrFun (eq_of_heq ha) ⟨0, arity_site ℓ⟩

/-- **A variable unifies with every payload.** -/
theorem unifiable_var (n : Nat) (s : Term signature) : Unifiable (.var n) s :=
  ⟨fun _ => s, fun x => .var x, by rw [Term.subst_var]; rfl⟩

/-- **Every payload unifies with a variable**, on the right. Moved here unchanged from
`LocalisedStellar.AdmissibleSeparation` by PR E4 of the R00 promotion (#58, C3). -/
theorem unifiable_var_right (t : Term signature) (z : Nat) : Unifiable t (.var z) :=
  (unifiable_var z t).symm

/-- **A site ray of a located constellation** has a plain payload and a site in the location. -/
theorem Located.rayRef_siteRay {L : StableSite → Prop} {Φ : RawConstellation signature}
    (h : Located L Φ) {k p : Nat} {b : Bool} {ℓ : StableSite} {t : Term signature}
    (hx : Φ.rayRef k p = some (siteRay b ℓ t)) : PlainTerm t ∧ L ℓ := by
  rcases h _ _ _ hx with ⟨b', ℓ', t', hℓ, ht, he⟩ | hp
  · obtain ⟨-, rfl, rfl⟩ := siteRay_inj he; exact ⟨ht, hℓ⟩
  · exact absurd hp siteRay_not_plain

/-- **`±ℓ(w)` and `∓ℓ(t)` are linked** when their payloads are plain and unify. -/
theorem dual_siteRay_not_right {b : Bool} {ℓ : StableSite} {w t : Term signature}
    (hw : PlainTerm w) (ht : PlainTerm t) (hu : Unifiable w t) :
    Dual selectStable (siteRay b ℓ w) (siteRay (!b) ℓ t) :=
  (dual_siteRay_iff hw ht).mpr ⟨(Bool.not_not b).symm, rfl, hu⟩

/-- **`∓ℓ(t)` and `±ℓ(w)` are linked** when their payloads are plain and unify. -/
theorem dual_siteRay_not_left {b : Bool} {ℓ : StableSite} {w t : Term signature}
    (hw : PlainTerm w) (ht : PlainTerm t) (hu : Unifiable t w) :
    Dual selectStable (siteRay (!b) ℓ t) (siteRay b ℓ w) :=
  (dual_siteRay_iff ht hw).mpr ⟨rfl, rfl, hu⟩

end Payloads

/-! ## The frame of a vehicle side and a test side -/

section Frame

variable {V T : RawConstellation signature} {S : StableSite → Prop} {σ : StableSite → Bool}

/-- **The vehicle side**: every ray is a site ray `σℓ ℓ(w)` at a site of `S` with plain `w`, at most
one ray at each site. -/
structure VehicleSide (V : RawConstellation signature) (S : StableSite → Prop)
    (σ : StableSite → Bool) : Prop where
  isSiteRay : ∀ {k p : Nat} {x : Term signature}, V.rayRef k p = some x →
    ∃ ℓ w, S ℓ ∧ PlainTerm w ∧ x = siteRay (σ ℓ) ℓ w
  uniq : ∀ {ℓ : StableSite} {k p k' p' : Nat} {w w' : Term signature},
    V.rayRef k p = some (siteRay (σ ℓ) ℓ w) → V.rayRef k' p' = some (siteRay (σ ℓ) ℓ w') →
      (k, p) = (k', p')

/-- **The test side**: located at `S`, with at most one ray of sign `!σℓ` at each site `ℓ`, which
unifies with none of the side's own rays of sign `σℓ` at `ℓ`. -/
structure TestSide (T : RawConstellation signature) (S : StableSite → Prop)
    (σ : StableSite → Bool) : Prop where
  loc : Located S T
  uniq : ∀ {ℓ : StableSite} {k p k' p' : Nat} {t t' : Term signature},
    T.rayRef k p = some (siteRay (!σ ℓ) ℓ t) → T.rayRef k' p' = some (siteRay (!σ ℓ) ℓ t') →
      (k, p) = (k', p')
  free : ∀ {ℓ : StableSite} {k p k' p' : Nat} {t s : Term signature},
    T.rayRef k p = some (siteRay (!σ ℓ) ℓ t) → T.rayRef k' p' = some (siteRay (σ ℓ) ℓ s) →
      ¬ Unifiable t s

/-- **The frame `V ⊎ T`**: `V`'s stars at even indices, `T`'s at odd ones. -/
abbrev frame (V T : RawConstellation signature) : RawConstellation signature := V.disjointUnion T

/-- **The frame of two constellations located at `L` is located at `L`.** Moved here unchanged from
`LocalisedStellar.AdmissibleSeparation` by PR E4 of the R00 promotion (#58, C3). -/
theorem located_frame {L : StableSite → Prop} {A B : RawConstellation signature}
    (hA : Located L A) (hB : Located L B) : Located L (frame A B) := fun n p x hx => by
  rw [RawConstellation.rayRef_disjointUnion] at hx
  split at hx
  · exact hA _ _ _ hx
  · exact hB _ _ _ hx

theorem frame_located (hV : VehicleSide V S σ) (hT : TestSide T S σ) : Located S (frame V T) :=
  fun n p x hx => by
    rw [RawConstellation.rayRef_disjointUnion] at hx
    split at hx
    · obtain ⟨ℓ, w, hℓ, hw, rfl⟩ := hV.isSiteRay hx
      exact .inl ⟨_, _, _, hℓ, hw, rfl⟩
    · exact hT.loc _ _ _ hx

/-- **The links of the frame `V ⊎ T`**, vehicle end first. -/
def FrameLink (V T : RawConstellation signature) (σ : StableSite → Bool) (a b : Nat × Nat) :
    Prop :=
  ∃ (ℓ : StableSite) (k p k' p' : Nat) (w t : Term signature),
    V.rayRef k p = some (siteRay (σ ℓ) ℓ w) ∧ T.rayRef k' p' = some (siteRay (!σ ℓ) ℓ t) ∧
      Unifiable w t ∧ a = (2 * k, p) ∧ b = (2 * k' + 1, p')

/-- **A ray of a vehicle side** has a plain payload, a site of `S` and the sign of its site. -/
theorem VehicleSide.rayRef_siteRay (hV : VehicleSide V S σ) {k p : Nat} {b : Bool}
    {ℓ : StableSite} {w : Term signature} (h : V.rayRef k p = some (siteRay b ℓ w)) :
    PlainTerm w ∧ S ℓ ∧ b = σ ℓ := by
  obtain ⟨ℓ', w', hℓ, hw, e⟩ := hV.isSiteRay h
  obtain ⟨rfl, rfl, rfl⟩ := siteRay_inj e
  exact ⟨hw, hℓ, rfl⟩

/-- **Every link of the frame is a frame link**, in one orientation or the other. -/
theorem frameLink_of_linkedRefs (hV : VehicleSide V S σ) (hT : TestSide T S σ) {a b : Nat × Nat}
    (h : (frame V T).LinkedRefs selectStable a b) : FrameLink V T σ a b ∨ FrameLink V T σ b a := by
  obtain ⟨x, y, hx, hy, hd⟩ := h
  have hloc := frame_located hV hT
  obtain ⟨c, ℓ, t, s, -, -, ht, hs, rfl, rfl, hu⟩ := dual_located (hloc _ _ _ hx) (hloc _ _ _ hy) hd
  rw [RawConstellation.rayRef_disjointUnion] at hx hy
  split at hx <;> split at hy
  · obtain ⟨-, -, e1⟩ := hV.rayRef_siteRay hx
    obtain ⟨-, -, e2⟩ := hV.rayRef_siteRay hy
    exact absurd (e1.trans e2.symm) (Bool.eq_not_self c).mp
  · obtain ⟨-, -, rfl⟩ := hV.rayRef_siteRay hx
    exact .inl ⟨ℓ, _, _, _, _, t, s, hx, hy, hu, Prod.ext (by simp only; omega) rfl,
      Prod.ext (by simp only; omega) rfl⟩
  · obtain ⟨-, -, e⟩ := hV.rayRef_siteRay hy
    have hc : c = !σ ℓ := by rw [← e, Bool.not_not]
    subst hc
    rw [Bool.not_not] at hy
    exact .inr ⟨ℓ, _, _, _, _, s, t, hy, hx, hu.symm, Prod.ext (by simp only; omega) rfl,
      Prod.ext (by simp only; omega) rfl⟩
  · by_cases hc : c = σ ℓ
    · subst hc
      exact absurd hu.symm (hT.free hy hx)
    · have hc' : c = !σ ℓ := by cases c <;> cases h : σ ℓ <;> simp_all
      subst hc'
      rw [Bool.not_not] at hy
      exact absurd hu (hT.free hx hy)

/-- **A vehicle ray and a test ray at one site, with unifiable payloads, are linked.** -/
theorem frame_dual (hV : VehicleSide V S σ) (hT : TestSide T S σ) {ℓ : StableSite}
    {k p k' p' : Nat} {w t : Term signature} (hv : V.rayRef k p = some (siteRay (σ ℓ) ℓ w))
    (ht : T.rayRef k' p' = some (siteRay (!σ ℓ) ℓ t)) (hu : Unifiable w t) :
    Dual selectStable (siteRay (σ ℓ) ℓ w) (siteRay (!σ ℓ) ℓ t) :=
  dual_siteRay_not_right (hV.rayRef_siteRay hv).1 (hT.loc.rayRef_siteRay ht).1 hu

/-- **A link of the frame, as a link of its stars**, vehicle star first. -/
theorem frame_linked (hV : VehicleSide V S σ) (hT : TestSide T S σ) {ℓ : StableSite}
    {k p k' p' : Nat} {w t : Term signature} (hv : V.rayRef k p = some (siteRay (σ ℓ) ℓ w))
    (ht : T.rayRef k' p' = some (siteRay (!σ ℓ) ℓ t)) (hu : Unifiable w t) :
    (frame V T).Linked selectStable (2 * k) (2 * k' + 1) :=
  RawConstellation.linked_of_rayRef (a := (2 * k, p)) (b := (2 * k' + 1, p'))
    (ProofStructure.rayRef_even hv) (rayRef_odd ht) (frame_dual hV hT hv ht hu)

/-- **A link of the frame, as a link of its stars**, test star first. -/
theorem frame_linked_symm (hV : VehicleSide V S σ) (hT : TestSide T S σ) {ℓ : StableSite}
    {k p k' p' : Nat} {w t : Term signature} (hv : V.rayRef k p = some (siteRay (σ ℓ) ℓ w))
    (ht : T.rayRef k' p' = some (siteRay (!σ ℓ) ℓ t)) (hu : Unifiable w t) :
    (frame V T).Linked selectStable (2 * k' + 1) (2 * k) :=
  RawConstellation.linked_of_rayRef (a := (2 * k' + 1, p')) (b := (2 * k, p))
    (rayRef_odd ht) (ProofStructure.rayRef_even hv) (frame_dual hV hT hv ht hu).symm

theorem FrameLink.parity {a b : Nat × Nat} (h : FrameLink V T σ a b) :
    a.1 % 2 = 0 ∧ b.1 % 2 = 1 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, rfl, rfl⟩ := h
  exact ⟨by simp only; omega, by simp only; omega⟩

/-- **At most one partner** in the frame `V ⊎ T`. -/
theorem frame_atMostOnePartner (hV : VehicleSide V S σ) (hT : TestSide T S σ) :
    (frame V T).AtMostOnePartner selectStable :=
  RawConstellation.atMostOnePartner_iff_refs.mpr fun a b c v w w' ha hb hc hd hd' => by
    rcases frameLink_of_linkedRefs hV hT ⟨_, _, ha, hb, hd⟩ with H | H <;>
      rcases frameLink_of_linkedRefs hV hT ⟨_, _, ha, hc, hd'⟩ with H' | H'
    · obtain ⟨ℓ, k, p, k', p', w₁, t₁, h1, h2, -, rfl, rfl⟩ := H
      obtain ⟨ℓ', k₂, p₂, k'', p'', w₂, t₂, h3, h4, -, e, rfl⟩ := H'
      simp only [Prod.mk.injEq] at e
      obtain ⟨e1, rfl⟩ := e
      obtain rfl : k₂ = k := by omega
      rw [h1] at h3
      obtain ⟨-, rfl, -⟩ := siteRay_inj (Option.some.inj h3)
      have := hT.uniq h2 h4
      simp only [Prod.mk.injEq] at this ⊢
      exact ⟨by omega, this.2⟩
    · have := H.parity.1; have := H'.parity.2; omega
    · have := H.parity.2; have := H'.parity.1; omega
    · obtain ⟨ℓ, k, p, k', p', w₁, t₁, h1, h2, -, rfl, rfl⟩ := H
      obtain ⟨ℓ', k₂, p₂, k'', p'', w₂, t₂, h3, h4, -, rfl, e⟩ := H'
      simp only [Prod.mk.injEq] at e
      obtain ⟨e1, rfl⟩ := e
      obtain rfl : k'' = k' := by omega
      rw [h2] at h4
      obtain ⟨-, rfl, -⟩ := siteRay_inj (Option.some.inj h4)
      have := hV.uniq h1 h3
      simp only [Prod.mk.injEq] at this ⊢
      exact ⟨by omega, this.2⟩

/-- **What generic vehicle rays force on the test side.** If `V` has, at every site of `S`, a ray
whose payload unifies with every payload, at most one partner per ray in `V ⊎ T` makes `T` a test
side. -/
theorem testSide_of_atMostOnePartner (hV : VehicleSide V S σ)
    (hcov : ∀ ℓ, S ℓ → ∃ k p w, V.rayRef k p = some (siteRay (σ ℓ) ℓ w) ∧ ∀ t, Unifiable w t)
    (hloc : Located S T) (hone : (frame V T).AtMostOnePartner selectStable) : TestSide T S σ := by
  have refs := RawConstellation.atMostOnePartner_iff_refs.mp hone
  refine ⟨hloc, fun {ℓ k p k' p' t t'} h h' => ?_, fun {ℓ k p k' p' t s} h h' hu => ?_⟩
  · obtain ⟨ht, hℓ⟩ := hloc.rayRef_siteRay h
    obtain ⟨ht', -⟩ := hloc.rayRef_siteRay h'
    obtain ⟨g, q, w, hg, hw⟩ := hcov ℓ hℓ
    have pw := (hV.rayRef_siteRay hg).1
    have e := refs (2 * g, q) (2 * k + 1, p) (2 * k' + 1, p') _ _ _ (ProofStructure.rayRef_even hg)
      (rayRef_odd h) (rayRef_odd h') (dual_siteRay_not_right pw ht (hw t))
      (dual_siteRay_not_right pw ht' (hw t'))
    simp only [Prod.mk.injEq] at e ⊢
    omega
  · obtain ⟨ht, hℓ⟩ := hloc.rayRef_siteRay h
    obtain ⟨hs, -⟩ := hloc.rayRef_siteRay h'
    obtain ⟨g, q, w, hg, hw⟩ := hcov ℓ hℓ
    have pw := (hV.rayRef_siteRay hg).1
    have d1 : Dual selectStable (siteRay (!σ ℓ) ℓ t) (siteRay (σ ℓ) ℓ w) :=
      dual_siteRay_not_left pw ht (hw t).symm
    have d2 : Dual selectStable (siteRay (!σ ℓ) ℓ t) (siteRay (σ ℓ) ℓ s) :=
      dual_siteRay_not_left hs ht hu
    have e := refs (2 * k + 1, p) (2 * g, q) (2 * k' + 1, p') _ _ _ (rayRef_odd h)
      (ProofStructure.rayRef_even hg) (rayRef_odd h') d1 d2
    simp only [Prod.mk.injEq] at e
    omega

/-- **Payload-level solutions solve the links**: one substitution per star that equates the
payloads of every frame link solves the frame's links. -/
theorem frame_linksSolvedBySubstitutions (hV : VehicleSide V S σ) (hT : TestSide T S σ)
    (κ : Nat → Nat → Term signature)
    (hκ : ∀ (ℓ : StableSite) (k p k' p' : Nat) (w t : Term signature),
      V.rayRef k p = some (siteRay (σ ℓ) ℓ w) → T.rayRef k' p' = some (siteRay (!σ ℓ) ℓ t) →
        Unifiable w t → Term.subst (κ (2 * k)) w = Term.subst (κ (2 * k' + 1)) t) :
    (frame V T).LinksSolvedBySubstitutions selectStable κ := by
  intro i j r r' hd
  rcases frameLink_of_linkedRefs hV hT (a := (i, r.index.val)) (b := (j, r'.index.val))
      ⟨_, _, r.rayRef_eq, r'.rayRef_eq, hd⟩ with H | H
  · obtain ⟨ℓ, k, p, k', p', w, t, h1, h2, hu, e1, e2⟩ := H
    rw [value_of_rayRef r e1 (ProofStructure.rayRef_even h1),
      value_of_rayRef r' e2 (rayRef_odd h2)]
    obtain ⟨rfl, -⟩ := Prod.mk.inj e1
    obtain ⟨rfl, -⟩ := Prod.mk.inj e2
    rw [subst_underlying_siteRay _ _ _ (hV.rayRef_siteRay h1).1,
      subst_underlying_siteRay _ _ _ (hT.loc.rayRef_siteRay h2).1, hκ ℓ k p k' p' w t h1 h2 hu]
  · obtain ⟨ℓ, k, p, k', p', w, t, h1, h2, hu, e1, e2⟩ := H
    rw [value_of_rayRef r e2 (rayRef_odd h2),
      value_of_rayRef r' e1 (ProofStructure.rayRef_even h1)]
    obtain ⟨rfl, -⟩ := Prod.mk.inj e1
    obtain ⟨rfl, -⟩ := Prod.mk.inj e2
    rw [subst_underlying_siteRay _ _ _ (hV.rayRef_siteRay h1).1,
      subst_underlying_siteRay _ _ _ (hT.loc.rayRef_siteRay h2).1, hκ ℓ k p k' p' w t h1 h2 hu]

/-- **Connectivity from one class**, given any payload-level solution of the links. -/
theorem frame_linkReach_of_singleClass (hV : VehicleSide V S σ) (hT : TestSide T S σ) {N : Nat}
    (hN : (frame V T).SupportBelow N) (hsc : (frame V T).SingleClass selectStable)
    (κ : Nat → Nat → Term signature)
    (hκ : ∀ (ℓ : StableSite) (k p k' p' : Nat) (w t : Term signature),
      V.rayRef k p = some (siteRay (σ ℓ) ℓ w) → T.rayRef k' p' = some (siteRay (!σ ℓ) ℓ t) →
        Unifiable w t → Term.subst (κ (2 * k)) w = Term.subst (κ (2 * k' + 1)) t) :
    ∀ o o' : (frame V T).Occurrence, (frame V T).LinkReach selectStable o.val o'.val :=
  RawConstellation.AtMostOnePartner.linkReach_of_singleClass_of_linksSolvedBySubstitutions hN
    (Φ := frame V T) (frame_atMostOnePartner hV hT) (frame_linksSolvedBySubstitutions hV hT κ hκ)
    hsc

/-- **Acyclicity from one class**, given any payload-level solution of the links. -/
theorem frame_dependencyAcyclic_of_singleClass (hV : VehicleSide V S σ) (hT : TestSide T S σ)
    {N : Nat} (hN : (frame V T).SupportBelow N) (hsc : (frame V T).SingleClass selectStable)
    (κ : Nat → Nat → Term signature)
    (hκ : ∀ (ℓ : StableSite) (k p k' p' : Nat) (w t : Term signature),
      V.rayRef k p = some (siteRay (σ ℓ) ℓ w) → T.rayRef k' p' = some (siteRay (!σ ℓ) ℓ t) →
        Unifiable w t → Term.subst (κ (2 * k)) w = Term.subst (κ (2 * k' + 1)) t) :
    DependencyAcyclic (frame V T) selectStable :=
  RawConstellation.AtMostOnePartner.dependencyAcyclic_of_singleClass_of_linksSolvedBySubstitutions
    hN (Φ := frame V T) (frame_atMostOnePartner hV hT)
    (frame_linksSolvedBySubstitutions hV hT κ hκ) hsc

/-- **Two test sides on disjoint sites make one.** -/
theorem TestSide.union {A B : RawConstellation signature} {S₁ S₂ : StableSite → Prop}
    (hA : TestSide A S₁ σ) (hB : TestSide B S₂ σ) (hdis : ∀ ℓ, S₁ ℓ → S₂ ℓ → False)
    (hS : ∀ ℓ, S₁ ℓ ∨ S₂ ℓ → S ℓ) : TestSide (A.disjointUnion B) S σ := by
  refine ⟨fun n p x hx => ?_, fun {ℓ k p k' p' t t'} h h' => ?_,
    fun {ℓ k p k' p' t s} h h' => ?_⟩
  · rw [RawConstellation.rayRef_disjointUnion] at hx
    split at hx
    · exact (hA.loc _ _ _ hx).mono fun ℓ h => hS ℓ (.inl h)
    · exact (hB.loc _ _ _ hx).mono fun ℓ h => hS ℓ (.inr h)
  · rw [RawConstellation.rayRef_disjointUnion] at h h'
    split at h <;> split at h'
    · have := hA.uniq h h'; simp only [Prod.mk.injEq] at this ⊢; exact ⟨by omega, this.2⟩
    · exact (hdis _ (hA.loc.rayRef_siteRay h).2 (hB.loc.rayRef_siteRay h').2).elim
    · exact (hdis _ (hA.loc.rayRef_siteRay h').2 (hB.loc.rayRef_siteRay h).2).elim
    · have := hB.uniq h h'; simp only [Prod.mk.injEq] at this ⊢; exact ⟨by omega, this.2⟩
  · rw [RawConstellation.rayRef_disjointUnion] at h h'
    split at h <;> split at h'
    · exact hA.free h h'
    · exact (hdis _ (hA.loc.rayRef_siteRay h).2 (hB.loc.rayRef_siteRay h').2).elim
    · exact (hdis _ (hA.loc.rayRef_siteRay h').2 (hB.loc.rayRef_siteRay h).2).elim
    · exact hB.free h h'

end Frame

/-- **A test side depends on the signs only at its sites.** -/
theorem TestSide.congr {T : RawConstellation signature} {S : StableSite → Prop}
    {σ σ' : StableSite → Bool} (h : TestSide T S σ) (hσ : ∀ ℓ, S ℓ → σ' ℓ = σ ℓ) :
    TestSide T S σ' := by
  refine ⟨h.loc, fun {ℓ k p k' p' t t'} h1 h2 => ?_, fun {ℓ k p k' p' t s} h1 h2 => ?_⟩
  · have e := hσ ℓ (h.loc.rayRef_siteRay h1).2
    rw [e] at h1 h2
    exact h.uniq h1 h2
  · have e := hσ ℓ (h.loc.rayRef_siteRay h1).2
    rw [e] at h1 h2
    exact h.free h1 h2

/-- **A vehicle side of bounded support lies in `𝒰ᵒ`**: it has no link. -/
theorem VehicleSide.universe {V : RawConstellation signature} {S : StableSite → Prop}
    {σ : StableSite → Bool} (hV : VehicleSide V S σ) {N : Nat} (hN : V.SupportBelow N) :
    Universe S V := by
  refine ⟨RawConstellation.linearConstellations_of_noLink (fun a b x y hx hy hd => ?_) hN,
    fun n p x hx => ?_⟩
  · obtain ⟨ℓ, w, -, hw, rfl⟩ := hV.isSiteRay hx
    obtain ⟨ℓ', w', -, hw', rfl⟩ := hV.isSiteRay hy
    obtain ⟨hb, rfl, -⟩ := (dual_siteRay_iff hw hw').mp hd
    exact (Bool.eq_not_self _).mp hb
  · obtain ⟨ℓ, w, hℓ, hw, rfl⟩ := hV.isSiteRay hx
    exact .inl ⟨_, _, _, hℓ, hw, rfl⟩

end TranscendentalSyntax.MLL.LocalisedStellar
