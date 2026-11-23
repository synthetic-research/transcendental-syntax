import Experiments.LocalisedStellar.Interpretation
import Experiments.LocalisedStellar.TestFrames

/-!
# The localised stellar model: interaction interfaces

The interaction interfaces of the soundness proof of the localised stellar model ((V0) in #58,
C3). An interface of a behaviour `M` at the sites `S`, its members carrying the sign `σ ℓ` at `ℓ`
(`Interface M S σ Wit`), names generic members and witness members of `M`; from them, every test
of `M` is shown to satisfy a constraint against each witness. The atoms have interfaces, and the
`⊗` step builds one for `A ⊗ B` from interfaces of `A` and of `B`, generically in `A` and `B`.
Like the rest of the model, this is an experimental alternative in the blueprint's sense (role X),
not ES2022 as printed; (c) stays the established reconstruction in the main library.

**What it provides to the soundness proof.**
- Generic sides, twins and payload changes. A generic side `G` (`GenericSide G S σ`) is a vehicle
  side whose payloads are variables, distinct inside each star, with a ray at every site of `S`.
  A twin `W` of `G` (`Twin W G`) has the same stars, and at each position a ray at the same site
  with the same sign; only the payloads differ. A payload change (`PayloadChange W₁ G σ k p ℓ w`)
  is `G` with the payload of its ray at `(k, p)` replaced by `w`, a twin of `G`.
- The constraint on a test side `T` against a witness `W`: `T` is pairwise unifiable against `W`
  (`PairwiseUnifiable W T σ`: each ray of `T` unifies on its own with `W`'s opposite ray at its
  site) and jointly solvable against it (`JointlySolvable W T σ`: one substitution per star
  equates every pair of opposite rays at one site). A generic side imposes nothing
  (`GenericSide.pairwiseUnifiable`, `GenericSide.jointlySolvable`), and a test side orthogonal to
  it makes a tree with it (`GenericSide.frame_tree`).
- The bridge between observation and constraint (`orthogonal_iff_jointlySolvable`): for a test
  side `T` orthogonal to a generic side `G`, and a vehicle side `W`, twin of `G`, against which
  `T` is pairwise unifiable, `T` is orthogonal to `W` exactly when it is jointly solvable against
  it. Forcing (`unifiable_of_payloadChange`): if `T` is orthogonal to `G` and to a payload change
  of `G`, its opposite ray at the changed ray's site, if it has one, unifies with the new payload.
- The interface. On every test `T` of `M` (`Interface.test_facts`), `T` is a test side, makes a
  tree with every generic member, and is pairwise unifiable and jointly solvable against every
  witness. The atoms `⟦Xᵢ⟧_u` and `⟦Xᵢ^⊥⟧_v` have interfaces whose witnesses are their one-ray
  members `[±ℓ(w)]`, with the generic `[±ℓ(X)]` (`Interface.atom`, `interface_atom`,
  `interface_negAtom`), and the `⊗` step (`Interface.tensor`) gives `A ⊗ B` at disjoint sites an
  interface whose witnesses are the unions of witnesses (`TensorWitness`).
- The join of two stars, for the `⅋` step: one star with the rays of both, their variables
  renamed apart (`joinStars`: `x ↦ 2x` on the left, `x ↦ 2x + 1` on the right). It is not a
  fusion in the thesis's sense (§49.30), which acts along a link and applies its unifier: here no
  ray is removed and no unifier applied. `joinedUnion X a Y b` is `X ⊎ Y` with `X`'s star `a` and
  `Y`'s star `b` joined. Its rays and stars, the joins of vehicle sides, generic sides, twins and
  payload changes, its membership of `𝒰ᵒ` (`universe_joinedUnion`), and the links of its frame
  with a test side split by sites (`Split`): left and right joined links (`JoinedLinkLeft`,
  `JoinedLinkRight`, `joinedLink_of_linkedRefs`).

**Its contract here** (stated in full in `LocalisedStellar.Core`).
- Item 1 [H3]: correct saturated classes of the library's ray-injective execution, read through
  one substitution per star: one class on a solved tree
  (`singleClass_of_solvedTreeBySubstitutions`) and its converse
  (`RawConstellation.AtMostOnePartner.exists_linksSolvedBySubstitutions_of_singleClass`), and, on
  an acyclic constellation, no path between the ends of an omitted link
  (`DependencyAcyclic.not_linkReach_of_omitted_link`).
- Item 2 [H4]: site rays and their links, through the frames of `LocalisedStellar.TestFrames`.
- Item 4 [H3, H4] and item 5 [H3]: the universe `𝒰ᵒ_S` and orthogonality, between the members
  and the tests of an interface.
- Item 6 [H1]: relative negation, in the tests `neg S M` of an interface and in the tensor.
- Item 7 [H2]: the basis at a leaf site, in the atoms' interfaces; relocation is not used.
- Item 8 [H1]: the interpretations of `Xᵢ` and `Xᵢ^⊥`, and the tensor.
Items 3, 9 and 10 (the selection, the sequents and the vehicles) are not used here.

**Changes from the research proofs.** The statements are those of the probe, under new names,
with one change of form. The renaming of variables in a join is the library's structural
`Term.rename`, not the probe's `ren f t := Term.subst (fun x => .var (f x)) t`. The two agree on
every term (`Term.rename_eq_subst`), so the join's definitions (`joinStars`, and through it
`joinOption` and `joinedUnion`; `leftPayload`, `JoinedLinkLeft` and `JoinedLinkRight`) and the
statements that mention them change form, not content. The probe's `subst_ren` and `ren_plain`
are the library's `Term.subst_rename` (its arguments in another order) and `PlainTerm.rename`, and
its `ren_ray` and `ren_odd_var` stay, as `rename_siteRay` and `rename_oddVar_var`, true by
definition. The other changes are in proofs only:
- the probe's lemmas on the rays and stars of a union give way to the library's
  (`RawConstellation.rayRef_disjointUnion`, `RawConstellation.disjointUnion_even` and
  `disjointUnion_odd`, `ProofStructure.rayRef_even`, `rayRef_odd`);
- the probe's union of two vehicle sides in the universe at apart sites (`OU_union`) is #367's
  `Universe.union`, which needs no vehicle-side hypothesis, and is not repeated here;
- a joined union lies in the universe (`universe_joinedUnion`) as a vehicle side of bounded support
  (`VehicleSide.universe`), instead of repeating that argument;
- the bridge's one class on a solved tree, and its finiteness of classes, come from the library
  (`singleClass_of_solvedTreeBySubstitutions`, `RawConstellation.SingleClass.finiteClasses`).

**Scope.** The localised, restricted reconstruction of `LocalisedStellar.Core`: counting classes, on
the library's ray-injective execution, #292's linear base and stable sites. Not ES2022 as printed
(not its Def 6.1, Def 6.13 or Thm 6.14), and no equivalence with ES2022's semantics is claimed.
The conditions on tests are necessary ones: it is not claimed that the witnesses are all the
members, nor that the conditions characterise the tests.

**Not here.** Soundness (`LocalisedStellar.Soundness`), and the `⅋` step, which gives every formula
an interface (`LocalisedStellar.FormulaInterfaces`); nor the probe's checks against its earlier
shape lemmas, which the promotion does not use. Statements of the research probe
`Probe/V0Generic.lean` (its sections B, D–I, K and N; branch `research/c3-v0-completeness`,
unchanged), under the names here.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar

open SourceStellar

/-! ## Generic sides, twins, and the bridge between observation and constraint -/

section Bridge

variable {V W G T : RawConstellation signature} {S : StableSite → Prop} {σ : StableSite → Bool}

/-- **A generic side**: a vehicle side whose payloads are variables, distinct inside each star,
with a ray at every site of `S`. It links with every opposite ray at its site, and imposes
nothing. -/
structure GenericSide (G : RawConstellation signature) (S : StableSite → Prop)
    (σ : StableSite → Bool) : Prop where
  vehicleSide : VehicleSide G S σ
  var : ∀ {k p : Nat} {x : Term signature}, G.rayRef k p = some x →
    ∃ ℓ v, x = siteRay (σ ℓ) ℓ (.var v)
  distinct : ∀ {k p p' v : Nat} {ℓ ℓ' : StableSite},
    G.rayRef k p = some (siteRay (σ ℓ) ℓ (.var v)) →
      G.rayRef k p' = some (siteRay (σ ℓ') ℓ' (.var v)) → p = p'
  cover : ∀ ℓ, S ℓ → ∃ k p v, G.rayRef k p = some (siteRay (σ ℓ) ℓ (.var v))

/-- **`W` is a twin of `G`**: the same stars, and at each position a ray at the same site with the
same sign; only the payloads differ. -/
structure Twin (W G : RawConstellation signature) : Prop where
  occ : ∀ k, (W k).isSome ↔ (G k).isSome
  fwd : ∀ {k p : Nat} {b : Bool} {ℓ : StableSite} {w : Term signature},
    W.rayRef k p = some (siteRay b ℓ w) → ∃ w', G.rayRef k p = some (siteRay b ℓ w')
  bwd : ∀ {k p : Nat} {b : Bool} {ℓ : StableSite} {w : Term signature},
    G.rayRef k p = some (siteRay b ℓ w) → ∃ w', W.rayRef k p = some (siteRay b ℓ w')

theorem Twin.refl : Twin G G := ⟨fun _ => Iff.rfl, fun h => ⟨_, h⟩, fun h => ⟨_, h⟩⟩

/-- **The typing clause of the constraint**: every ray of `T` at `ℓ` unifies, on its own, with
`W`'s ray at `ℓ`. -/
def PairwiseUnifiable (W T : RawConstellation signature) (σ : StableSite → Bool) : Prop :=
  ∀ {ℓ : StableSite} {k p k' p' : Nat} {w t : Term signature},
    W.rayRef k p = some (siteRay (σ ℓ) ℓ w) → T.rayRef k' p' = some (siteRay (!σ ℓ) ℓ t) →
      Unifiable w t

/-- **The joint clause of the constraint**: one substitution per star (`κ (2k)` for `W`'s star
`k`, `κ (2k'+1)` for `T`'s star `k'`) making every pair of opposite rays at one site equal.
Variables shared inside a star, on either side, get one value. -/
def JointlySolvable (W T : RawConstellation signature) (σ : StableSite → Bool) : Prop :=
  ∃ κ : Nat → Nat → Term signature, ∀ (ℓ : StableSite) (k p k' p' : Nat) (w t : Term signature),
    W.rayRef k p = some (siteRay (σ ℓ) ℓ w) → T.rayRef k' p' = some (siteRay (!σ ℓ) ℓ t) →
      Term.subst (κ (2 * k)) w = Term.subst (κ (2 * k' + 1)) t

theorem GenericSide.pairwiseUnifiable (hG : GenericSide G S σ) : PairwiseUnifiable G T σ :=
  fun h _ => by
    obtain ⟨ℓ', v, e⟩ := hG.var h
    obtain ⟨-, -, rfl⟩ := siteRay_inj e
    exact unifiable_var v _

/-- **A generic side imposes nothing**: `G ⊎ T` is jointly solvable, for every test side `T`. -/
theorem GenericSide.jointlySolvable (hG : GenericSide G S σ) (hT : TestSide T S σ) :
    JointlySolvable G T σ := by
  classical
  let part : StableSite → Term signature := fun ℓ =>
    if h : ∃ k p t, T.rayRef k p = some (siteRay (!σ ℓ) ℓ t) then
      h.choose_spec.choose_spec.choose
    else X
  let κG : Nat → Nat → Term signature := fun k v =>
    if h : ∃ ℓ p, G.rayRef k p = some (siteRay (σ ℓ) ℓ (.var v)) then part h.choose else .var v
  refine ⟨fun n => if n % 2 = 0 then κG (n / 2) else Term.var, ?_⟩
  intro ℓ k p k' p' w t hv ht
  obtain ⟨ℓ₀, v, e⟩ := hG.var hv
  obtain ⟨-, rfl, rfl⟩ := siteRay_inj e
  simp only [show 2 * k % 2 = 0 by omega, show 2 * k / 2 = k by omega,
    show (2 * k' + 1) % 2 ≠ 0 by omega, ↓reduceIte, Term.subst_var]
  show κG k v = t
  have h1 : ∃ ℓ p, G.rayRef k p = some (siteRay (σ ℓ) ℓ (.var v)) := ⟨ℓ, p, hv⟩
  simp only [κG, h1, ↓reduceDIte]
  obtain ⟨p₁, hp₁⟩ := h1.choose_spec
  have := hG.distinct hp₁ hv
  subst this
  rw [hv] at hp₁
  obtain ⟨-, hℓ, -⟩ := siteRay_inj (Option.some.inj hp₁)
  rw [← hℓ]
  have h2 : ∃ k p t, T.rayRef k p = some (siteRay (!σ ℓ) ℓ t) := ⟨k', p', t, ht⟩
  simp only [part, h2, ↓reduceDIte]
  have h3 := h2.choose_spec.choose_spec.choose_spec
  generalize h2.choose_spec.choose_spec.choose = t₀ at h3 ⊢
  generalize h2.choose_spec.choose = q₀ at h3
  generalize h2.choose = k₀ at h3
  have e := hT.uniq h3 ht
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  rw [ht] at h3
  exact (siteRay_inj (Option.some.inj h3)).2.2.symm

/-- **A joint solution solves the frame's links**: the form that
`frame_linksSolvedBySubstitutions` takes, with the unifiability of each pair as an unused
hypothesis. -/
theorem JointlySolvable.solves {κ : Nat → Nat → Term signature}
    (h : ∀ (ℓ : StableSite) (k p k' p' : Nat) (w t : Term signature),
      W.rayRef k p = some (siteRay (σ ℓ) ℓ w) → T.rayRef k' p' = some (siteRay (!σ ℓ) ℓ t) →
        Term.subst (κ (2 * k)) w = Term.subst (κ (2 * k' + 1)) t) :
    ∀ (ℓ : StableSite) (k p k' p' : Nat) (w t : Term signature),
      W.rayRef k p = some (siteRay (σ ℓ) ℓ w) → T.rayRef k' p' = some (siteRay (!σ ℓ) ℓ t) →
        Unifiable w t → Term.subst (κ (2 * k)) w = Term.subst (κ (2 * k' + 1)) t :=
  fun ℓ k p k' p' w t hv ht _ => h ℓ k p k' p' w t hv ht

/-- **The structural part from a generic member**: if `T` is orthogonal to a generic side `G`,
the frame `G ⊎ T` is a tree (acyclic) in which every star reaches every star. -/
theorem GenericSide.frame_tree (hG : GenericSide G S σ) (hT : TestSide T S σ)
    (hO : Orthogonal S G T) :
    DependencyAcyclic (frame G T) selectStable ∧
      ∀ o o' : (frame G T).Occurrence, (frame G T).LinkReach selectStable o.val o'.val := by
  obtain ⟨κ, hκ⟩ := hG.jointlySolvable hT
  exact ⟨frame_dependencyAcyclic_of_singleClass hG.vehicleSide hT hO.1.1.1.choose_spec hO.2 κ
      (JointlySolvable.solves hκ),
    frame_linkReach_of_singleClass hG.vehicleSide hT hO.1.1.1.choose_spec hO.2 κ
      (JointlySolvable.solves hκ)⟩

theorem Twin.isSome_frame_fwd (tw : Twin W G) {n : Nat} (h : ((frame W T) n).isSome) :
    ((frame G T) n).isSome := by
  simp only [frame, RawConstellation.disjointUnion] at h ⊢
  split at h
  · rename_i e; simp only [e, ↓reduceIte]; exact (tw.occ _).mp h
  · rename_i e; simp only [e, ↓reduceIte]; exact h

theorem Twin.isSome_frame_bwd (tw : Twin W G) {n : Nat} (h : ((frame G T) n).isSome) :
    ((frame W T) n).isSome := by
  simp only [frame, RawConstellation.disjointUnion] at h ⊢
  split at h
  · rename_i e; simp only [e, ↓reduceIte]; exact (tw.occ _).mpr h
  · rename_i e; simp only [e, ↓reduceIte]; exact h

/-- **The links of a twin's frame are links of the generic frame**, at the same references. -/
theorem Twin.frame_sameRefs (hW : VehicleSide W S σ) (hG : GenericSide G S σ) (tw : Twin W G)
    (hT : TestSide T S σ) :
    ∀ (a b : Nat × Nat) (v w : Term signature), (frame W T).rayRef a.1 a.2 = some v →
      (frame W T).rayRef b.1 b.2 = some w → Dual selectStable v w →
        ∃ v' w', (frame G T).rayRef a.1 a.2 = some v' ∧ (frame G T).rayRef b.1 b.2 = some w' ∧
          Dual selectStable v' w' := by
  intro a b v w ha hb hd
  have key : ∀ a b, FrameLink W T σ a b → ∃ v' w', (frame G T).rayRef a.1 a.2 = some v' ∧
      (frame G T).rayRef b.1 b.2 = some w' ∧ Dual selectStable v' w' ∧
        Dual selectStable w' v' := by
    rintro _ _ ⟨ℓ, k, p, k', p', w₁, t, h1, h2, -, rfl, rfl⟩
    obtain ⟨w', h1'⟩ := tw.fwd h1
    have hd := frame_dual hG.vehicleSide hT h1' h2 (hG.pairwiseUnifiable h1' h2)
    exact ⟨_, _, ProofStructure.rayRef_even h1', rayRef_odd h2, hd, hd.symm⟩
  rcases frameLink_of_linkedRefs hW hT ⟨v, w, ha, hb, hd⟩ with H | H
  · obtain ⟨v', w', h1, h2, hd', -⟩ := key a b H; exact ⟨v', w', h1, h2, hd'⟩
  · obtain ⟨v', w', h1, h2, -, hd'⟩ := key b a H; exact ⟨w', v', h2, h1, hd'⟩

/-- **Under typing, the links of the generic frame are links of the twin's frame.** -/
theorem Twin.linked_of_pairwiseUnifiable (hW : VehicleSide W S σ) (hG : GenericSide G S σ)
    (tw : Twin W G) (hT : TestSide T S σ) (hty : PairwiseUnifiable W T σ) :
    ∀ i j, (frame G T).Linked selectStable i j → (frame W T).Linked selectStable i j := by
  rintro i j ⟨r, s, hd⟩
  rcases frameLink_of_linkedRefs hG.vehicleSide hT (a := (i, r.index.val))
      (b := (j, s.index.val)) ⟨_, _, r.rayRef_eq, s.rayRef_eq, hd⟩ with H | H
  · obtain ⟨ℓ, k, p, k', p', w, t, h1, h2, -, e1, e2⟩ := H
    obtain ⟨w', h1'⟩ := tw.bwd h1
    have := frame_linked hW hT h1' h2 (hty h1' h2)
    simp only [Prod.mk.injEq] at e1 e2
    rw [e1.1, e2.1]; exact this
  · obtain ⟨ℓ, k, p, k', p', w, t, h1, h2, -, e1, e2⟩ := H
    obtain ⟨w', h1'⟩ := tw.bwd h1
    have := frame_linked_symm hW hT h1' h2 (hty h1' h2)
    simp only [Prod.mk.injEq] at e1 e2
    rw [e1.1, e2.1]; exact this

/-- **The bridge: observation ⇔ constraint, on a typed twin of a generic member.** Let `T` be a
test side orthogonal to the generic side `G`, and `W` a twin of `G` with `T` pairwise unifiable
against it. Then `W ⊎ T` is in `𝒰ᵒ` with exactly one class iff one substitution per star solves
every pair of opposite rays. (⇐) is `singleClass_of_solvedTreeBySubstitutions` on the tree of
`G ⊎ T`; (⇒) is
`RawConstellation.AtMostOnePartner.exists_linksSolvedBySubstitutions_of_singleClass`. -/
theorem orthogonal_iff_jointlySolvable (hW : VehicleSide W S σ) (hG : GenericSide G S σ)
    (tw : Twin W G) (hT : TestSide T S σ) (hGT : Orthogonal S G T)
    (hty : PairwiseUnifiable W T σ) : Orthogonal S W T ↔ JointlySolvable W T σ := by
  obtain ⟨hacG, hreachG⟩ := hG.frame_tree hT hGT
  have hac : DependencyAcyclic (frame W T) selectStable :=
    DependencyAcyclic.of_sameRefs (tw.frame_sameRefs hW hG hT) hacG
  have hreach : ∀ o o' : (frame W T).Occurrence,
      (frame W T).LinkReach selectStable o.val o'.val :=
    fun o o' => RawConstellation.LinkReach.mono_linked
      (tw.linked_of_pairwiseUnifiable hW hG hT hty)
      (hreachG ⟨o.val, tw.isSome_frame_fwd o.property⟩ ⟨o'.val, tw.isSome_frame_fwd o'.property⟩)
  obtain ⟨NG, hNG⟩ := hGT.1.1.1
  have hN : (frame W T).SupportBelow NG := fun n hn => hNG n (tw.isSome_frame_fwd hn)
  have hone : (frame W T).AtMostOnePartner selectStable := frame_atMostOnePartner hW hT
  constructor
  · intro hO
    obtain ⟨κ, hκ⟩ :=
      RawConstellation.AtMostOnePartner.exists_linksSolvedBySubstitutions_of_singleClass hN hone
        hac hO.2 hreach
    refine ⟨κ, fun ℓ k p k' p' w t hv ht => ?_⟩
    have hv' := ProofStructure.rayRef_even (Ψ := T) hv
    have ht' := rayRef_odd (Φ := W) ht
    obtain ⟨r, -, hrv⟩ := RawConstellation.exists_ray_of_rayRef hv'
    obtain ⟨s, -, hsv⟩ := RawConstellation.exists_ray_of_rayRef ht'
    have hd : Dual selectStable r.value s.value := by
      rw [hrv, hsv]; exact frame_dual hW hT hv ht (hty hv ht)
    have e := hκ r s hd
    rw [hrv, hsv] at e
    exact subst_underlying_siteRay_inj (hW.rayRef_siteRay hv).1 (hT.loc.rayRef_siteRay ht).1 e
  · rintro ⟨κ, hκ⟩
    obtain ⟨⟨o, ho⟩⟩ := hGT.2.nonempty
    have hsc := singleClass_of_solvedTreeBySubstitutions hN hone hac
      ⟨⟨o, tw.isSome_frame_bwd ho⟩⟩ hreach
      (frame_linksSolvedBySubstitutions hW hT κ (JointlySolvable.solves hκ))
    exact ⟨⟨⟨⟨_, hN⟩, hone, hsc.finiteClasses⟩, frame_located hW hT⟩, hsc⟩

end Bridge

/-! ## Forcing: typing from payload changes -/

section Forcing

variable {W₁ G T : RawConstellation signature} {S : StableSite → Prop} {σ : StableSite → Bool}

/-- **`W₁` is `G` with one payload changed**: at `(k₀, p₀)`, the ray at `ℓ` carries `w`; every
other position is `G`'s. -/
structure PayloadChange (W₁ G : RawConstellation signature) (σ : StableSite → Bool) (k₀ p₀ : Nat)
    (ℓ : StableSite) (w : Term signature) : Prop where
  occ : ∀ k, (W₁ k).isSome ↔ (G k).isSome
  changed : W₁.rayRef k₀ p₀ = some (siteRay (σ ℓ) ℓ w)
  original : ∃ w', G.rayRef k₀ p₀ = some (siteRay (σ ℓ) ℓ w')
  other : ∀ k p, (k, p) ≠ (k₀, p₀) → W₁.rayRef k p = G.rayRef k p

theorem PayloadChange.twin {k₀ p₀ : Nat} {ℓ : StableSite} {w : Term signature}
    (h : PayloadChange W₁ G σ k₀ p₀ ℓ w) : Twin W₁ G := by
  refine ⟨h.occ, fun {k p b ℓ' w'} hv => ?_, fun {k p b ℓ' w'} hv => ?_⟩
  · by_cases e : (k, p) = (k₀, p₀)
    · simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      rw [h.changed] at hv
      obtain ⟨rfl, rfl, -⟩ := siteRay_inj (Option.some.inj hv)
      exact h.original
    · exact ⟨w', (h.other k p e).symm.trans hv⟩
  · by_cases e : (k, p) = (k₀, p₀)
    · simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      obtain ⟨w₀, h₀⟩ := h.original
      rw [h₀] at hv
      obtain ⟨rfl, rfl, -⟩ := siteRay_inj (Option.some.inj hv)
      exact ⟨w, h.changed⟩
    · exact ⟨w', (h.other k p e).trans hv⟩

/-- **Forcing.** Let `T` be a test side orthogonal to the generic side `G` and to a payload change
`W₁` of it (`G` with the payload `w` at one ray at `ℓ`). Then `T`'s ray at `ℓ`, if there is one,
unifies with `w`. Otherwise that link is missing, `G`'s solution still solves `W₁ ⊎ T`, so its
one class makes it connected (`frame_linkReach_of_singleClass`), and the missing link of the tree
`G ⊎ T` would close a cycle (`DependencyAcyclic.not_linkReach_of_omitted_link`). -/
theorem unifiable_of_payloadChange (hG : GenericSide G S σ) (hT : TestSide T S σ)
    (hGT : Orthogonal S G T) (hW : VehicleSide W₁ S σ) {k₀ p₀ : Nat} {ℓ : StableSite}
    {w : Term signature} (h1 : PayloadChange W₁ G σ k₀ p₀ ℓ w) (hO : Orthogonal S W₁ T)
    {k₁ p₁ : Nat} {t : Term signature} (ht : T.rayRef k₁ p₁ = some (siteRay (!σ ℓ) ℓ t)) :
    Unifiable w t := by
  refine Classical.byContradiction fun hu => ?_
  have tw := h1.twin
  obtain ⟨κ, hκ⟩ := hG.jointlySolvable hT
  have pw := (hW.rayRef_siteRay h1.changed).1
  have pt := (hT.loc.rayRef_siteRay ht).1
  have hκ' : ∀ (ℓ' : StableSite) (k p k' p' : Nat) (w' t' : Term signature),
      W₁.rayRef k p = some (siteRay (σ ℓ') ℓ' w') →
        T.rayRef k' p' = some (siteRay (!σ ℓ') ℓ' t') →
          Unifiable w' t' → Term.subst (κ (2 * k)) w' = Term.subst (κ (2 * k' + 1)) t' := by
    intro ℓ' k p k' p' w' t' hv ht' hu'
    by_cases e : (k, p) = (k₀, p₀)
    · simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      rw [h1.changed] at hv
      obtain ⟨-, rfl, rfl⟩ := siteRay_inj (Option.some.inj hv)
      have e' := hT.uniq ht' ht
      simp only [Prod.mk.injEq] at e'
      obtain ⟨rfl, rfl⟩ := e'
      rw [ht] at ht'
      obtain ⟨-, -, rfl⟩ := siteRay_inj (Option.some.inj ht')
      exact absurd hu' hu
    · exact hκ ℓ' k p k' p' w' t' ((h1.other k p e).symm.trans hv) ht'
  have hreach := frame_linkReach_of_singleClass hW hT hO.1.1.1.choose_spec hO.2 κ hκ'
  obtain ⟨hacG, -⟩ := hG.frame_tree hT hGT
  obtain ⟨w₀, hg⟩ := h1.original
  have o0 : ((frame W₁ T) (2 * k₀)).isSome := by
    simpa only [RawConstellation.disjointUnion_even] using
      RawConstellation.isSome_of_rayRef h1.changed
  have o1 : ((frame W₁ T) (2 * k₁ + 1)).isSome := by
    simpa only [RawConstellation.disjointUnion_odd] using RawConstellation.isSome_of_rayRef ht
  have hdG := frame_dual hG.vehicleSide hT hg ht (hG.pairwiseUnifiable hg ht)
  refine DependencyAcyclic.not_linkReach_of_omitted_link (Φ := frame W₁ T) (ea := (2 * k₀, p₀))
    (eb := (2 * k₁ + 1, p₁)) hacG (tw.frame_sameRefs hW hG hT) (ProofStructure.rayRef_even hg)
    (rayRef_odd ht) hdG (by simp only; omega) ?_ (hreach ⟨_, o0⟩ ⟨_, o1⟩)
  have rv : (frame W₁ T).rayRef (2 * k₀) p₀ = some (siteRay (σ ℓ) ℓ w) :=
    ProofStructure.rayRef_even h1.changed
  have rt : (frame W₁ T).rayRef (2 * k₁ + 1) p₁ = some (siteRay (!σ ℓ) ℓ t) := rayRef_odd ht
  intro a b v v' ha hb hd
  refine ⟨fun ⟨ea, eb⟩ => ?_, fun ⟨ea, eb⟩ => ?_⟩
  · subst ea eb
    rw [rv] at ha; rw [rt] at hb
    cases ha; cases hb
    exact hu ((dual_siteRay_iff pw pt).mp hd).2.2
  · subst ea eb
    rw [rt] at ha; rw [rv] at hb
    cases ha; cases hb
    exact hu ((dual_siteRay_iff pt pw).mp hd).2.2.symm

end Forcing

/-! ## The interaction interface, and what it gives on tests -/

section Interface

variable {S : StableSite → Prop} {σ : StableSite → Bool}

/-- **The interaction interface of a behaviour `M` at the sites `S`**, its members carrying the
sign `σ ℓ` at `ℓ`. `Wit W G` says that `W` is a witness member and `G` its generic twin.
- Structural: a generic member `G` (`GenericSide`: variable payloads, distinct in each star, a
  ray at every site); its star partition is free, and several generic members (several
  partitions) may serve different witnesses.
- Observational: witnesses `W`, twins of a generic member (same stars and sites, any plain
  payloads), and for each ray of a witness the payload change of the generic member that carries
  only that payload.
- The constraint is not a field: on tests it is derived (`Interface.test_facts`), as the typing
  clause `PairwiseUnifiable` (from the payload changes, `unifiable_of_payloadChange`) and the
  joint clause `JointlySolvable` (from the witnesses, `orthogonal_iff_jointlySolvable`). -/
structure Interface (M : PreBehaviour signature) (S : StableSite → Prop) (σ : StableSite → Bool)
    (Wit : RawConstellation signature → RawConstellation signature → Prop) : Prop where
  inUniverse : ∀ Φ, M Φ → Universe S Φ
  base : ∃ G, Wit G G
  generic : ∀ {W G}, Wit W G → M G ∧ GenericSide G S σ
  member : ∀ {W G}, Wit W G → M W ∧ VehicleSide W S σ ∧ Twin W G
  payloadChange : ∀ {W G}, Wit W G → ∀ {k p : Nat} {ℓ : StableSite} {w : Term signature},
    W.rayRef k p = some (siteRay (σ ℓ) ℓ w) →
      ∃ W₁, M W₁ ∧ VehicleSide W₁ S σ ∧ PayloadChange W₁ G σ k p ℓ w

variable {M : PreBehaviour signature}
  {Wit : RawConstellation signature → RawConstellation signature → Prop}

/-- **What the interface gives on every test** `T` of `M` (`T ∈ M^⊥` in `𝒰ᵒ_S`):
- `T` is a test side, and with any generic member its frame is a tree in which every star
  reaches every star;
- against every witness, `T` is pairwise unifiable (each ray unifies on its own with the
  witness's ray at its site) and jointly solvable: one substitution per star of `T` and of the
  witness. Conversely, any test side that is so against a witness, and orthogonal to its generic
  twin, is orthogonal to the witness (`orthogonal_iff_jointlySolvable`, (⇐)). -/
theorem Interface.test_facts (hI : Interface M S σ Wit) {T : RawConstellation signature}
    (hT : neg S M T) :
    TestSide T S σ ∧
      (∀ {W G}, Wit W G → DependencyAcyclic (frame G T) selectStable ∧
        ∀ o o' : (frame G T).Occurrence, (frame G T).LinkReach selectStable o.val o'.val) ∧
      (∀ {W G}, Wit W G → PairwiseUnifiable W T σ ∧ JointlySolvable W T σ) := by
  obtain ⟨G₀, hG₀⟩ := hI.base
  obtain ⟨mG₀, gG₀⟩ := hI.generic hG₀
  have hO₀ : Orthogonal S G₀ T := hT.2 _ mG₀
  have hPre : TestSide T S σ := testSide_of_atMostOnePartner gG₀.vehicleSide
    (fun ℓ hℓ => by
      obtain ⟨k, p, v, h⟩ := gG₀.cover ℓ hℓ
      exact ⟨k, p, _, h, unifiable_var v⟩)
    hT.1.2 hO₀.1.1.2.1
  refine ⟨hPre, fun {W G} hw => ?_, fun {W G} hw => ?_⟩
  · obtain ⟨mG, gG⟩ := hI.generic hw
    exact gG.frame_tree hPre (hT.2 _ mG)
  · obtain ⟨mG, gG⟩ := hI.generic hw
    obtain ⟨mW, vW, tw⟩ := hI.member hw
    have hty : PairwiseUnifiable W T σ := fun {ℓ k p k' p' w t} hv ht => by
      obtain ⟨W₁, m₁, v₁, o₁⟩ := hI.payloadChange hw hv
      exact unifiable_of_payloadChange gG hPre (hT.2 _ mG) v₁ o₁ (hT.2 _ m₁) ht
    exact ⟨hty, (orthogonal_iff_jointlySolvable vW gG tw hPre (hT.2 _ mG) hty).mp (hT.2 _ mW)⟩

end Interface

/-! ## Unions of sides at disjoint sites -/

section Union

variable {A B A' B' : RawConstellation signature} {SA SB : StableSite → Prop}
  {σ : StableSite → Bool}

theorem VehicleSide.union (hA : VehicleSide A SA σ) (hB : VehicleSide B SB σ)
    (hdis : ∀ ℓ, SA ℓ → SB ℓ → False) : VehicleSide (A.disjointUnion B) (sitesUnion SA SB) σ := by
  refine ⟨fun {n p x} hx => ?_, fun {ℓ k p k' p' w w'} h h' => ?_⟩
  · rw [RawConstellation.rayRef_disjointUnion] at hx
    split at hx
    · obtain ⟨ℓ, w, hℓ, hw, rfl⟩ := hA.isSiteRay hx; exact ⟨ℓ, w, .inl hℓ, hw, rfl⟩
    · obtain ⟨ℓ, w, hℓ, hw, rfl⟩ := hB.isSiteRay hx; exact ⟨ℓ, w, .inr hℓ, hw, rfl⟩
  · rw [RawConstellation.rayRef_disjointUnion] at h h'
    split at h <;> split at h'
    · have := hA.uniq h h'; simp only [Prod.mk.injEq] at this ⊢; exact ⟨by omega, this.2⟩
    · exact (hdis _ (hA.rayRef_siteRay h).2.1 (hB.rayRef_siteRay h').2.1).elim
    · exact (hdis _ (hA.rayRef_siteRay h').2.1 (hB.rayRef_siteRay h).2.1).elim
    · have := hB.uniq h h'; simp only [Prod.mk.injEq] at this ⊢; exact ⟨by omega, this.2⟩

theorem GenericSide.union (hA : GenericSide A SA σ) (hB : GenericSide B SB σ)
    (hdis : ∀ ℓ, SA ℓ → SB ℓ → False) :
    GenericSide (A.disjointUnion B) (sitesUnion SA SB) σ := by
  refine ⟨hA.vehicleSide.union hB.vehicleSide hdis, fun {k p x} hx => ?_,
    fun {k p p' v ℓ ℓ'} h h' => ?_, fun ℓ hℓ => ?_⟩
  · rw [RawConstellation.rayRef_disjointUnion] at hx
    split at hx
    · exact hA.var hx
    · exact hB.var hx
  · rw [RawConstellation.rayRef_disjointUnion] at h h'
    split at h
    · rename_i hk; rw [ite_eq_left hk] at h'; exact hA.distinct h h'
    · rename_i hk; rw [ite_eq_right hk] at h'; exact hB.distinct h h'
  · rcases hℓ with hℓ | hℓ
    · obtain ⟨k, p, v, h⟩ := hA.cover ℓ hℓ; exact ⟨2 * k, p, v, ProofStructure.rayRef_even h⟩
    · obtain ⟨k, p, v, h⟩ := hB.cover ℓ hℓ; exact ⟨2 * k + 1, p, v, rayRef_odd h⟩

theorem Twin.union (hA : Twin A A') (hB : Twin B B') :
    Twin (A.disjointUnion B) (A'.disjointUnion B') := by
  refine ⟨fun n => ?_, fun {n p b ℓ w} h => ?_, fun {n p b ℓ w} h => ?_⟩
  · rcases Nat.mod_two_eq_zero_or_one n with e | e
    · rw [show n = 2 * (n / 2) by omega, RawConstellation.disjointUnion_even,
        RawConstellation.disjointUnion_even]
      exact hA.occ _
    · rw [show n = 2 * (n / 2) + 1 by omega, RawConstellation.disjointUnion_odd,
        RawConstellation.disjointUnion_odd]
      exact hB.occ _
  · rw [RawConstellation.rayRef_disjointUnion] at h ⊢
    split at h
    · rename_i hk; obtain ⟨w', h'⟩ := hA.fwd h; exact ⟨w', by rw [ite_eq_left hk]; exact h'⟩
    · rename_i hk; obtain ⟨w', h'⟩ := hB.fwd h; exact ⟨w', by rw [ite_eq_right hk]; exact h'⟩
  · rw [RawConstellation.rayRef_disjointUnion] at h ⊢
    split at h
    · rename_i hk; obtain ⟨w', h'⟩ := hA.bwd h; exact ⟨w', by rw [ite_eq_left hk]; exact h'⟩
    · rename_i hk; obtain ⟨w', h'⟩ := hB.bwd h; exact ⟨w', by rw [ite_eq_right hk]; exact h'⟩

end Union

/-! ## The `⊗` step -/

section TensorStep

variable {MA MB : PreBehaviour signature} {SA SB : StableSite → Prop} {σ : StableSite → Bool}
  {WA WB : RawConstellation signature → RawConstellation signature → Prop}

/-- **The witnesses of `A ⊗ B`**: unions of witnesses of `A` and of `B`, with the union of their
twins. -/
def TensorWitness (WA WB : RawConstellation signature → RawConstellation signature → Prop)
    (W G : RawConstellation signature) : Prop :=
  ∃ W₁ G₁ W₂ G₂, WA W₁ G₁ ∧ WB W₂ G₂ ∧ W = W₁.disjointUnion W₂ ∧ G = G₁.disjointUnion G₂

theorem PayloadChange.union_left {W₁ G₁ G₂ : RawConstellation signature} {k p : Nat}
    {ℓ : StableSite} {w : Term signature} (h : PayloadChange W₁ G₁ σ k p ℓ w) :
    PayloadChange (W₁.disjointUnion G₂) (G₁.disjointUnion G₂) σ (2 * k) p ℓ w := by
  refine ⟨fun n => ?_, ProofStructure.rayRef_even h.changed, ?_, fun n q hne => ?_⟩
  · rcases Nat.mod_two_eq_zero_or_one n with e | e
    · rw [show n = 2 * (n / 2) by omega, RawConstellation.disjointUnion_even,
        RawConstellation.disjointUnion_even]
      exact h.occ _
    · rw [show n = 2 * (n / 2) + 1 by omega, RawConstellation.disjointUnion_odd,
        RawConstellation.disjointUnion_odd]
  · obtain ⟨w', h'⟩ := h.original; exact ⟨w', ProofStructure.rayRef_even h'⟩
  · rw [RawConstellation.rayRef_disjointUnion, RawConstellation.rayRef_disjointUnion]
    by_cases e : n % 2 = 0
    · simp only [e, ↓reduceIte]
      exact h.other _ _ fun h' => hne (by simp only [Prod.mk.injEq] at h' ⊢; omega)
    · simp only [e, ↓reduceIte]

theorem PayloadChange.union_right {W₂ G₁ G₂ : RawConstellation signature} {k p : Nat}
    {ℓ : StableSite} {w : Term signature} (h : PayloadChange W₂ G₂ σ k p ℓ w) :
    PayloadChange (G₁.disjointUnion W₂) (G₁.disjointUnion G₂) σ (2 * k + 1) p ℓ w := by
  refine ⟨fun n => ?_, rayRef_odd h.changed, ?_, fun n q hne => ?_⟩
  · rcases Nat.mod_two_eq_zero_or_one n with e | e
    · rw [show n = 2 * (n / 2) by omega, RawConstellation.disjointUnion_even,
        RawConstellation.disjointUnion_even]
    · rw [show n = 2 * (n / 2) + 1 by omega, RawConstellation.disjointUnion_odd,
        RawConstellation.disjointUnion_odd]
      exact h.occ _
  · obtain ⟨w', h'⟩ := h.original; exact ⟨w', rayRef_odd h'⟩
  · rw [RawConstellation.rayRef_disjointUnion, RawConstellation.rayRef_disjointUnion]
    by_cases e : n % 2 = 0
    · simp only [e, ↓reduceIte]
    · simp only [e, ↓reduceIte]
      exact h.other _ _ fun h' => hne (by simp only [Prod.mk.injEq] at h' ⊢; omega)

/-- **The `⊗` step.** Interfaces of `A` at `SA` and of `B` at `SB`, on disjoint sites, give one of
`A ⊗ B = (A ⊙ B)^⊥⊥` at `SA ∪ SB` (in `𝒰ᵒ`), whose witnesses are the unions of witnesses.
Generic in `A` and `B`: nothing is assumed of their tests. With `Interface.test_facts`, every
test of `A ⊗ B` is a test side, a tree with each generic union, pairwise unifiable and jointly
solvable against each union of witnesses. -/
theorem Interface.tensor (hA : Interface MA SA σ WA) (hB : Interface MB SB σ WB)
    (hdis : ∀ ℓ, SA ℓ → SB ℓ → False) :
    Interface (tensor SA SB MA MB) (sitesUnion SA SB) σ (TensorWitness WA WB) := by
  have memU : ∀ {X₁ X₂}, MA X₁ → MB X₂ →
      LocalisedStellar.tensor SA SB MA MB (X₁.disjointUnion X₂) := fun m₁ m₂ =>
    mem_neg_neg (Universe.union hdis (hA.inUniverse _ m₁) (hB.inUniverse _ m₂))
      ⟨_, _, m₁, m₂, rfl⟩
  refine ⟨fun Φ h => h.1, ?_, fun {W G} hw => ?_, fun {W G} hw => ?_, fun {W G} hw => ?_⟩
  · obtain ⟨G₁, h₁⟩ := hA.base
    obtain ⟨G₂, h₂⟩ := hB.base
    exact ⟨_, _, _, _, _, h₁, h₂, rfl, rfl⟩
  · obtain ⟨W₁, G₁, W₂, G₂, h₁, h₂, rfl, rfl⟩ := hw
    obtain ⟨m₁, g₁⟩ := hA.generic h₁
    obtain ⟨m₂, g₂⟩ := hB.generic h₂
    exact ⟨memU m₁ m₂, g₁.union g₂ hdis⟩
  · obtain ⟨W₁, G₁, W₂, G₂, h₁, h₂, rfl, rfl⟩ := hw
    obtain ⟨m₁, v₁, t₁⟩ := hA.member h₁
    obtain ⟨m₂, v₂, t₂⟩ := hB.member h₂
    exact ⟨memU m₁ m₂, v₁.union v₂ hdis, t₁.union t₂⟩
  · obtain ⟨W₁, G₁, W₂, G₂, h₁, h₂, rfl, rfl⟩ := hw
    intro n p ℓ w hv
    obtain ⟨mG₁, gG₁⟩ := hA.generic h₁
    obtain ⟨mG₂, gG₂⟩ := hB.generic h₂
    rw [RawConstellation.rayRef_disjointUnion] at hv
    split at hv
    · obtain ⟨X, mX, vX, oX⟩ := hA.payloadChange h₁ hv
      refine ⟨X.disjointUnion G₂, memU mX mG₂, vX.union gG₂.vehicleSide hdis, ?_⟩
      rw [show n = 2 * (n / 2) by omega]; exact oX.union_left
    · obtain ⟨X, mX, vX, oX⟩ := hB.payloadChange h₂ hv
      refine ⟨G₁.disjointUnion X, memU mG₁ mX, gG₁.vehicleSide.union vX hdis, ?_⟩
      rw [show n = 2 * (n / 2) + 1 by omega]; exact oX.union_right

end TensorStep

/-! ## Joining a star of one side with a star of the other

The join of two stars is one star with the rays of both, their variables renamed apart (`x ↦ 2x`
on the left, `x ↦ 2x + 1` on the right). -/

section Join

/-- **Renaming the variables of a site ray renames its payload.** -/
theorem rename_siteRay (f : Nat → Nat) (b : Bool) (ℓ : StableSite) (t : Term signature) :
    Term.rename f (siteRay b ℓ t) = siteRay b ℓ (Term.rename f t) := rfl

/-- **`x ↦ 2x`**, the renaming of the variables of the left star of a join. -/
abbrev evenVar : Nat → Nat := fun x => 2 * x

/-- **`x ↦ 2x + 1`**, the renaming of the variables of the right star of a join. -/
abbrev oddVar : Nat → Nat := fun x => 2 * x + 1

/-- **The join of two stars**: `s₁`'s rays (variables renamed `x ↦ 2x`), then `s₂`'s
(`x ↦ 2x+1`). -/
def joinStars (s₁ s₂ : RawStar signature) : RawStar signature :=
  ⟨s₁.1 + s₂.1, fun i => if h : i.val < s₁.1 then Term.rename evenVar (s₁.2 ⟨i.val, h⟩)
    else Term.rename oddVar (s₂.2 ⟨i.val - s₁.1, by omega⟩)⟩

/-- **The join of two optional stars**: none unless both are present. -/
def joinOption : Option (RawStar signature) → Option (RawStar signature) →
    Option (RawStar signature)
  | some s₁, some s₂ => some (joinStars s₁ s₂)
  | _, _ => none

/-- **`X ⊎ Y` with `X`'s star `a` and `Y`'s star `b` joined** (at `2a`; `2b+1` is left
empty). -/
def joinedUnion (X : RawConstellation signature) (a : Nat) (Y : RawConstellation signature)
    (b : Nat) : RawConstellation signature := fun n =>
  if n = 2 * a then joinOption (X a) (Y b) else if n = 2 * b + 1 then none
  else (X.disjointUnion Y) n

/-- **The number of rays of `X`'s star `a`.** -/
def starSize (X : RawConstellation signature) (a : Nat) : Nat :=
  match X a with
  | some s => s.1
  | none => 0

variable {X Y : RawConstellation signature} {a b : Nat}

theorem rayRef_joinedUnion_left {k p : Nat} (hk : k ≠ a) :
    (joinedUnion X a Y b).rayRef (2 * k) p = X.rayRef k p := by
  have e : joinedUnion X a Y b (2 * k) = X k := by
    unfold joinedUnion
    simp only [show 2 * k ≠ 2 * a by omega, show 2 * k ≠ 2 * b + 1 by omega, ↓reduceIte]
    unfold RawConstellation.disjointUnion
    simp only [show 2 * k % 2 = 0 by omega, show 2 * k / 2 = k by omega, ↓reduceIte]
  unfold RawConstellation.rayRef; rw [e]

theorem rayRef_joinedUnion_right {k p : Nat} (hk : k ≠ b) :
    (joinedUnion X a Y b).rayRef (2 * k + 1) p = Y.rayRef k p := by
  have e : joinedUnion X a Y b (2 * k + 1) = Y k := by
    unfold joinedUnion
    simp only [show 2 * k + 1 ≠ 2 * a by omega, show 2 * k + 1 ≠ 2 * b + 1 by omega,
      ↓reduceIte]
    unfold RawConstellation.disjointUnion
    simp only [show (2 * k + 1) % 2 = 1 by omega, show (2 * k + 1) / 2 = k by omega]
    rfl
  unfold RawConstellation.rayRef; rw [e]

theorem rayRef_joinedUnion_joined_left {p : Nat} {x : Term signature} (hY : (Y b).isSome)
    (h : X.rayRef a p = some x) :
    (joinedUnion X a Y b).rayRef (2 * a) p = some (Term.rename evenVar x) := by
  obtain ⟨s₂, hs₂⟩ := Option.isSome_iff_exists.mp hY
  unfold RawConstellation.rayRef at h ⊢
  unfold joinedUnion
  simp only [↓reduceIte]
  split at h
  · rename_i s₁ hs₁
    rw [hs₁, hs₂]
    simp only [joinOption, joinStars]
    split at h
    · rename_i hp
      simp only [show p < s₁.1 + s₂.1 by omega, hp, ↓reduceDIte]
      cases h; rfl
    · cases h
  · cases h

theorem rayRef_joinedUnion_joined_right {q : Nat} {y : Term signature} (hX : (X a).isSome)
    (h : Y.rayRef b q = some y) :
    (joinedUnion X a Y b).rayRef (2 * a) (starSize X a + q) = some (Term.rename oddVar y) := by
  obtain ⟨s₁, hs₁⟩ := Option.isSome_iff_exists.mp hX
  unfold RawConstellation.rayRef at h ⊢
  unfold joinedUnion starSize
  simp only [↓reduceIte]
  rw [hs₁]
  split at h
  · rename_i s₂ hs₂
    rw [hs₂]
    simp only [joinOption, joinStars]
    split at h
    · rename_i hq
      simp only [show s₁.1 + q < s₁.1 + s₂.1 by omega, show ¬ (s₁.1 + q < s₁.1) by omega,
        ↓reduceDIte]
      cases h
      simp only [Nat.add_sub_cancel_left]
    · cases h
  · cases h

/-- **Every ray of the joined union comes from `X` or from `Y`.** -/
theorem rayRef_joinedUnion {n p : Nat} {x : Term signature}
    (h : (joinedUnion X a Y b).rayRef n p = some x) :
    (∃ k x₀, X.rayRef k p = some x₀ ∧ n = 2 * k ∧
      x = (if k = a then Term.rename evenVar x₀ else x₀)) ∨
    (∃ k q y₀, Y.rayRef k q = some y₀ ∧
      ((k = b ∧ n = 2 * a ∧ p = starSize X a + q ∧ x = Term.rename oddVar y₀) ∨
        (k ≠ b ∧ n = 2 * k + 1 ∧ p = q ∧ x = y₀))) := by
  by_cases hn : n = 2 * a
  · subst hn
    unfold RawConstellation.rayRef at h
    unfold joinedUnion at h
    simp only [↓reduceIte] at h
    cases hX : X a with
    | none => rw [hX] at h; simp [joinOption] at h
    | some s₁ =>
      cases hY : Y b with
      | none => rw [hX, hY] at h; simp [joinOption] at h
      | some s₂ =>
        rw [hX, hY] at h
        simp only [joinOption, joinStars] at h
        split at h
        · rename_i hp
          cases h
          by_cases hp1 : p < s₁.1
          · refine .inl ⟨a, s₁.2 ⟨p, hp1⟩, ?_, rfl, ?_⟩
            · unfold RawConstellation.rayRef; rw [hX]; simp [hp1]
            · simp [hp1]
          · refine .inr ⟨b, p - s₁.1, s₂.2 ⟨p - s₁.1, by omega⟩, ?_, .inl ⟨rfl, rfl, ?_, ?_⟩⟩
            · unfold RawConstellation.rayRef; rw [hY]; simp; omega
            · simp only [starSize, hX]; omega
            · simp [hp1]
        · cases h
  · by_cases hb : n = 2 * b + 1
    · subst hb
      unfold RawConstellation.rayRef at h
      unfold joinedUnion at h
      simp [show 2 * b + 1 ≠ 2 * a by omega] at h
    · rcases Nat.mod_two_eq_zero_or_one n with e | e
      · have hk : n / 2 ≠ a := by omega
        rw [show n = 2 * (n / 2) by omega, rayRef_joinedUnion_left hk] at h
        exact .inl ⟨n / 2, x, h, by omega, by simp [hk]⟩
      · have hk : n / 2 ≠ b := by omega
        rw [show n = 2 * (n / 2) + 1 by omega, rayRef_joinedUnion_right hk] at h
        exact .inr ⟨n / 2, p, x, h, .inr ⟨hk, by omega, rfl, rfl⟩⟩

theorem lt_starSize_of_rayRef {p : Nat} {x : Term signature} (h : X.rayRef a p = some x) :
    p < starSize X a := by
  unfold RawConstellation.rayRef at h
  unfold starSize
  split at h
  · rename_i s hs; rw [hs]; split at h
    · assumption
    · cases h
  · cases h

theorem isSome_joinedUnion {n : Nat} (h : (joinedUnion X a Y b n).isSome) :
    (n = 2 * a ∧ (X a).isSome ∧ (Y b).isSome) ∨ (n % 2 = 0 ∧ n ≠ 2 * a ∧ (X (n / 2)).isSome) ∨
      (n % 2 = 1 ∧ n ≠ 2 * b + 1 ∧ (Y (n / 2)).isSome) := by
  unfold joinedUnion at h
  by_cases hn : n = 2 * a
  · subst hn
    simp only [↓reduceIte] at h
    refine .inl ⟨rfl, ?_, ?_⟩ <;> cases hX : X a <;> cases hY : Y b <;>
      simp_all [joinOption]
  · by_cases hb : n = 2 * b + 1
    · subst hb; simp [show 2 * b + 1 ≠ 2 * a by omega] at h
    · simp only [hn, hb, ↓reduceIte] at h
      unfold RawConstellation.disjointUnion at h
      by_cases e : n % 2 = 0
      · simp only [e, ↓reduceIte] at h; exact .inr (.inl ⟨e, hn, h⟩)
      · simp only [e, ↓reduceIte] at h; exact .inr (.inr ⟨by omega, hb, h⟩)

end Join

/-! ## Sides under joins -/

section JoinSides

variable {X Y X' Y' : RawConstellation signature} {a b : Nat} {SA SB : StableSite → Prop}
  {σ : StableSite → Bool}

/-- **The payload map of an `X`-ray of the joined union**: renamed `x ↦ 2x` at the joined star `a`,
unchanged elsewhere. -/
def leftPayload (a k : Nat) (t : Term signature) : Term signature :=
  if k = a then Term.rename evenVar t else t

theorem leftPayload_siteRay (a k : Nat) (c : Bool) (ℓ : StableSite) (w : Term signature) :
    leftPayload a k (siteRay c ℓ w) = siteRay c ℓ (leftPayload a k w) := by
  unfold leftPayload; split <;> rfl

theorem leftPayload_var (a k v : Nat) :
    leftPayload a k (.var v) = (.var (if k = a then 2 * v else v) : Term signature) := by
  unfold leftPayload; split <;> rfl

theorem rename_oddVar_var (v : Nat) :
    Term.rename oddVar (.var v) = (.var (2 * v + 1) : Term signature) := rfl

theorem plainTerm_leftPayload (a k : Nat) {w : Term signature} (h : PlainTerm w) :
    PlainTerm (leftPayload a k w) := by
  unfold leftPayload; split
  · exact PlainTerm.rename _ h
  · exact h

/-- **The rays of a joined union of two vehicle sides**, by origin, as site rays. -/
theorem rayRef_joinedUnion_siteRay (hX : VehicleSide X SA σ) (hY : VehicleSide Y SB σ)
    {n p : Nat} {x : Term signature} (h : (joinedUnion X a Y b).rayRef n p = some x) :
    (∃ k ℓ w, X.rayRef k p = some (siteRay (σ ℓ) ℓ w) ∧ n = 2 * k ∧
      x = siteRay (σ ℓ) ℓ (leftPayload a k w)) ∨
    (∃ k q ℓ w, Y.rayRef k q = some (siteRay (σ ℓ) ℓ w) ∧
      ((k = b ∧ n = 2 * a ∧ p = starSize X a + q ∧
          x = siteRay (σ ℓ) ℓ (Term.rename oddVar w)) ∨
        (k ≠ b ∧ n = 2 * k + 1 ∧ p = q ∧ x = siteRay (σ ℓ) ℓ w))) := by
  rcases rayRef_joinedUnion h with ⟨k, x₀, h₀, hn, rfl⟩ | ⟨k, q, y₀, h₀, H⟩
  · obtain ⟨ℓ, w, -, -, rfl⟩ := hX.isSiteRay h₀
    exact .inl ⟨k, ℓ, w, h₀, hn, by rw [← leftPayload_siteRay]; rfl⟩
  · obtain ⟨ℓ, w, -, -, rfl⟩ := hY.isSiteRay h₀
    rcases H with ⟨h1, h2, h3, rfl⟩ | ⟨h1, h2, h3, rfl⟩
    · exact .inr ⟨k, q, ℓ, w, h₀, .inl ⟨h1, h2, h3, rfl⟩⟩
    · exact .inr ⟨k, q, ℓ, w, h₀, .inr ⟨h1, h2, h3, rfl⟩⟩

theorem rayRef_joinedUnion_leftPayload {k p : Nat} {x : Term signature} (hY : (Y b).isSome)
    (h : X.rayRef k p = some x) :
    (joinedUnion X a Y b).rayRef (2 * k) p = some (leftPayload a k x) := by
  by_cases hk : k = a
  · subst hk; rw [rayRef_joinedUnion_joined_left hY h]; simp [leftPayload]
  · rw [rayRef_joinedUnion_left hk, h]; simp [leftPayload, hk]

theorem vehicleSide_joinedUnion (hX : VehicleSide X SA σ) (hY : VehicleSide Y SB σ)
    (hdis : ∀ ℓ, SA ℓ → SB ℓ → False) :
    VehicleSide (joinedUnion X a Y b) (sitesUnion SA SB) σ := by
  refine ⟨fun {n p x} h => ?_, fun {ℓ n p n' p' w w'} h h' => ?_⟩
  · rcases rayRef_joinedUnion_siteRay hX hY h with ⟨k, ℓ, w, h₀, -, rfl⟩ | ⟨k, q, ℓ, w, h₀, H⟩
    · obtain ⟨hw, hℓ, -⟩ := hX.rayRef_siteRay h₀
      exact ⟨ℓ, _, .inl hℓ, plainTerm_leftPayload a k hw, rfl⟩
    · obtain ⟨hw, hℓ, -⟩ := hY.rayRef_siteRay h₀
      rcases H with ⟨-, -, -, rfl⟩ | ⟨-, -, -, rfl⟩
      · exact ⟨ℓ, _, .inr hℓ, PlainTerm.rename _ hw, rfl⟩
      · exact ⟨ℓ, _, .inr hℓ, hw, rfl⟩
  · rcases rayRef_joinedUnion_siteRay hX hY h with ⟨k, ℓ₁, w₁, h₁, hn, e⟩ |
        ⟨k, q, ℓ₁, w₁, h₁, H⟩ <;>
      rcases rayRef_joinedUnion_siteRay hX hY h' with ⟨k', ℓ₂, w₂, h₂, hn', e'⟩ |
        ⟨k', q', ℓ₂, w₂, h₂, H'⟩
    · obtain ⟨-, rfl, -⟩ := siteRay_inj e
      obtain ⟨-, rfl, -⟩ := siteRay_inj e'
      have := hX.uniq h₁ h₂
      simp only [Prod.mk.injEq] at this ⊢
      omega
    · obtain ⟨-, rfl, -⟩ := siteRay_inj e
      have hℓ₂ : ℓ₂ = ℓ := by
        rcases H' with ⟨-, -, -, e'⟩ | ⟨-, -, -, e'⟩ <;> exact (siteRay_inj e').2.1.symm
      subst hℓ₂
      exact (hdis _ (hX.rayRef_siteRay h₁).2.1 (hY.rayRef_siteRay h₂).2.1).elim
    · obtain ⟨-, rfl, -⟩ := siteRay_inj e'
      have hℓ₁ : ℓ₁ = ℓ := by
        rcases H with ⟨-, -, -, e⟩ | ⟨-, -, -, e⟩ <;> exact (siteRay_inj e).2.1.symm
      subst hℓ₁
      exact (hdis _ (hX.rayRef_siteRay h₂).2.1 (hY.rayRef_siteRay h₁).2.1).elim
    · have hℓ₁ : ℓ₁ = ℓ := by
        rcases H with ⟨-, -, -, e⟩ | ⟨-, -, -, e⟩ <;> exact (siteRay_inj e).2.1.symm
      have hℓ₂ : ℓ₂ = ℓ := by
        rcases H' with ⟨-, -, -, e'⟩ | ⟨-, -, -, e'⟩ <;> exact (siteRay_inj e').2.1.symm
      subst hℓ₁ hℓ₂
      have := hY.uniq h₁ h₂
      simp only [Prod.mk.injEq] at this
      obtain ⟨rfl, rfl⟩ := this
      rcases H with ⟨hk, hn, hp, -⟩ | ⟨hk, hn, hp, -⟩ <;>
        rcases H' with ⟨hk', hn', hp', -⟩ | ⟨hk', hn', hp', -⟩
      · simp only [Prod.mk.injEq]; omega
      · exact (hk' hk).elim
      · exact (hk hk').elim
      · simp only [Prod.mk.injEq]; omega

theorem exists_rayRef_of_lt_starSize {p : Nat} (h : p < starSize X a) :
    ∃ x, X.rayRef a p = some x := by
  unfold starSize at h
  unfold RawConstellation.rayRef
  split
  · rename_i s hs; rw [hs] at h; simp [h]
  · rename_i hs; rw [hs] at h; simp at h

/-- **The joined star's rays, computed.** -/
theorem rayRef_joinedUnion_joinedStar (hXa : (X a).isSome) (hYb : (Y b).isSome) (p : Nat) :
    (joinedUnion X a Y b).rayRef (2 * a) p =
      if p < starSize X a then (X.rayRef a p).map (Term.rename evenVar)
      else (Y.rayRef b (p - starSize X a)).map (Term.rename oddVar) := by
  split
  · rename_i hp
    obtain ⟨x, hx⟩ := exists_rayRef_of_lt_starSize hp
    rw [hx, rayRef_joinedUnion_joined_left hYb hx]; rfl
  · rename_i hp
    cases hy : Y.rayRef b (p - starSize X a) with
    | some y =>
      have := rayRef_joinedUnion_joined_right (a := a) hXa hy
      rw [show starSize X a + (p - starSize X a) = p by omega] at this
      rw [this]; rfl
    | none =>
      cases hf : (joinedUnion X a Y b).rayRef (2 * a) p with
      | none => rfl
      | some x =>
        rcases rayRef_joinedUnion hf with ⟨k, x₀, h₀, hn, -⟩ | ⟨k, q, y₀, h₀, H⟩
        · obtain rfl : k = a := by omega
          exact absurd (lt_starSize_of_rayRef h₀) hp
        · rcases H with ⟨rfl, -, hq, -⟩ | ⟨-, hn, -, -⟩
          · rw [show p - starSize X a = q by omega, h₀] at hy; cases hy
          · omega

theorem Twin.starSize_eq (tw : Twin X X') (hX : VehicleSide X SA σ) (hX' : VehicleSide X' SA σ) :
    starSize X a = starSize X' a := by
  have h1 : ∀ p, p < starSize X a → p < starSize X' a := fun p hp => by
    obtain ⟨x, hx⟩ := exists_rayRef_of_lt_starSize hp
    obtain ⟨ℓ, w, -, -, rfl⟩ := hX.isSiteRay hx
    obtain ⟨w', hx'⟩ := tw.fwd hx
    exact lt_starSize_of_rayRef hx'
  have h2 : ∀ p, p < starSize X' a → p < starSize X a := fun p hp => by
    obtain ⟨x, hx⟩ := exists_rayRef_of_lt_starSize hp
    obtain ⟨ℓ, w, -, -, rfl⟩ := hX'.isSiteRay hx
    obtain ⟨w', hx'⟩ := tw.bwd hx
    exact lt_starSize_of_rayRef hx'
  have := h1 (starSize X' a); have := h2 (starSize X a); omega

theorem genericSide_joinedUnion (hX : GenericSide X SA σ) (hY : GenericSide Y SB σ)
    (hdis : ∀ ℓ, SA ℓ → SB ℓ → False) (hXa : (X a).isSome) (hYb : (Y b).isSome) :
    GenericSide (joinedUnion X a Y b) (sitesUnion SA SB) σ := by
  have vF := vehicleSide_joinedUnion (a := a) (b := b) hX.vehicleSide hY.vehicleSide hdis
  refine ⟨vF, fun {n p x} h => ?_, fun {n p p' v ℓ ℓ'} h h' => ?_, fun ℓ hℓ => ?_⟩
  · rcases rayRef_joinedUnion_siteRay hX.vehicleSide hY.vehicleSide h with
      ⟨k, ℓ, w, h₀, -, rfl⟩ | ⟨k, q, ℓ, w, h₀, H⟩
    · obtain ⟨ℓ', v, e⟩ := hX.var h₀
      obtain ⟨-, -, rfl⟩ := siteRay_inj e
      exact ⟨ℓ, if k = a then 2 * v else v, by unfold leftPayload; split <;> rfl⟩
    · obtain ⟨ℓ', v, e⟩ := hY.var h₀
      obtain ⟨-, -, rfl⟩ := siteRay_inj e
      rcases H with ⟨-, -, -, rfl⟩ | ⟨-, -, -, rfl⟩
      · exact ⟨ℓ, 2 * v + 1, rfl⟩
      · exact ⟨ℓ, v, rfl⟩
  · rcases rayRef_joinedUnion_siteRay hX.vehicleSide hY.vehicleSide h with
        ⟨k, ℓ₁, w₁, h₁, hn, e⟩ | ⟨k, q, ℓ₁, w₁, h₁, H⟩ <;>
      rcases rayRef_joinedUnion_siteRay hX.vehicleSide hY.vehicleSide h' with
        ⟨k', ℓ₂, w₂, h₂, hn', e'⟩ | ⟨k', q', ℓ₂, w₂, h₂, H'⟩
    · obtain rfl : k' = k := by omega
      obtain ⟨-, rfl, ep⟩ := siteRay_inj e
      obtain ⟨-, rfl, ep'⟩ := siteRay_inj e'
      obtain ⟨ℓa, v₁, e₁⟩ := hX.var h₁
      obtain ⟨ℓb, v₂, e₂⟩ := hX.var h₂
      obtain ⟨-, rfl, rfl⟩ := siteRay_inj e₁
      obtain ⟨-, rfl, rfl⟩ := siteRay_inj e₂
      rw [leftPayload_var] at ep ep'
      injection ep with ep; injection ep' with ep'
      have hv : v₁ = v₂ := by
        by_cases hk : k' = a <;> simp only [hk, ↓reduceIte] at ep ep' <;> omega
      subst hv
      exact hX.distinct h₁ h₂
    · obtain ⟨-, -, e⟩ := siteRay_inj e
      obtain ⟨ℓa, v₁, e₁⟩ := hX.var h₁
      obtain ⟨-, -, rfl⟩ := siteRay_inj e₁
      rcases H' with ⟨-, hn', -, e'⟩ | ⟨-, hn', -, -⟩
      · obtain ⟨-, -, e'⟩ := siteRay_inj e'
        obtain ⟨ℓb, v₂, e₂⟩ := hY.var h₂
        obtain ⟨-, -, rfl⟩ := siteRay_inj e₂
        obtain rfl : k = a := by omega
        simp only [leftPayload_var, ↓reduceIte] at e
        rw [rename_oddVar_var] at e'
        injection e with e; injection e' with e'; omega
      · omega
    · obtain ⟨-, -, e'⟩ := siteRay_inj e'
      obtain ⟨ℓa, v₁, e₁⟩ := hX.var h₂
      obtain ⟨-, -, rfl⟩ := siteRay_inj e₁
      rcases H with ⟨-, hn, -, e⟩ | ⟨-, hn, -, -⟩
      · obtain ⟨-, -, e⟩ := siteRay_inj e
        obtain ⟨ℓb, v₂, e₂⟩ := hY.var h₁
        obtain ⟨-, -, rfl⟩ := siteRay_inj e₂
        obtain rfl : k' = a := by omega
        simp only [leftPayload_var, ↓reduceIte] at e'
        rw [rename_oddVar_var] at e
        injection e with e; injection e' with e'; omega
      · omega
    · obtain ⟨ℓa, v₁, e₁⟩ := hY.var h₁
      obtain ⟨-, rfl, rfl⟩ := siteRay_inj e₁
      obtain ⟨ℓb, v₂, e₂⟩ := hY.var h₂
      obtain ⟨-, rfl, rfl⟩ := siteRay_inj e₂
      rcases H with ⟨hk, hn, hp, e⟩ | ⟨hk, hn, hp, e⟩ <;>
        rcases H' with ⟨hk', hn', hp', e'⟩ | ⟨hk', hn', hp', e'⟩
      · subst hk hk'
        obtain ⟨-, -, e⟩ := siteRay_inj e
        obtain ⟨-, -, e'⟩ := siteRay_inj e'
        rw [rename_oddVar_var] at e e'
        injection e with e; injection e' with e'
        obtain rfl : v₁ = v₂ := by omega
        have := hY.distinct h₁ h₂
        omega
      · omega
      · omega
      · obtain rfl : k' = k := by omega
        obtain ⟨-, -, e⟩ := siteRay_inj e
        obtain ⟨-, -, e'⟩ := siteRay_inj e'
        injection e with e; injection e' with e'
        obtain rfl : v₁ = v₂ := by omega
        have := hY.distinct h₁ h₂
        omega
  · rcases hℓ with hℓ | hℓ
    · obtain ⟨k, p, v, h⟩ := hX.cover ℓ hℓ
      have := rayRef_joinedUnion_leftPayload (a := a) hYb h
      rw [leftPayload_siteRay] at this
      exact ⟨2 * k, p, if k = a then 2 * v else v, by rw [this]; unfold leftPayload; split <;> rfl⟩
    · obtain ⟨k, p, v, h⟩ := hY.cover ℓ hℓ
      by_cases hk : k = b
      · subst hk
        exact ⟨2 * a, starSize X a + p, 2 * v + 1, rayRef_joinedUnion_joined_right hXa h⟩
      · exact ⟨2 * k + 1, p, v, (rayRef_joinedUnion_right hk).trans h⟩

theorem rayRef_joinedUnion_eq (hXa : (X a).isSome) (hYb : (Y b).isSome) (n p : Nat) :
    (joinedUnion X a Y b).rayRef n p =
      if n = 2 * a then (if p < starSize X a then (X.rayRef a p).map (Term.rename evenVar)
        else (Y.rayRef b (p - starSize X a)).map (Term.rename oddVar))
      else if n % 2 = 0 then X.rayRef (n / 2) p
      else if n = 2 * b + 1 then none else Y.rayRef (n / 2) p := by
  by_cases h1 : n = 2 * a
  · subst h1; rw [rayRef_joinedUnion_joinedStar hXa hYb]; simp
  · by_cases h2 : n % 2 = 0
    · rw [show n = 2 * (n / 2) by omega, rayRef_joinedUnion_left (by omega)]
      simp only [show ¬ (2 * (n / 2) = 2 * a) by omega, show 2 * (n / 2) % 2 = 0 by omega,
        show 2 * (n / 2) / 2 = n / 2 by omega, ↓reduceIte]
    · by_cases h3 : n = 2 * b + 1
      · subst h3
        simp only [show ¬ (2 * b + 1 = 2 * a) by omega, show ¬ ((2 * b + 1) % 2 = 0) by omega,
          ↓reduceIte]
        unfold RawConstellation.rayRef joinedUnion
        simp [show ¬ (2 * b + 1 = 2 * a) by omega]
      · rw [show n = 2 * (n / 2) + 1 by omega, rayRef_joinedUnion_right (by omega)]
        simp only [show ¬ (2 * (n / 2) + 1 = 2 * a) by omega,
          show ¬ ((2 * (n / 2) + 1) % 2 = 0) by omega,
          show ¬ (2 * (n / 2) + 1 = 2 * b + 1) by omega,
          show (2 * (n / 2) + 1) / 2 = n / 2 by omega, ↓reduceIte]

theorem isSome_joinedUnion_iff (n : Nat) : ((joinedUnion X a Y b) n).isSome ↔
    (n = 2 * a ∧ (X a).isSome ∧ (Y b).isSome) ∨ (n % 2 = 0 ∧ n ≠ 2 * a ∧ (X (n / 2)).isSome) ∨
      (n % 2 = 1 ∧ n ≠ 2 * b + 1 ∧ (Y (n / 2)).isSome) := by
  refine ⟨isSome_joinedUnion, fun h => ?_⟩
  unfold joinedUnion
  rcases h with ⟨rfl, hX, hY⟩ | ⟨e, hn, h⟩ | ⟨e, hn, h⟩
  · simp only [↓reduceIte]
    obtain ⟨s₁, hs₁⟩ := Option.isSome_iff_exists.mp hX
    obtain ⟨s₂, hs₂⟩ := Option.isSome_iff_exists.mp hY
    rw [hs₁, hs₂]; rfl
  · simp only [hn, show n ≠ 2 * b + 1 by omega, ↓reduceIte]
    unfold RawConstellation.disjointUnion; simp only [e, ↓reduceIte]; exact h
  · simp only [hn, show n ≠ 2 * a by omega, ↓reduceIte]
    unfold RawConstellation.disjointUnion; simp only [show n % 2 ≠ 0 by omega, ↓reduceIte]
    exact h

theorem Twin.symm (h : Twin X X') : Twin X' X :=
  ⟨fun k => (h.occ k).symm, h.bwd, h.fwd⟩

theorem twin_joinedUnion_fwd (tX : Twin X X') (tY : Twin Y Y') (vX : VehicleSide X SA σ)
    (vY : VehicleSide Y SB σ) (vX' : VehicleSide X' SA σ) (hX'a : (X' a).isSome)
    (hY'b : (Y' b).isSome) {n p : Nat} {c : Bool} {ℓ : StableSite} {w : Term signature}
    (h : (joinedUnion X a Y b).rayRef n p = some (siteRay c ℓ w)) :
    ∃ w', (joinedUnion X' a Y' b).rayRef n p = some (siteRay c ℓ w') := by
  rcases rayRef_joinedUnion_siteRay vX vY h with ⟨k, ℓ₁, w₁, h₁, rfl, e⟩ | ⟨k, q, ℓ₁, w₁, h₁, H⟩
  · obtain ⟨rfl, rfl, -⟩ := siteRay_inj e
    obtain ⟨w', h'⟩ := tX.fwd h₁
    exact ⟨_, (rayRef_joinedUnion_leftPayload hY'b h').trans (by rw [leftPayload_siteRay])⟩
  · obtain ⟨w', h'⟩ := tY.fwd h₁
    rcases H with ⟨rfl, rfl, rfl, e⟩ | ⟨hk, rfl, rfl, e⟩
    · obtain ⟨rfl, rfl, -⟩ := siteRay_inj e
      rw [tX.starSize_eq vX vX']
      exact ⟨_, rayRef_joinedUnion_joined_right hX'a h'⟩
    · obtain ⟨rfl, rfl, -⟩ := siteRay_inj e
      exact ⟨_, (rayRef_joinedUnion_right hk).trans h'⟩

theorem twin_joinedUnion (tX : Twin X X') (tY : Twin Y Y') (vX : VehicleSide X SA σ)
    (vY : VehicleSide Y SB σ) (vX' : VehicleSide X' SA σ) (vY' : VehicleSide Y' SB σ)
    (hXa : (X a).isSome) (hYb : (Y b).isSome) :
    Twin (joinedUnion X a Y b) (joinedUnion X' a Y' b) := by
  have hX'a := (tX.occ a).mp hXa
  have hY'b := (tY.occ b).mp hYb
  refine ⟨fun n => ?_, fun h => twin_joinedUnion_fwd tX tY vX vY vX' hX'a hY'b h,
    fun h => twin_joinedUnion_fwd tX.symm tY.symm vX' vY' vX hXa hYb h⟩
  rw [isSome_joinedUnion_iff, isSome_joinedUnion_iff, tX.occ, tY.occ, tX.occ, tY.occ]

theorem payloadChange_joinedUnion_left {W₁ : RawConstellation signature} {k₀ p₀ : Nat}
    {ℓ : StableSite} {w : Term signature} (o : PayloadChange W₁ X σ k₀ p₀ ℓ w)
    (vW : VehicleSide W₁ SA σ) (vX : VehicleSide X SA σ) (hXa : (X a).isSome)
    (hYb : (Y b).isSome) :
    PayloadChange (joinedUnion W₁ a Y b) (joinedUnion X a Y b) σ (2 * k₀) p₀ ℓ
      (leftPayload a k₀ w) := by
  have hWa := (o.occ a).mpr hXa
  have hsz := o.twin.starSize_eq (a := a) vW vX
  refine ⟨fun n => ?_, (rayRef_joinedUnion_leftPayload hYb o.changed).trans
      (by rw [leftPayload_siteRay]), ?_, fun n p hne => ?_⟩
  · rw [isSome_joinedUnion_iff, isSome_joinedUnion_iff, o.occ, o.occ]
  · obtain ⟨w', h'⟩ := o.original
    exact ⟨_, (rayRef_joinedUnion_leftPayload hYb h').trans (by rw [leftPayload_siteRay])⟩
  · rw [rayRef_joinedUnion_eq hWa hYb, rayRef_joinedUnion_eq hXa hYb, hsz]
    split
    · rename_i hn
      split
      · rw [o.other a p fun e => hne (by simp only [Prod.mk.injEq] at e ⊢; omega)]
      · rfl
    · split
      · rename_i hn h2
        rw [o.other (n / 2) p fun e => hne (by simp only [Prod.mk.injEq] at e ⊢; omega)]
      · rfl

theorem payloadChange_joinedUnion_right {W₂ : RawConstellation signature} {k₀ p₀ : Nat}
    {ℓ : StableSite} {w : Term signature} (o : PayloadChange W₂ Y σ k₀ p₀ ℓ w)
    (hXa : (X a).isSome) (hYb : (Y b).isSome) :
    PayloadChange (joinedUnion X a W₂ b) (joinedUnion X a Y b) σ
      (if k₀ = b then 2 * a else 2 * k₀ + 1) (if k₀ = b then starSize X a + p₀ else p₀) ℓ
      (if k₀ = b then Term.rename oddVar w else w) := by
  have hWb := (o.occ b).mpr hYb
  refine ⟨fun n => ?_, ?_, ?_, fun n p hne => ?_⟩
  · rw [isSome_joinedUnion_iff, isSome_joinedUnion_iff, o.occ, o.occ]
  · by_cases hk : k₀ = b
    · subst hk; simp only [↓reduceIte]; exact rayRef_joinedUnion_joined_right hXa o.changed
    · simp only [hk, ↓reduceIte]; exact (rayRef_joinedUnion_right hk).trans o.changed
  · obtain ⟨w', h'⟩ := o.original
    by_cases hk : k₀ = b
    · subst hk; simp only [↓reduceIte]; exact ⟨_, rayRef_joinedUnion_joined_right hXa h'⟩
    · simp only [hk, ↓reduceIte]; exact ⟨_, (rayRef_joinedUnion_right hk).trans h'⟩
  · rw [rayRef_joinedUnion_eq hXa hWb, rayRef_joinedUnion_eq hXa hYb]
    by_cases hn : n = 2 * a
    · by_cases hp : p < starSize X a
      · simp only [hn, hp, ↓reduceIte]
      · simp only [hn, hp, ↓reduceIte]
        rw [o.other b (p - starSize X a) fun e => hne (by
          simp only [Prod.mk.injEq] at e ⊢
          obtain ⟨rfl, e2⟩ := e
          simp only [↓reduceIte]; omega)]
    · by_cases h2 : n % 2 = 0
      · simp only [hn, h2, ↓reduceIte]
      · by_cases h3 : n = 2 * b + 1
        · subst h3
          simp only [show ¬ (2 * b + 1 = 2 * a) by omega, show ¬ ((2 * b + 1) % 2 = 0) by omega,
            ↓reduceIte]
        · simp only [hn, h2, h3, ↓reduceIte]
          rw [o.other (n / 2) p fun e => hne (by
            simp only [Prod.mk.injEq] at e ⊢
            obtain ⟨e1, rfl⟩ := e
            have : ¬ k₀ = b := by omega
            simp only [this, ↓reduceIte]
            exact ⟨by omega, trivial⟩)]

/-- **A joined union of two vehicle sides at disjoint sites is in `𝒰ᵒ`**: it is a vehicle side of
bounded support. -/
theorem universe_joinedUnion (hX : VehicleSide X SA σ) (hY : VehicleSide Y SB σ)
    (hdis : ∀ ℓ, SA ℓ → SB ℓ → False) (uX : Universe SA X) (uY : Universe SB Y) :
    Universe (sitesUnion SA SB) (joinedUnion X a Y b) := by
  obtain ⟨N, hN⟩ := uX.1.1
  obtain ⟨N', hN'⟩ := uY.1.1
  have hS : (joinedUnion X a Y b).SupportBelow (2 * (N + N') + 2) := fun n hn => by
    rcases isSome_joinedUnion hn with ⟨rfl, h, -⟩ | ⟨e, -, h⟩ | ⟨e, -, h⟩
    · have := hN _ h; omega
    · have := hN _ h; omega
    · have := hN' _ h; omega
  exact (vehicleSide_joinedUnion hX hY hdis).universe hS

end JoinSides

/-! ## The links of a joined frame -/

section JoinedLinks

variable {X Y T : RawConstellation signature} {a b : Nat} {SA SB : StableSite → Prop}
  {σ : StableSite → Bool}

/-- **A test side split by sites**: rays at `SA` sites at even stars, at `SB` sites at odd ones
(as in `tA ⊎ tB`). -/
def Split (T : RawConstellation signature) (SA SB : StableSite → Prop) : Prop :=
  ∀ {k p : Nat} {c : Bool} {ℓ : StableSite} {t : Term signature},
    T.rayRef k p = some (siteRay c ℓ t) → (SA ℓ ∧ k % 2 = 0) ∨ (SB ℓ ∧ k % 2 = 1)

/-- **A left link of `joinedUnion X a Y b ⊎ T`**: an `X`-ray (at `4k`) with an even star of `T`
(at `4j+1`). -/
def JoinedLinkLeft (X T : RawConstellation signature) (a : Nat) (σ : StableSite → Bool)
    (c d : Nat × Nat) : Prop :=
  ∃ k p j p' ℓ w t, X.rayRef k p = some (siteRay (σ ℓ) ℓ w) ∧
    T.rayRef (2 * j) p' = some (siteRay (!σ ℓ) ℓ t) ∧ Unifiable (leftPayload a k w) t ∧
      c = (4 * k, p) ∧ d = (4 * j + 1, p')

/-- **The reference of `Y`'s ray `(k, q)` in `joinedUnion X a Y b ⊎ T`.** -/
def joinedRefRight (X : RawConstellation signature) (a b k q : Nat) : Nat × Nat :=
  if k = b then (4 * a, starSize X a + q) else (4 * k + 2, q)

/-- **A right link of `joinedUnion X a Y b ⊎ T`**: a `Y`-ray with an odd star of `T` (at
`4j+3`). -/
def JoinedLinkRight (X Y T : RawConstellation signature) (a b : Nat) (σ : StableSite → Bool)
    (c d : Nat × Nat) : Prop :=
  ∃ k q j p' ℓ w t, Y.rayRef k q = some (siteRay (σ ℓ) ℓ w) ∧
    T.rayRef (2 * j + 1) p' = some (siteRay (!σ ℓ) ℓ t) ∧
      Unifiable (if k = b then Term.rename oddVar w else w) t ∧ c = joinedRefRight X a b k q ∧
        d = (4 * j + 3, p')

theorem joinedLink_of_frameLink (vX : VehicleSide X SA σ) (vY : VehicleSide Y SB σ)
    (hdis : ∀ ℓ, SA ℓ → SB ℓ → False) (hsp : Split T SA SB) {c d : Nat × Nat}
    (h : FrameLink (joinedUnion X a Y b) T σ c d) :
    JoinedLinkLeft X T a σ c d ∨ JoinedLinkRight X Y T a b σ c d := by
  obtain ⟨ℓ, m, p, m', p', w, t, h1, h2, hu, rfl, rfl⟩ := h
  rcases rayRef_joinedUnion_siteRay vX vY h1 with ⟨k, ℓ₁, w₁, h₁, hmk, e⟩ |
    ⟨k, q, ℓ₁, w₁, h₁, H⟩
  · obtain ⟨-, e2, e3⟩ := siteRay_inj e
    subst e2 e3
    rcases hsp h2 with ⟨-, hm⟩ | ⟨hB, -⟩
    · refine .inl ⟨k, p, m' / 2, p', ℓ, w₁, t, h₁, ?_, hu, Prod.ext (by simp only; omega) rfl,
        Prod.ext (by simp only; omega) rfl⟩
      rw [show 2 * (m' / 2) = m' by omega]; exact h2
    · exact (hdis _ (vX.rayRef_siteRay h₁).2.1 hB).elim
  · rcases hsp h2 with ⟨hA, -⟩ | ⟨-, hm⟩
    · have hℓ : ℓ₁ = ℓ := by
        rcases H with ⟨-, -, -, e⟩ | ⟨-, -, -, e⟩ <;> exact (siteRay_inj e).2.1.symm
      subst hℓ
      exact (hdis _ hA (vY.rayRef_siteRay h₁).2.1).elim
    · have h2' : T.rayRef (2 * (m' / 2) + 1) p' = some (siteRay (!σ ℓ) ℓ t) := by
        rw [show 2 * (m' / 2) + 1 = m' by omega]; exact h2
      rcases H with ⟨hk, hm2, hp, e⟩ | ⟨hk, hm2, hp, e⟩
      · obtain ⟨-, e2, e3⟩ := siteRay_inj e
        subst e2 e3 hk
        refine .inr ⟨k, q, m' / 2, p', ℓ, w₁, t, h₁, h2', by simpa using hu, ?_,
          Prod.ext (by simp only; omega) rfl⟩
        simp only [joinedRefRight, ↓reduceIte]
        exact Prod.ext (by simp only; omega) hp
      · obtain ⟨-, e2, e3⟩ := siteRay_inj e
        subst e2 e3
        refine .inr ⟨k, q, m' / 2, p', _, _, t, h₁, h2', by simpa [hk] using hu, ?_,
          Prod.ext (by simp only; omega) rfl⟩
        simp only [joinedRefRight, hk, ↓reduceIte]
        exact Prod.ext (by simp only; omega) hp

/-- **The links of `joinedUnion X a Y b ⊎ T`**, for a split test side: left links and right
links. -/
theorem joinedLink_of_linkedRefs (vX : VehicleSide X SA σ) (vY : VehicleSide Y SB σ)
    (hdis : ∀ ℓ, SA ℓ → SB ℓ → False) (hT : TestSide T (sitesUnion SA SB) σ)
    (hsp : Split T SA SB) {c d : Nat × Nat}
    (h : (frame (joinedUnion X a Y b) T).LinkedRefs selectStable c d) :
    JoinedLinkLeft X T a σ c d ∨ JoinedLinkRight X Y T a b σ c d ∨ JoinedLinkLeft X T a σ d c ∨
      JoinedLinkRight X Y T a b σ d c := by
  rcases frameLink_of_linkedRefs (vehicleSide_joinedUnion vX vY hdis) hT h with H | H
  · rcases joinedLink_of_frameLink vX vY hdis hsp H with h | h
    · exact .inl h
    · exact .inr (.inl h)
  · rcases joinedLink_of_frameLink vX vY hdis hsp H with h | h
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr h))

theorem JoinedLinkLeft.zone {c d : Nat × Nat} (h : JoinedLinkLeft X T a σ c d) :
    c.1 % 4 = 0 ∧ d.1 % 4 = 1 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, rfl, rfl⟩ := h; simp only; omega

theorem JoinedLinkRight.zone {c d : Nat × Nat} (h : JoinedLinkRight X Y T a b σ c d) :
    (c.1 % 4 = 2 ∨ c.1 = 4 * a) ∧ d.1 % 4 = 3 := by
  obtain ⟨k, q, -, -, -, -, -, -, -, -, rfl, rfl⟩ := h
  unfold joinedRefRight
  split
  · exact ⟨.inr rfl, by simp only; omega⟩
  · exact ⟨.inl (by simp only; omega), by simp only; omega⟩

end JoinedLinks

/-! ## The atoms' interfaces -/

section Atoms

variable {σ : StableSite → Bool}

theorem rayRef_oneRay_zero (c : Bool) (ℓ : StableSite) (t : Term signature) :
    (oneRay c ℓ t).rayRef 0 0 = some (siteRay c ℓ t) := rfl

theorem isSome_oneRay_iff {c : Bool} {ℓ : StableSite} {t : Term signature} (k : Nat) :
    ((oneRay c ℓ t) k).isSome ↔ k = 0 :=
  ⟨eq_zero_of_ofList_singleton_isSome k, fun h => by subst h; rfl⟩

theorem vehicleSide_oneRay {c : Bool} {ℓ : StableSite} {t : Term signature} (hσ : σ ℓ = c)
    (ht : PlainTerm t) : VehicleSide (oneRay c ℓ t) (· = ℓ) σ := by
  refine ⟨fun {k p x} h => ?_, fun {ℓ' k p k' p' w w'} h h' => ?_⟩
  · obtain ⟨-, -, rfl⟩ := rayRef_ofList_unaryStar h
    exact ⟨ℓ, t, rfl, ht, by rw [hσ]⟩
  · obtain ⟨rfl, rfl, -⟩ := rayRef_ofList_unaryStar h
    obtain ⟨rfl, rfl, -⟩ := rayRef_ofList_unaryStar h'
    rfl

theorem genericSide_oneRay {c : Bool} {ℓ : StableSite} (hσ : σ ℓ = c) :
    GenericSide (oneRay c ℓ X) (· = ℓ) σ := by
  refine ⟨vehicleSide_oneRay hσ plainTerm_X, fun {k p x} h => ?_,
    fun {k p p' v ℓ₁ ℓ₂} h h' => ?_, fun ℓ' hℓ => ⟨0, 0, 0, by subst hℓ; rw [hσ]; rfl⟩⟩
  · obtain ⟨-, -, rfl⟩ := rayRef_ofList_unaryStar h
    exact ⟨ℓ, 0, by rw [hσ]; rfl⟩
  · obtain ⟨-, rfl, -⟩ := rayRef_ofList_unaryStar h
    obtain ⟨-, rfl, -⟩ := rayRef_ofList_unaryStar h'
    rfl

theorem payloadChange_oneRay {c : Bool} {ℓ : StableSite} {w : Term signature} (hσ : σ ℓ = c) :
    PayloadChange (oneRay c ℓ w) (oneRay c ℓ X) σ 0 0 ℓ w := by
  refine ⟨fun k => by rw [isSome_oneRay_iff, isSome_oneRay_iff], by rw [hσ]; rfl,
    ⟨X, by rw [hσ]; rfl⟩, fun k p hne => ?_⟩
  cases h1 : (oneRay c ℓ w).rayRef k p with
  | none =>
    cases h2 : (oneRay c ℓ X).rayRef k p with
    | none => rfl
    | some y => obtain ⟨rfl, rfl, -⟩ := rayRef_ofList_unaryStar h2; exact (hne rfl).elim
  | some y => obtain ⟨rfl, rfl, -⟩ := rayRef_ofList_unaryStar h1; exact (hne rfl).elim

/-- **The atom's witnesses**, for a behaviour `M` at the one site `ℓ`, members of sign `c`: the
generic member `[cℓ(X)]`, and as witnesses every one-ray member `[cℓ(w)]` with `w` plain. -/
def AtomWitness (M : PreBehaviour signature) (c : Bool) (ℓ : StableSite)
    (W G : RawConstellation signature) : Prop :=
  G = oneRay c ℓ X ∧ ∃ w, PlainTerm w ∧ M (oneRay c ℓ w) ∧ W = oneRay c ℓ w

/-- **The atom's interface**: a behaviour at one site that contains the generic `[cℓ(X)]` has an
interface whose witnesses are its one-ray members. -/
theorem Interface.atom {M : PreBehaviour signature} {c : Bool} {ℓ : StableSite} (hσ : σ ℓ = c)
    (inU : ∀ Φ, M Φ → Universe (· = ℓ) Φ) (mX : M (oneRay c ℓ X)) :
    Interface M (· = ℓ) σ (AtomWitness M c ℓ) := by
  refine ⟨inU, ⟨_, rfl, X, plainTerm_X, mX, rfl⟩, fun {W G} hw => ?_, fun {W G} hw => ?_,
    fun {W G} hw => ?_⟩
  · obtain ⟨rfl, -⟩ := hw; exact ⟨mX, genericSide_oneRay hσ⟩
  · obtain ⟨rfl, w, pw, mw, rfl⟩ := hw
    exact ⟨mw, vehicleSide_oneRay hσ pw, (payloadChange_oneRay hσ).twin⟩
  · obtain ⟨rfl, w, pw, mw, rfl⟩ := hw
    intro k p ℓ' w' h
    obtain ⟨rfl, rfl, e⟩ := rayRef_ofList_unaryStar h
    obtain ⟨-, rfl, rfl⟩ := siteRay_inj e
    exact ⟨_, mw, vehicleSide_oneRay hσ pw, payloadChange_oneRay hσ⟩

/-- **`Xᵢ` at `u`**: `Ωᵒ_i(u)`, positive members. -/
theorem interface_atom (i : Nat) (u : SequentVertex) (hσ : σ (.address u) = true) :
    Interface (interp (.atom i) u) (formulaSites (.atom i) u) σ
      (AtomWitness (interp (.atom i) u) true (.address u)) :=
  Interface.atom hσ (fun _ h => h.1) (generators_mem _ (.inl rfl))

/-- **`Xᵢ^⊥` at `v`**: `¬Ωᵒ_i(v)`, negative members. -/
theorem interface_negAtom (i : Nat) (v : SequentVertex) (hσ : σ (.address v) = false) :
    Interface (interp (.negAtom i) v) (formulaSites (.negAtom i) v) σ
      (AtomWitness (interp (.negAtom i) v) false (.address v)) :=
  Interface.atom hσ (fun _ h => h.1) (oneRay_test plainTerm_X (unifiable_X _))

end Atoms

end TranscendentalSyntax.MLL.LocalisedStellar
